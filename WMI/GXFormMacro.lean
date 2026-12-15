import WMI.GXFormLayout

/-!
# Concrete descriptor initialization scripts

The register arrays are expanded at construction of the finite program.
There are no computed instructions. The only parameters baked into the
program text are the fixed alphabet size and the plane of its zero.
-/
namespace WMI.GX.Net.Physical.Book.Link.Build.Form
open WMI.RAM Lane Lane.Stream
open WMI.GX.Net.Physical.Book.Link.Build.Ink (target)
open WMI.GX.Net.Physical.Book.Link.Build.Plate (roles)

def atlas (q : ℕ) : Script :=
  [(38,.input .bits),(39,w),(40,size),(45,coord),(46,fwd false),(47,fwd true),
   (48,dist q (false,false)),(49,dist q (false,true)),
   (50,dist q (true,false)),(51,dist q (true,true)),(52,rank)]

def source (q z : ℕ) (i : Bool) : Script :=
  [(10,dict),(30,fwd i),(31,rank),(32,key),
   (36,serial q (target i) (moving (target i))),(38,.input .bits),(39,w),(40,size),
   (52,rank),(54,mask i),(56,fwd i+(if i then rank else 0)),(42,deck (roles i)),
   (61,support q i+Expr.lit z),(66,pitch q i),
   (57,serial q (target i) (fixed (target i))),(58,serial q (target i) 101),
   (59,lo q (target i)),(60,count (!i)),(62,mask i),(63,.lit q)]

def pair (i : Bool) : Script :=
  [(13,1),(30,fwd i+(if !i then rank else 0)),(31,if !i then size else rank),
   (42,deck (target i)),(61,0),(66,0),(32,key),(33,8),(39,4),(40,size),
   (53,coord+Expr.lit (4*(!i).toNat)),(54,wt),(55,.lit i.toNat)]

def close (q : ℕ) : Script :=
  [(80,deck (false,false)),(81,deck (false,true)),
   (82,deck (true,false)),(83,deck (true,true)),
   (84,out q (false,false)),(85,out q (false,true)),
   (86,out q (true,false)),(87,out q (true,true)),
   (125,dist q (false,false)),(126,dist q (false,true)),
   (127,dist q (true,false)),(128,dist q (true,true)),
   (129,work q (false,false)),(130,work q (false,true)),
   (131,work q (true,false)),(132,work q (true,true)),
   (137,time q),(231,2*(size+rank)),(242,limit q)]

def prep (xs : Script) := block (code xs)

def Expr.fits (i : ℕ) : Expr → Bool
  | .binary _ x y => x.fits i && y.fits (i+1)
  | _ => decide (i < 26)

theorem Expr.fits_iff (i : ℕ) (x : Expr) : x.fits i = true ↔ i+x.depth ≤ 26 := by
  induction x generalizing i with
  | binary k x y hx hy => rw [fits,Bool.and_eq_true,hx,hy,depth];omega
  | _ => simp [fits,depth]

def fast : Script → Bool
  | [] => true
  | (d,x)::xs => dst d && x.fits 0 && decide (d ∉ xs.map Prod.fst) && fast xs

theorem fast_ok (xs : Script) : fast xs = true ↔ valid xs = true := by
  induction xs with
  | nil => rfl
  | cons dx xs ih =>
    obtain ⟨d,x⟩ := dx
    simp only [fast,valid,Bool.and_eq_true,Expr.fits_iff,decide_eq_true_eq,ih,Nat.zero_add]

theorem atlas_ok (q : ℕ) : valid (atlas q) = true := by rw [←fast_ok];rfl
theorem pair_ok (i : Bool) : valid (pair i) = true := by rw [←fast_ok];cases i <;> rfl
theorem source_ok (q z : ℕ) (i : Bool) : valid (source q z i) = true := by
  rw [←fast_ok];cases i <;> rfl
theorem close_ok (q : ℕ) : valid (close q) = true := by rw [←fast_ok];rfl

variable {r n b q x a y k : ℕ} {s t : State b} {F : Bool → ℕ}
variable {T : Rack.Layout} {xs : Script} {S : Space n r b}

theorem setup (h : Header s r n x a y F k) (ok : valid xs = true) :
    ∃ t, Exec (prep xs) s (code xs).length t ∧ Written s t xs (env r n b x a y F) ∧
      Header t r n x a y F k := by
  have res := assign h.args ok
  exact ⟨_,block_exec _ _,res,h.keep res.stable⟩

theorem dist_eq (h : T = ⟨n,r,b,q,x⟩) (hn : r ≤ n) (hs : S.base=T.base) (u : Bank) :
    (dist q u).eval (env r n b x a y F) = S.dist u := by
  have loe : (lo q u).eval (env r n b x a y F) = S.lo u := by
    rw [Space.lo,hs,lo_eq T h hn]
  change (lo q u).eval (env r n b x a y F)+_ = S.lo u + _
  rw [loe]
  rcases u with ⟨i,j⟩;cases j <;> rfl

theorem atlas_ready (h : T = ⟨n,r,b,q,x⟩) (hn : r ≤ n) (hs : S.base=T.base)
    (res : Written s t (atlas q) (env r n b x a y F)) :
    Atlas.Args t x n r (planes r) F S.dist := by
  refine ⟨res.get 0 _ _ rfl,res.get 1 _ _ rfl,res.get 2 _ _ rfl,res.get 3 _ _ rfl,
    ?_,?_,res.get 10 _ _ rfl⟩
  · intro i;cases i
    · exact res.get 4 _ _ rfl
    · exact res.get 5 _ _ rfl
  · rintro ⟨i,j⟩
    rw [←dist_eq (a:=a) (y:=y) (F:=F) h hn hs]
    cases i <;> cases j
    · exact res.get 6 _ _ rfl
    · exact res.get 7 _ _ rfl
    · exact res.get 8 _ _ rfl
    · exact res.get 9 _ _ rfl

theorem pair_ready (h : T = ⟨n,r,b,q,x⟩) (i : Bool)
    (res : Written s t (pair i) (env r n b x a y F)) :
    Plate.Pair.Args t a x y n i ∧ Plate.Cursor t (Atlas.forward F r (target i))
      (T.deck (target i)) 0 0 (extent n r (target i)) := by
  subst T
  refine ⟨⟨res.get 6 _ _ rfl,res.get 7 _ _ rfl,res.get 8 _ _ rfl,res.get 9 _ _ rfl,
    res.get 10 _ _ rfl,res.get 11 _ _ rfl,res.get 12 _ _ rfl⟩,
    res.get 0 _ _ rfl,?_,?_,?_,res.get 4 _ _ rfl,res.get 5 _ _ rfl⟩
  · cases i <;> exact res.get 1 _ _ rfl
  · cases i <;> exact res.get 2 _ _ rfl
  · cases i <;> exact res.get 3 _ _ rfl

end WMI.GX.Net.Physical.Book.Link.Build.Form
