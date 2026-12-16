const toggle = document.querySelector('.switch');
const buttons = [...toggle.querySelectorAll('button')];
toggle.hidden = false;
buttons.forEach((button, i) => {
  button.addEventListener('click', () => {
    document.querySelector('#bounds').classList.toggle('dense', i === 1);
    buttons.forEach(b => b.setAttribute('aria-pressed', String(b === button)));
  });
});

const choices = [...document.querySelectorAll('.matrix button')];
const ja = document.documentElement.lang === 'ja';
const out = document.querySelector('output');
choices.forEach((cell, index) => {
  cell.addEventListener('click', () => {
    const optimal = index === 1 || index === 2;
    choices.forEach((other, j) => other.setAttribute('aria-pressed', String(j === index || j === 3 - index)));
    out.querySelector('span').textContent = optimal ? '7 + 5 = 12' : '9 − 1 = 8';
    out.querySelector('strong').textContent = optimal ? (ja ? '最適解' : 'Optimal') : (ja ? '最適解より 4 小さい' : '4 below optimum');
  });
});
const language = document.getElementById('lang');
function keepSection() {
  language.hash = location.hash;
}
keepSection();
window.addEventListener('hashchange', keepSection);
