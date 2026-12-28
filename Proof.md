# Repeated distances by deleting great circles

C. M. Hong · Orchestration AI, Inc. · 27 December 2026

Can one distance occur more than linearly often on the unit sphere? At distance $\sqrt{2}$ we need perpendicular pairs. The proof of Theorem 2(ii) in [1] lifts a planar example. We use integer directions (compare Proposition 2.1 in [3]).

## Theorem

For every sufficiently large $n$ there are $n$ points on $S^2$ such that each has at least

$$
 \gamma n^{1/3}-O\!\left(n^{1/4}(\log n)^{3/4}\right)
 \quad\text{neighbours at distance }\sqrt{2},\qquad
 \gamma=\frac6\pi\left(\frac{3\zeta(3)}{4\pi}\right)^{1/3}.
$$

## Proof

Normalize all $u\in\mathbb{Z}^3$ of length at most $R$ with coordinate gcd one. These primitive vectors are first on their rays. Both signs count. Unit cubes and Möbius inversion give

$$
 N(R)=\sum_{d\le R}\mu(d)\left(\frac{4\pi R^3}{3d^3}+O(R^2/d^2)\right)
 =\alpha R^3+O(R^2),\qquad \alpha=\frac{4\pi}{3\zeta(3)} .
$$

### Why delete anything?

For even $m\ge2$ set $R=m^2+1$ and $u=(m^2-1,2m,0)$. Since $2m(m/2)-(m^2-1)=1$, $u$ is primitive. It has length $R$ but only **four** neighbours. Indeed $u^\perp\cap\mathbb{Z}^3$ has orthogonal basis $(0,0,1),(-2m,m^2-1,0)$ of lengths $1,R$. Only their signed copies are primitive in the closed disk of radius $R$.

### Count the neighbours of $u$.

For any primitive $u$ take a shortest nonzero vector $e$ of $\Lambda=u^\perp\cap\mathbb{Z}^3$, of length $\lambda$. It is primitive, so choose integral $z$ with $e\cdot z=1$. Then $e'=u\times z$ satisfies $e\times e'=u$. Adjoining an integral $w$ with $u\cdot w=1$ gives determinant one, so $e,e'$ form a basis of $\Lambda$. Reduce $e'$ modulo $e$ to have projection on $e$ of length at most $\lambda/2$. Since $|e'|\ge\lambda$, we get $\lambda|e'|\le2|u|$.

Rows parallel to $e$ have spacing $h=|u|/\lambda\ge\lambda/2$. In a disk of radius $T\ge\lambda$, rounding costs at most one per row. The chord lengths increase then decrease, so their sum times $h$ differs from the area by $O(Th)$. Thus the count is $\pi T^2/|u|+O(T/\lambda)$. Remove zero and invert up to $T/\lambda$. The tail costs $O(T\lambda/|u|)$. Since $\zeta(2)=\pi^2/6$, the primitive count is (compare Lemma 2(ii) in [2])

$$
 \frac{6T^2}{\pi|u|}+O\!\left(\frac{T\log(2T)}{\lambda}\right). \tag{1}
$$

### Delete great circles.

Put $r=(n/\alpha)^{1/3}$ and $H=(r\log r)^{1/4}$. Delete the circles normal to primitive $v$ of length at most $H$. For $r/2\le R\le2r$ the row count bounds the loss by $O(r^2\sum_{0<|v|\le H}|v|^{-1})=O(r^2H^2)$. Every survivor $u$ has $\lambda>H$ and $|u|\ge\lambda$ by a nonzero cross product with a coordinate vector. Thus $u^\perp$ loses at most two points to each of $O(H^3)$ deleted circles.

### Keep exactly $n$ points.

Set $R_\pm=r\pm kH^2$. With the same deletions at both radii, the volume estimate gives at most $n$ inner and at least $n$ outer survivors for large fixed $k$. Keep all inner survivors and fill from the rest. Even for an outer point $\lambda\le\sqrt{2|u|}\le\sqrt{2R_+}<R_-$ eventually. Counting inside $R_-$ by (1) and using $R_-^2/R_+\ge r-3kH^2$ gives at least $6r/\pi-O(H^2+r\log r/H+H^3)$ neighbours, as claimed.

Halving the degree sum gives at least $(\gamma/2-o(1))n^{4/3}$ unordered pairs at distance $\sqrt{2}$. The ratio to $n$ tends to infinity, recovering the affirmative answer to [Problem 605](https://www.erdosproblems.com/605).

In particular, for every sufficiently large $n$, the pair count is at least $n f(n)$ with $f(n)=(\gamma/4)n^{1/3}$. This is the witness in [GreatCircles.erdos605](Checks.lean#L85-L99).

## References

1. P. Erdős, D. Hickerson and J. Pach, [A problem of Leo Moser about repeated distances on the sphere](https://doi.org/10.1080/00029890.1989.11972243), *American Mathematical Monthly* **96** (1989), 569–575.
2. I. Wigman, [Counting singular matrices with primitive row vectors](https://arxiv.org/abs/math/0305066), *Monatshefte für Mathematik* **144** (2005), 71–84.
3. J. Solymosi and J. Tidor, [Tight examples for the Szemerédi–Trotter theorem](https://arxiv.org/abs/2612.39750), arXiv:2612.39750 (2026).
