#set document(title: "Fermat’s equation over the Gaussian integers for multiples of 29")
#let teal = rgb("#096764")
#set page(paper: "us-letter", margin: (x: 0.91in, y: 0.88in), header: text(9pt,fill:teal,tracking:1pt)[NUMBER THEORY   /   EXPOSITORY NOTE], footer: context [#text(9pt,fill:teal)[Gaussian integers  /  Fermat’s equation] #h(1fr) #counter(page).display("1 / 1",both:true)])
#set text(size:11.3pt,fill:rgb("#182638"))
#set par(leading:0.62em)
#show heading: set text(fill:teal,size:15pt)
#text(size:22pt,weight:"bold")[Fermat’s equation over the Gaussian integers for multiples of 29]
#v(6pt)
#block(fill:rgb("#edf6f4"),inset:12pt,width:100%)[
*Theorem.* For every positive integer $n$ and all $a,b,c in ZZ[i]$,
$ a^(29n) + b^(29n) = c^(29n) quad ==> quad a b c = 0. $
]
The proof has two parts. Raising each base to its $n$th power reduces the entire family to exponent 29. To settle that exponent we apply two theorems of Hao and verify their arithmetic hypotheses using Bernoulli and Euler numbers.

= 1. Reduction to exponent 29
Suppose $a,b,c$ are nonzero Gaussian integers satisfying the displayed equation. Put $x=a^n$, $y=b^n$, and $z=c^n$. These are nonzero because $ZZ[i]$ is a subring of the field $K=QQ(i)$. The exponent law and $29n=n dot 29$ give
$ x^29 + y^29 = a^(29n) + b^(29n) = c^(29n) = z^29. $
It therefore suffices to rule out this equation in $K$. Conversely, choosing $n=1$ recovers the base case, so the family and its base case are equivalent over $ZZ[i]$.

= 2. The results used from Hao
Write $h(F)$ for the ideal class number of a number field $F$ and let $zeta_p$ be a primitive $p$th root of unity. Take a squarefree integer $m != 1$ and a prime $p >= 5$ with $p$ coprime to $m$. Set $F=QQ(sqrt(m))$. Hao calls $p$ _m-regular_ when $p$ does not divide $h(F(zeta_p))$. Ordinary regularity means that $p$ does not divide $h(QQ(zeta_p))$.

*Hao [1, Theorem 4, condition (2), p. 28].* If $p$ is $m$-regular, $m$ is a nonzero square modulo $p$, and $p equiv 2 mod 3$, then $x^p + y^p + z^p = 0$ has no solution in $F$ with all three coordinates nonzero. We state only the sufficient case used here.

*Hao [1, Theorem 5, p. 43].* Let $D$ be the discriminant of $F$ and $chi_D$ its quadratic character (the Kronecker symbol with numerator $D$). Then $p$ is $m$-regular if and only if it is ordinarily regular and $p$ divides none of the reduced numerators of $B_(j+1,chi_D)$ for $0 <= j <= p-2$, taking odd $j$ when $m>0$ and even $j$ when $m<0$.

*Specialization.* For $m=-1$, we have $F=K$, $D=-4$, and the indices $j+1$ are $1,3,dots,p-2$. Kummer’s classical regularity criterion tests ordinary regularity by requiring nonzero numerators modulo $p$ for $B_2,B_4,dots,B_(p-3)$. Thus two finite lists suffice.
#pagebreak()
= 3. Why the two recurrence tests work
For $chi=chi_(-4)$, the values on residues $0,1,2,3$ modulo 4 are $0,1,0,-1$. Only residues 1 and 3 contribute to the generalized Bernoulli generating function.
Define $B_j$ and $E_j$ by the exponential generating functions $t/(e^t-1)$ and $1/cosh t$, respectively. The generalized Bernoulli numbers for $chi$ satisfy
$ sum_(k>=0) B_(k,chi) t^k/(k!) = (t(e^t-e^(3t)))/(e^(4t)-1) = -t/(2 cosh t). $
Comparing coefficients gives $B_(k,chi)=-k E_(k-1)/2$ for $k>=1$. For odd $k$ from 1 through $p-2$, both $k$ and 2 are invertible modulo $p$. Thus the second test can use the even Euler numbers $E_0,E_2,dots,E_(p-3)$.
*Reproducible calculation.* Starting with $B_0=E_0=1$, multiply each generating function by its denominator and compare coefficients. For $r>=1$ this gives
$ B_r = -1/(r+1) sum_(j=0)^(r-1) binom(r+1,j) B_j, quad
E_(2r) = -sum_(j=0)^(r-1) binom(2r,2j) E_(2j). $

= 4. Derivation of GaussianCriterion
Fix arbitrary natural numbers $p,u$ and lists $b,e$ satisfying all five premises in the Lean definition. We must prove `Holds p`, meaning that $a^p+b^p=c^p$ has no solution in nonzero Gaussian integers.

*Primality and splitting.* `primeCheck` requires $p>=5$ and excludes every divisor from 2 through $p-1$. Thus $p$ is an odd prime. The next two premises give $u^2 equiv -1 mod p$ and $p equiv 2 mod 3$, exactly the congruences needed in Section 2.

*Ordinary regularity.* `bernCheck` requires $p-2$ entries starting with $b_0=1$. At each $r=1,dots,p-3$, it checks the first recurrence after multiplying through by $r+1$. Since $r+1 <= p-2$, this coefficient is invertible modulo $p$. Induction proves both that the denominator of $B_r$ is prime to $p$ and that $b_r equiv B_r mod p$. The even entries from 2 onward must be nonzero modulo $p$. A fraction with invertible denominator vanishes precisely when its numerator does, so Kummer’s criterion gives ordinary regularity.

*Quadratic character.* `eulerCheck` requires $(p-1)/2$ entries starting at $e_0=1$. The second recurrence has leading coefficient 1, so induction gives $e_r equiv E_(2r) mod p$ through $r=(p-3)/2$. The test excludes zero for $(2r+1)e_r$ at each index. The identity in Section 3 gives exactly the nonvanishing required by Hao’s Theorem 5.

*Conclusion.* Both list lengths cover every lookup. Each factorial quotient in `choose` is exact because it equals an integer binomial coefficient. Hao’s Theorem 5 now gives $(-1)$-regularity. Theorem 4(2) excludes $(a,b,-c)$ in $K$ because $p$ is odd. This proves the stated implication for all inputs. #h(1fr) $square$
#pagebreak()
= 5. The certificate for exponent 29
The number 29 is prime, $12^2+1=5 dot 29$, and $29=3 dot 9+2$. Take $p=29$ and $u=12$. The first list contains 27 entries and the second contains 14.
The first recurrence uses every index through 26, including $B_1=-1/2$. All divisors are at most 27, so one may work modulo 29 throughout. For example, $B_2=1/6 equiv 5 mod 29$ and $E_4=-(1+6(-1))=5$.

#align(center)[
#set text(size:10.5pt)
#table(columns:15,align:center,inset:(x:4pt,y:5pt),stroke:none,fill:(x,y)=>if y==0 {rgb("#dceeea")} else if y==2 {rgb("#f0f4f6")},
[$j$],[0],[2],[4],[6],[8],[10],[12],[14],[16],[18],[20],[22],[24],[26],
[$B_j$],[1],[5],[28],[9],[28],[26],[23],[6],[9],[9],[13],[25],[8],[27],
[$E_j$],[1],[28],[5],[26],[22],[26],[23],[12],[17],[28],[17],[28],[2],[26])
#text(size:9pt)[Table 1. Residues of the numbers themselves modulo 29. The entry $B_0$ initializes the recurrence.]
]
Every required residue is nonzero. Thus 29 is regular for $K$. The Fermat criterion now excludes the exponent-29 solution from Section 1. This proves the theorem. #h(1fr) $square$

= 6. What Lean verifies
The companion file `Gaussian29Reviewed.lean` uses only Lean’s standard library. Its `GInt` type represents $a+b i$ by the integer pair $(a,b)$. It proves that nonzero powers stay nonzero using the norm $a^2+b^2$. The following excerpt gives the precise hypothesis consumed by the code.

#block(fill:rgb("#edf6f4"),inset:9pt,width:100%)[
#set text(size:9pt)
```lean
def GaussianCriterion : Prop :=
  ∀ (p u : Nat) (b e : List Nat), primeCheck p = true →
    (u^2 + 1) % p = 0 → p % 3 = 2 →
    bernCheck p b = true → eulerCheck p e = true → Holds p

theorem base29_of_criterion (criterion : GaussianCriterion) : Holds 29 :=
  criterion 29 12 b29 e29 prime29 split29 modThree29 bern29 euler29
```
]
The Lean kernel checks `prime29`, `split29`, `modThree29`, `bern29`, and `euler29`. The last two verify the supplied lists against every recurrence and nonvanishing test. The separate check modulo 841 is unused in this proof.

*Verification boundary.* Section 4 supplies the mathematical proof of the hypothesis. In Lean, `multiples_of_criterion` takes it as an argument and carries the result to every positive multiple of 29. The cited number theory and the proof that the Boolean checks implement it remain outside Lean.

Run `lean Gaussian29Reviewed.lean` with Lean 4.24.0. The final `#check` displays the hypothesis explicitly. A function argument does not appear in `#print axioms`.

#text(fill:teal,weight:"bold")[References]

#set text(size:10.5pt)
[1] H.-S. F. Hao, #link("https://vtechworks.lib.vt.edu/bitstreams/2133df86-4aac-4bd7-8bca-b719995cff20/download")[#text(fill:teal)[_The Fermat Equation over Quadratic Fields_]], PhD dissertation, Virginia Polytechnic Institute and State University, 1982. See printed pages 28 and 43.

[2] H.-S. F. Hao and C. J. Parry, “The Fermat equation over quadratic fields,” _Journal of Number Theory_ (1984). #link("https://doi.org/10.1016/0022-314X(84)90096-9")[#text(fill:teal)[doi:10.1016/0022-314X(84)90096-9]].

#pagebreak()
= Appendix. Exact arithmetic for exponent 29
The modular tests in Section 3 check residues. A second calculation in the Lean namespace `GaussianFermat.Exact` checks integer equalities before taking any residues. In particular, it evaluates the character numbers directly from Bernoulli polynomials, independently of the Euler table.

*Clearing denominators.* Write $L=28!$ (called `D` in the code, distinct from the discriminant in Section 2). The integer list $A_j$ starts at $A_0=L$. For $1 <= r <= 27$, `exactBern` checks
$ sum_(j=0)^r binom(r+1,j) A_j = 0. $
These equations determine the entries uniquely over the rationals because the coefficient of $A_r$ is $r+1$. By Section 3, $A_j=L B_j$. The check `exactEuler` likewise verifies the signed Euler recurrence through $E_26$ over the integers.

*Independent character calculation.* The Bernoulli polynomial is
$ B_k(x)=sum_(j=0)^k binom(k,j) B_j x^(k-j). $
Its generating function is $t e^(x t)/(e^t - 1)$. Substituting $4t$ and subtracting the series for $x=3/4$ from the series for $x=1/4$ gives four times the character series in Section 3. Thus the integer computed by `characterScaled` is
$ C_k &= sum_(j=0)^k binom(k,j) A_j 4^j (1-3^(k-j)) \
    &= L 4^k (B_k(1/4)-B_k(3/4)) = 4L B_(k,chi). $
For each odd $k$ from 1 through 27, `character_identity` checks $C_k=-2 L k E_(k-1)$ exactly. Separately, `character_nonzero` checks all 14 values of $C_k$ modulo 29 and `ordinary_nonzero` checks the 13 positive even entries of $A$ through index 26. The factors $L$ and $4L$ are invertible modulo 29, as verified by `scale_unit`.

#block(fill:rgb("#edf6f4"),inset:11pt,width:100%)[
*Reading the final theorem.* The declaration `paper29` concludes $a b c = 0$ directly from the Fermat equation, positivity of $n$, and `GaussianCriterion`. The file prints the full criterion and the theorem type. The extra exact checks independently audit the arithmetic. They do not supply the criterion or formalize the number-field theorems.
]
The accompanying archive includes the Lean 4.24.0 toolchain pin and the verification output. Run `lean Gaussian29Reviewed.lean` in the extracted directory to repeat the checks.
