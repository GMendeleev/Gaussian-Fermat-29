# Fermat’s equation over the Gaussian integers for multiples of 29

[Read the paper (PDF)](Gaussian29Reviewed.pdf) · [View the Lean proof](Gaussian29Reviewed.lean)

For every positive integer n and Gaussian integers a, b and c, the claim is

$$a^{29n}+b^{29n}=c^{29n} \\implies abc=0.$$

## Verification status

This is an expository note and a **partial Lean formalization**. The paper applies Hao’s results to exponent 29. Lean checks the finite arithmetic and the deduction for all positive multiples of 29. The final theorem, `paper29`, takes `GaussianCriterion` as an explicit hypothesis. Section 4 gives its mathematical derivation. Formalizing that derivation remains open work for this project.

## Reproduce the checks

With Lean 4.24.0 installed, run the following from the repository directory.

```sh
lean Gaussian29Reviewed.lean
```

Only the Lean standard library is required. The [toolchain file](lean-toolchain) pins the version. Compare the output with [result.log](result.log). The final theorem type displays the hypothesis separately from the axiom report.

The [Typst source](Gaussian29Reviewed.typ) is included for the paper.

## References

- Hsin-Seng Fred Hao, [The Fermat Equation over Quadratic Fields](https://vtechworks.lib.vt.edu/bitstreams/2133df86-4aac-4bd7-8bca-b719995cff20/download), 1982, Theorem 4(2), p. 28, and Theorem 5, p. 43.
- H.-S. F. Hao and C. J. Parry, [The Fermat equation over quadratic fields](https://doi.org/10.1016/0022-314X(84)90096-9), 1984.

## Feedback

Corrections and suggestions for formalizing the number-theoretic criterion are welcome through GitHub Issues. The paper and Lean code were developed almost entirely from ChatGPT.
