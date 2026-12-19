# Universal Quadratic Lattices of Rank at Most Seven and Polynomial Universality Criteria in Fixed Degree

**Shiwei Chen**

Nanjing Tech University, Nanjing 211816, China

[ORCID 0009-0001-2523-700X](https://orcid.org/0009-0001-2523-700X) | [zabc@njtech.edu.cn](mailto:zabc@njtech.edu.cn)

Preprint 1.0.0, December 19, 2026

[Paper](main.pdf) | [TeX source](main.tex) | [Exact checks](verify_certificates.py) | [Citation](CITATION.cff) | [MIT license](LICENSE)

## Results

Let $K$ be totally real of fixed degree $e\ge2$ and absolute discriminant $D$.
The lattices are positive definite and integer-valued. They may be projective
and may have nonintegral half-pairings.

| Result | Scope | Status |
| --- | --- | --- |
| Theorem A | For any fixed positive integer $t$, representing every totally positive multiple of $t$ through norm $c_{e,t}\sqrt D$ forces rank at least eight for sufficiently large $D$. Only finitely many fields of that degree admit universal lattices of rank at most seven. | COMPLETE PROOF |
| Theorem B | In sufficiently large discriminant, $T_{\rm diag}(K)\le T_{\rm cl}(K)\le T(K)\ll_{e,\varepsilon}D^{21/5+\varepsilon}$. The exponent is $4+\varepsilon$ in odd degree or for primitive fields. | COMPLETE PROOF |
| Theorem C | Under the separation and bounded codifferent index hypotheses, at least $\gg\sqrt D/\log D$ unit-square classes are mandatory near the trace-one norm ceiling $D/(t e^e)$. In the prime-conductor family the index $t$ is one. | COMPLETE PROOF |
| Pointwise linear growth | On an infinite real quadratic family the threshold stays bounded. The paper also gives a trace-one square in the field of discriminant 17 that is redundant as a test. | COUNTEREXAMPLE |

Here $T(K)$ is the least inclusive norm cutoff that decides universality
for every lattice in the category. Section 5 gives a polynomial local-to-global
bound for an individual lattice of rank at least five without a discriminant
exclusion. Section 8 proves the exponent $5+\varepsilon$ without moments.
Section 9 proves the sharper bound, including the numerical exponent $17/4$.
The appendix gives nine tests forcing rank nine over totally real quadratic
extensions of $\mathbb Q(\sqrt5)$ of absolute discriminant at least $10^{82}$.

**OPEN** questions include finiteness through rank seven with unrestricted
degree, the sharp worst-case criterion exponent between 1 and $21/5$, and
effective evaluation of the thresholds on the exceptional small fields.

## Reproduction

Build from this directory with Tectonic and run the checks with Python 3.10
or newer. The verifier needs only the standard library. It uses integers
and rational numbers, reads no data files and writes no output files.

```sh
tectonic main.tex
python -B verify_certificates.py
```

The final verifier line is `PASS 18 exact case groups`. Each group is
compared with its predeclared signature before any success output.

| Groups | What they check |
| --- | --- |
| `OLD`, `TERNARY`, `FACES` | Finite Gram searches, a ternary control over the quadratic field of discriminant 5, and simplex ranks and dimension inequalities |
| `BINARY`, `RELATIVE` | Signed binary entries, residue tests including both roots modulo 311, and bounds for the inverse and perturbation |
| `COVER`, `GAUSS`, `HENSEL`, `DYADIC` | Sample covering parameters, exact character identities and lifting in two ramified dyadic rings |
| `KERNEL`, `FOURTH` | Translated supports in 192 cases and fourth moments in four cyclic groups |
| `EXPONENTS`, `EXP` | The individual exponent calculation and 7,840 rational inequalities for the direct and fourth-moment estimates |
| `TRACE17`, `GRID`, `SLICES`, `SIEVE`, `PERIODS` | Trace witnesses, affine subdivisions, local squarefree sieves and exact period arithmetic in degrees two through six |

The finite checks do not certify the limiting arguments or the uniform
analytic estimates. The proofs of those statements are in the paper.
No formal proof assistant was used to verify the manuscript.

| Command | Expected exit | Behavior |
| --- | --- | --- |
| `python -B verify_certificates.py` | 0 | All signatures agree |
| `python -O verify_certificates.py` | 1 | The optimization guard rejects disabled assertions |
| `python -B verify_certificates.py --mutate` | 1 | A changed trace gives 6 instead of 1 and replacing $21/5$ by $419/100$ produces an excess of $1/80$ |
| `python -B verify_certificates.py --unknown` | 2 | Usage error |

[SHA256SUMS.txt](SHA256SUMS.txt) covers every distributed file except the
manifest itself. Check the supplied files before rebuilding, since a fresh PDF
may have a different timestamp. With a SHA-256 command-line utility, run
`sha256sum -c SHA256SUMS.txt` in this directory.

## Citation

Shiwei Chen. *Universal Quadratic Lattices of Rank at Most Seven and Polynomial Universality Criteria in Fixed Degree*.
Preprint, version 1.0.0, December 19, 2026. See [CITATION.cff](CITATION.cff)
for machine-readable metadata.
