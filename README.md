<h1 align="center">
  <img src="artwork/grantham-perrin.webp" width="100%" alt="Grantham and Perrin: a gold trefoil and three marked points on a midnight-blue field">
</h1>

<p align="center">
  <strong>Daniele Cappello</strong><br>
  <em>Grantham's counting conjecture for a fixed polynomial<br>
  and a sharper bound for Perrin signature I</em>
</p>

<p align="center">
  <strong><a href="https://github.com/Solarys431/grantham-perrin-lean/releases/download/v3/grantham.pdf">Read the paper in English (PDF)</a></strong> &nbsp;·&nbsp;
  <strong><a href="https://github.com/Solarys431/grantham-perrin-lean/releases/download/v3/grantham_it.pdf">Leggi l’articolo in italiano (PDF)</a></strong>
</p>

<p align="center">
  <a href="lean/">Lean project</a> &nbsp;·&nbsp;
  <a href="lean/Challenge.lean#L112">Statements</a> &nbsp;·&nbsp;
  <a href="lean/Solution.lean#L25">Proofs</a> &nbsp;·&nbsp;
  <a href="#verification">Reproduce the checks</a> &nbsp;·&nbsp;
  <a href="lean/formalization.yaml">Metadata</a>
</p>

**How often can a composite number pass a test designed for primes?**

The first result counts odd composites that pass even the reduced version of Grantham’s test. The second uses a three-cycle of roots to give a sharper bound for Perrin signature I.

> **Manuscript v3 · 21 December 2026**<br>
> Lean 4.37.0 · Six statements accepted by Lake Comparator on Linux ARM64.<br>
> This work does not decide whether a composite of Perrin signature I exists.

## The two counting bounds

### I. A fixed polynomial

Fix a monic polynomial $f$ over the integers that is not a product of cyclotomic polynomials. Products may be empty and may include repetitions. Among the odd composites $1 < n \le X$, let $N_f(X)$ count those passing the full Frobenius test. Let $N_f^{\mathrm{fac}}(X)$ count those passing just the initial checks and the factorization step.

For all sufficiently large $X$, with a threshold that may depend on $f$,

$$
N_f(X) \le N_f^{\mathrm{fac}}(X) \le R_2(X)
< X^{1-\frac{\log\log\log X}{2\log\log X}}.
$$

If the constant term or discriminant is zero, the initial coprimality test excludes every candidate. We impose no squarefreeness condition on the integers being counted.

### II. Perrin signature I

For the recurrence attached to $T^3-T-1$, let $N_{\mathrm I}(X)$ count the odd composites with acceptable signature I up to $X$. We impose the six-term signature and Jacobi condition, with no additional quadratic-form filter. For sufficiently large $X$,

$$
N_{\mathrm I}(X)\le R_{3/2}(X).
$$

The coefficient in the logarithmic saving is **2/3**, compared with **1/2** in the general bound. This is not a bound of order $X^{2/3}$.

<details>
<summary><strong>How to read the rate R</strong></summary>

All logarithms are natural. Write $H=\log X$, $v=\log H$ and $u=\log v$. For large $X$ the common rate is

$$
R_a(X) = X\exp\left(-\frac{H}{a v}\left(u+\frac{\log u}{3}\right)\right).
$$

The nonuniformity proposition in the manuscript and any finite computational search are outside the comparison.

</details>

## The three-cycle · Lemma 8

For each positive integer $d$, consider the set $\mathcal P_d$ of primes $p$ for which the three distinct roots of the Perrin cubic in characteristic $p$ have exact multiplicative order $d$ and some power map permutes them in a three-cycle. The exponent may vary with $p$. The [definition](lean/Challenge.lean#L136) requires neither a composite witness nor an irreducible reduction.

This set is finite. Put $s=\lfloor\sqrt d\rfloor$ and let $r$ count the distinct prime divisors of $d$ congruent to 1 modulo 3. For a nonempty set we have $d\ge7$, $r\ge1$ and

$$
\left|\mathcal P_d\right|\le 2^{r-1}\,\frac{s\log 2}{\log s}.
$$

Each prime supports at least two orientations. For each orientation, all its primes divide a single nonzero difference of Perrin numbers. In the proof of Theorem 2 this reduces the multiplicity constant from $K=17$ to $K=1$, while $C=3$ and the coefficient $2/3$ stay unchanged.

| Order | What the proof establishes |
| ---: | --- |
| **13** | [The prime 3 belongs to this set.](lean/Solution.lean#L98) This is a local example, not a signature-I composite. |
| **91** | [No prime belongs to this set.](lean/Solution.lean#L94) The equality P(5) = P(6) = 5 makes this case exceptional. |

## Audit map

Each target is in the namespace `GranthamPerrinAudit`, module `Solution`.

| Target | Manuscript | Proof |
| --- | --- | --- |
| [fixed_polynomial](lean/Solution.lean#L25) | Theorem 1 | [Fixed-polynomial bound](lean/PerrinGrantham/GranthamFinale.lean) |
| [perrin_signature_I](lean/Solution.lean#L67) | Theorem 2 | [New global proof](lean/SharpApply.lean) |
| [sharp_count](lean/Solution.lean#L86) | Lemma 8, (7.4) | [Sharp fibre bound](lean/SharpFinal.lean) |
| [excluded_91](lean/Solution.lean#L94) | Lemma 8 | [Exceptional order](lean/SharpTrace.lean) |
| [positive_13](lean/Solution.lean#L98) | Lemma 8 | [Positive control](lean/SharpChecks.lean) |
| [constant_one](lean/Solution.lean#L102) | Proof of Theorem 2 | [Multiplicity](lean/SharpApply.lean) |

`Challenge.lean` imports only Mathlib. Its six intentional theorem holes
are not part of the proof. `Solution.lean` does not import the challenge.
Build them as separate targets. [SharpChecks](lean/SharpChecks.lean) proves
that the direct condition on three roots is equivalent to membership
in the set defined using the intrinsic period.

## Verification

On 21 December 2026 a local, sandboxed Linux ARM64 run accepted all six targets. Statement comparison, the axiom check and all six kernel checks succeeded.

On `main`, start at the repository root with the pinned toolchain and dependencies, on
Linux with bubblewrap and working user namespaces:

```sh
cd lean
lake comparator --config comparator.json --paranoid --json
```

For the archived [v3 release](https://github.com/Solarys431/grantham-perrin-lean/tree/v3), omit `cd lean`: the project was at the repository root.

Look for exit code 0, `sandboxed: true`, `judgement: accepted` and successful
reports for both exports, statement comparison, the axiom check and the
six checkers: Lean default, Lean paranoid, lean4lean, NanoDa, con-leche and
con-ron. The local run used cached dependencies, with the project itself
built from source. Do not disable sandboxing.

<details>
<summary>Build notes and optional workflow</summary>

The optional GitHub workflow is manual only. It invokes a pinned public
Palomar preflight on the selected main revision, not the submission API.
Run it only on a public repository and only if the stated maintainer role
is accurate. No automatic release or archive upload is configured.

The port keeps the original recurrences. The five lines defining Q were
moved verbatim next to P in `lean/PerrinGrantham/Perrin.lean` so that Lean shares
the same generated pattern matcher in both modules. This is required for
structural comparison. Challenge still imports only Mathlib. NanoDa is run
as one of the bundled checkers by `--paranoid`, not registered twice.

The pinned environment is Lean 4.37.0 and Mathlib b19a33db3379b26e9dd8e640ee93c4f0548fca0a.
For a verified offline environment with exactly these dependencies, build
`PerrinGrantham`, `Sharp`, `Challenge` and `Solution` separately, inspect the axiom
prints, and run Comparator on `comparator.json`. Do not replace the pinned
manifest by updating to a moving branch. A successful build alone is not
a Comparator result. The only permitted axioms are `propext`, `Quot.sound`
and `Classical.choice`.

</details>

## Sources and production

Daniele Cappello, *Grantham's counting conjecture for a fixed polynomial and a
sharper bound for Perrin signature I*, manuscript v3, 21 December 2026,
Theorems 1 and 2, Lemma 8, sections 1, 7 and 8. This formalization is based on the
author's original Lean project, developed alongside the manuscript.
The project takes the definitions and the question following Corollary 4.4
from Jon Grantham, [Frobenius Pseudoprimes](https://arxiv.org/abs/1903.06820),
sections 2–4 (Math. Comp. 70, 2001). No endorsement is implied.

### Research methodology and AI contributions

This research project was conceived and directed by Daniele Cappello, who
designed UNICO/NOUS, the human-directed framework through which the
investigation was conducted. He defined the research objectives, proposed
lines of inquiry, coordinated the work of multiple AI systems and repeatedly
asked them to challenge the proposed arguments.

AI systems from Anthropic and OpenAI contributed a key
mathematical approach, developed substantial parts of the arguments, wrote
Lean proofs and helped draft the manuscript. OpenAI Codex prepared the
Lean 4.37.0 module port and audit interfaces, developed the sharper local
bound and its formalization, and ran the checks. Claude also examined
the new argument independently.

The formal checks verify the six statements as written in Lean, relative to
their definitions and the permitted axioms. They do not establish novelty,
historical priority or full correspondence with the informal problems.
Independent mathematical review and reproduction are welcome.

### About the cover

The three loops evoke the cyclic permutation of the roots of the Perrin cubic. The engraving is an illustration, not a mathematical diagram. It was generated with OpenAI’s image tool for this edition.

## Licence

The Lean code and accompanying repository files are licensed under
[Apache-2.0](LICENSE). Both manuscript PDFs are licensed separately under
[CC BY-NC 4.0](https://creativecommons.org/licenses/by-nc/4.0/).
The English edition is the reference text. Neither licence covers UNICO/NOUS.
Cited works and dependencies retain their respective licences.
Please cite the manuscript and identify the version of the code used.
