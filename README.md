# Erdős Problem 1114: Rolle Separation of Derivative Zeros

Machine-checked Lean 4 / Mathlib formalization of the Rolle's theorem root-separation result for [Erdős Problem 1114](https://www.erdosproblems.com/1114), structured for verification by the [Palomar Registry](https://palomar-registry.org).

## Theorem Formalized

The statement matches `FormalConjectures/ErdosProblems/1114.lean` in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/fd5737c67684dc91279cdb2d54f7627e5e924b3c/FormalConjectures/ErdosProblems/1114.lean) (pinned commit `fd5737c67684dc91279cdb2d54f7627e5e924b3c`) verbatim, using only Mathlib imports:

- **`Erdos1114.erdos_1114.variants.rolle`**:
  For any real polynomial $f \in \mathbb{R}[X]$ of degree $N + 1$ whose $N + 1$ zeros are the arithmetic progression $a + jd$ ($0 \le j \le N$, $d > 0$), each open interval $(a + kd, a + (k + 1)d)$ ($0 \le k < N$) contains a unique zero of $f'$, and every zero of $f'$ lies in one of these $N$ intervals.

### Proof Overview

1. Since $\deg(f) = N + 1$ over the characteristic-zero field $\mathbb{R}$, the leading coefficient of $f$ is nonzero and $(N + 1) \cdot \mathrm{coeff}(f, N + 1) \neq 0$, so $f' \neq 0$ and $\deg(f') \le N$.
2. For each $0 \le k < N$, $f$ is continuous on $[a + kd, a + (k + 1)d]$, differentiable on $(a + kd, a + (k + 1)d)$, and vanishes at both endpoints. By Rolle's theorem (`exists_hasDerivAt_eq_zero`), there exists $r_k \in (a + kd, a + (k + 1)d)$ with $f'(r_k) = 0$.
3. Because $d > 0$, the open intervals $(a + kd, a + (k + 1)d)$ are pairwise disjoint, so $k \mapsto r_k$ is injective and its image $S = \{r_0, \dots, r_{N-1}\}$ has cardinality $N$.
4. Every element of $S$ is a root of the nonzero polynomial $f'$, so $S \subseteq \mathrm{roots}(f').\mathrm{toFinset}$, whose cardinality is at most $\deg(f') \le N$. Hence $S = \mathrm{roots}(f').\mathrm{toFinset}$.
5. Equality of finsets immediately yields both claims: every zero of $f'$ equals some $r_k \in (a + kd, a + (k + 1)d)$, and disjointness of the intervals forces $r_k$ to be the unique zero of $f'$ in $(a + kd, a + (k + 1)d)$.

## Repository Layout

- `Challenge.lean` — Minimal Mathlib-only statement surface (with `sorry` placeholder).
- `Erdos1114.lean` — Complete proof of `Erdos1114.erdos_1114.variants.rolle`.
- `Solution.lean` — Thin re-export of `Erdos1114` for Palomar Comparator verification.
- `comparator.json` — Palomar Comparator configuration targeting `Erdos1114.erdos_1114.variants.rolle` under standard axioms (`propext`, `Quot.sound`, `Classical.choice`).
- `formalization.yaml` — `formalization.yaml` v0.4 metadata.

## Building

```bash
lake exe cache get
lake --wfail build Erdos1114
lake --wfail build Solution
lake build Challenge
```

## License

MIT License (see [LICENSE](LICENSE)). The verbatim upstream theorem statement `Erdos1114.erdos_1114.variants.rolle` originates from `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/1114.lean`, commit `fd5737c67684dc91279cdb2d54f7627e5e924b3c`, Apache-2.0).
