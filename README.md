# Erdős Problem 939 — Powerful sums

For each integer `r ≥ 6`, infinitely many sets of exactly `r − 2` distinct positive `r`-powerful integers have greatest common divisor one and an `r`-powerful sum. An integer is `r`-powerful if the `r`th power of every prime divisor also divides the integer. The finiteness assertion therefore fails already at `r = 6`, and examples exist at both `r = 7` and `r = 8`. The fifth result gives infinitely many positive coprime triples of 3-powerful integers satisfying `a + b = c`.

## Statements and proofs

[Challenge.lean](Challenge.lean) contains the three upstream definitions and the five theorem statements with deliberate `sorry` placeholders. [Solution.lean](Solution.lean) supplies the checked proofs by importing the [theorem module](Erdos939PowerfulSums.lean). [comparator.json](comparator.json) selects the five theorem names and sets `definition_names` to an empty list. Both sides include the definitions in full.

The [binomial proof](Erdos939PowerfulSums/Binomial.lean) expands the difference between `(X + Y)^r` and `(X − Y)^r`. It splits the term linear in `Y` into `⌊r/2⌋ − 2` pieces. The coefficients are smaller than `X`, so terms with different powers of `X` are distinct. Choosing the base of `X` congruent to one modulo `Y` gives coprimality. Increasing that base makes the sums unbounded.

The [triple proof](Erdos939PowerfulSums/Triples.lean) starts from Nitaj's solution `(919, −271, 73)` of `x³ + y³ = 1944z³`. Tangent doubling preserves the equation and coprimality while strictly increasing `|z|`. Moving negative terms across the equality gives a triple of positive 3-powerful integers. The coordinate `1944|z|³` makes this family unbounded.

## Sources and verification

The statements and definitions come from *Formal Conjectures*, revision `f606af160664c5a10952e9a957b100a1cd45bbeb`, under Apache-2.0. Erdős Problem 939 records Cambie's examples. Its discussion gives the binomial construction, credited in the upstream statement to GPT-5.5 Pro prompted by Liam Price. For the cubic example, see A. Nitaj, “On a conjecture of Erdős on 3-powerful numbers,” *Bulletin of the London Mathematical Society* (1995), 317–318. [Erdős Problem 939](https://www.erdosproblems.com/939) · [Problem discussion](https://www.erdosproblems.com/forum/thread/939)

Run `lake build` with the pinned Lean and Mathlib versions, then `lake env leanchecker Solution`. The byte-alignment check takes the path of a local Formal Conjectures checkout as its argument.

```sh
python3 scripts/check-upstream.py /path/to/formal-conjectures
```

## Development & Verification
- **Production:** Under human maintainer direction (`Eonwoo Yoo`), the AI coding agent (`Codex in Orca`) drafted the original Lean 4 proof modules and packaging from the cited mathematical sources and pinned upstream statements.
- **Self-assessment:** The maintainer (`Eonwoo Yoo`) audited statement and definition fidelity, Mathlib-only source originality, `0 sorry` outside `Challenge.lean`, standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and independent verification via `lake build`, `leanchecker`, and Palomar Comparator (Lean, NanoDa, and con-ron). No independent human domain-expert mathematical referee has reviewed the proof.
