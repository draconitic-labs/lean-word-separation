# A superpolylogarithmic gap in binary word separation

How many states does a machine need to accept exactly one of two words? At every sufficiently large length, there are two binary words for which a deterministic machine needs more states than a nondeterministic one by a factor that exceeds every fixed power of the logarithm of their length. Both words have the same number of each bit.

[Read the five-page proof](word-gap.pdf) · [Inspect the finite theorem](Gap.lean#L72-L97) · [See what it certifies](Gap.lean#L40-L45)

## The bound

Write $H(L)$ for the maximum ratio of deterministic to nondeterministic state counts over pairs of distinct binary words of length $L$. The argument gives an absolute $c>0$ such that

$$
H(L) \ge \exp\!\left(c(\log L / \log\log L)^{1/4}\right)
$$

for all sufficiently large $L$. The same lower bound holds for the maximum cost ratio of reading forward to reading backward with deterministic machines. The exact growth rate remains open.

**Prior work.** [Separating words before and after reversal](https://github.com/alext512/word-separation-notes/blob/v1.0.0/Separating-words-before-and-after-reversal.pdf), released on 19 December 2026, already obtains the same length threshold with a smaller reverse reader. It also gives a stronger asymptotic bound using the 17 December revision of the permutation identity estimate. This repository records an independent derivation and formalization. We learned of the earlier note after publishing this proof.

The question is [Shallit's problem 4](https://cs.uwaterloo.ca/~shallit/Talks/bc4.pdf#page=24). We replace the enumeration of machines in [Nicol's reversal construction](https://arxiv.org/abs/2608.30928) with a greedy covering argument. A single list of tests handles every transition table and every pair of starting states. The proof here uses the common-return construction and positive permutation identity bound of [Xu and Regan, version 1](https://arxiv.org/abs/2612.21244v1).

## What Lean checks

The theorem `Gap.gap` gives an explicit finite reduction. For $N^2<2^k$ and $k>0$ it constructs a pair at every length past a stated threshold. The two words agree from every starting state of every deterministic table on $N$ states. A deterministic reader with $4(k+4)$ states distinguishes their reversals. Reversing the transitions gives a nondeterministic separator of that size.

The theorem takes two mathematical inputs.

- [ShortLaw](Gap/Law.lean) bounds the length of a positive permutation identity.
- [ReturnBound](Gap/Construction.lean) bounds the length of a common return over a list of auxiliary words.

These are hypotheses in Lean. The [paper](word-gap.pdf#page=3) gives the adaptation to multiple designated letters. The asymptotic estimates and cited theorems are outside the Lean proof.

## Reproduce the verification

The project pins Lean and Mathlib to 4.36.0. Run these commands from the repository root.

```sh
lake exe cache get
lake build Gap
lake env lean Check.lean
lake env leanchecker --fresh Gap
```

The axiom check for `Gap.gap` reports only `propext`, `Classical.choice` and `Quot.sound`. To typeset the [paper source](word-gap.tex), run `pdflatex word-gap.tex` twice.

| File | Argument |
| --- | --- |
| [Cover](Gap/Cover.lean) | Greedy halving for history-dependent tests |
| [Packets](Gap/Packets.lean) and [Diagonal](Gap/Diagonal.lean) | One short list of edits witnesses agreement on every ordered pair |
| [Law](Gap/Law.lean) | Cancel a common suffix and extend permutations from an invariant subset |
| [Reader](Gap/Reader.lean) | Test the chosen bit from the right and retain the first successful tag |
| [Construction](Gap/Construction.lean) | Transfer injectivity from individual edits to marked blocks |
| [Binary](Gap/Binary.lean) and [Gap](Gap.lean) | Decode bits, equalize counts, pad to the requested length and reverse transitions |
