# Separating binary words with an almost minimal reverse reader

How much easier can two words be to distinguish if you read from the right? For every sufficiently large $n$, some pair defeats every deterministic machine with $n$ states when read from the left. When read from the right, it takes only

$$
\log_2 n+O\left(\frac{\log n}{\log\log n}\right)
$$

states. The leading constant is optimal. If $q$ states suffice in reverse, tracking subsets gives a forward machine with at most $2^q$ states.

[Read the six-page proof](near-reversal.pdf) · [See the finite theorem](Gap/Near.lean#L120) · [See the unconditional bound](Gap/Parameters.lean#L94) · [Inspect the definition of separation](Gap/Near.lean#L82-L87)

## Word lengths

Let $h_S(n)$ be the shortest common length of two distinct binary words that agree under every substitution of permutations of $n$ points. The construction works for every length $L \ge h_S(n)\exp(C\log^2 n)$ with an absolute constant $C$. Both words have the same number of each bit. Their forward actions agree from every start on every deterministic table with $n$ states.

[Separating words before and after reversal](https://github.com/alext512/word-separation-notes/blob/v1.0.0/Separating-words-before-and-after-reversal.pdf) obtains the same length threshold with a leading constant of two. [Two small NFAs and the cost of deterministic separation](https://github.com/alext512/word-separation-notes/blob/main/Two-small-NFAs-and-the-cost-of-deterministic-separation.pdf), Proposition 3, already gives $\lceil\log_2 n\rceil+3$ for two nondeterministic decisions sharing a table and a start. The extra requirement here is **deterministic reading in reverse**.

The key is a message that begins with a bit vector. Its second part changes which input position each output bit copies. Two forward runs update separately, so their final states cannot always determine this reindexed vector. The proof picks a single short list of tests that catches every table and pair of starting states. A binary machine with just one temporary state implements the reverse reader.

## What Lean checks

| Result | Scope |
| --- | --- |
| [Separate updates](Gap/Reindex.lean#L118) | A counting argument and the Sauer–Shelah lemma force a collision on different answers. |
| [Simultaneous tests](Gap/Probe.lean) | The number of tests has an explicit bound. |
| [Marked blocks](Gap/Pass.lean) | Every edited block is silent in reverse. A forward collision on a marked block would force one on an edit. |
| [Binary simulation](Gap/Generator.lean#L201) | Two letters and one extra state implement every map on a finite set with at least four elements. |
| [Shorter length threshold](Gap/Near.lean#L120) | `Gap.Near.gap` takes [a permutation identity](Gap/Law.lean) and [a common return bound](Gap/Pass.lean#L99) as explicit inputs. |
| [Elementary threshold](Gap/Elementary.lean#L196) | `Gap.Near.elementary` proves both inputs, with a longer return and a factorial permutation identity. |
| [Parameters and lower bound](Gap/Parameters.lean#L94) | `Gap.Near.explicit_gap` checks the parameters for $m=\lceil\log_2 n\rceil\ge 4^8$. The reverse state count is $m+\lfloor m/\lfloor\log_4 m\rfloor\rfloor+6$. The theorem `Gap.Near.optimal` proves $2^q>n$. |

The elementary threshold is $\exp(O(n\log n))$. The shorter one uses [Lemma 14.1 of the December 17 research draft](https://github.com/chen1088/separating-words-polylog-lower-bound/blob/aa63b2417400c90ba5b627e133247c066fdc3dd1/revision/superpolylogarithmic_lower_bound.tex#L2523-L2638). The draft's estimates and the asymptotic calculations are outside Lean.

## Reproduce the verification

The project pins Lean and Mathlib to 4.36.0. Run these commands from the repository root.

```sh
lake exe cache get
lake build Gap
lake env lean Check.lean
lake env leanchecker --fresh Gap
```

The axiom checks report only `propext`, `Classical.choice` and `Quot.sound`. To typeset the [paper source](near-reversal.tex), run `pdflatex near-reversal.tex` twice.

## Earlier construction

The [earlier proof](word-gap.pdf) and [its formalization](Gap.lean#L77) give an independent construction for [Shallit's problem 4](https://cs.uwaterloo.ca/~shallit/Talks/bc4.pdf#page=24). The reversal note of December 19 already achieved that bound with a smaller reader. The six-page paper above gives the improved deterministic reversal bound.
