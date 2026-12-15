# A singleton bound for Walsh coefficients of downsets

## Original statement

For the indicator of a downset, the absolute Walsh coefficient at a nonempty set is bounded by the singleton coefficient at every point in that set.

## Source or original work

Peter Frankl and Jian Wang establish this result or give its application in the fixed edition.

## Definitions and assumptions

The ground set is the labeled finite set of the indicated size. A family consists of distinct subsets. Degrees count family members containing the point. Choices of members allow repetition.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

The Minimum Degree of Four-wise Union Families

https://arxiv.org/pdf/2612.09658v1

File SHA-256: 8ea0b08f718add929d01346db26b05f2f97e18e9dbec32cada4c351dac46649c

Section 3, Fact 3.3 pointwise inequality, page 4

Fact 3.3 . Let $f$ be the indicator of a complex $\mathcal{F}\subseteq 2^{[n]}$ . For every $\varnothing\neq S\subseteq[n]$ and every $i\in S$ , $|\widehat{f}(S)|\leq\widehat{f}(\{i\})$ . In particular, $\max_{\varnothing\neq S\subseteq[n]}|\widehat{f}(S)|=\max_{i\in[n]}\widehat{f}(\{i\}).$ (3.1)
