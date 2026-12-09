# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Fokkink–Rust’s three-letter substitution question for 2-Splythoff Nim

## Original statement

    List the nonzero $P$-positions of $2$-Splythoff Nim as $(A_n,B_n)_{n\ge 0}$, with $A_n\le B_n$ and $A_n$ strictly increasing. For each $n\ge 0$, form the step $d_n=(A_{n+1}-A_n,B_{n+1}-B_n)\in\mathbb{Z}^2$. Can the steps be encoded by a word $w=w_0w_1w_2\cdots$ over $\{0,1,2\}$ using a distinct step for each letter, with all three letters occurring, so that
    $$w=\sigma(w_0)\sigma(w_1)\sigma(w_2)\cdots$$
    for some substitution $\sigma$? Each letter must be sent to a nonempty finite word over $\{0,1,2\}$, and at least one image must have length greater than $1$.

## Source or original work

    Robbert Fokkink and Dan Rust, A Modification of Wythoff Nim, arXiv:1904.08339v2 (2019). §10, printed pp. 18–19, Question and Table 9.

## Definitions and assumptions

    Pile sizes are nonnegative integers. On each turn the player may remove a positive number of counters from one pile, or remove $x$ and $y$ counters from the two piles respectively, with $x,y>0$ and $|x-y|<2$. Each removal must fit within its pile. If this second kind of move empties a pile and leaves enough counters in the other pile, the same move may split the remainder into two positive piles. The order of the piles is immaterial. Play is normal, so a player with no legal move loses. A $P$-position is losing for the player to move under optimal play. In the step sequence the first comparison is between the first two nonzero $P$-positions.
