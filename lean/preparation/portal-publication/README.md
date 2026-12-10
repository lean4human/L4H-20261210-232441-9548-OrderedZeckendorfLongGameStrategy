# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The ordered Zeckendorf Long Game Strategy attains maximum length

## Original statement

    Prove that the Long Game Strategy attains the maximum possible number of moves in the two-player ordered Zeckendorf game for every positive integer $n$.
    
    More precisely, from a list of $n$ copies of $F_1$, there exists a complete play following the Long Game Strategy. For **every** such complete strategy play $g$, with any sequence of switches allowed by the strategy, and **every** complete legal play $h$ from the same start, prove
    $$
    \ell(h)\leq \ell(g),
    $$
    where $\ell$ counts actual moves. A play of length zero is complete when the starting state is terminal.

## Source or original work

    Ivan Bortnovskyi, Michael Lucas, Steven J. Miller, Iana Vranesko, Ren Watson, and Cameron White, The Ordered Zeckendorf Game, arXiv:2508.20222v2 (2026). Conjecture 1.7 (p. 4), interpreted with Definitions 1.2 (p. 3) and 1.6 (p. 4).

## Definitions and assumptions

    Let $F_1=1$, $F_2=2$ and $F_{i+2}=F_{i+1}+F_i$ for $i\geq 1$. A state is an ordered list of these Fibonacci numbers. Each move replaces the indicated adjacent pair in place and leaves the surrounding entries in their original order. The five legal moves are
    
    1. Merge $(F_i,F_{i+1})\to F_{i+2}$ for $i\geq 1$.
    2. Merge ones $(F_1,F_1)\to F_2$.
    3. Split $(F_i,F_i)\to(F_{i-2},F_{i+1})$ for $i>2$.
    4. Split twos $(F_2,F_2)\to(F_1,F_3)$.
    5. Switch $(F_i,F_j)\to(F_j,F_i)$ for $i>j$.
    
    A state is terminal when it has no legal move. A complete play is a finite sequence of legal moves ending at a terminal state. At each turn the Long Game Strategy takes a move from the first available class in this order:
    
    1. Any switch.
    2. Merge ones at the leftmost eligible position.
    3. Split at the rightmost eligible position, counting both kinds of split together.
    4. Merge at the leftmost eligible position.
    
    The strategy checks priorities again after every individual move.
