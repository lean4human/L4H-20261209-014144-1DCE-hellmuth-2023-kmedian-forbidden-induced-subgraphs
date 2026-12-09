# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Hellmuth and Thekkumpadan Puthiyaveedu’s Problem 1 on induced subgraphs of non-median k-median graphs

## Original statement

    Does every $k$-median graph that is not a median graph contain an induced copy of $Q_3^-$ or $K_{2,3}$? Here $Q_3^-$ is the graph obtained by deleting one vertex and its incident edges from the 3-dimensional cube $Q_3$. The graph $K_{2,3}$ is complete bipartite with parts of sizes two and three.

## Source or original work

    Marc Hellmuth and Sandhya Thekkumpadan Puthiyaveedu, On a generalization of median graphs: k-median graphs, arXiv:2304.06453v1 (13 April 2023). §4, Problem 1, printed and PDF p. 10. Definition 3.1 gives the medico and $k$-median conditions. Yan, Xie, Huang and Xu give the affirmative answer in Theorem 1.2 of arXiv:2612.06800v1.

## Definitions and assumptions

    All graphs are finite, simple, undirected and connected, and $k$ is an arbitrary positive integer. A median of a triple $x,y,z$ is a vertex lying on a shortest path between each of the three pairs. A vertex $\mu$ is a medico if for every pair $x,y$ the triple $\mu,x,y$ has exactly one median. A $k$-median graph has at least $k$ distinct medico vertices. A median graph has a unique median for every triple.
    
    The vertices of $Q_3$ are the binary triples, and two triples are adjacent exactly when they differ in one coordinate. For an induced copy, the injective map into the ambient graph preserves adjacency and nonadjacency.
