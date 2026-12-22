# Erdős, Rényi 1960, in Lean

A Lean 4 formalization, in progress, of Erdős, Rényi (1960), "On the evolution of random graphs", <https://static.renyi.hu/~p_erdos/1960-10.pdf>.

This paper belongs to the hub [lean4-netsci-random-graphs](https://github.com/formal-network-science/lean4-netsci-random-graphs) (Random graphs), in the collection rooted at
[lean4-netsci](https://github.com/formal-network-science/lean4-netsci).

This page is rewritten when the formalization is done.

## Building

```sh
lake exe cache get
lake build
```

Lean and Mathlib `v4.37.0-rc1` ([`lean-toolchain`](lean-toolchain),
[`lake-manifest.json`](lake-manifest.json)).

## License

Apache-2.0: [LICENSE](LICENSE).
