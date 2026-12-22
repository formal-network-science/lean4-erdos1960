# Credits

How this formalization was made, from the run log and the session transcripts.

## Who

- Author and maintainer: The-Anh Vu-Le, who asked for the formalization of the paper and for its
  publication, and provided the article of Łuczak (1991).
- Formalization: Claude Code 2.1.354, in the VS Code extension, with the model Claude Opus 5.6
  (`claude-opus-5-6`) for the main session and the sub-agents, in one session.
- Procedure: the [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill,
  version 4.8.2.
- Review: no person has reviewed the proofs. Sub-agents independent of the writers (Claude Opus 5.6)
  checked the statements, the proofs, the findings of the report and its account of the literature.

## First formalization (2026-12-21 and 22)

How it was made:

- The main session read the scans of the paper, wrote the inventory of its claims, and compared the printed
  asymptotic values with exact finite formulas and with simulations of the graph at `N = n/2`. This showed
  that Theorems 2b, 7d and 8a and several constants are false as printed.
- It wrote the definitions, the statements and the Challenge. Three sub-agents checked them against the
  scans, each a part of the paper, before the proofs began.
- Sub-agents proved the results in parallel, each a section or a theory: the evolution and Theorem 10, the
  moments and the Poisson limits, the counting of trees, Theorem 2b, Sections 1, 4, 6, 7 and 9, the numbers
  of cycles, the exploration of a component, the constructions of Section 8, and planar graphs. The main
  session proved Lemma 1 and the exact moments, integrated the parts and compared every statement with the
  checked one.
- Independent sub-agents read the proofs against the scans, and one recomputed the list of errors. They
  found proofs that left the paper's argument without need, among them those of Theorem 2b, (6.2) and
  Theorem 8b. Sub-agents rewrote these along the paper's lines, and other reviewers read the new versions.
- A sub-agent searched the literature for corrections of the paper and for later results on its statements.
- The main session removed the hypotheses that no proof uses, ran the audit of the axioms, the route
  check, Comparator and the kernel checker con-ron, and wrote the documents. Independent sub-agents
  checked the report against the scans and its account of the literature against the sources.

Figures, from the start, 2026-12-21 21:19 (UTC−08:00), to the commit that completes [`REPORT.md`](REPORT.md),
2026-12-22 00:19 (UTC−08:00), from the session transcripts:

- elapsed time: 3.0 h;
- sub-agents: 32, at most 15 running at once, 10.8 h of work in all;
- sub-agents: 2,468 tool calls; tokens: 4.13M output, 13.15M input, 281M cache reads;
- main session: 722 tool calls; tokens: 0.91M output, 3.57M input, 89M cache reads;
- model calls: `claude-opus-5-6`, 399 by the main session and 1426 by the sub-agents.

## The package GraphEnumeration (2026-12-22)

The maintainer asked for a package of the general theory that other formalizations can use.

How it was made:

- The main session made the enumeration of labelled forests, trees and connected graphs with one cycle, the
  tree function and the normal approximation of the Poisson distribution into the package
  [GraphEnumeration](https://github.com/vltanh/lean4-graph-enumeration), which this repository requires.
- An independent sub-agent read the package's statements, its attributions and its account of other
  formalizations against the sources, and tested the numbers of the graphs by enumeration.
- The main session ran the audit of the axioms, the route check and Comparator on this repository with the
  package.

Figures, from 08:36 to 08:59 (UTC−08:00), from the session transcripts:

- elapsed time: 0.4 h;
- sub-agents: 1, 0.1 h of work, 67 tool calls; tokens: 0.05M output, 0.31M input, 5M cache reads;
- main session: 90 tool calls; tokens: 0.10M output, 0.43M input, 15M cache reads;
- model calls: `claude-opus-5-6`, 61 by the main session and 25 by the sub-agent.
