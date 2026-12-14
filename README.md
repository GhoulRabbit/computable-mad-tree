# A computable tree whose computable paths form a maximal almost disjoint family

Zirun Nie · Qiuzhen College, Tsinghua University · Version 3 · 2026-12-15

[Version 2, 2026-12-12](https://github.com/GhoulRabbit/computable-mad-tree/tree/ca7481c852888c313083119224ef12152b1dfccc) · [Version 1, 2026-12-05](https://github.com/GhoulRabbit/computable-mad-tree/tree/a791c185e548d69bf3d34a2b4152b65991b90265)

[Article page](https://ghoulrabbit.github.io/computable-mad-tree/) · [Paper (PDF)](paper.pdf) · [TeX source](paper.tex) · [Citation file](CITATION.cff)

## Can all paths be almost disjoint while the computable paths are maximally almost disjoint among computable sets?

Yes. The computable paths can be exactly the isolated members of an effectively closed class (Π⁰₁ class). They meet every infinite computably enumerable set in the sense that some computable path has infinite intersection with it. The noncomputable degrees can be exactly the PA degrees or exactly the degrees of Martin-Löf random reals.

[André Nies, Tianyuan Workshop Problem 2.3 (2026)](https://arxiv.org/pdf/2608.26628#page=4) · [Logan McDonald, Question 5.3 (2026)](https://arxiv.org/pdf/2607.17512#page=44)

## How far can finite tests replace singleton tests?

For a family of sets A, a positive family of finite tests contains a nonempty test disjoint from each given finite union of members of A and each given finite error set, taken together. A path captures a sequence of such families if it contains infinitely many tests from each family, with all selected tests pairwise disjoint.

With almost disjointness required only on the computable trace, one tree handles every uniformly c.e. sequence of positive families. Two paths cover the natural numbers. With almost disjointness required on all paths, any prescribed effectively closed class of finite tests can be handled. For each tree in this second case, there is a computable positive sequence of successive finite blocks of which every finite union of paths contains only finitely many. Theorem 1.5 gives an arbitrarily small weighted support.

In both constructions every sequence of computable paths of infinite range computes the second Turing jump. Conversely, the second jump can list the whole trace.

## 可计算二叉树的全部路径能否两两几乎不交，同时使可计算路径构成无穷极大几乎不交族？

可以。第 3 版的定理 1.4 让整棵树的所有路径两两几乎不交。可计算路径恰好是孤立点。给定任何无限可枚举集，总有一条可计算路径与它有无穷交。

若把单点换成有限集合，要求整组收下，结果取决于量词顺序。只要求可计算路径两两几乎不交时，一棵树就能处理所有一致可枚举的正测试族序列。若所有路径都要两两几乎不交，先给任意一个只含有限集的有效闭类，就能造树处理其中的测试。先给树，则有一列可计算、前后分离的有限块逃过所有有限条路径的并。定理 1.3 至 1.5 的证明见正文。

## Verification

The ten Lean modules from version 2 prove the binary diagonal construction in Sections 7–9, including the computable-tree assertion, maximality against infinite c.e. sets and the two reductions for the spectrum. The general special-class result and the interpretation in terms of PA degrees are mathematical arguments in the paper. Theorems 1.3–1.5 and the listing result are proved in prose. The Python checks cover finite instances only.

[Main Lean declarations](lean/MadTree.lean) · [Lean sources and instructions](lean/) · [Build and axiom audit](lean/verification.txt)

Run `python check_finite.py` with Python 3.10 or later, without optimization. The [standard-library script](check_finite.py) checks the finite cover certificates, an example with separated blocks, dyadic code allocation, the elementary weight bound, and the issue-stage cutoff. Compare the counts with [the recorded output](finite-checks.txt).

PDF SHA-256: `0df457aa6eb3ca803b27656bae23e3668fc2f898943d2c7ba0898f60f5c35b6e`

## Citation

Zirun Nie, *A computable tree whose computable paths form a maximal almost disjoint family*, preprint, version 3, 2026. [Version 3](https://github.com/GhoulRabbit/computable-mad-tree/tree/v3.0).
