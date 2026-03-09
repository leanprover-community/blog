---
author: 'Sebastian Englbrecht'
category: 'project announcement'
date: 2026-12-22 12:00:00+00:00
description: ''
has_math: true
link: ''
slug: physlib-announcement
tags: ''
title: Introducing Physlib
type: text
---

We introduce [Physlib](https://physlib.io), a community project to formalize physics in Lean 4.

<!-- TEASER_END -->

# Introduction

Mathlib has transformed what it means to have a verified library of mathematics. Thousands of definitions and theorems, from undergraduate analysis to modern algebraic geometry, are now available in a single, coherent, machine-checked repository. But if you open a physics textbook, you will quickly find yourself reaching for concepts and arguments that Mathlib does not cover. This is not because the mathematics is missing, but because the way physicists use and combine mathematics has its own distinct character.

Physics is full of rich mathematical structures, but the path from physical intuition to rigorous statement is often informal, inconsistent across sources and occasionally outright wrong. Conventions vary between textbooks. Signs get lost. Factors of $2\pi$ appear and disappear. The Standard Model of particle physics alone involves an intricate web of Lie groups, representation theory, differential geometry and functional analysis and much of it has not yet been written down in a fully precise, machine-checkable form.

[Physlib](https://github.com/leanprover-community/physlib) is an open-source Lean 4 library, hosted by the leanprover-community organization, whose goal is to change this. It aims to be a curated, reusable and searchable digital library of physics.

# What is Physlib?

Physlib is the result of the merger of two projects: PhysLean (formerly HepLean), which focused on formalizing high-energy physics and related areas and QuantumInfo, a library for quantum information theory. The two projects now live in the same repository, but remain two distinct build targets while work continues to integrate their conventions and share code more deeply.

The repository also contains **PhyslibAlpha**, a second tier for faster, lighter-reviewed development of physics digitalizations including large and AI-assisted contributions. Physlib is the curated core intended for long-term reuse and maintenance; PhyslibAlpha provides a route for work that is useful but not yet ready for the stricter review standards of the core library.

Physlib currently covers a broad range of physics, including:

- **Classical mechanics and electromagnetism**, including classical mechanics, units and gauge-theoretic structures.
- **Relativity**, including the Lorentz group, boosts, rotations, the Minkowski metric and spacetime constructions.
- **Quantum mechanics**, including the quantum harmonic oscillator, ladder operators and their algebraic relations.
- **Quantum field theory**, including Wick's theorem for bosonic and fermionic field operators and perturbative constructions.
- **Particle physics**, including Standard Model gauge and representation theory, Higgs constructions and anomaly-cancellation conditions.
- **Quantum information theory**, including quantum channels, entanglement and related concepts in the QuantumInfo build target.
- **Statistical mechanics, thermodynamics, condensed matter, optics, cosmology and classical field theory**, whose scope continues to grow.

To give a flavor of what formalized physics looks like in Lean, here is a simplified example: the canonical commutation relation $[a, a^\dagger] = 1$ for the quantum harmonic oscillator. Physlib formalizes the annihilation and creation operators and their commutation relations in [`QuantumHarmonicOscillator.lean`](https://github.com/leanprover-community/physlib/blob/master/PhyslibAlpha/QuantumMechanics/QuantumHarmonicOscillator.lean), building on Mathlib's algebra and analysis libraries.

The project has more than 165 contributors and has led to peer-reviewed publications on formalizing physics. It is, as far as we are aware, one of the most comprehensive efforts to formalize physics in an interactive theorem prover.

# Guiding Principles

Physlib is guided by a set of core values that shape how the library is developed:

- **Physics-based documentation.** Every definition and theorem should be traceable back to the physics it represents. We include informal descriptions, references to standard textbooks and context that helps physicists (not just Lean experts) navigate the library.
- **Specialized tactics and notation.** Where useful, we develop tactics and notation that mirror the conventions physicists use, lowering the barrier to entry.
- **Welcoming environment.** We aim to be accessible to newcomers, whether they come from physics, mathematics, or computer science.
- **Mainstream physics.** The focus is on widely accepted, textbook physics. We do not aim to formalize speculative or fringe theories.
- **Independence.** Physlib is a community project. It is not tied to any specific company or AI initiative, though it welcomes contributions enabled by such tools.
- **Flexibility on foundations.** Physics does not always fit neatly into one foundational framework. We remain pragmatic about how results are formalized, provided they are correct and useful.

# Long-term Vision

Beyond building a library, Physlib has several longer-term aspirations:

- **Making physics results easier to locate and reference.** A formalized library is a searchable, cross-referenced database. Physlib's current [search service](https://physlibsearch.net/) and [API documentation](https://physlib.io/docs/index.html) help users find definitions and theorems.
- **Verification of mathematical correctness.** Physics papers sometimes contain subtle mathematical errors, including sign mistakes, incorrect limits of integration, or unjustified exchanges of limits. A formalized library can serve as a reference against which such claims can be checked.
- **New approaches to teaching.** Formalized physics could offer students an interactive way to explore how physical results are derived, with every step verified.
- **Interface between theory and computation.** Formal definitions in Lean can, in principle, support extraction or integration with computational tools, bridging theoretical physics and numerical computation.
- **AI-assisted formalization.** Large language models and automated reasoning tools can help explore, test and develop formalizations. Physlib provides the structured, reviewed physics context that makes such work more reliable and allows it to be checked rather than trusted blindly.

# How to Contribute

One of the goals of Physlib is to make it easy for people with a range of backgrounds and skill levels to contribute. Here are some ways to get involved:

- **Write API maps.** You do not need to know Lean to explain an area of physics and connect it to existing Lean declarations.
- **Tackle a TODO item.** The website maintains [task lists](https://physlib.io/tasks) and [project ideas](https://physlib.io/project-ideas) at varying difficulty levels.
- **Formalize an area you care about.** If you have expertise in a particular area of physics, consider formalizing key results from that area.
- **Documentation and review.** Improving documentation and writing small, well-tested formalizations are valuable contributions. The contribution guides explain the review expectations for Physlib and PhyslibAlpha.
- **Agent-assisted exploration.** LLM and other AI tools can help prepare formalizations, API maps, documentation and proofs. AI-authored drafts belong primarily in **PhyslibAlpha**, where they receive a lighter, "one-look" review and can be improved before selected results move into the strictly curated core library.

Physlib is also experimenting with **Physlib Frontier**, a separate, community-built system for autoformalizing physics at larger scale. Through [Physlib Arena](https://arena.physlib.io/), people can propose physics questions, research directions, or papers. A writer agent then works on these goals and proposed changes are checked by deterministic tools and AI-assisted reviewers before entering the Frontier Gerrit repository. Frontier is an experimental lab project: it is distinct from Physlib and PhyslibAlpha and its code is not automatically part of the reviewed library.

To help you get started, we provide:

- The [Physlib getting-started guide](https://physlib.io/getting-started), with setup instructions and a first-contribution walkthrough.
- The [Physlib search service](https://physlibsearch.net/) for finding definitions and theorems.
- The [Lean Zulip](https://leanprover.zulipchat.com/#narrow/channel/479953-Physlib) **#Physlib** channel for discussion and questions.

# Get Involved

Physlib is still an active, growing project and there is an enormous amount of physics waiting to be formalized. Whether you are a physicist curious about formal methods, a Lean developer interested in physics, or a mathematician who wants to see the physical applications of the structures you are formalizing, we would love to have you join us.

- **Website**: [physlib.io](https://physlib.io)
- **GitHub**: [leanprover-community/physlib](https://github.com/leanprover-community/physlib)
- **Zulip**: [#Physlib](https://leanprover.zulipchat.com/#narrow/channel/479953-Physlib)
