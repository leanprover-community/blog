---
author: 'Marcelo Lynch (Mathlib Initiative)'
category: 'Announcements'
date: 2026-12-09 12:00:00+00:00
description: ''
has_math: false
comments: false
link: ''
slug: modernizing-the-mathlib-cache-infrastructure
tags: 'mathlib, cache, infrastructure'
title: 'Modernizing the mathlib cache infrastructure (we need your help!)'
type: text
---

> **TL;DR.**
> To reduce pressure on the mathlib caching infrastructure and avoid disruptions as we work on deprecating cache endpoints used by older mathlib versions, we ask that projects depending on mathlib follow these instructions:
>
> * Starting a new formalization project? Use the most recent Lean and mathlib versions you can!
> * On mathlib `v4.34.0` or later: no need to take action, although bumping to recent versions of the toolchain is always recommended.
> * On mathlib `v4.27.0` up to `v4.34.0-rc2`, set
>   `MATHLIB_CACHE_GET_URL=https://cache.mathlib.org/mathlib4` wherever you run
>   `lake exe cache get`.
> * For mathlib versions older than `v4.27.0`: please bump your version of mathlib.

<!-- TEASER_END -->

## Introduction
Mathlib is a large project, and compiling it from source can take a long time. For the benefit of its developers and downstream consumers,
mathlib's CI builds each version once, pushes it to a cache, and projects depending on mathlib download the result with:

```bash
lake exe cache get
```

so that `lake build` only compiles their own code. Almost every project that
consumes mathlib runs this step (and `lean-action` runs it in CI). The
[cache README](https://github.com/leanprover-community/mathlib4/blob/master/Cache/README.md)
has more details.

The cache tool and its storage were built when mathlib's consumers and
contributors were roughly the same people, running `cache get` by hand on
long-lived working trees. Today the consumer base is much larger than the
contributor base, and its traffic is increasingly "machine"-shaped: CI fleets
and evaluation or training environments that start many short-lived machines,
each of which downloads the whole cache again. On the old endpoint, traffic has grown about 30 times in a year,
doubling again since mid-November:

![Data served per day by the old cache endpoint, January 2025 to December 2026](/images/cache-old-endpoint-traffic.svg)

## Modernizing the infrastructure

Over the last year we have moved the publishing of the cached artifacts to new infrastructure (hosted at `https://cache.mathlib.org`):

* In `v4.27.0`, the cache tool gained `MATHLIB_CACHE_GET_URL`, which lets clients choose another URL instead of the default one (now considered legacy!).
* In `v4.34.0`, the cache tool started reading from `cache.mathlib.org` by default.
* In October 2026, mathlib's CI stopped uploading to the old endpoint, which now only serves older versions of the cache tool and is on its way to deprecation.

Projects depending on mathlib versions older than `v4.34.0` still run a cache client which
downloads straight from the old endpoint rather than from `cache.mathlib.org`.

As you can see from the graph above (which only plots the reads to the old endpoint), there is still a significant number of consumers of these old versions.

**However, the vast majority of the traffic is for versions that can switch today just by setting the `MATHLIB_CACHE_GET_URL` environment variable in their workloads.**

**To reduce pressure on the old endpoint and avoid disruptions as we work on deprecating it, we ask that projects depending on mathlib follow the instructions below.**

## Starting a new project? Use a recent version

If you are starting a new formalization effort, please build on a recent Lean and
mathlib rather than pinning an old release. Recent versions use the new cache
endpoint out of the box, and, more importantly, they make your results easier for
the community to verify.

Recent Lean toolchains
(for example `v4.36.0` or later) ship `lake check --paranoid`, which replays a
project through Lean's kernel and through every
[independent checker](https://lean-lang.org/doc/reference/latest/ValidatingProofs/)
that ships with Lean, so that anyone can verify your work (see the
[FRO roadmap](https://lean-lang.org/fro/roadmap/y4-1) and
[why this matters](https://leodemoura.github.io/blog/2026-8-1-postmortem-for-kernel-soundness-bug-14576/)).

## Already on an older version?
If bumping the mathlib version is not possible, in many cases you can still point your cache client to the new endpoint:

| Your mathlib version | What to do |
|---|---|
| `v4.34.0` or later | Nothing to do: you already use `cache.mathlib.org`. |
| `v4.27.0` up to `v4.34.0-rc2` | Set `MATHLIB_CACHE_GET_URL=https://cache.mathlib.org/mathlib4` (see below). |
| Older than `v4.27.0` | The variable is not available; please bump your version of mathlib. |

For example:

```bash
export MATHLIB_CACHE_GET_URL=https://cache.mathlib.org/mathlib4
lake exe cache get
```

- Please set this variable in the contexts where you run `lake exe cache get`: your shell, your CI
  workflow (`env:` in GitHub Actions), or your container image
  (`ENV MATHLIB_CACHE_GET_URL=...` in a Dockerfile).
- If you're using `lean-action`,
  update it to `v1.7.0` (`leanprover/lean-action@v1` already picks this version).

### A note for heavy users
If you run many machines or containers on the same mathlib version (CI fleets,
evaluation harnesses, training pipelines), please keep a local copy of the cache
instead of downloading it again on every machine:

- Fetch it once (in a single job, or when building your image) and share that copy
  with the others, through the image itself or a shared `MATHLIB_CACHE_DIR` (note that concurrent writes to the same cache directory are not supported).
- For larger setups, serve the cache from your own storage: copy the `.ltar` files
  from a cache directory into `<your-url>/f/` and point `MATHLIB_CACHE_GET_URL` at
  `<your-url>`. The
  [cache README](https://github.com/leanprover-community/mathlib4/blob/master/Cache/README.md#operating-an-external-cache)
  explains how.


## Retiring the old endpoint
We know that many projects depending on older versions of mathlib are not actively
maintained, and they still have value: we will make an effort to keep their cache
available. But we encourage projects that are active (and actively using the
cache) to move to the new infrastructure.

We would much rather projects switch on their own than be caught by surprise. If
significant traffic remains on the old endpoint, we may run a few short
brownouts: brief periods in which it stops answering, so that affected projects
notice in a controlled way. We will announce these on Zulip, referring back to
this post. If you follow the steps above, you won't be affected.

## Looking ahead
`lake exe cache` predates Lake having a build cache of its own, but today `lake cache` already exists! We want mathlib to use Lake's native cache, so that mathlib and its consumers fetch the pre-built artifacts in the standard way.

Work on this has already started and is [currently supported in experimental mode](https://github.com/leanprover-community/mathlib4/blob/master/Cache/README.md#lakes-cache). We expect to switch the `lake exe cache get` invocation to use the native `lake cache` behind the scenes by default in the coming months.

## Questions?
You can ask questions or leave feedback in the [#mathlib4](https://leanprover.zulipchat.com/#narrow/channel/287929-mathlib4) or [#ecosystem infrastructure](https://leanprover.zulipchat.com/#narrow/channel/536994-ecosystem-infrastructure) channels on the Lean community Zulip.
