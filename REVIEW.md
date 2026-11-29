# Review Guide

This repo is for Lean-based software development, where the goal is to write software with machine checkable behavior and properties. Take the following rule into consideration in the review.

## Implementation Layer

`LeanSwe/` is a clean implementation layer that almost 100% consists of executable code. Anything that does not belong to the final executable software should be removed from this directory, including tests, hooks, scripts, and proofs. The only allowed exception so far is tiny private Lean helpers needed by a runtime `def`.

## Behavior Model

Some packages can choose to define a "behavior model", which captures the entire behavior contract that the user cares about. A behavior model is allowed to only capture a subset of exposed functions. The meaning of the behavior model is that, if we replace the implementation of the covered functions by any other set of functions that provides the same behavior contract, any legit user of this software should still get the same correct behavior. There are two common failure modes you need to detect and report (as important issues):
- Too weak: If the behavior model only captures part of what the user cares about when using this package, the model is too weak and needs to be refined.
- Too detailed: The behavior model should be purely logical. If the behavior model starts to cover implementation details like specific encoding, that's an issue to flag. To see this more clearly, imagine that a different team wants to implement the same functionality with the same user interface, but they choose a different way to implement. The logical behavior contract should allow that implementation to also pass, otherwise the model is problematic.

For any callable interface that encloses real-world interaction (i.e. impure functions), a behavior model is mandatory to cover that function, and it needs to be fuzz tested against real executions. For pure functions with no side-effect input or output, behavior model is optional, and is only appropriate if the behavior model is much easier to reason about than the implementation itself (i.e. the behavior model successfully hides big implementation details behind small logical interface).

## Lean Honesty

No custom `axiom`, `sorry`, `native_decide`, `@[implemented_by]`, or `@[csimp]`.

## Script Conciseness

`scripts/` is the infra for fuzz tests, static checking, etc. It should be strictly package-independent and should be very small. If a file in this folder does not have a clean logical functionality, or if it's much larger than the logical functionality it achieves, that's an issue to flag (a typical example is to use many patches on corner cases).
