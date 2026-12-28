-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Packing.Companion.Signed
public import Packing.Companion.Comparison
public import Packing.Direct
public import Packing.ChordBound
public import Packing.ProductResult

@[expose] public section
namespace Packing
namespace Companion

theorem count : Stability.H81 := lower strict

theorem comparison : ProductLimit.Means32 := means heat

theorem first {d : ℕ} (hd : 2 ≤ d) : First d :=
  theorem_2_1 hd (orderOne heat (by omega))

theorem fourth {d : ℕ} (hd : 2 ≤ d) : Fourth d :=
  chord_estimates hd (orderOne heat (by omega))

theorem fifth : Product.Bound := theorem_5_1 (berezin heat)

end Companion
end Packing
