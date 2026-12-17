import Mathlib

namespace AuxNs288.aux_sym_9369.aux_sym_318

open NumberField NumberField.InfinitePlace NumberField.mixedEmbedding Complex MeasureTheory

open scoped Classical

variable (K : Type*) [Field K] [NumberField K]

noncomputable def aux_sym_71 (x y : mixedSpace K) : ℝ :=
  ∑ v, x.1 v * y.1 v + ∑ w, 2 * (x.2 w * y.2 w).re

noncomputable def aux_sym_3533 (A : Finset {v : InfinitePlace K // v.IsReal}) (y : InfinitePlace K → ℝ)
    (z : mixedSpace K) : ℂ :=
  (∏ v ∈ A, ((z.1 v : ℝ) : ℂ)) *
    exp (-((Real.pi * (∑ v, y v.1 * z.1 v ^ 2 + ∑ w, 2 * y w.1 * ‖z.2 w‖ ^ 2) : ℝ) : ℂ))

noncomputable def integralComplexExpDef (g : mixedSpace K → ℂ) (b : mixedSpace K) : ℂ :=
  ∫ z, g z * exp (-((2 * Real.pi * aux_sym_71 K z b : ℝ) : ℂ) * I)

end AuxNs288.aux_sym_9369.aux_sym_318
