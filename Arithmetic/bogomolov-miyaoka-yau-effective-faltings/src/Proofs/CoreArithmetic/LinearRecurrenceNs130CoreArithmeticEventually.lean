import Proofs.MatrixLinear.LinearRecurrenceNs130NcardEventually

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs130
open Genus

variable {A : Subalgebra ℂ ℂ⸨X⸩} {γ k d : ℕ} {φ f : A} {b : Fin k → A} {u : Plane k d}

theorem core_arithmetic_eventually_lem_96 (hF : IsSeparableNatDegEventuallyPred) {B : Subalgebra ℂ ℂ⸨X⸩} {γ' : ℕ} (i : A ≤ B) (hA : CoreArithmeticEchelonNs A γ)
    (hB : CoreArithmeticEchelonNs B γ') (hk : 0 < k) (hφ : CoreArithmeticEchelonNs2 k φ.1) (hf : CoreArithmeticEchelonNs2 (k + 1) f.1) (h : Fin k → A) :
    ∀ᶠ T in cofinite, matrixMatrixDef_4 (Subalgebra.inclusion i φ) (fun a => Subalgebra.inclusion i (h a)) T = matrixMatrixDef_4 φ h T := by
  obtain ⟨-, ⟨c, hc, -⟩, -, hu⟩ := hF A γ k φ f hA hk hφ hf
  obtain ⟨-, -, -, hu'⟩ := hF B γ' k (Subalgebra.inclusion i φ) (Subalgebra.inclusion i f) hB hk hφ hf
  have hc' : coeff_tot_deg_le_of_abs_lem c (Subalgebra.inclusion i φ) (Subalgebra.inclusion i f) = 0 :=
    Subtype.ext ((core_arithmetic_prop_of_sum_lem_122 c _ _).trans ((core_arithmetic_prop_of_sum_lem_122 c φ f).symm.trans (congrArg Subtype.val hc)))
  obtain ⟨hsep, hT⟩ := hu 0 (c, Fin.elim0) hc
  refine hsep.mono fun T hs => ?_
  have h₁ := (hT T).2.2 hs
  have h₂ := ((hu' 0 (c, Fin.elim0) hc').2 T).2.2 hs
  have hr : BijOn (fun w : B →ₐ[ℂ] ℂ => w.comp (Subalgebra.inclusion i)) (matrix_linear_nonempty_lem_12 (Subalgebra.inclusion i φ) T)
      (matrix_linear_nonempty_lem_12 φ T) := by
    refine ⟨fun _ hw => hw, fun w hw w' hw' e => h₂.injOn hw hw' (DFunLike.congr_fun e f), fun x hx => ?_⟩
    obtain ⟨w, hw, e⟩ := h₂.surjOn (h₁.mapsTo hx)
    exact ⟨w, hw, h₁.injOn hw hx e⟩
  unfold matrixMatrixDef_4
  congr 1
  ext a a'
  exact finsum_mem_eq_of_bijOn _ hr fun _ _ => rfl

end Arithmetic2.MilnorWood.LinearRecurrenceNs130
