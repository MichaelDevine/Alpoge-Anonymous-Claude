import Proofs.Convex.ConvexMatrixDet2
import Proofs.Matrix.MatrixDetSubmodule49
import Proofs.Matrix.MatrixDetTrace
set_option autoImplicit false

noncomputable section
namespace aux_sym_2832.AuxNs1054
open Matrix Complex aux_sym_9078
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem aux_eq_lem_16008 : aux_sym_9930 (aux_sym_8258 g r) = aux_sym_10858 g r := Set.ext fun T => and_congr_right' (by rw [aux_eq_lem_14866])
theorem aux_eq_lem_8328 (T : aux_sym_3628 (g + r)) : aux_sym_7649 T = aux_sym_53 (aux_sym_8258 g r * (aux_sym_8258 g r)ᵀ) T :=
  aux_lem_2735 T _ (fun _ i => by simp) fun _ j => by simp [low]
theorem aux_eq_lem_15017 (𝔨 : Lie (g + r)) (T : aux_sym_3628 (g + r)) : {T' ∈ aux_sym_9930 (aux_sym_8258 g r) | -I • aux_sym_8744 T' - -I • aux_sym_8744 T ∈ aux_sym_251 𝔨} = aux_sym_2832.aux_sym_179 𝔨 T := by
  rw [aux_eq_lem_16008]
  exact Set.ext fun T' => and_congr_right' (by rw [← smul_sub, Submodule.smul_mem_iff _ (neg_ne_zero.2 I_ne_zero)]; rfl)

theorem aux_lem_32584 (aux_sym_6523 : aux_sym_10416) (aux_sym_3185 : auxDef_11251) (aux_sym_8362 : finrankComplexIInfDef) : auxDef_12317 := by
  intro g r 𝔩 T h
  have e : ∀ (𝔨 : Lie (g + r)) T, aux_sym_5617 𝔨 T = (aux_sym_251 𝔨).map (ev T) := aux_eq_lem_16546
  have m : ∀ 𝔨 : Lie (g + r), aux_sym_2832.aux_sym_5355 𝔨 T = Module.finrank ℂ ((aux_sym_251 𝔨).map (ev T)) := fun 𝔨 =>
    congrArg (fun U : Submodule ℂ (aux_sym_3628 (g + r)) => Module.finrank ℂ U) (aux_eq_lem_16546 𝔨 T)
  obtain ⟨D, Φ, Ξ, a, b, c, d, f, s⟩ := aux_sym_7565 aux_sym_6523 aux_eq_lem_13485 complex_eq_lem_51 aux_sym_5475.aux_lem_19748 aux_sym_5475.aux_lem_31045 (H := fun T => -I • aux_sym_8744 T)
    (fun T t => by
      have := (aux_sym_3185 g r T (aux_eq_lem_16008.le t)).1
      rw [← aux_eq_lem_8328]
      exact ⟨this.isUnit, aux_lem_26548 this⟩) (aux_eq_lem_16008.ge h.1) (aux_sym_1573 h.2.2) (aux_lem_26420 (fun A a => (h.2.1 A a).1) h.1.1) (m 𝔩)
  rw [aux_eq_lem_15017] at a
  rw [← aux_eq_lem_8328] at d
  refine ⟨D, Φ, Ξ, a, b, c, d, by simpa only [e] using f, fun 𝔨 k => (s _ (aux_sym_1573 k.2.2)).imp fun U u => ?_⟩
  have i := (aux_sym_8362 g r).1 {𝔩, 𝔨}
  rw [sInf_pair, iInf_pair] at i
  rw [m (𝔩 ⊓ 𝔨), e 𝔨, ← aux_eq_lem_15017 𝔨, show aux_sym_251 (𝔩 ⊓ 𝔨) = aux_sym_251 𝔩 ⊓ aux_sym_251 𝔨 from i]
  exact u

end aux_sym_2832.AuxNs1054
