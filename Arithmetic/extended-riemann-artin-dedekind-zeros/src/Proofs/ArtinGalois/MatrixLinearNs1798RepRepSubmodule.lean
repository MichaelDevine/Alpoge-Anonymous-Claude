module

public import Proofs.ArtinGalois.MatrixLinearNs1798Rep
public import Proofs.MatrixLinear.MatrixLinearNs1798MatrixLinearEq

@[expose] public section

namespace ArtinDedekindLSeries.MatrixLinearNs1798

noncomputable section

namespace ArtinGaloisNs2034

def repRepSubmoduleDef {G X : Type*} [Group G] [AddCommGroup X] [Module ℂ X] (ρ : Representation ℂ G X)
    (Y : Submodule ℂ X) (hY : ∀ g, ∀ x ∈ Y, ρ g x ∈ Y) : Representation ℂ G Y where
  toFun g := (ρ g).restrict (hY g)
  map_one' := LinearMap.ext fun x => Subtype.ext (by simp)
  map_mul' g h := LinearMap.ext fun x => Subtype.ext (by simp [Module.End.mul_apply])

def repRepSubmoduleDef_2 {G Y : Type*} [Group G] [AddCommGroup Y] [Module ℂ Y] (σ : Representation ℂ G Y)
    (U : Submodule ℂ Y) (hU : ∀ g, U ≤ U.comap (σ g)) : Representation ℂ G (Y ⧸ U) where
  toFun g := U.mapQ U (σ g) (hU g)
  map_one' := Submodule.linearMap_qext _ (LinearMap.ext fun x => by simp)
  map_mul' g h := Submodule.linearMap_qext _ (LinearMap.ext fun x => by
    simp [Module.End.mul_apply])

end ArtinGaloisNs2034

open ArtinGaloisNs2034

theorem RepRepSubmoduleStruct {G : Type*} [Group G] [Fintype G] {X : Type} [AddCommGroup X]
    [Module ℂ X] [FiniteDimensional ℂ X] (ρ : Representation ℂ G X) (U Y : Submodule ℂ X)
    (hUY : U ≤ Y) (hU : ∀ g, ∀ x ∈ U, ρ g x ∈ U) (hY : ∀ g, ∀ x ∈ Y, ρ g x ∈ Y)
    (hinv : ∀ y ∈ Y, (∀ g, ρ g y = y) → y ∈ U) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (_ : FiniteDimensional ℂ W)
      (ρ' : Representation ℂ G W),
      (∀ g, ρ'.character g = IsSubmoduleMemPred12 Y (ρ g) - IsSubmoduleMemPred12 U (ρ g)) ∧
        Module.finrank ℂ ρ'.invariants = 0 := by
  classical
  set σ := repRepSubmoduleDef ρ Y hY with hσ
  set U' : Submodule ℂ Y := U.comap Y.subtype with hU'
  have h_step_hyp_23708 : ∀ g, U' ≤ U'.comap (σ g) := fun g x hx => hU g x.1 hx
  refine ⟨Y ⧸ U', inferInstance, inferInstance, inferInstance, repRepSubmoduleDef_2 σ U' h_step_hyp_23708, fun g => ?_, ?_⟩
  ·
    have matrix_linear_mem_lem_1702 := matrix_linear_eq_of_submodule_lem_50 (σ g) U' (h_step_hyp_23708 g)
    have h_step_hyp_48310 : LinearMap.trace ℂ U ((ρ g).restrict (hU g)) =
        LinearMap.trace ℂ U' ((σ g).restrict (h_step_hyp_23708 g)) := by
      rw [← LinearMap.trace_conj' ((σ g).restrict (h_step_hyp_23708 g)) (Submodule.comapSubtypeEquivOfLe hUY)]
      congr 1
    rw [IsSubmoduleMemPred12, dif_pos (hY g), IsSubmoduleMemPred12, dif_pos (hU g), h_step_hyp_48310]
    have h_step_hyp_9512 : LinearMap.trace ℂ Y ((ρ g).restrict (hY g)) = LinearMap.trace ℂ Y (σ g) := rfl
    rw [h_step_hyp_9512, matrix_linear_mem_lem_1702]
    simp only [Representation.character]
    ring_nf
    rfl
  ·
    rw [Submodule.finrank_eq_zero, eq_bot_iff]
    intro w hw
    rw [Submodule.mem_bot]
    have hw' : ∀ g, repRepSubmoduleDef_2 σ U' h_step_hyp_23708 g w = w := ((repRepSubmoduleDef_2 σ U' h_step_hyp_23708).mem_invariants w).1 hw
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective U' w
    have hc : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    set v : X := (Fintype.card G : ℂ)⁻¹ • ∑ g, ρ g (y : X) with core_arithmetic_eq_lem_15176
    have h_step_hyp_30728 : v ∈ Y := Y.smul_mem _ (Y.sum_mem fun g _ => hY g _ y.2)
    have h_step_hyp_42244 : ∀ h, ρ h v = v := fun h => by
      rw [core_arithmetic_eq_lem_15176, map_smul, map_sum]
      congr 1
      simp only [← Module.End.mul_apply, ← map_mul]
      exact Equiv.sum_comp (Equiv.mulLeft h) (fun g => ρ g (y : X))
    have hvU : v ∈ U := hinv v h_step_hyp_30728 h_step_hyp_42244
    have abs_sum_le_lem_246 : (Submodule.Quotient.mk (⟨v, h_step_hyp_30728⟩ : Y) : Y ⧸ U') = 0 :=
      (Submodule.Quotient.mk_eq_zero U').2 hvU
    have h_log_height_sum_hyp_4 : (⟨v, h_step_hyp_30728⟩ : Y) = (Fintype.card G : ℂ)⁻¹ • ∑ g, σ g y := by
      apply Subtype.ext
      simp [core_arithmetic_eq_lem_15176, σ, repRepSubmoduleDef, Submodule.coe_sum]
    have artin_galois_eq_lem_782 : ∀ g, (Submodule.Quotient.mk (σ g y) : Y ⧸ U') = Submodule.Quotient.mk y :=
      fun g => hw' g
    rw [h_log_height_sum_hyp_4, ← Submodule.mkQ_apply, map_smul, map_sum] at abs_sum_le_lem_246
    simp only [Submodule.mkQ_apply, artin_galois_eq_lem_782, Finset.sum_const, Finset.card_univ] at abs_sum_le_lem_246
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ hc, one_smul] at abs_sum_le_lem_246
    exact abs_sum_le_lem_246

end

end ArtinDedekindLSeries.MatrixLinearNs1798
