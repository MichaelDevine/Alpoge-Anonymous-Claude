module
public import Proofs.IntermediateField.IntermediateFieldDerivationPolyNeZero2

@[expose] public section

noncomputable section

open aux_sym_6463.V IntermediateField
open scoped WithZero

namespace AuxNs4718

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [aux_sym_6047 k F]

private theorem aux_eq_zero_lem_1178 {x : F} (hx : auxDef_12956 k x) (P : aux_sym_360 k F) :
    aux_sym_269 k x P 0 = 0 :=
  aux_eq_zero_lem_1551 hx P (by simp)

private theorem aux_eq_zero_lem_258 {x : F} (hx : auxDef_12956 k x) {D : aux_sym_4569 k F}
    {α : aux_sym_360 k F → F} (hα : α ∈ aux_sym_7833 D) {P : aux_sym_360 k F} (hP : D P ≤ aux_sym_10661 k x P) :
    aux_sym_269 k x P (α P) = 0 := by
  refine aux_eq_zero_lem_1551 hx P ?_
  rw [map_mul]
  rcases eq_or_ne (aux_sym_1376 k P.u x) 0 with hd | hd
  · simp [hd]
  have h_step_26621 : auxDef_1521 k x P = P.aux_sym_61 (aux_sym_1376 k P.u x) := rfl
  rw [aux_eq_lem_946 hx P, h_step_26621] at hP
  calc P.1 (α P) * P.1 (aux_sym_1376 k P.u x)
      ≤ WithZero.exp (D P) * WithZero.exp (-P.aux_sym_61 (aux_sym_1376 k P.u x)) := by
        rw [← P.aux_eq_lem_12141 hd]
        exact mul_le_mul' (hα P) le_rfl
    _ ≤ 1 := by
        rw [← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_le_exp]
        omega

private theorem aux_lem_21842 {x : F} (hx : auxDef_12956 k x) {α : aux_sym_360 k F → F}
    (hα : α ∈ aux_sym_4330 k F) : (Function.support fun P => aux_sym_269 k x P (α P)).Finite := by
  obtain ⟨D, hD⟩ := hα
  refine (D - aux_sym_10661 k x).support.finite_toSet.subset fun P hP => ?_
  simp only [Function.mem_support, Finset.mem_coe, Finsupp.mem_support_iff,
    Finsupp.coe_sub, Pi.sub_apply] at hP ⊢
  exact fun h => hP (aux_eq_zero_lem_258 hx hD (by omega))

private def sum_aux_4 {x : F} (hx : auxDef_12956 k x) : (aux_sym_4330 k F).restrictScalars k →ₗ[k] k where
  toFun α := ∑ᶠ P : aux_sym_360 k F, aux_sym_269 k x P (α.1 P)
  map_add' α β := by
    simp only [Submodule.coe_add, Pi.add_apply, aux_eq_lem_8275 hx]
    exact finsum_add_distrib (aux_lem_21842 hx α.2) (aux_lem_21842 hx β.2)
  map_smul' c α := by
    simp only [Submodule.coe_smul, Pi.smul_apply, Algebra.smul_def, aux_eq_lem_9274 hx,
      RingHom.id_apply]
    exact (mul_finsum _ _).symm

theorem linear_map_sum_eq_lem_6 {x : F} (hx : auxDef_12956 k x) :
    ∃ ω : (aux_sym_360 k F → F) →ₗ[k] k, AuxNs688 ω (aux_sym_10661 k x) ∧
      ∀ α ∈ aux_sym_4330 k F, ω α = ∑ᶠ P : aux_sym_360 k F, aux_sym_269 k x P (α P) := by
  classical
  obtain ⟨ω, e⟩ := LinearMap.exists_extend (p := (aux_sym_4330 k F).restrictScalars k) (sum_aux_4 hx)
  have e' : ∀ α ∈ aux_sym_4330 k F, ω α = ∑ᶠ P : aux_sym_360 k F, aux_sym_269 k x P (α P) :=
    fun α h => LinearMap.congr_fun e ⟨α, h⟩
  refine ⟨ω, ⟨fun f => (e' _ (aux_mem_lem_2040 f)).trans (sum_eq_zero_lem_19 hx f), fun D => ⟨?_, ?_⟩⟩,
    e'⟩
  · intro h
    by_contra hle
    rw [Finsupp.le_def] at hle
    push Not at hle
    obtain ⟨P, hP⟩ := hle
    have hd : aux_sym_1376 k P.u x ≠ 0 := (aux_iff_lem_1412 (aux_lem_28459 P)).1 hx
    have h_step_26621 : auxDef_1521 k x P = P.aux_sym_61 (aux_sym_1376 k P.u x) := rfl
    rw [aux_eq_lem_946 hx P, h_step_26621] at hP
    have hα : Pi.single P (P.u⁻¹ * (aux_sym_1376 k P.u x)⁻¹) ∈ aux_sym_7833 D := fun Q => by
      rcases eq_or_ne Q P with rfl | hQ
      · rw [Pi.single_eq_same, map_mul, map_inv₀, map_inv₀, Q.exp_ne_zero_lem_2.1, Q.aux_eq_lem_12141 hd,
          ← WithZero.exp_neg, ← WithZero.exp_neg, ← WithZero.exp_add, WithZero.exp_le_exp]
        omega
      · simp [Pi.single_eq_of_ne hQ]
    have h1 : aux_sym_269 k x P (P.u⁻¹ * (aux_sym_1376 k P.u x)⁻¹) = 1 := by
      have hu : aux_sym_269 k P.u P (P.u ^ (-1 : ℤ)) = 1 := by
        simpa using aux_eq_lem_1886 (k := k) P (-1)
      simp only [aux_sym_269, zpow_neg_one, aux_eq_lem_14274 (aux_lem_28459 P), mul_one] at hu ⊢
      rwa [inv_mul_cancel_right₀ hd]
    have h0 := h _ hα
    rw [e' _ ⟨D, hα⟩, finsum_eq_single _ P fun Q hQ => by
      simp [Pi.single_eq_of_ne hQ, aux_eq_zero_lem_1178 hx], Pi.single_eq_same, h1] at h0
    exact one_ne_zero h0
  · intro hle α hα
    rw [e' α ⟨D, hα⟩]
    exact finsum_eq_zero_of_forall_eq_zero fun P =>
      aux_eq_zero_lem_258 hx hα (Finsupp.le_def.1 hle P)

end AuxNs4718
