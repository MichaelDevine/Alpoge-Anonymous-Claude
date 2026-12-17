module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs7
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationExists
import Proofs.MvPolynomial.MvpolyFinsetFinsuppEq4
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyNeZero9

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs4389
open NumberField Height Module MvPolynomial

namespace AuxNs455
variable {k : Type} [Field k] [NumberField k] {r : ℕ} {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} (Z : AuxNs455 k r)

private theorem of_derivation_aeval_lem_3 (hρ : ∀ i, aeval Z.ξ (ρ i) = 0) (δ : Derivation ℚ Z.K Z.K) :
    aux_sym_5167.AuxNs3151.AuxNs332 ρ Z.ξ (fun l => δ (Z.ξ l)) := by
  refine ⟨Z.aux_ne_zero_lem_1091, fun i => ⟨hρ i, ?_⟩⟩
  rw [← aeval_eq_of_derivation_lem_3, hρ i, map_zero]

private theorem of_aeval_lem_8 {deg : ι → ℕ} (aux_sym_8921 : ∀ i, (ρ i).IsHomogeneous (deg i))
    (hρ : ∀ i, aeval Z.ξ (ρ i) = 0) : aux_sym_5167.AuxNs3151.AuxNs332 ρ Z.ξ Z.ξ := by
  refine ⟨Z.aux_ne_zero_lem_1091, fun i => ⟨hρ i, ?_⟩⟩
  have h := congrArg (aeval Z.ξ) (aux_sym_8921 i).sum_X_mul_pderiv
  simpa only [map_sum, map_mul, aeval_X, map_nsmul, hρ i, nsmul_zero] using h

private theorem aux_eq_zero_lem_433 (δ : Derivation ℚ Z.K Z.K) (h : ∀ l, δ (Z.ξ l) = 0) : δ = 0 :=
  eq_zero_of_intermediate_field_number_field_lem Z.ξ Z.adjoin δ h

private theorem aeval_sum_eq_of_derivation_lem_3 {deg : ι → ℕ} (aux_sym_8921 : ∀ i, (ρ i).IsHomogeneous (deg i))
    (ω : AuxNs2798 ρ) (hρ : ∀ i, aeval Z.ξ (ρ i) = 0) (a : Fin ω.g) {b : Fin (r + 1)}
    (hb : Z.ξ b ≠ 0) (δ : Derivation ℚ Z.K Z.K) :
    Z.aux_sym_198 ω a δ = ∑ l, aeval Z.ξ (ω.c a b l) / Z.ξ b ^ ω.M * δ (Z.ξ l / Z.ξ b) := by
  have hg := ω.glue Z.K Z.ξ _ (Z.of_derivation_aeval_lem_3 hρ δ) a b Z.o
  rw [Z.one, one_pow, one_mul] at hg
  have hs := (ω.aux_sym_6958 Z.K Z.ξ Z.ξ (Z.of_aeval_lem_8 aux_sym_8921 hρ)).mpr ⟨1, by simp⟩ a b
  have h_step_12338 : ∀ l, aeval Z.ξ (ω.c a b l) / Z.ξ b ^ ω.M * δ (Z.ξ l / Z.ξ b) =
      aeval Z.ξ (ω.c a b l) * δ (Z.ξ l) / Z.ξ b ^ (ω.M + 1) -
        aeval Z.ξ (ω.c a b l) * Z.ξ l * (δ (Z.ξ b) / Z.ξ b ^ (ω.M + 2)) := by
    intro l
    rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    field_simp
    ring
  rw [Finset.sum_congr rfl fun l _ => h_step_12338 l, Finset.sum_sub_distrib, ← Finset.sum_div,
    ← Finset.sum_mul, hs, zero_mul, sub_zero, hg, mul_div_cancel_left₀ _ (pow_ne_zero _ hb)]
  rfl

end AuxNs455

theorem aux_lem_22285 : numberFieldMvpolySubmoduleDef := by
  intro k _ _ r ι ρ deg aux_sym_8921 ω Z hρ
  refine ⟨?_, ?_, ?_⟩
  · intro a b hb
    have hmem : ∀ l, aeval Z.ξ (ω.c a b l) / Z.ξ b ^ ω.M ∈ Z.aux_sym_7565 b := by
      intro l
      have h : aeval Z.ξ (ω.c a b l) / Z.ξ b ^ ω.M =
          aeval (fun l => Z.ξ l / Z.ξ b) (ω.c a b l) := by
        rw [div_eq_iff (pow_ne_zero _ hb), mul_comm,
          ← (ω.homogeneous a b l).aeval_eq_of_mvpoly_lem_2]
        rw [show (fun i => Z.ξ b * (Z.ξ i / Z.ξ b)) = Z.ξ from funext fun i => by field_simp]
      rw [h, AuxNs455.aux_sym_7565, Algebra.adjoin_range_eq_range_aeval]
      exact ⟨_, rfl⟩
    have hu : ∀ l, Z.ξ l / Z.ξ b ∈ Z.aux_sym_7565 b := fun l => Algebra.subset_adjoin ⟨l, rfl⟩
    have h : (fun i => Z.aux_sym_198 ω a (Z.D i)) =
        ∑ l, (⟨_, hmem l⟩ : Z.aux_sym_7565 b) • Z.aux_sym_5438 (Z.ξ l / Z.ξ b) := by
      funext i
      rw [Z.aeval_sum_eq_of_derivation_lem_3 aux_sym_8921 ω hρ a hb]
      simp [AuxNs455.aux_sym_5438, Finset.sum_apply, Subalgebra.smul_def]
    rw [h]
    exact Submodule.sum_mem _ fun l _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hu l, rfl⟩)
  · by_contra aux_sym_8036
    obtain ⟨f, aux_sym_706, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr aux_sym_8036)
    set v : Fin Z.n → Z.K := fun i => f fun j => if i = j then 1 else 0
    have hf : ∀ w, f w = ∑ i, v i * w i := by
      intro w
      rw [LinearMap.pi_apply_eq_sum_univ f w]
      exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]
    have hδ : ∀ u, (∑ i, v i • Z.D i) u = ∑ i, v i * Z.D i u := by
      intro u
      simp
    have aux_sym_4336 : ∀ a, Z.aux_sym_198 ω a (∑ i, v i • Z.D i) = 0 := by
      intro a
      have h : Z.aux_sym_198 ω a (∑ i, v i • Z.D i) = f (fun i => Z.aux_sym_198 ω a (Z.D i)) := by
        rw [hf]
        simp only [AuxNs455.aux_sym_198, hδ, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
      rw [h]
      exact LinearMap.mem_ker.mp (hle (Submodule.subset_span ⟨a, rfl⟩))
    have hT := Z.of_derivation_aeval_lem_3 hρ (∑ i, v i • Z.D i)
    have aux_sym_3246 : ∀ a b, ∑ l, aeval Z.ξ (ω.c a b l) * (∑ i, v i • Z.D i) (Z.ξ l) = 0 := by
      intro a b
      have hg := ω.glue Z.K Z.ξ _ hT a b Z.o
      rw [Z.one, one_pow, one_mul] at hg
      rw [hg]
      exact mul_eq_zero_of_right _ (aux_sym_4336 a)
    obtain ⟨t, ht⟩ := (ω.aux_sym_6958 Z.K Z.ξ _ hT).mp aux_sym_3246
    have aux_sym_9449 : t = 0 := by
      have h := congrFun ht Z.o
      simp only [Z.one, Derivation.map_one_eq_zero, Pi.smul_apply, smul_eq_mul, mul_one] at h
      exact h.symm
    have aux_sym_6035 : ∑ i, v i • Z.D i = 0 :=
      Z.aux_eq_zero_lem_433 _ fun l => by simpa [aux_sym_9449] using congrFun ht l
    have aux_sym_10642 : ∀ i, v i = 0 := Fintype.linearIndependent_iff.mp Z.D.linearIndependent v aux_sym_6035
    exact aux_sym_706 (LinearMap.ext fun w => by simp [hf, aux_sym_10642])
  · intro aux_sym_446 a δ δ'
    have hc := aux_sym_446 Z.K Z.ξ (fun l => δ (Z.ξ l)) (fun l => δ' (Z.ξ l)) (Z.of_derivation_aeval_lem_3 hρ δ)
      (Z.of_derivation_aeval_lem_3 hρ δ') a Z.o Z.one (by simp [Z.one]) (by simp [Z.one])
    rw [Finset.sum_comm] at hc
    have h_step_44473 : ∀ l, δ' (Z.ξ l) * ∑ j, δ (Z.ξ j) * aeval Z.ξ (pderiv j (ω.c a Z.o l)) -
        δ (Z.ξ l) * ∑ j, δ' (Z.ξ j) * aeval Z.ξ (pderiv j (ω.c a Z.o l)) =
        ∑ j, aeval Z.ξ (pderiv j (ω.c a Z.o l)) *
          (δ (Z.ξ j) * δ' (Z.ξ l) - δ (Z.ξ l) * δ' (Z.ξ j)) := by
      intro l
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [← sub_eq_zero, ← hc]
    simp only [AuxNs455.aux_sym_198, map_sum, Derivation.leibniz, smul_eq_mul, aeval_eq_of_derivation_lem_3,
      Derivation.commutator_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by linear_combination h_step_44473 l

end AuxNs3019.AuxNs4389
