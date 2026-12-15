import Proofs.CoreArithmetic.ArtinGaloisNs3152CountSumMem402

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152

open Module Polynomial IntermediateField
open scoped NNReal Classical

section Local
variable {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]

private theorem artin_galois_eq_lem_4158 (hC : LinearRecurrenceNs64) (P : Place k F) {g : F} (hg : g ≠ 0) (Q : k → Prop)
    (hQ : Q 0) : (if P.suppSumProdDef 0 g⁻¹ ∧ Q (P.val g⁻¹) then P.nat_deg_exists_lem g⁻¹ else 0) = max 0 (-P.nat_deg_exists_lem g) := by
  have hi : P.nat_deg_exists_lem g⁻¹ = -P.nat_deg_exists_lem g := P.artin_galois_eq_lem_9850 hC.val_eq_lem_308 hg
  have hg' : g⁻¹ ≠ 0 := inv_ne_zero hg
  rcases lt_trichotomy (P.nat_deg_exists_lem g) 0 with h | h | h
  · have h1 : P.suppSumProdDef 1 g⁻¹ := (P.matrix_linear_iff_lem_570 hg').2 (by omega)
    have h0 : P.suppSumProdDef 0 g⁻¹ := P.sum_mem_lem_1812 (by norm_num) h1
    have core_arithmetic_eq_lem_15176 : P.val g⁻¹ = 0 := (P.matrix_linear_iff_lem_4 hC h0).2 h1
    simp only [core_arithmetic_eq_lem_15176, h0, hQ, and_self, ite_true]
    rw [hi, max_eq_right (by omega)]
  · rw [h]
    split_ifs <;> simp [hi, h]
  · have hn : ¬P.suppSumProdDef 0 g⁻¹ := by rw [P.matrix_linear_iff_lem_570 hg']; omega
    simp only [hn, false_and, ite_false]
    rw [max_eq_left (by omega)]

private theorem artin_galois_prop_of_sum_lem_2 (hC : LinearRecurrenceNs64) {g : F} (hg : g ≠ 0) :
    (core_arithmetic_eq_lem_300 k g).artinGaloisDef_748 = ∑ᶠ P : Place k F, max 0 (-P.nat_deg_exists_lem g) := by
  unfold SchemesCurvesNs8.artinGaloisDef_748 Finsupp.sum
  rw [finsum_eq_sum_of_support_subset _ (s := (core_arithmetic_eq_lem_300 k g).support) ?_]
  · exact Finset.sum_congr rfl fun P _ => by rw [supp_eq_lem hC.val_fld_6160 hg]
  · intro P hP
    rw [Function.mem_support] at hP
    rw [Finset.mem_coe, Finsupp.mem_support_iff, supp_eq_lem hC.val_fld_6160 hg]
    intro h
    apply hP
    rw [h]
    simp

private theorem supp_eq_lem_14 (hC : LinearRecurrenceNs64) {g : F} (hg : g ≠ 0) :
    (Function.support fun P : Place k F => max 0 (-P.nat_deg_exists_lem g)).Finite := by
  refine (hC.val_fld_6160 k F g hg).subset fun P hP => ?_
  rw [Function.mem_support] at hP
  intro h
  apply hP
  rw [h]
  simp

end Local

private theorem artin_galois_prop_of_supp_sum_lem {ι : Type} [Fintype ι] {P : ι → Type} (ψ : (Σ i, P i) → ℤ)
    (h : ∀ i, (Function.support fun p : P i => ψ ⟨i, p⟩).Finite) :
    ∑ᶠ β, ψ β = ∑ i, ∑ᶠ p : P i, ψ ⟨i, p⟩ := by
  rw [finsum_eq_sum_of_support_subset ψ (s := Finset.univ.sigma fun i => (h i).toFinset) ?_,
    Finset.sum_sigma]
  · refine Finset.sum_congr rfl fun i _ => (finsum_eq_sum_of_support_subset _ ?_).symm
    intro p hp
    simpa using hp
  · rintro ⟨i, p⟩ hβ
    simpa using hβ

theorem artin_galois_eq_lem_4954 : IsArtinGaloisEqPred1686 := by
  intro hC hG hK h_eq_hyp_2486 L Ω F _ _ _ _ _ _ b S V hb hV f hf
  have K := hK L Ω F b S V hb hV
  have val_fld_4718 : ∀ (w : Valuation F ℝ≥0) (z : F), ArtinGaloisNs1820 b w z → w z = 1 ∧ ArtinGaloisNs1820 b w z⁻¹ ∧
      (∀ c : Ω, z ≠ algebraMap Ω F c) ∧ ∀ u e : Ω, b u = 1 → b e ≤ 1 →
        ArtinGaloisNs1820 b w (algebraMap Ω F u * z + algebraMap Ω F e) :=
    fun w z => (hG L Ω F b hb w z).2
  have h_step_hyp_43754 : ∀ i, ArtinGaloisNs1820 b (V.v i) f := fun i => (hf (V.v i)).2 ⟨i, rfl⟩
  have matrix_linear_le_lem_796 : ∀ i, V.v i f = 1 := fun i => (val_fld_4718 _ _ (h_step_hyp_43754 i)).1
  obtain ⟨i0⟩ := S.pos
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := by
    have := (val_fld_4718 _ _ (h_step_hyp_43754 i0)).2.2.1 0
    rwa [map_zero] at this
  have hlist : IsMatrixIffPred b V.v f⁻¹ := by
    intro w
    rw [← hf w]
    constructor
    · intro h
      have := (val_fld_4718 w f⁻¹ h).2.1
      rwa [inv_inv] at this
    · intro h
      exact (val_fld_4718 w f h).2.1
  have h_step_hyp_1202 : ∀ i, V.v i f⁻¹ = 1 := fun i => by rw [map_inv₀, matrix_linear_le_lem_796 i, inv_one]
  have key := h_eq_hyp_2486 L Ω F b S V hb hV f⁻¹ f⁻¹ 0 hlist h_step_hyp_1202
  have hL : ∑ᶠ (x : Place Ω F) (_ : x.suppSumProdDef 0 f⁻¹ ∧ b (x.val f⁻¹ - algebraMap L Ω 0) < 1), x.nat_deg_exists_lem f⁻¹ =
      ∑ᶠ x : Place Ω F, max 0 (-x.nat_deg_exists_lem f) := by
    refine finsum_congr fun x => ?_
    rw [finsum_eq_if]
    exact artin_galois_eq_lem_4158 hC x core_arithmetic_eq_zero_lem_46 (fun c => b (c - algebraMap L Ω 0) < 1) (by simp)
  have h_step_hyp_26672 : ∀ i, V.red i f⁻¹ = (V.red i f)⁻¹ := fun i => K.inv i f (matrix_linear_le_lem_796 i)
  have hg0 : ∀ i, V.red i f ≠ 0 := fun i h => by
    have := (hV.core_arithmetic_eq_zero_lem_196 i f (le_of_eq (matrix_linear_le_lem_796 i))).1 h
    rw [matrix_linear_le_lem_796 i] at this
    exact lt_irrefl _ this
  have hR : ∑ᶠ (β : S.CoreArithmeticNs3758) (_ : V.MatrixLinearNs2330 f⁻¹ β ∧ V.ev β f⁻¹ = 0), β.2.nat_deg_exists_lem (V.red β.1 f⁻¹) =
      ∑ᶠ β : S.CoreArithmeticNs3758, max 0 (-β.2.nat_deg_exists_lem (V.red β.1 f)) := by
    refine finsum_congr fun β => ?_
    rw [finsum_eq_if]
    unfold CoreArithmeticNs3360.MatrixLinearNs2330 CoreArithmeticNs3360.ev
    rw [h_step_hyp_26672 β.1]
    exact artin_galois_eq_lem_4158 hC β.2 (hg0 β.1) (fun c => c = 0) rfl
  rw [artin_galois_prop_of_sum_lem_2 hC core_arithmetic_eq_zero_lem_46, ← hL, key, hR,
    artin_galois_prop_of_supp_sum_lem _ fun i => supp_eq_lem_14 hC (hg0 i)]
  exact Finset.sum_congr rfl fun i _ => (artin_galois_prop_of_sum_lem_2 hC (hg0 i)).symm

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152
