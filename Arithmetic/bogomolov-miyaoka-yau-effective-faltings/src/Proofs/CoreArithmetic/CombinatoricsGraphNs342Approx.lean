import Proofs.ArtinGalois.CombinatoricsGraphNs342SchemesCurvesEq
import Proofs.CoreArithmetic.CoreArithmeticNs3662CoreArithmeticNePart4

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.CombinatoricsGraphNs342

open Module
open scoped NNReal Classical

theorem approx (hC : LinearRecurrenceNs64) {L : Type} [Field L] (S : MatrixLinearNs2202 L) (Z : Finset S.CoreArithmeticNs3758) (h : ∀ β : S.CoreArithmeticNs3758, S.K β.1)
    (n : S.CoreArithmeticNs3758 → ℤ) : ∃ y : ∀ i, S.K i, ∀ β ∈ Z, β.2.suppSumProdDef (n β) (y β.1 - h β) := by
  choose y hy using fun i => hC.val_fld_1120 L (S.K i) 
    (Z.preimage (fun P => (⟨i, P⟩ : S.CoreArithmeticNs3758)) fun _ _ _ _ h => eq_of_heq (Sigma.mk.inj h).2)
    (fun P => h ⟨i, P⟩) fun P => n ⟨i, P⟩
  exact ⟨y, fun β hβ => hy β.1 β.2 (Finset.mem_preimage.mpr hβ)⟩

theorem core_arithmetic_eq_lem_22078 (hC : LinearRecurrenceNs64) {k K : Type} [Field k] [Field K] [Algebra k K] [MatrixLinearNs232 k K] (P : Place k K)
    {a : K} {c : k} (h : P.suppSumProdDef 1 (a - algebraMap k K c)) : P.suppSumProdDef 0 a ∧ P.val a = c :=
  ⟨by simpa using hC.artinGaloisDef_482 _ _ P 0 _ _ (P.sum_mem_lem_1812 zero_le_one h) (P.artin_galois_eq_lem_1500 hC.val_fld_270 c),
    P.matrix_linear_eq_lem_226 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 h⟩

theorem artin_galois_eq_lem_7600 : PolynomialRingsBoundsNs4 := by
  intro G K W L Ω F _ _ _ _ _ _ t hB X b S M hM β γ Z h1 h2
  have hC := G.polynomial_rings_mem_of_has_deriv_deriv_lem
  let c : S.CoreArithmeticNs3758 → L := fun δ => if δ = γ ∨ δ = S.matrix_linear_eq_lem_3368 γ then 1 else 0
  obtain ⟨y, hy⟩ := approx hC S (S.convexMeasureDef_14 ∪ (Z ∪ {β, γ})) (fun δ => algebraMap L _ (c δ)) fun _ => 1
  have hy' := fun δ h => core_arithmetic_eq_lem_22078 hC _ (hy δ h)
  have IsPolynomialRingsExistsPred102 : ∀ δ, M.IsPolynomialRingsExistsPred102 (fun _ => (1 : Ω)) (fun _ => 1) δ = 1 := fun δ => by
    rw [ComplexAnalyticNs64.IsPolynomialRingsExistsPred102, inv_one, one_smul, hM.toCoreArithmeticNs1792.ideal_iff_lem_106]
  obtain ⟨a, a1, a2, a3⟩ := W.twist L Ω F t hB X b S M hM (fun _ => 1) (fun _ => 1) ∅ (Z ∪ {β, γ}) y
    (fun _ => one_ne_zero) (fun _ _ => ⟨rfl, by simp⟩) (fun _ _ h => h.elim) (fun _ h => h.elim)
    (fun δ hδ => by
      rw [IsPolynomialRingsExistsPred102, IsPolynomialRingsExistsPred102, mul_one, mul_one, (hy' δ (Finset.mem_union_left _ hδ)).2,
        (hy' _ (Finset.mem_union_left _ (S.artin_galois_ne_zero_lem_92.mpr hδ))).2]
      refine ⟨(hy' δ (Finset.mem_union_left _ hδ)).1, if_congr ?_ rfl rfl⟩
      rw [S.inj_bij_eq_lem_2.eq_iff, S.inj_eq_lem_218.eq_iff, or_comm, @eq_comm _ δ (S.matrix_linear_eq_lem_3368 γ)])
    fun δ _ h => (hy' δ (Finset.mem_union_right _ (h.resolve_left id))).1
  simp only [one_smul, mul_one] at a1 a2
  refine ⟨a, fun i => (a1 i).1, fun δ h => ⟨?_, (a1 _).1, (a1 _).1⟩, ?_, ?_⟩
  · by_cases hδ : δ ∈ S.convexMeasureDef_14
    · exact a2 δ hδ
    · exact a3 δ hδ (.inr (by simpa [or_comm, or_assoc] using h.resolve_left hδ))
  · rw [(a1 _).2, (hy' β (by simp)).2]
    exact if_neg fun h => h.elim h1.symm fun h => h2 (by rw [h, S.prop_fld_1118])
  · rw [(a1 _).2, (hy' γ (by simp)).2]
    exact if_pos (.inl rfl)

end Arithmetic2.CoreArithmeticNs3662.CombinatoricsGraphNs342
