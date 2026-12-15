import Proofs.ArtinGalois.CoreArithmeticNs3662MatrixLinear1382

namespace Arithmetic2.CoreArithmeticNs3662

open scoped Classical

namespace ArtinGaloisNs374

variable {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]

omit [MatrixLinearNs232 k F] in
private theorem sum_mem_lem_60 (D : SchemesCurvesNs8 k F) (T : Finset (Place k F))
    (hT : ∀ Q, D Q < 0 → Q ∈ T) : D.artinGaloisDef_748 = ∑ Q ∈ T, max 0 (-D Q) := by
  unfold SchemesCurvesNs8.artinGaloisDef_748 Finsupp.sum
  rw [← Finset.sum_filter_of_ne (p := fun Q => D Q < 0) (fun Q _ h => by
      by_contra h'; exact h (max_eq_left (by omega))),
    ← Finset.sum_filter_of_ne (s := T) (p := fun Q => D Q < 0) (fun Q _ h => by
      by_contra h'; exact h (max_eq_left (by omega)))]
  congr 1
  ext Q
  simp only [Finset.mem_filter, Finsupp.mem_support_iff]
  exact ⟨fun h => ⟨hT Q h.2, h.2⟩, fun h => ⟨by omega, h.2⟩⟩

omit [MatrixLinearNs232 k F] in
private theorem artin_galois_exists_lem_478 {t : F} (ht : ∀ c : k, t ≠ algebraMap k F c) : t ≠ 0 := by
  simpa using ht 0

private theorem artin_galois_ne_lem_46 (hX : ArtinGaloisStruct448) (hM : ArtinGaloisStruct316) {t : F}
    (ht : ∀ c : k, t ≠ algebraMap k F c) (P : Place k F) :
    ∃ P' : Place k F, ∃ s : F, P' ≠ P ∧ (∀ c : k, s ≠ algebraMap k F c) ∧ 0 < P'.nat_deg_exists_lem s := by
  obtain ⟨P₁, h₁⟩ := hX k F t ht
  by_cases hP : P₁ = P
  · have hti : ∀ c : k, t⁻¹ ≠ algebraMap k F c := by
      intro c hc
      apply ht c⁻¹
      rw [map_inv₀, ← hc, inv_inv]
    obtain ⟨P₂, h₂⟩ := hX k F t⁻¹ hti
    refine ⟨P₂, t⁻¹, ?_, hti, h₂⟩
    rintro rfl
    subst hP
    rw [P₁.artin_galois_eq_lem_9850 hM (artin_galois_exists_lem_478 ht)] at h₂
    omega
  · exact ⟨P₁, t, hP, ht, h₁⟩

private theorem artin_galois_ne_lem_84 (hS : ArtinGaloisStruct50) (hN : ArtinGaloisStruct446) (hX : ArtinGaloisStruct448)
    (hM : ArtinGaloisStruct316) (hA : ArtinGaloisStruct216) (hC : ArtinGaloisStruct412) (P : Place k F) :
    ∃ x : F, (∀ c : k, x ≠ algebraMap k F c) ∧ P.nat_deg_exists_lem x < 0 ∧
      ∀ P' : Place k F, P' ≠ P → P'.suppSumProdDef 0 x := by
  obtain ⟨t, ht, -⟩ := MatrixLinearNs232.prime_spectrum_abs_mem_lem (k := k) (F := F)
  have htc : ∀ c : k, t ≠ algebraMap k F c := fun c h => ht (h ▸ isAlgebraic_algebraMap c)
  obtain ⟨P', s, hP', mvpoly_poly_supp_mem_lem_114, hs⟩ := artin_galois_ne_lem_46 hX hM htc P
  have hs0 := artin_galois_exists_lem_478 mvpoly_poly_supp_mem_lem_114
  obtain ⟨f, hf₁, hf₂⟩ := hS k F {P'} P (fun _ => s) (fun _ => P'.nat_deg_exists_lem s + 1)
    (by simpa using hP'.symm)
  have matrix_eq_lem_1888 : P'.suppSumProdDef (P'.nat_deg_exists_lem s + 1) (f - s) := hf₁ P' (Finset.mem_singleton_self P')
  have hfm : P'.suppSumProdDef (P'.nat_deg_exists_lem s) f := by
    have := hA k F P' (P'.nat_deg_exists_lem s) (f - s) s (P'.sum_mem_lem_1812 (by omega) matrix_eq_lem_1888) (Or.inr le_rfl)
    simpa using this
  have hfc : ∀ c : k, f ≠ algebraMap k F c := by
    intro c hc
    have hc0 : c = 0 := P'.abs_eq_zero_lem_240 hC (hc ▸ P'.sum_mem_lem_1812 (by omega) hfm)
    subst hc0
    rw [map_zero] at hc
    rw [hc, zero_sub] at matrix_eq_lem_1888
    have := P'.matrix_linear_eq_lem_9004 hM matrix_eq_lem_1888
    rw [neg_neg, P'.matrix_linear_iff_lem_570 hs0] at this
    omega
  have hreg : ∀ Q : Place k F, Q ≠ P → Q.suppSumProdDef 0 f := by
    intro Q hQ
    by_cases hQ' : Q = P'
    · subst hQ'
      exact Q.sum_mem_lem_1812 (by omega) hfm
    · exact hf₂ Q (by simpa using hQ') hQ
  refine ⟨f, hfc, ?_, hreg⟩
  by_contra hlt
  obtain ⟨c, hc⟩ := hN k F f fun Q => by
    by_cases hQ : Q = P
    · subst hQ
      exact Or.inr (by omega)
    · exact hreg Q hQ
  exact hfc c hc

omit [MatrixLinearNs232 k F] in
private theorem finrank_eq_lem_74 {E : Type} [Field E] [Algebra k E] [Algebra F E]
    [IsScalarTower k F E] (x : F) :
    Module.finrank (IntermediateField.adjoin k {algebraMap F E x}) E =
      Module.finrank F E * Module.finrank (IntermediateField.adjoin k {x}) F := by
  set K := IntermediateField.adjoin k {x}
  let f := IsScalarTower.toAlgHom k F E
  have hL : K.map f = IntermediateField.adjoin k {algebraMap F E x} := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]
    rfl
  rw [← hL]
  rw [← Algebra.finrank_eq_of_equiv_equiv (IntermediateField.equivMap K f).toRingEquiv
    (RingEquiv.refl E) (by ext; rfl), ← Module.finrank_mul_finrank K F E, mul_comm]

end ArtinGaloisNs374

open ArtinGaloisNs374 in
theorem artin_galois_eq_lem_9438 : IsArtinGaloisEqPred1796 := by
  intro hR hD hS IsConvexMeasureExistsPred82 hN hX hM hA hC h_lt_hyp_276 k F E _ _ _ _ _ _ _ _ _ _ P
  obtain ⟨x, hxc, hxP, hxr⟩ := artin_galois_ne_lem_84 hS hN hX hM hA hC P
  have hx0 := artin_galois_exists_lem_478 hxc
  set x' := algebraMap F E x with hx'
  have h_step_hyp_30546 : ∀ c : k, x' ≠ algebraMap k E c := by
    intro c h
    apply hxc c
    apply (algebraMap F E).injective
    rw [← hx', h, IsScalarTower.algebraMap_apply k F E]
  have h_log_height_le_hyp_4 := artin_galois_exists_lem_478 h_step_hyp_30546
  have h_eq_hyp_322 : ∀ Q : Place k E, Q.IsPolynomialRingsLePred F = P ↔ Q.nat_deg_exists_lem x' < 0 := by
    intro Q
    constructor
    · intro hQ
      have hxR : x ∉ P.R := by
        rw [h_lt_hyp_276 k F P x, P.matrix_linear_iff_lem_570 hx0]
        omega
      have h_step_hyp_12814 : x' ∉ Q.R := by
        intro h
        apply hxR
        rw [← hQ]
        exact ValuationSubring.mem_comap.mpr h
      rw [h_lt_hyp_276 k E Q x', Q.matrix_linear_iff_lem_570 h_log_height_le_hyp_4] at h_step_hyp_12814
      omega
    · intro hQ
      rw [hR k F E Q x hx0] at hQ
      by_contra coeff_ne_zero_of_val_lem
      have h1 := ((Q.IsPolynomialRingsLePred F).matrix_linear_iff_lem_570 hx0).mp (hxr _ coeff_ne_zero_of_val_lem)
      have h2 : (0 : ℤ) ≤ (Q.matrix_linear_ne_zero_lem_412 F : ℤ) * (Q.IsPolynomialRingsLePred F).nat_deg_exists_lem x := by positivity
      omega
  have hfin : {Q : Place k E | Q.nat_deg_exists_lem x' < 0}.Finite :=
    (IsConvexMeasureExistsPred82 k E x' h_log_height_le_hyp_4).subset fun Q hQ => ne_of_lt hQ
  refine ⟨hfin.toFinset, fun Q => by simp [h_eq_hyp_322], ?_⟩
  obtain ⟨-, h_nat_deg_hyp_76⟩ := hD k F x hxc
  obtain ⟨-, h_step_hyp_35106⟩ := hD k E x' h_step_hyp_30546
  have h_step_hyp_43114 : (core_arithmetic_eq_lem_300 k x).artinGaloisDef_748 = -P.nat_deg_exists_lem x := by
    rw [sum_mem_lem_60 _ {P} fun Q hQ => ?_]
    · rw [Finset.sum_singleton, supp_eq_lem IsConvexMeasureExistsPred82 hx0]
      omega
    · rw [supp_eq_lem IsConvexMeasureExistsPred82 hx0] at hQ
      by_contra coeff_ne_zero_of_val_lem
      have := (Q.matrix_linear_iff_lem_570 hx0).mp (hxr Q (by simpa using coeff_ne_zero_of_val_lem))
      omega
  have h_step_hyp_49208 : (core_arithmetic_eq_lem_300 k x').artinGaloisDef_748 = (∑ Q ∈ hfin.toFinset, (Q.matrix_linear_ne_zero_lem_412 F : ℤ)) * -P.nat_deg_exists_lem x := by
    rw [sum_mem_lem_60 _ hfin.toFinset fun Q hQ => by
      rw [supp_eq_lem IsConvexMeasureExistsPred82 h_log_height_le_hyp_4] at hQ; simpa using hQ, Finset.sum_mul]
    refine Finset.sum_congr rfl fun Q hQ => ?_
    have hQ' : Q.nat_deg_exists_lem x' < 0 := by simpa using hQ
    have hb : Q.IsPolynomialRingsLePred F = P := (h_eq_hyp_322 Q).mpr hQ'
    have h := hR k F E Q x hx0
    rw [hb, ← hx'] at h
    rw [supp_eq_lem IsConvexMeasureExistsPred82 h_log_height_le_hyp_4, h]
    rw [h] at hQ'
    rw [max_eq_right (by linarith)]
    ring
  have hm : (0 : ℤ) < -P.nat_deg_exists_lem x := by omega
  have h := h_step_hyp_49208
  have hfr := finrank_eq_lem_74 (k := k) (E := E) x
  rw [← hx'] at hfr
  rw [h_step_hyp_35106, hfr, Nat.cast_mul, ← h_nat_deg_hyp_76, h_step_hyp_43114] at h
  have key : ((∑ Q ∈ hfin.toFinset, Q.matrix_linear_ne_zero_lem_412 F : ℕ) : ℤ) = (Module.finrank F E : ℤ) := by
    push_cast
    exact (mul_right_cancel₀ hm.ne' h).symm
  exact_mod_cast key

end Arithmetic2.CoreArithmeticNs3662
