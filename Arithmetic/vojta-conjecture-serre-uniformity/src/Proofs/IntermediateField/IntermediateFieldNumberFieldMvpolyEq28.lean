import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly73
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.FieldTheory.Separable

noncomputable section
namespace aux_sym_5167.AuxNs5932
open NumberField Polynomial IntermediateField Module D

section Helpers

variable {S : Type*} [CommRing S]

private lemma coeff_finsupp_eq_of_mvpoly_lem_15 (G : MvPolynomial (Fin 2) S) (j k : ℕ) :
    ((aux_sym_7834 G).coeff j).coeff k = G.coeff (Finsupp.single 0 k + Finsupp.single 1 j) := by
  refine MvPolynomial.induction_on' G (fun s c => ?_) (fun p q hp hq => ?_)
  · have hs : aux_sym_7834 (MvPolynomial.monomial s c) = C (C c * X ^ s 0) * X ^ s 1 := by
      simp [aux_sym_7834, MvPolynomial.eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fin.prod_univ_two, C_mul, C_pow, mul_assoc]
    have key : s = Finsupp.single 0 k + Finsupp.single 1 j ↔ j = s 1 ∧ k = s 0 := by
      constructor
      · rintro rfl
        simp
      · rintro ⟨h1, h0⟩
        ext i
        fin_cases i <;> simp [h0, h1]
    rw [hs, coeff_C_mul_X_pow, MvPolynomial.coeff_monomial]
    by_cases h : j = s 1 ∧ k = s 0
    · rw [ite_eq_left h.1, coeff_C_mul_X_pow, ite_eq_left h.2, ite_eq_left (key.mpr h)]
    · rw [ite_eq_right (mt key.mp h)]
      by_cases h1 : j = s 1
      · rw [ite_eq_left h1, coeff_C_mul_X_pow, ite_eq_right (fun h0 => h ⟨h1, h0⟩)]
      · rw [ite_eq_right h1, coeff_zero]
  · rw [show aux_sym_7834 (p + q) = aux_sym_7834 p + aux_sym_7834 q from MvPolynomial.eval₂_add _ _, coeff_add, coeff_add, hp, hq]
    simp

private lemma mvpoly_le_of_coeff_lem (G : MvPolynomial (Fin 2) S) {j k : ℕ}
    (h : ((aux_sym_7834 G).coeff j).coeff k ≠ 0) : k + j ≤ G.totalDegree := by
  rw [coeff_finsupp_eq_of_mvpoly_lem_15] at h
  have := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr h)
  simpa [Finsupp.sum_add_index', Finsupp.sum_single_index] using this

private lemma poly_coeff_le_of_mvpoly_lem_11 (G : MvPolynomial (Fin 2) S) (j : ℕ) :
    ((aux_sym_7834 G).coeff j).natDegree ≤ G.totalDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  by_contra h
  have := mvpoly_le_of_coeff_lem G h
  omega

private lemma mvpoly_poly_le_lem_43 (G : MvPolynomial (Fin 2) S) :
    (aux_sym_7834 G).natDegree ≤ G.totalDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro j hj
  ext k
  by_contra h
  have := mvpoly_le_of_coeff_lem G h
  omega

private lemma eq_of_mvpoly_ring_hom_lem_26 {T : Type*} [CommRing T] (f : S →+* T) (G : MvPolynomial (Fin 2) S) :
    aux_sym_7834 (MvPolynomial.map f G) = (aux_sym_7834 G).map (mapRingHom f) := by
  ext j k
  simp [coeff_finsupp_eq_of_mvpoly_lem_15, Polynomial.coeff_map, MvPolynomial.coeff_map]

private def mvpolyPolyRingHomDef_9 : MvPolynomial (Fin 2) S ≃+* S[X][X] :=
  RingEquiv.ofRingHom
    (MvPolynomial.eval₂Hom ((C : S[X] →+* S[X][X]).comp (C : S →+* S[X])) ![C X, X])
    (eval₂RingHom (eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)) (MvPolynomial.X 1))
    (by
      refine ringHom_ext' (ringHom_ext' ?_ ?_) ?_
      · ext r
        simp
      · simp
      · simp)
    (by
      refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
      · simp
      · fin_cases i <;> simp)

private lemma poly_det_le_lem {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n S[X]) (d : ℕ)
    (h : ∀ i j, (A i j).natDegree ≤ d) : A.det.natDegree ≤ Fintype.card n * d := by
  rw [Matrix.det_apply]
  refine natDegree_sum_le_of_forall_le _ _ (fun σ _ => ?_)
  rw [Units.smul_def]
  refine (natDegree_smul_le _ _).trans ((natDegree_prod_le _ _).trans ?_)
  calc ∑ i, (A (σ i) i).natDegree ≤ ∑ _i : n, d := Finset.sum_le_sum (fun i _ => h _ _)
    _ = Fintype.card n * d := by simp

private lemma poly_le_lem_177 (f g : S[X][X]) (m n d : ℕ) (hf : ∀ k, (f.coeff k).natDegree ≤ d)
    (hg : ∀ k, (g.coeff k).natDegree ≤ d) : (resultant f g m n).natDegree ≤ (m + n) * d := by
  rw [resultant]
  refine (poly_det_le_lem _ d (fun i j => ?_)).trans (by simp)
  induction j using Fin.addCases <;> simp only [sylvester, Matrix.of_apply, Fin.addCases_left,
    Fin.addCases_right] <;> split_ifs <;> simp [hf, hg]

end Helpers

variable {K : Type} [Field K] [NumberField K]

theorem alg_hom_eval_ne_zero_of_poly_lem (G₀ : MvPolynomial (Fin 2) (𝓞 K)) (i : K →+* aux_sym_4014) (δ : ℕ) (hδ : G₀.totalDegree ≤ δ)
    (hirr : Irreducible (MvPolynomial.map (i.comp (algebraMap (𝓞 K) K)) G₀)) (hy : 0 < (aux_sym_7834 G₀).natDegree) :
    ∃ e : ℕ, e ≤ 2 * δ ^ 2 + δ ∧ (aux_sym_7834 G₀).leadingCoeff.eval (e : 𝓞 K) ≠ 0 ∧
      (((aux_sym_7834 G₀).map (evalRingHom (e : 𝓞 K))).map (algebraMap (𝓞 K) K)).Separable := by
  classical
  set A := aux_sym_7834 G₀ with hA
  set φ : 𝓞 K →+* aux_sym_4014 := i.comp (algebraMap (𝓞 K) K) with h_step_6776
  have hφ : Function.Injective φ := i.injective.comp (FaithfulSMul.algebraMap_injective (𝓞 K) K)
  have h_step_5502 : Function.Injective (mapRingHom φ) := map_injective φ hφ
  obtain ⟨B, hB⟩ : ∃ B : aux_sym_4014[X][X], B = A.map (mapRingHom φ) := ⟨_, rfl⟩
  have h_step_18310 : B.natDegree = A.natDegree := by rw [hB]; exact natDegree_map_eq_of_injective h_step_5502 A
  have h_step_15721 : Irreducible B := by
    have := (MulEquiv.irreducible_iff (mvpolyPolyRingHomDef_9 (S := aux_sym_4014))).mpr hirr
    rwa [show mvpolyPolyRingHomDef_9 (MvPolynomial.map φ G₀) = B from hB ▸ eq_of_mvpoly_ring_hom_lem_26 φ G₀] at this
  have hprim : B.IsPrimitive := h_step_15721.isPrimitive (by omega)
  have h_step_28966 : (B.map (algebraMap aux_sym_4014[X] (FractionRing aux_sym_4014[X]))).Separable :=
    ((hprim.irreducible_iff_irreducible_map_fraction_map (K := FractionRing aux_sym_4014[X])).mp h_step_15721).separable
  have hψ : Function.Injective (algebraMap aux_sym_4014[X] (FractionRing aux_sym_4014[X])) := IsFractionRing.injective _ _
  have h_step_19977 : resultant B (derivative B) ≠ 0 := by
    intro h0
    have h1 : resultant (B.map (algebraMap aux_sym_4014[X] (FractionRing aux_sym_4014[X])))
        (derivative (B.map (algebraMap aux_sym_4014[X] (FractionRing aux_sym_4014[X])))) =
        algebraMap aux_sym_4014[X] (FractionRing aux_sym_4014[X]) (resultant B (derivative B)) := by
      rw [derivative_map, natDegree_map_eq_of_injective hψ, natDegree_map_eq_of_injective hψ,
        resultant_map_map]
    exact resultant_ne_zero _ _ h_step_28966 (by rw [h1, h0, map_zero])
  obtain ⟨P, Q, -, -, hPQ⟩ := exists_mul_add_mul_eq_C_resultant B (derivative B) le_rfl le_rfl
    (Or.inl (by omega))
  have h_step_54215 : ∀ k, (A.coeff k).natDegree ≤ δ := fun k => (poly_coeff_le_of_mvpoly_lem_11 G₀ k).trans hδ
  have h_step_9379 : A.natDegree ≤ δ := (mvpoly_poly_le_lem_43 G₀).trans hδ
  have h_step_12693 : ∀ k, (B.coeff k).natDegree ≤ δ := fun k => by
    rw [hB, coeff_map, coe_mapRingHom]
    exact natDegree_map_le.trans (h_step_54215 k)
  have h_step_10304 : ∀ k, ((derivative B).coeff k).natDegree ≤ δ := fun k => by
    rw [coeff_derivative]
    have : ((k : aux_sym_4014[X]) + 1).natDegree = 0 := by rw [← Nat.cast_succ, natDegree_natCast]
    exact natDegree_mul_le.trans (by rw [this, add_zero]; exact h_step_12693 (k + 1))
  have h_step_2351 : (resultant B (derivative B)).natDegree ≤ (A.natDegree + (A.natDegree - 1)) * δ := by
    refine (poly_le_lem_177 B (derivative B) _ _ δ h_step_12693 h_step_10304).trans ?_
    have := natDegree_derivative_le B
    exact Nat.mul_le_mul_right _ (by omega)
  have hB0 : B ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  have h_step_19733 : B.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hB0
  have h_step_45426 : B.leadingCoeff.natDegree ≤ δ := h_step_12693 _
  have h_step_33766 : B.leadingCoeff = A.leadingCoeff.map φ := by
    rw [hB, leadingCoeff_map_of_injective h_step_5502, coe_mapRingHom]
  have h_step_30082 : B.leadingCoeff * resultant B (derivative B) ≠ 0 := mul_ne_zero h_step_19733 h_step_19977
  have h_step_35315 : (B.leadingCoeff * resultant B (derivative B)).natDegree ≤ 2 * δ ^ 2 := by
    refine natDegree_mul_le.trans ?_
    have h2 : (A.natDegree + (A.natDegree - 1)) * δ + δ = 2 * A.natDegree * δ := by
      have : A.natDegree + (A.natDegree - 1) + 1 = 2 * A.natDegree := by omega
      rw [← this]
      ring
    have h3 : 2 * A.natDegree * δ ≤ 2 * δ ^ 2 := by
      rw [sq, mul_assoc]
      exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right δ h_step_9379)
    linarith
  obtain ⟨e, he, aux_sym_398⟩ : ∃ e ∈ Finset.range (2 * δ ^ 2 + δ + 1),
      (B.leadingCoeff * resultant B (derivative B)).eval (e : aux_sym_4014) ≠ 0 := by
    by_contra! h
    have hsub : (Finset.range (2 * δ ^ 2 + δ + 1)).image (Nat.cast : ℕ → aux_sym_4014) ⊆
        (B.leadingCoeff * resultant B (derivative B)).roots.toFinset := by
      intro x hx
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
      rw [Multiset.mem_toFinset, mem_roots h_step_30082]
      exact h e he
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range] at h1
    have h2 := (Multiset.toFinset_card_le _).trans (card_roots' (B.leadingCoeff * resultant B (derivative B)))
    linarith
  rw [eval_mul, mul_ne_zero_iff] at aux_sym_398
  obtain ⟨h_step_54646, h_step_46716⟩ := aux_sym_398
  refine ⟨e, Nat.lt_succ_iff.mp (Finset.mem_range.mp he), fun h0 => h_step_54646 ?_, ?_⟩
  · rw [h_step_33766, eval_map, ← map_natCast φ e, eval₂_at_apply, h0, map_zero]
  ·
    rw [← separable_map i, Polynomial.map_map, Polynomial.map_map]
    have hcomp : (i.comp (algebraMap (𝓞 K) K)).comp (evalRingHom (e : 𝓞 K)) =
        (evalRingHom (e : aux_sym_4014)).comp (mapRingHom φ) := by
      refine RingHom.ext fun q => ?_
      simp only [RingHom.comp_apply, coe_evalRingHom, coe_mapRingHom]
      rw [eval_map, ← map_natCast φ e, eval₂_at_apply]
      rfl
    rw [hcomp, ← Polynomial.map_map, ← hB]
    have aux_sym_5060 := congrArg (Polynomial.map (evalRingHom (e : aux_sym_4014))) hPQ
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, coe_evalRingHom] at aux_sym_5060
    rw [← derivative_map] at aux_sym_5060
    refine ⟨C ((resultant B (derivative B)).eval (e : aux_sym_4014))⁻¹ * P.map (evalRingHom (e : aux_sym_4014)),
      C ((resultant B (derivative B)).eval (e : aux_sym_4014))⁻¹ * Q.map (evalRingHom (e : aux_sym_4014)), ?_⟩
    have hc : C ((resultant B (derivative B)).eval (e : aux_sym_4014))⁻¹ * C ((resultant B (derivative B)).eval (e : aux_sym_4014)) =
        (1 : aux_sym_4014[X]) := by
      rw [← C_mul, inv_mul_cancel₀ h_step_46716, C_1]
    linear_combination C ((resultant B (derivative B)).eval (e : aux_sym_4014))⁻¹ * aux_sym_5060 + hc

end aux_sym_5167.AuxNs5932
