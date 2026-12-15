module

public import Proofs.SchemesCurves.CompleteVarietiesSchemesCurves680

@[expose] public section

noncomputable section

namespace Arithmetic2.CompleteVarieties

open IsLocalRing

namespace MatrixLinearNs558

theorem schemes_curves_eq_lem_3102 {A B ι κ : Type} [CommRing A] [CommRing B] (φ : A →+* B) (d : ι → Derivation ℤ A A)
    (δ : ι → Derivation ℤ B B) (hδ : ∀ l a, δ l (φ a) = φ (d l a)) (c : κ → ι) (L : List κ) (h : A) :
    φ (schemesCurvesDef_680 d (L.map c) h) = schemesCurvesDef_680 (δ ∘ c) L (φ h) := by
  induction L with
  | nil => simp [schemesCurvesDef_680]
  | cons i L ih =>
    simp only [schemesCurvesDef_680, List.map_cons, List.foldr_cons, Function.comp_apply] at ih ⊢
    rw [← ih, hδ]

theorem schemes_curves_eq_lem_202 {A B : Type} [CommRing A] [CommRing B] {n : ℕ} (φ : A →+* B) (d : Fin n → Derivation ℤ A A)
    (δ : Fin n → Derivation ℤ B B) (hδ : ∀ l a, δ l (φ a) = φ (d l a)) (p : Fin n → A) :
    φ (matrix_linear_eq_lem_128 d p) = matrix_linear_eq_lem_128 δ fun i => φ (p i) := by
  simp only [matrix_linear_eq_lem_128, RingHom.map_det]
  congr 1
  ext i j
  simp [hδ]

def wittSubspaceDef_102 {r n : ℕ} (l : Fin r ↪ Fin n) : Fin r ⊕ {i // i ∉ Set.range l} ≃ Fin n :=
  haveI := Classical.decPred (· ∈ Set.range l)
  (Equiv.sumCongr (Equiv.ofInjective l l.injective) (Equiv.refl _)).trans (Equiv.sumCompl (· ∈ Set.range l))

@[simp] theorem matrix_linear_eq_lem_5242 {r n : ℕ} (l : Fin r ↪ Fin n) (m : Fin r) : wittSubspaceDef_102 l (Sum.inl m) = l m := by
  simp [wittSubspaceDef_102]

@[simp] theorem matrix_linear_eq_lem_9740 {r n : ℕ} (l : Fin r ↪ Fin n) (c : {i // i ∉ Set.range l}) :
    wittSubspaceDef_102 l (Sum.inr c) = c.1 := by
  simp [wittSubspaceDef_102]

theorem matrix_linear_eq_lem_3468 {B : Type} [CommRing B] {r n : ℕ} (l : Fin r ↪ Fin n) (δ : Fin n → Derivation ℤ B B)
    (u : Fin n → B) (g : Fin r → B) (hu : ∀ m, u (l m) = g m)
    (hw : ∀ i, i ∉ Set.range l → ∀ j, δ j (u i) = if i = j then 1 else 0) : matrix_linear_eq_lem_128 δ u = matrix_linear_eq_lem_128 (δ ∘ l) g := by
  unfold matrix_linear_eq_lem_128
  rw [← Matrix.det_submatrix_equiv_self (wittSubspaceDef_102 l)]
  have h_step_hyp_9594 : (Matrix.of fun i j => δ j (u i)).submatrix (wittSubspaceDef_102 l) (wittSubspaceDef_102 l) =
      Matrix.fromBlocks (Matrix.of fun m m' => (δ ∘ l) m' (g m)) (Matrix.of fun m c => δ c.1 (g m)) 0 1 := by
    ext (s | s) (t | t)
    · simp [hu]
    · simp [hu]
    · have coeff_ne_zero_of_val_lem : s.1 ≠ l t := fun h => s.2 ⟨t, h.symm⟩
      simp [hw s.1 s.2, coeff_ne_zero_of_val_lem]
    · simp [hw s.1 s.2, Matrix.one_apply, Subtype.ext_iff]
  rw [h_step_hyp_9594, Matrix.det_fromBlocks_zero₂₁]
  simp

end MatrixLinearNs558

open MatrixLinearNs558 in
theorem matrix_linear_eq_lem_2524 : MatrixLinearNs558 := by
  intro hB hS hC hV hP A K _ _ _ ρ O n d y p h hdom hy hp h_step_hyp_5298 h_step_hyp_11380 hN
  obtain ⟨R, _, _, _, _, matrix_linear_exists_of_mvpoly_poly_lem_80, polynomial_rings_eq_of_mvpoly_poly_lem_560, hmax, r, z, hz, h_eq_hyp_7968⟩ := hN
  let B := AdicCompletion (maximalIdeal R) R
  let _ : Algebra ℤ B := Ring.toIntAlgebra B
  let φ : A →+* B := algebraMap A B
  have hφ : ∀ a, φ a = algebraMap R B (algebraMap A R a) := fun a => IsScalarTower.algebraMap_apply A R B a
  obtain ⟨δ, hδ⟩ : ∃ δ : Fin n → Derivation ℤ B B, ∀ l a, δ l (φ a) = φ (d l a) := by
    choose abelianHeightsDef_376 h_le_hyp_14022 using fun l => hS A R (d l)
    choose h_eq_hyp_2080 h_step_hyp_56482 using fun l => hC R (maximalIdeal R) (abelianHeightsDef_376 l)
    exact ⟨h_eq_hyp_2080, fun l a => by rw [hφ, hφ, ← h_le_hyp_14022]; exact h_step_hyp_56482 l _⟩
  have : Module.Flat A B := Module.Flat.trans A R B
  have : IsLocalHom φ := by
    refine ⟨fun a ha => ?_⟩
    by_contra hna
    have h1 : algebraMap A R a ∈ maximalIdeal R :=
      hmax ▸ Ideal.mem_map_of_mem _ ((IsLocalRing.mem_maximalIdeal _).2 hna)
    rw [hφ] at ha
    exact (IsLocalRing.mem_maximalIdeal _).1 h1 (isUnit_of_map_unit _ _ ha)
  obtain ⟨F, _, O', ι, ρ', hcomm, h_step_hyp_43680, hcomap⟩ := hV A B K ρ O hdom
  have h_le_hyp_10960 : ∀ a, ρ' (φ a) = ι (ρ a) := fun a => RingHom.congr_fun hcomm a
  have h_mem_hyp_2074 : Ideal.span (Set.range fun i => φ (p i)) = maximalIdeal B := by
    have h_abs_le_hyp_60 : Ideal.map φ (maximalIdeal A) = maximalIdeal B := by
      rw [AdicCompletion.maximalIdeal_eq_map, ← congrArg (Ideal.map (algebraMap R B)) hmax, Ideal.map_map,
        ← IsScalarTower.algebraMap_eq]
    rw [← h_abs_le_hyp_60, ← hp, Ideal.map_span, ← Set.range_comp]
    rfl
  have hunit : IsUnit (matrix_linear_eq_lem_128 δ fun i => φ (p i)) := by
    have := h_step_hyp_5298.map φ
    rwa [schemes_curves_eq_lem_202 φ d δ hδ] at this
  obtain ⟨l, hl⟩ := hP B n r δ (fun i => φ (p i)) z h_mem_hyp_2074 hunit hz
  let v := O'.valuation.comap ρ'
  have h_step_hyp_15238 : Associated (φ h) (∏ i, z i) := by rw [hφ]; exact h_eq_hyp_7968
  have hv1 : ∀ a, v a ≤ 1 := fun a => (O'.valuation_le_one_iff _).2 (h_step_hyp_43680.1 a)
  have hz' : ∀ i, v (z i) ≠ 0 ∧ v (z i) < 1 := by
    intro i
    refine ⟨?_, h_step_hyp_43680.2 (z i) (hz.1 i)⟩
    obtain ⟨w, hw⟩ := h_step_hyp_15238
    have mvpoly_poly_tot_deg_le_lem_206 : ρ' (∏ i, z i) ≠ 0 := by
      rw [← hw, map_mul, h_le_hyp_10960]
      exact mul_ne_zero ((map_ne_zero ι).2 h_step_hyp_11380) ((w.isUnit.map ρ').ne_zero)
    rw [map_prod, Finset.prod_ne_zero_iff] at mvpoly_poly_tot_deg_le_lem_206
    exact (Valuation.ne_zero_iff O'.valuation).2 (mvpoly_poly_tot_deg_le_lem_206 i (Finset.mem_univ i))
  obtain ⟨CoreArithmeticNs428, hlen, coeff_ne_zero_of_val_lem, hineq⟩ := hB B O'.ValueGroup v r (δ ∘ l) z (φ h) hv1 hz' hl h_step_hyp_15238
  let u : Fin n → A := fun i => Sum.elim (fun m => schemesCurvesDef_680 d ((CoreArithmeticNs428 m).map l) h) (fun c => y c.1)
    ((wittSubspaceDef_102 l).symm i)
  have hul : ∀ m, u (l m) = schemesCurvesDef_680 d ((CoreArithmeticNs428 m).map l) h := by
    intro m
    simp only [u, ← matrix_linear_eq_lem_5242 l m, Equiv.symm_apply_apply, Sum.elim_inl]
  have huc : ∀ c : {i // i ∉ Set.range l}, u c.1 = y c.1 := by
    intro c
    simp only [u, ← matrix_linear_eq_lem_9740 l c, Equiv.symm_apply_apply, Sum.elim_inr]
  have matrix_eq_zero_lem_168 : φ (matrix_linear_eq_lem_128 d u) = matrix_linear_eq_lem_128 (δ ∘ l) fun m => schemesCurvesDef_680 (δ ∘ l) (CoreArithmeticNs428 m) (φ h) := by
    rw [schemes_curves_eq_lem_202 φ d δ hδ]
    refine matrix_linear_eq_lem_3468 l δ _ _ (fun m => by rw [hul, schemes_curves_eq_lem_3102 φ d δ hδ]) ?_
    intro i hi j
    rw [show i = (⟨i, hi⟩ : {i // i ∉ Set.range l}).1 from rfl, huc, hδ, hy]
    split_ifs <;> simp
  have hrn : r ≤ n := by simpa using Fintype.card_le_of_embedding l
  refine ⟨u, fun i => ?_, fun h0 => coeff_ne_zero_of_val_lem ?_, ?_⟩
  · rcases hs : (wittSubspaceDef_102 l).symm i with m | c
    · exact Or.inr ⟨(CoreArithmeticNs428 m).map l, by simpa using (hlen m).trans_le hrn, by simp [u, hs]⟩
    · exact Or.inl ⟨c.1, by simp [u, hs]⟩
  · change O'.valuation (ρ' _) = 0
    rw [← matrix_eq_zero_lem_168, h_le_hyp_10960, h0, map_zero, map_zero]
  · have hequiv : (O'.valuation.comap ι).IsEquiv O.valuation :=
      Valuation.isEquiv_of_val_le_one fun x => by
        rw [Valuation.comap_apply, ValuationSubring.valuation_le_one_iff,
          ValuationSubring.valuation_le_one_iff, ← hcomap, ValuationSubring.mem_comap]
    rw [← map_prod O.valuation, ← map_prod ρ, ← map_mul O.valuation, ← map_mul ρ]
    refine (hequiv _ _).1 ?_
    simp only [Valuation.comap_apply, map_mul, ← h_le_hyp_10960, matrix_eq_zero_lem_168]
    change v (φ (∏ i, u i)) ≤ v (φ h) * v (matrix_linear_eq_lem_128 (δ ∘ l) fun m => schemesCurvesDef_680 (δ ∘ l) (CoreArithmeticNs428 m) (φ h))
    rw [map_prod, map_prod, ← (wittSubspaceDef_102 l).prod_comp, Fintype.prod_sum_type]
    simp only [matrix_linear_eq_lem_5242, matrix_linear_eq_lem_9740, hul, huc, schemes_curves_eq_lem_3102 φ d δ hδ]
    calc _ ≤ ∏ m, v (schemesCurvesDef_680 (δ ∘ l) (CoreArithmeticNs428 m) (φ h)) :=
          mul_le_of_le_one_right' (Finset.prod_le_one fun c _ => hv1 _)
      _ ≤ _ := hineq

end Arithmetic2.CompleteVarieties
