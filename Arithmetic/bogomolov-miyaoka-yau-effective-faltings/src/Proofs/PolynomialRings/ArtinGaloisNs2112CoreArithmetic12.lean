import Proofs.ArtinGalois.ArtinGaloisNs2112PolynomialRingsMem
import Proofs.ArtinGalois.ArtinGaloisNs2112ArtinGaloisEqPart4

noncomputable section

namespace Arithmetic2.ArtinGaloisNs2112

open Arithmetic2.V.SchemeSetting

namespace PolynomialRingsNs1276

open MvPolynomial

variable {F L K : Type} [Field F] [Field L] [Field K] [Algebra L K] [Algebra F L] [Algebra F K]
  [IsScalarTower F L K]

def core_arithmetic_prop_lem_12 (X : ArtinGaloisNs80 L K) (F : Type) [Field F] [Algebra F K] : IntermediateField F K :=
  IntermediateField.adjoin F (Set.range X.x)

def convexMeasureDef_26 (X : ArtinGaloisNs80 L K) : ArtinGaloisNs80 F (core_arithmetic_prop_lem_12 X F) where
  M := X.M
  x i := ⟨X.x i, IntermediateField.subset_adjoin F _ ⟨i, rfl⟩⟩
  x_zero := Subtype.ext X.x_zero
  x_ne b h := X.x_ne b (congrArg Subtype.val h)
  adjoin_x := by
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl

theorem mvpoly_poly_iff_lem_16 (X : ArtinGaloisNs80 L K) (a : K) : a ∈ artinGaloisDef_1174 X F ↔ a ∈ core_arithmetic_prop_lem_12 X F := by
  rw [artinGaloisDef_1174, core_arithmetic_prop_lem_12, ← IntermediateField.mem_toSubfield, IntermediateField.adjoin_toSubfield,
    IsScalarTower.algebraMap_eq F L K]
  rfl

theorem mvpoly_poly_exists_lem_72 {ι : Type} (E : IntermediateField F K) (z : ι → E) (P : MvPolynomial ι F) :
    ((aeval z P : E) : K) = aeval (fun i => (z i : K)) (map (algebraMap F L) P) := by
  rw [aeval_map_algebraMap]
  show (E.val.comp (aeval z)) P = _
  rw [MvPolynomial.comp_aeval]; rfl

theorem polynomial_rings_eq_of_mvpoly_poly_lem_74 {ι : Type} (y : ι → F) (P : MvPolynomial ι F) :
    algebraMap F L (aeval y P) = aeval (algebraMap F L ∘ y) (map (algebraMap F L) P) := by
  rw [aeval_map_algebraMap]
  show ((Algebra.ofId F L).comp (aeval y)) P = _
  rw [MvPolynomial.comp_aeval]; rfl

def matrix_linear_prop_of_mvpoly_poly_lem_16 {ι : Type} (φ : L →ₗ[F] F) : MvPolynomial ι L →+ MvPolynomial ι F where
  toFun P := AddMonoidAlgebra.map φ.toAddMonoidHom P
  map_zero' := by ext m; exact map_zero φ
  map_add' P Q := by ext m; exact map_add φ _ _

theorem coeff_eq_of_mvpoly_poly_lem_20 {ι : Type} (φ : L →ₗ[F] F) (P : MvPolynomial ι L) (d : ι →₀ ℕ) :
    (matrix_linear_prop_of_mvpoly_poly_lem_16 φ P).coeff d = φ (P.coeff d) := rfl

theorem polynomial_rings_eq_lem_6324 {ι : Type} (φ : L →ₗ[F] F) (d : ι →₀ ℕ) (c : L) :
    matrix_linear_prop_of_mvpoly_poly_lem_16 φ (monomial d c) = monomial d (φ c) := by
  classical
  ext m
  rw [coeff_eq_of_mvpoly_poly_lem_20, coeff_monomial, coeff_monomial]
  split_ifs <;> simp

theorem polynomial_rings_eq_of_mvpoly_poly_lem_894 {ι : Type} (φ : L →ₗ[F] F) (P : MvPolynomial ι L) (h : MvPolynomial ι F) :
    matrix_linear_prop_of_mvpoly_poly_lem_16 φ (P * map (algebraMap F L) h) = matrix_linear_prop_of_mvpoly_poly_lem_16 φ P * h := by
  induction P using MvPolynomial.induction_on' with
  | monomial d c =>
    induction h using MvPolynomial.induction_on' with
    | monomial e c' =>
      rw [map_monomial, monomial_mul_monomial, polynomial_rings_eq_lem_6324, polynomial_rings_eq_lem_6324, monomial_mul_monomial,
        mul_comm c,
        ← Algebra.smul_def, φ.map_smul, smul_eq_mul, mul_comm]
    | add p q hp hq => rw [map_add, mul_add, map_add, hp, hq, mul_add]
  | add p q hp hq => rw [add_mul, map_add, hp, hq, map_add, add_mul]

theorem sum_eq_lem_186 {ι : Type} (φ : L →ₗ[F] F) (P : MvPolynomial ι L) (y : ι → F) :
    aeval y (matrix_linear_prop_of_mvpoly_poly_lem_16 φ P) = φ (aeval (algebraMap F L ∘ y) P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [polynomial_rings_eq_lem_6324, aeval_monomial, aeval_monomial]
    have h : (d.prod fun i k => (algebraMap F L ∘ y) i ^ k) =
        algebraMap F L (d.prod fun i k => y i ^ k) := by
      rw [map_finsuppProd]; simp
    rw [h]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    rw [mul_comm c, ← Algebra.smul_def, φ.map_smul, smul_eq_mul, mul_comm]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]

theorem mvpoly_poly_eq_lem_660 {ι : Type} (φ : L →ₗ[F] F) {P : MvPolynomial ι L} {e : ℕ}
    (h : P.IsHomogeneous e) : (matrix_linear_prop_of_mvpoly_poly_lem_16 φ P).IsHomogeneous e :=
  fun {d} hd => h fun h0 => hd (by rw [coeff_eq_of_mvpoly_poly_lem_20, h0, map_zero])

theorem polynomial_rings_ne_zero_lem_264 {v : L} (core_arithmetic_eq_lem_15176 : v ≠ 0) : ∃ φ : L →ₗ[F] F, φ v ≠ 0 := by
  by_contra h
  push Not at h
  exact core_arithmetic_eq_lem_15176 ((Module.forall_dual_apply_eq_zero_iff F v).1 h)

theorem polynomial_rings_le_lem_690 (X : ArtinGaloisNs80 L K) {n n' : ℕ} (hn : HasTrdeg L K n) (hn' : HasTrdeg F (core_arithmetic_prop_lem_12 X F) n') :
    n ≤ n' := by
  obtain ⟨s, hs⟩ := hn
  obtain ⟨s', hs'⟩ := hn'
  have : Algebra.IsAlgebraic (Algebra.adjoin L (Set.range X.x)) K := by
    constructor
    intro z
    have hz : z ∈ IntermediateField.adjoin L (Set.range X.x) := X.adjoin_x ▸ trivial
    obtain ⟨r, hr, t, ht, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hz
    by_cases h0 : t = 0
    · rw [h0, div_zero]
      exact isAlgebraic_zero
    · refine ⟨Polynomial.C ⟨t, ht⟩ * Polynomial.X - Polynomial.C ⟨r, hr⟩, fun h => h0 ?_, ?_⟩
      · have h1 := congrArg (Polynomial.coeff · 1) h
        simp at h1
        exact congrArg Subtype.val h1
      · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
        change t * (r / t) - r = 0
        rw [mul_div_cancel₀ _ h0, sub_self]
  obtain ⟨t, primeSpectrumIdealPrimeDef, ht⟩ := exists_isTranscendenceBasis_subset (R := L) (Set.range X.x)
  have h1 : Cardinal.mk t = n := by
    rw [ht.cardinalMk_eq_trdeg, ← hs.cardinalMk_eq_trdeg, Cardinal.mk_fin]
  have hind : AlgebraicIndependent F
      (fun u : t => (⟨u, IntermediateField.subset_adjoin F _ (primeSpectrumIdealPrimeDef u.2)⟩ : core_arithmetic_prop_lem_12 X F)) := by
    apply AlgebraicIndependent.of_comp (core_arithmetic_prop_lem_12 X F).val
    exact ht.1.restrictScalars (algebraMap F L).injective
  have h2 := hind.cardinalMk_le_trdeg
  rw [← hs'.cardinalMk_eq_trdeg, Cardinal.mk_fin, h1] at h2
  exact_mod_cast h2

theorem polynomial_rings_prop_lem_942 (X : ArtinGaloisNs80 L K) (y : Fin (X.M + 1) → F)
    (hy : IsArtinGaloisPropPred76 X (algebraMap F L ∘ y)) : IsArtinGaloisPropPred76 (convexMeasureDef_26 X (F := F)) y := by
  refine ⟨fun h => hy.1 ?_, fun G e hG h0 => ?_⟩
  · funext i
    change algebraMap F L (y i) = 0
    rw [show y i = 0 from congrFun h i, map_zero]
  · apply (algebraMap F L).injective
    rw [map_zero]
    refine (polynomial_rings_eq_of_mvpoly_poly_lem_74 (L := L) (ι := Fin (X.M + 1)) y G).trans ?_
    apply hy.2 _ e (hG.map _)
    have h1 := congrArg Subtype.val h0
    rw [mvpoly_poly_exists_lem_72 (L := L)] at h1
    exact h1

theorem polynomial_rings_eq_of_mvpoly_poly_lem_36 {ι : Type} (φ : L →ₗ[F] F) (P : MvPolynomial ι L) (k : ι) (c : F) :
    matrix_linear_prop_of_mvpoly_poly_lem_16 φ (P * (X k - C (algebraMap F L c))) = matrix_linear_prop_of_mvpoly_poly_lem_16 φ P * (X k - C c) := by
  rw [show (X k - C (algebraMap F L c) : MvPolynomial ι L) = map (algebraMap F L) (X k - C c) by
    simp, polynomial_rings_eq_of_mvpoly_poly_lem_894]

theorem polynomial_rings_prop_of_mvpoly_poly_lem_142 (X : ArtinGaloisNs80 L K) (y : Fin (X.M + 1) → F) {n n' : ℕ} (hle : n ≤ n')
    (hD : ∀ b (φ : L →ₗ[F] F) (G : MvPolynomial (Fin (X.M + 1)) L)
      (G' : MvPolynomial (Fin (X.M + 1)) F), (∀ d, G'.coeff d = φ (G.coeff d)) →
        aeval (fun a => X.x a / X.x b) G = 0 →
          aeval (fun a => X.x a / X.x b) (map (algebraMap F L) G') = 0)
    (hs : IsCoreArithmeticEqZeroPred6 X n (algebraMap F L ∘ y)) : IsCoreArithmeticEqZeroPred6 (convexMeasureDef_26 X (F := F)) n' y := by
  obtain ⟨b, σ, hb, h⟩ := hs
  refine ⟨b, fun j => if hj : (j : ℕ) < n then σ ⟨j, hj⟩ else b, fun h0 => hb ?_,
    fun (i : Fin (X.M + 1)) => ?_⟩
  · change algebraMap F L (y b) = 0
    rw [h0, map_zero]
  obtain ⟨s, r, hs0, hrel⟩ := h i
  simp only [Function.comp_apply, ← map_div₀] at hs0 hrel
  have h_ne_zero_hyp_1960 : aeval (algebraMap F L ∘ fun a => y a / y b) s ≠ 0 := by
    exact hs0
  obtain ⟨φ, hφ⟩ := polynomial_rings_ne_zero_lem_264 (F := F) h_ne_zero_hyp_1960
  refine ⟨matrix_linear_prop_of_mvpoly_poly_lem_16 φ s, fun j => if hj : (j : ℕ) < n then matrix_linear_prop_of_mvpoly_poly_lem_16 φ (r ⟨j, hj⟩) else 0, ?_, ?_⟩
  · exact (sum_eq_lem_186 (ι := Fin (X.M + 1)) φ s (fun a => y a / y b)).trans_ne hφ
  · have key := hD b φ _ _ (fun d => coeff_eq_of_mvpoly_poly_lem_20 φ _ d) hrel
    have hP : matrix_linear_prop_of_mvpoly_poly_lem_16 φ (s * (MvPolynomial.X i - C (algebraMap F L (y i / y b))) -
        ∑ x, r x * (MvPolynomial.X (σ x) - C (algebraMap F L (y (σ x) / y b)))) =
        matrix_linear_prop_of_mvpoly_poly_lem_16 φ s * (MvPolynomial.X i - C (y i / y b)) - ∑ j : Fin n',
          (if hj : (j : ℕ) < n then matrix_linear_prop_of_mvpoly_poly_lem_16 φ (r ⟨j, hj⟩) else 0) *
            (MvPolynomial.X (if hj : (j : ℕ) < n then σ ⟨j, hj⟩ else b) -
              C (y (if hj : (j : ℕ) < n then σ ⟨j, hj⟩ else b) / y b)) := by
      rw [map_sub, map_sum, polynomial_rings_eq_of_mvpoly_poly_lem_36]
      simp only [polynomial_rings_eq_of_mvpoly_poly_lem_36]
      congr 1
      refine Fintype.sum_of_injective (Fin.castLE hle) (Fin.castLE_injective hle) _ _ ?_ ?_
      · intro j hj
        have hj' : ¬ (j : ℕ) < n := fun h' => hj ⟨⟨j, h'⟩, Fin.ext rfl⟩
        simp [hj']
      · intro j
        simp
    rw [hP] at key
    apply Subtype.val_injective
    rw [mvpoly_poly_exists_lem_72 (L := L), ZeroMemClass.coe_zero]
    exact key

theorem polynomial_rings_prop_of_mvpoly_poly_lem_84 (X : ArtinGaloisNs80 L K) (y : Fin (X.M + 1) → F)
    (hy : IsArtinGaloisPropPred76 X (algebraMap F L ∘ y))
    (hD : ∀ (φ : L →ₗ[F] F) (G : MvPolynomial (Fin (X.M + 1)) L)
      (G' : MvPolynomial (Fin (X.M + 1)) F), (∀ d, G'.coeff d = φ (G.coeff d)) →
        aeval X.x G = 0 → aeval X.x (map (algebraMap F L) G') = 0)
    (G H : MvPolynomial (Fin (X.M + 1)) L) (e : ℕ) (hG : G.IsHomogeneous e) (hH : H.IsHomogeneous e)
    (h_matrix_mem_hyp_2 : aeval (algebraMap F L ∘ y) H ≠ 0) (hmem : aeval X.x G / aeval X.x H ∈ core_arithmetic_prop_lem_12 X F) :
    ∃ G' H' : MvPolynomial (Fin (X.M + 1)) F, G'.IsHomogeneous e ∧ H'.IsHomogeneous e ∧
      aeval y H' ≠ 0 ∧
      aeval X.x G / aeval X.x H =
        aeval X.x (map (algebraMap F L) G') / aeval X.x (map (algebraMap F L) H') ∧
      aeval (algebraMap F L ∘ y) G / aeval (algebraMap F L ∘ y) H =
        algebraMap F L (aeval y G' / aeval y H') := by
  have h_step_hyp_45232 : aeval X.x H ≠ 0 := fun h => h_matrix_mem_hyp_2 (hy.2 H e hH h)
  set a := aeval X.x G / aeval X.x H with ha
  obtain ⟨g, h, hh, hgh⟩ : ∃ g h : MvPolynomial (Fin (X.M + 1)) F,
      aeval X.x (map (algebraMap F L) h) ≠ 0 ∧
        a * aeval X.x (map (algebraMap F L) h) = aeval X.x (map (algebraMap F L) g) := by
    obtain ⟨r, hr, t, ht, log_height_finrank_eq_zero_of_mvpoly_poly_lem⟩ := IntermediateField.mem_adjoin_iff_div.1 hmem
    rw [Algebra.adjoin_range_eq_range_aeval] at hr ht
    obtain ⟨g, rfl⟩ := hr
    obtain ⟨h, rfl⟩ := ht
    by_cases h0 : aeval X.x h = 0
    · refine ⟨0, 1, by simp, ?_⟩
      rw [log_height_finrank_eq_zero_of_mvpoly_poly_lem]
      simp [h0]
    · refine ⟨g, h, by rwa [aeval_map_algebraMap], ?_⟩
      rw [aeval_map_algebraMap, aeval_map_algebraMap, log_height_finrank_eq_zero_of_mvpoly_poly_lem]
      exact div_mul_cancel₀ _ h0
  obtain ⟨φ, hφ⟩ := polynomial_rings_ne_zero_lem_264 (F := F) h_matrix_mem_hyp_2
  have h_step_hyp_38298 : aeval y (matrix_linear_prop_of_mvpoly_poly_lem_16 φ H) = φ (aeval (algebraMap F L ∘ y) H) := sum_eq_lem_186 φ H y
  have h_step_hyp_58340 : aeval (algebraMap F L ∘ y) (map (algebraMap F L) (matrix_linear_prop_of_mvpoly_poly_lem_16 φ H)) ≠ 0 := by
    rw [← polynomial_rings_eq_of_mvpoly_poly_lem_74, h_step_hyp_38298]
    exact fun h0 => hφ ((algebraMap F L).injective (by rw [h0, map_zero]))
  have h_step_hyp_60854 : aeval X.x (map (algebraMap F L) (matrix_linear_prop_of_mvpoly_poly_lem_16 φ H)) ≠ 0 :=
    fun h0 => h_step_hyp_58340 (hy.2 _ e ((mvpoly_poly_eq_lem_660 φ hH).map _) h0)
  have hrel : aeval X.x (G * map (algebraMap F L) h - H * map (algebraMap F L) g) = 0 := by
    rw [map_sub, map_mul, map_mul, ← hgh, ha]
    have hGH : aeval X.x G / aeval X.x H * aeval X.x H = aeval X.x G := div_mul_cancel₀ _ h_step_hyp_45232
    linear_combination (-(aeval X.x (map (algebraMap F L) h))) * hGH
  have h_sum_hyp_324 := hD φ _ (matrix_linear_prop_of_mvpoly_poly_lem_16 φ (G * map (algebraMap F L) h - H * map (algebraMap F L) g))
    (fun d => coeff_eq_of_mvpoly_poly_lem_20 φ _ d) hrel
  simp only [map_sub, map_mul, polynomial_rings_eq_of_mvpoly_poly_lem_894] at h_sum_hyp_324
  have h_step_hyp_35994 : a = aeval X.x (map (algebraMap F L) (matrix_linear_prop_of_mvpoly_poly_lem_16 φ G)) /
      aeval X.x (map (algebraMap F L) (matrix_linear_prop_of_mvpoly_poly_lem_16 φ H)) := by
    rw [eq_div_iff h_step_hyp_60854]
    apply mul_right_cancel₀ hh
    linear_combination (aeval X.x (map (algebraMap F L) (matrix_linear_prop_of_mvpoly_poly_lem_16 φ H))) * hgh - h_sum_hyp_324
  refine ⟨matrix_linear_prop_of_mvpoly_poly_lem_16 φ G, matrix_linear_prop_of_mvpoly_poly_lem_16 φ H, mvpoly_poly_eq_lem_660 φ hG, mvpoly_poly_eq_lem_660 φ hH, h_step_hyp_38298 ▸ hφ, h_step_hyp_35994, ?_⟩
  have h_ne_zero_hyp_1812 : aeval X.x G = a * aeval X.x H := by rw [ha, div_mul_cancel₀ _ h_step_hyp_45232]
  have h_step_hyp_12148 : aeval X.x (map (algebraMap F L) (matrix_linear_prop_of_mvpoly_poly_lem_16 φ G)) =
      a * aeval X.x (map (algebraMap F L) (matrix_linear_prop_of_mvpoly_poly_lem_16 φ H)) := by rw [h_step_hyp_35994, div_mul_cancel₀ _ h_step_hyp_60854]
  have core_arithmetic_eq_lem_15176 := hy.2 (G * map (algebraMap F L) (matrix_linear_prop_of_mvpoly_poly_lem_16 φ H) - H * map (algebraMap F L) (matrix_linear_prop_of_mvpoly_poly_lem_16 φ G)) (e + e)
    ((hG.mul ((mvpoly_poly_eq_lem_660 φ hH).map _)).sub (hH.mul ((mvpoly_poly_eq_lem_660 φ hG).map _))) (by
      rw [map_sub, map_mul, map_mul, h_ne_zero_hyp_1812, h_step_hyp_12148]
      ring)
  rw [map_sub, map_mul, map_mul] at core_arithmetic_eq_lem_15176
  rw [map_div₀, polynomial_rings_eq_of_mvpoly_poly_lem_74, polynomial_rings_eq_of_mvpoly_poly_lem_74, div_eq_div_iff h_matrix_mem_hyp_2 h_step_hyp_58340]
  linear_combination core_arithmetic_eq_lem_15176

end PolynomialRingsNs1276

theorem PolynomialRingsNs1276 : IsArtinGaloisEqPred1434 := by
  intro trdeg simple val_fld_3566 definition L K _ _ _ _ X hX
  classical
  choose A hA using definition L K
  refine ⟨A _ X.x ∪ Finset.univ.biUnion (fun b => A _ (fun i => X.x i / X.x b)), ?_⟩
  intro F _ _ hF y hy
  let _ : Algebra F K := ((algebraMap L K).comp (algebraMap F L)).toAlgebra
  have : IsScalarTower F L K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : CharZero F := RingHom.charZero (algebraMap F L)
  obtain ⟨n, hn⟩ := trdeg L K ⟨X⟩
  obtain ⟨n', hn'⟩ := trdeg F (PolynomialRingsNs1276.core_arithmetic_prop_lem_12 X F) ⟨PolynomialRingsNs1276.convexMeasureDef_26 X⟩
  have hle := PolynomialRingsNs1276.polynomial_rings_le_lem_690 X hn hn'
  have hs := PolynomialRingsNs1276.polynomial_rings_prop_of_mvpoly_poly_lem_142 X y hle
    (fun b => hA _ (fun i => X.x i / X.x b) F (fun a ha => hF a
      (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨b, Finset.mem_univ _, ha⟩))))
    (simple L K X n _ hn hX hy)
  obtain ⟨A', φ', zmodDef_48, prop_fld_860⟩ := val_fld_3566 F (PolynomialRingsNs1276.core_arithmetic_prop_lem_12 X F)
    (PolynomialRingsNs1276.convexMeasureDef_26 X) n' y hn' (PolynomialRingsNs1276.polynomial_rings_prop_lem_942 X y hy) hs
  let f : PolynomialRingsNs1276.core_arithmetic_prop_lem_12 X F →+* K := algebraMap (PolynomialRingsNs1276.core_arithmetic_prop_lem_12 X F) K
  let e := A'.equivMapOfInjective f f.injective
  have key : ∀ (a' : PolynomialRingsNs1276.core_arithmetic_prop_lem_12 X F) (h : a' ∈ A') (c : K) (hc : c = f a')
      (h2 : c ∈ A'.map f), (φ'.comp e.symm.toRingHom) ⟨c, h2⟩ = φ' ⟨a', h⟩ := by
    intro a' h c hc h2
    subst hc
    have h3 : e.symm ⟨f a', h2⟩ = ⟨a', h⟩ := by
      rw [RingEquiv.symm_apply_eq]
      exact Subtype.ext rfl
    change φ' (e.symm ⟨f a', h2⟩) = _
    rw [h3]
  refine ⟨A'.map f, φ'.comp e.symm.toRingHom, ?_, ?_⟩
  · intro a ha
    rw [PolynomialRingsNs1276.mvpoly_poly_iff_lem_16] at ha
    rcases zmodDef_48 ⟨a, ha⟩ with h | ⟨h, h0⟩
    · exact Or.inl (Subring.mem_map.2 ⟨_, h, rfl⟩)
    · have hinv : a⁻¹ = f (⟨a, ha⟩⁻¹) := by
        rw [map_inv₀]
        rfl
      refine Or.inr ⟨hinv ▸ Subring.mem_map.2 ⟨_, h, rfl⟩, ?_⟩
      rw [key _ h _ hinv]
      exact h0
  · intro G H e' hG hH h_matrix_mem_hyp_2 hmem
    rw [PolynomialRingsNs1276.mvpoly_poly_iff_lem_16] at hmem
    obtain ⟨G', H', hG', h_lt_hyp_1960, h_step_hyp_38298, hx, hyv⟩ := PolynomialRingsNs1276.polynomial_rings_prop_of_mvpoly_poly_lem_84 X y hy
      (hA _ X.x F (fun a ha => hF a (Finset.mem_union_left _ ha))) G H e' hG hH h_matrix_mem_hyp_2 hmem
    obtain ⟨h, core_arithmetic_eq_lem_15176⟩ := prop_fld_860 G' H' e' hG' h_lt_hyp_1960 h_step_hyp_38298
    have hf : MvPolynomial.aeval X.x G / MvPolynomial.aeval X.x H =
        f (MvPolynomial.aeval (PolynomialRingsNs1276.convexMeasureDef_26 X).x G' /
          MvPolynomial.aeval (PolynomialRingsNs1276.convexMeasureDef_26 X).x H') := by
      have hcoe : ∀ P : MvPolynomial (Fin (X.M + 1)) F,
          f (MvPolynomial.aeval (PolynomialRingsNs1276.convexMeasureDef_26 X).x P) =
            MvPolynomial.aeval X.x (MvPolynomial.map (algebraMap F L) P) :=
        fun P => PolynomialRingsNs1276.mvpoly_poly_exists_lem_72 (L := L) _ _ P
      rw [map_div₀, hcoe, hcoe, hx]
    refine ⟨hf ▸ Subring.mem_map.2 ⟨_, h, rfl⟩, ?_⟩
    rw [key _ h _ hf, core_arithmetic_eq_lem_15176]
    exact hyv.symm

end Arithmetic2.ArtinGaloisNs2112
