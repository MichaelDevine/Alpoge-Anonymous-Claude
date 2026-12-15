module
public import Proofs.WittSubspace.LogCotangentIntegralAt
public import Proofs.PolynomialRings.LogCotangentTransferPolynomialRingsEq
public import Proofs.WittSubspace.WittSubspaceNs418WittSubspaceLe
public import Proofs.PolynomialRings.WittSubspaceNs418PolynomialRingsMem
public import Proofs.ArtinGalois.WittSubspaceNs418WittSubspaceEq
public import Proofs.ArtinGalois.WittSubspaceNs418PolynomialRingsEq
public import Proofs.WittSubspace.WittSubspaceNs418MatrixDetProd

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open Module MvPolynomial AbcStatement NumberField MatrixLinearNs1810

namespace WittSubspaceNs418

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_662 {R S σ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : S) (x : σ → S) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have IsPolyCoeffNatDegLePred6 : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, IsPolyCoeffNatDegLePred6]
  ring

set_option maxHeartbeats 1000000 in
theorem witt_subspace_prop_of_mvpoly_poly_lem_346 (h_step_hyp_39358 : IsInfPlaceExistsPred4) {k : Type} [Field k] [NumberField k] {r : ℕ} {ι : Type}
    {ρ : ι → MvPolynomial (Fin (r + 1)) k} (hρ : Homogeneous2 ρ) (ω : PolynomialRingsNs1216 ρ) {E C : Type} [Field E] [Field C]
    [Algebra k E] [Algebra.IsAlgebraic k E] [Algebra E C] [Algebra k C] [IsScalarTower k E C] {N p : ℕ}
    (n : Fin (N + 1) → ℕ) (o : Fin (N + 1) → Fin (r + 1)) (y : Fin (N + 1) × Fin (r + 1) → C)
    (lam : Fin p → Fin ω.g → E) (w : Derivation E C C → Fin p → C)
    (hy : ∀ j, 0 < n j ∧ ω.IsAbelianHeightsEqZeroPred8 (o j) (fun l => y (j, l)) ∧
      ∀ (D : Derivation E C C) i, ∑ a, lam i a • ω.value_2 a (o j) (fun l => y (j, l)) D = n j • w D i)
    (coeff_ne_zero_of_val_lem : ∃ D : Derivation E C C, D ≠ 0) (hinj : ∀ D, w D = 0 → D = 0) (h_scheme_eq_hyp_10 : ∀ D, MatrixLinearNs836 w D → D = 0)
    (F : IntermediateField k E) [FiniteDimensional k F] (T : Finset E) :
    ∃ q : MvPolynomial (Fin (N + 1) × Fin (r + 1)) E, aeval y q ≠ 0 ∧
      ∀ z : Fin (N + 1) × Fin (r + 1) → E, (∀ i, z i ∈ F) → PolynomialRingsNs808 E y z → aeval z q ≠ 0 →
        ∃ O : ValuationSubring E, (∀ t ∈ T, t ∈ O) ∧ ∀ j, ¬ IntegralAt ω.Λ O fun l => z (j, l) := by
  classical
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  haveI : CharZero C := charZero_of_injective_algebraMap (algebraMap E C).injective
  haveI : Algebra.IsAlgebraic ℚ E := Algebra.IsAlgebraic.trans ℚ k E
  have hE : ∀ e : E, IsAlgebraic ℚ (algebraMap E C e) := fun e => (Algebra.IsAlgebraic.isAlgebraic e).algebraMap
  let matrixLinearDef_962 := Module.finBasis ℚ k
  let γ₀ : Fin (finrank ℚ k + p * ω.g) → E := Fin.append (fun i => algebraMap k E (matrixLinearDef_962 i))
    fun t => lam (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2
  let h_step_hyp_54090 : Fin (finrank ℚ k + p * ω.g) → E := fun j => if γ₀ j = 0 then 1 else γ₀ j
  let γ : Fin (finrank ℚ k + p * ω.g) → C := fun j => algebraMap E C (h_step_hyp_54090 j)
  have hγ : ∀ j, γ j ≠ 0 := fun j => by
    simp only [γ, h_step_hyp_54090, ne_eq, map_eq_zero_iff _ (algebraMap E C).injective]
    split_ifs with h
    · exact one_ne_zero
    · exact h
  have h_step_hyp_46566 : ∀ j, algebraMap E C (γ₀ j) ∈ Algebra.adjoin ℚ (Set.range γ) := by
    intro j
    by_cases h : γ₀ j = 0
    · rw [h, map_zero]; exact zero_mem _
    · exact Algebra.subset_adjoin ⟨j, by simp [γ, h_step_hyp_54090, h]⟩
  have val_fld_4140 : ∀ i a, algebraMap E C (lam i a) ∈ Algebra.adjoin ℚ (Set.range γ) := by
    intro i a
    have h := h_step_hyp_46566 (Fin.natAdd _ (finProdFinEquiv (i, a)))
    simp only [γ₀, Fin.append_right, Equiv.symm_apply_apply] at h
    exact h
  have hk : ∀ t : k, algebraMap k C t ∈ Algebra.adjoin ℚ (Set.range γ) := by
    intro t
    rw [← matrixLinearDef_962.sum_repr t, map_sum]
    refine sum_mem fun i _ => ?_
    rw [map_rat_smul]
    refine Subalgebra.smul_mem _ ?_ _
    simpa [γ₀, IsScalarTower.algebraMap_apply k E C] using h_step_hyp_46566 (Fin.castAdd _ i)
  let e := cardDef_6 (N := N) (o 0)
  let y' : Fin (N * (r + 1) + r + 1) → C := fun i => y (e i)
  have hyo : y' 0 = 1 := by simp only [y', e, polynomial_rings_eq_lem_7410]; exact (hy 0).2.1.2.1
  set K₀ := SchemesCurvesStruct8 y' γ with hK₀
  have h_step_hyp_17542 : ∀ matrix_det_prod_ne_zero_lem, y matrix_det_prod_ne_zero_lem ∈ K₀ := fun matrix_det_prod_ne_zero_lem => by
    simpa [y'] using polynomial_rings_mem_lem_98 y' γ (e.symm matrix_det_prod_ne_zero_lem)
  have hGK : Algebra.adjoin ℚ (Set.range γ) ≤ K₀.toSubalgebra :=
    Algebra.adjoin_le (Set.range_subset_iff.2 fun j => polynomial_rings_mem_lem_638 y' γ j)
  have core_arithmetic_le_lem_1142 : (n 0 : C) ≠ 0 := Nat.cast_ne_zero.2 (hy 0).1.ne'
  have hV : ∀ i l, (n 0 : C)⁻¹ * ∑ a, algebraMap E C (lam i a) * aeval (fun m => y (0, m)) (ω.c a (o 0) l) ∈ K₀ :=
    fun i l => mul_mem (inv_mem (natCast_mem _ _)) (sum_mem fun a _ => mul_mem (hGK (val_fld_4140 i a))
      (artin_galois_mem_of_mvpoly_poly_lem_90 K₀.toSubalgebra (fun t => hGK (hk t)) (fun m => h_step_hyp_17542 (0, m)) _))
  let V : Fin p → Fin (r + 1) → K₀ := fun i l => ⟨_, hV i l⟩
  let submoduleDef_176 : Fin (r + 1) → K₀ := fun l => ⟨y (0, l), h_step_hyp_17542 (0, l)⟩
  have h_le_hyp_4532 : ∀ D : Derivation E C C, w D = fun i => ∑ l, (V i l : C) * D (submoduleDef_176 l : C) := by
    intro D
    funext i
    have h := (hy 0).2.2 D i
    rw [nsmul_eq_mul] at h
    have h2 : w D i = (n 0 : C)⁻¹ * ∑ a, lam i a • ω.value_2 a (o 0) (fun l => y (0, l)) D := by
      rw [h, inv_mul_cancel_left₀ core_arithmetic_le_lem_1142]
    rw [h2]
    simp only [PolynomialRingsNs1216.value_2, Algebra.smul_def, Finset.mul_sum, V, submoduleDef_176, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => by ring
  have hfg : ∃ (m : ℕ) (ξ : Fin m → K₀), IntermediateField.adjoin ℚ (Set.range ξ) = ⊤ :=
    ⟨_, _, polynomial_rings_eq_lem_4728 γ hyo⟩
  obtain ⟨h_nonempty_hyp_30, h_step_hyp_3516, h_step_hyp_42880⟩ := polynomial_rings_prop_of_sum_lem_22 K₀ hfg hE V submoduleDef_176 coeff_ne_zero_of_val_lem
    (fun D hD => hinj D (by rw [h_le_hyp_4532]; exact hD)) (fun D hD => h_scheme_eq_hyp_10 D (by rw [funext h_le_hyp_4532]; exact hD))
  have hK : (⊤ : IntermediateField ℚ K₀).FG := by
    obtain ⟨m, ξ, hξ⟩ := hfg
    exact ⟨Finset.univ.image ξ, by simpa using hξ⟩
  obtain ⟨d, deriv_sum_eq_of_coeff_lem, J, hd, -, hind⟩ := matrix_linear_exists_of_sum_lem_6 hK V submoduleDef_176 h_nonempty_hyp_30 h_step_hyp_3516 h_step_hyp_42880
  let P := mvpoly_poly_eq_lem_28 y' γ 0 hyo hγ deriv_sum_eq_of_coeff_lem
  let f : Fin (d + 1) → K₀ := fun s => (Matrix.of fun i t => ∑ l, V (J s i) l * deriv_sum_eq_of_coeff_lem t (submoduleDef_176 l)).det
  let matrix_det_prod_eq_lem_42 : (Fin d → K₀) → K₀ := fun u => (Matrix.of fun i t => deriv_sum_eq_of_coeff_lem t (u i) / u i).det
  have hxK : ∀ j b l, y (j, l) / y (j, b) ∈ K₀ := fun j b l => div_mem (h_step_hyp_17542 _) (h_step_hyp_17542 _)
  let matrixLinearDef_1328 : Fin (N + 1) → Fin (r + 1) → Fin (r + 1) → K₀ := fun j b l => ⟨_, hxK j b l⟩
  let U : Finset K₀ := Finset.univ.image fun q : Fin (N + 1) × Fin (r + 1) × Fin (r + 1) × Fin 2 =>
    matrixLinearDef_1328 q.1 q.2.1 q.2.2.1 + ((q.2.2.2 : ℕ) : K₀)
  have h_le_hyp_10292 : ∀ j b l (ε : Fin 2), matrixLinearDef_1328 j b l + ((ε : ℕ) : K₀) ∈ U := fun j b l ε =>
    Finset.mem_image.2 ⟨(j, b, l, ε), Finset.mem_univ _, rfl⟩
  have hAK : ∀ j b i l,
      ∑ a, algebraMap E C (lam i a) * aeval (fun m => y (j, m) / y (j, b)) (ω.c a b l) ∈ K₀ :=
    fun j b i l => sum_mem fun a _ => mul_mem (hGK (val_fld_4140 i a))
      (artin_galois_mem_of_mvpoly_poly_lem_90 K₀.toSubalgebra (fun t => hGK (hk t)) (fun m => hxK j b m) _)
  let h_step_hyp_30644 : Fin (N + 1) → Fin (r + 1) → Fin p → Fin (r + 1) → K₀ := fun j b i l => ⟨_, hAK j b i l⟩
  let θ : Fin p → Derivation ℚ K₀ K₀ → K₀ := fun i D => ∑ l, V i l * D (submoduleDef_176 l)
  have hθ : ∀ (Δ : Derivation E C C) (D : Derivation ℚ K₀ K₀), (∀ t : K₀, Δ (t : C) = (D t : C)) →
      ∀ i, w Δ i = (θ i D : C) := by
    intro Δ D hΔ i
    rw [h_le_hyp_4532]
    simp only [θ, IntermediateField.coe_sum, IntermediateField.coe_mul, hΔ]
  have matrix_linear_eq_lem_5150 : ∀ j b, y (j, b) ≠ 0 → ∀ ε : Fin (r + 1) → Fin 2, (∀ l ∈ ω.Λ b, ε l = 0) →
      (∀ l ∉ ω.Λ b, matrixLinearDef_1328 j b l + ((ε l : ℕ) : K₀) ≠ 0) → ∀ s, f s = ((n j : K₀)⁻¹) ^ d *
        ∑ τ : Fin d → Fin (r + 1), (∏ i, h_step_hyp_30644 j b (J s i) (τ i) *
          (if τ i ∈ ω.Λ b then 1 else matrixLinearDef_1328 j b (τ i) + ((ε (τ i) : ℕ) : K₀))) *
          matrix_det_prod_eq_lem_42 fun i => matrixLinearDef_1328 j b (τ i) + ((ε (τ i) : ℕ) : K₀) := by
    intro j b hb ε hε0 hε s
    let ℓ : Fin (r + 1) → K₀ := fun l => matrixLinearDef_1328 j b l + ((ε l : ℕ) : K₀)
    let h_step_hyp_6730 : Fin p → Fin (r + 1) → K₀ := fun i l => h_step_hyp_30644 j b i l * (if l ∈ ω.Λ b then 1 else ℓ l)
    have hK : ∀ i D, θ i D = (n j : K₀)⁻¹ * ∑ l, h_step_hyp_30644 j b i l *
        (if l ∈ ω.Λ b then D (matrixLinearDef_1328 j b l) / matrixLinearDef_1328 j b l else D (matrixLinearDef_1328 j b l)) := by
      intro i D
      apply Subtype.val_injective
      rw [witt_subspace_eq_lem_1528 hρ ω n o y lam w hy K₀ hE θ hθ j b hb (hxK j b) D i]
      push_cast
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      split_ifs <;> push_cast <;> rfl
    have h_abs_hyp_36 : ∀ (i : Fin p) (D : Derivation ℚ K₀ K₀) l, h_step_hyp_6730 i l * (D (ℓ l) / ℓ l) =
        h_step_hyp_30644 j b i l * (if l ∈ ω.Λ b then D (matrixLinearDef_1328 j b l) / matrixLinearDef_1328 j b l else D (matrixLinearDef_1328 j b l)) := by
      intro i D l
      by_cases hl : l ∈ ω.Λ b
      · have h0 : ℓ l = matrixLinearDef_1328 j b l := by simp [ℓ, hε0 l hl]
        simp only [h_step_hyp_6730, hl, if_true, mul_one, h0]
      · have hD : D (ℓ l) = D (matrixLinearDef_1328 j b l) := by simp [ℓ]
        simp only [h_step_hyp_6730, hl, if_false]
        rw [hD, mul_assoc, mul_div_cancel₀ _ (hε     l hl)]
    have hh : ∀ i D, θ i D = (n j : K₀)⁻¹ * ∑ l, h_step_hyp_6730 i l * (D (ℓ l) / ℓ l) := fun i D => by
      rw [hK]; exact congrArg _ (Finset.sum_congr rfl fun l _ => (h_abs_hyp_36 i D l).symm)
    exact matrix_det_prod_eq_lem_54 deriv_sum_eq_of_coeff_lem θ _ h_step_hyp_6730 ℓ hh (J s)
  let F' : IntermediateField k E := F ⊔ IntermediateField.adjoin k (Set.range h_step_hyp_54090 ∪ (T : Set E))
  haveI : FiniteDimensional k (IntermediateField.adjoin k (Set.range h_step_hyp_54090 ∪ (T : Set E))) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  haveI : FiniteDimensional k F' := IntermediateField.finiteDimensional_sup _ _
  haveI : CharZero F' := charZero_of_injective_algebraMap (algebraMap k F').injective
  haveI : FiniteDimensional ℚ F' := Module.Finite.trans k F'
  haveI : NumberField F' := ⟨⟩
  have h_mem_hyp_2840 : F ≤ F' := le_sup_left
  have h_step_hyp_12268 : IntermediateField.adjoin k (Set.range h_step_hyp_54090 ∪ (T : Set E)) ≤ F' := le_sup_right
  have h_mem_hyp_3206 : ∀ t ∈ T, t ∈ F' := fun t ht => h_step_hyp_12268 (IntermediateField.subset_adjoin k _ (Or.inr ht))
  have h_mem_hyp_2334 : ∀ i a, lam i a ∈ F' := by
    intro i a
    by_cases h0 : lam i a = 0
    · rw [h0]; exact zero_mem _
    · have h1 : γ₀ (Fin.natAdd _ (finProdFinEquiv (i, a))) = lam i a := by
        simp only [γ₀, Fin.append_right, Equiv.symm_apply_apply]
      refine h_step_hyp_12268 (IntermediateField.subset_adjoin k _ (Or.inl ⟨Fin.natAdd _ (finProdFinEquiv (i, a)), ?_⟩))
      simp only [h_step_hyp_54090, h1, h0, if_false]
  let derivAbsDef_4 : Fin p → Fin ω.g → F' := fun i a => ⟨lam i a, h_mem_hyp_2334 i a⟩
  let cF : Fin ω.g → Fin (r + 1) → Fin (r + 1) → ((Fin (r + 1)) →₀ ℕ) → F' :=
    fun a b l m => algebraMap k F' ((ω.c a b l).coeff m)
  obtain ⟨R, D₀, β, h_step_hyp_14068, hnR, h_le_hyp_866, h_le_hyp_1864, h_eq_hyp_3386, hβ, h_prod_mem_hyp_30⟩ : ∃ (R D₀ : ℕ) (β : ℝ), 0 < R ∧ (∀ j, n j ∣ R) ∧
      n 0 ^ d * D₀ ^ (2 * d) ∣ R ∧ D₀ ∣ R ∧
      (∀ w : FinitePlace F', (∀ i a, w ((D₀ : F') * derivAbsDef_4 i a) ≤ 1) ∧ (∀ a b l m, w ((D₀ : F') * cF a b l m) ≤ 1) ∧
        ∀ t (ht : t ∈ T), w ((D₀ : F') * ⟨t, h_mem_hyp_3206 t ht⟩) ≤ 1) ∧
      (∀ (v : InfinitePlace F') i b l,
        ∑ a, v (derivAbsDef_4 i a) * ∑ m ∈ (ω.c a b l).support, v (cF a b l m) ≤ β) ∧
      ((r + 1 : ℕ) : ℝ) ^ d * (2 * β) ^ d ≤ R := by
    let s₁ : Finset F' := Finset.univ.image fun q : Fin p × Fin ω.g => derivAbsDef_4 q.1 q.2
    let s₂ : Finset F' := Finset.univ.biUnion fun q : Fin ω.g × Fin (r + 1) × Fin (r + 1) =>
      (ω.c q.1 q.2.1 q.2.2).support.image (cF q.1 q.2.1 q.2.2)
    let s₃ : Finset F' := T.attach.image fun t => ⟨t.1, h_mem_hyp_3206 t.1 t.2⟩
    obtain ⟨D₀, h_le_hyp_4174, h_le_hyp_13856⟩ := card_exists_of_log_height_lem (s₁ ∪ s₂ ∪ s₃)
    let β : ℝ := ∑ v : InfinitePlace F', ∑ i : Fin p, ∑ b : Fin (r + 1), ∑ l : Fin (r + 1),
      ∑ a, v (derivAbsDef_4 i a) * ∑ m ∈ (ω.c a b l).support, v (cF a b l m)
    let h_step_hyp_21812 : ℕ := ⌈((r + 1 : ℕ) : ℝ) ^ d * (2 * β) ^ d⌉₊ + 1
    have hnpos : 0 < ∏ j, n j := Finset.prod_pos fun j _ => (hy j).1
    have h0 : ∀ (v : InfinitePlace F') i b l,
        0 ≤ ∑ a, v (derivAbsDef_4 i a) * ∑ m ∈ (ω.c a b l).support, v (cF a b l m) := fun v i b l =>
      Finset.sum_nonneg fun a _ => mul_nonneg (apply_nonneg _ _) (Finset.sum_nonneg fun m _ => apply_nonneg _ _)
    refine ⟨(∏ j, n j) ^ d * D₀ ^ (2 * d) * h_step_hyp_21812, D₀, β,
      Nat.mul_pos (Nat.mul_pos (pow_pos hnpos _) (pow_pos h_le_hyp_4174 _)) (Nat.succ_pos _), fun j => ?_, ?_, ?_,
      fun w => ⟨fun i a => ?_, fun a b l m => ?_, fun t ht => ?_⟩, fun v i b l => ?_, ?_⟩
    · exact (((Finset.dvd_prod_of_mem n (Finset.mem_univ j)).trans (dvd_pow_self _ hd.ne')).mul_right _).mul_right _
    · exact (mul_dvd_mul (pow_dvd_pow_of_dvd (Finset.dvd_prod_of_mem n (Finset.mem_univ 0)) d) dvd_rfl).mul_right _
    · exact ((dvd_pow_self D₀ (by omega)).mul_left _).mul_right _
    · exact h_le_hyp_13856 w _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image.2 ⟨(i, a), Finset.mem_univ _, rfl⟩)))
    · by_cases hm : m ∈ (ω.c a b l).support
      · exact h_le_hyp_13856 w _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.2
          ⟨(a, b, l), Finset.mem_univ _, Finset.mem_image.2 ⟨m, hm, rfl⟩⟩)))
      · rw [show cF a b l m = 0 by simp [cF, MvPolynomial.notMem_support_iff.1 hm], mul_zero, map_zero]
        exact zero_le_one
    · exact h_le_hyp_13856 w _ (Finset.mem_union_right _ (Finset.mem_image.2 ⟨⟨t, ht⟩, Finset.mem_attach _ _, rfl⟩))
    · refine le_trans ?_ (Finset.single_le_sum (fun v' _ => Finset.sum_nonneg fun i' _ =>
        Finset.sum_nonneg fun b' _ => Finset.sum_nonneg fun l' _ => h0 v' i' b' l') (Finset.mem_univ v))
      refine le_trans ?_ (Finset.single_le_sum (fun i' _ => Finset.sum_nonneg fun b' _ =>
        Finset.sum_nonneg fun l' _ => h0 v i' b' l') (Finset.mem_univ i))
      refine le_trans ?_ (Finset.single_le_sum (fun b' _ => Finset.sum_nonneg fun l' _ => h0 v i b' l')
        (Finset.mem_univ b))
      exact Finset.single_le_sum (fun l' _ => h0 v i b l') (Finset.mem_univ l)
    · have h1 : ((r + 1 : ℕ) : ℝ) ^ d * (2 * β) ^ d ≤ h_step_hyp_21812 :=
        (Nat.le_ceil _).trans (Nat.cast_le.2 (Nat.le_succ _))
      have h2 : (1 : ℝ) ≤ (((∏ j, n j) ^ d * D₀ ^ (2 * d) : ℕ) : ℝ) := by
        exact Nat.one_le_cast.2 (Nat.mul_pos (pow_pos hnpos _) (pow_pos h_le_hyp_4174 _))
      calc _ ≤ (h_step_hyp_21812 : ℝ) := h1
        _ ≤ (((∏ j, n j) ^ d * D₀ ^ (2 * d) : ℕ) : ℝ) * (h_step_hyp_21812 : ℝ) :=
          le_mul_of_one_le_left (Nat.cast_nonneg _) h2
        _ = _ := by push_cast; ring
  obtain ⟨𝒢, h𝒢⟩ := h_step_hyp_39358 P f hd hind U R h_step_hyp_14068 F'
  let S : Finset K₀ := 𝒢 ∪ Finset.univ.image f ∪
    (Finset.univ.image fun u : Fin d → U => matrix_det_prod_eq_lem_42 fun i => (u i : K₀)) ∪
    (Finset.univ.image fun q : Fin (N + 1) × Fin (r + 1) × Fin (r + 1) => matrixLinearDef_1328 q.1 q.2.1 q.2.2) ∪
    (Finset.univ.image fun q : Fin (N + 1) × Fin (r + 1) × Fin p × Fin (r + 1) =>
      h_step_hyp_30644 q.1 q.2.1 q.2.2.1 q.2.2.2)
  let A := Algebra.adjoin ℚ (S : Set K₀)
  have hSA : ∀ t ∈ S, t ∈ A := fun t ht => Algebra.subset_adjoin ht
  have h_mem_hyp_260 : ∀ g ∈ 𝒢, g ∈ A := fun g hg => hSA g (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_left _ hg))))
  have hfA : ∀ s, f s ∈ A := fun s => hSA _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ s))))))
  have h_step_hyp_4882 : ∀ u : Fin d → K₀, (∀ i, u i ∈ U) → matrix_det_prod_eq_lem_42 u ∈ A := fun u hu => hSA _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_image.2 ⟨fun i => ⟨u i, hu i⟩, Finset.mem_univ _, rfl⟩))))
  have hxA : ∀ j b l, matrixLinearDef_1328 j b l ∈ A := fun j b l => hSA _ (Finset.mem_union_left _ (Finset.mem_union_right _
    (Finset.mem_image.2 ⟨(j, b, l), Finset.mem_univ _, rfl⟩)))
  have h_mem_hyp_3130 : ∀ j b i l, h_step_hyp_30644 j b i l ∈ A := fun j b i l => hSA _ (Finset.mem_union_right _
    (Finset.mem_image.2 ⟨(j, b, i, l), Finset.mem_univ _, rfl⟩))
  have h_mem_hyp_414 : ∀ j, h_step_hyp_54090 j ∈ F'.toSubfield := fun j => h_step_hyp_12268 (IntermediateField.subset_adjoin k _ (Or.inl ⟨j, rfl⟩))
  obtain ⟨q, hq, hqz⟩ := polynomial_rings_mem_of_mvpoly_poly_lem_32 K₀.val.toRingHom y F'.toSubfield S fun t _ =>
    mvpoly_poly_ne_zero_lem_52 y e h_step_hyp_54090 F'.toSubfield h_mem_hyp_414 t.2
  refine ⟨q, hq, fun z h_step_hyp_12176 hzs h_step_hyp_13402 => ?_⟩
  obtain ⟨φ, h_step_hyp_12420, hφ⟩ := hqz z (fun i => h_mem_hyp_2840 (h_step_hyp_12176 i)) hzs h_step_hyp_13402
  by_contra hcon
  push_neg at hcon
  let φ' : A →+* F' := φ.codRestrict F' h_step_hyp_12420
  let wittSubspaceDef_942 : Arithmetic2.V.CoreArithmeticNs62 K₀ F' := ⟨A.toSubring, φ'⟩
  have zmodDef_48 : ∀ t (ht : t ∈ A), wittSubspaceDef_942.val t = φ' ⟨t, ht⟩ := fun t ht => dif_pos ht
  have hch : ∀ t (ht : t ∈ A) (MatrixLinearNs2128 MatrixLinearNs1438 : MvPolynomial (Fin (N + 1) × Fin (r + 1)) E), aeval y MatrixLinearNs1438 ≠ 0 →
      (t : C) * aeval y MatrixLinearNs1438 = aeval y MatrixLinearNs2128 → ((φ' ⟨t, ht⟩ : F') : E) * aeval z MatrixLinearNs1438 = aeval z MatrixLinearNs2128 :=
    fun t ht MatrixLinearNs2128 MatrixLinearNs1438 h1 h2 => hφ ⟨t, ht⟩ MatrixLinearNs2128 MatrixLinearNs1438 h1 h2
  let IsMatrixLinearExistsPred640 : Fin (N + 1) × Fin (r + 1) → F' := fun i => ⟨z i, h_mem_hyp_2840 (h_step_hyp_12176 i)⟩
  have hyz : ∀ i, z i ≠ 0 → y i ≠ 0 := fun i hz hy0 => hz (by simpa using hzs (X i) (by simpa using hy0))
  have h_coeff_ne_hyp : z (0, o 0) = 1 := by
    have h := hzs (X (0, o 0) - 1) (by simp [(hy 0).2.1.2.1])
    simpa [sub_eq_zero] using h
  have h_step_hyp_52698 : ∀ j b l, z (j, b) ≠ 0 → φ' ⟨matrixLinearDef_1328 j b l, hxA j b l⟩ = IsMatrixLinearExistsPred640 (j, l) / IsMatrixLinearExistsPred640 (j, b) := by
    intro j b l hb
    have h := hch _ (hxA j b l) (X (j, l)) (X (j, b)) (by simpa using hyz _ hb)
      (by simp [matrixLinearDef_1328, div_mul_cancel₀ _ (hyz _ hb)])
    simp only [aeval_X] at h
    apply Subtype.ext
    show ((φ' ⟨matrixLinearDef_1328 j b l, hxA j b l⟩ : F') : E) = z (j, l) / z (j, b)
    exact eq_div_of_mul_eq hb h
  have hφA : ∀ j b i l, z (j, b) ≠ 0 → φ' ⟨h_step_hyp_30644 j b i l, h_mem_hyp_3130 j b i l⟩ =
      ∑ a, derivAbsDef_4 i a * aeval (fun m => IsMatrixLinearExistsPred640 (j, m) / IsMatrixLinearExistsPred640 (j, b)) (ω.c a b l) := by
    intro j b i l hb
    have hyb := hyz _ hb
    let MatrixLinearNs2128 : MvPolynomial (Fin (N + 1) × Fin (r + 1)) E := ∑ a, MvPolynomial.C (lam i a) *
      rename (fun m => (j, m)) (MvPolynomial.map (algebraMap k E) (ω.c a b l))
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ {L : Type} [Field L] [Algebra E L] [Algebra k L] [IsScalarTower k E L]
        (x : Fin (N + 1) × Fin (r + 1) → L),
        aeval x MatrixLinearNs2128 = ∑ a, algebraMap E L (lam i a) * aeval (fun m => x (j, m)) (ω.c a b l) := by
      intro L _ _ _ _ x
      simp [MatrixLinearNs2128, aeval_rename, Function.comp_def, aeval_map_algebraMap]
    have hom : ∀ {L : Type} [Field L] [Algebra k L] (a : Fin ω.g) (x : Fin (r + 1) → L) (t : L),
        aeval (fun m => x m / t) (ω.c a b l) = t⁻¹ ^ ω.M * aeval x (ω.c a b l) := by
      intro L _ _ a x t
      rw [show (fun m => x m / t) = t⁻¹ • x from funext fun m => by simp [div_eq_inv_mul]]
      exact polynomial_rings_eq_of_mvpoly_poly_lem_662 (ω.homogeneous a b l) _ _
    have h := hch _ (h_mem_hyp_3130 j b i l) MatrixLinearNs2128 (X (j, b) ^ ω.M) (by simpa using pow_ne_zero ω.M hyb) (by
      rw [matrix_linear_eq_of_mvpoly_poly_lem_12]
      simp only [map_pow, aeval_X, h_step_hyp_30644, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hom a (fun m => y (j, m)) (y (j, b)), inv_pow]
      field_simp)
    rw [matrix_linear_eq_of_mvpoly_poly_lem_12] at h
    simp only [map_pow, aeval_X, Algebra.algebraMap_self, RingHom.id_apply] at h
    apply Subtype.ext
    have hcoe : ((∑ a, derivAbsDef_4 i a * aeval (fun m => IsMatrixLinearExistsPred640 (j, m) / IsMatrixLinearExistsPred640 (j, b)) (ω.c a b l) : F') : E) =
        ∑ a, lam i a * aeval (fun m => z (j, m) / z (j, b)) (ω.c a b l) := by
      change F'.val _ = _
      simp only [map_sum, map_mul, comp_aeval_apply, map_div₀]
      rfl
    rw [hcoe]
    simp only [hom _ (fun m => z (j, m)) (z (j, b))]
    rw [show (∑ a, lam i a * ((z (j, b))⁻¹ ^ ω.M * aeval (fun m => z (j, m)) (ω.c a b l))) =
        (∑ a, lam i a * aeval (fun m => z (j, m)) (ω.c a b l)) * (z (j, b))⁻¹ ^ ω.M by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => by ring]
    rw [← h, inv_pow, mul_inv_cancel_right₀ (pow_ne_zero _ hb)]
  have h_step_hyp_54152 : ∀ j b l (ε : Fin 2) (h : matrixLinearDef_1328 j b l + ((ε : ℕ) : K₀) ∈ A), z (j, b) ≠ 0 →
      φ' ⟨_, h⟩ = IsMatrixLinearExistsPred640 (j, l) / IsMatrixLinearExistsPred640 (j, b) + ((ε : ℕ) : F') := by
    intro j b l ε h hb
    have h1 : (⟨_, h⟩ : A) = ⟨matrixLinearDef_1328 j b l, hxA j b l⟩ + ((ε : ℕ) : A) := Subtype.ext (by simp)
    rw [h1, map_add, map_natCast, h_step_hyp_52698 j b l hb]
  have h_le_hyp_7590 : ∀ j b l (ε : Fin 2), matrixLinearDef_1328 j b l + ((ε : ℕ) : K₀) ∈ A := fun j b l ε =>
    add_mem (hxA j b l) (natCast_mem _ _)
  have hloc : ∀ j b, z (j, b) ≠ 0 → ∀ ε : Fin (r + 1) → Fin 2, (∀ l ∈ ω.Λ b, ε l = 0) →
      (∀ l ∉ ω.Λ b, matrixLinearDef_1328 j b l + ((ε l : ℕ) : K₀) ≠ 0) → ∀ s, wittSubspaceDef_942.val (f s) =
        ∑ τ : Fin d → Fin (r + 1), ((n j : F')⁻¹ ^ d * ∏ i, (∑ a, derivAbsDef_4 (J s i) a *
          aeval (fun m => IsMatrixLinearExistsPred640 (j, m) / IsMatrixLinearExistsPred640 (j, b)) (ω.c a b (τ i))) *
            (if τ i ∈ ω.Λ b then 1 else IsMatrixLinearExistsPred640 (j, τ i) / IsMatrixLinearExistsPred640 (j, b) + ((ε (τ i) : ℕ) : F'))) *
          wittSubspaceDef_942.val (matrix_det_prod_eq_lem_42 fun i => matrixLinearDef_1328 j b (τ i) + ((ε (τ i) : ℕ) : K₀)) := by
    intro j b hb ε hε0 hε s
    have h_exp_le_hyp_114 := matrix_linear_eq_lem_5150 j b (hyz _ hb) ε hε0 hε s
    let g : Fin (r + 1) → A := fun l => if l ∈ ω.Λ b then 1 else ⟨_, h_le_hyp_7590 j b l (ε l)⟩
    have hg : ∀ l, (g l : K₀) = if l ∈ ω.Λ b then 1 else matrixLinearDef_1328 j b l + ((ε l : ℕ) : K₀) := fun l => by
      by_cases h : l ∈ ω.Λ b <;> simp [g, h]
    have hφg : ∀ l, φ' (g l) = if l ∈ ω.Λ b then 1 else IsMatrixLinearExistsPred640 (j, l) / IsMatrixLinearExistsPred640 (j, b) + ((ε l : ℕ) : F') := fun l => by
      by_cases h : l ∈ ω.Λ b
      · simp [g, h]
      · simp only [g, h, if_false]; exact h_step_hyp_54152 j b l (ε l) _ hb
    have key : (⟨f s, hfA s⟩ : A) = algebraMap ℚ A ((n j : ℚ)⁻¹) ^ d * ∑ τ : Fin d → Fin (r + 1),
        (∏ i, (⟨h_step_hyp_30644 j b (J s i) (τ i), h_mem_hyp_3130 _ _ _ _⟩ : A) * g (τ i)) *
        ⟨matrix_det_prod_eq_lem_42 fun i => matrixLinearDef_1328 j b (τ i) + ((ε (τ i) : ℕ) : K₀), h_step_hyp_4882 _ fun i => h_le_hyp_10292 _ _ _ _⟩ := by
      apply Subtype.ext
      rw [show ((⟨f s, hfA s⟩ : A) : K₀) = f s from rfl, h_exp_le_hyp_114]
      push_cast [hg]
      rfl
    rw [zmodDef_48 _ (hfA s), key]
    simp only [map_mul, map_pow, map_sum, map_prod, RingHom.map_rat_algebraMap, hφg]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [zmodDef_48 _ (h_step_hyp_4882 _ fun i => h_le_hyp_10292 _ _ _ _)]
    simp only [fun i => hφA j b (J s i) (τ i) hb, map_inv₀, map_natCast]
    ring
  have log_height_abs_le_lem : ∀ (w : FinitePlace F') (m : ℕ), w (m : F') ≤ 1 := fun w m =>
    witt_subspace_le_of_fin_place_lem_64 w (by simpa using isIntegral_algebraMap (R := ℤ) (A := F') (x := (m : ℤ)))
  have h_step_hyp_36248 : IsMatrixLinearExistsPred640 (0, o 0) = 1 := Subtype.ext h_coeff_ne_hyp
  let h_step_hyp_6164 : Fin (r + 1) → Fin (r + 1) → Fin 2 := fun b l => if l ∉ ω.Λ b ∧ matrixLinearDef_1328 0 b l = 0 then 1 else 0
  have h_mem_hyp_3260 : ∀ b, ∀ l ∈ ω.Λ b, h_step_hyp_6164 b l = 0 := fun b l hl => by simp [h_step_hyp_6164, hl]
  have h_step_hyp_37180 : ∀ b, ∀ l ∉ ω.Λ b, matrixLinearDef_1328 0 b l + ((h_step_hyp_6164 b l : ℕ) : K₀) ≠ 0 := fun b l hl => by
    by_cases h : matrixLinearDef_1328 0 b l = 0 <;> simp [h_step_hyp_6164, hl, h]
  have hinf : ∀ v : InfinitePlace F', ∃ u : Fin d → K₀, (∀ t, u t ∈ U) ∧
      ∀ i, v (wittSubspaceDef_942.val (f i)) ≤ R * v (wittSubspaceDef_942.val (P.matrixDetDef_90 u)) := by
    intro v
    obtain ⟨b, -, hbmax⟩ := Finset.exists_max_image Finset.univ (fun b => v (IsMatrixLinearExistsPred640 (0, b))) Finset.univ_nonempty
    have hb : z (0, b) ≠ 0 := by
      intro h0
      have h1 := hbmax (o 0) (Finset.mem_univ _)
      rw [h_step_hyp_36248, map_one, show IsMatrixLinearExistsPred640 (0, b) = 0 from Subtype.ext h0, map_zero] at h1
      linarith
    have hbF : IsMatrixLinearExistsPred640 (0, b) ≠ 0 := fun h => hb (congrArg Subtype.val h)
    have hvb : 0 < v (IsMatrixLinearExistsPred640 (0, b)) := lt_of_le_of_ne (apply_nonneg _ _) (Ne.symm ((map_ne_zero v).2 hbF))
    have log_height_finrank_le_lem_62 : ∀ l, v (IsMatrixLinearExistsPred640 (0, l) / IsMatrixLinearExistsPred640 (0, b)) ≤ 1 := fun l => by
      rw [map_div₀, div_le_one hvb]; exact hbmax l (Finset.mem_univ _)
    have hA : ∀ (s : Fin (d + 1)) (τ : Fin d → Fin (r + 1)), v ((n 0 : F')⁻¹ ^ d * ∏ i, (∑ a, derivAbsDef_4 (J s i) a *
        aeval (fun m => IsMatrixLinearExistsPred640 (0, m) / IsMatrixLinearExistsPred640 (0, b)) (ω.c a b (τ i))) *
          (if τ i ∈ ω.Λ b then 1 else IsMatrixLinearExistsPred640 (0, τ i) / IsMatrixLinearExistsPred640 (0, b) + ((h_step_hyp_6164 b (τ i) : ℕ) : F'))) ≤ (2 * β) ^ d := by
      intro s τ
      rw [map_mul, map_pow, map_inv₀, InfinitePlace.map_natCast, map_prod]
      have hn1 : ((n 0 : ℝ))⁻¹ ^ d ≤ 1 :=
        pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by exact_mod_cast (hy 0).1))
      have mvpoly_poly_tot_deg_le_lem_206 : ∏ i, v ((∑ a, derivAbsDef_4 (J s i) a * aeval (fun m => IsMatrixLinearExistsPred640 (0, m) / IsMatrixLinearExistsPred640 (0, b)) (ω.c a b (τ i))) *
          (if τ i ∈ ω.Λ b then 1 else IsMatrixLinearExistsPred640 (0, τ i) / IsMatrixLinearExistsPred640 (0, b) + ((h_step_hyp_6164 b (τ i) : ℕ) : F'))) ≤ (2 * β) ^ d := by
        rw [← Fin.prod_const]
        refine Finset.prod_le_prod₀ (fun i _ => apply_nonneg _ _) fun i _ => ?_
        rw [map_mul]
        have h1 : v (∑ a, derivAbsDef_4 (J s i) a * aeval (fun m => IsMatrixLinearExistsPred640 (0, m) / IsMatrixLinearExistsPred640 (0, b)) (ω.c a b (τ i))) ≤ β := by
          refine (AbsoluteValue.sum_le v.1 _ _).trans ((Finset.sum_le_sum fun a _ => ?_).trans (hβ v (J s i) b (τ i)))
          show v (_ * _) ≤ _
          rw [map_mul]
          exact mul_le_mul_of_nonneg_left (witt_subspace_le_of_mvpoly_poly_lem_30 v _ _ log_height_finrank_le_lem_62) (apply_nonneg _ _)
        have h2 : v (if τ i ∈ ω.Λ b then 1 else IsMatrixLinearExistsPred640 (0, τ i) / IsMatrixLinearExistsPred640 (0, b) + ((h_step_hyp_6164 b (τ i) : ℕ) : F')) ≤ 2 := by
          split_ifs
          · rw [map_one]; norm_num
          · refine (AbsoluteValue.add_le v.1 _ _).trans ?_
            show v _ + v _ ≤ 2
            rw [InfinitePlace.map_natCast]
            have : ((h_step_hyp_6164 b (τ i) : ℕ) : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 (h_step_hyp_6164 b (τ i)).isLt
            linarith [log_height_finrank_le_lem_62 (τ i)]
        have h_ne_zero_hyp_1696 : 0 ≤ β := (apply_nonneg _ _).trans h1
        calc v _ * v _ ≤ β * 2 := mul_le_mul h1 h2 (apply_nonneg _ _) h_ne_zero_hyp_1696
          _ = 2 * β := by ring
      calc ((n 0 : ℝ))⁻¹ ^ d * _ ≤ 1 * (2 * β) ^ d :=
            mul_le_mul hn1 mvpoly_poly_tot_deg_le_lem_206 (Finset.prod_nonneg fun i _ => apply_nonneg _ _) zero_le_one
        _ = _ := one_mul _
    obtain ⟨τ, hτ⟩ := card_exists_of_inf_place_sum_lem (S := Fin (d + 1)) (Θ := Fin d → Fin (r + 1)) v (fun s => wittSubspaceDef_942.val (f s)) _ _ _ hA
      (hloc 0 b hb (h_step_hyp_6164 b) (h_mem_hyp_3260 b) (h_step_hyp_37180 b))
    refine ⟨fun i => matrixLinearDef_1328 0 b (τ i) + ((h_step_hyp_6164 b (τ i) : ℕ) : K₀), fun i => h_le_hyp_10292 _ _ _ _, fun s => (hτ s).trans ?_⟩
    have hc : (Fintype.card (Fin d → Fin (r + 1)) : ℝ) * (2 * β) ^ d ≤ R := by simpa using h_prod_mem_hyp_30
    exact mul_le_mul_of_nonneg_right hc (apply_nonneg _ _)
  have hfin : ∀ w : FinitePlace F', ∃ u : Fin d → K₀, (∀ t, u t ∈ U) ∧
      (∀ i, w (R * wittSubspaceDef_942.val (f i)) ≤ w (wittSubspaceDef_942.val (P.matrixDetDef_90 u))) ∧
        (w R = 1 → ∀ t, w (wittSubspaceDef_942.val (u t)) = 1) := by
    intro w
    by_cases hw : w (R : F') = 1
    ·
      obtain ⟨O, hO⟩ := witt_subspace_iff_of_fin_place_lem_10 (E := E) w
      have h_step_hyp_41040 : w (D₀ : F') = 1 := witt_subspace_eq_of_fin_place_lem_70 w h_le_hyp_1864 hw
      have hint : ∀ x : F', w ((D₀ : F') * x) ≤ 1 → w x ≤ 1 := fun x hx => by
        rwa [map_mul, h_step_hyp_41040, one_mul] at hx
      have h_step_hyp_24344 : ∀ t ∈ T, t ∈ O := fun t ht => (hO ⟨t, h_mem_hyp_3206 t ht⟩).2 (hint _ ((h_eq_hyp_3386 w).2.2 t ht))
      obtain ⟨j, b, hΛ, hb, h_mem_hyp_3294⟩ := hcon O h_step_hyp_24344
      have log_height_finrank_le_lem_62 : ∀ l, w (IsMatrixLinearExistsPred640 (j, l) / IsMatrixLinearExistsPred640 (j, b)) ≤ 1 := fun l => (hO _).1 (by
        rw [map_div₀]; exact h_mem_hyp_3294 l)
      let ε : Fin (r + 1) → Fin 2 := fun l => if w (IsMatrixLinearExistsPred640 (j, l) / IsMatrixLinearExistsPred640 (j, b)) = 1 then 0 else 1
      have hunit : ∀ l, w (IsMatrixLinearExistsPred640 (j, l) / IsMatrixLinearExistsPred640 (j, b) + ((ε l : ℕ) : F')) = 1 := fun l => by
        by_cases h : w (IsMatrixLinearExistsPred640 (j, l) / IsMatrixLinearExistsPred640 (j, b)) = 1
        · have h0 : ε l = 0 := if_pos h
          rw [h0, Fin.val_zero, Nat.cast_zero, add_zero]
          exact h
        · have hlt : w (IsMatrixLinearExistsPred640 (j, l) / IsMatrixLinearExistsPred640 (j, b)) < 1 := lt_of_le_of_ne (log_height_finrank_le_lem_62 l) h
          have h0 : ε l = 1 := if_neg h
          rw [h0, Fin.val_one, Nat.cast_one]
          have h1 := FinitePlace.add_le w (IsMatrixLinearExistsPred640 (j, l) / IsMatrixLinearExistsPred640 (j, b)) 1
          have h2 := FinitePlace.add_le w (IsMatrixLinearExistsPred640 (j, l) / IsMatrixLinearExistsPred640 (j, b) + 1) (-(IsMatrixLinearExistsPred640 (j, l) / IsMatrixLinearExistsPred640 (j, b)))
          rw [map_one] at h1
          rw [show IsMatrixLinearExistsPred640 (j, l) / IsMatrixLinearExistsPred640 (j, b) + 1 + -(IsMatrixLinearExistsPred640 (j, l) / IsMatrixLinearExistsPred640 (j, b)) = 1 by ring, map_one,
            map_neg_eq_map] at h2
          exact le_antisymm (h1.trans (max_le hlt.le le_rfl))
            (not_lt.1 fun hc => absurd h2 (not_le.2 (max_lt hc hlt)))
      have hε : ∀ l ∉ ω.Λ b, matrixLinearDef_1328 j b l + ((ε l : ℕ) : K₀) ≠ 0 := by
        intro l _ h0
        have h1 := h_step_hyp_54152 j b l (ε l) (h_le_hyp_7590 j b l (ε l)) hb
        have h2 : (⟨_, h_le_hyp_7590 j b l (ε l)⟩ : A) = 0 := Subtype.ext h0
        rw [h2, map_zero] at h1
        have h3 := hunit l
        rw [← h1, map_zero] at h3
        exact zero_ne_one h3
      have hε0 : ∀ l ∈ ω.Λ b, ε l = 0 := fun l hl => by rw [hΛ] at hl; simp at hl
      have hA : ∀ (s : Fin (d + 1)) (τ : Fin d → Fin (r + 1)), w ((R : F') * ((n j : F')⁻¹ ^ d *
          ∏ i, (∑ a, derivAbsDef_4 (J s i) a * aeval (fun m => IsMatrixLinearExistsPred640 (j, m) / IsMatrixLinearExistsPred640 (j, b)) (ω.c a b (τ i))) *
            (if τ i ∈ ω.Λ b then 1 else IsMatrixLinearExistsPred640 (j, τ i) / IsMatrixLinearExistsPred640 (j, b) + ((ε (τ i) : ℕ) : F')))) ≤ 1 := by
        intro s τ
        rw [map_mul, hw, one_mul, map_mul, map_pow, map_inv₀, witt_subspace_eq_of_fin_place_lem_70 w (hnR j) hw, inv_one,
          one_pow, one_mul, map_prod]
        refine Finset.prod_le_one₀ (fun i _ => apply_nonneg _ _) fun i _ => ?_
        rw [map_mul, if_neg (by rw [hΛ]; exact Finset.notMem_empty _), hunit, mul_one]
        refine sum_le_of_fin_place_lem_8 w _ _ zero_le_one fun a _ => ?_
        rw [map_mul]
        refine mul_le_one₀ (hint _ ((h_eq_hyp_3386 w).1 _ _)) (apply_nonneg _ _) ?_
        simpa using witt_subspace_le_of_mvpoly_poly_lem_56 w 1 (ω.c a b (τ i)) _
          (fun m => by rw [one_mul]; exact hint _ ((h_eq_hyp_3386 w).2.1 a b _ m)) log_height_finrank_le_lem_62
      obtain ⟨τ, hτ⟩ := witt_subspace_exists_of_fin_place_sum_lem (S := Fin (d + 1)) (Θ := Fin d → Fin (r + 1)) w (fun s => (R : F') * wittSubspaceDef_942.val (f s)) _
        (fun τ => wittSubspaceDef_942.val (matrix_det_prod_eq_lem_42 fun i => matrixLinearDef_1328 j b (τ i) + ((ε (τ i) : ℕ) : K₀))) hA
        (fun s => by rw [hloc j b hb ε hε0 hε s, Finset.mul_sum]; exact Finset.sum_congr rfl fun τ _ => by ring)
      refine ⟨fun i => matrixLinearDef_1328 j b (τ i) + ((ε (τ i) : ℕ) : K₀), fun i => h_le_hyp_10292 _ _ _ _, fun s => hτ s,
        fun _ t => ?_⟩
      rw [zmodDef_48 _ (h_le_hyp_7590 _ _ _ _), h_step_hyp_54152 _ _ _ _ _ hb]
      exact hunit _
    ·
      obtain ⟨b, -, hbmax⟩ := Finset.exists_max_image Finset.univ (fun b => w (IsMatrixLinearExistsPred640 (0, b))) Finset.univ_nonempty
      have hb : z (0, b) ≠ 0 := by
        intro h0
        have h1 := hbmax (o 0) (Finset.mem_univ _)
        rw [h_step_hyp_36248, map_one, show IsMatrixLinearExistsPred640 (0, b) = 0 from Subtype.ext h0, map_zero] at h1
        linarith
      have hbF : IsMatrixLinearExistsPred640 (0, b) ≠ 0 := fun h => hb (congrArg Subtype.val h)
      have hwb : 0 < w (IsMatrixLinearExistsPred640 (0, b)) := lt_of_le_of_ne (apply_nonneg _ _) (Ne.symm ((map_ne_zero w).2 hbF))
      have log_height_finrank_le_lem_62 : ∀ l, w (IsMatrixLinearExistsPred640 (0, l) / IsMatrixLinearExistsPred640 (0, b)) ≤ 1 := fun l => by
        rw [map_div₀, div_le_one hwb]; exact hbmax l (Finset.mem_univ _)
      obtain ⟨Q, hQ⟩ := h_le_hyp_866
      have h_ne_zero_hyp_1580 : (n 0 : F') ≠ 0 := Nat.cast_ne_zero.2 (hy 0).1.ne'
      have hA : ∀ (s : Fin (d + 1)) (τ : Fin d → Fin (r + 1)), w ((R : F') * ((n 0 : F')⁻¹ ^ d *
          ∏ i, (∑ a, derivAbsDef_4 (J s i) a * aeval (fun m => IsMatrixLinearExistsPred640 (0, m) / IsMatrixLinearExistsPred640 (0, b)) (ω.c a b (τ i))) *
            (if τ i ∈ ω.Λ b then 1 else IsMatrixLinearExistsPred640 (0, τ i) / IsMatrixLinearExistsPred640 (0, b) + ((h_step_hyp_6164 b (τ i) : ℕ) : F')))) ≤ 1 := by
        intro s τ
        set c : Fin d → F' := fun i => ∑ a, derivAbsDef_4 (J s i) a * aeval (fun m => IsMatrixLinearExistsPred640 (0, m) / IsMatrixLinearExistsPred640 (0, b)) (ω.c a b (τ i))
        set g : Fin d → F' := fun i =>
          if τ i ∈ ω.Λ b then 1 else IsMatrixLinearExistsPred640 (0, τ i) / IsMatrixLinearExistsPred640 (0, b) + ((h_step_hyp_6164 b (τ i) : ℕ) : F')
        have heq : (R : F') * ((n 0 : F')⁻¹ ^ d * ∏ i, c i * g i) = Q * ∏ i, ((D₀ : F') ^ 2 * c i) * g i := by
          have hn : ((n 0 : F') ^ d) ≠ 0 := pow_ne_zero _ h_ne_zero_hyp_1580
          rw [hQ, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Fin.prod_const]
          push_cast
          rw [pow_mul, inv_pow]
          calc _ = (Q : F') * ((D₀ : F') ^ 2) ^ d * ((n 0 : F') ^ d * ((n 0 : F') ^ d)⁻¹) *
                ((∏ i, c i) * ∏ i, g i) := by ring
            _ = _ := by rw [mul_inv_cancel₀ hn]; ring
        rw [heq, map_mul, map_prod]
        refine mul_le_one₀ (log_height_abs_le_lem w Q) (Finset.prod_nonneg fun i _ => apply_nonneg _ _)
          (Finset.prod_le_one₀ (fun i _ => apply_nonneg _ _) fun i _ => ?_)
        rw [map_mul]
        refine mul_le_one₀ ?_ (apply_nonneg _ _) ?_
        · simp only [c, Finset.mul_sum]
          refine sum_le_of_fin_place_lem_8 w _ _ zero_le_one fun a _ => ?_
          rw [show (D₀ : F') ^ 2 * (derivAbsDef_4 (J s i) a * aeval (fun m => IsMatrixLinearExistsPred640 (0, m) / IsMatrixLinearExistsPred640 (0, b)) (ω.c a b (τ i))) =
            ((D₀ : F') * derivAbsDef_4 (J s i) a) * ((D₀ : F') * aeval (fun m => IsMatrixLinearExistsPred640 (0, m) / IsMatrixLinearExistsPred640 (0, b)) (ω.c a b (τ i)))
            by ring, map_mul]
          exact mul_le_one₀ ((h_eq_hyp_3386 w).1 _ _) (apply_nonneg _ _)
            (witt_subspace_le_of_mvpoly_poly_lem_56 w _ _ _ (fun m => (h_eq_hyp_3386 w).2.1 a b _ m) log_height_finrank_le_lem_62)
        · simp only [g]
          split_ifs
          · rw [map_one]
          · exact (FinitePlace.add_le w _ _).trans (max_le (log_height_finrank_le_lem_62 _) (log_height_abs_le_lem w _))
      obtain ⟨τ, hτ⟩ := witt_subspace_exists_of_fin_place_sum_lem (S := Fin (d + 1)) (Θ := Fin d → Fin (r + 1)) w (fun s => (R : F') * wittSubspaceDef_942.val (f s)) _
        (fun τ => wittSubspaceDef_942.val (matrix_det_prod_eq_lem_42 fun i => matrixLinearDef_1328 0 b (τ i) + ((h_step_hyp_6164 b (τ i) : ℕ) : K₀))) hA
        (fun s => by
          rw [hloc 0 b hb (h_step_hyp_6164 b) (h_mem_hyp_3260 b) (h_step_hyp_37180 b) s, Finset.mul_sum]
          exact Finset.sum_congr rfl fun τ _ => by ring)
      exact ⟨fun i => matrixLinearDef_1328 0 b (τ i) + ((h_step_hyp_6164 b (τ i) : ℕ) : K₀), fun i => h_le_hyp_10292 _ _ _ _,
        fun s => hτ s, fun h => absurd h hw⟩
  refine h𝒢 wittSubspaceDef_942 h_mem_hyp_260 (fun q => ?_) hinf hfin
  have h := A.algebraMap_mem q
  rw [eq_ratCast (algebraMap ℚ K₀) q] at h
  exact h

end WittSubspaceNs418

theorem abs_eq_lem_1336 : WittSubspaceNs418 := by
  intro h_step_hyp_39358 k _ _ r ι ρ hρ ω E C _ _ _ _ _ _ _ N p n o y lam w hy coeff_ne_zero_of_val_lem hinj h_scheme_eq_hyp_10 F hF T
  rcases N with _ | N
  · exact ⟨1, by simp, fun z _ _ _ => ⟨⊤, fun _ _ => trivial, fun j => j.elim0⟩⟩
  · exact WittSubspaceNs418.witt_subspace_prop_of_mvpoly_poly_lem_346 h_step_hyp_39358 hρ ω n o y lam w hy coeff_ne_zero_of_val_lem hinj h_scheme_eq_hyp_10 F T

end Corollaries.LogCotangent
