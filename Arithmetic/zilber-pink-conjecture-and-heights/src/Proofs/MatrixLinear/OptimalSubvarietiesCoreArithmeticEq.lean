import Proofs.TensorLiouville.OptimalSubvarietiesMatrixLinearNs1690

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties
open Matrix Complex MatrixLinearNs2372 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

theorem core_arithmetic_eq_lem_20760 (a b : ℂ) : ex (a + b) = ex a * ex b := by simp [ex, mul_add, Complex.exp_add]
theorem sum_prod_mem_lem_154 {ι : Type} (s : Finset ι) (f : ι → ℂ) : ex (∑ i ∈ s, f i) = ∏ i ∈ s, ex (f i) := by
  simp only [ex, Finset.mul_sum, Complex.exp_sum]
theorem matrix_linear_le_lem_2392 (n : ℕ) (a : ℂ) : ex (n * a) = ex a ^ n := by
  rw [ex, ex, ← Complex.exp_nat_mul]; congr 1; ring
theorem artin_galois_le_lem_2018 {E E' : Subfield ℂ} (h : E ≤ E') {t : ℂ} (ht : IsAlgebraic E t) : IsAlgebraic E' t := by
  obtain ⟨P, hP, e⟩ := ht
  exact ⟨P.map (Subfield.inclusion h), (Polynomial.map_ne_zero_iff (Subfield.inclusion h).injective).2 hP,
    by rw [Polynomial.aeval_def, Polynomial.eval₂_map]; exact e⟩
theorem artin_galois_prop_lem_440 {E : Subfield ℂ} {t : ℂ} (h : t ∈ E) : IsAlgebraic E t := isAlgebraic_algebraMap (⟨t, h⟩ : E)
theorem matrix_linear_mem_lem_1694 {κ : Type} (K : Subfield ℂ) (x : κ → ℂ) (c₀ c : κ) : x c / x c₀ ∈ polynomialRingsDef_528 K x :=
  (le_sup_right : _ ≤ polynomialRingsDef_528 K x) (Subfield.subset_closure ⟨c₀, c, rfl⟩)
def mvpolyPolySumDef_62 {κ : Type} (x : κ → ℂ) (β : κ →₀ ℕ) : ℂ := β.prod fun k e => x k ^ e
theorem sum_prod_mem_lem_240 {κ : Type} (x : κ → ℂ) (β γ : κ →₀ ℕ) : mvpolyPolySumDef_62 x (β + γ) = mvpolyPolySumDef_62 x β * mvpolyPolySumDef_62 x γ :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _
theorem abs_sum_prod_mem_lem_20 {κ ι : Type} (x : κ → ℂ) (s : Finset ι) (f : ι → κ →₀ ℕ) : mvpolyPolySumDef_62 x (∑ i ∈ s, f i) = ∏ i ∈ s, mvpolyPolySumDef_62 x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mvpolyPolySumDef_62]
  | insert a s h ih => rw [Finset.sum_insert h, Finset.prod_insert h, sum_prod_mem_lem_240, ih]
theorem matrix_linear_eq_lem_9498 {κ κ' : Type} (x : κ' → ℂ) (f : κ → κ') (β : κ →₀ ℕ) : mvpolyPolySumDef_62 x (β.mapDomain f) = mvpolyPolySumDef_62 (fun k => x (f k)) β :=
  Finsupp.prod_mapDomain_index (fun _ => pow_zero _) fun _ _ _ => pow_add _ _ _
theorem prod_eq_lem_376 {κ : Type} (x t : κ → ℂ) (β : κ →₀ ℕ) : mvpolyPolySumDef_62 (fun k => x k * t k) β = mvpolyPolySumDef_62 x β * mvpolyPolySumDef_62 t β := by
  simp only [mvpolyPolySumDef_62, Finsupp.prod, mul_pow, Finset.prod_mul_distrib]
theorem matrix_linear_mem_lem_1982 {M : ℕ} {𝔲 : Sub r} (D : TensorLiouvilleNs16 g r M 𝔲) (K : Subfield ℂ) {T : ArtinGaloisNs1088 (g + r)} (hT : T ∈ absDef_574 g r)
    {β β' : tensorLiouvilleDef_74 g r M →₀ ℕ} (h : IsDegMemPred 𝔲 β β') : mvpolyPolySumDef_62 (co M T) β / mvpolyPolySumDef_62 (co M T) β' ∈ polynomialRingsDef_528 K (D.θ T) := by
  classical
  obtain ⟨γ, e, h0, hj⟩ := D.gen T hT {β, β'} (by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro _ (rfl | rfl) _ (rfl | rfl)
    exacts [⟨rfl, fun _ _ => rfl⟩, h, ⟨h.1.symm, fun S hS => (h.2 S hS).symm⟩, ⟨rfl, fun _ _ => rfl⟩])
  obtain ⟨j, e1⟩ := hj β (by simp)
  obtain ⟨j', e2⟩ := hj β' (by simp)
  have n0 : mvpolyPolySumDef_62 (co M T) γ ≠ 0 := Finset.prod_ne_zero_iff.2 fun k hk => pow_ne_zero _ (h0 k hk)
  rw [← mul_div_mul_right _ _ n0, ← sum_prod_mem_lem_240, ← sum_prod_mem_lem_240, e1, e2, abs_sum_prod_mem_lem_20, abs_sum_prod_mem_lem_20, ← Finset.prod_div_distrib]
  exact prod_mem fun i _ => matrix_linear_mem_lem_1694 K (D.θ T) (j' i) (j i)
theorem matrix_linear_prop_lem_688 {r' M : ℕ} {𝔲 : Sub r} {h_step_hyp_2372 : Sub r'} (f : tensorLiouvilleDef_74 g r M → tensorLiouvilleDef_74 g r' M)
    (hf : ∀ S' ∈ h_step_hyp_2372, ∃ S ∈ 𝔲, ∀ k, suppCoeffDef (f k).1 ⬝ᵥ S' *ᵥ suppCoeffDef (f k).1 = suppCoeffDef k.1 ⬝ᵥ S *ᵥ suppCoeffDef k.1)
    {β β' : tensorLiouvilleDef_74 g r M →₀ ℕ} (h : IsDegMemPred 𝔲 β β') : IsDegMemPred h_step_hyp_2372 (β.mapDomain f) (β'.mapDomain f) := by
  have dg : ∀ γ : tensorLiouvilleDef_74 g r M →₀ ℕ, (γ.mapDomain f).degree = γ.degree := fun γ =>
    Finsupp.sum_mapDomain_index (h := fun _ e => e) (fun _ => rfl) fun _ _ _ => rfl
  refine ⟨by rw [dg, dg, h.1], fun S' hS' => ?_⟩
  obtain ⟨S, hS, e⟩ := hf S' hS'
  rw [Finsupp.sum_mapDomain_index (by simp) (by intros; push_cast; ring),
    Finsupp.sum_mapDomain_index (by simp) (by intros; push_cast; ring)]
  simp only [e]; exact h.2 S hS

section
variable {n : ℕ} {R : Type} [CommRing R] {A : Matrix (Fin r) (Fin (r + n)) R}
  (hA : ∀ i j, A i j = if Fin.castAdd n i = j then 1 else 0)
include hA
theorem matrix_eq_lem_546 (x : Fin (r + n) → R) : A *ᵥ x = fun i => x (Fin.castAdd n i) := by
  ext i; simp [mulVec, dotProduct, hA]
theorem matrix_linear_eq_of_matrix_lem_1000 (S : Matrix (Fin r) (Fin r) R) (x : Fin (r + n) → R) :
    x ⬝ᵥ (Aᵀ * S * A) *ᵥ x = (fun i => x (Fin.castAdd n i)) ⬝ᵥ S *ᵥ fun i => x (Fin.castAdd n i) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, matrix_eq_lem_546 hA]
theorem deriv_eq_lem_450 (Y : Matrix (Fin (r + n)) (Fin (r + n)) R) : A * Y * Aᵀ = Y.submatrix (Fin.castAdd n) (Fin.castAdd n) := by
  ext i j; simp [mul_apply, hA]
theorem matrix_linear_eq_lem_9288 : A * Aᵀ = 1 := by
  have := deriv_eq_lem_450 hA 1
  rwa [Matrix.mul_one, submatrix_one _ (Fin.castAdd_injective _ _)] at this
theorem matrix_eq_lem_634 (S : Matrix (Fin r) (Fin r) R) : A * (Aᵀ * S * A) * Aᵀ = S := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, matrix_linear_eq_lem_9288 hA, Matrix.one_mul, Matrix.mul_assoc, matrix_linear_eq_lem_9288 hA, Matrix.mul_one]
end
theorem matrix_linear_eq_lem_12964 (n : ℕ) (i : Fin r) (j) : convex_measure_eq_zero_lem_18 r n i j = if Fin.castAdd n i = j then 1 else 0 := rfl
theorem matrix_linear_lt_lem_122 (n : ℕ) (i : Fin r) (j) : submoduleMatrixMatrixDef_2 (convex_measure_eq_zero_lem_18 r n) i j = if Fin.castAdd n i = j then 1 else 0 := by
  simp only [submoduleMatrixMatrixDef_2, map_apply, matrix_linear_eq_lem_12964]; split_ifs <;> simp
theorem matrix_linear_ne_lem_120 (n : ℕ) (i : Fin r) (j) : matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 (convex_measure_eq_zero_lem_18 r n)) i j = if Fin.castAdd n i = j then 1 else 0 := by
  simp only [matrixMatrixDef_14, map_apply, matrix_linear_lt_lem_122]; split_ifs <;> simp
theorem abelian_heights_ne_lem_18 {n : ℕ} (i : Fin r) (j : Fin n) : Fin.castAdd n i ≠ Fin.natAdd r j := by
  simp only [Ne, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]; omega
theorem abs_eq_lem_238 {n : ℕ} (o : complexAnalyticDef_96 (r + n)) : ∃ o₁ : complexAnalyticDef_96 r, ∀ i, suppCoeffDef o (Fin.castAdd n i) = suppCoeffDef o₁ i := by
  rcases o with _ | ⟨⟨a, b⟩, h⟩
  · exact ⟨none, fun _ => rfl⟩
  induction a using Fin.addCases with
  | left a =>
    induction b using Fin.addCases with
    | left b => exact ⟨some ⟨(a, b), h⟩, fun i => by simp [suppCoeffDef]⟩
    | right b => exact ⟨some ⟨(a, a), le_rfl⟩, fun i => by simp [suppCoeffDef, abelian_heights_ne_lem_18]⟩
  | right a =>
    induction b using Fin.addCases with
    | left b => exact ⟨some ⟨(b, b), le_rfl⟩, fun i => by simp [suppCoeffDef, abelian_heights_ne_lem_18]⟩
    | right b => exact ⟨none, fun i => by simp [suppCoeffDef, abelian_heights_ne_lem_18]⟩
theorem core_arithmetic_eq_of_zmod_lem_216 (n : ℕ) (o₁ : complexAnalyticDef_96 r) : ∃ o : complexAnalyticDef_96 (r + n), (∀ i, suppCoeffDef o (Fin.castAdd n i) = suppCoeffDef o₁ i) ∧
    ∀ j, suppCoeffDef o (Fin.natAdd r j) = 0 := by
  rcases o₁ with _ | ⟨⟨a, b⟩, h⟩
  · exact ⟨none, fun _ => rfl, fun _ => rfl⟩
  · exact ⟨some ⟨(Fin.castAdd n a, Fin.castAdd n b), h⟩, fun i => by simp [suppCoeffDef],
      fun j => by simp [suppCoeffDef, (abelian_heights_ne_lem_18 _ _).symm]⟩
theorem abs_eq_zero_lem_122 (o : complexAnalyticDef_96 r) (j : Fin r) : suppCoeffDef o j = 0 ∨ suppCoeffDef o j = 1 := by
  rcases o with _ | o
  · exact Or.inl rfl
  · simp only [suppCoeffDef, Option.elim]; split_ifs <;> simp

theorem matrix_linear_mem_lem_2696 (l : coreArithmeticDef_1042) {T : ArtinGaloisNs1088 (g + r)} (hT : T ∈ absDef_574 g r) {S : ArtinGaloisNs1088 r} (hS : S.IsSymm) :
    T + IsMatrixCoeffMatrixEqZeroPred g S ∈ absDef_574 g r ∧ tau_2 (T + IsMatrixCoeffMatrixEqZeroPred g S) = tau_2 T ∧ polynomial_rings_eq_lem_2610 (T + IsMatrixCoeffMatrixEqZeroPred g S) = polynomial_rings_eq_lem_2610 T ∧
      matrixLinearDef_1370 (T + IsMatrixCoeffMatrixEqZeroPred g S) = matrixLinearDef_1370 T + S := by
  obtain ⟨-, a, -, b⟩ := (l.val_fld_1226 g r).1 T hT
  obtain ⟨c1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634, -⟩ := (l.val_fld_1226 g r).2.1 (tau_2 T) hT.2 (polynomial_rings_eq_lem_2610 T) (matrixLinearDef_1370 T + S) (a.add hS)
  rw [b]; exact ⟨c1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634⟩
theorem matrix_linear_mem_lem_686 (l : coreArithmeticDef_1042) {r' : ℕ} (D : Matrix (Fin r) (Fin r') ℚ) {T : ArtinGaloisNs1088 (g + r)} (hT : T ∈ absDef_574 g r) :
    pull D T ∈ absDef_574 g r' ∧ tau_2 (pull D T) = tau_2 T ∧ polynomial_rings_eq_lem_2610 (pull D T) = polynomial_rings_eq_lem_2610 T * submoduleMatrixMatrixDef_2 D ∧
      matrixLinearDef_1370 (pull D T) = (matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 D))ᵀ * matrixLinearDef_1370 T * matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 D) := by
  have a : (matrixLinearDef_1370 T)ᵀ = matrixLinearDef_1370 T := ((l.val_fld_1226 g r).1 T hT).2.1
  obtain ⟨c1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634, -⟩ := (l.val_fld_1226 g r').2.1 (tau_2 T) hT.2 (polynomial_rings_eq_lem_2610 T * submoduleMatrixMatrixDef_2 D) ((matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 D))ᵀ * matrixLinearDef_1370 T * matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 D))
    (by simp only [Matrix.IsSymm, transpose_mul, transpose_transpose, a, Matrix.mul_assoc])
  exact ⟨c1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634⟩
theorem prod_eq_lem_494 (l : coreArithmeticDef_1042) (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) {n M : ℕ} {T : ArtinGaloisNs1088 (g + r)} (hT : T ∈ absDef_574 g r) (w : Fin n → ℂ) {o : complexAnalyticDef_96 (r + n)}
    {o₁ : complexAnalyticDef_96 r} (h : ∀ i, suppCoeffDef o (Fin.castAdd n i) = suppCoeffDef o₁ i) (c : MatrixLinearNs1568 g M) : co M (IsCoreArithmeticEqPred10 T w) (o, c) = co M T (o₁, c) *
      ∏ j, ex ((suppCoeffDef o (Fin.natAdd r j) : ℂ) * (w j * suppCoeffDef o (Fin.natAdd r j)) / 2) := by
  obtain ⟨p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512⟩ := matrix_linear_mem_lem_686 l (convex_measure_eq_zero_lem_18 r n) hT
  obtain ⟨c1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634⟩ := matrix_linear_mem_lem_2696 l p1 (isSymm_diagonal (Fin.addCases (fun _ => 0) w))
  rw [IsCoreArithmeticEqPred10, (((mvpoly_poly_eq_lem_1986 g (r + n)).1 _ c1).2.2.2 M (o, c)).1, (((mvpoly_poly_eq_lem_1986 g r).1 _ hT).2.2.2 M (o₁, c)).1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512,
    ← mulVec_mulVec, matrix_eq_lem_546 (matrix_linear_lt_lem_122 n), add_mulVec, dotProduct_add, matrix_linear_eq_of_matrix_lem_1000 (matrix_linear_ne_lem_120 n), add_div, core_arithmetic_eq_lem_20760, ← sum_prod_mem_lem_154, mul_assoc]
  simp only [h]
  congr 3
  simp [dotProduct, mulVec_diagonal, Fin.sum_univ_add, Finset.sum_div]

theorem artin_galois_le_lem_684 (l : coreArithmeticDef_1042) (𝔢 : Sub r) {A : AbelianHeightsNs14 (g + r) ℚ} (h : IsTensorLiouvilleExistsPred10 A) : A ∈ (subsetEqualIndicator g 𝔢).normalizer := by
  obtain ⟨h1, c, hc⟩ := h
  obtain ⟨a, v, S, ha, -, rfl⟩ := ((l.val_fld_388 g r).2.1 ℚ _ (-c)).1 ⟨h1, by simpa using hc⟩
  refine (LieSubalgebra.mem_normalizer_iff _ _).2 fun y hy => ?_
  obtain ⟨S', hS', rfl⟩ := ((l.val_fld_388 g r).2.2.1 𝔢 y).1 hy
  refine ((l.val_fld_388 g r).2.2.1 𝔢 _).2 ⟨(2 * c) • S', 𝔢.smul_mem _ hS', ?_⟩
  rw [Ring.lie_def, ((l.val_fld_388 g r).1 ℚ (-c) 0 0 a 0 v 0 S S').2.2.2.2 ha (by simp [PolynomialRingsNs660])]
  simp [matrixLinearDef_962]
theorem combinatorics_graph_le_of_card_lem {𝔲 h_step_hyp_2372 : Sub r} (h : 𝔲 ≤ h_step_hyp_2372) : subsetEqualIndicator g 𝔲 ≤ subsetEqualIndicator g h_step_hyp_2372 :=
  LieSubalgebra.lieSpan_mono fun _ ⟨S, a, b⟩ => ⟨S, h a, b⟩
theorem matrix_linear_le_lem_2196 {r' : ℕ} (D : Matrix (Fin r) (Fin r') ℚ) {𝔩 h_step_hyp_27536 : Lie (g + r)} (h : 𝔩 ≤ h_step_hyp_27536) : mvpoly_poly_coeff_ne_zero_lem D 𝔩 ≤ mvpoly_poly_coeff_ne_zero_lem D h_step_hyp_27536 :=
  LieSubalgebra.lieSpan_mono fun _ ⟨c, a, v, S, x, y⟩ => ⟨c, a, v, S, h x, y⟩

theorem matrix_linear_eq_of_lin_indep_lem_20 {n : ℕ} {κ : Fin n → ℂ} (h : AlgebraicIndependent ℚ κ) {w : ℕ → Fin n → ℂ}
    (hw : ∀ k j, ex (w k j / 2) = κ j + k) : LinearIndependent ℚ fun p : ℕ × Fin n => w p.1 p.2 := by
  classical
  rw [← LinearIndependent.iff_fractionRing ℤ ℚ, linearIndependent_iff']
  have key : ∀ (s : Finset (ℕ × Fin n)) (a : ℕ × Fin n → ℤ), ∑ i ∈ s, a i • w i.1 i.2 = 0 → ∀ i ∈ s, a i ≤ 0 := by
    intro s a e i hi
    by_contra hn
    have e1 : ∑ p ∈ s, ((a p).toNat : ℂ) * (w p.1 p.2 / 2) = ∑ p ∈ s, ((-a p).toNat : ℂ) * (w p.1 p.2 / 2) := by
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← zero_div (2 : ℂ), ← e, Finset.sum_div]
      refine Finset.sum_congr rfl fun p _ => ?_
      have : ((a p).toNat : ℂ) - ((-a p).toNat : ℂ) = a p := by exact_mod_cast Int.toNat_sub_toNat_neg (a p)
      rw [← sub_mul, this, zsmul_eq_mul]; ring
    have e2 := congrArg ex e1
    simp only [sum_prod_mem_lem_154, matrix_linear_le_lem_2392, hw] at e2
    have matrix_linear_eq_lem_9940 : (∏ p ∈ s, (X p.2 + C (p.1 : ℚ)) ^ (a p).toNat : MvPolynomial (Fin n) ℚ) =
        ∏ p ∈ s, (X p.2 + C (p.1 : ℚ)) ^ (-a p).toNat :=
      algebraicIndependent_iff_injective_aeval.1 h (by simpa using e2)
    have matrix_linear_eq_lem_662 := congrArg (eval fun j => if j = i.2 then -(i.1 : ℚ) else 1) matrix_linear_eq_lem_9940
    simp only [map_prod, map_pow, map_add, eval_X, eval_C] at matrix_linear_eq_lem_662
    rw [Finset.prod_eq_zero hi (by simp; omega)] at matrix_linear_eq_lem_662
    refine Finset.prod_ne_zero_iff.2 (fun p _ => ?_) matrix_linear_eq_lem_662.symm
    by_cases hp : p = i
    · rw [hp, show (-a i).toNat = 0 by omega, pow_zero]; exact one_ne_zero
    refine pow_ne_zero _ ?_
    split_ifs with h2
    · intro h3
      have : (p.1 : ℚ) = i.1 := by linarith
      exact hp (Prod.ext (by exact_mod_cast this) h2)
    · positivity
  intro s a e i hi
  have h1 := key s a e i hi
  have h2 := key s (-a) (by simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, e, neg_zero]) i hi
  simp only [Pi.neg_apply] at h2
  omega

theorem convexMeasureDef_208 (G : PolynomialRingsStruct232) (l : coreArithmeticDef_1042) {n : ℕ} {X' : ArtinGaloisNs1088 (g + r)} (hX : X' ∈ absDef_574 g r) {𝔲 : Sub r} (hu : ∀ S ∈ 𝔲, S.IsSymm)
    (E : Fin n → MatrixLinearNs1734 r ℚ) {w : ℕ → Fin n → ℂ} (hw : LinearIndependent ℚ fun p : ℕ × Fin n => w p.1 p.2)
    (hs : ∀ k, (∑ j, w k j • matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 (E j))).IsSymm) :
    ∃ k, subsetEqualIndicator g (Submodule.span ℚ (Set.range E)) ≤ tensorLiouvilleDef_70 𝔲 (X' + IsMatrixCoeffMatrixEqZeroPred g (∑ j, w k j • matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 (E j)))) := by
  by_contra hn
  simp only [not_exists] at hn
  let U : Set ℂ := insert 1 (Set.range (fun p : Fin r × Fin r => matrixLinearDef_1370 X' p.1 p.2) ∪
    Set.range fun p : artinGaloisDef_1040 g × Fin r => (polynomial_rings_eq_lem_2610 X' p.1 p.2 : ℂ))
  have fU : U.Finite := ((Set.finite_range _).union (Set.finite_range _)).insert 1
  have key : ∀ k, ∃ β : Fin n → ℚ, β ≠ 0 ∧ ∑ j, β j • w k j ∈ Submodule.span ℚ U := fun k => by
    obtain ⟨c1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634⟩ := matrix_linear_mem_lem_2696 l hX (hs k)
    have hk := hn k
    generalize X' + IsMatrixCoeffMatrixEqZeroPred g (∑ j, w k j • matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 (E j))) = X at c1 c2 matrix_linear_eq_lem_12938 combinatoricsGraphDef_634 hk
    obtain ⟨v₀, s₀, hs₀, hw₀⟩ := (l.val_fld_4914 g r X c1).1
    have polynomialRingsDef_1072 : IsMatrixLinearMemPred2 (combinatorics_graph_eq_lem_20 1 v₀ s₀) := (((l.val_fld_346 g r).1 ℚ).1 _).2 ⟨1, one_mem _, v₀, s₀, hs₀, rfl⟩
    obtain ⟨-, t1, t2, -⟩ := l.val_fld_1450 g r _ polynomialRingsDef_1072
    have m1 := ((l.val_fld_5166 g r X c1).2.2.2 _ polynomialRingsDef_1072).1
    have A1 := (((l.val_fld_3830 g r).2.2 _ m1).2.2.2.2.2 𝔲 hu).1
    have abelianHeightsDef_260 : IsConvexMeasureLtPred g r ∈ tensorLiouvilleDef_70 𝔲 (artinGaloisDef_1512 (combinatorics_graph_eq_lem_20 1 v₀ s₀) X) := (le_sup_left : _ ≤ tensorLiouvilleDef_70 𝔲 _) hw₀
    obtain ⟨det_eq_lem_342, le, eq, -⟩ := (l.val_fld_4914 g r _ m1).2.2.1 _ A1.2.1 (LieSubalgebra.le_normalizer _ abelianHeightsDef_260)
    have matrix_linear_le_lem_2338 := (((l.val_fld_4914 g r _ m1).2.1 _ _ _ det_eq_lem_342).1.1 (eq abelianHeightsDef_260 ▸ A1)).2.2
    obtain ⟨j₀, hj⟩ : ∃ j, E j ∉ core_arithmetic_eq_lem_192 (tensorLiouvilleDef_70 𝔲 (artinGaloisDef_1512 (combinatorics_graph_eq_lem_20 1 v₀ s₀) X)) := by
      by_contra hc
      simp only [not_exists, not_not] at hc
      refine hk fun A hA => (t2 𝔲 X c1 A).2 (le ?_)
      obtain ⟨S, hS, e⟩ := ((l.val_fld_388 g r).2.2.1 _ _).1 ((t1 _ A).1 hA)
      exact LieSubalgebra.subset_lieSpan ⟨0, fun _ => rfl, 0, zero_mem _, 0, zero_mem _, S,
        Submodule.span_le.2 (Set.range_subset_iff.2 hc) hS, e⟩
    obtain ⟨f, f1, f2⟩ := Submodule.exists_le_ker_of_notMem hj
    let Λ : ArtinGaloisNs1088 r →ₗ[ℂ] ℂ := ∑ a, ∑ b, (f (single a b 1) : ℂ) • Matrix.entryLinearMap ℂ ℂ a b
    have h_step_hyp_51520 : ∀ Y, Λ Y = ∑ a, ∑ b, f (single a b 1) • Y a b := fun Y => by
      simp [Λ, LinearMap.sum_apply, Rat.smul_def]
    have h_step_hyp_55762 : ∀ S : MatrixLinearNs1734 r ℚ, Λ (S.map (Rat.cast : ℚ → ℂ)) = f S := fun S => by
      conv_rhs => rw [matrix_eq_sum_single S]
      simp only [h_step_hyp_51520, map_sum, map_apply, Rat.smul_def]
      push_cast
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [show single a b (S a b) = S a b • single a b (1 : ℚ) by simp, map_smul, smul_eq_mul]; push_cast; ring
    have coreArithmeticDef_224 : ∀ S : MatrixLinearNs1734 r ℚ, matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 S) = S.map (Rat.cast : ℚ → ℂ) := fun S => by ext; simp [matrixMatrixDef_14, submoduleMatrixMatrixDef_2]
    have z : Λ (matrixLinearDef_1370 (artinGaloisDef_1512 (combinatorics_graph_eq_lem_20 1 v₀ s₀) X)) = 0 := by
      refine (Submodule.span_le (p := LinearMap.ker Λ)).2 ?_ matrix_linear_le_lem_2338
      rintro _ ⟨S, hS, rfl⟩
      have : f S = 0 := f2 hS
      simp [h_step_hyp_55762, this]
    obtain ⟨x1, core_arithmetic_le_lem_5742, -⟩ := (l.val_fld_1226 g r).1 X c1
    have core_arithmetic_le_lem_5916 := ((l.val_fld_1226 g r).2.1 (tau_2 X) c1.2 (polynomial_rings_eq_lem_2610 X) (matrixLinearDef_1370 X) core_arithmetic_le_lem_5742).2.2.2.2 1 (one_mem _) v₀ s₀ hs₀
    have h_eq_hyp_3670 : toR (1 : AbelianHeightsNs14 g ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
    rw [x1, ((G.f.val_fld_4024 g).2.2.1 _).1, h_eq_hyp_3670, Matrix.one_mul] at core_arithmetic_le_lem_5916
    have IsMatrixSumEqPred2 : (matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 s₀ + (2 : ℝ)⁻¹ • matrixLinearDef_962 (submoduleMatrixMatrixDef_2 v₀) (polynomial_rings_eq_lem_2610 X))).IsSymm :=
      ((hs₀.map _).add ((((l.val_fld_388 g r).1 ℝ 0 0 0 0 0 (submoduleMatrixMatrixDef_2 v₀) (polynomial_rings_eq_lem_2610 X) 0 0).2.2.2.1).smul _)).map _
    rw [core_arithmetic_le_lem_5916, ((l.val_fld_1226 g r).2.1 (tau_2 X) c1.2 _ _ (core_arithmetic_le_lem_5742.add IsMatrixSumEqPred2)).2.2.2.1, combinatoricsGraphDef_634, matrix_linear_eq_lem_12938, map_add, map_add, map_sum] at z
    refine ⟨fun j => f (E j), fun h => f1 (congrFun h j₀), ?_⟩
    have e : ∑ j, f (E j) • w k j = -(Λ (matrixLinearDef_1370 X') + Λ (matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 s₀ + (2 : ℝ)⁻¹ • matrixLinearDef_962 (submoduleMatrixMatrixDef_2 v₀) (polynomial_rings_eq_lem_2610 X')))) := by
      simp only [map_smul, coreArithmeticDef_224, h_step_hyp_55762, smul_eq_mul] at z
      simp only [Rat.smul_def, mul_comm _ (w k _)]
      linear_combination z
    have core_arithmetic_eq_lem_15176 : ∀ (q : ℚ) i b, ((q : ℂ) * (polynomial_rings_eq_lem_2610 X' i b : ℂ)) ∈ Submodule.span ℚ U := fun q i b => by
      rw [← Rat.smul_def]; exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr (Or.inr ⟨(i, b), rfl⟩)))
    have matrix_eq_zero_lem_168 : J (Fin g) ℝ = submoduleMatrixMatrixDef_2 (J (Fin g) ℚ) := by
      ext (i | i) (j | j) <;> simp [submoduleMatrixMatrixDef_2, J, one_apply, apply_ite]
    rw [e, h_step_hyp_51520, h_step_hyp_51520]
    refine neg_mem (add_mem (sum_mem fun a _ => sum_mem fun b _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Or.inr (Or.inl ⟨(a, b), rfl⟩)))) (sum_mem fun a _ => sum_mem fun b _ =>
        Submodule.smul_mem _ _ ?_))
    have e2 : matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 s₀ + (2 : ℝ)⁻¹ • matrixLinearDef_962 (submoduleMatrixMatrixDef_2 v₀) (polynomial_rings_eq_lem_2610 X')) a b = s₀ a b • (1 : ℂ) +
        (∑ j, ∑ i, ((2⁻¹ * J (Fin g) ℚ i j * v₀ j b : ℚ) : ℂ) * (polynomial_rings_eq_lem_2610 X' i a : ℂ) -
          ∑ j, ∑ i, ((2⁻¹ * J (Fin g) ℚ i j * v₀ i a : ℚ) : ℂ) * (polynomial_rings_eq_lem_2610 X' j b : ℂ)) := by
      simp only [matrixMatrixDef_14, matrixLinearDef_962, matrix_eq_zero_lem_168, submoduleMatrixMatrixDef_2, map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, mul_apply,
        transpose_apply, smul_eq_mul, Rat.smul_def, Finset.sum_mul, mul_sub, Finset.mul_sum]
      push_cast
      congr 2
      · ring
      all_goals exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [e2]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl rfl)))
      (sub_mem (sum_mem fun _ _ => sum_mem fun _ _ => core_arithmetic_eq_lem_15176 _ _ _) (sum_mem fun _ _ => sum_mem fun _ _ => core_arithmetic_eq_lem_15176 _ _ _))
  choose β mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 using key
  have li : LinearIndependent ℚ fun k => ∑ j, β k j • w k j := by
    rw [linearIndependent_iff'] at hw ⊢
    intro s a e k hk
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (mvpoly_poly_eq_lem_1986 k)
    have := hw (s ×ˢ Finset.univ) (fun p => a p.1 * β p.1 p.2) (by
      rw [Finset.sum_product, ← e]
      simp only [Finset.smul_sum, mul_smul]) (k, j) (by simp [hk])
    exact (mul_eq_zero.1 this).resolve_right hj
  have := fU.to_subtype
  have := LinearIndependent.finite_of_le_span_finite _ li U (Set.range_subset_iff.2 polynomial_rings_eq_lem_4406)
  exact not_finite ℕ
end OptimalSubvarieties
