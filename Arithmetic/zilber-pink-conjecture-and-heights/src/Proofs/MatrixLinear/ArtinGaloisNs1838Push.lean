import Proofs.MatrixLinear.ArtinGaloisNs1838DiffDerivEq
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.ArtinGaloisNs1838
open Matrix Complex MatrixLinearNs2372 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

section
variable {k m n : Type}
theorem push {V : Type} [AddCommGroup V] [Module ℚ V] {U : Submodule ℚ (Matrix m n ℚ)} {N : ℕ} (h : MatrixLinearNs1724 U N)
    (Ψ : Matrix m n ℚ →ₗ[ℚ] V) {s : Set V} (hs : ∀ B : Matrix m n ℤ, (∀ i j, |B i j| ≤ N) → abs_mem_lem_412 ℚ B ∈ U → Ψ (abs_mem_lem_412 ℚ B) ∈ s) :
    ∀ A ∈ U, Ψ A ∈ Submodule.span ℚ s := fun _ hA => Submodule.span_le (p := (Submodule.span ℚ s).comap Ψ) |>.2
  (by rintro _ ⟨hB, B, h1, rfl⟩; exact Submodule.subset_span (hs B h1 hB)) (h hA)
theorem card_abs_le_of_matrix_lem_20 [Fintype m] {A : Matrix k m ℤ} {B : Matrix m n ℤ} {X Y : ℕ} (h : ∀ i j, |A i j| ≤ X)
    (h' : ∀ i j, |B i j| ≤ Y) (i j) : |(A * B) i j| ≤ (Fintype.card m * (X * Y) : ℕ) := norm_le_lem_688 (h i) fun l => h' l j
theorem card_abs_le_of_matrix_lem_8 [Fintype m] [Fintype n] {A B : Matrix m n ℤ} {X Y : ℕ} (h : ∀ i j, |A i j| ≤ X)
    (h' : ∀ i j, |B i j| ≤ Y) : |(Aᵀ * B).trace| ≤ (Fintype.card (m × n) * (X * Y) : ℕ) :=
  matrix_eq_lem_986 A B ▸ norm_le_lem_688 (fun _ => h _ _) fun _ => h' _ _
theorem card_abs_le_of_matrix_lem_24 [Fintype m] {A : Matrix k m ℝ} {B : Matrix m n ℝ} {X Y : ℝ} (h : ∀ i j, |A i j| ≤ X)
    (h' : ∀ i j, |B i j| ≤ Y) (i j) : |(A * B) i j| ≤ Fintype.card m * (X * Y) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (X * Y) fun l _ => ?_).trans_eq (by simp))
  rw [abs_mul]
  exact mul_le_mul (h i l) (h' l j) (abs_nonneg _) ((abs_nonneg _).trans (h i l))
def matrixDef_30 : Matrix m n ℚ →ₗ[ℚ] Matrix m n ℝ := (Algebra.linearMap ℚ ℝ).mapMatrix
theorem matrix_eq_lem_1764 (x : Matrix m n ℚ) : submoduleMatrixMatrixDef_2 x = matrixDef_30 x := rfl
theorem polynomial_rings_eq_of_matrix_lem_24 (c : ℚ) (x : Matrix m n ℚ) : matrixDef_30 (c • x) = (c : ℝ) • matrixDef_30 x := by rw [map_smul, Rat.cast_smul_eq_qsmul]
theorem submodule_matrix_mem_lem_38 {K : Submodule ℚ (Matrix m n ℚ)} {x : Matrix m n ℚ} (h : x ∈ K) : submoduleMatrixMatrixDef_2 x ∈ submoduleMatrixSubmoduleDef ℝ K :=
  Submodule.subset_span ⟨x, h, rfl⟩
theorem matrix_linear_mem_of_submodule_matrix_lem_4 {K V : Type} [Field K] [AddCommGroup V] [Module K V] {U : Submodule ℚ (Matrix m n ℚ)} (N : Submodule K V)
    (T : Matrix m n K →ₗ[K] V) (h : ∀ x ∈ U, T (x.map (Rat.cast : ℚ → K)) ∈ N) : ∀ x ∈ submoduleMatrixSubmoduleDef K U, T x ∈ N := fun _ hx =>
  Submodule.span_le (p := N.comap T) |>.2 (Set.image_subset_iff.2 h) hx
theorem submodule_abs_mem_of_matrix_lem {U : Submodule ℚ (Matrix m n ℚ)} {Y : Matrix m n ℂ} (h : Y ∈ submoduleMatrixSubmoduleDef ℂ U) (c : ℂ) : (c • Y).map re ∈ submoduleMatrixSubmoduleDef ℝ U := by
  induction h using Submodule.span_induction generalizing c with
  | mem Y h =>
    obtain ⟨x, hx, rfl⟩ := h
    exact Set.mem_of_eq_of_mem (Matrix.ext fun i j => by simp [submoduleMatrixMatrixDef_2]) ((submoduleMatrixSubmoduleDef ℝ U).smul_mem c.re (submodule_matrix_mem_lem_38 hx))
  | zero => exact Set.mem_of_eq_of_mem (Matrix.ext fun i j => by simp) (submoduleMatrixSubmoduleDef ℝ U).zero_mem
  | add x y _ _ hx hy =>
    exact Set.mem_of_eq_of_mem (by rw [smul_add]; rfl) ((submoduleMatrixSubmoduleDef ℝ U).add_mem (hx c) (hy c))
  | smul a x _ hx => exact smul_smul c a x ▸ hx (c * a)
theorem abs_le_of_matrix_lem_4 {A : Matrix m n ℚ} {B : Matrix m n ℤ} {q Y : ℕ} (h : matrixDef_370 ℚ B = (q : ℚ) • A)
    (hA : ∀ i j, |submoduleMatrixMatrixDef_2 A i j| ≤ Y) (i j) : |B i j| ≤ (q * Y : ℕ) := by
  have h1 : (B i j : ℚ) = q * A i j := congrFun (congrFun h i) j
  have h0 : |(A i j : ℝ)| ≤ Y := hA i j
  have h2 : |A i j| ≤ Y := by exact_mod_cast h0
  have h3 : |(B i j : ℚ)| ≤ q * Y := by
    rw [h1, abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
  exact_mod_cast h3
end
theorem abs_le_lem_1772 (i j) : |J (Fin g) ℤ i j| ≤ (1 : ℕ) := by
  rcases i with i | i <;> rcases j with j | j <;> simp [J, one_apply] <;> split_ifs <;> simp
theorem abs_lt_lem_434 (K : Type) [CommRing K] : abs_mem_lem_412 K (J (Fin g) ℤ) = J (Fin g) K := by
  ext (i | i) (j | j) <;> simp [J, one_apply]
theorem matrix_linear_eq_lem_5294 {K K' : Type} [Field K] [Field K'] (f : K →+* K') (x y : MatrixLinearNs2262 g r K) :
    (matrixLinearDef_962 x y).map f = matrixLinearDef_962 (x.map f) (y.map f) := by
  have matrix_eq_zero_lem_168 : (J (Fin g) K).map f = J (Fin g) K' := by
    ext (i | i) (j | j) <;> simp [J, one_apply, apply_ite f]
  simp only [matrixLinearDef_962, Matrix.map_sub _ (map_sub f), Matrix.map_mul, matrix_eq_zero_lem_168, transpose_map]
theorem matrix_eq_lem_2512 (x y : MatrixLinearNs2262 g r ℚ) : matrixDef_30 (matrixLinearDef_962 x y) = matrixLinearDef_962 (matrixDef_30 x) (matrixDef_30 y) := matrix_linear_eq_lem_5294 (Rat.castHom ℝ) x y
theorem matrix_linear_mem_of_submodule_lem_86 {B : Submodule ℚ (MatrixLinearNs2262 g r ℚ)} {L : Sub r} (h : ∀ v ∈ B, ∀ v' ∈ B, matrixLinearDef_962 v v' ∈ L) :
    ∀ x ∈ submoduleMatrixSubmoduleDef ℝ B, ∀ y ∈ submoduleMatrixSubmoduleDef ℝ B, matrixLinearDef_962 x y ∈ submoduleMatrixSubmoduleDef ℝ L := fun x hx => matrix_linear_mem_of_submodule_matrix_lem_4 _ (matrixDef_206 ℝ x) fun y hy =>
  matrix_linear_mem_of_submodule_matrix_lem_4 _ ((matrixDef_206 ℝ).flip (submoduleMatrixMatrixDef_2 y)) (fun z hz => Set.mem_of_eq_of_mem (matrix_eq_lem_2512 z y).symm (submodule_matrix_mem_lem_38 (h z hz y hy))) x hx

theorem core_arithmetic_eq_lem_304 (l1 : coefficientNorm) (sqrtNormIntegralDef : ArtinGaloisNs94) (core_arithmetic_le_lem_6338 : MatrixLinearNs992) (s1 : ArtinGaloisNs46) (witt_subspace_eq_lem_2272 : MatrixLinearNs2454) (witt_subspace_eq_lem_3180 : PolynomialRingsNs136) (witt_subspace_le_lem_560 : MatrixLinearNs1934) (m1 : IsMatrixLinearIffPred110) (log_sum_prod_exists_lem : IsMatrixLinearIffPred122) (val_fld_4138 : IsMatrixLinearIffPred74)
    (g r : ℕ) {c : ℝ} (hc : 0 < c) : ∃ f, Poly f ∧ ∀ (𝔨 𝔪 : Lie (g + r)) T (γ : IsMultiplicativeSpectrumPoint g) b s N, s.IsSymm →
      CoreArithmeticNs3204 (combinatorics_graph_eq_lem_20 (combinatoricsGraphDef_32 γ.1) b s) 𝔨 𝔪 → MatrixLinearNs1724 𝔪.toSubmodule N → ArtinGaloisNs1668 𝔨 T → CombinatoricsGraphNs10 c (tau_2 T) → IsConvexMeasureLtPred g r ∈ 𝔨.normalizer →
      MatrixLinearNs1724 (tensorLiouvilleDef_20 𝔨).toSubmodule (f N) ∧ MatrixLinearNs1724 (submoduleAbsDef_2 𝔨) (f N) ∧ MatrixLinearNs1724 (core_arithmetic_eq_lem_192 𝔨) (f N) := by
  obtain ⟨c1, hc1, h4⟩ := witt_subspace_eq_lem_3180 g c hc
  obtain ⟨c2, norm_le_lem_26, h1⟩ := s1 (artinGaloisDef_1040 g) c1 hc1
  have hc3 : 0 < min (min c1 c2) 1 := by positivity
  obtain ⟨abelianHeightsDef_526, absDef_564, hr0⟩ := zmodZmodDef s1 witt_subspace_eq_lem_2272 witt_subspace_le_lem_560 (artinGaloisDef_1040 g) (artinGaloisDef_1040 g) hc3
  obtain ⟨r1, tensorLiouvilleDef_136, hr1⟩ := zmodZmodDef s1 witt_subspace_eq_lem_2272 witt_subspace_le_lem_560 (artinGaloisDef_1040 g) (Fin r) hc3
  obtain ⟨linear_recurrence_eq_lem_96, mvpoly_poly_tot_deg_exists_lem_6, core_arithmetic_eq_zero_lem_46⟩ := matrix_linear_exists_of_submodule_matrix_lem (MatrixLinearNs258 (g := g) (r := r) m1 ⊥ ⊤ ⊤)
  obtain ⟨f1, polynomial_rings_eq_lem_2220, hf1⟩ := matrix_linear_exists_of_submodule_matrix_lem (MatrixLinearNs258 (g := g) (r := r) m1 ⊥ ⊥ ⊤)
  obtain ⟨f2, pf2, hf2⟩ := matrix_linear_exists_of_submodule_matrix_lem (MatrixLinearNs258 (g := g) (r := r) m1 ⊥ ⊥ ⊥)
  have linear_recurrence_eq_lem_476 := mvpoly_poly_tot_deg_exists_lem_6.comp (card_abs_le_lem_128 (artinGaloisDef_1040 (g + r) × artinGaloisDef_1040 (g + r)))
  have linear_recurrence_eq_lem_486 := polynomial_rings_eq_lem_2220.comp (card_abs_le_lem_128 (artinGaloisDef_1040 (g + r) × artinGaloisDef_1040 (g + r)))
  have n0 := Poly.const (Fintype.card (artinGaloisDef_1040 g))
  refine ⟨_, ((absDef_564.comp ((Poly.const (Fintype.card (artinGaloisDef_1040 g × artinGaloisDef_1040 g))).mul
      ((n0.mul ((n0.mul ((Poly.const 1).mul linear_recurrence_eq_lem_476)).mul (.const 1))).mul linear_recurrence_eq_lem_476))).add
    (tensorLiouvilleDef_136.comp ((Poly.const (Fintype.card (artinGaloisDef_1040 g × Fin r))).mul ((n0.mul ((Poly.const 1).mul linear_recurrence_eq_lem_486)).mul linear_recurrence_eq_lem_486)))).add
    (pf2.comp (card_abs_le_lem_128 (artinGaloisDef_1040 (g + r) × artinGaloisDef_1040 (g + r)))), fun 𝔨 𝔪 T γ b s N hs val_lt_lem_128 hm hN hr hw => ?_⟩
  have hγ := ((sqrtNormIntegralDef g).2.1 γ).1
  have hu := SymplecticGroup.symplectic_det hγ
  have hp := hN.2.1
  obtain ⟨-, a2, a3, -⟩ := val_fld_4138 g r T hN.1
  obtain ⟨t1, -, -, matrix_linear_lt_lem_352⟩ := a3 𝔨 hp hw
  obtain ⟨n1, polynomial_rings_not_lem_24, -⟩ := (a2 _ _ _ t1).2.1 (matrix_linear_lt_lem_352 hN).1
  have polynomial_rings_lt_lem_158 := (h4 _ hr).1
  have abelianHeightsDef_260 := (witt_subspace_eq_lem_2272 _ Unit c1 _ _ hc1 polynomial_rings_lt_lem_158).1 _ hc3 ((min_le_left _ _).trans (min_le_left _ _))
  have complexAnalyticDef_38 := (witt_subspace_eq_lem_2272 _ Unit c2 _ _ norm_le_lem_26 (h1 _ _ polynomial_rings_lt_lem_158).2).1 _ hc3 ((min_le_left _ _).trans (min_le_right _ _))
  have complexAnalyticDef_128 := (witt_subspace_eq_lem_2272 (Fin r) Unit 1 1 (fun _ => 1) one_pos ⟨isSymm_one, fun _ => one_pos, fun i j => by
    rw [one_apply]; split_ifs <;> simp, fun m => by simp [dotProduct, sq]⟩).1 _ hc3 (min_le_right _ _)
  have e := matrix_linear_eq_lem_7846 hm
  have core_arithmetic_le_lem_4728 : γ.1 * γ⁻¹.1 = 1 := by rw [← Submonoid.coe_mul, mul_inv_cancel]; rfl
  have mvpolyPolyDef_950 := SymplecticGroup.mem_iff'.1 γ.2
  have core_arithmetic_eq_lem_9840 := SymplecticGroup.mem_iff.1 γ⁻¹.2
  have hz : abs_mem_lem_412 ℚ γ⁻¹.1 = (combinatoricsGraphDef_32 γ.1)⁻¹ := (matrix_mem_lem_264 γ).symm
  refine ⟨matrix_linear_eq_of_matrix_lem_1150 (hr0 _ _ _ _ (J _ ℤ) (J _ ℤ) _ {z | abs_mem_lem_412 ℚ z ∈ tensorLiouvilleDef_20 𝔨 ∧ ∀ i j, |(γ.1 * z * γ⁻¹.1) i j| ≤ linear_recurrence_eq_lem_96 (coreArithmeticDef_352 (artinGaloisDef_1040 (g + r) × artinGaloisDef_1040 (g + r)) N)} _
      abelianHeightsDef_260 complexAnalyticDef_38 (fun _ h => h.1) (fun x hx => ?_) (fun x hx y hy => ?_) fun x hx => ?_)
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)),
    matrix_linear_eq_of_matrix_lem_1150 (hr1 _ _ _ _ (J _ ℤ) 1 _ {z | abs_mem_lem_412 ℚ z ∈ submoduleAbsDef_2 𝔨 ∧ ∀ i j, |(γ.1 * z) i j| ≤ f1 (coreArithmeticDef_352 (artinGaloisDef_1040 (g + r) × artinGaloisDef_1040 (g + r)) N)} _
      abelianHeightsDef_260 complexAnalyticDef_128 (fun _ h => h.1) (fun x hx => ?_) (fun x hx y hy => ?_) fun x hx => ?_)
      ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)), matrix_linear_eq_of_matrix_lem_1150 (fun x hx => ?_) (Nat.le_add_left _ _)⟩
  · have h2 := (val_lt_lem_128 _).1 ((matrix_linear_iff_lem_96 m1 hp).1 hx)
    rw [core_arithmetic_eq_lem_15342 log_sum_prod_exists_lem hγ b hs 0 (t1.1 x hx)] at h2
    refine Set.mem_of_eq_of_mem ?_ (push (core_arithmetic_eq_zero_lem_46 _ _ e) (mulRightLinearMap _ ℚ (combinatoricsGraphDef_32 γ.1) ∘ₗ
      mulLeftLinearMap _ ℚ (combinatoricsGraphDef_32 γ.1)⁻¹ ∘ₗ absAbsDef_14 ℚ) (fun B hB hB' => ?_) _
      ⟨h2, (matrix_linear_iff_lem_1014 m1).2 ⟨0, rfl, _, trivial, _, trivial, _, rfl⟩⟩)
    · show x = (combinatoricsGraphDef_32 γ.1)⁻¹ * absAbsDef_14 ℚ _ * combinatoricsGraphDef_32 γ.1
      rw [matrix_eq_lem_1850, Matrix.mul_assoc, nonsing_inv_mul_cancel_right _ _ hu, nonsing_inv_mul_cancel_left _ _ hu]
    · obtain ⟨_, rfl, a, -, v, -, S, e1⟩ := (matrix_linear_iff_lem_1014 m1).1 hB'.2
      obtain ⟨v', S', mvpoly_poly_eq_lem_1986, -⟩ := abs_le_of_sum_lem m1 log_sum_prod_exists_lem hγ b hs hp val_lt_lem_128 (e1.symm ▸ hB'.1 :)
      have e2 : abs_mem_lem_412 ℚ (γ⁻¹.1 * absAbsDef_14 ℤ B * γ.1) = (combinatoricsGraphDef_32 γ.1)⁻¹ * absAbsDef_14 ℚ (abs_mem_lem_412 ℚ B) * combinatoricsGraphDef_32 γ.1 := by
        rw [matrix_linear_eq_of_matrix_lem_492, matrix_linear_eq_of_matrix_lem_492, hz]; rfl
      refine ⟨_, ⟨?_, fun i j => ?_⟩, e2⟩
      · rw [e2, ← e1, matrix_eq_lem_1850]
        exact (matrix_linear_iff_lem_96 m1 hp).2 (IsMatrixLinearIffPred80 m1 hp hw mvpoly_poly_eq_lem_1986).1
      · rw [Matrix.mul_assoc, Matrix.mul_assoc _ γ.1, core_arithmetic_le_lem_4728, Matrix.mul_one, ← Matrix.mul_assoc, core_arithmetic_le_lem_4728, Matrix.one_mul]
        exact hB _ _
  · have e1 : J (Fin g) ℤ * x * J (Fin g) ℤ =
        γ.1ᵀ * (J (Fin g) ℤ * (γ.1 * x * γ⁻¹.1) * J (Fin g) ℤ) * γ⁻¹.1ᵀ := by
      conv_lhs => rw [← congrArg₂ (fun A B => A * x * B) mvpolyPolyDef_950 core_arithmetic_eq_lem_9840]
      simp only [Matrix.mul_assoc]
    rw [e1, transpose_mul, transpose_mul γ.1ᵀ, transpose_transpose, transpose_transpose, Matrix.mul_assoc,
      trace_mul_comm, Matrix.mul_assoc _ γ.1, Matrix.mul_assoc _ (γ.1 * y)]
    exact card_abs_le_of_matrix_lem_8 (card_abs_le_of_matrix_lem_20 (card_abs_le_of_matrix_lem_20 abs_le_lem_1772 hx.2) abs_le_lem_1772) hy.2
  · refine ⟨_, (core_arithmetic_le_lem_6338 g _ _ n1).1 _ (submodule_matrix_mem_lem_38 hx), ?_⟩
    have e1 : (matrixMatrixDef_250 (tau_2 T))⁻¹ = -(artinGaloisDef_132 (tau_2 T) * J (Fin g) ℝ) := Matrix.inv_eq_right_inv (by
      rw [matrixMatrixDef_250, neg_mul_neg, Matrix.mul_assoc, ← Matrix.mul_assoc (artinGaloisDef_132 _), ((l1 g).1 _ hr.1).1, neg_one_mul, mul_neg,
        J_squared, neg_neg])
    rw [e1, matrixMatrixDef_250, abs_lt_lem_434]
    simp only [neg_mul, mul_neg, neg_neg, Matrix.mul_assoc]
  · have h2 := (val_lt_lem_128 _).1 ((submodule_abs_iff_lem_8 m1).1 hx)
    rw [matrix_linear_eq_lem_2780 log_sum_prod_exists_lem hγ b hs] at h2
    refine Set.mem_of_eq_of_mem ?_ (push (hf1 _ _ e) (mulLeftLinearMap _ ℚ (combinatoricsGraphDef_32 γ.1)⁻¹ ∘ₗ coreArithmeticDef_2466 ℚ) (fun B hB hB' => ?_) _
      ⟨h2, (matrix_linear_iff_lem_1014 m1).2 ⟨0, rfl, 0, rfl, _, trivial, _, rfl⟩⟩)
    · rw [LinearMap.comp_apply, matrix_eq_lem_2666, zero_smul, add_zero]
      exact (nonsing_inv_mul_cancel_left _ _ hu).symm
    · obtain ⟨_, rfl, _, rfl, v, -, S, e1⟩ := (matrix_linear_iff_lem_1014 m1).1 hB'.2
      obtain ⟨v', S', mvpoly_poly_eq_lem_1986, -, polynomial_rings_eq_lem_4406⟩ := abs_le_of_sum_lem m1 log_sum_prod_exists_lem hγ b hs hp val_lt_lem_128 (e1.symm ▸ hB'.1 :)
      have e2 : abs_mem_lem_412 ℚ (γ⁻¹.1 * coreArithmeticDef_2466 ℤ B) = (combinatoricsGraphDef_32 γ.1)⁻¹ * coreArithmeticDef_2466 ℚ (abs_mem_lem_412 ℚ B) := by rw [matrix_linear_eq_of_matrix_lem_492, hz]; rfl
      refine ⟨_, ⟨?_, fun i j => ?_⟩, e2⟩
      · rw [e2, ← e1, matrix_eq_lem_2666, ← (polynomial_rings_eq_lem_4406 rfl rfl).1]
        exact (IsMatrixLinearIffPred80 m1 hp hw mvpoly_poly_eq_lem_1986).2.1
      · rw [← Matrix.mul_assoc, core_arithmetic_le_lem_4728, Matrix.one_mul]
        exact hB _ _
  · have e1 : J (Fin g) ℤ * x = γ.1ᵀ * (J (Fin g) ℤ * (γ.1 * x)) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, mvpolyPolyDef_950]
    rw [Matrix.mul_one, e1, transpose_mul γ.1ᵀ, transpose_transpose, Matrix.mul_assoc]
    exact card_abs_le_of_matrix_lem_8 (card_abs_le_of_matrix_lem_20 abs_le_lem_1772 hx.2) hy.2
  · refine ⟨_, Submodule.neg_mem _ (polynomial_rings_not_lem_24 x hx).1, ?_⟩
    rw [matrixMatrixDef_250, abs_lt_lem_434, abs_mem_lem_412, Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc (J _ _)]
  · have h2 := (val_lt_lem_128 _).1 ((submodule_abs_iff_lem_4 m1).1 hx)
    rw [matrix_linear_eq_lem_2780 log_sum_prod_exists_lem hγ b hs] at h2
    simp only [Matrix.mul_zero, zero_smul, add_zero, matrix_linear_eq_zero_lem_1008, mul_zero] at h2
    refine Set.mem_of_eq_of_mem (matrix_eq_lem_1266 0 0 0 x).symm (push (hf2 _ _ e) (artinGaloisDef_1286 ℚ) (fun B hB hB' => ?_) _
      ⟨h2, (matrix_linear_iff_lem_1014 m1).2 ⟨0, rfl, 0, rfl, 0, rfl, _, rfl⟩⟩)
    obtain ⟨_, rfl, _, rfl, _, rfl, S, e1⟩ := (matrix_linear_iff_lem_1014 m1).1 hB'.2
    obtain ⟨v', S', mvpoly_poly_eq_lem_1986, -, polynomial_rings_eq_lem_4406⟩ := abs_le_of_sum_lem m1 log_sum_prod_exists_lem hγ b hs hp val_lt_lem_128 (e1.symm ▸ hB'.1 :)
    refine ⟨?_, artinGaloisDef_1286 ℤ B, fun i j => hB _ _, rfl⟩
    rw [← e1, matrix_eq_lem_1266, ← (polynomial_rings_eq_lem_4406 rfl rfl).2 rfl]
    exact (IsMatrixLinearIffPred80 m1 hp hw mvpoly_poly_eq_lem_1986).2.2

end OptimalSubvarieties.ArtinGaloisNs1838
