import Proofs.ComplexAnalytic.OptimalSubvarietiesComplexAnalytic96
import Proofs.CombinatoricsGraph.CoreArithmeticNs4000CombinatoricsGraphEq
import Proofs.PolynomialRings.CoreArithmeticNs4000PolynomialRingsExists
set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.G
open Matrix Complex MatrixLinearNs2372
open MatrixLinearNs2372.CoreArithmeticNs4000 (artinGaloisDef_1422 L CoreArithmeticNs3092 CoreArithmeticNs3660 MatrixLinearNs1366 CoreArithmeticNs626 ArtinGaloisNs2546 CoreArithmeticNs1448 LinearRecurrenceNs110 submoduleDef_248 sumDef polynomial_rings_eq_of_matrix_lem_166 witt_subspace_eq_lem_2366 complexAnalyticDef_22 matrix_zmod_iff_lem_18 ideal_matrix_prime_iff_lem_2 schemesCurvesDef_320 core_arithmetic_iff_lem_432 CoreArithmeticNs3798 AbelianHeightsNs314 matrixDef_610 IsMatrixIffPred2 matrix_linear_eq_lem_12874)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ} {σ : ℂ ≃+* ℂ} {T T' : ArtinGaloisNs1088 (g + r)} {u : ℕ → AbelianHeightsNs14 (g + r) ℤ}

def witt_subspace_eq_lem_2272 {R : Type} (A : AbelianHeightsNs14 (g + r) R) : LinearRecurrenceNs110 (artinGaloisDef_1040 g) (Fin r) R := A.submatrix (matrix_linear_eq_lem_9940 g r) (matrix_linear_eq_lem_9940 g r)
theorem core_arithmetic_eq_lem_20586 {R : Type} (A : LinearRecurrenceNs110 (artinGaloisDef_1040 g) (Fin r) R) : witt_subspace_eq_lem_2272 (reindex (matrix_linear_eq_lem_9940 g r) (matrix_linear_eq_lem_9940 g r) A) = A := by ext; simp [witt_subspace_eq_lem_2272]
theorem core_arithmetic_eq_lem_21892 {R : Type} [CommRing R] (A B : AbelianHeightsNs14 (g + r) R) : witt_subspace_eq_lem_2272 (A * B) = witt_subspace_eq_lem_2272 A * witt_subspace_eq_lem_2272 B :=
  (submatrix_mul_equiv _ _ _ _ _).symm
theorem matrix_linear_exists_lem_938 {R : Type} (A : AbelianHeightsNs14 (g + r) R) : artin_galois_mem_lem_1100 A = (witt_subspace_eq_lem_2272 A).toBlocks₁₁ := by ext (i | i) (j | j) <;> rfl
theorem core_arithmetic_eq_lem_6530 (i : Fin g) : matrix_linear_eq_lem_9940 g r (.inl (.inl i)) = .inl (Fin.castAdd r i) := rfl
theorem core_arithmetic_eq_lem_1168 (i : Fin g) : matrix_linear_eq_lem_9940 g r (.inl (.inr i)) = .inr (Fin.castAdd r i) := rfl
theorem core_arithmetic_eq_lem_3988 (i : Fin r) : matrix_linear_eq_lem_9940 g r (.inr (.inl i)) = .inl (Fin.natAdd g i) := rfl
theorem core_arithmetic_eq_lem_17354 (i : Fin r) : matrix_linear_eq_lem_9940 g r (.inr (.inr i)) = .inr (Fin.natAdd g i) := rfl
theorem abs_iff_lem_42 : witt_subspace_eq_lem_2272 (J (Fin (g + r)) ℤ) = CoreArithmeticNs1448 (Fin r) (J (Fin g) ℤ) := by
  ext ((i | i) | i | i) ((j | j) | j | j) <;> simp [witt_subspace_eq_lem_2272, J, CoreArithmeticNs1448, core_arithmetic_eq_lem_6530, core_arithmetic_eq_lem_1168, core_arithmetic_eq_lem_3988, core_arithmetic_eq_lem_17354, one_apply, Fin.ext_iff] <;> omega
theorem core_arithmetic_iff_lem_886 {N : ℕ} {A B : AbelianHeightsNs14 (g + r) ℤ} : CoreArithmeticNs4000.MatrixLinearNs774 N (witt_subspace_eq_lem_2272 A) (witt_subspace_eq_lem_2272 B) ↔ TensorLiouvilleNs68 N A B :=
  ⟨fun h i j => by simpa [witt_subspace_eq_lem_2272] using h ((matrix_linear_eq_lem_9940 g r).symm i) ((matrix_linear_eq_lem_9940 g r).symm j), fun h _ _ => h _ _⟩
theorem core_arithmetic_iff_lem_896 {A : AbelianHeightsNs14 (g + r) ℤ} :
    CoreArithmeticNs4000.CoreArithmeticNs1118 (witt_subspace_eq_lem_2272 A) ↔ ∀ j, A (.inr (Fin.natAdd g j)) = Pi.single (.inr (Fin.natAdd g j)) 1 := by
  refine forall_congr' fun j => ⟨fun h => funext fun a => ?_, fun h => funext fun a => (congrFun h (matrix_linear_eq_lem_9940 g r a)).trans ?_⟩
  · obtain ⟨a, rfl⟩ := (matrix_linear_eq_lem_9940 g r).surjective a
    exact (congrFun h a).trans (by simp [← core_arithmetic_eq_lem_17354, Pi.single_apply])
  · simp [← core_arithmetic_eq_lem_17354, Pi.single_apply]
theorem combinatorics_graph_eq_lem_2566 (τ : ArtinGaloisNs1088 g) (y : artinGaloisDef_1040 g → ℝ) : IsArtinGaloisLePred46 τ y = artinGaloisDef_1422 τ (sumDef y) := by
  unfold IsArtinGaloisLePred46 artinGaloisDef_1422 CoreArithmeticNs4000.term
  congr 1; ext n; congr 1
  simp [dotProduct, mulVec, CoreArithmeticNs4000.complex_analytic_eq_lem_268, sub_eq_add_neg, neg_div, sumDef]
theorem core_arithmetic_eq_lem_6868 (τ : ArtinGaloisNs1088 g) (x y : artinGaloisDef_1040 g → ℝ) : core_arithmetic_le_lem_36 τ x y = L (J (Fin g) ℤ) (sumDef x) (artinGaloisDef_1422 τ) (sumDef y) := by
  rw [core_arithmetic_le_lem_36, CoreArithmeticNs4000.complex_analytic_eq_of_matrix_lem, combinatorics_graph_eq_lem_2566, CoreArithmeticNs4000.artinGaloisDef_26, ← CoreArithmeticNs4000.matrix_eq_lem_2388, CoreArithmeticNs4000.complex_analytic_eq_of_matrix_lem_26, CoreArithmeticNs4000.abs_lt_lem_494]
  congr 2
  · simp [dotProduct, sumDef]
  · ext; simp [sumDef, add_comm]
abbrev IsAbsExistsPred162 (T : ArtinGaloisNs1088 (g + r)) := CoreArithmeticNs3092 (J (Fin g) ℤ) (artinGaloisDef_1422 (tau_2 T)) (matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 T)) (matrixLinearDef_1370 T)
abbrev IsZmodEqPred (σ : ℂ ≃+* ℂ) (T T' : ArtinGaloisNs1088 (g + r)) (U : ℕ → LinearRecurrenceNs110 (artinGaloisDef_1040 g) (Fin r) ℤ) : Prop :=
  CoreArithmeticNs3660 (J (Fin g) ℤ) σ (artinGaloisDef_1422 (tau_2 T)) (artinGaloisDef_1422 (tau_2 T')) (matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 T)) (matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 T')) (matrixLinearDef_1370 T) (matrixLinearDef_1370 T') U
theorem core_arithmetic_exists_lem_200 (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) (hT : T ∈ absDef_574 g r) (y : artinGaloisDef_1040 (g + r) → ℚ) : matrix_linear_ne_zero_lem_22 T y = IsAbsExistsPred162 T fun a => (y (matrix_linear_eq_lem_9940 g r a) : ℂ) := by
  obtain ⟨x, t, m, rfl⟩ : ∃ (x : artinGaloisDef_1040 g → ℚ) (t m : Fin r → ℚ), y = Sum.elim x (Sum.elim t (-m)) ∘ (matrix_linear_eq_lem_9940 g r).symm :=
    ⟨fun i => y (matrix_linear_eq_lem_9940 g r (.inl i)), fun i => y (matrix_linear_eq_lem_9940 g r (.inr (.inl i))), fun i => -y (matrix_linear_eq_lem_9940 g r (.inr (.inr i))), by
      ext a; obtain ⟨a | a | a, rfl⟩ := (matrix_linear_eq_lem_9940 g r).surjective a <;> simp⟩
  have e : (fun a => (((Sum.elim x (Sum.elim t (-m)) ∘ (matrix_linear_eq_lem_9940 g r).symm) (matrix_linear_eq_lem_9940 g r a) : ℚ) : ℂ)) =
      CoreArithmeticNs4000.matrix_linear_ne_zero_lem_4 (sumDef fun i => x i) (fun i => t i) (-fun i => (m i : ℂ)) := by ext (a | a | a) <;> simp [sumDef]
  rw [((mvpoly_poly_eq_lem_1986 g r).1 T hT).1, e, IsAbsExistsPred162, CoreArithmeticNs4000.core_arithmetic_eq_lem_4534, core_arithmetic_eq_lem_6868, show sumDef (polynomial_rings_eq_lem_2610 T *ᵥ fun j => (m j : ℝ)) = matrixMatrixDef_14 (polynomial_rings_eq_lem_2610 T) *ᵥ fun i => (m i : ℂ) by
    ext; simp [sumDef, matrixMatrixDef_14, mulVec, dotProduct]]
theorem core_arithmetic_eq_lem_14794 (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) (hT : T ∈ absDef_574 g r) (y : artinGaloisDef_1040 (g + r) → ℤ) (N : ℕ) :
    (matrix_linear_ne_zero_lem_22 T fun i => (y i : ℚ) / N) = IsAbsExistsPred162 T ((N : ℂ)⁻¹ • submoduleDef_248 (y ∘ matrix_linear_eq_lem_9940 g r)) := by
  rw [core_arithmetic_exists_lem_200 mvpoly_poly_eq_lem_1986 hT]; congr 1; ext a; simp [CoreArithmeticNs4000.complex_analytic_eq_lem_268, div_eq_inv_mul]
theorem core_arithmetic_iff_lem_668 (A : AbelianHeightsNs14 (g + r) ℤ) (y : artinGaloisDef_1040 (g + r) → ℤ) : (A *ᵥ y) ∘ matrix_linear_eq_lem_9940 g r = witt_subspace_eq_lem_2272 A *ᵥ (y ∘ matrix_linear_eq_lem_9940 g r) := by
  rw [witt_subspace_eq_lem_2272, submatrix_mulVec_equiv]; congr 2; ext; simp
theorem core_arithmetic_iff_lem_898 (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) (hT : T ∈ absDef_574 g r) (hT' : T' ∈ absDef_574 g r) {κ : ℂ} {N N' : ℕ} (a : 0 < N') (b : 2 * N ^ 2 ∣ N')
    {A : AbelianHeightsNs14 (g + r) ℤ} : (∀ y : artinGaloisDef_1040 (g + r) → ℤ, σ (matrix_linear_ne_zero_lem_22 T fun i => (y i : ℚ) / N) = κ * matrix_linear_ne_zero_lem_22 T' fun i => ((A *ᵥ y) i : ℚ) / N) ↔
      ∀ y, (N : ℂ) • y ∈ complexAnalyticDef_22 _ → σ (IsAbsExistsPred162 T y) = κ * IsAbsExistsPred162 T' (polynomial_rings_eq_of_matrix_lem_166 (witt_subspace_eq_lem_2272 A) *ᵥ y) := by
  have h0 : (N : ℂ) ≠ 0 := by rw [Nat.cast_ne_zero]; rintro rfl; simp at b; omega
  simp only [core_arithmetic_eq_lem_14794 mvpoly_poly_eq_lem_1986 hT, core_arithmetic_eq_lem_14794 mvpoly_poly_eq_lem_1986 hT', core_arithmetic_iff_lem_668, ← CoreArithmeticNs4000.matrix_eq_lem_1022, ← mulVec_smul]
  refine ⟨fun h y ⟨m, hm⟩ => ?_, fun h y => h _ (by rw [smul_inv_smul₀ h0]; exact CoreArithmeticNs4000.matrix_mem_lem_242 _)⟩
  have := h (m ∘ (matrix_linear_eq_lem_9940 g r).symm)
  rwa [show (m ∘ (matrix_linear_eq_lem_9940 g r).symm) ∘ matrix_linear_eq_lem_9940 g r = m by ext; simp, hm, inv_smul_smul₀ h0] at this
theorem core_arithmetic_iff_lem_18 {N : ℕ} {A : AbelianHeightsNs14 (g + r) ℤ} {k : ℤ} : TensorLiouvilleNs68 N (Aᵀ * J (Fin (g + r)) ℤ * A) (k • J (Fin (g + r)) ℤ) ↔
    CoreArithmeticNs4000.MatrixLinearNs774 N ((witt_subspace_eq_lem_2272 A)ᵀ * CoreArithmeticNs1448 (Fin r) (J (Fin g) ℤ) * witt_subspace_eq_lem_2272 A) (k • CoreArithmeticNs1448 (Fin r) (J (Fin g) ℤ)) := by
  rw [← core_arithmetic_iff_lem_886, core_arithmetic_eq_lem_21892, core_arithmetic_eq_lem_21892, ← abs_iff_lem_42]; rfl
theorem zmod_eq_lem_808 (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) (hT : T ∈ absDef_574 g r) (hT' : T' ∈ absDef_574 g r) (core_arithmetic_ne_zero_lem_468 : ∀ N N', 0 < N' → N ∣ N' → TensorLiouvilleNs68 N (u N) (u N'))
    (row : ∀ N j, u N (.inr (Fin.natAdd g j)) = Pi.single (.inr (Fin.natAdd g j)) 1)
    (mul : ∀ N : ℕ, 0 < N → ∃ k : ℤ, σ (ex (1 / N)) = ex (k / N) ∧
      TensorLiouvilleNs68 N ((u N)ᵀ * J (Fin (g + r)) ℤ * u N) (k • J (Fin (g + r)) ℤ))
    (val : ∃ κ : ℂ, κ ≠ 0 ∧ ∀ N N' : ℕ, 0 < N' → 2 * N ^ 2 ∣ N' → ∀ y : artinGaloisDef_1040 (g + r) → ℤ,
      σ (matrix_linear_ne_zero_lem_22 T fun i => (y i : ℚ) / N) = κ * matrix_linear_ne_zero_lem_22 T' fun i => ((u N' *ᵥ y) i : ℚ) / N) : IsZmodEqPred σ T T' fun N => witt_subspace_eq_lem_2272 (u N) :=
  ⟨⟨fun N N' a b => core_arithmetic_iff_lem_886.2 (core_arithmetic_ne_zero_lem_468 N N' a b), fun N h => (mul N h).imp fun _ a => ⟨a.1, core_arithmetic_iff_lem_18.1 a.2⟩,
    val.imp fun _ h => ⟨h.1, fun N N' a b => (core_arithmetic_iff_lem_898 mvpoly_poly_eq_lem_1986 hT hT' a b).1 (h.2 N N' a b)⟩⟩, fun N => core_arithmetic_iff_lem_896.2 (row N)⟩
theorem IsMatrixLinearLePred76 (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) (m : TensorLiouvilleStruct16 σ T T' u) : IsZmodEqPred σ T T' fun N => witt_subspace_eq_lem_2272 (u N) := zmod_eq_lem_808 mvpoly_poly_eq_lem_1986 m.src m.tgt m.core_arithmetic_ne_zero_lem_468 m.row m.mul m.val
theorem core_arithmetic_prop_lem_2658 (l1 : coefficientNorm) (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) (hT : T ∈ absDef_574 g r) (hT' : T' ∈ absDef_574 g r) (m : IsZmodEqPred σ T T' fun N => witt_subspace_eq_lem_2272 (u N)) :
    TensorLiouvilleStruct16 σ T T' u := by
  obtain ⟨κ, V⟩ := m.am.val
  refine ⟨hT, hT', core_arithmetic_iff_lem_432.2 ⟨hT.2, hT'.2, ?_⟩, fun N N' a b => core_arithmetic_iff_lem_886.1 (m.am.core_arithmetic_ne_zero_lem_468 N N' a b), fun N => core_arithmetic_iff_lem_896.1 (m.row N),
    fun N h => (m.am.mul N h).imp fun _ a => ⟨a.1, core_arithmetic_iff_lem_18.2 a.2⟩, κ, V.1,
    fun N N' a b => (core_arithmetic_iff_lem_898 mvpoly_poly_eq_lem_1986 hT hT' a b).2 (V.2 N N' a b)⟩
  simp only [matrix_linear_exists_lem_938]; exact (m.artinGaloisDef_58 (schemesCurvesDef_320 l1 hT'.2) V).2.1
theorem core_arithmetic_eq_lem_7720 (l1 : coefficientNorm) (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) (hT : T ∈ absDef_574 g r) (hT' : T' ∈ absDef_574 g r) {U : ℕ → LinearRecurrenceNs110 (artinGaloisDef_1040 g) (Fin r) ℤ}
    (m : IsZmodEqPred σ T T' U) : TensorLiouvilleStruct16 σ T T' fun N => reindex (matrix_linear_eq_lem_9940 g r) (matrix_linear_eq_lem_9940 g r) (U N) :=
  core_arithmetic_prop_lem_2658 l1 mvpoly_poly_eq_lem_1986 hT hT' (by simpa only [core_arithmetic_eq_lem_20586] using m)
theorem convex_measure_prop_of_coprime_lem (M : ℕ) (τ : ArtinGaloisNs1088 g) (y : artinGaloisDef_1040 g → ℝ) : convex_measure_eq_lem_120 M τ y = CoreArithmeticNs4000.matrixMatrixDef_158 (J (Fin g) ℤ) (artinGaloisDef_1422 τ) M (sumDef y) := by
  ext c
  rw [convex_measure_eq_lem_120, core_arithmetic_eq_lem_6868, CoreArithmeticNs4000.matrixMatrixDef_158, show (sumDef fun i => ((c i : ℕ) : ℝ) / M) = CoreArithmeticNs4000.core_arithmetic_eq_of_matrix_lem_476 M c by
    ext; simp [sumDef, CoreArithmeticNs4000.core_arithmetic_eq_of_matrix_lem_476, CoreArithmeticNs4000.complex_analytic_eq_lem_268, div_eq_inv_mul]]
theorem coreArithmeticDef_210 (h : MvpolyPolyIdealStruct148) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) : CoreArithmeticNs4000.PolynomialRingsNs2170 (J (Fin g) ℤ) (artinGaloisDef_1422 τ) := by
  refine ⟨fun y hy => ?_, fun N hN y y' hy hy' p => ?_, fun N hN x h0 hx => ?_⟩
  · rw [hy.eq, ← convex_measure_prop_of_coprime_lem]; exact (h g 2 two_pos dvd_rfl τ hτ).1 _
  · rw [hy.eq, hy'.eq, ← convex_measure_prop_of_coprime_lem, ← convex_measure_prop_of_coprime_lem] at p
    obtain ⟨l, e⟩ := (h g _ (by omega) (Dvd.intro _ rfl) τ hτ).2.1 _ _ p
    refine ⟨_, CoreArithmeticNs4000.matrix_mem_lem_242 l, ?_⟩
    rw [hy'.eq, e]; ext i; apply Complex.ext <;> simp [sumDef, CoreArithmeticNs4000.complex_analytic_eq_lem_268, hy i]
  · obtain ⟨y, p⟩ := (h g _ (by omega) (Dvd.intro _ rfl) τ hτ).2.2.2 x h0 fun k P a b => hx k P a fun y hy => by
      rw [hy.eq, ← convex_measure_prop_of_coprime_lem]; exact b _
    exact ⟨_, CoreArithmeticNs4000.complex_analytic_eq_lem_640 y, convex_measure_prop_of_coprime_lem _ τ y ▸ p⟩
theorem core_arithmetic_eq_of_matrix_lem_438 {a b : Type} (X : Matrix a b ℝ) : CoreArithmeticNs4000.CoreArithmeticNs918 (matrixMatrixDef_14 X) := fun _ _ => ofReal_im _

theorem schemes_curves_eq_lem_2 (l1 : coefficientNorm) (sqrtNormIntegralDef : ArtinGaloisNs94) : TendstoIntegralStruct := by
  intro g γ
  obtain ⟨τ₀, h0⟩ := (l1 g).2.2.2
  have hs := SymplecticGroup.mem_iff'.1 γ.2
  obtain ⟨e, h1, h2⟩ := CoreArithmeticNs4000.combinatorics_graph_eq_zero_of_matrix_lem_2 (schemesCurvesDef_320 l1 h0) hs
  refine ⟨e, fun h => h1 (CoreArithmeticNs4000.core_arithmetic_eq_lem_2592 l1 (N := 1) (Or.inl h)), fun τ hτ => ?_⟩
  obtain ⟨c, hc, h⟩ := CoreArithmeticNs4000.combinatorics_graph_ne_zero_of_matrix_lem (schemesCurvesDef_320 l1 hτ) (schemesCurvesDef_320 l1 (CoreArithmeticNs4000.core_arithmetic_mem_lem_172 sqrtNormIntegralDef γ hτ).1) hs (CoreArithmeticNs4000.core_arithmetic_mem_lem_172 sqrtNormIntegralDef γ hτ).2 h2
  refine ⟨c, hc, fun y => ?_⟩
  rw [combinatorics_graph_eq_lem_2566, CoreArithmeticNs4000.matrix_linear_eq_lem_7458, ← CoreArithmeticNs4000.complex_analytic_eq_of_matrix_lem_26, CoreArithmeticNs4000.matrix_eq_lem_2388, h, core_arithmetic_eq_lem_6868, show (sumDef fun i => (e i : ℝ) / 2) = (2 : ℂ)⁻¹ • submoduleDef_248 e by
    ext; simp [sumDef, CoreArithmeticNs4000.complex_analytic_eq_lem_268, div_eq_inv_mul]]
theorem core_arithmetic_eq_lem_5294 (l1 : coefficientNorm) (abelian_heights_eq_lem_2914 : IsMatrixLinearIffPred138) (hF : MvpolyPolyIdealStruct148) (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) : IsTensorLiouvilleExistsPred28 := by
  intro g r σ T τ' u₀ hT m L₀ hL
  have h := (core_arithmetic_iff_lem_432.1 m).2.2
  obtain ⟨κ, V⟩ := h.val
  obtain ⟨v', s', B, C, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148, a7⟩ := CoreArithmeticNs4000.CoreArithmeticNs1928.lift ⟨⟨_, _, schemesCurvesDef_320 l1 m.src⟩, ⟨_, _, schemesCurvesDef_320 l1 m.tgt⟩, h, V,
    coreArithmeticDef_210 hF m.src, coreArithmeticDef_210 hF m.tgt⟩ (core_arithmetic_eq_of_matrix_lem_438 (polynomial_rings_eq_lem_2610 T)) (matrixLinearDef_1370 T) hL
  obtain ⟨k, M⟩ := CoreArithmeticNs4000.core_arithmetic_eq_of_matrix_lem_290 h (schemesCurvesDef_320 l1 m.tgt) V.1 polynomial_rings_le_lem_1056 (fun N hN => ideal_matrix_prime_iff_lem_2.2 (by rw [polynomial_rings_exists_lem_148 N hN])) a7
  obtain ⟨c1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634, -⟩ := (abelian_heights_eq_lem_2914 g r).2.1 τ' m.tgt (v'.map re) s' a2
  have e : matrixMatrixDef_14 (v'.map re) = v' := by ext i j; apply Complex.ext <;> simp [matrixMatrixDef_14, a1 i j]
  refine ⟨_, _, core_arithmetic_eq_lem_7720 l1 mvpoly_poly_eq_lem_1986 hT c1 (by rw [IsZmodEqPred, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634, e]; exact M), c2, fun N => by rw [matrix_linear_exists_lem_938, core_arithmetic_eq_lem_20586]; rfl,
    fun j => funext fun a => ?_⟩
  obtain ⟨a | a | a, rfl⟩ := (matrix_linear_eq_lem_9940 g r).surjective a <;> simp [← core_arithmetic_eq_lem_17354, MatrixLinearNs1366, CoreArithmeticNs626, a3, polynomial_rings_le_lem_1128, Pi.single_apply, one_apply]
theorem poly_analytic_eq_lem (l1 : coefficientNorm) (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) (h : IsTensorLiouvilleExistsPred28) : IsComplexAnalyticExistsPred40 := by
  intro g r M hM G σ hσ T hT
  obtain ⟨τ', u₀, m, k, e, hk⟩ := G σ _ hT.2
  have h2 : 0 < 2 * M ^ 2 := by positivity
  obtain ⟨T', u, m', -, p, q⟩ := h g r σ T τ' u₀ hT m _ h2
  have X := IsMatrixLinearLePred76 mvpoly_poly_eq_lem_1986 m'
  obtain ⟨k', hk', n, -⟩ := X.sum_exists_of_lin_indep_lem matrix_linear_eq_lem_12874 h2
  have z : σ (ex (1 / (2 * M ^ 2 : ℕ))) = ex ((1 : ℤ) / (2 * M ^ 2 : ℕ)) := by push_cast; exact hσ
  have e1 := ideal_matrix_prime_iff_lem_2.1 (CoreArithmeticNs4000.matrix_eq_of_zmod_lem_12 (g := g) (CoreArithmeticNs4000.zmod_eq_lem_1032 h2 (a := k) (Eq.trans (by push_cast; exact hk.symm) z)))
  have e2 := CoreArithmeticNs4000.zmod_eq_lem_1032 h2 (hk'.symm.trans z)
  have matrix_linear_eq_lem_9940 : matrixDef_610 (witt_subspace_eq_lem_2272 (u (2 * M ^ 2))) = 0 := by
    ext i j; simpa [← core_arithmetic_eq_lem_17354, Pi.single_apply, matrixDef_610, witt_subspace_eq_lem_2272] using congrFun (q j) (matrix_linear_eq_lem_9940 g r (.inl i))
  have matrix_linear_eq_lem_662 : IsMatrixIffPred2 (witt_subspace_eq_lem_2272 (u (2 * M ^ 2))) = 0 := by
    ext i j; simpa [← core_arithmetic_eq_lem_17354, Pi.single_apply, IsMatrixIffPred2, witt_subspace_eq_lem_2272] using congrFun (q j) (OptimalSubvarieties.matrix_linear_eq_lem_9940 g r (.inr (.inl i)))
  have matrix_linear_eq_lem_8308 : MatrixLinearNs1366 (J (Fin g) ℤ) (CoreArithmeticNs4000.matrix_linear_le_lem_12 g 1) (0 : MatrixLinearNs2262 g r ℤ) 1 0 = 1 := by simp [MatrixLinearNs1366, CoreArithmeticNs626, CoreArithmeticNs4000.polynomial_rings_lt_lem_178]
  have c : CoreArithmeticNs4000.MatrixLinearNs774 (2 * M ^ 2) (witt_subspace_eq_lem_2272 (u (2 * M ^ 2))) 1 := matrix_zmod_iff_lem_18.2 ((matrix_zmod_iff_lem_18.1 n).trans (by
    rw [← matrix_linear_eq_lem_8308, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, ← matrix_linear_exists_lem_938, p, e, ← CoreArithmeticNs4000.matrix_linear_le_lem_12]
    simp only [MatrixLinearNs1366, CoreArithmeticNs4000.artin_galois_eq_lem_2758, CoreArithmeticNs4000.core_arithmetic_eq_of_matrix_lem_284, CoreArithmeticNs4000.core_arithmetic_eq_of_matrix_lem_208, eq_intCast, e1, e2]))
  obtain ⟨κ, hκ, V⟩ := X.am.val
  have f : ∀ y : artinGaloisDef_1040 (g + r) → ℚ, (∀ a, ∃ n : ℤ, (n : ℚ) = M * y a) → σ (matrix_linear_ne_zero_lem_22 T y) = κ * matrix_linear_ne_zero_lem_22 T' y := fun y hy => by
    choose n hn using hy
    have hz : (M : ℂ) • (fun a => (y (OptimalSubvarieties.matrix_linear_eq_lem_9940 g r a) : ℂ)) ∈ complexAnalyticDef_22 _ :=
      ⟨n ∘ OptimalSubvarieties.matrix_linear_eq_lem_9940 g r, funext fun a => show ((n _ : ℤ) : ℂ) = M * (y _ : ℂ) by exact_mod_cast hn _⟩
    rw [core_arithmetic_exists_lem_200 mvpoly_poly_eq_lem_1986 hT, core_arithmetic_exists_lem_200 mvpoly_poly_eq_lem_1986 m'.tgt, V M _ h2 dvd_rfl _ hz, CoreArithmeticNs4000.core_arithmetic_eq_lem_18870 (schemesCurvesDef_320 l1 m'.pure.tgt) (X.row _)
      (matrix_linear_eq_lem_8308 ▸ CoreArithmeticNs4000.core_arithmetic_prop_of_matrix_lem_30 _ _ _ _ _) c dvd_rfl hz, map_one, one_mulVec]
  have hM' : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  refine ⟨T', u, m', hT, m'.tgt, κ⁻¹, inv_ne_zero hκ, funext fun c => ?_⟩
  rw [Pi.smul_apply, co, co, f, smul_eq_mul, inv_mul_cancel_left₀ hκ]
  rintro (a | a) <;> refine Fin.addCases (fun i => ?_) (fun j => ?_) a
  · exact ⟨(c.2 (.inl i) : ℕ), by simp [mul_div_cancel₀ _ hM']⟩
  · exact ⟨0, by simp⟩
  · exact ⟨(c.2 (.inr i) : ℕ), by simp [mul_div_cancel₀ _ hM']⟩
  · obtain ⟨_ | p, c⟩ := c
    · exact ⟨0, by simp⟩
    · exact ⟨if j = p.1.1 ∨ j = p.1.2 then -M else 0, by simp⟩

end OptimalSubvarieties.G
