import Proofs.ArtinGalois.MatrixLinearNs1876Sum210
import Proofs.MatrixLinear.MatrixLinearNs1834MvpolyPolyCard

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimuraBounds.B.MatrixLinearNs1834
open Matrix Finset MatrixLinearNs642 MatrixLinearNs642.B MatrixLinearNs642.MatrixLinearNs190
open MatrixLinearNs2372 (ArtinGaloisNs1088 AbelianHeightsNs14 IsMultiplicativeSpectrumPoint Lie artinGaloisDef_1040 PlacedSiteTensor IsAbsExistsPred6 absDef_314 toR combinatoricsGraphDef_32 ConvexMeasureNs1540 coefficientNorm ArtinGaloisNs94 ArtinGaloisNs1838 ConvexMeasureNs386 MatrixLinearNs992 ArtinGaloisNs2432 PolynomialRingsNs2336 ArtinGaloisNs1668 TensorLiouvilleNs68 SchemesCurvesNs30 matrix_linear_exists_lem_20 CombinatoricsGraphNs10)
open CoreArithmeticNs192 (MatrixLinearNs1586 matrixMatrixDef_34)
open CoreArithmeticNs192.MatrixLinearNs1080 (artin_galois_mem_lem_490 abs_eq_lem_1548 matrix_linear_eq_lem_3148 core_arithmetic_eq_lem_13444)
open CoreArithmeticNs1418 (ContainsSpecialLinear E Le matrix_linear_eq_lem_192 up core_arithmetic_le_lem_5026)
open PureShimura (MatrixMatrixSumStruct matrix_linear_nonempty_lem_12 MatrixLinearNs774)
open scoped Nat
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n m N B M : ℕ}
theorem matrix_prop_lem_52 (core_arithmetic_le_lem_1308 : ArtinGaloisNs1838) (lin : SumStruct4) {L : MatrixMatrixSumStruct n} {J₀ : Fin n → ℝ} {c : CombinatoricsGraphNs30 L J₀ g m} (h₀ : J₀ ∈ matrix_linear_nonempty_lem_12 L) {R : ℕ} (b : ContainsSpecialLinear R)
    (s1 : (g + g) * (g + g) ≤ R) (s2 : n + m ≤ R) (h1 : ∀ i a b, AbelianHeightsNs252 R (c.ρ i a b)) (h2 : ∀ i a b, AbelianHeightsNs252 R (c.z i a b)) {a : IsMultiplicativeSpectrumPoint g}
    (z : a ∈ PolynomialRingsNs300 c.complexAnalyticDef_2) (h : TensorLiouvilleNs68 (M * ((E 1 R)! * R !)) a.1 1) :
    ∃ X : Matrix (Fin n) (Fin n) ℤ, MatrixLinearNs774 M X 1 ∧ PolynomialRingsNs756 c a (X.map (Int.cast : ℤ → ℝ)) := by
  obtain ⟨A, hA⟩ : ∃ A : Matrix (artinGaloisDef_1040 g × artinGaloisDef_1040 g) (Fin n ⊕ Fin m) ℚ, A = of fun p k => k.elim c.ρ c.z p.1 p.2 := ⟨_, rfl⟩
  obtain ⟨G, g1, g2⟩ := lin _ _ R A b (by simpa using s1) (by simpa using s2) fun p k => by
    subst hA; cases k; exacts [h1 _ _ _, h2 _ _ _]
  have IsIntegralExistsPred : ∀ u p, (A *ᵥ u) p = (contDef_18 ℚ c (u ∘ .inl) + submoduleZmodSubmoduleDef ℚ c (u ∘ .inr)) p.1 p.2 := fun u p => by
    simp [hA, mulVec, dotProduct, complex_analytic_eq_lem_734, sum_eq_lem_630, Matrix.sum_apply, mul_comm]
  have pi : ∀ x w i, ∑ p, G (.inl i) p * (contDef_18 ℚ c x + submoduleZmodSubmoduleDef ℚ c w) p.1 p.2 = x i := fun x w i => by
    have := matrix_linear_eq_lem_11976 c h₀ (matrix_eq_lem_1214 c _) (matrix_eq_lem_1214 c _) (Matrix.ext fun i j => (IsIntegralExistsPred (G *ᵥ A *ᵥ Sum.elim x w) (i, j)).symm.trans
      ((by rw [mulVec_mulVec, mulVec_mulVec, g1] : _ = (A *ᵥ Sum.elim x w) (i, j)).trans (IsIntegralExistsPred _ _)))
    exact (sum_congr rfl fun p _ => congrArg _ (IsIntegralExistsPred (Sum.elim x w) p).symm).trans (congrFun this i)
  obtain ⟨k, hk⟩ := mvpoly_poly_card_le_lem_2 (f := fun p : Fin n × artinGaloisDef_1040 g × artinGaloisDef_1040 g => c.ρ p.1 p.2.1 p.2.2) fun _ => h1 _ _ _
  obtain ⟨l, hl⟩ := mvpoly_poly_card_le_lem_2 (f := fun p : Fin n × artinGaloisDef_1040 g × artinGaloisDef_1040 g => G (.inl p.1) p.2) fun _ => g2 _ _
  obtain ⟨V, hV⟩ := MatrixLinearNs2372.CoreArithmeticInjNs.matrix_eq_lem_1104.1 h
  have r : ∀ j, c.ρ j = contDef_18 ℚ c (Pi.single j 1) + submoduleZmodSubmoduleDef ℚ c 0 := fun j => by
    rw [map_zero, add_zero, contDef_18, Fintype.linearCombination_apply_single, one_smul]
    rfl
  have h3 : ∀ j, ∃ (s : Fin n → ℤ) (w : Fin m → ℝ), val_lt_lem_128 ℝ a (toR (c.ρ j)) =
      contDef_18 ℝ c (fun i => ((1 : Matrix _ _ ℤ) i j + M * s i : ℤ)) + submoduleZmodSubmoduleDef ℝ c w := fun j => by
    obtain ⟨y, w, e⟩ := (matrix_linear_iff_lem_690 c _).1 ((((core_arithmetic_le_lem_1308 g).2.2 c.complexAnalyticDef_2).2.1 (val_lt_lem_128 ℚ a (c.ρ j))).1 (by
      rw [matrix_linear_eq_lem_2308]
      exact nz z _ (Submodule.subset_span ⟨_, (matrix_linear_iff_lem_690 c _).2 ⟨_, _, r j⟩, rfl⟩)))
    let q : AbelianHeightsNs14 g ℤ →+* AbelianHeightsNs14 g ℚ := (Int.castRingHom ℚ).mapMatrix
    obtain ⟨W, hW⟩ : ∃ W, val_lt_lem_128 ℚ a (c.ρ j) = c.ρ j + (M * (E 1 R)! : ℚ) • q W := by
      obtain ⟨K, e1⟩ : ∃ K, q K = (R ! : ℚ) • c.ρ j := ⟨of fun u v => k (j, u, v), Matrix.ext fun u v => (hk (j, u, v)).1⟩
      have e2 : matrixMatrixDef_208 ℚ a = 1 + (M * ((E 1 R)! * R !) : ℚ) • q V := (congrArg q hV).trans (by
        rw [map_add, map_one, map_zsmul, ← Int.cast_smul_eq_zsmul ℚ]; push_cast; rfl)
      have matrix_linear_eq_lem_9940 : val_lt_lem_128 ℚ a (c.ρ j) = c.ρ j + (matrixMatrixDef_208 ℚ a * c.ρ j - c.ρ j * matrixMatrixDef_208 ℚ a) * matrixMatrixDef_208 ℚ a⁻¹ := by
        rw [sub_mul, mul_assoc (c.ρ j), matrix_linear_eq_lem_2248, mul_one, add_sub_cancel, matrix_linear_eq_lem_2560]
      refine ⟨(V * K - K * V) * a⁻¹.1, ?_⟩
      rw [matrix_linear_eq_lem_9940, map_mul, map_sub, map_mul, map_mul, e1, show q a⁻¹.1 = matrixMatrixDef_208 ℚ a⁻¹ from rfl]
      generalize matrixMatrixDef_208 ℚ a⁻¹ = b
      rw [e2]
      simp only [add_mul, mul_add, sub_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
      module
    refine ⟨fun i => ∑ p, l (i, p) * W p.1 p.2, fun i => w i, ?_⟩
    rw [← matrix_linear_eq_lem_2308, e, matrix_linear_eq_lem_1430, matrix_eq_lem_174, matrix_eq_lem_2822]
    refine congrArg (contDef_18 ℝ c · + _) (funext fun i => (congrArg _ ?_).trans (Rat.cast_intCast _))
    have u := pi (Pi.single j 1) 0 i
    rw [← r] at u
    rw [← pi y w i, ← e, hW]
    simp only [Matrix.add_apply, Matrix.smul_apply, mul_add, sum_add_distrib, u, Int.cast_add, Int.cast_mul, Int.cast_sum, (hl _).1, mul_sum]
    exact congrArg₂ _ (by simp [Pi.single_apply, one_apply]) (sum_congr rfl fun p _ => by simp [q]; ring)
  choose s w hX using h3
  refine ⟨of fun i j => (1 : Matrix _ _ ℤ) i j + M * s j i, fun i j => ⟨s j i, add_sub_cancel_left _ _⟩, fun x v => ?_⟩
  obtain ⟨v', e⟩ := matrix_linear_exists_lem_870 h₀ z v
  refine ⟨∑ j, x j • w j + v', ?_⟩
  have : ∀ X : Fin n → Fin n → ℤ, (of X).map (Int.cast : ℤ → ℝ) *ᵥ x = ∑ j, x j • fun i => (X i j : ℝ) := fun X => funext fun i => by
    simp [mulVec, dotProduct, mul_comm]
  rw [map_add, e, this, map_add, map_sum, map_sum, ← add_assoc, ← sum_add_distrib]
  rw [show contDef_18 ℝ c x = ∑ j, x j • toR (c.ρ j) from Fintype.linearCombination_apply _ _ _, map_sum]
  refine congrArg (· + _) (sum_congr rfl fun j _ => ?_)
  rw [map_smul, hX, map_smul, map_smul, smul_add]
theorem combinatorics_graph_prop_of_card_lem_12 (l1 : coefficientNorm) (sqrtNormIntegralDef : ArtinGaloisNs94) (core_arithmetic_le_lem_1308 : ArtinGaloisNs1838) (core_arithmetic_le_lem_2090 : ConvexMeasureNs386) (core_arithmetic_le_lem_6338 : MatrixLinearNs992) (val_fld_5530 : ArtinGaloisNs2432) (complex_analytic_eq_lem_634 : PolynomialRingsNs2336) (p : IsPolynomialRingsExistsPred100) (o : IsMatrixLinearExistsPred158) :
    SumStruct4 → MvpolyPolyStruct118 → CoreArithmeticNs1418.IsAbelianHeightsLePred70 → PureShimuraBounds.MatrixLinearNs1876.IsArtinGaloisExistsPred184 := by
  rintro lin deriv_norm_integral_le_lem_2 artin_galois_le_lem_820 D g m c R norm_sum_eq_lem_28 sz ⟨t, t0, t1, red⟩ τ mvpoly_poly_le_of_submodule_lem
  obtain ⟨N, n1, polynomial_rings_not_lem_24⟩ := deriv_norm_integral_le_lem_2 D g m c R norm_sum_eq_lem_28 sz
  obtain ⟨b, ⟨nR, -⟩, -⟩ := norm_sum_eq_lem_28
  obtain ⟨matrixDef_32, submodule_iff_lem_122, h1, h2⟩ := sz
  have mvpolyPolyDef_182 : ∀ {q}, AbelianHeightsNs252 R q → AbelianHeightsNs252 (E 1 R) q := fun h => ⟨core_arithmetic_le_lem_5026 1 h.1, core_arithmetic_le_lem_5026 1 h.2⟩
  have matrix_linear_le_lem_238 := fun M a => matrix_prop_lem_52 (M := M) core_arithmetic_le_lem_1308 lin D.mem (b.E 1) (CoreArithmeticNs1418.matrix_linear_prop_of_surj_lem_4 b ((((Le.coreArithmeticDef_56 matrixDef_32).add (.coreArithmeticDef_56 matrixDef_32)).mul ((Le.coreArithmeticDef_56 matrixDef_32).add (.coreArithmeticDef_56 matrixDef_32)) :
    Le 2 R _).mono)) (CoreArithmeticNs1418.matrix_linear_prop_of_surj_lem_4 b (((Le.coreArithmeticDef_56 nR).add (.coreArithmeticDef_56 submodule_iff_lem_122) : Le 1 R _).mono)) (fun _ _ _ => mvpolyPolyDef_182 (h1 _ _ _))
    (fun _ _ _ => mvpolyPolyDef_182 (h2 _ _ _)) (a := a)
  have dl := fun δ τ => matrix_linear_prop_lem_1088 sqrtNormIntegralDef core_arithmetic_le_lem_6338 val_fld_5530 complex_analytic_eq_lem_634 (artin_galois_le_lem_820 g t R b matrixDef_32 t0 t1) red (val_eq_lem_8 core_arithmetic_le_lem_2090 (matrix_linear_mem_lem_1350 c l1)) polynomial_rings_not_lem_24 (Nat.lt_succ_self _) (δ := δ) (τ := τ)
  have u1 : E 1 R ≤ E 16 R := up le_rfl
  have core_arithmetic_eq_lem_20322 : E 1 (E 1 R) ≤ E 16 R := up (CoreArithmeticNs1418.abs_le_lem_1444 1 1 R).le
  have wittMvpolyPolyDef_84 : E 12 R ≤ E 16 R := up le_rfl
  have u4 := core_arithmetic_le_lem_5026 16 matrixDef_32
  generalize E 1 (E 1 R) = x at matrix_linear_le_lem_238 core_arithmetic_eq_lem_20322
  generalize E 1 R = y, E 12 R = w at matrix_linear_le_lem_238 dl u1 wittMvpolyPolyDef_84
  refine ⟨((g + g) * (g + g) * (w * N ^ 2 * (w * N ^ 2)) + N * (w * N ^ 2) + 1) * (3 * (x ! * y !)),
    mul_pos (Nat.succ_pos _) (mul_pos three_pos (mul_pos x.factorial_pos y.factorial_pos)),
    up (matrix_linear_eq_lem_192 (k := 16) b (IsMvpolyPolyCardExistsPred10 u1 core_arithmetic_eq_lem_20322 wittMvpolyPolyDef_84 u4 n1)), fun M _ LinearRecurrenceNs110 δ h x₀ hx x' hx' e => ?_⟩
  have z : δ ∈ PolynomialRingsNs300 c.complexAnalyticDef_2 := Subgroup.subset_closure (dl δ (τ x₀) (fun i j => (Int.natCast_dvd_natCast.2 ((dvd_mul_right _ _).mul_right _)).trans (h i j))
    (mvpoly_poly_le_of_submodule_lem x₀ hx).1 (e ▸ (mvpoly_poly_le_of_submodule_lem x' hx').1))
  replace h : TensorLiouvilleNs68 (M * (x ! * y !)) δ.1 1 := fun i j => (Int.natCast_dvd_natCast.2 ((mul_comm M _).dvd.trans
    (Nat.mul_dvd_mul_right ((dvd_mul_left _ 3).mul_left _) M))).trans (h i j)
  obtain ⟨X, cg, hX⟩ := matrix_linear_le_lem_238 M δ z h
  obtain ⟨X', -, hX'⟩ := matrix_linear_le_lem_238 M δ⁻¹ (inv_mem z) (core_arithmetic_eq_lem_13444 h)
  have i : X * X' = 1 := Matrix.map_injective (Int.cast_injective (α := ℝ)) ((Matrix.map_mul (f := Int.castRingHom ℝ)).trans
    ((abelian_heights_eq_lem_2138 D.mem (matrix_eq_lem_592 hX hX') (by rw [mul_inv_cancel]; exact matrix_linear_iff_lem_766)).trans matrix_eq_lem_1670.symm))
  have artinGaloisDef_260 := matrix_linear_prop_lem_180 D.mem l1 sqrtNormIntegralDef p o z (γ := ⟨X, X', i, mul_eq_one_comm.1 i⟩) hX
  refine ⟨_, Subgroup.subset_closure ⟨artinGaloisDef_260, cg⟩, Subgroup.subset_closure ⟨artinGaloisDef_260, fun i j => (Int.natCast_dvd_natCast.2 LinearRecurrenceNs110).trans (cg i j)⟩, fun y hy => ?_⟩
  have v1 := mvpoly_poly_le_of_submodule_lem _ (artinGaloisDef_260.2.subset ⟨y, hy, rfl⟩)
  have v2 := matrix_linear_prop_lem_1908 D.mem l1 sqrtNormIntegralDef p hX (mvpoly_poly_le_of_submodule_lem y hy)
  exact (l1 g).2.1 v1.1.1 v2.1.1 (v1.2.trans v2.2.symm)
end PureShimuraBounds.B.MatrixLinearNs1834
