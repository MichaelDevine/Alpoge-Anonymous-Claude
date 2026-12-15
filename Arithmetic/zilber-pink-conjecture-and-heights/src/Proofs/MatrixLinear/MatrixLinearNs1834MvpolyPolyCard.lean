import Proofs.MatrixLinear.BMatrixLinearExpansion
import Proofs.MatrixLinear.MatrixLinearNs1080ProdExists4
import Proofs.MatrixLinear.MatrixLinearNs190MatrixLinearNe

set_option autoImplicit false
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

theorem mvpoly_poly_card_le_lem_2 {ι : Type} {f : ι → ℚ} (h : ∀ i, AbelianHeightsNs252 B (f i)) : ∃ k : ι → ℤ, ∀ i, (k i : ℚ) = B ! * f i ∧ |k i| ≤ (B ! * B : ℕ) := by
  choose s hs using fun i => Nat.dvd_factorial (f i).den_pos (h i).2
  refine ⟨fun i => s i * (f i).num, fun i => ⟨?_, ?_⟩⟩
  · rw [hs i, Int.cast_mul, ← Rat.mul_den_eq_num]
    push_cast
    ring
  rw [Int.abs_eq_natAbs, Int.natAbs_mul, Int.natAbs_natCast]
  exact Nat.cast_le.2 (Nat.mul_le_mul (Nat.le_of_dvd B.factorial_pos ⟨_, (hs i).trans (mul_comm _ _)⟩) (h i).1)

theorem den (l1 : coefficientNorm) (core_arithmetic_le_lem_2090 : ConvexMeasureNs386) (val_fld_5530 : ArtinGaloisNs2432) (artin_galois_eq_lem_4184 : MatrixLinearNs2372.MatrixLinearNs1854.IsCoreArithmeticExistsPred248) : MvpolyPolyStruct118 := fun D g m c R ⟨b, _⟩ ⟨matrixDef_32, _, h1, h2⟩ => by
  obtain ⟨κ, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := artin_galois_eq_lem_4184 g 1 one_pos R b matrixDef_32 (by rw [inv_one]; exact Nat.one_le_cast.2 (le_trans (by norm_num) b))
  obtain ⟨N, n1, polynomial_rings_not_lem_24⟩ := (linear_recurrence_eq_lem_500 c.complexAnalyticDef_2 c.τ₀ ((val_fld_5530 g _).2.1 _ (val_eq_lem_8 core_arithmetic_le_lem_2090 (matrix_linear_mem_lem_1350 c l1))).1).2 (R ! * R : ℕ) (Nat.cast_nonneg _) fun A a => by
    have s : ∀ Y ∈ c.complexAnalyticDef_2, (∀ i j, AbelianHeightsNs252 R (Y i j)) → Y ∈ Submodule.span ℚ {x | x ∈ (c.complexAnalyticDef_2 : Set (AbelianHeightsNs14 g ℚ)) ∧ ∃ z : AbelianHeightsNs14 g ℤ, x = MatrixLinearNs790.matrixMatrixDef_106 z ∧
        ∀ i j, (|z i j| : ℝ) ≤ (R ! * R : ℕ)} := fun Y y h => by
      obtain ⟨k, e⟩ := mvpoly_poly_card_le_lem_2 (f := fun p : artinGaloisDef_1040 g × artinGaloisDef_1040 g => Y p.1 p.2) fun p => h _ _
      exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 R.factorial_ne_zero : (R ! : ℚ) ≠ 0)).1 (Submodule.subset_span
        ⟨c.complexAnalyticDef_2.smul_mem _ y, of fun i j => k (i, j), Matrix.ext fun i j => (e (i, j)).1.symm, fun i j => by exact_mod_cast (e (i, j)).2⟩)
    obtain ⟨x, w, rfl⟩ := (matrix_linear_iff_lem_690 c A).1 a
    rw [SetLike.mem_coe, complex_analytic_eq_lem_734, sum_eq_lem_630]
    exact add_mem (sum_mem fun i _ => Submodule.smul_mem _ _ (s (c.ρ i) (LieSubalgebra.subset_lieSpan (.inl ⟨i, rfl⟩)) (h1 i)))
      (sum_mem fun i _ => Submodule.smul_mem _ _ (s (c.z i) (LieSubalgebra.subset_lieSpan (.inr ⟨i, rfl⟩)) (h2 i)))
  have r := CoreArithmeticNs1418.core_arithmetic_le_lem_4468 13 R
  refine ⟨N, (show N ≤ (R ! * R + 2) ^ κ by exact_mod_cast polynomial_rings_not_lem_24).trans (up (matrix_linear_eq_lem_192 (k := 13) b ?_)), n1⟩
  repeat' first | exact Le.coreArithmeticDef_56 r | exact Le.coreArithmeticDef_56 linear_recurrence_eq_lem_486 | (apply Le.core_arithmetic_eq_lem_126; decide) | apply Le.add | apply Le.mul | apply Le.pow | apply Le.core_arithmetic_eq_lem_178

def MatrixLinearNs342 (𝔨 : Lie g) (N B : ℕ) : Prop := ∃ v : PlacedSiteTensor g ℤ, (∀ a b, |v a b| ≤ B) ∧ ∀ A, combinatoricsGraphDef_32 (matrix_linear_exists_lem_20 v A) ∈ 𝔨 ∧ (combinatoricsGraphDef_32 A ∈ 𝔨 → matrix_linear_exists_lem_20 v A = (N : ℤ) • A)
theorem artin_galois_eq_lem_1714 (s : ℤ) (A : AbelianHeightsNs14 g ℤ) : combinatoricsGraphDef_32 (s • A) = (s : ℚ) • combinatoricsGraphDef_32 A := Matrix.ext fun _ _ => Int.cast_mul _ _
theorem matrix_linear_eq_of_prime_norm_lem {𝔨 h_step_hyp_25170 : Lie g} (MatrixLinearNs996 : 0 < N) (p : MatrixLinearNs342 𝔨 N B) (p' : MatrixLinearNs342 h_step_hyp_25170 N B) (l : (g + g) * (g + g) * (B * B) + N * B < M) {ε ε' : AbelianHeightsNs14 g ℤ}
    (h1 : TensorLiouvilleNs68 M ε 1) (h2 : TensorLiouvilleNs68 M ε' 1) (h : ∀ A ∈ h_step_hyp_25170, combinatoricsGraphDef_32 ε * A * combinatoricsGraphDef_32 ε' ∈ 𝔨) : h_step_hyp_25170 ≤ 𝔨 := fun X hX => by
  obtain ⟨v, b, p⟩ := p
  obtain ⟨v', b', p'⟩ := p'
  obtain ⟨C, rfl⟩ := MatrixLinearNs2372.CoreArithmeticInjNs.matrix_eq_lem_1104.1 h1
  obtain ⟨C', rfl⟩ := MatrixLinearNs2372.CoreArithmeticInjNs.matrix_eq_lem_1104.1 h2
  have n0 : ((N : ℤ) : ℚ) ≠ 0 := by exact_mod_cast MatrixLinearNs996.ne'
  have k : ∀ A : AbelianHeightsNs14 g ℤ, combinatoricsGraphDef_32 A ∈ h_step_hyp_25170 → (∀ i j, |A i j| ≤ B) → combinatoricsGraphDef_32 A ∈ 𝔨 := fun A a s => by
    obtain ⟨W, e⟩ : ∃ W, (1 + (M : ℤ) • C) * A * (1 + (M : ℤ) • C') = A + (M : ℤ) • W := ⟨C * A * (1 + (M : ℤ) • C') + A * C', by
      simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]; module⟩
    have u := (p ((1 + (M : ℤ) • C) * A * (1 + (M : ℤ) • C'))).2 (by rw [artin_galois_mem_lem_490, artin_galois_mem_lem_490]; exact h _ a)
    rw [e] at u
    refine (𝔨.toSubmodule.smul_mem_iff n0).1 (artin_galois_eq_lem_1714 N A ▸ (?_ : matrix_linear_exists_lem_20 v A = (N : ℤ) • A) ▸ (p A).1)
    ext i j
    refine sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd (m := M) ⟨N * W i j - matrix_linear_exists_lem_20 v W i j, ?_⟩ ((abs_sub _ _).trans_lt ((add_le_add
      ((abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul _ _ (B * B : ℤ) fun q _ => (abs_mul _ _).trans_le
        (mul_le_mul (b _ _) (s _ _) (abs_nonneg _) (Nat.cast_nonneg _)))) ((abs_mul _ _).trans_le
        (mul_le_mul_of_nonneg_left (s i j) (abs_nonneg _)))).trans_lt ?_)))
    · have := congrFun₂ u i j
      simp only [matrix_linear_exists_lem_20, of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, mul_add, sum_add_distrib, mul_left_comm (v _ _),
        ← mul_sum] at this ⊢
      linear_combination this
    simp only [card_univ, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul, Nat.abs_cast]
    exact_mod_cast l
  obtain ⟨d, d0, A, e⟩ := CoreArithmeticNs192.MatrixLinearNs1080.prod_exists_lem_4 X
  refine (𝔨.toSubmodule.smul_mem_iff d0).1 (e ▸ (𝔨.toSubmodule.smul_mem_iff n0).1 ?_)
  rw [← artin_galois_eq_lem_1714, ← (p' A).2 (e ▸ h_step_hyp_25170.smul_mem d hX), show combinatoricsGraphDef_32 (matrix_linear_exists_lem_20 v' A) = ∑ q : artinGaloisDef_1040 g × artinGaloisDef_1040 g, (A q.1 q.2 : ℚ) • combinatoricsGraphDef_32 (of fun i j => v' (i, j) q) from
    Matrix.ext fun i j => by simp [combinatoricsGraphDef_32, matrix_linear_exists_lem_20, Matrix.sum_apply, mul_comm]]
  refine sum_mem fun q _ => Submodule.smul_mem _ _ (k _ ?_ fun _ _ => b' _ _)
  rw [show (of fun i j => v' (i, j) q) = matrix_linear_exists_lem_20 v' (of fun i j => if (i, j) = q then 1 else 0) from Matrix.ext fun i j => by simp [matrix_linear_exists_lem_20]]
  exact (p' _).1
theorem matrix_linear_prop_lem_1088 (sqrtNormIntegralDef : ArtinGaloisNs94) (core_arithmetic_le_lem_6338 : MatrixLinearNs992) (val_fld_5530 : ArtinGaloisNs2432) (complex_analytic_eq_lem_634 : PolynomialRingsNs2336) {c : ℝ} {C : ℕ} (artin_galois_le_lem_820 : CoreArithmeticNs1418.MatrixLinearNs1524 g c C)
    (red : ∀ σ ∈ absDef_314 g, ∃ γ : IsMultiplicativeSpectrumPoint g, CombinatoricsGraphNs10 c (MatrixLinearNs2372.arithmeticAction γ.1 σ)) {𝔥 : Lie g} {τ₀ : ArtinGaloisNs1088 g} (a₀ : ConvexMeasureNs1540 𝔥 τ₀) (hN : SchemesCurvesNs30 (𝔥 : Set (AbelianHeightsNs14 g ℚ)) N)
    (l : (g + g) * (g + g) * (C * N ^ 2 * (C * N ^ 2)) + N * (C * N ^ 2) < M) {δ : IsMultiplicativeSpectrumPoint g} (h_le_hyp_6906 : TensorLiouvilleNs68 M δ.1 1) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ IsAbsExistsPred6 𝔥)
    (hτ' : MatrixLinearNs2372.arithmeticAction δ.1 τ ∈ IsAbsExistsPred6 𝔥) : MatrixLinearNs1586 𝔥 (matrixMatrixDef_34 δ) := fun A hA => by
  obtain ⟨-, -, matrix_linear_prop_lem_2132, -⟩ := (val_fld_5530 g τ₀).2.1 𝔥 a₀
  obtain ⟨a1, a2, -, polynomial_rings_le_lem_1128⟩ := sqrtNormIntegralDef g
  obtain ⟨γ, hγ⟩ := red _ hτ'.1
  have k : ∀ (α : IsMultiplicativeSpectrumPoint g), ∀ σ ∈ IsAbsExistsPred6 𝔥, CombinatoricsGraphNs10 c (MatrixLinearNs2372.arithmeticAction α.1 σ) → ∃ 𝔨, MatrixLinearNs342 𝔨 N (C * N ^ 2) ∧ ∀ X,
      X ∈ 𝔥 ↔ combinatoricsGraphDef_32 α.1 * X * combinatoricsGraphDef_32 α⁻¹.1 ∈ 𝔨 := fun α σ hσ r => by
    obtain ⟨e, -, f⟩ := complex_analytic_eq_lem_634 g _ (a2 α).1
    obtain ⟨𝔨, val_lt_lem_128⟩ := e 𝔥
    obtain ⟨-, f1, f2⟩ := f _ _ val_lt_lem_128
    have o := (f2 σ hσ.1).1 ((matrix_linear_prop_lem_2132 σ).1 hσ)
    obtain ⟨v, b, p⟩ := artin_galois_le_lem_820 𝔨 _ N r (a1 _ _ ▸ o) (f1 α rfl N hN)
    refine ⟨𝔨, ⟨v, fun i j => by exact_mod_cast b i j, fun Y => ⟨(p Y).1, fun y => Matrix.ext fun i j => Int.cast_injective (α := ℝ) ?_⟩⟩,
      by rw [← Matrix.inv_eq_left_inv (abs_eq_lem_1548 α)]; exact val_lt_lem_128⟩
    simpa [matrix_linear_exists_lem_20, combinatoricsGraphDef_32, -zsmul_eq_mul] using congrFun₂ (((core_arithmetic_le_lem_6338 g 𝔨 _ o).2.2.2.2.2 N v ⟨hN.1, p⟩).2.1 _ (Submodule.subset_span ⟨_, y, rfl⟩)) i j
  obtain ⟨𝔨, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := k γ _ hτ' hγ
  obtain ⟨h_step_hyp_25170, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844⟩ := k (γ * δ) τ hτ (by
    rwa [a1, Submonoid.coe_mul, artin_galois_mem_lem_490, ((polynomial_rings_le_lem_1128 _ (a2 δ).1).2 τ hτ.1).2.2 _ (a2 γ).1, ← a1, ← a1])
  have injDef_100 : ∀ α β : IsMultiplicativeSpectrumPoint g, combinatoricsGraphDef_32 (α * β).1 = combinatoricsGraphDef_32 α.1 * combinatoricsGraphDef_32 β.1 := fun α β => artin_galois_mem_lem_490 _ _
  have le := matrix_linear_eq_of_prime_norm_lem hN.1 linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_320 l (matrix_linear_eq_lem_3148 γ (core_arithmetic_eq_lem_13444 h_le_hyp_6906)) (matrix_linear_eq_lem_3148 γ h_le_hyp_6906) fun X hX => by
    have i := abs_eq_lem_1548 (γ * δ)⁻¹
    rw [inv_inv] at i
    have := (linear_recurrence_eq_lem_500 _).1 ((linear_recurrence_eq_lem_844 (combinatoricsGraphDef_32 (γ * δ)⁻¹.1 * X * combinatoricsGraphDef_32 (γ * δ).1)).2 (by
      rwa [← mul_assoc, ← mul_assoc, i, one_mul, mul_assoc, i, mul_one]))
    simpa only [_root_.mul_inv_rev, injDef_100, mul_assoc] using this
  refine ⟨combinatoricsGraphDef_32 δ.1 * A * combinatoricsGraphDef_32 δ⁻¹.1, (linear_recurrence_eq_lem_500 _).2 (by
    simpa only [_root_.mul_inv_rev, injDef_100, mul_assoc] using le ((linear_recurrence_eq_lem_844 A).1 hA)), ?_⟩
  have : matrixMatrixDef_34 δ = (combinatoricsGraphDef_32 δ.1).map (Rat.castHom ℝ) := by ext i j; simp [matrixMatrixDef_34, combinatoricsGraphDef_32]
  rw [this]
  refine (Matrix.map_mul (f := Rat.castHom ℝ)).symm.trans (Eq.trans ?_ (Matrix.map_mul (f := Rat.castHom ℝ)))
  rw [mul_assoc, abs_eq_lem_1548, mul_one]

theorem matrix_prop_lem_68 (core_arithmetic_le_lem_1308 : ArtinGaloisNs1838) (lin : SumStruct4) {L : MatrixMatrixSumStruct n} {J₀ : Fin n → ℝ} {c : CombinatoricsGraphNs30 L J₀ g m} (h₀ : J₀ ∈ matrix_linear_nonempty_lem_12 L) {R : ℕ} (b : ContainsSpecialLinear R)
    (s1 : (g + g) * (g + g) ≤ R) (s2 : n + m ≤ R) (h1 : ∀ i a b, AbelianHeightsNs252 R (c.ρ i a b)) (h2 : ∀ i a b, AbelianHeightsNs252 R (c.z i a b)) {a : IsMultiplicativeSpectrumPoint g}
    (z : a ∈ PolynomialRingsNs300 c.complexAnalyticDef_2) (h : TensorLiouvilleNs68 (3 * ((E 1 R)! * R !)) a.1 1) :
    ∃ X : Matrix (Fin n) (Fin n) ℤ, MatrixLinearNs774 3 X 1 ∧ PolynomialRingsNs756 c a (X.map (Int.cast : ℤ → ℝ)) := by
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
      contDef_18 ℝ c (fun i => ((1 : Matrix _ _ ℤ) i j + 3 * s i : ℤ)) + submoduleZmodSubmoduleDef ℝ c w := fun j => by
    obtain ⟨y, w, e⟩ := (matrix_linear_iff_lem_690 c _).1 ((((core_arithmetic_le_lem_1308 g).2.2 c.complexAnalyticDef_2).2.1 (val_lt_lem_128 ℚ a (c.ρ j))).1 (by
      rw [matrix_linear_eq_lem_2308]
      exact nz z _ (Submodule.subset_span ⟨_, (matrix_linear_iff_lem_690 c _).2 ⟨_, _, r j⟩, rfl⟩)))
    let q : AbelianHeightsNs14 g ℤ →+* AbelianHeightsNs14 g ℚ := (Int.castRingHom ℚ).mapMatrix
    obtain ⟨W, hW⟩ : ∃ W, val_lt_lem_128 ℚ a (c.ρ j) = c.ρ j + (3 * (E 1 R)! : ℚ) • q W := by
      obtain ⟨K, e1⟩ : ∃ K, q K = (R ! : ℚ) • c.ρ j := ⟨of fun u v => k (j, u, v), Matrix.ext fun u v => (hk (j, u, v)).1⟩
      have e2 : matrixMatrixDef_208 ℚ a = 1 + (3 * ((E 1 R)! * R !) : ℚ) • q V := (congrArg q hV).trans (by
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
  refine ⟨of fun i j => (1 : Matrix _ _ ℤ) i j + 3 * s j i, fun i j => ⟨s j i, add_sub_cancel_left _ _⟩, fun x v => ?_⟩
  obtain ⟨v', e⟩ := matrix_linear_exists_lem_870 h₀ z v
  refine ⟨∑ j, x j • w j + v', ?_⟩
  have : ∀ X : Fin n → Fin n → ℤ, (of X).map (Int.cast : ℤ → ℝ) *ᵥ x = ∑ j, x j • fun i => (X i j : ℝ) := fun X => funext fun i => by
    simp [mulVec, dotProduct, mul_comm]
  rw [map_add, e, this, map_add, map_sum, map_sum, ← add_assoc, ← sum_add_distrib]
  rw [show contDef_18 ℝ c x = ∑ j, x j • toR (c.ρ j) from Fintype.linearCombination_apply _ _ _, map_sum]
  refine congrArg (· + _) (sum_congr rfl fun j _ => ?_)
  rw [map_smul, hX, map_smul, map_smul, smul_add]

theorem IsMvpolyPolyCardExistsPred10 {T w x y : ℕ} (u1 : y ≤ T) (core_arithmetic_eq_lem_20322 : x ≤ T) (wittMvpolyPolyDef_84 : w ≤ T) (u4 : g ≤ T) (h_lt_hyp_1872 : N ≤ T) :
    Le 99 T (((g + g) * (g + g) * (w * N ^ 2 * (w * N ^ 2)) + N * (w * N ^ 2) + 1) * (3 * (x ! * y !))) :=
  have a : Le 3 T (g + g) := (Le.coreArithmeticDef_56 u4).add (.coreArithmeticDef_56 u4)
  have b : Le 3 T (w * N ^ 2) := (Le.coreArithmeticDef_56 wittMvpolyPolyDef_84).mul (Le.pow (j := 0) (.coreArithmeticDef_56 h_lt_hyp_1872) .abelian_heights_le_lem_14)
  have c : Le 5 T (N * (w * N ^ 2)) := (Le.coreArithmeticDef_56 h_lt_hyp_1872).mul b.mono
  have d : Le 7 T (3 * (x ! * y !)) := Le.mul .abelian_heights_le_lem_14 ((Le.core_arithmetic_eq_lem_178 (j := 3) (.coreArithmeticDef_56 core_arithmetic_eq_lem_20322)).mul (Le.core_arithmetic_eq_lem_178 (j := 3) (.coreArithmeticDef_56 u1)))
  (((((a.mul a).mul (b.mul b)).add c).add .abelian_heights_le_lem_14).mul d).mono
theorem sum_exists_lem_6 (l1 : coefficientNorm) (sqrtNormIntegralDef : ArtinGaloisNs94) (core_arithmetic_le_lem_1308 : ArtinGaloisNs1838) (core_arithmetic_le_lem_2090 : ConvexMeasureNs386) (core_arithmetic_le_lem_6338 : MatrixLinearNs992) (val_fld_5530 : ArtinGaloisNs2432) (complex_analytic_eq_lem_634 : PolynomialRingsNs2336) (p : IsPolynomialRingsExistsPred100) (o : IsMatrixLinearExistsPred158) : IsMatrixLinearEqPred512 := by
  rintro lin deriv_norm_integral_le_lem_2 artin_galois_le_lem_820 D g m c R norm_sum_eq_lem_28 sz ⟨t, t0, t1, red⟩ τ mvpoly_poly_le_of_submodule_lem
  obtain ⟨N, n1, polynomial_rings_not_lem_24⟩ := deriv_norm_integral_le_lem_2 D g m c R norm_sum_eq_lem_28 sz
  obtain ⟨b, ⟨nR, -⟩, -⟩ := norm_sum_eq_lem_28
  obtain ⟨matrixDef_32, submodule_iff_lem_122, h1, h2⟩ := sz
  have mvpolyPolyDef_182 : ∀ {q}, AbelianHeightsNs252 R q → AbelianHeightsNs252 (E 1 R) q := fun h => ⟨core_arithmetic_le_lem_5026 1 h.1, core_arithmetic_le_lem_5026 1 h.2⟩
  have matrix_linear_le_lem_238 := fun a => matrix_prop_lem_68 core_arithmetic_le_lem_1308 lin D.mem (b.E 1) (CoreArithmeticNs1418.matrix_linear_prop_of_surj_lem_4 b ((((Le.coreArithmeticDef_56 matrixDef_32).add (.coreArithmeticDef_56 matrixDef_32)).mul ((Le.coreArithmeticDef_56 matrixDef_32).add (.coreArithmeticDef_56 matrixDef_32)) :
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
    up (matrix_linear_eq_lem_192 (k := 16) b (IsMvpolyPolyCardExistsPred10 u1 core_arithmetic_eq_lem_20322 wittMvpolyPolyDef_84 u4 n1)), fun δ h x hx x' hx' e => ?_⟩
  have z : δ ∈ PolynomialRingsNs300 c.complexAnalyticDef_2 := Subgroup.subset_closure (dl δ (τ x) (fun i j => (Int.natCast_dvd_natCast.2 (dvd_mul_right _ _)).trans (h i j))
    (mvpoly_poly_le_of_submodule_lem x hx).1 (e ▸ (mvpoly_poly_le_of_submodule_lem x' hx').1))
  replace h : TensorLiouvilleNs68 _ δ.1 1 := fun i j => (Int.natCast_dvd_natCast.2 (dvd_mul_left _ _)).trans (h i j)
  obtain ⟨X, cg, hX⟩ := matrix_linear_le_lem_238 δ z h
  obtain ⟨X', -, hX'⟩ := matrix_linear_le_lem_238 δ⁻¹ (inv_mem z) (core_arithmetic_eq_lem_13444 h)
  have i : X * X' = 1 := Matrix.map_injective (Int.cast_injective (α := ℝ)) ((Matrix.map_mul (f := Int.castRingHom ℝ)).trans
    ((abelian_heights_eq_lem_2138 D.mem (matrix_eq_lem_592 hX hX') (by rw [mul_inv_cancel]; exact matrix_linear_iff_lem_766)).trans matrix_eq_lem_1670.symm))
  have artinGaloisDef_260 := matrix_linear_prop_lem_180 D.mem l1 sqrtNormIntegralDef p o z (γ := ⟨X, X', i, mul_eq_one_comm.1 i⟩) hX
  refine ⟨_, Subgroup.subset_closure ⟨artinGaloisDef_260, cg⟩, fun y hy => ?_⟩
  have v1 := mvpoly_poly_le_of_submodule_lem _ (artinGaloisDef_260.2.subset ⟨y, hy, rfl⟩)
  have v2 := matrix_linear_prop_lem_1908 D.mem l1 sqrtNormIntegralDef p hX (mvpoly_poly_le_of_submodule_lem y hy)
  exact (l1 g).2.1 v1.1.1 v2.1.1 (v1.2.trans v2.2.symm)

end PureShimuraBounds.B.MatrixLinearNs1834
