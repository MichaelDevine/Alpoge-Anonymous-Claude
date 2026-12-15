import Proofs.ArtinGalois.MatrixLinearNs1876CoeffDegSum
import Proofs.MatrixLinear.MatrixLinearNs2118CoreArithmeticIff
import Proofs.MatrixLinear.LMatrixLinearMemPart3

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.MatrixLinearNs1876
open PureShimura PureShimura.PolynomialRingsNs280 Matrix PureShimura.L PureShimura.CoreArithmeticNs3740 PureShimura.MatrixLinearNs1676.MatrixLinearNs2118 ArtinGaloisNs2270
open W (IsMultiplicativeSpectrumPoint IsPolynomialRingsNeZeroPred deriv_eq_zero_lem coreArithmeticDef_224)

variable {D : PolynomialRingsNs280}

theorem matrix_eq_lem_2316 (y : IsPolynomialRingsEqPred490 D.n ℝ) : arithmeticAction (1 : matrixLinearDef_768 D.n) y = y := by
  simp [arithmeticAction, Matrix.map_one]
theorem matrix_linear_mem_lem_1284 (a b : matrixLinearDef_768 D.n) (y : IsPolynomialRingsEqPred490 D.n ℝ) : arithmeticAction (a * b) y = arithmeticAction a (arithmeticAction b y) := by
  rw [← matrix_eq_lem_1854, matrix_eq_lem_1324, matrix_linear_eq_of_matrix_lem_776, matrix_eq_lem_1854, matrix_eq_lem_1854]
theorem matrix_linear_mem_lem_1830 {γ : matrixLinearDef_768 D.n} (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) {y : IsPolynomialRingsEqPred490 D.n ℝ} (m : y ∈ D.X) : arithmeticAction γ y ∈ D.X :=
  matrix_eq_lem_1854 γ y ▸ (core_arithmetic_eq_of_matrix_lem_184 h).2.2.2 y m
theorem matrix_linear_eq_lem_3044 {α : CoreArithmeticNs1920 D.n ℚ} (a : D.MatrixLinearNs62 D α) {U : MatrixLinearNs1520 D.n} (h : D.deriv_sum_eq_of_coeff_lem U = ⊥) :
    D.deriv_sum_eq_of_coeff_lem (U.map α.mulVecLin) = ⊥ := by
  refine eq_bot_iff.2 (Submodule.span_le.2 ?_)
  rintro _ ⟨_, ⟨x, m, rfl⟩, _, ⟨x', m', rfl⟩, rfl⟩
  have e : ad D.L ℚ x *ᵥ x' = 0 := (Submodule.mem_bot ℚ).1 (h ▸ Submodule.subset_span ⟨x, m, x', m', rfl⟩)
  change ad D.L ℚ (α *ᵥ x) *ᵥ (α *ᵥ x') ∈ (⊥ : MatrixLinearNs1520 D.n)
  rw [mulVec_mulVec, ← a.2.2.1 x, ← mulVec_mulVec, e, mulVec_zero]
  exact Submodule.zero_mem _
theorem matrix_linear_eq_lem_5554 {γ : matrixLinearDef_768 D.n} (h : γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3) {x : IsPolynomialRingsEqPred490 D.n ℝ} (c : D.CombinatoricsGraphNs366 x) : D.CombinatoricsGraphNs366 (arithmeticAction γ x) := by
  have a := core_arithmetic_eq_of_matrix_lem_184 h
  obtain ⟨-, -, -, m, -⟩ := matrix_linear_eq_lem_10740 D D (matrixMatrixDef_106 γ) _ x a (abelian_heights_eq_lem_404 (matrix_linear_eq_lem_13516 c.1))
  refine ⟨matrix_linear_mem_lem_1830 h c.1, ?_⟩
  rw [← matrix_eq_lem_1854]
  change D.deriv_sum_eq_of_coeff_lem (D.submoduleDef_14 (submoduleMatrixMatrixDef_2 (matrixMatrixDef_106 γ) *ᵥ x)) = ⊥
  rw [m]
  exact matrix_linear_eq_lem_3044 a c.2
theorem det_le_lem_30 {B : ℕ} (abs_lt_lem_418 : ContainsSpecialLinear B) (z : ArtinGaloisNs2270.MatrixLinearNs466 D B) : (matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs + 1 ≤ A 6 B := by
  have h := Matrix.det_le (abv := AbsoluteValue.abs) (fun i j => (abs_le_lem_158 z i j))
  simp only [AbsoluteValue.abs_apply, Fintype.card_fin, nsmul_eq_mul] at h
  have h' : (matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs ≤ D.n.factorial * (D.n * (D.n * (B * B))) ^ D.n := by
    have : ((matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs : ℤ) ≤ ((D.n.factorial * (D.n * (D.n * (B * B))) ^ D.n : ℕ) : ℤ) := by
      rw [Int.natCast_natAbs]; push_cast at h ⊢; exact h
    exact_mod_cast this
  have n1 : D.n ≤ A 0 B := z.1
  have matrix_linear_eq_lem_4104 : B ≤ A 0 B := le_rfl
  have m1 : B * B ≤ A 1 B := core_arithmetic_le_lem_90 abs_lt_lem_418 matrix_linear_eq_lem_4104 matrix_linear_eq_lem_4104
  have log_sum_prod_exists_lem : D.n * (B * B) ≤ A 2 B := core_arithmetic_le_lem_90 abs_lt_lem_418 (up n1) m1
  have abelian_heights_eq_lem_2914 : D.n * (D.n * (B * B)) ≤ A 3 B := core_arithmetic_le_lem_90 abs_lt_lem_418 (up n1) log_sum_prod_exists_lem
  have matrix_linear_le_lem_512 : (D.n * (D.n * (B * B))) ^ D.n ≤ A 4 B := tensorPower abs_lt_lem_418 abelian_heights_eq_lem_2914 (up n1)
  have linear_recurrence_eq_lem_836 : D.n.factorial ≤ A 4 B := up (linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418 n1)
  have polynomial_rings_eq_lem_2634 := core_arithmetic_le_lem_90 abs_lt_lem_418 linear_recurrence_eq_lem_836 matrix_linear_le_lem_512
  exact (Nat.add_le_add_right h' 1).trans (ad abs_lt_lem_418 polynomial_rings_eq_lem_2634 (IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide)))
theorem submodule_matrix_det_le_lem : W.IsMatrixPrimeNormExistsPred4 D D 1 ((matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs + 1) ((matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs + 1) := by
  refine ⟨⟨1, one_pos, by omega, fun i j => ?_⟩, by simp, fun x => by simp, fun y m => by simpa [coreArithmeticDef_224] using m, ?_,
    fun v _ => Submodule.subset_span ⟨1, v, fun z => by simp, by simp⟩⟩
  · rw [Matrix.one_apply]; split_ifs <;> simp
  · push_cast; rw [Int.abs_eq_natAbs]; omega
theorem matrix_linear_prop_of_det_lem_8 {F : ℕ → ℕ} (g : PolynomialRingsNs712 F) {B k c : ℕ} (abs_lt_lem_418 : ContainsSpecialLinear B) (hn : D.n ≤ B) (hk : k ≤ B) (hc : c ≤ F B)
    (hX : (matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs + 1 ≤ A 6 B) {t : matrixLinearDef_768 D.n} {w : IsPolynomialRingsEqPred490 D.n ℝ}
    (st : MatrixLinearNs1282 ((D.n * F B + 1) ^ B) t)
    (al : IsArtinGaloisEqPred1018 ℝ (F (((matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs + 1 + B + k + 2) ^ c + B)) w) : IsArtinGaloisEqPred1018 ℝ (IsCombinatoricsGraphLePred60 F B) (arithmeticAction t w) := by
  have polynomial_rings_eq_lem_4016 : ContainsSpecialLinear (F B) := abs_lt_lem_418.trans (abs_eq_lem_1510 g B)
  have a1 : (matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs + 1 + B ≤ A 7 B := ad abs_lt_lem_418 hX (IsIdealAbsExistsPred le_rfl)
  have a2 : (matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs + 1 + B + k ≤ A 8 B := ad abs_lt_lem_418 a1 (IsIdealAbsExistsPred hk)
  have a3 : (matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs + 1 + B + k + 2 ≤ A 0 (F B) := (up (ad abs_lt_lem_418 a2 (IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide))) (by decide : 9 ≤ 9)).trans (g.le B)
  have polynomial_rings_le_lem_1128 : ((matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs + 1 + B + k + 2) ^ c + B ≤ A 2 (F B) := ad polynomial_rings_eq_lem_4016 (tensorPower polynomial_rings_eq_lem_4016 a3 hc) (IsIdealAbsExistsPred (abs_eq_lem_1510 g B))
  have polynomial_rings_le_lem_1056 : F (((matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs + 1 + B + k + 2) ^ c + B) ≤ F (F (F B)) :=
    g.mono ((up polynomial_rings_le_lem_1128 (by decide : 2 ≤ 9)).trans (g.le _))
  have s1 : D.n * F B ≤ A 1 (F B) := core_arithmetic_le_lem_90 polynomial_rings_eq_lem_4016 (hn.trans (abs_eq_lem_1510 g B)) le_rfl
  have s2 : D.n * F B + 1 ≤ A 2 (F B) := ad polynomial_rings_eq_lem_4016 s1 (IsAbelianHeightsLePred24 polynomial_rings_eq_lem_4016 (by decide))
  have witt_subspace_eq_lem_2272 : (D.n * F B + 1) ^ B ≤ A 3 (F B) := tensorPower polynomial_rings_eq_lem_4016 s2 (IsIdealAbsExistsPred (abs_eq_lem_1510 g B))
  have witt_subspace_eq_lem_3180 : (D.n * F B + 1) ^ B ≤ F (F (F B)) := ((up witt_subspace_eq_lem_2272 (by decide : 3 ≤ 9)).trans (g.le _)).trans (abs_eq_lem_1510 g _)
  have wittSumDef_2 : ContainsSpecialLinear (F (F (F B))) := (polynomial_rings_eq_lem_4016.trans (abs_eq_lem_1510 g _)).trans (abs_eq_lem_1510 g _)
  have K2 : 2 ≤ F (F (F B)) := (show 2 ≤ 65536 by decide).trans wittSumDef_2
  have fin : A 1 (F (F (F B))) ≤ IsCombinatoricsGraphLePred60 F B := core_arithmetic_eq_zero_lem_8 g (i := 3) (j := 1) le_rfl
  intro j
  change PolynomialRingsNs410 (IsCombinatoricsGraphLePred60 F B) (∑ l, ((t.1 j.1 l : ℤ) : ℝ) * w l)
  have hm : ∀ l ∈ (Finset.univ : Finset (Fin D.n)), PolynomialRingsNs410 (PolynomialRingsNs274.tensorPower^[4] (F (F (F B)))) (((t.1 j.1 l : ℤ) : ℝ) * w l) := fun l _ =>
    PolynomialRingsNs274.card_sum_le_lem_134 (PolynomialRingsNs274.polynomial_rings_le_of_abs_lem_8 ((st j.1 l).1.trans (by exact_mod_cast witt_subspace_eq_lem_3180)) (by omega)) (PolynomialRingsNs274.polynomial_rings_le_lem_1476 (al (l, ())) polynomial_rings_le_lem_1056) K2
  have hs := PolynomialRingsNs274.card_sum_prod_le_lem_10 (s := Finset.univ) (by
    simp only [Finset.card_univ, Fintype.card_fin]
    exact (hn.trans ((abs_eq_lem_1510 g B).trans ((abs_eq_lem_1510 g _).trans (abs_eq_lem_1510 g _)))).trans (PolynomialRingsNs274.polynomial_rings_le_lem_384 4 _)) hm
  exact PolynomialRingsNs274.polynomial_rings_le_lem_1476 hs (by rw [← Function.iterate_add_apply]; exact (PolynomialRingsNs274.mvpoly_poly_le_lem_174 wittSumDef_2).trans fin)
theorem matrix_linear_le_lem_204 : IsCoreArithmeticEqPred704 := fun cos F g red core_arithmetic_prop_lem_1410 dim core_arithmetic_eq_lem_9302 D R s matrix_linear_le_lem_2338 => by
  have e0 : ∀ B, F B ≤ IsCombinatoricsGraphLePred60 F B := fun B => core_arithmetic_le_lem_4370 g (j := 0) (by decide)
  refine ⟨s, ?_, ?_, ?_⟩
  · intro B hB Γ k n f lv sec li
    have artin_galois_le_lem_508 := matrix_linear_le_lem_2262 s hB
    have abs_lt_lem_418 : ContainsSpecialLinear B := artin_galois_le_lem_508.1
    obtain ⟨c, hc, e⟩ := dim D B artin_galois_le_lem_508 matrix_linear_le_lem_2338
    have h := e D 1 _ Γ B k n (fun i y => f y i) matrix_linear_le_lem_2338 le_rfl submodule_matrix_det_le_lem lv sec li
    refine h.trans (Nat.mul_le_mul_right _ ?_)
    have polynomial_rings_eq_lem_4016 : ContainsSpecialLinear (F B) := abs_lt_lem_418.trans (abs_eq_lem_1510 g B)
    have x0 : (matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs + 1 + 2 ≤ A 0 (F B) :=
      (up (ad abs_lt_lem_418 (det_le_lem_30 abs_lt_lem_418 (artin_galois_le_lem_1416 artin_galois_le_lem_508)) (IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide))) (by decide : 7 ≤ 9)).trans (g.le B)
    have p1 : ((matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs + 1 + 2) ^ c ≤ A 1 (F B) := tensorPower polynomial_rings_eq_lem_4016 x0 hc
    exact (core_arithmetic_le_lem_90 polynomial_rings_eq_lem_4016 p1 (IsIdealAbsExistsPred (abs_eq_lem_1510 g B))).trans (core_arithmetic_le_lem_4370 g (by decide))
  · intro B hB Γ k hk f lv sec hf
    have artin_galois_le_lem_508 := matrix_linear_le_lem_2262 s hB
    have abs_lt_lem_418 : ContainsSpecialLinear B := artin_galois_le_lem_508.1
    obtain ⟨c, hc, e⟩ := core_arithmetic_eq_lem_9302 D.n B abs_lt_lem_418 artin_galois_le_lem_508.2.1.1
    refine e D _ le_rfl matrix_linear_le_lem_2338 submodule_matrix_det_le_lem.2.2.2.2.1 Γ B k f lv sec fun y sp => ?_
    have h_le_hyp_13528 : R ≤ ((matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs + 1 + B + k + 2) ^ c + B := hB.trans le_add_self
    obtain ⟨⟨γ, hγ, cm, al⟩, -⟩ := core_arithmetic_prop_lem_1410 D _ y (matrix_linear_le_lem_2262 s h_le_hyp_13528) (MatrixLinearNs1676.MatrixLinearNs2072.abelian_heights_le_lem_1046 sp le_self_add)
    have gen := (red D B artin_galois_le_lem_508).2.2 3 (by decide) ((show 3 ≤ 65536 by decide).trans abs_lt_lem_418)
    obtain ⟨t, ht, st, hδ⟩ := cos D (F B) B Γ gen lv γ⁻¹ (inv_mem hγ)
    have artinGaloisDef_632 : y ∈ D.X := sp.1.1
    have val_fld_6270 : arithmeticAction t (arithmeticAction γ y) ∈ D.X := matrix_linear_mem_lem_1830 ht (matrix_linear_mem_lem_1830 hγ artinGaloisDef_632)
    have ye : y = arithmeticAction (γ⁻¹ * t⁻¹) (arithmeticAction t (arithmeticAction γ y)) := by
      rw [← matrix_linear_mem_lem_1284, ← matrix_linear_mem_lem_1284, show γ⁻¹ * t⁻¹ * t * γ = 1 by group, matrix_eq_lem_2316]
    have core_arithmetic_exists_lem_544 := (core_arithmetic_iff_lem_556.1 sec).2 _ hδ _ val_fld_6270
    rw [ye, core_arithmetic_exists_lem_544, hf _ ⟨matrix_linear_eq_lem_5554 ht cm, matrix_linear_prop_of_det_lem_8 g abs_lt_lem_418 artin_galois_le_lem_508.2.1.1 hk hc (det_le_lem_30 abs_lt_lem_418 (artin_galois_le_lem_1416 artin_galois_le_lem_508)) st al⟩, mul_zero]
  · intro B hB M lv
    obtain ⟨h1, h2⟩ := (red D B (matrix_linear_le_lem_2262 s hB)).2.2 M lv.1 lv.2.2
    have l := e0 B
    have sg : ∀ γ : matrixLinearDef_768 D.n, MatrixLinearNs1282 (F B) γ → MatrixLinearNs1282 (IsCombinatoricsGraphLePred60 F B) γ := fun γ h i j =>
      ⟨(h i j).1.trans (by exact_mod_cast l), (h i j).2.trans (by exact_mod_cast l)⟩
    exact ⟨h1.trans (Subgroup.closure_mono fun γ h => ⟨h.1, sg γ h.2⟩), fun γ m => (h2 γ m).imp fun t h => ⟨sg t h.1, h.2⟩⟩
end PureShimuraBounds.MatrixLinearNs1876
