import Proofs.CoreArithmetic.PolynomialRingsNs78CoreArithmeticExists
import Proofs.MatrixLinear.RAbsExistsPred156
import Proofs.CoreArithmetic.CoreArithmeticNs186CoreArithmeticLe

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.MatrixLinearNs806.MatrixLinearNs160
open Matrix PureShimura.L PureShimura.PolynomialRingsNs280 PureShimura.MatrixLinearNs806.MatrixLinearNs1450
open PureShimura.WittSubspaceNs26 (matrix_linear_eq_of_matrix_lem_974 matrix_linear_mem_lem_2632)
open MatrixLinearNs2372 (matrixMatrixDef_80)
open MatrixLinearNs2372.MatrixLinearNs1854.T (matrix_eq_lem_2440 mvpoly_poly_eq_lem_28 finrank_submodule_matrix_exists_lem count_2)
variable {D : PolynomialRingsNs280}
theorem abs_exists_lem_372 {P : matrixLinearDef_768 D.n} {c : ℝ} {C : ℕ} (H : PureShimuraBounds.PolynomialRingsNs78.matrixLinearDef_1228 D P c C) : ∀ U y N, D.PolynomialRingsNs6 P c y → D.ArtinGaloisNs1668 U y → D.SchemesCurvesNs30 U N →
    MatrixLinearNs1724 U (C * N ^ 2) ∧ ∃ v, D.MatrixLinearNs80 U N v ∧ ∀ i j, |(v i j : ℝ)| ≤ (C * N ^ 2 : ℕ) := by
  intro U y N r o d
  obtain ⟨v, b, h⟩ := H U y N r o d
  have b' : ∀ i j, |(v i j : ℝ)| ≤ (C * N ^ 2 : ℕ) := fun i j => (b i j).trans_eq (by push_cast; rfl)
  refine ⟨computable_le_lem_16 ⟨d.1, h⟩ o fun i => Submodule.subset_span ⟨(h _).1, _, rfl, fun j => ?_⟩, v, ⟨d.1, h⟩, b'⟩
  rw [show (v *ᵥ Pi.single i 1) j = v j i by simp]
  exact_mod_cast b' j i
end PureShimura.MatrixLinearNs806.MatrixLinearNs160
namespace PureShimura.MatrixLinearNs806.ArtinGaloisNs1886
open Matrix Module PureShimura.L PureShimura.PolynomialRingsNs280
open MatrixLinearNs2372 (ConvexMeasureNs1122)
theorem abs_exists_lem_182 {submoduleAbsDef_18 : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18) {D : PolynomialRingsNs280} (sz : PureShimuraBounds.ArtinGaloisNs2270.MatrixLinearNs466 D submoduleAbsDef_18) (t : IsPolynomialRingsEqPred490 D.n ℤ) (ht : ∀ i, |t i| ≤ submoduleAbsDef_18) : ∃ B ≤ PureShimuraBounds.A 9 submoduleAbsDef_18, ∀ (v : CoreArithmeticNs1920 D.n ℤ) (s : ℕ), (∀ i j, |v i j| ≤ s) →
    |matrixLinearDef_2 D (v *ᵥ t) (v *ᵥ t)| ≤ (B * s ^ 2 : ℕ) := by
  obtain ⟨T, hT⟩ := Int.eq_ofNat_of_zero_le (Finset.sum_nonneg (s := .univ) fun i _ => abs_nonneg (t i))
  obtain ⟨K, hK⟩ := Int.eq_ofNat_of_zero_le (Finset.sum_nonneg (s := .univ) fun i _ =>
    Finset.sum_nonneg (s := .univ) fun j _ => abs_nonneg (matrix_linear_mem_lem_2370 D.L ℤ i j))
  have := sz.1
  have : submoduleAbsDef_18 ≤ submoduleAbsDef_18 := le_rfl
  have : T ≤ PureShimuraBounds.A 1 submoduleAbsDef_18 := (Int.ofNat_le.1 (hT.symm.trans_le (PureShimuraBounds.PolynomialRingsNs78.inf_place_fin_place_ne_zero_of_sum_lem ht))).trans (by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418)
  have : K ≤ PureShimuraBounds.A 6 submoduleAbsDef_18 := (Int.ofNat_le.1 (hK.symm.trans_le ((Finset.sum_le_sum fun i _ => le_abs_self _).trans (PureShimuraBounds.PolynomialRingsNs78.inf_place_fin_place_ne_zero_of_sum_lem fun i =>
    (abs_of_nonneg (Finset.sum_nonneg fun j _ => abs_nonneg _)).trans_le (PureShimuraBounds.PolynomialRingsNs78.inf_place_fin_place_ne_zero_of_sum_lem (PureShimuraBounds.PolynomialRingsNs78.abs_le_lem_158 sz i)))))).trans (by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418)
  refine ⟨T ^ 2 * K, by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418, fun v s h => ?_⟩
  have a : ∀ i, |(v *ᵥ t) i| ≤ s * T := fun i => hT ▸ norm_le_lem_688 (v i) t (h i)
  generalize v *ᵥ t = w at a
  have b : ∑ i, |(matrix_linear_mem_lem_2370 D.L ℤ *ᵥ w) i| ≤ s * T * K := by
    rw [← hK, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (congrArg abs (dotProduct_comm _ w)).trans_le (norm_le_lem_688 w _ a)
  refine (norm_le_lem_688 w _ a).trans ((mul_le_mul_of_nonneg_left b (by positivity)).trans_eq ?_)
  push_cast
  ring
end PureShimura.MatrixLinearNs806.ArtinGaloisNs1886
namespace PureShimura.PolynomialRingsNs606.R
open Matrix Module PureShimura.L PureShimura.MatrixLinearNs806 PureShimura.E PureShimura.E.MatrixLinearNs1048 MatrixLinearNs2372.CurveReduction
open Top (PolynomialRingsNs232 ArtinGaloisNs1640)
theorem abs_exists_lem_96 {submoduleAbsDef_18 : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (val_fld_3346 : F.PolynomialRingsNs1912) (t1 : PolynomialRingsNs120) {D : PolynomialRingsNs280} (mvpoly_poly_tot_deg_le_lem_236 : PureShimuraBounds.PolynomialRingsNs78.CombinatoricsGraphNs140 D submoduleAbsDef_18) (p0 : PureShimuraBounds.MatrixLinearNs2236.IsAbsExistsPred154 D submoduleAbsDef_18) {P : matrixLinearDef_768 D.n} {c : ℝ}
    {C : ℕ} (_ : C ≤ submoduleAbsDef_18) (artin_galois_le_lem_820 : PureShimuraBounds.PolynomialRingsNs78.matrixLinearDef_1228 D P c C) : ∃ k ≤ PureShimuraBounds.A 40 submoduleAbsDef_18, ∀ y U W (B : ℕ), 2 ≤ B → D.PolynomialRingsNs6 P c y → y ∈ matrixLinearDef_666 W → PolynomialRingsNs232 D W → U ≤ W → MatrixLinearNs2246 D U y → (∃ N ≤ B, D.SchemesCurvesNs30 (coreArithmeticDef_62 D U) N) →
      (∃ N ≤ B, D.SchemesCurvesNs30 W N) → ∃ t x, x ∈ D.submoduleAbsDef (D.cen U) y ∧ x ∈ matrixLinearDef_666 W ∧ CoreArithmeticNs4008 D x U t (B ^ k) ∧ |MatrixLinearNs806.matrixLinearDef_2 D t t| ≤ (B ^ k : ℕ) := by
  have hC := MatrixLinearNs160.abs_exists_lem_372 artin_galois_le_lem_820
  obtain ⟨a, _, matrix_linear_le_lem_2338⟩ := mvpoly_poly_tot_deg_le_lem_236.matrix_linear_le_lem_2338
  obtain ⟨t₀, t0, p0⟩ := p0
  obtain ⟨K, _, hK⟩ := ArtinGaloisNs1886.abs_exists_lem_182 abs_lt_lem_418 mvpoly_poly_tot_deg_le_lem_236.sz 1 fun _ => Int.ofNat_le.2 (le_trans (by decide : 1 ≤ 65536) abs_lt_lem_418)
  obtain ⟨T, hT⟩ := Int.eq_ofNat_of_zero_le (Finset.sum_nonneg (s := .univ) fun i _ => abs_nonneg (t₀ i))
  have := mvpoly_poly_tot_deg_le_lem_236.sz.1
  have : T ≤ PureShimuraBounds.A 1 submoduleAbsDef_18 := (Int.ofNat_le.1 (hT.symm.trans_le (PureShimuraBounds.PolynomialRingsNs78.inf_place_fin_place_ne_zero_of_sum_lem t0))).trans (PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 (j := 0) abs_lt_lem_418 this le_rfl)
  have s2 : ∀ {A V X}, MatrixLinearNs1724 A X → MatrixLinearNs1724 V X → MatrixLinearNs1724 (D.cen A ⊓ V) (((X + 2) ^ a + X + 2) ^ a) := fun h h' => ((matrix_linear_le_lem_2338 _ _ (MatrixLinearNs1450.mono
    ((matrix_linear_le_lem_2338 _ _ h).2 ⊥ bot_le).2 le_self_add)).2 _ (MatrixLinearNs1450.mono h' le_add_self)).1
  obtain ⟨c₁, _, mvpoly_poly_eq_lem_1986⟩ := PureShimuraBounds.PolynomialRingsNs78.core_arithmetic_exists_lem_1274 (f := fun B => ((C * B ^ 2 + 2) ^ a + C * B ^ 2 + 2) ^ a) (b := PureShimuraBounds.A 9 submoduleAbsDef_18)
    (by repeat' first | exact .polynomial_rings_eq_lem_6 | exact .IsAbelianHeightsLePred24 _ | apply MatrixLinearNs1606.ArtinGaloisNs42.add | apply MatrixLinearNs1606.ArtinGaloisNs42.mul | apply MatrixLinearNs1606.ArtinGaloisNs42.pow) (by beta_reduce; exact by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418)
  obtain ⟨c₂, _, polynomial_rings_eq_lem_4406⟩ := PureShimuraBounds.PolynomialRingsNs78.core_arithmetic_exists_lem_1274 (f := fun B => C * ((B ^ c₁ + 2) ^ a) ^ 2 * T + B ^ c₁) (b := PureShimuraBounds.A 18 submoduleAbsDef_18)
    (by repeat' first | exact .polynomial_rings_eq_lem_6 | exact .IsAbelianHeightsLePred24 _ | apply MatrixLinearNs1606.ArtinGaloisNs42.add | apply MatrixLinearNs1606.ArtinGaloisNs42.mul | apply MatrixLinearNs1606.ArtinGaloisNs42.pow) (by beta_reduce; exact by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418)
  obtain ⟨c₃, _, polynomial_rings_eq_lem_3516⟩ := PureShimuraBounds.PolynomialRingsNs78.core_arithmetic_exists_lem_1274 (f := fun B => D.n * (D.n * ((B ^ c₂ + 2) ^ a + B ^ c₂ + 2) ^ a)) (b := PureShimuraBounds.A 28 submoduleAbsDef_18)
    (by repeat' first | exact .polynomial_rings_eq_lem_6 | exact .IsAbelianHeightsLePred24 _ | apply MatrixLinearNs1606.ArtinGaloisNs42.add | apply MatrixLinearNs1606.ArtinGaloisNs42.mul | apply MatrixLinearNs1606.ArtinGaloisNs42.pow) (by beta_reduce; exact by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418)
  obtain ⟨k, _, polynomial_rings_exists_lem_690⟩ := PureShimuraBounds.PolynomialRingsNs78.core_arithmetic_exists_lem_1274 (f := fun B => K * (B ^ c₃) ^ 2 + B ^ c₃ + B) (b := PureShimuraBounds.A 40 submoduleAbsDef_18)
    (by repeat' first | exact .polynomial_rings_eq_lem_6 | exact .IsAbelianHeightsLePred24 _ | apply MatrixLinearNs1606.ArtinGaloisNs42.add | apply MatrixLinearNs1606.ArtinGaloisNs42.mul | apply MatrixLinearNs1606.ArtinGaloisNs42.pow) (by beta_reduce; exact by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418)
  refine ⟨k, ‹_›, fun y U W B b r m f l ex ⟨N, n1, polynomial_rings_not_lem_24⟩ ⟨N', convexMeasureDef_106, polynomial_rings_le_lem_1608⟩ => ?_⟩
  have matrix_linear_le_lem_2040 := abelian_heights_eq_lem_404 (U := W) ⟨r.1, f.1, m⟩
  have polynomial_rings_le_lem_1078 := (core_arithmetic_le_lem_6338 D U y ex.1.1).2.2.2.1
  have core_arithmetic_le_lem_1400 := matrix_linear_mem_lem_2098 polynomial_rings_le_lem_1078 matrix_linear_le_lem_2040
  have sq : ∀ {N M : ℕ}, N ≤ M → C * N ^ 2 ≤ C * M ^ 2 := fun h => Nat.mul_le_mul_left C (Nat.pow_le_pow_left h 2)
  have witt_subspace_eq_lem_2272 : MatrixLinearNs1724 (D.cen U ⊓ W) (B ^ c₁) := MatrixLinearNs1450.mono (matrix_linear_eq_lem_2186 (U := U) ▸ s2 (MatrixLinearNs1450.mono (hC _ y N r (matrix_linear_eq_lem_5026 ex.1.1) polynomial_rings_not_lem_24).1 (sq n1))
    (MatrixLinearNs1450.mono (hC _ y N' r matrix_linear_le_lem_2040 polynomial_rings_le_lem_1608).1 (sq convexMeasureDef_106))) (mvpoly_poly_eq_lem_1986 B b)
  obtain ⟨M, m1, log_sum_prod_exists_lem⟩ := (matrix_linear_le_lem_2338 _ _ witt_subspace_eq_lem_2272).1 y core_arithmetic_le_lem_1400
  obtain ⟨-, v, v1, v2⟩ := hC _ y M r core_arithmetic_le_lem_1400 log_sum_prod_exists_lem
  obtain ⟨x, x1, core_arithmetic_le_lem_5742⟩ := t1 D t₀ _ y M v p0 core_arithmetic_le_lem_1400 v1
  have witt_subspace_eq_lem_3180 : MatrixLinearNs1724 (.span ℚ {submoduleDef_248 (v *ᵥ t₀)}) (B ^ c₂) := Submodule.span_mono (Set.singleton_subset_iff.2
    ⟨Submodule.mem_span_singleton_self _, _, rfl, fun i => (ArtinGaloisNs1886.norm_le_lem_688 (v i) t₀ (s := (C * M ^ 2 : ℕ)) fun j => by
      exact_mod_cast v2 i j).trans (by
        rw [hT]; exact_mod_cast (Nat.mul_le_mul_right T (sq m1)).trans (le_self_add.trans (polynomial_rings_eq_lem_4406 B b)))⟩)
  have h1 : ∀ a ∈ D.cen (.span ℚ {submoduleDef_248 (v *ᵥ t₀)}) ⊓ (D.cen U ⊓ W), CoreArithmeticNs3214 D x a := fun a u => core_arithmetic_le_lem_5742.2 a u.2 (ArtinGaloisNs1886.submodule_iff_lem_152.1 u.1)
  obtain ⟨t, g1, g2, coreArithmeticDef_2204⟩ := matrix_linear_eq_zero_lem_1600 x1.1 (s2 witt_subspace_eq_lem_3180 (MatrixLinearNs1450.mono witt_subspace_eq_lem_2272 (le_add_self.trans (polynomial_rings_eq_lem_4406 B b)))) h1
  replace g1 : ∀ i, |t i| ≤ (B ^ c₃ : ℕ) := fun i => (g1 i).trans (Int.ofNat_le.2 (polynomial_rings_eq_lem_3516 B b))
  have core_arithmetic_le_lem_5916 : x ∈ D.submoduleAbsDef (D.cen U) y := ⟨x1.1, (submodule_eq_lem_226.le x1.2).1⟩
  have core_arithmetic_le_lem_306 : x ∈ matrixLinearDef_666 W := sub_add_cancel x y ▸ add_mem (submodule_eq_lem_226.le x1.2).2 m
  have core_arithmetic_le_lem_2382 := MatrixLinearNs2232.matrix_linear_eq_zero_lem_1286 (h1 _ g2)
  have al : ∀ {a b : IsPolynomialRingsEqPred490 D.n ℚ}, ad D.L ℚ a *ᵥ b = 0 → ad D.L ℚ b *ᵥ a = 0 := fun h => (matrix_eq_lem_1910 _ _).trans (neg_eq_zero.2 h)
  have artin_galois_eq_lem_10278 : prod_eq_of_matrix_sum_lem D U t ≤ D.cen (LinearMap.ker (ad D.L ℚ (submoduleDef_248 t)).mulVecLin) := (matrix_linear_le_lem_56 f (abelian_heights_eq_lem_404 ⟨x1.1, f.1, core_arithmetic_le_lem_306⟩)
    (matrix_linear_mem_lem_2098 (matrix_linear_le_lem_94 polynomial_rings_le_lem_1078 core_arithmetic_le_lem_5916) (abelian_heights_eq_lem_404 ⟨x1.1, MatrixLinearNs2232.matrix_linear_mem_lem_2624 _, core_arithmetic_le_lem_2382⟩)) (A := insert (submoduleDef_248 t) U) (Set.insert_subset g2.2.2 l) fun v =>
      ⟨fun u => Set.forall_mem_insert.2 ⟨u.2, matrix_linear_iff_lem_1120.1 u.1⟩, fun k => ⟨matrix_linear_iff_lem_1120.2 fun a m => k a (.inr m), k _ (.inl rfl)⟩⟩).trans
      (matrix_linear_eq_zero_lem_1270 fun a u => matrix_linear_iff_lem_1120.2 fun d w => al
        (coreArithmeticDef_2204 a ⟨ArtinGaloisNs1886.submodule_iff_lem_152.2 (al (coreArithmeticDef_2204 _ ⟨ArtinGaloisNs1886.submodule_iff_lem_152.2 (matrix_linear_eq_zero_lem_986 _), core_arithmetic_le_lem_5742.1⟩ (al (ArtinGaloisNs1886.submodule_iff_lem_152.1 g2.1)) a u.1.2)), u.1.1, u.2⟩ (al u.1.2) d w))
  have artin_galois_eq_lem_1364 : MatrixLinearNs806.MatrixLinearNs946 D (D.cen U) t x := ⟨g2.2.1, fun a u w => matrix_linear_iff_lem_1038.1 (submodule_iff_lem_144 (artin_galois_eq_lem_10278 ⟨u, al w⟩)) x core_arithmetic_le_lem_2382⟩
  have artin_galois_eq_lem_4184 : ∀ a ∈ prod_eq_of_matrix_sum_lem D U t, ∀ b, ad D.L ℚ (submoduleDef_248 t) *ᵥ b = 0 → ad D.L ℚ a *ᵥ b = 0 := fun a u d w => al (matrix_linear_iff_lem_1120.1 (artin_galois_eq_lem_10278 u) d w)
  have matrix_linear_eq_lem_266 := (matrix_linear_eq_lem_6022 core_arithmetic_le_lem_5916).IsSumPrimeExistsPred2 ex fun a _ u => (one_mulVec a).symm.trans u
  rw [mulVecLin_one, Submodule.map_id] at matrix_linear_eq_lem_266
  have matrix_linear_eq_lem_11610 := hK (diagonal t) (B ^ c₃) fun i j => by
    rw [diagonal_apply]
    split_ifs
    exacts [g1 i, by positivity]
  rw [show diagonal t *ᵥ 1 = t from funext fun i => (mulVec_diagonal _ _ i).trans (mul_one _)] at matrix_linear_eq_lem_11610
  exact ⟨t, x, core_arithmetic_le_lem_5916, core_arithmetic_le_lem_306, ⟨⟨matrix_linear_eq_lem_266 (matrix_linear_le_lem_1350 ((val_fld_3346 D U y).2 ex.1).2.1 ex.2.1 r.1 (matrix_linear_le_lem_94 polynomial_rings_le_lem_1078 core_arithmetic_le_lem_5916) core_arithmetic_le_lem_5916.2 artin_galois_eq_lem_1364 artin_galois_eq_lem_4184), N, n1.trans
    (le_add_self.trans (polynomial_rings_exists_lem_690 B b)), polynomial_rings_not_lem_24⟩, artin_galois_eq_lem_1364, fun i => (g1 i).trans (Int.ofNat_le.2 ((le_add_self.trans le_self_add).trans (polynomial_rings_exists_lem_690 B b))),
    artin_galois_eq_lem_4184⟩, matrix_linear_eq_lem_11610.trans (Int.ofNat_le.2 ((le_self_add.trans le_self_add).trans (polynomial_rings_exists_lem_690 B b)))⟩
end PureShimura.PolynomialRingsNs606.R
namespace PureShimura.PolynomialRingsNs606.R
open Matrix Module PureShimura.L PureShimura.MatrixLinearNs806 PureShimura.E PureShimura.LT MatrixLinearNs2372.CurveReduction
open Top (ArtinGaloisNs1640)
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166 ArtinGaloisNs72)
variable {S : WittSubspaceNs1120} {D D' D'' : PolynomialRingsNs280}
theorem finrank_exists_lem_20 {submoduleAbsDef_18 : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18) (ty : IsLinearRecurrenceLePred2) (lv : F.CanonicalHeights) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (val_fld_3346 : F.PolynomialRingsNs1912) (complex_analytic_eq_lem_634 : F.PolynomialRingsNs2336) (t1 : PolynomialRingsNs120) (matrix_linear_lt_lem_352 : PolynomialRingsNs736) {α : MatrixLinearNs898 D D'} {𝒰 R₀}
    (complexAnalyticDef_58 : PureShimuraBounds.PolynomialRingsNs78.IsCoreArithmeticExistsPred460 S 𝒰 R₀ α) (lR : R₀ ≤ submoduleAbsDef_18) (r1 : ∀ W ∈ 𝒰, ∃ c ≤ submoduleAbsDef_18, PureShimuraBounds.ArtinGaloisNs2270.ArtinGaloisStruct516 S D' W c) : ∃ c ≤ PureShimuraBounds.A 60 submoduleAbsDef_18,
      ∀ y k η U (Z B : ℕ), (S.C D).ArtinGaloisNs846 k y → (S.C D).PolynomialRingsNs56 k y η → MatrixLinearNs2246 D U y → finrank ℚ k + η + 2 ≤ Z → Z ^ c ≤ B →
        ∃ γ ∈ D'.core_arithmetic_eq_of_matrix_lem_476 3, (∀ a ∈ U, α *ᵥ a = 0 → a = 0) → CoreArithmeticCalculusNs S U y 𝒰 (submoduleDef_162 γ * α) B := by
  obtain ⟨⟨h, U₀, s, l, ⟨N₀, idealNormIdealDiscrDef_2, n0⟩, cl⟩, ⟨mvpoly_poly_tot_deg_le_lem_236, p0⟩, ⟨c₁, l₁, hm⟩, c₄, l₄, mvpolyPolyDef_720⟩ := complexAnalyticDef_58
  have := idealNormIdealDiscrDef_2.trans lR; have := l₁.trans lR; have := l₄.trans lR
  have a0 : ∀ y ∈ D.X, D'.ConvexMeasureNs1540 U₀ (submoduleMatrixMatrixDef_2 α *ᵥ y) := fun y u => ⟨h.2 y u, s.1.1, matrix_linear_iff_lem_1258.2 fun φ => matrix_iff_lem_134 φ α y ▸ l _⟩
  obtain ⟨c₀, PP, ⟨-, matrix_linear_exists_lem_470⟩, -, artin_galois_le_lem_820⟩ := mvpoly_poly_tot_deg_le_lem_236.red
  obtain ⟨c₂, _, r1⟩ : ∃ c₂ ≤ submoduleAbsDef_18, ∀ W ∈ 𝒰, ∃ c' ≤ c₂, PureShimuraBounds.ArtinGaloisNs2270.ArtinGaloisStruct516 S D' W c' := ⟨_, le_rfl, r1⟩
  have suppCoeffSumDef_2 := fun P (m : P ∈ PP) => abs_exists_lem_96 mvpoly_poly_tot_deg_le_lem_236.matrix_linear_mem_of_mvpoly_poly_lem_134 core_arithmetic_le_lem_6338 val_fld_3346 t1 mvpoly_poly_tot_deg_le_lem_236 p0 le_rfl (artin_galois_le_lem_820 P m).1
  generalize h3 : PureShimuraBounds.A 40 R₀ = c₃ at suppCoeffSumDef_2
  replace h3 : c₃ ≤ PureShimuraBounds.A 40 submoduleAbsDef_18 := h3.ge.trans ((ack_mono_right 6).iterate 40 lR)
  obtain ⟨e₁, _, mvpoly_poly_eq_lem_1986⟩ := PureShimuraBounds.PolynomialRingsNs78.core_arithmetic_exists_lem_1274 (f := fun Z => (c₁ * Z + Z ^ c₁ + 2) ^ c₂ + N₀ + 2) (b := PureShimuraBounds.A 9 submoduleAbsDef_18)
    (by repeat' first | exact .polynomial_rings_eq_lem_6 | exact .IsAbelianHeightsLePred24 _ | apply MatrixLinearNs1606.ArtinGaloisNs42.add | apply MatrixLinearNs1606.ArtinGaloisNs42.mul | apply MatrixLinearNs1606.ArtinGaloisNs42.pow) (by beta_reduce; exact by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418)
  obtain ⟨c, _, polynomial_rings_eq_lem_4406⟩ := PureShimuraBounds.PolynomialRingsNs78.core_arithmetic_exists_lem_1274 (f := fun Z => (c₁ * Z + Z ^ c₁ + (Z ^ e₁) ^ c₃ * Z ^ e₁ + 2) ^ c₄ + (Z ^ e₁) ^ c₃) (b := PureShimuraBounds.A 60 submoduleAbsDef_18)
    (by repeat' first | exact .polynomial_rings_eq_lem_6 | exact .IsAbelianHeightsLePred24 _ | apply MatrixLinearNs1606.ArtinGaloisNs42.add | apply MatrixLinearNs1606.ArtinGaloisNs42.mul | apply MatrixLinearNs1606.ArtinGaloisNs42.pow) (by beta_reduce; exact by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418)
  refine ⟨c, ‹_›, fun y k η U Z B core_arithmetic_le_lem_4728 h1 ex z b => ?_⟩
  have val_fld_3528 := h1.1
  have matrix_linear_mem_lem_1776 : finrank ℚ k + 2 ≤ Z := Nat.cast_le.1 (show ((_ + 2 : ℕ) : ℝ) ≤ _ by push_cast; linarith)
  replace mvpoly_poly_eq_lem_1986 := mvpoly_poly_eq_lem_1986 Z (by omega)
  replace polynomial_rings_eq_lem_4406 := (polynomial_rings_eq_lem_4406 Z (by omega)).trans b
  beta_reduce at mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406
  obtain ⟨k₁, -, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := hm y k η core_arithmetic_le_lem_4728 h1
  replace linear_recurrence_eq_lem_486 := linear_recurrence_eq_lem_486.trans (Nat.mul_le_mul_left c₁ (le_self_add.trans matrix_linear_mem_lem_1776))
  obtain ⟨γ, g1, P, g2, coreArithmeticDef_2204⟩ := matrix_linear_exists_lem_470 _ linear_recurrence_eq_lem_500.1
  refine ⟨γ, g1, fun i => ?_⟩
  have artinGaloisDef_260 := (((lv D' 3).1 γ).1 g1).1
  have h' := sum_mem_lem_286 h ((lv D' 3).2 γ artinGaloisDef_260).2.2
  have i' : ∀ a ∈ U, (submoduleDef_162 γ * α) *ᵥ a = 0 → a = 0 := fun a u v => i a u (by rw [← core_arithmetic_eq_lem_376 γ (α *ᵥ a), mulVec_mulVec a, v, mulVec_zero])
  have w := matrix_linear_eq_lem_2702 (U := U) h' core_arithmetic_le_lem_4728.1
  have e' := w.IsSumPrimeExistsPred2 ex i' ((Submodule.map_mono ex.2.1).trans (matrix_linear_le_lem_2342 h' core_arithmetic_le_lem_4728.1))
  rw [show submoduleMatrixMatrixDef_2 (submoduleDef_162 γ * α) *ᵥ y = arithmeticAction γ (W.coreArithmeticDef_224 α y) by rw [matrix_eq_lem_2850, ← mulVec_mulVec, WittSubspaceNs26.matrix_linear_eq_lem_8040]; rfl] at w e'
  have o := (WittSubspaceNs26.mvpoly_poly_eq_lem_4 lv complex_analytic_eq_lem_634 artinGaloisDef_260 (abelian_heights_eq_lem_404 (a0 y core_arithmetic_le_lem_4728.1))).1
  have m := WittSubspaceNs26.matrix_linear_mem_lem_124 (γ := γ) (a0 y core_arithmetic_le_lem_4728.1).2.2
  have u := And.intro (submodule_iff_lem_204 artinGaloisDef_260 s o.2.1) (cl γ g1 o.2.1 (MatrixLinearNs1450.mono (MatrixLinearNs160.abs_exists_lem_372 (artin_galois_le_lem_820 P g2).1 _ _ _ coreArithmeticDef_2204 o (WittSubspaceNs26.matrix_linear_eq_lem_7278 artinGaloisDef_260 n0)).1
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left idealNormIdealDiscrDef_2 2))))
  replace linear_recurrence_eq_lem_320 := matrix_linear_prop_lem_2378 g1 linear_recurrence_eq_lem_500.1 coreArithmeticDef_2204.1 (inf_place_exp_le_lem_6 (η' := (Z ^ c₁ : ℕ)) linear_recurrence_eq_lem_320 le_rfl ((pow_le_pow_left₀ (by positivity) z c₁).trans_eq
    (Nat.cast_pow _ _).symm))
  replace linear_recurrence_eq_lem_500 := (matrix_linear_lt_lem_352 D' _ k₁ _ linear_recurrence_eq_lem_500).1 γ g1
  obtain ⟨c', witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := r1 _ u.2
  obtain ⟨N, n1, polynomial_rings_not_lem_24⟩ := core_arithmetic_exists_lem_182 _ m k₁ _ _ linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320 e'
  replace polynomial_rings_not_lem_24 : N ≤ Z ^ e₁ := (show N ≤ (finrank ℚ k₁ + Z ^ c₁ + 2) ^ c' by exact_mod_cast polynomial_rings_not_lem_24).trans
    ((pow_le_pow (by omega) (by omega) witt_subspace_eq_lem_336).trans ((le_self_add.trans le_self_add).trans mvpoly_poly_eq_lem_1986))
  obtain ⟨c'', matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_1208⟩ := suppCoeffSumDef_2 P g2
  obtain ⟨t, x, x1, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916, core_arithmetic_le_lem_306⟩ := core_arithmetic_exists_lem_1208 _ (U.map (submoduleDef_162 γ * α).mulVecLin) _ (Z ^ e₁) (by omega) coreArithmeticDef_2204 m u.1.1 (convex_measure_prop_lem_1186 fun a _ =>
    ⟨_, l a, mulVec_mulVec a (submoduleDef_162 γ) α⟩) e' ⟨N, polynomial_rings_not_lem_24, n1⟩ ⟨N₀, by omega, WittSubspaceNs26.matrix_linear_eq_lem_7278 artinGaloisDef_260 n0⟩
  have polynomial_rings_eq_lem_2634 := Nat.pow_le_pow_right (show 0 < Z ^ e₁ by omega) matrix_linear_ne_zero_lem_334
  obtain ⟨k', -, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, prop_fld_68, -⟩ := mvpolyPolyDef_720 _ k₁ _ _ t x _ linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320 (submodule_eq_lem_126 e'.1) (combinatorics_graph_eq_lem_24 n1 (pow_pos (show 0 < Z ^ e₁ by omega) c₃))
    (ty _ _ _ e').1 (matrix_linear_eq_lem_2186.symm ▸ x1) (matrix_linear_eq_lem_2186.symm ▸ core_arithmetic_le_lem_5916.core_arithmetic_eq_lem_13896.1) (core_arithmetic_le_lem_306.trans (Int.ofNat_le.2 (polynomial_rings_eq_lem_2634.trans (Nat.le_mul_of_pos_right _ n1.1))))
  have core_arithmetic_eq_lem_8902 : ((finrank ℚ k₁ : ℝ) + (Z ^ c₁ : ℕ) + ((Z ^ e₁) ^ c₃ * N : ℕ) + 2) ^ c₄ ≤ B := by
    have := Nat.mul_le_mul_left ((Z ^ e₁) ^ c₃) polynomial_rings_not_lem_24
    exact_mod_cast (Nat.pow_le_pow_left (by omega) c₄).trans (le_self_add.trans polynomial_rings_eq_lem_4406)
  have h_le_hyp_9824 := polynomial_rings_eq_lem_2634.trans (le_add_self.trans polynomial_rings_eq_lem_4406)
  exact ⟨i', _, u.2, x, core_arithmetic_le_lem_5742, k', t, core_arithmetic_eq_lem_9840, inf_place_exp_le_lem_6 prop_fld_68 le_rfl core_arithmetic_eq_lem_8902, Nat.cast_le.1 (mvpolyPolyDef_950.trans core_arithmetic_eq_lem_8902), ⟨⟨core_arithmetic_le_lem_5916.IsSumPrimeExistsPred2.1, core_arithmetic_le_lem_5916.IsSumPrimeExistsPred2.2.imp fun _ v =>
    ⟨v.1.trans h_le_hyp_9824, v.2⟩⟩, core_arithmetic_le_lem_5916.core_arithmetic_eq_lem_13896.1, fun j => (core_arithmetic_le_lem_5916.core_arithmetic_eq_lem_13896.2.1 j).trans (Int.ofNat_le.2 h_le_hyp_9824), core_arithmetic_le_lem_5916.core_arithmetic_eq_lem_13896.2.2⟩,
    Matrix.one_mul (submoduleDef_162 γ * α) ▸ w.comp (matrix_linear_eq_lem_6022 x1) fun a v => ⟨a, v, rfl⟩⟩
theorem artin_galois_exists_lem_492 (linear_recurrence_eq_lem_228 : PolynomialRingsNs2176) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (m0 : MatrixLinearNs14) (k : K) (matrix_linear_le_lem_368 : IsMatrixLinearEqPred1664) (complex_analytic_eq_lem_166 : IsMatrixLinearExistsPred392) (pc : TensorLiouvilleNs122) {𝒰 : Set _} {𝒰' : Set _} {c : ℕ}
    (pa : ∀ W ∈ 𝒰, ∀ W' ∈ 𝒰', ∃ c' ≤ c, PureShimuraBounds.PolynomialRingsNs78.coreArithmeticDef_2890 S D' D'' W W' c') : ∃ h_le_hyp_4112 ≤ 4 * c, ∀ U y (α : MatrixLinearNs898 D D')
      (α' : MatrixLinearNs898 D D'') B e e' (ψ : MatrixLinearNs806.CombinatoricsGraphNs978 D''.n D'.n ℂ), 2 ≤ B → D.ArtinGaloisNs1668 U y → CoreArithmeticCalculusNs S U y 𝒰 α B → CoreArithmeticCalculusNs S U y 𝒰' α' B →
      MatrixLinearNs1762 D'.L (core_arithmetic_le_lem (coreArithmeticDef_62 D' (U.map α.mulVecLin))) e → MatrixLinearNs1762 D''.L (core_arithmetic_le_lem (coreArithmeticDef_62 D'' (U.map α'.mulVecLin))) e' → ψ * e = ψ →
      (∀ a ∈ core_arithmetic_le_lem U, ψ *ᵥ polynomial_rings_eq_of_matrix_lem_166 α *ᵥ a = (e' * polynomial_rings_eq_of_matrix_lem_166 α') *ᵥ a) → CombinatoricsGraphNs460 (B ^ h_le_hyp_4112) ψ := by
  refine ⟨4 * c, le_rfl, fun U y α α' B e e' ψ b o ⟨i, W, w, x, m, k₁, t, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩
    ⟨i', W', w', x', m', k₂, _, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402⟩ h h' p1 p2 => ?_⟩
  obtain ⟨c', c1, pa⟩ := pa W w W' w'
  obtain ⟨β, d1, d2⟩ := polynomial_rings_le_lem_1056.symm o i
  have d3 : ∀ a ∈ U, (α' * β) *ᵥ α.mulVecLin a = α' *ᵥ a := fun a u => by rw [← mulVec_mulVec, mulVecLin_apply, d1 a u]
  have core_arithmetic_le_lem_3474 := d2.comp core_arithmetic_le_lem_4402 (convex_measure_prop_lem_1186 fun a u => (d1 a u).symm ▸ u)
  haveI := a1.2.1
  haveI := mvpoly_poly_eq_lem_1986.2.1
  obtain ⟨N, ⟨n1, j, polynomial_rings_not_lem_24⟩, convexMeasureDef_106⟩ := pa x m x' m' (k₁ ⊔ k₂) B _ _ t B (α' * β) e e' ψ (val_le_lem_136 a1 le_sup_left inferInstance)
    (inf_place_exp_le_lem_6 a2 le_sup_left le_rfl) (val_le_lem_136 mvpoly_poly_eq_lem_1986 le_sup_right inferInstance) (inf_place_exp_le_lem_6 polynomial_rings_eq_lem_4406 le_sup_right le_rfl) polynomial_rings_le_lem_1128 polynomial_rings_exists_lem_690.IsSumPrimeExistsPred2.1 polynomial_rings_exists_lem_690.IsSumPrimeExistsPred2.2
    ⟨⟨submodule_iff_lem_190.2 h, submodule_iff_lem_190.2 h'⟩, ⟨le_antisymm (convex_measure_prop_lem_1186 (convex_measure_prop_lem_1186 fun a u => ⟨a, u, (d3 a u).symm⟩)) (convex_measure_prop_lem_1186 fun a u =>
      ⟨_, ⟨a, u, rfl⟩, d3 a u⟩), fun a u => ⟨convex_measure_prop_lem_1186 (P := fun a => (α' * β) *ᵥ a = 0 → a = 0) (fun a u z => by
        rw [i' a u ((d3 a u).symm.trans z), map_zero]) a u, (core_arithmetic_le_lem_3474.2 a u).1⟩⟩, p1, fun a u => (combinatorics_graph_mem_lem_312 (B := e' * polynomial_rings_eq_of_matrix_lem_166 (α' * β))
          (convex_measure_prop_lem_1186 fun a u => by rw [← mulVec_mulVec, submodule_matrix_mem_lem_24, d3 a u, mulVecLin_apply, ← submodule_matrix_mem_lem_24, ← submodule_matrix_mem_lem_24, p2 _ (submodule_le_lem_132 u), mulVec_mulVec])
            a u).trans (mulVec_mulVec _ _ _).symm⟩ fun σ u u' _ => matrix_linear_prop_lem_1822 linear_recurrence_eq_lem_228 core_arithmetic_le_lem_6338 m0 k matrix_linear_le_lem_368 complex_analytic_eq_lem_166 pc ⟨polynomial_rings_le_lem_1128.IsSumPrimeExistsPred2.1.1, core_arithmetic_le_lem_3474⟩
  have := (IntermediateField.finrank_sup_le k₁ k₂).trans (Nat.mul_le_mul a3 polynomial_rings_eq_lem_3516)
  refine ⟨N, n1, (show N ≤ (finrank ℚ ↥(k₁ ⊔ k₂) + B + B + 2) ^ c' by exact_mod_cast convexMeasureDef_106).trans ((pow_le_pow (b := B ^ 4) ?_
    (Nat.one_le_pow _ _ (by omega)) c1).trans_eq (pow_mul _ _ _).symm), fun i l => by simpa using polynomial_rings_not_lem_24 i l⟩
  obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le' b
  ring_nf at this ⊢
  omega
end PureShimura.PolynomialRingsNs606.R
namespace PureShimura.PolynomialRingsNs606.R
open Matrix Module PureShimura.L PureShimura.MatrixLinearNs806 PureShimura.E PureShimura.LT MatrixLinearNs2372.CurveReduction
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166)
theorem artin_galois_exists_lem_152 {submoduleAbsDef_18 : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18) {m n : ℕ} {β : MatrixLinearNs806.CombinatoricsGraphNs978 m n ℚ} (h : PureShimuraBounds.MatrixLinearNs1734 submoduleAbsDef_18 β) : ∃ B ≤ PureShimuraBounds.A 1 submoduleAbsDef_18, CombinatoricsGraphNs460 B (polynomial_rings_eq_of_matrix_lem_166 β) :=
  ⟨_, PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 (j := 0) abs_lt_lem_418 le_rfl, _, submoduleAbsDef_18.factorial_pos, le_rfl, fun i j =>
    (PureShimuraBounds.K.CoreArithmeticNs186.norm_le_lem_130 submoduleAbsDef_18 _ (PureShimuraBounds.K.MatrixLinearNs2644.coeff_ne_zero_lem_18 (Rat.castHom ℂ) (h i j))).2.2.2.2.1⟩
theorem det_exists_lem_10 {submoduleAbsDef_18 : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18) {D : PolynomialRingsNs280} (h : PureShimuraBounds.ArtinGaloisNs2270.MatrixLinearNs466 D submoduleAbsDef_18) : ∃ B ≤ PureShimuraBounds.A 6 submoduleAbsDef_18, CombinatoricsGraphNs460 B (polynomial_rings_eq_of_matrix_lem_166 (matrix_linear_mem_lem_2370 D.L ℚ)⁻¹) := by
  refine ⟨_, (one_mul _).trans_le (PureShimuraBounds.ArtinGaloisNs2270.det_le_lem_40 abs_lt_lem_418 h), (combinatorics_graph_eq_lem_5430 ((matrix_linear_mem_lem_2370 D.L ℤ).det.sign • (matrix_linear_mem_lem_2370 D.L ℤ).adjugate)).core_arithmetic_eq_lem_300 (b := 1) (PureShimuraBounds.ArtinGaloisNs2270.det_lt_lem_6 D) ?_⟩
  have e : matrix_linear_mem_lem_2370 D.L ℂ * ((matrix_linear_mem_lem_2370 D.L ℤ).det.sign • (matrix_linear_mem_lem_2370 D.L ℤ).adjugate).map Int.cast = ((matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs : ℂ) • 1 := by
    refine (Matrix.map_mul (L := matrix_linear_mem_lem_2370 D.L ℤ) (f := Int.castRingHom ℂ)).symm.trans ?_
    rw [mul_smul_comm, mul_adjugate, smul_smul, Int.sign_mul_self_eq_natAbs]
    generalize (matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs = a
    ext i j
    rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  rw [Nat.cast_one, one_smul, ← Matrix.mul_one (polynomial_rings_eq_of_matrix_lem_166 _), ← mul_smul_comm, ← e, ← Matrix.mul_assoc, mul_eq_one_comm.1 (matrix_mem_lem_8 D),
    Matrix.one_mul]
theorem _root_.PureShimuraBounds.PolynomialRingsNs78.zmodZmodDef (ty : IsLinearRecurrenceLePred2) (lv : F.CanonicalHeights) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (val_fld_3436 : F.MatrixLinearNs2856) (val_fld_3346 : F.PolynomialRingsNs1912) (complex_analytic_eq_lem_634 : F.PolynomialRingsNs2336) (linear_recurrence_eq_lem_228 : PolynomialRingsNs2176) (m0 : MatrixLinearNs14) (k : K)
    (matrix_linear_le_lem_368 : IsMatrixLinearEqPred1664) (complex_analytic_eq_lem_166 : IsMatrixLinearExistsPred392) (pc : TensorLiouvilleNs122) (sp : IsMvpolyPolyExistsPred266) (t1 : PolynomialRingsNs120) (matrix_linear_lt_lem_352 : PolynomialRingsNs736) (S : WittSubspaceNs1120) : PureShimuraBounds.PolynomialRingsNs78.IsCardSumNePred2 S := fun D R₀ submoduleAbsDef_18 ι _ E α β 𝒰 matrix_linear_eq_lem_4104 lR ln lc a0 a2 => by
  have abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18 := matrix_linear_eq_lem_4104.trans lR
  have := ln.trans lR; have := lc.trans lR
  have m : ∀ j, PureShimuraBounds.A j R₀ ≤ PureShimuraBounds.A j submoduleAbsDef_18 := fun j => (ack_mono_right 6).iterate j lR
  have a1 := fun j => (a0 j).1.hom
  choose c₁ l1 wittMvpolyPolyDef_84 using fun j => finrank_exists_lem_20 abs_lt_lem_418 ty lv core_arithmetic_le_lem_6338 val_fld_3346 complex_analytic_eq_lem_634 t1 matrix_linear_lt_lem_352 (a0 j).1 lR fun W w => ((a0 j).2.2 W w).1
  choose c₂ sqrtNormIntegralDef u4 using fun p : ι × ι => artin_galois_exists_lem_492 (D := D) linear_recurrence_eq_lem_228 core_arithmetic_le_lem_6338 m0 k matrix_linear_le_lem_368 complex_analytic_eq_lem_166 pc fun W w => ((a0 p.1).2.2 W w).2 p.2
  choose c₃ core_arithmetic_le_lem_1308 h_lt_hyp_1872 using fun j => artin_galois_exists_lem_152 matrix_linear_eq_lem_4104 (a0 j).2.1
  choose c₄ core_arithmetic_le_lem_2090 h_eq_hyp_2792 using fun j => det_exists_lem_10 matrix_linear_eq_lem_4104 (a0 j).1.mvpoly_poly_tot_deg_le_lem_236.1.sz
  obtain ⟨n, _, hn⟩ : ∃ n ≤ PureShimuraBounds.A 65 submoduleAbsDef_18, ∀ j j', c₁ j + c₂ (j, j') + c₃ j + c₄ j + (E j).n ≤ n := ⟨_, le_rfl, fun j j' => by
    have := l1 j; have := (sqrtNormIntegralDef (j, j')).trans (PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 (j := 0) abs_lt_lem_418 (PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide)) le_rfl); have := (core_arithmetic_le_lem_1308 j).trans (m _); have := (core_arithmetic_le_lem_2090 j).trans (m _)
    have := (a0 j).1.mvpoly_poly_tot_deg_le_lem_236.1.sz.1.trans lR
    exact by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418⟩
  obtain ⟨e, _, mvpoly_poly_eq_lem_1986⟩ := PureShimuraBounds.PolynomialRingsNs78.core_arithmetic_exists_lem_1274 (f := fun Z => (Z ^ (n + 1)) ^ n + n) (b := PureShimuraBounds.A 70 submoduleAbsDef_18)
    (by repeat' first | exact .polynomial_rings_eq_lem_6 | exact .IsAbelianHeightsLePred24 _ | apply MatrixLinearNs1606.ArtinGaloisNs42.add | apply MatrixLinearNs1606.ArtinGaloisNs42.mul | apply MatrixLinearNs1606.ArtinGaloisNs42.pow) (by beta_reduce; exact by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418)
  obtain ⟨c, _, polynomial_rings_eq_lem_4406⟩ := PureShimuraBounds.PolynomialRingsNs78.core_arithmetic_exists_lem_1274 (f := fun Z => ((Z ^ e * (Z ^ e) ^ n) ^ Fintype.card ι * Z ^ e * ((Z ^ e * (Z ^ e) ^ n) ^ Fintype.card ι * 1) *
    (D.n * (2 * D.n) ^ 2) + 1) ^ D.n) (b := PureShimuraBounds.A 85 submoduleAbsDef_18)
    (by repeat' first | exact .polynomial_rings_eq_lem_6 | exact .IsAbelianHeightsLePred24 _ | apply MatrixLinearNs1606.ArtinGaloisNs42.add | apply MatrixLinearNs1606.ArtinGaloisNs42.mul | apply MatrixLinearNs1606.ArtinGaloisNs42.pow) (by beta_reduce; exact by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418)
  refine ⟨2 * (c * D.n), by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418, fun y k η U i h ex => ?_⟩
  have core_arithmetic_le_lem_5742 : (2 : ℝ) ≤ finrank ℚ k + η + 2 := le_add_of_nonneg_left (by have := h.1; positivity)
  obtain ⟨Z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38, matrix_linear_mem_lem_616⟩ : ∃ Z : ℕ, finrank ℚ k + η + 2 ≤ Z ∧ 2 ≤ Z ∧ Z ≤ (finrank ℚ k + η + 2) ^ 2 := by
    have := Nat.ceil_lt_add_one (zero_le_two.trans core_arithmetic_le_lem_5742)
    exact ⟨_, Nat.le_ceil _, Nat.cast_le.1 (core_arithmetic_le_lem_5742.trans (Nat.le_ceil _) :), by nlinarith⟩
  have z0 : 0 < Z := by omega
  have mvpolyPolySumDef_62 : ∀ U, MatrixLinearNs2246 D U y → MatrixLinearNs2886 D y U → ∃ N ≤ Z ^ c, D.SchemesCurvesNs30 U N := fun U ex m => by
    choose γ g1 g2 using fun j => wittMvpolyPolyDef_84 j y k η U Z (Z ^ (n + 1)) i h ex matrix_linear_mem_lem_1776 (Nat.pow_le_pow_right z0 (by have := hn j j; omega))
    have coreArithmeticDef_2204 : ∀ j, (¬ ∀ a ∈ U, (submoduleDef_162 (γ j) * α j) *ᵥ a = 0) → CoreArithmeticCalculusNs S U y (𝒰 j) (submoduleDef_162 (γ j) * α j) (Z ^ (n + 1)) := fun j d =>
      g2 j ((polynomial_rings_ne_of_card_lem core_arithmetic_le_lem_6338 val_fld_3436 val_fld_3346 sp (a1 j).1 m).resolve_right fun z => d fun a u => by rw [← mulVec_mulVec, z a u, mulVec_zero])
    have artin_galois_eq_lem_10278 : n ≤ Z ^ e := le_add_self.trans (mvpoly_poly_eq_lem_1986 Z matrix_linear_ne_zero_lem_38)
    refine (combinatorics_graph_exists_lem_358 ex.1.1 (artin_galois_eq_of_separable_lem ex.1.1 ((val_fld_3346 D U y).2 ex.1).2.1.ge) (Nat.succ_pos _) fun P p => (matrix_linear_prop_of_sum_lem_116 val_fld_3346 (n := n) (B := Z ^ e)
      (α := fun j => submoduleDef_162 (γ j) * α j) (β := fun j => β j * submoduleDef_162 (γ j)⁻¹) ex.1 (fun j => ⟨sum_mem_lem_286 (a1 j).1 ((lv _ 3).2 _
        (((lv _ 3).1 _).1 (g1 j)).1).2.2, ?_, (h_eq_hyp_2792 j).le (by have := hn j j; omega)⟩) (fun j => le_add_self.trans (hn j j))
      (by positivity) (fun a u => by simpa only [← mulVec_mulVec, core_arithmetic_eq_lem_376] using a2 U y ex m a u) (fun j j' e e' ψ d d' f f' p1 p2 =>
        (u4 (j, j') U y _ _ _ e e' ψ (matrix_linear_ne_zero_lem_38.trans (Nat.le_self_pow n.succ_ne_zero Z)) ex.1.1 (coreArithmeticDef_2204 j d) (coreArithmeticDef_2204 j' d') f f' p1 p2).le
          ((Nat.pow_le_pow_right (by positivity) (by have := hn j j'; omega)).trans (le_self_add.trans (mvpoly_poly_eq_lem_1986 Z matrix_linear_ne_zero_lem_38)))) p).le
        (Nat.le_succ _)).imp fun N u => ⟨u.1.trans (polynomial_rings_eq_lem_4406 Z matrix_linear_ne_zero_lem_38), u.2⟩
    rw [matrix_eq_lem_2202, show polynomial_rings_eq_of_matrix_lem_166 (submoduleDef_162 (γ j)⁻¹) = (γ j)⁻¹.1.map Int.cast from Matrix.ext fun _ _ => Rat.cast_intCast _]
    exact ((h_lt_hyp_1872 j).mul (combinatorics_graph_eq_lem_5430 _)).le (by have := hn j j; omega)
  obtain ⟨N, n1, polynomial_rings_not_lem_24⟩ : ∃ N ≤ (Z ^ c) ^ finrank ℚ U, D.SchemesCurvesNs30 U N := by
    induction U using WellFoundedLT.induction with | _ U ih =>
    by_cases d : U = ⊥
    · exact ⟨1, Nat.one_le_pow _ _ (by positivity), one_pos, fun a => ⟨0, mvpoly_poly_iff_lem_62 ▸ zero_mem U, fun x u => by
        rw [show x = 0 from d.le u, mulVec_zero, dotProduct_zero]⟩⟩
    obtain ⟨V, V', v1, v2, v3, rfl, primeSpectrumIdealPrimeDef_4⟩ := split core_arithmetic_le_lem_6338 val_fld_3436 val_fld_3346 ex.1 ex.2.1 d
    obtain ⟨N, n1, polynomial_rings_not_lem_24⟩ := mvpolyPolySumDef_62 V (sum_le_of_prime_lem_10 ex v1.1.1 le_sup_left) v1
    obtain ⟨N', convexMeasureDef_106, polynomial_rings_le_lem_1608⟩ := ih V' primeSpectrumIdealPrimeDef_4 (sum_le_of_prime_lem_10 ex v2 primeSpectrumIdealPrimeDef_4.le)
    exact ⟨N' * N, (Nat.mul_le_mul convexMeasureDef_106 n1).trans (Nat.pow_le_pow_right (i := _ + 1) (by positivity) (Submodule.finrank_lt_finrank_of_lt primeSpectrumIdealPrimeDef_4)),
      schemes_curves_prop_lem_1326 (combinatorics_graph_eq_lem_24 polynomial_rings_not_lem_24 polynomial_rings_le_lem_1608.1) (mul_comm N N' ▸ combinatorics_graph_eq_lem_24 polynomial_rings_le_lem_1608 polynomial_rings_not_lem_24.1) ((val_fld_3346 D V y).2 v1.1.1).2.1 v3⟩
  refine ⟨N, polynomial_rings_not_lem_24, le_trans ?_ ((pow_le_pow_left₀ Z.cast_nonneg matrix_linear_mem_lem_616 _).trans_eq (pow_mul _ _ _).symm)⟩
  exact_mod_cast n1.trans ((Nat.pow_le_pow_right (by positivity) (U.finrank_le.trans_eq (finrank_fin_fun ℚ))).trans_eq
    (pow_mul _ _ _).symm)
end PureShimura.PolynomialRingsNs606.R
