import Proofs.ArtinGalois.AArtinGaloisEq
import Proofs.ArtinGalois.TensorLiouvilleNs180NormExists66
import Proofs.MatrixLinear.PureShimuraCoreArithmeticEq
import Proofs.MatrixLinear.LMatrixLinearMemPart2

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs880.G
open Matrix Complex Polynomial Finset PureShimura.L PureShimura.TensorLiouvilleNs180
open PolynomialRingsNs1684 (ArtinGaloisNs2550 matrixMatrixDef_106 Eqv)
open CoreArithmeticNs1734 (LinearRecurrenceNs158 LinearRecurrenceNs20)
open CoreArithmeticNs3762 (coeff_deg_sum_mem_lem)
open Top (CoreArithmeticNs2402)

def IsPrimeExistsPred214 (S : WittSubspaceNs1120) : Prop := ∀ D, Top.IsMvpolyPolyMvpolyExistsPred18 D → ∀ 𝔱 x, LinearRecurrenceNs158 D 𝔱 x → ∃ (k : CoreArithmeticNs2402) (N : ℕ), FiniteDimensional ℚ k ∧ 0 < N ∧
  ∀ (p : ℕ) [Fact p.Prime] (u : CoreArithmeticNs3786 p), ¬ p ∣ N → One u.v k → ∀ σ ∈ u.G ∅, ∀ (z : ℤ_[p]ˣ) (a : CoreArithmeticNs1920 D.n ℤ_[p]), IsPolynomialRingsEqPred1472 σ z →
    MatrixLinearNs2044 (S.C D) σ x x a → (matrix_linear_prop_lem_28 a).map u.j = 1 + ((u.j z.1.1)⁻¹ - 1) • D.mvpoly_poly_coeff_ne_zero_lem x + (u.j z.1.1 - 1) • D.pm x

variable {n : ℕ} {δ : CoreArithmeticNs1920 n ℚ} {b : ℂ} {z : IsPolynomialRingsEqPred490 n ℂ}
theorem matrix_eq_lem_848 (P : ℚ[X]) : coeff_deg_sum_mem_lem (aeval δ P) = aeval (coeff_deg_sum_mem_lem δ) (P.map (algebraMap ℚ ℂ)) :=
  ((aeval_map_algebraMap ℂ _ _).trans (aeval_algHom_apply (Algebra.ofId ℚ ℂ).mapMatrix δ P)).symm
theorem ev (h : coeff_deg_sum_mem_lem δ *ᵥ z = b • z) (P : ℚ[X]) : coeff_deg_sum_mem_lem (aeval δ P) *ᵥ z = aeval b P • z := by rw [matrix_eq_lem_848, poly_matrix_abs_eq_lem h, eval_map_algebraMap]
theorem matrix_iff_lem_34 : coeff_deg_sum_mem_lem (0 : CoreArithmeticNs1920 n ℚ) = 0 := Matrix.map_zero _ Rat.cast_zero
theorem artin_galois_iff_lem_382 : b ∈ IsMvpolyPolyCoeffNeZeroPred δ ↔ ∃ z ≠ 0, coeff_deg_sum_mem_lem δ *ᵥ z = b • z := ⟨fun h => by
  obtain ⟨z, z0, e⟩ := exists_mulVec_eq_zero_iff.2 ((eval_charpoly (coeff_deg_sum_mem_lem δ) b).symm.trans
    ((congrArg (Polynomial.eval b) (charpoly_map δ (algebraMap ℚ ℂ))).trans ((eval_map_algebraMap _ b).trans
      (aeval_eq_zero_of_dvd_aeval_eq_zero (minpoly_dvd_charpoly δ) (mem_rootSet.1 h).2))))
  exact ⟨z, z0, by rw [sub_mulVec, sub_eq_zero] at e; rw [← e]; exact _root_.funext fun i => by simp [mulVec_diagonal]⟩,
  fun ⟨z, z0, e⟩ => mem_rootSet.2 ⟨minpoly.ne_zero_of_finite ℚ δ, (smul_eq_zero.1 ((ev e _).symm.trans (by
    rw [minpoly.aeval, matrix_iff_lem_34, zero_mulVec]))).resolve_right z0⟩⟩
theorem artin_galois_le_lem_2858 {p : ℕ} {v : ArtinGaloisNs2550 p} {A : CoreArithmeticNs1920 n ℂ} {r s : ℝ} (h : ∀ i j, v.ν (A i j) ≤ r) (k : ∀ i, v.ν (z i) ≤ s) (i : Fin n) :
    v.ν ((A *ᵥ z) i) ≤ r * s :=
  have abelianHeightsDef_526 := (v.ν.nonneg _).trans (h i i)
  sum_induction (s := univ) _ (fun x => v.ν x ≤ r * s) (fun _ _ a b => (v.sum_le_lem_288 _ _).trans (max_le a b))
    (v.ν.map_zero.trans_le (mul_nonneg abelianHeightsDef_526 ((v.ν.nonneg _).trans (k i)))) fun c _ =>
      (map_mul _ _ _).trans_le (mul_le_mul (h i c) (k c) (v.ν.nonneg _) abelianHeightsDef_526)

theorem artin_galois_eq_lem_562 (matrix_linear_lt_lem_352 : MatrixLinearNs806.PolynomialRingsNs736) (sep : IsPolyCoeffNatDegNeZeroPred8) (artinGaloisDef_260 : IsDetSeparableNormNeZeroPred2) (fin : IsMvpolyPolyMatrixEventuallyPred) (good : IsAbelianHeightsLtPred4) (S : WittSubspaceNs1120) (ord : IsContNormAbsExistsPred S) : IsPrimeExistsPred214 S :=
    fun D IsCoreArithmeticExistsPred526 𝔱 x mt => by
  obtain ⟨k₁, _, ord⟩ := ord D IsCoreArithmeticExistsPred526
  obtain ⟨δ, sp, matrix_linear_eq_of_mvpoly_poly_lem_274, P, hP⟩ := sep D 𝔱 x mt
  obtain ⟨N, MatrixLinearNs996, ord⟩ := ord 𝔱 x δ mt sp
  have le : D.submoduleDef_14 x ≤ 𝔱 := sInf_le mt.1.2
  obtain ⟨k₀, h₀, -⟩ := (good D (S.C D)).2 x ⟨mt.1.1, Submodule.span_eq_bot.2 (by
    rintro _ ⟨a, ha, b, hb, rfl⟩; exact (mt.2 b).1 (le hb) a (le ha))⟩
  have := h₀.2.1
  have := (artin_galois_ne_zero_lem_834 δ).to_subtype
  have := IntermediateField.finiteDimensional_adjoin (K := ℚ) (S := IsMvpolyPolyCoeffNeZeroPred δ) fun b h => IsAlgebraic.isIntegral ⟨_, mem_rootSet.1 h⟩
  obtain ⟨k, _, core_arithmetic_prop_lem_2620, l⟩ : ∃ k : CoreArithmeticNs2402, FiniteDimensional ℚ k ∧ (S.C D).ArtinGaloisNs846 k x ∧ k₁ ⊔ IntermediateField.adjoin ℚ (IsMvpolyPolyCoeffNeZeroPred δ) ≤ k :=
    ⟨k₀ ⊔ _, inferInstance, ⟨h₀.1, inferInstance, le_sup_left (a := k₀) h₀.2.2.1, fun i j => le_sup_left (a := k₀) (h₀.2.2.2 i j)⟩,
      le_sup_right⟩
  choose! u mk using (matrix_linear_lt_lem_352 D _ k x core_arithmetic_prop_lem_2620).2.1
  have nm : ∀ ψ, LinearRecurrenceNs20 D 𝔱 ψ → ∀ b ∈ IsMvpolyPolyCoeffNeZeroPred ψ, ‖b‖ = 1 := fun ψ h => (artinGaloisDef_260 D x mt.1.1 ψ h.1.1 h.2.1 (submodule_iff_lem_198 (W := LinearMap.eqLocus
    (submoduleMatrixMatrixDef_2 ψ).mulVecLin LinearMap.id).2 (fun a m => (matrix_eq_lem_1592 ψ a).trans (congrArg matrix_linear_prop_of_prime_lem_26 (h.2.2 a m))) mt.1.2.2)).2.2.1
  have eA : ∀ {z b}, coeff_deg_sum_mem_lem δ *ᵥ z = b • z → D.artinGaloisDef_152 x *ᵥ z = P.eval b • z := fun h => hP ▸ poly_matrix_abs_eq_lem h P
  have : ∀ b, ∃ w : ℤ, (w = 0 ∨ w = 1 ∨ w = -1) ∧ (b ∈ IsMvpolyPolyCoeffNeZeroPred δ → P.eval b = -I * w) := fun b => by
    by_cases m : b ∈ IsMvpolyPolyCoeffNeZeroPred δ; swap
    · exact ⟨0, .inl rfl, fun x => (m x).elim⟩
    obtain ⟨z, z0, e⟩ := artin_galois_iff_lem_382.1 m
    have c := congrArg (· *ᵥ z) (show D.artinGaloisDef_152 x ^ 3 = -D.artinGaloisDef_152 x from matrix_linear_eq_lem_2648 (WittSubspaceNs26.matrix_mem_lem_114 mt.1.1))
    simp only [pow_three, ← mulVec_mulVec, eA e, mulVec_smul, neg_mulVec, smul_smul, ← neg_smul] at c
    replace c := smul_left_injective ℂ z0 c
    rcases mul_eq_zero.1 (show P.eval b * ((P.eval b + I) * (P.eval b - I)) = 0 by
      linear_combination c - P.eval b * I_mul_I) with h | h
    · exact ⟨0, .inl rfl, fun _ => by simp [h]⟩
    rcases mul_eq_zero.1 h with h | h
    · exact ⟨1, .inr (.inl rfl), fun _ => by simp [eq_neg_of_add_eq_zero_left h]⟩
    · exact ⟨-1, .inr (.inr rfl), fun _ => by simp [sub_eq_zero.1 h]⟩
  choose wt complexAnalyticDef_128 hw using this
  have cg := fun M m => (fin D _ k x core_arithmetic_prop_lem_2620 M m).1
  have mu : ∀ M, 0 < M → ∀ σ σ', ConvexMeasureConeNs2 k σ → ConvexMeasureConeNs2 k σ' → MatrixLinearNs774 M (u (σ * σ') M) (u σ M * u σ' M) := fun M m σ σ' h h' =>
    cg M m _ _ _ (mk _ ((abs_exists_lem k).mul_mem h h')) ((S.C D).mul _ _ _ _ _ _ _ (mk _ h') (mk _ h))
  obtain ⟨N', WittSubspaceWeightNs10, H⟩ := artin_galois_prop_of_norm_lem_16 (δ := δ) (wt := wt) (k := k) (u := u) MatrixLinearNs996 (fun b m => ⟨l (le_sup_right (a := k₁)
      (IntermediateField.subset_adjoin _ _ m)), nm δ sp.1 b m, by
      obtain ⟨z, z0, e⟩ := artin_galois_iff_lem_382.1 m
      have st : ∀ (A : CoreArithmeticNs1920 D.n ℝ) (c : ℂ), A.map ofReal *ᵥ z = c • z → A.map ofReal *ᵥ star z = star c • star z := fun A c h => by
        rw [← star_smul, ← h]; exact _root_.funext fun i => by simp [mulVec, dotProduct]
      have e1 := (eA (st (submoduleMatrixMatrixDef_2 δ) b e)).symm.trans ((congrArg (· *ᵥ star z) (matrix_eq_lem_400 x)).trans (st _ _ ((congrArg (· *ᵥ z) (matrix_eq_lem_400 x)).symm.trans (eA e))))
      replace e1 := smul_left_injective ℂ (star_ne_zero.2 z0) e1
      rw [show star b = b⁻¹ from (Complex.inv_eq_conj (nm δ sp.1 b m)).symm, hw b m, hw _ (matrix_eq_lem_866 (P := 0) m (nm δ sp.1 b m)).1] at e1
      exact Int.cast_injective (α := ℂ) (mul_left_cancel₀ (neg_ne_zero.2 I_ne_zero) (e1.trans (by simp)))⟩)
    (fun σ h => ((S.C D).wf _ _ _ _ (mk σ h)).2.2.1) (fun M m => ⟨mu M m, (fin D _ k x core_arithmetic_prop_lem_2620 M m).2.imp fun E h =>
      ⟨h.1, fun σ a b => h.2 σ _ b (mk σ a)⟩⟩) fun q w nd o => by
      obtain ⟨ψ, i, e, s⟩ := ord q w _ nd (o.mono l) (mk _ o.polynomial_rings_exists_lem)
      obtain ⟨Q, rfl⟩ := matrix_linear_eq_of_mvpoly_poly_lem_274 ψ i
      refine ⟨Q, fun b m => ?_, e⟩
      obtain ⟨z, z0, h⟩ := artin_galois_iff_lem_382.1 m
      exact ⟨nm _ i _ (artin_galois_iff_lem_382.2 ⟨z, z0, ev h Q⟩), s z _ _ z0 (by
        rw [matrix_linear_eq_zero_lem_1314, smul_mulVec, show ad D.L ℂ (mvpoly_poly_eq_lem_10 x) *ᵥ z = _ from eA h, hw b m, smul_smul, ← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul]) (ev h Q)⟩
  refine ⟨k, N', ‹_›, WittSubspaceWeightNs10, fun p _ U nd o σ g ζ a ch ⟨w, submodule_eq_lem_196, ha⟩ => ?_⟩
  obtain ⟨l, H⟩ := H p U.v nd o
  have val_fld_2306 : ConvexMeasureConeNs2 k σ := fun c m => A.artin_galois_eq_lem_2448 U.v g.1 (o.2 c m)
  refine linear_recurrence_eq_of_separable_lem sp.2.2.1.map ((matrix_eq_lem_848 _).symm.trans (by rw [minpoly.aeval, matrix_iff_lem_34])) fun b z h _ => ?_
  rcases eq_or_ne z 0 with rfl | z0
  · rw [mulVec_zero, mulVec_zero]
  have m := artin_galois_iff_lem_382.2 ⟨z, z0, h⟩
  refine Eq.trans (b := U.j ζ.1.1 ^ wt b • z) ?_ (by
    have e := eA h
    simp only [PolynomialRingsNs280.mvpoly_poly_coeff_ne_zero_lem, PolynomialRingsNs280.pm, add_mulVec, sub_mulVec, neg_mulVec, smul_mulVec, one_mulVec, pow_two, ← mulVec_mulVec, e, mulVec_smul,
      hw b m, smul_smul]
    rcases complexAnalyticDef_128 b with t | t | t <;> simp only [t, zpow_zero, zpow_one, _root_.zpow_neg, Int.cast_zero, Int.cast_one, Int.cast_neg,
      mul_neg, neg_mul, mul_one, mul_zero, neg_neg, I_mul_I] <;> module)
  obtain ⟨c, i, c1, matrix_linear_mem_lem_1776⟩ := deriv_val_exists_of_mvpoly_poly_lem U.v z0
  refine smul_right_injective _ (left_ne_zero_of_mul_eq_one c1) ?_
  replace h : coeff_deg_sum_mem_lem δ *ᵥ (c • z) = b • c • z := by rw [mulVec_smul, h, smul_comm]
  simp only [← mulVec_smul, smul_comm c]
  generalize c • z = z at h matrix_linear_mem_lem_1776
  refine _root_.funext fun i => sub_eq_zero.1 (U.v.ν.eq_zero.1 ((U.v.ν.nonneg _).eq_of_not_lt' fun t => ?_))
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := exists_pow_lt_of_lt_one t (val_le_of_mvpoly_poly_lem U.v)
  refine matrix_eq_zero_lem_168.not_ge (le_trans ?_ (pow_le_pow_of_le_one (U.v.ν.nonneg _) (val_le_of_mvpoly_poly_lem U.v).le J.le_succ))
  have M0 := pow_pos U.v.hp.1.pos (J + 1)
  have r1 : U.v.ν p ^ (J + 1) < 1 := pow_lt_one₀ (U.v.ν.nonneg _) (val_le_of_mvpoly_poly_lem _) J.succ_ne_zero
  let κ := U.j.comp PadicInt.Coe.ringHom
  have val_iff_lem_160 : ∀ {y : ℤ_[p]}, (p : ℤ_[p]) ^ (J + 1) ∣ y → U.v.ν (κ y) ≤ U.v.ν p ^ (J + 1) := by
    rintro _ ⟨y, rfl⟩
    rw [map_mul, map_pow, map_natCast, map_mul, map_pow]
    exact mul_le_of_le_one_right (by positivity) ((U.hj _).2.trans_le y.2)
  have mvpoly_poly_tot_deg_le_lem_236 : ∀ {A B : CoreArithmeticNs1920 D.n ℤ}, MatrixLinearNs774 (p ^ (J + 1)) A B → ∀ i j, U.v.ν ((A.map Int.cast - B.map Int.cast : CoreArithmeticNs1920 D.n ℂ) i j) ≤ U.v.ν p ^ (J + 1) :=
    fun {A B} h i j => by simpa using val_iff_lem_160 (y := ((A - B) i j : ℤ)) (by simpa using map_dvd (Int.castRingHom ℤ_[p]) (h i j))
  have ap : ∀ y : ℤ_[p]ˣ, U.v.ν (κ y ^ wt b) = 1 ∧ U.v.ν ((y.1.appr (J + 1) : ℂ) ^ wt b / κ y ^ wt b - 1) ≤ U.v.ν p ^ (J + 1) := fun y => by
    have core_arithmetic_le_lem_1694 : U.v.ν (κ y) = 1 := (U.hj _).2.trans (PadicInt.norm_units y)
    refine ⟨by rw [map_zpow₀, core_arithmetic_le_lem_1694, _root_.one_zpow], div_zpow _ (κ y) _ ▸ abs_le_lem_938 r1 ?_ _⟩
    rw [div_sub_one (U.v.ν.ne_zero_iff.1 (core_arithmetic_le_lem_1694.trans_ne one_ne_zero)), map_div₀, core_arithmetic_le_lem_1694, div_one, U.v.ν.map_sub, ← map_natCast κ, ← map_sub]
    exact val_iff_lem_160 (Ideal.mem_span_singleton.1 (PadicInt.appr_spec _ _))
  obtain ⟨l1, H1⟩ := H U.v.σ J _ o.polynomial_rings_exists_lem ⟨one_pos, fun y _ h => (pow_one p).symm ▸ (U.v.fr y).2 h⟩ (A.artin_galois_eq_lem_6458 _ _) b m
  obtain ⟨-, H2⟩ := H (σ * U.v.σ) J (ζ.1.appr (J + 1) * (A.polynomial_rings_prop_of_mvpoly_poly_lem_412 p U.v.σ).1.appr (J + 1)) ((abs_exists_lem k).mul_mem val_fld_2306 o.polynomial_rings_exists_lem)
    ⟨one_pos, fun y _ h => by
      obtain ⟨c, m, e⟩ := U.polynomial_rings_eq_zero_of_inj_lem_4.2 _ ((U.v.fr y).1.trans_le h)
      have := Top.ArtinGaloisNs3056.artin_galois_lt_lem_38 U.v.sum_le_lem_288 (Top.ArtinGaloisNs3056.artin_galois_le_lem_652 U.v.sum_le_lem_288 ((g.1 _).trans_lt e) e) ((U.v.fr y).2 h)
      rwa [map_sub σ, g.2.1 c m, sub_sub_sub_cancel_right, sub_add_sub_cancel, ← congrArg (y ^ ·) (pow_one p)] at this⟩
    (fun y h => (congrArg σ (A.artin_galois_eq_lem_6458 _ _ y h)).trans (by rw [map_pow, ch _ y h, pow_mul])) b m
  obtain ⟨a1, a2⟩ := ap (A.polynomial_rings_prop_of_mvpoly_poly_lem_412 p U.v.σ)
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := ap ζ
  replace a2 := Top.ArtinGaloisNs3056.det_ne_zero_lem U.v.sum_le_lem_288 (a2.trans_lt r1)
  rw [add_sub_cancel, map_div₀, a1, div_one] at a2
  rw [div_sub_one (U.v.ν.ne_zero_iff.1 (mvpoly_poly_eq_lem_1986.trans_ne one_ne_zero)), map_div₀, mvpoly_poly_eq_lem_1986, div_one] at polynomial_rings_eq_lem_4406
  have un : ∀ y, U.v.ν (l b * ((A.polynomial_rings_prop_of_mvpoly_poly_lem_412 p U.v.σ).1.appr (J + 1) : ℂ) ^ wt b * y) = U.v.ν y := fun y => by
    rw [map_mul, map_mul, l1, a2, one_mul, one_mul]
  have ad : ∀ {y y'}, U.v.ν y ≤ U.v.ν p ^ (J + 1) → U.v.ν y' ≤ U.v.ν p ^ (J + 1) → U.v.ν (y + y') ≤ U.v.ν p ^ (J + 1) :=
    fun a b => (U.v.sum_le_lem_288 _ _).trans (max_le a b)
  have s1 := (un _).trans_le ((artin_galois_le_lem_2858 (A := (matrix_linear_prop_lem_28 a).map U.j - (w _).map Int.cast) (fun i j => (congrArg U.v.ν ((map_sub κ _ _).trans
    (congrArg (_ - ·) (map_intCast κ _)))).symm.trans_le (val_iff_lem_160 (ha _ i j))) matrix_linear_mem_lem_1776 i).trans_eq (mul_one _))
  have s2 := (un _).trans_le ((artin_galois_le_lem_2858 (mvpoly_poly_tot_deg_le_lem_236 (cg _ M0 _ _ _ submodule_eq_lem_196 (mk σ val_fld_2306))) matrix_linear_mem_lem_1776 i).trans_eq (mul_one _))
  have witt_subspace_eq_lem_2272 := (artin_galois_le_lem_2858 (A := (u σ (p ^ (J + 1))).map Int.cast) (fun _ _ => Top.ArtinGaloisNs3056.abelian_heights_eq_zero_lem_6 U.v.sum_le_lem_288 _) (H1 z h matrix_linear_mem_lem_1776) i).trans_eq (one_mul _)
  have witt_subspace_eq_lem_3180 := (artin_galois_le_lem_2858 (mvpoly_poly_tot_deg_le_lem_236 (mu _ M0 _ _ val_fld_2306 o.polynomial_rings_exists_lem)) matrix_linear_mem_lem_1776 i).trans_eq (mul_one _)
  have witt_subspace_le_lem_560 := (un _).trans_le (((map_mul _ _ (z i)).trans_le (mul_le_of_le_one_right (U.v.ν.nonneg _) (matrix_linear_mem_lem_1776 i))).trans polynomial_rings_eq_lem_4406)
  refine (un _).symm.trans_le ((congrArg U.v.ν ?_).trans_le (ad (ad (Top.ArtinGaloisNs3056.matrix_linear_eq_lem_142 U.v.sum_le_lem_288 (Top.ArtinGaloisNs3056.matrix_linear_eq_lem_142 U.v.sum_le_lem_288 (ad s1 s2) witt_subspace_eq_lem_2272) witt_subspace_eq_lem_3180)
    (H2 z h matrix_linear_mem_lem_1776 i)) witt_subspace_le_lem_560))
  rw [show (u σ _ * u U.v.σ _).map (Int.cast : ℤ → ℂ) = _ * _ from Matrix.map_mul (f := Int.castRingHom ℂ)]
  simp only [sub_mulVec, mulVec_sub, mulVec_smul, ← mulVec_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_mul, mul_zpow,
    Int.coe_castRingHom]
  change _ * (_ - κ ζ ^ wt b * _) = _
  ring

end PureShimura.ArtinGaloisNs880.G
