import Proofs.AbelianHeights.MatrixLinearNs1842AbelianHeightsMem
import Proofs.CoreArithmetic.LFinrankExistsPred138

set_option autoImplicit false
noncomputable section
namespace ArtinGaloisNs298.L
open Matrix Complex MatrixLinearNs2372 OptimalSubvarieties OptimalSubvarieties.MatrixLinearNs1698
open OptimalSubvarieties.MatrixLinearNs1842 (AlgClosureLoc10 ht IsMvpolyPolyCoeffNeZeroPred PolynomialRingsNs1702 MatrixLinearNs1586 CardStruct combinatorics_graph_mem_lem_360 injDef_100 CombinatoricsGraphNs978)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
def IsAbelianHeightsExistsPred122 : Prop := IsWittSubspaceEqPred1076 7 fun g r _ 𝔲 D R => ∀ p ∈ absDef_574 g r, ∀ d (t : ℝ), ArtinGaloisNs1916 (IsMvpolyPolyCoeffNeZeroPred (D.θ p)) d t →
  ∃ N : ℕ, (N : ℝ) ≤ (d + t + 2) ^ CoreArithmeticNs1418.E 45 R ∧ ∃ T ∈ OptimalSubvarieties.submoduleAbsDef (subsetEqualIndicator g 𝔲) p, OptimalSubvarieties.MatrixLinearNs466 (subsetEqualIndicator g 𝔲 ⊔ combinatorics_graph_mem_lem_360 ⊥ T) N
theorem abelian_heights_le_lem_768 (G : PolynomialRingsStruct232) (l : coreArithmeticDef_1042) (b : IsFinrankExistsPred178) (X : MatrixLinearNs748.Ext) (h0 : CardStruct) (artinGaloisDef_1108 : IsWittSubspaceEqPred1046) (lc : IsFinrankExistsPred138) : IsAbelianHeightsExistsPred122 := by
  classical
  intro g M lv r 𝔲 D R ⟨scheme_eq_lem_284, hn, hα, sp⟩
  have hM : M ≤ R := (CoreArithmeticNs1418.core_arithmetic_le_lem_4468 95 M).trans scheme_eq_lem_284.1
  have hR : CoreArithmeticNs1418.ContainsSpecialLinear R := le_trans (Nat.le_add_left _ g) ((CoreArithmeticNs1418.core_arithmetic_le_lem_4468 7 _).trans ((Nat.self_le_factorial _).trans
    ((Nat.le_of_dvd lv.1 lv.2).trans hM)))
  have hg : g ≤ R := (Nat.le_add_right g r).trans scheme_eq_lem_284.2
  have hr : r ≤ R := (Nat.le_add_left r g).trans scheme_eq_lem_284.2
  have ArtinGaloisNs1956 : 1 ≤ R := le_trans (by norm_num) hR
  obtain ⟨_, mvpoly_poly_le_of_submodule_lem⟩ := MatrixLinearNs1842.artin_galois_exists_lem_154 G l b
    (artinGaloisDef_1108 g M ⟨lv.1, (Nat.factorial_dvd_factorial (CoreArithmeticNs1418.core_arithmetic_le_lem_5820 (by norm_num) _)).trans lv.2⟩).good D
  obtain ⟨e, be, matrix_linear_eq_lem_11546⟩ := ArtinGaloisNs1838.matrix_linear_eq_lem_9410 (Fin D.n) R hR (by rwa [Fintype.card_fin])
  replace lc := lc g M lv r R scheme_eq_lem_284
  have h_le_hyp_9428 := le_refl R
  have card_ne_zero_lem_14 := le_refl (CoreArithmeticNs1418.E 40 R)
  obtain ⟨B, eB⟩ : ∃ B, (R + 2) ^ e = B := ⟨_, rfl⟩
  obtain ⟨C, polynomialRingsDef_244⟩ : ∃ C, (B + 8 * M ^ 2) ^ Fintype.card (Option (tensorLiouvilleDef_74 g r M)) +
    Fintype.card (tensorLiouvilleDef_74 g r M × tensorLiouvilleDef_74 g r M) * (2 * (D.n * B)) + 1 = C := ⟨_, rfl⟩
  obtain ⟨c, complexAnalyticDef_134, hc⟩ := ((((CoreArithmeticNs3538.const C).mul CoreArithmeticNs3538.polynomial_rings_eq_lem_6).pow (CoreArithmeticNs1418.E 40 R)).add (CoreArithmeticNs3538.const R)).core_arithmetic_eq_zero_lem_8 (c' := CoreArithmeticNs1418.E 45 R) (by
    rw [← polynomialRingsDef_244, ← eB]; exact (CoreArithmeticNs1418.matrix_linear_eq_lem_192 (k := 44) hR (by repeat' first | (apply CoreArithmeticNs1418.Le.submoduleDef_8; with_reducible assumption) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_18; with_reducible assumption; decide) | (apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_126; decide) | (with_reducible first | apply CoreArithmeticNs1418.Le.add | apply CoreArithmeticNs1418.Le.mul | apply CoreArithmeticNs1418.Le.pow | apply CoreArithmeticNs1418.Le.core_arithmetic_eq_lem_178 | apply CoreArithmeticNs1418.Le.card_eq_lem_414 | apply CoreArithmeticNs1418.Le.card_prop_lem_18 | apply CoreArithmeticNs1418.Le.card_prop_lem_76 | apply CoreArithmeticNs1418.Le.card_prop_lem_96 | apply CoreArithmeticNs1418.Le.card_prop_lem_46 | apply CoreArithmeticNs1418.Le.card_prop_lem_34))))
  have M0 := lv.1
  generalize CoreArithmeticNs1418.E 40 R = c₁ at lc hc
  generalize CoreArithmeticNs1418.E 45 R = c₂ at complexAnalyticDef_134
  clear card_ne_zero_lem_14 be hR scheme_eq_lem_284 lv
  rintro p pm d t ⟨k, _, y, hd, hy, hh⟩
  obtain ⟨T, CombinatoricsGraphNs618, ⟨s, cc, hs, x0, x1⟩, -⟩ := mvpoly_poly_le_of_submodule_lem p pm
  clear mvpoly_poly_le_of_submodule_lem
  obtain ⟨i₀, n₀⟩ := Function.ne_iff.1 (D.model.ne T CombinatoricsGraphNs618.1)
  have t0 := (log_height_le_lem_88 y).trans hh
  obtain ⟨u, hu⟩ : ∃ u : tensorLiouvilleDef_74 g r M → ℂ, ∀ k, OptimalSubvarieties.co M T k = OptimalSubvarieties.co M T (none, cc none) * u k :=
    ⟨_, fun k => (mul_div_cancel₀ _ x0).symm⟩
  have u1 : ∀ k, OptimalSubvarieties.co M T k = OptimalSubvarieties.co M T (none, cc none) → u k = 1 := fun k w =>
    mul_left_cancel₀ x0 ((hu k).symm.trans (w.trans (mul_one _).symm))
  have mvpolyPolyDef_720 : ∀ i, OptimalSubvarieties.prod_eq_lem_2 D.α (OptimalSubvarieties.co M T) i = OptimalSubvarieties.co M T (none, cc none) ^ (D.α i₀).degree * ∏ k', u k' ^ D.α i k' := fun i => by
    rw [OptimalSubvarieties.prod_eq_lem_2, Finsupp.prod_fintype _ _ fun _ => pow_zero _, (D.hom i₀ i).1, Finsupp.degree_eq_sum,
      ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun k' _ => by rw [← mul_pow, ← hu]
  have ry : ∀ i, (∏ k', u k' ^ D.α i k') / ∏ k', u k' ^ D.α i₀ k' = y (i, i₀) := fun i => by
    rw [hy, TensorLiouvilleNs16.θ, ← MatrixLinearNs1698.artin_galois_eq_lem_1958 ((D.sep p pm T CombinatoricsGraphNs618.1).2 ⟨1, one_mem _, T, CombinatoricsGraphNs618, (OptimalSubvarieties.core_arithmetic_eq_lem_248 T).symm⟩), IsMvpolyPolyCoeffNeZeroPred, mvpolyPolyDef_720, mvpolyPolyDef_720,
      mul_div_mul_left _ _ (pow_ne_zero _ x0)]
  have key : ∀ j, ∃ q : ℕ, 0 < q ∧ q ≤ B ∧ u j ^ (q : ℤ) ∈ k ∧ IsAbsMvpolyPolyEqZeroPred (u j ^ (q : ℤ)) ≤ D.n * B * t := fun j => by
    by_cases z : u j = 0
    · refine ⟨1, one_pos, eB ▸ Nat.one_le_pow _ _ (by omega), by simp [z], ?_⟩
      have := log_height_finrank_le_lem_48 h0 k 0
      simp only [ZeroMemClass.coe_zero, Height.logHeight₁_zero, zero_div] at this
      rw [z, Nat.cast_one, zpow_one, this]
      positivity
    obtain ⟨q₀, β, β', q0, abs_exists_lem_148, hβ⟩ := abelian_heights_exists_of_bij_lem hs cc j
    obtain ⟨γ, f, matrixLinearDef_936, hf⟩ := D.gen T CombinatoricsGraphNs618.1 {β, β'} (by
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      exact ⟨⟨⟨rfl, fun _ _ => rfl⟩, abs_exists_lem_148⟩, ⟨abs_exists_lem_148.1.symm, fun S x => (abs_exists_lem_148.2 S x).symm⟩, rfl, fun _ _ => rfl⟩)
    obtain ⟨j₁, e₁⟩ := hf β (Finset.mem_insert_self _ _)
    obtain ⟨j₂, e₂⟩ := hf β' (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    obtain ⟨q, w, a1, a2, a3, polynomial_rings_le_lem_1128⟩ := abelian_heights_prop_of_abs_sum_lem (B := B) (fun ι A a x => by rw [← eB]; exact_mod_cast (matrix_linear_eq_lem_11546 ι R A a x).2) ArtinGaloisNs1956
      (a := fun i k => D.α i k) (fun i k => (Finsupp.le_degree k _).trans (hα i)) z (right_ne_zero_of_mul (mvpolyPolyDef_720 i₀ ▸ n₀)) q0
      (γ := γ) (fun k' x => by_contra fun v => matrixLinearDef_936 k' (Finsupp.mem_support_iff.2 v) (by rw [hu, x, mul_zero]))
      (j := j₁) (j' := j₂) fun k' x => by
        obtain ⟨v₁, v₂⟩ := hβ k' (fun v => x (u1 _ (v ▸ rfl))) fun m hm v => x (u1 _ (v ▸ x1 m hm))
        rw [← Finsupp.finset_sum_apply, ← Finsupp.finset_sum_apply, ← e₁, ← e₂, Finsupp.add_apply, Finsupp.add_apply, v₁, v₂,
          zero_add]
        exact ⟨rfl, rfl⟩
    simp only [ry] at polynomial_rings_le_lem_1128
    refine ⟨q, a1, a2, polynomial_rings_le_lem_1128 ▸ prod_mem fun i _ => zpow_mem (y _).2 _, ?_⟩
    rw [polynomial_rings_le_lem_1128]
    refine (sum_prod_le_lem_48 h0 k _ fun i => zpow_mem (y _).2 _).trans ((Finset.sum_le_card_nsmul _ _ (B * t) fun i _ => ?_).trans
      (by simp [mul_assoc]))
    rw [log_height_ne_zero_lem_6 h0 k (y _).2]
    exact mul_le_mul (Nat.cast_le.2 (a3 i)) ((combinatorics_graph_le_lem_2938 h0 y _).trans hh) (log_height_le_lem_66 h0 k (y _).2) (Nat.cast_nonneg B)
  obtain ⟨K, _, le, abelianHeightsDef_568, injDef_44⟩ := finrank_card_le_lem_38 k (x := fun o : Option (tensorLiouvilleDef_74 g r M) => o.elim (MatrixLinearNs1842.hasDerivDef_8 M) u) (B := B + 8 * M ^ 2) (by
    rintro (_ | j)
    · exact ⟨8 * M ^ 2, by positivity, Nat.le_add_left _ _, by
        rw [zpow_natCast]; exact (ComplexAnalyticNs108.ArtinGaloisNs1548.abelian_heights_ne_zero_lem_20 M0).1.symm ▸ one_mem k⟩
    · exact (key j).imp fun q x => ⟨x.1, x.2.1.trans (Nat.le_add_right _ _), x.2.2.1⟩)
  have := sum_exists_of_lin_indep_lem K
  have hU : ∀ j, IsAbsMvpolyPolyEqZeroPred (u j) ≤ D.n * B * t := fun j => (key j).elim fun q x =>
    (polynomial_rings_prop_of_mvpoly_poly_lem_1076 h0 K (injDef_44 (some j)) (Int.natCast_ne_zero.2 x.1.ne')).trans x.2.2.2
  obtain ⟨N, sz, hN⟩ := lc T K (fun i => ⟨u i.1 * u i.2 ^ (-1 : ℤ), mul_mem (injDef_44 (some _)) (zpow_mem (injDef_44 (some _)) _)⟩)
    ⟨CombinatoricsGraphNs618.1, injDef_44 none, fun i => by rw [IsMvpolyPolyCoeffNeZeroPred, hu i.1, hu i.2, mul_div_mul_left _ _ x0, div_eq_mul_inv, ← _root_.zpow_neg_one]⟩
  refine ⟨N + R, ?_, T, CombinatoricsGraphNs618, (MatrixLinearNs1842.abelian_heights_mem_lem_114 l (core_arithmetic_le_lem_5684 ((submodule_eq_lem_108 X D.symm).2 R sp)) _ N
    (MatrixLinearNs1842.matrix_linear_le_lem_1318 l MatrixLinearNs1842.submodule_mem_lem_300 CombinatoricsGraphNs618.1).1.2.1 sz)⟩
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  rw [Nat.cast_add]
  refine le_trans (add_le_add_left (hN.trans (pow_le_pow_left₀ (add_nonneg (add_nonneg (Nat.cast_nonneg _) (log_height_le_lem_88 _))
    zero_le_two) ?_ _)) _) ((hc (d + t + 2) (by linarith)).2.trans (pow_le_pow_right₀ (by linarith) complexAnalyticDef_134))
  have a1 : (Module.finrank ℚ K : ℝ) ≤ d * C := by
    exact_mod_cast abelianHeightsDef_568.trans (Nat.mul_le_mul hd (by omega))
  have a2 : (1 : ℝ) ≤ C := Nat.one_le_cast.2 (by omega)
  have a3 : (Fintype.card (tensorLiouvilleDef_74 g r M × tensorLiouvilleDef_74 g r M) : ℝ) * (2 * (D.n * B)) ≤ C := by exact_mod_cast (by omega)
  have polynomial_rings_le_lem_1128 := Finset.sum_le_card_nsmul Finset.univ (fun i : tensorLiouvilleDef_74 g r M × tensorLiouvilleDef_74 g r M => IsAbsMvpolyPolyEqZeroPred (u i.1 * u i.2 ^ (-1 : ℤ)))
    (2 * (D.n * B) * t) fun i _ => (polynomial_rings_eq_lem_5390 h0 K (x := u i.1) (y := u i.2 ^ (-1 : ℤ)) (injDef_44 (some _))
      (zpow_mem (injDef_44 (some _)) _)).trans (by
      have := log_height_ne_zero_lem_6 h0 K (x := u i.2) (injDef_44 (some _)) (-1)
      simp only [Int.natAbs_neg, Int.natAbs_one, Nat.cast_one, one_mul] at this
      linarith [hU i.1, hU i.2])
  rw [nsmul_eq_mul, Finset.card_univ, ← mul_assoc] at polynomial_rings_le_lem_1128
  rw [finrank_lt_lem_86 h0]
  have polynomial_rings_le_lem_1056 := polynomial_rings_le_lem_1128.trans (mul_le_mul_of_nonneg_right a3 t0)
  clear * - a1 a2 polynomial_rings_le_lem_1056
  change _ + ∑ i : tensorLiouvilleDef_74 g r M × tensorLiouvilleDef_74 g r M, IsAbsMvpolyPolyEqZeroPred (u i.1 * u i.2 ^ (-1 : ℤ)) + 2 ≤ C * (d + t + 2)
  linarith
end ArtinGaloisNs298.L
