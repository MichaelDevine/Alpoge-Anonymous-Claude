import Proofs.MatrixLinear.MatrixLinearNs1050Le24
import Proofs.CombinatoricsGraph.PSumEq18

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.AbelianHeightsNs516.MatrixLinearNs1050
open PureShimura PureShimura.AbelianHeightsNs16 Set Pointwise PureShimuraBounds.B.MatrixLinearNs1568
attribute [local instance] matrix_eq_lem_2602

theorem polynomial_rings_prop_lem_952 (lv : PureShimura.F.CanonicalHeights) (polynomial_rings_iff_lem_218 : MvpolyPolyCoeffStruct60) (fr : IsMatrixLinearExistsPred404) (deriv_norm_integral_le_lem : B.CombinatoricsGraphNs734) (norm_sum_eq_lem_28 : B.IsMatrixLinearLePred98) : IsMatrixLinearExistsPred50 :=
    fun D M s r θ ζ b₀ b C C' κ M0 LinearRecurrenceNs110 mvpolyPolyDef_182 ge hb h_ne_zero_hyp_520 fs hC Γ primeDef_258 V IsNormLePred22 r' Θ δ d e K e0 fg _ co coreArithmeticDef_926 => by
  classical
  have g1 : Γ ≤ D.core_arithmetic_eq_of_matrix_lem_476 1 := fun γ g => matrix_linear_iff_lem_886 lv (primeDef_258.1 γ g)
  obtain ⟨Λ, l1, sqrtNormIntegralDef, core_arithmetic_le_lem_1308, core_arithmetic_le_lem_2090⟩ := card_prod_le_lem_40 (Λ := D.core_arithmetic_eq_of_matrix_lem_476 M) g1 (fun _ u => matrix_linear_iff_lem_886 lv (polynomial_rings_eq_lem_90 lv u)) (norm_integral_eq_of_measurable_lem lv)
  obtain ⟨T, t1, t2⟩ := primeDef_258.2
  obtain ⟨-, T', h_eq_hyp_3670, h_eq_hyp_7284⟩ := PureShimuraBounds.F.index (D := D) lv M0
  obtain ⟨N, U, n1, polynomial_rings_not_lem_24, convexMeasureDef_106, polynomial_rings_le_lem_1608, polynomial_rings_le_lem_1756⟩ := matrix_linear_prop_of_matrix_lem (H := D.core_arithmetic_eq_of_matrix_lem_476 1) (fun γ g => t2 γ (polynomial_rings_eq_lem_90 lv g)) fun γ g => h_eq_hyp_7284 γ (polynomial_rings_eq_lem_90 lv g)
  have i : WittSubspaceNs16 D.L D.y₀ N b := ⟨fun γ g => primeDef_258.1 γ (n1 g), U, polynomial_rings_le_lem_1608.trans ((Nat.factorial_le (Nat.mul_le_mul t1 h_eq_hyp_3670)).trans (by omega)),
    fun γ g => polynomial_rings_le_lem_1756 γ (matrix_linear_iff_lem_886 lv g)⟩
  obtain ⟨P, -, p⟩ := core_arithmetic_eq_lem_856 lv polynomial_rings_iff_lem_218 deriv_norm_integral_le_lem norm_sum_eq_lem_28 i primeDef_258 n1 convexMeasureDef_106
  obtain ⟨Q, witt_subspace_eq_lem_336, q⟩ := core_arithmetic_eq_lem_856 lv polynomial_rings_iff_lem_218 deriv_norm_integral_le_lem norm_sum_eq_lem_28 i (R := s) ⟨fun γ g => polynomial_rings_eq_lem_90 lv (core_arithmetic_le_lem_1308 g), T, t1, fun γ g => (t2 γ g).imp fun _ u => ⟨u.1, l1 u.2⟩⟩
    (n1.trans l1) convexMeasureDef_106
  obtain ⟨ι, _, o, matrix_linear_le_lem_2040, -, polynomial_rings_le_lem_1078, core_arithmetic_le_lem_1400, core_arithmetic_le_lem_2942⟩ := CardStruct92 (Λ := D.core_arithmetic_eq_of_matrix_lem_476 M) fun γ g => t2 γ (polynomial_rings_eq_lem_90 lv g)
  obtain ⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := co.form
  obtain ⟨k₀, -, -, linear_recurrence_eq_lem_320, -⟩ := mvpolyPolyDef_182.form
  have kf : ∀ i, CutOutInWeight D.L D.y₀ N (s * δ) (o i • V) := fun i =>
    (q.matrixLinearDef_800 (q.c.km (Nat.mul_le_mul_right δ linear_recurrence_eq_lem_486) (matrix_linear_iff_lem_112 (fun i => val_le_lem_24 (le_inf n1 polynomial_rings_not_lem_24) (linear_recurrence_eq_lem_500 i)) coreArithmeticDef_926))).1 _ (sqrtNormIntegralDef (polynomial_rings_le_lem_1078 i))
  have IsIdealIffPred14 := p.inv IsNormLePred22
  have tensor_liouville_eq_lem_620 : ∀ m, IsNormAbsLtPred Λ (IsCardIffPred (o · • V) m) ⊆ IsCardIffPred (o · • V) m := by
    rintro m _ ⟨μ, u, x, h, rfl⟩
    refine combinatorics_graph_mem_lem_280 (fun i i' => (o i')⁻¹ * (μ * o i) ∈ Γ) (fun i w => ?_) (fun i₁ i₂ i' a c => core_arithmetic_le_lem_2942 _ _ ?_) h
    · obtain ⟨β, a, γ, c, z⟩ := core_arithmetic_le_lem_2090 _ (mul_mem u (sqrtNormIntegralDef (polynomial_rings_le_lem_1078 i)))
      obtain ⟨i', v⟩ := core_arithmetic_le_lem_1400 β a
      have v' : (o i')⁻¹ * (μ * o i) ∈ Γ := by rw [z, ← mul_assoc]; exact mul_mem v c
      exact ⟨i', v', by rw [← matrix_iff_lem IsIdealIffPred14 v', mul_smul]; exact smul_mem_smul_set w⟩
    · simpa [mul_assoc] using mul_mem (inv_mem a) c
  have abs_sum_le_of_matrix_det_lem := fun m (h : m ∈ Finset.Icc 1 s) =>
    have det_eq_lem_170 : CutOutInWeight D.L D.y₀ Λ (b ^ 3 * δ) (IsCardIffPred (o · • V) m) := (tensor_liouville_eq_lem_620 m).antisymm complex_analytic_subset_lem_8 ▸ q.c'.km (by
      rw [Finset.card_powersetCard, pow_succ b 2, mul_assoc, ← mul_assoc _ s]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ ((Nat.choose_le_two_pow _ _).trans
        (Nat.pow_le_pow_right two_pos (matrix_linear_le_lem_2040.trans t1)))).trans (by omega)))) (q.matrixLinearDef_800 (card_mem_lem_42 fr (Finset.univ.powersetCard m) fun B u =>
          q.polynomial_rings_eq_lem_418 kf ((Finset.mem_Icc.1 h).1.trans_eq (Finset.mem_powersetCard.1 u).2.symm))).2
    fs Λ sqrtNormIntegralDef core_arithmetic_le_lem_1308 _ _ d e K e0 fg det_eq_lem_170 fun σ f x h => by
      have coreArithmeticDef_942 : x ∈ D.X := det_eq_lem_170.elim fun _ z => (z.2.le h).1
      have m := fun i => polynomial_rings_mem_lem_578 lv (inv_mem (polynomial_rings_le_lem_1078 i)) coreArithmeticDef_942
      obtain ⟨x', x1, core_arithmetic_le_lem_5742, -⟩ := co.rat σ f x coreArithmeticDef_942
      refine ⟨x', combinatorics_graph_mem_lem_280 (fun i i' => (σ ∘ ·) '' cone_2 D.L D.y₀ Θ {arithmeticAction (o i)⁻¹ x} = cone_2 D.L D.y₀ Θ {arithmeticAction (o i')⁻¹ x'}) (fun i w => ?_)
        (fun i₁ i₂ i' a c => ?_) h, core_arithmetic_le_lem_5742⟩
      · obtain ⟨y', core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩ := co.rat σ f _ (m i)
        obtain ⟨β, a, rfl⟩ := mvpolyPolyDef_182.sep y' core_arithmetic_le_lem_1694 x' x1 (y2.symm.trans ((congrArg _ (matrix_linear_eq_lem_3758 lv linear_recurrence_eq_lem_320 le_rfl (inv_mem (polynomial_rings_le_lem_1078 i)) x)).trans core_arithmetic_le_lem_5742))
        obtain ⟨i', c⟩ := core_arithmetic_le_lem_1400 β a
        refine ⟨i', h_val_hyp_172.trans ?_, ?_⟩
        · rw [← core_arithmetic_eq_lem_24950]
          exact (matrix_linear_eq_lem_3758 lv linear_recurrence_eq_lem_500 inf_le_right (Subgroup.mem_inf.2 ⟨c, mul_mem (inv_mem (polynomial_rings_le_lem_1078 i')) a⟩) y').symm
        · rw [← matrix_iff_lem IsIdealIffPred14 c]
          exact smul_mem_smul_set (matrix_linear_mem_lem_2322 coreArithmeticDef_926 f (mem_smul_set_iff_inv_smul_mem.1 w) core_arithmetic_le_lem_1694 h_val_hyp_172)
      obtain ⟨ε, a1, a2⟩ := co.sep _ (m i₁) _ (m i₂) (image_injective.2 σ.injective.comp_left (a.trans c.symm))
      rw [Subgroup.mem_inf] at a1
      have : o i₂ * (ε * (o i₁)⁻¹) = 1 := congrArg Subtype.val (CombinatoricsGraphNs1064.P.ncard_supp_eq_zero_of_lin_indep_lem lv LinearRecurrenceNs110 coreArithmeticDef_942 ⟨_, mul_mem (polynomial_rings_le_lem_1078 i₂) (mul_mem a1.2 (inv_mem (polynomial_rings_le_lem_1078 i₁)))⟩ (by
        rw [core_arithmetic_eq_lem_24950, core_arithmetic_eq_lem_24950, ← a2]; exact smul_inv_smul (o i₂) x))
      exact (core_arithmetic_le_lem_2942 _ _ (by rw [inv_eq_of_mul_eq_one_right this, inv_mul_cancel_right]; exact a1.1)).symm
  obtain ⟨i₀, z⟩ := core_arithmetic_le_lem_1400 1 (one_mem _)
  have a := fun W (w : W ∈ {W | Optimal D.L D.y₀ Γ V W}) => (p.lift IsNormLePred22 w).imp fun y u => And.intro u.1.1 (And.intro u.2
    ((q.opt (y := y) kf i₀ (((one_smul _ V).symm.trans (matrix_iff_lem IsIdealIffPred14 z)) ▸ u.1) tensor_liouville_eq_lem_620).imp fun m v =>
      And.intro (Finset.mem_Icc.2 ⟨v.1, v.2.1.trans (matrix_linear_le_lem_2040.trans t1)⟩) v.2.2))
  have mvpoly_poly_eq_lem_1986 : 1 ≤ b := by have := Nat.factorial_pos (s * M ^ D.n ^ 2); omega
  have polynomial_rings_eq_lem_4406 : s ≤ b := (Nat.le_mul_of_pos_left s (Nat.two_pow_pos s)).trans (by omega)
  have c1 : ∀ e, (b : ℝ) ^ 2 * C (b ^ 3 * δ) e ≤ C' δ e := fun e => by exact_mod_cast hC δ e
  have c2 : (1 : ℝ) ≤ b := by exact_mod_cast mvpoly_poly_eq_lem_1986
  have matrix_linear_eq_lem_12938 : 0 ≤ C (b ^ 3 * δ) e * (d : ℝ) ^ (1 / (e : ℝ)) := by positivity
  have combinatoricsGraphDef_634 := (mul_assoc _ _ _).ge.trans (mul_le_mul_of_nonneg_right (c1 e) (Real.rpow_nonneg d.cast_nonneg (1 / (e : ℝ))))
  obtain ⟨f1, f2⟩ := q.card_le_of_mvpoly_poly_lem_20 a fun m h => ⟨(abs_sum_le_of_matrix_det_lem m h).1, Nat.le_floor (abs_sum_le_of_matrix_det_lem m h).2.1⟩
  refine ⟨f1, le_trans ?_ combinatoricsGraphDef_634, fun W w => ?_⟩
  · refine (Nat.cast_le.2 (f2.trans (Nat.mul_le_mul polynomial_rings_eq_lem_4406 (Nat.mul_le_mul_right _ witt_subspace_eq_lem_336)))).trans ?_
    rw [← mul_assoc, ← pow_two, Nat.cast_mul, Nat.cast_pow]
    exact mul_le_mul_of_nonneg_left (Nat.floor_le matrix_linear_eq_lem_12938) (by positivity)
  obtain ⟨y, u, rfl, m, h, w'⟩ := a W w
  obtain ⟨⟨_, ⟨𝒢, matrix_linear_mem_lem_1776, rfl⟩, matrix_linear_ne_zero_lem_38⟩, _, s1, A, a1, a2, rfl⟩ := (abs_sum_le_of_matrix_det_lem m h).2.2 _ w'
  obtain ⟨-, -, matrixLinearDef_1370, -, le⟩ := deriv_norm_integral_le_lem D N (artin_galois_eq_lem_3910 i)
  obtain ⟨S₀, s0⟩ := le y u
  obtain ⟨_, _, -, x, ne, -⟩ := u.2.1.mono (complex_analytic_subset_lem_8.trans s1.1.2)
  obtain ⟨t, matrix_linear_le_lem_2088, rfl⟩ := q.mvpoly_poly_eq_lem_4 (matrixLinearDef_1370 _ s0.1.1) (matrixLinearDef_1370 _ ⟨_, a2, ⟨x, ne⟩, rfl⟩) (((q.submodule_lt_lem u s0).unique s1).trans (matrix_linear_eq_lem_8302 (n1.trans l1) _).symm)
  obtain ⟨t', u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := abs_exists_lem_140 lv ge primeDef_258 (core_arithmetic_le_lem_1308 (q.t t matrix_linear_le_lem_2088))
  refine ⟨⟨_, ⟨𝒢, fun P m => ⟨(matrix_linear_mem_lem_1776 P m).1.trans ((le_mul_of_one_le_left matrix_linear_eq_lem_12938 (one_le_pow₀ c2)).trans combinatoricsGraphDef_634), (matrix_linear_mem_lem_1776 P m).2⟩, rfl⟩,
    q.comp p u l1 (fun Y c g => ?_) matrix_linear_ne_zero_lem_38⟩, _, p.submodule_lt_lem u s0, ?_⟩
  · rintro _ ⟨μ, v₀, x, j, rfl⟩
    obtain ⟨β, v, γ, v', rfl⟩ := core_arithmetic_le_lem_2090 μ v₀
    have := g (p.inv c ⟨γ, v', x, j, rfl⟩)
    rw [mul_smul]
    exact ⟨polynomial_rings_mem_lem_578 lv v this.1, fun P m x w => this.2 P m x ((matrix_linear_eq_lem_3758 lv linear_recurrence_eq_lem_320 le_rfl v _).le w)⟩
  refine Eq.subst (motive := IsSubmoduleAbsExistsPred56 D.L D.y₀ Γ _) ((matrix_linear_mem_lem_608 wittMvpolyPolyDef_84).symm.trans ((congrArg (IsNormAbsLtPred Γ) (smul_smul (t * t'⁻¹) t' _)).trans ?_))
    (submodule_prop_of_abs_lem lv u1 core_arithmetic_eq_lem_20322 a1 a2 ?_)
  · rw [inv_mul_cancel_right]
    exact ((congrArg (abelian_heights_le_lem_94 Γ) (matrix_linear_eq_lem_14052 convexMeasureDef_106 (core_arithmetic_le_lem_1308 (q.t t matrix_linear_le_lem_2088)) _)).trans (matrix_linear_eq_lem_8302 n1 _)).symm
  have n : D.n * (D.n * b₀ + 1) ^ s ≤ (b ^ 2) ^ κ := by
    refine le_trans ?_ ((Nat.le_self_pow two_ne_zero b).trans (Nat.le_self_pow h_ne_zero_hyp_520.ne' _))
    exact (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) s)).trans ((pow_succ' (D.n * b₀ + D.n + 1) s).ge.trans (by omega))
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (show _ ≤ ((b : ℝ) ^ 2) ^ κ by exact_mod_cast n) (by positivity)).trans ?_
  rw [← mul_pow, ← mul_assoc]
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (c1 1) d.cast_nonneg) κ
end PureShimuraBounds.AbelianHeightsNs516.MatrixLinearNs1050
