import Proofs.ArtinGalois.RCoreArithmeticCalculus

set_option autoImplicit false
noncomputable section
namespace PureShimura.PolynomialRingsNs606.R
open Matrix Module PureShimura.L PureShimura.MatrixLinearNs806 PureShimura.E PureShimura.LT MatrixLinearNs2372.CurveReduction
open CoreArithmeticNs3740 (polynomial_rings_eq_of_matrix_lem_166)
variable {D D' : PolynomialRingsNs280} {U : MatrixLinearNs1520 D.n} {y : IsPolynomialRingsEqPred490 D.n ℝ}

theorem IsAbsExistsPred156 (val_fld_3346 : F.PolynomialRingsNs1912) {α : MatrixLinearNs898 D D'} (h : D.Hom D' α) (t : D.CoreArithmeticNs236 U y) : WittSubspaceNs628 D'.L (core_arithmetic_le_lem (coreArithmeticDef_62 D' (U.map α.mulVecLin))) ∧
    (∀ a b, polynomial_rings_eq_of_matrix_lem_166 α *ᵥ matrix_linear_le_of_matrix_lem_2 D.L a b = matrix_linear_le_of_matrix_lem_2 D'.L (polynomial_rings_eq_of_matrix_lem_166 α *ᵥ a) (polynomial_rings_eq_of_matrix_lem_166 α *ᵥ b)) ∧ (∀ a ∈ core_arithmetic_le_lem U, polynomial_rings_eq_of_matrix_lem_166 α *ᵥ a ∈ core_arithmetic_le_lem (coreArithmeticDef_62 D' (U.map α.mulVecLin))) ∧
    ∀ e, MatrixLinearNs1762 D'.L (core_arithmetic_le_lem (coreArithmeticDef_62 D' (U.map α.mulVecLin))) e → ∀ b, ∃ a ∈ core_arithmetic_le_lem U, (e * polynomial_rings_eq_of_matrix_lem_166 α) *ᵥ a = e *ᵥ b := by
  have s := matrix_linear_mem_lem_1614 val_fld_3346 ((matrix_linear_eq_lem_2702 h t.1.1).matrix_linear_eq_zero_lem_1696 t)
  refine ⟨s, fun a b => ?_, artin_galois_iff_lem_156 fun a u => submodule_matrix_mem_lem_24 α a ▸ submodule_le_lem_132 (matrix_linear_le_lem_1296 ⟨a, u, rfl⟩), fun e f b => (f.combinatorics_graph_eq_lem_462 s b).elim fun c u =>
    u.2 ▸ artin_galois_iff_lem_156 (V := (core_arithmetic_le_lem U).map (e * polynomial_rings_eq_of_matrix_lem_166 α).mulVecLin) (convex_measure_prop_lem_1186 fun a v => ⟨_, submodule_le_lem_132 v, by
      rw [mulVecLin_apply, mulVecLin_apply, ← submodule_matrix_mem_lem_24, mulVec_mulVec]⟩) c u.1⟩
  rw [matrix_linear_le_of_matrix_lem_2, matrix_linear_le_of_matrix_lem_2, matrix_eq_lem_1910, matrix_eq_lem_1910 (polynomial_rings_eq_of_matrix_lem_166 α *ᵥ a), mulVec_neg, mulVec_mulVec, mulVec_mulVec]
  refine congrArg _ (combinatorics_graph_mem_lem_312 (U := ⊤) (fun c _ => ?_) a (Top.U.submodule_eq_lem_112 a))
  rw [← mulVec_mulVec, ← mulVec_mulVec, matrix_eq_lem_1910 b, matrix_eq_lem_1910 (polynomial_rings_eq_of_matrix_lem_166 α *ᵥ b), mulVec_neg, submodule_matrix_mem_lem_24, matrix_linear_eq_lem_13454, matrix_linear_eq_lem_13454, mulVec_mulVec, mulVec_mulVec]
  exact congrArg (fun A => -(A *ᵥ b)) ((matrix_eq_lem_2202 _ _).symm.trans ((congrArg polynomial_rings_eq_of_matrix_lem_166 (h.1 c)).trans (matrix_eq_lem_2202 _ _)))
theorem matrix_linear_prop_of_sum_lem_116 (val_fld_3346 : F.PolynomialRingsNs1912) {ι : Type} [Fintype ι] {E : ι → PolynomialRingsNs280} {α : ∀ j, MatrixLinearNs898 D (E j)} {β : ∀ j, MatrixLinearNs898 (E j) D} {B : ℕ} (t : D.CoreArithmeticNs236 U y)
    (h : ∀ j, D.Hom (E j) (α j) ∧ CombinatoricsGraphNs460 B (polynomial_rings_eq_of_matrix_lem_166 (β j)) ∧ CombinatoricsGraphNs460 B (polynomial_rings_eq_of_matrix_lem_166 (matrix_linear_mem_lem_2370 (E j).L ℚ)⁻¹)) {n : ℕ} (hn : ∀ j, (E j).n ≤ n) (b : 0 < B)
    (l : ∀ a ∈ U, ∑ j, β j *ᵥ α j *ᵥ a = a) (H : ∀ j j' e e' (ψ : CombinatoricsGraphNs978 (E j').n (E j).n ℂ),
      (¬ ∀ a ∈ U, α j *ᵥ a = 0) → (¬ ∀ a ∈ U, α j' *ᵥ a = 0) →
      MatrixLinearNs1762 (E j).L (core_arithmetic_le_lem (coreArithmeticDef_62 _ (U.map (α j).mulVecLin))) e → MatrixLinearNs1762 (E j').L (core_arithmetic_le_lem (coreArithmeticDef_62 _ (U.map (α j').mulVecLin))) e' → ψ * e = ψ →
      (∀ a ∈ core_arithmetic_le_lem U, ψ *ᵥ polynomial_rings_eq_of_matrix_lem_166 (α j) *ᵥ a = (e' * polynomial_rings_eq_of_matrix_lem_166 (α j')) *ᵥ a) → CombinatoricsGraphNs460 B ψ) {P} (p : MatrixLinearNs1762 D.L (core_arithmetic_le_lem U) P) :
    CombinatoricsGraphNs460 ((B * B ^ n) ^ Fintype.card ι * B * ((B * B ^ n) ^ Fintype.card ι * 1) * (D.n * (2 * D.n) ^ 2)) P := by
  have s := artin_galois_eq_of_separable_lem t.1 ((val_fld_3346 D U y).2 t).2.1.ge
  have i := fun j => IsAbsExistsPred156 val_fld_3346 (h j).1 t
  choose T t0 t1 t2 using fun j => (i j).1.matrix_linear_exists_lem_22
  have v := fun j e f d => core_arithmetic_eq_lem_90 s (i j).1 p f (i j).2.1 (i j).2.2.1 ((i j).2.2.2 e f) d (matrix_mem_lem_8 D) (mul_eq_one_comm.1 (matrix_mem_lem_8 _))
  have n0 : ∀ j (e : CoreArithmeticNs1920 (E j).n ℂ), e * polynomial_rings_eq_of_matrix_lem_166 (α j) * P ≠ 0 → ¬ ∀ a ∈ U, α j *ᵥ a = 0 := fun j e d z => d (ext_iff_mulVec.2 fun a => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, combinatorics_graph_mem_lem_312 (B := 0) (fun c u => by rw [submodule_matrix_mem_lem_24, z c u, map_zero, zero_mulVec]) _ (p.le a),
      zero_mulVec, mulVec_zero, zero_mulVec])
  have e1 : ∑ j, polynomial_rings_eq_of_matrix_lem_166 (β j) * ∑ e ∈ T j, e * polynomial_rings_eq_of_matrix_lem_166 (α j) * P = P := ext_iff_mulVec.2 fun a => by
    have := combinatorics_graph_mem_lem_312 (A := ∑ j, polynomial_rings_eq_of_matrix_lem_166 (β j) * polynomial_rings_eq_of_matrix_lem_166 (α j)) (B := 1) (fun c u => by
      simp only [sum_mulVec, ← mulVec_mulVec, submodule_matrix_mem_lem_24, ← map_sum, l c u, one_mulVec]) _ (p.le a)
    simpa only [sum_mulVec, ← mulVec_mulVec, one_mulVec, fun j => t2 j _ ((i j).2.2.1 _ (p.le a))] using this
  obtain ⟨j, -, d⟩ := Finset.exists_ne_zero_of_sum_ne_zero (e1.trans_ne p.ne)
  obtain ⟨e, u, d⟩ := Finset.exists_ne_zero_of_sum_ne_zero fun z => d ((congrArg _ z).trans (Matrix.mul_zero _))
  obtain ⟨v1, g, g1, g2, coreArithmeticDef_2204, m, m', m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914⟩ := v j e ((t1 j e).1 u) d
  have artin_galois_eq_lem_10278 : CombinatoricsGraphNs460 ((B * B ^ n) ^ Fintype.card ι) g := by
    rw [← g2, ← e1, Matrix.sum_mul]
    refine sum_mem_of_card_lem_18 (fun j' _ => ?_) (by positivity) le_rfl
    rw [Matrix.mul_assoc, Matrix.sum_mul]
    refine (h j').2.1.mul (sum_mem_of_card_lem_18 (fun e' u' => ?_) b ((t0 j').trans (hn j')))
    by_cases d' : e' * polynomial_rings_eq_of_matrix_lem_166 (α j') * P = 0
    · rw [d', Matrix.zero_mul]
      exact card_sum_le_lem_142.le b
    refine H j j' e e' _ (n0 j e d) (n0 j' e' d') ((t1 j e).1 u) ((t1 j' e').1 u') (by rw [Matrix.mul_assoc, g1]) fun a w => ?_
    rw [Matrix.mul_assoc _ P, g2, ← mulVec_mulVec _ _ g, ← g1, ← mulVec_mulVec _ g, mulVec_mulVec a e, v1 a w,
      mulVec_mulVec a _ P, mulVec_mulVec a g, coreArithmeticDef_2204, ← (v j' e' ((t1 j' e').1 u') d').1 a w]
  exact (((artin_galois_eq_lem_10278.mul (h j).2.2).mul (artin_galois_eq_lem_10278.mvpoly_poly_eq_lem_4.mul (combinatorics_graph_eq_lem_5430 (matrix_linear_mem_lem_2370 D.L ℤ)))).core_arithmetic_eq_lem_300 m1 abelian_heights_eq_lem_2914).le (Nat.mul_le_mul_left _ log_sum_prod_exists_lem)

theorem ideal_le_lem_80 (matrix_linear_exists_lem_470 : IsArtinGaloisExistsPred504) (artin_galois_le_lem_820 : IsAbsExistsPred70) (lv : F.CanonicalHeights) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (val_fld_3436 : F.MatrixLinearNs2856) (val_fld_3346 : F.PolynomialRingsNs1912) (complex_analytic_eq_lem_634 : F.PolynomialRingsNs2336) (fd : F.IsAbsExistsPred124) (linear_recurrence_eq_lem_228 : PolynomialRingsNs2176)
    (m0 : MatrixLinearNs14) (k : K) (matrix_linear_le_lem_368 : IsMatrixLinearEqPred1664) (complex_analytic_eq_lem_166 : IsMatrixLinearExistsPred392) (pc : TensorLiouvilleNs122) (sp : IsMvpolyPolyExistsPred266) (matrix_linear_le_lem_2338 : IsMatrixLinearExistsPred296) (p0 : IsNormExistsPred54) (t1 : PolynomialRingsNs120) (matrix_linear_lt_lem_352 : PolynomialRingsNs736) (on : MatrixLinearNs642.IsMatrixLinearExistsPred158) (S : WittSubspaceNs1120) :
    IsLinearRecurrenceEqPred16 S := fun X ty mvpolyPolyDef_720 r1 pa D => by
  obtain ⟨ι, _, E, α, β, a1, a2⟩ := IsCoreArithmeticEqPred10 X core_arithmetic_le_lem_6338 val_fld_3436 val_fld_3346 sp on D
  choose 𝒰 c₁ u1 core_arithmetic_eq_lem_20322 wittMvpolyPolyDef_84 using fun j => (a1 j).2.2.elim fun U₀ u => sum_exists_of_lin_indep_lem X ty mvpolyPolyDef_720 r1 matrix_linear_exists_lem_470 artin_galois_le_lem_820 lv core_arithmetic_le_lem_6338 val_fld_3346 complex_analytic_eq_lem_634 fd matrix_linear_le_lem_2338 p0 t1 matrix_linear_lt_lem_352 (a1 j).1 u.1
    (a1 j).2.1 u.2
  choose c₂ u4 using fun p : ι × ι => IsCoreArithmeticEqPred2 (D := D) pa linear_recurrence_eq_lem_228 core_arithmetic_le_lem_6338 m0 k matrix_linear_le_lem_368 complex_analytic_eq_lem_166 pc (a1 p.1).2.1 (u1 p.1) (u1 p.2) (core_arithmetic_eq_lem_20322 p.1) (core_arithmetic_eq_lem_20322 p.2)
  choose c₃ h_lt_hyp_1872 using fun j => combinatorics_graph_exists_lem_172 (β j)
  choose c₄ h_eq_hyp_2792 using fun j => combinatorics_graph_exists_lem_172 (matrix_linear_mem_lem_2370 (E j).L ℚ)⁻¹
  obtain ⟨n, hn⟩ := Finite.exists_le fun p : ι × ι => c₁ p.1 + c₂ p + c₃ p.1 + c₄ p.1 + (E p.1).n
  replace hn : ∀ j j', c₁ j + c₂ (j, j') + c₃ j + c₄ j + (E j).n ≤ n := fun j j' => hn (j, j')
  obtain ⟨e, mvpoly_poly_eq_lem_1986⟩ : PolynomialRingsNs1260 fun Z => (Z ^ (n + 1)) ^ n + n := by pb
  obtain ⟨c, polynomial_rings_eq_lem_4406⟩ : PolynomialRingsNs1260 fun Z => ((Z ^ e * (Z ^ e) ^ n) ^ Fintype.card ι * Z ^ e * ((Z ^ e * (Z ^ e) ^ n) ^ Fintype.card ι * 1) *
    (D.n * (2 * D.n) ^ 2) + 1) ^ D.n := by pb
  refine ⟨2 * (c * D.n), fun y k η U i h ex => ?_⟩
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
