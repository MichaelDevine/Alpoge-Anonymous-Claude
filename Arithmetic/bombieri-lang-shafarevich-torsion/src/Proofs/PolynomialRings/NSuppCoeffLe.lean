import Proofs.AbelianHeights.NMatrixAbsExists
import Proofs.PolynomialRings.SchemeSettingLevelArtinGaloisEq
import Proofs.CoreArithmetic.CoreArithmeticNs58CoreArithmetic3140
import Proofs.MatrixLinear.AbelianHeightsMatrixLinear1572
import Proofs.LinearRecurrence.AbelianHeightsLinearRecurrenceEqPart3

set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs2372.N
open MatrixLinearNs2372.SchemeSetting Arithmetic2.AbelianHeights Matrix Complex MvPolynomial

theorem supp_coeff_le_of_mvpoly_poly_lem_108 {ι : Type} {s : ℕ} {P : MvPolynomial ι ℤ} (h : CoreArithmeticNs58.Bounded2 s P) : CurveReduction.MatrixLinearNs1270 P s (2 ^ s) := by
  intro t ρ hρ ht
  have h2 : ((∑ a ∈ P.support, (P.coeff a).natAbs : ℕ) : ℝ) ≤ 2 ^ s := by exact_mod_cast h.2
  rw [aeval_def, eval₂_eq]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right h2 (by positivity)))
  rw [Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun a ha => ?_
  rw [norm_mul, norm_prod]
  refine mul_le_mul (le_of_eq (by simp)) ?_ (by positivity) (by positivity)
  refine (Finset.prod_le_prod₀ (g := fun i => ρ ^ a i) (fun _ _ => norm_nonneg _) fun i _ => by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (ht i) _).trans ?_
  rw [Finset.prod_pow_eq_pow_sum]
  exact pow_le_pow_right₀ hρ ((le_totalDegree ha).trans h.1)

theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_220 {ι : Type} [Fintype ι] {s n : ℕ} (hn : 0 < n) {P : MvPolynomial ι ℤ} (h0 : P ≠ 0)
    (hP : CurveReduction.MatrixLinearNs1270 P s (2 ^ s)) (ω : ι → ℂ) (hω : ∀ o, ω o ^ n = 1) : ∃ R : MvPolynomial ι ℤ, R ≠ 0 ∧
      CurveReduction.MatrixLinearNs1270 R (n * s) (2 ^ (n * s)) ∧ ∀ x : ι → ℂ, aeval (fun o => x o * ω o) P = 0 → aeval x R = 0 := by
  classical
  haveI : NeZero n := ⟨hn.ne'⟩
  have hζ := Complex.isPrimitiveRoot_exp n hn.ne'
  choose e _ he using fun o => hζ.eq_pow_of_pow_eq_one (hω o)
  let Q : Polynomial (MvPolynomial ι ℤ) := aeval (fun o => Polynomial.C (X o) * Polynomial.X ^ e o) P
  let R := Polynomial.resultant (Polynomial.X ^ n - Polynomial.C 1) Q n Q.natDegree
  have key : ∀ x : ι → ℂ, aeval x R =
      ((Polynomial.nthRoots n (1 : ℂ)).map fun w => aeval (fun o => x o * w ^ e o) P).prod := by
    intro x
    let v : MvPolynomial ι ℤ →+* ℂ := (aeval x : MvPolynomial ι ℤ →ₐ[ℤ] ℂ).toRingHom
    have h1 := Polynomial.resultant_eq_prod_eval (Polynomial.X ^ n - Polynomial.C (1 : ℂ)) (Q.map v) Q.natDegree
      Polynomial.natDegree_map_le (IsAlgClosed.splits _)
    rw [(Polynomial.monic_X_pow_sub_C _ hn.ne').leadingCoeff, one_pow, one_mul, Polynomial.natDegree_X_pow_sub_C] at h1
    have h2 : (Polynomial.X ^ n - Polynomial.C 1 : Polynomial (MvPolynomial ι ℤ)).map v =
        Polynomial.X ^ n - Polynomial.C 1 := by simp
    refine (Polynomial.resultant_map_map _ _ _ _ v).symm.trans ?_
    rw [h2, h1]
    refine congrArg Multiset.prod (Multiset.map_congr rfl fun w _ => ?_)
    have h3 : (Polynomial.eval₂RingHom v w).comp (aeval (fun o => Polynomial.C (X o) * Polynomial.X ^ e o) :
        MvPolynomial ι ℤ →ₐ[ℤ] Polynomial (MvPolynomial ι ℤ)).toRingHom =
        (aeval (fun o => x o * w ^ e o) : MvPolynomial ι ℤ →ₐ[ℤ] ℂ).toRingHom :=
      ringHom_ext' (RingHom.ext_int _ _) fun o => by simp [v]
    rw [Polynomial.eval_map]
    exact DFunLike.congr_fun h3 P
  have hw : ∀ w ∈ Polynomial.nthRoots n (1 : ℂ), ‖w‖ = 1 := fun w h =>
    norm_eq_one_of_pow_eq_one ((Polynomial.mem_nthRoots hn).1 h) hn.ne'
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ x : ι → ℂ, aeval x P = eval x (MvPolynomial.map (algebraMap ℤ ℂ) P) := fun x => by
    rw [eval_map, aeval_def]
  refine ⟨R, fun hR => ?_, fun t ρ hρ ht => ?_, fun x hx => ?_⟩
  · obtain ⟨y, hy⟩ : ∃ y : ι → ℂ, aeval y P ≠ 0 := by
      by_contra hc
      push Not at hc
      exact h0 (map_injective (algebraMap ℤ ℂ) (RingHom.injective_int _)
        (MvPolynomial.funext fun x => by rw [← matrix_linear_eq_of_mvpoly_poly_lem_12, hc, map_zero, map_zero]))
    obtain ⟨x, hx⟩ := ComplexAnalyticAnalysisNs.prod_exists_of_diff_lem (Finset.range n)
      (fun k (x : ι → ℂ) => aeval (fun o => x o * (exp (2 * Real.pi * I / n) ^ k) ^ e o) P)
      (fun k => by
        simp only [matrix_linear_eq_of_mvpoly_poly_lem_12]
        have := (ComplexAnalyticAnalysisNs.mvpoly_poly_eq_lem_712 (MvPolynomial.map (algebraMap ℤ ℂ) P)).comp
          (f := fun (x : ι → ℂ) o => x o * (exp (2 * Real.pi * I / n) ^ k) ^ e o) (by fun_prop)
        exact this)
      fun k => ⟨fun o => y o / (exp (2 * Real.pi * I / n) ^ k) ^ e o, by
        simpa only [div_mul_cancel₀ _ (pow_ne_zero _ (pow_ne_zero _ (exp_ne_zero _)))] using hy⟩
    have := key x
    rw [hR, map_zero] at this
    obtain ⟨w, h1, h2⟩ := Multiset.mem_map.1 (Multiset.prod_eq_zero_iff.1 this.symm)
    obtain ⟨k, hk, rfl⟩ := hζ.eq_pow_of_pow_eq_one ((Polynomial.mem_nthRoots hn).1 h1)
    exact hx (Finset.prod_eq_zero (Finset.mem_range.2 hk) h2)
  · have h1 : ∀ S : Multiset ℂ, (∀ w ∈ S, ‖w‖ = 1) →
        ‖(S.map fun w => aeval (fun o => t o * w ^ e o) P).prod‖ ≤ (2 ^ s * ρ ^ s) ^ S.card := by
      intro S
      induction S using Multiset.induction_on with
      | empty => simp
      | cons w S ih =>
        intro h
        rw [Multiset.map_cons, Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ']
        exact mul_le_mul (hP _ ρ hρ fun o => by
          rw [norm_mul, norm_pow, h w (Multiset.mem_cons_self _ _), one_pow, mul_one]; exact ht o)
          (ih fun u hu => h u (Multiset.mem_cons_of_mem hu)) (norm_nonneg _) (by positivity)
    rw [key, mul_comm n s, pow_mul, pow_mul, ← mul_pow]
    exact (h1 _ hw).trans (pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (one_le_pow₀ hρ))
      (Polynomial.card_nthRoots n 1))
  · rw [key]
    exact Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨_, (Polynomial.mem_nthRoots hn).2 hζ.pow_eq_one, by
      simpa only [he] using hx⟩)

theorem sum_eq_lem_890 {g M : ℕ} [NeZero M] (τ : ArtinGaloisNs1088 g) (c : MatrixLinearNs1568 g M) (j : Fin g) :
    MatrixLinearNs1428.sumDef_598 τ (fun a => ((c a : ℕ) : ℂ) / M) j = artinGaloisDef_26 c * matrixDef_900 {j} M τ 0 (complex_analytic_eq_lem_4 c) := by
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne M)
  have e : (fun i => (((complex_analytic_eq_lem_4 c).1 i : ℕ) : ℝ) / M) = fun i => -(((c (.inr i) : ℕ) : ℝ) / M) +
      ((fun i => if (c (.inr i) : ℕ) = 0 then (0 : ℤ) else 1) i : ℤ) := by
    funext i
    show (((-c (.inr i) : Fin M) : ℕ) : ℝ) / M = _
    rcases polynomial_rings_eq_zero_lem_484 (c (.inr i)) with ⟨h1, h2⟩ | h
    · simp [h1, h2]
    · have h0 : (c (.inr i) : ℕ) ≠ 0 := fun h0 => by have := (-c (.inr i)).2; omega
      have h' : (((-c (.inr i) : Fin M) : ℕ) : ℝ) + (c (.inr i) : ℕ) = M := by exact_mod_cast h
      simp only [if_neg h0]
      push_cast; field_simp
      linear_combination h'
  rw [matrixDef_900, e, combinatorics_graph_eq_of_matrix_lem_72, matrixSumMatrixDef_30, ← tsum_mul_left, MatrixLinearNs1428.sumDef_598]
  refine tsum_congr fun n => ?_
  have hu : (fun i => (((n i : ℝ) + -(((c (.inr i) : ℕ) : ℝ) / M) : ℝ) : ℂ)) =
      fun i => (n i : ℂ) - ((c (.inr i) : ℕ) : ℂ) / M := by
    funext i; push_cast; ring
  have hb : (fun i => (0 : Fin g → ℂ) i + (((complex_analytic_eq_lem_4 c).2 i : ℕ) : ℂ) / M) = fun i => ((c (.inl i) : ℕ) : ℂ) / M :=
    funext fun i => zero_add _
  have ho : ((fun i => ((c (.inr i) : ℕ) : ℂ) / M) ⬝ᵥ fun i => ((c (.inl i) : ℕ) : ℂ) / M) =
      ((∑ i, (c (.inr i) : ℕ) * (c (.inl i) : ℕ) : ℕ) : ℂ) / M ^ 2 := by
    push_cast
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by field_simp
  rw [matrixDef_272, Multiset.map_singleton, Multiset.prod_singleton, matrixDef_738, hu, hb, congrFun hu j, mul_left_comm,
    MatrixLinearNs1428.matrixLinearDef_320, ho, artinGaloisDef_26, ex, ex, ← exp_add]
  congr 2
  ring

def polynomialRingsDef_212 (g : ℕ) : ℕ := 4 * combinatoricsGraphDef_658 g * (4 * combinatoricsGraphDef_658 (g + 1))
def rel (g M : ℕ) : ℕ := 8 * M ^ 2 * CoreArithmeticNs58.absDef_278 IsLogAbsLePred g M

theorem polynomial_rings_eq_lem_76 : CoreArithmeticNs58.IsPolynomialRingsLtPred80 (fun g => 4 * combinatoricsGraphDef_658 g) IsLogAbsLePred := fun g =>
  ⟨by unfold combinatoricsGraphDef_658 combinatoricsGraphDef_54; positivity, dvd_mul_right _ _, fun M hM hd =>
    matrix_linear_eq_zero_lem_422 (linear_recurrence_prop_lem_56 hM ((dvd_mul_right _ _).trans hd)
      (Nat.le_of_dvd hM ((dvd_mul_left _ _).trans hd)))⟩

theorem polynomial_rings_eq_lem_6356 : IsMvpolyPolyExistsPred60 polynomialRingsDef_212 rel := by
  refine fun g => ⟨Nat.mul_pos (polynomial_rings_eq_lem_76 g).1 (polynomial_rings_eq_lem_76 (g + 1)).1, fun M hM hd => ?_⟩
  haveI : NeZero M := ⟨hM.ne'⟩
  obtain ⟨h1, -, h3, -⟩ := CoreArithmeticNs58.core_arithmetic_prop_lem_3140 polynomial_rings_eq_lem_76 hM hd
  have hθ : ∀ (s : ℂ) (τ : ArtinGaloisNs1088 g) (c : MatrixLinearNs1568 g M), s * matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c * (artinGaloisDef_26 c)⁻¹ = s * matrixDef_668 M τ (complex_analytic_eq_lem_4 c) :=
    fun s τ c => by have := artin_galois_ne_zero_lem_426 c; rw [core_arithmetic_eq_lem_6676]; field_simp
  refine ⟨fun f => ?_, fun E f => ?_⟩
  · obtain ⟨P, p0, pb, coreArithmeticDef_584⟩ := h1 (complex_analytic_eq_lem_4 (f none)) fun i => complex_analytic_eq_lem_4 (f (some i))
    obtain ⟨R, abelianHeightsDef_526, IsCoreArithmeticEqPred2272, IsMatrixDetNeZeroPred8⟩ := polynomial_rings_eq_zero_of_mvpoly_poly_lem_220 (n := 8 * M ^ 2) (by positivity) p0 (supp_coeff_le_of_mvpoly_poly_lem_108 pb)
      (fun o => (artinGaloisDef_26 (f o))⁻¹) fun o => by rw [inv_pow, polynomial_rings_ne_zero_lem_82, inv_one]
    refine ⟨R, abelianHeightsDef_526, IsCoreArithmeticEqPred2272, fun s τ hτ => IsMatrixDetNeZeroPred8 _ ?_⟩
    refine Eq.trans (congrArg (fun x => aeval x P) (funext fun o => ?_)) (coreArithmeticDef_584 (s, τ) hτ)
    rw [hθ]
    cases o
    exacts [by simp only [Option.elim, pow_one], rfl]
  · obtain ⟨P, p0, pb, coreArithmeticDef_584⟩ := h3 (fun i => complex_analytic_eq_lem_4 (E i)) fun i => complex_analytic_eq_lem_4 (f i)
    obtain ⟨R, abelianHeightsDef_526, IsCoreArithmeticEqPred2272, IsMatrixDetNeZeroPred8⟩ := polynomial_rings_eq_zero_of_mvpoly_poly_lem_220 (n := 8 * M ^ 2) (by positivity) p0 (supp_coeff_le_of_mvpoly_poly_lem_108 pb)
      (fun o => o.elim (∏ i, artinGaloisDef_26 (E i))⁻¹ fun i => (artinGaloisDef_26 (f i))⁻¹) fun o => by
        cases o <;> simp only [Option.elim, inv_pow, ← Finset.prod_pow, polynomial_rings_ne_zero_lem_82, Finset.prod_const_one, inv_one]
    refine ⟨R, abelianHeightsDef_526, IsCoreArithmeticEqPred2272, fun s τ hτ => IsMatrixDetNeZeroPred8 _ ?_⟩
    refine Eq.trans (congrArg (fun x => aeval x P) (funext fun o => ?_)) (coreArithmeticDef_584 (s, τ) hτ)
    cases o with
    | some i => exact hθ s τ (f i)
    | none =>
      have h0 : ∏ i, artinGaloisDef_26 (E i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => artin_galois_ne_zero_lem_426 _
      have := det_mul_column (fun i => artinGaloisDef_26 (E i)) (Matrix.of fun i j => matrixDef_900 {j} M τ 0 (complex_analytic_eq_lem_4 (E i)))
      simp only [Matrix.of_apply] at this
      simp only [Option.elim, sum_eq_lem_890, matrixDetMatrixDef_14, this]
      field_simp

end MatrixLinearNs2372.N
