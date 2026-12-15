import Proofs.ComplexAnalytic.CMatrixAbsExists
import Proofs.CoreArithmetic.ConvexMeasureSitesNsMatrixLinearMem
import Proofs.TensorLiouville.CMatrixLinearEq
import Proofs.CoreArithmetic.CCoreArithmeticEqPart7
import Proofs.PolynomialRings.MatrixLinearNs826MatrixLinearNs1734
import Proofs.MatrixLinear.MatrixLinearNs1428ArtinGaloisLt
import Proofs.MatrixLinear.AMatrixZmodMem

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace ArtinGaloisNs298.C.TensorLiouvilleNs22
open Filter Topology MatrixLinearNs2726 MvPolynomial
open CoreArithmeticNs1418 (CoreArithmeticNs2090 NormStruct40 polynomialRingsDef_1176)
open CoreArithmeticNs1418.C (ConvexMeasureNs670 elim complex_analytic_eventually_lem_2 artin_galois_eq_zero_of_mvpoly_poly_lem_26 mvpoly_poly_eq_zero_lem_160 core_arithmetic_eq_lem_23974)

theorem core_arithmetic_eq_lem_18176 {ι : Type} (D : ℕ) : ∀ f ∈ W ([] : List (CoreArithmeticNs2252 ι)) ^ D,
    ∃ F : MvPolynomial ι ℝ, F.totalDegree ≤ D ∧ ∀ x, eval x F = f x := by
  have ad : ∀ (D : ℕ) (f f' : CoreArithmeticNs2252 ι), (∃ F : MvPolynomial ι ℝ, F.totalDegree ≤ D ∧ ∀ x, eval x F = f x) →
      (∃ F : MvPolynomial ι ℝ, F.totalDegree ≤ D ∧ ∀ x, eval x F = f' x) →
      ∃ F : MvPolynomial ι ℝ, F.totalDegree ≤ D ∧ ∀ x, eval x F = (f + f') x :=
    fun D f f' ⟨F, a, b⟩ ⟨F', a', b'⟩ => ⟨F + F', (totalDegree_add _ _).trans (max_le a a'), fun x => by simp [b, b']⟩
  induction D with
  | zero =>
    intro f hf
    obtain ⟨y, rfl⟩ := Submodule.mem_one.1 (pow_zero (W ([] : List (CoreArithmeticNs2252 ι))) ▸ hf)
    exact ⟨C y, by simp, fun x => by simp⟩
  | succ D ih =>
    intro f hf
    rw [pow_succ] at hf
    refine Submodule.mul_induction_on hf (fun m hm n hn => ?_) (ad _)
    obtain ⟨F, a, b⟩ := ih m hm
    obtain ⟨F', a', b'⟩ : ∃ F : MvPolynomial ι ℝ, F.totalDegree ≤ 1 ∧ ∀ x, eval x F = n x := by
      induction hn using Submodule.span_induction with
      | mem u hu =>
        rcases hu with (rfl | ⟨i, rfl⟩) | h
        exacts [⟨1, by simp, fun x => by simp⟩, ⟨X i, by simp, fun x => by simp⟩, absurd h (by simp)]
      | zero => exact ⟨0, by simp, fun x => by simp⟩
      | add u v _ _ p q => exact ad _ _ _ p q
      | smul c u _ p =>
        obtain ⟨F, a, b⟩ := p
        exact ⟨c • F, (totalDegree_smul_le _ _).trans a, fun x => by simp [b]⟩
    exact ⟨F * F', (totalDegree_mul _ _).trans (add_le_add a a'), fun x => by simp [b, b']⟩

section
variable {I A B N ν : Type} [Fintype I] [Fintype A] [Fintype B] [Fintype N] {ψ : N → (A → ℂ) × (B → ℂ) → ℂ}

variable (ψ) in
def MatrixLinearNs556 (v : A → ℂ) (p : B → ℂ) : Prop := ∃ (d : ℂ → A → ℂ) (ζ : ℂ → B → ℂ), AnalyticAt ℂ d 0 ∧ AnalyticAt ℂ ζ 0 ∧
  ζ 0 = p ∧ d 0 = v ∧ (¬ ∀ᶠ s in 𝓝 0, ζ s = p) ∧ (∀ᶠ s in 𝓝 0, ∀ n, ψ n (d s, ζ s) = 0) ∧
  ∀ e e', ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧ ∀ᶠ s in 𝓝 0, eval ![d s e, d s e'] H = 0

theorem tensor_liouville_eq_of_cont_inj_lem (wd : ConvexMeasureNs670) {y : (I → ℝ) → B → ℂ} (core_arithmetic_le_lem_1694 : Continuous y) (y2 : y.Injective) {G : CoreArithmeticNs2252 (A ⊕ I)}
    {p : A ⊕ I → ℝ} (h1 : ∀ n, AnalyticAt ℂ (ψ n) (fun a => p (.inl a), y (p ∘ .inr)))
    (h3 : ∀ x, G x = 0 → ∀ n, ψ n (fun a => x (.inl a), y (x ∘ .inr)) = 0)
    (h : ¬ ArtinGaloisNs1714.IsPolyEventuallyPred4 G (Finset.univ.map .inl) p) : MatrixLinearNs556 ψ (fun a => p (.inl a)) (y (p ∘ .inr)) := by
  obtain ⟨H, hH⟩ := not_forall.1 h
  have := frequently_iff_neBot.1 (not_eventually.1 hH)
  obtain ⟨U, hU⟩ := @Ultrafilter.exists_le _ _ this
  have u1 := eventually_iff.2 (le_principal_iff.1 (hU.trans inf_le_right))
  have core_arithmetic_eq_lem_20322 := hU.trans inf_le_left
  obtain ⟨t, ht⟩ := (u1.mono fun x c => of_not_imp (not_of_not_imp c)).choice
  obtain ⟨j, hj⟩ := Ultrafilter.eventually_exists_iff.1 (u1.mono fun x c => Function.ne_iff.1 (y2.ne (a₁ := x ∘ .inr)
    (a₂ := p ∘ .inr) fun e => not_of_not_imp (not_of_not_imp c) (by
      rintro (i | i) hi
      exacts [absurd (by simp) hi, congrFun e i])))
  choose R r1 r2 using fun e : A × A => elim U t (fun x i => x (.inl (![e.1, e.2] i))) (fun i => H (.inl (![e.1, e.2] i)))
    fun i => ht.mono fun x c => c _ (by simp)
  have c := fun o => analyticAt_pi_iff.1 (analyticAt_id (𝕜 := ℂ) (z := (0 : A ⊕ B → ℂ))) o
  have a1 := fun a => (analyticAt_const (v := (p (.inl a) : ℂ))).add (c (.inl a))
  have a2 := (analyticAt_const (v := y (p ∘ .inr))).add (analyticAt_pi_iff.2 fun b => c (.inr b))
  obtain ⟨γ, g1, g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278⟩ := complex_analytic_eventually_lem_2 wd (A ⊕ B) (N ⊕ A × A) (fun i z => i.elim
    (fun n => ψ n (fun a => p (.inl a) + z (.inl a), y (p ∘ .inr) + fun b => z (.inr b))) fun e => eval (fun i =>
        (p (.inl (![e.1, e.2] i)) : ℂ) + z (.inl (![e.1, e.2] i))) (R e)) (fun z => z (.inr j)) (by
      rintro (n | e)
      exacts [(h1 n).comp_of_eq ((analyticAt_pi_iff.2 a1).prod a2) (Prod.ext (funext fun _ => add_zero _) (add_zero _)),
        (AnalyticOnNhd.eval_mvPolynomial (R e) _ trivial).comp (analyticAt_pi_iff.2 fun i => a1 _)]) (c _)
    (Tendsto.frequently (f := fun x : A ⊕ I → ℝ => Sum.elim (fun a => (x (.inl a) : ℂ) - p (.inl a))
      (y (x ∘ .inr) - y (p ∘ .inr))) (Tendsto.mono_left (Continuous.tendsto' (continuous_pi (by
        rintro (a | b) <;> simp only [Sum.elim_inl, Sum.elim_inr, Pi.sub_apply] <;> fun_prop)) p 0 (by
          ext o; cases o <;> simp)) core_arithmetic_eq_lem_20322) (((u1.and hj).and (eventually_all.2 r2)).mono fun x c => ⟨sub_ne_zero.2 c.1.2, by
      have := h3 x (of_not_imp c.1.1)
      rintro (n | e) <;> simp only [Sum.elim_inl, Sum.elim_inr, add_sub_cancel]
      exacts [this n, c.2 e]⟩).frequently)
  refine ⟨_, _, (analyticAt_pi_iff.2 a1).comp_of_eq g1 g2, a2.comp_of_eq g1 g2, by ext; simp [g2], by ext; simp [g2],
    fun d => artin_galois_eq_lem_10278 (d.mono fun s e => add_eq_left.1 (congrFun e j)), (eventually_all.2 coreArithmeticDef_2204).mono fun s d n => d (.inl n),
      fun e e' => ⟨R (e, e'), r1 _, (coreArithmeticDef_2204 (.inr (e, e'))).mono
        fun s d => Eq.trans (congrArg (eval · _) (funext fun i => by fin_cases i <;> rfl)) d⟩⟩

theorem count_2 [DecidableEq I] [DecidableEq A] (wd : ConvexMeasureNs670) (al : ArtinGaloisStruct436) (h_step_hyp_3546 : NormStruct40) (mvpolyPolyDef_574 : ArtinGaloisNs1714.IsCardLePred72) {c S D δ : ℕ} (K : ArtinGaloisNs950 c)
    {L : List (CoreArithmeticNs2252 I)} {y : (I → ℝ) → B → ℂ} (core_arithmetic_le_lem_1694 : Continuous y) (y2 : y.Injective)
    (h1 : ∀ n d t, AnalyticAt ℂ (ψ n) (d, y t)) (F : ν → polynomialRingsDef_1176 I) (Q : N → MvPolynomial (A ⊕ ν) ℂ)
    (h2 : ∀ k, CoreArithmeticNs2090 L D (F k)) (h3 : ∀ n, (Q n).totalDegree ≤ δ)
    (h4 : ∀ n d t, eval (Sum.elim d fun k => F k t) (Q n) = 0 ↔ ψ n (d, y t) = 0) (D1 : 1 ≤ D) (hD : 2 * (δ * D) ≤ S)
    (ok : K.ok S (L.map (pull (.inr : I → A ⊕ I)))) {T : ℝ} (hT : 1 ≤ T) (P : Finset (I → ℝ)) (v : (I → ℝ) → A → ℤ)
    (hP : ∀ t ∈ P, (∀ n, ψ n (fun a => v t a, y t) = 0) ∧ ∀ a, |(v t a : ℝ)| ≤ T)
    (hc : absDef_436 (Fintype.card A + c + 11) S * T ^ (1 / (S : ℝ)) < P.card) :
    ∃ t ∈ P, ∃ t' ∈ P, MatrixLinearNs556 ψ (fun a => v t' a) (y t) := by
  classical
  by_contra hn
  have mem : ∀ (L' : List (CoreArithmeticNs2252 (A ⊕ I))) (F' : ν → polynomialRingsDef_1176 (A ⊕ I)), (∀ k, CoreArithmeticNs2090 L' D (F' k)) →
      (∑ n, fun x : A ⊕ I → ℝ => ‖eval (Sum.elim (fun a => (x (.inl a) : ℂ)) fun k => F' k x) (Q n)‖ ^ 2) ∈ W L' ^ S :=
    fun L' F' h => sum_mem fun n _ => (al.1 _ L' 0 _).1 S hD (by
      have := ((h_step_hyp_3546 _ L' _ 0 _ 0).2.2.1 ((h_step_hyp_3546 _ L' D δ 0 0).2.2.2.1 _
        (Sum.elim (fun a (x : A ⊕ I → ℝ) => (x (.inl a) : ℂ)) F') (Q n) (by
          rintro (a | k)
          exacts [(h_step_hyp_3546 _ L' D 0 0 0).2.1 (fun x => x (.inl a)) ((al.1 _ L' 0 1).1 D D1 (by
            rw [pow_one]; exact Submodule.subset_span (.inl (.inr ⟨_, rfl⟩)))), h k]) (h3 n))).2.2.2.1
      convert this using 6 with x
      funext o; cases o <;> rfl)
  obtain ⟨G, hG⟩ : ∃ G : CoreArithmeticNs2252 (A ⊕ I), G = ∑ n, fun x : A ⊕ I → ℝ =>
    ‖eval (Sum.elim (fun a => (x (.inl a) : ℂ)) fun k => F k (x ∘ .inr)) (Q n)‖ ^ 2 := ⟨_, rfl⟩
  have g1 : ∀ x, G x = 0 ↔ ∀ n, ψ n (fun a => x (.inl a), y (x ∘ .inr)) = 0 := fun x => by
    rw [hG, Finset.sum_apply, Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _]
    simp [h4]
  have tensorPower : ∀ x p : A ⊕ I → ℝ, (Finset.univ.map .inl).piecewise x p = Sum.elim (x ∘ .inl) (p ∘ .inr) := fun x p => by
    ext o; cases o <;> simp [Finset.piecewise]
  have := mvpolyPolyDef_574 c K _ S _ G (Finset.univ.map .inl) T (P.image fun t => Sum.elim (fun a => (v t a : ℝ)) t) ⟨ok, ?_, hT,
    fun p => ?_, Finset.forall_mem_image.2 fun t ht => ⟨(g1 _).2 (by simpa using (hP t ht).1),
      fun l hl => ?_, Finset.forall_mem_image.2 fun t' ht' => ⟨fun _ => by_contra fun d => hn ⟨t, ht, t', ht', ?_⟩,
        fun d => by rw [show t = t' from funext fun i => d (.inr i) (by simp)]⟩⟩⟩
  · rw [Finset.card_image_of_injective (f := fun t => Sum.elim (fun a => (v t a : ℝ)) t) _ fun t t' e =>
      congrArg (· ∘ Sum.inr) e, Finset.card_map,
      Finset.card_univ] at this
    exact hc.not_ge this
  · exact hG ▸ mem _ (fun k x => F k (x ∘ .inr)) fun k =>
      ⟨(al.1 I L 0 D).2.2.1 _ _ _ (h2 k).1, (al.1 I L 0 D).2.2.1 _ _ _ (h2 k).2⟩
  · obtain ⟨H, a, b⟩ := core_arithmetic_eq_lem_18176 S _ (mem [] (fun k _ => F k (p ∘ .inr)) fun k => (h_step_hyp_3546 _ [] D 0 0 0).1 _)
    exact ⟨H, a, fun x => by rw [b, hG, tensorPower, Finset.sum_apply, Finset.sum_apply]; rfl⟩
  · obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hl
    exact ⟨(hP t ht).2 a, _, rfl⟩
  · rw [tensorPower] at d
    simpa using tensor_liouville_eq_of_cont_inj_lem wd core_arithmetic_le_lem_1694 y2 (fun n => h1 n _ _) (fun x => (g1 x).1) d

end

open MatrixLinearNs2372 MatrixLinearNs2372.MatrixLinearNs1428 OptimalSubvarieties Matrix
open CoreArithmeticNs1418 (E Le)

theorem tensor_liouville_iff_lem_66 {g r : ℕ} (z : complexAnalyticDef_90 (g + r)) : AnalyticAt ℂ (fun z : complexAnalyticDef_90 (g + r) => mvpolyPolySuppDef_10 (tau_2 (sym z))) z :=
  analyticAt_pi_iff.2 fun _ => cont_lt_lem_4 analyticAt_id _ _

theorem matrix_linear_mem_of_submodule_lem_110 {g r : ℕ} {T : ArtinGaloisNs1088 (g + r)} (h : T.IsSymm) : mvpolyPolySuppDef_10 (tau_2 T) ∈ ArtinGaloisNs2080 g ↔ T ∈ absDef_574 g r := by
  rw [ArtinGaloisNs2080, Set.mem_setOf_eq, matrix_eq_lem_2478 (A := tau_2 T) (h.submatrix _)]
  exact (and_iff_right h).symm

theorem tensor_liouville_eq_lem_346 (coe : CoreArithmeticNs1244) (exp_norm_eq_lem_26 : CoreArithmeticNs780) {g r : ℕ} (M : ℕ) {z : complexAnalyticDef_90 (g + r)} (h : sym z ∈ absDef_574 g r) (k : tensorLiouvilleDef_74 g r M) :
    AnalyticAt ℂ (fun z => OptimalSubvarieties.co M (sym z) k) z := by
  have m : ∀ (n : ℕ) (e : Fin n → Fin (g + r)) (i : Fin n), AnalyticAt ℂ
      (fun z : complexAnalyticDef_90 (g + r) => ((sym z).submatrix e (Fin.natAdd g) *ᵥ matrix_linear_eq_lem_120 k.1) i) z := fun n e i =>
    Finset.analyticAt_fun_sum .univ fun j _ =>
      (cont_lt_lem_4 analyticAt_id (e i) (Fin.natAdd g j)).mul (analyticAt_const (v := matrix_linear_eq_lem_120 k.1 j))
  have a := fun a b => (exp_norm_eq_lem_26 g 1 a b (fun _ => 1) (mvpolyPolySuppDef_10 (tau_2 (sym z)), (2 * Real.pi * Complex.I : ℂ) • submoduleDef_176 (sym z) *ᵥ matrix_linear_eq_lem_120 k.1)
    one_pos ⟨1, fun u => by simp⟩ ((matrix_linear_mem_of_submodule_lem_110 h.1).2 h)).1.comp_of_eq ((tensor_liouville_iff_lem_66 z).prod
      (analyticAt_pi_iff.2 fun i => (analyticAt_const (v := (2 * Real.pi * Complex.I : ℂ))).mul (m g (Fin.castAdd r) i))) rfl
  simp only [one_mul] at a
  rw [funext fun z => coe g r M (sym z) k (matrix_linear_eq_lem_8988 z)]
  exact (analyticAt_const.mul ((Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul
    (m r (Fin.natAdd g) i)).div_const)).cexp.mul (analyticAt_const.mul (a _ _))

theorem complex_analytic_eq_lem_220 (h_step_hyp_3546 : NormStruct40) (mvpolyPolyDef_574 : ArtinGaloisNs1714.IsCardLePred72) (prop_fld_68 : CoreArithmeticNs2978) : IsMatrixLinearEqPred1772 := by
  classical
  intro good coe exp_norm_eq_lem_26 core_arithmetic_eq_lem_12704 g M lv r R scheme_eq_lem_284 δ e ι MatrixLinearNs2718 β _ Y S v f Q he hY hf hQ hS hc
  obtain ⟨I, _, _, L, K, τ, s, c1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634, combinatoricsGraphDef_290, polynomial_rings_prop_lem_1164, matrix_linear_prop_lem_1382, matrix_linear_prop_lem_1058⟩ := core_arithmetic_eq_lem_12704 g r M _ R (good _ M lv.computable_eq_lem_30)
    ((CoreArithmeticNs1418.core_arithmetic_le_lem_5820 (by norm_num) M).trans scheme_eq_lem_284.1) scheme_eq_lem_284.2
  obtain ⟨F, f1, f2⟩ := mvpoly_poly_eq_zero_lem_160 (Set.range f)
  obtain ⟨F', witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := mvpoly_poly_eq_zero_lem_160 (Set.range Q)
  have h_le_hyp_9428 : CoreArithmeticNs1418.ContainsSpecialLinear (E 8 R) := (lv.absProdDef_2.mono ((CoreArithmeticNs1418.core_arithmetic_le_lem_4468 95 M).trans scheme_eq_lem_284.1)).E 8
  have coreArithmeticDef_306 : E 8 R ≤ E 9 R := CoreArithmeticNs1418.core_arithmetic_le_lem_5820 (by norm_num) R
  generalize E 8 R = b at c1 c2 matrix_linear_prop_lem_1382 matrix_linear_prop_lem_1058 h_le_hyp_9428 coreArithmeticDef_306
  generalize E 9 R = b' at hc coreArithmeticDef_306
  obtain ⟨X, x1, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_2382⟩ : ∃ X, δ + e + Fintype.card ι + b' ≤ X ∧ 2 * (δ * b) ≤ X ∧
      CoreArithmeticNs1418.absDef_436 (Fintype.card ι + 14 + 11) X = CoreArithmeticNs1418.absDef_436 (Fintype.card ι + 40) (δ + e + Fintype.card ι + b') :=
    ⟨CoreArithmeticNs1418.absDef_436 15 _, CoreArithmeticNs1418.core_arithmetic_le_lem_5336 _ _, (Le.mul Le.abelian_heights_le_lem_14 (Le.mul (j := 13) (Le.coreArithmeticDef_56 (by omega)) (Le.coreArithmeticDef_56 (by omega))))
      (h_le_hyp_9428.mono (by omega)), CoreArithmeticNs1418.abs_le_lem_1250 _ _ _⟩
  have IsMatrixSumEqPred2 : ∀ t, sym (mvpolyPolySuppDef_10 (τ t)) = τ t := fun t => matrix_eq_lem_2478 (combinatoricsGraphDef_290 t).1.1
  choose k linear_recurrence_eq_lem_320 linear_recurrence_eq_lem_844 using fun n : F => show ∃ k ≤ δ, n.1.IsHomogeneous k by
    obtain ⟨j, hj⟩ := f1 n.2
    exact hj ▸ (hf j).1
  choose! tt ht using fun p hp => polynomial_rings_prop_lem_1164 p (hS p hp).1
  obtain ⟨_, a1, _, a2, d, ζ, g1, g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278, artin_galois_eq_lem_1364, artin_galois_eq_lem_4184, matrix_linear_eq_lem_266⟩ := count_2 (N := F ⊕ F')
    (ψ := Sum.elim (fun n z => eval (OptimalSubvarieties.co M (sym z.2)) n.1) fun n z => eval (Sum.elim z.1 (matrix_linear_eq_lem_166 (sym z.2))) n.1)
    core_arithmetic_eq_lem_23974 MatrixLinearNs2726.A.matrix_linear_eq_lem_5176 h_step_hyp_3546 mvpolyPolyDef_574 K (y := fun t => mvpolyPolySuppDef_10 (τ t)) (continuous_pi fun p => matrix_linear_eq_lem_12938.matrix_elem _ _)
    (fun t t' h => combinatoricsGraphDef_634 ((IsMatrixSumEqPred2 t).symm.trans ((congrArg sym h).trans (IsMatrixSumEqPred2 t')))) (by
      rintro (n | n) d t
      · exact (AnalyticOnNhd.eval_mvPolynomial n.1 _ trivial).comp (analyticAt_pi_iff.2 fun i =>
          (tensor_liouville_eq_lem_346 coe exp_norm_eq_lem_26 M ((IsMatrixSumEqPred2 t).symm ▸ (combinatoricsGraphDef_290 t).1) i).comp_of_eq analyticAt_snd rfl)
      · refine (AnalyticOnNhd.eval_mvPolynomial n.1 _ trivial).comp (analyticAt_pi_iff.2 ?_)
        rintro (i | i)
        exacts [analyticAt_pi_iff.1 analyticAt_fst i, cont_lt_lem_4 analyticAt_snd _ _])
    (Sum.elim (fun i t => s t * OptimalSubvarieties.co M (τ t) i) fun (i : EuclideanPlaneR2 (g + r)) t => τ t i.1 i.2)
    (Sum.elim (fun n => rename (.inr ∘ .inl) n.1) fun n => rename (Sum.map id .inr) n.1)
    (by rintro (i | i); exacts [matrix_linear_prop_lem_1058 i, matrix_linear_prop_lem_1382 _ _]) (by
      rintro (n | n) <;> refine (totalDegree_rename_le _ _).trans ?_
      · exact (linear_recurrence_eq_lem_844 n).totalDegree_le.trans (linear_recurrence_eq_lem_320 n)
      · obtain ⟨j, hj⟩ := witt_subspace_eq_lem_336 n.2
        exact hj ▸ hQ j) (by
      rintro (n | n) d t <;> simp only [Sum.elim_inl, Sum.elim_inr, eval_rename, IsMatrixSumEqPred2]
      · exact (congrArg (· = 0) (artin_galois_eq_zero_of_mvpoly_poly_lem_26 (linear_recurrence_eq_lem_844 n) _ _)).to_iff.trans (mul_eq_zero_iff_left (pow_ne_zero _ (combinatoricsGraphDef_290 t).2))
      · exact (congrArg (eval · n.1 = 0) (funext fun o => by cases o <;> rfl)).to_iff)
    (le_trans (by norm_num) h_le_hyp_9428) core_arithmetic_le_lem_5742 (c2 _ .inr X (by omega) (by rw [Fintype.card_sum]; omega)) hY (S.image tt)
    (fun t => v (τ t)) (Finset.forall_mem_image.2 fun p hp => ⟨by
      rintro (n | n) <;> simp only [Sum.elim_inl, Sum.elim_inr, IsMatrixSumEqPred2] <;> rw [ht p hp]
      · obtain ⟨j, hj⟩ := f1 n.2
        exact hj ▸ (hS p hp).2.1 j
      · obtain ⟨j, hj⟩ := witt_subspace_eq_lem_336 n.2
        exact hj ▸ (hS p hp).2.2.1 j, (ht p hp).symm ▸ (hS p hp).2.2.2⟩) (by
      rw [Finset.card_image_of_injOn fun p hp q hq h => (ht p hp).symm.trans ((congrArg τ h).trans (ht q hq)),
        ← CoreArithmeticNs1418.inj_card_abs_le_lem, core_arithmetic_le_lem_2382]
      exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hY (one_div_le_one_div_of_le
        (Nat.cast_pos.2 he) (Nat.cast_le.2 (by omega)))) (Nat.cast_nonneg _)).trans_lt hc)
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 a1
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 a2
  have s0 : sym (ζ 0) = p := by rw [coreArithmeticDef_2204, IsMatrixSumEqPred2, ht p hp]
  obtain ⟨T, d', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402, val_fld_2500, val_fld_2352⟩ := OptimalSubvarieties.MatrixLinearNs826.polynomial_rings_prop_of_sum_lem_18 (d₀ := v q) (p := p)
    (Q := fun d T => T ∈ absDef_574 g r ∧ (∀ k, eval (OptimalSubvarieties.co M T) (f k) = 0) ∧ ∀ l, eval (Sum.elim d (matrix_linear_eq_lem_166 T)) (Q l) = 0)
    ⟨d, fun s => sym (ζ s), g1, cont_lt_lem_4 g2, s0, by rw [artin_galois_eq_lem_10278, ht q hq], fun h => artin_galois_eq_lem_1364 (h.mono fun s e =>
      (matrix_linear_eq_lem_5826 (e.trans s0.symm)).trans coreArithmeticDef_2204), (artin_galois_eq_lem_4184.and (((tensor_liouville_iff_lem_66 _).comp g2).continuousAt.eventually_mem
        ((prop_fld_68 g).1.mem_nhds ((matrix_linear_mem_of_submodule_lem_110 (matrix_linear_eq_lem_8988 _)).2 (s0 ▸ (hS p hp).1.1))))).mono fun s h =>
          ⟨matrix_linear_eq_lem_8988 _, (matrix_linear_mem_of_submodule_lem_110 (matrix_linear_eq_lem_8988 _)).1 h.2, fun k => f2 _ (fun n => h.1 (.inl n)) _ ⟨k, rfl⟩,
            fun l => core_arithmetic_exists_lem_182 _ (fun n => h.1 (.inr n)) _ ⟨l, rfl⟩⟩, matrix_linear_eq_lem_266⟩ one_pos
  exact ⟨p, hp, q, hq, T, d', ⟨fun i => mvpoly_poly_eq_lem_1986 i.1 i.2, fun t ht => (val_fld_2352 t ht).2.2.1⟩, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402, val_fld_2500,
    fun t ht => (val_fld_2352 t ht).2.2.2⟩

end ArtinGaloisNs298.C.TensorLiouvilleNs22
