import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs218MatrixLinear836

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace TensorLiouvilleNs66.MatrixLinearNs218.ComplexAnalyticFrameNs

noncomputable section

open Filter Topology TensorLiouvilleNs66.F TensorLiouvilleNs66.MatrixLinearNs218

theorem mvpoly_poly_eq_lem_470 {σ : Type} {P : MvPolynomial σ ℂ} {a b : σ → ℂ}
    (h : ∀ i ∈ P.vars, a i = b i) : MvPolynomial.eval a P = MvPolynomial.eval b P := by
  show MvPolynomial.eval₂ (RingHom.id ℂ) a P = MvPolynomial.eval₂ (RingHom.id ℂ) b P
  apply MvPolynomial.eval₂_congr
  intro i c hi hc
  exact h i ((MvPolynomial.mem_vars_iff_mem_support i).2 ⟨c, MvPolynomial.mem_support_iff.2 hc, hi⟩)

theorem complex_analytic_eventually_of_cont_lem_2 {φ : ℂ → ℂ} (hφ : ContinuousAt φ 0) {R : Set ℂ} (hR : R.Finite)
    (h : ∀ᶠ u in 𝓝 (0 : ℂ), φ u ∈ R) : ∀ᶠ u in 𝓝 (0 : ℂ), φ u = φ 0 := by
  have hc : IsClosed (R \ {φ 0}) := (hR.subset Set.sdiff_subset).isClosed
  have ho : (R \ {φ 0})ᶜ ∈ 𝓝 (φ 0) := hc.isOpen_compl.mem_nhds (by simp)
  filter_upwards [h, hφ.preimage_mem_nhds ho] with u h1 h2
  by_contra coeff_ne_zero_of_val_lem
  exact h2 ⟨h1, coeff_ne_zero_of_val_lem⟩

theorem mvpoly_poly_coeff_eq_lem_142 {ι : Type} [Fintype ι] [DecidableEq ι] (j : ι) (c : ι → ℂ)
    (P : MvPolynomial ι ℂ) :
    (MvPolynomial.aeval (fun e => if e = j then (Polynomial.X : Polynomial ℂ) else
      Polynomial.C (c e)) P).coeff (P.degreeOf j) = MvPolynomial.eval c (mvpolyPolySuppDef_66 j P) := by
  have e1 : MvPolynomial.aeval (fun e => if e = j then (Polynomial.X : Polynomial ℂ) else
      Polynomial.C (c e)) P = ∑ μ ∈ P.support, MvPolynomial.aeval (fun e => if e = j then
        (Polynomial.X : Polynomial ℂ) else Polynomial.C (c e)) (MvPolynomial.monomial μ (P.coeff μ)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
  rw [e1, Polynomial.finsetSum_coeff]
  unfold mvpolyPolySuppDef_66
  rw [map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (by simp),
    Finsupp.prod_fintype _ _ (by simp), ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  have h1 : ∏ i ∈ Finset.univ.erase j, (if i = j then (Polynomial.X : Polynomial ℂ) else
      Polynomial.C (c i)) ^ μ i = Polynomial.C (∏ i ∈ Finset.univ.erase j, c i ^ μ i) := by
    rw [map_prod]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [if_neg (Finset.ne_of_mem_erase hi), map_pow]
  have h2 : ∏ i ∈ Finset.univ.erase j, c i ^ (Finsupp.update μ j 0) i =
      ∏ i ∈ Finset.univ.erase j, c i ^ μ i :=
    Finset.prod_congr rfl fun i hi => by rw [Finsupp.update_apply, if_neg (Finset.ne_of_mem_erase hi)]
  rw [h1, h2, if_pos rfl, Finsupp.update_apply, if_pos rfl, pow_zero, one_mul,
    Polynomial.algebraMap_eq, mul_left_comm, ← Polynomial.C_mul, mul_comm,
    Polynomial.coeff_C_mul_X_pow]
  by_cases h : μ j = P.degreeOf j
  · rw [if_pos h.symm, if_pos h]
  · rw [if_neg (Ne.symm h), if_neg h]

theorem complex_analytic_eq_lem_728 {ι : Type} [DecidableEq ι] (j : ι) {μ ν : ι →₀ ℕ} (hj : μ j = ν j)
    (h : Finsupp.update μ j 0 = Finsupp.update ν j 0) : μ = ν := by
  ext i
  by_cases hi : i = j
  · subst hi
    exact hj
  · have := congrArg (fun f : ι →₀ ℕ => f i) h
    simp only [Finsupp.update_apply, if_neg hi] at this
    exact this

theorem complex_analytic_ne_zero_of_mvpoly_poly_lem_2 {ι : Type} [DecidableEq ι] (j : ι) {G : MvPolynomial ι ℂ} (hG : G ≠ 0) :
    mvpolyPolySuppDef_66 j G ≠ 0 := by
  have coeff_ne_zero_of_val_lem : G.support.Nonempty := MvPolynomial.support_nonempty.2 hG
  obtain ⟨core_arithmetic_ne_zero_lem_264, hμ0, hsup⟩ := Finset.exists_mem_eq_sup G.support coeff_ne_zero_of_val_lem (fun μ => μ j)
  have hd : core_arithmetic_ne_zero_lem_264 j = G.degreeOf j := by rw [MvPolynomial.degreeOf_eq_sup, hsup]
  have hmem : core_arithmetic_ne_zero_lem_264 ∈ G.support.filter (fun μ => μ j = G.degreeOf j) := Finset.mem_filter.2 ⟨hμ0, hd⟩
  intro h0
  have hc := congrArg (fun p : MvPolynomial _ _ => p.coeff (Finsupp.update core_arithmetic_ne_zero_lem_264 j 0)) h0
  unfold mvpolyPolySuppDef_66 at hc
  rw [MvPolynomial.coeff_sum, Finset.sum_eq_single core_arithmetic_ne_zero_lem_264, MvPolynomial.coeff_monomial, if_pos rfl,
    MvPolynomial.coeff_zero] at hc
  · exact (MvPolynomial.mem_support_iff.1 hμ0) hc
  · intro μ hμ hne'
    rw [MvPolynomial.coeff_monomial, if_neg]
    intro heq
    apply hne'
    refine complex_analytic_eq_lem_728 j ?_ heq
    rw [(Finset.mem_filter.1 hμ).2, hd]
  · intro h
    exact absurd hmem h

theorem complex_analytic_subset_of_mvpoly_poly_lem {ι : Type} [DecidableEq ι] (j : ι) (G : MvPolynomial ι ℂ) :
    (mvpolyPolySuppDef_66 j G).vars ⊆ G.vars.erase j := by
  unfold mvpolyPolySuppDef_66
  refine (MvPolynomial.vars_sum_subset _ _).trans ?_
  refine Finset.biUnion_subset.2 fun μ hμ => ?_
  have hμs := (Finset.mem_filter.1 hμ).1
  by_cases hc : G.coeff μ = 0
  · rw [hc, map_zero]
    simp
  · rw [MvPolynomial.vars_monomial hc, Finsupp.support_update_zero]
    intro i hi
    rw [Finset.mem_erase] at hi ⊢
    exact ⟨hi.1, (MvPolynomial.mem_vars_iff_mem_support i).2 ⟨μ, hμs, hi.2⟩⟩

theorem tot_deg_le_of_mvpoly_poly_lem_322 {ι : Type} [DecidableEq ι] (j : ι) (G : MvPolynomial ι ℂ) :
    (mvpolyPolySuppDef_66 j G).totalDegree ≤ G.totalDegree := by
  unfold mvpolyPolySuppDef_66
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun μ hμ => ?_)
  have hμs := (Finset.mem_filter.1 hμ).1
  refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
  have h1 := Finsupp.sum_update_add μ j 0 (fun _ e => e) (fun _ => rfl) (fun _ _ _ => rfl)
  have h2 := MvPolynomial.le_totalDegree hμs
  show (Finsupp.update μ j 0).sum (fun _ e => e) ≤ _
  omega

theorem mvpoly_poly_eq_lem_680 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {σ : Type}
    (P : MvPolynomial σ ℂ) {φ : E → σ → ℂ} {x : E} (hφ : ∀ i, AnalyticAt ℂ (fun v => φ v i) x) :
    AnalyticAt ℂ (fun v => MvPolynomial.eval (φ v) P) x := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using analyticAt_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (hφ i)

def mvpolyPolyIdealDef_32 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {σ : Type} (φ : E → σ → ℂ)
    (x0 : E) : Ideal (MvPolynomial σ ℂ) where
  carrier := {F | ∀ᶠ v in 𝓝 x0, MvPolynomial.eval (φ v) F = 0}
  zero_mem' := Filter.Eventually.of_forall fun v => by simp
  add_mem' := by
    intro F G hF hG
    filter_upwards [hF, hG] with v h1 h2
    simp [h1, h2]
  smul_mem' := by
    intro c F hF
    filter_upwards [hF] with v h1
    simp [h1]

theorem mvpoly_poly_iff_lem_82 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {σ : Type}
    {φ : E → σ → ℂ} {x0 : E} {F : MvPolynomial σ ℂ} :
    F ∈ mvpolyPolyIdealDef_32 φ x0 ↔ ∀ᶠ v in 𝓝 x0, MvPolynomial.eval (φ v) F = 0 := Iff.rfl

theorem prime_prop_lem_28 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {σ : Type} [Finite σ]
    {φ : E → σ → ℂ} {x0 : E} (hφ : ∀ i, AnalyticAt ℂ (fun v => φ v i) x0) :
    (mvpolyPolyIdealDef_32 φ x0).IsPrime := by
  refine ⟨?_, ?_⟩
  · rw [Ideal.ne_top_iff_one]
    intro h
    rw [mvpoly_poly_iff_lem_82] at h
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := h.exists
    simp at core_arithmetic_eq_lem_15176
  · intro F G hFG
    rw [mvpoly_poly_iff_lem_82] at hFG ⊢
    rw [mvpoly_poly_iff_lem_82]
    have hA : ∀ᶠ v in 𝓝 x0, ∀ i, AnalyticAt ℂ (fun v => φ v i) v :=
      Filter.eventually_all.2 fun i => (hφ i).eventually_analyticAt
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hA.and hFG)
    have h_le_hyp_1628 : Metric.ball x0 ε ∈ 𝓝 x0 := Metric.ball_mem_nhds x0 hε
    have h_analytic_hyp_8 : AnalyticOnNhd ℂ (fun v => MvPolynomial.eval (φ v) F) (Metric.ball x0 ε) :=
      fun v core_arithmetic_eq_lem_15176 => mvpoly_poly_eq_lem_680 F (hball v core_arithmetic_eq_lem_15176).1
    have h_analytic_hyp_20 : AnalyticOnNhd ℂ (fun v => MvPolynomial.eval (φ v) G) (Metric.ball x0 ε) :=
      fun v core_arithmetic_eq_lem_15176 => mvpoly_poly_eq_lem_680 G (hball v core_arithmetic_eq_lem_15176).1
    by_cases hF : ∀ᶠ v in 𝓝 x0, MvPolynomial.eval (φ v) F = 0
    · exact Or.inl hF
    · right
      refine Filter.mem_of_superset h_le_hyp_1628 fun v core_arithmetic_eq_lem_15176 => ?_
      by_contra hG
      have h_cont_hyp_150 : ∀ᶠ u in 𝓝 v, MvPolynomial.eval (φ u) G ≠ 0 :=
        (h_analytic_hyp_20 v core_arithmetic_eq_lem_15176).continuousAt.eventually_ne hG
      have h_step_hyp_38258 : (fun u => MvPolynomial.eval (φ u) F) =ᶠ[𝓝 v] 0 := by
        filter_upwards [h_cont_hyp_150, Metric.isOpen_ball.mem_nhds core_arithmetic_eq_lem_15176] with u h1 h2
        have h3 := (hball u h2).2
        rw [map_mul] at h3
        exact (mul_eq_zero.1 h3).resolve_right h1
      have h_zmod_eq_hyp_14 := h_analytic_hyp_8.eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball x0 ε).isPreconnected core_arithmetic_eq_lem_15176 h_step_hyp_38258
      exact hF (Filter.mem_of_superset h_le_hyp_1628 fun u hu => h_zmod_eq_hyp_14 hu)

theorem mvpoly_poly_eventually_lem_6 {a b : ℂ → ℂ} (ha : AnalyticAt ℂ a 0) (hb : AnalyticAt ℂ b 0)
    {P Q : MvPolynomial (Fin 2) ℂ} (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hPa : ∀ᶠ s in 𝓝 (0 : ℂ), MvPolynomial.eval ![s, a s] P = 0)
    (hQb : ∀ᶠ s in 𝓝 (0 : ℂ), MvPolynomial.eval ![s, b s] Q = 0) :
    ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ), MvPolynomial.eval ![a s, b s] H = 0 := by
  by_contra hcon
  push Not at hcon
  let φ : ℂ → Fin 3 → ℂ := fun s => ![s, a s, b s]
  have hφ : ∀ i, AnalyticAt ℂ (fun s => φ s i) 0 := by
    intro i
    fin_cases i
    · exact analyticAt_id
    · exact ha
    · exact hb
  let I := mvpolyPolyIdealDef_32 φ 0
  have hIp : I.IsPrime := prime_prop_lem_28 hφ
  let A := MvPolynomial (Fin 3) ℂ ⧸ I
  let mk : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] A := Ideal.Quotient.mkₐ ℂ I
  have artin_galois_eq_lem_782 : ∀ F, mk F = 0 ↔ F ∈ I := fun F => Ideal.Quotient.eq_zero_iff_mem
  have h_mvpoly_poly_hyp_116 : ∀ F, MvPolynomial.aeval (fun i => mk (MvPolynomial.X i)) F = mk F := fun F =>
    (congrArg (fun ψ : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] A => ψ F) (MvPolynomial.aeval_unique mk)).symm
  have h_eq_hyp_9790 : ∀ (f : Fin 2 → Fin 3) (H : MvPolynomial (Fin 2) ℂ),
      MvPolynomial.aeval (fun i => mk (MvPolynomial.X (f i))) H = mk (MvPolynomial.rename f H) := by
    intro f H
    rw [← h_mvpoly_poly_hyp_116, MvPolynomial.aeval_rename]
    rfl
  let h_step_hyp_7516 : A := mk (MvPolynomial.X 0)
  let α : A := mk (MvPolynomial.X 1)
  let β : A := mk (MvPolynomial.X 2)
  let M := AlgebraicIndependent.matroid ℂ A
  have matrix_linear_mem_lem_1702 : Transcendental ℂ h_step_hyp_7516 := by
    rintro ⟨p, hp, hp0⟩
    apply hp
    have h1 : Polynomial.aeval h_step_hyp_7516 p = mk (Polynomial.aeval (MvPolynomial.X 0) p) :=
      Polynomial.aeval_algHom_apply mk (MvPolynomial.X 0) p
    rw [h1, artin_galois_eq_lem_782, mvpoly_poly_iff_lem_82] at hp0
    have h2 : ∀ s, MvPolynomial.eval (φ s) (Polynomial.aeval (MvPolynomial.X 0) p) = p.eval s := by
      intro s
      have h3 := Polynomial.aeval_algHom_apply (MvPolynomial.aeval (R := ℂ) (φ s)) (MvPolynomial.X 0) p
      rw [MvPolynomial.aeval_X] at h3
      show (MvPolynomial.aeval (R := ℂ) (φ s)) _ = _
      rw [← h3, Polynomial.coe_aeval_eq_eval]
      rfl
    have hpa : AnalyticOnNhd ℂ (fun s => p.eval s) Set.univ := fun s _ =>
      (Polynomial.differentiable p).analyticAt s
    have hz := hpa.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
      (Set.mem_univ 0) (hp0.mono fun s hs => by
        show Polynomial.eval s p = 0
        rw [← h2 s]
        exact hs)
    exact Polynomial.funext fun r => by simpa using hz (Set.mem_univ r)
  have h_step_hyp_48452 : M.Indep {h_step_hyp_7516} := by
    rw [AlgebraicIndependent.matroid_indep_iff]
    exact (algebraicIndependent_unique_type_iff).2 matrix_linear_mem_lem_1702
  have polynomial_rings_eq_lem_148 : ∀ (c : A) (j : Fin 3) (R : MvPolynomial (Fin 2) ℂ), c = mk (MvPolynomial.X j) → R ≠ 0 →
      (∀ᶠ s in 𝓝 (0 : ℂ), MvPolynomial.eval ![s, φ s j] R = 0) → c ∈ M.closure {h_step_hyp_7516} := by
    intro c j R hc hR h_step_hyp_58844
    by_cases hcs : c = h_step_hyp_7516
    · rw [hcs]
      exact M.subset_closure {h_step_hyp_7516} (Set.subset_univ _) (Set.mem_singleton _)
    have hnot : ¬ AlgebraicIndepOn ℂ id (insert c {h_step_hyp_7516}) := by
      intro core_arithmetic_prop_lem_2620
      let gg : Fin 2 → (insert c {h_step_hyp_7516} : Set A) := ![⟨h_step_hyp_7516, by simp⟩, ⟨c, by simp⟩]
      have hgg : Function.Injective gg := by
        intro core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 h
        fin_cases core_arithmetic_le_lem_4728 <;> fin_cases core_arithmetic_le_lem_2850
        · rfl
        · exact absurd (congrArg Subtype.val h).symm hcs
        · exact absurd (congrArg Subtype.val h) hcs
        · rfl
      have h2 := core_arithmetic_prop_lem_2620.comp gg hgg
      have h3 : MvPolynomial.aeval ((fun x : (insert c {h_step_hyp_7516} : Set A) => id (x : A)) ∘ gg) R = 0 := by
        have e : ((fun x : (insert c {h_step_hyp_7516} : Set A) => id (x : A)) ∘ gg) =
            fun i => mk (MvPolynomial.X (![0, j] i)) := by
          funext i
          fin_cases i
          · rfl
          · exact hc
        rw [e, h_eq_hyp_9790, artin_galois_eq_lem_782, mvpoly_poly_iff_lem_82]
        refine h_step_hyp_58844.mono fun s hs => ?_
        rw [MvPolynomial.eval_rename]
        have e2 : φ s ∘ ![0, j] = ![s, φ s j] := by
          funext i
          fin_cases i <;> rfl
        rw [e2]
        exact hs
      exact hR ((algebraicIndependent_iff.1 h2) R h3)
    rw [AlgebraicIndepOn.insert_iff (by simpa using hcs)] at hnot
    have matrix_linear_ne_zero_lem_686 : IsAlgebraic (Algebra.adjoin ℂ (id '' {h_step_hyp_7516})) c := by
      by_contra h
      exact hnot ⟨h_step_hyp_48452, h⟩
    rw [AlgebraicIndependent.matroid_closure_eq]
    rw [Set.image_id] at matrix_linear_ne_zero_lem_686
    exact matrix_linear_ne_zero_lem_686
  have hα := polynomial_rings_eq_lem_148 α 1 P rfl hP (hPa.mono fun s hs => hs)
  have hβ := polynomial_rings_eq_lem_148 β 2 Q rfl hQ (hQb.mono fun s hs => hs)
  have sumDef_588 : AlgebraicIndependent ℂ ![α, β] := by
    rw [algebraicIndependent_iff]
    intro H hH
    have e : ![α, β] = fun i => mk (MvPolynomial.X (![1, 2] i)) := by
      funext i
      fin_cases i <;> rfl
    rw [e, h_eq_hyp_9790, artin_galois_eq_lem_782, mvpoly_poly_iff_lem_82] at hH
    by_contra h_ne_zero_hyp_280
    exact hcon H h_ne_zero_hyp_280 (hH.mono fun s hs => by
      rw [MvPolynomial.eval_rename] at hs
      have e2 : φ s ∘ ![1, 2] = ![a s, b s] := by
        funext i
        fin_cases i <;> rfl
      rw [e2] at hs
      exact fun h => h hs)
  have coeff_ne_zero_of_val_lem : α ≠ β := fun h => by
    have := sumDef_588.injective (a₁ := 0) (a₂ := 1) (by simpa using h)
    exact absurd this (by decide)
  have hrange : Set.range ![α, β] = {α, β} := by
    ext c
    simp only [Matrix.range_cons, Matrix.range_empty, Set.union_empty, Set.mem_union,
      Set.mem_singleton_iff, Set.mem_insert_iff]
  have h_step_hyp_21348 : M.Indep {α, β} := by
    rw [← hrange, AlgebraicIndependent.matroid_indep_iff]
    exact sumDef_588.to_subtype_range
  have h1 : M.eRk {α, β} = 2 := by rw [h_step_hyp_21348.eRk_eq_encard, Set.encard_pair coeff_ne_zero_of_val_lem]
  have h2 : M.eRk {α, β} ≤ 1 := by
    calc M.eRk {α, β} ≤ M.eRk (M.closure {h_step_hyp_7516}) :=
          M.eRk_mono (Set.pair_subset hα hβ)
      _ = M.eRk {h_step_hyp_7516} := M.eRk_closure_eq _
      _ ≤ ({h_step_hyp_7516} : Set A).encard := M.eRk_le_encard _
      _ = 1 := Set.encard_singleton _
  rw [h1] at h2
  exact absurd h2 (by decide)

theorem complex_analytic_eq_lem_144 {W E F : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedAddCommGroup E]
    [NormedSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (Φ : E →ₗ[ℂ] F) {u : W → E} {w : W} (hu : AnalyticAt ℂ u w) :
    AnalyticAt ℂ (fun s => Φ (u s)) w := by
  have h := (LinearMap.toContinuousLinearMap Φ).analyticAt (u w)
  have h2 := h.comp hu
  simpa [Function.comp_def] using h2

theorem complex_analytic_eq_lem_696 {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] {PolynomialRingsNs1072 ℓ : ℕ} (j : Fin PolynomialRingsNs1072)
    {u : W → X PolynomialRingsNs1072 ℓ} {w : W} (hu : AnalyticAt ℂ u w) : AnalyticAt ℂ (fun s => (u s).1 j) w := by
  have := complex_analytic_eq_lem_144 ((LinearMap.proj j).comp (LinearMap.fst ℂ (Fin PolynomialRingsNs1072 → ℂ) (Fin ℓ → ℂ))) hu
  simpa using this
theorem mvpoly_poly_eq_lem_1508 {σ τ B : Type} [CommRing B] [Algebra ℂ B] (ψ : σ → MvPolynomial τ ℂ)
    (z : τ → B) (P : MvPolynomial σ ℂ) :
    MvPolynomial.aeval z (MvPolynomial.aeval ψ P) =
      MvPolynomial.aeval (fun i => MvPolynomial.aeval z (ψ i)) P := by
  have h := congrArg (fun φ : MvPolynomial σ ℂ →ₐ[ℂ] B => φ P)
    (MvPolynomial.comp_aeval (R := ℂ) (f := ψ) (MvPolynomial.aeval z))
  exact h

theorem mvpoly_poly_eq_lem_284 {σ τ : Type} (ψ : σ → MvPolynomial τ ℂ) (z : τ → ℂ)
    (P : MvPolynomial σ ℂ) :
    MvPolynomial.eval z (MvPolynomial.aeval ψ P) =
      MvPolynomial.eval (fun i => MvPolynomial.eval z (ψ i)) P := by
  show MvPolynomial.aeval z (MvPolynomial.aeval ψ P) =
    MvPolynomial.aeval (fun i => MvPolynomial.aeval z (ψ i)) P
  exact mvpoly_poly_eq_lem_1508 ψ z P

theorem complex_analytic_eq_zero_of_mvpoly_poly_lem_24 {ι : Type} [DecidableEq ι] {k : ℕ} {T' : ℝ} (hT' : T' ≠ 0) {h_step_hyp_48394 : Fin k → ι}
    (hinj : Function.Injective h_step_hyp_48394) (MatrixLinearNs1222 base : ι → ℂ) {h_step_hyp_49008 : (Fin k → ℂ) → ι → ℂ}
    (matrix_eq_zero_lem_168 : ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), ∀ i,
      h_step_hyp_49008 v (h_step_hyp_48394 i) = MatrixLinearNs1222 (h_step_hyp_48394 i) + ((T' : ℝ) : ℂ) * (base (h_step_hyp_48394 i) + v i))
    {F : MvPolynomial ι ℂ} (h_ne_zero_hyp_400 : F.vars ⊆ Finset.univ.image h_step_hyp_48394)
    (hF : ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), MvPolynomial.eval (h_step_hyp_49008 v) F = 0) : F = 0 := by
  classical
  let w : (Fin k → ℂ) → ι → ℂ := fun v e =>
    if h : ∃ i, h_step_hyp_48394 i = e then MatrixLinearNs1222 e + ((T' : ℝ) : ℂ) * (base e + v h.choose) else 0
  have hw : ∀ v i, w v (h_step_hyp_48394 i) = MatrixLinearNs1222 (h_step_hyp_48394 i) + ((T' : ℝ) : ℂ) * (base (h_step_hyp_48394 i) + v i) := by
    intro v i
    have h : ∃ i', h_step_hyp_48394 i' = h_step_hyp_48394 i := ⟨i, rfl⟩
    simp only [w, dif_pos h]
    rw [hinj h.choose_spec]
  have h_step_hyp_48690 : ∀ (a b : ι → ℂ), (∀ i, a (h_step_hyp_48394 i) = b (h_step_hyp_48394 i)) →
      MvPolynomial.eval a F = MvPolynomial.eval b F := by
    intro a b hab
    apply mvpoly_poly_eq_lem_470
    intro e he
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (h_ne_zero_hyp_400 he)
    exact hab i
  have han : AnalyticOnNhd ℂ (fun v => MvPolynomial.eval (w v) F) Set.univ := by
    intro v _
    apply mvpoly_poly_eq_lem_680
    intro e
    by_cases h : ∃ i, h_step_hyp_48394 i = e
    · simp only [w, dif_pos h]
      have hp : AnalyticAt ℂ (fun v : Fin k → ℂ => v h.choose) v :=
        (ContinuousLinearMap.proj h.choose : (Fin k → ℂ) →L[ℂ] ℂ).analyticAt v
      exact analyticAt_const.add (analyticAt_const.mul (analyticAt_const.add hp))
    · simp only [w, dif_neg h]
      exact analyticAt_const
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : (fun v => MvPolynomial.eval (w v) F) =ᶠ[𝓝 0] 0 := by
    filter_upwards [matrix_eq_zero_lem_168, hF] with v h1 h2
    rw [Pi.zero_apply, ← h2]
    exact h_step_hyp_48690 _ _ fun i => by rw [hw, h1]
  have hz := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ 0) matrix_linear_eq_of_mvpoly_poly_lem_12
  apply MvPolynomial.funext
  intro a
  rw [map_zero]
  have h_closed_hyp_40 : ((T' : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hT'
  let va : Fin k → ℂ := fun i => (a (h_step_hyp_48394 i) - MatrixLinearNs1222 (h_step_hyp_48394 i)) / ((T' : ℝ) : ℂ) - base (h_step_hyp_48394 i)
  have hva : ∀ i, a (h_step_hyp_48394 i) = w va (h_step_hyp_48394 i) := by
    intro i
    rw [hw]
    have hq := mul_div_cancel₀ (a (h_step_hyp_48394 i) - MatrixLinearNs1222 (h_step_hyp_48394 i)) h_closed_hyp_40
    simp only [va]
    linear_combination (-1 : ℂ) * hq
  rw [h_step_hyp_48690 a (w va) hva]
  exact hz (Set.mem_univ va)

theorem card_le_of_mvpoly_poly_lem_44 (hC : TensorLiouvilleNs66.B.MvpolyPolyCardStruct34) {ι : Type} [Fintype ι] [DecidableEq ι] (ConvexMeasureNs1902 : Finset ι)
    (δ : ℕ) (hδ : 1 ≤ δ) (G : ι → MvPolynomial ι ℂ)
    (hG : ∀ j, j ∉ ConvexMeasureNs1902 → G j ≠ 0 ∧ (G j).vars ⊆ insert j ConvexMeasureNs1902 ∧ (G j).totalDegree ≤ δ)
    (Ps : Finset (Ideal (MvPolynomial ι ℂ)))
    (hPs : ∀ P ∈ Ps, P.IsPrime ∧ (∀ j, j ∉ ConvexMeasureNs1902 → G j ∈ P) ∧
      ∀ F : MvPolynomial ι ℂ, F.vars ⊆ ConvexMeasureNs1902 → F ∈ P → F = 0) :
    Ps.card ≤ δ ^ (Fintype.card ι) := by
  have hG' : ∀ j, j ∉ ConvexMeasureNs1902 → G j ≠ 0 ∧
      G j ∈ MvPolynomial.supported ℂ (insert j (↑ConvexMeasureNs1902 : Set ι)) ∧
      MvPolynomial.degreeOf j (G j) ≤ δ := by
    intro j hj
    obtain ⟨h1, h2, h3⟩ := hG j hj
    refine ⟨h1, ?_, (MvPolynomial.degreeOf_le_totalDegree (G j) j).trans h3⟩
    rw [MvPolynomial.mem_supported, ← Finset.coe_insert]
    exact Finset.coe_subset.mpr h2
  obtain ⟨hfin, hcard⟩ := hC ι ConvexMeasureNs1902 δ G hG'
  have hsub : (↑Ps : Set (Ideal (MvPolynomial ι ℂ))) ⊆ TensorLiouvilleNs66.B.mvpolyPolyIdealDef_40 ConvexMeasureNs1902 G := by
    intro P hP
    obtain ⟨h1, h2, h3⟩ := hPs P hP
    simp only [TensorLiouvilleNs66.B.mvpolyPolyIdealDef_40, Set.mem_ofPred_eq]
    refine ⟨h1, h2, fun f hf hfP => h3 f ?_ hfP⟩
    rw [MvPolynomial.mem_supported] at hf
    exact Finset.coe_subset.mp hf
  calc Ps.card = (↑Ps : Set (Ideal (MvPolynomial ι ℂ))).ncard := (Set.ncard_coe_finset Ps).symm
    _ ≤ (TensorLiouvilleNs66.B.mvpolyPolyIdealDef_40 ConvexMeasureNs1902 G).ncard := Set.ncard_le_ncard hsub hfin
    _ ≤ δ ^ (Fintype.card ι - ConvexMeasureNs1902.card) := hcard
    _ ≤ δ ^ (Fintype.card ι) := Nat.pow_le_pow_right hδ (Nat.sub_le _ _)

section frame

variable {M : ArtinGaloisNs80} {T : ℕ → ℝ} {S : ArtinGaloisNs56 M.K 0} {g : MatrixLinearNs920 M}
  {Λ : Submodule ℚ (Fin M.K → ℚ)} {Pm : M.ι → ℕ → MvPolynomial M.ι ℂ} {MatrixLinearNs718 : MatrixLinearNs70 M}

theorem complex_analytic_eq_lem_682 {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] (hF : MatrixLinearNs718.Spec T S g Λ Pm)
    (m : ℕ) {u : W → X MatrixLinearNs718.PolynomialRingsNs1072 MatrixLinearNs718.ℓ} {w : W} (hu : AnalyticAt ℂ u w) (e : M.ι) :
    AnalyticAt ℂ (fun s => MatrixLinearNs718.combinatoricsGraphDef_260 m (u s) e) w := by
  have complexAnalyticDef_42 : (fun s => MatrixLinearNs718.combinatoricsGraphDef_260 m (u s) e) =
      fun s => (MatrixLinearNs718.matrixLinearDef_936 m e : ℂ) + ((T m : ℝ) : ℂ) * (u s).1 (MatrixLinearNs718.eg e) :=
    funext fun s => hF.prop_fld_564 m _ e
  rw [complexAnalyticDef_42]
  exact analyticAt_const.add (analyticAt_const.mul (complex_analytic_eq_lem_696 _ hu))

theorem cont_eventually_lem (hF : MatrixLinearNs718.Spec T S g Λ Pm) :
    ∀ᶠ m in PolynomialRingsNs2228, ∀ x ∈ S m, ∀ y : ℂ → X MatrixLinearNs718.PolynomialRingsNs1072 MatrixLinearNs718.ℓ, ContinuousAt y 0 → y 0 = MatrixLinearNs718.emb m x →
      (∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, MatrixLinearNs718.f i m (y s) = 0) ∧ MatrixLinearNs718.h m (y s) = MatrixLinearNs718.h m (MatrixLinearNs718.emb m x) ∧
        MatrixLinearNs718.combinatoricsGraphDef_260 m (y s) = MatrixLinearNs718.combinatoricsGraphDef_260 m (MatrixLinearNs718.emb m x) ∧ MatrixLinearNs718.zeta m (y s) = MatrixLinearNs718.zeta m (MatrixLinearNs718.emb m x)) →
      ∀ᶠ s in 𝓝 (0 : ℂ), y s = MatrixLinearNs718.emb m x := by
  filter_upwards [hF.core_arithmetic_eq_lem_5498] with m hm
  intro x hx y hy hy0 matrix_linear_eq_of_mvpoly_poly_lem_12
  have hx' : MatrixLinearNs718.emb m x ∈ MatrixLinearNs718.CombinatoricsGraphNs800 S m := by
    unfold MatrixLinearNs70.CombinatoricsGraphNs800
    exact Finset.mem_image_of_mem _ hx
  have ht : Tendsto y (𝓝 0) (𝓝 (MatrixLinearNs718.emb m x)) := by
    rw [← hy0]
    exact hy.tendsto
  filter_upwards [ht.eventually (hm _ hx'), matrix_linear_eq_of_mvpoly_poly_lem_12] with s hs1 det_eq_lem_132
  exact hs1 det_eq_lem_132.1 det_eq_lem_132.2.1 det_eq_lem_132.2.2.1 det_eq_lem_132.2.2.2

theorem complex_analytic_prop_of_mvpoly_poly_lem_4 (hF : MatrixLinearNs718.Spec T S g Λ Pm) (m : ℕ) (x : X M.K 0) (hx : x ∈ S m) (k : ℕ)
    (h_step_hyp_48394 : Fin k → M.ι) (hinj : Function.Injective h_step_hyp_48394) (y : ℂ → X MatrixLinearNs718.PolynomialRingsNs1072 MatrixLinearNs718.ℓ)
    (v : Fin k → ℂ)
    (h_eventually_hyp_136 : ∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, MatrixLinearNs718.f i m (y s) = 0) ∧
      ∀ i, (y s).1 (MatrixLinearNs718.eg (h_step_hyp_48394 i)) = (MatrixLinearNs718.emb m x).1 (MatrixLinearNs718.eg (h_step_hyp_48394 i)) + s * v i)
    (hLc : ∀ j, j ∉ Finset.univ.image h_step_hyp_48394 → (Pm j m).vars ⊆ insert j (Finset.univ.image h_step_hyp_48394) ∧
      MvPolynomial.eval (matrixLinearDef_836 (g m x)) (mvpolyPolySuppDef_66 j (Pm j m)) ≠ 0)
    (e : M.ι) : ∃ P : MvPolynomial (Fin 2) ℂ, P ≠ 0 ∧
      ∀ᶠ s in 𝓝 (0 : ℂ), MvPolynomial.eval ![s, MatrixLinearNs718.combinatoricsGraphDef_260 m (y s) e] P = 0 := by
  classical
  set ConvexMeasureNs1902 := Finset.univ.image h_step_hyp_48394 with h_lt_hyp_1466
  set c := MatrixLinearNs718.combinatoricsGraphDef_260 m (MatrixLinearNs718.emb m x) with hc
  have hcx : c = matrixLinearDef_836 (g m x) := by rw [hc, hF.prop_fld_654 m x hx]
  let β : M.ι → ℂ := fun e' =>
    if h : ∃ i, h_step_hyp_48394 i = e' then ((T m : ℝ) : ℂ) * v h.choose else 0
  have hβ : ∀ i, β (h_step_hyp_48394 i) = ((T m : ℝ) : ℂ) * v i := by
    intro i
    have h : ∃ i', h_step_hyp_48394 i' = h_step_hyp_48394 i := ⟨i, rfl⟩
    simp only [β, dif_pos h]
    rw [hinj h.choose_spec]
  have matrix_eq_zero_lem_168 : ∀ᶠ s in 𝓝 (0 : ℂ), ∀ e' ∈ ConvexMeasureNs1902, MatrixLinearNs718.combinatoricsGraphDef_260 m (y s) e' = c e' + β e' * s := by
    filter_upwards [h_eventually_hyp_136] with s hs
    intro e' matrix_linear_eq_zero_lem_1192
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 matrix_linear_eq_zero_lem_1192
    rw [hc, hF.prop_fld_564, hF.prop_fld_564, hs.2 i, hβ]
    ring
  by_cases he : e ∈ ConvexMeasureNs1902
  · refine ⟨MvPolynomial.X 1 - MvPolynomial.C (c e) - MvPolynomial.C (β e) * MvPolynomial.X 0,
      ?_, ?_⟩
    · intro h0
      have h1 := congrArg (MvPolynomial.eval ![0, c e + 1]) h0
      simp at h1
    · filter_upwards [matrix_eq_zero_lem_168] with s hs
      simp [hs e he]
  · obtain ⟨h_ne_zero_hyp_400, hlc⟩ := hLc e he
    let ψ : M.ι → MvPolynomial (Fin 2) ℂ := fun e' =>
      if e' = e then MvPolynomial.X 1 else MvPolynomial.C (c e') + MvPolynomial.C (β e') * MvPolynomial.X 0
    refine ⟨MvPolynomial.aeval ψ (Pm e m), ?_, ?_⟩
    · intro h0
      have h1 := congrArg (MvPolynomial.aeval (R := ℂ) ![(0 : Polynomial ℂ), Polynomial.X]) h0
      rw [mvpoly_poly_eq_lem_1508, map_zero] at h1
      have e2 : (fun e' => MvPolynomial.aeval ![(0 : Polynomial ℂ), Polynomial.X] (ψ e')) =
          fun e' => if e' = e then (Polynomial.X : Polynomial ℂ) else Polynomial.C (c e') := by
        funext e'
        by_cases h : e' = e
        · simp [ψ, h]
        · simp [ψ, h]
      rw [e2] at h1
      apply hlc
      rw [← hcx, ← mvpoly_poly_coeff_eq_lem_142, h1, Polynomial.coeff_zero]
    · filter_upwards [h_eventually_hyp_136, matrix_eq_zero_lem_168] with s hs hJs
      rw [mvpoly_poly_eq_lem_284]
      obtain ⟨i0, matrix_linear_eq_zero_lem_1390⟩ := hF.prop_fld_1592 e
      rw [← hs.1 i0, matrix_linear_eq_zero_lem_1390]
      apply mvpoly_poly_eq_lem_470
      intro e' matrix_linear_eq_zero_lem_1192
      rcases Finset.mem_insert.1 (h_ne_zero_hyp_400 matrix_linear_eq_zero_lem_1192) with h | h
      · subst h
        simp [ψ]
      · by_cases h' : e' = e
        · subst h'
          simp [ψ]
        · simp only [ψ, if_neg h']
          rw [hJs e' h]
          simp [mul_comm]

theorem complex_analytic_prop_of_inj_lem_2 (hF : MatrixLinearNs718.Spec T S g Λ Pm) (m : ℕ) (x : X M.K 0) (hx : x ∈ S m) (k : ℕ)
    (h_step_hyp_48394 : Fin k → M.ι) (hinj : Function.Injective h_step_hyp_48394) (Θ : (Fin k → ℂ) → X MatrixLinearNs718.PolynomialRingsNs1072 MatrixLinearNs718.ℓ)
    (hΘ : AnalyticAt ℂ Θ 0) (h_le_hyp_6660 : Θ 0 = MatrixLinearNs718.emb m x)
    (h_eventually_hyp_80 : ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), (∀ i, MatrixLinearNs718.f i m (Θ v) = 0) ∧
      MatrixLinearNs718.h m (Θ v) = MatrixLinearNs718.h m (MatrixLinearNs718.emb m x) ∧
      ∀ i, (Θ v).1 (MatrixLinearNs718.eg (h_step_hyp_48394 i)) = (MatrixLinearNs718.emb m x).1 (MatrixLinearNs718.eg (h_step_hyp_48394 i)) + v i)
    (hLc : ∀ j, j ∉ Finset.univ.image h_step_hyp_48394 → (Pm j m).vars ⊆ insert j (Finset.univ.image h_step_hyp_48394) ∧
      MvPolynomial.eval (matrixLinearDef_836 (g m x)) (mvpolyPolySuppDef_66 j (Pm j m)) ≠ 0)
    (h_exists_hyp_154 : ∃ (h_step_hyp_4124 : Fin M.K → ℂ) (abelianHeightsDef_72 : X MatrixLinearNs718.PolynomialRingsNs1072 MatrixLinearNs718.ℓ →ₗ[ℂ] (Fin M.K → ℂ)),
      ∀ x, MatrixLinearNs718.zeta m x = h_step_hyp_4124 + abelianHeightsDef_72 x)
    (h_step_hyp_24072 : ∀ y : ℂ → X MatrixLinearNs718.PolynomialRingsNs1072 MatrixLinearNs718.ℓ, AnalyticAt ℂ y 0 → y 0 = MatrixLinearNs718.emb m x →
      (∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, MatrixLinearNs718.f i m (y s) = 0) ∧ MatrixLinearNs718.h m (y s) = MatrixLinearNs718.h m (MatrixLinearNs718.emb m x)) →
      ¬ (∀ᶠ s in 𝓝 (0 : ℂ), MatrixLinearNs718.zeta m (y s) = x.1) →
      (∀ e e' : M.ι, ∃ H : MvPolynomial (Fin 2) ℂ, H ≠ 0 ∧ ∀ᶠ s in 𝓝 (0 : ℂ),
        MvPolynomial.eval ![MatrixLinearNs718.combinatoricsGraphDef_260 m (y s) e, MatrixLinearNs718.combinatoricsGraphDef_260 m (y s) e'] H = 0) →
      IsMvpolyPolyEventuallyPred4 M m x.1)
    (hnA : ¬ IsMvpolyPolyEventuallyPred4 M m x.1) :
    ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), MatrixLinearNs718.zeta m (Θ v) = x.1 := by
  obtain ⟨h_step_hyp_4124, abelianHeightsDef_72, hζ⟩ := h_exists_hyp_154
  by_contra hnc
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hΘ.eventually_analyticAt.and h_eventually_hyp_80)
  have hex : ∃ v ∈ Metric.ball (0 : Fin k → ℂ) (ε / 2), MatrixLinearNs718.zeta m (Θ v) ≠ x.1 := by
    by_contra h
    push Not at h
    exact hnc (Metric.eventually_nhds_iff_ball.2 ⟨ε / 2, by linarith, h⟩)
  obtain ⟨v, core_arithmetic_eq_lem_15176, witt_subspace_prop_lem_538⟩ := hex
  let y : ℂ → X MatrixLinearNs718.PolynomialRingsNs1072 MatrixLinearNs718.ℓ := fun s => Θ (s • v)
  have hmem : ∀ s ∈ Metric.ball (0 : ℂ) 2, s • v ∈ Metric.ball (0 : Fin k → ℂ) ε := by
    intro s hs
    rw [Metric.mem_ball, dist_zero_right] at hs core_arithmetic_eq_lem_15176 ⊢
    rw [norm_smul]
    nlinarith [norm_nonneg s, norm_nonneg v]
  have hyA : ∀ s ∈ Metric.ball (0 : ℂ) 2, AnalyticAt ℂ y s := fun s hs =>
    AnalyticAt.comp (g := Θ) (f := fun s : ℂ => s • v) (hball _ (hmem s hs)).1
      (analyticAt_id.smul analyticAt_const)
  have hy0 : y 0 = MatrixLinearNs718.emb m x := by simp [y, h_le_hyp_6660]
  have matrixLinearDef_1242 : Tendsto (fun s : ℂ => s • v) (𝓝 0) (𝓝 0) := by
    have hc : Continuous fun s : ℂ => s • v := continuous_id.smul continuous_const
    simpa only [zero_smul] using hc.tendsto 0
  have h_eventually_hyp_136 := matrixLinearDef_1242.eventually h_eventually_hyp_80
  have h_mem_hyp_1634 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 2 := Metric.mem_ball_self (by norm_num)
  apply hnA
  refine h_step_hyp_24072 y (hyA 0 h_mem_hyp_1634) hy0 (h_eventually_hyp_136.mono fun s hs => ⟨hs.1, hs.2.1⟩) ?_ ?_
  · intro deriv_card_coeff_prop_lem
    have h_mem_hyp_1534 : AnalyticOnNhd ℂ (fun s => MatrixLinearNs718.zeta m (y s)) (Metric.ball 0 2) := by
      intro s hs
      have e : (fun s => MatrixLinearNs718.zeta m (y s)) = fun s => h_step_hyp_4124 + abelianHeightsDef_72 (y s) := funext fun s => hζ _
      rw [e]
      exact analyticAt_const.add (complex_analytic_eq_lem_144 abelianHeightsDef_72 (hyA s hs))
    have h_zmod_eq_hyp_14 := h_mem_hyp_1534.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      (convex_ball (0 : ℂ) 2).isPreconnected h_mem_hyp_1634 deriv_card_coeff_prop_lem
    have h1 : (1 : ℂ) ∈ Metric.ball (0 : ℂ) 2 := by
      rw [Metric.mem_ball, dist_zero_right, norm_one]
      norm_num
    apply witt_subspace_prop_lem_538
    have := h_zmod_eq_hyp_14 h1
    simpa [y] using this
  · intro e e'
    have h_eventually_hyp_192 : ∀ᶠ s in 𝓝 (0 : ℂ), (∀ i, MatrixLinearNs718.f i m (y s) = 0) ∧
        ∀ i, (y s).1 (MatrixLinearNs718.eg (h_step_hyp_48394 i)) = (MatrixLinearNs718.emb m x).1 (MatrixLinearNs718.eg (h_step_hyp_48394 i)) + s * v i := by
      filter_upwards [h_eventually_hyp_136] with s hs
      refine ⟨hs.1, fun i => ?_⟩
      have := hs.2.2 i
      simpa [y] using this
    obtain ⟨P, hP, hPe⟩ := complex_analytic_prop_of_mvpoly_poly_lem_4 hF m x hx k h_step_hyp_48394 hinj y v h_eventually_hyp_192 hLc e
    obtain ⟨Q, hQ, hQe⟩ := complex_analytic_prop_of_mvpoly_poly_lem_4 hF m x hx k h_step_hyp_48394 hinj y v h_eventually_hyp_192 hLc e'
    exact mvpoly_poly_eventually_lem_6 (complex_analytic_eq_lem_682 hF m (hyA 0 h_mem_hyp_1634) e) (complex_analytic_eq_lem_682 hF m (hyA 0 h_mem_hyp_1634) e') hP hQ hPe hQe

theorem complex_analytic_prop_of_inj_lem_4 (hM : M.ConvexMeasureSitesNs2) (hF : MatrixLinearNs718.Spec T S g Λ Pm) (m : ℕ) (x : X M.K 0) (hx : x ∈ S m)
    (k : ℕ) (h_step_hyp_48394 : Fin k → M.ι) (hinj : Function.Injective h_step_hyp_48394) (hTm : T m ≠ 0)
    (Θ : (Fin k → ℂ) → X MatrixLinearNs718.PolynomialRingsNs1072 MatrixLinearNs718.ℓ) (hΘ : AnalyticAt ℂ Θ 0) (h_le_hyp_6660 : Θ 0 = MatrixLinearNs718.emb m x)
    (h_eventually_hyp_80 : ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), (∀ i, MatrixLinearNs718.f i m (Θ v) = 0) ∧
      MatrixLinearNs718.h m (Θ v) = MatrixLinearNs718.h m (MatrixLinearNs718.emb m x) ∧
      ∀ i, (Θ v).1 (MatrixLinearNs718.eg (h_step_hyp_48394 i)) = (MatrixLinearNs718.emb m x).1 (MatrixLinearNs718.eg (h_step_hyp_48394 i)) + v i)
    (deriv_card_coeff_prop_lem : ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), MatrixLinearNs718.zeta m (Θ v) = x.1)
    (h_step_hyp_16682 : ∀ᶠ x'' in 𝓝 (MatrixLinearNs718.emb m x), (∀ i, MatrixLinearNs718.f i m x'' = 0) →
      MatrixLinearNs718.h m x'' = MatrixLinearNs718.h m (MatrixLinearNs718.emb m x) → M.PolynomialRingsNs756 m (MatrixLinearNs718.combinatoricsGraphDef_260 m x'') (MatrixLinearNs718.zeta m x'')) :
    (mvpolyPolyIdealDef_32 (fun v => MatrixLinearNs718.combinatoricsGraphDef_260 m (Θ v)) 0).IsPrime ∧
    (∀ e, Pm e m ∈ mvpolyPolyIdealDef_32 (fun v => MatrixLinearNs718.combinatoricsGraphDef_260 m (Θ v)) 0) ∧
    (∀ F : MvPolynomial M.ι ℂ, F.vars ⊆ Finset.univ.image h_step_hyp_48394 →
      F ∈ mvpolyPolyIdealDef_32 (fun v => MatrixLinearNs718.combinatoricsGraphDef_260 m (Θ v)) 0 → F = 0) ∧
    (∀ l, M.R l m x.1 ∈ mvpolyPolyIdealDef_32 (fun v => MatrixLinearNs718.combinatoricsGraphDef_260 m (Θ v)) 0) ∧
    (∀ F ∈ mvpolyPolyIdealDef_32 (fun v => MatrixLinearNs718.combinatoricsGraphDef_260 m (Θ v)) 0,
      MvPolynomial.eval (matrixLinearDef_836 (g m x)) F = 0) := by
  refine ⟨prime_prop_lem_28 fun e => complex_analytic_eq_lem_682 hF m hΘ e, ?_, ?_, ?_, ?_⟩
  · intro e
    obtain ⟨i0, matrix_linear_eq_zero_lem_1390⟩ := hF.prop_fld_1592 e
    rw [mvpoly_poly_iff_lem_82]
    filter_upwards [h_eventually_hyp_80] with v core_arithmetic_eq_lem_15176
    show MvPolynomial.eval (MatrixLinearNs718.combinatoricsGraphDef_260 m (Θ v)) (Pm e m) = 0
    rw [← matrix_linear_eq_zero_lem_1390]
    exact core_arithmetic_eq_lem_15176.1 i0
  · intro F h_step_hyp_38258 h_eq_hyp_1120
    refine complex_analytic_eq_zero_of_mvpoly_poly_lem_24 hTm hinj (fun e => (MatrixLinearNs718.matrixLinearDef_936 m e : ℂ)) (fun e => (MatrixLinearNs718.emb m x).1 (MatrixLinearNs718.eg e))
      ?_ h_step_hyp_38258 h_eq_hyp_1120
    filter_upwards [h_eventually_hyp_80] with v core_arithmetic_eq_lem_15176
    intro i
    show MatrixLinearNs718.combinatoricsGraphDef_260 m (Θ v) (h_step_hyp_48394 i) = (MatrixLinearNs718.matrixLinearDef_936 m (h_step_hyp_48394 i) : ℂ) +
      ((T m : ℝ) : ℂ) * ((MatrixLinearNs718.emb m x).1 (MatrixLinearNs718.eg (h_step_hyp_48394 i)) + v i)
    rw [hF.prop_fld_564, core_arithmetic_eq_lem_15176.2.2 i]
  · intro l
    rw [mvpoly_poly_iff_lem_82]
    have ht : Tendsto Θ (𝓝 0) (𝓝 (MatrixLinearNs718.emb m x)) := by
      rw [← h_le_hyp_6660]
      exact hΘ.continuousAt.tendsto
    filter_upwards [h_eventually_hyp_80, deriv_card_coeff_prop_lem, ht.eventually h_step_hyp_16682] with v core_arithmetic_eq_lem_15176 hz hA
    have hR := hM.abs_iff_lem_184 m _ _ (hA core_arithmetic_eq_lem_15176.1 core_arithmetic_eq_lem_15176.2.1) l
    rw [hz] at hR
    exact hR
  · intro F h_eq_hyp_1120
    have h0 : MvPolynomial.eval (MatrixLinearNs718.combinatoricsGraphDef_260 m (Θ 0)) F = 0 := (mvpoly_poly_iff_lem_82.1 h_eq_hyp_1120).self_of_nhds
    rw [h_le_hyp_6660, hF.prop_fld_654 m x hx] at h0
    exact h0

end frame

theorem complex_analytic_eq_lem_288 : TensorLiouvilleNs66.MatrixLinearNs218.IsMvpolyPolySubmoduleEqPred2 := by
  intro val_fld_2790 M T S g Λ Pm MatrixLinearNs718 k h_step_hyp_48394 hT h_step_hyp_52782 hF hLc S' hS' val_fld_6034 h_step_hyp_10822
  set ConvexMeasureNs1902 := Finset.univ.image h_step_hyp_48394 with h_lt_hyp_1466
  have h_eventually_hyp_34 : ∀ᶠ m in PolynomialRingsNs2228, ∀ j : M.ι, j ∉ ConvexMeasureNs1902 → ((Pm j m).vars ⊆ insert j ConvexMeasureNs1902 ∧
      ∀ x ∈ S m, MvPolynomial.eval (matrixLinearDef_836 (g m x)) (mvpolyPolySuppDef_66 j (Pm j m)) ≠ 0) := by
    refine Filter.eventually_all.2 fun j => ?_
    by_cases hj : j ∈ ConvexMeasureNs1902
    · exact Filter.Eventually.of_forall fun _ h => absurd hj h
    · exact (hLc j hj).mono fun m hm _ => hm
  obtain ⟨η, -, hcard⟩ := val_fld_6034
  obtain ⟨m, h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628⟩ := ((val_fld_2790 M T S g Λ Pm MatrixLinearNs718 hF).and (h_step_hyp_52782.and (h_eventually_hyp_34.and
    (h_step_hyp_10822.and (hcard.and (cont_eventually_lem hF)))))).exists
  have hpos : 0 < ((S' m).card : ℝ) :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith [hT.2 m]) η) h5
  obtain ⟨x', hx'⟩ := Finset.card_pos.1 (by exact_mod_cast hpos)
  have h_eq_hyp_4190 := hS' m hx'
  unfold MatrixLinearNs70.CombinatoricsGraphNs800 at h_eq_hyp_4190
  obtain ⟨x, hx, hxe⟩ := Finset.mem_image.1 h_eq_hyp_4190
  obtain ⟨y, hyA, hy0, h_step_hyp_37684, h_eventually_hyp_136⟩ := h4 x' hx'
  subst hxe
  have hyc : ContinuousAt y 0 := hyA.continuousAt
  set c := MatrixLinearNs718.combinatoricsGraphDef_260 m (MatrixLinearNs718.emb m x) with hc
  have hcx : c = matrixLinearDef_836 (g m x) := by rw [hc, hF.prop_fld_654 m x hx]
  have h_eventually_hyp_54 : ∀ᶠ u in 𝓝 (0 : ℂ), ∀ e ∈ ConvexMeasureNs1902, MatrixLinearNs718.combinatoricsGraphDef_260 m (y u) e = c e := by
    filter_upwards [h_eventually_hyp_136] with u hu
    intro e he
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 he
    rw [hc, hF.prop_fld_564, hF.prop_fld_564]
    have := congrFun hu.2.2 i
    simp only [Function.comp] at this
    rw [this]
  have h_step_hyp_1538 : ∀ e : M.ι, ∀ᶠ u in 𝓝 (0 : ℂ), MatrixLinearNs718.combinatoricsGraphDef_260 m (y u) e = c e := by
    intro e
    by_cases he : e ∈ ConvexMeasureNs1902
    · exact h_eventually_hyp_54.mono fun u hu => hu e he
    · obtain ⟨h_ne_zero_hyp_400, hlc⟩ := h3 e he
      have h_eq_hyp_2628 := hlc x hx
      set Q : Polynomial ℂ := MvPolynomial.aeval (fun e' => if e' = e then (Polynomial.X : Polynomial ℂ)
        else Polynomial.C (c e')) (Pm e m) with h_step_hyp_55996
      have hQ : Q ≠ 0 := by
        intro h0
        apply h_eq_hyp_2628
        rw [← hcx, ← mvpoly_poly_coeff_eq_lem_142, ← h_step_hyp_55996, h0, Polynomial.coeff_zero]
      have hφc : ContinuousAt (fun u => MatrixLinearNs718.combinatoricsGraphDef_260 m (y u) e) 0 := by
        have : (fun u => MatrixLinearNs718.combinatoricsGraphDef_260 m (y u) e) =
            fun u => (MatrixLinearNs718.matrixLinearDef_936 m e : ℂ) + ((T m : ℝ) : ℂ) * (y u).1 (MatrixLinearNs718.eg e) :=
          funext fun u => hF.prop_fld_564 m _ e
        rw [this]
        exact continuousAt_const.add (continuousAt_const.mul
          ((continuous_apply _).continuousAt.comp (continuous_fst.continuousAt.comp hyc)))
      have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ᶠ u in 𝓝 (0 : ℂ), MatrixLinearNs718.combinatoricsGraphDef_260 m (y u) e ∈ {a : ℂ | Q.IsRoot a} := by
        filter_upwards [h_eventually_hyp_136, h_eventually_hyp_54] with u hu matrix_eq_zero_lem_168
        obtain ⟨i0, matrix_linear_eq_zero_lem_1390⟩ := hF.prop_fld_1592 e
        have h0 : MvPolynomial.eval (MatrixLinearNs718.combinatoricsGraphDef_260 m (y u)) (Pm e m) = 0 := by
          rw [← matrix_linear_eq_zero_lem_1390]
          exact hu.1 i0
        show Polynomial.eval _ Q = 0
        rw [← Polynomial.coe_aeval_eq_eval, h_step_hyp_55996, ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
        rw [← h0, ← MvPolynomial.coe_aeval_eq_eval]
        apply mvpoly_poly_eq_lem_470
        intro i hi
        rcases Finset.mem_insert.1 (h_ne_zero_hyp_400 hi) with h | h
        · subst h
          simp
        · by_cases h_eq_hyp_2712 : i = e
          · subst h_eq_hyp_2712
            simp
          · simp only [if_neg h_eq_hyp_2712, Polynomial.coe_aeval_eq_eval, Polynomial.eval_C]
            exact (matrix_eq_zero_lem_168 i h).symm
      have := complex_analytic_eventually_of_cont_lem_2 hφc (Polynomial.finite_setOfPred_isRoot hQ) witt_subspace_prop_of_mvpoly_poly_lem_138
      refine this.mono fun u hu => ?_
      rw [hu, hy0]
  have matrix_linear_mem_lem_2216 : ∀ᶠ u in 𝓝 (0 : ℂ), MatrixLinearNs718.combinatoricsGraphDef_260 m (y u) = MatrixLinearNs718.combinatoricsGraphDef_260 m (MatrixLinearNs718.emb m x) := by
    filter_upwards [Filter.eventually_all.2 h_step_hyp_1538] with u hu
    funext e
    exact hu e
  apply (h2 x hx).2
  refine h1 x hx y hyA hy0 ?_ ?_ ?_
  · exact h_eventually_hyp_136.mono fun u hu => ⟨hu.1, hu.2.1⟩
  · intro hz
    have h_step_hyp_19990 := core_arithmetic_eq_lem_23628 x hx y hyc hy0 ((h_eventually_hyp_136.and (matrix_linear_mem_lem_2216.and hz)).mono fun u hu =>
      ⟨hu.1.1, hu.1.2.1, hu.2.1, by rw [hu.2.2, hF.prop_fld_1870 m x hx]⟩)
    apply h_step_hyp_37684
    rw [Filter.EventuallyEq.deriv_eq (f := fun _ => MatrixLinearNs718.emb m x) h_step_hyp_19990]
    exact deriv_const _ _
  · intro e e'
    refine ⟨MvPolynomial.X 0 - MvPolynomial.C (c e), ?_, matrix_linear_mem_lem_2216.mono fun u hu => by simp [hu, hc]⟩
    intro h0
    have h1 := congrArg (MvPolynomial.eval (fun _ => c e + 1)) h0
    simp at h1

theorem complex_analytic_eq_lem_490 : TensorLiouvilleNs66.MatrixLinearNs218.IsMvpolyPolyCardExistsPred8 := by
  intro h_step_hyp_47394 M T S g k ConvexMeasureNs1902 hT h_step_hyp_52782 val_fld_6034 h_step_hyp_25732 hcard
  classical
  obtain ⟨δ, hδ, hrel⟩ := h_step_hyp_25732
  let IsMvpolyPolyDerivExistsPred14 : M.ι → ℕ → MvPolynomial M.ι ℂ → Prop := fun j m G =>
    G ≠ 0 ∧ G.vars ⊆ insert j ConvexMeasureNs1902 ∧ G.totalDegree ≤ δ ∧
      ∀ x ∈ S m, MvPolynomial.eval (matrixLinearDef_836 (g m x)) G = 0
  let MatrixLinearNs556 : M.ι → ℕ → MvPolynomial M.ι ℂ := fun j m =>
    if h : j ∉ ConvexMeasureNs1902 ∧ ∃ G, IsMvpolyPolyDerivExistsPred14 j m G then h.2.choose else 0
  have h_measurable_hyp_90 : ∀ j, j ∉ ConvexMeasureNs1902 → ∀ᶠ m in PolynomialRingsNs2228, IsMvpolyPolyDerivExistsPred14 j m (MatrixLinearNs556 j m) := by
    intro j hj
    have matrix_eq_zero_lem_168 : IsMvpolyPolyTotDegEventuallyPred2 δ S g (insert j ConvexMeasureNs1902) := hrel _ (by rw [Finset.card_insert_of_notMem hj, hcard])
    refine matrix_eq_zero_lem_168.mono fun m hm => ?_
    have hh : j ∉ ConvexMeasureNs1902 ∧ ∃ G, IsMvpolyPolyDerivExistsPred14 j m G := ⟨hj, hm⟩
    simp only [MatrixLinearNs556, dif_pos hh]
    exact hh.2.choose_spec
  have IsPolyCoeffNatDegLePred6 : ∀ e m, (MatrixLinearNs556 e m).totalDegree ≤ δ := by
    intro e m
    by_cases hh : e ∉ ConvexMeasureNs1902 ∧ ∃ G, IsMvpolyPolyDerivExistsPred14 e m G
    · simp only [MatrixLinearNs556, dif_pos hh]
      exact hh.2.choose_spec.2.2.1
    · simp only [MatrixLinearNs556, dif_neg hh, MvPolynomial.totalDegree_zero]
      exact Nat.zero_le _
  let F : Option M.ι → CoreArithmeticStruct102 (X M.K 0) := fun o m =>
    match o with
    | none => (S m).filter fun x => ∀ j, j ∉ ConvexMeasureNs1902 →
        MvPolynomial.eval (matrixLinearDef_836 (g m x)) (mvpolyPolySuppDef_66 j (MatrixLinearNs556 j m)) ≠ 0
    | some j => (S m).filter fun x => j ∉ ConvexMeasureNs1902 ∧
        MvPolynomial.eval (matrixLinearDef_836 (g m x)) (mvpolyPolySuppDef_66 j (MatrixLinearNs556 j m)) = 0
  have hcov : ∀ᶠ m in PolynomialRingsNs2228, ∀ x ∈ S m, ∃ o, x ∈ F o m := by
    refine Filter.Eventually.of_forall fun m x hx => ?_
    by_cases h : ∀ j, j ∉ ConvexMeasureNs1902 → MvPolynomial.eval (matrixLinearDef_836 (g m x)) (mvpolyPolySuppDef_66 j (MatrixLinearNs556 j m)) ≠ 0
    · exact ⟨none, Finset.mem_filter.2 ⟨hx, h⟩⟩
    · push Not at h
      obtain ⟨j, hj, h0⟩ := h
      exact ⟨some j, Finset.mem_filter.2 ⟨hx, hj, h0⟩⟩
  obtain ⟨o, S', hsub, h_step_hyp_29132, hF⟩ := h_step_hyp_47394 (X M.K 0) T hT.1 S (Option M.ι) F val_fld_6034 hcov
  refine ⟨S', hsub, h_step_hyp_29132, ?_⟩
  cases o with
  | none =>
    right
    refine ⟨MatrixLinearNs556, δ, hδ, IsPolyCoeffNatDegLePred6, ?_, ?_⟩
    · intro e
      by_cases he : e ∈ ConvexMeasureNs1902
      · refine Filter.Eventually.of_forall fun m x _ => ?_
        have hh : ¬ (e ∉ ConvexMeasureNs1902 ∧ ∃ G, IsMvpolyPolyDerivExistsPred14 e m G) := fun h => h.1 he
        simp only [MatrixLinearNs556, dif_neg hh, map_zero]
      · exact (h_measurable_hyp_90 e he).mono fun m hm x hx => hm.2.2.2 x (hsub m hx)
    · intro j hj
      refine (h_measurable_hyp_90 j hj).mono fun m hm => ⟨hm.2.1, fun x hx => ?_⟩
      exact (Finset.mem_filter.1 (hF m hx)).2 j hj
  | some j =>
    left
    by_cases hj : j ∈ ConvexMeasureNs1902
    · exfalso
      have h_step_hyp_31142 : S' = fun _ => (∅ : Finset (X M.K 0)) := by
        funext m
        refine Finset.eq_empty_of_forall_notMem fun x hx => ?_
        exact (Finset.mem_filter.1 (hF m hx)).2.1 hj
      rw [h_step_hyp_31142] at h_step_hyp_29132
      exact core_arithmetic_eq_of_tendsto_lem_8 T hT.1 h_step_hyp_29132
    · refine ⟨δ, (h_measurable_hyp_90 j hj).mono fun m hm => ?_⟩
      refine ⟨mvpolyPolySuppDef_66 j (MatrixLinearNs556 j m), complex_analytic_ne_zero_of_mvpoly_poly_lem_2 j hm.1, ?_, (tot_deg_le_of_mvpoly_poly_lem_322 j _).trans hm.2.2.1,
        fun x hx => (Finset.mem_filter.1 (hF m hx)).2.2⟩
      intro i hi
      have hi' := complex_analytic_subset_of_mvpoly_poly_lem j _ hi
      rw [Finset.mem_erase] at hi'
      rcases Finset.mem_insert.1 (hm.2.1 hi'.2) with h | h
      · exact absurd h hi'.1
      · exact h

theorem complex_analytic_eq_lem_570 : TensorLiouvilleNs66.MatrixLinearNs218.IsMvpolyPolySubmoduleLePred := by
  intro hC val_fld_2790 h_step_hyp_47394 M T S g Λ Pm MatrixLinearNs718 k h_step_hyp_48394 δ hM hk hinj hT h_step_hyp_52782 hF hLc hδ IsPolyCoeffNatDegLePred6 S' hS' val_fld_6034 h_step_hyp_10822
  classical
  set ConvexMeasureNs1902 := Finset.univ.image h_step_hyp_48394 with h_lt_hyp_1466
  have h_eventually_hyp_34 : ∀ᶠ m in PolynomialRingsNs2228, ∀ j : M.ι, j ∉ ConvexMeasureNs1902 → ((Pm j m).vars ⊆ insert j ConvexMeasureNs1902 ∧
      ∀ x ∈ S m, MvPolynomial.eval (matrixLinearDef_836 (g m x)) (mvpolyPolySuppDef_66 j (Pm j m)) ≠ 0) := by
    refine Filter.eventually_all.2 fun j => ?_
    by_cases hj : j ∈ ConvexMeasureNs1902
    · exact Filter.Eventually.of_forall fun _ h => absurd hj h
    · exact (hLc j hj).mono fun m hm _ => hm
  obtain ⟨C0, hz⟩ := hF.prop_fld_524
  have hz' : ∀ᶠ m in PolynomialRingsNs2228, ∃ (h_step_hyp_4124 : Fin M.K → ℂ) (abelianHeightsDef_72 : X MatrixLinearNs718.PolynomialRingsNs1072 MatrixLinearNs718.ℓ →ₗ[ℂ] (Fin M.K → ℂ)),
      ∀ x, MatrixLinearNs718.zeta m x = h_step_hyp_4124 + abelianHeightsDef_72 x :=
    hz.mono fun m hm => by
      obtain ⟨h_step_hyp_4124, abelianHeightsDef_72, h1, -⟩ := hm
      exact ⟨h_step_hyp_4124, abelianHeightsDef_72, h1⟩
  let h_step_hyp_10594 : ℕ → X MatrixLinearNs718.PolynomialRingsNs1072 MatrixLinearNs718.ℓ → (Fin k → ℂ) → X MatrixLinearNs718.PolynomialRingsNs1072 MatrixLinearNs718.ℓ := fun m x' =>
    if h : TensorLiouvilleNs66.GL.IsMatrixLinearPropPred86 MatrixLinearNs718.f MatrixLinearNs718.h (MatrixLinearNs718.eg ∘ h_step_hyp_48394) m x' then h.choose else fun _ => x'
  let pc : ℕ → X MatrixLinearNs718.PolynomialRingsNs1072 MatrixLinearNs718.ℓ → Ideal (MvPolynomial M.ι ℂ) := fun m x' =>
    mvpolyPolyIdealDef_32 (fun v => MatrixLinearNs718.combinatoricsGraphDef_260 m (h_step_hyp_10594 m x' v)) 0
  have h_step_hyp_16078 : ArtinGaloisNs1778 (MatrixLinearNs718.pull S S') S := fun m x hx => (Finset.mem_filter.1 hx).1
  have matrix_linear_exists_lem_288 : ∀ᶠ m in PolynomialRingsNs2228, ∀ x ∈ MatrixLinearNs718.pull S S' m,
      (pc m (MatrixLinearNs718.emb m x)).IsPrime ∧ (∀ e, Pm e m ∈ pc m (MatrixLinearNs718.emb m x)) ∧
      (∀ F : MvPolynomial M.ι ℂ, F.vars ⊆ ConvexMeasureNs1902 → F ∈ pc m (MatrixLinearNs718.emb m x) → F = 0) ∧
      (∀ l, M.R l m x.1 ∈ pc m (MatrixLinearNs718.emb m x)) ∧
      (∀ F ∈ pc m (MatrixLinearNs718.emb m x), MvPolynomial.eval (matrixLinearDef_836 (g m x)) F = 0) := by
    filter_upwards [val_fld_2790 M T S g Λ Pm MatrixLinearNs718 hF, h_step_hyp_52782, h_eventually_hyp_34, h_step_hyp_10822, hF.encode, hz'] with m h1 h2 h3 h4 h5 core_arithmetic_eq_lem_23628
    intro x hx
    obtain ⟨hxS, h_eq_hyp_450⟩ := Finset.mem_filter.1 hx
    have val_fld_3886 : TensorLiouvilleNs66.GL.IsMatrixLinearPropPred86 MatrixLinearNs718.f MatrixLinearNs718.h (MatrixLinearNs718.eg ∘ h_step_hyp_48394) m (MatrixLinearNs718.emb m x) := h4 _ h_eq_hyp_450
    have hΘ : h_step_hyp_10594 m (MatrixLinearNs718.emb m x) = val_fld_3886.choose := by simp only [h_step_hyp_10594, dif_pos val_fld_3886]
    have hs := val_fld_3886.choose_spec
    rw [← hΘ] at hs
    obtain ⟨hA, h_ne_zero_hyp_1368, h_step_hyp_28428⟩ := hs
    have h_eventually_hyp_84 : ∀ᶠ v in 𝓝 (0 : Fin k → ℂ), (∀ i, MatrixLinearNs718.f i m (h_step_hyp_10594 m (MatrixLinearNs718.emb m x) v) = 0) ∧
        MatrixLinearNs718.h m (h_step_hyp_10594 m (MatrixLinearNs718.emb m x) v) = MatrixLinearNs718.h m (MatrixLinearNs718.emb m x) ∧
        ∀ i, (h_step_hyp_10594 m (MatrixLinearNs718.emb m x) v).1 (MatrixLinearNs718.eg (h_step_hyp_48394 i)) = (MatrixLinearNs718.emb m x).1 (MatrixLinearNs718.eg (h_step_hyp_48394 i)) + v i :=
      h_step_hyp_28428.mono fun v core_arithmetic_eq_lem_15176 => ⟨core_arithmetic_eq_lem_15176.1, core_arithmetic_eq_lem_15176.2.1, fun i => by
        have := congrFun core_arithmetic_eq_lem_15176.2.2 i
        simpa using this⟩
    have h_step_hyp_47970 : ∀ j, j ∉ ConvexMeasureNs1902 → (Pm j m).vars ⊆ insert j ConvexMeasureNs1902 ∧
        MvPolynomial.eval (matrixLinearDef_836 (g m x)) (mvpolyPolySuppDef_66 j (Pm j m)) ≠ 0 :=
      fun j hj => ⟨(h3 j hj).1, (h3 j hj).2 x hxS⟩
    have deriv_card_coeff_prop_lem := complex_analytic_prop_of_inj_lem_2 hF m x hxS k h_step_hyp_48394 hinj (h_step_hyp_10594 m (MatrixLinearNs718.emb m x)) hA h_ne_zero_hyp_1368 h_eventually_hyp_84 h_step_hyp_47970 core_arithmetic_eq_lem_23628
      (h1 x hxS) (h2 x hxS).2
    have hx' : MatrixLinearNs718.emb m x ∈ MatrixLinearNs718.CombinatoricsGraphNs800 S m := Finset.mem_image_of_mem _ hxS
    have hTm : T m ≠ 0 := (by linarith [hT.2 m] : (0 : ℝ) < T m).ne'
    exact complex_analytic_prop_of_inj_lem_4 hM hF m x hxS k h_step_hyp_48394 hinj hTm (h_step_hyp_10594 m (MatrixLinearNs718.emb m x)) hA h_ne_zero_hyp_1368 h_eventually_hyp_84 deriv_card_coeff_prop_lem
      (h5 _ hx')
  have hne' : ∀ᶠ m in PolynomialRingsNs2228, (S' m).Nonempty := by
    obtain ⟨η, -, hc⟩ := val_fld_6034
    filter_upwards [hc] with m hm
    have hpos : 0 < ((S' m).card : ℝ) :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith [hT.2 m]) η) hm
    exact Finset.card_pos.1 (by exact_mod_cast hpos)
  let Ps : ℕ → Finset (Ideal (MvPolynomial M.ι ℂ)) := fun m =>
    (MatrixLinearNs718.pull S S' m).image fun x => pc m (MatrixLinearNs718.emb m x)
  have hcard : ∀ᶠ m in PolynomialRingsNs2228, (Ps m).card ≤ δ ^ (Fintype.card M.ι) := by
    filter_upwards [matrix_linear_exists_lem_288, h_eventually_hyp_34, hne'] with m hm hlc hnm
    obtain ⟨x', hx'⟩ := hnm
    have h_eq_hyp_4190 := hS' m hx'
    unfold MatrixLinearNs70.CombinatoricsGraphNs800 at h_eq_hyp_4190
    obtain ⟨x0, h_step_hyp_17540, -⟩ := Finset.mem_image.1 h_eq_hyp_4190
    refine card_le_of_mvpoly_poly_lem_44 hC ConvexMeasureNs1902 δ hδ (fun j => Pm j m) ?_ (Ps m) ?_
    · intro j hj
      refine ⟨?_, (hlc j hj).1, IsPolyCoeffNatDegLePred6 j m⟩
      intro h0
      have h_deriv_hyp_28 : Pm j m = 0 := h0
      apply (hlc j hj).2 x0 h_step_hyp_17540
      rw [h_deriv_hyp_28]
      simp [mvpolyPolySuppDef_66]
    · intro P hP
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hP
      obtain ⟨hp1, hp2, hp3, -, -⟩ := hm x hx
      exact ⟨hp1, fun j _ => hp2 j, fun F h_step_hyp_38258 h_eq_hyp_1120 => hp3 F h_step_hyp_38258 h_eq_hyp_1120⟩
  set K := δ ^ (Fintype.card M.ι) with hK
  let col : ℕ → X M.K 0 → ℕ := fun m x => min ((Ps m).toList.idxOf (pc m (MatrixLinearNs718.emb m x))) K
  let MatrixLinearNs1762 : Fin (K + 1) → CoreArithmeticStruct102 (X M.K 0) := fun i m =>
    (MatrixLinearNs718.pull S S' m).filter fun x => col m x = i.val
  have hcov : ∀ᶠ m in PolynomialRingsNs2228, ∀ x ∈ MatrixLinearNs718.pull S S' m, ∃ i, x ∈ MatrixLinearNs1762 i m :=
    Filter.Eventually.of_forall fun m x hx =>
      ⟨⟨col m x, Nat.lt_succ_of_le (min_le_right _ _)⟩, Finset.mem_filter.2 ⟨hx, rfl⟩⟩
  have h_step_hyp_8516 : ContainsSpecialLinear T (MatrixLinearNs718.pull S S') := by
    obtain ⟨η, hη, hc⟩ := val_fld_6034
    refine ⟨η, hη, hc.mono fun m hm => le_trans hm ?_⟩
    have hsub : S' m ⊆ (MatrixLinearNs718.pull S S' m).image (MatrixLinearNs718.emb m) := by
      intro x' hx'
      have h_eq_hyp_4190 := hS' m hx'
      unfold MatrixLinearNs70.CombinatoricsGraphNs800 at h_eq_hyp_4190
      obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.1 h_eq_hyp_4190
      exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hxS, hx'⟩)
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_image_le
  obtain ⟨i, S'', hsub, h_step_hyp_39130, hFi⟩ :=
    h_step_hyp_47394 (X M.K 0) T hT.1 (MatrixLinearNs718.pull S S') (Fin (K + 1)) MatrixLinearNs1762 h_step_hyp_8516 hcov
  have h_eventually_hyp_50 : ∀ᶠ m in PolynomialRingsNs2228, (S'' m).Nonempty := by
    obtain ⟨η, -, hc⟩ := h_step_hyp_39130
    filter_upwards [hc] with m hm
    have hpos : 0 < ((S'' m).card : ℝ) :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith [hT.2 m]) η) hm
    exact Finset.card_pos.1 (by exact_mod_cast hpos)
  let p0 : ℕ → X M.K 0 := fun m => if h : (S'' m).Nonempty then h.choose else 0
  refine ⟨S'', fun m _ => g m (p0 m), hsub, h_step_hyp_39130, ?_, ?_⟩
  · filter_upwards [matrix_linear_exists_lem_288, h_step_hyp_52782, hcard, h_eventually_hyp_50] with m hm hR hc hn
    intro x hx
    have hp0 : p0 m ∈ S'' m := by
      simp only [p0, dif_pos hn]
      exact hn.choose_spec
    have hxP := hsub m hx
    have h_eq_hyp_3022 := hsub m hp0
    have hxS := h_step_hyp_16078 m hxP
    have h_eq_hyp_1990 := h_step_hyp_16078 m h_eq_hyp_3022
    have h_step_hyp_62116 : pc m (MatrixLinearNs718.emb m x) ∈ (Ps m).toList :=
      Finset.mem_toList.2 (Finset.mem_image_of_mem _ hxP)
    have hm0 : pc m (MatrixLinearNs718.emb m (p0 m)) ∈ (Ps m).toList :=
      Finset.mem_toList.2 (Finset.mem_image_of_mem _ h_eq_hyp_3022)
    have hlt : ∀ P ∈ (Ps m).toList, (Ps m).toList.idxOf P ≤ K := fun P hP =>
      (List.idxOf_lt_length_of_mem hP).le.trans (by rw [Finset.length_toList]; exact hc)
    have c1 := (Finset.mem_filter.1 (hFi m hx)).2
    have c2 := (Finset.mem_filter.1 (hFi m hp0)).2
    simp only [col, min_eq_left (hlt _ h_step_hyp_62116), min_eq_left (hlt _ hm0)] at c1 c2
    have h_step_hyp_50286 : pc m (MatrixLinearNs718.emb m x) = pc m (MatrixLinearNs718.emb m (p0 m)) :=
      (List.idxOf_inj h_step_hyp_62116).1 (c1.trans c2.symm)
    obtain ⟨h_step_hyp_22106, -⟩ := hR _ h_eq_hyp_1990
    obtain ⟨h_step_hyp_55412, h_step_hyp_53902⟩ := hR x hxS
    refine ⟨?_, h_step_hyp_53902⟩
    refine hM.swap m (g m x) (g m (p0 m)) x.1 (p0 m).1 h_step_hyp_55412 h_step_hyp_22106 fun l => ?_
    have hmem := (hm x hxP).2.2.2.1 l
    rw [h_step_hyp_50286] at hmem
    exact (hm _ h_eq_hyp_3022).2.2.2.2 _ hmem
  · filter_upwards [h_eventually_hyp_50] with m hn
    exact ⟨g m (p0 m), fun x _ => rfl⟩

theorem polynomial_rings_eventually_lem_18 {α : Type} {T : ℕ → ℝ} {S : CoreArithmeticStruct102 α} (hT : TensorLiouvilleNs66.GL.MatrixLinearNs1090 T) (hB : ContainsSpecialLinear T S) :
    ∀ᶠ m in PolynomialRingsNs2228, (S m).Nonempty := by
  obtain ⟨η, -, h⟩ := hB
  refine h.mono fun m hm => ?_
  have h1 : 0 < T m ^ η := Real.rpow_pos_of_pos (by linarith [hT.2 m]) η
  have h2 : (0 : ℝ) < ((S m).card : ℝ) := lt_of_lt_of_le h1 hm
  exact Finset.card_pos.mp (by exact_mod_cast h2)

theorem polynomial_rings_prop_lem_868 {α : Type} {S₁ S₂ S₃ : CoreArithmeticStruct102 α} (h₁ : ArtinGaloisNs1778 S₁ S₂) (h₂ : ArtinGaloisNs1778 S₂ S₃) :
    ArtinGaloisNs1778 S₁ S₃ :=
  fun m => (h₁ m).trans (h₂ m)

theorem polynomial_rings_prop_lem_616 {M : ArtinGaloisNs80} {S S' : ArtinGaloisNs56 M.K 0} {g : MatrixLinearNs920 M} (h : CoreArithmeticNs872 M S g) (hs : ArtinGaloisNs1778 S' S) :
    CoreArithmeticNs872 M S' g :=
  core_arithmetic_prop_lem_3008 h hs

theorem polynomial_rings_prop_lem_28 {M : ArtinGaloisNs80} {δ : ℕ} {S S' : ArtinGaloisNs56 M.K 0} {g : MatrixLinearNs920 M} {J : Finset M.ι}
    (h : IsMvpolyPolyTotDegEventuallyPred2 δ S g J) (hs : ArtinGaloisNs1778 S' S) : IsMvpolyPolyTotDegEventuallyPred2 δ S' g J :=
  h.mono fun m ⟨G, h1, h2, h3, h4⟩ => ⟨G, h1, h2, h3, fun x hx => h4 x (hs m hx)⟩

theorem polynomial_rings_prop_lem_1194 {M : ArtinGaloisNs80} {δ δ' : ℕ} {S : ArtinGaloisNs56 M.K 0} {g : MatrixLinearNs920 M} {J : Finset M.ι}
    (h : IsMvpolyPolyTotDegEventuallyPred2 δ S g J) (hd : δ ≤ δ') : IsMvpolyPolyTotDegEventuallyPred2 δ' S g J :=
  h.mono fun _ ⟨G, h1, h2, h3, h4⟩ => ⟨G, h1, h2, h3.trans hd, h4⟩

theorem polynomial_rings_prop_lem_366 {M : ArtinGaloisNs80} {k : ℕ} {S S' : ArtinGaloisNs56 M.K 0} {g : MatrixLinearNs920 M} (h : IsMvpolyPolyCardExistsPred52 S g k)
    (hs : ArtinGaloisNs1778 S' S) : IsMvpolyPolyCardExistsPred52 S' g k := by
  obtain ⟨δ, hδ, matrix_eq_zero_lem_168⟩ := h
  exact ⟨δ, hδ, fun J h_mem_hyp_1720 => polynomial_rings_prop_lem_28 (matrix_eq_zero_lem_168 J h_mem_hyp_1720) hs⟩

theorem polynomial_rings_prop_of_mvpoly_poly_lem_280 {M : ArtinGaloisNs80} {S S' : ArtinGaloisNs56 M.K 0} {g : MatrixLinearNs920 M}
    {Pm : M.ι → ℕ → MvPolynomial M.ι ℂ} {ConvexMeasureNs1902 : Finset M.ι} (h : IsMvpolyPolyPropPred118 S g Pm ConvexMeasureNs1902)
    (hs : ArtinGaloisNs1778 S' S) : IsMvpolyPolyPropPred118 S' g Pm ConvexMeasureNs1902 :=
  fun j hj => (h j hj).mono fun m hm => ⟨hm.1, fun x hx => hm.2 x (hs m hx)⟩

theorem polynomial_rings_not_lem_38 {M : ArtinGaloisNs80} {T : ℕ → ℝ} {S : ArtinGaloisNs56 M.K 0} {g : MatrixLinearNs920 M} (hT : TensorLiouvilleNs66.GL.MatrixLinearNs1090 T)
    (hB : ContainsSpecialLinear T S) (h : IsMatrixLinearExistsPred324 S g ∅) : False := by
  obtain ⟨δ, hδ⟩ := h
  obtain ⟨m, ⟨G, h_ne_zero_hyp_1506, h_step_hyp_25874, -, h_step_hyp_8710⟩, ⟨x, hx⟩⟩ := (hδ.and (polynomial_rings_eventually_lem_18 hT hB)).exists
  have hC : G = MvPolynomial.C (G.coeff 0) :=
    MvPolynomial.vars_eq_empty_iff_eq_C.mp (Finset.subset_empty.mp h_step_hyp_25874)
  have hz := h_step_hyp_8710 x hx
  rw [hC, MvPolynomial.eval_C] at hz
  apply h_ne_zero_hyp_1506
  rw [hC, hz, map_zero]

theorem polynomial_rings_eq_lem_2188 : TensorLiouvilleNs66.MatrixLinearNs218.IsCardEqPred10 := by
  intro absDef_436 polynomialRingsDef_124 pf pc n1 h_step_hyp_49808 h_step_hyp_35738 artin_galois_eq_lem_10278 h_step_hyp_10436 h_step_hyp_50858 h_step_hyp_9674 h_step_hyp_44390 h_step_hyp_45730 M T hM fr S g k ConvexMeasureNs1902 hT hR hB hK hk
  subst hk
  classical
  obtain ⟨S1, hs1, hB1, hc1⟩ := h_step_hyp_9674 pf M T S g ConvexMeasureNs1902.card ConvexMeasureNs1902 hT hR hB hK rfl
  have hR1 := polynomial_rings_prop_lem_616 hR hs1
  rcases hc1 with hrel | ⟨Pm, δ, hδ, IsPolyCoeffNatDegLePred6, h_mem_hyp_1406, hlc⟩
  · refine ⟨S1, hs1, hB1, ?_, Or.inl hrel⟩
    rcases Nat.eq_zero_or_pos ConvexMeasureNs1902.card with h0 | h0
    · exfalso
      rw [Finset.card_eq_zero] at h0
      subst h0
      exact polynomial_rings_not_lem_38 hT hB1 hrel
    · exact h0
  obtain ⟨PolynomialRingsNs136, h_le_hyp_1842, val_fld_3474, h_le_hyp_9894⟩ := n1 M.K T S1 hB1
  have h_step_hyp_53540 := polynomial_rings_prop_lem_616 hR1 h_le_hyp_1842
  obtain ⟨ArtinGaloisNs2390, MatrixLinearNs718, h_lt_hyp_2168, h_eq_hyp_5020, hF⟩ := fr PolynomialRingsNs136 g hT h_step_hyp_53540 val_fld_3474 h_le_hyp_9894 Pm δ IsPolyCoeffNatDegLePred6
    (fun e => core_arithmetic_prop_lem_3008 (h_mem_hyp_1406 e) h_le_hyp_1842)
  have h_eq_hyp_5282 := polynomial_rings_prop_lem_616 h_step_hyp_53540 h_lt_hyp_2168
  have h_step_hyp_63122 : ArtinGaloisNs1778 ArtinGaloisNs2390 S1 := polynomial_rings_prop_lem_868 h_lt_hyp_2168 h_le_hyp_1842
  have h_step_hyp_51898 : ArtinGaloisNs1778 ArtinGaloisNs2390 S := polynomial_rings_prop_lem_868 h_step_hyp_63122 hs1
  let h_step_hyp_48394 : Fin ConvexMeasureNs1902.card → M.ι := fun i => ((ConvexMeasureNs1902.equivFin.symm i : ConvexMeasureNs1902) : M.ι)
  have hJi : Function.Injective h_step_hyp_48394 := Subtype.val_injective.comp ConvexMeasureNs1902.equivFin.symm.injective
  have h_step_hyp_37242 : Finset.univ.image h_step_hyp_48394 = ConvexMeasureNs1902 := by
    ext e
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact (ConvexMeasureNs1902.equivFin.symm i).2
    · intro he
      exact ⟨ConvexMeasureNs1902.equivFin ⟨e, he⟩, by simp [h_step_hyp_48394]⟩
  have h_step_hyp_62620 : IsMvpolyPolyPropPred118 ArtinGaloisNs2390 g Pm (Finset.univ.image h_step_hyp_48394) := by
    rw [h_step_hyp_37242]
    exact polynomial_rings_prop_of_mvpoly_poly_lem_280 hlc h_step_hyp_63122
  obtain ⟨h_ne_zero_hyp_872, hInt, analyticMatrixDef⟩ := h_step_hyp_49808 M T ArtinGaloisNs2390 g (TensorLiouvilleNs66.GL.Loc T PolynomialRingsNs136) Pm MatrixLinearNs718 hT hF
  obtain ⟨S', hs', hB', hex⟩ := absDef_436 MatrixLinearNs718.PolynomialRingsNs1072 MatrixLinearNs718.ℓ MatrixLinearNs718.sum_le_lem_288 MatrixLinearNs718.val_fld_2394 ConvexMeasureNs1902.card T hT.1 (MatrixLinearNs718.CombinatoricsGraphNs800 ArtinGaloisNs2390) (h_ne_zero_hyp_872 h_eq_hyp_5020)
    hF.base MatrixLinearNs718.f hF.prop_fld_596 hF.prop_fld_484 MatrixLinearNs718.h hF.prop_fld_2002 (MatrixLinearNs718.eg ∘ h_step_hyp_48394) (hF.inj_fld.comp hJi)
    (hInt ConvexMeasureNs1902.card h_step_hyp_48394)
  obtain ⟨hps, h_step_hyp_24618⟩ := analyticMatrixDef S' hs' hB'
  have hpS : ArtinGaloisNs1778 (MatrixLinearNs718.pull ArtinGaloisNs2390 S') S := polynomial_rings_prop_lem_868 hps h_step_hyp_51898
  have hmax : ∀ v, v ∈ TensorLiouvilleNs66.GL.Loc T (MatrixLinearNs718.pull ArtinGaloisNs2390 S') → v ∉ TensorLiouvilleNs66.GL.Loc T PolynomialRingsNs136 → False := by
    intro v core_arithmetic_eq_lem_15176 h_eq_hyp_8526
    rw [h_le_hyp_9894 _ (polynomial_rings_prop_lem_868 hps h_lt_hyp_2168) h_step_hyp_24618] at core_arithmetic_eq_lem_15176
    exact h_eq_hyp_8526 core_arithmetic_eq_lem_15176
  rcases hex with hw | ⟨schemes_curves_mem_lem_272, hrel⟩ | ⟨h_ne_zero_hyp_608, val_fld_1682, polynomial_rings_eq_lem_148⟩ | h4 | ⟨schemes_curves_mem_lem_272, h5⟩
  ·
    obtain ⟨v, h_eq_hyp_8526, core_arithmetic_eq_lem_15176⟩ := h_step_hyp_35738 M T ArtinGaloisNs2390 g (TensorLiouvilleNs66.GL.Loc T PolynomialRingsNs136) Pm MatrixLinearNs718 hT hF S' hs' hw
    exact (hmax v core_arithmetic_eq_lem_15176 h_eq_hyp_8526).elim
  ·
    refine ⟨MatrixLinearNs718.pull ArtinGaloisNs2390 S', hpS, h_step_hyp_24618, schemes_curves_mem_lem_272, Or.inl ?_⟩
    have h2 := h_step_hyp_44390 M T ArtinGaloisNs2390 g (TensorLiouvilleNs66.GL.Loc T PolynomialRingsNs136) Pm MatrixLinearNs718 hT hF ConvexMeasureNs1902.card h_step_hyp_48394 hJi S' hs' hrel
    rwa [h_step_hyp_37242] at h2
  ·
    obtain ⟨v, h_eq_hyp_8526, core_arithmetic_eq_lem_15176⟩ := h_step_hyp_45730 M T ArtinGaloisNs2390 g (TensorLiouvilleNs66.GL.Loc T PolynomialRingsNs136) Pm MatrixLinearNs718 hT hF val_fld_1682.symm h_ne_zero_hyp_608 S' hs' polynomial_rings_eq_lem_148
    exact (hmax v core_arithmetic_eq_lem_15176 h_eq_hyp_8526).elim
  ·
    exact (h_step_hyp_10436 artin_galois_eq_lem_10278 M T ArtinGaloisNs2390 g (TensorLiouvilleNs66.GL.Loc T PolynomialRingsNs136) Pm MatrixLinearNs718 ConvexMeasureNs1902.card h_step_hyp_48394 hT h_eq_hyp_5282 hF h_step_hyp_62620 S' hs' hB' h4).elim
  ·
    obtain ⟨S'', g', hs'', h_le_hyp_15102, hR'', hC''⟩ := h_step_hyp_50858 polynomialRingsDef_124 artin_galois_eq_lem_10278 pf M T ArtinGaloisNs2390 g (TensorLiouvilleNs66.GL.Loc T PolynomialRingsNs136) Pm MatrixLinearNs718
      ConvexMeasureNs1902.card h_step_hyp_48394 δ hM schemes_curves_mem_lem_272 hJi hT h_eq_hyp_5282 hF h_step_hyp_62620 hδ IsPolyCoeffNatDegLePred6 S' hs' hB' h5
    exact ⟨S'', polynomial_rings_prop_lem_868 hs'' hpS, h_le_hyp_15102, schemes_curves_mem_lem_272, Or.inr ⟨g', hR'', hC''⟩⟩

theorem abs_mem_lem_390 : TensorLiouvilleNs66.MatrixLinearNs218.ConvexMeasureNs386 := by
  intro M T hL S g hT hR hB
  classical
  have h0 : ∀ (S : ArtinGaloisNs56 M.K 0) (g : MatrixLinearNs920 M), CoreArithmeticNs872 M S g → ContainsSpecialLinear T S → IsMvpolyPolyCardExistsPred52 S g 0 → False := by
    intro S g hR hB hK
    obtain ⟨_, _, _, h1, _⟩ := hL S g 0 ∅ hT hR hB hK Finset.card_empty
    omega
  have key : ∀ (k : ℕ) (S : ArtinGaloisNs56 M.K 0) (g : MatrixLinearNs920 M), CoreArithmeticNs872 M S g → ContainsSpecialLinear T S →
      IsMvpolyPolyCardExistsPred52 S g k → False := by
    intro k
    induction k with
    | zero => exact h0
    | succ k ih =>
      intro S g hR hB hK
      have step : ∀ 𝒥 : Finset (Finset M.ι), (∀ J ∈ 𝒥, J.card = k + 1) →
          ∃ (S' : ArtinGaloisNs56 M.K 0) (δ : ℕ), ArtinGaloisNs1778 S' S ∧ ContainsSpecialLinear T S' ∧ 1 ≤ δ ∧
            ∀ J ∈ 𝒥, IsMvpolyPolyTotDegEventuallyPred2 δ S' g J := by
        intro 𝒥
        refine Finset.induction_on 𝒥 ?_ ?_
        · intro _
          exact ⟨S, 1, core_arithmetic_eq_lem_5312 S, hB, le_rfl, by simp⟩
        · intro J h_step_hyp_55064 _ ih2 hc
          obtain ⟨S1, h_step_hyp_59176, hs1, hB1, hδ1, hr1⟩ :=
            ih2 (fun J' hJ' => hc J' (Finset.mem_insert_of_mem hJ'))
          obtain ⟨CoreArithmeticNs2740, det_eq_lem_132, val_fld_2436, -, matrix_eq_of_mvpoly_poly_lem_14⟩ := hL S1 g (k + 1) J hT (polynomial_rings_prop_lem_616 hR hs1) hB1
            (polynomial_rings_prop_lem_366 hK hs1) (hc J (Finset.mem_insert_self J h_step_hyp_55064))
          rcases matrix_eq_of_mvpoly_poly_lem_14 with ⟨abelianHeightsDef_210, hrel⟩ | ⟨g', hR', hC'⟩
          · refine ⟨CoreArithmeticNs2740, max h_step_hyp_59176 abelianHeightsDef_210, polynomial_rings_prop_lem_868 det_eq_lem_132 hs1, val_fld_2436, le_max_of_le_left hδ1, ?_⟩
            intro J' hJ'
            rcases Finset.mem_insert.mp hJ' with rfl | hJ'
            · exact polynomial_rings_prop_lem_1194 hrel (le_max_right _ _)
            · exact polynomial_rings_prop_lem_1194 (polynomial_rings_prop_lem_28 (hr1 J' hJ') det_eq_lem_132) (le_max_left _ _)
          · exact (h0 CoreArithmeticNs2740 g' hR' val_fld_2436 (TensorLiouvilleNs66.MatrixLinearNs218.matrix_linear_prop_lem_802 CoreArithmeticNs2740 g' hC')).elim
      obtain ⟨S', δ, hs', hB', hδ, hr⟩ := step (Finset.univ.powersetCard (k + 1))
        (fun J matrix_eq_zero_lem_168 => (Finset.mem_powersetCard.mp matrix_eq_zero_lem_168).2)
      exact ih S' g (polynomial_rings_prop_lem_616 hR hs') hB'
        ⟨δ, hδ, fun J matrix_eq_zero_lem_168 => hr J (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, matrix_eq_zero_lem_168⟩)⟩
  exact key (Fintype.card M.ι) S g hR hB (TensorLiouvilleNs66.MatrixLinearNs218.card_eq_lem_662 S g)

end

end TensorLiouvilleNs66.MatrixLinearNs218.ComplexAnalyticFrameNs
