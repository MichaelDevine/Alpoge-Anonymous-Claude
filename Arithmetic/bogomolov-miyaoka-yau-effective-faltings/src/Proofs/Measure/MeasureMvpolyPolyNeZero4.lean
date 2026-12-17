import Proofs.LaurentSeries.LaurentAlgHomSubalgebraEq
import Proofs.Measure.MeasureIntegralMvpoly7

noncomputable section

namespace aux_sym_5167.aux_sym_7962.aux_sym_3661

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder
open AuxNs3968 AuxNs5282
open AuxNs5459 (AuxStruct22 aux_sym_1914)
open AuxNs3968 AuxNs5282
open AuxNs5459 (AuxStruct22 aux_sym_1914)

namespace AuxNs5359

theorem aux_lem_23239 {P : ℂ → Prop} (h : ∀ᶠ s in 𝓝[≠] (0 : ℂ), P s) :
    ∃ ε > (0 : ℝ), ∀ s : ℂ, s ≠ 0 → ‖s‖ < ε → P s := by
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h
  obtain ⟨ε, hε, h⟩ := h
  exact ⟨ε, hε, fun s hs hlt => h (by simpa [dist_zero_right] using hlt) hs⟩

theorem complex_eventually_ne_lem_2 {e : ℕ} {r : ℝ} (he : 0 < e) (hr : 0 < r) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ complexNormDef_42 e r := by
  have h1 : Tendsto (fun s : ℂ => ‖s‖ ^ e) (𝓝 0) (𝓝 0) := by
    have := (show Continuous fun s : ℂ => ‖s‖ ^ e by fun_prop).tendsto (0 : ℂ)
    simpa [zero_pow he.ne'] using this
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (h1.eventually_lt_const hr)]
    with s hs hlt
  exact ⟨hs, hlt⟩

theorem aux_le_lem_2253 {X : Type} {σ : ℂ → X} {ψ : X → ℝ} {b K : ℝ}
    (hK : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ψ (σ s) ≤ K) (hb : complexEventuallyNhdsDef_13 σ ψ (-b)) : b ≤ 0 := by
  obtain ⟨c, hc⟩ := hb
  by_contra hpos
  push_neg at hpos
  have ht : Tendsto (fun s : ℂ => (2 * b) * Real.log ‖s‖) (𝓝[≠] (0 : ℂ)) atBot :=
    (Real.tendsto_log_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero).const_mul_atBot (by linarith)
  obtain ⟨s, h1, h2, h3⟩ := (hc.and (hK.and (ht.eventually_lt_atBot (-c - K)))).exists
  have hl : Real.log (‖s‖ ^ 2) = 2 * Real.log ‖s‖ := by rw [Real.log_pow]; norm_num
  rw [hl] at h1
  have := (abs_le.mp h1).1
  nlinarith

theorem aux_lem_23674 {g : ℕ} {C C' : AuxStruct209 ℂ g} (aux_sym_3898 : C.aux_sym_7455 = C'.aux_sym_7455) (hE : C.AuxNs124)
    (h_step_42058 : C'.AuxNs124) (hc : ∀ j w : ℕ, C.c j w = C'.c j w) : C = C' := by
  have hf : C.f = C'.f := by
    funext j
    ext n
    by_cases hn : n + j < 0
    · have h1 := hE j (n + j) hn
      have h2 := h_step_42058 j (n + j) hn
      simp only [AuxStruct209.c, add_sub_cancel_right] at h1 h2
      rw [h1, h2]
    · push_neg at hn
      have h := hc j (n + j).toNat
      rw [Int.toNat_of_nonneg hn] at h
      simpa only [AuxStruct209.c, add_sub_cancel_right] using h
  cases C
  cases C'
  simp only [AuxStruct209.mk.injEq]
  exact ⟨aux_sym_3898, hf⟩

theorem eq_of_complex_norm_lem_26 (aux_sym_8186 : AuxNs263) {n : ℕ} {X : Type} [TopologicalSpace X] {U : aux_sym_2191 X n}
    (hU : U.auxDef_10289) {f : X → ℂ} (hf : U.aux_sym_8435 f) {M : ℝ} (hM : ∀ x ∈ U.Ω, ‖f x‖ ≤ M) :
    ∀ x ∈ U.Ω, ∀ x' ∈ U.Ω, f x = f x' := by
  classical
  set d := U.aux_sym_377
  let g : Fin (d + 1) → X → ℂ := fun m x => if x ∈ U.Ω then f x ^ (m : ℕ) else 0
  have hg : ∀ m, g m ∈ U.aux_decl_379 (((0 : ℕ) : ℝ) • U.α) := by
    intro m
    refine ⟨?_, ?_, ?_⟩
    · intro O σ hσ
      refine ((hf O σ hσ).pow (m : ℕ)).congr fun ξ hξ => ?_
      simp [g, (hσ.2.2 ξ hξ).1]
    · intro x hx
      simp [g, hx]
    · refine ⟨max M 1 ^ (2 * d), fun x hx => ?_⟩
      simp only [g, if_pos hx, Nat.cast_zero, zero_smul, Pi.zero_apply, Real.exp_zero, mul_one]
      rw [norm_pow, ← pow_mul]
      calc ‖f x‖ ^ ((m : ℕ) * 2) ≤ max M 1 ^ ((m : ℕ) * 2) :=
            pow_le_pow_left₀ (norm_nonneg _) ((hM x hx).trans (le_max_left _ _)) _
        _ ≤ max M 1 ^ (2 * d) :=
            pow_le_pow_right₀ (le_max_right _ _) (by have := m.is_lt; omega)
  have hfin := aux_sym_8186.fld_1041 n X U hU.1
  have h_step_6903 : U.AuxNs627 (((0 : ℕ) : ℝ) • U.α) := by
    rw [Nat.cast_zero, zero_smul]
    exact Submodule.zero_mem _
  obtain ⟨-, aux_sym_3024, -⟩ := hfin.2 _ h_step_6903
  have := aux_sym_3024
  have hdim : Module.finrank ℂ (Submodule.span ℂ (U.aux_decl_379 (((0 : ℕ) : ℝ) • U.α))) ≤ d := by
    have := hfin.1 0
    simpa [dim] using this
  let v : Fin (d + 1) → Submodule.span ℂ (U.aux_decl_379 (((0 : ℕ) : ℝ) • U.α)) :=
    fun m => ⟨g m, Submodule.subset_span (hg m)⟩
  have hnot : ¬ LinearIndependent ℂ v := by
    intro hli
    have := hli.fintype_card_le_finrank
    simp only [Fintype.card_fin] at this
    omega
  obtain ⟨a, ha, i, hi⟩ := Fintype.not_linearIndependent_iff.mp hnot
  have aux_sym_1515 : ∀ x ∈ U.Ω, ∑ m, a m * f x ^ (m : ℕ) = 0 := by
    intro x hx
    have := congrArg (fun w : Submodule.span ℂ (U.aux_decl_379 (((0 : ℕ) : ℝ) • U.α)) =>
      (w : X → ℂ) x) ha
    simpa [v, g, hx, Finset.sum_apply] using this
  set P : ℂ[X] := ∑ m : Fin (d + 1), Polynomial.monomial (m : ℕ) (a m) with h_step_45036
  have hP : P ≠ 0 := by
    intro h
    apply hi
    have := congrArg (fun q : ℂ[X] => q.coeff (i : ℕ)) h
    simpa [h_step_45036, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Fin.val_inj] using this
  have aux_sym_5102 : ∀ x ∈ U.Ω, f x ∈ {z : ℂ | P.IsRoot z} := by
    intro x hx
    simpa [h_step_45036, Polynomial.eval_finsetSum, Polynomial.eval_monomial] using aux_sym_1515 x hx
  intro x hx x' hx'
  exact hU.2.isPreconnected.constant_of_mapsTo (Polynomial.finite_setOfPred_isRoot hP).isDiscrete
    ((aux_sym_8186.aux_sym_8886 n X U hU.1).2.2.2.2.2.1 f hf) (fun y hy => aux_sym_5102 y hy) hx hx'

theorem le_of_complex_eventually_lem_3 {X : Type} [TopologicalSpace X] {U : aux_sym_2191 X 1} {k : ℕ}
    {β : Fin k → Option ℂ} {e : Fin k → ℕ} {σ : Fin k → ℂ → X} {r : ℝ}
    (hE : U.mvpolyComplexContinuousDef β e σ r) {f : X → ℂ} (hf : U.AuxNs3221 f)
    (hb : ∀ i, ∃ M, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖f (σ i s)‖ ≤ M) :
    ∃ M, ∀ x ∈ U.Ω, ‖f x‖ ≤ M := by
  obtain ⟨hr, hroots, h_step_13132, huniq⟩ := hE
  choose M hM using hb
  choose ε hε h_step_13855 using fun i => aux_lem_23239 (hM i)
  set S : Finset ℝ := insert r (Finset.univ.image fun i => ε i ^ e i) with hS
  have h_step_50788 : S.Nonempty := Finset.insert_nonempty _ _
  set t := S.min' h_step_50788 with ht
  have htS : t ∈ S := Finset.min'_mem _ _
  have h_step_12154 : 0 < t := by
    rw [hS, Finset.mem_insert, Finset.mem_image] at htS
    rcases htS with h | ⟨i, -, h⟩
    · rw [h]; exact hr
    · rw [← h]; exact pow_pos (hε i) _
  have aux_sym_6778 : t ≤ r := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
  have h_step_15519 : ∀ i, t ≤ ε i ^ e i := fun i =>
    Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  have h_step_42453 : ∀ x ∈ U.Ω, (t⁻¹ < ‖U.p x 0‖ ∨ ∃ b, MvPolynomial.eval (fun _ => b) U.Δ = 0 ∧
      ‖U.p x 0 - b‖ < t) → ‖f x‖ ≤ ∑ i, |M i| := by
    intro x hx hA
    have hA' : r⁻¹ < ‖U.p x 0‖ ∨ ∃ b, MvPolynomial.eval (fun _ => b) U.Δ = 0 ∧
        ‖U.p x 0 - b‖ < r := by
      rcases hA with h | ⟨b, aux_sym_989, hb⟩
      · exact Or.inl (lt_of_le_of_lt (inv_anti₀ h_step_12154 aux_sym_6778) h)
      · exact Or.inr ⟨b, aux_sym_989, lt_of_lt_of_le hb aux_sym_6778⟩
    obtain ⟨⟨i, s⟩, ⟨h_step_33768, hsx⟩, -⟩ := huniq x hx hA'
    obtain ⟨aux_sym_5070, hβ, -, hσ⟩ := h_step_13132 i
    have hpx : U.p x 0 = complexOptionDef_17 (β i) (e i) s := by rw [← hsx]; exact (hσ s h_step_33768).2
    have hs0 : s ≠ 0 := h_step_33768.1
    have hsr : ‖s‖ ^ e i < r := h_step_33768.2
    have h_step_30092 : 0 < ‖s‖ ^ e i := pow_pos (norm_pos_iff.mpr hs0) _
    have hst : ‖s‖ ^ e i < t := by
      rcases h_step_27026 : β i with _ | aux_sym_3389
      · rw [h_step_27026] at hpx
        simp only [complexOptionDef_17, Option.elim] at hpx
        have hn : ‖U.p x 0‖ = (‖s‖ ^ e i)⁻¹ := by rw [hpx, norm_inv, norm_pow]
        rcases hA with h | ⟨b, aux_sym_989, hb⟩
        · rw [hn] at h
          exact (inv_lt_inv₀ h_step_12154 h_step_30092).mp h
        · exfalso
          have h1 := (hroots b aux_sym_989).1
          have h2 := norm_sub_norm_le (U.p x 0) b
          have h3 : r⁻¹ < ‖U.p x 0‖ := by rw [hn]; exact (inv_lt_inv₀ hr h_step_30092).mpr hsr
          linarith
      · rw [h_step_27026] at hpx
        simp only [complexOptionDef_17, Option.elim] at hpx
        have h_step_40460 := hβ aux_sym_3389 h_step_27026
        have hn : ‖U.p x 0 - aux_sym_3389‖ = ‖s‖ ^ e i := by rw [hpx, add_sub_cancel_left, norm_pow]
        rcases hA with h | ⟨b, aux_sym_989, hb⟩
        · exfalso
          have h1 := (hroots aux_sym_3389 h_step_40460).1
          have h2 := norm_sub_norm_le (U.p x 0) aux_sym_3389
          have h3 : r⁻¹ ≤ t⁻¹ := inv_anti₀ h_step_12154 aux_sym_6778
          linarith
        · by_cases h_step_51704 : b = aux_sym_3389
          · rw [← hn, ← h_step_51704]; exact hb
          · exfalso
            have h1 := (hroots aux_sym_3389 h_step_40460).2 b aux_sym_989 h_step_51704
            have h2 := norm_sub_le_norm_sub_add_norm_sub b (U.p x 0) aux_sym_3389
            rw [norm_sub_rev b (U.p x 0)] at h2
            linarith
    have h_step_11817 : ‖s‖ < ε i :=
      (pow_lt_pow_iff_left₀ (norm_nonneg _) (hε i).le aux_sym_5070.ne').mp (lt_of_lt_of_le hst (h_step_15519 i))
    have := h_step_13855 i s hs0 h_step_11817
    rw [hsx] at this
    exact this.trans ((le_abs_self _).trans
      (Finset.single_le_sum (fun j _ => abs_nonneg (M j)) (Finset.mem_univ i)))
  obtain ⟨-, a, aux_sym_1951, aux_sym_10051⟩ := hf
  let F : ℂ → ℝ := fun z => ‖MvPolynomial.eval (fun _ : Fin 1 => z) U.Δ‖
  have hFc : Continuous F :=
    ((MvPolynomial.continuous_eval U.Δ).comp (continuous_pi fun _ => continuous_id)).norm
  let K' : Set ℂ := closedBall 0 t⁻¹ ∩
    ⋂ b ∈ {b : ℂ | MvPolynomial.eval (fun _ : Fin 1 => b) U.Δ = 0}, {z : ℂ | t ≤ ‖z - b‖}
  have hKc : IsCompact K' := (isCompact_closedBall _ _).inter_right
    (isClosed_biInter fun b _ =>
      isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
  obtain ⟨δ, hδ, h_step_44582⟩ : ∃ δ > (0 : ℝ), ∀ z ∈ K', δ ≤ F z := by
    rcases K'.eq_empty_or_nonempty with h | h
    · refine ⟨1, one_pos, fun z hz => ?_⟩
      rw [h] at hz
      simp at hz
    · obtain ⟨z0, h_step_18726, aux_sym_2099⟩ := hKc.exists_isMinOn h hFc.continuousOn
      refine ⟨F z0, norm_pos_iff.mpr fun h0 => ?_, fun z hz => isMinOn_iff.mp aux_sym_2099 z hz⟩
      have := (mem_iInter₂.mp h_step_18726.2) z0 h0
      simp only [Set.mem_setOf_eq, sub_self, norm_zero] at this
      linarith
  refine ⟨max (∑ i, |M i|) (|aux_sym_1951| * (1 + t⁻¹ ^ 2) ^ (a * (U.Δ.totalDegree + 1)) / δ ^ a),
    fun x hx => ?_⟩
  by_cases hA : t⁻¹ < ‖U.p x 0‖ ∨ ∃ b, MvPolynomial.eval (fun _ => b) U.Δ = 0 ∧
      ‖U.p x 0 - b‖ < t
  · exact (h_step_42453 x hx hA).trans (le_max_left _ _)
  · push_neg at hA
    obtain ⟨h1, h2⟩ := hA
    have hpx : U.p x = fun _ => U.p x 0 := funext fun i => by rw [Subsingleton.elim i 0]
    have hmem : U.p x 0 ∈ K' :=
      ⟨mem_closedBall_zero_iff.mpr h1, mem_iInter₂.mpr fun b hb => h2 b hb⟩
    have h_step_12524 : δ ≤ ‖MvPolynomial.eval (U.p x) U.Δ‖ := by rw [hpx]; exact h_step_44582 _ hmem
    have h_step_40844 : 0 ≤ aux_sym_1914 (U.p x) := Finset.sum_nonneg fun i _ => by positivity
    have h_step_36865 : aux_sym_1914 (U.p x) ≤ t⁻¹ ^ 2 := by
      simp only [aux_sym_1914, Fin.sum_univ_one]
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    refine le_trans ?_ (le_max_right _ _)
    rw [le_div_iff₀ (pow_pos hδ a)]
    calc ‖f x‖ * δ ^ a ≤ ‖f x‖ * ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le h_step_12524 a) (norm_nonneg _)
      _ = ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a * ‖f x‖ := mul_comm _ _
      _ ≤ aux_sym_1951 * (1 + aux_sym_1914 (U.p x)) ^ (a * (U.Δ.totalDegree + 1)) := aux_sym_10051 x hx
      _ ≤ |aux_sym_1951| * (1 + aux_sym_1914 (U.p x)) ^ (a * (U.Δ.totalDegree + 1)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg (by linarith) _)
      _ ≤ |aux_sym_1951| * (1 + t⁻¹ ^ 2) ^ (a * (U.Δ.totalDegree + 1)) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) _)
            (abs_nonneg _)

end AuxNs5359

theorem AuxNs5359 : auxDef_2112 := by
  unfold auxDef_2112 complexFinsetDef_13
  intro aux_sym_8186 aux_sym_5624 g X _ U C G ψ hV hN h_step_36575 x hx x' hx'
  obtain ⟨k, β, e, σ, r, hE⟩ := aux_sym_8186.aux_sym_1207 X U hV.1
  obtain ⟨b, v, hsum, hi⟩ := aux_sym_5624 g X U C G ψ k β e σ r hV.1 hE hN
  obtain ⟨K, hK⟩ := h_step_36575
  have hb : ∀ i, b i ≤ 0 := by
    intro i
    refine AuxNs5359.aux_le_lem_2253 (K := K) ?_ (hi i).2.1
    obtain ⟨aux_sym_5070, -, -, hσ⟩ := hE.2.2.1 i
    filter_upwards [AuxNs5359.complex_eventually_ne_lem_2 aux_sym_5070 hE.1] with s hs
    simpa using hK _ (hσ s hs).1
  have aux_sym_6589 : ∀ i, v i = 0 := by
    have h1 : ∑ i, v i ≤ 0 := hsum.trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
      (Finset.sum_nonpos fun i _ => hb i))
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => (hi i).1)).mp
      (le_antisymm h1 (Finset.sum_nonneg fun i _ => (hi i).1))
    exact fun i => h2 i (Finset.mem_univ i)
  have hconst : ∀ j w : ℕ, (C x).c j w = (C x').c j w := by
    intro j w
    have aux_sym_7917 : ∀ i, ∃ M, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖(C (σ i s)).c j w‖ ≤ M := by
      intro i
      obtain ⟨M, hM⟩ := (hi i).2.2 j w
      refine ⟨M, ?_⟩
      filter_upwards [hM, self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with s hs hs0 hs1
      rw [aux_sym_6589 i, add_zero] at hs
      have h1 : 1 ≤ ‖s‖ ^ ((w : ℝ) * b i) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos (norm_pos_iff.mpr hs0)
          (mem_ball_zero_iff.mp hs1).le
          (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hb i))
      exact (le_mul_of_one_le_right (norm_nonneg _) h1).trans hs
    obtain ⟨M, hM⟩ := AuxNs5359.le_of_complex_eventually_lem_3 hE (hN.aux_sym_11016 j w) aux_sym_7917
    exact AuxNs5359.eq_of_complex_norm_lem_26 aux_sym_8186 hV (hN.aux_sym_11016 j w).1 hM x hx x' hx'
  exact AuxNs5359.aux_lem_23674 ((hN.fibre x).2.2.2.1.trans (hN.fibre x').2.2.2.1.symm)
    (hN.fibre x).2.1 (hN.fibre x').2.1 hconst

end aux_sym_5167.aux_sym_7962.aux_sym_3661
