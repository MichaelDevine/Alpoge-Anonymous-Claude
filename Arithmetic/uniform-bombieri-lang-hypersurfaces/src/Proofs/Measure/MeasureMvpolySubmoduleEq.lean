import Proofs.Measure.MeasureMvpolyLinIndep

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.aux_sym_116
open AuxNs5459 (AuxStruct22 aux_sym_1914)

open MvPolynomial in
private theorem aeval_eval_eq_of_mvpoly_lem_37 {ι : Type} (c z : ι → ℂ) (F : MvPolynomial ι ℂ) :
    eval z (aeval (fun i => C (c i) * X i) F) = eval (fun i => c i * z i) F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp only [aeval_C, algebraMap_eq, eval_C]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, aeval_X, eval_C, eval_X]

open MvPolynomial in
private theorem coeff_aeval_of_mvpoly_lem_12 {ι : Type} [Fintype ι] (c : ι → ℂ) (F : MvPolynomial ι ℂ) (e : ι →₀ ℕ) :
    (aeval (fun i => C (c i) * X i) F).coeff e = (∏ i, c i ^ e i) * F.coeff e := by
  classical
  have h_step_16576 : ∀ (d : ι →₀ ℕ) (a : ℂ),
      aeval (fun i => C (c i) * X i) (monomial d a) = monomial d ((∏ i, c i ^ d i) * a) := by
    intro d a
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _), monomial_eq,
      Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    simp only [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod, algebraMap_eq, map_mul]
    ring
  conv_lhs => rw [F.as_sum]
  rw [map_sum, coeff_sum]
  simp only [h_step_16576, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, mul_zero]

open MvPolynomial in
private theorem mvpoly_complex_ne_zero_lem_38 {ι : Type} [Fintype ι] [DecidableEq ι] {m : ℕ} (hm : 0 < m)
    {Q : MvPolynomial ι ℂ} (hQ : Q ≠ 0) : ∃ R : MvPolynomial ι ℂ, R ≠ 0 ∧
      ∀ z : ι → ℂ, MvPolynomial.eval z Q = 0 → MvPolynomial.eval (fun i => z i ^ m) R = 0 := by
  classical
  have : NeZero m := ⟨hm.ne'⟩
  let : Fintype (rootsOfUnity m ℂ) := Fintype.ofFinite _
  have hω : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / m)) m := Complex.isPrimitiveRoot_exp m hm.ne'
  set ω := Complex.exp (2 * Real.pi * Complex.I / m)
  let c : (ι → rootsOfUnity m ℂ) → ι → ℂ := fun g i => ((g i : ℂˣ) : ℂ)
  have hc : ∀ g h i, c (g * h) i = c g i * c h i := fun g h i => by simp [c]
  set P : MvPolynomial ι ℂ := ∏ g : ι → rootsOfUnity m ℂ, aeval (fun i => C (c g i) * X i) Q with h_step_45036
  have h_step_46800 : ∀ z, eval z P = ∏ g : ι → rootsOfUnity m ℂ, eval (fun i => c g i * z i) Q := by
    intro z
    simp only [h_step_45036, map_prod, aeval_eval_eq_of_mvpoly_lem_37]
  have hP : P ≠ 0 := by
    rw [h_step_45036, Finset.prod_ne_zero_iff]
    intro g _ hg
    apply hQ
    refine MvPolynomial.funext fun w => ?_
    have h0 := congrArg (eval fun i => (c g i)⁻¹ * w i) hg
    rw [aeval_eval_eq_of_mvpoly_lem_37, map_zero] at h0
    have aux_sym_8036 : ∀ i, c g i ≠ 0 := fun i => Units.ne_zero _
    simpa [mul_inv_cancel_left₀ (aux_sym_8036 _)] using h0
  have hinv : ∀ h z, eval (fun i => c h i * z i) P = eval z P := by
    intro h z
    rw [h_step_46800, h_step_46800]
    exact Fintype.prod_equiv (Equiv.mulRight h) _ _ fun g => by simp only [Equiv.coe_mulRight, hc, mul_assoc]
  have hdvd : ∀ e, P.coeff e ≠ 0 → ∀ i, m ∣ e i := by
    intro e he i
    have hSP : aeval (fun j => C (c (Pi.mulSingle i hω.toRootsOfUnity) j) * X j) P = P :=
      MvPolynomial.funext fun z => by rw [aeval_eval_eq_of_mvpoly_lem_37]; exact hinv _ z
    have h1 := congrArg (fun p : MvPolynomial ι ℂ => p.coeff e) hSP
    rw [coeff_aeval_of_mvpoly_lem_12] at h1
    have aux_sym_8200 : ∏ j, c (Pi.mulSingle i hω.toRootsOfUnity) j ^ e j = ω ^ e i := by
      rw [Finset.prod_eq_single i]
      · simp [c]
      · intro j _ hj
        simp [c, Pi.mulSingle_eq_of_ne hj]
      · simp
    rw [aux_sym_8200] at h1
    have h_step_39489 : ω ^ e i = 1 := mul_right_cancel₀ he (h1.trans (one_mul _).symm)
    exact (hω.pow_eq_one_iff_dvd _).mp h_step_39489
  let aux_sym_8482 : (ι →₀ ℕ) → (ι →₀ ℕ) := fun e => Finsupp.mapRange (fun k => k / m) (Nat.zero_div m) e
  have h_step_53542 : ∀ z, eval (fun i => z i ^ m) (∑ e ∈ P.support, monomial (aux_sym_8482 e) (P.coeff e)) = eval z P := by
    intro z
    conv_rhs => rw [P.as_sum]
    simp only [map_sum, eval_monomial]
    refine Finset.sum_congr rfl fun e he => ?_
    congr 1
    rw [Finsupp.prod_fintype _ _ (fun i => pow_zero _), Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← pow_mul]
    congr 1
    simpa [aux_sym_8482] using Nat.mul_div_cancel' (hdvd e (mem_support_iff.mp he) i)
  refine ⟨∑ e ∈ P.support, monomial (aux_sym_8482 e) (P.coeff e), fun hR => hP (MvPolynomial.funext fun z => ?_),
    fun z hz => ?_⟩
  · rw [← h_step_53542, hR, map_zero, map_zero]
  · rw [h_step_53542, h_step_46800]
    exact Finset.prod_eq_zero (Finset.mem_univ 1) (by simpa [c] using hz)

private theorem of_complex_lem_327 {X ι : Type} [Fintype ι] [DecidableEq ι] {n m : ℕ} (hm : 0 < m) (U : aux_sym_2191 X n)
    (f g : ι → X → ℂ) (hfg : ∀ i, ∀ x ∈ U.Ω, f i x ^ m = g i x) (hg : U.Indep g 1) : U.Indep f 1 := by
  intro Q hQ
  obtain ⟨R, hR, aux_sym_6679⟩ := mvpoly_complex_ne_zero_lem_38 hm hQ
  obtain ⟨x, hx, -, h_step_33415⟩ := hg R hR
  refine ⟨x, hx, one_ne_zero, fun hQx => h_step_33415 ?_⟩
  have h' : (fun i => (f i x / (1 : X → ℂ) x) ^ m) = fun i => g i x / (1 : X → ℂ) x := by
    funext i
    simp [hfg i x hx]
  rw [← h']
  exact aux_sym_6679 _ hQx

private theorem card_sum_le_lem_2 {κ : Type} [Fintype κ] {m : ℕ} (hm : 0 < m) (t : κ → ℝ)
    (ht : ∀ i, 0 ≤ t i) : (∑ i, t i) ^ m ≤ (Fintype.card κ : ℝ) ^ (m - 1) * ∑ i, t i ^ m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simpa using pow_sum_le_card_mul_sum_pow (s := Finset.univ) (fun i _ => ht i) k

theorem aux_lem_29241 : auxDef_900 := by
  intro aux_sym_8186 aux_sym_1624 aux_sym_6452 aux_sym_1577 star n d μ m E X _ U y b L hE hU hy h_step_23585 hL hμ hm hroots η hη
  obtain ⟨aux_sym_8159, -, h_step_54194, -⟩ := aux_sym_8186.aux_sym_11016 _ _ U hU.1
  have aux_sym_5102 : ∀ j, ∃ r : X → ℂ, U.AuxNs3221 r ∧ ∀ x ∈ U.Ω, r x ^ m = y x j := by
    intro j
    by_cases hj : j = 0
    · subst hj
      refine ⟨0, h_step_54194 _ _ (aux_sym_8159 0) fun x _ => by simp, fun x _ => ?_⟩
      simp [(hy.2.1 x).2.1, hm.ne']
    · obtain ⟨r, hr, hrx⟩ := hroots j 0 hj
      exact ⟨r, hr, fun x hx => by rw [hrx x hx, (hy.2.1 x).2.1, sub_zero]⟩
  choose r h_step_51937 h_step_22520 using aux_sym_5102
  let W : Option (Fin (d + 2)) → X → ℂ := fun o => o.elim 1 r
  have h_step_13028 : ∀ o, U.AuxNs3221 (W o) := by
    rintro (_ | j)
    · exact h_step_54194 _ _ (aux_sym_8159 1) fun x _ => by simp [W]
    · exact h_step_51937 j
  have h_step_45479 : U.Indep (W ∘ fun i => some (b i)) (W none) :=
    of_complex_lem_327 hm U (fun i => r (b i)) (fun i x => y x (b i)) (fun i x hx => h_step_22520 (b i) x hx) h_step_23585
  obtain ⟨V, J, h, C, hV, h_step_8225, h_step_12512⟩ :=
    aux_sym_8186.aux_sym_3263 (n + 1) X U (Option (Fin (d + 2))) W none (fun i => some (b i)) hU h_step_13028 h_step_45479
  obtain ⟨h_step_32125, h_step_45701, -, h_step_5351⟩ := aux_sym_8186.change (n + 1) X U V J hU hV
  obtain ⟨hψ, -, -, h_step_2844, hcover, -⟩ := aux_sym_1577 (n + 1) d X U y hU.1 hy
  obtain ⟨B, B', hB, hB', h_step_25860⟩ := hL
  have hLU : U.AuxNs627 L := h_step_25860 ▸ Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')
  have h_step_47016 : V.AuxNs627 L := h_step_25860 ▸ Submodule.sub_mem _ (Submodule.subset_span (h_step_45701 B hB))
    (Submodule.subset_span (h_step_45701 B' hB'))
  have h_step_26246 : U.AuxNs627 (aux_sym_18 y) := Submodule.subset_span hψ
  have h_step_14081 : V.AuxNs627 (aux_sym_18 y) := Submodule.subset_span (h_step_45701 _ hψ)
  have h_step_30271 : V.AuxNs627 V.α := Submodule.subset_span (aux_sym_8186.aux_sym_11016 _ _ V h_step_32125.1).2.2.2.2.2.2.1
  have h_step_26297 : V.aux_sym_7037 (aux_sym_18 y - (m : ℝ) • V.α) := by
    obtain ⟨x₀, hx₀⟩ := hV.2.1
    obtain ⟨h₀, -, h_step_38991, -⟩ := hV.2.2.1
    have h_step_52819 : V.aux_sym_8435 h := (hV.2.2.2.1 h h_step_8225).1
    have hsub : V.Ω ⊆ U.Ω := fun x hx => by rw [h_step_38991] at hx; exact hx.1
    refine ⟨1, one_pos, V.Ω.indicator fun x => h x ^ m, ⟨fun O σ hσ => ?_, fun x hx => indicator_of_notMem hx _,
      2 * |C| ^ m * (Fintype.card (Option (Fin (d + 2))) : ℝ) ^ (m - 1), fun x hx => ?_⟩, fun h0 => ?_⟩
    · refine ((h_step_52819 O σ hσ).pow m).congr fun ξ hξ => ?_
      simp [indicator_of_mem (hσ.2.2 ξ hξ).1]
    · obtain ⟨-, -, aux_sym_8976⟩ := h_step_12512 x hx
      have hxU := hsub hx
      have h_step_22832 : aux_sym_273 W x = ∑ o, ‖W o x‖ ^ 2 := rfl
      have h_step_47890 : 0 ≤ aux_sym_1914 (V.p x) := Finset.sum_nonneg fun _ _ => by positivity
      set D := 1 + aux_sym_1914 (V.p x) with hD
      have hD0 : 0 < D := by linarith
      set N := aux_sym_1914 (y x) with hN
      have h_step_7115 : N = ∑ j, ‖y x j‖ ^ 2 := rfl
      have hN1 : 1 ≤ N := by
        have := Finset.single_le_sum (f := fun j => ‖y x j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ 1)
        simpa [← h_step_7115, (hy.2.1 x).2.2] using this
      have hS0 : 0 ≤ aux_sym_273 W x := by rw [h_step_22832]; exact Finset.sum_nonneg fun _ _ => by positivity
      have h_step_50624 : aux_sym_273 W x ^ m ≤ (Fintype.card (Option (Fin (d + 2))) : ℝ) ^ (m - 1) * (2 * N) := by
        rw [h_step_22832]
        refine (card_sum_le_lem_2 hm (fun o => ‖W o x‖ ^ 2) fun _ => by positivity).trans
          (mul_le_mul_of_nonneg_left ?_ (by positivity))
        rw [Fintype.sum_option]
        have hr : ∑ j, (‖W (some j) x‖ ^ 2) ^ m = N := by
          rw [h_step_7115]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← pow_mul, mul_comm, pow_mul, ← norm_pow]
          exact congrArg (fun z : ℂ => ‖z‖ ^ 2) (h_step_22520 j x hxU)
        have aux_sym_6200 : (‖W none x‖ ^ 2) ^ m = 1 := by simp [W]
        rw [hr, aux_sym_6200]
        linarith
      have aux_sym_4200 : Real.exp (aux_sym_18 y x - (m : ℝ) * V.α x) = N / D ^ m := by
        simp only [aux_sym_18, aux_sym_2191.α]
        rw [Real.exp_sub, Real.exp_nat_mul, Real.exp_log (by linarith), Real.exp_log hD0]
      simp only [Nat.cast_one, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, one_mul]
      rw [aux_sym_4200, indicator_of_mem hx, norm_pow, ← pow_mul, mul_comm m 2, pow_mul, ← mul_div_assoc,
        le_div_iff₀ (pow_pos hD0 m)]
      calc (‖h x‖ ^ 2) ^ m * D ^ m = (‖h x‖ ^ 2 * D) ^ m := (mul_pow _ _ _).symm
        _ ≤ (|C| * aux_sym_273 W x) ^ m :=
          pow_le_pow_left₀ (by positivity) (aux_sym_8976.trans (mul_le_mul_of_nonneg_right (le_abs_self C) hS0)) m
        _ = |C| ^ m * aux_sym_273 W x ^ m := mul_pow _ _ _
        _ ≤ |C| ^ m * ((Fintype.card (Option (Fin (d + 2))) : ℝ) ^ (m - 1) * (2 * N)) :=
          mul_le_mul_of_nonneg_left h_step_50624 (by positivity)
        _ = 2 * |C| ^ m * (Fintype.card (Option (Fin (d + 2))) : ℝ) ^ (m - 1) * N := by ring
    · have := congrFun h0 x₀
      simp [indicator_of_mem hx₀, (h_step_12512 x₀ hx₀).1] at this
  have h_step_19384 : V.AuxNs627 (L - (1 / 2 : ℝ) • aux_sym_18 y + (μ + 1 : ℝ) • V.α) :=
    Submodule.add_mem _ (Submodule.sub_mem _ h_step_47016 (Submodule.smul_mem _ _ h_step_14081)) (Submodule.smul_mem _ _ h_step_30271)
  have h_step_25830 : U.AuxNs627 (L - (1 / 2 - (μ + 1) / m : ℝ) • aux_sym_18 y) :=
    Submodule.sub_mem _ hLU (Submodule.smul_mem _ _ h_step_26246)
  have hvol : V.aux_sym_10069 (L - (1 / 2 : ℝ) • aux_sym_18 y + (μ + 1 : ℝ) • V.α) ≤ U.aux_sym_10069 (L - (1 / 2 - (μ + 1) / m : ℝ) • aux_sym_18 y) := by
    have hmono := (aux_sym_1624 n X V _ h_step_32125 h_step_19384).2.2.2.1 _ (Submodule.sub_mem _ h_step_14081 (Submodule.smul_mem _ _ h_step_30271)) h_step_26297
      ((μ + 1) / m) (by positivity)
    rw [← (aux_sym_6452 n X U V J _ hU hV h_step_25830).1]
    convert hmono using 2
    have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    funext x
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  have h_step_14244 := star n d μ E X V y L hE h_step_32125 (h_step_2844 V J hV) ⟨B, B', h_step_45701 B hB, h_step_45701 B' hB', h_step_25860⟩ hμ η hη
  filter_upwards [h_step_14244] with j hj
  obtain ⟨h_step_38609, h_step_45937⟩ := hcover (E j)
  have h_step_28044 : ContinuousOn (L ∘ (E j).proj y) ((E j).proj y ⁻¹' U.Ω) :=
    ((aux_sym_8186.aux_sym_11016 _ _ U hU.1).2.2.2.2.2.2.2.2 L hLU).1.comp h_step_38609.continuousOn fun z hz => hz
  have hdim := ((h_step_5351 _ _ _ h_step_45937).2.2.2.2 _ h_step_28044).2.2.2
  rw [← hdim]
  refine hj.trans ?_
  gcongr

end aux_sym_5167.aux_sym_7962.aux_sym_116
