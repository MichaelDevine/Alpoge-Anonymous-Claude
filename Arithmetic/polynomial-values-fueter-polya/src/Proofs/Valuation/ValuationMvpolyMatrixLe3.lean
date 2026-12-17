module
public import Proofs.NumberField.NumberFieldValuationMatrix4
import Proofs.Matrix.MatrixComplexFilterEqZero
import Proofs.Topology.ComplexFilterEq3
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Algebra.MvPolynomial.Funext

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 UpperHalfPlane Matrix
open scoped MatrixGroups NNReal Topology

section Helpers

private lemma le_of_valuation_nnreal_lem_14 {K : Type*} [Field K] (v : Valuation K ℝ≥0) (n : ℕ) :
    v (n : K) ≤ 1 := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ]
    exact (v.map_add _ _).trans (max_le ih (le_of_eq v.map_one))

private def valuationMvpolySubringDef {K : Type*} [Field K] (v : Valuation K ℝ≥0) :
    Subring (MvPolynomial (Fin 2) K) where
  carrier := {Q | ∀ e, v (Q.coeff e) ≤ 1}
  mul_mem' {p q} hp hq e := by
    rw [MvPolynomial.coeff_mul]
    refine v.map_sum_le fun x _ => ?_
    rw [map_mul]
    exact mul_le_one' (hp _) (hq _)
  one_mem' e := by
    rw [MvPolynomial.coeff_one]
    split_ifs <;> simp
  add_mem' {p q} hp hq e := by
    rw [show (p + q).coeff e = p.coeff e + q.coeff e by simp]
    exact (v.map_add _ _).trans (max_le (hp e) (hq e))
  zero_mem' e := by simp
  neg_mem' {p} hp e := by
    rw [MvPolynomial.coeff_neg, Valuation.map_neg]
    exact hp e

private lemma coeff_iff_of_valuation_mvpoly_lem {K : Type*} [Field K] {v : Valuation K ℝ≥0}
    {Q : MvPolynomial (Fin 2) K} : Q ∈ valuationMvpolySubringDef v ↔ ∀ e, v (Q.coeff e) ≤ 1 := Iff.rfl

private lemma mvpoly_mem_of_valuation_nnreal_lem {K : Type*} [Field K] {v : Valuation K ℝ≥0} {a : K}
    (ha : v a ≤ 1) : MvPolynomial.C a ∈ valuationMvpolySubringDef v := by
  refine coeff_iff_of_valuation_mvpoly_lem.2 fun e => ?_
  rw [MvPolynomial.coeff_C]
  split_ifs
  · exact ha
  · simp

private lemma eval_eq_of_mvpoly_complex_lem_14 {φ : MvPolynomial (Fin 2) ℂ} {n : ℕ}
    (hφ : φ.IsHomogeneous n) (t : ℂ) (x : Fin 2 → ℂ) :
    MvPolynomial.eval (t • x) φ = t ^ n * MvPolynomial.eval x φ := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hn : n = d 0 + d 1 := by
    rw [hφ.degree_eq_sum_deg_support hd, ← Finsupp.degree_apply, Finsupp.degree_eq_sum,
      Fin.sum_univ_two]
  simp only [Fin.prod_univ_two, Pi.smul_apply, smul_eq_mul, mul_pow, hn, pow_add]
  ring

private lemma aux_eq_lem_9715 {c : ℕ} (hc : c = 0 ∨ c = 1728) :
    aux_sym_10519 (complexDef_102 c) = c := by
  rcases hc with rfl | rfl
  · have h : complexDef_102 0 = UpperHalfPlane.ρ := by
      apply UpperHalfPlane.ext
      apply Complex.ext <;> simp [complexDef_102, UpperHalfPlane.ρ]
    rw [h, aux_eq_zero_lem_29]
    simp
  · have h : complexDef_102 1728 = UpperHalfPlane.I := by simp [complexDef_102]
    rw [h, aux_eq_lem_5386]
    norm_num

end Helpers

theorem mvpoly_coeff_le_of_valuation_lem_3 {K : Subfield ℂ} (v' : Valuation K ℝ≥0) (c : ℕ)
    (P : MvPolynomial (Fin 2) K) (hP : ∀ e, v' (P.coeff e) ≤ 1) (e : Fin 2 →₀ ℕ) :
    v' ((MvPolynomial.aeval (fun k => MvPolynomial.X k + MvPolynomial.C (c : K)) P).coeff e) ≤ 1 := by
  classical
  have hX : ∀ k : Fin 2, MvPolynomial.X k + MvPolynomial.C (c : K) ∈ valuationMvpolySubringDef v' := by
    intro k
    refine Subring.add_mem _ (coeff_iff_of_valuation_mvpoly_lem.2 fun f => ?_)
      (mvpoly_mem_of_valuation_nnreal_lem (le_of_valuation_nnreal_lem_14 v' c))
    rw [MvPolynomial.coeff_X]
    split_ifs <;> simp
  have hmem : MvPolynomial.aeval (fun k => MvPolynomial.X k + MvPolynomial.C (c : K)) P ∈
      valuationMvpolySubringDef v' := by
    rw [MvPolynomial.as_sum P, map_sum]
    refine Subring.sum_mem _ fun m _ => ?_
    rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
    exact Subring.mul_mem _ (mvpoly_mem_of_valuation_nnreal_lem (hP m))
      (Subring.prod_mem _ fun i _ => Subring.pow_mem _ (hX i) _)
  exact coeff_iff_of_valuation_mvpoly_lem.1 hmem e

theorem eq_zero_of_mvpoly_subfield_lem_2 (h_step_23508 : complexDef_539) (aux_sym_5952 : auxDef_3268) {c : ℕ} (hc : c = 0 ∨ c = 1728)
    {K : Subfield ℂ} (P : MvPolynomial (Fin 2) K) (g₁ g₂ : SL(2, ℤ)) (M : ℕ)
    (hP : ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ (z₁ z₂ : ℍ) (ε : ℝ), ε < r₀ → dist z₁ (g₁ • complexDef_102 c) ≤ ε →
      dist z₂ (g₂ • complexDef_102 c) ≤ ε →
        ‖MvPolynomial.eval ![aux_sym_10519 z₁, aux_sym_10519 z₂] (MvPolynomial.map K.subtype P)‖ ≤ C * ε ^ M)
    (e : Fin 2 →₀ ℕ)
    (he : (MvPolynomial.aeval (fun k => MvPolynomial.X k + MvPolynomial.C (c : K)) P).coeff e ≠ 0) :
    M ≤ (if c = 0 then 3 else 2) * e 0 + (if c = 0 then 3 else 2) * e 1 := by
  classical
  set e' : ℕ := if c = 0 then 3 else 2 with aux_sym_7719
  have h_step_34226 : 0 < e' := by rw [aux_sym_7719]; split_ifs <;> norm_num
  obtain ⟨C, r₀, hr₀, hPb⟩ := hP
  set G : MvPolynomial (Fin 2) ℂ := MvPolynomial.aeval
    (fun k => MvPolynomial.X k + MvPolynomial.C (c : ℂ)) (MvPolynomial.map K.subtype P) with h_step_15761
  have h_step_17327 : G = MvPolynomial.map K.subtype
      (MvPolynomial.aeval (fun k => MvPolynomial.X k + MvPolynomial.C (c : K)) P) := by
    have aux_sym_9549 := MvPolynomial.ringHom_ext
      (f := (MvPolynomial.aeval (R := ℂ) (fun k : Fin 2 => MvPolynomial.X k +
        MvPolynomial.C (c : ℂ))).toRingHom.comp (MvPolynomial.map K.subtype))
      (g := (MvPolynomial.map K.subtype).comp (MvPolynomial.aeval (R := K) (fun k : Fin 2 =>
        MvPolynomial.X k + MvPolynomial.C (c : K))).toRingHom)
      (fun r => by simp) (fun i => by simp)
    exact congrArg (fun f => f P) aux_sym_9549
  have h_step_23409 : G.coeff e ≠ 0 := by
    rw [h_step_17327, MvPolynomial.coeff_map]
    exact fun h => he (by simpa using h)
  have hG : ∀ x : Fin 2 → ℂ, MvPolynomial.eval x G =
      MvPolynomial.eval (fun i => (c : ℂ) + x i) (MvPolynomial.map K.subtype P) := by
    intro x
    change MvPolynomial.aeval x G = MvPolynomial.aeval (fun i => (c : ℂ) + x i) _
    rw [h_step_15761, MvPolynomial.aeval_eq_bind₁, MvPolynomial.aeval_bind₁]
    congr 2
    funext i
    simp [add_comm]
  have hcomp : MvPolynomial.homogeneousComponent e.degree G ≠ 0 := by
    intro h
    have := congrArg (fun q => q.coeff e) h
    exact h_step_23409 (by simpa [MvPolynomial.coeff_homogeneousComponent] using this)
  have hex : ∃ k, MvPolynomial.homogeneousComponent k G ≠ 0 := ⟨_, hcomp⟩
  set d₀ := Nat.find hex with hd₀
  have h_step_14478 : MvPolynomial.homogeneousComponent d₀ G ≠ 0 := Nat.find_spec hex
  have h_step_1382 : d₀ ≤ e.degree := Nat.find_min' hex hcomp
  have aux_sym_8976 : ∀ k < d₀, MvPolynomial.homogeneousComponent k G = 0 :=
    fun k hk => not_not.1 (Nat.find_min hex hk)
  have h_step_10004 : d₀ ≤ G.totalDegree := by
    by_contra h
    exact h_step_14478 (MvPolynomial.homogeneousComponent_eq_zero _ _ (not_le.1 h))
  have aux_sym_8921 : e.degree = e 0 + e 1 := by rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]
  suffices hM : M ≤ e' * d₀ by
    calc M ≤ e' * d₀ := hM
      _ ≤ e' * e.degree := Nat.mul_le_mul_left _ h_step_1382
      _ = e' * e 0 + e' * e 1 := by rw [aux_sym_8921, mul_add]
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨xs, hxs⟩ : ∃ xs : Fin 2 → ℂ,
      MvPolynomial.eval xs (MvPolynomial.homogeneousComponent d₀ G) ≠ 0 := by
    by_contra h
    exact h_step_14478 (MvPolynomial.funext fun x => by simp [not_not.1 (not_exists.1 h x)])
  set τ : Fin 2 → ℍ := ![g₁ • complexDef_102 c, g₂ • complexDef_102 c] with hτ
  have hjc : ∀ i, aux_sym_10519 (τ i) = c := fun i => by
    fin_cases i <;> exact (aux_eq_lem_5892 _ _).trans (aux_eq_lem_9715 hc)
  have h_step_26621 : ∀ i, analyticOrderAt (fun z : ℂ => aux_sym_10519 (ofComplex z) - (c : ℂ)) (τ i : ℂ) =
      (e' : ℕ) := by
    intro i
    have h := h_step_23508 (τ i)
    rw [hjc i] at h
    rw [h, aux_sym_7719]
    rcases hc with rfl | rfl <;> norm_num
  have hfac : ∀ i, ∃ φ : ℂ → ℂ, AnalyticAt ℂ φ (τ i : ℂ) ∧ φ (τ i : ℂ) ≠ 0 ∧
      ∀ᶠ z in 𝓝 (τ i : ℂ), aux_sym_10519 (ofComplex z) - (c : ℂ) = (z - τ i) ^ e' • φ z := by
    intro i
    have han : AnalyticAt ℂ (fun z : ℂ => aux_sym_10519 (ofComplex z) - (c : ℂ)) (τ i : ℂ) := by
      by_contra hna
      have := h_step_26621 i
      rw [analyticOrderAt_of_not_analyticAt hna] at this
      exact h_step_34226.ne (by exact_mod_cast this)
    exact han.analyticOrderAt_eq_natCast.1 (h_step_26621 i)
  choose φ hφ h_step_1004 hfg using hfac
  have hu : ∀ i, ∃ u : ℂ, u ^ e' * φ i (τ i) = xs i := by
    intro i
    obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (xs i / φ i (τ i)) h_step_34226
    exact ⟨u, by rw [hu, div_mul_cancel₀ _ (h_step_1004 i)]⟩
  choose u hu using hu
  set w : Fin 2 → ℝ → ℂ := fun i s => (τ i : ℂ) + (s : ℂ) * u i with hw
  set y : ℝ → Fin 2 → ℂ := fun s i => u i ^ e' * φ i (w i s) with hy
  have hwc : ∀ i, Continuous (w i) := fun i =>
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hw0 : ∀ i, w i 0 = τ i := fun i => by simp [w]
  have hwt : ∀ i, Filter.Tendsto (w i) (𝓝 0) (𝓝 (τ i : ℂ)) := fun i => by
    have := (hwc i).tendsto 0
    rwa [hw0 i] at this
  have hyc : ContinuousAt y 0 := by
    refine continuousAt_pi.2 fun i => continuousAt_const.mul ?_
    exact (hφ i).continuousAt.comp_of_eq (hwc i).continuousAt (hw0 i)
  have hy0 : y 0 = xs := by
    funext i
    show u i ^ e' * φ i (w i 0) = xs i
    rw [hw0, hu]
  set Φ : ℝ → ℂ := fun s => ∑ k ∈ Finset.range (G.totalDegree + 1),
    ((s : ℂ) ^ e') ^ (k - d₀) * MvPolynomial.eval (y s) (MvPolynomial.homogeneousComponent k G)
    with hΦ
  have h_step_4284 : ∀ s : ℝ, ((s : ℂ) ^ e') ^ d₀ * Φ s = MvPolynomial.eval (((s : ℂ) ^ e') • y s) G := by
    intro s
    conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent G]
    rw [map_sum]
    show _ * ∑ k ∈ Finset.range (G.totalDegree + 1), _ = _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [eval_eq_of_mvpoly_complex_lem_14 (MvPolynomial.homogeneousComponent_isHomogeneous k G)]
    by_cases hk : k < d₀
    · simp [aux_sym_8976 k hk]
    · rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' (not_lt.1 hk)]
  have h_step_6692 : Φ 0 = MvPolynomial.eval xs (MvPolynomial.homogeneousComponent d₀ G) := by
    show ∑ k ∈ Finset.range (G.totalDegree + 1), (((0 : ℝ) : ℂ) ^ e') ^ (k - d₀) *
      MvPolynomial.eval (y 0) (MvPolynomial.homogeneousComponent k G) = _
    rw [hy0, Complex.ofReal_zero, Finset.sum_eq_single d₀]
    · simp
    · intro k _ hk
      rcases lt_or_gt_of_ne hk with hk | hk
      · simp [aux_sym_8976 k hk]
      · rw [zero_pow h_step_34226.ne', zero_pow (Nat.sub_ne_zero_of_lt hk), zero_mul]
    · intro h
      exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le h_step_10004)) h
  have h_step_7858 : Filter.Tendsto Φ (𝓝 0) (𝓝 (Φ 0)) := by
    refine tendsto_finsetSum _ fun k _ => ?_
    refine Filter.Tendsto.mul ?_ ?_
    · exact (((Complex.continuous_ofReal.pow e').pow _).tendsto 0)
    · exact ((MvPolynomial.continuous_eval _).continuousAt.comp hyc).tendsto
  set aux_sym_2730 : Fin 2 → ℝ := fun i => 2 * ‖u i‖ / (τ i).im with h_step_3248
  set aux_sym_2312 : ℝ := aux_sym_2730 0 + aux_sym_2730 1 + 1 with hKc
  have h_step_37074 : ∀ i, 0 ≤ aux_sym_2730 i := fun i => by have := (τ i).im_pos; positivity
  have h_step_24384 : ∀ i, aux_sym_2730 i ≤ aux_sym_2312 := by
    intro i
    have h0 := h_step_37074 0
    have h1 := h_step_37074 1
    fin_cases i
    · show aux_sym_2730 0 ≤ aux_sym_2730 0 + aux_sym_2730 1 + 1
      linarith
    · show aux_sym_2730 1 ≤ aux_sym_2730 0 + aux_sym_2730 1 + 1
      linarith
  have h_step_16457 : 0 < aux_sym_2312 := by have := h_step_37074 0; have := h_step_37074 1; linarith
  have aux_sym_398 : ∀ᶠ s : ℝ in 𝓝[>] 0, ‖Φ s‖ ≤ |C| * aux_sym_2312 ^ M * s := by
    have e1 : ∀ᶠ s : ℝ in 𝓝 0, ∀ i,
        aux_sym_10519 (ofComplex (w i s)) - (c : ℂ) = (w i s - τ i) ^ e' • φ i (w i s) :=
      Filter.eventually_all.2 fun i => (hwt i).eventually (hfg i)
    have e2 : ∀ᶠ s : ℝ in 𝓝 0, ∀ i, (τ i).im / 2 < (w i s).im :=
      Filter.eventually_all.2 fun i =>
        ((Complex.continuous_im.tendsto _).comp (hwt i)).eventually
          (lt_mem_nhds (show (τ i).im / 2 < (τ i : ℂ).im by
            have := (τ i).im_pos
            change (τ i).im / 2 < (τ i).im
            linarith))
    have aux_sym_7858 : ∀ᶠ s : ℝ in 𝓝 0, aux_sym_2312 * s < r₀ := by
      have ht : Filter.Tendsto (fun s : ℝ => aux_sym_2312 * s) (𝓝 0) (𝓝 0) := by
        simpa using (continuous_const.mul continuous_id).tendsto (0 : ℝ) (f := fun s : ℝ => aux_sym_2312 * s)
      exact ht.eventually (gt_mem_nhds hr₀)
    have aux_sym_755 : ∀ᶠ s : ℝ in 𝓝 0, s < 1 := gt_mem_nhds one_pos
    filter_upwards [nhdsWithin_le_nhds e1, nhdsWithin_le_nhds e2, nhdsWithin_le_nhds aux_sym_7858,
      nhdsWithin_le_nhds aux_sym_755, self_mem_nhdsWithin] with s h1 h2 h3 h4 h5
    have h5 : 0 < s := h5
    have hpos : ∀ i, 0 < (w i s).im := fun i =>
      lt_trans (by linarith [(τ i).im_pos]) (h2 i)
    set z : Fin 2 → ℍ := fun i => ofComplex (w i s) with hz
    have aux_sym_1439 : ∀ i, (z i : ℂ) = w i s := fun i => by
      show ((ofComplex (w i s) : ℍ) : ℂ) = w i s
      rw [ofComplex_apply_of_im_pos (hpos i)]
    have hdist : ∀ i, dist (z i) (τ i) ≤ aux_sym_2312 * s := by
      intro i
      refine (dist_le_dist_coe_div_sqrt _ _).trans ?_
      have hzi : (z i).im = (w i s).im := by rw [UpperHalfPlane.im, aux_sym_1439]
      rw [aux_sym_1439, hzi]
      have hτi := (τ i).im_pos
      have hsq : (τ i).im / 2 ≤ √((w i s).im * (τ i).im) := by
        apply Real.le_sqrt_of_sq_le
        nlinarith [h2 i]
      have hd : dist (w i s) (τ i : ℂ) = s * ‖u i‖ := by
        rw [dist_eq_norm]
        simp only [w, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos h5]
      calc dist (w i s) (τ i : ℂ) / √((w i s).im * (τ i).im)
          ≤ dist (w i s) (τ i : ℂ) / ((τ i).im / 2) :=
            div_le_div_of_nonneg_left dist_nonneg (by positivity) hsq
        _ = aux_sym_2730 i * s := by
          rw [hd, div_div_eq_mul_div]
          simp only [aux_sym_2730]
          ring
        _ ≤ aux_sym_2312 * s := mul_le_mul_of_nonneg_right (h_step_24384 i) h5.le
    have hj : ∀ i, aux_sym_10519 (z i) = (c : ℂ) + (((s : ℂ) ^ e') • y s) i := by
      intro i
      have hi := h1 i
      have hws : w i s - τ i = (s : ℂ) * u i := by simp [w]
      rw [hws, smul_eq_mul] at hi
      show aux_sym_10519 (ofComplex (w i s)) = (c : ℂ) + (s : ℂ) ^ e' * (u i ^ e' * φ i (w i s))
      rw [← sub_eq_iff_eq_add', hi]
      ring
    have h_step_27226 : ![aux_sym_10519 (z 0), aux_sym_10519 (z 1)] = fun i => (c : ℂ) + (((s : ℂ) ^ e') • y s) i := by
      funext i
      fin_cases i
      · exact hj 0
      · exact hj 1
    have hb := hPb (z 0) (z 1) (aux_sym_2312 * s) h3 (hdist 0) (hdist 1)
    rw [h_step_27226, ← hG, ← h_step_4284, norm_mul, norm_pow, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg h5.le] at hb
    have aux_sym_5406 : s ^ M ≤ (s ^ e') ^ d₀ * s := by
      rw [← pow_mul, ← pow_succ]
      exact pow_le_pow_of_le_one h5.le h4.le hlt
    have hA : 0 < (s ^ e') ^ d₀ := by positivity
    have hfin : (s ^ e') ^ d₀ * ‖Φ s‖ ≤ (s ^ e') ^ d₀ * (|C| * aux_sym_2312 ^ M * s) :=
      calc (s ^ e') ^ d₀ * ‖Φ s‖ ≤ C * (aux_sym_2312 * s) ^ M := hb
        _ ≤ |C| * (aux_sym_2312 * s) ^ M := mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
        _ = |C| * aux_sym_2312 ^ M * s ^ M := by rw [mul_pow]; ring
        _ ≤ |C| * aux_sym_2312 ^ M * ((s ^ e') ^ d₀ * s) := mul_le_mul_of_nonneg_left aux_sym_5406 (by positivity)
        _ = (s ^ e') ^ d₀ * (|C| * aux_sym_2312 ^ M * s) := by ring
    exact le_of_mul_le_mul_left hfin hA
  have hlim : Filter.Tendsto (fun s => ‖Φ s‖) (𝓝[>] 0) (𝓝 ‖Φ 0‖) :=
    h_step_7858.norm.mono_left nhdsWithin_le_nhds
  have h_step_30309 : Filter.Tendsto (fun s : ℝ => |C| * aux_sym_2312 ^ M * s) (𝓝[>] 0) (𝓝 0) := by
    have ht : Filter.Tendsto (fun s : ℝ => |C| * aux_sym_2312 ^ M * s) (𝓝 0) (𝓝 (|C| * aux_sym_2312 ^ M * 0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    simpa using ht.mono_left nhdsWithin_le_nhds
  have hle := le_of_tendsto_of_tendsto hlim h_step_30309 aux_sym_398
  have aux_sym_8036 : Φ 0 ≠ 0 := by rw [h_step_6692]; exact hxs
  exact aux_sym_8036 (norm_le_zero_iff.1 hle)

end AuxNs3019
