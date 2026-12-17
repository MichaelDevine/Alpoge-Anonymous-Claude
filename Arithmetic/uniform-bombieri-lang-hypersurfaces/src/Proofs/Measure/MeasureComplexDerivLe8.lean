import Proofs.General.AuxLemmas649
import Proofs.Calculus.ComplexDerivEventually2
import Proofs.Measure.MeasureIntegrableIntegralLe27
import Proofs.Measure.MeasureMvpolyMatrixEq6
import Proofs.Measure.MeasurableMeasureIntegrable5

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace aux_sym_5167.AuxNs5459.AuxNs376

variable {N n : ℕ}

private lemma aux_sym_7220 (v : AuxStruct22 N) : 0 ≤ aux_sym_1914 v := Finset.sum_nonneg fun i _ => by positivity

private lemma norm_sqrt_le_lem_2 (v : AuxStruct22 N) : ‖v‖ ≤ Real.sqrt (aux_sym_1914 v) := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
  have h : ‖v i‖ ^ 2 ≤ aux_sym_1914 v :=
    Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ i)
  simpa [abs_of_nonneg (norm_nonneg (v i))] using Real.abs_le_sqrt h

private lemma aux_eq_lem_2454 (c : ℂ) (v : AuxStruct22 N) : aux_sym_1914 (c • v) = ‖c‖ ^ 2 * aux_sym_1914 v := by
  simp only [aux_sym_1914, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private lemma aux_eq_zero_lem_744 : aux_sym_1914 (0 : AuxStruct22 N) = 0 := by simp [aux_sym_1914]

private lemma le_of_complex_lem_103 (X : ℂ → AuxStruct22 N) : 0 ≤ aux_sym_1195 X :=
  setIntegral_nonneg measurableSet_ball fun _ _ => div_nonneg (aux_sym_7220 _) (aux_sym_7220 _)

private lemma eq_of_complex_lem_241 (hG : sum_aux_7) {y : AuxStruct22 N} (hy : y ≠ 0) (V : AuxStruct22 N) {c : ℂ} (hc : c ≠ 0) :
    aux_decl_566 (c • y) (c • V) = aux_decl_566 y V := by
  simpa using (((hG N 0).2 y hy).2 V).2.2.2 c 0 hc

private lemma deriv_eq_of_complex_dist_lem_2 {X : ℂ → AuxStruct22 N} (hX : DifferentiableOn ℂ X (ball 0 1)) (c : ℂ) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : deriv (fun w => c • X w) z = c • deriv X z :=
  deriv_const_smul c ((hX z hz).differentiableAt (isOpen_ball.mem_nhds hz))

section aux_sym_1527
variable (C : aux_sym_1527 N n) (δ : ℝ) (φ : AuxStruct22 N → ℝ)

private lemma of_complex_lem_809 (hP : auxDef_3803) {x : AuxStruct22 N} {X : ℂ → AuxStruct22 N} (hX : C.AuxNs331 x X)
    {c : ℂ} (hc : c ≠ 0) : C.AuxNs331 x fun z => c • X z := by
  obtain ⟨⟨hd, hp⟩, ⟨c₀, h₀⟩, hi⟩ := hX
  refine ⟨⟨hd.const_smul c, fun z hz => ((hP N n C.toPair _ (hp z hz).1).2.2.1 (hp z hz)).1 c hc⟩,
    ⟨c * c₀, by simp [h₀, smul_smul]⟩, ?_⟩
  refine hi.congr_fun (fun z hz => ?_) measurableSet_ball
  have aux_sym_8036 : aux_sym_1914 (X z) ≠ 0 := by
    intro h0
    have : X z = 0 := by
      funext i
      have h := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).1 h0 i (Finset.mem_univ i)
      simpa using h
    exact (hp z hz).1.1 this
  have aux_sym_514 : ‖c‖ ^ 2 ≠ 0 := by positivity
  simp only [deriv_eq_of_complex_dist_lem_2 hd c hz, aux_eq_lem_2454]
  field_simp

private lemma eq_of_complex_lem_90 {X : ℂ → AuxStruct22 N} (hX : C.toPair.AuxNs2932 X) {c : ℂ} (hc : c ≠ 0) :
    aux_sym_1195 (fun z => c • X z) = aux_sym_1195 X := by
  refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
  have aux_sym_8036 : aux_sym_1914 (X z) ≠ 0 := by
    intro h0
    have : X z = 0 := by
      funext i
      have h := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).1 h0 i (Finset.mem_univ i)
      simpa using h
    exact (hX.2 z hz).1.1 this
  have aux_sym_514 : ‖c‖ ^ 2 ≠ 0 := by positivity
  simp only [deriv_eq_of_complex_dist_lem_2 hX.1 c hz, aux_eq_lem_2454]
  field_simp

private lemma eq_of_complex_lem_227 (hF : aux_decl_748) (hφ : auxDef_262 φ) {X : ℂ → AuxStruct22 N} (hX : C.toPair.AuxNs2932 X)
    {c : ℂ} (hc : c ≠ 0) : C.integralComplexDerivDef_2 δ φ (fun z => c • X z) = C.integralComplexDerivDef_2 δ φ X := by
  obtain ⟨b, hb⟩ := (hF N n C δ φ hφ).2.1
  refine setIntegral_congr_fun measurableSet_ball fun z hz => ?_
  simp only [deriv_eq_of_complex_dist_lem_2 hX.1 c hz]
  congr 1
  simpa using ((hb _ (hX.2 z hz).1).2 (deriv X z)).2.2 c 0 hc

private lemma eq_of_complex_lem_611 (hG : sum_aux_7) (hF : aux_decl_748) (hφ : auxDef_262 φ) (ε : ℝ) {X : ℂ → AuxStruct22 N}
    (hX : C.toPair.AuxNs2932 X) {c : ℂ} (hc : c ≠ 0) : C.aux_sym_5421 δ φ ε (fun z => c • X z) = C.aux_sym_5421 δ φ ε X := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  simp only [aux_sym_1527.aux_sym_5421, eq_of_complex_lem_227 C δ φ hF hφ hX hc, eq_of_complex_lem_90 C hX hc, deriv_eq_of_complex_dist_lem_2 hX.1 c h0,
    eq_of_complex_lem_241 hG (hX.2 0 h0).1.1 _ hc]

private lemma aux_lem_19726 {x : AuxStruct22 N} (hx : x ∈ C.aux_decl_300) : C.AuxNs331 x fun _ => x :=
  ⟨⟨differentiableOn_const x, fun _ _ => hx⟩, ⟨1, (one_smul ℂ x).symm⟩, by simp [aux_sym_1914]⟩

private lemma aux_eq_zero_lem_1438 (hF : aux_decl_748) (hφ : auxDef_262 φ) (ε : ℝ) {x : AuxStruct22 N} (hx : x ∈ C.aux_sym_8060) :
    C.aux_sym_5421 δ φ ε (fun _ => x) = 0 := by
  obtain ⟨H, -, hH⟩ := (hF N n C δ φ hφ).1
  have aux_sym_4336 : C.aux_sym_198 δ φ x 0 = 0 := by rw [((hH x hx).2 0)]; simp [aux_sym_1413]
  simp [aux_sym_1527.aux_sym_5421, aux_sym_1527.integralComplexDerivDef_2, aux_sym_1195, aux_decl_566, aux_sym_1914, aux_sym_4336]

private lemma aux_le_lem_960 (hG : sum_aux_7) (hP : auxDef_3803) {x : AuxStruct22 N} {D : ℝ} (h_step_35767 : C.toPair.derivDef x D)
    {X : ℂ → AuxStruct22 N} (hX : C.AuxNs331 x X) : aux_decl_566 (X 0) (deriv X 0) ≤ D := by
  obtain ⟨hd, ⟨c, hc⟩, -⟩ := id hX
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have h_step_54353 : X 0 ≠ 0 := (hd.2 0 h0).1.1
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc; exact h_step_54353 hc
  have hdisc : C.toPair.AuxNs2932 fun z => c⁻¹ • X z := (of_complex_lem_809 C hP hX (inv_ne_zero hc0)).1
  have h := h_step_35767 _ hdisc (by simp [hc, smul_smul, inv_mul_cancel₀ hc0])
  rw [deriv_eq_of_complex_dist_lem_2 hd.1 _ h0] at h
  have he : aux_decl_566 (X 0) (deriv X 0) = aux_decl_566 x (c⁻¹ • deriv X 0) := by
    rw [← eq_of_complex_lem_241 hG h_step_54353 (deriv X 0) (inv_ne_zero hc0)]
    simp [hc, smul_smul, inv_mul_cancel₀ hc0]
  rw [he]; exact h

end aux_sym_1527

section aux_sym_1527
variable (C : aux_sym_1527 N n) (δ : ℝ) (φ : AuxStruct22 N → ℝ)

private lemma aux_sym_2026 (hG : sum_aux_7) (hP : auxDef_3803) {x : AuxStruct22 N} {D A ε : ℝ} (h_step_35767 : C.toPair.derivDef x D)
    (hA : ∀ X, C.AuxNs331 x X → -A ≤ C.integralComplexDerivDef_2 δ φ X) {X : ℂ → AuxStruct22 N} (hX : C.AuxNs331 x X) :
    C.aux_sym_5421 δ φ ε X ≤ D + A - ε * aux_sym_1195 X := by
  have h1 := aux_le_lem_960 C hG hP h_step_35767 hX
  have h2 := hA X hX
  simp only [aux_sym_1527.aux_sym_5421]
  linarith

private lemma aux_exists_lem_526 (hH : AuxNs2591) (hG : sum_aux_7) (hP : auxDef_3803) (hF : aux_decl_748)
    (hE : integrableIntegralComplexDef) (hD : integralComplexDerivDef) (h_step_43642 : auxDef_13867) (hφ : auxDef_262 φ) {x : AuxStruct22 N} {D A : ℝ} (hx : x ∈ C.aux_decl_300)
    (h_step_35767 : C.toPair.derivDef x D) (hA : ∀ X, C.AuxNs331 x X → -A ≤ C.integralComplexDerivDef_2 δ φ X) {ε : ℝ} (hε : 0 < ε) :
    ∃ X, C.complexDef_7 δ φ ε x X := by
  set S := {g | ∃ X, C.AuxNs331 x X ∧ C.aux_sym_5421 δ φ ε X = g} with hS
  have aux_sym_8036 : S.Nonempty := ⟨_, fun _ => x, aux_lem_19726 C hx, rfl⟩
  have hbdd : BddAbove S := by
    refine ⟨D + A, ?_⟩
    rintro g ⟨X, hX, rfl⟩
    have := aux_sym_2026 C δ φ (ε := ε) hG hP h_step_35767 hA hX
    nlinarith [le_of_complex_lem_103 X]
  set M := sSup S with hM
  have hseq : ∀ k : ℕ, ∃ X, C.AuxNs331 x X ∧ X 0 = x ∧ M - 1 / (k + 1) < C.aux_sym_5421 δ φ ε X := by
    intro k
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨g, ⟨X, hX, rfl⟩, hg⟩ := exists_lt_of_lt_csSup aux_sym_8036 (show M - 1 / ((k : ℝ) + 1) < M by linarith)
    obtain ⟨c, hc⟩ := hX.2.1
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
    have hc0 : c ≠ 0 := by rintro rfl; simp at hc; exact (hX.1.2 0 h0).1.1 hc
    refine ⟨fun z => c⁻¹ • X z, of_complex_lem_809 C hP hX (inv_ne_zero hc0), ?_, ?_⟩
    · simp [hc, smul_smul, inv_mul_cancel₀ hc0]
    · rwa [eq_of_complex_lem_611 C δ φ hG hF hφ ε hX.1 (inv_ne_zero hc0)]
  choose X h_step_5195 h_step_54353 h_step_22154 using hseq
  set L := (D + A - M + 1) / ε with hL
  have h_step_54773 : ∀ k, aux_sym_1195 (X k) ≤ L := by
    intro k
    have h1 := aux_sym_2026 C δ φ (ε := ε) hG hP h_step_35767 hA (h_step_5195 k)
    have h2 := h_step_22154 k
    have h3 : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    rw [hL, le_div_iff₀ hε]
    nlinarith
  have hxpos : 0 < aux_sym_1914 x := by
    rcases (aux_sym_7220 x).lt_or_eq with h | h
    · exact h
    · exfalso
      have : x = 0 := by
        funext i
        have h' := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).1 h.symm i (Finset.mem_univ i)
        simpa using h'
      exact hx.1.1 this
  have aux_sym_7917 : ∀ r < 1, ∃ κ : ℝ, ∀ k, ∀ z ∈ closedBall (0 : ℂ) r,
      Real.exp (-κ) * aux_sym_1914 x ≤ aux_sym_1914 (X k z) ∧ aux_sym_1914 (X k z) ≤ Real.exp κ * aux_sym_1914 x := by
    intro r hr
    obtain ⟨κ, hκ⟩ := MeasureIntegrableNs19.integrable_complex_ne_zero_lem (N := N) hE L r hr
    refine ⟨κ, fun k z hz => ?_⟩
    have := hκ (X k) (h_step_5195 k).1.1 (fun z hz => ((h_step_5195 k).1.2 z hz).1.1) (h_step_5195 k).2.2 (h_step_54773 k) z hz
    rwa [h_step_54353 k] at this
  have hb : ∀ r < 1, ∃ K, ∀ k, ∀ z ∈ closedBall (0 : ℂ) r, ‖X k z‖ ≤ K := by
    intro r hr
    obtain ⟨κ, hκ⟩ := aux_sym_7917 r hr
    exact ⟨Real.sqrt (Real.exp κ * aux_sym_1914 x), fun k z hz =>
      (norm_sqrt_le_lem_2 _).trans (Real.sqrt_le_sqrt (hκ k z hz).2)⟩
  obtain ⟨Y, σ, hσ, h_step_53363, hconv⟩ :=
    ComplexDerivNs18.complex_deriv_exists_of_norm_lem hH X (fun k => (h_step_5195 k).1.1) hb
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have h_step_32150 : ∀ z ∈ ball (0 : ℂ) 1, Y z ≠ 0 := by
    intro z hz h_step_54736
    have ht : Tendsto (fun k => X (σ k) z) atTop (𝓝 (Y z)) := hconv.tendsto_at hz
    obtain ⟨κ, hκ⟩ := aux_sym_7917 ‖z‖ (by simpa using hz)
    have h_step_36865 : Continuous (aux_sym_1914 : AuxStruct22 N → ℝ) := by unfold aux_sym_1914; fun_prop
    have aux_sym_8976 : Real.exp (-κ) * aux_sym_1914 x ≤ aux_sym_1914 (Y z) :=
      ge_of_tendsto ((h_step_36865.tendsto _).comp ht)
        (Eventually.of_forall fun k => (hκ (σ k) z (by simp)).1)
    rw [h_step_54736, aux_eq_zero_lem_744] at aux_sym_8976
    have : 0 < Real.exp (-κ) * aux_sym_1914 x := by positivity
    linarith
  have h_step_33655 : Y 0 = x := by
    have ht : Tendsto (fun k => X (σ k) 0) atTop (𝓝 (Y 0)) := hconv.tendsto_at h0
    simp only [h_step_54353] at ht
    exact (tendsto_nhds_unique tendsto_const_nhds ht).symm
  have h_step_20233 : C.toPair.AuxNs2932 Y :=
    h_step_43642 N n C.toPair (fun k => X (σ k)) Y (fun k => (h_step_5195 (σ k)).1) hconv h_step_32150 (h_step_33655 ▸ hx)
  obtain ⟨h_step_46113, h_step_25427⟩ := MeasurableMeasureNs113.frequently_filter_le_of_complex_lem hF hD C δ φ hφ x ε L hε
    (fun k => X (σ k)) (fun k => h_step_5195 (σ k)) (fun k => h_step_54353 (σ k)) (fun k => h_step_54773 (σ k)) Y h_step_20233 hconv
  have h_step_48145 : M ≤ C.aux_sym_5421 δ φ ε Y := by
    refine le_of_forall_pos_lt_add fun θ hθ => ?_
    obtain ⟨K, hK⟩ := exists_nat_gt (2 / θ)
    obtain ⟨k, hk, h_step_54400⟩ := ((h_step_25427 (θ / 2) (half_pos hθ)).and_eventually (eventually_ge_atTop K)).exists
    have h1 := h_step_22154 (σ k)
    have h_step_30879 : (K : ℝ) ≤ σ k := by exact_mod_cast h_step_54400.trans (hσ.id_le k)
    have h2 : 1 / ((σ k : ℝ) + 1) < θ / 2 := by
      rw [div_lt_iff₀ (by positivity)]
      have : 2 / θ < (σ k : ℝ) + 1 := by linarith
      rw [div_lt_iff₀ hθ] at this
      linarith
    linarith
  exact ⟨Y, h_step_46113, fun Z aux_sym_5944 => (le_csSup hbdd ⟨Z, aux_sym_5944, rfl⟩).trans h_step_48145⟩

end aux_sym_1527

theorem aux_lem_27976 : auxDef_10649 := by
  intro hH hG _ hE hP hF hD hT h_step_43642 N n C δ φ x D hφ hx h_step_35767 h_step_27821 η hη
  obtain ⟨A, hA⟩ :=
    MeasureMvpolyNs24.aux_le_lem_7468 hG hP hF hD hT C δ φ hφ x h_step_27821
  have aux_sym_9549 : ∀ ε : ℝ, 0 < ε → ∃ X, C.complexDef_7 δ φ ε x X := fun ε hε =>
    aux_exists_lem_526 C δ φ hH hG hP hF hE hD h_step_43642 hφ hx h_step_35767 hA hε
  choose! h_step_11141 hXe using aux_sym_9549
  set e : ℕ → ℝ := fun k => η / 2 / 2 ^ k with h_step_49467
  have he : ∀ k, 0 < e k := fun k => by positivity
  have h_step_30414 : ∀ k, e (k + 1) = e k / 2 := fun k => by simp only [h_step_49467, pow_succ]; ring
  set a : ℕ → ℝ := fun k => C.aux_sym_5421 δ φ (e k) (h_step_11141 (e k)) with h_step_6211
  have ha0 : ∀ k, 0 ≤ a k := fun k => by
    have := (hXe (e k) (he k)).2 _ (aux_lem_19726 C hx)
    rwa [aux_eq_zero_lem_1438 C δ φ hF hφ _ hx.1] at this
  have h_step_11217 : ∀ k, a k ≤ D + A := fun k => by
    have := aux_sym_2026 C δ φ (ε := e k) hG hP h_step_35767 hA (hXe (e k) (he k)).1
    nlinarith [le_of_complex_lem_103 (h_step_11141 (e k)), he k]
  have aux_sym_5024 : ∀ k, a k + e k / 2 * aux_sym_1195 (h_step_11141 (e k)) ≤ a (k + 1) := fun k => by
    have := (hXe (e (k + 1)) (he (k + 1))).2 _ (hXe (e k) (he k)).1
    simp only [h_step_6211, aux_sym_1527.aux_sym_5421, h_step_30414] at this ⊢
    linarith
  have hk : ∃ k, a (k + 1) - a k ≤ η / 4 := by
    by_contra hcon
    push Not at hcon
    have h_step_47766 : ∀ m : ℕ, a 0 + m * (η / 4) ≤ a m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => push_cast; linarith [hcon m]
    obtain ⟨m, hm⟩ := exists_nat_gt ((D + A) / (η / 4))
    rw [div_lt_iff₀ (by positivity)] at hm
    linarith [h_step_47766 m, h_step_11217 m, ha0 0]
  obtain ⟨k, hk⟩ := hk
  have h_step_44514 : e k ≤ η / 2 := by
    simp only [h_step_49467]
    rw [div_le_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    nlinarith
  refine ⟨e k, he k, h_step_11141 (e k), hXe (e k) (he k), ?_, ?_⟩
  · have := aux_sym_5024 k
    nlinarith
  · have h1 := aux_le_lem_960 C hG hP h_step_35767 (hXe (e k) (he k)).1
    have h2 := ha0 k
    have h3 := mul_nonneg (he k).le (le_of_complex_lem_103 (h_step_11141 (e k)))
    simp only [h_step_6211, aux_sym_1527.aux_sym_5421] at h2
    linarith

end aux_sym_5167.AuxNs5459.AuxNs376
