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


namespace AuxNs3824

variable {Y : Type} [TopologicalSpace Y]

def up (Q : MvPolynomial (Fin 1) ℂ) : ℂ[X] := MvPolynomial.aeval (fun _ => (X : ℂ[X])) Q


lemma eval_eq_of_mvpoly_lem_26 (Q : MvPolynomial (Fin 1) ℂ) (ξ : AuxStruct22 1) :
    MvPolynomial.eval ξ Q = (up Q).eval (ξ 0) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [up]
  | add p q hp hq => rw [map_add, hp, hq]; simp [up]
  | mul_X p i hp =>
    simp only [up, map_mul, MvPolynomial.aeval_X, Polynomial.eval_mul, Polynomial.eval_X,
      MvPolynomial.eval_X] at *
    rw [hp, Subsingleton.elim i 0]


lemma aux_ne_zero_lem_704 {Q : MvPolynomial (Fin 1) ℂ} (hQ : Q ≠ 0) : up Q ≠ 0 := by
  intro h0
  apply hQ
  apply MvPolynomial.funext
  intro ξ
  rw [eval_eq_of_mvpoly_lem_26, h0]
  simp


lemma eventually_eval_ne_zero_of_poly_lem {P : ℂ[X]} (hP : P ≠ 0) : ∀ᶠ T in cofinite, P.eval T ≠ 0 := by
  rw [Filter.eventually_cofinite]
  simpa using Polynomial.finite_setOfPred_isRoot hP


lemma complex_eval_ne_zero_lem {P : ℂ[X]} (hP : P ≠ 0) : ∀ᵐ T : ℂ, P.eval T ≠ 0 := by
  rw [ae_iff]
  have h1 := (Polynomial.finite_setOfPred_isRoot hP).measure_zero volume
  simpa [Polynomial.IsRoot] using h1


lemma mvpoly_eventually_ne_zero_of_complex_lem {Q : MvPolynomial (Fin 1) ℂ} (hQ : Q ≠ 0) :
    ∀ᶠ T in cofinite, MvPolynomial.eval (fun _ => T) Q ≠ 0 := by
  filter_upwards [eventually_eval_ne_zero_of_poly_lem (aux_ne_zero_lem_704 hQ)] with T hT
  rwa [eval_eq_of_mvpoly_lem_26]


omit [TopologicalSpace Y] in
lemma aux_sym_10508 (F : aux_sym_2191 Y 1) (G : Y → ℝ≥0∞) :
    F.aux_sym_127 G = ∫⁻ T : ℂ, ∑' y : F.aux_sym_124 (fun _ => T), G y := by
  have hp := (volume_preserving_funUnique (Fin 1) ℂ).symm
  have h1 := lintegral_map_equiv (μ := (volume : Measure ℂ))
    (fun ξ : Fin 1 → ℂ => ∑' y : F.aux_sym_124 ξ, G y) (MeasurableEquiv.funUnique (Fin 1) ℂ).symm
  rw [hp.map_eq] at h1
  unfold aux_sym_2191.aux_sym_127
  exact h1


lemma aux_eq_lem_10196 (F : aux_sym_2191 Y 1) (hF : F.mvpolyEvalDef_9) {A : Subalgebra ℂ ℂ⸨X⸩} (φ b : A)
    (x : Y → A →ₐ[ℂ] ℂ) (hx : ∀ T, MvPolynomial.eval T F.Δ ≠ 0 → BijOn x (F.aux_sym_124 T) (aux_sym_8060 φ (T 0)))
    (P : ℂ[X]) (hP : P ≠ 0) (G : Y → ℂ)
    (hG : ∀ y ∈ F.Ω, P.eval (F.p y 0) ≠ 0 → G y = x y b / P.eval (F.p y 0)) :
    aux_sym_1195 φ b P = F.aux_sym_127 fun y => ‖G y‖ₑ ^ 2 := by
  have hΔ : ∀ᵐ T : ℂ, MvPolynomial.eval (fun _ => T) F.Δ ≠ 0 := by
    filter_upwards [complex_eval_ne_zero_lem (aux_ne_zero_lem_704 hF.1)] with T hT
    rwa [eval_eq_of_mvpoly_lem_26]
  rw [aux_sym_10508]
  unfold aux_sym_1195
  refine lintegral_congr_ae ?_
  filter_upwards [hΔ, complex_eval_ne_zero_lem hP] with T hT h_step_44540
  have hb := hx _ hT
  refine ((hb.equiv x).tsum_eq (fun w : aux_sym_8060 φ T => ‖w.1 b / P.eval T‖ₑ ^ 2)).symm.trans
    (tsum_congr fun y => ?_)
  have hy := y.2
  have hpy : F.p y 0 = T := congrFun (hy.2 : F.p y.1 = fun _ => T) 0
  rw [hG y.1 hy.1 (by rw [hpy]; exact h_step_44540), hpy]
  rfl


lemma aux_ne_zero_lem_700 {k : ℕ} (hk : 0 < k) (y : ℂ⸨X⸩) (hy : AuxNs2916 k y) : aux_sym_1508 y ≠ 0 := by
  intro h0
  have h1 := LaurentSeries.derivative_iterate_coeff (R := ℂ) 1 y (-(k : ℤ) - 1)
  simp only [Function.iterate_one] at h1
  have h2 : aux_sym_1508 y = LaurentSeries.derivative ℂ y := rfl
  rw [← h2, h0] at h1
  have h4 : -(k : ℤ) - 1 + ((1 : ℕ) : ℤ) = -(k : ℤ) := by push_cast; ring
  rw [h4, hy.1] at h1
  simp only [descPochhammer_one, Polynomial.smeval_X, HahnSeries.coeff_zero] at h1
  have hk' : (-(k : ℤ)) ≠ 0 := by omega
  have h3 : ((-(k : ℤ)) • (1 : ℂ)) ≠ 0 := by
    rw [zsmul_eq_mul, mul_one]; exact_mod_cast hk'
  apply h3
  convert h1.symm using 2
  simp


lemma lt_of_laurent_lem {k : ℕ} (hk : 0 < k) (y : ℂ⸨X⸩) (hy : AuxNs2916 k y) : y.order < 0 := by
  have h1 : y.coeff (-(k : ℤ)) ≠ 0 := by rw [hy.1]; exact one_ne_zero
  have h2 := HahnSeries.order_le_of_coeff_ne_zero h1
  omega

lemma aeval_eval_eq_of_poly_lem_24 {A : Subalgebra ℂ ℂ⸨X⸩} (w : A →ₐ[ℂ] ℂ) (φ : A) (q : ℂ[X]) :
    w (aeval φ q) = q.eval (w φ) := by
  rw [← Polynomial.aeval_algHom_apply, Polynomial.coe_aeval_eq_eval]

lemma aux_le_lem_4018 {n : ℕ} (ξ : AuxStruct22 n) : 0 ≤ aux_sym_1914 ξ := by
  unfold aux_sym_1914
  positivity

lemma aux_sym_2687 {n : ℕ} (Q : MvPolynomial (Fin n) ℂ) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ ξ : AuxStruct22 n, ‖MvPolynomial.eval ξ Q‖ ≤ K * (1 + aux_sym_1914 ξ) ^ Q.totalDegree := by
  refine ⟨∑ d ∈ Q.support, ‖Q.coeff d‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun ξ => ?_⟩
  have h0 := aux_le_lem_4018 ξ
  have h1 : 1 ≤ 1 + aux_sym_1914 ξ := le_add_of_nonneg_right h0
  have hi : ∀ i, ‖ξ i‖ ≤ 1 + aux_sym_1914 ξ := by
    intro i
    have h2 : ‖ξ i‖ ^ 2 ≤ aux_sym_1914 ξ := by
      unfold aux_sym_1914
      exact Finset.single_le_sum (f := fun j => ‖ξ j‖ ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ i)
    nlinarith [norm_nonneg (ξ i)]
  rw [MvPolynomial.eval_eq, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
  rw [norm_mul, norm_prod]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  calc ∏ i ∈ d.support, ‖ξ i ^ d i‖ = ∏ i ∈ d.support, ‖ξ i‖ ^ d i := by simp [norm_pow]
    _ ≤ ∏ i ∈ d.support, (1 + aux_sym_1914 ξ) ^ d i := by
        gcongr with i
        exact hi i
    _ = (1 + aux_sym_1914 ξ) ^ (∑ i ∈ d.support, d i) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ (1 + aux_sym_1914 ξ) ^ Q.totalDegree := pow_le_pow_right₀ h1 (MvPolynomial.le_totalDegree hd)

lemma of_mvpoly_complex_lem_62 {n : ℕ} (U : aux_sym_2191 Y n) (f : Y → ℂ) (E c : ℕ) (hf : U.aux_sym_8435 f)
    (hb : (fun y => MvPolynomial.eval (U.p y) U.Δ ^ E * f y) ∈ U.aux_decl_379 ((c : ℝ) • U.α)) :
    U.AuxNs3221 f := by
  obtain ⟨-, -, C0, aux_sym_9176⟩ := hb
  obtain ⟨K, hK0, hK⟩ := aux_sym_2687 U.Δ
  refine ⟨hf, E + c, K ^ c * (1 + max C0 0), fun y hy => ?_⟩
  have h_step_54353 := aux_le_lem_4018 (U.p y)
  have hX1 : 1 ≤ 1 + aux_sym_1914 (U.p y) := le_add_of_nonneg_right h_step_54353
  have aux_sym_4200 : Real.exp (((c : ℝ) • U.α) y) = (1 + aux_sym_1914 (U.p y)) ^ c := by
    simp only [Pi.smul_apply, smul_eq_mul, aux_sym_2191.α]
    rw [← Real.log_pow, Real.exp_log (by positivity)]
  have h1 := aux_sym_9176 y hy
  rw [aux_sym_4200] at h1
  have h_step_18364 : 1 ≤ (1 + aux_sym_1914 (U.p y)) ^ c := one_le_pow₀ hX1
  have aux_sym_7333 := le_max_right C0 0
  have hM1 := le_max_left C0 0
  have ht : ‖MvPolynomial.eval (U.p y) U.Δ ^ E * f y‖ ≤ (1 + max C0 0) * (1 + aux_sym_1914 (U.p y)) ^ c := by
    set t := ‖MvPolynomial.eval (U.p y) U.Δ ^ E * f y‖
    have aux_sym_9449 : 0 ≤ t := norm_nonneg _
    by_cases h : t ≤ 1
    · nlinarith
    · have h' := not_le.mp h
      nlinarith
  have hD : ‖MvPolynomial.eval (U.p y) U.Δ‖ ^ c ≤
      K ^ c * (1 + aux_sym_1914 (U.p y)) ^ (U.Δ.totalDegree * c) := by
    rw [pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hK _) c
  have h_step_19585 : U.Δ.totalDegree * c + c ≤ (E + c) * (U.Δ.totalDegree + 1) := by
    nlinarith [Nat.zero_le (E * U.Δ.totalDegree), Nat.zero_le E]
  calc ‖MvPolynomial.eval (U.p y) U.Δ‖ ^ (E + c) * ‖f y‖
        = ‖MvPolynomial.eval (U.p y) U.Δ‖ ^ c * ‖MvPolynomial.eval (U.p y) U.Δ ^ E * f y‖ := by
          rw [norm_mul, norm_pow]; ring
    _ ≤ (K ^ c * (1 + aux_sym_1914 (U.p y)) ^ (U.Δ.totalDegree * c)) *
          ((1 + max C0 0) * (1 + aux_sym_1914 (U.p y)) ^ c) :=
        mul_le_mul hD ht (norm_nonneg _) (by positivity)
    _ = K ^ c * (1 + max C0 0) * (1 + aux_sym_1914 (U.p y)) ^ (U.Δ.totalDegree * c + c) := by ring
    _ ≤ K ^ c * (1 + max C0 0) * (1 + aux_sym_1914 (U.p y)) ^ ((E + c) * (U.Δ.totalDegree + 1)) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX1 h_step_19585) (by positivity)

lemma aux_lem_28605 (hl : AuxNs263) {n : ℕ} (U : aux_sym_2191 Y n) (hU : U.mvpolyEvalDef_9) (f : Y → ℂ)
    (hf : U.AuxNs3221 f) (j : ℕ) : U.AuxNs3221 fun y => f y ^ j := by
  have hm := hl.aux_sym_11016 n Y U hU
  induction j with
  | zero => exact hm.2.2.1 _ _ (hm.1 1) (fun y _ => by simp)
  | succ j ih => exact hm.2.2.1 _ _ (hm.2.1 _ _ ih hf).2 (fun y _ => by simp [pow_succ])

lemma sum_of_complex_lem_28 {n : ℕ} (U : aux_sym_2191 Y n) {ι : Type} [Fintype ι] (h : ι → Y → ℂ) (c : ι → ℂ)
    (hh : ∀ i, U.aux_sym_8435 (h i)) : U.aux_sym_8435 fun y => ∑ i, c i * h i y := by
  intro O σ hs
  have e : (fun y => ∑ i, c i * h i y) ∘ σ = fun ξ => ∑ i, c i * (h i ∘ σ) ξ := rfl
  rw [e]
  exact DifferentiableOn.fun_sum (fun i _ => ((hh i) O σ hs).const_mul (c i))

lemma sum_mem_of_complex_lem_6 (hl : AuxNs263) {n : ℕ} (U : aux_sym_2191 Y n) (hU : U.mvpolyEvalDef_9) (h : Y → ℂ)
    (hh : U.aux_sym_8435 h) : U.aux_sym_8435 fun y => ∑ᶠ y' ∈ U.aux_sym_124 (U.p y), h y' := by
  have hs := hl.aux_sym_8886 n Y U hU
  intro O σ hσ
  obtain ⟨hO, -, h_step_11270⟩ := hσ
  intro h_step_55555 h_step_12211
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hO h_step_55555 h_step_12211
  have hΔ : ∀ ξ ∈ ball h_step_55555 r, MvPolynomial.eval ξ U.Δ ≠ 0 := fun ξ hξ => by
    have h1 := hU.2.1 _ (h_step_11270 ξ (hball hξ)).1
    rwa [(h_step_11270 ξ (hball hξ)).2] at h1
  obtain ⟨τ, hτ, hbij⟩ := hs.2.2.1 (ball h_step_55555 r) isOpen_ball (convex_ball h_step_55555 r) hΔ
  have heq : EqOn (fun ξ => ∑ i, h (τ i ξ))
      ((fun y => ∑ᶠ y' ∈ U.aux_sym_124 (U.p y), h y') ∘ σ) (ball h_step_55555 r) := by
    intro ξ hξ
    simp only [Function.comp, (h_step_11270 ξ (hball hξ)).2]
    rw [← finsum_mem_eq_of_bijOn (fun i => τ i ξ) (hbij ξ hξ) (fun i _ => rfl), finsum_mem_univ,
      finsum_eq_sum_of_fintype]
  have hd : DifferentiableOn ℂ (fun ξ => ∑ i, h (τ i ξ)) (ball h_step_55555 r) :=
    DifferentiableOn.fun_sum fun i _ => hh _ _ (hτ i)
  exact ((hd.congr fun ξ hξ => (heq hξ).symm).differentiableAt
    (ball_mem_nhds h_step_55555 hr)).differentiableWithinAt

lemma sum_mem_of_complex_lem_7 (hl : AuxNs263) {n : ℕ} (U : aux_sym_2191 Y n) (hU : U.mvpolyEvalDef_9) (h : Y → ℂ)
    (hh : U.AuxNs3221 h) : U.AuxNs3221 fun y => ∑ᶠ y' ∈ U.aux_sym_124 (U.p y), h y' := by
  have hs := hl.aux_sym_8886 n Y U hU
  obtain ⟨h_step_52819, a, C, hb⟩ := hh
  refine ⟨sum_mem_of_complex_lem_6 hl U hU h h_step_52819, a, U.aux_sym_377 * max C 0, fun x hx => ?_⟩
  have hfin := hU.2.2.2 (U.p x)
  have hcard : hfin.toFinset.card = U.aux_sym_377 := by
    rw [← Set.ncard_eq_toFinset_card _ hfin]; exact hs.2.1 _ (hU.2.1 x hx)
  set B := (1 + aux_sym_1914 (U.p x)) ^ (a * (U.Δ.totalDegree + 1))
  have hn : 0 ≤ aux_sym_1914 (U.p x) := Finset.sum_nonneg fun _ _ => by positivity
  have hB : 0 ≤ B := pow_nonneg (by linarith) _
  show _ * ‖∑ᶠ y' ∈ U.aux_sym_124 (U.p x), h y'‖ ≤ _
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  calc ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a * ‖∑ y' ∈ hfin.toFinset, h y'‖
      ≤ ‖MvPolynomial.eval (U.p x) U.Δ‖ ^ a * ∑ y' ∈ hfin.toFinset, ‖h y'‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ = ∑ y' ∈ hfin.toFinset, ‖MvPolynomial.eval (U.p y') U.Δ‖ ^ a * ‖h y'‖ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y' hy' => ?_
        rw [(hfin.mem_toFinset.1 hy').2]
    _ ≤ ∑ y' ∈ hfin.toFinset, max C 0 * B := by
        refine Finset.sum_le_sum fun y' hy' => ?_
        have h_step_23510 := hfin.mem_toFinset.1 hy'
        have h1 := hb y' h_step_23510.1
        rw [h_step_23510.2] at h1 ⊢
        exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hB)
    _ = U.aux_sym_377 * max C 0 * B := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_assoc]

lemma eq_of_poly_complex_lem_16 (hl : AuxNs263) (F : aux_sym_2191 Y 1) (hF : F.mvpolyEvalDef_9) (f g : Y → ℂ)
    (hf : F.aux_sym_8435 f) (hg : F.aux_sym_8435 g) (P : ℂ[X]) (hP : P ≠ 0)
    (h : ∀ y ∈ F.Ω, P.eval (F.p y 0) ≠ 0 → f y = g y) : ∀ y ∈ F.Ω, f y = g y := by
  have hs := hl.aux_sym_8886 1 Y F hF
  intro y hy
  have hopen : IsOpen {ξ : AuxStruct22 1 | MvPolynomial.eval ξ F.Δ ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen (F.p y) (hF.2.1 y hy)
  obtain ⟨τ, hτ, hbij⟩ :=
    hs.2.2.1 (ball (F.p y) r) isOpen_ball (convex_ball _ r) fun ζ hζ => hball hζ
  obtain ⟨i, -, hi⟩ := (hbij (F.p y) (mem_ball_self hr)).surjOn
    (show y ∈ F.aux_sym_124 (F.p y) from ⟨hy, rfl⟩)
  have hcf : ContinuousOn (f ∘ τ i) (ball (F.p y) r) := (hf _ _ (hτ i)).continuousOn
  have hcg : ContinuousOn (g ∘ τ i) (ball (F.p y) r) := (hg _ _ (hτ i)).continuousOn
  let Z : Set (AuxStruct22 1) := (fun ζ : AuxStruct22 1 => ζ 0) ⁻¹' {T | P.IsRoot T}
  have aux_sym_5944 : Z.Finite := by
    refine (Polynomial.finite_setOfPred_isRoot hP).preimage fun a _ b _ hab => ?_
    funext j
    rw [Subsingleton.elim j 0]
    exact hab
  have h_step_12015 : EqOn (f ∘ τ i) (g ∘ τ i) (ball (F.p y) r ∩ Zᶜ) := fun ζ hζ => by
    have h1 := (hτ i).2.2 ζ hζ.1
    simp only [Function.comp]
    refine h _ h1.1 ?_
    rw [h1.2]
    exact hζ.2
  have hsub : ball (F.p y) r ⊆ closure (ball (F.p y) r ∩ Zᶜ) :=
    (aux_sym_5944.countable.dense_compl ℂ).open_subset_closure_inter isOpen_ball
  have h2 := h_step_12015.of_subset_closure hcf hcg inter_subset_left hsub (mem_ball_self hr)
  simpa [Function.comp, hi] using h2

lemma aux_sym_1762 (hl : AuxNs263) {n : ℕ} (U : aux_sym_2191 Y n) (hU : U.mvpolyEvalDef_9) (aux_sym_8921 : 0 < U.aux_sym_377)
    (t : AuxStruct22 n → ℂ) (ht : U.AuxNs3221 fun y => t (U.p y)) :
    ∃ (a : ℕ) (R : MvPolynomial (Fin n) ℂ), ∀ ξ, MvPolynomial.eval ξ U.Δ ≠ 0 →
      MvPolynomial.eval ξ U.Δ ^ a * t ξ = MvPolynomial.eval ξ R := by
  obtain ⟨a, P, hP⟩ := (hl.aux_sym_11016 n Y U hU).2.2.2.1 _ ht
  have hcard := (hl.aux_sym_8886 n Y U hU).2.1
  refine ⟨a, MvPolynomial.C (-((U.aux_sym_377 : ℂ)⁻¹)) * P.coeff (U.aux_sym_377 - 1), fun ξ hξ => ?_⟩
  set w := MvPolynomial.eval ξ U.Δ ^ a * t ξ
  have aux_sym_8200 : ∀ s : ℂ, P.eval₂ (MvPolynomial.eval ξ) s = (s - w) ^ U.aux_sym_377 := by
    intro s
    rw [hP ξ hξ s, finprod_mem_eq_finite_toFinset_prod _ (hU.2.2.2 ξ)]
    have h1 : ∀ y ∈ (hU.2.2.2 ξ).toFinset,
        s - MvPolynomial.eval ξ U.Δ ^ a * t (U.p y) = s - w := by
      intro y hy
      rw [Set.Finite.mem_toFinset] at hy
      rw [hy.2]
    rw [Finset.prod_congr rfl h1, Finset.prod_const, ← hcard ξ hξ,
      Set.ncard_eq_toFinset_card _ (hU.2.2.2 ξ)]
  have aux_sym_8159 : P.map (MvPolynomial.eval ξ) = (X + C (-w)) ^ U.aux_sym_377 := by
    apply Polynomial.funext
    intro s
    rw [Polynomial.eval_map, aux_sym_8200, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C, sub_eq_add_neg]
  have aux_sym_8282 := congrArg (fun q : ℂ[X] => q.coeff (U.aux_sym_377 - 1)) aux_sym_8159
  simp only [Polynomial.coeff_map, Polynomial.coeff_X_add_C_pow] at aux_sym_8282
  have hm : U.aux_sym_377 - (U.aux_sym_377 - 1) = 1 := by omega
  rw [hm, pow_one, Nat.choose_symm_of_eq_add (show U.aux_sym_377 = (U.aux_sym_377 - 1) + 1 by omega),
    Nat.choose_one_right] at aux_sym_8282
  rw [MvPolynomial.eval_mul, MvPolynomial.eval_C, aux_sym_8282]
  have hd : (U.aux_sym_377 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 aux_sym_8921.ne'
  field_simp

lemma mvpoly_complex_ne_zero_lem_3 {n : ℕ} {ι : Type} [Finite ι] (Δ : MvPolynomial (Fin n) ℂ) (t : ι → AuxStruct22 n → ℂ)
    (h : ∀ i, ∃ (a : ℕ) (R : MvPolynomial (Fin n) ℂ), ∀ ξ, MvPolynomial.eval ξ Δ ≠ 0 →
      MvPolynomial.eval ξ Δ ^ a * t i ξ = MvPolynomial.eval ξ R) :
    ∃ (a : ℕ) (R : ι → MvPolynomial (Fin n) ℂ), ∀ i ξ, MvPolynomial.eval ξ Δ ≠ 0 →
      MvPolynomial.eval ξ Δ ^ a * t i ξ = MvPolynomial.eval ξ (R i) := by
  choose a R hR using h
  have : Fintype ι := Fintype.ofFinite ι
  refine ⟨Finset.univ.sup a, fun i => Δ ^ (Finset.univ.sup a - a i) * R i, fun i ξ hξ => ?_⟩
  have hle : a i ≤ Finset.univ.sup a := Finset.le_sup (Finset.mem_univ i)
  rw [MvPolynomial.eval_mul, MvPolynomial.eval_pow, ← hR i ξ hξ, ← mul_assoc, ← pow_add,
    Nat.sub_add_cancel hle]

lemma matrix_det_of_complex_lem {m : ℕ} (v w : Fin m → ℂ) (c : ℂ) :
    (Matrix.vandermonde v).mulVec
      ((c • ((Matrix.vandermonde v).transpose * Matrix.vandermonde v)).adjugate.mulVec
        (c • (Matrix.vandermonde v).transpose.mulVec w)) =
      (c • ((Matrix.vandermonde v).transpose * Matrix.vandermonde v)).det • w := by
  set V := Matrix.vandermonde v
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · ext i; exact Fin.elim0 i
  have key : V * (c • (V.transpose * V)).adjugate * (c • V.transpose) =
      (c • (V.transpose * V)).det • (1 : Matrix (Fin m) (Fin m) ℂ) := by
    rw [Matrix.adjugate_smul, Matrix.adjugate_mul_distrib, Matrix.det_smul, Matrix.det_mul,
      Fintype.card_fin]
    have hc : c ^ (m - 1) * c = c ^ m := by
      rw [← pow_succ, Nat.sub_add_cancel hm]
    calc V * (c ^ (m - 1) • (V.adjugate * V.transpose.adjugate)) * (c • V.transpose)
        = (c ^ (m - 1) * c) • ((V * V.adjugate) * (V.transpose.adjugate * V.transpose)) := by
          simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
          rw [mul_comm c]
      _ = _ := by
          rw [Matrix.mul_adjugate, Matrix.adjugate_mul, hc, smul_mul_smul_comm, Matrix.one_mul,
            smul_smul, Matrix.det_transpose]
  rw [← Matrix.smul_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, key, Matrix.smul_mulVec,
    Matrix.one_mulVec]

lemma aux_decl_760 (hl : AuxNs263) (F : aux_sym_2191 Y 1) (hF : F.mvpolyEvalDef_9) (aux_sym_8921 : 0 < F.aux_sym_377) (u f : Y → ℂ)
    (hu : F.AuxNs3221 u) (hf : F.AuxNs3221 f) :
    ∃ (P : MvPolynomial (Fin 1) ℂ) (N : ℕ → MvPolynomial (Fin 1) ℂ),
      (∀ ξ, MvPolynomial.eval ξ F.Δ ≠ 0 → InjOn u (F.aux_sym_124 ξ) → MvPolynomial.eval ξ P ≠ 0) ∧
      ∀ y ∈ F.Ω, f y * MvPolynomial.eval (F.p y) P =
        ∑ j ∈ Finset.range F.aux_sym_377, MvPolynomial.eval (F.p y) (N j) * u y ^ j := by
  have hML := hl.aux_sym_11016 1 Y F hF
  have h_step_16355 := hl.aux_sym_8886 1 Y F hF
  let t : (Fin F.aux_sym_377 × Fin F.aux_sym_377) ⊕ Fin F.aux_sym_377 → AuxStruct22 1 → ℂ := Sum.elim
    (fun aux_sym_9412 ξ => ∑ᶠ y ∈ F.aux_sym_124 ξ, u y ^ ((aux_sym_9412.1 : ℕ) + aux_sym_9412.2))
    (fun j ξ => ∑ᶠ y ∈ F.aux_sym_124 ξ, f y * u y ^ (j : ℕ))
  have ht : ∀ i, ∃ (a : ℕ) (R : MvPolynomial (Fin 1) ℂ), ∀ ξ, MvPolynomial.eval ξ F.Δ ≠ 0 →
      MvPolynomial.eval ξ F.Δ ^ a * t i ξ = MvPolynomial.eval ξ R := by
    intro i
    apply aux_sym_1762 hl F hF aux_sym_8921
    rcases i with aux_sym_9412 | j
    · exact sum_mem_of_complex_lem_7 hl F hF _ (aux_lem_28605 hl F hF u hu _)
    · exact sum_mem_of_complex_lem_7 hl F hF _ ((hML.2.1 f _ hf (aux_lem_28605 hl F hF u hu _)).2)
  obtain ⟨a, R, hR⟩ := mvpoly_complex_ne_zero_lem_3 F.Δ t ht
  let aux_sym_2331 : Matrix (Fin F.aux_sym_377) (Fin F.aux_sym_377) (MvPolynomial (Fin 1) ℂ) :=
    Matrix.of fun i j => R (Sum.inl (i, j))
  let aux_sym_9299 : Fin F.aux_sym_377 → MvPolynomial (Fin 1) ℂ := fun j => R (Sum.inr j)
  have enum : ∀ ξ, MvPolynomial.eval ξ F.Δ ≠ 0 → ∃ e : Fin F.aux_sym_377 → Y, BijOn e univ (F.aux_sym_124 ξ) := by
    intro ξ hξ
    have hopen : IsOpen {ζ : AuxStruct22 1 | MvPolynomial.eval ζ F.Δ ≠ 0} :=
      isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen ξ hξ
    obtain ⟨σ, -, hσ⟩ := h_step_16355.2.2.1 (Metric.ball ξ r) Metric.isOpen_ball (convex_ball ξ r)
      (fun ζ hζ => hball hζ)
    exact ⟨fun i => σ i ξ, hσ ξ (Metric.mem_ball_self hr)⟩
  have hsum : ∀ ξ (e : Fin F.aux_sym_377 → Y), BijOn e univ (F.aux_sym_124 ξ) → ∀ g : Y → ℂ,
      ∑ᶠ y ∈ F.aux_sym_124 ξ, g y = ∑ l, g (e l) := by
    intro ξ e he g
    rw [← finsum_mem_eq_of_bijOn e he (fun _ _ => rfl), finsum_mem_univ,
      finsum_eq_sum_of_fintype]
  have h_step_47478 : ∀ ξ, MvPolynomial.eval ξ F.Δ ≠ 0 → ∀ e : Fin F.aux_sym_377 → Y, BijOn e univ (F.aux_sym_124 ξ) →
      aux_sym_2331.map (MvPolynomial.eval ξ) = (MvPolynomial.eval ξ F.Δ ^ a) •
        ((Matrix.vandermonde fun l => u (e l)).transpose * Matrix.vandermonde fun l => u (e l)) ∧
      (fun j => MvPolynomial.eval ξ (aux_sym_9299 j)) = (MvPolynomial.eval ξ F.Δ ^ a) •
        (Matrix.vandermonde fun l => u (e l)).transpose.mulVec fun l => f (e l) := by
    intro ξ hξ e he
    constructor
    · ext i j
      simp only [Matrix.map_apply, Matrix.of_apply, aux_sym_2331, Matrix.smul_apply, smul_eq_mul,
        Matrix.mul_apply, Matrix.transpose_apply, Matrix.vandermonde_apply]
      rw [← hR _ ξ hξ]
      simp only [t, Sum.elim_inl, hsum ξ e he, pow_add]
    · ext j
      simp only [aux_sym_9299, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        Matrix.transpose_apply, Matrix.vandermonde_apply]
      rw [← hR _ ξ hξ]
      simp only [t, Sum.elim_inr, hsum ξ e he]
      congr 1
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  refine ⟨aux_sym_2331.det, fun j => if hj : j < F.aux_sym_377 then (aux_sym_2331.adjugate.mulVec aux_sym_9299) ⟨j, hj⟩ else 0, ?_, ?_⟩
  · intro ξ hξ hinj
    obtain ⟨e, he⟩ := enum ξ hξ
    rw [RingHom.map_det, RingHom.mapMatrix_apply, (h_step_47478 ξ hξ e he).1, Matrix.det_smul,
      Matrix.det_mul, Matrix.det_transpose]
    have aux_sym_6589 : Function.Injective fun l => u (e l) := fun l1 aux_sym_1247 h12 =>
      he.injOn (mem_univ _) (mem_univ _)
        (hinj (he.mapsTo (mem_univ _)) (he.mapsTo (mem_univ _)) h12)
    have hV := (Matrix.det_vandermonde_ne_zero_iff).2 aux_sym_6589
    exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hξ)) (mul_ne_zero hV hV)
  · intro y hy
    have hξ := hF.2.1 y hy
    obtain ⟨e, he⟩ := enum _ hξ
    obtain ⟨l, -, hl⟩ := he.surjOn (show y ∈ F.aux_sym_124 (F.p y) from ⟨hy, rfl⟩)
    obtain ⟨h1, h2⟩ := h_step_47478 _ hξ e he
    have hs := congrFun (matrix_det_of_complex_lem (fun l => u (e l)) (fun l => f (e l))
      (MvPolynomial.eval (F.p y) F.Δ ^ a)) l
    rw [← h1, ← h2] at hs
    have hN : ∀ j, MvPolynomial.eval (F.p y) ((aux_sym_2331.adjugate.mulVec aux_sym_9299) j) =
        ((aux_sym_2331.map (MvPolynomial.eval (F.p y))).adjugate.mulVec
          fun j => MvPolynomial.eval (F.p y) (aux_sym_9299 j)) j := by
      intro j
      rw [RingHom.map_mulVec, ← RingHom.mapMatrix_apply (MvPolynomial.eval (F.p y)) aux_sym_2331.adjugate,
        RingHom.map_adjugate]
      rfl
    rw [Finset.sum_range]
    simp only [Fin.is_lt, dite_true, Fin.eta, hN]
    rw [RingHom.map_det, RingHom.mapMatrix_apply]
    simp only [Matrix.mulVec, dotProduct, Matrix.vandermonde_apply, Pi.smul_apply,
      smul_eq_mul, hl] at hs
    rw [mul_comm, ← hs]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _

lemma laurent_alg_hom_eq_lem_2 (c : ℂ) : algebraMap ℂ ℂ⸨X⸩ c = HahnSeries.C c := by
  show (HahnSeries.ofPowerSeries ℤ ℂ) (algebraMap ℂ (PowerSeries ℂ) c) = _
  simp [HahnSeries.ofPowerSeries_C]

lemma laurent_complex_eq_of_poly_lem {g : ℕ} (C : AuxStruct209 ℂ g) (φ : C.ring) (a : Fin g → C.ring) (D : ℂ[X])
    (ha : ∀ i, AuxNs5071 φ (a i) D (aux_sym_36 C i)) (c : Fin g → ℂ) :
    ((∑ i, c i • a i : C.ring) : ℂ⸨X⸩) * aux_sym_1508 φ.1 = (aeval φ D).1 * ∑ i, c i • aux_sym_36 C i := by
  rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, Subalgebra.coe_mul, Subalgebra.coe_algebraMap,
    ← HahnSeries.C_mul_eq_smul, mul_assoc, (ha i).2, laurent_alg_hom_eq_lem_2]
  ring

lemma aux_lem_277 (hl : AuxNs263) (he : AuxStruct306) (hfl : aux_decl_748) (hfe : polyLaurentSubalgebraDef_3) {g k : ℕ}
    (C : AuxStruct209 ℂ g) (φ f : C.ring) (a : Fin g → C.ring) (D : ℂ[X]) (F : aux_sym_2191 Y 1)
    (x : Y → C.ring →ₐ[ℂ] ℂ) (h : Fin g → Y → ℂ) (hV : C.AuxNs91) (h_step_7875 : IsIntegrallyClosed C.ring)
    (hk : 0 < k) (hφ : AuxNs2916 k φ.1) (hf : AuxNs2916 (k + 1) f.1)
    (ha : ∀ i, AuxNs5071 φ (a i) D (aux_sym_36 C i)) (hF : F.mvpolyEvalDef_9)
    (hx : ∀ T, MvPolynomial.eval T F.Δ ≠ 0 → BijOn x (F.aux_sym_124 T) (aux_sym_8060 φ (T 0)))
    (aux_sym_3024 : F.AuxNs3221 fun y => x y f)
    (hh : ∀ i, F.aux_sym_8435 (h i) ∧ ∀ y ∈ F.Ω, h i y = x y (a i) / D.eval (F.p y 0))
    (u : Y → ℂ) (hu : u ∈ F.aux_decl_76 0) : ∃ c : Fin g → ℂ, ∀ y ∈ F.Ω, u y = ∑ i, c i * h i y := by
  rcases F.Ω.eq_empty_or_nonempty with h_step_54887 | ⟨aux_sym_3129, hy0⟩
  · exact ⟨0, fun y hy => by simp [h_step_54887] at hy⟩
  have h_step_16355 := hl.aux_sym_8886 1 Y F hF
  have hxφ : ∀ y ∈ F.Ω, x y φ = F.p y 0 := fun y hy =>
    (hx _ (hF.2.1 y hy)).mapsTo (show y ∈ F.aux_sym_124 (F.p y) from ⟨hy, rfl⟩)
  have hcard : ∀ T, MvPolynomial.eval T F.Δ ≠ 0 → (F.aux_sym_124 T).ncard = F.aux_sym_377 := h_step_16355.2.1
  have aux_sym_8921 : 0 < F.aux_sym_377 := by
    rw [← hcard _ (hF.2.1 aux_sym_3129 hy0)]
    exact (Set.ncard_pos (hF.2.2.2 _)).2 ⟨aux_sym_3129, hy0, rfl⟩
  obtain ⟨E, c0, h_step_5868⟩ := hl.pointwise 1 Y F (Fin 0) Fin.elim0 hF (fun i => Fin.elim0 i)
  have hb := h_step_5868 0 (Submodule.zero_mem _) u hu
  rw [zero_add] at hb
  have h_step_25381 : F.AuxNs3221 u := of_mvpoly_complex_lem_62 F u E c0 hu.1 hb
  obtain ⟨P, N, h_step_22978, hPN⟩ := aux_decl_760 hl F hF aux_sym_8921 (fun y => x y f) u aux_sym_3024 h_step_25381
  have aux_sym_3898 : AuxNs923 C.ring g := he.aux_sym_4016.1 g C hV
  obtain ⟨-, ⟨cc, hcc, -⟩, -, hsep⟩ := he.fld_1465 C.ring g k φ f aux_sym_3898 hk hφ hf
  have h_step_32827 := (hsep 0 (cc, Fin.elim0) hcc).1
  obtain ⟨aux_sym_8380, h_step_8688, h_step_45045⟩ := (h_step_32827.and (mvpoly_eventually_ne_zero_of_complex_lem hF.1)).exists
  have hinj : InjOn (fun y => x y f) (F.aux_sym_124 (fun _ => aux_sym_8380)) := by
    intro aux_sym_2778 hy1 y2 hy2 h12
    have aux_sym_989 := hx _ h_step_45045
    exact aux_sym_989.injOn hy1 hy2 (((hsep 0 (cc, Fin.elim0) hcc).2 aux_sym_8380).2.2 h_step_8688 |>.injOn
      (aux_sym_989.mapsTo hy1) (aux_sym_989.mapsTo hy2) h12)
  have h_step_23816 : MvPolynomial.eval (fun _ => aux_sym_8380) P ≠ 0 := h_step_22978 _ h_step_45045 hinj
  have h_step_53400 : (up P).eval aux_sym_8380 ≠ 0 := by rwa [eval_eq_of_mvpoly_lem_26] at h_step_23816
  have h_step_28935 : up P ≠ 0 := fun h0 => h_step_53400 (by simp [h0])
  let b : C.ring := ∑ j ∈ Finset.range F.aux_sym_377, aeval φ (up (N j)) * f ^ j
  have hxb : ∀ y ∈ F.Ω, x y b = u y * (up P).eval (F.p y 0) := by
    intro y hy
    simp only [b, map_sum, map_mul, map_pow, aeval_eval_eq_of_poly_lem_24, hxφ y hy, ← eval_eq_of_mvpoly_lem_26]
    exact (hPN y hy).symm
  obtain ⟨aux_sym_2778, hy1⟩ : (F.aux_sym_124 (fun _ => aux_sym_8380)).Nonempty := by
    rw [← Set.ncard_pos (hF.2.2.2 _), hcard _ h_step_45045]; exact aux_sym_8921
  have hxP : x aux_sym_2778 (aeval φ (up P)) = (up P).eval aux_sym_8380 := by
    rw [aeval_eval_eq_of_poly_lem_24, hxφ aux_sym_2778 hy1.1, hy1.2]
  have aux_sym_8036 : (aeval φ (up P)).1 ≠ 0 := by
    intro h0
    have h1 : aeval φ (up P) = 0 := Subtype.ext h0
    rw [h1, map_zero] at hxP
    exact h_step_53400 hxP.symm
  obtain ⟨ω, h_step_52443⟩ : ∃ ω : ℂ⸨X⸩, ω = b.1 * aux_sym_1508 φ.1 / (aeval φ (up P)).1 := ⟨_, rfl⟩
  have hrep : AuxNs5071 φ b (up P) ω := ⟨h_step_28935, by rw [h_step_52443]; field_simp⟩
  have aux_sym_9403 : aux_sym_1195 φ b (up P) < ⊤ := by
    rw [aux_eq_lem_10196 F hF φ b x hx (up P) h_step_28935 u (fun y hy hp => by
      rw [hxb y hy, mul_div_cancel_right₀ _ hp])]
    have h2 := hu.2.2
    simpa using h2
  have hω : ω ∈ aux_sym_4531 C.ring := (hfe C.ring g k φ f b (up P) ω aux_sym_3898 hk hφ hf h_step_7875 hrep).1 aux_sym_9403
  have h_step_22343 := ((hfl g C hV).2.1 ω).1 hω
  let c : Fin g → ℂ := fun i => ω.coeff (aux_sym_233 C i - 1 : ℤ)
  have h_step_28618 : b.1 * aux_sym_1508 φ.1 = (aeval φ (up P)).1 * ∑ i, c i • aux_sym_36 C i := by
    rw [hrep.2, ← h_step_22343]
  have hd := aux_ne_zero_lem_700 hk φ.1 hφ
  refine ⟨c, ?_⟩
  by_cases hD : D = 0
  · have hg0 : IsEmpty (Fin g) := ⟨fun i => (ha i).1 hD⟩
    have aux_sym_989 : b = 0 := by
      apply Subtype.ext
      have h3 : b.1 * aux_sym_1508 φ.1 = 0 := by rw [h_step_28618]; simp
      exact (mul_eq_zero.1 h3).resolve_right hd
    refine eq_of_poly_complex_lem_16 hl F hF u _ hu.1 (sum_of_complex_lem_28 F h c fun i => (hh i).1) (up P) h_step_28935 ?_
    intro y hy hp
    have h4 := hxb y hy
    rw [aux_sym_989, map_zero] at h4
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    exact (mul_eq_zero.1 h4.symm).resolve_right hp
  have h_step_2030 : aeval φ D * b = aeval φ (up P) * ∑ i, c i • a i := by
    apply Subtype.ext
    apply mul_right_cancel₀ hd
    have e2 : ((∑ i, c i • a i : C.ring) : ℂ⸨X⸩) * aux_sym_1508 φ.1 =
        (aeval φ D).1 * ∑ i, c i • aux_sym_36 C i := by
      rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, Subalgebra.coe_mul, Subalgebra.coe_algebraMap,
        ← HahnSeries.C_mul_eq_smul, mul_assoc, (ha i).2, laurent_alg_hom_eq_lem_2]
      ring
    rw [Subalgebra.coe_mul, Subalgebra.coe_mul, mul_assoc, h_step_28618, mul_assoc (aeval φ (up P)).1, e2]
    ring
  refine eq_of_poly_complex_lem_16 hl F hF u _ hu.1 (sum_of_complex_lem_28 F h c fun i => (hh i).1) (up P * D)
    (mul_ne_zero h_step_28935 hD) ?_
  intro y hy hp
  rw [Polynomial.eval_mul] at hp
  have hp1 := left_ne_zero_of_mul hp
  have hp2 := right_ne_zero_of_mul hp
  have h5 := congrArg (x y) h_step_2030
  simp only [map_mul, map_sum, map_smul, smul_eq_mul, hxb y hy, aeval_eval_eq_of_poly_lem_24, hxφ y hy] at h5
  simp only [(hh _).2 y hy, mul_div_assoc']
  rw [← Finset.sum_div, eq_div_iff hp2]
  apply mul_left_cancel₀ hp1
  linear_combination h5

end AuxNs3824

theorem AuxNs3824 : auxDef_2942 := by
  intro hl he hfl hfe g k C φ f a D H Y _ F x h hV h_step_7875 hk hφ hf ha hH hF hx aux_sym_3024 hh
  refine ⟨hH.1, fun i => (hh i).1, AuxNs3824.aux_lem_277 hl he hfl hfe C φ f a D F x h hV h_step_7875
    hk hφ hf ha hF hx aux_sym_3024 hh, ?_⟩
  intro c
  by_cases hD : D = 0
  · have hg0 : IsEmpty (Fin g) := ⟨fun i => (ha i).1 hD⟩
    simp [aux_sym_2191.aux_sym_127]
  have hrep : AuxNs5071 φ (∑ i, c i • a i) D (∑ i, c i • aux_sym_36 C i) :=
    ⟨hD, AuxNs3824.laurent_complex_eq_of_poly_lem C φ a D ha c⟩
  rw [← hH.2 c φ (∑ i, c i • a i) D (AuxNs3824.lt_of_laurent_lem hk _ hφ) hrep]
  symm
  refine AuxNs3824.aux_eq_lem_10196 F hF φ _ x hx D hrep.1 _ fun y hy _ => ?_
  simp only [map_sum, map_smul, smul_eq_mul, (hh _).2 y hy, Finset.sum_div, mul_div_assoc]

end aux_sym_5167.aux_sym_7962.aux_sym_3661
