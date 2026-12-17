import Proofs.General.AuxLemmas649
import Proofs.Calculus.ComplexDerivEventually7
import Proofs.Calculus.ComplexDerivTendstoMem

noncomputable section

open Metric Set Filter Topology

namespace aux_sym_5167.AuxNs5459.AuxNs376

open ComplexDerivNs6 ComplexDerivNs24

variable {N M : ℕ}

private theorem eval_eq_lem_43 {p : MvPolynomial (Fin N) ℂ} {d : ℕ} (hp : p.IsHomogeneous d)
    (c : ℂ) (x : AuxStruct22 N) : MvPolynomial.eval (c • x) p = c ^ d * MvPolynomial.eval x p := by
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  simp only [map_sum, Finset.mul_sum, MvPolynomial.eval_monomial]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hd : (m.sum fun _ k => k) = d := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hp (MvPolynomial.mem_support_iff.1 hm)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [Finsupp.prod_mul, ← hd, Finsupp.prod, Finsupp.sum, Finset.prod_pow_eq_pow_sum]
  ring

private theorem complex_deriv_of_mvpoly_lem_6 (p : MvPolynomial (Fin N) ℂ) :
    Differentiable ℂ fun x : AuxStruct22 N => MvPolynomial.eval x p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, MvPolynomial.eval_X]; exact hp.mul (differentiable_apply i)

private theorem aux_lt_lem_989 {x : AuxStruct22 N} (hx : x ≠ 0) : 0 < aux_sym_1914 x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.2 hi) 2⟩

private theorem aux_eq_lem_2454 (c : ℂ) (v : AuxStruct22 N) : aux_sym_1914 (c • v) = ‖c‖ ^ 2 * aux_sym_1914 v := by
  simp [aux_sym_1914, mul_pow, Finset.mul_sum]

private theorem aux_sym_6697 (v : AuxStruct22 N) : 0 ≤ aux_sym_1914 v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private def aux_sym_6851 (ρ : ℝ) (y x : AuxStruct22 N) : ℝ :=
  ρ * ‖star y ⬝ᵥ x‖ ^ 2 - aux_sym_1914 ((aux_sym_1914 y : ℂ) • x - (star y ⬝ᵥ x) • y)

private theorem continuous_lem_86 (ρ : ℝ) (y : AuxStruct22 N) : Continuous (aux_sym_6851 ρ y) := by
  show Continuous fun x => aux_sym_6851 ρ y x
  simp only [aux_sym_6851, aux_sym_1914, dotProduct]
  fun_prop

private theorem norm_eq_of_complex_lem_44 (ρ : ℝ) (y x : AuxStruct22 N) (c : ℂ) :
    aux_sym_6851 ρ y (c • x) = ‖c‖ ^ 2 * aux_sym_6851 ρ y x := by
  have h1 : (aux_sym_1914 y : ℂ) • (c • x) - (star y ⬝ᵥ (c • x)) • y =
      c • ((aux_sym_1914 y : ℂ) • x - (star y ⬝ᵥ x) • y) := by
    rw [dotProduct_smul, smul_eq_mul, smul_sub, smul_comm c (aux_sym_1914 y : ℂ) x, mul_smul]
  rw [aux_sym_6851, aux_sym_6851, h1, aux_eq_lem_2454, dotProduct_smul, smul_eq_mul, norm_mul]
  ring

private theorem norm_eq_of_complex_lem_29 (ρ : ℝ) (y : AuxStruct22 N) (c : ℂ) :
    aux_sym_6851 ρ y (c • y) = ρ * ‖c‖ ^ 2 * aux_sym_1914 y ^ 2 := by
  have h_step_17688 : star y ⬝ᵥ y = (aux_sym_1914 y : ℂ) := by
    simp [dotProduct, aux_sym_1914, Complex.conj_mul']
  have h0 : (aux_sym_1914 y : ℂ) • (c • y) - (star y ⬝ᵥ (c • y)) • y = 0 := by
    rw [dotProduct_smul, h_step_17688, smul_smul, smul_eq_mul, mul_comm c, sub_self]
  rw [aux_sym_6851, h0, dotProduct_smul, h_step_17688, smul_eq_mul, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (aux_sym_6697 y)]
  simp [aux_sym_1914]
  ring

private theorem aux_le_lem_6364 {ρ ρ' : ℝ} (h : ρ ≤ ρ') (y x : AuxStruct22 N) : aux_sym_6851 ρ y x ≤ aux_sym_6851 ρ' y x := by
  unfold aux_sym_6851
  gcongr

private theorem aux_le_lem_8518 (u v : AuxStruct22 N) : aux_sym_1914 (u + v) ≤ 2 * aux_sym_1914 u + 2 * aux_sym_1914 v := by
  unfold aux_sym_1914
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 := norm_add_le (u i) (v i)
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (‖u i‖ - ‖v i‖), norm_nonneg (u i), norm_nonneg (v i), norm_nonneg (u i + v i)]

private theorem norm_le_lem_159 (v : AuxStruct22 N) : aux_sym_1914 v ≤ N * ‖v‖ ^ 2 := by
  unfold aux_sym_1914
  calc ∑ i, ‖v i‖ ^ 2 ≤ ∑ _i : Fin N, ‖v‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => by gcongr; exact norm_le_pi_norm v i
    _ = N * ‖v‖ ^ 2 := by simp

private theorem norm_sqrt_le_lem_2 (v : AuxStruct22 N) : ‖v‖ ≤ Real.sqrt (aux_sym_1914 v) := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
  refine (le_abs_self _).trans (Real.abs_le_sqrt ?_)
  exact Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)

private theorem aux_ne_zero_lem_832 {y x : AuxStruct22 N} (hy : 0 < aux_sym_1914 y) {ρ : ℝ} (hρ : ρ ≤ aux_sym_1914 y / 4)
    (hx : 0 < aux_sym_6851 ρ y x) : star y ⬝ᵥ x ≠ 0 ∧ aux_sym_1914 ((star y ⬝ᵥ x)⁻¹ • x) ≤ 3 / aux_sym_1914 y ∧
      1 / (4 * aux_sym_1914 y) ≤ aux_sym_1914 ((star y ⬝ᵥ x)⁻¹ • x) := by
  unfold aux_sym_6851 at hx
  set l := star y ⬝ᵥ x with h_step_249
  have hl : l ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hx
    nlinarith [aux_sym_6697 ((aux_sym_1914 y : ℂ) • x - (0 : ℂ) • y)]
  set Z := l⁻¹ • x
  set W := (aux_sym_1914 y : ℂ) • Z - y
  have hW : (aux_sym_1914 y : ℂ) • x - l • y = l • W := by
    ext i
    simp only [W, Z, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
  have aux_sym_7560 : 0 < ‖l‖ ^ 2 := by positivity
  have h_step_50687 : aux_sym_1914 W < ρ := by
    rw [hW, aux_eq_lem_2454] at hx
    nlinarith
  have h_step_13948 : aux_sym_1914 ((aux_sym_1914 y : ℂ) • Z) = aux_sym_1914 y ^ 2 * aux_sym_1914 Z := by
    rw [aux_eq_lem_2454, Complex.norm_real, Real.norm_of_nonneg hy.le]
  have aux_sym_10764 := aux_le_lem_8518 W y
  have hlo := aux_le_lem_8518 ((aux_sym_1914 y : ℂ) • Z) (-W)
  rw [show W + y = (aux_sym_1914 y : ℂ) • Z by simp [W], h_step_13948] at aux_sym_10764
  rw [show (aux_sym_1914 y : ℂ) • Z + -W = y by simp [W], h_step_13948,
    show aux_sym_1914 (-W) = aux_sym_1914 W by simpa using aux_eq_lem_2454 (-1) W] at hlo
  have h0 := aux_sym_6697 W
  refine ⟨hl, ?_, ?_⟩
  · rw [le_div_iff₀ hy]
    nlinarith
  · rw [div_le_iff₀ (by positivity)]
    nlinarith

private theorem complex_deriv_le_lem_4 (hG : sum_aux_7) {y : AuxStruct22 N} (hy : y ≠ 0) {ρ : ℝ}
    (hρ : ρ ≤ aux_sym_1914 y / 4) : ∃ K : ℝ, ∀ (X : ℂ → AuxStruct22 N) (s : ℝ), 0 < s → DifferentiableOn ℂ X (ball 0 s) →
      (∀ z ∈ ball (0 : ℂ) s, 0 < aux_sym_6851 ρ y (X z)) → aux_decl_566 (X 0) (deriv X 0) ≤ K / s ^ 2 := by
  have hny : 0 < aux_sym_1914 y := aux_lt_lem_989 hy
  refine ⟨48 * N, fun X s hs hX h_step_3053 => ?_⟩
  set l : AuxStruct22 N → ℂ := fun x => star y ⬝ᵥ x with h_step_249
  have h_step_42921 : Differentiable ℂ l := by
    simp only [h_step_249, dotProduct]
    fun_prop
  set Z : ℂ → AuxStruct22 N := fun z => (l (X z))⁻¹ • X z with h_step_28647
  have hb := fun z hz => aux_ne_zero_lem_832 hny hρ (h_step_3053 z hz)
  have h0s : (0 : ℂ) ∈ ball (0 : ℂ) s := mem_ball_self hs
  have h_step_43164 : DifferentiableOn ℂ (fun z => l (X z)) (ball 0 s) := h_step_42921.comp_differentiableOn hX
  have h_step_38057 : DifferentiableOn ℂ Z (ball 0 s) :=
    (h_step_43164.inv fun z hz => (hb z hz).1).smul hX
  have h_step_1054 : DifferentiableAt ℂ Z 0 := h_step_38057.differentiableAt (isOpen_ball.mem_nhds h0s)
  have h_step_17229 : DifferentiableAt ℂ (fun z => l (X z)) 0 := h_step_43164.differentiableAt (isOpen_ball.mem_nhds h0s)
  have heq : (fun z => l (X z) • Z z) =ᶠ[𝓝 0] X := by
    filter_upwards [isOpen_ball.mem_nhds h0s] with z hz
    simp only [Z]
    rw [smul_smul, mul_inv_cancel₀ (show l (X z) ≠ 0 from (hb z hz).1), one_smul]
  have aux_sym_2511 : deriv X 0 = l (X 0) • deriv Z 0 + deriv (fun z => l (X z)) 0 • Z 0 :=
    ((h_step_17229.hasDerivAt.smul h_step_1054.hasDerivAt).congr_of_eventuallyEq heq.symm).deriv
  have h_step_54353 : X 0 = l (X 0) • Z 0 := heq.eq_of_nhds.symm
  obtain ⟨hl, h_step_34330, h_step_33837⟩ := hb 0 h0s
  have h_step_13827 : 0 < aux_sym_1914 (Z 0) := lt_of_lt_of_le (by positivity) h_step_33837
  have hZne : Z 0 ≠ 0 := fun h => by simp [h, aux_sym_1914] at h_step_13827
  obtain ⟨-, -, h_step_48416, hinv⟩ := ((hG N 0).2 (Z 0) hZne).2 (deriv Z 0)
  have hf : aux_decl_566 (X 0) (deriv X 0) = aux_decl_566 (Z 0) (deriv Z 0) := by
    have h1 := hinv (l (X 0)) (deriv (fun z => l (X z)) 0) hl
    rw [← h_step_54353, ← aux_sym_2511] at h1
    exact h1
  set T := Real.sqrt (3 / aux_sym_1914 y)
  have aux_sym_4074 : 0 < s / 2 := half_pos hs
  have h_step_42591 : closedBall (0 : ℂ) (s / 2) ⊆ ball 0 s := closedBall_subset_ball (half_lt_self hs)
  have aux_sym_446 : closure (ball (0 : ℂ) (s / 2)) ⊆ ball 0 s := by rwa [closure_ball _ aux_sym_4074.ne']
  have hC := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le aux_sym_4074 (h_step_38057.mono aux_sym_446).diffContOnCl
    (C := T) fun z hz => (norm_sqrt_le_lem_2 _).trans (Real.sqrt_le_sqrt
      (hb z (h_step_42591 (sphere_subset_closedBall hz))).2.1)
  have aux_sym_10464 : T ^ 2 = 3 / aux_sym_1914 y := Real.sq_sqrt (by positivity)
  have aux_sym_5488 : ‖deriv Z 0‖ ^ 2 ≤ (T / (s / 2)) ^ 2 := by gcongr
  have hN := norm_le_lem_159 (deriv Z 0)
  have hfd := h_step_48416
  rw [hf]
  calc aux_decl_566 (Z 0) (deriv Z 0) ≤ aux_sym_1914 (deriv Z 0) / aux_sym_1914 (Z 0) := hfd
    _ ≤ aux_sym_1914 (deriv Z 0) * (4 * aux_sym_1914 y) := by
        rw [div_le_iff₀ h_step_13827]
        have := aux_sym_6697 (deriv Z 0)
        rw [div_le_iff₀ (by positivity)] at h_step_33837
        nlinarith
    _ ≤ N * (T / (s / 2)) ^ 2 * (4 * aux_sym_1914 y) := by
        gcongr
        exact hN.trans (by gcongr)
    _ = 48 * N / s ^ 2 := by
        rw [div_pow, aux_sym_10464]
        field_simp
        ring

private theorem aux_eq_zero_lem_591 {x : AuxStruct22 N} (hx : aux_sym_1914 x = 0) : x = 0 := by
  funext i
  have h := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)).1 hx i (Finset.mem_univ _)
  simpa using h

private theorem aux_lem_31443 (aux_sym_7773 : complexDef_582) {n : ℕ} {C : Cone N n} {x : AuxStruct22 N} (hx : x ∈ C.aux_sym_8060) :
    ∃ s : ℂ, s ≠ 0 ∧ s⁻¹ • x ∈ C.aux_sym_8060 ∧ aux_sym_1914 (s⁻¹ • x) = 1 ∧ x = s • (s⁻¹ • x) := by
  have hpos := aux_lt_lem_989 hx.1
  have hs : (Real.sqrt (aux_sym_1914 x) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 hpos)
  refine ⟨Real.sqrt (aux_sym_1914 x), hs, (((aux_sym_7773 N n C).2.2 x hx).1 _ (inv_ne_zero hs)).1, ?_, ?_⟩
  · rw [aux_eq_lem_2454, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
      Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  · rw [smul_smul, mul_inv_cancel₀ hs, one_smul]

private theorem le_of_complex_lem_97 (aux_sym_7773 : complexDef_582) {n : ℕ} {C : Cone N n} {y : AuxStruct22 N} (hy : y ∈ C.aux_sym_8060)
    {Q : AuxStruct22 N → Prop} (hQ : IsClosed {x | Q x}) (hQs : ∀ x ∈ C.aux_sym_8060, ∀ c : ℂ, c ≠ 0 → Q (c • x) → Q x)
    (h_step_34435 : ∀ c : ℂ, c ≠ 0 → ¬ Q (c • y)) : ∃ ρ > 0, ∀ x ∈ C.aux_sym_8060, 0 ≤ aux_sym_6851 ρ y x → ¬ Q x := by
  set Z := {x ∈ C.aux_sym_8060 | aux_sym_1914 x = 1} ∩ {x | Q x} with h_step_28647
  have aux_sym_5944 : IsCompact Z := (aux_sym_7773 N n C).1.inter_right hQ
  set g : AuxStruct22 N → ℝ := fun x => aux_sym_1914 ((aux_sym_1914 y : ℂ) • x - (star y ⬝ᵥ x) • y) with h_step_45057
  set f : AuxStruct22 N → ℝ := fun x => ‖star y ⬝ᵥ x‖ ^ 2 with h_step_21895
  have h_step_17737 : ∀ ρ x, aux_sym_6851 ρ y x = ρ * f x - g x := fun ρ x => rfl
  have aux_sym_8786 : Continuous g := by
    have h1 := continuous_lem_86 0 y
    have : g = fun x => - aux_sym_6851 0 y x := by funext x; simp [h_step_17737, f]
    rw [this]; exact h1.neg
  have hfc : Continuous f := by
    have h1 := (continuous_lem_86 1 y).add aux_sym_8786
    have : f = fun x => aux_sym_6851 1 y x + g x := by funext x; simp [h_step_17737]
    rw [this]; exact h1
  have h_step_25692 : ∀ x ∈ Z, 0 < g x := by
    rintro x ⟨⟨hx, hx1⟩, hQx⟩
    rcases (show (0 : ℝ) ≤ g x from Finset.sum_nonneg fun _ _ => by positivity).lt_or_eq with h | h
    · exact h
    exfalso
    have h0 := aux_eq_zero_lem_591 h.symm
    have hny : (aux_sym_1914 y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (aux_lt_lem_989 hy.1).ne'
    have hxy : x = ((aux_sym_1914 y : ℂ)⁻¹ * (star y ⬝ᵥ x)) • y := by
      rw [mul_smul, ← sub_eq_zero.1 h0, smul_smul, inv_mul_cancel₀ hny, one_smul]
    have hc : (aux_sym_1914 y : ℂ)⁻¹ * (star y ⬝ᵥ x) ≠ 0 := by
      intro hc
      rw [hc, zero_smul] at hxy
      rw [hxy] at hx1
      simp [aux_sym_1914] at hx1
    exact h_step_34435 _ hc (hxy ▸ hQx)
  obtain ⟨ρ, hρ, h_step_3592⟩ : ∃ ρ > 0, ∀ x ∈ Z, aux_sym_6851 ρ y x < 0 := by
    rcases Z.eq_empty_or_nonempty with hE | aux_sym_8036
    · exact ⟨1, one_pos, by simp [hE]⟩
    obtain ⟨aux_sym_8863, hxm, aux_sym_2099⟩ := aux_sym_5944.exists_isMinOn aux_sym_8036 aux_sym_8786.continuousOn
    obtain ⟨xM, h_step_42628, hmax⟩ := aux_sym_5944.exists_isMaxOn aux_sym_8036 hfc.continuousOn
    have hm := h_step_25692 aux_sym_8863 hxm
    have hB : 0 ≤ f xM := by positivity
    refine ⟨g aux_sym_8863 / (f xM + 1), by positivity, fun x hx => ?_⟩
    rw [h_step_17737]
    have h1 : f x ≤ f xM := hmax hx
    have h2 : g aux_sym_8863 ≤ g x := aux_sym_2099 hx
    have h3 : g aux_sym_8863 / (f xM + 1) * f x ≤ g aux_sym_8863 / (f xM + 1) * f xM := by gcongr
    have h4 : g aux_sym_8863 / (f xM + 1) * f xM < g aux_sym_8863 := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  refine ⟨ρ, hρ, fun x hx hw hQx => ?_⟩
  obtain ⟨s, hs, hx1, hn1, hxs⟩ := aux_lem_31443 aux_sym_7773 hx
  have h_step_8187 : Q (s⁻¹ • x) := hQs _ hx1 s hs (hxs ▸ hQx)
  have hw1 := h_step_3592 _ ⟨⟨hx1, hn1⟩, h_step_8187⟩
  rw [hxs, norm_eq_of_complex_lem_44] at hw
  have : 0 < ‖s‖ ^ 2 := by positivity
  nlinarith

private theorem complex_ne_zero_of_deriv_lem (aux_sym_7773 : complexDef_582) {n : ℕ} {C : Cone N n} {S Δ : Set (AuxStruct22 M)}
    (h_step_54115 : ∀ p ∈ S, ∀ c : ℂ, c ≠ 0 → c • p ∈ S) (h_step_2684 : HyperbolicModuloInternal S Δ) {A : AuxStruct22 N → AuxStruct22 M} {d : ℕ}
    (hA : Differentiable ℂ A) (hAs : ∀ (c : ℂ) x, A (c • x) = c ^ d • A x) {U : Set (AuxStruct22 N)}
    (hU : IsOpen U) (h_step_109 : ∀ x ∈ C.aux_sym_8060 ∩ U, A x ∈ S) {y : AuxStruct22 N} (hy : y ∈ C.aux_sym_8060) (hyU : y ∈ U)
    (h_step_51490 : A y ∉ Δ) {ρ : ℝ} (hρ : 0 < ρ) (h_step_3053 : ∀ x ∈ C.aux_sym_8060, 0 ≤ aux_sym_6851 ρ y x → x ∈ U)
    (hinj : ∀ x ∈ C.aux_sym_8060, x ∈ U → ∀ c : ℂ, A x = c • A y → ∃ μ : ℂ, μ ≠ 0 ∧ x = μ • y) :
    ∃ δ > 0, ∀ x ∈ C.aux_sym_8060, aux_sym_6851 ρ y x = 0 → ∀ c : ℂ, c ≠ 0 → ∀ L, AuxNs423 S L (A y) (c • A x) → δ ≤ L := by
  by_contra hcon
  simp only [not_exists, not_and, not_forall, not_le] at hcon
  set K := {x ∈ C.aux_sym_8060 | aux_sym_1914 x = 1} ∩ {x | aux_sym_6851 ρ y x = 0} with h_step_23840
  have hK : IsCompact K := (aux_sym_7773 N n C).1.inter_right (isClosed_eq (continuous_lem_86 ρ y) continuous_const)
  have hseq : ∀ k : ℕ, ∃ u ∈ K, ∃ L < 1 / ((k : ℝ) + 1), AuxNs423 S L (A y) (A u) := by
    intro k
    obtain ⟨x, hx, hw, c, hc, L, hL, h_step_44441⟩ := hcon (1 / ((k : ℝ) + 1)) (by positivity)
    obtain ⟨s, hs, hx1, hn1, hxs⟩ := aux_lem_31443 aux_sym_7773 hx
    refine ⟨s⁻¹ • x, ⟨⟨hx1, hn1⟩, ?_⟩, L, h_step_44441, ?_⟩
    · show aux_sym_6851 ρ y (s⁻¹ • x) = 0
      rw [norm_eq_of_complex_lem_44, hw, mul_zero]
    · have h2 := of_complex_lem_739 hL (inv_ne_zero (mul_ne_zero hc (pow_ne_zero d hs)))
      have e1 : (c * s ^ d)⁻¹ * c * s ^ d = 1 := by
        rw [mul_assoc, inv_mul_cancel₀ (mul_ne_zero hc (pow_ne_zero d hs))]
      rwa [hxs, hAs, smul_smul, smul_smul, e1, one_smul] at h2
  choose u hu L hL hch using hseq
  obtain ⟨xs, hxs, φ, hφ, hlim⟩ := hK.tendsto_subseq hu
  have h_step_47900 : xs ∈ C.aux_sym_8060 := hxs.1.1
  have h_step_919 : xs ∈ U := h_step_3053 xs h_step_47900 (le_of_eq hxs.2.symm)
  have h_step_14101 : Filter.Tendsto (u ∘ φ) Filter.atTop (𝓝[C.aux_sym_8060] xs) :=
    tendsto_nhdsWithin_iff.2 ⟨hlim, Filter.Eventually.of_forall fun k => (hu (φ k)).1.1⟩
  have aux_sym_6647 : ∀ ε > 0, ∃ L < ε, AuxNs423 S L (A y) (A xs) := by
    intro ε hε
    have aux_sym_398 := h_step_14101.eventually (complex_eventually_ne_zero_of_deriv_lem aux_sym_7773 h_step_54115 hA hAs hU h_step_109 h_step_47900 h_step_919 (half_pos hε))
    have h_step_41736 : ∀ᶠ k in Filter.atTop, 1 / ((φ k : ℝ) + 1) < ε / 2 := by
      obtain ⟨k₀, hk₀⟩ := exists_nat_one_div_lt (half_pos hε)
      refine Filter.eventually_atTop.2 ⟨k₀, fun k hk => lt_of_le_of_lt ?_ hk₀⟩
      have : (k₀ : ℝ) ≤ φ k := by exact_mod_cast hk.trans (hφ.id_le k)
      gcongr
    obtain ⟨k, aux_sym_6640, aux_sym_969⟩ := (aux_sym_398.and h_step_41736).exists
    obtain ⟨L', hL', h_step_21128⟩ := (aux_sym_6640 1 one_ne_zero).2
    rw [one_smul] at h_step_21128
    exact ⟨L (φ k) + L', by linarith [hL (φ k)], aux_lem_21325 (hch (φ k)) h_step_21128⟩
  rcases h_step_2684 (A y) (h_step_109 y ⟨hy, hyU⟩) (A xs) (h_step_109 xs ⟨h_step_47900, h_step_919⟩) aux_sym_6647 with ⟨c, hc⟩ | ⟨h_step_27721, -⟩
  · obtain ⟨μ, hμ, h_step_25373⟩ := hinj xs h_step_47900 h_step_919 c hc
    have h1 : aux_sym_6851 ρ y xs = 0 := hxs.2
    rw [h_step_25373, norm_eq_of_complex_lem_29] at h1
    have hny := aux_lt_lem_989 hy.1
    have : 0 < ρ * ‖μ‖ ^ 2 * aux_sym_1914 y ^ 2 := by positivity
    linarith
  · exact h_step_51490 h_step_27721

private theorem log_le_lem_71 {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ε < 1 ∧ ∀ s : ℝ, 0 ≤ s → s < ε → Real.log ((1 + s) / (1 - s)) < δ := by
  have hc : ContinuousAt (fun s : ℝ => Real.log ((1 + s) / (1 - s))) 0 := by
    refine ContinuousAt.log ?_ (by norm_num)
    exact (continuous_const.add continuous_id).continuousAt.div
      (continuous_const.sub continuous_id).continuousAt (by norm_num)
  obtain ⟨ε₀, hε₀, hε⟩ := Metric.continuousAt_iff.1 hc δ hδ
  refine ⟨min ε₀ (1 / 2), lt_min hε₀ (by norm_num), (min_le_right _ _).trans_lt (by norm_num),
    fun s hs0 hs => ?_⟩
  have h1 := hε (x := s) (by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hs0]; exact hs.trans_le (min_le_left _ _))
  simp only [add_zero, sub_zero, div_one, Real.log_one, Real.dist_eq] at h1
  exact (le_abs_self _).trans_lt h1

private theorem mem_of_complex_lem_203 (aux_sym_7773 : complexDef_582) {n : ℕ} (C : Pair N n) {x : AuxStruct22 N} (hx : x ∈ C.aux_decl_300)
    {c : ℂ} (hc : c ≠ 0) : c • x ∈ C.aux_decl_300 := by
  have hcx : c • x ∈ C.aux_sym_8060 := (((aux_sym_7773 N n C.toCone).2.2 x hx.1).1 c hc).1
  refine ⟨hcx, ((C.fibre _ hcx).2.2.2.2).1 fun V hV => ?_⟩
  have hVx : C.AuxNs410 x V := by
    have := (((aux_sym_7773 N n C.toCone).2.2 (c • x) hcx).1 c⁻¹ (inv_ne_zero hc)).2 V hV
    rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
  obtain ⟨c', hc'⟩ := ((C.fibre x hx.1).2.2.2.2).2 hx.2 V hVx
  refine ⟨(c ^ C.e)⁻¹ • c', ?_⟩
  rw [← hc']
  funext l
  simp only [aux_decl_119, Pi.smul_apply, smul_eq_mul, eval_eq_lem_43 (C.degrees.1 _ l)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hce : c ^ C.e ≠ 0 := pow_ne_zero _ hc
  field_simp

theorem aux_lem_3618 : auxDef_13354 := by
  intro hG aux_sym_7773 N n M e e' C S Δ a₀ b h hS0 h_step_54115 h_step_2684 he hb ha hloc hab y hy hhy h_step_51490
  set A : AuxStruct22 N → AuxStruct22 M := fun x i => MvPolynomial.eval x (a₀ i) with h_step_53407
  set B : AuxStruct22 M → AuxStruct22 N := fun q l => MvPolynomial.eval q (b l) with h_step_18648
  have aux_sym_1012 : Differentiable ℂ A := differentiable_pi.2 fun i => complex_deriv_of_mvpoly_lem_6 (a₀ i)
  have hAs : ∀ (c : ℂ) x, A (c • x) = c ^ e' • A x := fun c x => funext fun i => by
    simp [A, eval_eq_lem_43 (ha i)]
  have hBs : ∀ (c : ℂ) q, B (c • q) = c ^ e • B q := fun c q => funext fun l => by
    simp [B, eval_eq_lem_43 (hb l)]
  have hBA : ∀ x ∈ C.aux_sym_8060, B (A x) = MvPolynomial.eval x h • x := fun x hx => funext fun l => by
    simpa [B, A] using hab x hx l
  have hB0 : B 0 = 0 := by
    have := hBs 0 0
    rwa [zero_smul, zero_pow he.ne', zero_smul] at this
  have h_step_49807 : ∀ x ∈ C.aux_decl_300, A x ∈ insert 0 S := by
    intro x hx
    obtain ⟨a, haS, hrel⟩ := hloc x hx
    by_cases h0 : A x = 0
    · exact Or.inl h0
    refine Or.inr (mem_of_complex_lem_162 hS0 h_step_54115 haS h0 fun i j => ?_)
    simpa [A] using hrel x hx.1 i j
  set U : Set (AuxStruct22 N) := {x | MvPolynomial.eval x h ≠ 0} ∩ {x | ∃ l, MvPolynomial.eval x (C.aux_sym_5934 l) ≠ 0}
    with h_step_6651
  have hU : IsOpen U := by
    refine (isOpen_ne_fun (MvPolynomial.continuous_eval h) continuous_const).inter ?_
    rw [Set.ofPred_exists]
    exact isOpen_iUnion fun l => isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const
  have h_step_109 : ∀ x ∈ C.aux_sym_8060 ∩ U, A x ∈ S := by
    rintro x ⟨hx, hxU⟩
    rcases h_step_49807 x ⟨hx, hxU.2⟩ with h0 | h0
    · exfalso
      have h1 := hBA x hx
      rw [show A x = 0 from h0, hB0] at h1
      exact smul_ne_zero hxU.1 hx.1 h1.symm
    · exact h0
  have h_step_31441 : ∀ x ∈ C.aux_sym_8060, ∀ c : ℂ, c ≠ 0 → c • x ∈ C.aux_sym_8060 := fun x hx c hc =>
    (((aux_sym_7773 N n C.toCone).2.2 x hx).1 c hc).1
  have hUs : ∀ x ∈ C.aux_sym_8060, ∀ c : ℂ, c ≠ 0 → x ∈ U → c • x ∈ U := by
    intro x hx c hc hxU
    refine ⟨fun hcx => ?_, (mem_of_complex_lem_203 aux_sym_7773 C ⟨hx, hxU.2⟩ hc).2⟩
    have h1 := hBA (c • x) (h_step_31441 x hx c hc)
    rw [hAs, hBs, hBA x hx] at h1
    have h2 : MvPolynomial.eval (c • x) h = 0 := hcx
    rw [h2, zero_smul, smul_smul] at h1
    exact smul_ne_zero (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hc)) hxU.1) hx.1 h1
  have hyU : y ∈ U := ⟨hhy, hy.2⟩
  obtain ⟨ρ₁, h_step_44265, h_step_11768⟩ := le_of_complex_lem_97 aux_sym_7773 hy.1 (Q := fun x => x ∉ U) hU.isClosed_compl
    (fun x hx c hc hQ hxU => hQ (hUs x hx c hc hxU))
    (fun c hc hQ => hQ (hUs y hy.1 c hc hyU))
  have hny : 0 < aux_sym_1914 y := aux_lt_lem_989 hy.1.1
  set ρ := min ρ₁ (aux_sym_1914 y / 4) with h_step_44124
  have h_step_22640 : 0 < ρ := lt_min h_step_44265 (by positivity)
  have h_step_3053 : ∀ x ∈ C.aux_sym_8060, 0 ≤ aux_sym_6851 ρ y x → x ∈ U := fun x hx hw =>
    not_not.1 (h_step_11768 x hx (hw.trans (aux_le_lem_6364 (min_le_left _ _) y x)))
  have hinj : ∀ x ∈ C.aux_sym_8060, x ∈ U → ∀ c : ℂ, A x = c • A y → ∃ μ : ℂ, μ ≠ 0 ∧ x = μ • y := by
    intro x hx hxU c hc
    have h1 := hBA x hx
    rw [hc, hBs, hBA y hy.1, smul_smul] at h1
    refine ⟨(MvPolynomial.eval x h)⁻¹ * (c ^ e * MvPolynomial.eval y h), ?_, ?_⟩
    · rintro h0
      apply hx.1
      have h3 : c ^ e * MvPolynomial.eval y h = 0 :=
        (mul_eq_zero.1 h0).resolve_left (inv_ne_zero hxU.1)
      have h2 : MvPolynomial.eval x h • x = 0 := by
        rw [← h1, h3, zero_smul]
      exact (smul_eq_zero.1 h2).resolve_left hxU.1
    · rw [mul_smul, h1, smul_smul, inv_mul_cancel₀ hxU.1, one_smul]
  obtain ⟨δ, hδ, h_step_10737⟩ := complex_ne_zero_of_deriv_lem aux_sym_7773 h_step_54115 h_step_2684 aux_sym_1012 hAs hU h_step_109 hy.1 hyU h_step_51490 h_step_22640 h_step_3053 hinj
  obtain ⟨ε, hε0, aux_sym_3785, h_step_12488⟩ := log_le_lem_71 (half_pos hδ)
  obtain ⟨K, hK⟩ := complex_deriv_le_lem_4 hG hy.1.1 (min_le_right _ _)
  refine ⟨K / (ε / 2) ^ 2, ?_⟩
  have hwy : 0 < aux_sym_6851 ρ y y := by
    have h1 := norm_eq_of_complex_lem_29 ρ y 1
    rw [one_smul, norm_one] at h1
    rw [h1]
    positivity
  have h_step_2205 : ∀ᶠ x in 𝓝 y, 0 < aux_sym_6851 ρ y x :=
    (continuous_lem_86 ρ y).continuousAt.eventually (lt_mem_nhds hwy)
  have h_step_39440 := complex_eventually_ne_zero_of_deriv_lem aux_sym_7773 h_step_54115 aux_sym_1012 hAs hU h_step_109 hy.1 hyU (half_pos hδ)
  rw [eventually_nhdsWithin_iff] at h_step_39440
  filter_upwards [h_step_2205, h_step_39440] with x hx1 hx2
  intro X hX h_step_54353
  have h_step_16266 : x ∈ C.aux_sym_8060 := h_step_54353 ▸ (hX.2 0 (mem_ball_self one_pos)).1
  set F : ℂ → AuxStruct22 M := fun z => A (X z) with h_step_29193
  have hF : DifferentiableOn ℂ F (ball 0 1) := aux_sym_1012.comp_differentiableOn hX.1
  have h_step_49295 : ∀ z ∈ ball (0 : ℂ) 1, F z ∈ insert 0 S := fun z hz => h_step_49807 _ (hX.2 z hz)
  have h_step_37027 : ∀ z ∈ ball (0 : ℂ) 1, ∃ E : ℂ → AuxStruct22 M, ContinuousAt E z ∧ E z ∈ S ∧
      ∀ᶠ ζ in 𝓝 z, ∀ i j, E ζ i * F ζ j = E ζ j * F ζ i := by
    intro z hz
    obtain ⟨a, haS, hrel⟩ := hloc (X z) (hX.2 z hz)
    have aux_sym_5150 : Differentiable ℂ fun x : AuxStruct22 N => fun i => MvPolynomial.eval x (a i) :=
      differentiable_pi.2 fun i => complex_deriv_of_mvpoly_lem_6 (a i)
    refine ⟨fun ζ i => MvPolynomial.eval (X ζ) (a i),
      aux_sym_5150.continuous.continuousAt.comp (hX.1.continuousOn.continuousAt (isOpen_ball.mem_nhds hz)), haS, ?_⟩
    filter_upwards [isOpen_ball.mem_nhds hz] with ζ hζ
    intro i j
    simpa [F, A] using hrel (X ζ) (hX.2 ζ hζ).1 i j
  have h_step_52576 : ∀ z ∈ ball (0 : ℂ) 1, X z ∈ U → F z ≠ 0 := fun z hz h_step_25586 h0 =>
    hS0 (h0 ▸ h_step_109 (X z) ⟨(hX.2 z hz).1, h_step_25586⟩)
  have hxU : x ∈ U := h_step_3053 x h_step_16266 hx1.le
  have hF0 : F 0 ≠ 0 := h_step_52576 0 (mem_ball_self one_pos) (h_step_54353 ▸ hxU)
  obtain ⟨G, h_step_43943, h_step_39906, h_step_52251⟩ := complex_deriv_ne_zero_lem_13 hS0 h_step_54115 hF h_step_49295 h_step_37027 hF0 (r := 1 / 2) (by norm_num)
  have h_step_40268 : ε / 2 < 1 / 2 := by linarith
  have aux_sym_7472 : ∀ z ∈ ball (0 : ℂ) (ε / 2), 0 < aux_sym_6851 ρ y (X z) := by
    intro z hz
    by_contra hle'
    have hle := not_lt.1 hle'
    have aux_sym_10234 : ∀ t ∈ Icc (0 : ℝ) 1, ((t : ℂ) • z) ∈ ball (0 : ℂ) (ε / 2) := by
      intro t ht
      rw [mem_ball_zero_iff] at hz ⊢
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      calc t * ‖z‖ ≤ 1 * ‖z‖ := by gcongr; exact ht.2
        _ < ε / 2 := by rw [one_mul]; exact hz
    have hsub : ball (0 : ℂ) (ε / 2) ⊆ ball 0 1 := ball_subset_ball (by linarith)
    have hcont : ContinuousOn (fun t : ℝ => aux_sym_6851 ρ y (X ((t : ℂ) • z))) (Icc 0 1) := by
      refine (continuous_lem_86 ρ y).comp_continuousOn ?_
      refine (hX.1.continuousOn.mono hsub).comp (by fun_prop : Continuous fun t : ℝ => (t : ℂ) • z).continuousOn
        (fun t ht => aux_sym_10234 t ht)
    have h_step_13132 : (0 : ℝ) ∈ Icc (aux_sym_6851 ρ y (X (((1 : ℝ) : ℂ) • z))) (aux_sym_6851 ρ y (X (((0 : ℝ) : ℂ) • z))) := by
      refine ⟨by simpa using hle, ?_⟩
      simpa [h_step_54353] using hx1.le
    obtain ⟨t, ht, hwt⟩ := intermediate_value_Icc' zero_le_one hcont h_step_13132
    set w : ℂ := (t : ℂ) • z with h_step_21501
    have hw : w ∈ ball (0 : ℂ) (ε / 2) := aux_sym_10234 t ht
    have hw1 : w ∈ ball (0 : ℂ) 1 := hsub hw
    have h_step_27144 : X w ∈ C.aux_sym_8060 := (hX.2 w hw1).1
    have h_step_34755 : X w ∈ U := h_step_3053 _ h_step_27144 (le_of_eq hwt.symm)
    obtain ⟨aux_sym_4323, h_step_19795, h_step_4985⟩ := h_step_52251 w (ball_subset_ball h_step_40268.le hw) (h_step_52576 w hw1 h_step_34755)
    obtain ⟨c0, hc0, h_step_41509⟩ := h_step_52251 0 (mem_ball_self (by norm_num)) hF0
    obtain ⟨L₁, hL₁, hch₁⟩ := (hx2 h_step_16266 c0 hc0).1
    have aux_sym_5060 : ∀ z' ∈ ball (0 : ℂ) 1, (1 / 2 : ℂ) * z' ∈ ball (0 : ℂ) (1 / 2) := by
      intro z' hz'
      rw [mem_ball_zero_iff] at hz' ⊢
      rw [norm_mul]
      norm_num
      linarith
    have hD : DifferentiableOn ℂ (fun z' => G ((1 / 2 : ℂ) * z')) (ball 0 1) :=
      h_step_43943.comp (by fun_prop) aux_sym_5060
    have h_step_48966 : ∀ z' ∈ ball (0 : ℂ) 1, G ((1 / 2 : ℂ) * z') ∈ S := fun z' hz' => h_step_39906 _ (aux_sym_5060 z' hz')
    have aux_sym_5848 : ‖(2 : ℂ) * w‖ < ε := by
      rw [mem_ball_zero_iff] at hw
      rw [norm_mul]
      norm_num
      linarith
    have hch₂ := norm_log_of_complex_lem_5 (fun z' => G ((1 / 2 : ℂ) * z')) hD h_step_48966 (a := 2 * w) (c := 1)
      (aux_sym_5848.trans aux_sym_3785) one_ne_zero
    have hD0 : G ((1 / 2 : ℂ) * 0) = c0 • A x := by
      rw [mul_zero, h_step_41509]
      simp [F, h_step_54353]
    have h_step_47264 : (1 : ℂ) • G ((1 / 2 : ℂ) * (2 * w)) = aux_sym_4323 • A (X w) := by
      rw [one_smul, show (1 / 2 : ℂ) * (2 * w) = w by ring, h_step_4985]
    rw [hD0, h_step_47264] at hch₂
    have hch := aux_lem_21325 hch₁ hch₂
    have aux_sym_8976 := h_step_10737 (X w) h_step_27144 hwt aux_sym_4323 h_step_19795 _ hch
    have aux_sym_5417 := h_step_12488 ‖(2 : ℂ) * w‖ (norm_nonneg _) aux_sym_5848
    linarith
  have hXs : DifferentiableOn ℂ X (ball 0 (ε / 2)) := hX.1.mono (ball_subset_ball (by linarith))
  have := hK X (ε / 2) (by positivity) hXs aux_sym_7472
  rwa [h_step_54353] at this

end aux_sym_5167.AuxNs5459.AuxNs376
