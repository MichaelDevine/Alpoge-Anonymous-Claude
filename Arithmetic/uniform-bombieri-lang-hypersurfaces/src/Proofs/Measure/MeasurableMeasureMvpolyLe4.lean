import Proofs.Measure.MeasurableMeasureIntegral43

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs20

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open AuxNs5459 (AuxStruct22 aux_sym_1914)


namespace AuxNs2519

variable {X : Type} {n : ℕ}

theorem aux_sym_7220 {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ aux_sym_1914 v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem norm_le_of_complex_lem_101 {ι : Type} [Fintype ι] (v : ι → ℂ) (i : ι) : ‖v i‖ ^ 2 ≤ aux_sym_1914 v :=
  Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

theorem aux_lem_27348 [TopologicalSpace X] (U : aux_sym_2191 X n) {f g : X → ℂ}
    (hfg : ∀ x ∈ U.Ω, f x = g x) (hf : U.aux_sym_8435 f) :
    U.aux_sym_8435 g := by
  intro O σ hσ
  refine (hf O σ hσ).congr ?_
  intro ξ hξ
  exact (hfg _ (hσ.2.2 ξ hξ).1).symm

theorem aux_sym_8660 [TopologicalSpace X] (U : aux_sym_2191 X n) {f g : X → ℂ} (hf : U.aux_sym_8435 f)
    (hg : U.aux_sym_8435 g) : U.aux_sym_8435 (f * g) :=
  fun O σ hσ => (hf O σ hσ).mul (hg O σ hσ)

theorem of_complex_lem_225 [TopologicalSpace X] (U : aux_sym_2191 X n) (c : ℂ) : U.aux_sym_8435 fun _ => c :=
  fun _ _ _ => differentiableOn_const c

def complexDef_663 [TopologicalSpace X] (U : aux_sym_2191 X n) : Submodule ℂ (X → ℂ) where
  carrier := {f | U.aux_sym_8435 f ∧ ∀ x ∉ U.Ω, f x = 0}
  add_mem' := fun {f g} hf hg =>
    ⟨fun O σ hσ => (hf.1 O σ hσ).add (hg.1 O σ hσ), fun x hx => by
      simp [hf.2 x hx, hg.2 x hx]⟩
  zero_mem' := ⟨fun _ _ _ => differentiableOn_const 0, fun _ _ => rfl⟩
  smul_mem' := fun c {f} hf =>
    ⟨fun O σ hσ => (hf.1 O σ hσ).const_smul c, fun x hx => by simp [hf.2 x hx]⟩

theorem aux_sym_10235 (U : aux_sym_2191 X n) {g g' : X → ℝ≥0∞} (h : ∀ x ∈ U.Ω, g x = g' x) :
    U.aux_sym_127 g = U.aux_sym_127 g' := by
  unfold aux_sym_2191.aux_sym_127
  congr 1
  funext ξ
  exact tsum_congr fun x => h x x.2.1

theorem aux_sym_6856 (U : aux_sym_2191 X n) {g g' : X → ℝ≥0∞} (h : ∀ x ∈ U.Ω, g x ≤ g' x) :
    U.aux_sym_127 g ≤ U.aux_sym_127 g' :=
  lintegral_mono fun _ => ENNReal.tsum_le_tsum fun x => h x x.2.1

theorem aux_eq_lem_3022 (U : aux_sym_2191 X n) (c : ℝ≥0∞) (hc : c ≠ ⊤) (g : X → ℝ≥0∞) :
    U.aux_sym_127 (fun x => c * g x) = c * U.aux_sym_127 g := by
  unfold aux_sym_2191.aux_sym_127
  simp_rw [ENNReal.tsum_mul_left]
  exact lintegral_const_mul' c _ hc

theorem eq_of_ennreal_nnreal_lem_5 [TopologicalSpace X] (U : aux_sym_2191 X n) {w w' : X → ℝ≥0∞}
    (h : ∀ x ∈ U.Ω, w x = w' x) :
    U.aux_decl_58 w = U.aux_decl_58 w' := by
  ext f
  simp only [aux_sym_2191.aux_decl_58, Set.mem_ofPred_eq]
  rw [aux_sym_10235 U (g' := fun x => ‖f x‖ₑ ^ 2 * w' x) (fun x hx => by rw [h x hx])]

theorem aux_sym_2987 (z : ℂ) (t : ℝ) :
    ‖z‖ₑ ^ 2 * ENNReal.ofReal (Real.exp t) = ENNReal.ofReal (‖z‖ ^ 2 * Real.exp t) := by
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem ennreal_eq_of_complex_lem {ι : Type} [Fintype ι] (V : aux_sym_2191 X n) (W : ι → X → ℂ) (B : X → ℝ)
    (k : ℕ) (x : X)    (hpos : 0 < aux_sym_273 W x) (hB : B x = Real.log (aux_sym_273 W x)) :
    V.aux_decl_192 W 1 k x = ENNReal.ofReal (Real.exp (-(B + (k : ℝ) • V.α) x)) := by
  have ht : 0 < 1 + aux_sym_1914 (V.p x) := by linarith [aux_sym_7220 (V.p x)]
  simp only [aux_sym_2191.aux_decl_192, Pi.add_apply, Pi.smul_apply, smul_eq_mul, aux_sym_2191.α, hB]
  rw [ENNReal.rpow_neg_one, ← ENNReal.ofReal_inv_of_pos hpos, ← Real.log_pow, ← Real.log_mul
    hpos.ne' (pow_pos ht k).ne', Real.exp_neg, Real.exp_log (mul_pos hpos (pow_pos ht k)), mul_inv,
    ENNReal.ofReal_mul (inv_nonneg.2 hpos.le)]

variable [TopologicalSpace X]

theorem mem_of_complex_norm_lem (U : aux_sym_2191 X n) {h g : X → ℂ} {φ : X → ℝ} (hh : U.aux_sym_8435 h)
    (hle : ∀ x ∈ U.Ω, ‖h x‖ ^ 2 ≤ 1 + aux_sym_1914 (U.p x)) (hg : g ∈ U.aux_decl_76 φ) :
    h * g ∈ U.aux_decl_76 (φ + U.α) := by
  obtain ⟨hgh, hg0, hgm⟩ := hg
  refine ⟨aux_sym_8660 U hh hgh, fun x hx => by simp [hg0 x hx],
    lt_of_le_of_lt (aux_sym_6856 U fun x hx => ?_) hgm⟩
  have hpos : 0 < 1 + aux_sym_1914 (U.p x) := by linarith [aux_sym_7220 (U.p x)]
  simp only [Pi.mul_apply, Pi.add_apply]
  rw [aux_sym_2987, aux_sym_2987]
  refine ENNReal.ofReal_le_ofReal ?_
  have e : Real.exp (-(φ x + U.α x)) = Real.exp (-φ x) / (1 + aux_sym_1914 (U.p x)) := by
    rw [neg_add, Real.exp_add, Real.exp_neg (U.α x), aux_sym_2191.α, Real.exp_log hpos]
    ring
  rw [e, norm_mul, mul_pow]
  calc ‖h x‖ ^ 2 * ‖g x‖ ^ 2 * (Real.exp (-φ x) / (1 + aux_sym_1914 (U.p x)))
      = (‖h x‖ ^ 2 / (1 + aux_sym_1914 (U.p x))) * (‖g x‖ ^ 2 * Real.exp (-φ x)) := by ring
    _ ≤ 1 * (‖g x‖ ^ 2 * Real.exp (-φ x)) :=
        mul_le_mul_of_nonneg_right (div_le_one_of_le₀ (hle x hx) hpos.le) (by positivity)
    _ = ‖g x‖ ^ 2 * Real.exp (-φ x) := one_mul _

theorem aux_lem_27270 (l : AuxNs263) (U : aux_sym_2191 X n) (hU : U.mvpolyEvalDef_9) (i : Fin n) :
    U.aux_sym_8435 fun x => U.p x i := by
  have := ((l.aux_sym_11016 n X U hU).1 (MvPolynomial.X i)).1
  simpa using this

theorem aux_lem_2428 (l : AuxNs263) (U : aux_sym_2191 X n) (hU : U.mvpolyEvalDef_9) {B : X → ℝ} (hB : U.AuxNs670 B)
    (c : ℝ) :
    U.AuxNs627 (B + c • U.α) :=
  Submodule.add_mem _ (Submodule.subset_span hB)
    (Submodule.smul_mem _ c (Submodule.subset_span (l.aux_sym_11016 n X U hU).2.2.2.2.2.2.1))

theorem continuous_lem_30 (l : AuxNs263) (U : aux_sym_2191 X n) (hU : U.mvpolyEvalDef_9) {φ : X → ℝ}
    (hφ : U.AuxNs627 φ) :
    ContinuousOn φ U.Ω :=
  ((l.aux_sym_11016 n X U hU).2.2.2.2.2.2.2.2 φ hφ).1

theorem continuous_norm_of_complex_lem (l : AuxNs263) (U : aux_sym_2191 X n) (hU : U.mvpolyEvalDef_9) {f : X → ℂ} (hf : U.aux_sym_8435 f)
    {φ : X → ℝ} (hφ : ContinuousOn φ U.Ω) :
    ContinuousOn (fun x => ‖f x‖ ^ 2 * Real.exp (-φ x)) U.Ω :=
  ((((l.aux_sym_8886 n X U hU).2.2.2.2.2.1 f hf).norm).pow 2).mul
    (Real.continuous_exp.comp_continuousOn hφ.neg)

theorem submodule_complex_eq_lem_6 (l : AuxNs263) (U : aux_sym_2191 X n) (hU : U.mvpolyEvalDef_9) {φ : X → ℝ}
    (hφ : U.AuxNs627 φ) :
    (Submodule.span ℂ (U.aux_decl_76 φ) : Set (X → ℂ)) = U.aux_decl_76 φ :=
  (l.mass n X U hU).2.1 _ (ENNReal.continuous_ofReal.comp_continuousOn
    (Real.continuous_exp.comp_continuousOn (continuous_lem_30 l U hU hφ).neg))

theorem submodule_complex_iff_lem_2 (l : AuxNs263) (U : aux_sym_2191 X n) (hU : U.mvpolyEvalDef_9) {φ : X → ℝ}
    (hφ : U.AuxNs627 φ) (f : X → ℂ) :
    f ∈ Submodule.span ℂ (U.aux_decl_76 φ) ↔ f ∈ U.aux_decl_76 φ := by
  rw [← SetLike.mem_coe, submodule_complex_eq_lem_6 l U hU hφ]

theorem sum_lem_234 (l : AuxNs263) (U : aux_sym_2191 X n) (hU : U.mvpolyEvalDef_9) {ι : Type} (s : Finset ι)
    (F : ι → X → ℝ) (hF : ∀ i, ContinuousOn (F i) U.Ω) :
    U.aux_sym_127 (fun x => ∑ i ∈ s, ENNReal.ofReal (F i x)) =
      ∑ i ∈ s, U.aux_sym_127 fun x => ENNReal.ofReal (F i x) := by
  let _ : MeasurableSpace U.Ω := borel U.Ω
  have : BorelSpace U.Ω := ⟨rfl⟩
  obtain ⟨μ, -, -, hμ⟩ := (l.mass n X U hU).1.2.2.2
  have hm : ∀ i, Measurable (U.Ω.domRestrict fun x => ENNReal.ofReal (F i x)) := fun i =>
    (continuousOn_iff_continuous_domRestrict.1
      (ENNReal.continuous_ofReal.comp_continuousOn (hF i))).measurable
  have hms : Measurable (U.Ω.domRestrict fun x => ∑ i ∈ s, ENNReal.ofReal (F i x)) := by
    have := Finset.measurable_sum s (fun i _ => hm i)
    convert this using 1
    funext x
    simp [Set.domRestrict_apply]
  rw [(hμ _ hms).2]
  simp only [fun i => (hμ _ (hm i)).2]
  exact lintegral_finsetSum s fun i _ => hm i

theorem mem_of_complex_lem_181 (l : AuxNs263) (U : aux_sym_2191 X n) (hU : U.mvpolyEvalDef_9) {φ : X → ℝ} (hφ : U.AuxNs627 φ)
    {g : X → ℂ} (hg : U.aux_sym_8435 g) (hg0 : ∀ x ∉ U.Ω, g x = 0) (h1 : g ∈ U.aux_decl_76 (φ + U.α))
    (hp : ∀ i, (fun x => U.p x i * g x) ∈ U.aux_decl_76 (φ + U.α)) : g ∈ U.aux_decl_76 φ := by
  refine ⟨hg, hg0, ?_⟩
  have hα : ContinuousOn (φ + U.α) U.Ω := continuous_lem_30 l U hU
    (Submodule.add_mem _ hφ (Submodule.subset_span (l.aux_sym_11016 n X U hU).2.2.2.2.2.2.1))
  let F : Option (Fin n) → X → ℝ := fun i x =>
    ‖Option.elim i (g x) (fun j => U.p x j * g x)‖ ^ 2 * Real.exp (-(φ + U.α) x)
  have hF : ∀ i, ContinuousOn (F i) U.Ω := by
    intro i
    cases i with
    | none => exact continuous_norm_of_complex_lem l U hU hg hα
    | some j => exact continuous_norm_of_complex_lem l U hU (aux_sym_8660 U (aux_lem_27270 l U hU j) hg) hα
  have heq : U.aux_sym_127 (fun x => ‖g x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))) =
      U.aux_sym_127 (fun x => ∑ i ∈ Finset.univ, ENNReal.ofReal (F i x)) := by
    congr 1
    funext x
    have hpos : 0 < 1 + aux_sym_1914 (U.p x) := by linarith [aux_sym_7220 (U.p x)]
    rw [aux_sym_2987, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]
    congr 1
    have e : Real.exp (-(φ x + U.α x)) = Real.exp (-φ x) / (1 + aux_sym_1914 (U.p x)) := by
      rw [neg_add, Real.exp_add, Real.exp_neg (U.α x), aux_sym_2191.α, Real.exp_log hpos]
      ring
    have hs : ∑ j, ‖U.p x j‖ ^ 2 = aux_sym_1914 (U.p x) := rfl
    simp only [F, Fintype.sum_option, Option.elim_none, Option.elim_some, norm_mul, mul_pow,
      Pi.add_apply, e]
    rw [← Finset.sum_mul, ← Finset.sum_mul, hs]
    field_simp
  rw [heq, sum_lem_234 l U hU _ F hF]
  refine ENNReal.sum_lt_top.2 fun i _ => ?_
  cases i with
  | none => exact lt_of_eq_of_lt (congrArg U.aux_sym_127 (funext fun x => (aux_sym_2987 _ _).symm)) h1.2.2
  | some j =>
    exact lt_of_eq_of_lt (congrArg U.aux_sym_127 (funext fun x => (aux_sym_2987 _ _).symm)) (hp j).2.2

theorem indicator_mem_of_complex_norm_lem (l : AuxNs263) (U : aux_sym_2191 X (n + 1)) (hU : U.mvpolyEvalDef_9) (a : AuxStruct22 (n + 1))
    (ha : (U.slice a).Δ ≠ 0) {B : X → ℝ} (m : ℕ) {F : X → ℂ}
    (hF : F ∈ U.aux_decl_76 (B + ((m + 1 : ℕ) : ℝ) • U.α))
    (h_step_42243 : (U.slice a).aux_sym_127 (fun x => ‖F x‖ₑ ^ 2 *
      ENNReal.ofReal (Real.exp (-(B + ((m + 1 : ℕ) : ℝ) • U.α) x)) *
        ENNReal.ofReal (1 + aux_sym_1914 ((U.slice a).p x))) < ⊤) :
    (U.slice a).Ω.indicator F ∈ (U.slice a).aux_decl_76 (B + (m : ℝ) • (U.slice a).α) := by
  have h_step_16026 := (l.slice n X U hU).2 a ha
  refine ⟨aux_lem_27348 _ (fun x hx => (Set.indicator_of_mem hx F).symm) (h_step_16026.2.2.1 F hF.1),
    fun x hx => Set.indicator_of_notMem hx F, ?_⟩
  obtain ⟨C, hC⟩ := h_step_16026.2.2.2.2.2.1
  refine lt_of_le_of_lt (aux_sym_6856 _ (g' := fun x => ENNReal.ofReal (Real.exp ((m + 1) * C)) *
    (‖F x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-(B + ((m + 1 : ℕ) : ℝ) • U.α) x)) *
      ENNReal.ofReal (1 + aux_sym_1914 ((U.slice a).p x)))) fun x hx => ?_) ?_
  · rw [Set.indicator_of_mem hx, aux_sym_2987]
    have aux_sym_3783 : ENNReal.ofReal (Real.exp ((m + 1) * C) * ((‖F x‖ ^ 2 *
        Real.exp (-(B + ((m + 1 : ℕ) : ℝ) • U.α) x)) * (1 + aux_sym_1914 ((U.slice a).p x)))) =
        ENNReal.ofReal (Real.exp ((m + 1) * C)) * (‖F x‖ₑ ^ 2 *
          ENNReal.ofReal (Real.exp (-(B + ((m + 1 : ℕ) : ℝ) • U.α) x)) *
            ENNReal.ofReal (1 + aux_sym_1914 ((U.slice a).p x))) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), aux_sym_2987]
    rw [← aux_sym_3783]
    apply ENNReal.ofReal_le_ofReal
    have h_step_37224 := hC x hx
    have ht : 0 < 1 + aux_sym_1914 ((U.slice a).p x) := by linarith [aux_sym_7220 ((U.slice a).p x)]
    have aux_sym_5370 : 1 + aux_sym_1914 ((U.slice a).p x) = Real.exp ((U.slice a).α x) := (Real.exp_log ht).symm
    rw [aux_sym_5370]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    have aux_sym_4200 : Real.exp (-(B x + m * (U.slice a).α x)) ≤ Real.exp (((m : ℝ) + 1) * C +
        (-(B x + ((m : ℝ) + 1) * U.α x) + (U.slice a).α x)) := by
      apply Real.exp_le_exp.2
      nlinarith [mul_le_mul_of_nonneg_left h_step_37224 (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)]
    rw [Real.exp_add, Real.exp_add] at aux_sym_4200
    calc _ ≤ ‖F x‖ ^ 2 * (Real.exp (((m : ℝ) + 1) * C) *
          (Real.exp (-(B x + ((m : ℝ) + 1) * U.α x)) * Real.exp ((U.slice a).α x))) :=
        mul_le_mul_of_nonneg_left aux_sym_4200 (by positivity)
      _ = _ := by ring
  · rw [aux_eq_lem_3022 _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h_step_42243

theorem aux_lem_17727 (ext : AuxNs447) (U : aux_sym_2191 X (n + 1)) (hU : U.mvpolyEvalDef_9) (a : AuxStruct22 (n + 1))
    (ha : (U.slice a).Δ ≠ 0) {r : ℕ} (W : Fin r → X → ℂ) (h_step_52881 : ∀ i, U.AuxNs3221 (W i))
    {B : X → ℝ} (hW : ∀ x ∈ U.Ω, 0 < aux_sym_273 W x ∧ B x = Real.log (aux_sym_273 W x)) (m : ℕ)
    (hm : 1 ≤ m)
    {f : X → ℂ} (hf : f ∈ (U.slice a).aux_decl_76 (B + (m : ℝ) • (U.slice a).α)) :
    ∃ F ∈ U.aux_decl_76 (B + ((m + 1 : ℕ) : ℝ) • U.α), (U.slice a).Ω.indicator F = f := by
  obtain ⟨C, hC⟩ := ext n
  have hf' : f ∈ (U.slice a).aux_decl_58 ((U.slice a).aux_decl_192 W 1 m) := by
    rw [eq_of_ennreal_nnreal_lem_5 (U.slice a)
      (w' := fun x => ENNReal.ofReal (Real.exp (-(B + (m : ℝ) • (U.slice a).α) x)))
      (fun x hx => ennreal_eq_of_complex_lem _ W B m x (hW x hx.1).1 (hW x hx.1).2)]
    exact hf
  obtain ⟨F, hF, h_step_12015, -⟩ := hC X U a (Fin r) W 1 m hU ha (fun i => (h_step_52881 i).1)
    zero_le_one hm f hf'
  refine ⟨F, ?_, ?_⟩
  · rw [eq_of_ennreal_nnreal_lem_5 U
      (w' := fun x => ENNReal.ofReal (Real.exp (-(B + ((m + 1 : ℕ) : ℝ) • U.α) x)))
      (fun x hx => ennreal_eq_of_complex_lem _ W B (m + 1) x (hW x hx).1 (hW x hx).2)] at hF
    exact hF
  · funext x
    by_cases hx : x ∈ (U.slice a).Ω
    · rw [Set.indicator_of_mem hx, h_step_12015 hx]
    · rw [Set.indicator_of_notMem hx, hf.2.1 x hx]

theorem mvpoly_eval_eq_of_complex_lem_5 {σ : Type} {P : MvPolynomial σ ℂ} {e : ℕ} (hP : P.IsHomogeneous e)
    (t : ℂ) (u : σ → ℂ) : MvPolynomial.eval (t • u) P = t ^ e * MvPolynomial.eval u P := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [hP.degree_eq_sum_deg_support hd]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  ring

theorem mvpoly_eval_ne_zero_of_complex_lem_12 (l : AuxNs263) (k : ℕ) (Q : MvPolynomial (Fin k) ℂ) (hQ : Q ≠ 0) :
    ∀ᵐ a : AuxStruct22 k, MvPolynomial.eval a Q ≠ 0 := by
  let T : aux_sym_2191 (AuxStruct22 k) k := ⟨Set.univ, id, 1⟩
  have hcov : IsCoveringMapOn (T.Ω.domRestrict T.p) {ξ | MvPolynomial.eval ξ T.Δ ≠ 0} := by
    have h : T.Ω.domRestrict T.p = Homeomorph.Set.univ (AuxStruct22 k) := by
      funext x
      rfl
    rw [h]
    exact (Homeomorph.Set.univ (AuxStruct22 k)).isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn
      (fun x _ => (Set.finite_singleton x).preimage (Homeomorph.injective _).injOn)
      (Homeomorph.isLocalHomeomorph _).isLocalHomeomorphOn
  have hT : T.mvpolyEvalDef_9 := ⟨one_ne_zero, fun x _ => by simp [T], hcov,
    fun ξ => (Set.finite_singleton ξ).subset fun x hx => hx.2⟩
  have h_step_52819 : T.aux_sym_8435 fun a => MvPolynomial.eval a Q := ((l.aux_sym_11016 k _ T hT).1 Q).1
  have aux_sym_8036 : ∃ x ∈ T.Ω, MvPolynomial.eval x Q ≠ 0 := by
    by_contra h
    simp only [not_exists, not_and, not_not] at h
    exact hQ (MvPolynomial.funext fun x => by simpa using h x trivial)
  have := ((l.aux_sym_8886 k _ T hT).2.2.2.2.2.2.1 isPreconnected_univ _ h_step_52819 aux_sym_8036).2
  rw [MeasureTheory.ae_iff]
  convert this using 2
  ext a
  simp [T]

def wt {k : ℕ} (a : AuxStruct22 (k + 1)) : Option (Fin (k + 1)) → ℂ :=
  fun v => Option.elim v (-a 0) fun j => if j = 0 then 1 else -a j

def mvpolyComplexOptionDef_2 {k : ℕ} : Option (Fin (k + 1)) → MvPolynomial (Fin (k + 1)) ℂ :=
  fun v => Option.elim v (-MvPolynomial.X 0) fun j => if j = 0 then 1 else -MvPolynomial.X j

theorem mvpoly_eval_eq_of_option_lem {k : ℕ} (a : AuxStruct22 (k + 1)) (v : Option (Fin (k + 1))) :
    MvPolynomial.eval a (mvpolyComplexOptionDef_2 v) = wt a v := by
  cases v with
  | none => simp [mvpolyComplexOptionDef_2, wt]
  | some j => by_cases hj : j = 0 <;> simp [mvpolyComplexOptionDef_2, wt, hj]

theorem mvpoly_aeval_eq_of_complex_lem_12 {k : ℕ} (P : MvPolynomial (Option (Fin (k + 1))) ℂ) (a : AuxStruct22 (k + 1)) :
    MvPolynomial.eval a (MvPolynomial.aeval mvpolyComplexOptionDef_2 P) = MvPolynomial.eval (wt a) P := by
  induction P using MvPolynomial.induction_on <;> simp_all [mvpoly_eval_eq_of_option_lem]

theorem mvpoly_aeval_ne_zero_of_complex_lem_5 {k : ℕ} {P : MvPolynomial (Option (Fin (k + 1))) ℂ} {e : ℕ}
    (hP : P.IsHomogeneous e) (hP0 : P ≠ 0) : MvPolynomial.aeval mvpolyComplexOptionDef_2 P ≠ 0 := by
  intro hQ
  have hz : ∀ a, MvPolynomial.eval (wt a) P = 0 := fun a => by
    rw [← mvpoly_aeval_eq_of_complex_lem_12, hQ, map_zero]
  apply hP0
  have h2 : MvPolynomial.X (some 0) * P = 0 := MvPolynomial.funext fun v => by
    simp only [map_mul, MvPolynomial.eval_X, map_zero]
    by_cases ht : v (some 0) = 0
    · simp [ht]
    · let a : AuxStruct22 (k + 1) := fun j =>
        if j = 0 then -(v none) / v (some 0) else -(v (some j)) / v (some 0)
      have aux_sym_6589 : v = v (some 0) • wt a := by
        funext w
        cases w with
        | none =>
          simp only [wt, a, Option.elim_none, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
          field_simp
        | some j =>
          by_cases hj : j = 0
          · subst hj
            simp [wt]
          · simp only [wt, a, Option.elim_some, hj, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
            field_simp
      have : MvPolynomial.eval v P = 0 := by
        rw [aux_sym_6589, mvpoly_eval_eq_of_complex_lem_5 hP, hz, mul_zero]
      rw [this, mul_zero]
  exact (mul_eq_zero.1 h2).resolve_left (MvPolynomial.X_ne_zero _)

def aux_sym_5425 (U : aux_sym_2191 X (n + 1)) : Option (Fin (n + 1)) → X → ℂ :=
  fun v => Option.elim v 1 fun j x => U.p x j

theorem of_option_lem_28 (l : AuxNs263) (U : aux_sym_2191 X (n + 1)) (hU : U.mvpolyEvalDef_9) (i : Option (Fin (n + 1))) :
    U.aux_sym_8435 (aux_sym_5425 U i) := by
  cases i with
  | none => exact of_complex_lem_225 U 1
  | some j => exact aux_lem_27270 l U hU j

omit [TopologicalSpace X] in
theorem norm_le_of_option_lem (U : aux_sym_2191 X (n + 1)) (i : Option (Fin (n + 1))) (x : X) :
    ‖aux_sym_5425 U i x‖ ^ 2 ≤ 1 + aux_sym_1914 (U.p x) := by
  cases i with
  | none => simp [aux_sym_5425, aux_sym_7220 (U.p x)]
  | some j => simp only [aux_sym_5425, Option.elim_some]; linarith [norm_le_of_complex_lem_101 (U.p x) j]

omit [TopologicalSpace X] in
theorem sum_lem_50 (U : aux_sym_2191 X (n + 1)) (a : AuxStruct22 (n + 1)) :
    (∑ i, wt a i • aux_sym_5425 U i) = U.aux_sym_198 a := by
  funext x
  simp [Finset.sum_apply, Fintype.sum_option, Fin.sum_univ_succ, aux_sym_5425, wt, aux_sym_2191.aux_sym_198,
    Fin.succ_ne_zero]
  ring

omit [TopologicalSpace X] in
theorem aux_eq_zero_lem_1166 (U : aux_sym_2191 X (n + 1)) (a : AuxStruct22 (n + 1)) {x : X} (hx : x ∈ (U.slice a).Ω) :
    U.aux_sym_198 a x = 0 :=
  sub_eq_zero.2 hx.2

end AuxNs2519

theorem AuxNs2519 : auxDef_7261 := by
  intro l ext sat div aux_sym_10448 aux_sym_10745 n X _ U B m hU hB hm
  have hBf : U.AuxNs670 B := hB
  obtain ⟨r, W, h_step_52881, hW⟩ := hB
  have t1 := AuxNs2519.aux_lem_2428 l U hU hBf ((m + 1 : ℕ) : ℝ)
  have t0 := AuxNs2519.aux_lem_2428 l U hU hBf (m : ℝ)
  have h_step_10328 := (l.fld_1041 (n + 1) X U hU).2
  have : FiniteDimensional ℂ (Submodule.span ℂ (U.aux_decl_76 (B + ((m + 1 : ℕ) : ℝ) • U.α))) :=
    (h_step_10328 _ t1).1
  have : FiniteDimensional ℂ (Submodule.span ℂ (U.aux_decl_76 (B + (m : ℝ) • U.α))) := (h_step_10328 _ t0).1
  obtain ⟨χ, hχ, h_step_33019⟩ := aux_sym_10745 n X U (B + ((m + 1 : ℕ) : ℝ) • U.α) hU t1
  have aux_sym_5024 : ∀ k : ℕ,
      B + ((m + (k + 1) : ℕ) : ℝ) • U.α = (B + ((m + k : ℕ) : ℝ) • U.α) + U.α := by
    intro k
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  have aux_sym_4982 : ∀ k : ℕ, U.AuxNs627 (B + ((m + k : ℕ) : ℝ) • U.α) := fun k =>
    AuxNs2519.aux_lem_2428 l U hU hBf _
  obtain ⟨P, e, hP0, h_step_35345, h_step_5868⟩ := sat (X → ℂ) (Option (Fin (n + 1))) (AuxNs2519.aux_sym_5425 U)
    (AuxNs2519.complexDef_663 U) (Submodule.span ℂ (U.aux_decl_379 χ))
    (fun k => Submodule.span ℂ (U.aux_decl_76 (B + ((m + k : ℕ) : ℝ) • U.α)))
    (fun i g hg => ⟨AuxNs2519.aux_sym_8660 U (AuxNs2519.of_option_lem_28 l U hU i) hg.1,
      fun x hx => by simp [hg.2 x hx]⟩)
    (fun k i g hg => by
      have hg' := (AuxNs2519.submodule_complex_iff_lem_2 l U hU (aux_sym_4982 k) g).1 hg
      refine (AuxNs2519.submodule_complex_iff_lem_2 l U hU (aux_sym_4982 (k + 1)) _).2 ?_
      rw [aux_sym_5024 k]
      exact AuxNs2519.mem_of_complex_norm_lem U (AuxNs2519.of_option_lem_28 l U hU i)
        (fun x _ => AuxNs2519.norm_le_of_option_lem U i x) hg')
    (fun k g hg hi => by
      refine (AuxNs2519.submodule_complex_iff_lem_2 l U hU (aux_sym_4982 k) g).2 ?_
      have hi' : ∀ i,
          AuxNs2519.aux_sym_5425 U i * g ∈ U.aux_decl_76 ((B + ((m + k : ℕ) : ℝ) • U.α) + U.α) :=
        fun i => by
          rw [← aux_sym_5024 k]
          exact (AuxNs2519.submodule_complex_iff_lem_2 l U hU (aux_sym_4982 (k + 1)) _).1 (hi i)
      have h1 := hi' none
      simp only [AuxNs2519.aux_sym_5425, Option.elim_none, one_mul] at h1
      exact AuxNs2519.mem_of_complex_lem_181 l U hU (aux_sym_4982 k) hg.1 hg.2 h1 (fun j => hi' (some j)))
    (Submodule.span_le.2 fun f hf => ⟨hf.1, hf.2.1⟩)
    (Module.Finite.iff_fg.1 (h_step_10328 χ hχ).2.1)
  let b := Module.finBasis ℂ (Submodule.span ℂ (U.aux_decl_76 (B + ((m + 1 : ℕ) : ℝ) • U.α)))
  have h_step_30154 : ∀ j, (b j : X → ℂ) ∈ U.aux_decl_76 (B + ((m + 1 : ℕ) : ℝ) • U.α) := fun j =>
    (AuxNs2519.submodule_complex_iff_lem_2 l U hU t1 _).1 (b j).2
  have h_step_19378 : ∀ᵐ a : AuxStruct22 (n + 1), ∀ j,
      (U.slice a).aux_sym_127 (fun x => ‖(b j : X → ℂ) x‖ₑ ^ 2 *
      ENNReal.ofReal (Real.exp (-(B + ((m + 1 : ℕ) : ℝ) • U.α) x)) *
        ENNReal.ofReal (1 + aux_sym_1914 ((U.slice a).p x))) < ⊤ := by
    refine ae_all_iff.2 fun j => aux_sym_10448 n X U _ hU ?_ (h_step_30154 j).2.2
    exact (ENNReal.continuous_ofReal.comp_continuousOn (AuxNs2519.continuous_norm_of_complex_lem l U hU
      (h_step_30154 j).1 (AuxNs2519.continuous_lem_30 l U hU t1))).congr
      fun x _ => AuxNs2519.aux_sym_2987 _ _
  have h_step_30805 : ∀ᵐ a : AuxStruct22 (n + 1), MvPolynomial.eval (AuxNs2519.wt a) P ≠ 0 := by
    filter_upwards [AuxNs2519.mvpoly_eval_ne_zero_of_complex_lem_12 l (n + 1) _ (AuxNs2519.mvpoly_aeval_ne_zero_of_complex_lem_5 h_step_35345 hP0)]
      with a ha
    rwa [AuxNs2519.mvpoly_aeval_eq_of_complex_lem_12] at ha
  filter_upwards [(l.slice n X U hU).1, h_step_19378, h_step_30805] with a ha h_step_42243 hPa
  have h_step_16026 := (l.slice n X U hU).2 a ha
  have aux_sym_569 := AuxNs2519.aux_lem_2428 l (U.slice a) h_step_16026.1 (h_step_16026.2.2.2.2.1 B hBf) (m : ℝ)
  let r₀ : (X → ℂ) →ₗ[ℂ] (X → ℂ) :=
    { toFun := fun f => (U.slice a).Ω.indicator f
      map_add' := fun f g => by
        funext x
        by_cases hx : x ∈ (U.slice a).Ω <;> simp [hx]
      map_smul' := fun c f => by
        funext x
        by_cases hx : x ∈ (U.slice a).Ω <;> simp [hx] }
  let r' := r₀.comp (Submodule.span ℂ (U.aux_decl_76 (B + ((m + 1 : ℕ) : ℝ) • U.α))).subtype
  have hrange : LinearMap.range r' =
      Submodule.span ℂ ((U.slice a).aux_decl_76 (B + (m : ℝ) • (U.slice a).α)) := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      show r₀ (v : X → ℂ) ∈ _
      rw [← b.sum_repr v, Submodule.coe_sum, map_sum]
      refine Submodule.sum_mem _ fun j _ => ?_
      rw [Submodule.coe_smul, map_smul]
      refine Submodule.smul_mem _ _ ((AuxNs2519.submodule_complex_iff_lem_2 l _ h_step_16026.1 aux_sym_569 _).2 ?_)
      exact AuxNs2519.indicator_mem_of_complex_norm_lem l U hU a ha m (h_step_30154 j) (h_step_42243 j)
    · intro f hf
      obtain ⟨F, hF, hFf⟩ := AuxNs2519.aux_lem_17727 ext U hU a ha W h_step_52881 hW m hm
        ((AuxNs2519.submodule_complex_iff_lem_2 l _ h_step_16026.1 aux_sym_569 f).1 hf)
      exact ⟨⟨F, (AuxNs2519.submodule_complex_iff_lem_2 l U hU t1 F).2 hF⟩, hFf⟩
  have aux_sym_3145 : B + ((m + 1 : ℕ) : ℝ) • U.α = (B + (m : ℝ) • U.α) + U.α := by
    funext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast
    ring
  let μ₀ := LinearMap.mulLeft ℂ (U.aux_sym_198 a)
  have h_step_48129 : ∀ g : Submodule.span ℂ (U.aux_decl_76 (B + (m : ℝ) • U.α)),
      (μ₀.comp (Submodule.span ℂ (U.aux_decl_76 (B + (m : ℝ) • U.α))).subtype) g ∈
        Submodule.span ℂ (U.aux_decl_76 (B + ((m + 1 : ℕ) : ℝ) • U.α)) := by
    intro g
    have hg := (AuxNs2519.submodule_complex_iff_lem_2 l U hU t0 g).1 g.2
    show U.aux_sym_198 a * (g : X → ℂ) ∈ _
    rw [← AuxNs2519.sum_lem_50 U a, Finset.sum_mul]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [smul_mul_assoc]
    refine Submodule.smul_mem _ _ ((AuxNs2519.submodule_complex_iff_lem_2 l U hU t1 _).2 ?_)
    rw [aux_sym_3145]
    exact AuxNs2519.mem_of_complex_norm_lem U (AuxNs2519.of_option_lem_28 l U hU i)
      (fun x _ => AuxNs2519.norm_le_of_option_lem U i x) hg
  let μ := (μ₀.comp (Submodule.span ℂ (U.aux_decl_76 (B + (m : ℝ) • U.α))).subtype).codRestrict
    (Submodule.span ℂ (U.aux_decl_76 (B + ((m + 1 : ℕ) : ℝ) • U.α))) h_step_48129
  have hinj : Function.Injective μ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro g hg
    have hg' : U.aux_sym_198 a * (g : X → ℂ) = 0 := congrArg Subtype.val hg
    have hgm := (AuxNs2519.submodule_complex_iff_lem_2 l U hU t0 g).1 g.2
    have h0 := (div n X U a g hU hgm.1).1 (fun x _ => by simpa using congrFun hg' x)
    apply Subtype.ext
    funext x
    show (g : X → ℂ) x = 0
    by_cases hx : x ∈ U.Ω
    · exact h0 x hx
    · exact hgm.2.1 x hx
  have aux_sym_5181 : LinearMap.range μ = LinearMap.ker r' := by
    apply le_antisymm
    · rintro _ ⟨g, rfl⟩
      rw [LinearMap.mem_ker]
      show (U.slice a).Ω.indicator (U.aux_sym_198 a * (g : X → ℂ)) = 0
      funext x
      by_cases hx : x ∈ (U.slice a).Ω
      · rw [Set.indicator_of_mem hx, Pi.mul_apply, AuxNs2519.aux_eq_zero_lem_1166 U a hx, zero_mul]
        rfl
      · rw [Set.indicator_of_notMem hx]
        rfl
    · intro F hF
      rw [LinearMap.mem_ker] at hF
      have h_step_6425 := (AuxNs2519.submodule_complex_iff_lem_2 l U hU t1 F).1 F.2
      have hF0 : ∀ x ∈ (U.slice a).Ω, (F : X → ℂ) x = 0 := fun x hx => by
        have := congrFun hF x
        rwa [show r' F = (U.slice a).Ω.indicator (F : X → ℂ) from rfl,
          Set.indicator_of_mem hx] at this
      obtain ⟨g, hg, aux_sym_3576⟩ := (div n X U a F hU h_step_6425.1).2.1 hF0
      have hg' : U.aux_sym_8435 (U.Ω.indicator g) :=
        AuxNs2519.aux_lem_27348 U (fun x hx => (Set.indicator_of_mem hx g).symm) hg
      have h_step_47360 : U.aux_sym_198 a * U.Ω.indicator g = (F : X → ℂ) := by
        funext x
        by_cases hx : x ∈ U.Ω
        · rw [Pi.mul_apply, Set.indicator_of_mem hx]
          exact (aux_sym_3576 x hx).symm
        · rw [Pi.mul_apply, Set.indicator_of_notMem hx, mul_zero]
          exact (h_step_6425.2.1 x hx).symm
      have h_step_2494 : U.Ω.indicator g ∈ U.aux_decl_379 χ :=
        h_step_33019 a _ hg' (fun x hx => Set.indicator_of_notMem hx g) (by rw [h_step_47360]; exact h_step_6425)
      have hg0 := h_step_5868 (AuxNs2519.wt a) hPa _ (Submodule.subset_span h_step_2494)
        (by rw [AuxNs2519.sum_lem_50, h_step_47360]; exact F.2)
      refine ⟨⟨U.Ω.indicator g, hg0⟩, ?_⟩
      apply Subtype.ext
      exact h_step_47360
  have hrn := LinearMap.finrank_range_add_finrank_ker r'
  rw [hrange, ← aux_sym_5181, LinearMap.finrank_range_of_inj hinj] at hrn
  simp only [dim]
  omega


end aux_sym_5167.aux_sym_7962.AuxNs20
