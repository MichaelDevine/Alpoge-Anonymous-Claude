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

namespace AuxNs1210

def aux_sym_43 {m : ℕ} (d : Fin m → ℝ) (ξ : AuxStruct22 m) : AuxStruct22 m := fun i => (d i : ℂ) * ξ i

lemma aux_sym_1106 {m : ℕ} {d : Fin m → ℝ} (hd : ∀ i, d i ≠ 0) (ξ : AuxStruct22 m) :
    aux_sym_43 d⁻¹ (aux_sym_43 d ξ) = ξ := by
  funext i; simp [aux_sym_43, hd i]

lemma aux_sym_5628 {m : ℕ} {d : Fin m → ℝ} (hd : ∀ i, d i ≠ 0) (ξ : AuxStruct22 m) :
    aux_sym_43 d (aux_sym_43 d⁻¹ ξ) = ξ := by
  funext i; simp [aux_sym_43, hd i]

lemma complex_deriv_lem_6 {m : ℕ} (d : Fin m → ℝ) : Differentiable ℂ (aux_sym_43 d) :=
  differentiable_pi.2 fun i => (differentiable_const _).mul (differentiable_apply i)

def linearMapDef_44 {m : ℕ} (d : Fin m → ℝ) : AuxStruct22 m →ₗ[ℝ] AuxStruct22 m :=
  LinearMap.pi fun i => (d i • LinearMap.id).comp (LinearMap.proj i)

lemma aux_eq_lem_12857 {m : ℕ} (d : Fin m → ℝ) (ξ : AuxStruct22 m) : linearMapDef_44 d ξ = aux_sym_43 d ξ := by
  funext i; simp [linearMapDef_44, aux_sym_43, Complex.real_smul]

def auxDef_12700 {m : ℕ} (d : Fin m → ℝ) (hd : ∀ i, d i ≠ 0) : AuxStruct22 m ≃ₜ AuxStruct22 m where
  toFun := aux_sym_43 d
  invFun := aux_sym_43 d⁻¹
  left_inv := aux_sym_1106 hd
  right_inv := aux_sym_5628 hd
  continuous_toFun := (complex_deriv_lem_6 d).continuous
  continuous_invFun := (complex_deriv_lem_6 d⁻¹).continuous

def aux_decl_305 {X : Type} {m : ℕ} (U : aux_sym_2191 X m) (d : Fin m → ℝ) : aux_sym_2191 X m :=
  ⟨U.Ω, fun x => aux_sym_43 d (U.p x),
    MvPolynomial.aeval (fun i => MvPolynomial.C ((d i)⁻¹ : ℂ) * MvPolynomial.X i) U.Δ⟩

def aux_sym_4684 (n : ℕ) (δ : ℝ) : Fin (n + 1) → ℝ := Fin.cons 1 fun _ => δ

lemma aux_ne_zero_lem_770 {n : ℕ} {δ : ℝ} (hδ : δ ≠ 0) (i : Fin (n + 1)) : aux_sym_4684 n δ i ≠ 0 := by
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [aux_sym_4684, hδ]

lemma mvpoly_aeval_of_complex_lem_7 {k m : ℕ} (g : Fin k → MvPolynomial (Fin m) ℂ) (P : MvPolynomial (Fin k) ℂ)
    (ξ : AuxStruct22 m) : MvPolynomial.eval ξ (MvPolynomial.aeval g P) =
      MvPolynomial.eval (fun j => MvPolynomial.eval ξ (g j)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, MvPolynomial.aeval_X, hp, MvPolynomial.eval_X]

lemma mvpoly_eval_eq_lem_46 {X : Type} {m : ℕ} (U : aux_sym_2191 X m) (d : Fin m → ℝ) (ξ : AuxStruct22 m) :
    MvPolynomial.eval ξ (aux_decl_305 U d).Δ = MvPolynomial.eval (aux_sym_43 d⁻¹ ξ) U.Δ := by
  rw [aux_decl_305, mvpoly_aeval_of_complex_lem_7]
  refine congrArg (fun v => MvPolynomial.eval v U.Δ) ?_
  funext i
  simp [aux_sym_43]

lemma aux_eq_lem_9327 {X : Type} {m : ℕ} (U : aux_sym_2191 X m) {d : Fin m → ℝ}
    (hd : ∀ i, d i ≠ 0) (ξ : AuxStruct22 m) : (aux_decl_305 U d).aux_sym_124 ξ = U.aux_sym_124 (aux_sym_43 d⁻¹ ξ) := by
  ext x
  simp only [aux_sym_2191.aux_sym_124, aux_decl_305, mem_inter_iff, mem_preimage, mem_singleton_iff]
  constructor
  · rintro ⟨hx, h⟩
    refine ⟨hx, ?_⟩
    rw [← h, aux_sym_1106 hd]
  · rintro ⟨hx, h⟩
    refine ⟨hx, ?_⟩
    rw [h, aux_sym_5628 hd]

lemma aux_lem_13628 {X : Type} [TopologicalSpace X] {m : ℕ} (U : aux_sym_2191 X m) {d : Fin m → ℝ}
    (hd : ∀ i, d i ≠ 0) (hU : U.mvpolyEvalDef_9) : (aux_decl_305 U d).mvpolyEvalDef_9 := by
  obtain ⟨h0, h1, h2, h3⟩ := hU
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    apply h0
    apply MvPolynomial.funext
    intro η
    have := congrArg (MvPolynomial.eval (aux_sym_43 d η)) h
    rw [mvpoly_eval_eq_lem_46, aux_sym_1106 hd] at this
    simpa using this
  · intro x hx
    show MvPolynomial.eval (aux_sym_43 d (U.p x)) (aux_decl_305 U d).Δ ≠ 0
    rw [mvpoly_eval_eq_lem_46, aux_sym_1106 hd]
    exact h1 x hx
  · have := h2.homeomorph_comp (auxDef_12700 d hd)
    have hs : {ξ | MvPolynomial.eval ξ (aux_decl_305 U d).Δ ≠ 0} =
        (auxDef_12700 d hd).symm ⁻¹' {ξ | MvPolynomial.eval ξ U.Δ ≠ 0} := by
      ext ξ
      simp only [Set.mem_ofPred_eq, mem_preimage, mvpoly_eval_eq_lem_46]
      rfl
    rw [hs]
    exact this
  · intro ξ
    rw [aux_eq_lem_9327 U hd]
    exact h3 _

lemma aux_sym_10722 {X : Type} {n : ℕ} (U : aux_sym_2191 X (n + 1)) (t : ℂ) (δ : ℝ) :
    ((aux_decl_305 U (aux_sym_4684 n δ)).slice (Pi.single 0 t)).Ω = (U.slice (Pi.single 0 t)).Ω := by
  ext x
  simp [aux_sym_2191.slice, aux_decl_305, aux_sym_43, aux_sym_4684, Fin.succ_ne_zero]

lemma of_complex_lem_138 {X : Type} {n : ℕ} (U : aux_sym_2191 X (n + 1)) (t : ℂ) (δ : ℝ) (x : X) :
    ((aux_decl_305 U (aux_sym_4684 n δ)).slice (Pi.single 0 t)).p x =
      aux_sym_43 (fun _ => δ) ((U.slice (Pi.single 0 t)).p x) := by
  funext i
  simp [aux_sym_2191.slice, aux_decl_305, aux_sym_43, aux_sym_4684, Fin.tail]

lemma mvpoly_eval_lem_22 {X : Type} {n : ℕ} (V : aux_sym_2191 X (n + 1)) (a : AuxStruct22 (n + 1)) (η : AuxStruct22 n) :
    MvPolynomial.eval η (V.slice a).Δ =
      MvPolynomial.eval (Fin.cons (a 0 + ∑ i : Fin n, a i.succ * η i) η) V.Δ := by
  simp only [aux_sym_2191.slice]
  rw [mvpoly_aeval_of_complex_lem_7]
  refine congrArg (fun v => MvPolynomial.eval v V.Δ) ?_
  funext j
  refine Fin.cases ?_ (fun i => ?_) j <;> simp

lemma aux_ne_zero_lem_1010 {X : Type} {n : ℕ} (U : aux_sym_2191 X (n + 1)) (t : ℂ) {δ : ℝ} (hδ : δ ≠ 0)
    (h : (U.slice (Pi.single 0 t)).Δ ≠ 0) : ((aux_decl_305 U (aux_sym_4684 n δ)).slice (Pi.single 0 t)).Δ ≠ 0 := by
  intro h0
  apply h
  apply MvPolynomial.funext
  intro η
  have := congrArg (MvPolynomial.eval (aux_sym_43 (fun _ => δ) η)) h0
  rw [mvpoly_eval_lem_22, mvpoly_eval_eq_lem_46] at this
  rw [mvpoly_eval_lem_22]
  simp only [map_zero] at this ⊢
  convert this using 3
  funext j
  refine Fin.cases ?_ (fun i => ?_) j
  · simp [aux_sym_43, aux_sym_4684, Fin.succ_ne_zero]
  · simp [aux_sym_43, aux_sym_4684, hδ]

lemma det_linear_map_eq_lem_4 {m : ℕ} (d : Fin m → ℝ) : LinearMap.det (linearMapDef_44 d) = ∏ i, d i ^ 2 := by
  unfold linearMapDef_44
  rw [LinearMap.det_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [LinearMap.det_smul, LinearMap.det_id, Complex.finrank_real_complex, mul_one]

lemma of_complex_lem_867 {X : Type} [TopologicalSpace X] {m : ℕ} (V W : aux_sym_2191 X m) {d : Fin m → ℝ}
    (hd : ∀ i, d i ≠ 0) (h_step_54887 : W.Ω = V.Ω) (hp : ∀ x, W.p x = aux_sym_43 d (V.p x)) {f : X → ℂ}
    (hf : V.aux_sym_8435 f) : W.aux_sym_8435 f := by
  intro O σ ⟨hO, h_step_34771, hσ⟩
  have hS : V.auxDef_2664 (aux_sym_43 d ⁻¹' O) (σ ∘ aux_sym_43 d) := by
    refine ⟨hO.preimage (complex_deriv_lem_6 d).continuous,
      h_step_34771.comp (complex_deriv_lem_6 d).continuous.continuousOn (fun η hη => hη), fun η hη => ?_⟩
    obtain ⟨h1, h2⟩ := hσ _ hη
    refine ⟨h_step_54887 ▸ h1, ?_⟩
    rw [hp] at h2
    have h3 := congrArg (aux_sym_43 d⁻¹) h2
    simpa [Function.comp, aux_sym_1106 hd] using h3
  have h := (hf _ _ hS).comp (complex_deriv_lem_6 d⁻¹).differentiableOn
    (fun ξ hξ => by simpa [Set.mem_preimage, aux_sym_5628 hd] using hξ)
  refine h.congr fun ξ _ => ?_
  simp [Function.comp, aux_sym_5628 hd]

lemma det_linear_map_eq_of_nnreal_lem {X : Type} {m : ℕ} (V W : aux_sym_2191 X m) {d : Fin m → ℝ}
    (hd : ∀ i, d i ≠ 0) (h_step_54887 : W.Ω = V.Ω) (hp : ∀ x, W.p x = aux_sym_43 d (V.p x)) (g : X → ℝ≥0∞) :
    W.aux_sym_127 g = ENNReal.ofReal |(LinearMap.det (linearMapDef_44 d⁻¹))⁻¹| * V.aux_sym_127 g := by
  have h_step_23817 : ∀ ξ, W.aux_sym_124 ξ = V.aux_sym_124 (aux_sym_43 d⁻¹ ξ) := by
    intro ξ; ext x
    simp only [aux_sym_2191.aux_sym_124, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff, h_step_54887, hp]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [← h2, aux_sym_1106 hd]⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h2, aux_sym_5628 hd]⟩
  have hd' : ∀ i, (d⁻¹) i ≠ 0 := fun i => by simp [hd i]
  have aux_sym_6395 : LinearMap.det (linearMapDef_44 d⁻¹) ≠ 0 := by
    rw [det_linear_map_eq_lem_4]
    exact Finset.prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hd' i)
  set Φ : AuxStruct22 m → ℝ≥0∞ := fun η => ∑' x : V.aux_sym_124 η, g x with hΦ
  have h1 : W.aux_sym_127 g = ∫⁻ ξ, Φ (aux_sym_43 d⁻¹ ξ) := by
    unfold aux_sym_2191.aux_sym_127; congr 1; funext ξ; rw [h_step_23817 ξ]
  have h2 : ∫⁻ ξ, Φ (aux_sym_43 d⁻¹ ξ) =
      ∫⁻ η, Φ η ∂(Measure.map (auxDef_12700 d⁻¹ hd').toMeasurableEquiv volume) :=
    (lintegral_map_equiv Φ (auxDef_12700 d⁻¹ hd').toMeasurableEquiv).symm
  have h3 : Measure.map (auxDef_12700 d⁻¹ hd').toMeasurableEquiv (volume : Measure (AuxStruct22 m)) =
      Measure.map (linearMapDef_44 d⁻¹) volume := by
    congr 1
  rw [h1, h2, h3, Measure.map_linearMap_addHaar_eq_smul_addHaar _ aux_sym_6395, lintegral_smul_measure,
    smul_eq_mul]
  rfl

lemma det_linear_map_eq_lem_5 (n : ℕ) (δ : ℝ) :
    LinearMap.det (linearMapDef_44 (aux_sym_4684 n δ)⁻¹) = LinearMap.det (linearMapDef_44 (fun _ : Fin n => δ)⁻¹) := by
  rw [det_linear_map_eq_lem_4, det_linear_map_eq_lem_4, Fin.prod_univ_succ]
  simp [aux_sym_4684]

variable {X : Type} [TopologicalSpace X] {m : ℕ}

lemma filter_le_of_tendsto_nhds_lem (l : AuxNs263) {U : aux_sym_2191 X m} (hU : U.mvpolyEvalDef_9) (h : ℕ → X → ℝ≥0∞)
    (hc : ∀ j, ContinuousOn (h j) U.Ω) (H : X → ℝ≥0∞)
    (hH : ∀ x ∈ U.Ω, Tendsto (fun j => h j x) atTop (𝓝 (H x))) :
    U.aux_sym_127 H ≤ liminf (fun j => U.aux_sym_127 (h j)) atTop := by
  let _ : MeasurableSpace U.Ω := borel U.Ω
  have _ : BorelSpace U.Ω := ⟨rfl⟩
  obtain ⟨-, -, -, hμ⟩ := (l.mass m X U hU).1
  obtain ⟨μ, -, -, h_step_42243⟩ := hμ
  have hmeas : ∀ j, Measurable (U.Ω.domRestrict (h j)) := fun j => (hc j).domRestrict.measurable
  have h_step_51771 : U.Ω.domRestrict H = fun x => liminf (fun j => h j x.1) atTop := by
    funext x; exact ((hH x.1 x.2).liminf_eq).symm
  have h_step_22721 : Measurable (U.Ω.domRestrict H) := by
    rw [h_step_51771]; exact Measurable.liminf hmeas
  rw [(h_step_42243 H h_step_22721).2]
  have hj : ∀ j, U.aux_sym_127 (h j) = ∫⁻ x, h j x.1 ∂μ := fun j => (h_step_42243 _ (hmeas j)).2
  simp_rw [hj]
  have h_step_55675 : (fun x : U.Ω => H x.1) = fun x => liminf (fun j => h j x.1) atTop := h_step_51771
  rw [h_step_55675]
  exact lintegral_liminf_le' fun j => (hmeas j).aemeasurable

lemma eq_zero_of_complex_continuous_lem (l : AuxNs263) {U : aux_sym_2191 X m} (hU : U.mvpolyEvalDef_9) (G : X → ℂ) (w : X → ℝ)
    (hG : ContinuousOn G U.Ω) (hw : ContinuousOn w U.Ω) (hw0 : ∀ x ∈ U.Ω, 0 < w x)
    (h : U.aux_sym_127 (fun x => ENNReal.ofReal (‖G x‖ ^ 2 * w x)) = 0) : ∀ x ∈ U.Ω, G x = 0 := by
  intro x hx
  let _ : MeasurableSpace U.Ω := borel U.Ω
  have _ : BorelSpace U.Ω := ⟨rfl⟩
  obtain ⟨-, -, -, hμ⟩ := (l.mass m X U hU).1
  obtain ⟨μ, -, hpos, h_step_42243⟩ := hμ
  have aux_sym_8786 : ContinuousOn (fun x => ENNReal.ofReal (‖G x‖ ^ 2 * w x)) U.Ω :=
    ENNReal.continuous_ofReal.comp_continuousOn ((hG.norm.pow 2).mul hw)
  have hcont := aux_sym_8786.domRestrict
  rw [(h_step_42243 _ hcont.measurable).2] at h
  have h0 := (lintegral_eq_zero_iff hcont.measurable).1 h
  have h1 := (Continuous.ae_eq_iff_eq μ hcont continuous_const).1 h0
  have hx0 : ENNReal.ofReal (‖G x‖ ^ 2 * w x) = 0 := congrFun h1 ⟨x, hx⟩
  rw [ENNReal.ofReal_eq_zero] at hx0
  have hw1 := hw0 x hx
  have : ‖G x‖ ^ 2 ≤ 0 := by nlinarith [sq_nonneg ‖G x‖]
  have : ‖G x‖ = 0 := by nlinarith [norm_nonneg (G x)]
  exact norm_eq_zero.1 this

lemma aux_sym_6856 {Y : Type} {k : ℕ} (V : aux_sym_2191 Y k) {g g' : Y → ℝ≥0∞} (h : ∀ x ∈ V.Ω, g x ≤ g' x) :
    V.aux_sym_127 g ≤ V.aux_sym_127 g' :=
  lintegral_mono fun _ => ENNReal.tsum_le_tsum fun x => h x.1 x.2.1

lemma aux_eq_lem_3022 {Y : Type} {k : ℕ} (V : aux_sym_2191 Y k) (a : ℝ≥0∞) (ha : a ≠ ⊤) (g : Y → ℝ≥0∞) :
    V.aux_sym_127 (fun x => a * g x) = a * V.aux_sym_127 g := by
  unfold aux_sym_2191.aux_sym_127
  simp_rw [ENNReal.tsum_mul_left]
  exact lintegral_const_mul' a _ ha

end AuxNs1210

namespace AuxNs1210

variable {X : Type} [TopologicalSpace X]

lemma aux_sym_8781 {m : ℕ} {d : Fin m → ℝ} (hd : ∀ i, d i ≠ 0) : LinearMap.det (linearMapDef_44 d) ≠ 0 := by
  have h : linearMapDef_44 d ∘ₗ linearMapDef_44 d⁻¹ = LinearMap.id :=
    LinearMap.ext fun ξ => by simp [aux_eq_lem_12857, aux_sym_5628 hd]
  intro h0
  have := congrArg LinearMap.det h
  rw [LinearMap.det_comp, h0, zero_mul, LinearMap.det_id] at this
  exact zero_ne_one this

lemma aux_sym_6697 {k : ℕ} (v : AuxStruct22 k) : 0 ≤ aux_sym_1914 v := Finset.sum_nonneg fun _ _ => by positivity

lemma aux_lem_12547 (l : AuxNs263) {k : ℕ} {U : aux_sym_2191 X k} (hU : U.mvpolyEvalDef_9) : U.AuxNs670 U.α := by
  refine ⟨k + 1, (Fin.cons (fun _ : X => (1 : ℂ)) (fun (i : Fin k) (x : X) => U.p x i) :
    Fin (k + 1) → X → ℂ), ?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa using (l.aux_sym_11016 k X U hU).1 (MvPolynomial.C 1)
    · simpa using (l.aux_sym_11016 k X U hU).1 (MvPolynomial.X j)
  · intro x _
    have h : aux_sym_5167.aux_sym_7962.aux_sym_273 (Fin.cons (fun _ : X => (1 : ℂ))
        (fun (i : Fin k) (x : X) => U.p x i) : Fin (k + 1) → X → ℂ) x = 1 + aux_sym_1914 (U.p x) := by
      simp [aux_sym_5167.aux_sym_7962.aux_sym_273, aux_sym_1914, Fin.sum_univ_succ]
    refine ⟨by rw [h]; linarith [aux_sym_6697 (U.p x)], by rw [h]; rfl⟩

def aux_sym_197 {n : ℕ} (δ : ℝ) (ξ : AuxStruct22 (n + 1)) : ℝ := ((1 + aux_sym_1914 (aux_sym_43 (aux_sym_4684 n δ) ξ)) ^ 2)⁻¹

lemma continuous_lem_100 (n : ℕ) (i : Fin (n + 1)) : Continuous fun δ : ℝ => aux_sym_4684 n δ i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [aux_sym_4684] using continuous_const
  · simpa [aux_sym_4684] using continuous_id'

lemma continuous_lem_138 (n : ℕ) : Continuous fun q : ℝ × AuxStruct22 (n + 1) => aux_sym_197 q.1 q.2 := by
  unfold aux_sym_197 aux_sym_1914 aux_sym_43
  refine Continuous.inv₀ ?_ (fun q => ?_)
  · refine (continuous_const.add (continuous_finsetSum _ fun i _ => ?_)).pow 2
    exact ((Complex.continuous_ofReal.comp ((continuous_lem_100 n i).comp continuous_fst)).mul
      ((continuous_apply i).comp continuous_snd)).norm.pow 2
  · positivity

lemma aux_eq_lem_9029 {n : ℕ} (ξ : AuxStruct22 (n + 1)) : aux_sym_197 0 ξ = ((1 + ‖ξ 0‖ ^ 2) ^ 2)⁻¹ := by
  unfold aux_sym_197 aux_sym_1914 aux_sym_43
  simp [Fin.sum_univ_succ, aux_sym_4684]

lemma aux_lem_1437 {n : ℕ} (ξ : AuxStruct22 (n + 1)) : aux_sym_197 1 ξ = ((1 + aux_sym_1914 ξ) ^ 2)⁻¹ := by
  have : aux_sym_43 (aux_sym_4684 n 1) ξ = ξ := by
    funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [aux_sym_43, aux_sym_4684]
  rw [aux_sym_197, this]

lemma aux_le_lem_6261 {n : ℕ} {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (ξ : AuxStruct22 (n + 1)) : aux_sym_197 1 ξ ≤ aux_sym_197 δ ξ := by
  rw [aux_lem_1437]; unfold aux_sym_197
  have hle : aux_sym_1914 (aux_sym_43 (aux_sym_4684 n δ) ξ) ≤ aux_sym_1914 ξ := by
    unfold aux_sym_1914 aux_sym_43
    refine Finset.sum_le_sum fun i _ => ?_
    have hdi : |aux_sym_4684 n δ i| ≤ 1 := by
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [aux_sym_4684]
      · simp [aux_sym_4684, abs_of_nonneg h0, h1]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    have := sq_nonneg ‖ξ i‖
    have h2 : |aux_sym_4684 n δ i| ^ 2 ≤ 1 := by nlinarith [abs_nonneg (aux_sym_4684 n δ i)]
    nlinarith
  have := aux_sym_6697 (aux_sym_43 (aux_sym_4684 n δ) ξ)
  apply inv_anti₀ (by positivity)
  exact pow_le_pow_left₀ (by positivity) (by linarith) 2

lemma aux_sym_6118 {n : ℕ} (δ : ℝ) (ξ : AuxStruct22 (n + 1)) : 0 < aux_sym_197 δ ξ := by
  unfold aux_sym_197; have := aux_sym_6697 (aux_sym_43 (aux_sym_4684 n δ) ξ)
  positivity

lemma ennreal_eq_of_complex_lem {Y : Type} {k : ℕ} (V : aux_sym_2191 Y k) {ι : Type} [Fintype ι] (g : ι → Y → ℂ) (m : ℕ)
    (x : Y) : V.aux_decl_192 g 0 m x = ENNReal.ofReal (((1 + aux_sym_1914 (V.p x)) ^ m)⁻¹) := by
  unfold aux_sym_2191.aux_decl_192
  have := aux_sym_6697 (V.p x)
  rw [neg_zero, ENNReal.rpow_zero, one_mul, ENNReal.ofReal_inv_of_pos (by positivity)]

lemma le_of_complex_lem {Y : Type} {k : ℕ} (V : aux_sym_2191 Y k) {ι : Type} [Fintype ι] (g : ι → Y → ℂ)
    (m : ℕ) (x : Y) : V.aux_decl_192 g 0 m x ≤ 1 := by
  rw [ennreal_eq_of_complex_lem]
  have := aux_sym_6697 (V.p x)
  exact ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith)))

lemma aux_sym_2987 (z : ℂ) (w : ℝ) :
    ‖z‖ₑ ^ 2 * ENNReal.ofReal w = ENNReal.ofReal (‖z‖ ^ 2 * w) := by
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

lemma exp_log_eq_lem_17 {a : ℝ} (ha : 0 < a) : Real.exp (-(2 * Real.log a)) = (a ^ 2)⁻¹ := by
  rw [Real.exp_neg, show 2 * Real.log a = Real.log (a ^ 2) by rw [Real.log_pow]; norm_num,
    Real.exp_log (by positivity)]

lemma aux_sym_302 (x : AuxNs447) {n : ℕ} {U : aux_sym_2191 X (n + 1)} (t : ℂ) (hU : U.mvpolyEvalDef_9)
    (hΔ : (U.slice (Pi.single 0 t)).Δ ≠ 0) (f : X → ℂ) (hf : f ∈ (U.slice (Pi.single 0 t)).aux_decl_76 0) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ F, U.aux_sym_8435 F ∧ (∀ x ∉ U.Ω, F x = 0) ∧
      EqOn F f (U.slice (Pi.single 0 t)).Ω ∧
      U.aux_sym_127 (fun x => ENNReal.ofReal (‖F x‖ ^ 2 * aux_sym_197 δ (U.p x))) ≤ K := by
  obtain ⟨C, hC⟩ := x n
  obtain ⟨hfh, aux_sym_706, hfm⟩ := hf
  have h_step_13481 : (U.slice (Pi.single 0 t)).aux_sym_127 (fun x => ‖f x‖ₑ ^ 2) < ⊤ := by
    simpa using hfm
  refine ⟨C * ENNReal.ofReal (1 + aux_sym_1914 (Pi.single 0 t : AuxStruct22 (n + 1))) *
    (U.slice (Pi.single 0 t)).aux_sym_127 (fun x => ‖f x‖ₑ ^ 2), ?_, ?_⟩
  · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.ofReal_ne_top) h_step_13481.ne
  intro δ hδ hδ1
  have hd : ∀ i, aux_sym_4684 n δ i ≠ 0 := aux_ne_zero_lem_770 hδ.ne'
  have hd' : ∀ _ : Fin n, δ ≠ 0 := fun _ => hδ.ne'
  have hVs : (aux_decl_305 U (aux_sym_4684 n δ)).mvpolyEvalDef_9 := aux_lem_13628 U hd hU
  have h_step_18818 : ((aux_decl_305 U (aux_sym_4684 n δ)).slice (Pi.single 0 t)).Δ ≠ 0 := aux_ne_zero_lem_1010 U t hδ.ne' hΔ
  have hmem : f ∈ ((aux_decl_305 U (aux_sym_4684 n δ)).slice (Pi.single 0 t)).aux_decl_58
      (((aux_decl_305 U (aux_sym_4684 n δ)).slice (Pi.single 0 t)).aux_decl_192 (fun i : Empty => i.elim) 0 1) := by
    refine ⟨of_complex_lem_867 _ _ hd' (aux_sym_10722 U t δ) (of_complex_lem_138 U t δ) hfh, ?_, ?_⟩
    · intro x hx; exact aux_sym_706 x (by rwa [aux_sym_10722] at hx)
    · rw [det_linear_map_eq_of_nnreal_lem (U.slice (Pi.single 0 t)) _ hd' (aux_sym_10722 U t δ) (of_complex_lem_138 U t δ)]
      refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (lt_of_le_of_lt (aux_sym_6856 _ fun x _ => ?_) h_step_13481)
      calc ‖f x‖ₑ ^ 2 *
            ((aux_decl_305 U (aux_sym_4684 n δ)).slice (Pi.single 0 t)).aux_decl_192 (fun i : Empty => i.elim) 0 1 x
          ≤ ‖f x‖ₑ ^ 2 * 1 := by gcongr; exact le_of_complex_lem _ _ _ _
        _ = ‖f x‖ₑ ^ 2 := mul_one _
  obtain ⟨F, hF, h_step_47360, h_step_9688⟩ := hC X (aux_decl_305 U (aux_sym_4684 n δ)) (Pi.single 0 t) Empty (fun i => i.elim) 0 1
    hVs h_step_18818 (fun i => i.elim) le_rfl le_rfl f hmem
  refine ⟨F, ?_, hF.2.1, ?_, ?_⟩
  · exact of_complex_lem_867 (aux_decl_305 U (aux_sym_4684 n δ)) U (d := (aux_sym_4684 n δ)⁻¹) (fun i => inv_ne_zero (hd i)) rfl
      (fun x => (aux_sym_1106 hd _).symm) hF.1
  · intro x hx; exact h_step_47360 (by rwa [aux_sym_10722])
  · rw [det_linear_map_eq_of_nnreal_lem U (aux_decl_305 U (aux_sym_4684 n δ)) hd rfl (fun x => rfl),
      det_linear_map_eq_of_nnreal_lem (U.slice (Pi.single 0 t)) _ hd' (aux_sym_10722 U t δ) (of_complex_lem_138 U t δ), det_linear_map_eq_lem_5] at h_step_9688
    have h_step_18868 : ENNReal.ofReal |(LinearMap.det (linearMapDef_44 (fun _ : Fin n => δ)⁻¹))⁻¹| ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact abs_pos.2 (inv_ne_zero (aux_sym_8781 fun i => inv_ne_zero (hd' i)))
    have hint : U.aux_sym_127 (fun x => ENNReal.ofReal (‖F x‖ ^ 2 * aux_sym_197 δ (U.p x))) =
        U.aux_sym_127 (fun x => ‖F x‖ₑ ^ 2 *
          (aux_decl_305 U (aux_sym_4684 n δ)).aux_decl_192 (fun i : Empty => i.elim) 0 (1 + 1) x) := by
      congr 1; funext x; rw [ennreal_eq_of_complex_lem, aux_sym_2987]; rfl
    rw [hint]
    refine (ENNReal.mul_le_mul_iff_right h_step_18868 ENNReal.ofReal_ne_top).1 (h_step_9688.trans ?_)
    rw [mul_left_comm]
    gcongr
    refine aux_sym_6856 _ fun x _ => ?_
    calc ‖f x‖ₑ ^ 2 * ((aux_decl_305 U (aux_sym_4684 n δ)).slice (Pi.single 0 t)).aux_decl_192 (fun i : Empty => i.elim) 0 1 x
        ≤ ‖f x‖ₑ ^ 2 * 1 := by gcongr; exact le_of_complex_lem _ _ _ _
      _ = ‖f x‖ₑ ^ 2 := mul_one _


lemma aux_decl_21 : auxDef_2513 := by
  intro l x n X _ U t hU hΔ f hf
  obtain ⟨K, hK, aux_sym_5024⟩ := aux_sym_302 x t hU hΔ f hf
  have hδ : ∀ k : ℕ, 0 < 1 / ((k : ℝ) + 1) ∧ 1 / ((k : ℝ) + 1) ≤ 1 := fun k =>
    ⟨by positivity, by rw [div_le_one (by positivity)]; linarith [(k.cast_nonneg : (0 : ℝ) ≤ k)]⟩
  choose aux_sym_9203 h_step_1316 hF0 h_step_47360 h_step_6425 using fun k : ℕ => aux_sym_5024 _ (hδ k).1 (hδ k).2
  have h_step_41646 : ContinuousOn U.p U.Ω := (l.aux_sym_8886 _ X U hU).1
  have h_step_11799 : ∀ δ, ContinuousOn (fun x => aux_sym_197 δ (U.p x)) U.Ω := fun δ =>
    ((continuous_lem_138 n).comp (continuous_const.prodMk continuous_id)).comp_continuousOn h_step_41646
  let φ : X → ℝ := (2 : ℝ) • U.α
  have h_step_6903 : U.AuxNs627 φ := Submodule.smul_mem _ _ (Submodule.subset_span (aux_lem_12547 l hU))
  obtain ⟨hfin, -⟩ := (l.fld_1041 _ X U hU).2 φ h_step_6903
  have aux_sym_4200 : ∀ x, Real.exp (-φ x) = aux_sym_197 1 (U.p x) := fun x => by
    have := aux_sym_6697 (U.p x)
    rw [aux_lem_1437]
    exact exp_log_eq_lem_17 (by positivity)
  have h_step_37147 : ContinuousOn (fun x => ENNReal.ofReal (Real.exp (-φ x))) U.Ω := by
    simp_rw [aux_sym_4200]; exact ENNReal.continuous_ofReal.comp_continuousOn (h_step_11799 1)
  have h_step_13737 : ∀ v ∈ Submodule.span ℂ (U.aux_decl_76 φ), v ∈ U.aux_decl_76 φ := by
    intro v aux_sym_6589
    have h1 := (l.mass _ X U hU).2.1 _ h_step_37147
    have h2 : v ∈ (Submodule.span ℂ (U.aux_decl_58 fun x => ENNReal.ofReal (Real.exp (-φ x))) :
      Set (X → ℂ)) := aux_sym_6589
    rw [h1] at h2; exact h2
  have h_step_9954 : ∀ F : X → ℂ, U.aux_sym_127 (fun x => ‖F x‖ₑ ^ 2 * ENNReal.ofReal (Real.exp (-φ x))) =
      U.aux_sym_127 (fun x => ENNReal.ofReal (‖F x‖ ^ 2 * aux_sym_197 1 (U.p x))) := fun F => by
    congr 1; funext x; rw [aux_sym_4200, aux_sym_2987]
  have h_step_22516 : ∀ (k : ℕ) (F : X → ℂ), U.aux_sym_127 (fun x => ENNReal.ofReal (‖F x‖ ^ 2 * aux_sym_197 1 (U.p x))) ≤
      U.aux_sym_127 (fun x => ENNReal.ofReal (‖F x‖ ^ 2 * aux_sym_197 (1 / ((k : ℝ) + 1)) (U.p x))) := fun k F =>
    aux_sym_6856 _ fun x _ => ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (aux_le_lem_6261 (hδ k).1.le (hδ k).2 _) (sq_nonneg _))
  have h_step_5656 : ∀ k, aux_sym_9203 k ∈ Submodule.span ℂ (U.aux_decl_76 φ) := fun k =>
    Submodule.subset_span ⟨h_step_1316 k, hF0 k, by
      rw [h_step_9954]; exact lt_of_le_of_lt ((h_step_22516 k _).trans (h_step_6425 k)) hK.lt_top⟩
  let B := Module.finBasis ℂ (Submodule.span ℂ (U.aux_decl_76 φ))
  let G : (Fin (Module.finrank ℂ (Submodule.span ℂ (U.aux_decl_76 φ))) → ℂ) → X → ℂ :=
    fun c x => ∑ i, c i * (B i : X → ℂ) x
  have h_step_16681 : ∀ c, G c = ((B.equivFun.symm c : Submodule.span ℂ (U.aux_decl_76 φ)) : X → ℂ) := by
    intro c; funext x; simp [G, Module.Basis.equivFun_symm_apply, Finset.sum_apply]
  have h_step_4583 : ∀ c, G c ∈ U.aux_decl_76 φ := fun c => h_step_16681 c ▸ h_step_13737 _ (B.equivFun.symm c).2
  have h_step_43299 : ∀ c, ContinuousOn (G c) U.Ω := fun c =>
    (l.aux_sym_8886 _ X U hU).2.2.2.2.2.1 _ (h_step_4583 c).1
  have h_step_48548 : ∀ x, Continuous fun c => G c x := fun x =>
    continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const
  have h_step_42489 : ∀ c δ, ContinuousOn (fun x => ENNReal.ofReal (‖G c x‖ ^ 2 * aux_sym_197 δ (U.p x))) U.Ω :=
    fun c δ => ENNReal.continuous_ofReal.comp_continuousOn (((h_step_43299 c).norm.pow 2).mul (h_step_11799 δ))
  let cF : ℕ → Fin (Module.finrank ℂ (Submodule.span ℂ (U.aux_decl_76 φ))) → ℂ :=
    fun k => B.equivFun ⟨aux_sym_9203 k, h_step_5656 k⟩
  have h_step_52251 : ∀ k, G (cF k) = aux_sym_9203 k := by intro k; rw [h_step_16681]; simp [cF]
  let aux_sym_5687 : (Fin (Module.finrank ℂ (Submodule.span ℂ (U.aux_decl_76 φ))) → ℂ) → ℝ≥0∞ :=
    fun c => U.aux_sym_127 fun x => ENNReal.ofReal (‖G c x‖ ^ 2 * aux_sym_197 1 (U.p x))
  have h_step_29512 : ∀ k, aux_sym_5687 (cF k) ≤ K := fun k => by
    simp only [aux_sym_5687]; rw [h_step_52251]; exact (h_step_22516 k _).trans (h_step_6425 k)
  have h_step_18003 : ∀ (r : ℝ) c, aux_sym_5687 ((r : ℂ) • c) = ENNReal.ofReal (r ^ 2) * aux_sym_5687 c := by
    intro r c
    simp only [aux_sym_5687]
    rw [← aux_eq_lem_3022 _ _ ENNReal.ofReal_ne_top]
    congr 1; funext x
    rw [← ENNReal.ofReal_mul (sq_nonneg r)]
    congr 1
    have : G ((r : ℂ) • c) x = r * G c x := by
      simp only [G, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
    rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_assoc]
  have h_step_38793 : ∀ c, (∀ x ∈ U.Ω, G c x = 0) → c = 0 := by
    intro c hc
    have h0 : G c = 0 := funext fun x => by
      by_cases hx : x ∈ U.Ω
      · exact hc x hx
      · exact (h_step_4583 c).2.1 x hx
    rw [h_step_16681] at h0
    have : B.equivFun.symm c = 0 := Subtype.ext h0
    have h3 := congrArg B.equivFun this
    rwa [LinearEquiv.apply_symm_apply, map_zero] at h3
  have aux_sym_8976 : ∃ lam > (0 : ℝ), ∀ u ∈ sphere (0 : Fin (Module.finrank ℂ
      (Submodule.span ℂ (U.aux_decl_76 φ))) → ℂ) 1, ENNReal.ofReal lam ≤ aux_sym_5687 u := by
    by_contra hcon
    push Not at hcon
    choose u hu hlt using fun j : ℕ => hcon (1 / ((j : ℝ) + 1)) (by positivity)
    obtain ⟨u0, hu0, ψ, hψ, hlim⟩ := (isCompact_sphere _ 1).tendsto_subseq hu
    have h_step_32421 := filter_le_of_tendsto_nhds_lem l hU (fun j x => ENNReal.ofReal (‖G (u (ψ j)) x‖ ^ 2 * aux_sym_197 1 (U.p x)))
      (fun j => h_step_42489 _ 1) (fun x => ENNReal.ofReal (‖G u0 x‖ ^ 2 * aux_sym_197 1 (U.p x)))
      (fun x _ => ENNReal.tendsto_ofReal
        (((((h_step_48548 x).tendsto u0).comp hlim).norm.pow 2).mul_const _))
    have hz : aux_sym_5687 u0 = 0 := by
      refine le_antisymm ?_ bot_le
      refine ge_of_tendsto' (f := fun J : ℕ => ENNReal.ofReal (1 / ((J : ℝ) + 1)))
        (by simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat) fun J => ?_
      refine h_step_32421.trans (Filter.liminf_le_of_frequently_le' (Filter.Eventually.frequently ?_))
      filter_upwards [Filter.eventually_ge_atTop J] with j hj
      refine (hlt (ψ j)).le.trans (ENNReal.ofReal_le_ofReal ?_)
      have : (J : ℝ) ≤ ψ j := by exact_mod_cast hj.trans (hψ.id_le j)
      gcongr
    have h0 := h_step_38793 u0 (eq_zero_of_complex_continuous_lem l hU (G u0) (fun x => aux_sym_197 1 (U.p x)) (h_step_43299 u0) (h_step_11799 1)
      (fun x _ => aux_sym_6118 _ _) hz)
    rw [h0, mem_sphere_zero_iff_norm, norm_zero] at hu0
    exact zero_ne_one hu0
  obtain ⟨lam, aux_sym_6910, h_step_50715⟩ := aux_sym_8976
  have aux_sym_7917 : ∀ k, cF k ∈ closedBall (0 : Fin (Module.finrank ℂ
      (Submodule.span ℂ (U.aux_decl_76 φ))) → ℂ) (Real.sqrt (K.toReal / lam)) := by
    intro k
    rw [mem_closedBall_zero_iff]
    by_cases h0 : cF k = 0
    · rw [h0, norm_zero]; exact Real.sqrt_nonneg _
    have hn : 0 < ‖cF k‖ := norm_pos_iff.2 h0
    have hu : ((‖cF k‖⁻¹ : ℝ) : ℂ) • cF k ∈ sphere (0 : Fin (Module.finrank ℂ
        (Submodule.span ℂ (U.aux_decl_76 φ))) → ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv,
        abs_norm, inv_mul_cancel₀ hn.ne']
    have h1 := (h_step_50715 _ hu).trans_eq (h_step_18003 _ _)
    have h2 : ENNReal.ofReal lam ≤ ENNReal.ofReal (‖cF k‖⁻¹ ^ 2 * K.toReal) := by
      refine h1.trans ?_
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hK]
      gcongr
      exact h_step_29512 k
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h2
    rw [Real.le_sqrt' hn, le_div_iff₀ aux_sym_6910]
    have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg ‖cF k‖)
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hn.ne', one_pow, one_mul] at h3
    linarith
  obtain ⟨c0, -, ψ, hψ, hlim⟩ := tendsto_subseq_of_bounded isBounded_closedBall aux_sym_7917
  refine ⟨G c0, ⟨(h_step_4583 c0).1, (h_step_4583 c0).2.1, ?_⟩, ?_⟩
  · have h_step_44951 : ∀ ξ : AuxStruct22 (n + 1), Tendsto (fun j => aux_sym_197 (1 / ((ψ j : ℝ) + 1)) ξ) atTop
        (𝓝 (aux_sym_197 0 ξ)) := fun ξ =>
      (((continuous_lem_138 n).comp (continuous_id.prodMk continuous_const)).tendsto 0).comp
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ.tendsto_atTop)
    have h_step_32421 := filter_le_of_tendsto_nhds_lem l hU
      (fun j x => ENNReal.ofReal (‖G (cF (ψ j)) x‖ ^ 2 * aux_sym_197 (1 / ((ψ j : ℝ) + 1)) (U.p x)))
      (fun j => h_step_42489 _ _) (fun x => ENNReal.ofReal (‖G c0 x‖ ^ 2 * aux_sym_197 0 (U.p x)))
      (fun x _ => ENNReal.tendsto_ofReal
        (((((h_step_48548 x).tendsto c0).comp hlim).norm.pow 2).mul (h_step_44951 (U.p x))))
    have hle : U.aux_sym_127 (fun x => ENNReal.ofReal (‖G c0 x‖ ^ 2 * aux_sym_197 0 (U.p x))) ≤ K :=
      h_step_32421.trans (Filter.liminf_le_of_frequently_le' (Filter.Frequently.of_forall fun j => by
        simp only [h_step_52251]; exact h_step_6425 (ψ j)))
    refine lt_of_eq_of_lt ?_ (hle.trans_lt hK.lt_top)
    congr 1; funext x
    dsimp only
    rw [aux_eq_lem_9029, ← aux_sym_2987, exp_log_eq_lem_17 (by positivity)]
  · intro x hx
    have h1 : Tendsto (fun j => G (cF (ψ j)) x) atTop (𝓝 (G c0 x)) :=
      ((h_step_48548 x).tendsto c0).comp hlim
    have h2 : (fun j => G (cF (ψ j)) x) = fun _ => f x := funext fun j => by
      rw [h_step_52251]; exact h_step_47360 _ hx
    rw [h2] at h1
    exact (tendsto_nhds_unique tendsto_const_nhds h1).symm

end AuxNs1210

theorem AuxNs1210 : auxDef_2513 := by
  open AuxNs1210 in exact aux_decl_21

end aux_sym_5167.aux_sym_7962.aux_sym_3661
