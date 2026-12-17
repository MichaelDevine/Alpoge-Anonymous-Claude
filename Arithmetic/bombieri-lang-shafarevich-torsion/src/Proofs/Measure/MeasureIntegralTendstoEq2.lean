module

public import Proofs.Measure.MeasurableMeasureIntegrableLe4
public import Proofs.Measure.MeasurableMeasureIntegrableLe13

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs6010
universe u
open aux_sym_10020 aux_sym_6440

section One
variable {L : Type*} [aux_sym_7861 L]

theorem integral_eq_of_continuous_lem_3 (x : aux_sym_6440 L) {f : ℝ → ℝ} (hf : Continuous f) : ∫ a, f a ∂x.aux_decl_3 = ∫ p, f p.1 ∂aux_decl_825 x x := by
  rw [← aux_eq_lem_11641 x x, integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable]

theorem aux_lem_14963 : AuxNs1460 id := ⟨monotone_id, 1, fun a => by simp⟩

theorem aux_lem_25241 (t : ℝ≥0) : AuxNs1460 fun a => t * a :=
  ⟨monotone_id.const_mul t.coe_nonneg, t, fun a => by
    rw [abs_mul, NNReal.abs_eq]; exact mul_le_mul_of_nonneg_left (by linarith) t.coe_nonneg⟩

theorem of_nnreal_lem_290 (A : ℝ≥0) : AuxNs1460 fun a => max (-A) (min A a) :=
  ⟨monotone_const.max (monotone_const.min monotone_id), A, fun a => by
    have h : |max (-(A : ℝ)) (min A a)| ≤ A :=
      abs_le.2 ⟨le_max_left _ _, max_le (neg_le_self A.coe_nonneg) (min_le_left _ _)⟩
    nlinarith [mul_nonneg A.coe_nonneg (abs_nonneg a)]⟩

theorem integral_dist_eq_lem_11 {φ : ℝ → ℝ} (h : AuxNs1460 φ) (x y : aux_sym_6440 L) :
    dist (comp φ h x) y ^ 2 = ∫ p, (φ p.1 - p.2) ^ 2 ∂aux_decl_825 x y := by
  have hm := h.mono.measurable
  conv_lhs => rw [← aux_eq_lem_174 aux_lem_14963 y]
  rw [aux_sym_4449, aux_eq_lem_11156, integral_map (by fun_prop) (by fun_prop)]
  rfl

theorem dist_le_lem_103 (x : aux_sym_6440 L) (c d : ℝ) : dist (x.aux_sym_366 c) (x.aux_sym_366 d) ≤ |c - d| * √(aux_sym_127 L) :=
  dist_le_lem_143 (abs_nonneg _) (fun a => x.anti (by linarith [le_abs_self (c - d)]))
    fun a => x.anti (by linarith [neg_abs_le (c - d)])

theorem aux_eq_lem_933 (x y : aux_sym_6440 L) : aux_sym_2804 (x ⊞₂ y) ^ 2 = aux_sym_6129 (x ⊞₂ y) x + aux_sym_6129 (x ⊞₂ y) y := by
  have h₁ := dist_eq_lem_127 x y
  have h₂ := dist_eq_lem_127 y x
  rw [aux_sym_7494 y x] at h₂
  rw [aux_sym_6129, aux_sym_6129, dist_comm _ x, dist_comm _ y, h₁, h₂]
  ring
end One

variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, aux_sym_7861 (L i)] {N : Type u} [aux_sym_7861 N]
  {U : aux_sym_7861.AuxNs398 𝒰 L N} {x y : ∀ i, aux_sym_6440 (L i)} {z w : aux_sym_6440 N}

namespace AuxNs2594

theorem integral_tendsto_of_continuous_lem_4 (hx : AuxNs2594 U x z) {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ} (hC : ∀ a, |f a| ≤ C * (1 + a ^ 2)) :
    Tendsto (fun i => ∫ a, f a ∂(x i).aux_decl_3) 𝒰 (𝓝 (∫ a, f a ∂z.aux_decl_3)) := by
  have aux_sym_9176 : 0 ≤ C := by simpa using (abs_nonneg _).trans (hC 0)
  simp only [integral_eq_of_continuous_lem_3 _ hf]
  exact hx.integral_tendsto_of_continuous_lem hx (hf.comp continuous_fst) (C := C) fun p =>
    (hC p.1).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) aux_sym_9176)

theorem tendsto_nhds_lem_260 (hx : AuxNs2594 U x z) (hy : AuxNs2594 U y w) : Tendsto (fun i => aux_sym_6129 (x i) (y i)) 𝒰 (𝓝 (aux_sym_6129 z w)) := by
  simp only [aux_sym_4277]
  refine hx.integral_tendsto_of_continuous_lem hy (by fun_prop) (C := 1) fun p => abs_le.2 ⟨?_, ?_⟩
  · nlinarith [sq_nonneg (p.1 + p.2), sq_nonneg p.1, sq_nonneg p.2]
  · nlinarith [sq_nonneg (p.1 - p.2), sq_nonneg p.1, sq_nonneg p.2]

theorem tendsto_nhds_lem_254 (hx : AuxNs2594 U x z) : Tendsto (fun i => aux_sym_2804 (x i)) 𝒰 (𝓝 (aux_sym_2804 z)) := by
  simpa only [aux_sym_2604, Real.sqrt_sq (aux_sym_6881 _)] using (hx.tendsto_nhds_lem_260 hx).sqrt

theorem tendsto_nhds_lem_268 (hx : AuxNs2594 U x z) (hy : AuxNs2594 U y w) :
    Tendsto (fun i => dist (x i) (y i)) 𝒰 (𝓝 (dist z w)) := by
  simpa only [aux_sym_2604, ← dist_lem, Real.sqrt_sq dist_nonneg] using
    (((hx.tendsto_nhds_lem_260 hx).add (hy.tendsto_nhds_lem_260 hy)).sub ((hx.tendsto_nhds_lem_260 hy).const_mul 2)).sqrt

theorem tendsto_nhds_lem_186 (hx : AuxNs2594 U x z) : Tendsto (fun i => (x i).aux_sym_181) 𝒰 (𝓝 z.aux_sym_181) :=
  hx.integral_tendsto_of_continuous_lem_4 continuous_id' (C := 1) fun a => by
    rw [← sq_abs a]; nlinarith [sq_nonneg (|a| - 1)]

theorem congr (hx : AuxNs2594 U x z) (h : ∀ᶠ i in (𝒰 : Filter I), x i = y i) : AuxNs2594 U y z :=
  ⟨hx.aux_sym_6996.congr h, fun a => (hx.step a).trans <| iInf_congr fun b => iInf_congr fun _ =>
    U.aux_eq_lem_16480 (h.mono fun i hi => by rw [hi])⟩

theorem aux_lem_29641 (hx : AuxNs2532 𝒰 x) (h : ∀ a, auxDef_919 U x a = z.step a) : AuxNs2594 U x z :=
  ⟨hx, fun a => by simp only [iInfDef_2, h, ← z.left]⟩

theorem of_dist_lem_15 (hx : AuxNs2594 U x z) (h : Tendsto (fun i => dist (x i) (y i)) 𝒰 (𝓝 0)) : AuxNs2594 U y z := by
  obtain ⟨w, hy⟩ := aux_exists_lem_240 U (x := y) <| AuxNs2532.aux_lem_546 fun ε hε =>
    ⟨x, hx.aux_sym_6996, (h.eventually (ge_mem_nhds hε)).mono fun i hi => dist_comm (x i) _ ▸ hi⟩
  rwa [dist_eq_zero.1 (tendsto_nhds_unique (hx.tendsto_nhds_lem_268 hy) h)]

theorem aux_sym_294 (U : aux_sym_7861.AuxNs398 𝒰 L N) (S : ∀ i, L i) : AuxNs2594 U (fun i => aux_sym_294 (S i)) (aux_sym_294 (U.cls S)) := by
  refine aux_lem_29641 (AuxNs2532.aux_lem_33218 (R := 1) (.of_forall fun i => ⟨fun a ha => aux_eq_lem_13615 _ (by linarith),
    fun a ha => aux_eq_lem_12890 _ ha⟩)) fun a => ?_
  simp only [auxDef_919, aux_sym_4019]
  split_ifs
  exacts [U.aux_sym_3237, rfl, U.aux_eq_lem_16212]

theorem const (U : aux_sym_7861.AuxNs398 𝒰 L N) (c : ℝ) : AuxNs2594 U (fun _ => const c) (const c) := by
  refine aux_lem_29641 (AuxNs2532.aux_lem_33218 (R := |c|) (.of_forall fun i =>
    ⟨fun a ha => aux_eq_lem_12571 (ha.trans (neg_abs_le c)),
      fun a ha => aux_eq_lem_3421 ((le_abs_self c).trans_lt ha)⟩)) fun a => ?_
  simp only [auxDef_919, aux_sym_7735]
  split_ifs
  exacts [U.aux_sym_3237, U.aux_eq_lem_16212]

theorem box (hx : AuxNs2594 U x z) (hy : AuxNs2594 U y w) : AuxNs2594 U (fun i => x i ⊞₂ y i) (z ⊞₂ w) := by
  obtain ⟨v, aux_sym_6589⟩ := aux_exists_lem_240 U (hx.aux_sym_6996.box hy.aux_sym_6996)
  have norm : aux_sym_2804 v ^ 2 = aux_sym_2804 (z ⊞₂ w) ^ 2 := by
    refine tendsto_nhds_unique (aux_sym_6589.tendsto_nhds_lem_254.pow 2) ?_
    simp only [aux_eq_lem_15214]
    exact ((hx.tendsto_nhds_lem_254.pow 2).add (hy.tendsto_nhds_lem_254.pow 2)).add ((hx.tendsto_nhds_lem_260 hy).const_mul 2)
  have prod : aux_sym_2804 v ^ 2 = aux_sym_6129 v z + aux_sym_6129 v w := by
    refine tendsto_nhds_unique (aux_sym_6589.tendsto_nhds_lem_254.pow 2) ?_
    simp only [aux_eq_lem_933]
    exact (aux_sym_6589.tendsto_nhds_lem_260 hx).add (aux_sym_6589.tendsto_nhds_lem_260 hy)
  rwa [← aux_eq_lem_16131 ((sq_le_sq₀ (aux_sym_6881 _) (aux_sym_6881 _)).1 norm.le) (norm.symm.trans prod).le]

theorem comp (hx : AuxNs2594 U x z) {φ : ℝ → ℝ} (h : AuxNs1460 φ) (hc : Continuous φ) :
    AuxNs2594 U (fun i => (x i).comp φ h) (z.comp φ h) := by
  obtain ⟨v, aux_sym_6589⟩ := aux_exists_lem_240 U (hx.aux_sym_6996.comp h)
  obtain ⟨C, hC⟩ := h.aux_sym_1741
  have lim := hx.integral_tendsto_of_continuous_lem aux_sym_6589 (f := fun p => (φ p.1 - p.2) ^ 2) (by fun_prop) (C := 4 * C ^ 2 + 2) fun p => by
    have h₁ := pow_le_pow_left₀ (abs_nonneg _) (hC p.1) 2
    have h₂ : (1 + |p.1|) ^ 2 ≤ 2 * (1 + p.1 ^ 2) := by rw [← sq_abs p.1]; nlinarith [sq_nonneg (|p.1| - 1)]
    have h₃ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg C)
    rw [sq_abs, mul_pow] at h₁
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (φ p.1 + p.2), sq_nonneg p.1, mul_nonneg (sq_nonneg C) (sq_nonneg p.2)]
  simp only [← integral_dist_eq_lem_11 h, dist_self] at lim
  rwa [dist_eq_zero.1 ((sq_eq_sq₀ dist_nonneg le_rfl).1 (tendsto_nhds_unique lim tendsto_const_nhds))]

theorem aux_decl_133 (hx : AuxNs2594 U x z) (A : ℝ≥0) : AuxNs2594 U (fun i => (x i).aux_decl_133 A) (z.aux_decl_133 A) := by
  simpa only [eq_of_nnreal_lem_430 A (of_nnreal_lem_290 A)] using hx.comp (of_nnreal_lem_290 A) (by fun_prop)

theorem smul (hx : AuxNs2594 U x z) {t : I → ℝ≥0} {τ : ℝ≥0} (ht : Tendsto t 𝒰 (𝓝 τ)) :
    AuxNs2594 U (fun i => t i • x i) (τ • z) := by
  have fixed : AuxNs2594 U (fun i => τ • x i) (τ • z) := by
    simpa only [eq_of_nnreal_lem_81 τ (aux_lem_25241 τ)] using hx.comp (aux_lem_25241 τ) (by fun_prop)
  refine fixed.of_dist_lem_15 ?_
  simpa only [aux_sym_10020.dist_nnreal_fld, sub_self, abs_zero, zero_mul, aux_sym_2804] using
    ((NNReal.tendsto_coe.2 ht).const_sub (τ : ℝ)).abs.mul hx.tendsto_nhds_lem_254

theorem aux_sym_366 (hx : AuxNs2594 U x z) {c : I → ℝ} {γ : ℝ} (hc : Tendsto c 𝒰 (𝓝 γ)) :
    AuxNs2594 U (fun i => (x i).aux_sym_366 (c i)) (z.aux_sym_366 γ) := by
  have fixed : AuxNs2594 U (fun i => (x i).aux_sym_366 γ) (z.aux_sym_366 γ) := by
    simpa only [aux_eq_lem_10516] using hx.box (const U γ)
  refine fixed.of_dist_lem_15 (squeeze_zero (fun _ => dist_nonneg) (fun i => dist_le_lem_103 _ _ _) ?_)
  simpa only [sub_self, abs_zero, zero_mul] using (hc.const_sub γ).abs.mul U.tendsto_nhds_lem_223.sqrt

theorem aux_decl_211 {L' : I → Type u} [∀ i, aux_sym_7861 (L' i)] {N' : Type u} [aux_sym_7861 N'] (U' : aux_sym_7861.AuxNs398 𝒰 L' N')
    (f : ∀ i, L i →o L' i) (aux_sym_6589 : ∀ i a, val (f i a) = val a) (ht : ∀ i, f i ⊤ = ⊤) (F : N →o N')
    (hV : ∀ a, val (F a) = val a) (hT : F ⊤ = ⊤) (hF : ∀ a, F (U.cls a) = U'.cls fun i => f i (a i))
    (hx : AuxNs2594 U x z) : AuxNs2594 U' (fun i => aux_decl_211 (f i) (aux_sym_6589 i) (ht i) (x i)) (aux_decl_211 F hV hT z) := by
  refine ⟨hx.aux_sym_6996.aux_lem_19640 (.of_forall fun i => aux_eq_lem_5424 _ _ _ _), fun a => ?_⟩
  have dir : Directed (· ≥ ·) fun b : Iio a => auxDef_919 U x b :=
    Antitone.directed_ge fun _ _ h => aux_lem_12692 U x h
  rw [aux_sym_824, hx.step, iInfDef_2, iInfDef_2, iInf_subtype', iInf_subtype',
    aux_sym_7861.i_inf_eq_lem_5 F.mono (C := 1) (fun a b _ => by rw [hV, hV, one_mul]) dir]
  exact iInf_congr fun b => hF _

theorem aux_lem_51 {L₀ : Type*} [aux_sym_7861 L₀] (f : ∀ i, L₀ →o L i) (aux_sym_6589 : ∀ i a, val (f i a) = val a)
    (ht : ∀ i, f i ⊤ = ⊤) (F : L₀ →o N) (hV : ∀ a, val (F a) = val a) (hT : F ⊤ = ⊤)
    (hF : ∀ a, F a = U.cls fun i => f i a) (z : aux_sym_6440 L₀) :
    AuxNs2594 U (fun i => aux_sym_6440.aux_decl_211 (f i) (aux_sym_6589 i) (ht i) z) (aux_sym_6440.aux_decl_211 F hV hT z) :=
  aux_lem_29641 (AuxNs2532.of_measure_eventually_lem (.of_forall fun _ => aux_eq_lem_5424 _ _ _ _)) fun _ => (hF _).symm

end AuxNs2594
end aux_sym_4249.AuxNs6010
