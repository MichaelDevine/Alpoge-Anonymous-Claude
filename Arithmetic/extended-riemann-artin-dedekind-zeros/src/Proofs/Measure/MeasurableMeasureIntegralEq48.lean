module

public import Proofs.Measure.MeasurableMeasureIntegrableLe34
public import Proofs.Measure.MeasurableMeasureIntegrableLe64

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs6010
universe u
open aux_sym_10020 aux_sym_6440

section One
variable {L : Type*} [aux_sym_7861 L]

theorem integral_eq_of_continuous_lem_3 (x : aux_sym_6440 L) {f : ℝ → ℝ} (hf : Continuous f) :
    ∫ a, f a ∂x.aux_decl_3 = ∫ p, f p.1 ∂aux_decl_825 x x := by
  rw [← aux_sym_6440.aux_eq_lem_11641 x x, integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable]

theorem aux_lem_14963 : AuxNs1460 id :=
  ⟨monotone_id, 1, fun a => by simp⟩

theorem aux_lem_25241 (t : ℝ≥0) : AuxNs1460 fun a => t * a :=
  ⟨fun _ _ h => mul_le_mul_of_nonneg_left h t.2, t, fun a => by
    rw [abs_mul, NNReal.abs_eq]
    gcongr
    linarith⟩

theorem of_nnreal_lem_290 (A : ℝ≥0) : AuxNs1460 fun a => max (-A) (min A a) :=
  ⟨fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h), A, fun a =>
    (abs_le.2 ⟨le_max_left _ _, max_le (by linarith [A.2]) (min_le_left _ _)⟩).trans
      (le_mul_of_one_le_right A.2 (by linarith [abs_nonneg a]))⟩

theorem integral_dist_eq_lem_11 {φ : ℝ → ℝ} (h : AuxNs1460 φ) (x y : aux_sym_6440 L) :
    dist (comp φ h x) y ^ 2 = ∫ p, (φ p.1 - p.2) ^ 2 ∂aux_decl_825 x y := by
  have hφ : Measurable φ := h.mono.measurable
  have e := aux_sym_6440.aux_eq_lem_11156 φ id h aux_lem_14963 x y
  simp only [aux_sym_6440.aux_eq_lem_174, id_eq] at e
  rw [aux_sym_6440.aux_sym_4449, e, integral_map (by fun_prop) (by fun_prop)]

theorem dist_le_lem_103 (x : aux_sym_6440 L) (c d : ℝ) :
    dist (x.aux_sym_366 c) (x.aux_sym_366 d) ≤ |c - d| * √(aux_sym_127 L) := by
  refine aux_sym_6440.dist_le_lem_143 (abs_nonneg _) ?_ ?_ <;> intro a <;>
    simp only [aux_sym_6440.aux_sym_3903] <;> apply x.anti <;>
    linarith [le_abs_self (c - d), neg_abs_le (c - d)]

theorem aux_eq_lem_933 (x y : aux_sym_6440 L) : aux_sym_2804 (x ⊞₂ y) ^ 2 = aux_sym_6129 (x ⊞₂ y) x + aux_sym_6129 (x ⊞₂ y) y := by
  have h1 := dist_lem x (x ⊞₂ y)
  have h2 := dist_lem y (y ⊞₂ x)
  rw [dist_eq_lem_127] at h1 h2
  rw [aux_sym_7494] at h2
  linarith [aux_sym_876 (x ⊞₂ y) x, aux_sym_876 (x ⊞₂ y) y]
end One

variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, aux_sym_7861 (L i)] {N : Type u} [aux_sym_7861 N]
  {U : aux_sym_7861.AuxNs398 𝒰 L N} {x y : ∀ i, aux_sym_6440 (L i)} {z w : aux_sym_6440 N}

namespace AuxNs2594

theorem integral_tendsto_of_continuous_lem_4 (hx : AuxNs2594 U x z) {f : ℝ → ℝ} (hf : Continuous f) {C : ℝ}
    (hC : ∀ a, |f a| ≤ C * (1 + a ^ 2)) :
    Tendsto (fun i => ∫ a, f a ∂(x i).aux_decl_3) 𝒰 (𝓝 (∫ a, f a ∂z.aux_decl_3)) := by
  simp only [integral_eq_of_continuous_lem_3 _ hf]
  exact hx.integral_tendsto_of_continuous_lem hx (f := fun p => f p.1) (hf.comp continuous_fst) (C := C) fun p => by
    nlinarith [hC p.1, (abs_nonneg _).trans (hC 0), sq_nonneg p.2]

theorem tendsto_nhds_lem_260 (hx : AuxNs2594 U x z) (hy : AuxNs2594 U y w) :
    Tendsto (fun i => aux_sym_6129 (x i) (y i)) 𝒰 (𝓝 (aux_sym_6129 z w)) := by
  simp only [aux_sym_6440.aux_sym_4277]
  exact hx.integral_tendsto_of_continuous_lem hy (f := fun p => p.1 * p.2) (by fun_prop) (C := 1) fun p => by
    rw [abs_mul]; nlinarith [abs_mul_abs_self p.1, abs_mul_abs_self p.2, sq_nonneg (|p.1| - |p.2|)]

theorem tendsto_nhds_lem_254 (hx : AuxNs2594 U x z) : Tendsto (fun i => aux_sym_2804 (x i)) 𝒰 (𝓝 (aux_sym_2804 z)) := by
  simpa only [aux_sym_2604, Real.sqrt_sq (aux_sym_6881 _)] using (hx.tendsto_nhds_lem_260 hx).sqrt

theorem tendsto_nhds_lem_268 (hx : AuxNs2594 U x z) (hy : AuxNs2594 U y w) :
    Tendsto (fun i => dist (x i) (y i)) 𝒰 (𝓝 (dist z w)) := by
  simpa only [← dist_lem, Real.sqrt_sq dist_nonneg] using (((hx.tendsto_nhds_lem_254.pow 2).add
    (hy.tendsto_nhds_lem_254.pow 2)).sub ((hx.tendsto_nhds_lem_260 hy).const_mul 2)).sqrt

theorem tendsto_nhds_lem_186 (hx : AuxNs2594 U x z) : Tendsto (fun i => (x i).aux_sym_181) 𝒰 (𝓝 z.aux_sym_181) := by
  simp only [aux_sym_6440.aux_sym_181]
  exact hx.integral_tendsto_of_continuous_lem_4 (f := fun a => a) continuous_id (C := 1) fun a => by
    nlinarith [abs_mul_abs_self a, sq_nonneg (|a| - 1)]

theorem congr (hx : AuxNs2594 U x z) (h : ∀ᶠ i in (𝒰 : Filter I), x i = y i) : AuxNs2594 U y z := by
  have hc : auxDef_919 U x = auxDef_919 U y :=
    funext fun b => U.aux_eq_lem_16480 (h.mono fun i hi => congrArg (·.step b) hi)
  exact ⟨hx.aux_sym_6996.congr h, fun a => by rw [hx.step a, iInfDef_2, iInfDef_2, hc]⟩

theorem aux_lem_29641 (hx : AuxNs2532 𝒰 x) (h : ∀ a, auxDef_919 U x a = z.step a) : AuxNs2594 U x z :=
  ⟨hx, fun a => by rw [z.left a, iInfDef_2]; simp only [h]⟩

theorem of_dist_lem_15 (hx : AuxNs2594 U x z) (h : Tendsto (fun i => dist (x i) (y i)) 𝒰 (𝓝 0)) :
    AuxNs2594 U y z := by
  have hy : AuxNs2532 𝒰 y := AuxNs2532.aux_lem_546 fun ε hε =>
    ⟨x, hx.aux_sym_6996, (h.eventually (ge_mem_nhds hε)).mono fun i hi => by rwa [dist_comm]⟩
  obtain ⟨v, aux_sym_6589⟩ := aux_exists_lem_240 U hy
  have e : dist z v = 0 := tendsto_nhds_unique (hx.tendsto_nhds_lem_268 aux_sym_6589) h
  rwa [dist_eq_zero.1 e]

theorem aux_sym_294 (U : aux_sym_7861.AuxNs398 𝒰 L N) (S : ∀ i, L i) :
    AuxNs2594 U (fun i => aux_sym_294 (S i)) (aux_sym_294 (U.cls S)) := by
  refine aux_lem_29641 (AuxNs2532.aux_lem_33218 (R := 1) (.of_forall fun i => ?_)) fun a => ?_
  · refine aux_lem_25573 ?_ ?_ <;> intro a <;> simp only [aux_sym_6440.aux_sym_7735, aux_sym_6440.aux_sym_4019] <;>
      split_ifs <;> simp <;> linarith
  simp only [auxDef_919, aux_sym_6440.aux_sym_4019]
  split_ifs <;> first | exact U.aux_sym_3237 | exact U.aux_eq_lem_16212 | rfl

theorem const (U : aux_sym_7861.AuxNs398 𝒰 L N) (c : ℝ) : AuxNs2594 U (fun _ => const c) (const c) := by
  refine aux_lem_29641 (AuxNs2532.aux_lem_33218 (R := |c|) (.of_forall fun i => ?_)) fun a => ?_
  · refine aux_lem_25573 ?_ ?_ <;> intro a <;> simp only [aux_sym_6440.aux_sym_7735] <;> split_ifs <;>
      simp <;> linarith [neg_abs_le c, le_abs_self c]
  simp only [auxDef_919, aux_sym_6440.aux_sym_7735]
  split_ifs <;> first | exact U.aux_sym_3237 | exact U.aux_eq_lem_16212

theorem box (hx : AuxNs2594 U x z) (hy : AuxNs2594 U y w) : AuxNs2594 U (fun i => x i ⊞₂ y i) (z ⊞₂ w) := by
  obtain ⟨v, aux_sym_6589⟩ := aux_exists_lem_240 U (hx.aux_sym_6996.box hy.aux_sym_6996)
  have e1 : aux_sym_2804 v ^ 2 = aux_sym_2804 (z ⊞₂ w) ^ 2 := tendsto_nhds_unique (aux_sym_6589.tendsto_nhds_lem_254.pow 2) (by
    simpa only [aux_eq_lem_15214] using
      ((hx.tendsto_nhds_lem_254.pow 2).add (hy.tendsto_nhds_lem_254.pow 2)).add ((hx.tendsto_nhds_lem_260 hy).const_mul 2))
  have e2 : aux_sym_6129 v z + aux_sym_6129 v w = aux_sym_2804 v ^ 2 :=
    tendsto_nhds_unique ((aux_sym_6589.tendsto_nhds_lem_260 hx).add (aux_sym_6589.tendsto_nhds_lem_260 hy))
      (Tendsto.congr (fun i => aux_eq_lem_933 (x i) (y i)) (aux_sym_6589.tendsto_nhds_lem_254.pow 2))
  have hn := (pow_left_inj₀ (aux_sym_6881 v) (aux_sym_6881 _) two_ne_zero).1 e1
  exact (aux_eq_lem_16131 hn.le (e1.symm.trans e2.symm).le) ▸ aux_sym_6589

theorem comp (hx : AuxNs2594 U x z) {φ : ℝ → ℝ} (h : AuxNs1460 φ) (hc : Continuous φ) :
    AuxNs2594 U (fun i => (x i).comp φ h) (z.comp φ h) := by
  obtain ⟨v, aux_sym_6589⟩ := aux_exists_lem_240 U (hx.aux_sym_6996.comp h)
  obtain ⟨K, hK⟩ := h.aux_sym_1741
  have hb : ∀ p : ℝ × ℝ, |(φ p.1 - p.2) ^ 2| ≤ (4 * K ^ 2 + 2) * (1 + p.1 ^ 2 + p.2 ^ 2) :=
      fun p => by
    have := sq_le_sq' (abs_le.1 (hK p.1)).1 (abs_le.1 (hK p.1)).2
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (φ p.1 + p.2), mul_nonneg (sq_nonneg K) (sq_nonneg (|p.1| - 1)),
      abs_mul_abs_self p.1, mul_nonneg (sq_nonneg K) (sq_nonneg p.2), sq_nonneg p.1]
  have lim := hx.integral_tendsto_of_continuous_lem aux_sym_6589 (f := fun p => (φ p.1 - p.2) ^ 2) (by fun_prop) hb
  simp only [← integral_dist_eq_lem_11 h, dist_self] at lim
  have e : dist (z.comp φ h) v ^ 2 = 0 ^ 2 := tendsto_nhds_unique lim tendsto_const_nhds
  rwa [dist_eq_zero.1 ((pow_left_inj₀ dist_nonneg le_rfl two_ne_zero).1 e)]

theorem aux_decl_133 (hx : AuxNs2594 U x z) (A : ℝ≥0) : AuxNs2594 U (fun i => (x i).aux_decl_133 A) (z.aux_decl_133 A) := by
  simp only [aux_sym_6440.eq_of_nnreal_lem_430 A (of_nnreal_lem_290 A)]
  exact hx.comp (of_nnreal_lem_290 A) (by fun_prop)

theorem smul (hx : AuxNs2594 U x z) {t : I → ℝ≥0} {τ : ℝ≥0} (ht : Tendsto t 𝒰 (𝓝 τ)) :
    AuxNs2594 U (fun i => t i • x i) (τ • z) := by
  have h1 : AuxNs2594 U (fun i => τ • x i) (τ • z) := by
    simp only [aux_sym_6440.eq_of_nnreal_lem_81 τ (aux_lem_25241 τ)]
    exact hx.comp (aux_lem_25241 τ) (by fun_prop)
  refine h1.of_dist_lem_15 ?_
  have e : ∀ i, dist (τ • x i) (t i • x i) = |(τ : ℝ) - t i| * aux_sym_2804 (x i) :=
    fun i => aux_sym_10020.dist_nnreal_fld _ _ _
  simp only [e]
  simpa using
    ((tendsto_const_nhds (x := (τ : ℝ))).sub (NNReal.tendsto_coe.2 ht)).abs.mul hx.tendsto_nhds_lem_254

theorem aux_sym_366 (hx : AuxNs2594 U x z) {c : I → ℝ} {γ : ℝ} (hc : Tendsto c 𝒰 (𝓝 γ)) :
    AuxNs2594 U (fun i => (x i).aux_sym_366 (c i)) (z.aux_sym_366 γ) := by
  have h1 : AuxNs2594 U (fun i => (x i).aux_sym_366 γ) (z.aux_sym_366 γ) := by
    simpa only [aux_sym_6440.aux_eq_lem_10516] using hx.box (AuxNs2594.const U γ)
  refine h1.of_dist_lem_15
    (squeeze_zero (fun i => dist_nonneg) (fun i => dist_le_lem_103 (x i) γ (c i)) ?_)
  simpa using ((tendsto_const_nhds (x := γ)).sub hc).abs.mul U.tendsto_nhds_lem_223.sqrt

private theorem aux_sym_224 {M : I → Type u} [∀ i, aux_sym_7861 (M i)] {N' : Type u} [aux_sym_7861 N']
    {U' : aux_sym_7861.AuxNs398 𝒰 M N'} {x' : ∀ i, aux_sym_6440 (M i)} {u v : aux_sym_6440 N'} (aux_sym_6589 : AuxNs2594 U' x' v)
    (hm : Tendsto (fun i => (x' i).aux_sym_181) 𝒰 (𝓝 u.aux_sym_181)) (hle : ∀ a, u.step a ≤ v.step a) :
    AuxNs2594 U' x' u := by
  have h_step_25479 := aux_eq_lem_7538 hle (tendsto_nhds_unique aux_sym_6589.tendsto_nhds_lem_186 hm).le
  exact aux_sym_6440.ext (funext fun a => eq_of_le_of_not_lt (hle a) fun hlt =>
    (AuxStruct315.strict hlt).ne (by rw [← aux_sym_6440.aux_eq_lem_3850, ← aux_sym_6440.aux_eq_lem_3850, h_step_25479])) ▸ aux_sym_6589

theorem aux_decl_211 {L' : I → Type u} [∀ i, aux_sym_7861 (L' i)] {N' : Type u} [aux_sym_7861 N']
    (U' : aux_sym_7861.AuxNs398 𝒰 L' N')
    (f : ∀ i, L i →o L' i) (aux_sym_6589 : ∀ i a, val (f i a) = val a) (ht : ∀ i, f i ⊤ = ⊤) (F : N →o N')
    (hV : ∀ a, val (F a) = val a) (hT : F ⊤ = ⊤) (hF : ∀ a, F (U.cls a) = U'.cls fun i => f i (a i))
    (hx : AuxNs2594 U x z) :
    AuxNs2594 U' (fun i => aux_decl_211 (f i) (aux_sym_6589 i) (ht i) (x i)) (aux_decl_211 F hV hT z) := by
  obtain ⟨v, h_step_756⟩ :=
    aux_exists_lem_240 U' (hx.aux_sym_6996.aux_lem_19640 (Eventually.of_forall fun i => aux_sym_6440.aux_eq_lem_5424 _ _ _ _))
  refine h_step_756.aux_sym_224 (by simpa only [aux_sym_6440.aux_eq_lem_4859] using hx.tendsto_nhds_lem_186) fun a => ?_
  rw [aux_sym_6440.aux_sym_824, h_step_756.step a, hx.step a, iInfDef_2]
  exact le_iInf₂ fun b hb => (F.monotone (aux_le_lem_3632 U x hb)).trans_eq (hF _)

theorem aux_lem_51 {L₀ : Type*} [aux_sym_7861 L₀] (f : ∀ i, L₀ →o L i) (aux_sym_6589 : ∀ i a, val (f i a) = val a)
    (ht : ∀ i, f i ⊤ = ⊤) (F : L₀ →o N) (hV : ∀ a, val (F a) = val a) (hT : F ⊤ = ⊤)
    (hF : ∀ a, F a = U.cls fun i => f i a) (z : aux_sym_6440 L₀) :
    AuxNs2594 U (fun i => aux_sym_6440.aux_decl_211 (f i) (aux_sym_6589 i) (ht i) z) (aux_sym_6440.aux_decl_211 F hV hT z) := by
  obtain ⟨v, h_step_756⟩ := aux_exists_lem_240 U (AuxNs2532.of_measure_eventually_lem (μ := z.aux_decl_3)
    (Eventually.of_forall fun i => aux_sym_6440.aux_eq_lem_5424 (f i) (aux_sym_6589 i) (ht i) z))
  refine h_step_756.aux_sym_224 (by simp only [aux_sym_6440.aux_eq_lem_4859]; exact tendsto_const_nhds) fun a => ?_
  rw [aux_sym_6440.aux_sym_824, h_step_756.step a, iInfDef_2]
  exact le_iInf₂ fun b hb => (F.monotone (z.anti (le_of_lt hb))).trans_eq (hF _)

end AuxNs2594
end aux_sym_4249.AuxNs6010
