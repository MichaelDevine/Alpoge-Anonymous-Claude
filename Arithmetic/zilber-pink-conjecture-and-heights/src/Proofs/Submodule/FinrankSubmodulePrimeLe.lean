import Proofs.Topology.ZmodPrimeEventually2
import Proofs.Measure.MeasurePrimeTendstoLe4
import Proofs.Measure.MeasurableMeasureSubgroup3

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.B
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_5167.G
open aux_sym_4249.AuxNs4096 (aux_sym_7815 aux_sym_2678 AuxStruct286)

theorem sum_le_of_list_lem_6 {α : Type} (l : List α) (F G : α → ℝ) (e : ℝ) (h : ∀ x ∈ l, |F x - G x| ≤ e) :
    |(l.map F).sum - (l.map G).sum| ≤ l.length * e := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 := h a List.mem_cons_self
    have h2 := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    have e1 : (List.map F (a :: l)).sum - (List.map G (a :: l)).sum =
        (F a - G a) + ((l.map F).sum - (l.map G).sum) := by
      simp only [List.map_cons, List.sum_cons]; ring
    rw [e1, List.length_cons]
    push_cast
    calc _ ≤ |F a - G a| + |(l.map F).sum - (l.map G).sum| := abs_add_le _ _
      _ ≤ e + l.length * e := add_le_add h1 h2
      _ = (l.length + 1) * e := by ring

theorem sum_le_of_list_lem_8 {α : Type} (l : List α) (F : α → ℝ) (e : ℝ) (h : ∀ x ∈ l, |F x| ≤ e) :
    |(l.map F).sum| ≤ l.length * e := by
  have := sum_le_of_list_lem_6 l F (fun _ => 0) e fun x hx => by rw [sub_zero]; exact h x hx
  have e0 : (l.map fun _ => (0 : ℝ)).sum = 0 := by simp
  rwa [e0, sub_zero] at this

theorem sum_eq_of_list_lem_4 {α : Type} (l : List α) (F : α → ℝ) (c : ℝ) :
    (l.map fun f => F f / c).sum = (l.map F).sum / c := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, add_div]

theorem aux_le_lem_9810 {x y X Y : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) : |x * y| ≤ X * Y := by
  rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

theorem aux_le_lem_3037 {x y z X Y Z : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ Y) (hz : |z| ≤ Z) : |x * y * z| ≤ X * Y * Z :=
  aux_le_lem_9810 (aux_le_lem_9810 hx hy) hz

theorem aux_le_lem_2930 {L D ℓ δ : ℝ} (hℓ : 0 < ℓ) (h : |L - ℓ * D| ≤ δ * ℓ) : |D - L / ℓ| ≤ δ := by
  have e : D - L / ℓ = (ℓ * D - L) / ℓ := by rw [sub_div, mul_div_cancel_left₀ _ hℓ.ne']
  rw [e, abs_div, abs_of_pos hℓ, div_le_iff₀ hℓ, abs_sub_comm]
  exact h

theorem sum_le_of_list_lem_14 {α : Type} (l : List α) (c aux_sym_7822 LT : α → ℝ) (A aux_sym_7836 ℓ : ℝ) (hℓ : 0 < ℓ)
    (h : A * aux_sym_7836 ≤ (l.map fun f => c f * (aux_sym_7822 f + LT f)).sum) :
    A * (aux_sym_7836 / ℓ) ≤ (l.map fun f => c f * (aux_sym_7822 f / ℓ + LT f / ℓ)).sum := by
  have e : (l.map fun f => c f * (aux_sym_7822 f / ℓ + LT f / ℓ)) = l.map fun f => c f * (aux_sym_7822 f + LT f) / ℓ :=
    List.map_congr_left fun f _ => by ring
  rw [e, sum_eq_of_list_lem_4, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right h hℓ.le

theorem sum_le_of_list_lem_13 {α : Type} (l : List α) (F : α → ℕ) (a : α) (h : a ∈ l) : F a ≤ (l.map F).sum := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega

theorem aux_le_lem_7341 {α : Type} (l : List α) (a a' g aux_sym_1780 aux_sym_1703 aux_sym_3815 aux_sym_5392 : α → ℝ) (γ aux_sym_4435 aux_sym_5977 k ε η : ℝ)
    (hg : ∀ f ∈ l, 0 ≤ g f ∧ g f ≤ k) (ha : ∀ f ∈ l, 0 ≤ a f ∧ a f ≤ 2) (ha' : ∀ f ∈ l, |a' f - a f| ≤ ε)
    (hP : ∀ f ∈ l, |aux_sym_3815 f - aux_sym_1780 f| ≤ η) (hT : ∀ f ∈ l, |aux_sym_5392 f - aux_sym_1703 f| ≤ η)
    (hP1 : ∀ f ∈ l, |aux_sym_3815 f| ≤ 1) (aux_sym_9572 : ∀ f ∈ l, |aux_sym_5392 f| ≤ 1) (hK1 : |aux_sym_5977| ≤ 1) (hK : |aux_sym_5977 - aux_sym_4435| ≤ η)
    (hγ : 0 ≤ γ ∧ γ ≤ k) (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (h : ((l.map fun f => a f * g f).sum - γ) * aux_sym_4435 ≤ (l.map fun f => a f * g f * (aux_sym_1780 f + aux_sym_1703 f)).sum) :
    ((l.map fun f => a' f * g f).sum - γ) * aux_sym_5977 ≤ (l.map fun f => a' f * g f * (aux_sym_3815 f + aux_sym_5392 f)).sum +
      ((l.length : ℝ) * (ε * k) + ((l.length : ℝ) * (2 * k) + k) * η +
        (l.length : ℝ) * (ε * k * 2 + 2 * k * (η + η))) := by
  have hk : 0 ≤ k := hγ.1.trans hγ.2
  have e1 : |(l.map fun f => a' f * g f).sum - (l.map fun f => a f * g f).sum| ≤ l.length * (ε * k) :=
    sum_le_of_list_lem_6 l _ _ _ fun f hf => by
      rw [← sub_mul, abs_mul, abs_of_nonneg (hg f hf).1]
      exact mul_le_mul (ha' f hf) (hg f hf).2 (hg f hf).1 hε
  have e2 : |(l.map fun f => a f * g f).sum| ≤ l.length * (2 * k) :=
    sum_le_of_list_lem_8 l _ _ fun f hf => by
      rw [abs_of_nonneg (mul_nonneg (ha f hf).1 (hg f hf).1)]
      exact mul_le_mul (ha f hf).2 (hg f hf).2 (hg f hf).1 (by norm_num)
  have aux_sym_755 := sum_le_of_list_lem_6 l (fun f => a' f * g f * (aux_sym_3815 f + aux_sym_5392 f)) (fun f => a f * g f * (aux_sym_1780 f + aux_sym_1703 f))
    (ε * k * 2 + 2 * k * (η + η)) fun f hf => by
      have aux_sym_2758 : a' f * g f * (aux_sym_3815 f + aux_sym_5392 f) - a f * g f * (aux_sym_1780 f + aux_sym_1703 f) =
          (a' f - a f) * g f * (aux_sym_3815 f + aux_sym_5392 f) + a f * g f * ((aux_sym_3815 f - aux_sym_1780 f) + (aux_sym_5392 f - aux_sym_1703 f)) := by ring
      have hg' : |g f| ≤ k := by rw [abs_of_nonneg (hg f hf).1]; exact (hg f hf).2
      have aux_sym_2090 : |a f| ≤ 2 := by rw [abs_of_nonneg (ha f hf).1]; exact (ha f hf).2
      have hs : |aux_sym_3815 f + aux_sym_5392 f| ≤ 2 := (abs_add_le _ _).trans (by linarith [hP1 f hf, aux_sym_9572 f hf])
      have hd : |(aux_sym_3815 f - aux_sym_1780 f) + (aux_sym_5392 f - aux_sym_1703 f)| ≤ η + η := (abs_add_le _ _).trans (add_le_add (hP f hf) (hT f hf))
      rw [aux_sym_2758]
      exact (abs_add_le _ _).trans (add_le_add (aux_le_lem_3037 (ha' f hf) hg' hs) (aux_le_lem_3037 aux_sym_2090 hg' hd))
  have aux_sym_2945 : |((l.map fun f => a' f * g f).sum - (l.map fun f => a f * g f).sum) * aux_sym_5977| ≤ l.length * (ε * k) * 1 :=
    aux_le_lem_9810 e1 hK1
  have h_step_3559 : |(l.map fun f => a f * g f).sum - γ| ≤ l.length * (2 * k) + k := by
    rw [abs_le] at e2 ⊢; constructor <;> linarith [hγ.1, hγ.2]
  have aux_sym_769 := aux_le_lem_9810 h_step_3559 hK
  have h_step_7776 : ((l.map fun f => a' f * g f).sum - γ) * aux_sym_5977 - ((l.map fun f => a f * g f).sum - γ) * aux_sym_4435 =
      ((l.map fun f => a' f * g f).sum - (l.map fun f => a f * g f).sum) * aux_sym_5977 +
        ((l.map fun f => a f * g f).sum - γ) * (aux_sym_5977 - aux_sym_4435) := by ring
  rw [abs_le] at aux_sym_2945 aux_sym_769 aux_sym_755
  nlinarith [aux_sym_2945.1, aux_sym_2945.2, aux_sym_769.1, aux_sym_769.2, aux_sym_755.1, aux_sym_755.2]

def tendstoFilterDef (J : ℕ → ℝ) (aux_sym_5952 : Tendsto J atTop atTop) (n : ℕ) : AuxNs6363 :=
  ⟨hyperfilter ℕ, by rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite, J, aux_sym_5952, n⟩

def auxDef_5898 {V ι : Type} (y : ℕ → V → ι → ℤ) : V → ι → auxDef_283 := fun v l i => y i v l

theorem tendsto_nhds_le_of_eventually_lem {R : AuxNs6363} {z : ℕ → ℝ} {b c : ℝ}
    (h : ∀ᶠ i in (R.U : Filter ℕ), b * R.J i ≤ z i ∧ z i ≤ c * R.J i) (hb : 0 ≤ b) :
    Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 (R.aux_decl_53 z)) ∧ b ≤ R.aux_decl_53 z ∧ R.aux_decl_53 z ≤ c := by
  have hb' : ∀ᶠ i in (R.U : Filter ℕ), b ≤ z i / R.J i ∧ z i / R.J i ≤ c := by
    filter_upwards [h, (AuxNs6363.tendsto_filter_lem_9 (R := R)).eventually_gt_atTop 0] with i hi aux_sym_5952
    exact ⟨(le_div_iff₀ aux_sym_5952).2 hi.1, (div_le_iff₀ aux_sym_5952).2 hi.2⟩
  have ht : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 (R.aux_decl_53 z)) :=
    AuxNs6363.tendsto_nhds_of_eventually_lem (C := c) (hb'.mono fun i hi => (abs_of_nonneg (hb.trans hi.1)).trans_le hi.2)
  exact ⟨ht, ge_of_tendsto ht (hb'.mono fun _ hi => hi.1), le_of_tendsto ht (hb'.mono fun _ hi => hi.2)⟩

theorem aux_eq_zero_lem_992 {R : AuxNs6363} {z : ℕ → ℝ} (h0 : ∀ i, 0 ≤ z i) (h : ∀ i : ℕ, (i : ℝ) * z i ≤ R.J i)
    (aux_sym_5952 : ∀ i : ℕ, (i : ℝ) ≤ R.J i) : R.aux_decl_53 z = 0 := by
  unfold AuxNs6363.aux_decl_53
  refine AuxNs6363.aux_eq_lem_283 ?_
  have aux_sym_8118 : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ i := (eventually_ge_atTop 1).filter_mono R.hU
  refine squeeze_zero' ?_ ?_ (tendsto_one_div_atTop_nhds_zero_nat.mono_left R.hU)
  · filter_upwards [aux_sym_8118] with i hi
    exact div_nonneg (h0 i) ((Nat.cast_nonneg i).trans (aux_sym_5952 i))
  · filter_upwards [aux_sym_8118] with i hi
    have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
    have hJ' : 0 < R.J i := lt_of_lt_of_le (by linarith) (aux_sym_5952 i)
    rw [div_le_div_iff₀ hJ' (by linarith)]
    linarith [h i]

theorem exp_le_lem_201 (x : ℤ) : |(x : ℝ)| ≤ Real.exp (aux_sym_17 x) := by
  rw [aux_sym_17, Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]; exact le_max_right _ _

theorem aux_lem_26117 {R : AuxNs6363} (u : auxDef_283) (C : ℝ) (h : ∀ i, aux_sym_17 (u i) ≤ C * R.J i) : R.AuxNs408 u :=
  ⟨C, Eventually.of_forall fun i => by
    have := (exp_le_lem_201 (u i)).trans (Real.exp_le_exp.2 (h i))
    simpa [Int.cast_abs] using this⟩

theorem log_eq_lem_86 {x : ℤ} (hx : 0 < x) : Real.log ((x.toNat : ℕ) : ℝ) = aux_sym_17 x := by
  have h1 : ((x.toNat : ℕ) : ℝ) = (x : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hx.le
  have h_step_48525 : (1 : ℤ) ≤ x := by omega
  have h2 : (1 : ℝ) ≤ x := by exact_mod_cast h_step_48525
  rw [h1, aux_sym_17, abs_of_pos (by linarith), max_eq_right h2]

theorem le_of_prime_lem_83 {ι V : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) (N : ℝ)
    (y : V → ι → ℤ) (x x' : aux_sym_7815 (AuxNs4792 ι V)) : |aux_sym_8177 p dep N y x x'| ≤ 1 := by
  unfold aux_sym_8177
  generalize x.eval (auxDef_2058 p dep N y) = A
  generalize x'.eval (auxDef_2058 p dep N y) = B
  have h1 : Module.finrank (aux_sym_1256.aux_sym_7932 p) B ≤ Module.finrank (aux_sym_1256.aux_sym_7932 p) ↥(A ⊔ B) :=
    Submodule.finrank_mono le_sup_right
  have h2 := Submodule.finrank_le (A ⊔ B)
  have h_step_48525 := (Nat.cast_le (α := ℝ)).2 h1
  have h2' := (Nat.cast_le (α := ℝ)).2 h2
  have h0 := Nat.cast_nonneg (α := ℝ) (Module.finrank (aux_sym_1256.aux_sym_7932 p) B)
  rw [abs_le, AuxNs4096.finrankSubmoduleDef_10]
  constructor
  · exact le_trans (by norm_num) (div_nonneg (by linarith) (Nat.cast_nonneg _))
  · exact div_le_one_of_le₀ (by linarith) (Nat.cast_nonneg _)

theorem eventually_mem_of_filter_list_lem {α β : Type} {F : Filter β} (l : List α) {P : α → β → Prop}
    (h : ∀ a ∈ l, ∀ᶠ x in F, P a x) : ∀ᶠ x in F, ∀ a ∈ l, P a x := by
  induction l with
  | nil => exact Eventually.of_forall fun _ a ha => by simp at ha
  | cons b l ih =>
    filter_upwards [h b List.mem_cons_self, ih fun a ha => h a (List.mem_cons_of_mem _ ha)] with x hb hl
    intro a ha
    rcases List.mem_cons.1 ha with rfl | ha
    exacts [hb, hl a ha]

theorem of_list_lem_41 {α β : Type} {l : List α} {P : β → α → α → Prop} (h : ∀ b, l.Pairwise (P b)) :
    l.Pairwise (fun x x' => ∀ b, P b x x') := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a l ih =>
    exact List.pairwise_cons.2 ⟨fun x hx b => (List.pairwise_cons.1 (h b)).1 x hx,
      ih fun b => (List.pairwise_cons.1 (h b)).2⟩

def aux_sym_1882 (T : AuxNs4834) : List (aux_sym_7815 (AuxNs4792 T.ι T.V) × aux_sym_7815 (AuxNs4792 T.ι T.V)) :=
  T.rules.flatMap fun r => (r.S, r.K T.o) :: r.pl.flatMap fun f => [(r.S, f.P), (r.S, .atom (.t r.z {f.ϖ} r.θ))]

theorem aux_mem_lem_229 {T : AuxNs4834} {r : AuxNs441 T.ι T.V} (hr : r ∈ T.rules) : (r.S, r.K T.o) ∈ aux_sym_1882 T :=
  List.mem_flatMap.2 ⟨r, hr, List.mem_cons_self⟩
theorem aux_mem_lem_2227 {T : AuxNs4834} {r : AuxNs441 T.ι T.V} (hr : r ∈ T.rules) {f : AuxNs5604 T.ι T.V} (hf : f ∈ r.pl) :
    (r.S, f.P) ∈ aux_sym_1882 T :=
  List.mem_flatMap.2 ⟨r, hr, List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨f, hf, List.mem_cons_self⟩)⟩
theorem aux_mem_lem_1414 {T : AuxNs4834} {r : AuxNs441 T.ι T.V} (hr : r ∈ T.rules) {f : AuxNs5604 T.ι T.V} (hf : f ∈ r.pl) :
    (r.S, aux_sym_7815.atom (AuxNs4792.t r.z {f.ϖ} r.θ)) ∈ aux_sym_1882 T :=
  List.mem_flatMap.2 ⟨r, hr, List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨f, hf,
    List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩)⟩

theorem aux_le_lem_2223 {T : AuxNs4834} (hT : T.AuxNs406) {r : AuxNs441 T.ι T.V} (hr : r ∈ T.rules) :
    (0 ≤ r.γ ∧ r.γ ≤ T.k) ∧ ∀ f ∈ r.pl, f.P.AuxNs366 (AuxNs4792.AuxNs149 T.k) ∧ 0 ≤ f.g + r.θ ∧ f.g + r.θ ≤ T.k := by
  obtain ⟨-, hK, -⟩ := hT.rule r hr
  obtain ⟨h0, hl⟩ := (aux_sym_7815.aux_lem_4021 _ _ _).1 hK
  refine ⟨⟨h0.1.2.2.1, h0.1.2.2.2⟩, fun f hf => ?_⟩
  have h := hl _ (List.mem_map.2 ⟨f, hf, rfl⟩)
  exact ⟨h.1.mono fun a ha => ha.1, h.2.1.2.1, h.2.1.2.2⟩

theorem aux_mem_lem_619 {T : AuxNs4834} (hT : T.AuxNs406) :
    ∀ q ∈ aux_sym_1882 T, q.1.AuxNs366 (AuxNs4792.AuxNs149 T.k) ∧ q.2.AuxNs366 (AuxNs4792.AuxNs149 T.k) := by
  intro q hq
  obtain ⟨r, hr, hq⟩ := List.mem_flatMap.1 hq
  obtain ⟨hS, hK, -⟩ := hT.rule r hr
  rcases List.mem_cons.1 hq with rfl | hq
  · exact ⟨hS, hK.mono fun a ha => ha.1⟩
  · obtain ⟨f, hf, hq⟩ := List.mem_flatMap.1 hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact ⟨hS, ((aux_le_lem_2223 hT hr).2 f hf).1⟩
    · rw [List.mem_singleton] at hq
      subst hq
      exact ⟨hS, ⟨Finset.singleton_nonempty _, hS.2⟩⟩

section aux_sym_7939
variable {T : AuxNs4834} (hT : T.AuxNs406) {J : ℕ → ℝ} (aux_sym_5952 : Tendsto J atTop atTop) {y : ℕ → T.V → T.ι → ℤ}
  (hV : ∀ i : ℕ, (i : ℝ) ≤ J i ∧ T.Val i (J i) (y i))
include hT hV

theorem aux_le_lem_4294 (i : ℕ) (v : T.V) (l : T.ι) : aux_sym_17 (y i v l) ≤ 2 * J i := by
  have aux_sym_6142 : (0 : ℝ) < T.k := by exact_mod_cast hT.card.2.2
  have h_step_35628 : 0 ≤ J i := (Nat.cast_nonneg i).trans (hV i).1
  have ht := (hT.tau l).2
  have aux_sym_6640 : (0 : ℝ) < 1 / T.k := one_div_pos.2 aux_sym_6142
  exact ((hV i).2.adm v l).trans (mul_le_mul_of_nonneg_right (by linarith) h_step_35628)

theorem aux_lem_5243 (v : T.V) : AuxNs331 (tendstoFilterDef J aux_sym_5952 T.n) T.τ (auxDef_5898 y v) := by
  intro l
  have aux_sym_6142 : (0 : ℝ) < T.k := by exact_mod_cast hT.card.2.2
  have aux_sym_6640 : (0 : ℝ) < 1 / T.k := one_div_pos.2 aux_sym_6142
  refine ⟨aux_lem_26117 _ 2 fun i => aux_le_lem_4294 hT hV i v l, ?_⟩
  have := (tendsto_nhds_le_of_eventually_lem (R := tendstoFilterDef J aux_sym_5952 T.n) (z := fun i => aux_sym_17 (y i v l)) (b := 0) (c := T.τ l - 1 / T.k)
    (Eventually.of_forall fun i => ⟨by rw [zero_mul]; exact Real.log_nonneg (le_max_left _ _),
      (hV i).2.adm v l⟩) le_rfl).2.2
  exact lt_of_le_of_lt this (by linarith)

theorem aux_lem_20204 (v : T.V) (aux_sym_6589 : v ∈ T.small) : G.logDef_61 (tendstoFilterDef J aux_sym_5952 T.n) (auxDef_5898 y v) := fun l =>
  ⟨aux_lem_26117 _ 2 fun i => aux_le_lem_4294 hT hV i v l,
    aux_eq_zero_lem_992 (fun i => Real.log_nonneg (le_max_left _ _)) (fun i => (hV i).2.small v aux_sym_6589 l) fun i => (hV i).1⟩

theorem aux_eq_zero_lem_1898 : auxDef_5898 y T.o = 0 := by
  funext l i
  show y i T.o l = 0
  rw [(hV i).2.zero]
  rfl

theorem aux_eq_zero_lem_1498 {r : AuxNs441 T.ι T.V} (hr : r ∈ T.rules) (l : T.ι) :
    r.ω l = T.τ l ∨ r.ω l = 0 ∧ auxDef_5898 y r.z l = 0 := by
  by_cases h : r.ω l = T.τ l
  · exact Or.inl h
  · exact Or.inr ⟨(((hV 0).2.wt r hr l).resolve_left h).1,
      funext fun i => (((hV i).2.wt r hr l).resolve_left h).2⟩

theorem aux_lt_lem_908 {r : AuxNs441 T.ι T.V} (hr : r ∈ T.rules) {f : AuxNs5604 T.ι T.V} (hf : f ∈ r.pl) (i : ℕ) :
    0 < y i r.z f.ϖ :=
  (((hV i).2.aux_sym_734 r hr).1 f hf).1

theorem tendsto_nhds_le_lem_6 {r : AuxNs441 T.ι T.V} (hr : r ∈ T.rules) {f : AuxNs5604 T.ι T.V} (hf : f ∈ r.pl) :
    Tendsto (fun i => aux_sym_17 (y i r.z f.ϖ) / J i) ((tendstoFilterDef J aux_sym_5952 T.n).U : Filter ℕ)
        (𝓝 ((aux_sym_360.fin (auxDef_8869 (auxDef_5898 y) r.z f.ϖ)).depth (tendstoFilterDef J aux_sym_5952 T.n))) ∧
      1 / (T.k : ℝ) ≤ (aux_sym_360.fin (auxDef_8869 (auxDef_5898 y) r.z f.ϖ)).depth (tendstoFilterDef J aux_sym_5952 T.n) ∧
      (aux_sym_360.fin (auxDef_8869 (auxDef_5898 y) r.z f.ϖ)).depth (tendstoFilterDef J aux_sym_5952 T.n) ≤ (T.τ f.ϖ - 1 / T.k) / 2 := by
  have aux_sym_6142 : (0 : ℝ) < T.k := by exact_mod_cast hT.card.2.2
  have e : (aux_sym_360.fin (auxDef_8869 (auxDef_5898 y) r.z f.ϖ)).depth (tendstoFilterDef J aux_sym_5952 T.n) = (tendstoFilterDef J aux_sym_5952 T.n).aux_decl_53 fun i => aux_sym_17 (y i r.z f.ϖ) := by
    unfold aux_sym_360.depth
    congr 1
    funext i
    exact log_eq_lem_86 (aux_lt_lem_908 hT hV hr hf i)
  have hb : ∀ i, 1 / (T.k : ℝ) * (tendstoFilterDef J aux_sym_5952 T.n).J i ≤ aux_sym_17 (y i r.z f.ϖ) ∧
      aux_sym_17 (y i r.z f.ϖ) ≤ (T.τ f.ϖ - 1 / T.k) / 2 * (tendstoFilterDef J aux_sym_5952 T.n).J i := by
    intro i
    obtain ⟨-, h1, h2⟩ := ((hV i).2.aux_sym_734 r hr).1 f hf
    show 1 / (T.k : ℝ) * J i ≤ _ ∧ _ ≤ (T.τ f.ϖ - 1 / T.k) / 2 * J i
    constructor
    · rw [one_div_mul_eq_div]; exact h1
    · linarith
  rw [e]
  exact tendsto_nhds_le_of_eventually_lem (Eventually.of_forall hb) (one_div_pos.2 aux_sym_6142).le

theorem aux_lem_11948 {r : AuxNs441 T.ι T.V} (hr : r ∈ T.rules) {f : AuxNs5604 T.ι T.V} (hf : f ∈ r.pl) :
    (aux_sym_360.fin (auxDef_8869 (auxDef_5898 y) r.z f.ϖ)).AuxNs149 (tendstoFilterDef J aux_sym_5952 T.n) := by
  have aux_sym_6142 : (0 : ℝ) < T.k := by exact_mod_cast hT.card.2.2
  refine ⟨?_, ?_, fun _ h => by cases h⟩
  · filter_upwards [(eventually_ge_atTop 1).filter_mono (tendstoFilterDef J aux_sym_5952 T.n).hU] with i hi
    show 2 ≤ (y i r.z f.ϖ).toNat
    have hp := aux_lt_lem_908 hT hV hr hf i
    obtain ⟨-, h1, -⟩ := ((hV i).2.aux_sym_734 r hr).1 f hf
    by_contra hlt
    have h_step_48525 : y i r.z f.ϖ = 1 := by omega
    rw [h_step_48525] at h1
    have e1 : aux_sym_17 1 = 0 := by simp [aux_sym_17]
    rw [e1] at h1
    have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
    have : 0 < J i / T.k := div_pos (by linarith [(hV i).1]) aux_sym_6142
    linarith
  · refine aux_lem_26117 _ 2 fun i => ?_
    show aux_sym_17 (((y i r.z f.ϖ).toNat : ℕ) : ℤ) ≤ 2 * J i
    rw [Int.toNat_of_nonneg (aux_lt_lem_908 hT hV hr hf i).le]
    exact aux_le_lem_4294 hT hV i _ _

theorem aux_lem_3714 {r : AuxNs441 T.ι T.V} (hr : r ∈ T.rules) :
    r.pl.Pairwise (fun f f' => (aux_sym_360.fin (auxDef_8869 (auxDef_5898 y) r.z f.ϖ)).AuxNs5081 (tendstoFilterDef J aux_sym_5952 T.n) (.fin (auxDef_8869 (auxDef_5898 y) r.z f'.ϖ))) := by
  have h_step_38512 := of_list_lem_41 (fun i => ((hV i).2.aux_sym_734 r hr).2)
  refine h_step_38512.imp_of_mem @fun f f' hf hf' h => ?_
  show ∀ᶠ i in ((tendstoFilterDef J aux_sym_5952 T.n).U : Filter ℕ), Nat.Coprime (auxDef_8869 (auxDef_5898 y) r.z f.ϖ i) (auxDef_8869 (auxDef_5898 y) r.z f'.ϖ i)
  refine Eventually.of_forall fun i => ?_
  show Nat.Coprime (y i r.z f.ϖ).toNat (y i r.z f'.ϖ).toNat
  rw [← Nat.isCoprime_iff_coprime, Int.toNat_of_nonneg (aux_lt_lem_908 hT hV hr hf i).le,
    Int.toNat_of_nonneg (aux_lt_lem_908 hT hV hr hf' i).le]
  exact h i

end aux_sym_7939

theorem sum_le_lem_297 {T : AuxNs4834} (hT : T.AuxNs406) {r : AuxNs441 T.ι T.V} (hr : r ∈ T.rules) {𝔏 : Type} [aux_sym_7861 𝔏]
    (ev : aux_sym_7815 (AuxNs4792 T.ι T.V) → 𝔏) (D : aux_sym_7815 (AuxNs4792 T.ι T.V) → aux_sym_7815 (AuxNs4792 T.ι T.V) → ℝ)
    (hD : ∀ x x', |D x x'| ≤ 1) (a a' : AuxNs5604 T.ι T.V → ℝ) {ℓ δ : ℝ} {m : ℕ} (hℓ : 0 < ℓ)
    (hp : ∀ q ∈ aux_sym_1882 T, |AuxStruct315.rel (ev q.1) (ev q.2) - ℓ * D q.1 q.2| ≤ δ * ℓ)
    (h_step_39066 : ((r.pl.map fun f => a f * f.g).sum - r.γ) * AuxStruct315.rel (ev r.S) (ev (r.K T.o)) ≤
      (r.pl.map fun f => a f * f.g *
        (AuxStruct315.rel (ev r.S) (ev f.P) + AuxStruct315.rel (ev r.S) (ev (.atom (.t r.z {f.ϖ} r.θ))))).sum)
    (hd : ∀ f ∈ r.pl, |a' f - a f| ≤ δ)
    (ha : ∀ f ∈ r.pl, 1 / (T.k : ℝ) ≤ a f ∧ a f ≤ (T.τ f.ϖ - 1 / T.k) / 2)
    (h_step_52427 : δ = 1 / (10 * T.k * T.k * (m + 1))) (hm : m = (T.rules.map fun r => r.pl.length).sum) :
    ((r.pl.map fun f => a' f * f.g).sum - r.γ) * D r.S (r.K T.o) ≤
      (r.pl.map fun f => a' f * f.g * (D r.S f.P + D r.S (.atom (.t r.z {f.ϖ} r.θ)))).sum + 1 / T.k := by
  have aux_sym_6142 : (0 : ℝ) < T.k := by exact_mod_cast hT.card.2.2
  have aux_sym_6640 : (0 : ℝ) < 1 / T.k := one_div_pos.2 aux_sym_6142
  have hδ : 0 < δ := by rw [h_step_52427]; positivity
  have hlen : (r.pl.length : ℝ) ≤ m := by rw [hm]; exact_mod_cast sum_le_of_list_lem_13 T.rules (fun r => r.pl.length) r hr
  have h_step_19372 := aux_le_lem_2223 hT hr
  have hθ := (hT.rule r hr).1.2
  have ap : ∀ q ∈ aux_sym_1882 T, |D q.1 q.2 - AuxStruct315.rel (ev q.1) (ev q.2) / ℓ| ≤ δ := fun q hq => aux_le_lem_2930 hℓ (hp q hq)
  have hτ2 : ∀ l, (T.τ l : ℝ) < 2 := fun l => lt_of_le_of_lt (hT.tau l).2 (by linarith)
  have key := aux_le_lem_7341 r.pl a a' (fun f => f.g) (fun f => AuxStruct315.rel (ev r.S) (ev f.P) / ℓ)
    (fun f => AuxStruct315.rel (ev r.S) (ev (.atom (.t r.z {f.ϖ} r.θ))) / ℓ)
    (fun f => D r.S f.P) (fun f => D r.S (.atom (.t r.z {f.ϖ} r.θ)))
    r.γ (AuxStruct315.rel (ev r.S) (ev (r.K T.o)) / ℓ) (D r.S (r.K T.o)) T.k δ δ
    (fun f hf => ⟨((hT.rule r hr).2.2 f hf).2, by linarith [((h_step_19372.2 f hf).2.2), hθ.1]⟩)
    (fun f hf => ⟨aux_sym_6640.le.trans (ha f hf).1, by linarith [(ha f hf).2, hτ2 f.ϖ]⟩)
    hd (fun f hf => ap _ (aux_mem_lem_2227 hr hf)) (fun f hf => ap _ (aux_mem_lem_1414 hr hf))
    (fun f hf => hD _ _) (fun f hf => hD _ _) (hD _ _)
    (ap _ (aux_mem_lem_229 hr)) h_step_19372.1 hδ.le hδ.le
    (sum_le_of_list_lem_14 r.pl (fun f => a f * f.g) _ _ _ _ ℓ hℓ h_step_39066)
  refine key.trans (add_le_add le_rfl ?_)
  have e1 : (r.pl.length : ℝ) * (δ * T.k) + ((r.pl.length : ℝ) * (2 * T.k) + T.k) * δ +
      (r.pl.length : ℝ) * (δ * T.k * 2 + 2 * T.k * (δ + δ)) = δ * (T.k * (9 * r.pl.length + 1)) := by ring
  have e2 : δ * (T.k * (10 * ((m : ℝ) + 1))) = 1 / T.k := by
    rw [h_step_52427]; field_simp
  rw [e1, ← e2]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) aux_sym_6142.le) hδ.le

theorem aux_lem_17229 (X : aux_sym_2678) : auxDef_13123 X := by
  intro hL hA hR T hT J y M hV
  have aux_sym_6142 : (0 : ℝ) < T.k := by exact_mod_cast hT.card.2.2
  have aux_sym_6640 : (0 : ℝ) < 1 / T.k := one_div_pos.2 aux_sym_6142
  have hV' : ∀ i : ℕ, (i : ℝ) ≤ J i ∧ T.Val i (J i) (y i) := fun i => ⟨(hV i).1, (hV i).2.1⟩
  have aux_sym_5952 : Tendsto J atTop atTop := tendsto_atTop_mono (fun i => (hV i).1) tendsto_natCast_atTop_atTop
  have hτ2 : ∀ l, (T.τ l : ℝ) < 2 := fun l => lt_of_le_of_lt (hT.tau l).2 (by linarith)
  have hτ' : ∀ l, 0 < T.τ l ∧ T.τ l < 2 := fun l =>
    ⟨by exact_mod_cast lt_of_lt_of_le (by positivity) (hT.tau l).1, by exact_mod_cast hτ2 l⟩
  obtain ⟨W⟩ := hL (tendstoFilterDef J aux_sym_5952 T.n) T.dep T.τ hT.ne (fun l => hT.dep l) hτ'
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = (T.rules.map fun r => r.pl.length).sum := ⟨_, rfl⟩
  obtain ⟨δ, h_step_52427⟩ : ∃ δ : ℝ, δ = 1 / (10 * T.k * T.k * (m + 1)) := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [h_step_52427]; positivity
  obtain ⟨s, hs⟩ := hA (tendstoFilterDef J aux_sym_5952 T.n) T.dep T.τ W T.k (auxDef_5898 y) (aux_sym_1882 T) δ hT.ne (fun l => hT.dep l)
    (fun l => (hτ' l).1) (aux_lem_5243 hT aux_sym_5952 hV') (aux_mem_lem_619 hT) hδ
  have h_step_32379 := fun r (hr : r ∈ T.rules) => hR (tendstoFilterDef J aux_sym_5952 T.n) T.dep T.τ W s T.k (auxDef_5898 y) T.o T.small r hT.ne
    (fun l => hT.dep l) hτ' (aux_lem_5243 hT aux_sym_5952 hV') (aux_eq_zero_lem_1898 hT hV') (aux_lem_20204 hT aux_sym_5952 hV') (hT.rule r hr).1
    (hT.rule r hr).2.1 (aux_eq_zero_lem_1498 hT hV' hr)
    (fun f hf => ⟨((hT.rule r hr).2.2 f hf).1, ((hT.rule r hr).2.2 f hf).2, aux_lt_lem_908 hT hV' hr hf,
      aux_lem_11948 hT aux_sym_5952 hV' hr hf, lt_of_lt_of_le aux_sym_6640 (tendsto_nhds_le_lem_6 hT aux_sym_5952 hV' hr hf).2.1,
      by linarith [(tendsto_nhds_le_lem_6 hT aux_sym_5952 hV' hr hf).2.2]⟩) (aux_lem_3714 hT aux_sym_5952 hV' hr)
  have hU : ∀ᶠ i in ((tendstoFilterDef J aux_sym_5952 T.n).U : Filter ℕ), ∀ r ∈ T.rules, ∀ f ∈ r.pl,
      |aux_sym_17 (y i r.z f.ϖ) / J i - (aux_sym_360.fin (auxDef_8869 (auxDef_5898 y) r.z f.ϖ)).depth (tendstoFilterDef J aux_sym_5952 T.n)| ≤ δ := by
    refine eventually_mem_of_filter_list_lem T.rules (P := fun r i => ∀ f ∈ r.pl,
      |aux_sym_17 (y i r.z f.ϖ) / J i - (aux_sym_360.fin (auxDef_8869 (auxDef_5898 y) r.z f.ϖ)).depth (tendstoFilterDef J aux_sym_5952 T.n)| ≤ δ) fun r hr => ?_
    refine eventually_mem_of_filter_list_lem r.pl (P := fun f i =>
      |aux_sym_17 (y i r.z f.ϖ) / J i - (aux_sym_360.fin (auxDef_8869 (auxDef_5898 y) r.z f.ϖ)).depth (tendstoFilterDef J aux_sym_5952 T.n)| ≤ δ) fun f hf => ?_
    exact (Metric.tendsto_nhds.1 (tendsto_nhds_le_lem_6 hT aux_sym_5952 hV' hr hf).1 δ hδ).mono fun i hi => by
      rw [Real.dist_eq] at hi; exact hi.le
  have h_step_14986 := (tendstoFilterDef J aux_sym_5952 T.n).tendsto_filter_lem_3.eventually hU
  have hnd := (tendstoFilterDef J aux_sym_5952 T.n).eventually_of_filter_lem M (aux_lem_26117 M T.k fun i => (hV i).2.2.2)
    (Eventually.of_forall fun i => (hV i).2.2.1)
  have h_step_34892 := (W.aux_sym_7269.const_mul_atTop s.aux_sym_2120).eventually_ge_atTop ((T.k : ℝ) + 1)
  obtain ⟨p, ⟨ℓ, hℓ, hp⟩, hd, h_step_12245, aux_sym_4595, hbg⟩ := (hs.and (h_step_14986.and (hnd.and ((W.small s.N).and h_step_34892)))).exists
  have hN1 : (1 : ℝ) ≤ s.N * W.σ p := by linarith
  have hpk : (T.k : ℝ) + 1 ≤ ((p.2 : ℕ) : ℝ) := hbg.trans ((le_self_pow₀ hN1 three_ne_zero).trans aux_sym_4595)
  refine ⟨p.1, (p.2 : ℕ), ⟨p.2.2⟩, s.N * W.σ p, h_step_12245, ?_, by linarith, aux_sym_4595, ?_⟩
  · have : (T.k : ℝ) < ((p.2 : ℕ) : ℝ) := by linarith
    exact_mod_cast this
  intro r hr
  exact sum_le_lem_297 hT hr (W.eval s (auxDef_5898 y)) (aux_sym_8177 (p.2 : ℕ) T.dep (s.N * W.σ p) (y p.1)) (fun x x' => le_of_prime_lem_83 _ _ _ _ _ _)
    (fun f => (aux_sym_360.fin (auxDef_8869 (auxDef_5898 y) r.z f.ϖ)).depth (tendstoFilterDef J aux_sym_5952 T.n)) (fun f => aux_sym_17 (y p.1 r.z f.ϖ) / J p.1) hℓ hp
    (h_step_32379 r hr) (fun f hf => hd r hr f hf) (fun f hf => (tendsto_nhds_le_lem_6 hT aux_sym_5952 hV' hr hf).2) h_step_52427 hm

end aux_sym_5167.B
