module

public import Proofs.Measure.MeasureFilterNnrealLe16
public import Proofs.Measure.MeasureTendstoNhdsLe9
public import Proofs.Measure.MeasureTendstoNhdsLe10
public import Proofs.Measure.MeasureTendstoEventuallyEq5
public import Proofs.Measure.MeasureFilterNnreal15
public import Proofs.Measure.MeasureZmodEventuallyDefs4
public import Proofs.Measure.MeasureCoprimeFilter

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.AuxNs4096
open AuxNs1028 AuxNs1028.AuxStruct10 AuxStruct315

variable {R : AuxNs6363}

def auxDef_3697 (S : AuxStruct10 R) (hn : 0 < R.n) : AuxNs2914 R (fun _ => 1) (fun _ => 1) fun _ => 2 :=
  S.aux_sym_5317 hn (fun _ => ⟨one_pos, le_rfl, rfl, Nat.coprime_one_left 1⟩) (AuxNs6363.aux_lem_2524 _)

structure AuxStruct29 (X : aux_sym_2678) (R : AuxNs6363) (τ : Fin 7 → ℝ≥0) where
  S : AuxNs392 X R
  hn : 0 < R.n
  hτ : ∀ l, 0 < τ l ∧ τ l < 2
  Z : AuxStruct196 R.n → auxDef_6683
  aux_sym_662 : R.AuxNs212 Z (aux_sym_10243 R τ)
  E : ∀ p : ℕ × Nat.Primes, AuxStruct196 R.n → aux_sym_1797 → ZMod ((p.2 : ℕ) ^ R.n)
  hat : R.aux_sym_7357 Z E

namespace AuxStruct29
variable {X : aux_sym_2678} {τ : Fin 7 → ℝ≥0} (d : AuxStruct29 X R τ)

abbrev T : AuxStruct10 R := d.S.toAuxStruct10
def s : ℝ := √d.T.κ
def aux_sym_283 (y : aux_sym_3628 auxDef_283) (s t : aux_sym_788 R.n → ℝ≥0) : d.T.X := aux_sym_7325 (auxDef_3697 d.T d.hn) d.Z y s t
def aux_decl_88 (y : aux_sym_3628 auxDef_283) : d.T.X := d.aux_sym_283 y (fun β => τ β.aux_sym_73) 0
def val (x : AuxNs470 (aux_sym_3628 auxDef_283) R.n) : d.T.aux_sym_2816 := (d.T.aux_sym_240 (d.aux_sym_283 x.y x.s x.t)).step (x.β * d.s)
def AuxNs458 (z : aux_sym_3628 auxDef_283) : Set d.T.aux_sym_2816 := {U | ∃ V, d.T.aux_sym_205 V = U ∧ d.T.AuxNs458 (d.aux_decl_88 z) V}
def aux_sym_9982 (u : ℕ → ℕ) (g : ℝ) (U U' : d.T.aux_sym_2816) : ℝ :=
    d.T.aux_sym_272 u (g * d.s) (d.T.aux_sym_249 U) (d.T.aux_sym_249 U') / d.s
def σ (p : ℕ × Nat.Primes) : ℝ := √(d.T.aux_sym_4428 p.1)

theorem aux_lt_lem_736 : 0 < d.s :=
  Real.sqrt_pos.2 d.T.fld_2002

include d in
theorem aux_lem_26118 : aux_sym_7570 R τ 0 :=
  aux_lem_14784 fun l => (d.hτ l).1

variable {y z : aux_sym_3628 auxDef_283} {u : ℕ → ℕ} {g : ℝ}

theorem top (hy : aux_sym_7570 R τ y) : d.T.aux_decl_135.Top (P₀ R) (d.aux_decl_88 y) :=
  aux_sym_1969 (W := auxDef_3697 d.T d.hn) d.hn d.hτ d.aux_sym_662 hy aux_eq_lem_10881.1 aux_eq_lem_10881.2

theorem eq_of_nnreal_lem_94 (hy : aux_sym_7570 R τ y) {s t : aux_sym_788 R.n → ℝ≥0} (h : ∀ β, s β ≤ t β ∨ y β.aux_sym_73 = 0) :
    d.aux_sym_283 y s t = d.aux_sym_283 0 s t :=
  aux_sym_455 d.hn d.hτ d.aux_sym_662 hy h

theorem aux_eq_lem_15556 (hy : aux_sym_7570 R τ y) (s s' t t' : aux_sym_788 R.n → ℝ≥0) :
    d.aux_sym_283 y (s + s') (t + t') = d.aux_sym_283 y s t ⊞ d.aux_sym_283 y s' t' :=
  aux_sym_8384 d.hn d.hτ d.aux_sym_662 hy s s' t t'

theorem aux_sym_2531 (hy : aux_sym_7570 R τ y) (ξ : ℝ≥0) (s t : aux_sym_788 R.n → ℝ≥0) :
    d.aux_sym_283 y (ξ • s) (ξ • t) = ξ • d.aux_sym_283 y s t :=
  aux_sym_6005 d.hn d.hτ d.aux_sym_662 hy ξ s t

theorem eq_of_nnreal_lem_158 (hy : aux_sym_7570 R τ y) (s t : aux_sym_788 R.n → ℝ≥0) :
    d.T.D (d.aux_sym_283 y s t) = aux_sym_6129 (d.aux_sym_283 y s t) (d.aux_decl_88 y) :=
  aux_sym_4313 (W := auxDef_3697 d.T d.hn) d.hn d.hτ d.aux_sym_662 hy s t

theorem aux_lem_17077 (hy : aux_sym_7570 R τ y) (s t : aux_sym_788 R.n → ℝ≥0) : aux_sym_6129 (d.aux_sym_283 y s 0) (d.aux_sym_283 y 0 t) = 0 :=
  aux_sym_6221 d.hn d.hτ d.aux_sym_662 hy s t

theorem aux_sym_7026 (hy : aux_sym_7570 R τ y) (t : aux_sym_788 R.n → ℝ≥0) :
    d.T.aux_decl_135.AuxNs465 (P₀ R) (d.aux_decl_88 y) (d.aux_sym_283 y 0 t) :=
  aux_sym_8129 (W := auxDef_3697 d.T d.hn) d.hn d.aux_sym_662 hy aux_eq_lem_10881.1 (aux_eq_lem_10881.2 ▸ one_pos) _ _ _ _

theorem aux_lem_28424 (hy : aux_sym_7570 R τ y) (s t : aux_sym_788 R.n → ℝ≥0) :
    d.T.aux_sym_22 (d.aux_sym_283 y s t) fun p => d.T.ζ p (aux_sym_53 (aux_sym_81 p.1 ((p.2 : ℕ) ^ R.n) y) (d.E p)) (wt s t) :=
  d.T.aux_lem_29677 (fun α => ⟨_, (aux_sym_2089 d.aux_sym_662 hy).aux_sym_10048 α⟩) (aux_sym_5322 d.hat) _

theorem aux_decl_22 {x : AuxNs470 (aux_sym_3628 auxDef_283) R.n} (hy : aux_sym_7570 R τ x.y) (hx : x.AuxNs11) :
    Continuous fun c => aux_sym_4249.val ((d.T.aux_sym_240 (d.aux_sym_283 x.y x.s x.t)).step c) :=
  (d.aux_lem_28424 hy _ _).continuous_of_eventually_lem ((aux_sym_10600 d.hn d.hτ d.aux_sym_662 hy).not.2 (not_and_or.2 hx)) <|
    (d.S.normal.and (aux_sym_5322 d.hat).1).mono fun _ h => h.1 _ _ h.2

theorem aux_sym_1162 (x : AuxNs470 (aux_sym_3628 auxDef_283) R.n) (hy : aux_sym_7570 R τ x.y) (hx : x.AuxNs11) :
    d.val x ∈ d.AuxNs458 x.y := by
  have e : d.T.aux_sym_5482 (d.aux_sym_283 x.y x.s x.t) (d.aux_decl_88 x.y) = d.T.D _ := (d.top hy _).antisymm <|
    (d.eq_of_nnreal_lem_158 hy _ _).trans_le (d.T.aux_decl_135.aux_sym_10076 _ _ _ AuxStruct10.aux_eq_lem_10881.1)
  obtain ⟨V, hV, h⟩ := d.T.aux_lem_2432 _ (d.aux_decl_22 hy hx).continuousAt (d.top hy) e
  exact ⟨V, hV, h _ (d.top hy) e⟩

theorem aux_sym_10708 (y : aux_sym_3628 ℤ) : d.AuxNs458 (fun l => (y l : auxDef_283)) = d.AuxNs458 0 :=
  Set.ext fun _ => exists_congr fun _ => and_congr_right fun _ => d.T.aux_iff_lem_1326 <|
    aux_eq_lem_15829 (W := auxDef_3697 d.T d.hn) d.hn d.hτ d.aux_sym_662 (AuxStruct10.aux_sym_226 _)
      AuxStruct10.aux_eq_lem_10881.1 AuxStruct10.aux_eq_lem_10881.2 y

theorem aux_sym_161 (t : aux_sym_788 R.n → ℝ≥0) (U : d.T.aux_sym_2816) 
    (h : ∀ β, U ≤ d.val ⟨0, 0, Pi.single β 1, 0⟩) :
    U ≤ d.val ⟨0, 0, t, 0⟩ := by
  let P := fun t => U ≤ (d.T.aux_sym_240 (d.aux_sym_283 0 0 t)).step 0
  have hz : P 0 := by
    have h0 : d.aux_sym_283 0 0 0 = 0 := (aux_sym_10600 d.hn d.hτ d.aux_sym_662 d.aux_lem_26118).2 ⟨rfl, rfl⟩
    show U ≤ _
    rw [h0, d.T.aux_lem_21358.aux_sym_256, aux_sym_6440.aux_sym_8603]; simp
  have e : t = ∑ β, t β • Pi.single β 1 := by ext; simp [Pi.single_apply]
  show U ≤ (d.T.aux_sym_240 (d.aux_sym_283 0 0 t)).step (0 * d.s)
  rw [zero_mul, e]
  refine Finset.sum_induction _ P (fun a b ha hb => ?_) hz fun β _ => ?_
  · have := d.aux_eq_lem_15556 d.aux_lem_26118 0 0 a b
    rw [add_zero] at this
    show U ≤ _
    rw [this, d.T.aux_lem_21358.box, ← add_zero (0 : ℝ)]
    exact (le_inf ha hb).trans (aux_sym_6440.aux_le_lem_5322 _ _ _ _)
  rcases eq_or_ne (t β) 0 with h0 | h0
  · rwa [h0, zero_smul]
  have := d.aux_sym_2531 d.aux_lem_26118 (t β) 0 (Pi.single β 1)
  rw [smul_zero] at this
  show U ≤ _
  rw [this, d.T.aux_lem_21358.smul, aux_sym_6440.aux_sym_10291 h0, zero_div]
  simpa [val] using h β

theorem aux_eq_lem_12575 (hu : (aux_sym_360.fin u).AuxNs149 R) (hg : 0 ≤ g) (V V' : d.T.AuxNs4330) :
    d.aux_sym_9982 u g (d.T.aux_sym_205 V) (d.T.aux_sym_205 V') = d.T.aux_sym_272 u (g * d.s) V V' / d.s := by
  rw [aux_sym_9982, d.T.aux_eq_lem_11824 hu (mul_nonneg hg d.aux_lt_lem_736.le) (d.T.aux_eq_lem_12112 _) (d.T.aux_eq_lem_12112 _)]

theorem aux_sym_1447 (U U' : d.T.aux_sym_2816) (hu : (aux_sym_360.fin u).AuxNs149 R) (hg : 0 ≤ g) :
    d.aux_sym_9982 u g U U' ≤ (aux_sym_360.fin u).depth R * g * rel U U' := by
  have h := d.T.aux_sym_4947 hu (mul_nonneg hg d.aux_lt_lem_736.le) (d.T.aux_sym_249 U) (d.T.aux_sym_249 U')
  rw [d.T.aux_eq_lem_12112, d.T.aux_eq_lem_12112] at h
  rw [aux_sym_9982, div_le_iff₀ d.aux_lt_lem_736]
  exact h.trans_eq (by ring)

theorem aux_sym_7907 (U U' h_step_3945 : d.T.aux_sym_2816) (hu : (aux_sym_360.fin u).AuxNs149 R) (hg : 0 ≤ g) :
    d.aux_sym_9982 u g U h_step_3945 ≤ d.aux_sym_9982 u g U U' + d.aux_sym_9982 u g U' h_step_3945 := by
  rw [aux_sym_9982, aux_sym_9982, aux_sym_9982, ← add_div]
  exact div_le_div_of_nonneg_right (d.T.aux_le_lem_8359 hu (mul_nonneg hg d.aux_lt_lem_736.le) ..) d.aux_lt_lem_736.le

theorem aux_sym_3769 (U' : d.T.aux_sym_2816) (hu : (aux_sym_360.fin u).AuxNs149 R) (hg : 0 ≤ g) (hz : aux_sym_7570 R τ z) :
    ∀ U₁ ∈ d.AuxNs458 z, ∀ U₂ ∈ d.AuxNs458 z,
      d.aux_sym_9982 u g (U₁ ⊔ U₂) U' ≤ d.aux_sym_9982 u g U₁ U' + d.aux_sym_9982 u g U₂ U' := by
  rintro _ ⟨V, rfl, h⟩ _ ⟨V', rfl, h'⟩
  rw [← d.T.aux_eq_lem_12112 U', ← d.T.aux_sym_7061, d.aux_eq_lem_12575 hu hg, d.aux_eq_lem_12575 hu hg, d.aux_eq_lem_12575 hu hg, ← add_div]
  refine div_le_div_of_nonneg_right ?_ d.aux_lt_lem_736.le
  simpa [(h.aux_lem_213 (d.top hz) h').2.2] using h.1.aux_le_lem_2050 h'.1 hu (mul_nonneg hg d.aux_lt_lem_736.le) _

theorem aux_sym_1935 (U' : d.T.aux_sym_2816) (hu : (aux_sym_360.fin u).AuxNs149 R) (hg : 0 ≤ g) (hz : aux_sym_7570 R τ z) :
    ∀ U₁ ∈ d.AuxNs458 z, ∀ U₂ ∈ d.AuxNs458 z,
      d.aux_sym_9982 u g U' (U₁ ⊓ U₂) ≤ d.aux_sym_9982 u g U' U₁ + d.aux_sym_9982 u g U' U₂ := by
  rintro _ ⟨V, rfl, h⟩ _ ⟨V', rfl, h'⟩
  rw [← d.T.aux_eq_lem_12112 U', ← d.T.aux_sym_4040, d.aux_eq_lem_12575 hu hg, d.aux_eq_lem_12575 hu hg, d.aux_eq_lem_12575 hu hg, ← add_div]
  refine div_le_div_of_nonneg_right ?_ d.aux_lt_lem_736.le
  simpa [(h.aux_lem_213 (d.top hz) h').2.2] using h.1.aux_le_lem_5205 h'.1 hu (mul_nonneg hg d.aux_lt_lem_736.le) _

theorem aux_sym_281 (s : aux_sym_788 R.n → ℝ≥0) (β : ℝ) (hu : (aux_sym_360.fin u).AuxNs149 R) (hd : 0 < (aux_sym_360.fin u).depth R)
    (h2 : 2 * (aux_sym_360.fin u).depth R < τ 6) (hg : 0 ≤ g) (hz : aux_sym_7570 R τ z) (e : z 6 = aux_sym_2745 u)
    (hs : ∀ b, s b = if aux_sym_788.aux_sym_73 b = 6 then 1 else 0) :
    d.aux_sym_9982 u g (d.val ⟨z, s, 0, β⟩) (d.val ⟨0, s, 0, β - g⟩) ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (d.T.aux_le_lem_7837 hu (mul_nonneg hg d.aux_lt_lem_736.le)
    (aux_sym_7084 (W := auxDef_3697 d.T d.hn) d.hn d.hτ d.aux_sym_662 hz hu hd h2 e hs) (d.T.aux_eq_lem_12112 _).le
    (by rw [d.T.aux_eq_lem_12112, val, sub_mul]; rfl)) d.aux_lt_lem_736.le

theorem aux_sym_8576 {ι : Type} [Fintype ι] (u : ι → ℕ → ℕ) (g : ι → ℝ)
    (ω : Fin 7 → ℝ≥0) (γ : ℝ) (U K : d.T.aux_sym_2816)
    (hu : ∀ f, (aux_sym_360.fin (u f)).AuxNs149 R ∧ 0 ≤ g f)
    (hd : Pairwise fun f f' => (aux_sym_360.fin (u f)).AuxNs5081 R (.fin (u f')))
    (hz : aux_sym_7570 R τ z) (hω : ∀ l, ω l = τ l ∨ ω l = 0 ∧ z l = 0)
    (hU : U ∈ d.AuxNs458 z) (hK : K ∈ d.AuxNs458 0)
    (lo : U ≤ d.val ⟨0, 0, fun β => ω β.aux_sym_73, 0⟩)
    (hi : (U ⊔ K) ⊓ d.val ⟨0, 0, fun β => ω β.aux_sym_73, γ⟩ ≤ K) :
    (∑ f, (aux_sym_360.fin (u f)).depth R * g f - γ) * rel U K ≤ ∑ f, d.aux_sym_9982 (u f) (g f) U K := by
  obtain ⟨⟨V, rfl, hV⟩, ⟨V', rfl, hV'⟩⟩ := And.intro hU hK
  have i : ∀ s t, (∀ β, s β ≤ t β ∨ z β.aux_sym_73 = 0) → d.aux_sym_283 z s t = d.aux_sym_283 0 s t :=
    fun _ _ => d.eq_of_nnreal_lem_94 hz
  have i0 := i 0 (fun β => ω β.aux_sym_73) fun _ => .inl bot_le
  have := d.T.aux_sym_8576 (c₀ := 0 * d.s) (c₁ := γ * d.s) (g := fun f => g f * d.s)
    (d.top d.aux_lem_26118) ((d.eq_of_nnreal_lem_158 d.aux_lem_26118 _ _).trans ((aux_eq_lem_12724 _ _).trans (d.aux_lem_17077 d.aux_lem_26118 _ _)))
    (d.aux_lem_17077 d.aux_lem_26118 _ _).ge (d.aux_sym_7026 d.aux_lem_26118 _) (i0 ▸ d.aux_sym_7026 hz _)
    ((congrArg (d.aux_decl_88 z ⊞ ·) i0).symm.trans ((d.aux_eq_lem_15556 hz _ 0 0 _).symm.trans ((i _ _ fun β => by
      simpa using (hω β.aux_sym_73).imp (·.ge) (·.2)).trans (d.aux_eq_lem_15556 d.aux_lem_26118 _ _ _ _))))
    hV hV' lo hi (fun f => ⟨(hu f).1, mul_nonneg (hu f).2 d.aux_lt_lem_736.le⟩) hd
  rw [Finset.sum_congr rfl fun f _ => d.aux_eq_lem_12575 (hu f).1 (hu f).2 V V', ← Finset.sum_div,
    le_div_iff₀ d.aux_lt_lem_736]
  convert this using 1
  simp only [← mul_assoc, ← Finset.sum_mul]; ring

theorem tendsto_nhds_lem_53 :
    Tendsto (fun p : ℕ × Nat.Primes => d.σ p / d.T.lam p.1) R.filterComapDef (𝓝 d.s) := by
  have := ((d.T.tendsto_nhds_fld_2.comp R.tendsto_filter_lem_3).sqrt)
  refine this.congr fun p => ?_
  simp [σ, Real.sqrt_div', Real.sqrt_sq (Nat.cast_nonneg _)]

theorem eval_eq_lem_80 {x : aux_sym_7815 (AuxNs470 (aux_sym_3628 auxDef_283) R.n)} (hx : x.AuxNs366 fun a => aux_sym_7570 R τ a.y ∧ a.AuxNs11) :
    ∃ V, d.T.aux_sym_205 V = x.eval d.val ∧
      d.T.AuxNs3353 V fun p =>
        (x.map (AuxNs470.map (aux_sym_81 p.1 _))).eval (aux_sym_7011 (d.T.ζ p) (d.E p) (d.σ p)) := by
  induction x with
  | atom a =>
    obtain ⟨T, e, hT⟩ := d.aux_sym_1162 a hx.1 hx.2
    exact ⟨T, e, (d.aux_lem_28424 hx.1 a.s a.t).of_tendsto_nhds_lem_4 (d.aux_decl_22 hx.1 hx.2).continuousAt hT.1 e
      ((d.tendsto_nhds_lem_53.const_mul a.β).congr fun _ => (mul_div_assoc ..).symm)⟩
  | sup _ _ h₁ h₂ =>
    obtain ⟨⟨V, e, h⟩, V', e', h'⟩ := And.intro (h₁ hx.1) (h₂ hx.2)
    exact ⟨V ⊔ V', by rw [d.T.aux_sym_7061, e, e']; rfl, h.aux_decl_213 h'⟩
  | inf _ _ h₁ h₂ =>
    obtain ⟨⟨V, e, h⟩, V', e', h'⟩ := And.intro (h₁ hx.1) (h₂ hx.2)
    exact ⟨V ⊓ V', by rw [d.T.aux_sym_4040, e, e']; rfl, h.aux_decl_208 h'⟩

theorem aux_sym_4491 : Tendsto (fun p : ℕ × Nat.Primes => (d.T.lam p.1 : ℝ)) R.filterComapDef atTop :=
  tendsto_natCast_atTop_atTop.comp (d.T.aux_sym_9372.comp (R.tendsto_filter_lem_3.mono_right R.hU))

theorem aux_sym_7269 : Tendsto d.σ R.filterComapDef atTop :=
  (d.tendsto_nhds_lem_53.pos_mul_atTop (Real.sqrt_pos.2 d.T.fld_2002) d.aux_sym_4491).congr' <|
    (d.aux_sym_4491.eventually_gt_atTop 0).mono fun _ h => div_mul_cancel₀ _ h.ne'

theorem small (C : ℝ) : ∀ᶠ p in R.filterComapDef, (C * d.σ p) ^ 3 ≤ ((p.2 : ℕ) : ℝ) := by
  have aux_sym_5952 : ∀ᶠ p in R.filterComapDef, 1 ≤ R.J p.1 :=
    (R.aux_sym_5952.comp (R.tendsto_filter_lem_3.mono_right R.hU)).eventually_ge_atTop 1
  filter_upwards [d.aux_sym_4491.eventually_ge_atTop (max (|C| * (d.s + 1)) 1), aux_sym_5952,
    R.eventually_mem_lem_5.comap _,
    R.tendsto_filter_lem_3.eventually (d.T.aux_sym_1290.filter_mono R.hU),
    d.tendsto_nhds_lem_53.eventually (gt_mem_nhds (lt_add_one d.s))] with p h0 aux_sym_5952 hp hl hσ
  have l1 : 1 ≤ (d.T.lam p.1 : ℝ) := le_of_max_le_right h0
  have h_step_50976 : 0 ≤ d.σ p := Real.sqrt_nonneg _
  have hs : d.σ p ≤ (d.s + 1) * d.T.lam p.1 := (div_le_iff₀ (by linarith)).1 hσ.le
  calc (C * d.σ p) ^ 3 ≤ (|C| * d.σ p) ^ 3 :=
        (le_abs_self _).trans_eq (by rw [abs_pow, abs_mul, abs_of_nonneg h_step_50976])
    _ ≤ ((d.T.lam p.1 : ℝ) * d.T.lam p.1) ^ 3 :=
        pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) h_step_50976)
        ((mul_le_mul_of_nonneg_left hs (abs_nonneg _)).trans (by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_of_max_le_left h0) (by positivity))) 3
    _ ≤ (d.T.lam p.1 : ℝ) ^ 20 := by
      rw [← pow_two, ← pow_mul]; exact pow_le_pow_right₀ l1 (by norm_num)
    _ ≤ (R.J p.1 ^ (20⁻¹ : ℝ)) ^ 20 := by rw [← one_div]; gcongr
    _ = R.J p.1 := Real.rpow_inv_natCast_pow (by linarith) (by norm_num)
    _ ≤ R.J p.1 ^ 10 := le_self_pow₀ aux_sym_5952 (by norm_num)
    _ ≤ _ := (R.aux_lem_5941 hp aux_sym_5952).2.1

theorem ex :
    ∀ᶠ p in R.filterComapDef, X p.2 (d.T.A.res p.2) R.n (d.T.ζ p) (d.σ p ^ 2) ∧
      AuxNs2909 fun ω α => d.E p α ω := by
  filter_upwards [d.S.exact, d.hat.1,
    R.tendsto_filter_lem_3.eventually (d.T.tendsto_nhds_fld_2.eventually (lt_mem_nhds d.T.fld_2002)),
    d.aux_sym_4491.eventually_gt_atTop 0] with p h e k l
  rw [σ, Real.sq_sqrt ((div_pos_iff_of_pos_right (by positivity)).1 k).le]
  exact ⟨h, e⟩

def aux_decl_299 : aux_sym_4504 X R τ where
  𝔏 := d.T.aux_sym_2816
  val := d.val
  Tight := d.AuxNs458
  aux_sym_9982 := d.aux_sym_9982
  val_inv _ _ _ _ hy h := by simp only [val, d.eq_of_nnreal_lem_94 hy fun β => .inl (h β)]
  corner := d.aux_sym_161
  aux_sym_1162 := d.aux_sym_1162
  fld_2105 _ hz := by
    rintro _ ⟨V, rfl, h⟩ _ ⟨V', rfl, h'⟩
    exact ⟨_, d.T.aux_sym_7061 _ _, (h.aux_lem_213 (d.top hz) h').1⟩
  fld_1161 _ hz := by
    rintro _ ⟨V, rfl, h⟩ _ ⟨V', rfl, h'⟩
    exact ⟨_, d.T.aux_sym_4040 _ _, (h.aux_lem_213 (d.top hz) h').2.1⟩
  aux_sym_10708 := d.aux_sym_10708
  aux_sym_1447 _ _ := d.aux_sym_1447
  aux_sym_7907 _ _ := d.aux_sym_7907
  aux_sym_3769 _ _ _ := d.aux_sym_3769
  aux_sym_1935 _ _ _ := d.aux_sym_1935
  con _ _ _ := d.aux_sym_281
  aux_sym_8576 u g _ ω γ U K hu hd hz hω _ _ := d.aux_sym_8576 u g ω γ U K hu hd hz hω
  W := d.T.A.res
  ζ := d.T.ζ
  σ := d.σ
  E := d.E
  ex := d.ex
  aux_sym_7269 := d.aux_sym_7269
  small := d.small
  red _ _ hx hx' := by
    obtain ⟨V, hV, h⟩ := d.eval_eq_lem_80 hx
    obtain ⟨V', hV', h'⟩ := d.eval_eq_lem_80 hx'
    exact hV ▸ hV' ▸ h.tendsto_nhds_lem_214 h'

end AuxStruct29

theorem aux_lem_5132 {X : aux_sym_2678} (h : ∀ R : AuxNs6363, 0 < R.n → Nonempty (AuxNs392 X R)) :
    nnrealDef_64 X := by
  intro R τ hn hτ
  have hτ' l : 0 < τ l ∧ τ l < 2 := ⟨(hτ l).1, (hτ l).2.1⟩
  obtain ⟨Z, aux_sym_5944⟩ := aux_lem_7412 R hτ'
  obtain ⟨E, hE⟩ := R.aux_lem_4050 aux_sym_5944.1 aux_sym_5944.aux_lem_17768
  exact ⟨(AuxStruct29.mk (h R hn).some hn hτ' Z aux_sym_5944 E hE).aux_decl_299⟩

end aux_sym_4249.AuxNs4096
