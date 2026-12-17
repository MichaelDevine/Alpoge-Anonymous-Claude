import Proofs.Topology.ZmodPrimeEventually2
import Proofs.Topology.EventuallyFilterNnreal
import Proofs.Measure.MeasureZmodTendsto4

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.G
open aux_sym_4249 aux_sym_4249.AuxNs1028
open aux_sym_4249.AuxNs4096 (aux_sym_7815 aux_sym_2678 AuxStruct286 AuxNs392 auxDef_3697)

namespace ZmodTendstoNs
open aux_sym_4249.AuxNs4096 hiding aux_sym_7570 AuxNs470 aux_sym_788 AuxStruct196 aux_sym_53 wt aux_sym_81 aux_sym_4504 AuxStruct29 aux_sym_7325 aux_sym_237 aux_sym_10243 aux_sym_7011 aux_sym_5 aux_sym_7418 aux_sym_3628 nnrealDef_64 zmodPrimeListDef_2
open AuxNs1028.AuxStruct10 AuxStruct315

section Frames
variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)

variable {R : AuxNs6363} {a b c : ℕ → ℕ}

structure NnrealStruct6 (R : AuxNs6363) (τ : ι → ℝ≥0) (W : AuxNs2914 R a b c) (Z : AuxStruct196 dep → auxDef_6683) : Prop where
  aux_sym_662 : R.AuxNs212 Z (nnrealDef_108 dep R τ)
  aux_sym_2089 : ∀ y, AuxNs331 R τ y → R.AuxNs212 (aux_sym_53 dep y Z) (nnrealDef_108 dep R τ)
  aux_sym_5322 : ∀ y E, R.aux_sym_7357 Z E → R.aux_sym_7357 (aux_sym_53 dep y Z) fun p => aux_sym_53 dep (auxDef_11271 p.1 ((p.2 : ℕ) ^ R.n) y) (E p)
  aux_sym_8384 : ∀ y, AuxNs331 R τ y → ∀ s s' t t',
    auxDef_10120 dep W Z y (s + s') (t + t') = auxDef_10120 dep W Z y s t ⊞ auxDef_10120 dep W Z y s' t'
  aux_sym_6005 : ∀ y, AuxNs331 R τ y → ∀ (ξ : ℝ≥0) s t, auxDef_10120 dep W Z y (ξ • s) (ξ • t) = ξ • auxDef_10120 dep W Z y s t
  aux_sym_10600 : ∀ y, AuxNs331 R τ y → ∀ s t, auxDef_10120 dep W Z y s t = 0 ↔ s = 0 ∧ t = 0
  aux_sym_455 : ∀ y, AuxNs331 R τ y → ∀ s t, (∀ β, s β ≤ t β ∨ y (aux_sym_788.aux_sym_73 β) = 0) → auxDef_10120 dep W Z y s t = auxDef_10120 dep W Z 0 s t
  aux_sym_4313 : ∀ y, AuxNs331 R τ y → ∀ s t, W.D (auxDef_10120 dep W Z y s t) = aux_sym_6129 (auxDef_10120 dep W Z y s t) (nnrealDef_128 dep W τ Z y)
  aux_sym_6221 : ∀ y, AuxNs331 R τ y → ∀ s t, aux_sym_6129 (auxDef_10120 dep W Z y s 0) (auxDef_10120 dep W Z y 0 t) = 0
  aux_sym_1969 : ∀ y, AuxNs331 R τ y → ∀ 𝔭 : aux_sym_360, 𝔭.AuxNs149 R → 𝔭.depth R = 1 → W.toAuxStruct239.Top 𝔭 (nnrealDef_128 dep W τ Z y)
  aux_sym_8129 : ∀ y, AuxNs331 R τ y → ∀ 𝔭 : aux_sym_360, 𝔭.AuxNs149 R → 0 < 𝔭.depth R → ∀ s s' t t',
    W.toAuxStruct239.AuxNs465 𝔭 (auxDef_10120 dep W Z y s t) (auxDef_10120 dep W Z y s' t')
  aux_sym_7084 : ∀ y, AuxNs331 R τ y → ∀ (u : ℕ → ℕ) (l : ι), dep l = 1 → (aux_sym_360.fin u).AuxNs149 R → 0 < (aux_sym_360.fin u).depth R →
    2 * (aux_sym_360.fin u).depth R < τ l → y l = aux_sym_2745 u → ∀ s : aux_sym_788 dep → ℝ≥0, (∀ β, s β = if aux_sym_788.aux_sym_73 β = l then 1 else 0) →
    W.ν (.fin u) (auxDef_10120 dep W Z y s 0) = W.ν (.fin u) (auxDef_10120 dep W Z 0 s 0)
  aux_sym_10801 : W.toAuxStruct239.AuxStruct286 → ∀ u : ℕ → ℕ, (aux_sym_360.inf u).AuxNs149 R → (aux_sym_360.inf u).depth R = 1 → ∀ y, logDef_61 R y →
    W.ν (.inf u) (nnrealDef_128 dep W τ Z y) = W.ν (.inf u) (nnrealDef_128 dep W τ Z 0)
end Frames

def AuxNs1627 : Prop :=
  ∀ (R : AuxNs6363) {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (τ : ι → ℝ≥0), 0 < R.n →
    (∀ l, 0 < dep l ∧ dep l ≤ R.n) → (∀ l, 0 < τ l ∧ τ l < 2) →
    ∃ Z : AuxStruct196 dep → auxDef_6683, ∀ {a b c : ℕ → ℕ} (W : AuxNs2914 R a b c), NnrealStruct6 dep R τ W Z

section AuxNs1686
variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) {R : AuxNs6363}

structure AuxStruct29 (X : aux_sym_2678) (R : AuxNs6363) (τ : ι → ℝ≥0) where
  S : AuxNs392 X R
  hn : 0 < R.n
  hτ : ∀ l, 0 < τ l ∧ τ l < 2
  Z : AuxStruct196 dep → auxDef_6683
  aux_sym_7649 : NnrealStruct6 dep R τ (auxDef_3697 S.toAuxStruct10 hn) Z
  E : ∀ p : ℕ × Nat.Primes, AuxStruct196 dep → aux_sym_1256.aux_sym_1797 → ZMod ((p.2 : ℕ) ^ R.n)
  hat : R.aux_sym_7357 Z E

namespace AuxStruct29
variable {dep} {X : aux_sym_2678} {τ : ι → ℝ≥0} (d : AuxStruct29 dep X R τ)

abbrev T : AuxStruct10 R := d.S.toAuxStruct10
def s : ℝ := √d.T.κ
def aux_sym_283 (y : ι → auxDef_283) (s t : aux_sym_788 dep → ℝ≥0) : d.T.X := auxDef_10120 dep (auxDef_3697 d.T d.hn) d.Z y s t
def aux_decl_88 (y : ι → auxDef_283) : d.T.X := d.aux_sym_283 y (fun β => τ (aux_sym_788.aux_sym_73 β)) 0
def val (x : AuxNs470 dep (ι → auxDef_283)) : d.T.aux_sym_2816 := (d.T.aux_sym_240 (d.aux_sym_283 x.y x.s x.t)).step (x.β * d.s)
def AuxNs458 (z : ι → auxDef_283) : Set d.T.aux_sym_2816 := {U | ∃ V, d.T.aux_sym_205 V = U ∧ d.T.AuxNs458 (d.aux_decl_88 z) V}
def aux_sym_9982 (u : ℕ → ℕ) (g : ℝ) (U U' : d.T.aux_sym_2816) : ℝ := d.T.aux_sym_272 u (g * d.s) (d.T.aux_sym_249 U) (d.T.aux_sym_249 U') / d.s
def σ (p : ℕ × Nat.Primes) : ℝ := √(d.T.aux_sym_4428 p.1)

theorem aux_lt_lem_736 : 0 < d.s := Real.sqrt_pos.2 d.T.fld_2002

include d in
theorem aux_lem_703 {y : ι → auxDef_283} (hy : logDef_61 R y) : AuxNs331 R τ y :=
  fun l => ⟨(hy l).1, (hy l).2.trans_lt (by exact_mod_cast (d.hτ l).1)⟩

include d in
theorem aux_lem_26118 : AuxNs331 R τ 0 := by
  refine fun l => ⟨AuxNs6363.aux_lem_2524 _, ?_⟩
  have := (AuxNs6363.aux_eq_lem_283 (R := R) (aux_sym_4249.AuxNs4096.MeasureTendstoNs3.tendsto_nhds_lem_203 (R := R) (0 : ℤ))).trans_lt (d.hτ l).1
  exact this

variable {y z : ι → auxDef_283} {u : ℕ → ℕ} {g : ℝ}

theorem top (hy : AuxNs331 R τ y) : d.T.aux_decl_135.Top (P₀ R) (d.aux_decl_88 y) :=
  d.aux_sym_7649.aux_sym_1969 y hy _ aux_eq_lem_10881.1 aux_eq_lem_10881.2

theorem eq_of_nnreal_lem_94 (hy : AuxNs331 R τ y) {s t : aux_sym_788 dep → ℝ≥0} (h : ∀ β, s β ≤ t β ∨ y (aux_sym_788.aux_sym_73 β) = 0) :
    d.aux_sym_283 y s t = d.aux_sym_283 0 s t :=
  d.aux_sym_7649.aux_sym_455 y hy s t h

theorem aux_eq_lem_15556 (hy : AuxNs331 R τ y) (s s' t t' : aux_sym_788 dep → ℝ≥0) :
    d.aux_sym_283 y (s + s') (t + t') = d.aux_sym_283 y s t ⊞ d.aux_sym_283 y s' t' :=
  d.aux_sym_7649.aux_sym_8384 y hy s s' t t'

theorem aux_sym_2531 (hy : AuxNs331 R τ y) (ξ : ℝ≥0) (s t : aux_sym_788 dep → ℝ≥0) : d.aux_sym_283 y (ξ • s) (ξ • t) = ξ • d.aux_sym_283 y s t :=
  d.aux_sym_7649.aux_sym_6005 y hy ξ s t

theorem eq_of_nnreal_lem_158 (hy : AuxNs331 R τ y) (s t : aux_sym_788 dep → ℝ≥0) : d.T.D (d.aux_sym_283 y s t) = aux_sym_6129 (d.aux_sym_283 y s t) (d.aux_decl_88 y) :=
  d.aux_sym_7649.aux_sym_4313 y hy s t

theorem aux_lem_17077 (hy : AuxNs331 R τ y) (s t : aux_sym_788 dep → ℝ≥0) : aux_sym_6129 (d.aux_sym_283 y s 0) (d.aux_sym_283 y 0 t) = 0 :=
  d.aux_sym_7649.aux_sym_6221 y hy s t

theorem aux_sym_7026 (hy : AuxNs331 R τ y) (t : aux_sym_788 dep → ℝ≥0) : d.T.aux_decl_135.AuxNs465 (P₀ R) (d.aux_decl_88 y) (d.aux_sym_283 y 0 t) :=
  d.aux_sym_7649.aux_sym_8129 y hy _ aux_eq_lem_10881.1 (aux_eq_lem_10881.2.symm ▸ one_pos) _ _ _ _

theorem aux_lem_28424 (hy : AuxNs331 R τ y) (s t : aux_sym_788 dep → ℝ≥0) :
    d.T.aux_sym_22 (d.aux_sym_283 y s t) fun p => d.T.ζ p (aux_sym_53 dep (auxDef_11271 p.1 ((p.2 : ℕ) ^ R.n) y) (d.E p)) (wt dep s t) :=
  d.T.aux_lem_29677 (fun α => ⟨_, (d.aux_sym_7649.aux_sym_2089 y hy).aux_sym_10048 α⟩) (d.aux_sym_7649.aux_sym_5322 y _ d.hat) _

theorem aux_decl_22 {x : AuxNs470 dep (ι → auxDef_283)} (hy : AuxNs331 R τ x.y) (hx : x.AuxNs11) :
    Continuous fun c => aux_sym_4249.val ((d.T.aux_sym_240 (d.aux_sym_283 x.y x.s x.t)).step c) := by
  refine (d.aux_lem_28424 hy _ _).continuous_of_eventually_lem (fun e => ?_) ?_
  · have := (d.aux_sym_7649.aux_sym_10600 x.y hy x.s x.t).1 e
    exact hx.elim (· this.1) (· this.2)
  · filter_upwards [d.S.normal, (d.aux_sym_7649.aux_sym_5322 x.y _ d.hat).1] with p hp hu using hp _ _ hu

theorem aux_sym_1162 (x : AuxNs470 dep (ι → auxDef_283)) (hy : AuxNs331 R τ x.y) (hx : x.AuxNs11) : d.val x ∈ d.AuxNs458 x.y := by
  have e : d.T.aux_sym_5482 (d.aux_sym_283 x.y x.s x.t) (d.aux_decl_88 x.y) = d.T.D (d.aux_sym_283 x.y x.s x.t) :=
    le_antisymm (d.top hy _) ((d.eq_of_nnreal_lem_158 hy _ _).trans_le (d.T.aux_decl_135.aux_sym_10076 _ _ _ aux_eq_lem_10881.1))
  obtain ⟨V, hV, h⟩ := aux_lem_2432 _ (d.aux_decl_22 hy hx).continuousAt (d.top hy) e
  exact ⟨V, hV, h _ (d.top hy) e⟩

theorem aux_sym_11002 (x : AuxNs470 dep (ι → auxDef_283)) (hy : logDef_61 R x.y) (hx : x.AuxNs11) : d.val x ∈ d.AuxNs458 0 := by
  have e : d.T.aux_decl_135.ν (P₀ R) (d.aux_decl_88 x.y) = d.T.aux_decl_135.ν (P₀ R) (d.aux_decl_88 0) :=
    d.aux_sym_7649.aux_sym_10801 d.T.aux_sym_226 _ aux_eq_lem_10881.1 aux_eq_lem_10881.2 x.y hy
  have h := d.aux_sym_1162 x (d.aux_lem_703 hy) hx
  simpa only [AuxNs458, aux_iff_lem_1326 e] using h

theorem aux_sym_161 (t : aux_sym_788 dep → ℝ≥0) (U : d.T.aux_sym_2816) (h : ∀ β, U ≤ d.val ⟨0, 0, Pi.single β 1, 0⟩) :
    U ≤ d.val ⟨0, 0, t, 0⟩ := by
  simp only [val, zero_mul] at h ⊢
  have zero : d.aux_sym_283 0 0 0 = 0 := (d.aux_sym_7649.aux_sym_10600 0 d.aux_lem_26118 0 0).2 ⟨rfl, rfl⟩
  induction t using Pi.single_induction with
  | zero => rw [zero, aux_lem_21358.aux_sym_256, aux_sym_6440.aux_sym_8603, ite_eq_left le_rfl]; exact le_top
  | add f g hf hg =>
    have := d.aux_eq_lem_15556 d.aux_lem_26118 0 0 f g
    rw [add_zero] at this
    rw [this, aux_lem_21358.box]
    simpa using (le_inf hf hg).trans (aux_sym_6440.aux_le_lem_5322 _ _ 0 0)
  | single β ξ =>
    have := d.aux_sym_2531 d.aux_lem_26118 ξ 0 (Pi.single β 1)
    rw [smul_zero, ← Pi.single_smul, smul_eq_mul, mul_one] at this
    rw [this, aux_lem_21358.smul]
    rcases eq_or_ne ξ 0 with rfl | hξ
    · rw [aux_sym_10020.zero_smul', aux_sym_6440.aux_sym_8603, ite_eq_left le_rfl]
      exact le_top
    · rw [aux_sym_6440.aux_sym_10291 hξ, zero_div]
      exact h β

theorem aux_eq_lem_12575 (hu : (aux_sym_360.fin u).AuxNs149 R) (hg : 0 ≤ g) (V V' : d.T.AuxNs4330) :
    d.aux_sym_9982 u g (d.T.aux_sym_205 V) (d.T.aux_sym_205 V') = d.T.aux_sym_272 u (g * d.s) V V' / d.s := by
  rw [aux_sym_9982, aux_eq_lem_11824 hu (mul_nonneg hg d.aux_lt_lem_736.le) (d.T.aux_eq_lem_12112 _) (d.T.aux_eq_lem_12112 _)]

theorem aux_sym_1447 (U U' : d.T.aux_sym_2816) (hu : (aux_sym_360.fin u).AuxNs149 R) (hg : 0 ≤ g) :
    d.aux_sym_9982 u g U U' ≤ (aux_sym_360.fin u).depth R * g * rel U U' := by
  have := aux_sym_4947 hu (mul_nonneg hg d.aux_lt_lem_736.le) (d.T.aux_sym_249 U) (d.T.aux_sym_249 U')
  rw [aux_eq_lem_12112, aux_eq_lem_12112] at this
  rw [aux_sym_9982, div_le_iff₀ d.aux_lt_lem_736]
  linarith

theorem aux_sym_7907 (U U' h_step_3945 : d.T.aux_sym_2816) (hu : (aux_sym_360.fin u).AuxNs149 R) (hg : 0 ≤ g) :
    d.aux_sym_9982 u g U h_step_3945 ≤ d.aux_sym_9982 u g U U' + d.aux_sym_9982 u g U' h_step_3945 := by
  rw [aux_sym_9982, aux_sym_9982, aux_sym_9982, ← add_div]
  exact div_le_div_of_nonneg_right (aux_le_lem_8359 hu (mul_nonneg hg d.aux_lt_lem_736.le) _ _ _) d.aux_lt_lem_736.le

theorem aux_sym_3769 (U' : d.T.aux_sym_2816) (hu : (aux_sym_360.fin u).AuxNs149 R) (hg : 0 ≤ g) (hz : AuxNs331 R τ z) :
    ∀ U₁ ∈ d.AuxNs458 z, ∀ U₂ ∈ d.AuxNs458 z, d.aux_sym_9982 u g (U₁ ⊔ U₂) U' ≤ d.aux_sym_9982 u g U₁ U' + d.aux_sym_9982 u g U₂ U' := by
  rintro _ ⟨V₁, rfl, h₁⟩ _ ⟨V₂, rfl, h₂⟩
  obtain ⟨V', rfl⟩ := d.T.aux_sym_7520.surj U'
  have := h₁.1.aux_le_lem_2050 h₂.1 hu (mul_nonneg hg d.aux_lt_lem_736.le) V'
  rw [(h₁.aux_lem_213 (d.top hz) h₂).2.2, add_zero] at this
  rw [← aux_sym_7061, d.aux_eq_lem_12575 hu hg, d.aux_eq_lem_12575 hu hg, d.aux_eq_lem_12575 hu hg, ← add_div]
  exact div_le_div_of_nonneg_right this d.aux_lt_lem_736.le

theorem aux_sym_1935 (U' : d.T.aux_sym_2816) (hu : (aux_sym_360.fin u).AuxNs149 R) (hg : 0 ≤ g) (hz : AuxNs331 R τ z) :
    ∀ U₁ ∈ d.AuxNs458 z, ∀ U₂ ∈ d.AuxNs458 z, d.aux_sym_9982 u g U' (U₁ ⊓ U₂) ≤ d.aux_sym_9982 u g U' U₁ + d.aux_sym_9982 u g U' U₂ := by
  rintro _ ⟨V₁, rfl, h₁⟩ _ ⟨V₂, rfl, h₂⟩
  obtain ⟨V', rfl⟩ := d.T.aux_sym_7520.surj U'
  have := h₁.1.aux_le_lem_5205 h₂.1 hu (mul_nonneg hg d.aux_lt_lem_736.le) V'
  rw [(h₁.aux_lem_213 (d.top hz) h₂).2.2, add_zero] at this
  rw [← aux_sym_4040, d.aux_eq_lem_12575 hu hg, d.aux_eq_lem_12575 hu hg, d.aux_eq_lem_12575 hu hg, ← add_div]
  exact div_le_div_of_nonneg_right this d.aux_lt_lem_736.le

theorem aux_sym_281 (s : aux_sym_788 dep → ℝ≥0) (β : ℝ) (l : ι) (hl : dep l = 1) (hu : (aux_sym_360.fin u).AuxNs149 R)
    (hd : 0 < (aux_sym_360.fin u).depth R) (h2 : 2 * (aux_sym_360.fin u).depth R < τ l) (hg : 0 ≤ g) (hz : AuxNs331 R τ z)
    (e : z l = aux_sym_2745 u) (hs : ∀ b, s b = if aux_sym_788.aux_sym_73 b = l then 1 else 0) :
    d.aux_sym_9982 u g (d.val ⟨z, s, 0, β⟩) (d.val ⟨0, s, 0, β - g⟩) ≤ 0 := by
  refine div_nonpos_of_nonpos_of_nonneg (aux_le_lem_7837 (x := d.aux_sym_283 z s 0) (x' := d.aux_sym_283 0 s 0) (β := β * d.s) hu
    (mul_nonneg hg d.aux_lt_lem_736.le) (d.aux_sym_7649.aux_sym_7084 z hz u l hl hu hd h2 e s hs)
    (d.T.aux_eq_lem_12112 _).le ?_) d.aux_lt_lem_736.le
  rw [aux_eq_lem_12112, ← sub_mul]
  rfl

theorem aux_sym_8576 {κ : Type} [Fintype κ] (u : κ → ℕ → ℕ) (g : κ → ℝ) (ω : ι → ℝ≥0) (γ : ℝ) (U K : d.T.aux_sym_2816)
    (hu : ∀ f, (aux_sym_360.fin (u f)).AuxNs149 R ∧ 0 ≤ g f) (hd : Pairwise fun f f' => (aux_sym_360.fin (u f)).AuxNs5081 R (.fin (u f')))
    (hz : AuxNs331 R τ z) (hω : ∀ l, ω l = τ l ∨ ω l = 0 ∧ z l = 0) (hU : U ∈ d.AuxNs458 z) (hK : K ∈ d.AuxNs458 0)
    (lo : U ≤ d.val ⟨0, 0, fun β => ω (aux_sym_788.aux_sym_73 β), 0⟩) (hi : (U ⊔ K) ⊓ d.val ⟨0, 0, fun β => ω (aux_sym_788.aux_sym_73 β), γ⟩ ≤ K) :
    (∑ f, (aux_sym_360.fin (u f)).depth R * g f - γ) * rel U K ≤ ∑ f, d.aux_sym_9982 (u f) (g f) U K := by
  obtain ⟨V, rfl, hV⟩ := hU
  obtain ⟨V', rfl, hV'⟩ := hK
  have inv : d.aux_sym_283 z 0 (fun β => ω (aux_sym_788.aux_sym_73 β)) = d.aux_sym_283 0 0 fun β => ω (aux_sym_788.aux_sym_73 β) := d.eq_of_nnreal_lem_94 hz fun _ => .inl zero_le
  have e : (d.aux_decl_88 z ⊞ d.aux_sym_283 0 0 (fun β => ω (aux_sym_788.aux_sym_73 β)) : d.T.X) = d.aux_decl_88 0 ⊞ d.aux_sym_283 0 0 fun β => ω (aux_sym_788.aux_sym_73 β) := by
    rw [aux_decl_88, aux_decl_88, ← d.aux_eq_lem_15556 d.aux_lem_26118, ← inv, ← d.aux_eq_lem_15556 hz]
    exact d.eq_of_nnreal_lem_94 hz fun β => (hω (aux_sym_788.aux_sym_73 β)).imp (fun h => by simp [h]) And.right
  have hi₀ := d.aux_lem_17077 d.aux_lem_26118 (fun β => τ (aux_sym_788.aux_sym_73 β)) fun β => ω (aux_sym_788.aux_sym_73 β)
  have h := AuxStruct10.aux_sym_8576 (d.top d.aux_lem_26118) ((d.eq_of_nnreal_lem_158 d.aux_lem_26118 _ _).trans ((AuxNs4291.aux_sym_876 _ _).trans hi₀)) hi₀.ge
    (d.aux_sym_7026 d.aux_lem_26118 _) (inv ▸ d.aux_sym_7026 hz _) e hV hV' lo hi (u := u) (g := fun f => g f * d.s)
    (fun f => ⟨(hu f).1, mul_nonneg (hu f).2 d.aux_lt_lem_736.le⟩) hd
  simp only [fun f => d.aux_eq_lem_12575 (hu f).1 (hu f).2 V V']
  rw [← Finset.sum_div, le_div_iff₀ d.aux_lt_lem_736]
  simp only [← mul_assoc, ← Finset.sum_mul] at h
  linarith

theorem tendsto_nhds_lem_53 : Tendsto (fun p : ℕ × Nat.Primes => d.σ p / d.T.lam p.1) R.filterComapDef (𝓝 d.s) := by
  refine (d.T.tendsto_nhds_fld_2.sqrt.comp R.tendsto_filter_lem_3).congr fun p => ?_
  simp [σ, Real.sqrt_div']

theorem eval_eq_lem_80 {x : aux_sym_7815 (AuxNs470 dep (ι → auxDef_283))} (hx : x.AuxNs366 fun a => AuxNs331 R τ a.y ∧ a.AuxNs11) :
    ∃ V, d.T.aux_sym_205 V = x.eval d.val ∧
      d.T.AuxNs3353 V fun p => (x.map (AuxNs470.map (auxDef_11271 p.1 _))).eval (aux_sym_7011 (d.T.ζ p) (d.E p) (d.σ p)) := by
  induction x with
  | atom a =>
    obtain ⟨V, hV, h⟩ := d.aux_sym_1162 a hx.1 hx.2
    refine ⟨V, hV, (d.aux_lem_28424 hx.1 a.s a.t).of_tendsto_nhds_lem_4 (d.aux_decl_22 hx.1 hx.2).continuousAt h.1 hV
      (b := fun p => a.β * d.σ p) ?_⟩
    simpa only [mul_div_assoc] using d.tendsto_nhds_lem_53.const_mul a.β
  | sup x y ih ih' =>
    obtain ⟨V, hV, h⟩ := ih hx.1
    obtain ⟨V', hV', h'⟩ := ih' hx.2
    exact ⟨V ⊔ V', by rw [aux_sym_7061, hV, hV']; rfl, h.aux_decl_213 h'⟩
  | inf x y ih ih' =>
    obtain ⟨V, hV, h⟩ := ih hx.1
    obtain ⟨V', hV', h'⟩ := ih' hx.2
    exact ⟨V ⊓ V', by rw [aux_sym_4040, hV, hV']; rfl, h.aux_decl_208 h'⟩

theorem aux_sym_4491 : Tendsto (fun p : ℕ × Nat.Primes => (d.T.lam p.1 : ℝ)) R.filterComapDef atTop :=
  d.T.aux_sym_4491.comp R.tendsto_filter_lem_3

theorem aux_sym_7269 : Tendsto d.σ R.filterComapDef atTop := by
  refine (d.tendsto_nhds_lem_53.pos_mul_atTop d.aux_lt_lem_736 d.aux_sym_4491).congr' ?_
  filter_upwards [d.aux_sym_4491.eventually_gt_atTop 0] with p hp using div_mul_cancel₀ _ hp.ne'

theorem small (C : ℝ) : ∀ᶠ p in R.filterComapDef, (C * d.σ p) ^ 3 ≤ ((p.2 : ℕ) : ℝ) := by
  have aux_sym_3054 : ∀ᶠ p in R.filterComapDef, (p.2 : ℕ) ∈ R.aux_sym_3054 p.1 := R.prime_eventually_iff_lem.2 (R.eventually_mem_lem_5.mono fun _ h _ => h)
  filter_upwards [d.tendsto_nhds_lem_53.eventually_le_const (lt_add_one _), aux_sym_3054, d.aux_sym_4491.eventually_ge_atTop 1,
    d.aux_sym_4491.eventually_ge_atTop (|C| * (d.s + 1)), R.tendsto_filter_lem_3.eventually d.T.eventually_filter_le_lem_55,
    R.tendsto_filter_lem_3.eventually (AuxNs6363.tendsto_filter_lem_9.eventually_ge_atTop 1)] with p h₁ h₂ h₃ h₄ h₅ h₆
  have h0 : 0 ≤ d.σ p := Real.sqrt_nonneg _
  rw [div_le_iff₀ (by linarith)] at h₁
  have h₇ : |C * d.σ p| ≤ R.J p.1 := by
    rw [abs_mul, abs_of_nonneg h0]
    calc |C| * d.σ p ≤ |C| * (d.s + 1) * d.T.lam p.1 := by rw [mul_assoc]; gcongr
      _ ≤ d.T.lam p.1 * d.T.lam p.1 := by gcongr
      _ ≤ R.J p.1 := by rw [← sq]; exact h₅.1.trans h₅.2
  calc (C * d.σ p) ^ 3 ≤ R.J p.1 ^ 3 := (pow_le_pow_left₀ (abs_nonneg _) h₇ 3).trans' (by
        rw [← abs_pow]; exact le_abs_self _)
    _ ≤ R.J p.1 ^ 10 := pow_le_pow_right₀ h₆ (by norm_num)
    _ ≤ _ := (R.aux_lem_5941 h₂ h₆).2.1

theorem ex : ∀ᶠ p in R.filterComapDef, X p.2 (d.T.A.res p.2) R.n (d.T.ζ p) (d.σ p ^ 2) ∧
    aux_sym_1256.AuxNs2909 fun ω α => d.E p α ω := by
  filter_upwards [d.S.exact, d.hat.1, d.aux_sym_7269.eventually_gt_atTop 0] with p h₁ h₂ h₃
  rw [σ, Real.sq_sqrt (Real.sqrt_pos.1 h₃).le]
  exact ⟨h₁, h₂⟩

def auxDef_1416 : AuxNs4822 dep X R τ where
  𝔏 := d.T.aux_sym_2816
  val := d.val
  Tight := d.AuxNs458
  aux_sym_9982 := d.aux_sym_9982
  val_inv _ _ _ _ hy h := by simp only [val, d.eq_of_nnreal_lem_94 hy fun β => .inl (h β)]
  corner := d.aux_sym_161
  aux_sym_1162 := d.aux_sym_1162
  aux_sym_11002 := d.aux_sym_11002
  fld_2105 _ hz := by
    rintro _ ⟨V, rfl, h⟩ _ ⟨V', rfl, h'⟩
    exact ⟨_, d.T.aux_sym_7061 _ _, (h.aux_lem_213 (d.top hz) h').1⟩
  fld_1161 _ hz := by
    rintro _ ⟨V, rfl, h⟩ _ ⟨V', rfl, h'⟩
    exact ⟨_, d.T.aux_sym_4040 _ _, (h.aux_lem_213 (d.top hz) h').2.1⟩
  aux_sym_1447 _ _ := d.aux_sym_1447
  aux_sym_7907 _ _ := d.aux_sym_7907
  aux_sym_3769 _ _ _ := d.aux_sym_3769
  aux_sym_1935 _ _ _ := d.aux_sym_1935
  con _ _ _ s β l hl hu hd h2 hg hz e hs := d.aux_sym_281 s β l hl hu hd h2 hg hz e hs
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
end AuxNs1686

theorem aux_lem_17271 (hF : AuxNs1627) (X : aux_sym_2678) : auxDef_3267 X := by
  intro h R ι _ _ dep τ hι h_step_32633 hτ
  obtain ⟨l⟩ := hι
  have hn : 0 < R.n := (h_step_32633 l).1.trans_le (h_step_32633 l).2
  obtain ⟨S⟩ := h R hn
  obtain ⟨Z, aux_sym_5944⟩ := hF R dep τ hn h_step_32633 hτ
  have F := aux_sym_5944 (auxDef_3697 S.toAuxStruct10 hn)
  obtain ⟨E, hE⟩ := AuxNs6363.aux_lem_4050 F.aux_sym_662.1 F.aux_sym_662.aux_lem_17768
  exact ⟨AuxStruct29.auxDef_1416 ⟨S, hn, hτ, Z, F, E, hE⟩⟩

end ZmodTendstoNs

theorem aux_lem_17152 : ZmodTendstoNs.AuxNs1627 := by
  intro R ι _ _ dep τ hn h_step_32633 hτ
  have hd : ∀ l, dep l ≤ R.n := fun l => (h_step_32633 l).2
  obtain ⟨Z, aux_sym_5944⟩ := aux_lem_7412 dep R hτ
  refine ⟨Z, fun {a b c} W => ?_⟩
  exact
    { aux_sym_662 := aux_sym_5944
      aux_sym_2089 := fun y hy => aux_sym_2089 aux_sym_5944 hy
      aux_sym_5322 := fun y E hE => aux_sym_5322 hE
      aux_sym_8384 := fun y hy s s' t t' => aux_sym_8384 hn hd hτ aux_sym_5944 hy s s' t t'
      aux_sym_6005 := fun y hy ξ s t => aux_sym_6005 hn hd hτ aux_sym_5944 hy ξ s t
      aux_sym_10600 := fun y hy s t => aux_sym_10600 hn hd hτ aux_sym_5944 hy
      aux_sym_455 := fun y hy s t h => aux_sym_455 hn hd hτ aux_sym_5944 hy h
      aux_sym_4313 := fun y hy s t => aux_sym_4313 hn hd hτ aux_sym_5944 hy s t
      aux_sym_6221 := fun y hy s t => aux_sym_6221 hn hd hτ aux_sym_5944 hy s t
      aux_sym_1969 := fun y hy 𝔭 h_step_13091 aux_sym_4142 => aux_sym_1969 hn hd hτ aux_sym_5944 hy h_step_13091 aux_sym_4142
      aux_sym_8129 := fun y hy 𝔭 h_step_13091 aux_sym_4142 s s' t t' => aux_sym_8129 hn hd aux_sym_5944 hy h_step_13091 aux_sym_4142 s s' t t'
      aux_sym_7084 := fun y hy u l hl hu hdu h2 e s hs => aux_sym_7084 hn hd hτ aux_sym_5944 hy hl hu hdu h2 e hs
      aux_sym_10801 := fun hs u hu hdu y hy => aux_sym_10801 hn hd hτ aux_sym_5944 hs hu hdu hy }

theorem aux_lem_11966 (X : aux_sym_2678) : auxDef_3267 X := ZmodTendstoNs.aux_lem_17271 aux_lem_17152 X

end aux_sym_5167.G
