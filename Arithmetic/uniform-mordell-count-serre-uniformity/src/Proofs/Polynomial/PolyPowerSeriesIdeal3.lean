module

public import Proofs.Complex.ComplexFinsetIff
public import Proofs.PowerSeries.PowerSeriesComplexAnalytic
public import Proofs.Complex.AlgHomComplex7
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.RingTheory.RootsOfUnity.Minpoly
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section

open UpperHalfPlane Polynomial ModularForm

open scoped MatrixGroups

noncomputable section

namespace aux_sym_3002

variable {l : ℕ}

section Algebra

variable {R S : Type*} [CommRing R] [CommRing S]

def aux_sym_8409 (l : ℕ) (x y z : R) (w : ℕ → R) : R :=
  (x ^ (l * (l - 1)) * y - z) * ∏ b ∈ Finset.range l, (y - x ^ (l - 1) * w b) +
    (y ^ l - x ^ (l * (l - 1)) * y) ^ 2

theorem aux_eq_lem_13365 {F : Type*} [FunLike F R S] [RingHomClass F R S] (φ : F) (x y z : R)
    (w : ℕ → R) :
    φ (aux_sym_8409 l x y z w) = aux_sym_8409 l (φ x) (φ y) (φ z) fun b ↦ φ (w b) := by
  simp [aux_sym_8409, map_prod]

def aux_sym_965 (R : Type*) [CommRing R] (c : ℕ → ℤ) : PowerSeries R :=
  PowerSeries.mk fun n ↦ (c n : R)

def aux_sym_10173 (c : ℕ → ℤ) (ζ : R) (l b : ℕ) : PowerSeries R :=
  PowerSeries.mk fun n ↦ (c n : R) * ζ ^ (b * (n + l - 1))

theorem power_series_eq_of_ring_hom_lem_5 (φ : R →+* S) (c : ℕ → ℤ) : PowerSeries.map φ (aux_sym_965 R c) = aux_sym_965 S c := by
  ext n; simp [aux_sym_965]

theorem power_series_eq_of_ring_hom_lem_4 (φ : R →+* S) (c : ℕ → ℤ) (ζ : R) (l b : ℕ) :
    PowerSeries.map φ (aux_sym_10173 c ζ l b) = aux_sym_10173 c (φ ζ) l b := by
  ext n; simp [aux_sym_10173]

theorem aux_eq_lem_838 (c : ℕ → ℤ) (l b : ℕ) : aux_sym_10173 c (1 : R) l b = aux_sym_965 R c := by
  ext n; simp [aux_sym_10173, aux_sym_965]

theorem power_series_eq_zero_of_zmod_prime_lem_2 (hl : l.Prime) (Y : PowerSeries (ZMod l)) :
    aux_sym_8409 l PowerSeries.X (PowerSeries.expand l hl.ne_zero Y)
      (PowerSeries.expand l hl.ne_zero (PowerSeries.expand l hl.ne_zero Y)) (fun _ ↦ Y) = 0 := by
  have := Fact.mk hl
  have : ExpChar (ZMod l) l := ExpChar.prime hl
  have frob (f : PowerSeries (ZMod l)) : PowerSeries.expand l hl.ne_zero f = f ^ l := by
    simpa [ZMod.frobenius_zmod] using PowerSeries.map_frobenius_expand l hl.ne_zero (f := f)
  unfold aux_sym_8409
  rw [Finset.prod_const, Finset.card_range,
    ← frob (PowerSeries.expand l hl.ne_zero Y - PowerSeries.X ^ (l - 1) * Y),
    ← frob (PowerSeries.expand l hl.ne_zero Y)]
  simp only [map_sub, map_mul, map_pow, PowerSeries.expand_X]
  ring

end Algebra

section Disc

def powerSeriesSubringComplexDef_4 : Subring (PowerSeries ℂ) where
  carrier := {f | ∀ r : ℝ, 0 ≤ r → r < 1 → Summable fun n ↦ ‖PowerSeries.coeff n f‖ * r ^ n}
  zero_mem' _ _ _ := by simp
  one_mem' _ _ _ := summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
    simp [PowerSeries.coeff_one, Finset.mem_singleton.not.mp hn]
  add_mem' {f g} hf hg r h0 h1 := by
    refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
      ((hf r h0 h1).add (hg r h0 h1))
    rw [map_add, ← add_mul]
    gcongr
    exact norm_add_le _ _
  neg_mem' {f} hf r h0 h1 := by simpa using hf r h0 h1
  mul_mem' {f g} hf hg r h0 h1 := by
    have key := summable_norm_sum_mul_antidiagonal_of_summable_norm
      (f := fun n ↦ ‖PowerSeries.coeff n f‖ * r ^ n) (g := fun n ↦ ‖PowerSeries.coeff n g‖ * r ^ n)
      (by simpa [abs_of_nonneg h0] using hf r h0 h1) (by simpa [abs_of_nonneg h0] using hg r h0 h1)
    refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) key
    rw [PowerSeries.coeff_mul]
    calc ‖∑ p ∈ Finset.antidiagonal n, PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g‖ * r ^ n
        ≤ (∑ p ∈ Finset.antidiagonal n,
            ‖PowerSeries.coeff p.1 f‖ * ‖PowerSeries.coeff p.2 g‖) * r ^ n := by
          gcongr
          exact (norm_sum_le _ _).trans_eq (by simp_rw [norm_mul])
      _ = ∑ p ∈ Finset.antidiagonal n,
            ‖PowerSeries.coeff p.1 f‖ * r ^ p.1 * (‖PowerSeries.coeff p.2 g‖ * r ^ p.2) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          rw [← Finset.mem_antidiagonal.mp hp, pow_add]
          ring
      _ ≤ _ := Real.le_norm_self _

variable {u : ℂ}

theorem power_series_norm_of_complex_lem_2 {f : PowerSeries ℂ} (hf : f ∈ powerSeriesSubringComplexDef_4)
    (hu : ‖u‖ < 1) : Summable fun n ↦ ‖PowerSeries.coeff n f * u ^ n‖ := by
  simpa [norm_mul, norm_pow] using hf ‖u‖ (norm_nonneg u) hu

def complexNormDef_25 (u : ℂ) (hu : ‖u‖ < 1) : powerSeriesSubringComplexDef_4 →+* ℂ where
  toFun f := ∑' n, PowerSeries.coeff n (f : PowerSeries ℂ) * u ^ n
  map_one' := by
    rw [tsum_eq_single 0 fun n hn ↦ by simp [PowerSeries.coeff_one, hn]]
    simp
  map_mul' f g := by
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
      (power_series_norm_of_complex_lem_2 f.2 hu) (power_series_norm_of_complex_lem_2 g.2 hu)]
    refine tsum_congr fun n ↦ ?_
    rw [MulMemClass.coe_mul, PowerSeries.coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [← Finset.mem_antidiagonal.mp hp, pow_add]
    ring
  map_zero' := by simp
  map_add' f g := by
    rw [← (power_series_norm_of_complex_lem_2 f.2 hu).of_norm.tsum_add
      (power_series_norm_of_complex_lem_2 g.2 hu).of_norm]
    refine tsum_congr fun n ↦ ?_
    simp [add_mul]

theorem power_series_complex_of_norm_lem_3 (hu : ‖u‖ < 1) (f : powerSeriesSubringComplexDef_4) :
    HasSum (fun n ↦ PowerSeries.coeff n (f : PowerSeries ℂ) * u ^ n) (complexNormDef_25 u hu f) :=
  (power_series_norm_of_complex_lem_2 f.2 hu).of_norm.hasSum

theorem power_series_complex_mem_lem : (PowerSeries.X : PowerSeries ℂ) ∈ powerSeriesSubringComplexDef_4 :=
  fun _ _ _ ↦ summable_of_ne_finset_zero (s := {1}) fun n hn ↦ by
    simp [PowerSeries.coeff_X, Finset.mem_singleton.not.mp hn]

theorem complex_coeff_lem_2 :
    HasSum (fun n ↦ PowerSeries.coeff n (PowerSeries.X : PowerSeries ℂ) * u ^ n) u := by
  simpa using hasSum_single
    (f := fun n ↦ PowerSeries.coeff n (PowerSeries.X : PowerSeries ℂ) * u ^ n) 1
    fun n hn ↦ by simp [PowerSeries.coeff_X, hn]

theorem power_series_mem_of_complex_lem_2 {k : ℕ} (hk : k ≠ 0) {f : PowerSeries ℂ}
    (hf : f ∈ powerSeriesSubringComplexDef_4) : PowerSeries.expand k hk f ∈ powerSeriesSubringComplexDef_4 := by
  intro r h0 h1
  have hinj : Function.Injective (k * ·) := fun a b h ↦
    Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hk) h
  refine (hinj.summable_iff fun m hm ↦ ?_).mp ?_
  · rw [PowerSeries.coeff_expand_of_not_dvd k hk _ fun ⟨a, ha⟩ ↦ hm ⟨a, ha.symm⟩]
    simp
  · simpa [Function.comp_def, PowerSeries.coeff_expand_mul, pow_mul] using
      hf (r ^ k) (by positivity) (pow_lt_one₀ h0 h1 hk)

theorem power_series_coeff_of_complex_lem_2 {k : ℕ} (hk : k ≠ 0) {f : PowerSeries ℂ} {s : ℂ}
    (h : HasSum (fun n ↦ PowerSeries.coeff n f * (u ^ k) ^ n) s) :
    HasSum (fun n ↦ PowerSeries.coeff n (PowerSeries.expand k hk f) * u ^ n) s := by
  have hinj : Function.Injective (k * ·) := fun a b h ↦
    Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hk) h
  refine (hinj.hasSum_iff fun m hm ↦ ?_).mp ?_
  · rw [PowerSeries.coeff_expand_of_not_dvd k hk _ fun ⟨a, ha⟩ ↦ hm ⟨a, ha.symm⟩]
    simp
  · simpa [Function.comp_def, PowerSeries.coeff_expand_mul, pow_mul] using h

theorem mem_of_power_series_complex_lem_3 {f g : PowerSeries ℂ} (hf : f ∈ powerSeriesSubringComplexDef_4)
    (h : ∀ n, ‖PowerSeries.coeff n g‖ ≤ ‖PowerSeries.coeff n f‖) : g ∈ powerSeriesSubringComplexDef_4 :=
  fun r h0 h1 ↦ (hf r h0 h1).of_nonneg_of_le (fun n ↦ by positivity) fun n ↦ by gcongr; exact h n

theorem power_series_mem_of_complex_lem {a : ℕ → ℂ}
    (h : ∀ τ : ℍ, Summable fun n ↦ a n * Function.Periodic.qParam 1 τ ^ n) :
    PowerSeries.mk a ∈ powerSeriesSubringComplexDef_4 := by
  intro r h0 h1
  obtain ⟨τ, hτ⟩ : ∃ τ : ℍ, r < ‖Function.Periodic.qParam 1 τ‖ := by
    have hy0 : (0 : ℝ) < (1 - r) / 16 := by linarith
    refine ⟨⟨((1 - r) / 16 : ℝ) * Complex.I, by simpa using hy0⟩, ?_⟩
    rw [Function.Periodic.norm_qParam]
    calc r < -2 * Real.pi * ((1 - r) / 16) / 1 + 1 := by nlinarith [Real.pi_le_four]
      _ ≤ Real.exp (-2 * Real.pi * ((1 - r) / 16) / 1) := Real.add_one_le_exp _
      _ = _ := by simp
  set s := ‖Function.Periodic.qParam 1 τ‖
  have hs0 : 0 < s := h0.trans_lt hτ
  have ht := (h τ).tendsto_atTop_zero.norm
  rw [norm_zero] at ht
  refine Summable.of_norm_bounded_eventually_nat (g := fun n ↦ (r / s) ^ n)
    (summable_geometric_of_lt_one (by positivity) ((div_lt_one hs0).mpr hτ)) ?_
  filter_upwards [ht.eventually (gt_mem_nhds one_pos)] with n hn
  rw [norm_mul, norm_pow] at hn
  rw [Real.norm_of_nonneg (by positivity), PowerSeries.coeff_mk]
  calc ‖a n‖ * r ^ n = ‖a n‖ * s ^ n * (r / s) ^ n := by
        rw [div_pow]; field_simp
    _ ≤ 1 * (r / s) ^ n := by gcongr
    _ = (r / s) ^ n := one_mul _

end Disc

section Expansion

theorem finset_prod_eq_of_prime_lem (hl : l.Prime) (g : ℕ × ℕ × ℕ → ℂ) :
    ∏ x ∈ aux_sym_6642 l, g x = g (l, 0, 1) * ∏ b ∈ Finset.range l, g (1, b, l) := by
  have h_step_10179 : aux_sym_6642 l = insert (l, 0, 1) ((Finset.range l).image fun b ↦ (1, b, l)) := by
    ext ⟨a, b, d⟩
    simp only [aux_iff_lem_551, Finset.mem_insert, Finset.mem_image, Finset.mem_range,
      Prod.mk.injEq]
    constructor
    · rintro ⟨aux_sym_5150, -, aux_sym_7917⟩
      rcases hl.eq_one_or_self_of_dvd a ⟨d, aux_sym_5150.symm⟩ with ha | ha
      · subst ha
        exact Or.inr ⟨b, by omega, rfl, rfl, by omega⟩
      · subst ha
        have hd : d = 1 := Nat.eq_of_mul_eq_mul_left hl.pos (aux_sym_5150.trans (mul_one a).symm)
        exact Or.inl ⟨rfl, by omega, hd⟩
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨b', hb', rfl, rfl, rfl⟩)
      · exact ⟨mul_one _, hl.ne_zero, zero_lt_one⟩
      · exact ⟨one_mul _, hl.ne_zero, hb'⟩
  rw [h_step_10179, Finset.prod_insert, Finset.prod_image]
  · intro x _ y _ h
    simpa using h
  · rintro h
    obtain ⟨b, -, hb⟩ := Finset.mem_image.mp h
    simp only [Prod.mk.injEq] at hb
    exact hl.one_lt.ne hb.1

theorem power_series_complex_mem_of_prime_lem (hl : l.Prime) {c : ℕ → ℤ}
    (hc : ∀ τ : ℍ, HasSum (fun n ↦ (c n : ℂ) * Function.Periodic.qParam 1 τ ^ n)
      (Function.Periodic.qParam 1 τ * aux_sym_7873 τ)) (τ : ℍ) :
    HasSum (fun n ↦ PowerSeries.coeff n (aux_sym_8409 l PowerSeries.X
        (PowerSeries.expand l hl.ne_zero (aux_sym_965 ℂ c))
        (PowerSeries.expand l hl.ne_zero (PowerSeries.expand l hl.ne_zero (aux_sym_965 ℂ c)))
        (fun b ↦ aux_sym_10173 c (Complex.exp (2 * Real.pi * Complex.I / l)) l b)) *
          Function.Periodic.qParam l τ ^ n)
      (Function.Periodic.qParam l τ ^ (2 * l * l) *
        ((∏ x ∈ aux_sym_6642 l, (aux_sym_7873 τ - aux_sym_7873 (aux_sym_5569 x τ))) +
          (aux_sym_7873 τ ^ l - aux_sym_7873 τ) ^ 2)) := by
  have h_step_17229 := hl.ne_zero
  have hprim := Complex.isPrimitiveRoot_exp l h_step_17229
  set ζ := Complex.exp (2 * Real.pi * Complex.I / l)
  set T := Function.Periodic.qParam l τ with h_step_53689
  have h_step_25284 : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr h_step_17229
  have hT : ‖T‖ < 1 :=
    Function.Periodic.norm_qParam_lt_one (by exact_mod_cast hl.pos) τ.im_pos
  have aux_sym_5952 : aux_sym_965 ℂ c ∈ powerSeriesSubringComplexDef_4 := power_series_mem_of_complex_lem fun τ ↦ (hc τ).summable
  have hE := power_series_mem_of_complex_lem_2 h_step_17229 aux_sym_5952
  have h_step_266 := power_series_mem_of_complex_lem_2 h_step_17229 hE
  have hW (b : ℕ) : aux_sym_10173 c ζ l b ∈ powerSeriesSubringComplexDef_4 :=
    mem_of_power_series_complex_lem_3 aux_sym_5952 fun n ↦ by
      simp [aux_sym_10173, aux_sym_965, hprim.norm'_eq_one h_step_17229]
  let aux_sym_3673 : powerSeriesSubringComplexDef_4 := aux_sym_8409 l ⟨_, power_series_complex_mem_lem⟩ ⟨_, hE⟩ ⟨_, h_step_266⟩
    fun b ↦ ⟨_, hW b⟩
  have h_step_46499 := aux_eq_lem_13365 (l := l) powerSeriesSubringComplexDef_4.subtype ⟨_, power_series_complex_mem_lem⟩
    ⟨_, hE⟩ ⟨_, h_step_266⟩ fun b ↦ ⟨_, hW b⟩
  simp only [Subring.subtype_apply] at h_step_46499
  rw [← h_step_46499]
  convert power_series_complex_of_norm_lem_3 hT aux_sym_3673 using 1
  have h_step_48323 : ((l, 0, 1) : ℕ × ℕ × ℕ) ∈ aux_sym_6642 l :=
    aux_iff_lem_551.mpr ⟨mul_one l, h_step_17229, zero_lt_one⟩
  have h_step_33645 {b : ℕ} (hb : b < l) : ((1, b, l) : ℕ × ℕ × ℕ) ∈ aux_sym_6642 l :=
    aux_iff_lem_551.mpr ⟨one_mul l, h_step_17229, hb⟩
  have aux_sym_1386 : Function.Periodic.qParam 1 τ = T ^ l := by
    simp only [h_step_53689, Function.Periodic.qParam, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  have h_step_960 : Function.Periodic.qParam 1 (aux_sym_5569 (l, 0, 1) τ) = (T ^ l) ^ l := by
    simp only [h_step_53689, Function.Periodic.qParam, complex_eq_lem_47 h_step_48323, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
    simp
  have h_step_40234 (b : ℕ) (hb : b < l) :
      Function.Periodic.qParam 1 (aux_sym_5569 (1, b, l) τ) = ζ ^ b * T := by
    simp only [h_step_53689, ζ, Function.Periodic.qParam, complex_eq_lem_47 (h_step_33645 hb),
      ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  have aux_sym_6265 : complexNormDef_25 T hT ⟨_, power_series_complex_mem_lem⟩ = T :=
    (power_series_complex_of_norm_lem_3 hT _).unique complex_coeff_lem_2
  have aux_sym_7866 : complexNormDef_25 T hT ⟨_, hE⟩ = T ^ l * aux_sym_7873 τ :=
    (power_series_complex_of_norm_lem_3 hT _).unique <| power_series_coeff_of_complex_lem_2 h_step_17229 <| by
      simpa [aux_sym_965, aux_sym_1386] using hc τ
  have h_step_54489 : complexNormDef_25 T hT ⟨_, h_step_266⟩ = (T ^ l) ^ l * aux_sym_7873 (aux_sym_5569 (l, 0, 1) τ) :=
    (power_series_complex_of_norm_lem_3 hT _).unique <| power_series_coeff_of_complex_lem_2 h_step_17229 <| power_series_coeff_of_complex_lem_2 h_step_17229 <| by
      simpa [aux_sym_965, h_step_960] using hc (aux_sym_5569 (l, 0, 1) τ)
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := Nat.exists_eq_add_one.mpr hl.pos
  have aux_sym_5654 (b : ℕ) (hb : b < m + 1) :
      complexNormDef_25 T hT ⟨_, hW b⟩ = T * aux_sym_7873 (aux_sym_5569 (1, b, m + 1) τ) := by
    refine (power_series_complex_of_norm_lem_3 hT _).unique ?_
    have := (hc (aux_sym_5569 (1, b, m + 1) τ)).mul_left (ζ ^ (b * m))
    rw [h_step_40234 b hb] at this
    convert this using 1
    · funext n
      have e : n + (m + 1) - 1 = n + m := by omega
      simp only [aux_sym_10173, PowerSeries.coeff_mk, e]
      ring
    · rw [show ζ ^ (b * m) * (ζ ^ b * T * aux_sym_7873 (aux_sym_5569 (1, b, m + 1) τ)) =
          (ζ ^ (m + 1)) ^ b * (T * aux_sym_7873 (aux_sym_5569 (1, b, m + 1) τ)) by ring,
        hprim.pow_eq_one, one_pow, one_mul]
  rw [aux_eq_lem_13365, aux_sym_6265, aux_sym_7866, h_step_54489, finset_prod_eq_of_prime_lem hl]
  unfold aux_sym_8409
  simp only [Nat.add_sub_cancel]
  have aux_sym_8200 : ∏ b ∈ Finset.range (m + 1),
      (T ^ (m + 1) * aux_sym_7873 τ - T ^ m * complexNormDef_25 T hT ⟨_, hW b⟩) =
      (T ^ (m + 1)) ^ (m + 1) *
        ∏ b ∈ Finset.range (m + 1), (aux_sym_7873 τ - aux_sym_7873 (aux_sym_5569 (1, b, m + 1) τ)) := by
    calc _ = ∏ b ∈ Finset.range (m + 1),
          T ^ (m + 1) * (aux_sym_7873 τ - aux_sym_7873 (aux_sym_5569 (1, b, m + 1) τ)) :=
          Finset.prod_congr rfl fun b hb ↦ by rw [aux_sym_5654 b (Finset.mem_range.mp hb)]; ring
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  rw [aux_sym_8200]
  ring

theorem power_series_ideal_mem_of_prime_lem (hl : l.Prime) (c : ℕ → ℤ) {ζ : integralClosure ℤ ℂ}
    (hζ : (ζ : ℂ) = Complex.exp (2 * Real.pi * Complex.I / l)) (n : ℕ) :
    PowerSeries.coeff n (aux_sym_8409 l PowerSeries.X
        (PowerSeries.expand l hl.ne_zero (aux_sym_965 _ c))
        (PowerSeries.expand l hl.ne_zero (PowerSeries.expand l hl.ne_zero (aux_sym_965 _ c)))
        (fun b ↦ aux_sym_10173 c ζ l b)) ∈ Ideal.span {1 - ζ} := by
  set I := Ideal.span {1 - ζ}
  set π := Ideal.Quotient.mk I
  have h_step_49401 : π ζ = 1 := by
    rw [← map_one π]
    exact (Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton_self _)).symm
  have h_step_35672 : (l : integralClosure ℤ ℂ ⧸ I) = 0 := by
    have hsum : ∑ i ∈ Finset.range l, ζ ^ i = 0 := Subtype.ext <| by
      push_cast [hζ]
      exact (Complex.isPrimitiveRoot_exp l hl.ne_zero).geom_sum_eq_zero hl.one_lt
    simpa [π, h_step_49401] using congrArg π hsum
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← PowerSeries.coeff_map]
  rcases subsingleton_or_nontrivial (integralClosure ℤ ℂ ⧸ I) with hR | hR
  · exact Subsingleton.elim _ _
  have := Fact.mk hl
  have : CharP (integralClosure ℤ ℂ ⧸ I) l := (CharP.charP_iff_prime_eq_zero hl).mpr h_step_35672
  let ι : ZMod l →+* integralClosure ℤ ℂ ⧸ I := ZMod.castHom (dvd_refl l) _
  have h : PowerSeries.map π (aux_sym_8409 l PowerSeries.X
        (PowerSeries.expand l hl.ne_zero (aux_sym_965 _ c))
        (PowerSeries.expand l hl.ne_zero (PowerSeries.expand l hl.ne_zero (aux_sym_965 _ c)))
        (fun b ↦ aux_sym_10173 c ζ l b)) =
      PowerSeries.map ι (aux_sym_8409 l PowerSeries.X
        (PowerSeries.expand l hl.ne_zero (aux_sym_965 _ c))
        (PowerSeries.expand l hl.ne_zero (PowerSeries.expand l hl.ne_zero (aux_sym_965 _ c)))
        (fun _ ↦ aux_sym_965 _ c)) := by
    simp only [aux_eq_lem_13365, PowerSeries.map_expand, PowerSeries.map_X, power_series_eq_of_ring_hom_lem_5,
      power_series_eq_of_ring_hom_lem_4, h_step_49401, aux_eq_lem_838]
  rw [h, power_series_eq_zero_of_zmod_prime_lem_2 hl, map_zero, map_zero]

end Expansion

theorem ideal_complex_eq_of_prime_lem (hl : l.Prime) :
    ∃ ζ : integralClosure ℤ ℂ, (ζ : ℂ) = Complex.exp (2 * Real.pi * Complex.I / l) ∧
      ∃ c : ℕ → integralClosure ℤ ℂ, (∀ n, c n ∈ Ideal.span {1 - ζ}) ∧
        AuxNs5314 l (2 * l * l) c fun τ ↦
          (∏ x ∈ aux_sym_6642 l, (aux_sym_7873 τ - aux_sym_7873 (aux_sym_5569 x τ))) +
            (aux_sym_7873 τ ^ l - aux_sym_7873 τ) ^ 2 := by
  obtain ⟨c, -, -, hc⟩ := complex_eq_lem_59
  have hint : IsIntegral ℤ (Complex.exp (2 * Real.pi * Complex.I / l)) :=
    (Complex.isPrimitiveRoot_exp l hl.ne_zero).isIntegral hl.pos
  let ζ : integralClosure ℤ ℂ := ⟨_, hint⟩
  refine ⟨ζ, rfl, _, power_series_ideal_mem_of_prime_lem hl c rfl, fun τ ↦ ?_⟩
  convert power_series_complex_mem_of_prime_lem hl hc τ using 3 with n
  rw [← PowerSeries.coeff_map, aux_eq_lem_13365]
  simp only [PowerSeries.map_expand, PowerSeries.map_X, power_series_eq_of_ring_hom_lem_5, power_series_eq_of_ring_hom_lem_4]
  rfl

end aux_sym_3002
