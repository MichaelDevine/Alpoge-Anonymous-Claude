module

public import Proofs.CoreArithmetic.CoreArithmeticNs1176CoreArithmeticIff
public import Proofs.CoreArithmetic.ModularFormProd140
public import Proofs.PolynomialRings.ModularFormCombinatoricsGraphNs836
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

namespace CoreArithmeticNs1176

variable {l : ℕ}

section Algebra

variable {R S : Type*} [CommRing R] [CommRing S]

def prodDef_118 (l : ℕ) (x y z : R) (w : ℕ → R) : R :=
  (x ^ (l * (l - 1)) * y - z) * ∏ b ∈ Finset.range l, (y - x ^ (l - 1) * w b) +
    (y ^ l - x ^ (l * (l - 1)) * y) ^ 2

theorem combinatorics_graph_eq_lem_5060 {F : Type*} [FunLike F R S] [RingHomClass F R S] (φ : F) (x y z : R)
    (w : ℕ → R) :
    φ (prodDef_118 l x y z w) = prodDef_118 l (φ x) (φ y) (φ z) fun b ↦ φ (w b) := by
  simp [prodDef_118, map_prod]

def combinatoricsGraphDef_82 (R : Type*) [CommRing R] (c : ℕ → ℤ) : PowerSeries R :=
  PowerSeries.mk fun n ↦ (c n : R)

def combinatoricsGraphDef_644 (c : ℕ → ℤ) (ζ : R) (l b : ℕ) : PowerSeries R :=
  PowerSeries.mk fun n ↦ (c n : R) * ζ ^ (b * (n + l - 1))

theorem combinatorics_graph_eq_lem_6150 (φ : R →+* S) (c : ℕ → ℤ) : PowerSeries.map φ (combinatoricsGraphDef_82 R c) = combinatoricsGraphDef_82 S c := by
  ext n; simp [combinatoricsGraphDef_82]

theorem combinatorics_graph_eq_lem_4752 (φ : R →+* S) (c : ℕ → ℤ) (ζ : R) (l b : ℕ) :
    PowerSeries.map φ (combinatoricsGraphDef_644 c ζ l b) = combinatoricsGraphDef_644 c (φ ζ) l b := by
  ext n; simp [combinatoricsGraphDef_644]

theorem prime_zmod_eq_zero_lem (c : ℕ → ℤ) (l b : ℕ) : combinatoricsGraphDef_644 c (1 : R) l b = combinatoricsGraphDef_82 R c := by
  ext n; simp [combinatoricsGraphDef_644, combinatoricsGraphDef_82]

theorem combinatorics_graph_eq_zero_of_prime_zmod_lem (hl : l.Prime) (Y : PowerSeries (ZMod l)) :
    prodDef_118 l PowerSeries.X (PowerSeries.expand l hl.ne_zero Y)
      (PowerSeries.expand l hl.ne_zero (PowerSeries.expand l hl.ne_zero Y)) (fun _ ↦ Y) = 0 := by
  have := Fact.mk hl
  have : ExpChar (ZMod l) l := ExpChar.prime hl
  have frob (f : PowerSeries (ZMod l)) : PowerSeries.expand l hl.ne_zero f = f ^ l := by
    simpa [ZMod.frobenius_zmod] using PowerSeries.map_frobenius_expand l hl.ne_zero (f := f)
  unfold prodDef_118
  rw [Finset.prod_const, Finset.card_range,
    ← frob (PowerSeries.expand l hl.ne_zero Y - PowerSeries.X ^ (l - 1) * Y),
    ← frob (PowerSeries.expand l hl.ne_zero Y)]
  simp only [map_sub, map_mul, map_pow, PowerSeries.expand_X]
  ring

end Algebra

section Disc

def combinatoricsGraphDef_508 : Subring (PowerSeries ℂ) where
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

theorem coeff_norm_prop_lem_2 {f : PowerSeries ℂ} (hf : f ∈ combinatoricsGraphDef_508)
    (hu : ‖u‖ < 1) : Summable fun n ↦ ‖PowerSeries.coeff n f * u ^ n‖ := by
  simpa [norm_mul, norm_pow] using hf ‖u‖ (norm_nonneg u) hu

def IsNormNeZeroPred14 (u : ℂ) (hu : ‖u‖ < 1) : combinatoricsGraphDef_508 →+* ℂ where
  toFun f := ∑' n, PowerSeries.coeff n (f : PowerSeries ℂ) * u ^ n
  map_one' := by
    rw [tsum_eq_single 0 fun n hn ↦ by simp [PowerSeries.coeff_one, hn]]
    simp
  map_mul' f g := by
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
      (coeff_norm_prop_lem_2 f.2 hu) (coeff_norm_prop_lem_2 g.2 hu)]
    refine tsum_congr fun n ↦ ?_
    rw [MulMemClass.coe_mul, PowerSeries.coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [← Finset.mem_antidiagonal.mp hp, pow_add]
    ring
  map_zero' := by simp
  map_add' f g := by
    rw [← (coeff_norm_prop_lem_2 f.2 hu).of_norm.tsum_add
      (coeff_norm_prop_lem_2 g.2 hu).of_norm]
    refine tsum_congr fun n ↦ ?_
    simp [add_mul]

theorem has_sum_coeff_prop_of_norm_lem_2 (hu : ‖u‖ < 1) (f : combinatoricsGraphDef_508) :
    HasSum (fun n ↦ PowerSeries.coeff n (f : PowerSeries ℂ) * u ^ n) (IsNormNeZeroPred14 u hu f) :=
  (coeff_norm_prop_lem_2 f.2 hu).of_norm.hasSum

theorem combinatorics_graph_mem_lem_46 : (PowerSeries.X : PowerSeries ℂ) ∈ combinatoricsGraphDef_508 :=
  fun _ _ _ ↦ summable_of_ne_finset_zero (s := {1}) fun n hn ↦ by
    simp [PowerSeries.coeff_X, Finset.mem_singleton.not.mp hn]

theorem has_sum_coeff_eq_lem_6 :
    HasSum (fun n ↦ PowerSeries.coeff n (PowerSeries.X : PowerSeries ℂ) * u ^ n) u := by
  simpa using hasSum_single
    (f := fun n ↦ PowerSeries.coeff n (PowerSeries.X : PowerSeries ℂ) * u ^ n) 1
    fun n hn ↦ by simp [PowerSeries.coeff_X, hn]

theorem combinatorics_graph_mem_lem_272 {k : ℕ} (hk : k ≠ 0) {f : PowerSeries ℂ}
    (hf : f ∈ combinatoricsGraphDef_508) : PowerSeries.expand k hk f ∈ combinatoricsGraphDef_508 := by
  intro r h0 h1
  have hinj : Function.Injective (k * ·) := fun a b h ↦
    Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hk) h
  refine (hinj.summable_iff fun m hm ↦ ?_).mp ?_
  · rw [PowerSeries.coeff_expand_of_not_dvd k hk _ fun ⟨a, ha⟩ ↦ hm ⟨a, ha.symm⟩]
    simp
  · simpa [Function.comp_def, PowerSeries.coeff_expand_mul, pow_mul] using
      hf (r ^ k) (by positivity) (pow_lt_one₀ h0 h1 hk)

theorem has_sum_coeff_prop_lem {k : ℕ} (hk : k ≠ 0) {f : PowerSeries ℂ} {s : ℂ}
    (h : HasSum (fun n ↦ PowerSeries.coeff n f * (u ^ k) ^ n) s) :
    HasSum (fun n ↦ PowerSeries.coeff n (PowerSeries.expand k hk f) * u ^ n) s := by
  have hinj : Function.Injective (k * ·) := fun a b h ↦
    Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hk) h
  refine (hinj.hasSum_iff fun m hm ↦ ?_).mp ?_
  · rw [PowerSeries.coeff_expand_of_not_dvd k hk _ fun ⟨a, ha⟩ ↦ hm ⟨a, ha.symm⟩]
    simp
  · simpa [Function.comp_def, PowerSeries.coeff_expand_mul, pow_mul] using h

theorem combinatorics_graph_mem_of_coeff_norm_lem {f g : PowerSeries ℂ} (hf : f ∈ combinatoricsGraphDef_508)
    (h : ∀ n, ‖PowerSeries.coeff n g‖ ≤ ‖PowerSeries.coeff n f‖) : g ∈ combinatoricsGraphDef_508 :=
  fun r h0 h1 ↦ (hf r h0 h1).of_nonneg_of_le (fun n ↦ by positivity) fun n ↦ by gcongr; exact h n

theorem combinatorics_graph_mem_lem_64 {a : ℕ → ℂ}
    (h : ∀ τ : ℍ, Summable fun n ↦ a n * Function.Periodic.qParam 1 τ ^ n) :
    PowerSeries.mk a ∈ combinatoricsGraphDef_508 := by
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

theorem prod_mem_of_prime_lem (hl : l.Prime) (g : ℕ × ℕ × ℕ → ℂ) :
    ∏ x ∈ coreArithmeticDef_1772 l, g x = g (l, 0, 1) * ∏ b ∈ Finset.range l, g (1, b, l) := by
  have h_closed_hyp_32 : coreArithmeticDef_1772 l = insert (l, 0, 1) ((Finset.range l).image fun b ↦ (1, b, l)) := by
    ext ⟨a, b, d⟩
    simp only [core_arithmetic_iff_lem_312, Finset.mem_insert, Finset.mem_image, Finset.mem_range,
      Prod.mk.injEq]
    constructor
    · rintro ⟨matrix_det_le_of_cont_lem, -, supp_coeff_le_of_mvpoly_poly_lem_80⟩
      rcases hl.eq_one_or_self_of_dvd a ⟨d, matrix_det_le_of_cont_lem.symm⟩ with ha | ha
      · subst ha
        exact Or.inr ⟨b, by omega, rfl, rfl, by omega⟩
      · subst ha
        have hd : d = 1 := Nat.eq_of_mul_eq_mul_left hl.pos (matrix_det_le_of_cont_lem.trans (mul_one a).symm)
        exact Or.inl ⟨rfl, by omega, hd⟩
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨b', hb', rfl, rfl, rfl⟩)
      · exact ⟨mul_one _, hl.ne_zero, zero_lt_one⟩
      · exact ⟨one_mul _, hl.ne_zero, hb'⟩
  rw [h_closed_hyp_32, Finset.prod_insert, Finset.prod_image]
  · intro x _ y _ h
    simpa using h
  · rintro h
    obtain ⟨b, -, hb⟩ := Finset.mem_image.mp h
    simp only [Prod.mk.injEq] at hb
    exact hl.one_lt.ne hb.1

theorem has_sum_coeff_prop_of_prime_lem (hl : l.Prime) {c : ℕ → ℤ}
    (hc : ∀ τ : ℍ, HasSum (fun n ↦ (c n : ℂ) * Function.Periodic.qParam 1 τ ^ n)
      (Function.Periodic.qParam 1 τ * discrDef_10 τ)) (τ : ℍ) :
    HasSum (fun n ↦ PowerSeries.coeff n (prodDef_118 l PowerSeries.X
        (PowerSeries.expand l hl.ne_zero (combinatoricsGraphDef_82 ℂ c))
        (PowerSeries.expand l hl.ne_zero (PowerSeries.expand l hl.ne_zero (combinatoricsGraphDef_82 ℂ c)))
        (fun b ↦ combinatoricsGraphDef_644 c (Complex.exp (2 * Real.pi * Complex.I / l)) l b)) *
          Function.Periodic.qParam l τ ^ n)
      (Function.Periodic.qParam l τ ^ (2 * l * l) *
        ((∏ x ∈ coreArithmeticDef_1772 l, (discrDef_10 τ - discrDef_10 (coreArithmeticDef_1466 x τ))) +
          (discrDef_10 τ ^ l - discrDef_10 τ) ^ 2)) := by
  have h_ne_zero_hyp_608 := hl.ne_zero
  have hprim := Complex.isPrimitiveRoot_exp l h_ne_zero_hyp_608
  set ζ := Complex.exp (2 * Real.pi * Complex.I / l)
  set T := Function.Periodic.qParam l τ with h_step_hyp_60652
  have h_ne_zero_hyp_908 : (l : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr h_ne_zero_hyp_608
  have hT : ‖T‖ < 1 :=
    Function.Periodic.norm_qParam_lt_one (by exact_mod_cast hl.pos) τ.im_pos
  have matrix_eq_zero_lem_168 : combinatoricsGraphDef_82 ℂ c ∈ combinatoricsGraphDef_508 := combinatorics_graph_mem_lem_64 fun τ ↦ (hc τ).summable
  have hE := combinatorics_graph_mem_lem_272 h_ne_zero_hyp_608 matrix_eq_zero_lem_168
  have h_step_hyp_336 := combinatorics_graph_mem_lem_272 h_ne_zero_hyp_608 hE
  have hW (b : ℕ) : combinatoricsGraphDef_644 c ζ l b ∈ combinatoricsGraphDef_508 :=
    combinatorics_graph_mem_of_coeff_norm_lem matrix_eq_zero_lem_168 fun n ↦ by
      simp [combinatoricsGraphDef_644, combinatoricsGraphDef_82, hprim.norm'_eq_one h_ne_zero_hyp_608]
  let CoreArithmeticNs1442 : combinatoricsGraphDef_508 := prodDef_118 l ⟨_, combinatorics_graph_mem_lem_46⟩ ⟨_, hE⟩ ⟨_, h_step_hyp_336⟩
    fun b ↦ ⟨_, hW b⟩
  have h_step_hyp_52528 := combinatorics_graph_eq_lem_5060 (l := l) combinatoricsGraphDef_508.subtype ⟨_, combinatorics_graph_mem_lem_46⟩
    ⟨_, hE⟩ ⟨_, h_step_hyp_336⟩ fun b ↦ ⟨_, hW b⟩
  simp only [Subring.subtype_apply] at h_step_hyp_52528
  rw [← h_step_hyp_52528]
  convert has_sum_coeff_prop_of_norm_lem_2 hT CoreArithmeticNs1442 using 1
  have h_mem_hyp_3774 : ((l, 0, 1) : ℕ × ℕ × ℕ) ∈ coreArithmeticDef_1772 l :=
    core_arithmetic_iff_lem_312.mpr ⟨mul_one l, h_ne_zero_hyp_608, zero_lt_one⟩
  have h_step_hyp_38104 {b : ℕ} (hb : b < l) : ((1, b, l) : ℕ × ℕ × ℕ) ∈ coreArithmeticDef_1772 l :=
    core_arithmetic_iff_lem_312.mpr ⟨one_mul l, h_ne_zero_hyp_608, hb⟩
  have polynomial_rings_eq_lem_774 : Function.Periodic.qParam 1 τ = T ^ l := by
    simp only [h_step_hyp_60652, Function.Periodic.qParam, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  have h_ne_zero_hyp_30 : Function.Periodic.qParam 1 (coreArithmeticDef_1466 (l, 0, 1) τ) = (T ^ l) ^ l := by
    simp only [h_step_hyp_60652, Function.Periodic.qParam, core_arithmetic_eq_lem_1288 h_mem_hyp_3774, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
    simp
  have h_step_hyp_45578 (b : ℕ) (hb : b < l) :
      Function.Periodic.qParam 1 (coreArithmeticDef_1466 (1, b, l) τ) = ζ ^ b * T := by
    simp only [h_step_hyp_60652, ζ, Function.Periodic.qParam, core_arithmetic_eq_lem_1288 (h_step_hyp_38104 hb),
      ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  have wittSubspaceDef_596 : IsNormNeZeroPred14 T hT ⟨_, combinatorics_graph_mem_lem_46⟩ = T :=
    (has_sum_coeff_prop_of_norm_lem_2 hT _).unique has_sum_coeff_eq_lem_6
  have zmodDef_278 : IsNormNeZeroPred14 T hT ⟨_, hE⟩ = T ^ l * discrDef_10 τ :=
    (has_sum_coeff_prop_of_norm_lem_2 hT _).unique <| has_sum_coeff_prop_lem h_ne_zero_hyp_608 <| by
      simpa [combinatoricsGraphDef_82, polynomial_rings_eq_lem_774] using hc τ
  have h_step_hyp_61582 : IsNormNeZeroPred14 T hT ⟨_, h_step_hyp_336⟩ = (T ^ l) ^ l * discrDef_10 (coreArithmeticDef_1466 (l, 0, 1) τ) :=
    (has_sum_coeff_prop_of_norm_lem_2 hT _).unique <| has_sum_coeff_prop_lem h_ne_zero_hyp_608 <| has_sum_coeff_prop_lem h_ne_zero_hyp_608 <| by
      simpa [combinatoricsGraphDef_82, h_ne_zero_hyp_30] using hc (coreArithmeticDef_1466 (l, 0, 1) τ)
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := Nat.exists_eq_add_one.mpr hl.pos
  have coreArithmeticDef_1502 (b : ℕ) (hb : b < m + 1) :
      IsNormNeZeroPred14 T hT ⟨_, hW b⟩ = T * discrDef_10 (coreArithmeticDef_1466 (1, b, m + 1) τ) := by
    refine (has_sum_coeff_prop_of_norm_lem_2 hT _).unique ?_
    have := (hc (coreArithmeticDef_1466 (1, b, m + 1) τ)).mul_left (ζ ^ (b * m))
    rw [h_step_hyp_45578 b hb] at this
    convert this using 1
    · funext n
      have e : n + (m + 1) - 1 = n + m := by omega
      simp only [combinatoricsGraphDef_644, PowerSeries.coeff_mk, e]
      ring
    · rw [show ζ ^ (b * m) * (ζ ^ b * T * discrDef_10 (coreArithmeticDef_1466 (1, b, m + 1) τ)) =
          (ζ ^ (m + 1)) ^ b * (T * discrDef_10 (coreArithmeticDef_1466 (1, b, m + 1) τ)) by ring,
        hprim.pow_eq_one, one_pow, one_mul]
  rw [combinatorics_graph_eq_lem_5060, wittSubspaceDef_596, zmodDef_278, h_step_hyp_61582, prod_mem_of_prime_lem hl]
  unfold prodDef_118
  simp only [Nat.add_sub_cancel]
  have mvpoly_poly_tot_deg_le_lem_206 : ∏ b ∈ Finset.range (m + 1),
      (T ^ (m + 1) * discrDef_10 τ - T ^ m * IsNormNeZeroPred14 T hT ⟨_, hW b⟩) =
      (T ^ (m + 1)) ^ (m + 1) *
        ∏ b ∈ Finset.range (m + 1), (discrDef_10 τ - discrDef_10 (coreArithmeticDef_1466 (1, b, m + 1) τ)) := by
    calc _ = ∏ b ∈ Finset.range (m + 1),
          T ^ (m + 1) * (discrDef_10 τ - discrDef_10 (coreArithmeticDef_1466 (1, b, m + 1) τ)) :=
          Finset.prod_congr rfl fun b hb ↦ by rw [coreArithmeticDef_1502 b (Finset.mem_range.mp hb)]; ring
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  rw [mvpoly_poly_tot_deg_le_lem_206]
  ring

theorem ideal_coeff_mem_of_prime_lem_2 (hl : l.Prime) (c : ℕ → ℤ) {ζ : integralClosure ℤ ℂ}
    (hζ : (ζ : ℂ) = Complex.exp (2 * Real.pi * Complex.I / l)) (n : ℕ) :
    PowerSeries.coeff n (prodDef_118 l PowerSeries.X
        (PowerSeries.expand l hl.ne_zero (combinatoricsGraphDef_82 _ c))
        (PowerSeries.expand l hl.ne_zero (PowerSeries.expand l hl.ne_zero (combinatoricsGraphDef_82 _ c)))
        (fun b ↦ combinatoricsGraphDef_644 c ζ l b)) ∈ Ideal.span {1 - ζ} := by
  set I := Ideal.span {1 - ζ}
  set π := Ideal.Quotient.mk I
  have h_step_hyp_55778 : π ζ = 1 := by
    rw [← map_one π]
    exact (Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton_self _)).symm
  have h_eq_hyp_6198 : (l : integralClosure ℤ ℂ ⧸ I) = 0 := by
    have hsum : ∑ i ∈ Finset.range l, ζ ^ i = 0 := Subtype.ext <| by
      push_cast [hζ]
      exact (Complex.isPrimitiveRoot_exp l hl.ne_zero).geom_sum_eq_zero hl.one_lt
    simpa [π, h_step_hyp_55778] using congrArg π hsum
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← PowerSeries.coeff_map]
  rcases subsingleton_or_nontrivial (integralClosure ℤ ℂ ⧸ I) with hR | hR
  · exact Subsingleton.elim _ _
  have := Fact.mk hl
  have : CharP (integralClosure ℤ ℂ ⧸ I) l := (CharP.charP_iff_prime_eq_zero hl).mpr h_eq_hyp_6198
  let ι : ZMod l →+* integralClosure ℤ ℂ ⧸ I := ZMod.castHom (dvd_refl l) _
  have h : PowerSeries.map π (prodDef_118 l PowerSeries.X
        (PowerSeries.expand l hl.ne_zero (combinatoricsGraphDef_82 _ c))
        (PowerSeries.expand l hl.ne_zero (PowerSeries.expand l hl.ne_zero (combinatoricsGraphDef_82 _ c)))
        (fun b ↦ combinatoricsGraphDef_644 c ζ l b)) =
      PowerSeries.map ι (prodDef_118 l PowerSeries.X
        (PowerSeries.expand l hl.ne_zero (combinatoricsGraphDef_82 _ c))
        (PowerSeries.expand l hl.ne_zero (PowerSeries.expand l hl.ne_zero (combinatoricsGraphDef_82 _ c)))
        (fun _ ↦ combinatoricsGraphDef_82 _ c)) := by
    simp only [combinatorics_graph_eq_lem_5060, PowerSeries.map_expand, PowerSeries.map_X, combinatorics_graph_eq_lem_6150,
      combinatorics_graph_eq_lem_4752, h_step_hyp_55778, prime_zmod_eq_zero_lem]
  rw [h, combinatorics_graph_eq_zero_of_prime_zmod_lem hl, map_zero, map_zero]

end Expansion

theorem ideal_prod_mem_of_prime_lem (hl : l.Prime) :
    ∃ ζ : integralClosure ℤ ℂ, (ζ : ℂ) = Complex.exp (2 * Real.pi * Complex.I / l) ∧
      ∃ c : ℕ → integralClosure ℤ ℂ, (∀ n, c n ∈ Ideal.span {1 - ζ}) ∧
        CombinatoricsGraphNs836 l (2 * l * l) c fun τ ↦
          (∏ x ∈ coreArithmeticDef_1772 l, (discrDef_10 τ - discrDef_10 (coreArithmeticDef_1466 x τ))) +
            (discrDef_10 τ ^ l - discrDef_10 τ) ^ 2 := by
  obtain ⟨c, -, -, hc⟩ := has_sum_prop_lem
  have hint : IsIntegral ℤ (Complex.exp (2 * Real.pi * Complex.I / l)) :=
    (Complex.isPrimitiveRoot_exp l hl.ne_zero).isIntegral hl.pos
  let ζ : integralClosure ℤ ℂ := ⟨_, hint⟩
  refine ⟨ζ, rfl, _, ideal_coeff_mem_of_prime_lem_2 hl c rfl, fun τ ↦ ?_⟩
  convert has_sum_coeff_prop_of_prime_lem hl hc τ using 3 with n
  rw [← PowerSeries.coeff_map, combinatorics_graph_eq_lem_5060]
  simp only [PowerSeries.map_expand, PowerSeries.map_X, combinatorics_graph_eq_lem_6150, combinatorics_graph_eq_lem_4752]
  rfl

end CoreArithmeticNs1176
