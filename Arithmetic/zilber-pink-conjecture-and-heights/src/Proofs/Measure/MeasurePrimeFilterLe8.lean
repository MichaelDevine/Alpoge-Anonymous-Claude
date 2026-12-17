module

public import Proofs.Measure.MeasurePrimeFilterDefs7

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs5992
open aux_sym_10020 AuxNs355 aux_sym_10033
variable {K : Type} [Field K] [Infinite K] {M : aux_sym_3844.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p]
  [PerfectRing K p]
variable {N : Finset (OnePoint K)} {x y z₀ : OnePoint K → aux_sym_6424 M} {d m : ℝ} {φ w η : aux_sym_3096 p M}

theorem le_of_dist_lem_15 {s : OnePoint K} {z z' : aux_sym_6424 M} {ξ : aux_sym_3096 p M}
    (h : dist z z' ^ 2 + aux_sym_2804 ξ ^ 2 ≤ 2 * (AuxNs4528.aux_sym_281 s z' ξ - AuxNs4528.aux_sym_281 s z ξ)) (η : aux_sym_3096 p M) :
    aux_sym_6129 ξ η ≤ AuxNs4528.aux_sym_281 s z' η - AuxNs4528.aux_sym_281 s z η := by
  have e : √(dist z z' ^ 2 + aux_sym_2804 ξ ^ 2 - 2 * (AuxNs4528.aux_sym_281 s z' ξ - AuxNs4528.aux_sym_281 s z ξ)) = 0 :=
    Real.sqrt_eq_zero'.2 (by linarith)
  simpa [e] using AuxNs4528.dist_le_lem_173 ξ η s z z'

theorem aux_le_lem_1636 (h₀ : aux_sym_2804 (aux_sym_48 p N z₀) = 0) (hη : η.AuxNs1207) : AuxNs4528.AuxNs6552 N z₀ η ≤ 0 := by
  have := aux_sym_10020.aux_le_lem_2748 η (aux_sym_48 p N z₀)
  rw [h₀, mul_zero] at this
  linarith [(aux_lem_17755 p N z₀).le η hη, le_abs_self (aux_sym_6129 η (aux_sym_48 p N z₀))]

theorem sum_eq_of_finset_lem_115 (N : Finset (OnePoint K)) (x y : OnePoint K → aux_sym_6424 M) (η : aux_sym_3096 p M) :
    AuxNs4528.AuxNs6552 N x η - AuxNs4528.AuxNs6552 N y η = ∑ v ∈ N, (AuxNs4528.aux_sym_281 v (x v) η - AuxNs4528.aux_sym_281 v (y v) η) := by
  rw [AuxNs4528.AuxNs6552, AuxNs4528.AuxNs6552, Finset.sum_sub_distrib]
  ring

theorem dist_le_lem_240 (hw : aux_sym_5497 N y m w) {v} (aux_sym_6589 : v ∈ N) (z : aux_sym_6424 M) :
    m ^ 2 - dist (y v) z * m ≤ AuxNs4528.aux_sym_281 v z w := by
  have := AuxNs4528.dist_le_lem_345 w v (y v) z
  rw [hw.con v aux_sym_6589, hw.norm] at this
  linarith

theorem le_of_nnreal_lem_56 (hw : aux_sym_5497 N y m w) {v} (aux_sym_6589 : v ∈ N) (hn : aux_sym_2804 (y v) = m) {θ : ℝ≥0}
    (hθ : θ ≤ 1) (η : aux_sym_3096 p M) : θ * aux_sym_6129 w η ≤ AuxNs4528.aux_sym_281 v (θ • y v) η := by
  have hc := AuxNs4528.aux_lem_17396 w v 0 (y v) θ ⟨θ.coe_nonneg, hθ⟩
  simp only [aux_sym_10020.aux_eq_lem_15348 _ _ ⟨θ.coe_nonneg, hθ⟩, aux_sym_10020.eq_zero_of_nnreal_lem, aux_sym_10020.aux_sym_3680,
    Real.toNNReal_coe, AuxNs4528.aux_eq_zero_lem_1836, hw.con v aux_sym_6589, mul_zero, zero_add] at hc
  have := le_of_dist_lem_15 (s := v) (z := 0) (z' := θ • y v) (ξ := θ • w) (by
    rw [dist_comm, show dist (θ • y v) 0 = θ * m from (aux_sym_10020.aux_eq_lem_14871 θ (y v)).trans (by rw [hn]),
      aux_sym_10020.aux_eq_lem_14871, hw.norm,
      AuxNs4528.eq_of_nnreal_lem_86, AuxNs4528.eq_of_nnreal_lem_86, AuxNs4528.aux_eq_zero_lem_1836]
    nlinarith [mul_le_mul_of_nonneg_left hc θ.2]) η
  rwa [aux_sym_10020.aux_sym_1725, AuxNs4528.aux_eq_zero_lem_1836, sub_zero] at this

structure AuxNs59 (N : Finset (OnePoint K)) (z₀ x : OnePoint K → aux_sym_6424 M) (d : ℝ) (φ : aux_sym_3096 p M) :
    Prop where
  aux_sym_1933 : aux_sym_2804 (aux_sym_48 p N z₀) = 0
  aux_sym_3399 : ∀ v ∈ N, dist (z₀ v) (x v) = d
  fin : φ.AuxNs1207
  norm : aux_sym_2804 φ = d
  deg : AuxNs4528.AuxNs6552 N z₀ φ = 0
  slope : ∀ v ∈ N, AuxNs4528.aux_sym_281 v (x v) φ - AuxNs4528.aux_sym_281 v (z₀ v) φ = d ^ 2

theorem aux_lem_1144 (hN : 0 < N.card) (h₀ : aux_sym_2804 (aux_sym_48 p N z₀) = 0)
    (hd : ∀ v ∈ N, dist (z₀ v) (x v) = d) (hS : aux_sym_2804 (aux_sym_48 p N x) = N.card * d) :
    ∃ φ : aux_sym_3096 p M, AuxNs59 N z₀ x d φ := by
  have hk : (0 : ℝ) < N.card := by exact_mod_cast hN
  have H := aux_lem_17755 p N x
  set φ := ((N.card : ℝ≥0)⁻¹) • aux_sym_48 p N x with hφ
  have hn : aux_sym_2804 φ = d := by rw [hφ, aux_sym_10020.aux_eq_lem_14871, hS]; push_cast; field_simp
  have hx : AuxNs4528.AuxNs6552 N x φ = N.card * d ^ 2 := by
    rw [hφ, AuxNs4528.eq_of_nnreal_lem_238, H.eq, hS]; push_cast; field_simp
  have hle : ∀ v ∈ N, AuxNs4528.aux_sym_281 v (x v) φ - AuxNs4528.aux_sym_281 v (z₀ v) φ ≤ d ^ 2 := fun v aux_sym_6589 => by
    have := AuxNs4528.dist_le_lem_345 φ v (x v) (z₀ v)
    rwa [dist_comm, hd v aux_sym_6589, hn, ← sq] at this
  have e := sum_eq_of_finset_lem_115 N x z₀ φ
  have h0 := aux_le_lem_1636 h₀ (H.fin.smul ((N.card : ℝ≥0)⁻¹))
  have hs := Finset.sum_le_sum hle
  rw [Finset.sum_const, nsmul_eq_mul] at hs
  refine ⟨φ, h₀, hd, H.fin.smul _, hn, by linarith, (Finset.sum_eq_sum_iff_of_le hle).1 ?_⟩
  rw [Finset.sum_const, nsmul_eq_mul]
  linarith

namespace AuxNs59
variable (h : AuxNs59 N z₀ x d φ)
include h

theorem aux_sym_7026 {v} (aux_sym_6589 : v ∈ N) (η : aux_sym_3096 p M) :
    aux_sym_6129 φ η ≤ AuxNs4528.aux_sym_281 v (x v) η - AuxNs4528.aux_sym_281 v (z₀ v) η :=
  le_of_dist_lem_15 (by rw [h.aux_sym_3399 v aux_sym_6589, h.norm, h.slope v aux_sym_6589]; linarith) η

private theorem card_eq_lem_92 {z : OnePoint K → aux_sym_6424 M} {θ : ℝ≥0} (hz : ∀ v ∈ N, dist (z v) (z₀ v) ≤ θ * d ∧
    θ * d ^ 2 ≤ AuxNs4528.aux_sym_281 v (z v) φ - AuxNs4528.aux_sym_281 v (z₀ v) φ) : aux_sym_48 p N z = (N.card * θ) • φ := by
  have H := aux_lem_17755 p N z
  have hn := aux_sym_10020.aux_sym_6881 (aux_sym_48 p N z)
  have hk : (0 : ℝ) ≤ N.card * θ := by positivity
  have s1 := Finset.sum_le_sum fun v aux_sym_6589 => (AuxNs4528.dist_le_lem_345 (aux_sym_48 p N z) v (z v) (z₀ v)).trans
    (mul_le_mul_of_nonneg_right (hz v aux_sym_6589).1 hn)
  have s2 := Finset.sum_le_sum fun v aux_sym_6589 => (hz v aux_sym_6589).2
  rw [Finset.sum_const, nsmul_eq_mul] at s1 s2
  have ha : aux_sym_2804 (aux_sym_48 p N z) ≤ N.card * θ * d := by
    nlinarith [H.eq, mul_nonneg hk (h.norm ▸ aux_sym_10020.aux_sym_6881 φ), sum_eq_of_finset_lem_115 N z z₀ (aux_sym_48 p N z),
      aux_le_lem_1636 h.aux_sym_1933 H.fin]
  refine (H.aux_eq_lem_154 (h.fin.smul _) ?_).symm
  rw [AuxNs4528.eq_of_nnreal_lem_238, aux_sym_10020.aux_eq_lem_14871, h.norm]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left (show N.card * (θ * d ^ 2) ≤ AuxNs4528.AuxNs6552 N z φ by
    linarith [h.deg, sum_eq_of_finset_lem_115 N z z₀ φ]) hk, pow_le_pow_left₀ hn ha 2]

theorem card_eq_of_nnreal_lem {θ : ℝ≥0} (hθ : θ ≤ 1) :
    aux_sym_48 p N (fun v => aux_sym_3431 (z₀ v) (x v) θ) = (N.card * θ) • φ := by
  refine h.card_eq_lem_92 fun v aux_sym_6589 => ⟨?_, ?_⟩
  · have := dist_le_lem_306 (z₀ v) (x v) (z₀ v) ⟨θ.coe_nonneg, hθ⟩
    rw [dist_self, h.aux_sym_3399 v aux_sym_6589] at this
    rw [dist_comm]
    exact (pow_le_pow_iff_left₀ dist_nonneg
      (mul_nonneg θ.coe_nonneg (h.norm ▸ aux_sym_10020.aux_sym_6881 φ)) two_ne_zero).1 (by linarith)
  · have := AuxNs4528.aux_lem_17396 φ v (z₀ v) (x v) θ ⟨θ.coe_nonneg, hθ⟩
    have e : (θ : ℝ) * (AuxNs4528.aux_sym_281 v (x v) φ - AuxNs4528.aux_sym_281 v (z₀ v) φ) = θ * d ^ 2 := by
      rw [h.slope v aux_sym_6589]
    simp only at this
    linarith

theorem le_of_dist_nnreal_lem_6 (hN : 0 < N.card) (hw : aux_sym_5497 N y m w) {α r : ℝ} (hα : 0 < α)
    (hk : N.card * α = N.card - 2) (hy : ∀ v ∈ N, dist (y v) (z₀ v) = α * m)
    (hr : ∀ v ∈ N, dist (y v) (x v) ^ 2 = r) {θ : ℝ≥0} (h0 : 0 < θ) (hθ : θ ≤ 1) :
    α ^ 2 * m ^ 2 + d ^ 2 - r ≤ 2 * α * aux_sym_6129 w φ + θ * d ^ 2 := by
  have H := (aux_lem_17755 p N fun v => aux_sym_3431 (z₀ v) (x v) θ).le w hw.fin
  rw [h.card_eq_of_nnreal_lem hθ, aux_sym_10020.eq_of_nnreal_lem_359, AuxNs4528.AuxNs6552, hw.dg] at H
  push_cast at H
  have s : ∀ v ∈ N, θ * (α ^ 2 * m ^ 2 - r + (1 - θ) * d ^ 2) / 2 + α * m ^ 2 - α ^ 2 * m ^ 2
      ≤ α * AuxNs4528.aux_sym_281 v (aux_sym_3431 (z₀ v) (x v) θ) w := fun v aux_sym_6589 => by
    have h1 := dist_le_lem_306 (z₀ v) (x v) (y v) ⟨θ.coe_nonneg, hθ⟩
    rw [hy v aux_sym_6589, hr v aux_sym_6589, h.aux_sym_3399 v aux_sym_6589] at h1
    nlinarith [dist_le_lem_240 hw aux_sym_6589 (aux_sym_3431 (z₀ v) (x v) θ),
      sq_nonneg (α * m - dist (y v) (aux_sym_3431 (z₀ v) (x v) θ))]
  have := Finset.sum_le_sum s
  rw [← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul] at this
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < N.card * θ)
  linarith [mul_le_mul_of_nonneg_left H hα.le, congrArg (· * (α * m ^ 2)) hk]

theorem aux_le_lem_7727 (hN : 0 < N.card) (hw : aux_sym_5497 N y m w) {α r : ℝ} (hα : 0 < α)
    (hk : N.card * α = N.card - 2) (hy : ∀ v ∈ N, dist (y v) (z₀ v) = α * m)
    (hr : ∀ v ∈ N, dist (y v) (x v) ^ 2 = r) : α ^ 2 * m ^ 2 + d ^ 2 - r ≤ 2 * α * aux_sym_6129 w φ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have e : ((ε / (ε + d ^ 2)).toNNReal : ℝ) = ε / (ε + d ^ 2) :=
    Real.coe_toNNReal _ (by positivity)
  have := h.le_of_dist_nnreal_lem_6 hN hw hα hk hy hr (θ := (ε / (ε + d ^ 2)).toNNReal)
    (Real.toNNReal_pos.2 (by positivity))
    (by rw [← NNReal.coe_le_coe, e, NNReal.coe_one, div_le_one (by positivity)]; nlinarith)
  rw [e, div_mul_eq_mul_div] at this
  linarith [(div_le_iff₀ (by positivity)).2 (by nlinarith : ε * d ^ 2 ≤ ε * (ε + d ^ 2))]

end AuxNs59

theorem aux_le_lem_9042 {a b : OnePoint K} (hab : a ≠ b) (u u' : aux_sym_6424 M) (hη : η.AuxNs1207)
    (c : OnePoint K) : AuxNs4528.aux_sym_281 a u η + AuxNs4528.aux_sym_281 b u' η - η.aux_sym_92 ≤ aux_sym_6129 (η.aux_sym_347 c) (u ⊞₂ u') := by
  have := AuxNs4528.aux_le_lem_412 η (AuxNs4528.aux_sym_2745 _ (u ⊞₂ u')) c
  rw [AuxNs4528.aux_eq_lem_12057] at this
  linarith [aux_sym_1955 p hab u u' hη]

section Order
variable {f t : ℝ} {β : ℝ≥0} (h : AuxNs59 N (fun v => β • y v) x d φ) (hw : aux_sym_5497 N y m w)
  (hy : ∀ v ∈ N, aux_sym_2804 (y v) = m) (hx : ∀ v ∈ N, aux_sym_2804 (x v) ^ 2 = f)
  (ht : ∀ v ∈ N, aux_sym_6129 (y v) (x v) = t)
include hy in
omit [Infinite K] in
private theorem dist_eq_lem_49 {v} (aux_sym_6589 : v ∈ N) : dist (y v) (β • y v) = |1 - (β : ℝ)| * m := by
  have := aux_sym_10020.dist_nnreal_fld 1 β (y v)
  rw [one_smul, NNReal.coe_one] at this
  rw [this]
  exact congrArg (|1 - (β : ℝ)| * ·) (hy v aux_sym_6589)

include h hy hx ht
private theorem AuxNs59.aux_eq_lem_2352 {v} (aux_sym_6589 : v ∈ N) : d ^ 2 = β ^ 2 * m ^ 2 + f - 2 * β * t := by
  have := aux_sym_10020.dist_lem (β • y v) (x v)
  rw [show dist (β • y v) (x v) = d from h.aux_sym_3399 v aux_sym_6589, aux_sym_10020.aux_eq_lem_14871, aux_sym_10020.aux_sym_1725, hy v aux_sym_6589,
    hx v aux_sym_6589, ht v aux_sym_6589] at this
  linarith

include hw
private theorem AuxNs59.le_of_card_lem_2 {v} (aux_sym_6589 : v ∈ N) {s : ℝ} (hs : 0 < s) (hk : N.card * s = N.card - 2)
    (he : |1 - (β : ℝ)| = s) : (1 - β) * (t - β * m ^ 2) ≤ s * aux_sym_6129 w φ := by
  have := h.aux_le_lem_7727 (Finset.card_pos.2 ⟨v, aux_sym_6589⟩) hw hs hk (fun _ => he ▸ dist_eq_lem_49 hy)
    fun u hu => by rw [aux_sym_10020.dist_lem, hy u hu, hx u hu, ht u hu]
  subst he
  rw [sq_abs] at this
  linarith [h.aux_eq_lem_2352 hy hx ht aux_sym_6589]

theorem AuxNs59.aux_decl_171 (hk : N.card * (β : ℝ) = 2 * N.card - 2) (hβ : 1 < β) {a b c} (ha : a ∈ N)
    (hb : b ∈ N) (hc : c ∈ N) (hab : a ≠ b) : m ^ 2 - t ≤ aux_sym_6129 (y c) (x a ⊞₂ y b) := by
  have hβ' : (1 : ℝ) < β := by exact_mod_cast hβ
  have e : |1 - (β : ℝ)| = β - 1 := by rw [abs_sub_comm]; exact abs_of_pos (by linarith)
  have hip := h.le_of_card_lem_2 hw hy hx ht ha (by linarith) (by linarith) e
  have hca := dist_le_lem_240 hw ha (β • y a)
  rw [dist_eq_lem_49 hy ha, e] at hca
  have h3 := aux_le_lem_9042 hab (x a) (y b) hw.fin c
  rw [hw.aux_sym_347 hc (hy c hc), hw.con b hb, hw.dg] at h3
  linarith [h.aux_sym_7026 ha w, aux_sym_10020.aux_sym_876 φ w,
    le_of_mul_le_mul_left (by linarith : (β - 1) * (β * m ^ 2 - t) ≤ (β - 1) * aux_sym_6129 w φ)
      (sub_pos.2 hβ')]

theorem AuxNs59.aux_decl_293 (hk : N.card * (β : ℝ) = 2) (hβ : β < 1) {a b c} (ha : a ∈ N) (hb : b ∈ N)
    (hc : c ∈ N) (hab : a ≠ b) : f - t ≤ aux_sym_6129 (x c) (y a ⊞₂ x b) := by
  have hβ' : (β : ℝ) < 1 := by exact_mod_cast hβ
  have hip := h.le_of_card_lem_2 hw hy hx ht ha (by linarith) (by linarith) (abs_of_pos (by linarith))
  have hww : aux_sym_6129 w w = m ^ 2 := by rw [aux_sym_10020.aux_sym_2604, hw.norm]
  have hs := le_of_nnreal_lem_56 hw ha (hy a ha) hβ.le w
  have hf := AuxNs4528.aux_le_lem_9326 w a (x a)
  rw [hww] at hs
  rw [hw.aux_sym_347 ha (hy a ha), aux_sym_10020.aux_sym_876, ht a ha] at hf
  have hφw : aux_sym_6129 φ w = t - β * m ^ 2 := le_antisymm (by linarith [h.aux_sym_7026 ha w])
    (by rw [aux_sym_10020.aux_sym_876]; exact le_of_mul_le_mul_left hip (sub_pos.2 hβ'))
  have hΦ : aux_sym_2804 (φ ⊞₂ β • w) ^ 2 = f := by
    rw [aux_sym_10020.aux_eq_lem_15214, aux_sym_10020.aux_eq_lem_14871, h.norm, hw.norm, aux_sym_10020.eq_of_nnreal_lem_359, hφw,
      h.aux_eq_lem_2352 hy hx ht ha]
    ring
  have h_step_26180 := aux_sym_10020.aux_lem_27896 w φ (β • w)
  have h_step_43965 := aux_sym_10020.aux_lem_27896 φ φ (β • w)
  rw [aux_sym_10020.eq_of_nnreal_lem_359, hww] at h_step_26180
  rw [aux_sym_10020.eq_of_nnreal_lem_359, aux_sym_10020.aux_sym_2604, h.norm, hφw, h.aux_eq_lem_2352 hy hx ht ha] at h_step_43965
  have h_step_36897 : t ≤ aux_sym_6129 w (φ ⊞₂ β • w) := by linarith [aux_sym_10020.aux_sym_876 φ w]
  have hcon : ∀ v ∈ N, f ≤ AuxNs4528.aux_sym_281 v (x v) (φ ⊞₂ β • w) := fun v aux_sym_6589 => by
    linarith [h.aux_sym_7026 aux_sym_6589 (φ ⊞₂ β • w), le_of_nnreal_lem_56 hw aux_sym_6589 (hy v aux_sym_6589) hβ.le (φ ⊞₂ β • w),
      mul_le_mul_of_nonneg_left h_step_36897 β.coe_nonneg]
  have h_step_23817 : ∀ v ∈ N, (φ ⊞₂ β • w).aux_sym_347 v = x v := fun v aux_sym_6589 => by
    have h1 := AuxNs4528.aux_le_lem_9326 (φ ⊞₂ β • w) v (x v)
    have h2 := aux_sym_10020.dist_lem ((φ ⊞₂ β • w).aux_sym_347 v) (x v)
    rw [AuxNs4528.aux_eq_lem_8989, hx v aux_sym_6589, hΦ, aux_sym_10020.aux_sym_876] at h2
    exact dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1
      (le_antisymm (by linarith [hcon v aux_sym_6589]) (sq_nonneg _)))
  have s1 : ∑ v ∈ N, (β : ℝ) * m ^ 2 ≤ ∑ v ∈ N, AuxNs4528.aux_sym_281 v (β • y v) w :=
    Finset.sum_le_sum fun v aux_sym_6589 => hww ▸ le_of_nnreal_lem_56 hw aux_sym_6589 (hy v aux_sym_6589) hβ.le w
  have s2 : ∑ v ∈ N, AuxNs4528.aux_sym_281 v (β • y v) (φ ⊞₂ β • w) ≤ ∑ v ∈ N, (β : ℝ) * t :=
    Finset.sum_le_sum fun v aux_sym_6589 => by
      have := AuxNs4528.aux_le_lem_9326 (φ ⊞₂ β • w) v (x v)
      rw [h_step_23817 v aux_sym_6589, aux_sym_10020.aux_sym_2604, hx v aux_sym_6589] at this
      linarith [h.aux_sym_7026 aux_sym_6589 (φ ⊞₂ β • w)]
  rw [Finset.sum_const, nsmul_eq_mul] at s1 s2
  have hD := AuxNs4528.aux_le_lem_7187 N (fun v => β • y v) h.fin (hw.fin.smul β)
  rw [AuxNs4528.eq_of_nnreal_lem_238, h.deg] at hD
  simp only [AuxNs4528.AuxNs6552, hw.dg] at hD
  have h3 := aux_le_lem_9042 hab (y a) (x b) (h.fin.box (hw.fin.smul β)) c
  have h4 := le_of_nnreal_lem_56 hw ha (hy a ha) le_rfl (φ ⊞₂ β • w)
  rw [h_step_23817 c hc] at h3
  rw [one_smul, NNReal.coe_one, one_mul] at h4
  have h_step_10580 : 0 ≤ ∑ v ∈ N, AuxNs4528.aux_sym_281 v (β • y v) w - 2 * m ^ 2 := by
    linarith [congrArg (· * m ^ 2) hk]
  linarith [hcon b hb, mul_nonneg β.coe_nonneg h_step_10580, congrArg (· * t) hk]

end Order

end aux_sym_4249.aux_sym_1256.AuxNs5992
