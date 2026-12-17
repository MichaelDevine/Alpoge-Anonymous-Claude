module

public import Proofs.Measure.MeasurePrimeFilterDefs3

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs5992
open aux_sym_10020 AuxNs355 aux_sym_10033
variable {K : Type} [Field K] [Infinite K] {M : aux_sym_3844.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable {N : Finset (OnePoint K)} {x y z₀ : OnePoint K → aux_sym_6424 M} {d m : ℝ} {φ w η : aux_sym_3096 p M}

theorem le_of_dist_lem_15 {s : OnePoint K} {z z' : aux_sym_6424 M} {ξ : aux_sym_3096 p M}
    (h : dist z z' ^ 2 + aux_sym_2804 ξ ^ 2 ≤ 2 * (AuxNs4528.aux_sym_281 s z' ξ - AuxNs4528.aux_sym_281 s z ξ)) (η : aux_sym_3096 p M) :
    aux_sym_6129 ξ η ≤ AuxNs4528.aux_sym_281 s z' η - AuxNs4528.aux_sym_281 s z η := by
  simpa [Real.sqrt_eq_zero_of_nonpos (sub_nonpos.2 h)] using AuxNs4528.dist_le_lem_173 ξ η s z z'

theorem aux_le_lem_1636 (h₀ : aux_sym_2804 (aux_sym_48 p N z₀) = 0) (hη : η.AuxNs1207) : AuxNs4528.AuxNs6552 N z₀ η ≤ 0 := by
  simpa [aux_iff_lem_479.1 h₀] using (aux_lem_17755 p N z₀).le η hη

theorem sum_eq_of_finset_lem_115 (N : Finset (OnePoint K)) (x y : OnePoint K → aux_sym_6424 M) (η : aux_sym_3096 p M) :
    AuxNs4528.AuxNs6552 N x η - AuxNs4528.AuxNs6552 N y η = ∑ v ∈ N, (AuxNs4528.aux_sym_281 v (x v) η - AuxNs4528.aux_sym_281 v (y v) η) := by
  rw [Finset.sum_sub_distrib, AuxNs4528.AuxNs6552, AuxNs4528.AuxNs6552]
  ring

theorem dist_le_lem_240 (hw : aux_sym_5497 N y m w) {v} (aux_sym_6589 : v ∈ N) (z : aux_sym_6424 M) :
    m ^ 2 - dist (y v) z * m ≤ AuxNs4528.aux_sym_281 v z w := by
  have := AuxNs4528.dist_le_lem_345 w v (y v) z
  rw [hw.con v aux_sym_6589, hw.norm] at this
  linarith
theorem le_of_nnreal_lem_56 (hw : aux_sym_5497 N y m w) {v} (aux_sym_6589 : v ∈ N) (hn : aux_sym_2804 (y v) = m) {θ : ℝ≥0} (hθ : θ ≤ 1)
    (η : aux_sym_3096 p M) : θ * aux_sym_6129 w η ≤ AuxNs4528.aux_sym_281 v (θ • y v) η := by
  have h_step_23956 : (θ : ℝ) ≤ 1 := hθ
  have hd : dist (y v) (θ • y v) = (1 - θ) * m := by
    have := dist_nnreal_fld 1 θ (y v)
    rwa [one_smul, NNReal.coe_one, abs_of_nonneg (by linarith), ← aux_sym_2804, hn] at this
  have h₁ := mul_le_mul_of_nonneg_left (hd ▸ dist_le_lem_240 hw aux_sym_6589 (θ • y v)) θ.coe_nonneg
  have h₂ := le_of_dist_lem_15 (s := v) (z := 0) (z' := θ • y v) (ξ := θ • w) (by
    rw [dist_comm, ← aux_sym_2804, aux_eq_lem_14871, aux_eq_lem_14871, hn, hw.norm, AuxNs4528.aux_eq_zero_lem_1836, AuxNs4528.eq_of_nnreal_lem_86]
    nlinarith) η
  rwa [aux_sym_1725, AuxNs4528.aux_eq_zero_lem_1836, sub_zero] at h₂

structure AuxNs59 (N : Finset (OnePoint K)) (z₀ x : OnePoint K → aux_sym_6424 M) (d : ℝ) (φ : aux_sym_3096 p M) : Prop where
  aux_sym_1933 : aux_sym_2804 (aux_sym_48 p N z₀) = 0
  aux_sym_3399 : ∀ v ∈ N, dist (z₀ v) (x v) = d
  fin : φ.AuxNs1207
  norm : aux_sym_2804 φ = d
  deg : AuxNs4528.AuxNs6552 N z₀ φ = 0
  slope : ∀ v ∈ N, AuxNs4528.aux_sym_281 v (x v) φ - AuxNs4528.aux_sym_281 v (z₀ v) φ = d ^ 2

theorem aux_lem_1144 (hN : 0 < N.card) (h₀ : aux_sym_2804 (aux_sym_48 p N z₀) = 0) (hd : ∀ v ∈ N, dist (z₀ v) (x v) = d)
    (hS : aux_sym_2804 (aux_sym_48 p N x) = N.card * d) : ∃ φ : aux_sym_3096 p M, AuxNs59 N z₀ x d φ := by
  have hk : (N.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
  have H := aux_lem_17755 p N x
  set φ := (N.card : ℝ≥0)⁻¹ • aux_sym_48 p N x with hφ
  have fin : φ.AuxNs1207 := H.fin.smul _
  have norm : aux_sym_2804 φ = d := by
    rw [hφ, aux_eq_lem_14871, hS]
    push_cast
    field_simp
  have top : AuxNs4528.AuxNs6552 N x φ = N.card * d ^ 2 := by
    rw [hφ, AuxNs4528.eq_of_nnreal_lem_238, H.eq, hS]
    push_cast
    field_simp
  have le : ∀ v ∈ N, AuxNs4528.aux_sym_281 v (x v) φ - AuxNs4528.aux_sym_281 v (z₀ v) φ ≤ d ^ 2 := fun v aux_sym_6589 => by
    simpa only [dist_comm (x v), hd v aux_sym_6589, norm, ← pow_two] using AuxNs4528.dist_le_lem_345 φ v (x v) (z₀ v)
  have sum := Finset.sum_le_sum le
  have low := aux_le_lem_1636 h₀ fin
  have diff := sum_eq_of_finset_lem_115 N x z₀ φ
  have const : ∑ _v ∈ N, d ^ 2 = N.card * d ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
  exact ⟨φ, h₀, hd, fin, norm, by linarith, (Finset.sum_eq_sum_iff_of_le le).1 (by linarith)⟩

namespace AuxNs59
variable (h : AuxNs59 N z₀ x d φ)
include h

theorem aux_sym_7026 {v} (aux_sym_6589 : v ∈ N) (η : aux_sym_3096 p M) : aux_sym_6129 φ η ≤ AuxNs4528.aux_sym_281 v (x v) η - AuxNs4528.aux_sym_281 v (z₀ v) η :=
  le_of_dist_lem_15 (by rw [h.aux_sym_3399 v aux_sym_6589, h.norm, h.slope v aux_sym_6589, two_mul]) η

theorem card_eq_of_nnreal_lem {θ : ℝ≥0} (hθ : θ ≤ 1) : aux_sym_48 p N (fun v => aux_sym_3431 (z₀ v) (x v) θ) = (N.card * θ) • φ := by
  have mem : (θ : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨θ.2, hθ⟩
  have H := aux_lem_17755 p N fun v => aux_sym_3431 (z₀ v) (x v) θ
  have norm := H.aux_le_lem_87 (aux_lem_17755 p N z₀)
  rw [aux_iff_lem_479.1 h.aux_sym_1933, ← aux_sym_2804, Finset.sum_congr rfl (g := fun _ => θ * d) fun v aux_sym_6589 => by
    rw [dist_comm, dist_eq_lem_81 _ _ mem, h.aux_sym_3399 v aux_sym_6589], Finset.sum_const, nsmul_eq_mul] at norm
  have deg := sum_eq_of_finset_lem_115 N (fun v => aux_sym_3431 (z₀ v) (x v) θ) z₀ φ
  have aux_sym_5571 := Finset.sum_le_sum (s := N) (f := fun _ => θ * d ^ 2)
    (g := fun v => AuxNs4528.aux_sym_281 v (aux_sym_3431 (z₀ v) (x v) θ) φ - AuxNs4528.aux_sym_281 v (z₀ v) φ) fun v aux_sym_6589 => by
      have := AuxNs4528.aux_lem_17396 φ v (z₀ v) (x v) θ mem
      rw [← h.slope v aux_sym_6589]
      linarith
  rw [← deg, h.deg, sub_zero, Finset.sum_const, nsmul_eq_mul] at aux_sym_5571
  refine (H.aux_eq_lem_154 (h.fin.smul _) ?_).symm
  rw [AuxNs4528.eq_of_nnreal_lem_238, aux_eq_lem_14871, h.norm]
  push_cast
  have h₁ := mul_le_mul_of_nonneg_left aux_sym_5571 (show 0 ≤ (N.card : ℝ) * θ by positivity)
  have h₂ := pow_le_pow_left₀ (aux_sym_6881 _) norm 2
  nlinarith

theorem le_of_dist_nnreal_lem_6 (hN : 0 < N.card) (hw : aux_sym_5497 N y m w) {α r : ℝ} (hα : 0 < α) (hk : N.card * α = N.card - 2)
    (hy : ∀ v ∈ N, dist (y v) (z₀ v) = α * m) (hr : ∀ v ∈ N, dist (y v) (x v) ^ 2 = r) {θ : ℝ≥0}
    (h0 : 0 < θ) (hθ : θ ≤ 1) : α ^ 2 * m ^ 2 + d ^ 2 - r ≤ 2 * α * aux_sym_6129 w φ + θ * d ^ 2 := by
  have mem : (θ : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨θ.2, hθ⟩
  have up := (aux_lem_17755 p N fun v => aux_sym_3431 (z₀ v) (x v) θ).le w hw.fin
  rw [h.card_eq_of_nnreal_lem hθ, eq_of_nnreal_lem_359, AuxNs4528.AuxNs6552, hw.dg] at up
  have low := Finset.sum_le_sum (s := N)
    (f := fun _ => 2 * α * m ^ 2 - 2 * α ^ 2 * m ^ 2 + θ * (α ^ 2 * m ^ 2 + d ^ 2 - r - θ * d ^ 2))
    (g := fun v => 2 * α * AuxNs4528.aux_sym_281 v (aux_sym_3431 (z₀ v) (x v) θ) w) fun v aux_sym_6589 => by
      have h₁ := mul_le_mul_of_nonneg_left (dist_le_lem_240 hw aux_sym_6589 (aux_sym_3431 (z₀ v) (x v) θ)) hα.le
      have h₂ := dist_le_lem_306 (z₀ v) (x v) (y v) mem
      rw [hy v aux_sym_6589, hr v aux_sym_6589, h.aux_sym_3399 v aux_sym_6589] at h₂
      nlinarith [sq_nonneg (dist (y v) (aux_sym_3431 (z₀ v) (x v) θ) - α * m)]
  rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at low
  have pos : (0 : ℝ) < N.card * θ := by positivity
  refine le_of_mul_le_mul_left ?_ pos
  push_cast at up
  have up' := mul_le_mul_of_nonneg_left up (show 0 ≤ 2 * α by positivity)
  have e : N.card * (2 * α * m ^ 2 - 2 * α ^ 2 * m ^ 2) = 2 * α * (2 * m ^ 2) := by
    linear_combination (-2 * α * m ^ 2) * hk
  nlinarith

theorem aux_le_lem_7727 (hN : 0 < N.card) (hw : aux_sym_5497 N y m w) {α r : ℝ} (hα : 0 < α) (hk : N.card * α = N.card - 2)
    (hy : ∀ v ∈ N, dist (y v) (z₀ v) = α * m) (hr : ∀ v ∈ N, dist (y v) (x v) ^ 2 = r) :
    α ^ 2 * m ^ 2 + d ^ 2 - r ≤ 2 * α * aux_sym_6129 w φ := by
  have lim : Tendsto (fun θ : ℝ≥0 => 2 * α * aux_sym_6129 w φ + θ * d ^ 2) (𝓝[>] 0) (𝓝 (2 * α * aux_sym_6129 w φ)) := by
    refine Tendsto.mono_left (Continuous.tendsto' (by fun_prop) _ _ (by simp)) nhdsWithin_le_nhds
  refine ge_of_tendsto lim ?_
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one (α := ℝ≥0))] with θ hθ
  exact h.le_of_dist_nnreal_lem_6 hN hw hα hk hy hr hθ.1 hθ.2
end AuxNs59

theorem aux_le_lem_9042 {a b : OnePoint K} (hab : a ≠ b) (u u' : aux_sym_6424 M) (hη : η.AuxNs1207) (c : OnePoint K) :
    AuxNs4528.aux_sym_281 a u η + AuxNs4528.aux_sym_281 b u' η - η.aux_sym_92 ≤ aux_sym_6129 (η.aux_sym_347 c) (u ⊞₂ u') := by
  simpa only [AuxNs4528.aux_eq_lem_12057] using (aux_sym_1955 p hab u u' hη).trans (AuxNs4528.aux_le_lem_412 η _ c)

section Order
variable {f t : ℝ} {β : ℝ≥0} (h : AuxNs59 N (fun v => β • y v) x d φ) (hw : aux_sym_5497 N y m w)
  (hy : ∀ v ∈ N, aux_sym_2804 (y v) = m) (hx : ∀ v ∈ N, aux_sym_2804 (x v) ^ 2 = f) (ht : ∀ v ∈ N, aux_sym_6129 (y v) (x v) = t)
include hy in
omit [Infinite K] in
private theorem dist_eq_lem_49 {v} (aux_sym_6589 : v ∈ N) : dist (y v) (β • y v) = |1 - (β : ℝ)| * m := by
  have := dist_nnreal_fld 1 β (y v)
  rwa [one_smul, NNReal.coe_one, ← aux_sym_2804, hy v aux_sym_6589] at this
include h hy hx ht
private theorem AuxNs59.aux_eq_lem_2352 {v} (aux_sym_6589 : v ∈ N) : d ^ 2 = β ^ 2 * m ^ 2 + f - 2 * β * t := by
  rw [← h.aux_sym_3399 v aux_sym_6589, dist_lem, aux_eq_lem_14871, aux_sym_1725, hy v aux_sym_6589, hx v aux_sym_6589, ht v aux_sym_6589]
  ring
include hw
private theorem AuxNs59.le_of_card_lem_2 {v} (aux_sym_6589 : v ∈ N) (hα : 0 < |1 - (β : ℝ)|) (hk : N.card * |1 - (β : ℝ)| = N.card - 2) :
    (1 - β) * (t - β * m ^ 2) ≤ |1 - (β : ℝ)| * aux_sym_6129 w φ := by
  have h₁ := h.aux_le_lem_7727 (Finset.card_pos.2 ⟨v, aux_sym_6589⟩) hw hα hk (fun v aux_sym_6589 => dist_eq_lem_49 hy aux_sym_6589) (r := m ^ 2 + f - 2 * t)
    fun v aux_sym_6589 => by rw [dist_lem, hy v aux_sym_6589, hx v aux_sym_6589, ht v aux_sym_6589]
  rw [sq_abs, h.aux_eq_lem_2352 hy hx ht aux_sym_6589] at h₁
  linarith

theorem AuxNs59.aux_decl_171 (hk : N.card * (β : ℝ) = 2 * N.card - 2) (hβ : 1 < β) {a b c} (ha : a ∈ N) (hb : b ∈ N)
    (hc : c ∈ N) (hab : a ≠ b) : m ^ 2 - t ≤ aux_sym_6129 (y c) (x a ⊞₂ y b) := by
  have pos : 0 < (β : ℝ) - 1 := sub_pos.2 hβ
  have abs : |1 - (β : ℝ)| = β - 1 := by rw [abs_sub_comm, abs_of_pos pos]
  have prod := h.le_of_card_lem_2 hw hy hx ht ha (pos.trans_eq abs.symm) (by rw [abs]; linarith)
  rw [abs] at prod
  have aux_sym_5300 : β * m ^ 2 - t ≤ aux_sym_6129 w φ := le_of_mul_le_mul_left (by linarith) pos
  have aux_sym_1223 := dist_le_lem_240 hw ha (β • y a)
  rw [dist_eq_lem_49 hy ha, abs] at aux_sym_1223
  have aux_sym_7026 := h.aux_sym_7026 ha w
  have two := aux_le_lem_9042 hab (x a) (y b) hw.fin c
  rw [hw.con b hb, hw.dg, hw.aux_sym_347 hc (hy c hc)] at two
  rw [aux_sym_876] at aux_sym_7026
  linarith

theorem AuxNs59.aux_decl_293 (hk : N.card * (β : ℝ) = 2) (hβ : β < 1) {a b c} (ha : a ∈ N) (hb : b ∈ N)
    (hc : c ∈ N) (hab : a ≠ b) : f - t ≤ aux_sym_6129 (x c) (y a ⊞₂ x b) := by
  have pos : 0 < 1 - (β : ℝ) := sub_pos.2 hβ
  have abs : |1 - (β : ℝ)| = 1 - β := abs_of_pos pos
  have aux_sym_1223 : ∀ v ∈ N, β * m ^ 2 ≤ AuxNs4528.aux_sym_281 v (β • y v) w := fun v aux_sym_6589 => by
    simpa only [aux_sym_2604, hw.norm] using le_of_nnreal_lem_56 hw aux_sym_6589 (hy v aux_sym_6589) hβ.le w
  have prod : aux_sym_6129 w φ = t - β * m ^ 2 := by
    have low := h.le_of_card_lem_2 hw hy hx ht ha (pos.trans_eq abs.symm) (by rw [abs]; linarith)
    rw [abs] at low
    have up := h.aux_sym_7026 ha w
    have fib := AuxNs4528.aux_le_lem_9326 w a (x a)
    rw [hw.aux_sym_347 ha (hy a ha), aux_sym_876, ht a ha] at fib
    rw [aux_sym_876] at up
    exact le_antisymm (by linarith [aux_sym_1223 a ha]) (le_of_mul_le_mul_left low pos)
  have sq := h.aux_eq_lem_2352 hy hx ht ha
  set Φ := φ ⊞₂ β • w
  have fin : Φ.AuxNs1207 := h.fin.box (hw.fin.smul β)
  have norm : aux_sym_2804 Φ ^ 2 = f := by
    rw [aux_eq_lem_15214, aux_eq_lem_14871, eq_of_nnreal_lem_359, aux_sym_876, prod, h.norm, hw.norm, sq]
    ring
  have h_step_23997 : t ≤ aux_sym_6129 w Φ := by
    have := aux_lem_27896 w φ (β • w)
    rw [eq_of_nnreal_lem_359, aux_sym_2604, hw.norm] at this
    linarith
  have h_step_827 : f - β * t ≤ aux_sym_6129 φ Φ := by
    have := aux_lem_27896 φ φ (β • w)
    rw [eq_of_nnreal_lem_359, aux_sym_2604, h.norm, aux_sym_876 φ w, prod, sq] at this
    linarith
  have le : ∀ v ∈ N, 2 * aux_sym_6129 (x v) (Φ.aux_sym_347 v) = 2 * f - dist (x v) (Φ.aux_sym_347 v) ^ 2 := fun v aux_sym_6589 => by
    rw [dist_lem, AuxNs4528.aux_eq_lem_8989, norm, hx v aux_sym_6589]
    ring
  have low : ∀ v ∈ N, f ≤ AuxNs4528.aux_sym_281 v (x v) Φ := fun v aux_sym_6589 => by
    linarith [h.aux_sym_7026 aux_sym_6589 Φ, le_of_nnreal_lem_56 hw aux_sym_6589 (hy v aux_sym_6589) hβ.le Φ, mul_le_mul_of_nonneg_left h_step_23997 β.coe_nonneg]
  have fib : Φ.aux_sym_347 c = x c := by
    refine (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _)))).symm
    linarith [le c hc, low c hc, AuxNs4528.aux_le_lem_9326 Φ c (x c)]
  have dg : Φ.aux_sym_92 ≤ 2 * t := by
    have h₁ := AuxNs4528.aux_le_lem_7187 N (fun v => β • y v) h.fin (hw.fin.smul β)
    have h₂ := Finset.sum_le_sum aux_sym_1223
    have h₃ := Finset.sum_le_sum (s := N) (f := fun v => AuxNs4528.aux_sym_281 v (β • y v) Φ) (g := fun _ => β * t) fun v aux_sym_6589 => by
      linarith [h.aux_sym_7026 aux_sym_6589 Φ, le v aux_sym_6589, AuxNs4528.aux_le_lem_9326 Φ v (x v), sq_nonneg (dist (x v) (Φ.aux_sym_347 v))]
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, hk] at h₂ h₃
    rw [h.deg, AuxNs4528.eq_of_nnreal_lem_238, AuxNs4528.AuxNs6552, AuxNs4528.AuxNs6552, hw.dg] at h₁
    linarith [mul_nonneg β.coe_nonneg (sub_nonneg.2 h₂)]
  have top := le_of_nnreal_lem_56 hw ha (hy a ha) le_rfl Φ
  have two := aux_le_lem_9042 hab (y a) (x b) fin c
  rw [one_smul, NNReal.coe_one, one_mul] at top
  rw [fib] at two
  linarith [low b hb]
end Order

end aux_sym_4249.aux_sym_1256.AuxNs5992
