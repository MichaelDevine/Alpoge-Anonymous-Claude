module

public import Proofs.Measure.MeasureGaloisNumberFieldExists18
public import Proofs.Metric.DistLe4
public import Proofs.Measure.MeasureGaloisNumberFieldNe5
public import Proofs.Measure.MeasureGaloisNumberFieldLe41
public import Proofs.Measure.MeasureGaloisNumberFieldLe121
public import Proofs.Measure.MeasureGaloisNumberFieldEq104
public import Proofs.Measure.MeasureGaloisNumberFieldLt4
public import Proofs.Measure.MeasureGaloisNumberFieldEq12

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

namespace AuxNs1747

theorem dist_le_lem_117 {X : Type*} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {x₁ x₂ y₁ y₂ Φ R : X}
    {g Z T M K : ℝ} (aux_sym_5944 : 100 ≤ Z) (hK : 1 ≤ K) (hM : 1 ≤ M) (aux_sym_9572 : (K ^ 2 * Z ^ 4) ^ 2 ≤ T)
    (aux_sym_10464 : K ^ 2 * Z ^ 4 * M * Z ^ 2 ≤ T) (hg : g ≤ Z ^ 3) (hn₁ : aux_sym_2804 y₁ ^ 2 ≤ g + T⁻¹)
    (hn₂ : aux_sym_2804 y₂ ^ 2 ≤ g + T⁻¹) (hΦ : dist Φ R ≤ √g + (K ^ 2 * Z ^ 4)⁻¹)
    (hi₁ : g - (K ^ 2 * Z ^ 4)⁻¹ ≤ aux_sym_6129 Φ x₁) (hi₂ : g - (K ^ 2 * Z ^ 4)⁻¹ ≤ aux_sym_6129 Φ x₂)
    (hd₁ : dist x₁ y₁ ≤ (T ^ 2)⁻¹) (hd₂ : dist x₂ y₂ ≤ (T ^ 2)⁻¹) (hR : aux_sym_2804 R ≤ M * (Z * T))
    (hS : aux_sym_6129 R (y₁ ⊞₂ y₂) ≤ aux_sym_2804 (y₁ ⊞₂ y₂) * (K ^ 2 * Z ^ 4)⁻¹) : dist y₁ y₂ ≤ K⁻¹ := by
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = K ^ 2 * Z ^ 4 := ⟨_, rfl⟩
  rw [← hW] at aux_sym_9572 aux_sym_10464 hΦ hi₁ hi₂ hS
  have aux_sym_1266 : 1 ≤ Z := by linarith
  have h_step_1067 : 100 ≤ Z ^ 4 := aux_sym_5944.trans (le_self_pow₀ aux_sym_1266 (by norm_num))
  have hK2 : 1 ≤ K ^ 2 := one_le_pow₀ hK
  have h_step_12655 : 100 ≤ W := by
    rw [hW]
    have := mul_le_mul hK2 h_step_1067 (by norm_num) (by linarith)
    linarith
  have h_step_30767 : 0 < W := by linarith
  have h_step_41466 : 0 < T := lt_of_lt_of_le (pow_pos h_step_30767 2) aux_sym_9572
  obtain ⟨w, hw⟩ : ∃ w : ℝ, w = W⁻¹ := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = T⁻¹ := ⟨_, rfl⟩
  rw [← hw] at hΦ hi₁ hi₂ hS
  rw [← ht] at hn₁ hn₂
  have hw0 : 0 < w := by rw [hw]; exact inv_pos.2 h_step_30767
  have aux_sym_5848 : w ≤ 1 / 100 := by
    rw [hw, one_div]
    exact inv_anti₀ (by norm_num) h_step_12655
  have aux_sym_9449 : 0 < t := by rw [ht]; exact inv_pos.2 h_step_41466
  have h_step_50472 : t ≤ w ^ 2 := by
    rw [ht, hw, inv_pow]
    exact inv_anti₀ (pow_pos h_step_30767 2) aux_sym_9572
  have hww : w ^ 2 ≤ w / 100 := by
    have := mul_le_mul_of_nonneg_left aux_sym_5848 hw0.le
    rw [sq]
    linarith
  have h_step_49059 : M * Z ^ 2 * t ≤ w := by
    rw [ht, hw, ← div_eq_mul_inv, div_le_iff₀ h_step_41466, ← div_eq_inv_mul, le_div_iff₀ h_step_30767]
    linarith
  have h_step_23726 : T * t = 1 := by rw [ht]; exact mul_inv_cancel₀ h_step_41466.ne'
  have aux_sym_5488 : (T ^ 2)⁻¹ = t ^ 2 := by rw [ht, inv_pow]
  rw [aux_sym_5488] at hd₁ hd₂
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = √g := ⟨_, rfl⟩
  rw [← hs] at hΦ
  have hs0 : 0 ≤ s := by rw [hs]; exact Real.sqrt_nonneg _
  have h_step_48637 : s ≤ Z ^ 2 := by
    have aux_sym_4030 : Z ^ 3 ≤ Z ^ 4 := pow_le_pow_right₀ aux_sym_1266 (by norm_num)
    calc s = √g := hs
      _ ≤ √((Z ^ 2) ^ 2) := Real.sqrt_le_sqrt (by linarith [show (Z ^ 2) ^ 2 = Z ^ 4 by ring])
      _ = Z ^ 2 := Real.sqrt_sq (by positivity)
  have hgs : g ≤ s ^ 2 ∧ s ^ 2 ≤ g + t := by
    rcases le_or_gt 0 g with hg0 | hg0
    · rw [hs, Real.sq_sqrt hg0]
      exact ⟨le_rfl, by linarith⟩
    · rw [hs, Real.sqrt_eq_zero_of_nonpos hg0.le]
      have := sq_nonneg (aux_sym_2804 y₁)
      constructor <;> norm_num <;> linarith
  have hy : ∀ y : X, aux_sym_2804 y ^ 2 ≤ g + t → aux_sym_2804 y ≤ s + w := by
    intro y hy
    by_contra h
    push_neg at h
    have h1 := mul_self_lt_mul_self (add_nonneg hs0 hw0.le) h
    have h2 : (s + w) * (s + w) = s ^ 2 + w ^ 2 + 2 * (s * w) := by ring
    have h3 : aux_sym_2804 y * aux_sym_2804 y = aux_sym_2804 y ^ 2 := by ring
    have h4 := mul_nonneg hs0 hw0.le
    linarith [hgs.1]
  have hq : ∀ x y : X, aux_sym_6129 Φ x - (dist Φ R + aux_sym_2804 R) * dist x y ≤ aux_sym_6129 Φ y := by
    intro x y
    have q := dist_le_lem_38 Φ R x y
    have a := aux_le_lem_3977 R x y
    have e : (dist Φ R + aux_sym_2804 R) * dist x y = dist Φ R * dist x y + aux_sym_2804 R * dist x y := by ring
    linarith [le_abs_self (aux_sym_6129 R x - aux_sym_6129 R y)]
  have h_step_1806 : ∀ x y : X, dist x y ≤ t ^ 2 → (dist Φ R + aux_sym_2804 R) * dist x y ≤ 2 * w := by
    intro x y hxy
    have h0 := dist_nonneg (x := x) (y := y)
    have h_step_12408 := aux_sym_6881 R
    have hb : 0 ≤ Z ^ 2 + 1 + M * (Z * T) :=
      add_nonneg (by positivity) (mul_nonneg (by linarith) (mul_nonneg (by linarith) h_step_41466.le))
    have h1 : (dist Φ R + aux_sym_2804 R) * dist x y ≤ (Z ^ 2 + 1 + M * (Z * T)) * t ^ 2 :=
      mul_le_mul (by linarith) hxy h0 hb
    have h2 : (Z ^ 2 + 1 + M * (Z * T)) * t ^ 2 = (Z ^ 2 + 1) * t * t + M * Z * (T * t) * t := by ring
    rw [h_step_23726, mul_one] at h2
    have h5 : Z ^ 2 * t ≤ M * Z ^ 2 * t := by
      have := mul_le_mul_of_nonneg_right hM (mul_nonneg (sq_nonneg Z) aux_sym_9449.le)
      linarith
    have aux_sym_10106 : (Z ^ 2 + 1) * t = Z ^ 2 * t + t := by ring
    have h3 : (Z ^ 2 + 1) * t ≤ 1 := by linarith
    have h7 := mul_le_mul_of_nonneg_right h3 aux_sym_9449.le
    have hp : 0 ≤ M * Z * t := mul_nonneg (mul_nonneg (by linarith) (by linarith)) aux_sym_9449.le
    have h_step_21241 := mul_le_mul_of_nonneg_left aux_sym_5944 hp
    have h_step_256 : M * Z * t * Z = M * Z ^ 2 * t := by ring
    linarith
  have hy₁ := hy y₁ hn₁
  have hy₂ := hy y₂ hn₂
  have h_step_42250 := hq x₁ y₁
  have h_step_48806 := hq x₂ y₂
  have he₁ := h_step_1806 x₁ y₁ hd₁
  have he₂ := h_step_1806 x₂ y₂ hd₂
  have aux_sym_989 := aux_sym_6881 (y₁ ⊞₂ y₂)
  have hS' := mul_le_mul_of_nonneg_left (show w ≤ 4 * w by linarith) aux_sym_989
  have key := dist_le_lem_270 (x₁ := y₁) (x₂ := y₂) (Φ := Φ) (R := R) (s := s) (ε := 4 * w) hs0
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith [hgs.2]) (by linarith [hgs.2])
    (by linarith)
  have hfin : 8 * (4 * w) * (3 * s + 2 * (4 * w) + 1) ≤ (K⁻¹) ^ 2 := by
    have hZ2 : 10000 ≤ Z ^ 2 := by
      have := mul_le_mul aux_sym_5944 aux_sym_5944 (by norm_num) (by linarith)
      rw [sq]
      linarith
    have hA : 3 * s + 2 * (4 * w) + 1 ≤ 4 * Z ^ 2 := by linarith
    have h1 := mul_le_mul_of_nonneg_left hA (by linarith : (0 : ℝ) ≤ 8 * (4 * w))
    have hz : 128 * Z ^ 2 * (Z ^ 4)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (pow_pos (by linarith) 4)]
      have := mul_le_mul_of_nonneg_right (show (128 : ℝ) ≤ Z ^ 2 by linarith) (sq_nonneg Z)
      linarith [show Z ^ 4 = Z ^ 2 * Z ^ 2 by ring]
    have h2 : 128 * Z ^ 2 * w ≤ (K⁻¹) ^ 2 := by
      rw [hw, hW, inv_pow]
      calc 128 * Z ^ 2 * (K ^ 2 * Z ^ 4)⁻¹ = (K ^ 2)⁻¹ * (128 * Z ^ 2 * (Z ^ 4)⁻¹) := by
            rw [mul_inv]; ring
        _ ≤ (K ^ 2)⁻¹ * 1 := mul_le_mul_of_nonneg_left hz (by positivity)
        _ = (K ^ 2)⁻¹ := mul_one _
    have e : 8 * (4 * w) * (4 * Z ^ 2) = 128 * Z ^ 2 * w := by ring
    linarith
  exact (pow_le_pow_iff_left₀ dist_nonneg (inv_nonneg.2 (by linarith)) two_ne_zero).1 (key.trans hfin)

end AuxNs1747

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_sym_4734 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ (m r : ℕ) (a : aux_sym_4209 L) {ν : Type} [Fintype ν] [DecidableEq ν] (b : ν → aux_sym_4209 L) (q : ν → ℕ)
      [∀ i, NeZero (q i)] (aux_sym_2741 : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q i)) (Ê : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ r))
      (H₁ H₂ : aux_sym_1797 → aux_sym_8728 E.w.D (E.auxDef_6353 r)) (A₁ A₂ : aux_sym_1797 → aux_sym_8728 E.w.D E.top) (Φ : E.S.R.F),
      (Fintype.card ν : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → aux_sym_4209.aux_sym_7508 E.g m a →
      (r : ℝ) ≤ E.Z ^ 3 → (∀ i, E.AuxNs2627 m (b i) (q i)) →
      AuxNs2909 (fun ω => (Ê ω, H₁ ω, H₂ ω, fun i => aux_sym_2741 i ω)) → AuxNs2909 A₁ → AuxNs2909 A₂ →
      aux_sym_297 (fun ω => E.w.algHomDef_175 1 A₁ ω ≠ E.w.algHomDef_175 1 Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.algHomDef_175 1 H₁ ω) ≤ E.sc.τ / 4 →
      aux_sym_297 (fun ω => E.w.algHomDef_175 1 A₂ ω ≠ E.w.algHomDef_175 1 Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.algHomDef_175 1 H₂ ω) ≤ E.sc.τ / 4 →
      dist Φ (E.S.aux_sym_27 (E.finsetDef_88 b q aux_sym_2741)) ≤ Real.sqrt (aux_sym_10827 m a a) + (E.Z ^ k')⁻¹ →
      aux_sym_10827 m a a - (E.Z ^ k')⁻¹ ≤ aux_sym_6129 Φ (E.aux_sym_74 a E.top A₁) →
      aux_sym_10827 m a a - (E.Z ^ k')⁻¹ ≤ aux_sym_6129 Φ (E.aux_sym_74 a E.top A₂) →
      E.distDef_7 m r (E.Z ^ k)⁻¹ a := by
  intro κ k
  obtain ⟨c₁, hS⟩ := AuxNs1747.card_le_lem_31 (L := L) κ (2 * k + 4)
  obtain ⟨c₂, hN⟩ := AuxNs1747.aux_le_lem_8655 (L := L)
  obtain ⟨c₃, h_step_38299⟩ := AuxNs1747.card_le_lem_281 (L := L)
  obtain ⟨c₄, hG⟩ := AuxNs1747.aux_le_lem_9199 (L := L)
  obtain ⟨h_step_17870, hF⟩ := AuxNs1747.aux_sym_10919 (L := L)
  obtain ⟨c₆, hA⟩ := AuxNs1747.dist_le_lem_332 (L := L)
  obtain ⟨h_step_6337, h_step_29834⟩ := AuxNs1747.aux_le_lem_7559 (L := L)
  obtain ⟨h_step_28687, hUp⟩ := AuxNs1747.aux_le_lem_9727 (L := L)
  obtain ⟨h_step_15014, aux_sym_8118⟩ := AuxNs1747.aux_lem_15968 (L := L)
  obtain ⟨h_step_3234, h_step_36299⟩ := AuxNs1747.aux_sym_459 (L := L)
  obtain ⟨h_step_5383, hT⟩ := AuxNs1747.dist_le_lem_46 (L := L)
  refine ⟨2 * k + 4, c₁ + c₂ + c₃ + c₄ + h_step_17870 + c₆ + h_step_6337 + h_step_28687 + h_step_15014 + h_step_3234 + h_step_5383 + (4 * k + κ + 20), ?_⟩
  intro E hE m r a ν _ _ b q _ aux_sym_2741 Ê H₁ H₂ A₁ A₂ Φ hν hm1 h_step_38147 hmn ha hr hb hU hA₁ hA₂ hp₁ hp₂ hΦ hi₁ hi₂
  have ok : ∀ c' : ℕ, c' ≤ c₁ + c₂ + c₃ + c₄ + h_step_17870 + c₆ + h_step_6337 + h_step_28687 + h_step_15014 + h_step_3234 + h_step_5383 + (4 * k + κ + 20) →
      E.AuxNs149 c' := fun c' h => AuxNs3964.AuxNs149.mono h hE
  obtain ⟨hU', h_step_832, h_step_16511, h_step_38183, hUX⟩ := AuxNs1747.aux_lem_9781 hU
  have h_step_34073 : E.AuxNs2627 m a E.top := hF E (ok _ (by omega)) m a hm1 hmn h_step_38147 ha
  have hu₁ := aux_sym_8118 E (ok _ (by omega)) r Ê H₁ hr h_step_16511
  have hu₂ := aux_sym_8118 E (ok _ (by omega)) r Ê H₂ hr h_step_38183
  have h_step_34111 := hA E (ok _ (by omega)) m r a Ê H₁ A₁ h_step_34073 hr h_step_16511 hA₁ hp₁
  have h_step_43782 := hA E (ok _ (by omega)) m r a Ê H₂ A₂ h_step_34073 hr h_step_38183 hA₂ hp₂
  have hn₁ := hN E (ok _ (by omega)) m E.top a (E.zmodDef_105 r Ê H₁ E.top) h_step_34073 hu₁
  have hn₂ := hN E (ok _ (by omega)) m E.top a (E.zmodDef_105 r Ê H₂ E.top) h_step_34073 hu₂
  have hfix := h_step_36299 E (ok _ (by omega)) m r a Ê H₁ H₂ h_step_34073 hr h_step_832
  have h_step_13266 := hS E (ok _ (by omega)) m b q aux_sym_2741 (fun ω => (Ê ω, H₁ ω, H₂ ω)) _ hν hb hU' hfix
  have hnR := h_step_38299 E (ok _ (by omega)) m b q aux_sym_2741 hb hUX
  have h_step_8739 := hG E (ok _ (by omega)) m a ha h_step_38147
  have aux_sym_5944 : 100 ≤ E.Z := E.aux_sym_5516
  have aux_sym_1266 : 1 ≤ E.Z := by linarith
  have h_step_37502 : E.Z ^ (4 * k + κ + 20) ≤ E.sc.T := (ok _ (by omega)).2.1
  have h_step_15942 : (E.Z ^ k) ^ 2 * E.Z ^ 4 = E.Z ^ (2 * k + 4) := by ring
  have aux_sym_9572 : ((E.Z ^ k) ^ 2 * E.Z ^ 4) ^ 2 ≤ E.sc.T := by
    rw [h_step_15942, ← pow_mul]
    exact (pow_le_pow_right₀ aux_sym_1266 (by omega)).trans h_step_37502
  have aux_sym_10464 : (E.Z ^ k) ^ 2 * E.Z ^ 4 * E.Z ^ κ * E.Z ^ 2 ≤ E.sc.T := by
    rw [h_step_15942, ← pow_add, ← pow_add]
    exact (pow_le_pow_right₀ aux_sym_1266 (by omega)).trans h_step_37502
  have hR : aux_sym_2804 (E.S.aux_sym_27 (E.finsetDef_88 b q aux_sym_2741)) ≤ E.Z ^ κ * (E.Z * E.sc.T) :=
    hnR.trans (mul_le_mul_of_nonneg_right hν (mul_nonneg (by linarith) (le_trans (pow_nonneg (by linarith) _) h_step_37502)))
  rw [← h_step_15942] at hΦ hi₁ hi₂ h_step_13266
  have h_step_18966 := AuxNs1747.dist_le_lem_117 aux_sym_5944 (one_le_pow₀ aux_sym_1266) (one_le_pow₀ aux_sym_1266) aux_sym_9572 aux_sym_10464 h_step_8739 hn₁ hn₂
    hΦ hi₁ hi₂ h_step_34111 h_step_43782 hR h_step_13266
  have h_step_16059 := hUp E (ok _ (by omega)) r Ê H₁ H₂ hr h_step_832
  refine hT E (ok _ (by omega)) m r _ a h_step_34073 (E.zmodDef_105 r Ê H₁ E.top) H₂ h_step_16059 ?_
  rw [h_step_29834 E (ok _ (by omega)) r Ê H₁ H₂ hr]
  exact h_step_18966

end aux_sym_10207.AuxNs3964

end
