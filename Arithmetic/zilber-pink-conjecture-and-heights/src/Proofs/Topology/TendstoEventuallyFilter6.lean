module

public import Proofs.Topology.FilterExpLog13

@[expose] public section

open Finset Filter Topology

namespace aux_sym_4249

open AuxNs1051

namespace AuxNs2925

variable {Q : Type} [Fintype Q] [DecidableEq Q] {m h k q j ϱ ρ : ℕ} {ε e b : ℝ}
  {L : Fin 3 → (aux_sym_7379 → Q) → ℚ} {Y₁ Y₂ : aux_sym_6503 m → Type} [∀ v, Fintype (Y₁ v)] [∀ v, Fintype (Y₂ v)]
  {T₁ : (∀ v, Y₁ v) → ℚ} {T₂ : (∀ v, Y₂ v) → ℚ}

noncomputable def aux_sym_10202 (ε : ℝ) (m q ϱ : ℕ) : ℝ := 8 * m * (ϱ - 1) + 10 * ε * m * ϱ + 8 * √2 * ϱ * q

theorem aux_sym_9895 (hε : 0 ≤ ε) (h_step_2350 : 1 ≤ ϱ) : 0 ≤ aux_sym_10202 ε m q ϱ := by
  have h1 : (0 : ℝ) ≤ ϱ - 1 := by rw [sub_nonneg]; exact_mod_cast h_step_2350
  exact add_nonneg (add_nonneg (mul_nonneg (by positivity) h1) (by positivity)) (by positivity)

def AuxNs1162 (ε : ℝ) (q : ℕ) (L : Fin 3 → (aux_sym_7379 → Q) → ℚ) (T₁ : (∀ v, Y₁ v) → ℚ)
    (T₂ : (∀ v, Y₂ v) → ℚ) : Prop :=
  ∀ h k : ℕ, 0 < h → ∀ (p : AuxNs3697 (2 * m * h) k) (F : AuxStruct18 (aux_sym_6503 m)),
    F.val (aux_sym_2072 (auxDef_2991 q (aux_sym_55 L p.1.1)) id) ≤
      aux_decl_288 p / (2 * m * h : ℕ) * F.val (aux_sym_2072 T₁ id) + auxDef_6261 ε q p * F.val (aux_sym_2072 T₂ id)

theorem sum_eq_lem_48 (hm : 0 < m) (hh : 0 < h) {ω : Fin j → AuxNs3697 (2 * m * h) (k * ϱ)}
    (hω : ∑ i, aux_decl_288 (ω i) = j * k * (2 * m * h) ^ 2) :
    ∑ i, (aux_decl_288 (ω i) : ℝ) / (2 * m * h : ℕ) = 2 * m * (h * k * j : ℕ) := by
  rw [← Finset.sum_div, ← Nat.cast_sum, hω]
  have : (m : ℝ) ≠ 0 := by positivity
  have : (h : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

theorem sum_eq_lem_387 (hh : 0 < h) {ω : Fin j → AuxNs3697 (2 * m * h) (k * ϱ)}
    (hω : ∑ i, aux_decl_288 (ω i) = j * k * (2 * m * h) ^ 2) :
    ∑ i, auxDef_6261 ε q (ω i) = aux_sym_10202 ε m q ϱ * (h * k * j : ℕ) := by
  simp only [auxDef_6261, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Nat.cast_sum, hω, aux_sym_10202]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
    ring
  have : (m : ℝ) ≠ 0 := by positivity
  have : (h : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp
  ring

theorem aux_le_lem_2929 (hL : AuxStruct11 L e b) (h_step_1806 : 3 ^ (ρ + 2) * e ^ ρ * b ^ 2 ≤ 1 / 2) {M N : ℕ}
    (hN : N = (ρ + 2) * M) :
    1 / 2 ^ M + 3 ^ N * e ^ (ρ * M) * b ^ (N - ρ * M) ≤ 2 / 2 ^ M := by
  subst hN
  have h2 : (ρ + 2) * M - ρ * M = 2 * M := by rw [add_mul, Nat.add_sub_cancel_left]
  have he : 0 ≤ e := (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans hL.small
  have hp : (3 ^ (ρ + 2) * e ^ ρ * b ^ 2) ^ M ≤ (1 / 2 : ℝ) ^ M :=
    pow_le_pow_left₀ (by positivity) h_step_1806 M
  rw [h2, pow_mul, pow_mul, pow_mul, ← mul_pow, ← mul_pow]
  rw [one_div_pow] at hp
  linarith [show (2 : ℝ) / 2 ^ M = 1 / 2 ^ M + 1 / 2 ^ M by ring]

theorem eventually_filter_le_lem_18 (hL : AuxStruct11 L e b) (h_step_1806 : 3 ^ (ρ + 2) * e ^ ρ * b ^ 2 ≤ 1 / 2)
    (hB : AuxNs1162 ε q L T₁ T₂) (h₁ : Integral T₁ ∧ T₁ ≠ 0) (h₂ : Integral T₂ ∧ T₂ ≠ 0) (hε : 0 ≤ ε)
    (hm : 0 < m) (hh : 0 < h) (k : ℕ) :
    ∃ r : ℝ, ∀ᶠ j : ℕ in atTop, ∀ α β : ℕ, (2 * m * (h * k * j : ℕ) + j : ℝ) ≤ α →
      aux_sym_10202 ε m q (ρ + 2) * (h * k * j : ℕ) + j ≤ β → ∀ θ : ℝ,
        AuxNs1291 θ (2 / 2 ^ (j * k * (2 * m * h) ^ 2))
          (Real.exp ((3 * (2 * m * h : ℕ) ^ 2 * Real.log (k * (ρ + 2 : ℕ) + 1) + 1) * j))
          (Real.exp (r * (j + α + β))) (aux_sym_9569 j (auxDef_2991 q (aux_sym_51 (2 * m * h) (Fin (k * (ρ + 2)) → Q))))
          (aux_sym_6806 (aux_sym_9569 α T₁) (aux_sym_9569 β T₂)) := by
  obtain ⟨r, hr⟩ := eventually_filter_le_lem_47
    (fun p : AuxNs3697 (2 * m * h) (k * (ρ + 2)) => auxDef_2991 q (aux_sym_55 L p.1.1)) T₁ T₂ h₁ h₂ _ _
    (fun _ => by positivity) (aux_le_lem_3597 hε) (hB h _ hh)
  refine ⟨r, ?_⟩
  filter_upwards [hr] with j hj α β hα hβ θ
  set M := j * k * (2 * m * h) ^ 2
  have hN : j * (k * (ρ + 2)) * (2 * m * h) ^ 2 = (ρ + 2) * M := by ring
  obtain ⟨θ₁, Z, aux_sym_5944⟩ :=
    sum_le_lem_48 (m := m) (h := h) (k := k * (ρ + 2)) (j := j) (q := q) hL M (ρ * M) θ
  refine (of_finset_sum_lem_4 (J := Real.exp j) _ _ (fun τ hτ => ?_) θ₁ Z
    fun z => (aux_sym_5944 z).trans (aux_le_lem_2929 hL h_step_1806 hN)).mono le_rfl
    ((mul_le_mul_of_nonneg_right (exp_log_le_lem_58 ..) (Real.exp_pos _).le).trans_eq ?_) le_rfl
  · obtain ⟨ω, h_step_39489, h_step_17356⟩ := sum_eq_lem_93 hτ (by linarith)
    simpa only [h_step_39489] using hj ω α β (by simpa only [sum_eq_lem_48 hm hh h_step_17356])
      (by simpa only [sum_eq_lem_387 hh h_step_17356])
  · rw [← Real.exp_add]
    congr 1
    push_cast
    ring

theorem exp_le_lem_350 {x : ℝ} {M : ℕ} (hx : 1 ≤ x) (hM : 8 * x ≤ M) :
    (2 : ℝ) / 2 ^ M ≤ Real.exp (-x) := by
  rw [div_le_iff₀ (by positivity), ← Real.exp_log (two_pos (α := ℝ)), ← Real.exp_nat_mul,
    ← Real.exp_add]
  exact Real.exp_le_exp.2 (by nlinarith [Real.log_two_gt_d9])

theorem aux_le_lem_9831 {w : ℕ} (hw : 2 ≤ w) (n : ℕ) :
    n ≤ w * (n / w + 1) ∧ w * (n / w + 1) ≤ n + w ∧ 2 * (n / w + 1) ≤ n + 2 := by
  have h1 := Nat.div_add_mod n w
  have h2 := Nat.mod_lt n (by omega : w > 0)
  have h3 : 2 * (n / w) ≤ w * (n / w) := Nat.mul_le_mul_right _ hw
  rw [Nat.mul_add, mul_one]
  generalize n / w = d at *
  generalize n % w = r at *
  generalize w * d = p at *
  omega

theorem aux_lem_700 [Nonempty Q] (hL : AuxStruct11 L e b) (h_step_1806 : 3 ^ (ρ + 2) * e ^ ρ * b ^ 2 ≤ 1 / 2)
    (hB : AuxNs1162 ε q L T₁ T₂) (h₁ : Integral T₁ ∧ T₁ ≠ 0) (h₂ : Integral T₂ ∧ T₂ ≠ 0) (hε : 0 ≤ ε)
    (hm : 0 < m)    {β : ℕ} (hβ : aux_sym_10202 ε m q (ρ + 2) + 1 ≤ β) :
    AuxNs3436 AuxNs5159.aux_decl_103 (aux_decl_205 m (Fin (ρ + 2) → Q) (Fin ((ρ + 2) * q) → Q))
      (aux_sym_6806 (aux_sym_9569 (2 * m + 1) T₁) (aux_sym_9569 β T₂)) := by
  refine of_eventually_filter_lem_9 (V := aux_sym_6503 m) ((h₁.1.aux_sym_9569 _).aux_sym_6806 (h₂.1.aux_sym_9569 _)) fun η hη C hC => ?_
  set h := ⌈2 * C⌉₊
  have h_step_24630 : 2 * C ≤ h := Nat.le_ceil _
  have hh : 0 < h := Nat.ceil_pos.2 (by linarith)
  obtain ⟨k, aux_sym_969, hk⟩ := log_le_lem_179 (3 * ((2 * m * h : ℕ) : ℝ) ^ 2) (ρ + 2) (half_pos hη)
  obtain ⟨r, hr⟩ := eventually_filter_le_lem_18 hL h_step_1806 hB h₁ h₂ hε hm hh k
  have hw : 2 ≤ h * k := le_mul_of_one_le_of_le hh aux_sym_969
  have hR := aux_sym_9895 (m := m) (q := q) hε (by omega : 1 ≤ ρ + 2)
  have hj : Tendsto (fun n => n / (h * k) + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp (Nat.tendsto_div_const_atTop (by omega))
  filter_upwards [hj.eventually hr, eventually_ge_atTop (h * k + 2),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop
      (2 * ((2 * m + aux_sym_10202 ε m q (ρ + 2)) * (h * k) + 1)),
    (tendsto_natCast_atTop_atTop.const_mul_atTop (half_pos (pow_pos hη 2))).eventually_ge_atTop
      (|r| * (2 * m + 2 + β))] with n hn1 hn2 hn3 h_step_29335 θ
  obtain ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := aux_le_lem_9831 hw n
  set j := n / (h * k) + 1
  obtain ⟨s, hs⟩ := aux_exists_lem_350 (Q := Q) (m := m) (q := q) (ϱ := ρ + 2) aux_sym_8407
  have aux_sym_1930 := le_of_add_le_right hn2
  have aux_sym_11025 := le_of_add_le_left hn2
  have hm1 : 1 ≤ m := hm
  have aux_sym_4544 : 1 ≤ h := hh
  rify at aux_sym_8407 aux_sym_6691 aux_sym_5404 aux_sym_1930 aux_sym_11025 hm1 aux_sym_4544
  have hhk : (0 : ℝ) ≤ h * k := by positivity
  have hkj : (k * j : ℝ) ≤ 2 * n := by
    linarith [mul_le_mul_of_nonneg_right aux_sym_4544 (mul_nonneg k.cast_nonneg j.cast_nonneg)]
  refine ((aux_lem_16183 (hn1 (n * (2 * m + 1)) (n * β) (by
      push_cast
      linarith [mul_le_mul_of_nonneg_left aux_sym_6691 m.cast_nonneg, mul_nonneg hR hhk]) (by
      push_cast
      linarith [mul_le_mul_of_nonneg_left aux_sym_6691 hR, mul_le_mul_of_nonneg_left hβ n.cast_nonneg,
        mul_nonneg m.cast_nonneg hhk]) θ) (fun _ => s) hs).right
    ((((aux_sym_611 T₁ n _).1.aux_sym_6806 (aux_sym_611 T₂ n β).1).trans (aux_lem_6657 _ _ n).2).aux_lem_9591 le_rfl)).mono ?_
    (Real.exp_le_exp.2 (by linarith [mul_le_mul_of_nonneg_right hk j.cast_nonneg,
      mul_le_mul_of_nonneg_left hkj hη.le])) ?_
  · rw [neg_mul]
    refine exp_le_lem_350 (by nlinarith) ?_
    push_cast
    linarith [mul_le_mul_of_nonneg_left aux_sym_8407 h.cast_nonneg,
      le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ h * (h * k * j))
        (one_le_pow₀ hm1 : (1 : ℝ) ≤ m ^ 2),
      mul_le_mul_of_nonneg_right h_step_24630 n.cast_nonneg]
  · rw [mul_one, Real.exp_le_exp]
    push_cast
    linarith [mul_le_mul_of_nonneg_right (le_abs_self r)
        (by positivity : (0 : ℝ) ≤ j + n * (2 * m + 1) + n * β),
      mul_le_mul_of_nonneg_left (by linarith : (j : ℝ) ≤ n) (abs_nonneg r),
      mul_le_mul_of_nonneg_right h_step_29335 n.cast_nonneg, mul_nonneg hη.le n.cast_nonneg,
      Real.quadratic_le_exp_of_nonneg (mul_nonneg hη.le n.cast_nonneg)]

end AuxNs2925

end aux_sym_4249
