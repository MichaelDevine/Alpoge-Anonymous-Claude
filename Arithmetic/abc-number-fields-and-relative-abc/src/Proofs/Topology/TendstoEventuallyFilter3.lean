module

public import Proofs.Topology.FilterExpLog4

@[expose] public section

open Finset Filter Topology

namespace aux_sym_4249

open AuxNs1051

namespace AuxNs2925

variable {Q : Type} [Fintype Q] [DecidableEq Q] {m h k q j ϱ ρ : ℕ} {ε e b : ℝ} {L : Fin 3 → (aux_sym_7379 → Q) → ℚ}
  {Y₁ Y₂ : aux_sym_6503 m → Type} [∀ v, Fintype (Y₁ v)] [∀ v, Fintype (Y₂ v)] {T₁ : (∀ v, Y₁ v) → ℚ} {T₂ : (∀ v, Y₂ v) → ℚ}

noncomputable def aux_sym_10202 (ε : ℝ) (m q ϱ : ℕ) : ℝ := 8 * m * (ϱ - 1) + 10 * ε * m * ϱ + 8 * √2 * ϱ * q

theorem aux_sym_9895 (hε : 0 ≤ ε) (h_step_2350 : 1 ≤ ϱ) : 0 ≤ aux_sym_10202 ε m q ϱ := by
  have : (0 : ℝ) ≤ ϱ - 1 := sub_nonneg.2 (by exact_mod_cast h_step_2350)
  unfold aux_sym_10202
  positivity

def AuxNs1162 (ε : ℝ) (q : ℕ) (L : Fin 3 → (aux_sym_7379 → Q) → ℚ) (T₁ : (∀ v, Y₁ v) → ℚ) (T₂ : (∀ v, Y₂ v) → ℚ) : Prop :=
  ∀ h k : ℕ, 0 < h → ∀ (p : AuxNs3697 (2 * m * h) k) (F : AuxStruct18 (aux_sym_6503 m)),
    F.val (aux_sym_2072 (auxDef_2991 q (aux_sym_55 L p.1.1)) id) ≤
      aux_decl_288 p / (2 * m * h : ℕ) * F.val (aux_sym_2072 T₁ id) + auxDef_6261 ε q p * F.val (aux_sym_2072 T₂ id)

theorem sum_eq_lem_48 (hm : 0 < m) (hh : 0 < h) {ω : Fin j → AuxNs3697 (2 * m * h) (k * ϱ)}
    (hω : ∑ i, aux_decl_288 (ω i) = j * k * (2 * m * h) ^ 2) :
    ∑ i, (aux_decl_288 (ω i) : ℝ) / (2 * m * h : ℕ) = 2 * m * (h * k * j : ℕ) := by
  rw [← sum_div, ← Nat.cast_sum, hω]
  push_cast
  field_simp

theorem sum_eq_lem_387 (hh : 0 < h) {ω : Fin j → AuxNs3697 (2 * m * h) (k * ϱ)}
    (hω : ∑ i, aux_decl_288 (ω i) = j * k * (2 * m * h) ^ 2) :
    ∑ i, auxDef_6261 ε q (ω i) = aux_sym_10202 ε m q ϱ * (h * k * j : ℕ) := by
  simp only [auxDef_6261, aux_sym_10202, sum_add_distrib, ← sum_div, ← sum_mul, sum_sub_distrib, ← Nat.cast_sum, hω, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  field_simp
  ring

theorem aux_le_lem_2929 (hL : AuxStruct11 L e b) (h_step_1806 : 3 ^ (ρ + 2) * e ^ ρ * b ^ 2 ≤ 1 / 2) {M N : ℕ} (hN : N = (ρ + 2) * M) :
    1 / 2 ^ M + 3 ^ N * e ^ (ρ * M) * b ^ (N - ρ * M) ≤ 2 / 2 ^ M := by
  have he : 0 ≤ e := (sum_nonneg fun _ _ => abs_nonneg _).trans hL.small
  have h2 : N - ρ * M = 2 * M := by rw [hN, add_mul, Nat.add_sub_cancel_left]
  rw [h2, hN, pow_mul, pow_mul, pow_mul, ← mul_pow, ← mul_pow]
  have := pow_le_pow_left₀ (by positivity) h_step_1806 M
  rw [div_pow, one_pow] at this
  have h3 : (2 : ℝ) / 2 ^ M = 1 / 2 ^ M + 1 / 2 ^ M := by ring
  linarith

theorem eventually_filter_le_lem_18 (hL : AuxStruct11 L e b) (h_step_1806 : 3 ^ (ρ + 2) * e ^ ρ * b ^ 2 ≤ 1 / 2) (hB : AuxNs1162 ε q L T₁ T₂)
    (h₁ : Integral T₁ ∧ T₁ ≠ 0) (h₂ : Integral T₂ ∧ T₂ ≠ 0) (hε : 0 ≤ ε) (hm : 0 < m) (hh : 0 < h) (k : ℕ) :
    ∃ r : ℝ, ∀ᶠ j : ℕ in atTop, ∀ α β : ℕ, (2 * m * (h * k * j : ℕ) + j : ℝ) ≤ α →
      aux_sym_10202 ε m q (ρ + 2) * (h * k * j : ℕ) + j ≤ β → ∀ θ : ℝ,
        AuxNs1291 θ (2 / 2 ^ (j * k * (2 * m * h) ^ 2))
          (Real.exp ((3 * (2 * m * h : ℕ) ^ 2 * Real.log (k * (ρ + 2 : ℕ) + 1) + 1) * j))
          (Real.exp (r * (j + α + β))) (aux_sym_9569 j (auxDef_2991 q (aux_sym_51 (2 * m * h) (Fin (k * (ρ + 2)) → Q))))
          (aux_sym_6806 (aux_sym_9569 α T₁) (aux_sym_9569 β T₂)) := by
  obtain ⟨r, hr⟩ := eventually_filter_le_lem_47 (fun p : AuxNs3697 (2 * m * h) (k * (ρ + 2)) => auxDef_2991 q (aux_sym_55 L p.1.1)) T₁ T₂ h₁ h₂
    (fun p => aux_decl_288 p / (2 * m * h : ℕ)) (auxDef_6261 ε q) (fun _ => by positivity) (aux_le_lem_3597 hε) (hB h _ hh)
  refine ⟨r, hr.mono fun j hj α β hα hβ θ => ?_⟩
  set M := j * k * (2 * m * h) ^ 2 with hM
  obtain ⟨θ₁, Z, aux_sym_5944⟩ := sum_le_lem_48 (m := m) (h := h) (k := k * (ρ + 2)) (q := q) (j := j) hL M (ρ * M) θ
  have hN : j * (k * (ρ + 2)) * (2 * m * h) ^ 2 = (ρ + 2) * M := by rw [hM]; ring
  refine (of_finset_sum_lem_4 (J := Real.exp j) _ _ (fun τ hτ => ?_) θ₁ Z aux_sym_5944).mono (aux_le_lem_2929 hL h_step_1806 hN) ?_ le_rfl
  · obtain ⟨ω, h_step_53155, hω⟩ := sum_eq_lem_93 (M := M) hτ (by rw [hN]; exact le_of_eq (by ring))
    simpa only [h_step_53155] using hj ω α β (by rwa [sum_eq_lem_48 hm hh hω]) (by rwa [sum_eq_lem_387 hh hω])
  · rw [add_mul, one_mul, Real.exp_add, ← Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (exp_log_le_lem_58 ..) (Real.exp_pos _).le

theorem exp_le_lem_350 {x : ℝ} {M : ℕ} (hx : 1 ≤ x) (hM : 8 * x ≤ M) : (2 : ℝ) / 2 ^ M ≤ Real.exp (-x) := by
  rw [← Real.log_le_iff_le_exp (by positivity), Real.log_div (by positivity) (by positivity), Real.log_pow]
  nlinarith [Real.log_two_gt_d9]

theorem aux_le_lem_9831 {w : ℕ} (hw : 2 ≤ w) (n : ℕ) :
    n ≤ w * (n / w + 1) ∧ w * (n / w + 1) ≤ n + w ∧ 2 * (n / w + 1) ≤ n + 2 := by
  have h1 := Nat.div_add_mod n w
  have h2 := Nat.mod_lt n (by omega : 0 < w)
  have h3 := Nat.mul_le_mul_right (n / w) hw
  rw [mul_add, mul_add]
  omega

theorem aux_lem_700 [Nonempty Q] (hL : AuxStruct11 L e b) (h_step_1806 : 3 ^ (ρ + 2) * e ^ ρ * b ^ 2 ≤ 1 / 2)
    (hB : AuxNs1162 ε q L T₁ T₂) (h₁ : Integral T₁ ∧ T₁ ≠ 0) (h₂ : Integral T₂ ∧ T₂ ≠ 0) (hε : 0 ≤ ε) (hm : 0 < m)
    {β : ℕ} (hβ : aux_sym_10202 ε m q (ρ + 2) + 1 ≤ β) :
    AuxNs3436 AuxNs5159.aux_decl_103 (aux_decl_205 m (Fin (ρ + 2) → Q) (Fin ((ρ + 2) * q) → Q)) (aux_sym_6806 (aux_sym_9569 (2 * m + 1) T₁) (aux_sym_9569 β T₂)) := by
  refine of_eventually_filter_lem_9 ((h₁.1.aux_sym_9569 _).aux_sym_6806 (h₂.1.aux_sym_9569 _)) fun η hη C hC => ?_
  obtain ⟨h, hh, h_step_24630⟩ : ∃ h : ℕ, 0 < h ∧ 2 * C ≤ h := ⟨⌈2 * C⌉₊, Nat.ceil_pos.2 (by linarith), Nat.le_ceil _⟩
  obtain ⟨k, hk, hΛ⟩ := log_le_lem_179 (3 * (2 * m * h : ℕ) ^ 2) (ρ + 2) (half_pos hη)
  obtain ⟨r, hr⟩ := eventually_filter_le_lem_18 hL h_step_1806 hB h₁ h₂ hε hm hh k
  have hw : 2 ≤ h * k := hk.trans (Nat.le_mul_of_pos_left k hh)
  have hR : 0 ≤ aux_sym_10202 ε m q (ρ + 2) := aux_sym_9895 hε (by omega)
  have hj : Tendsto (fun n : ℕ => n / (h * k) + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp (Nat.tendsto_div_const_atTop (by omega))
  filter_upwards [hj.eventually hr, eventually_filter_le_lem_50 (|r| * (1 + (2 * m + 1) + β)) hη,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 * ((2 * m + aux_sym_10202 ε m q (ρ + 2)) * (h * k : ℕ) + 1)),
    eventually_ge_atTop (h * k)] with n hn h_step_13691 h_step_37040 aux_sym_11025 θ
  obtain ⟨hn₁, hn₂, hn₃⟩ := aux_le_lem_9831 hw n
  generalize n / (h * k) + 1 = j at hn hn₁ hn₂ hn₃
  have hn₂' : ((h * k * j : ℕ) : ℝ) ≤ n + (h * k : ℕ) := by exact_mod_cast hn₂
  have h_step_15140 : (2 * j : ℝ) ≤ n + 2 := by exact_mod_cast hn₃
  have hm0 : (0 : ℝ) ≤ m := m.cast_nonneg
  have hw0 : (0 : ℝ) ≤ (h * k : ℕ) := Nat.cast_nonneg _
  have aux_sym_1930 : (0 : ℝ) ≤ n := n.cast_nonneg
  obtain ⟨s, hs⟩ := aux_exists_lem_350 (Q := Q) (m := m) (q := q) (ϱ := ρ + 2) hn₁
  have happ := hn (n * (2 * m + 1)) (n * β)
    (by rw [Nat.cast_mul n]; push_cast at *; nlinarith [mul_nonneg hR hw0])
    (by rw [Nat.cast_mul n]; nlinarith [mul_nonneg hm0 hw0, mul_le_mul_of_nonneg_left hn₂' hR]) θ
  have hres : AuxNs2818 (aux_sym_6806 (aux_sym_9569 (n * (2 * m + 1)) T₁) (aux_sym_9569 (n * β) T₂)) (aux_sym_9569 n (aux_sym_6806 (aux_sym_9569 (2 * m + 1) T₁) (aux_sym_9569 β T₂))) :=
    ((aux_sym_611 T₁ n _).1.aux_sym_6806 (aux_sym_611 T₂ n β).1).trans (aux_lem_6657 _ _ n).2
  refine ((aux_lem_16183 happ (fun _ => s) hs).right (hres.aux_lem_9591 le_rfl)).mono ?_ ?_ ?_
  ·
    have hM : 4 * h * n ≤ j * k * (2 * m * h) ^ 2 :=
      calc 4 * h * n ≤ 4 * h * (h * k * j) * m ^ 2 :=
            (Nat.mul_le_mul_left _ hn₁).trans (Nat.le_mul_of_pos_right _ (by positivity))
        _ = _ := by ring
    have hM' : (4 * h * n : ℝ) ≤ (j * k * (2 * m * h) ^ 2 : ℕ) := by exact_mod_cast hM
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    rw [neg_mul]
    exact exp_le_lem_350 (one_le_mul_of_one_le_of_one_le hC hn1)
      (by linarith [mul_le_mul_of_nonneg_right h_step_24630 aux_sym_1930])
  ·
    have hkj : k * j ≤ 2 * n := by
      have := Nat.mul_le_mul_right j (Nat.le_mul_of_pos_left k hh)
      omega
    have hkj' : (k * j : ℝ) ≤ 2 * n := by exact_mod_cast hkj
    refine Real.exp_le_exp.2 ((mul_le_mul_of_nonneg_right hΛ j.cast_nonneg).trans ?_)
    linarith [mul_le_mul_of_nonneg_left hkj' hη.le]
  ·
    have hjn : (j : ℝ) ≤ n := by exact_mod_cast (by omega : j ≤ n)
    rw [mul_one]
    refine Real.exp_le_exp.2 (((mul_le_mul_of_nonneg_right (le_abs_self r) (by positivity)).trans ?_).trans h_step_13691)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg r)
    push_cast
    linarith

end AuxNs2925

end aux_sym_4249
