module

public import Proofs.Measure.MeasureGaloisNumberField101
public import Proofs.Measure.MeasureGaloisNumberFieldEq90
public import Proofs.Measure.MeasureGaloisNumberFieldEqZero8
public import Proofs.Measure.MeasureGaloisNumberFieldLt
public import Proofs.Measure.MeasureGaloisNumberFieldLe243
public import Proofs.Measure.MeasureGaloisNumberFieldEq36
public import Proofs.Measure.MeasureGaloisNumberFieldLe125
public import Proofs.Galois.GaloisNumberFieldDistEq7

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def AuxNs6642.aux_sym_4646 {E : AuxNs3964 L} (F : E.AuxNs6642) (u : ℝ≥0) : aux_sym_4209 L := (1 - u) • F.y + u • F.s

namespace MeasureGaloisNs88

theorem aux_lem_23003 {E : AuxNs3964 L} (F : E.AuxNs6642) (u : ℝ≥0) :
    F.aux_sym_4646 u = E.aux_sym_8338 fun τ j k => (1 - u) * (if k < aux_sym_7240 F.τ F.i F.f τ j then 1 else 0) +
      u * (if k < F.auxDef_11894 τ j then 1 else 0) := by
  funext τ k μ
  simp only [AuxNs6642.aux_sym_4646, AuxNs6642.y, AuxNs6642.aux_eq_lem_15611, AuxNs3964.aux_sym_205, AuxNs3964.aux_sym_8338, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> ring

theorem of_nnreal_lem_261 {E : AuxNs3964 L} (F : E.AuxNs6642) {u : ℝ≥0} (hu : u ≤ 1) : aux_sym_4209.aux_sym_7508 E.g F.m (F.aux_sym_4646 u) := by
  have hy : ∀ τ j, aux_sym_7240 F.τ F.i F.f τ j ≤ F.m := fun τ j => by
    unfold aux_sym_7240; split_ifs <;> [exact F.aux_sym_1246.trans F.r_le; exact Nat.zero_le _]
  have hs : ∀ τ j, F.auxDef_11894 τ j ≤ F.m := fun τ j => by
    have h := F.aux_lt_lem_1217
    simp only [AuxNs6642.auxDef_11894, aux_sym_7240, Pi.add_apply]
    split_ifs with h1 h2 h2
    · exact absurd (h1.2.symm.trans h2.2) (by omega)
    · simpa using F.aux_sym_1246.trans F.r_le
    · simpa using F.r_le
    · simp
  have hle : ∀ k a : ℕ, (if k < a then (1 : ℝ≥0) else 0) ≤ 1 := fun k a => by split_ifs <;> simp
  have hmono : ∀ k a : ℕ, (if k + 1 < a then (1 : ℝ≥0) else 0) ≤ if k < a then 1 else 0 := fun k a => by
    split_ifs <;> first | exact le_rfl | exact zero_le_one | omega
  rw [aux_lem_23003]
  refine AuxNs5495.MeasurableMeasureNs74.aux_lem_32151 E (fun τ j k => ?_) (fun τ j k => ?_) (fun τ j k hk => ?_)
  · calc (1 - u) * (if k < aux_sym_7240 F.τ F.i F.f τ j then 1 else 0) + u * (if k < F.auxDef_11894 τ j then 1 else 0)
        ≤ (1 - u) * 1 + u * 1 := add_le_add (mul_le_mul_of_nonneg_left (hle _ _) (by positivity)) (mul_le_mul_of_nonneg_left (hle _ _) (by positivity))
      _ = 1 := by rw [mul_one, mul_one, tsub_add_cancel_of_le hu]
  · exact add_le_add (mul_le_mul_of_nonneg_left (hmono _ _) (by positivity)) (mul_le_mul_of_nonneg_left (hmono _ _) (by positivity))
  · have h1 := hy τ j
    have h2 := hs τ j
    rw [if_neg (by omega), if_neg (by omega)]
    simp

theorem aux_sym_1350 {E : AuxNs3964 L} (F : E.AuxNs6642) {u : ℝ≥0} (hu : u ≤ 1) :
    ∀ τ j μ, F.aux_sym_4646 u τ j μ ≤ F.s τ j μ := by
  intro τ j μ
  have h := (aux_le_lem_3797 F).1 τ j μ
  simp only [AuxNs6642.aux_sym_4646, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc (1 - u) * F.y τ j μ + u * F.s τ j μ ≤ (1 - u) * F.s τ j μ + u * F.s τ j μ := by gcongr
    _ = F.s τ j μ := by rw [← add_mul, tsub_add_cancel_of_le hu, one_mul]

variable {E : AuxNs3964 L} (F : E.AuxNs6642)

def aux_sym_2996 (u : ℝ≥0) : ∀ _ : Option (Fin F.M), E.w.W.M.F
  | none => 0
  | some k => (1 - u) • E.ℛ.aux_sym_3555 F.y F.q₁ (F.aux_sym_2741 k)

def aux_decl_259 (u : ℝ≥0) : ∀ _ : Option (Fin F.M), E.w.W.M.F
  | none => u • E.ℛ.aux_sym_3555 F.aux_sym_5344 F.q F.X
  | some k => u • E.ℛ.aux_sym_3555 F.s F.q₁ (F.aux_sym_2741 k)

def aux_sym_3979 (u : ℝ≥0) : ∀ _ : Option (Fin F.M), E.w.W.M.F
  | none => E.ℛ.aux_sym_3555 (u • F.aux_sym_5344) F.q F.X
  | some k => E.ℛ.aux_sym_3555 (F.aux_sym_4646 u) F.q₁ (F.aux_sym_2741 k)

theorem aux_lem_358 {z t M e D₁ D₂ : ℝ} {κ k : ℕ} (hz : 100 ≤ z) (aux_sym_9449 : 0 ≤ t) (ht : t ≤ z ^ κ) (aux_sym_7333 : 0 ≤ M)
    (hM : M ≤ z ^ κ) (he0 : 0 ≤ e) (he : e ≤ (z ^ (3 * κ + 2 * k + 6))⁻¹) (h_step_41229 : 0 ≤ D₁) (h_step_1551 : 0 ≤ D₂)
    (h₁ : D₁ ^ 2 ≤ 4 * t * (z ^ (κ + 2 * k + 4))⁻¹) (h₂ : D₂ ^ 2 ≤ 8 * (M + 1) * z ^ 2 * (3 * e)) :
    D₁ + (1 + t) * D₂ ≤ (z ^ k)⁻¹ := by
  have h_step_18726 : 0 < z := by linarith
  simp only [← inv_pow] at h₁ he ⊢
  set y := z⁻¹ with hy
  have hy0 : 0 < y := inv_pos.2 h_step_18726
  have hzy : z * y = 1 := mul_inv_cancel₀ h_step_18726.ne'
  have hy1 : y ≤ 1 / 100 := by
    rw [hy, one_div]; exact inv_anti₀ (by norm_num) hz
  have aux_sym_6646 : 1 ≤ z ^ κ := one_le_pow₀ (by linarith)
  have h_step_40749 : t * y ^ κ ≤ 1 := by
    calc t * y ^ κ ≤ z ^ κ * y ^ κ := by gcongr
      _ = 1 := by rw [← mul_pow, hzy, one_pow]
  have h_step_8918 : y ^ 4 ≤ 1 / 10 ^ 8 := by
    calc y ^ 4 ≤ (1 / 100) ^ 4 := by gcongr
      _ = 1 / 10 ^ 8 := by norm_num
  have hyk : 0 ≤ (y ^ k) ^ 2 := sq_nonneg _
  have hB₁ : D₁ ≤ y ^ k / 2 := by
    have h : D₁ ^ 2 ≤ (y ^ k / 2) ^ 2 := by
      calc D₁ ^ 2 ≤ 4 * t * y ^ (κ + 2 * k + 4) := h₁
        _ = 4 * (t * y ^ κ) * (y ^ k) ^ 2 * y ^ 4 := by ring
        _ ≤ 4 * 1 * (y ^ k) ^ 2 * (1 / 10 ^ 8) := by gcongr
        _ ≤ (y ^ k / 2) ^ 2 := by nlinarith
    exact (sq_le_sq₀ h_step_41229 (by positivity)).1 h
  have hB₂ : (1 + t) * D₂ ≤ y ^ k / 2 := by
    have h1t : 1 + t ≤ 2 * z ^ κ := by linarith
    have hM1 : M + 1 ≤ 2 * z ^ κ := by linarith
    have h2' : D₂ ^ 2 ≤ 8 * (2 * z ^ κ) * z ^ 2 * (3 * y ^ (3 * κ + 2 * k + 6)) := by
      calc D₂ ^ 2 ≤ 8 * (M + 1) * z ^ 2 * (3 * e) := h₂
        _ ≤ 8 * (2 * z ^ κ) * z ^ 2 * (3 * y ^ (3 * κ + 2 * k + 6)) :=
          mul_le_mul (by gcongr) (by linarith) (by linarith) (by positivity)
    have h : ((1 + t) * D₂) ^ 2 ≤ (y ^ k / 2) ^ 2 := by
      calc ((1 + t) * D₂) ^ 2 = (1 + t) ^ 2 * D₂ ^ 2 := by ring
        _ ≤ (2 * z ^ κ) ^ 2 * (8 * (2 * z ^ κ) * z ^ 2 * (3 * y ^ (3 * κ + 2 * k + 6))) :=
          mul_le_mul (pow_le_pow_left₀ (by linarith) h1t 2) h2' (sq_nonneg _) (by positivity)
        _ = 192 * (z * y) ^ (3 * κ + 2) * (y ^ k) ^ 2 * y ^ 4 := by ring
        _ = 192 * (y ^ k) ^ 2 * y ^ 4 := by rw [hzy, one_pow, mul_one]
        _ ≤ 192 * (y ^ k) ^ 2 * (1 / 10 ^ 8) := by gcongr
        _ ≤ (y ^ k / 2) ^ 2 := by nlinarith
    exact (sq_le_sq₀ (by positivity) (by positivity)).1 h
  linarith

end MeasureGaloisNs88

open MeasureGaloisNs88 in
theorem dist_nnreal_le_lem_19 (hH : AuxNs305.expNnrealDef_4 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c → ∀ F : E.AuxNs6642, (F.M : ℝ) ≤ E.Z ^ κ →
    ∀ t : ℝ≥0, 1 ≤ t → (t : ℝ) ≤ E.Z ^ κ →
      dist (E.S.aux_sym_27 F.aux_sym_7479 ⊞₂ t • E.S.aux_sym_27 F.p)
          ((1 + t) • E.S.aux_sym_27 (E.ℛ.aux_sym_3555 ((t / (1 + t)) • F.aux_sym_5344) F.q F.X ⊞₂
            aux_sym_4518 Finset.univ fun k => E.ℛ.aux_sym_3555 (F.aux_sym_4646 (t / (1 + t))) F.q₁ (F.aux_sym_2741 k))) ≤ (E.Z ^ k)⁻¹ ∧
        aux_sym_4209.aux_sym_7508 E.g F.m (F.aux_sym_4646 (t / (1 + t))) ∧ ∀ τ j μ, F.aux_sym_4646 (t / (1 + t)) τ j μ ≤ F.s τ j μ := by
  intro κ k
  obtain ⟨c1, h1⟩ := aux_le_lem_9843 hH κ (κ + 2 * k + 4)
  obtain ⟨c2, h2⟩ := AuxNs4475.aux_le_lem_1625 (L := L)
  obtain ⟨aux_sym_10146, h3⟩ := AuxNs1842.AuxNs5876.aux_le_lem_9489 (L := L) (3 * κ + 2 * k + 6)
  obtain ⟨aux_sym_10046, h4⟩ := AuxNs1747.MeasureGaloisNs201.aux_le_lem_3119 (L := L)
  refine ⟨c1 + c2 + aux_sym_10146 + aux_sym_10046 + 1, fun E hE F hM t aux_sym_799 h_step_22590 => ?_⟩
  have aux_sym_4735 : E.AuxNs149 c1 := hE.mono (by omega)
  have aux_sym_2947 : E.AuxNs149 c2 := hE.mono (by omega)
  have aux_sym_3652 : E.AuxNs149 aux_sym_10146 := hE.mono (by omega)
  have aux_sym_4384 : E.AuxNs149 aux_sym_10046 := hE.mono (by omega)
  have hc1 : 1 ≤ E.aux_sym_2847 := le_trans (by omega) hE.1
  have h1t : (1 + t) ≠ 0 := by positivity
  set u : ℝ≥0 := t / (1 + t) with h_step_24134
  have hu1 : u ≤ 1 := (div_le_one (by positivity)).2 (le_add_of_nonneg_left zero_le_one)
  have aux_sym_10045 : (1 + t) * u = t := by rw [h_step_24134]; field_simp
  have hs1 : (1 + t) * (1 - u) = 1 := by rw [mul_tsub, mul_one, aux_sym_10045, add_tsub_cancel_right]
  refine ⟨?_, of_nnreal_lem_261 F hu1, aux_sym_1350 F hu1⟩
  have aux_sym_939 : ∀ {a : aux_sym_4209 L} {q : ℕ}, E.AuxNs2627 F.m a q → AuxNs5212 E.w E.sc E.aux_sym_2847 E.B F.m a :=
    fun h => ⟨h.1, h.2.1, E.g, E.aux_sym_7415, E.fld_2971, h.2.2.2.1⟩
  have hy : E.AuxNs2627 F.m F.y F.q := F.aux_lem_28378
  have h_step_7003 : E.AuxNs2627 F.m F.aux_sym_5344 F.q := F.aux_lem_6712
  have hy₁ : E.AuxNs2627 F.m F.y F.q₁ := h2 E aux_sym_2947 F.m 0 F.q F.q₁ F.y F.aux_lem_28378 F.aux_lem_17850 F.aux_le_lem_7833
  have hs₁ : E.AuxNs2627 F.m F.s F.q₁ := h2 E aux_sym_2947 F.m 0 F.q F.q₁ F.s F.aux_lem_1448 F.aux_lem_17850 F.aux_le_lem_7833
  have h_step_1609 : E.AuxNs2627 F.m (u • F.aux_sym_5344) F.q := ⟨h_step_7003.1, h_step_7003.2.1, h_step_7003.2.2.1, aux_lem_4613 h_step_7003.2.2.2.1 hu1, h_step_7003.2.2.2.2⟩
  have huy : E.AuxNs2627 F.m ((1 - u) • F.y) F.q₁ :=
    ⟨hy₁.1, hy₁.2.1, hy₁.2.2.1, aux_lem_4613 hy₁.2.2.2.1 tsub_le_self, hy₁.2.2.2.2⟩
  have hus : E.AuxNs2627 F.m (u • F.s) F.q₁ := ⟨hs₁.1, hs₁.2.1, hs₁.2.2.1, aux_lem_4613 hs₁.2.2.2.1 hu1, hs₁.2.2.2.2⟩
  have h_step_54988 : E.AuxNs2627 F.m (F.aux_sym_4646 u) F.q₁ := ⟨hy₁.1, hy₁.2.1, hy₁.2.2.1, of_nnreal_lem_261 F hu1, hy₁.2.2.2.2⟩
  obtain ⟨hX, hXs, -, h_step_51372⟩ := aux_lem_6457 F
  obtain ⟨h_step_6856, -⟩ := (aux_iff_lem_1763 (E := F.aux_sym_2741)).1 hXs
  have h_step_14050 : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (3 * κ + 2 * k + 6))⁻¹ := h3 E aux_sym_3652
  have hZ2 : (0 : ℝ) ≤ E.Z ^ 2 := by positivity
  have h_step_5343 : AuxNs3846 (0 : E.w.W.M.F) := fun p _ => by simp
  have h_step_26728 : ∀ {x : E.w.W.M.F} {a : ℝ≥0}, a ≤ 1 → aux_sym_2804 x ≤ E.Z ^ 2 → aux_sym_2804 (a • x) ≤ E.Z ^ 2 := fun ha hx => by
    rw [aux_sym_10020.aux_eq_lem_14871]
    exact le_trans (mul_le_of_le_one_left (aux_sym_6881 _) (by exact_mod_cast ha)) hx
  have h_step_35454 : ∀ i, AuxNs3846 (aux_sym_2996 F u i) := by
    rintro (_ | j)
    · exact h_step_5343
    · exact (E.ℛ.aux_sym_3123 (F.aux_sym_2741 j) (aux_sym_939 hy₁) hy₁.2.2.2.2 (h_step_6856 j)).smul _
  have h_step_17417 : ∀ i, AuxNs3846 (aux_decl_259 F u i) := by
    rintro (_ | j)
    · exact (E.ℛ.aux_sym_3123 F.X (aux_sym_939 h_step_7003) F.adm hX).smul _
    · exact (E.ℛ.aux_sym_3123 (F.aux_sym_2741 j) (aux_sym_939 hs₁) hs₁.2.2.2.2 (h_step_6856 j)).smul _
  have h_step_34393 : ∀ i, AuxNs3846 (aux_sym_3979 F u i) := by
    rintro (_ | j)
    · exact E.ℛ.aux_sym_3123 F.X (aux_sym_939 h_step_1609) F.adm hX
    · exact E.ℛ.aux_sym_3123 (F.aux_sym_2741 j) (aux_sym_939 h_step_54988) h_step_54988.2.2.2.2 (h_step_6856 j)
  have hfA : ∀ i, aux_sym_34 (F.aux_sym_1535 i) (aux_sym_2996 F u i) := by
    rintro (_ | j)
    · exact (aux_lem_5172 _).1.zero
    · exact (aux_lem_5172 _).1.smul _ _ (E.ℛ.fix (F.aux_sym_2741 j) (aux_sym_939 hy₁) hy₁.2.2.2.2 (h_step_6856 j))
  have hfB : ∀ i, aux_sym_34 (F.aux_sym_1535 i) (aux_decl_259 F u i) := by
    rintro (_ | j)
    · exact (aux_lem_5172 _).1.smul _ _ (E.ℛ.fix F.X (aux_sym_939 h_step_7003) F.adm hX)
    · exact (aux_lem_5172 _).1.smul _ _ (E.ℛ.fix (F.aux_sym_2741 j) (aux_sym_939 hs₁) hs₁.2.2.2.2 (h_step_6856 j))
  have hfC : ∀ i, aux_sym_34 (F.aux_sym_1535 i) (aux_sym_3979 F u i) := by
    rintro (_ | j)
    · exact E.ℛ.fix F.X (aux_sym_939 h_step_1609) F.adm hX
    · exact E.ℛ.fix (F.aux_sym_2741 j) (aux_sym_939 h_step_54988) h_step_54988.2.2.2.2 (h_step_6856 j)
  have hnA : ∀ i, aux_sym_2804 (aux_sym_2996 F u i) ≤ E.Z ^ 2 := by
    rintro (_ | j)
    · simpa [aux_sym_2996] using hZ2
    · exact h_step_26728 tsub_le_self (h4 E aux_sym_4384 F.m F.q₁ F.y (F.aux_sym_2741 j) hy₁ (h_step_6856 j))
  have hnB : ∀ i, aux_sym_2804 (aux_decl_259 F u i) ≤ E.Z ^ 2 := by
    rintro (_ | j)
    · exact h_step_26728 hu1 (h4 E aux_sym_4384 F.m F.q F.aux_sym_5344 F.X h_step_7003 hX)
    · exact h_step_26728 hu1 (h4 E aux_sym_4384 F.m F.q₁ F.s (F.aux_sym_2741 j) hs₁ (h_step_6856 j))
  have aux_sym_10309 : ∀ i, aux_sym_2804 (aux_sym_3979 F u i) ≤ E.Z ^ 2 := by
    rintro (_ | j)
    · exact h4 E aux_sym_4384 F.m F.q (u • F.aux_sym_5344) F.X h_step_1609 hX
    · exact h4 E aux_sym_4384 F.m F.q₁ (F.aux_sym_4646 u) (F.aux_sym_2741 j) h_step_54988 (h_step_6856 j)
  have hd : ∀ i, dist (aux_sym_2996 F u i ⊞₂ aux_decl_259 F u i) (aux_sym_3979 F u i) ≤ 3 * (E.sc.e * E.sc.T ^ 2) := by
    rintro (_ | j)
    · have d := aux_sym_10207.AuxNs205.dist_le_lem_2 E.ℛ hu1 hc1 (aux_sym_939 h_step_7003) (aux_sym_939 h_step_1609) F.adm hX
      have he0 := le_trans dist_nonneg d
      simp only [aux_sym_2996, aux_decl_259, aux_sym_3979, aux_sym_10020.aux_sym_3680]
      rw [dist_comm]
      linarith
    · have d1 := aux_sym_10207.AuxNs205.dist_le_lem_2 E.ℛ tsub_le_self hc1 (aux_sym_939 hy₁) (aux_sym_939 huy) hy₁.2.2.2.2 (h_step_6856 j)
      have d2 := aux_sym_10207.AuxNs205.dist_le_lem_2 E.ℛ hu1 hc1 (aux_sym_939 hs₁) (aux_sym_939 hus) hs₁.2.2.2.2 (h_step_6856 j)
      have d3 : dist (E.ℛ.aux_sym_3555 (F.aux_sym_4646 u) F.q₁ (F.aux_sym_2741 j)) (E.ℛ.aux_sym_3555 ((1 - u) • F.y) F.q₁ (F.aux_sym_2741 j) ⊞₂
          E.ℛ.aux_sym_3555 (u • F.s) F.q₁ (F.aux_sym_2741 j)) ≤ E.sc.e * E.sc.T ^ 2 :=
        aux_sym_10207.AuxNs205.dist_le_lem_327 E.ℛ hc1 (aux_sym_939 huy) (aux_sym_939 hus) (aux_sym_939 h_step_54988) hy₁.2.2.2.2 (h_step_6856 j)
      have aux_sym_5663 := aux_sym_10020.dist_lem_19 ((1 - u) • E.ℛ.aux_sym_3555 F.y F.q₁ (F.aux_sym_2741 j)) (u • E.ℛ.aux_sym_3555 F.s F.q₁ (F.aux_sym_2741 j))
        (E.ℛ.aux_sym_3555 ((1 - u) • F.y) F.q₁ (F.aux_sym_2741 j)) (E.ℛ.aux_sym_3555 (u • F.s) F.q₁ (F.aux_sym_2741 j))
      have aux_sym_6133 := dist_triangle ((1 - u) • E.ℛ.aux_sym_3555 F.y F.q₁ (F.aux_sym_2741 j) ⊞₂ u • E.ℛ.aux_sym_3555 F.s F.q₁ (F.aux_sym_2741 j))
        (E.ℛ.aux_sym_3555 ((1 - u) • F.y) F.q₁ (F.aux_sym_2741 j) ⊞₂ E.ℛ.aux_sym_3555 (u • F.s) F.q₁ (F.aux_sym_2741 j)) (E.ℛ.aux_sym_3555 (F.aux_sym_4646 u) F.q₁ (F.aux_sym_2741 j))
      rw [dist_comm] at d1 d2 d3
      simp only [aux_sym_2996, aux_decl_259, aux_sym_3979]
      linarith
  have hN := MeasureGaloisNs6.dist_finset_le_lem_8 E.w F.aux_sym_1535 h_step_51372 (aux_sym_2996 F u) (aux_decl_259 F u) (aux_sym_3979 F u) (E.Z ^ 2)
    (3 * (E.sc.e * E.sc.T ^ 2)) h_step_35454 h_step_17417 h_step_34393 hfA hfB hfC hnA hnB aux_sym_10309 hd
  set aux_sym_7418 := E.ℛ.aux_sym_3555 (u • F.aux_sym_5344) F.q F.X ⊞₂ aux_sym_4518 Finset.univ fun k => E.ℛ.aux_sym_3555 (F.aux_sym_4646 u) F.q₁ (F.aux_sym_2741 k) with h_step_25290
  have hA : aux_sym_4518 Finset.univ (aux_sym_2996 F u) = (1 - u) • F.aux_sym_7479 := by
    rw [aux_sym_10207.AuxNs205.finset_eq_of_option_lem h_step_51372 _ h_step_35454 hfA]
    simp only [aux_sym_2996, aux_sym_10020.aux_sym_3680, AuxNs6642.aux_sym_7479, aux_sym_1256.aux_sym_670]
  have hB : aux_sym_4518 Finset.univ (aux_decl_259 F u) = u • F.p := by
    rw [aux_sym_10207.AuxNs205.finset_eq_of_option_lem h_step_51372 _ h_step_17417 hfB]
    simp only [aux_decl_259, AuxNs6642.p, aux_sym_1256.aux_sym_670, aux_sym_10020.aux_sym_7451]
  have hC : aux_sym_4518 Finset.univ (aux_sym_3979 F u) = aux_sym_7418 := by
    rw [aux_sym_10207.AuxNs205.finset_eq_of_option_lem h_step_51372 _ h_step_34393 hfC]
    simp only [aux_sym_3979, h_step_25290]
  rw [hA, hB, hC, Fintype.card_option, Fintype.card_fin] at hN
  push_cast at hN
  have aux_sym_3318 : (1 + t) • ((1 - u) • F.aux_sym_7479 ⊞₂ u • F.p) = F.aux_sym_7479 ⊞₂ t • F.p := by
    rw [aux_sym_10020.aux_sym_7451, smul_smul, smul_smul, hs1, aux_sym_10045, one_smul]
  have h_step_6366 : dist (E.S.aux_sym_27 (F.aux_sym_7479 ⊞₂ t • F.p)) ((1 + t) • E.S.aux_sym_27 aux_sym_7418) ≤
      ((1 + t : ℝ≥0) : ℝ) * dist ((1 - u) • F.aux_sym_7479 ⊞₂ u • F.p) aux_sym_7418 := by
    rw [← AuxNs2966.GaloisNumberFieldNs95.aux_sym_925, ← aux_sym_3318, ← aux_sym_10020.dist_eq_of_nnreal_lem]
    exact AuxNs2966.GaloisNumberFieldNs95.dist_le_lem_64 E.S _ _
  push_cast at h_step_6366
  have hR := AuxNs2966.GaloisNumberFieldNs95.dist_le_lem_87 E.S F.aux_sym_7479 (t • F.p)
  rw [AuxNs2966.GaloisNumberFieldNs95.aux_sym_925, aux_sym_10020.eq_of_nnreal_lem_359, aux_sym_10020.eq_of_nnreal_lem_359, dist_comm] at hR
  obtain ⟨h_step_18383, h_step_55974⟩ := h1 E aux_sym_4735 F hM
  have aux_sym_3898 : aux_sym_6129 (E.S.aux_sym_27 F.aux_sym_7479) (E.S.aux_sym_27 F.p) - aux_sym_6129 F.aux_sym_7479 F.p ≤ 2 * (E.Z ^ (κ + 2 * k + 4))⁻¹ := by
    rw [aux_sym_10020.aux_sym_876 (E.S.aux_sym_27 F.aux_sym_7479), aux_sym_10020.aux_sym_876 F.aux_sym_7479]
    linarith
  have aux_sym_9449 : (0 : ℝ) ≤ t := t.2
  have hD1 : dist (E.S.aux_sym_27 F.aux_sym_7479 ⊞₂ t • E.S.aux_sym_27 F.p) (E.S.aux_sym_27 (F.aux_sym_7479 ⊞₂ t • F.p)) ^ 2 ≤
      4 * t * (E.Z ^ (κ + 2 * k + 4))⁻¹ := by
    nlinarith [mul_le_mul_of_nonneg_left aux_sym_3898 aux_sym_9449]
  have he0 : 0 ≤ E.sc.e * E.sc.T ^ 2 :=
    le_trans dist_nonneg (aux_sym_10207.AuxNs205.dist_le_lem_2 E.ℛ hu1 hc1 (aux_sym_939 h_step_7003) (aux_sym_939 h_step_1609) F.adm hX)
  have hfin := aux_lem_358 E.aux_sym_5516 aux_sym_9449 h_step_22590 (Nat.cast_nonneg F.M) hM he0 h_step_14050 dist_nonneg dist_nonneg hD1 hN
  linarith [dist_triangle (E.S.aux_sym_27 F.aux_sym_7479 ⊞₂ t • E.S.aux_sym_27 F.p) (E.S.aux_sym_27 (F.aux_sym_7479 ⊞₂ t • F.p)) ((1 + t) • E.S.aux_sym_27 aux_sym_7418)]

end aux_sym_10207.AuxNs3964

end
