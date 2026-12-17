module
public import Proofs.Measure.MeasureGaloisNumberField322
public import Proofs.Measure.MeasureGaloisNumberField343
public import Proofs.Finset.LogFinsetCardNonempty2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : AuxNs1686 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {aux_sym_3147 : κ → ℕ} [∀ α, NeZero (aux_sym_3147 α)] {aux_sym_9753 : ℕ} [NeZero aux_sym_9753]

namespace AuxNs4346

variable (D : aux_sym_7425 w c c₁ k κ aux_sym_3147 aux_sym_9753)

theorem aux_lem_4120 (h_step_52147 : aux_sym_7425 w c c₁ k κ aux_sym_3147 aux_sym_9753) : NeZero w.m0 := ⟨Nat.pos_iff_ne_zero.mp w.fld_2853.fld_2322⟩

instance h_step_24663 : NeZero D.N₀ :=
  ⟨Finset.prod_ne_zero_iff.mpr fun Q _ => Q.2.ne_zero⟩

instance h_step_55024 (α : κ) : NeZero (D.M α) := by
  have h := NeZero.ne (aux_sym_3147 α)
  rw [D.fld_1219 α] at h
  exact ⟨mul_ne_zero (NeZero.ne D.N₀) (right_ne_zero_of_mul (left_ne_zero_of_mul h))⟩

instance h_step_50170 : NeZero D.v₁ := by
  refine ⟨fun h => ?_⟩
  have h1 := D.fld_1641
  rw [h, Nat.cast_zero] at h1
  have h2 : 0 < D.sc.T ^ c := pow_pos (by linarith [D.sc.aux_sym_5686]) c
  linarith

instance h_step_5153 (α : κ) : NeZero (D.v' α) := by
  have h := NeZero.ne aux_sym_9753
  rw [D.fld_713 α] at h
  exact ⟨right_ne_zero_of_mul h⟩

def auxDef_14257 (X : κ × Fin D.N → aux_sym_1797 → aux_sym_8728 w.D aux_sym_9753) (i : κ × Fin D.N) : aux_sym_1797 → aux_sym_8728 w.D (D.M i.1) :=
  fun o => zmodDef_208 w.m0 (D.M i.1) (X i o)

def auxDef_11449 (a : ℕ) (s : AuxStruct286) : Prop :=
  s.ω = D.aux_sym_5316.ω ∧ s.n = D.aux_sym_5316.n ∧ s.lo = D.aux_sym_5316.lo ∧ s.Y = D.aux_sym_5316.Y ∧ s.T = D.aux_sym_5316.T ∧ s.τ = D.aux_sym_5316.τ ∧
    s.G = D.aux_sym_5316.G ∧ s.e = (D.aux_sym_5316.T ^ a)⁻¹ ∧ w.AuxNs3444 a s D.g

def auxDef_6478 (s s₁ : AuxStruct286) : Prop :=
  s₁.n = 1 ∧ s₁.ω = s.ω ∧ s₁.T = s.T ∧ s₁.e = s.e ∧ s₁.τ = s.τ ∧ s₁.G = s.G ∧ s₁.lo = s.lo ∧ s₁.Y = s.Y

def logCardDef_5 (w : AuxNs1686 L) (s sU : AuxStruct286) : Prop :=
  sU.ω = s.ω ∧ sU.n = s.n ∧ sU.lo = s.lo ∧ sU.Y = s.Y ∧ sU.T = s.T ∧ sU.τ = s.τ ∧
    sU.e = s.T ^ 2 * s.e ∧ sU.G = 50 * w.aux_sym_9065 * ((Fintype.card w.D : ℝ) + 2) ^ 2 * s.T * s.G ∧
    60 * (Fintype.card w.D : ℝ) * s.e ≤ sU.e ∧ (Fintype.card w.D : ℝ) * s.e + sU.e / 2 ≤ 1 / 10 ∧
    Real.log (s.G / s.e) ≤ sU.T

theorem aux_exists_lem_481 (a : ℕ) (ha : 20 ≤ a) (hc₁ : 4 * a + 4 ≤ c₁) (hk : 20 * c₁ + 2 ≤ k) :
    ∃ s s₁ sU : AuxStruct286, auxDef_11449 D a s ∧ auxDef_6478 s s₁ ∧ logCardDef_5 w s sU := by
  obtain ⟨-, -, -, -, -, -, h_step_37521, hτ, he, -, -, -, h_step_4520⟩ := D.fld_2165
  set sc := D.aux_sym_5316 with aux_sym_9897
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_4786 : 0 < sc.T := by linarith
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have hac : a ≤ c₁ := by omega
  have h_step_31216 : 0 < sc.T ^ a := pow_pos aux_sym_4786 a
  have hG : sc.T ≤ sc.G := sc.aux_sym_10381
  have h_step_41509 : 0 ≤ sc.G := by linarith
  have aux_sym_10160 : (100 : ℝ) ≤ w.aux_sym_9065 := w.fld_2853.hundred
  have hd : (Fintype.card w.D : ℝ) ≤ w.aux_sym_9065 := w.fld_2853.aux_sym_2988
  have aux_sym_6653 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have h_step_45000 : w.aux_sym_9065 ^ 10 ≤ sc.T := h_step_4520.2.2.2
  have h_step_42474 : w.AuxNs5751 a sc D.g sc.T := AuxNs1686.AuxNs5751.aux_lem_21635 w h_step_4520.2 aux_sym_9572 hac
  have hsplit : sc.T ^ a = sc.T ^ (a - 2) * sc.T ^ 2 := by rw [← pow_add]; congr 1; omega
  have h_step_27866 : sc.T ^ 2 * (sc.T ^ a)⁻¹ = (sc.T ^ (a - 2))⁻¹ := by
    rw [hsplit]; field_simp
  have hUle : sc.T ^ 2 * (sc.T ^ a)⁻¹ ≤ 1 / sc.T := by
    rw [h_step_27866, one_div]
    exact inv_anti₀ aux_sym_4786 (le_self_pow₀ aux_sym_9572 (by omega))
  have h_step_15935 : (sc.T ^ a)⁻¹ ≤ sc.T ^ 2 * (sc.T ^ a)⁻¹ :=
    le_mul_of_one_le_left (inv_nonneg.mpr h_step_31216.le) (one_le_pow₀ aux_sym_9572)
  have h_step_1968 : sc.τ ≤ ((sc.T ^ a)⁻¹ / sc.T) ^ 4 := by
    have h1 : ((sc.T ^ a)⁻¹ / sc.T) ^ 4 = (sc.T ^ (4 * a + 4))⁻¹ := by
      field_simp; ring
    rw [h1]
    exact hτ.trans (inv_anti₀ (pow_pos aux_sym_4786 _) (pow_le_pow_right₀ aux_sym_9572 hc₁))
  have aux_sym_7728 : sc.e ≤ (sc.T ^ a)⁻¹ := by
    rw [he]; exact inv_anti₀ h_step_31216 (pow_le_pow_right₀ aux_sym_9572 hac)
  have h_step_19756 : (sc.G / (sc.T ^ a)⁻¹) ^ 20 ≤ sc.ω.Λ := by
    refine le_trans ?_ sc.fld_1990
    have h2 : sc.G / (sc.T ^ a)⁻¹ ≤ sc.G / sc.e := div_le_div_of_nonneg_left h_step_41509 sc.aux_sym_1729 aux_sym_7728
    exact pow_le_pow_left₀ (div_nonneg h_step_41509 (inv_nonneg.mpr h_step_31216.le)) h2 20
  have hK1 : (1 : ℝ) ≤ 50 * w.aux_sym_9065 * ((Fintype.card w.D : ℝ) + 2) ^ 2 := by nlinarith
  have h_step_2236 : 50 * w.aux_sym_9065 * ((Fintype.card w.D : ℝ) + 2) ^ 2 ≤ sc.T := by
    have h1 : ((Fintype.card w.D : ℝ) + 2) ^ 2 ≤ (2 * w.aux_sym_9065) ^ 2 :=
      pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h2 : 50 * w.aux_sym_9065 * ((Fintype.card w.D : ℝ) + 2) ^ 2 ≤ 200 * w.aux_sym_9065 ^ 3 := by nlinarith
    have h3 : 200 * w.aux_sym_9065 ^ 3 ≤ w.aux_sym_9065 ^ 5 := by
      have : (200 : ℝ) ≤ w.aux_sym_9065 ^ 2 := by nlinarith
      have h4 : 0 ≤ w.aux_sym_9065 ^ 3 := pow_nonneg (by linarith) 3
      nlinarith
    have h5 : w.aux_sym_9065 ^ 5 ≤ w.aux_sym_9065 ^ 10 := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith
  let s : AuxStruct286 :=
    { ω := sc.ω, n := sc.n, T := sc.T, e := (sc.T ^ a)⁻¹, τ := sc.τ, G := sc.G, lo := sc.lo, Y := sc.Y
      aux_sym_7862 := sc.aux_sym_7862, aux_sym_1418 := sc.aux_sym_1418, log_fld_46 := sc.log_fld_46, aux_sym_5686 := sc.aux_sym_5686, aux_sym_10381 := sc.aux_sym_10381
      aux_sym_1729 := inv_pos.mpr h_step_31216, aux_sym_2272 := h_step_15935.trans hUle, aux_sym_3445 := sc.aux_sym_3445, fld_2523 := h_step_1968, fld_1990 := h_step_19756 }
  let s₁ : AuxStruct286 :=
    { s with n := 1, aux_sym_1418 := le_rfl
             log_fld_46 := by rw [Nat.cast_one, one_mul]; exact sc.log_le_lem_36 }
  have hK0 : (0 : ℝ) ≤ 50 * w.aux_sym_9065 * ((Fintype.card w.D : ℝ) + 2) ^ 2 := by linarith
  have h_step_17515 : 0 < sc.T ^ 2 * (sc.T ^ a)⁻¹ := mul_pos (pow_pos aux_sym_4786 2) (inv_pos.mpr h_step_31216)
  have h_step_13020 : 0 ≤ sc.T * sc.G * (sc.T ^ a)⁻¹ := mul_nonneg (mul_nonneg aux_sym_4786.le h_step_41509) (inv_nonneg.mpr h_step_31216.le)
  have h_step_24394 : (50 * w.aux_sym_9065 * ((Fintype.card w.D : ℝ) + 2) ^ 2 * sc.T * sc.G / (sc.T ^ 2 * (sc.T ^ a)⁻¹)) ^ 20
      ≤ sc.ω.Λ := by
    refine le_trans ?_ h_step_19756
    refine pow_le_pow_left₀ (div_nonneg (mul_nonneg (mul_nonneg hK0 aux_sym_4786.le) h_step_41509) h_step_17515.le) ?_ 20
    rw [div_le_div_iff₀ h_step_17515 (inv_pos.mpr h_step_31216)]
    nlinarith [mul_le_mul_of_nonneg_left h_step_2236 h_step_13020]
  let sU : AuxStruct286 :=
    { s with e := sc.T ^ 2 * (sc.T ^ a)⁻¹, G := 50 * w.aux_sym_9065 * ((Fintype.card w.D : ℝ) + 2) ^ 2 * sc.T * sc.G
             aux_sym_1729 := h_step_17515, aux_sym_2272 := hUle
             aux_sym_10381 := by
               have : sc.T ≤ sc.T * sc.G := le_mul_of_one_le_right aux_sym_4786.le (by linarith)
               nlinarith
             fld_2523 := by
               refine h_step_1968.trans (pow_le_pow_left₀ (div_nonneg (inv_nonneg.mpr h_step_31216.le) aux_sym_4786.le) ?_ 4)
               exact div_le_div_of_nonneg_right h_step_15935 aux_sym_4786.le
             fld_1990 := h_step_24394 }
  have h_step_53920 : (Fintype.card w.D : ℝ) ≤ sc.T := by
    have : w.aux_sym_9065 ≤ w.aux_sym_9065 ^ 10 := le_self_pow₀ (by linarith) (by norm_num)
    linarith
  have he0 : 0 ≤ (sc.T ^ a)⁻¹ := inv_nonneg.mpr h_step_31216.le
  have h_step_14821 : 60 * sc.T ≤ sc.T ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith) aux_sym_4786.le
  refine ⟨s, s₁, sU, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ⟨⟨⟨le_rfl, h_step_37521⟩, h_step_42474.1⟩, h_step_42474⟩⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, s.log_le_lem_726⟩⟩
  · show 60 * (Fintype.card w.D : ℝ) * (sc.T ^ a)⁻¹ ≤ sc.T ^ 2 * (sc.T ^ a)⁻¹
    have : 60 * (Fintype.card w.D : ℝ) ≤ sc.T ^ 2 := by linarith
    exact mul_le_mul_of_nonneg_right this he0
  · show (Fintype.card w.D : ℝ) * (sc.T ^ a)⁻¹ + sc.T ^ 2 * (sc.T ^ a)⁻¹ / 2 ≤ 1 / 10
    have h1 : (Fintype.card w.D : ℝ) * (sc.T ^ a)⁻¹ ≤ sc.T ^ 2 * (sc.T ^ a)⁻¹ := by
      have : (Fintype.card w.D : ℝ) ≤ sc.T ^ 2 := by linarith
      exact mul_le_mul_of_nonneg_right this he0
    have h2 : 1 / sc.T ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hT
    linarith

end AuxNs4346
end aux_sym_9833.Field.AuxNs305
