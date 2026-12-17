module

public import Proofs.Measure.MeasureGaloisNumberFieldExists18
public import Proofs.Measure.MeasureGaloisNumberFieldLe169
public import Proofs.ZMod.ZmodFinsetCardLe9

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.MeasureGaloisNs168
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_10207.AuxNs3964

variable {D : Type} [Fintype D] [DecidableEq D]

def zmodDef_234 (q s : ℕ) : aux_sym_8728 D q × aux_sym_8728 D s ≃ aux_sym_8728 D q × aux_sym_8728 D s where
  toFun p := (fun j => p.1 j - (((p.2 j).val : ℕ) : ZMod q), p.2)
  invFun p := (fun j => p.1 j + (((p.2 j).val : ℕ) : ZMod q), p.2)
  left_inv p := by ext j <;> simp
  right_inv p := by ext j <;> simp

theorem aux_lem_4598 {q s : ℕ} [NeZero q] [NeZero s] {X : aux_sym_1797 → aux_sym_8728 D q} {Y : aux_sym_1797 → aux_sym_8728 D s}
    (h : AuxNs2909 (aux_sym_352 X Y)) : AuxNs2909 (fun ω j => X ω j - (((Y ω j).val : ℕ) : ZMod q)) := by
  have h2 := aux_lem_17925 h (zmodDef_234 q s)
  exact aux_sym_9113 (E' := fun ω => Y ω) h2

omit [DecidableEq D] in
theorem aux_eq_lem_7930 {O : Type} [CommRing O] (bs : Module.Basis D ℤ O) {s : ℕ} (x : aux_sym_8728 D s) (j : D) :
    bs.repr (aux_sym_9833.Field.aux_sym_1850 bs x) j = ((x j).val : ℤ) := by
  unfold aux_sym_9833.Field.aux_sym_1850
  rw [Module.Basis.repr_sum_self]

omit [DecidableEq D] in
theorem zmod_eq_lem_225 {O : Type} [CommRing O] (bs : Module.Basis D ℤ O) {q s : ℕ} (x : aux_sym_8728 D q) (d : aux_sym_8728 D s) :
    (fun j => x j - (((d j).val : ℕ) : ZMod q)) = auxDef_3892 bs x (-(aux_sym_9833.Field.aux_sym_1850 bs d)) := by
  funext j
  simp [auxDef_3892, zmodDef_268, aux_eq_lem_7930, sub_eq_add_neg]

theorem aux_le_lem_5933 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (E : AuxNs3964 L) {m r q : ℕ}
    (hS : E.AuxNs421 m r q) (hc : 1 ≤ E.aux_sym_2847) (hZT : E.Z ≤ E.sc.T) :
    (Fintype.card E.w.D : ℝ) * ((E.P ^ r : ℕ) : ℝ) / q ≤ E.sc.τ / 8 := by
  obtain ⟨⟨⟨-, h_step_37521⟩, h_step_36235⟩, -⟩ := E.aux_sym_7415
  obtain ⟨-, -, h_step_49283, h_step_38957, -⟩ := h_step_36235
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.aux_sym_5686
  have aux_sym_9572 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) hT
  have h1 : E.sc.T ≤ E.g.β := le_trans (le_self_pow₀ aux_sym_9572 (by omega)) h_step_49283
  have h_step_45916 : 0 < E.g.β := by linarith
  have h_step_45884 : 1 ≤ E.g.β * E.sc.T := by nlinarith
  have h2 : E.g.β * E.sc.T ≤ E.sc.lo := le_trans (le_self_pow₀ h_step_45884 (by omega)) h_step_38957
  have h3 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    have := E.fld_1571
    simpa [AuxNs3964.Υ, AuxNs3964.P] using this
  have h_step_15745 : 0 < (E.Υ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hP2 : 2 ≤ E.P := le_trans (by norm_num) E.aux_sym_10850
  have hD : (Fintype.card E.w.D : ℝ) ≤ E.Z := by
    have aux_sym_5406 := E.pow_le
    have : (Fintype.card E.w.D : ℝ) ≤ ((E.P : ℕ) : ℝ) ^ Fintype.card E.w.D := by
      have h := Nat.lt_pow_self (n := Fintype.card E.w.D) (by omega : 1 < E.P)
      exact_mod_cast h.le
    exact le_trans this (by simpa [AuxNs3964.P] using aux_sym_5406)
  have hq : ((E.P ^ r : ℕ) : ℝ) * (E.Υ : ℝ) ^ 2 ≤ q := by exact_mod_cast hS.2.1
  have h_step_50477 : 0 < ((E.P ^ r : ℕ) : ℝ) := by
    have : 0 < E.P ^ r := pow_pos (by omega) r
    exact_mod_cast this
  have h_step_31128 : 0 ≤ E.sc.τ := E.sc.aux_sym_3445.le
  have h_step_15226 : (E.g.β * E.sc.T) ^ 4 ≤ (E.Υ : ℝ) ^ 2 := by
    have ha : (E.g.β * E.sc.T) ^ 2 ≤ E.sc.lo ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
    calc (E.g.β * E.sc.T) ^ 4 = ((E.g.β * E.sc.T) ^ 2) ^ 2 := by ring
      _ ≤ (E.sc.lo ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) ha 2
      _ ≤ (E.Υ : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h3 2
  have aux_sym_6640 : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 4 ≤ E.sc.τ * (E.Υ : ℝ) ^ 2 :=
    mul_le_mul h_step_37521 h_step_15226 (by positivity) h_step_31128
  have aux_sym_969 : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 4 = E.g.β ^ 3 * E.sc.T ^ 4 := by
    field_simp
  have aux_sym_9068 : E.sc.T ^ 3 * E.sc.T ^ 4 ≤ E.g.β ^ 3 * E.sc.T ^ 4 := by
    have := pow_le_pow_left₀ (by positivity) h1 3
    nlinarith [pow_pos (by positivity : (0:ℝ) < E.sc.T) 4]
  have h_step_54209 : 8 * E.sc.T ≤ E.sc.T ^ 3 * E.sc.T ^ 4 := by
    have aux_sym_10106 : (8 : ℝ) ≤ E.sc.T ^ 6 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT 6)
    nlinarith
  have key : (Fintype.card E.w.D : ℝ) * 8 ≤ E.sc.τ * (E.Υ : ℝ) ^ 2 := by linarith
  calc (Fintype.card E.w.D : ℝ) * ((E.P ^ r : ℕ) : ℝ) / q
      ≤ (Fintype.card E.w.D : ℝ) * ((E.P ^ r : ℕ) : ℝ) / (((E.P ^ r : ℕ) : ℝ) * (E.Υ : ℝ) ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hq
    _ = (Fintype.card E.w.D : ℝ) / (E.Υ : ℝ) ^ 2 := by field_simp
    _ ≤ E.sc.τ / 8 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        exact key

end aux_sym_10207.AuxNs3964.MeasureGaloisNs168

end
