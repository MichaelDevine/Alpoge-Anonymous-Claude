module
public import Proofs.General.Card30

@[expose] public section

namespace aux_sym_4249.AuxNs385.Choice
open AuxNs376 aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Fintype (card)

variable {k : aux_sym_584} {aux_sym_9236 : AuxStruct72} {P : aux_sym_25} {g : AuxStruct282} (h : Choice k aux_sym_9236 P g)
include h

theorem aux_sym_9003 : 1 ≤ P.I₁ := by
  aux_lem_6949 h
theorem aux_sym_6212 : 0 + 3 ≤ 2 ^ P.I₁ := by
  h_step_22165 h; aux_sym_5804 h
theorem aux_sym_2337 : 1 ≤ P.Co := by
  exact h.aux_sym_9569.Co.lo.aux_sym_233
theorem aux_sym_4882 : k.K * P.Co ≤ P.aux_sym_8608 := by
  h_step_22165 h; aux_sym_5804 h
theorem aux_sym_2799 : k.n₀ * (P.Co + P.aux_sym_8608) ^ 3 ≤ P.no := by
  h_step_22165 h; aux_sym_5804 h
theorem aux_sym_10425 : P.no ∣ 2 ^ (P.l + 1) := by
  rw [show P.no = _ from h.aux_sym_9569.no]; exact pow_dvd_pow 2 (by aux_lem_6949 h)
theorem aux_sym_6012 : k.K * P.no ≤ 2 ^ (P.l + 1) := by
  h_step_22165 h; aux_sym_5804 h
theorem aux_sym_7354 : k.K * (P.Co + P.aux_sym_8608) * P.no ≤ P.D₁ := by
  h_step_22165 h; aux_sym_5804 h
theorem aux_sym_8881 : 1 ≤ P.γ₁ := by
  exact h.aux_sym_9569.γ₁.lo.aux_sym_233
theorem aux_sym_4072 : P.γ₁ ≤ 2 ^ P.I₁ := by
  h_step_22165 h; aux_sym_5804 h
theorem aux_sym_10748 : 6561 + k.a * P.I₁ < 2 ^ P.fld_1238 := by
  h_step_22165 h; aux_sym_5804 h
theorem aux_sym_9421 : 2 ^ (k.a * P.I₁ + 1) * P.γ₁ ≤ 2 ^ (P.l + 1) := by
  h_step_22165 h; aux_sym_5804 h
theorem aux_sym_10586 : 6561 + k.a * P.I₁ + P.fld_1238 ≤ P.q₁ := by
  aux_lem_6949 h
theorem aux_sym_5087 : 0 + k.a + 1000 ≤ P.q₁ := by
  have := h.sc.aux_sym_3465; aux_lem_6949 h
theorem aux_sym_1593 : P.l + 1 ≤ P.q₁ := by
  aux_lem_6949 h
theorem aux_sym_10900 : 2 ^ (P.l + 1) * ((P.H + 1) * P.π + P.aux_sym_4055) ≤ P.y := by
  h_step_22165 h; aux_sym_5804 h
theorem aux_sym_10851 : (0 + 3) ^ 2 * P.y * 2 ^ (k.a * P.I₁) ≤ 2 ^ P.T' := by
  h_step_22165 h; aux_sym_5804 h
theorem aux_sym_8749 : 2 ^ (k.a * P.I₁) * P.σ₁ ≤ P.n₁ := by
  h_step_22165 h; aux_sym_5804 h
theorem aux_sym_1550 :
    P.c₁ + 1 * (2 ^ (k.a * P.I₁) * P.n₁) * (4 * (k.K * 2 ^ (P.l + 1) * aux_sym_6360 (2 ^ (P.l + 1))) + 3) + P.s ≤ P.fld_2249 := by
  h_step_22165 h; aux_sym_5804 h
theorem aux_sym_9321 : (auxDef_12428 k.K P.Co P.aux_sym_8608 (P.l + 1)).AuxNs1035 P.fld_2249 (1 * (2 ^ (k.a * P.I₁) * P.n₁)) P.σ₁ := by
  have hK := h.K
  have e₁ : aux_sym_9554 (P.Co * 2 ^ (P.l + 1) / k.K) (2 * g.A₁ + 2 * g.ζ + (P.l + 1) - g.ν) :=
    aux_sym_9554.aux_decl_448 (aux_sym_9554.mul h.aux_sym_9569.Co.lo (aux_sym_9554.aux_lem_16339 _)) h.aux_lem_33320.K (by omega) (by aux_lem_6949 h)
  have e₂ : aux_sym_9554 (P.aux_sym_8608 * 2 ^ (P.l + 1) / k.K) (4 * g.A₁ + 3 * g.ζ + (P.l + 1) - g.ν) :=
    aux_sym_9554.aux_decl_448 (aux_sym_9554.mul h.aux_sym_9569.aux_sym_8608.lo (aux_sym_9554.aux_lem_16339 _)) h.aux_lem_33320.K (by omega) (by aux_lem_6949 h)
  simp only [AuxNs841.AuxNs1035, auxDef_12428]
  constructor <;> (h_step_22165 h; aux_sym_5804 h)
theorem aux_sym_8369 : 2 * (k.a * (P.I₁ + 2) * P.n₁ + P.γ₁ * (2 ^ (P.l + 1) * ((P.H + 1) * P.π + P.aux_sym_4055) * 2 ^ P.T')) ≤
    2 ^ P.T * ((P.H + 1) * card P.aux_sym_5425) * (2 ^ (k.a * P.I₁ + 1) * P.γ₁) := by
  h_step_22165 h; aux_sym_5804 h
theorem aux_sym_2778 : 1 ≤ P.y := by
  exact h.aux_sym_9569.y.lo.aux_sym_233
theorem aux_sym_1531 : 0 < P.D₁ := by
  exact h.aux_sym_9569.D₁.lo.aux_sym_233
theorem AuxNs280 : P.D₁ ≤ P.D := by
  h_step_22165 h; aux_sym_5804 h
theorem aux_le_lem_119 : P.h ≤ P.fld_2249 := by
  h_step_22165 h; aux_sym_5804 h
theorem aux_decl_241 : P.fld_2249 ≤ P.fld_1787 := by
  h_step_22165 h; aux_sym_5804 h

theorem aux_decl_269 : 0 < P.q := by
  exact h.aux_sym_9569.q.lo.aux_sym_233
theorem aux_sym_1247 : P.q * (P.H + 1) * 2 ^ (P.T / 2 + 3) ≤ (P.H + 1) * P.π := by
  h_step_22165 h; aux_sym_5804 h
theorem aux_sym_2187 : (P.H + 1) * P.π + P.aux_sym_9152 * 2 + P.aux_sym_4055 ≤ 2 ^ P.T := by
  h_step_22165 h; aux_sym_5804 h
theorem aux_sym_3490 : k.cp * (Nat.log 2 P.q + 1) * (P.H + 1) * ((P.H + 1) * P.π) ≤ P.q * P.aux_sym_4644 := by
  have hq : aux_sym_10408 (Nat.log 2 P.q + 1) g.ν := h.small (by have := h.aux_sym_9569.q.up.aux_sym_1586; aux_lem_6949 h)
  h_step_22165 h; aux_sym_5804 h
theorem aux_sym_10256 : P.aux_sym_4644 ≤ (P.H + 1) * P.π := by
  h_step_22165 h; aux_sym_5804 h
theorem aux_sym_6523 : P.H + 1 ≤ 2 ^ P.b := by
  h_step_22165 h; aux_sym_5804 h
theorem aux_sym_2344 : P.b ≤ P.T := by
  aux_lem_6949 h
theorem aux_sym_8380 : 10 ^ 8 ≤ P.T := by
  h_step_22165 h; aux_sym_5804 h
theorem aux_sym_8407 : 2 ^ (k.a * P.I₁) * P.n₁ ≤ P.k₀ * 2 ^ P.T := by
  h_step_22165 h; aux_sym_5804 h
theorem aux_sym_6691 : k.a * P.n₁ ≤ 2 ^ P.I₁ * (P.aux_sym_9152 * 2 ^ P.T) := by
  h_step_22165 h; aux_sym_5804 h
theorem aux_sym_5404 : card (P.auxDef_13422 k) ≤ 2 ^ P.T := by
  h_step_22165 h; aux_sym_5804 h
theorem aux_sym_9087 : (P.k₀ + k.e * P.I₁ + P.aux_sym_9152 + P.aux_sym_4055 + (P.H + 1) * (P.π + card P.aux_sym_5425 *
      (2 ^ (k.a * P.I₁ + 1) + card (P.auxDef_3278 k) + card (P.auxDef_13422 k)) + 1)) *
      (10 ^ 5 + 4 * 2 ^ (k.a * P.I₁ + 1) * P.γ₁ + P.fld_1238 +
        (0 + k.a + 1) * (P.l + 1 + (k.a * P.I₁ + 1)) + 10 * P.T) ^ 1030 ≤ P.aux_sym_10735 := by
  h_step_22165 h; aux_sym_5804 h
theorem aux_sym_7089 : P.aux_sym_10735 ≤ 2 ^ P.T := by
  h_step_22165 h; aux_sym_5804 h

end aux_sym_4249.AuxNs385.Choice
