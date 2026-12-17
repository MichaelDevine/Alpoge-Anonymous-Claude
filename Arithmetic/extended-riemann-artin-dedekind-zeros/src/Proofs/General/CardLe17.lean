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

theorem aux_sym_7635 : 1 ≤ P.I₂ := by
  aux_lem_6949 h
theorem aux_sym_4725 : P.α k + 3 ≤ 2 ^ P.I₂ := by
  h_step_43055 h; aux_sym_5804 h
theorem aux_sym_5959 : 1 ≤ P.aux_sym_1212 := by
  exact (Choice.aux_sym_9569 h).aux_sym_1212.lo.aux_sym_233
theorem aux_sym_6145 : k.K * P.aux_sym_1212 ≤ P.fld_1923 := by
  h_step_43055 h; aux_sym_5804 h
theorem aux_sym_8537 : k.n₀ * (P.aux_sym_1212 + P.fld_1923) ^ 3 ≤ P.aux_sym_7974 := by
  h_step_43055 h; aux_sym_5804 h
theorem aux_sym_9517 : P.aux_sym_7974 ∣ 2 ^ P.l₂ := by
  rw [(Choice.aux_sym_9569 h).aux_sym_7974]; exact Nat.pow_dvd_pow 2 (by aux_lem_6949 h)
theorem aux_sym_8646 : k.K * P.aux_sym_7974 ≤ 2 ^ P.l₂ := by
  h_step_43055 h; aux_sym_5804 h
theorem aux_sym_8364 : k.K * (P.aux_sym_1212 + P.fld_1923) * P.aux_sym_7974 ≤ P.D₁ := by
  h_step_43055 h; aux_sym_5804 h
theorem aux_sym_3762 : 1 ≤ P.γ₂ := by
  exact (Choice.aux_sym_9569 h).γ₂.lo.aux_sym_233
theorem aux_sym_9909 : P.γ₂ ≤ 2 ^ P.I₂ := by
  exact (Choice.aux_sym_9569 h).γ₂.up
theorem aux_sym_2429 : 6561 + 2 * (k.e * P.I₁) * (4 * 4 ^ P.α k) + k.a * P.I₂ < 2 ^ P.fld_2379 := by
  rw [(Choice.lin h).fld_2379]; h_step_43055 h; aux_sym_5804 h
theorem aux_sym_8488 : 1 ≤ P.y₂ k := by
  exact (Choice.aux_lem_12655 h).aux_sym_233
theorem aux_sym_5669 : card (P.auxDef_4035 k) ≤ P.y₂ k := by
  h_step_22165 h; aux_sym_5804 h
theorem aux_sym_4275 : (P.α k + 3) ^ 2 * P.y₂ k * 2 ^ (k.a * P.I₂) ≤ 2 ^ P.T₂ := by
  h_step_22165 h; aux_sym_5804 h
theorem aux_sym_908 : 2 ^ (k.a * P.I₂) * P.σ₃ ≤ P.n₂ k := by
  h_step_22165 h; aux_sym_5804 h
theorem aux_sym_10143 : P.c₂ + P.W₀ * 2 ^ P.T * P.auxDef_13605 k * (4 * (k.K * 2 ^ P.l₂ * aux_sym_6360 (2 ^ P.l₂)) + 3) + P.s ≤ P.fld_1787 := by
  h_step_22165 h; aux_sym_5804 h
theorem aux_sym_2175 : (auxDef_12428 k.K P.aux_sym_1212 P.fld_1923 P.l₂).AuxNs1035 P.fld_1787 (P.W₀ * 2 ^ P.T * P.auxDef_13605 k) P.σ₂ := by
  have hK := (Choice.K h); h_step_22165 h
  have hC : aux_sym_9554 (P.aux_sym_1212 * 2 ^ P.l₂ / k.K) (3 * g.A₂ + 2 * P.I₂ + 3 * g.ζ + P.l₂ - g.ν) :=
    aux_sym_9554.aux_decl_448 (aux_sym_9554.mul (AuxNs2362.lo ‹_›) (aux_sym_9554.aux_lem_16339 _)) ‹aux_sym_10408 k.K g.ν› (by omega) (by clear * - h; aux_lem_6949 h)
  have hC' : aux_sym_9554 (P.fld_1923 * 2 ^ P.l₂ / k.K) (6 * g.A₂ + 4 * P.I₂ + 5 * g.ζ + P.l₂ - g.ν) :=
    aux_sym_9554.aux_decl_448 (aux_sym_9554.mul (AuxNs2362.lo ‹_›) (aux_sym_9554.aux_lem_16339 _)) ‹aux_sym_10408 k.K g.ν› (by omega) (by clear * - h; aux_lem_6949 h)
  dsimp only [AuxNs841.AuxNs1035, auxDef_12428]
  exact ⟨by aux_sym_5804 h, by aux_sym_5804 h⟩
theorem aux_sym_679 :
    2 * (k.a * (P.I₂ + 2) * P.n₂ k + P.γ₂ * (card (P.auxDef_4035 k) * 2 ^ P.T₂)) ≤ P.fld_2833 * (2 ^ (k.a * P.I₂ + 1) * P.γ₂) := by
  h_step_22165 h; aux_sym_5804 h
theorem aux_sym_8011 : 16 * k.a * 2 ^ (k.a * P.I₂) * P.n₂ k ≤ P.fld_2287 * 2 ^ (k.a * P.I₂ + 1) := by
  h_step_22165 h; aux_sym_5804 h
theorem aux_sym_8674 : ∀ b, 2 * (P.aux_sym_8227 b * (2 ^ (k.a * P.I₂ + 1) + card (P.auxDef_9171 k)) + P.aux_sym_5634 k + 1) ≤ 2 ^ P.Λ := by
  h_step_22165 h; intro b; cases b <;> simp only [aux_sym_25.aux_sym_8227, cond] <;> aux_sym_5804 h
theorem aux_sym_9829 : P.auxDef_13605 k < 2 ^ P.Λ := by
  h_step_22165 h; aux_sym_5804 h
theorem aux_sym_3625 : P.q₂ k ≤ 2 ^ P.Λ := by
  h_step_22165 h; aux_sym_5804 h
theorem aux_sym_4710 : 2 * (k.e * P.I₂) * P.σ₂ ≤ P.σ₃ * (P.aux_sym_1473 * 2 ^ P.T) := by
  h_step_22165 h; aux_sym_5804 h
theorem aux_sym_7571 : (P.W₀ + P.aux_sym_1473 + 1) * P.T ^ 5 ≤ P.x₂ := by
  h_step_22165 h; aux_sym_5804 h
theorem aux_sym_1151 : P.x₂ ≤ 2 ^ P.T := by
  h_step_22165 h; aux_sym_5804 h
theorem aux_sym_10367 : P.W₀ * P.auxDef_13605 k ≤ 2 ^ P.T := by
  h_step_22165 h; aux_sym_5804 h
theorem aux_sym_6715 : P.c + P.aux_sym_8367 k * 2 ^ P.T ≤ P.c₂ := by
  h_step_22165 h; aux_sym_5804 h

theorem aux_decl_247 : P.D₁ * P.auxDef_4821 k + P.auxDef_4821 k < 2 ^ P.d := by
  h_step_22165 h; aux_sym_5804 h
theorem aux_decl_328 : 2 ^ P.d ≤ P.D := by
  exact (Choice.aux_sym_9569 h).D.lo
theorem aux_lem_570 : card (P.auxDef_9171 k) + (P.aux_sym_10537 k + 1) * (P.d + 1) + 3 ≤ P.aux_sym_2730 := by
  h_step_22165 h; have := Choice.aux_lem_5385 h; aux_sym_5804 h
theorem aux_sym_5663 : 2 * P.aux_sym_1169 ≤ P.W₃ * 2 ^ (2 * P.aux_sym_2730) := by
  h_step_22165 h; have := Choice.aux_lem_884 h
  apply aux_sym_8340 (by h_step_34157) (by h_step_48732)
  clear * - h; have := (Choice.sc h).w₃; aux_lem_6949 h
theorem aux_sym_6133 : P.c + (P.aux_sym_8367 k + (P.p₂ k).S) * 2 ^ P.T + 2 * (P.aux_sym_1169 * P.aux_sym_2730 + 1) * 2 ^ P.T + P.s ≤ P.fld_1787 := by
  h_step_22165 h; have := Choice.aux_lem_26648 h; aux_sym_5804 h

end aux_sym_4249.AuxNs385.Choice
