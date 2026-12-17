module

public import Proofs.General.AuxDefs12

@[expose] public section

namespace aux_sym_4249.AuxNs385.Choice
open AuxNs376 aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Fintype (card)

variable {k : aux_sym_584} {aux_sym_9236 : AuxStruct72} {P : aux_sym_25} {g : AuxStruct282} (h : Choice k aux_sym_9236 P g)
include h

theorem small {x : ℕ} (hx : x ≤ g.μ) : aux_sym_10408 x g.ν := h.aux_sym_9569.μ.aux_sym_224 hx

structure aux_sym_270 (k : aux_sym_584) (aux_sym_9236 : AuxStruct72) (P : aux_sym_25) (g : AuxStruct282) : Prop where
  a : aux_sym_10408 k.a g.ν
  e : aux_sym_10408 k.e g.ν
  K : aux_sym_10408 k.K g.ν
  n₀ : aux_sym_10408 k.n₀ g.ν
  cp : aux_sym_10408 k.cp g.ν
  x : aux_sym_10408 aux_sym_9236.x g.ν
  C : aux_sym_10408 aux_sym_9236.C g.ν
  C₂ : aux_sym_10408 aux_sym_9236.C₂ g.ν
  C₃ : aux_sym_10408 aux_sym_9236.C₃ g.ν
  n₄ : aux_sym_10408 aux_sym_9236.n₀ g.ν
  β : aux_sym_10408 aux_sym_9236.β g.ν
  aux_sym_2985 : aux_sym_10408 aux_sym_9236.K g.ν
  ζ : aux_sym_10408 g.ζ g.ν
  τ : aux_sym_10408 g.τ g.ν
  I₁ : aux_sym_10408 P.I₁ g.ν
  I₂ : aux_sym_10408 P.I₂ g.ν
  l : aux_sym_10408 P.l g.ν
  l₂ : aux_sym_10408 P.l₂ g.ν
  fld_1238 : aux_sym_10408 P.fld_1238 g.ν
  q₁ : aux_sym_10408 P.q₁ g.ν
  d : aux_sym_10408 P.d g.ν
  Λ : aux_sym_10408 P.Λ g.ν

theorem aux_lem_33320 : aux_sym_270 k aux_sym_9236 P g := by
  have := h.sc.aux_sym_3465
  constructor <;> exact h.small (by aux_lem_6949 h)

macro "w516837 " h:ident : tactic => `(tactic| (cases Choice.aux_sym_9569 $h; cases Choice.aux_lem_33320 $h))

theorem aux_lem_30924 : aux_sym_9554 k.K 0 := h.K
theorem aux_lem_2742 : aux_sym_10408 P.T (g.τ + 16) := by
  refine aux_sym_10408.aux_sym_224 (y := 16 * P.aux_sym_2730) ?_ (by aux_lem_6949 h)
  h_step_29148 h
  aux_mem_lem_312 h
theorem aux_lem_3283 : aux_sym_9554 P.T g.τ := by
  exact h.aux_sym_9569.aux_sym_2730.lo.aux_sym_224 (by aux_lem_6949 h)
theorem aux_lem_16548 : aux_sym_10408 (P.T + P.T + P.T) (2 * g.τ) := by
  have := h.aux_lem_2742
  h_step_29148 h
  aux_mem_lem_312 h
theorem log_le_lem_359 : Nat.log 2 P.T + 2 ≤ g.μ := by
  have := h.aux_lem_2742.aux_sym_1586
  aux_lem_6949 h
theorem log_lem_30 : aux_sym_10408 (Nat.log 2 P.T + 2) g.ν := h.small h.log_le_lem_359
theorem aux_lem_14008 : aux_sym_10408 P.AuxNs34 g.ν := h.log_lem_30.aux_sym_224 (Nat.le_succ _)
theorem aux_lem_15206 : aux_sym_10408 P.H P.b := h.aux_sym_9569.H.up.aux_sym_224 (Nat.le_succ _)
theorem aux_lem_17378 : aux_sym_10408 P.h (g.Ω + P.T + 22 * g.ζ + 1) := by
  h_step_29148 h
  rw [h.h]
  aux_mem_lem_312 h
theorem aux_lem_19837 : aux_sym_10408 (P.α k) (12 * g.A₁ + 10 * g.ζ + 2 * g.ν) := by
  h_step_29148 h
  aux_mem_lem_312 h
theorem aux_lem_23066 : aux_sym_10408 P.fld_2379 g.α₀ := by
  have := h.aux_lem_19837
  rw [h.lin.fld_2379]
  h_step_29148 h
  aux_mem_lem_312 h
theorem aux_lem_14234 : aux_sym_10408 (aux_sym_6360 (2 ^ (P.l + 1))) (3 * g.ν) := (aux_sym_10408.aux_lem_16339 _).aux_sym_6360 (h.small (by aux_lem_6949 h))
theorem aux_lem_13812 : aux_sym_10408 (aux_sym_6360 (2 ^ P.l₂)) (3 * g.ν) := (aux_sym_10408.aux_lem_16339 _).aux_sym_6360 (h.small (by aux_lem_6949 h))

macro "w762981 " h:ident : tactic => `(tactic|
  (h_step_29148 $h
   have := Choice.aux_lem_30924 $h; have := Choice.aux_lem_2742 $h; have := Choice.aux_lem_3283 $h; have := Choice.log_lem_30 $h
   have := Choice.aux_lem_14008 $h; have := Choice.aux_lem_15206 $h; have := Choice.aux_lem_17378 $h; have := Choice.aux_lem_19837 $h
   have := Choice.aux_lem_23066 $h; have := Choice.aux_lem_14234 $h; have := Choice.aux_lem_13812 $h))

omit h in
theorem card_eq_lem_141 (n : ℕ) : card (zmodDef n) = 2 ^ n := by simp

theorem card_lem_136 : aux_sym_10408 (card (P.auxDef_13422 k)) (g.A₁ + 3 * g.ν) := by
  rw [card_eq_lem_138 le_rfl]
  h_step_43055 h
  aux_mem_lem_312 h
theorem card_lem_66 : aux_sym_10408 (card (P.auxDef_3278 k)) (2 * g.A₁ + g.Γ + 7 * g.ν) := by
  refine aux_sym_10408.aux_sym_224 ?_ (card_le_lem_50 le_rfl)
  h_step_43055 h
  aux_mem_lem_312 h
theorem card_lem_43 : aux_sym_10408 (card (P.auxDef_4035 k)) (g.A₁ + (P.l + 1) + 4 * g.ν) := by
  have := h.card_lem_136
  have := h.card_lem_66
  rw [Fintype.card_sum, Fintype.card_prod (P.auxDef_13422 k), card_eq_lem_141]
  h_step_43055 h
  aux_mem_lem_312 h
omit h in
theorem card_lem_148 : aux_sym_9554 (card (P.auxDef_4035 k)) (P.l + 1) := by
  rw [Fintype.card_sum, Fintype.card_prod (P.auxDef_13422 k), card_eq_lem_141, card_eq_lem_138 le_rfl]
  exact (Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_add_left ..)
theorem card_lem_85 : aux_sym_10408 (card (P.auxDef_9171 k)) (g.A₂ + P.l₂ + 4 * g.ν) := by
  rw [Fintype.card_sum, Fintype.card_prod (auxDef_3888 _ _), card_eq_lem_141, card_eq_lem_138 le_rfl]
  refine aux_sym_10408.aux_sym_224 ?_ (Nat.add_le_add_right (card_le_lem_50 le_rfl) _)
  h_step_43055 h
  aux_mem_lem_312 h
theorem card_lem_13 : AuxNs2362 (card P.aux_sym_5425) (g.w₀ + P.T₂ + P.l₂) := by
  rw [Fintype.card_prod, card_eq_lem_141, Fintype.card_fin, h.aux_sym_9569.W₀, ← pow_add, add_assoc]
  rfl

end aux_sym_4249.AuxNs385.Choice
