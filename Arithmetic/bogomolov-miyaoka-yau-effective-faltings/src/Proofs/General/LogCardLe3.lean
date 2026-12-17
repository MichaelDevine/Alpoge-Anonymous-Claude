module

public import Proofs.General.Card5

@[expose] public section

namespace aux_sym_4249.AuxNs385.Choice
open AuxNs376 aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Fintype (card)

variable {k : aux_sym_584} {aux_sym_9236 : AuxStruct72} {P : aux_sym_25} {g : AuxStruct282} (h : Choice k aux_sym_9236 P g)
include h

theorem aux_lem_429 : 1 ≤ P.C₀ := h.aux_sym_9569.C₀.lo.aux_sym_233
theorem aux_sym_9368 : 32 * (aux_sym_9236.x + 1 + 1) * (P.C₀ + aux_sym_9236.β) ≤ P.C₀' := by
  h_step_22165 h
  aux_sym_5804 h
theorem aux_sym_9616 : aux_sym_9236.n₀ * (P.C₀ + P.C₀') ^ 3 ≤ P.n := by
  h_step_22165 h
  aux_sym_5804 h
theorem aux_sym_647 : P.Δ ≤ P.v₀ * 2 ^ P.T := by
  h_step_22165 h
  aux_sym_5804 h
theorem aux_sym_3929 : 0 < P.n := h.aux_sym_9569.n.lo.aux_sym_233
theorem aux_sym_3541 : P.n ≤ P.T := by
  h_step_22165 h
  aux_sym_5804 h
theorem aux_sym_3114 : 256 * aux_sym_9236.C * P.h ≤ P.C₀ * P.v₀ * 2 ^ P.T := by
  h_step_22165 h
  aux_sym_5804 h
theorem aux_sym_8301 : 512 * aux_sym_9236.C ^ 2 ≤ P.C₀ := by
  h_step_22165 h
  aux_sym_5804 h
theorem aux_sym_651 : 256 * aux_sym_9236.C ^ 2 * (aux_sym_9236.x + 2) * (P.C₀ + aux_sym_9236.β) ≤ P.C₀' := by
  h_step_22165 h
  aux_sym_5804 h
theorem aux_sym_6903 : (P.C₀ + P.C₀' + aux_sym_9236.β) * P.n ≤ P.D := by
  h_step_22165 h
  aux_sym_5804 h
theorem aux_sym_1278 : (P.T + P.T + P.T) ^ aux_sym_9236.C₂ ≤ 2 ^ (P.l + 1) := aux_sym_8340 (h.aux_lem_16548.pow _) (.aux_lem_16339 _) (by rw [h.lin.l]; omega)
theorem aux_sym_6117 : (card P.aux_sym_5425 * card (P.auxDef_13422 k) + (P.π + (P.aux_sym_4644 + (P.aux_sym_9152 * 2 + P.aux_sym_4055)))) * 2 ^ (P.l + 1) ≤ P.v := by
  h_step_22165 h
  aux_sym_5804 h
theorem aux_sym_6508 : 2 ^ (3 * P.T / 4 + aux_sym_9236.C₂) * 2 ^ (P.l + 1) ≤ P.v := by
  have := h.sc.aux_sym_3465
  exact aux_sym_8340 ((aux_sym_10408.aux_lem_16339 _).mul (.aux_lem_16339 _)) h.aux_sym_9569.v.lo (by aux_lem_6949 h)
theorem aux_sym_3861 : aux_sym_9236.C₂ * P.v₀ ≤ P.v := by
  h_step_22165 h
  aux_sym_5804 h
theorem aux_sym_3822 : aux_sym_9236.C₂ * P.v ≤ 2 ^ P.T := by
  h_step_22165 h
  aux_sym_5804 h
theorem aux_sym_6916 : (P.T + P.T + P.T) ^ aux_sym_9236.C₂ ≤ P.aux_sym_2424 k := aux_sym_8340 (h.aux_lem_16548.pow _) aux_lem_9277 (by rw [h.lin.l]; omega)
theorem aux_sym_7251 : (P.W₀ + P.aux_sym_1473) * P.aux_sym_2424 k ≤ P.v := by
  h_step_22165 h
  aux_sym_5804 h
theorem aux_sym_5706 : 2 ^ (3 * P.T / 4 + aux_sym_9236.C₂) * P.aux_sym_2424 k ≤ P.v := by
  have := h.sc.aux_sym_3465
  exact aux_sym_8340 ((aux_sym_10408.aux_lem_16339 _).mul h.aux_lem_31366) h.aux_sym_9569.v.lo (by aux_lem_6949 h)
theorem aux_sym_9650 : P.aux_sym_2730 ≤ P.T := by aux_lem_6949 h
theorem aux_sym_2494 : P.aux_sym_2730 ^ 2 ≤ P.z ^ aux_sym_9236.e' := aux_sym_8340 (h.aux_sym_9569.aux_sym_2730.up.pow _) (h.aux_sym_9569.z.lo.pow _) h.sc.τ
theorem aux_sym_4752 : aux_sym_9236.C₃ ≤ P.z := by
  h_step_22165 h
  aux_sym_5804 h
theorem aux_sym_7809 : (Nat.log 2 P.T + 2) ^ aux_sym_9236.C₃ ≤ P.lam := aux_sym_8340 (h.log_lem_30.pow _) h.aux_sym_9569.lam.lo h.sc.ζ
theorem aux_sym_5396 : aux_sym_9236.C₃ * (P.n + (Nat.log 2 P.T + 2) ^ 2) ≤ P.kt := by
  h_step_22165 h
  aux_sym_5804 h
theorem aux_sym_4412 : P.W₃ * 2 ^ (2 * P.aux_sym_2730) * (P.aux_sym_2730 + 1) ≤ P.v := by
  have := h.sc.w₃
  exact aux_sym_8340 ((h.aux_sym_9569.W₃.up.mul (.aux_lem_16339 _)).mul (h.aux_sym_9569.aux_sym_2730.up.add .aux_sym_62)) h.aux_sym_9569.v.lo (by aux_lem_6949 h)
theorem aux_sym_1153 : 2 ^ (P.T / 2 + 2 * P.aux_sym_2730 + P.kt) * P.T ^ aux_sym_9236.C₃ ≤ P.v := by
  have := h.sc.aux_sym_3465
  have := h.sc.kt
  exact aux_sym_8340 ((aux_sym_10408.aux_lem_16339 _).mul ((h.aux_lem_16548.aux_sym_224 (by omega)).pow _)) h.aux_sym_9569.v.lo (by aux_lem_6949 h)
theorem aux_sym_3457 : aux_sym_9236.C₃ * P.v₀ ≤ P.v := by
  h_step_22165 h
  aux_sym_5804 h
theorem aux_sym_1140 : P.z ^ 2 * P.lam * P.v ≤ 2 ^ P.T := by
  h_step_22165 h
  aux_sym_5804 h
theorem aux_sym_10319 : 2 ≤ P.aux_sym_2730 := by aux_lem_6949 h

end aux_sym_4249.AuxNs385.Choice
