module
public import Proofs.General.LogCardDefs2
import Proofs.Finset.FinsetCardProd4

@[expose] public section

namespace aux_sym_4249.AuxNs385.Choice
open AuxNs376 aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Fintype (card)

variable {k : aux_sym_584} {aux_sym_9236 : AuxStruct72} {P : aux_sym_25} {g : AuxStruct282} (h : Choice k aux_sym_9236 P g)
include h

theorem aux_lem_23871 : aux_sym_10408 P.n₁ (g.Γ + g.p + P.T + g.ν) := by
  unfold aux_sym_25.n₁; h_step_43055 h; aux_mem_lem_312 h
theorem aux_lem_15058 : aux_sym_9554 P.n₁ (g.Γ + g.p + P.T) := by
  unfold aux_sym_25.n₁; h_step_43055 h
  have : aux_sym_9554 (0 + 3) 0 := aux_sym_9554.aux_lem_583 (by omega)
  h_step_26781 h
theorem aux_lem_3840 : aux_sym_10408 (P.y₂ k) (g.A₁ + g.Γ + (P.l + 1) + 60 * g.ν) := by
  unfold aux_sym_25.y₂; h_step_43055 h; aux_mem_lem_312 h
theorem aux_lem_12655 : aux_sym_9554 (P.y₂ k) (g.A₁ + g.Γ + (P.l + 1)) := by
  unfold aux_sym_25.y₂; h_step_43055 h
  have := aux_sym_9554.aux_sym_6360 (2 ^ (P.l + 1))
  have : aux_sym_9554 (k.a * P.I₁ + 2) 0 := aux_sym_9554.aux_lem_583 (by omega)
  have : aux_sym_9554 P.q₁ 0 := aux_sym_9554.aux_lem_583 (by have := h.lin.q₁; have := h.sc.aux_sym_3465; omega)
  h_step_26781 h
theorem aux_lem_19830 : aux_sym_10408 (P.auxDef_3583 k) (g.A₁ + g.Γ + (P.l + 1) + 10 * g.ν) := by
  unfold aux_sym_25.auxDef_3583; h_step_43055 h; aux_mem_lem_312 h

theorem aux_lem_14458 : aux_sym_10408 (P.n₂ k) (g.A₁ + P.I₂ + (P.l + 1) + P.T₂) := by
  unfold aux_sym_25.n₂; h_step_43055 h; have := aux_lem_3840 h; aux_mem_lem_312 h
theorem aux_lem_4219 : aux_sym_9554 (P.n₂ k) (g.A₁ + g.Γ + (P.l + 1) + P.T₂) := by
  unfold aux_sym_25.n₂; h_step_43055 h
  have := aux_lem_12655 h
  have : aux_sym_9554 (P.α k + 3) 0 := aux_sym_9554.aux_lem_583 (by omega)
  h_step_26781 h
theorem aux_lem_26673 : aux_sym_10408 (P.auxDef_13605 k) (g.A₂ + g.A₁ + P.I₂ + (P.l + 1) + P.T₂) := by
  unfold aux_sym_25.auxDef_13605; h_step_43055 h; have := aux_lem_14458 h; aux_mem_lem_312 h
theorem aux_lem_32165 : aux_sym_10408 (P.auxDef_4821 k) (g.A₂ + P.I₂ + g.α₀ + P.l₂) := by
  unfold aux_sym_25.auxDef_4821; h_step_43055 h; aux_mem_lem_312 h
theorem aux_lem_20616 : aux_sym_10408 (P.q₂ k) (g.A₂ + P.I₂ + g.ν) := by
  unfold aux_sym_25.q₂; h_step_43055 h; aux_mem_lem_312 h
theorem aux_lem_13490 : aux_sym_10408 (P.aux_sym_5634 k) (P.T₂ + P.l₂ + g.A₁ + (P.l + 1) + 4 * g.ν) := by
  unfold aux_sym_25.aux_sym_5634; h_step_43055 h; have := card_lem_43 h; aux_mem_lem_312 h
theorem aux_lem_31366 : aux_sym_10408 (P.aux_sym_2424 k) (P.T₂ + P.l₂ + g.A₁ + (P.l + 1) + 5 * g.ν) := by
  unfold aux_sym_25.aux_sym_2424; h_step_43055 h; have := aux_lem_13490 h; have := aux_lem_26673 h; aux_mem_lem_312 h
omit h in
theorem aux_lem_9277 : aux_sym_9554 (P.aux_sym_2424 k) (P.l + 1) := by
  unfold aux_sym_25.aux_sym_2424 aux_sym_25.aux_sym_5634
  exact aux_sym_9554.aux_sym_224 (aux_sym_9554.aux_sym_224 card_lem_148 (Nat.le_mul_of_pos_left _ (by positivity))) (Nat.le_add_left _ _)
theorem aux_lem_16279 : aux_sym_10408 (aux_sym_6360 (P.aux_sym_2424 k)) (3 * g.ν) := by
  exact aux_sym_10408.aux_sym_6360 (aux_lem_31366 h) (small h (by aux_lem_6949 h))
theorem aux_lem_1801 : aux_sym_10408 (P.aux_decl_53 k false) (P.T₂ + P.l₂ + g.A₁ + (P.l + 1) + g.ζ + 12 * g.ν) := by
  simp only [aux_sym_25.aux_decl_53, aux_sym_25.aux_sym_8227, cond]; h_step_43055 h
  have := aux_lem_20616 h; have := aux_lem_26673 h; have := card_lem_85 h; have := aux_lem_13490 h
  aux_mem_lem_312 h
theorem aux_lem_17068 : aux_sym_10408 (P.aux_decl_53 k true) (P.T₂ + P.l₂ + g.A₁ + (P.l + 1) + g.A₂ + P.I₂ + g.ζ + 12 * g.ν) := by
  simp only [aux_sym_25.aux_decl_53, aux_sym_25.aux_sym_8227, cond]; h_step_43055 h
  have := aux_lem_20616 h; have := aux_lem_26673 h; have := card_lem_85 h; have := aux_lem_13490 h
  aux_mem_lem_312 h
theorem aux_lem_884 : aux_sym_10408 P.aux_sym_1169 (g.w₀ + 2 * g.A₁ + 2 * (P.l + 1) + P.I₂ + 2 * g.ζ + 1) := by
  unfold aux_sym_25.aux_sym_1169; h_step_43055 h; aux_mem_lem_312 h
theorem aux_lem_13048 : aux_sym_10408 (P.aux_sym_8367 k) (g.Ω + g.ζ + 3 * g.ν) := by
  unfold aux_sym_25.aux_sym_8367; h_step_43055 h; have := card_lem_13 h; have := card_lem_136 h; aux_mem_lem_312 h

macro "w393568 " h:ident : tactic => `(tactic|
  (h_step_43055 $h
   have := Choice.card_lem_136 $h; have := Choice.card_lem_66 $h; have := Choice.card_lem_43 $h; have := Choice.card_lem_85 $h
   have := Choice.card_lem_13 $h; have := Choice.aux_lem_23871 $h; have := Choice.aux_lem_15058 $h; have := Choice.aux_lem_3840 $h
   have := Choice.aux_lem_12655 $h; have := Choice.aux_lem_19830 $h; have := Choice.aux_lem_14458 $h; have := Choice.aux_lem_4219 $h
   have := Choice.aux_lem_26673 $h; have := Choice.aux_lem_32165 $h; have := Choice.aux_lem_20616 $h; have := Choice.aux_lem_13490 $h
   have := Choice.aux_lem_31366 $h; have := Choice.aux_lem_884 $h; have := Choice.aux_lem_13048 $h))

theorem aux_lem_27100 : aux_sym_10408 (P.p₂ k).s (g.Ω + 3 * g.ζ) := by
  simp only [aux_sym_25.p₂]; h_step_22165 h; have := aux_lem_1801 h; have := aux_lem_17068 h; aux_mem_lem_312 h
theorem aux_lem_24540 : aux_sym_10408 (P.p₂ k).α (g.w₀ + 8 * g.τ) := by
  simp only [aux_sym_25.p₂]; h_step_22165 h; aux_mem_lem_312 h
theorem aux_lem_26648 : aux_sym_10408 (P.p₂ k).S (g.Ω + 3 * g.ζ) := by
  simp only [aux_sym_25.p₂]; h_step_22165 h; aux_mem_lem_312 h
theorem aux_lem_16352 : aux_sym_10408 (P.pre k).cm (g.Ω + 4 * g.ζ) := by
  simp only [aux_sym_25.pre, aux_sym_25.p₁, aux_sym_25.p₂, aux_sym_25.p₃, AuxNs1489.aux_eq_lem_7509]; h_step_22165 h; aux_mem_lem_312 h
theorem aux_lem_33505 : aux_sym_10408 (P.pre k).s (g.Ω + 4 * g.ζ) := by
  simp only [aux_sym_25.pre, aux_sym_25.p₁, aux_sym_25.p₃, AuxNs1489.aux_eq_lem_9949]; h_step_22165 h; have := aux_lem_27100 h; aux_mem_lem_312 h
theorem aux_lem_6479 : aux_sym_10408 (P.pre k).α (g.w₀ + 9 * g.τ) := by
  simp only [aux_sym_25.pre, aux_sym_25.p₁, aux_sym_25.p₃, AuxNs1489.aux_eq_lem_12692]; h_step_22165 h; have := aux_lem_24540 h; aux_mem_lem_312 h
theorem aux_lem_29944 : aux_sym_10408 (P.pre k).S (g.Ω + 4 * g.ζ) := by
  simp only [aux_sym_25.pre, aux_sym_25.p₁, aux_sym_25.p₃, AuxNs1489.aux_eq_lem_14578]; h_step_22165 h; have := aux_lem_26648 h; aux_mem_lem_312 h

theorem aux_lem_12803 : aux_sym_10408 (P.p k aux_sym_9236).aux_sym_2 (g.ζ + g.ν) := by
  simp only [aux_sym_25.p, aux_sym_25.aux_sym_3409, aux_sym_25.aux_sym_7898, aux_sym_25.aux_sym_3044, auxDef_11363, AuxNs1489.aux_eq_lem_4027]; h_step_22165 h; aux_mem_lem_312 h
theorem aux_lem_29926 : aux_sym_10408 (P.p k aux_sym_9236).cm (g.Ω + 8 * g.ζ + 2 * g.ν) := by
  simp only [aux_sym_25.p, aux_sym_25.aux_sym_3409, aux_sym_25.aux_sym_7898, aux_sym_25.aux_sym_3044, auxDef_11363, AuxNs1489.aux_eq_lem_7509]; h_step_22165 h
  have := aux_lem_29944 h; have := aux_lem_16352 h; have := aux_lem_16279 h
  aux_mem_lem_312 h
theorem aux_lem_30773 : aux_sym_10408 (P.p k aux_sym_9236).s (g.Ω + 156 * g.ζ + 2 * g.ν) := by
  simp only [aux_sym_25.p, aux_sym_25.aux_sym_3409, aux_sym_25.aux_sym_7898, aux_sym_25.aux_sym_3044, auxDef_11363, AuxNs1489.aux_eq_lem_9949]; h_step_22165 h
  have := aux_lem_29944 h; have := aux_lem_33505 h; have := aux_lem_16279 h
  aux_mem_lem_312 h
theorem aux_lem_9569 : aux_sym_10408 (P.p k aux_sym_9236).α (g.p + 12 * g.τ) := by
  have a₁ : aux_sym_10408 (P.v / 2 ^ (P.l + 1)) (g.p + 5 * g.ζ) :=
    (h.aux_sym_9569.v.up.aux_decl_448 (aux_sym_9554.aux_lem_16339 _)).mono (by aux_lem_6949 h)
  have a₂ : aux_sym_10408 (P.v / P.aux_sym_2424 k) (g.p + 5 * g.ζ) := (h.aux_sym_9569.v.up.aux_decl_448 aux_lem_9277).mono (by aux_lem_6949 h)
  simp only [aux_sym_25.p, aux_sym_25.aux_sym_3409, aux_sym_25.aux_sym_7898, aux_sym_25.aux_sym_3044, auxDef_11363, AuxNs1489.aux_eq_lem_12692]; h_step_22165 h
  have := aux_lem_6479 h
  aux_mem_lem_312 h
theorem aux_lem_23300 : aux_sym_10408 (P.p k aux_sym_9236).S (g.Ω + 9 * g.ζ) := by
  simp only [aux_sym_25.p, aux_sym_25.aux_sym_3409, aux_sym_25.aux_sym_7898, aux_sym_25.aux_sym_3044, auxDef_11363, AuxNs1489.aux_eq_lem_14578]; h_step_22165 h; aux_mem_lem_312 h

theorem aux_lem_5385 : aux_sym_10408 (P.aux_sym_10537 k) (10 * g.ζ + 3 * g.ν) := by
  unfold aux_sym_25.aux_sym_10537 aux_sym_25.i₁ aux_sym_25.k₁; h_step_22165 h; aux_mem_lem_312 h
theorem aux_lem_31049 : aux_sym_10408 (P.r k aux_sym_9236) (12 * g.ζ) := by
  unfold aux_sym_25.r; h_step_22165 h; have := aux_lem_5385 h; have := aux_lem_12803 h; aux_mem_lem_312 h

end aux_sym_4249.AuxNs385.Choice
