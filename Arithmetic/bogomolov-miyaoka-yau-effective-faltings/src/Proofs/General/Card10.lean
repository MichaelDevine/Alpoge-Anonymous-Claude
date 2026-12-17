module

public import Proofs.General.LogCardLe4

@[expose] public section

namespace aux_sym_4249.AuxNs385.Choice
open AuxNs376 aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Fintype (card)

variable {k : aux_sym_584} {aux_sym_9236 : AuxStruct72} {P : aux_sym_25} {g : AuxStruct282} (h : Choice k aux_sym_9236 P g)
include h

section
variable (ε ψ cn)

theorem card_lem_64 : aux_sym_10408 (card (P.aux_sym_2235 k ε ψ cn).aux_sym_4462) (P.b + g.p) := by
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  exact h.aux_sym_9569.H.up.mul h.aux_sym_9569.π.up
theorem card_lem_61 : aux_sym_10408 (card (P.aux_sym_2235 k ε ψ cn).auxDef_12035) (g.R + 2) := by
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  change aux_sym_10408 (P.aux_sym_4644 + (P.aux_sym_9152 + P.aux_sym_4055)) _
  h_step_29148 h
  aux_mem_lem_312 h
omit h in
theorem card_eq_lem_120 : card (P.aux_sym_2235 k ε ψ cn).aux_sym_6941 = P.H * (P.π * 2 ^ P.l) := by simp
theorem card_lem_112 : aux_sym_10408 (card (P.aux_sym_2235 k ε ψ cn).aux_sym_6941) (g.Ω + 10 * g.ζ) := by
  rw [card_eq_lem_120]
  h_step_43055 h
  aux_mem_lem_312 h
theorem card_lem_153 : aux_sym_9554 (card (P.aux_sym_2235 k ε ψ cn).aux_sym_6941) (g.Ω + 9 * g.ζ + g.ν) := by
  have : aux_sym_9554 P.H (P.b - 1) := by
    have e : P.H + 1 = 2 ^ (P.b - 1) * 2 := by rw [h.aux_sym_9569.H, ← pow_succ, Nat.sub_add_cancel (by aux_lem_6949 h)]
    have := Nat.two_pow_pos (P.b - 1)
    unfold aux_sym_9554
    omega
  rw [card_eq_lem_120]
  h_step_29148 h
  h_step_26781 h
theorem card_lem_98 : aux_sym_10408 (card (P.aux_sym_2235 k ε ψ cn).aux_sym_360) (g.Ω + 11 * g.ζ) := by
  have e : card (P.aux_sym_2235 k ε ψ cn).aux_sym_360 = 2 ^ (P.l + 1) * ((P.H + 1) * P.π + P.aux_sym_4055) := by simp
  rw [e]
  h_step_29148 h
  aux_mem_lem_312 h
theorem card_lem_25 : aux_sym_10408 (card (P.aux_sym_2235 k ε ψ cn).aux_sym_2428) (g.p + 2 * g.τ) := by
  have e : card (P.aux_sym_2235 k ε ψ cn).aux_sym_2428 = card P.aux_sym_5425 * card (P.auxDef_3278 k) +
      (card P.aux_sym_5425 * card (P.auxDef_13422 k) + (P.π + (P.aux_sym_4644 + (P.aux_sym_9152 * 2 + P.aux_sym_4055)))) * (2 + (P.T + P.T)) := by
    simp only [Fintype.card_sum, Fintype.card_prod P.aux_sym_5425, Fintype.card_prod (P.aux_sym_2235 k ε ψ cn).aux_sym_8743,
      Fintype.card_prod (Fin P.aux_sym_9152), Fintype.card_fin, Fintype.card_bool]
  rw [e]
  h_step_22165 h
  aux_mem_lem_312 h
end

omit h in
theorem aux_lt_lem_1231 : P.aux_sym_10537 k < P.r k aux_sym_9236 := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right ..)

omit h in
theorem aux_eq_lem_13031 {j : ℕ} (hj : P.aux_sym_10537 k ≤ j) : (P.aux_sym_2504 k).H j = P.h := by
  have : P.i₁ k ≤ P.aux_sym_10537 k := Nat.le_add_right ..
  simp only [aux_sym_25.aux_sym_2504]
  split_ifs <;> omega

theorem aux_lt_lem_1256 (j : ℕ) : (P.aux_sym_2504 k).H j < 2 ^ P.w := by
  simp only [aux_sym_25.aux_sym_2504]
  h_step_43055 h
  split_ifs <;> aux_sym_5804 h

omit h in
theorem aux_le_lem_7072 (d : ℕ) (v : Fin (d + 1) → F) : |(auxDef_945 d v).2| ≤ ((2 ^ d : ℕ) : ℤ) := by
  have : (Comp.aux_sym_8261 v : ℤ) < 2 ^ (d + 1) := by exact_mod_cast Comp.aux_lt_lem_699 v
  rw [auxDef_945, abs_le]
  push_cast
  omega

theorem aux_lem_6640 {φ} (hφ : ∀ v, |(φ v).2| ≤ (P.D : ℤ)) : (P.aux_sym_1603 k aux_sym_9236 φ).AuxNs149 P.D 0 (P.r k aux_sym_9236) :=
  (Val.aux_lem_9078 hφ (Nat.zero_le _) le_rfl).aux_sym_39
    (Val.aux_lem_9078 (fun v => h.aux_sym_9569.D ▸ aux_le_lem_7072 P.d v) le_rfl ((Nat.zero_add _).trans_le aux_lt_lem_1231))

theorem card_le_lem_337 (φ) : card (P.aux_sym_1603 k aux_sym_9236 φ).aux_sym_2849 * 2 ^ (P.aux_sym_1603 k aux_sym_9236 φ).a ≤ 2 ^ P.aux_sym_1749 := by
  have aux_sym_3100 : card (P.aux_sym_1603 k aux_sym_9236 φ).aux_sym_2849 = P.r k aux_sym_9236 := by
    change card (Fin ((P.H + 1) * (P.p k aux_sym_9236).aux_sym_2) ⊕ Fin (P.aux_sym_10537 k + 1)) = _
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, add_comm, aux_sym_25.r]
  refine aux_sym_8340 ((aux_sym_3100 ▸ h.aux_lem_31049).mul (.aux_lem_16339 _)) (.aux_lem_16339 _) ?_
  change 12 * g.ζ + (8 * P.n + 8 + (P.d + 1)) ≤ _
  rw [h.lin.aux_sym_1749]
  h_step_29148 h
  aux_sym_5804 h

theorem aux_lem_10581 : aux_sym_10408 (P.h / P.D) (g.Ω + P.T) := (h.aux_lem_17378.aux_decl_448 h.aux_sym_9569.D.lo).mono (by aux_lem_6949 h)
theorem aux_lem_11794 : aux_sym_10408 P.aux_sym_1749 (74 * g.ζ) := h.lin.aux_sym_1749 ▸ h.aux_sym_9569.kt.up
theorem aux_lem_22112 : aux_sym_10408 (2 ^ P.aux_sym_1749) g.Ω := (aux_sym_10408.aux_lem_16339 _).mono (by have := h.sc.kt; aux_lem_6949 h)
theorem aux_lem_1864 : aux_sym_10408 P.w (g.τ + g.ν) := by
  rw [h.lin.w]
  h_step_43055 h
  aux_mem_lem_312 h

section
variable (ε ψ cn)

local macro "w122928" : tactic => `(tactic|
  (h_step_22165 h
   have := h.card_lem_64 ε ψ cn; have := h.card_lem_61 ε ψ cn; have := h.card_lem_112 ε ψ cn; have := h.card_lem_98 ε ψ cn
   have := h.card_lem_25 ε ψ cn; have := h.aux_lem_10581; have := h.aux_lem_11794; have := h.aux_lem_22112; have := h.aux_lem_1864
   have := h.aux_lem_29944; have := h.aux_lem_16352; have := h.aux_lem_29926; have := h.aux_lem_30773; have := h.aux_lem_9569; have := h.aux_lem_31049))

theorem card_le_lem_211 : (P.k₀ + (P.H + 1) * (card (P.aux_sym_2235 k ε ψ cn).aux_sym_2428 + 1) +
    (k.cp * P.q ^ 2 + 1) * (card (P.aux_sym_2235 k ε ψ cn).aux_sym_4462 + 1)) * P.T ^ 5 ≤ P.aux_sym_10735 := by
  h_step_6844
  aux_sym_5804 h
theorem card_le_lem_35 : (P.p k aux_sym_9236).S ≤ card (P.aux_sym_2235 k ε ψ cn).aux_sym_6941 := aux_sym_8340 h.aux_lem_23300 (h.card_lem_153 ε ψ cn) (by omega)
theorem card_le_lem_249 : 20 * P.aux_sym_10735 * P.T ^ 4 + (P.H + 1) * ((P.p k aux_sym_9236).s + card (P.aux_sym_2235 k ε ψ cn).aux_sym_6941) +
    10 ^ 4 * 2 ^ P.l * ((k.cp * P.q ^ 2 + P.l + P.H + 2) * card (P.aux_sym_2235 k ε ψ cn).aux_sym_4462 +
      (P.l + 2) * card (P.aux_sym_2235 k ε ψ cn).auxDef_12035) ≤ P.aux_sym_8567 := by
  h_step_6844
  aux_sym_5804 h
theorem aux_lt_lem_636 : (10 ^ 5 * (P.aux_sym_8567 + 2 ^ P.aux_sym_1749) * (P.aux_sym_1749 + 1) ^ 3 + 1) * 2 ^ (P.aux_sym_1749 + P.T) + P.D < 2 ^ P.w := by
  have kt := h.sc.kt
  have := h.aux_lem_11794; have := h.aux_lem_22112
  h_step_29148 h
  apply aux_sym_9393
  · h_step_34157
  · h_step_48732
  · clear * - h kt
    aux_lem_6949 h
theorem card_lem_142 : 10 ^ 7 * (10 ^ 5 * (P.aux_sym_8567 + 2 ^ P.aux_sym_1749) * (P.aux_sym_1749 + 1) ^ 4 +
    P.r k aux_sym_9236 * (P.T + P.r k aux_sym_9236 + 1) * (P.w + P.r k aux_sym_9236 + 1) + P.h₀ + card (P.aux_sym_2235 k ε ψ cn).aux_sym_360 + P.T) ≤ P.y := by
  h_step_6844
  aux_sym_5804 h
theorem aux_le_lem_9506 : 3 * P.aux_sym_10735 * P.T ^ 2 + (P.H + 1) * (P.p k aux_sym_9236).α + P.T ≤ 2 ^ (P.l + 1) * P.aux_sym_4055 := by
  have := h.aux_lem_9569
  h_step_43055 h
  aux_sym_5804 h
theorem aux_le_lem_9389 : P.h / P.D + 1 ≤ P.c₁ := aux_sym_8340 (h.aux_lem_10581.add .aux_sym_62) h.aux_sym_9569.c₁.lo (by aux_lem_6949 h)
theorem card_le_lem_339 : (P.k₀ + card (P.aux_sym_2235 k ε ψ cn).auxDef_12035 * 2 ^ (P.l + 1) + card (P.aux_sym_2235 k ε ψ cn).aux_sym_4462 * 2 ^ P.l) * 2 ^ P.T ≤
    P.g := by
  h_step_6844
  aux_sym_5804 h
theorem card_le_lem_133 : card P.aux_sym_5425 * (card (P.auxDef_13422 k) * 2 ^ (P.l + 1) + P.auxDef_3583 k) * 2 ^ P.T + P.m₃ ≤ P.m₁ := by
  h_step_22165 h
  aux_sym_5804 h
theorem aux_le_lem_2866 : (P.H + 3) * (P.g + P.m₁) ≤ P.c := by
  h_step_43055 h
  aux_sym_5804 h
theorem aux_le_lem_5454 : ((P.pre k).S + (P.pre k).cm + (P.p k aux_sym_9236).cm) * 2 ^ P.T + P.h / P.D + 1 ≤ P.m₃ := by
  have := h.aux_lem_29944; have := h.aux_lem_16352; have := h.aux_lem_29926; have := h.aux_lem_10581
  h_step_29148 h
  aux_sym_5804 h
theorem aux_le_lem_2210 : (P.H + 4) * (P.g + P.m₃) + P.s ≤ P.h := by
  have : aux_sym_9554 P.h (g.Ω + 22 * g.ζ + P.T) := (h.aux_sym_9569.h₀.lo.mul (.aux_lem_16339 _)).aux_sym_224 (h.h ▸ Nat.le_succ _)
  h_step_43055 h
  aux_sym_5804 h
theorem card_le_lem_48 : 64 * P.r k aux_sym_9236 * 2 ^ (card (P.aux_sym_2235 k ε ψ cn).aux_sym_4462 * 2 ^ P.l * 2 ^ P.T) ≤ 2 ^ P.s := by
  refine aux_sym_8340 (((aux_sym_10408.aux_lem_283 _ : aux_sym_10408 64 64).mul h.aux_lem_31049).mul (.aux_lem_16339 _)) (.aux_lem_16339 _) ?_
  h_step_6844
  aux_sym_5804 h
theorem card_lt_lem_27 : 4 * P.r k aux_sym_9236 * (2 * (P.D * P.h) + 1) ^ P.r k aux_sym_9236 *
    2 ^ ((P.k₀ + card (P.aux_sym_2235 k ε ψ cn).auxDef_12035 * 2 ^ (P.l + 1)) * 2 ^ P.T) *
    (P.h + P.r k aux_sym_9236 + card (P.aux_sym_2235 k ε ψ cn).aux_sym_4462 * 2 ^ P.l * 2 ^ P.T + 9) < 2 ^ P.Δ := by
  h_step_6844
  have range : aux_sym_10408 (2 * (P.D * P.h) + 1) P.w := by aux_mem_lem_312 h
  have count : aux_sym_10408 (P.h + P.r k aux_sym_9236 + card (P.aux_sym_2235 k ε ψ cn).aux_sym_4462 * 2 ^ P.l * 2 ^ P.T + 9) P.w := by aux_mem_lem_312 h
  refine aux_sym_9393 (((((aux_sym_10408.aux_lem_283 _ : aux_sym_10408 4 4).mul h.aux_lem_31049).mul (range.pow _)).mul (.aux_lem_16339 _)).mul count) (.aux_lem_16339 _) ?_
  aux_sym_5804 h
end

theorem aux_lem_16994 (ε ψ cn φ) (hφ : ∀ v, |(φ v).2| ≤ (P.D : ℤ)) : AuxNs4720 (P.aux_sym_2235 k ε ψ cn) (P.aux_sym_1603 k aux_sym_9236 φ) (P.aux_sym_2504 k) (P.p k aux_sym_9236) P.y
    (k.e * P.I₁) (P.k₁ k) (P.r k aux_sym_9236) P.h P.h₀ P.aux_sym_10735 (k.cp * P.q ^ 2) P.c₁ P.c ((P.pre k).S + (P.pre k).cm) (P.auxDef_3583 k)
    P.g P.m₁ P.m₃ P.aux_sym_1749 P.w P.aux_sym_8567 where
  hr := rfl
  hh := h.h
  H0 := by simp [aux_sym_25.aux_sym_2504]
  H1 := aux_eq_lem_13031 le_rfl
  H2 := aux_eq_lem_13031 (Nat.le_sub_one_of_lt aux_lt_lem_1231)
  Hw := h.aux_lt_lem_1256
  ok := h.aux_lem_6640 hφ
  aux_sym_8407 := h.card_le_lem_337 φ
  aux_sym_6691 := aux_sym_9393 (aux_sym_10408.aux_sym_105.mul h.aux_sym_9569.D.up) (.aux_lem_16339 _) (by have := h.sc.kt; aux_lem_6949 h)
  cells := h.aux_sym_6523
  aux_sym_8380 := h.aux_sym_8380
  aux_sym_1120 := h.aux_sym_2344
  x1 := h.card_le_lem_211 ε ψ cn
  aux_sym_9368 := h.aux_sym_7089
  faces := h.card_le_lem_35 ε ψ cn
  size := h.card_le_lem_249 ε ψ cn
  aux_sym_3055 := h.aux_lt_lem_636
  aux_sym_10171 := h.card_lem_142 ε ψ cn
  aux_sym_3748 := h.aux_le_lem_9506
  c1 := h.aux_le_lem_9389
  g1 := h.card_le_lem_339 ε ψ cn
  aux_sym_629 := h.card_le_lem_133
  aux_sym_6260 := h.aux_le_lem_2866
  aux_sym_8311 := h.aux_le_lem_5454
  aux_sym_7651 := h.aux_le_lem_2210
  acc := h.card_le_lem_48 ε ψ cn
  aux_sym_5421 := h.card_lt_lem_27 ε ψ cn

end aux_sym_4249.AuxNs385.Choice
