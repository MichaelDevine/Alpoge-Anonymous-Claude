module
public import Proofs.General.LogCardLe9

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
  simp only [aux_sym_4874.aux_sym_4462, Fintype.card_prod, Fintype.card_fin]
  exact aux_sym_10408.mul h.aux_sym_9569.H.up h.aux_sym_9569.π.up
theorem card_lem_61 : aux_sym_10408 (card (P.aux_sym_2235 k ε ψ cn).auxDef_12035) (g.R + 2) := by
  simp only [aux_sym_4874.auxDef_12035, Fintype.card_sum, Fintype.card_fin]
  exact (aux_sym_10408.add h.aux_sym_9569.aux_sym_4644.up (aux_sym_10408.add h.aux_sym_9569.aux_sym_9152.up h.aux_sym_9569.aux_sym_4055.up)).mono (by omega)
omit h in
theorem card_eq_lem_120 : card (P.aux_sym_2235 k ε ψ cn).aux_sym_6941 = P.H * (P.π * 2 ^ P.l) := by
  simp only [aux_sym_4874.aux_sym_6941, Fintype.card_prod, Fintype.card_fin, card_eq_lem_141]
theorem card_lem_112 : aux_sym_10408 (card (P.aux_sym_2235 k ε ψ cn).aux_sym_6941) (g.Ω + 10 * g.ζ) := by
  rw [card_eq_lem_120]
  h_step_43055 h
  aux_mem_lem_312 h
theorem card_lem_153 : aux_sym_9554 (card (P.aux_sym_2235 k ε ψ cn).aux_sym_6941) (g.Ω + 9 * g.ζ + g.ν) := by
  rw [card_eq_lem_120]
  h_step_43055 h
  have hb : aux_sym_9554 P.H (P.b - 1) := by
    have := h.aux_sym_9569.H
    unfold AuxNs2362 at this; unfold aux_sym_9554
    have hb1 : 1 ≤ P.b := by aux_lem_6949 h
    obtain ⟨c, hc⟩ : ∃ c, P.b = c + 1 := ⟨P.b - 1, by omega⟩
    rw [hc, pow_succ] at this; rw [hc]; simp only [Nat.add_sub_cancel]
    have : 1 ≤ 2 ^ c := Nat.one_le_two_pow
    omega
  h_step_26781 h
theorem card_lem_98 : aux_sym_10408 (card (P.aux_sym_2235 k ε ψ cn).aux_sym_360) (g.Ω + 11 * g.ζ) := by
  simp only [aux_sym_4874.aux_sym_360, aux_sym_4874.aux_sym_4462, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, card_eq_lem_141]
  h_step_43055 h
  aux_mem_lem_312 h
theorem card_lem_25 : aux_sym_10408 (card (P.aux_sym_2235 k ε ψ cn).aux_sym_2428) (g.p + 2 * g.τ) := by
  rw [show card (P.aux_sym_2235 k ε ψ cn).aux_sym_2428 = card P.aux_sym_5425 * card (P.auxDef_3278 k) + (card P.aux_sym_5425 * card (P.auxDef_13422 k) +
      (P.π + (P.aux_sym_4644 + (P.aux_sym_9152 * 2 + P.aux_sym_4055)))) * (2 + (P.T + P.T)) by
    simp only [aux_sym_4874.aux_sym_2428, aux_sym_4874.aux_sym_8743, aux_sym_4874.AuxStruct224, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]]
  h_step_22165 h
  aux_mem_lem_312 h
end

omit h in
theorem aux_lt_lem_1231 : P.aux_sym_10537 k < P.r k aux_sym_9236 := by
  unfold aux_sym_25.r; omega

omit h in
theorem aux_eq_lem_13031 {j : ℕ} (hj : P.aux_sym_10537 k ≤ j) : (P.aux_sym_2504 k).H j = P.h := by
  simp only [aux_sym_25.aux_sym_2504, aux_sym_25.aux_sym_10537, aux_sym_25.i₁] at hj ⊢
  have h1 : ¬ j < 1 + k.e * P.I₁ := by omega
  have h2 : ¬ j < 1 + k.e * P.I₁ + (P.H + 1) * P.k₁ k := by omega
  simp [h1, h2]

theorem aux_lt_lem_1256 (j : ℕ) : (P.aux_sym_2504 k).H j < 2 ^ P.w := by
  simp only [aux_sym_25.aux_sym_2504]
  h_step_43055 h
  split_ifs
  · aux_sym_5804 h
  · aux_sym_5804 h
  · aux_sym_5804 h
  · aux_sym_5804 h

omit h in
theorem aux_le_lem_7072 (d : ℕ) (v : Fin (d + 1) → F) : |(auxDef_945 d v).2| ≤ ((2 ^ d : ℕ) : ℤ) := by
  simp only [auxDef_945]
  have h1 := Comp.aux_lt_lem_699 v
  rw [pow_succ] at h1
  have h2 : ((Comp.aux_sym_8261 v : ℕ) : ℤ) < 2 ^ d * 2 := by exact_mod_cast h1
  have h3 : (0 : ℤ) ≤ Comp.aux_sym_8261 v := Nat.cast_nonneg _
  push_cast
  rw [abs_le]; constructor <;> linarith

theorem aux_lem_6640 {φ} (hφ : ∀ v, |(φ v).2| ≤ (P.D : ℤ)) : (P.aux_sym_1603 k aux_sym_9236 φ).AuxNs149 P.D 0 (P.r k aux_sym_9236) := by
  apply Val.AuxNs149.aux_sym_39
  · exact Val.aux_lem_9078 hφ (Nat.zero_le _) (by unfold aux_sym_25.r; omega)
  · refine Val.aux_lem_9078 (fun v => (aux_le_lem_7072 _ v).trans ?_) le_rfl (by unfold aux_sym_25.r; omega)
    exact_mod_cast (le_of_eq (h.aux_sym_9569.D : P.D = 2 ^ P.d).symm)

theorem card_le_lem_337 (φ) : card (P.aux_sym_1603 k aux_sym_9236 φ).aux_sym_2849 * 2 ^ (P.aux_sym_1603 k aux_sym_9236 φ).a ≤ 2 ^ P.aux_sym_1749 := by
  have hr : card (P.aux_sym_1603 k aux_sym_9236 φ).aux_sym_2849 = P.r k aux_sym_9236 := by
    show card (Fin ((P.H + 1) * (P.p k aux_sym_9236).aux_sym_2) ⊕ Fin (P.aux_sym_10537 k + 1)) = _
    simp only [Fintype.card_sum, Fintype.card_fin, aux_sym_25.r]; omega
  rw [hr]
  show P.r k aux_sym_9236 * 2 ^ ((8 * P.n + 8) + (P.d + 1)) ≤ 2 ^ P.aux_sym_1749
  calc P.r k aux_sym_9236 * 2 ^ ((8 * P.n + 8) + (P.d + 1)) ≤ 2 ^ (12 * g.ζ) * 2 ^ ((8 * P.n + 8) + (P.d + 1)) :=
        Nat.mul_le_mul_right _ h.aux_lem_31049
    _ = 2 ^ (12 * g.ζ + ((8 * P.n + 8) + (P.d + 1))) := by rw [← pow_add]
    _ ≤ 2 ^ P.aux_sym_1749 := Nat.pow_le_pow_right (by norm_num) ?_
  rw [h.lin.aux_sym_1749]
  h_step_43055 h
  aux_sym_5804 h

theorem aux_lem_10581 : aux_sym_10408 (P.h / P.D) (g.Ω + P.T) := by
  h_step_43055 h
  have := h.aux_sym_9569.D.lo
  aux_mem_lem_312 h
theorem aux_lem_11794 : aux_sym_10408 P.aux_sym_1749 (74 * g.ζ) := by
  rw [h.lin.aux_sym_1749]; exact h.aux_sym_9569.kt.up
theorem aux_lem_22112 : aux_sym_10408 (2 ^ P.aux_sym_1749) g.Ω := by
  apply (aux_sym_10408.aux_lem_16339 _).mono
  rw [h.lin.aux_sym_1749]
  have h1 := h.sc.kt.2
  have h2 := h.sc.order.2.2.2.2.2
  omega
theorem aux_lem_1864 : aux_sym_10408 P.w (g.τ + g.ν) := by
  rw [h.lin.w]
  exact (aux_sym_10408.mul (aux_sym_10408.aux_sym_224 (aux_sym_10408.aux_lem_16339 2) (by norm_num : 3 ≤ 2 ^ 2)) h.aux_lem_2742).mono (by have := h.sc.order.1; omega)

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
theorem card_le_lem_249 : 20 * P.aux_sym_10735 * P.T ^ 4 + (P.H + 1) * ((P.p k aux_sym_9236).s + card (P.aux_sym_2235 k ε ψ cn).aux_sym_6941) +
    10 ^ 4 * 2 ^ P.l * ((k.cp * P.q ^ 2 + P.l + P.H + 2) * card (P.aux_sym_2235 k ε ψ cn).aux_sym_4462 +
      (P.l + 2) * card (P.aux_sym_2235 k ε ψ cn).auxDef_12035) ≤ P.aux_sym_8567 := by
  h_step_6844
  aux_sym_5804 h
theorem aux_lt_lem_636 : (10 ^ 5 * (P.aux_sym_8567 + 2 ^ P.aux_sym_1749) * (P.aux_sym_1749 + 1) ^ 3 + 1) * 2 ^ (P.aux_sym_1749 + P.T) + P.D < 2 ^ P.w := by
  h_step_22165 h
  have := h.aux_lem_11794; have := h.aux_lem_22112
  apply aux_sym_9393
  · h_step_34157
  · h_step_48732
  · clear * - h
    have := h.sc.kt
    aux_lem_6949 h
theorem card_lem_142 : 10 ^ 7 * (10 ^ 5 * (P.aux_sym_8567 + 2 ^ P.aux_sym_1749) * (P.aux_sym_1749 + 1) ^ 4 +
    P.r k aux_sym_9236 * (P.T + P.r k aux_sym_9236 + 1) * (P.w + P.r k aux_sym_9236 + 1) + P.h₀ + card (P.aux_sym_2235 k ε ψ cn).aux_sym_360 + P.T) ≤ P.y := by
  h_step_6844
  aux_sym_5804 h
theorem aux_le_lem_9506 : 3 * P.aux_sym_10735 * P.T ^ 2 + (P.H + 1) * (P.p k aux_sym_9236).α + P.T ≤ 2 ^ (P.l + 1) * P.aux_sym_4055 := by
  h_step_22165 h
  have := h.aux_lem_9569
  aux_sym_5804 h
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
  h_step_22165 h
  have := h.aux_lem_29944; have := h.aux_lem_16352; have := h.aux_lem_29926; have := h.aux_lem_10581
  aux_sym_5804 h
theorem aux_le_lem_2210 : (P.H + 4) * (P.g + P.m₃) + P.s ≤ P.h := by
  h_step_43055 h
  have hh : aux_sym_9554 P.h (g.Ω + 22 * g.ζ + P.T) := by
    unfold aux_sym_9554; rw [h.h, (h.aux_sym_9569.h₀ : P.h₀ = _), ← pow_add]; omega
  aux_sym_5804 h
theorem card_le_lem_48 : 64 * P.r k aux_sym_9236 * 2 ^ (card (P.aux_sym_2235 k ε ψ cn).aux_sym_4462 * 2 ^ P.l * 2 ^ P.T) ≤ 2 ^ P.s := by
  h_step_6844
  apply aux_sym_8340 (aux_sym_10408.mul (aux_sym_10408.mul (aux_sym_10408.aux_sym_224 (aux_sym_10408.aux_lem_16339 6) (by norm_num)) h.aux_lem_31049) (aux_sym_10408.aux_lem_16339 _)) (aux_sym_9554.aux_lem_16339 _)
  aux_sym_5804 h
theorem card_lt_lem_27 : 4 * P.r k aux_sym_9236 * (2 * (P.D * P.h) + 1) ^ P.r k aux_sym_9236 *
    2 ^ ((P.k₀ + card (P.aux_sym_2235 k ε ψ cn).auxDef_12035 * 2 ^ (P.l + 1)) * 2 ^ P.T) *
    (P.h + P.r k aux_sym_9236 + card (P.aux_sym_2235 k ε ψ cn).aux_sym_4462 * 2 ^ P.l * 2 ^ P.T + 9) < 2 ^ P.Δ := by
  h_step_6844
  have hD : aux_sym_10408 (2 * (P.D * P.h) + 1) P.w := by aux_mem_lem_312 h
  have hc : aux_sym_10408 (P.h + P.r k aux_sym_9236 + card (P.aux_sym_2235 k ε ψ cn).aux_sym_4462 * 2 ^ P.l * 2 ^ P.T + 9) P.w := by aux_mem_lem_312 h
  apply aux_sym_9393 (aux_sym_10408.mul (aux_sym_10408.mul (aux_sym_10408.mul (aux_sym_10408.mul (aux_sym_10408.aux_sym_224 (aux_sym_10408.aux_lem_16339 2) (by norm_num)) h.aux_lem_31049) (aux_sym_10408.pow hD _))
    (aux_sym_10408.aux_lem_16339 _)) hc) (aux_sym_9554.aux_lem_16339 _)
  aux_sym_5804 h
end

theorem aux_lem_16994 (ε ψ cn φ) (hφ : ∀ v, |(φ v).2| ≤ (P.D : ℤ)) : AuxNs4720 (P.aux_sym_2235 k ε ψ cn) (P.aux_sym_1603 k aux_sym_9236 φ) (P.aux_sym_2504 k) (P.p k aux_sym_9236) P.y
    (k.e * P.I₁) (P.k₁ k) (P.r k aux_sym_9236) P.h P.h₀ P.aux_sym_10735 (k.cp * P.q ^ 2) P.c₁ P.c ((P.pre k).S + (P.pre k).cm) (P.auxDef_3583 k)
    P.g P.m₁ P.m₃ P.aux_sym_1749 P.w P.aux_sym_8567 := by
  exact {
    hr := rfl
    hh := h.h
    H0 := by simp [aux_sym_25.aux_sym_2504]
    H1 := aux_eq_lem_13031 (by simp [aux_sym_25.aux_sym_10537, aux_sym_25.i₁])
    H2 := aux_eq_lem_13031 (by unfold aux_sym_25.r; omega)
    Hw := h.aux_lt_lem_1256
    ok := h.aux_lem_6640 hφ
    aux_sym_8407 := h.card_le_lem_337 φ
    aux_sym_6691 := aux_sym_9393 (aux_sym_10408.mul aux_sym_10408.aux_sym_105 h.aux_sym_9569.D.up) (aux_sym_9554.aux_lem_16339 _) (by have := h.sc.kt; aux_lem_6949 h)
    cells := h.aux_sym_6523
    aux_sym_8380 := h.aux_sym_8380
    aux_sym_1120 := h.aux_sym_2344
    x1 := h.card_le_lem_211 ε ψ cn
    aux_sym_9368 := h.aux_sym_7089
    faces := aux_sym_8340 h.aux_lem_23300 (h.card_lem_153 ε ψ cn) (by omega)
    size := h.card_le_lem_249 ε ψ cn
    aux_sym_3055 := h.aux_lt_lem_636
    aux_sym_10171 := h.card_lem_142 ε ψ cn
    aux_sym_3748 := h.aux_le_lem_9506
    c1 := aux_sym_8340 (aux_sym_10408.add h.aux_lem_10581 aux_sym_10408.aux_sym_62) h.aux_sym_9569.c₁.lo (by aux_lem_6949 h)
    g1 := h.card_le_lem_339 ε ψ cn
    aux_sym_629 := h.card_le_lem_133
    aux_sym_6260 := h.aux_le_lem_2866
    aux_sym_8311 := h.aux_le_lem_5454
    aux_sym_7651 := h.aux_le_lem_2210
    acc := h.card_le_lem_48 ε ψ cn
    aux_sym_5421 := h.card_lt_lem_27 ε ψ cn }

end aux_sym_4249.AuxNs385.Choice
