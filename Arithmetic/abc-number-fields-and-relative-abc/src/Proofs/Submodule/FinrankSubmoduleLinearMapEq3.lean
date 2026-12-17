module

public import Proofs.Submodule.FinrankSubmoduleZmod
public import Proofs.Measure.MeasureLinearMapPrimeDefs

@[expose] public section

open Filter Module Submodule
open scoped NNReal
noncomputable section
namespace aux_sym_4249.aux_sym_1256.Top
open aux_sym_10020
variable {K : Type} [Field K] {M N : aux_sym_3844.{0} K} {c : aux_sym_3844.AuxStruct334 M N} {V' : N.F}

section Shift
variable {V : M.F} (h : aux_sym_3844.AuxNs2751 c V V')
include h
theorem aux_eq_lem_10729 (x : M.F) : aux_sym_6129 (c.aux_sym_4638 x) V' = -aux_sym_6129 x V := by
  linarith [(h.aux_sym_2786.aux_sym_6701 _).1 (h.aux_sym_10934 x), h.aux_sym_4277 x]
theorem aux_lem_11699 (x y : M.F) : aux_sym_6129 (c.aux_sym_4638 x) (c.aux_sym_4638 y ⊞₂ V') = aux_sym_6129 (c.aux_sym_4638 x) (c.aux_sym_4638 y) - aux_sym_6129 x V := by
  rw [h.aux_sym_2786.symm.aux_lem_27896 (h.aux_sym_10934 y).symm (h.aux_sym_10934 x).symm, aux_eq_lem_10729 h, sub_eq_add_neg]
theorem aux_eq_lem_2728 : aux_sym_2804 V' = aux_sym_2804 V := (dist_eq_lem_16 h.aux_sym_2786).1.trans (aux_eq_lem_5348 c V)
theorem aux_lem_2193 (x y : M.F) :
    aux_sym_6129 (c.aux_sym_4638 x ⊞₂ V') (c.aux_sym_4638 y ⊞₂ V') = aux_sym_6129 (c.aux_sym_4638 x) (c.aux_sym_4638 y) - aux_sym_6129 x V - aux_sym_6129 y V + aux_sym_2804 V ^ 2 := by
  have low := h.aux_sym_2786.symm.aux_lem_29127 (h.aux_sym_10934 x).symm h.aux_sym_2786.symm.aux_sym_5519
  rw [h.aux_sym_2786.symm.aux_lem_27896 (h.aux_sym_10934 y).symm low, aux_sym_876, aux_lem_11699 h, aux_sym_876 _ V', aux_sym_7494, aux_eq_lem_6650, aux_eq_lem_2728 h,
    aux_sym_876 V', aux_eq_lem_10729 h, aux_sym_876]
  ring
theorem aux_lem_15545 {n n' x : M.F} (ho : aux_sym_6440.aux_sym_9799 n n') (hV : aux_sym_6440.AuxNs5301 n n' V) (hx : aux_sym_6440.AuxNs5301 n n' x) :
    aux_sym_6440.aux_sym_9799 (c.aux_sym_4638 n) (c.aux_sym_4638 n') ∧ aux_sym_6440.AuxNs5301 (c.aux_sym_4638 n) (c.aux_sym_4638 n') (c.aux_sym_4638 x ⊞₂ V') := by
  obtain ⟨aux_sym_2786, -, aux_sym_4773⟩ := aux_lem_29265 h ho hV
  exact ⟨aux_sym_2786, aux_sym_2786.aux_lem_29127 (aux_eq_lem_854 c aux_sym_2786 hx).1 aux_sym_4773⟩
end Shift

variable {p : ℕ} [Fact p.Prime] {a : AuxStruct247 (AuxNs6406 p) M} {Q : AuxNs6656 a} (hQ : Q.AuxNs3832) {E B B' C : aux_sym_5458 p}
  [FiniteDimensional (ZMod p) E] (h : aux_sym_3844.AuxNs2751 c (aux_decl_350 Q E) V') {u v : auxDef_270 p} {φ ψ : AuxNs781 p}
include hQ h

theorem aux_eq_lem_16316 (le : B ≤ E) :
    aux_sym_2804 (c.aux_sym_4638 (aux_decl_350 Q B) ⊞₂ V') ^ 2 = aux_sym_273 Q * (finrank (ZMod p) E - finrank (ZMod p) B) := by
  have := finiteDimensional_of_le le
  rw [← aux_sym_2604, aux_lem_2193 h, aux_sym_2604, aux_eq_lem_5348, finrank_zmod_eq_lem_6 hQ, finrank_zmod_eq_lem_6 hQ, finrank_zmod_eq_lem_4 hQ le]
  ring
theorem finrank_zmod_le_lem (le : B ≤ E) (le' : B' ≤ E) (hC : C ≤ B) (hC' : C ≤ B') :
    aux_sym_273 Q * (finrank (ZMod p) C - finrank (ZMod p) B - finrank (ZMod p) B' + finrank (ZMod p) E) ≤
      aux_sym_6129 (c.aux_sym_4638 (aux_decl_350 Q B) ⊞₂ V') (c.aux_sym_4638 (aux_decl_350 Q B') ⊞₂ V') := by
  have := finiteDimensional_of_le le
  have := finiteDimensional_of_le le'
  rw [aux_lem_2193 h, finrank_zmod_eq_lem_6 hQ, finrank_zmod_eq_lem_4 hQ le, finrank_zmod_eq_lem_4 hQ le']
  linarith [finrank_zmod_le_lem_3 hQ hC hC', aux_le_lem_5466 c (aux_decl_350 Q B) (aux_decl_350 Q B')]
theorem aux_le_lem_8493 (le : B ≤ E) (hu : u ∈ B) (u0 : u ≠ 0) : 0 ≤ aux_sym_6129 (c.aux_sym_4638 (Q.F u)) (c.aux_sym_4638 (aux_decl_350 Q B) ⊞₂ V') := by
  have := finiteDimensional_of_le le
  have sub : aux_sym_215 u ≤ B := (span_singleton_le_iff_mem _ _).2 hu
  rw [aux_lem_11699 h, ← aux_eq_lem_9481 hQ u0, finrank_zmod_eq_lem_4 hQ (sub.trans le), ← finrank_zmod_eq_lem_4 hQ sub]
  exact sub_nonneg.2 (aux_le_lem_5466 c _ _)
theorem aux_lem_2498 (hu : u ∈ E) (hφ : φ u ≠ 0) :
    aux_sym_6440.aux_sym_9799 (c.aux_sym_4638 (Q.F u)) (c.aux_sym_4638 (aux_decl_350 Q (E ⊓ LinearMap.ker φ)) ⊞₂ V') := by
  have out : u ∉ E ⊓ LinearMap.ker φ := fun h => hφ h.2
  have sum : Q.F u ⊞₂ aux_decl_350 Q (E ⊓ LinearMap.ker φ) = aux_decl_350 Q E := by rw [← eq_of_zmod_lem_336 hQ out, linear_map_eq_lem_23 hu hφ]
  have aux_sym_6375 : c.aux_sym_4638 (aux_decl_350 Q E) = c.aux_sym_4638 (Q.F u) ⊞₂ c.aux_sym_4638 (aux_decl_350 Q (E ⊓ LinearMap.ker φ)) := by
    have u0 := aux_ne_zero_lem_578 out
    have sub : aux_sym_215 u ≤ E := (span_singleton_le_iff_mem _ _).2 hu
    rw [← sum]
    refine aux_sym_6440.eq_of_dist_lem_11 _ _ _ (h.aux_sym_6944 ?_)
    rw [sum, ← aux_eq_lem_9481 hQ u0, aux_sym_2604, aux_sym_876 _ (aux_decl_350 Q (aux_sym_215 u)), aux_sym_876 (aux_decl_350 Q E), finrank_zmod_eq_lem_6 hQ,
      finrank_zmod_eq_lem_4 hQ sub, finrank_zmod_eq_lem_4 hQ inf_le_left, finrank_span_singleton u0, finrank_linear_map_eq_lem_5 hu hφ]
    push_cast
    ring
  rw [aux_sym_6440.aux_sym_9799, ← h.aux_sym_2786.symm.aux_eq_lem_3409 (h.aux_sym_10934 _).symm (h.aux_sym_10934 _).symm, ← aux_sym_6375]
  exact h.aux_sym_2786
theorem aux_eq_zero_lem_315 (hu : u ∈ E) (aux_sym_6589 : v ∈ E) (u0 : u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) :
    aux_sym_6129 (c.aux_sym_4638 (Q.F u)) (c.aux_sym_4638 (Q.F v)) = 0 ∧
      aux_sym_6129 (c.aux_sym_4638 (Q.F u)) (c.aux_sym_4638 (aux_decl_350 Q (E ⊓ LinearMap.ker ψ)) ⊞₂ V') = 0 := by
  have h₂ := (aux_lem_2498 hQ h aux_sym_6589 h₁).aux_le_lem_6218 (c.aux_sym_4638 (Q.F u))
  have h₃ := aux_le_lem_8493 hQ h (B := E ⊓ LinearMap.ker ψ) inf_le_left ⟨hu, h₀⟩ u0
  have h₄ := (aux_le_lem_4882 Q u0 fun e => h₁ (by rw [e, map_zero])).trans (aux_le_lem_5466 c _ (Q.F v))
  constructor <;> linarith
theorem linear_map_eq_zero_lem_3 (hu : u ∈ E) (aux_sym_6589 : v ∈ E) (hφ : φ u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) :
    aux_sym_6129 (c.aux_sym_4638 (aux_decl_350 Q (E ⊓ LinearMap.ker φ)) ⊞₂ V') (c.aux_sym_4638 (aux_decl_350 Q (E ⊓ LinearMap.ker ψ)) ⊞₂ V') = 0 ∧
      (c.aux_sym_4638 (aux_decl_350 Q (E ⊓ LinearMap.ker φ)) ⊞₂ V') ⊞₂ (c.aux_sym_4638 (aux_decl_350 Q (E ⊓ LinearMap.ker ψ)) ⊞₂ V') =
        c.aux_sym_4638 (aux_decl_350 Q (E ⊓ LinearMap.ker ψ ⊓ LinearMap.ker φ)) ⊞₂ V' := by
  have d₁ := finrank_linear_map_eq_lem_5 hu hφ
  have d₂ := finrank_linear_map_eq_lem_5 aux_sym_6589 h₁
  have d₃ := finrank_linear_map_eq_lem_5 (B := E ⊓ LinearMap.ker ψ) ⟨hu, h₀⟩ hφ
  have l₁ : E ⊓ LinearMap.ker ψ ⊓ LinearMap.ker φ ≤ E ⊓ LinearMap.ker φ := inf_le_inf_right _ inf_le_left
  have l₂ : E ⊓ LinearMap.ker ψ ⊓ LinearMap.ker φ ≤ E ⊓ LinearMap.ker ψ := inf_le_left
  have l₃ : E ⊓ LinearMap.ker ψ ⊓ LinearMap.ker φ ≤ E := l₂.trans inf_le_left
  have ge := finrank_zmod_le_lem hQ h inf_le_left inf_le_left l₁ l₂
  have le := (aux_lem_2498 hQ h hu hφ).aux_le_lem_6218 (c.aux_sym_4638 (aux_decl_350 Q (E ⊓ LinearMap.ker ψ)) ⊞₂ V')
  rw [aux_sym_876, (aux_eq_zero_lem_315 hQ h hu aux_sym_6589 (fun e => hφ (by rw [e, map_zero])) h₀ h₁).2, zero_add, aux_sym_876] at le
  have n₁ := aux_eq_lem_16316 hQ h (B := E ⊓ LinearMap.ker φ) inf_le_left
  have n₂ := aux_eq_lem_16316 hQ h (B := E ⊓ LinearMap.ker ψ) inf_le_left
  have n₃ := aux_eq_lem_16316 hQ h l₃
  have p₁ := finrank_zmod_le_lem hQ h l₃ inf_le_left le_rfl l₁
  have p₂ := finrank_zmod_le_lem hQ h l₃ inf_le_left le_rfl l₂
  generalize (finrank (ZMod p) E : ℝ) = m at *
  generalize (finrank (ZMod p) ↥(E ⊓ LinearMap.ker φ) : ℝ) = m₁ at *
  generalize (finrank (ZMod p) ↥(E ⊓ LinearMap.ker ψ) : ℝ) = m₂ at *
  generalize (finrank (ZMod p) ↥(E ⊓ LinearMap.ker ψ ⊓ LinearMap.ker φ) : ℝ) = m₃ at *
  obtain rfl : m₁ = m₂ := by linarith
  subst d₁ d₃
  have zero := le_antisymm le (by linarith)
  refine ⟨zero, (aux_eq_lem_16131 (le_of_sq_le_sq ?_ (aux_sym_6881 _)) ?_).symm⟩ <;> rw [aux_eq_lem_15214 (_ ⊞₂ V'), zero] <;> linarith

end aux_sym_4249.aux_sym_1256.Top
