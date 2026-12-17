module

public import Proofs.Submodule.FinrankSubmoduleZmod3
public import Proofs.Measure.MeasureLinearMapPrimeDefs2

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
  rw [h.aux_sym_2786.symm.aux_lem_27896 (h.aux_sym_10934 y).symm (h.aux_sym_10934 x).symm, aux_eq_lem_10729 h x]; ring
theorem aux_eq_lem_2728 : aux_sym_2804 V' = aux_sym_2804 V := by
  rw [(dist_eq_lem_16 h.aux_sym_2786).1, aux_eq_lem_5348]
theorem aux_lem_2193 (x y : M.F) : aux_sym_6129 (c.aux_sym_4638 x ⊞₂ V') (c.aux_sym_4638 y ⊞₂ V') =
    aux_sym_6129 (c.aux_sym_4638 x) (c.aux_sym_4638 y) - aux_sym_6129 x V - aux_sym_6129 y V + aux_sym_2804 V ^ 2 := by
  have o := h.aux_sym_2786.symm
  have aux_sym_4128 := (h.aux_sym_10934 x).symm
  have aux_sym_10871 := (h.aux_sym_10934 y).symm
  rw [o.aux_lem_27896 aux_sym_10871 (o.aux_lem_29127 aux_sym_4128 o.aux_sym_5519), aux_sym_876 _ (c.aux_sym_4638 y), o.aux_lem_27896 aux_sym_4128 aux_sym_10871,
    aux_sym_876 (c.aux_sym_4638 x ⊞₂ V') V', o.aux_lem_27896 aux_sym_4128 o.aux_sym_5519, aux_sym_2604, aux_eq_lem_2728 h,
    aux_sym_876 V' (c.aux_sym_4638 x), aux_eq_lem_10729 h, aux_eq_lem_10729 h, aux_sym_876 (c.aux_sym_4638 y)]; ring
theorem aux_lem_15545 {n n' x : M.F} (ho : aux_sym_6440.aux_sym_9799 n n') (hV : aux_sym_6440.AuxNs5301 n n' V)
    (hx : aux_sym_6440.AuxNs5301 n n' x) :
    aux_sym_6440.aux_sym_9799 (c.aux_sym_4638 n) (c.aux_sym_4638 n') ∧ aux_sym_6440.AuxNs5301 (c.aux_sym_4638 n) (c.aux_sym_4638 n') (c.aux_sym_4638 x ⊞₂ V') := by
  obtain ⟨o, -, aux_sym_9048⟩ := aux_lem_29265 h ho hV
  exact ⟨o, o.aux_lem_29127 (aux_eq_lem_854 c o hx).1 aux_sym_9048⟩

end Shift

variable {p : ℕ} [Fact p.Prime] {a : AuxStruct247 (AuxNs6406 p) M} {Q : AuxNs6656 a} (hQ : Q.AuxNs3832) {E B B' C : aux_sym_5458 p}
  [FiniteDimensional (ZMod p) E] (h : aux_sym_3844.AuxNs2751 c (aux_decl_350 Q E) V') {u v : auxDef_270 p} {φ ψ : AuxNs781 p}
include hQ h
theorem aux_eq_lem_16316 (le : B ≤ E) :
    aux_sym_2804 (c.aux_sym_4638 (aux_decl_350 Q B) ⊞₂ V') ^ 2 = aux_sym_273 Q * (finrank (ZMod p) E - finrank (ZMod p) B) := by
  have : FiniteDimensional (ZMod p) B := finiteDimensional_of_le le
  rw [aux_eq_lem_15214, aux_eq_lem_5348, aux_eq_lem_2728 h, finrank_zmod_eq_lem_6 hQ, finrank_zmod_eq_lem_6 hQ, aux_eq_lem_10729 h, finrank_zmod_eq_lem_4 hQ le]
  ring
theorem finrank_zmod_le_lem (le : B ≤ E) (le' : B' ≤ E) (hC : C ≤ B) (hC' : C ≤ B') :
    aux_sym_273 Q * (finrank (ZMod p) C - finrank (ZMod p) B - finrank (ZMod p) B' + finrank (ZMod p) E) ≤
      aux_sym_6129 (c.aux_sym_4638 (aux_decl_350 Q B) ⊞₂ V') (c.aux_sym_4638 (aux_decl_350 Q B') ⊞₂ V') := by
  have : FiniteDimensional (ZMod p) B := finiteDimensional_of_le le
  have : FiniteDimensional (ZMod p) B' := finiteDimensional_of_le le'
  rw [aux_lem_2193 h, finrank_zmod_eq_lem_6 hQ, finrank_zmod_eq_lem_4 hQ le, finrank_zmod_eq_lem_4 hQ le']
  linarith [(finrank_zmod_le_lem_3 hQ hC hC').trans (aux_le_lem_5466 c (aux_decl_350 Q B) (aux_decl_350 Q B'))]
theorem aux_le_lem_8493 (le : B ≤ E) (hu : u ∈ B) (u0 : u ≠ 0) :
    0 ≤ aux_sym_6129 (c.aux_sym_4638 (Q.F u)) (c.aux_sym_4638 (aux_decl_350 Q B) ⊞₂ V') := by
  have : FiniteDimensional (ZMod p) B := finiteDimensional_of_le le
  have hl : aux_sym_215 u ≤ B := (span_singleton_le_iff_mem u B).mpr hu
  have h1 := finrank_zmod_eq_lem_4 hQ hl
  have h2 := finrank_zmod_eq_lem_4 hQ (hl.trans le)
  rw [aux_eq_lem_9481 hQ u0] at h1 h2; rw [aux_lem_11699 h]
  linarith [aux_le_lem_5466 c (Q.F u) (aux_decl_350 Q B)]
theorem aux_lem_2498 (hu : u ∈ E) (hφ : φ u ≠ 0) :
    aux_sym_6440.aux_sym_9799 (c.aux_sym_4638 (Q.F u)) (c.aux_sym_4638 (aux_decl_350 Q (E ⊓ LinearMap.ker φ)) ⊞₂ V') := by
  have hd : u ∉ E ⊓ LinearMap.ker φ := fun m => hφ m.2
  have u0 : u ≠ 0 := fun e => hφ (e ▸ map_zero φ)
  have hsum := eq_of_zmod_lem_336 hQ hd
  rw [linear_map_eq_lem_23 hu hφ] at hsum
  have hdim := finrank_linear_map_eq_lem_5 (B := E) hu hφ
  have h0 := (of_zmod_lem_154 Q _).aux_sym_8686 hQ hd
  have hu1 := finrank_zmod_eq_lem_4 hQ ((span_singleton_le_iff_mem u E).2 hu)
  rw [aux_eq_lem_9481 hQ u0, finrank_span_singleton u0] at hu1
  have h_step_17637 : aux_sym_6129 (aux_decl_350 Q E) (Q.F u ⊞₂ aux_decl_350 Q (E ⊓ LinearMap.ker φ)) =
      aux_sym_6129 (aux_decl_350 Q E) (Q.F u) + aux_sym_6129 (aux_decl_350 Q E) (aux_decl_350 Q (E ⊓ LinearMap.ker φ)) := by
    rw [← hsum, aux_sym_2604, finrank_zmod_eq_lem_6 hQ, aux_sym_876 _ (Q.F u), hu1, aux_sym_876 (aux_decl_350 Q E),
      finrank_zmod_eq_lem_4 hQ inf_le_left, hdim]; ring
  have hip : aux_sym_6129 (c.aux_sym_4638 (Q.F u)) (c.aux_sym_4638 (aux_decl_350 Q (E ⊓ LinearMap.ker φ))) = 0 := by
    simp only [aux_sym_10020.aux_sym_6129, aux_eq_lem_5348, h.aux_sym_6944 h_step_17637]
    simpa [aux_sym_10020.aux_sym_6129] using h0
  refine aux_eq_zero_lem_249 ?_ ?_
  · rw [← pow_left_inj₀ (aux_sym_6881 _) (aux_sym_6881 _) two_ne_zero, aux_eq_lem_16316 hQ h inf_le_left,
      aux_eq_lem_5348, aux_sym_2657 Q u0, hdim]; ring
  · rw [aux_lem_11699 h, hip, aux_eq_lem_5348, aux_sym_2657 Q u0, hu1]; simp
theorem aux_eq_zero_lem_315 (hu : u ∈ E) (aux_sym_6589 : v ∈ E) (u0 : u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) :
    aux_sym_6129 (c.aux_sym_4638 (Q.F u)) (c.aux_sym_4638 (Q.F v)) = 0 ∧
      aux_sym_6129 (c.aux_sym_4638 (Q.F u)) (c.aux_sym_4638 (aux_decl_350 Q (E ⊓ LinearMap.ker ψ)) ⊞₂ V') = 0 := by
  have ha := (aux_le_lem_4882 Q u0 fun e : v = 0 => h₁ (e ▸ map_zero ψ)).trans
    (aux_le_lem_5466 c (Q.F u) (Q.F v))
  have hb := aux_le_lem_8493 hQ h inf_le_left (⟨hu, h₀⟩ : u ∈ E ⊓ LinearMap.ker ψ) u0
  have hs := (aux_lem_2498 hQ h aux_sym_6589 h₁).aux_le_lem_6218 (c.aux_sym_4638 (Q.F u))
  constructor <;> linarith
theorem linear_map_eq_zero_lem_3 (hu : u ∈ E) (aux_sym_6589 : v ∈ E) (hφ : φ u ≠ 0) (h₀ : ψ u = 0) (h₁ : ψ v ≠ 0) :
    aux_sym_6129 (c.aux_sym_4638 (aux_decl_350 Q (E ⊓ LinearMap.ker φ)) ⊞₂ V')
             (c.aux_sym_4638 (aux_decl_350 Q (E ⊓ LinearMap.ker ψ)) ⊞₂ V') = 0 ∧
      (c.aux_sym_4638 (aux_decl_350 Q (E ⊓ LinearMap.ker φ)) ⊞₂ V') ⊞₂
          (c.aux_sym_4638 (aux_decl_350 Q (E ⊓ LinearMap.ker ψ)) ⊞₂ V') =
        c.aux_sym_4638 (aux_decl_350 Q (E ⊓ LinearMap.ker ψ ⊓ LinearMap.ker φ)) ⊞₂ V' := by
  have hu' : u ∈ E ⊓ LinearMap.ker ψ := ⟨hu, h₀⟩
  have h_step_7180 := finrank_linear_map_eq_lem_5 (B := E) hu hφ
  have h_step_36976 := finrank_linear_map_eq_lem_5 (B := E) aux_sym_6589 h₁
  have aux_sym_9486 := finrank_linear_map_eq_lem_5 hu' hφ
  obtain ⟨h_step_8088, h_step_54460⟩ : E ⊓ LinearMap.ker φ ≤ E ∧ E ⊓ LinearMap.ker ψ ≤ E := ⟨inf_le_left, inf_le_left⟩
  have h_step_748 : E ⊓ LinearMap.ker ψ ⊓ LinearMap.ker φ ≤ E := inf_le_left.trans h_step_54460
  have h_step_45657 := le_inf h_step_748 (inf_le_right : _ ≤ LinearMap.ker φ)
  have lo := finrank_zmod_le_lem hQ h h_step_8088 h_step_54460 h_step_45657 inf_le_left
  have a1 := finrank_zmod_le_lem hQ h h_step_748 h_step_8088 le_rfl h_step_45657
  have a2 := finrank_zmod_le_lem hQ h h_step_748 h_step_54460 le_rfl inf_le_left
  have n1 := aux_eq_lem_16316 hQ h h_step_748
  have aux_sym_6544 := aux_eq_lem_16316 hQ h h_step_8088
  have aux_sym_1186 := aux_eq_lem_16316 hQ h h_step_54460
  have hs := (aux_lem_2498 hQ h hu hφ).aux_le_lem_6218 (c.aux_sym_4638 (aux_decl_350 Q (E ⊓ LinearMap.ker ψ)) ⊞₂ V')
  have h0 := (aux_eq_zero_lem_315 hQ h hu aux_sym_6589 (fun e => hφ (e ▸ map_zero φ)) h₀ h₁).2
  simp only [eq_sub_of_add_eq aux_sym_9486.symm, eq_sub_of_add_eq h_step_7180.symm,
    eq_sub_of_add_eq h_step_36976.symm] at lo a1 a2 n1 aux_sym_6544 aux_sym_1186
  rw [aux_sym_876] at h0; rw [h0, zero_add, aux_sym_876] at hs
  have ho := le_antisymm hs (by linarith)
  refine ⟨ho, (aux_eq_lem_16131 (le_of_pow_le_pow_left₀ two_ne_zero (aux_sym_6881 _) ?_) ?_).symm⟩
  · rw [n1, aux_eq_lem_15214]; linarith
  · rw [aux_eq_lem_15214]; linarith

end aux_sym_4249.aux_sym_1256.Top
