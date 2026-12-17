module
public import Proofs.Matrix.MatrixEnnrealNnrealDefs
public import Proofs.Matrix.MatrixIdealPrimeExists

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace aux_sym_9833.Field
open aux_sym_4249

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

section h_step_35937
variable {R : Type} [CommRing R] {M : AuxStruct318.{0} R} {ι : Type} [Fintype ι]

theorem aux_eq_lem_2032 (A B : M.toAuxStruct26.Sub ι) : M.rel (A ⊔ B) B = M.rel A B := by
  classical
  have h := M.rel_map (1 : Matrix ι ι R) A B
  simpa only [AuxStruct26.Sub.aux_lem_78, AuxStruct26.Sub.aux_lem_27450] using h

theorem aux_le_lem_6658 {A A' : M.toAuxStruct26.Sub ι} (h : A ≤ A') (B : M.toAuxStruct26.Sub ι) : M.rel A B ≤ M.rel A' B := by
  calc M.rel A B ≤ M.rel A A' + M.rel A' B := M.aux_le_lem_7259 A A' B
    _ = M.rel A' B := by rw [M.aux_sym_7315 h, zero_add]

theorem aux_le_lem_3213 (A : M.toAuxStruct26.Sub ι) {B B' : M.toAuxStruct26.Sub ι} (h : B ≤ B') : M.rel A B' ≤ M.rel A B := by
  calc M.rel A B' ≤ M.rel A B + M.rel B B' := M.aux_le_lem_7259 A B B'
    _ = M.rel A B := by rw [M.aux_sym_7315 h, add_zero]

theorem aux_le_lem_3682 (A A' B : M.toAuxStruct26.Sub ι) : M.rel (A ⊔ A') B ≤ M.rel A B + M.rel A' B := by
  rw [← aux_eq_lem_2032 (A ⊔ A') B, sup_assoc, M.rel_add (le_sup_right : B ≤ A' ⊔ B) le_sup_right,
    aux_eq_lem_2032, aux_eq_lem_2032]
  exact add_le_add (aux_le_lem_3213 A le_sup_right) le_rfl

theorem aux_le_lem_6889 (A B B' : M.toAuxStruct26.Sub ι) : M.rel A (B ⊓ B') ≤ M.rel A B + M.rel A B' := by
  rw [← M.fld_2898 A (B ⊓ B')]
  calc M.rel A (A ⊓ (B ⊓ B')) ≤ M.rel A (A ⊓ B) + M.rel (A ⊓ B) (A ⊓ (B ⊓ B')) := M.aux_le_lem_7259 _ _ _
    _ = M.rel A B + M.rel (A ⊓ B) B' := by rw [M.fld_2898, ← inf_assoc, M.fld_2898]
    _ ≤ M.rel A B + M.rel A B' := add_le_add le_rfl (aux_le_lem_6658 inf_le_left B')

theorem aux_eq_lem_12186 (A : M.toAuxStruct26.Sub ι) {B C : M.toAuxStruct26.Sub ι} (h : B ≤ C) : M.rel (A ⊔ B) C = M.rel A C := by
  rw [← aux_eq_lem_2032 (A ⊔ B) C, sup_assoc, sup_eq_right.2 h, aux_eq_lem_2032]

end h_step_35937

theorem aux_eq_lem_12995 {R : Type} [CommRing R] {M : AuxStruct26.{0} R} {ι : Type} [Fintype ι] {a c : M.Sub ι} (b : M.Sub ι)
    (h : a ≤ c) : (a ⊔ b) ⊓ c = a ⊔ b ⊓ c := by
  apply Subtype.ext
  simp only [AuxStruct26.Sub.aux_eq_lem_33, AuxStruct26.Sub.aux_eq_lem_241]
  exact sup_inf_assoc_of_le _ (AuxStruct26.Sub.aux_iff_lem_16.1 h)

section Stable
variable (T : aux_sym_223) (ω : Module.Basis D ℤ O) {κ : Type} [Fintype κ] [DecidableEq κ]

theorem aux_lem_26153 {S S' : T.Sub (κ × D)} (h : auxDef_13445 T ω S) (h' : auxDef_13445 T ω S') :
    auxDef_13445 T ω (S ⊔ S') := fun a => by
  unfold matrixDef_268 matrixDef_296 at *
  rw [AuxStruct26.Sub.of_matrix_lem_4]
  exact sup_le_sup (h a) (h' a)

theorem aux_lem_22300 {S S' : T.Sub (κ × D)} (h : auxDef_13445 T ω S) (h' : auxDef_13445 T ω S') :
    auxDef_13445 T ω (S ⊓ S') := fun a => by
  unfold matrixDef_268 matrixDef_296 at *
  exact le_inf ((AuxStruct26.Sub.aux_lem_91 _ inf_le_left).trans (h a)) ((AuxStruct26.Sub.aux_lem_91 _ inf_le_right).trans (h' a))

theorem aux_lem_24393 : auxDef_13445 T ω (⊥ : T.Sub (κ × D)) := fun a => by
  unfold matrixDef_268 matrixDef_296; rw [AuxStruct26.Sub.eq_of_matrix_lem_14]

end Stable

namespace AuxNs5775
variable {T : aux_sym_223} {ω : Module.Basis D ℤ O} {f : ℕ} (h_step_21536 : AuxNs5775 T ω f) {κ : Type} [Fintype κ]

theorem aux_lem_30144 [DecidableEq κ] (A : h_step_21536.Q.toAuxStruct26.Sub κ) : auxDef_13445 T ω (h_step_21536.J κ A) :=
  (h_step_21536.fld_1459 (h_step_21536.J κ A)).1 ⟨A, rfl⟩

theorem aux_eq_lem_13256 [DecidableEq κ] {S : T.Sub (κ × D)} (h : auxDef_13445 T ω S) : ∃ A, h_step_21536.J κ A = S :=
  (h_step_21536.fld_1459 S).2 h

theorem aux_eq_lem_515 (A B : h_step_21536.Q.toAuxStruct26.Sub κ) : h_step_21536.J κ (A ⊔ B) = h_step_21536.J κ A ⊔ h_step_21536.J κ B := by
  classical
  obtain ⟨X, hX⟩ := h_step_21536.aux_eq_lem_13256 (aux_lem_26153 T ω (h_step_21536.aux_lem_30144 A) (h_step_21536.aux_lem_30144 B))
  apply le_antisymm
  · rw [← hX]
    refine (h_step_21536.J κ).le_iff_le.2 (sup_le ((h_step_21536.J κ).le_iff_le.1 ?_) ((h_step_21536.J κ).le_iff_le.1 ?_)) <;> rw [hX]
    exacts [le_sup_left, le_sup_right]
  · exact sup_le ((h_step_21536.J κ).monotone le_sup_left) ((h_step_21536.J κ).monotone le_sup_right)

theorem aux_eq_lem_11115 (A B : h_step_21536.Q.toAuxStruct26.Sub κ) : h_step_21536.J κ (A ⊓ B) = h_step_21536.J κ A ⊓ h_step_21536.J κ B := by
  classical
  obtain ⟨X, hX⟩ := h_step_21536.aux_eq_lem_13256 (aux_lem_22300 T ω (h_step_21536.aux_lem_30144 A) (h_step_21536.aux_lem_30144 B))
  apply le_antisymm
  · exact le_inf ((h_step_21536.J κ).monotone inf_le_left) ((h_step_21536.J κ).monotone inf_le_right)
  · rw [← hX]
    refine (h_step_21536.J κ).le_iff_le.2 (le_inf ((h_step_21536.J κ).le_iff_le.1 ?_) ((h_step_21536.J κ).le_iff_le.1 ?_)) <;> rw [hX]
    exacts [inf_le_left, inf_le_right]

theorem aux_eq_lem_322 : h_step_21536.J κ ⊥ = ⊥ := by
  classical
  obtain ⟨X, hX⟩ := h_step_21536.aux_eq_lem_13256 (aux_lem_24393 T ω (κ := κ))
  exact le_antisymm (((h_step_21536.J κ).monotone bot_le).trans hX.le) bot_le

open Classical in
def auxDef_13705 (S : T.Sub (κ × D)) : h_step_21536.Q.toAuxStruct26.Sub κ := if h : ∃ A, h_step_21536.J κ A = S then h.choose else ⊥

theorem aux_eq_lem_2246 [DecidableEq κ] {S : T.Sub (κ × D)} (h : auxDef_13445 T ω S) : h_step_21536.J κ (h_step_21536.auxDef_13705 S) = S := by
  have h' := h_step_21536.aux_eq_lem_13256 h
  unfold auxDef_13705
  rw [dif_pos h']
  exact h'.choose_spec

theorem aux_lem_343 (hf : 0 < f) (A B : h_step_21536.Q.toAuxStruct26.Sub κ) :
    h_step_21536.Q.rel A B = (f : ℝ≥0∞)⁻¹ * T.rel (h_step_21536.J κ A) (h_step_21536.J κ B) := by
  have h0 : (f : ℝ≥0∞) ≠ 0 := by exact_mod_cast hf.ne'
  rw [h_step_21536.ennreal_nnreal_fld, ← mul_assoc, ENNReal.inv_mul_cancel h0 (ENNReal.natCast_ne_top f), one_mul]

theorem aux_iff_lem_350 (hf : 0 < f) (A B : h_step_21536.Q.toAuxStruct26.Sub κ) :
    h_step_21536.Q.rel A B ≠ ∞ ↔ T.rel (h_step_21536.J κ A) (h_step_21536.J κ B) ≠ ∞ := by
  have h0 : (f : ℝ≥0∞) ≠ 0 := by exact_mod_cast hf.ne'
  rw [h_step_21536.ennreal_nnreal_fld]
  constructor
  · intro h
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top f) h
  · intro h h'
    exact h (by rw [h', ENNReal.mul_top h0])

theorem tendsto_nhds_lem_214 {α : Type} {l : Filter α} (hf : 0 < f) (A B : α → h_step_21536.Q.toAuxStruct26.Sub κ)
    (h : Tendsto (fun a => T.rel (h_step_21536.J κ (A a)) (h_step_21536.J κ (B a))) l (𝓝 0)) :
    Tendsto (fun a => h_step_21536.Q.rel (A a) (B a)) l (𝓝 0) := by
  simp_rw [h_step_21536.aux_lem_343 hf]
  have := ENNReal.Tendsto.const_mul h (Or.inr (ENNReal.inv_ne_top.2 (show (f : ℝ≥0∞) ≠ 0 by exact_mod_cast hf.ne')))
  simpa using this

end AuxNs5775

end aux_sym_9833.Field
