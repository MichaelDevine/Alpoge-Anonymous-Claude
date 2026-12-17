module

public import Proofs.Matrix.MatrixLogEnnreal3

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
namespace aux_sym_279
open aux_sym_10005
variable {A : aux_sym_279} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

variable (A) in
def AuxNs3358 (S : A.M.Sub ι) (B : ℝ) : Prop :=
  ∃ (ν : Type) (_ : Fintype ν) (U : ν → A.M.Sub Unit) (a₀ : ν → ℝ), (∀ j, U j ∈ A.aux_decl_72) ∧
    ∀ {μ : Type} [Fintype μ] (S' : A.M.Sub μ) (a' : μ → ℝ),
      A.aux_sym_57 (aux_decl_764 S S') (Sum.elim 0 a') (aux_decl_764 (aux_sym_10033.aux_sym_3244 U) S') (Sum.elim a₀ a') (A.sumDef_134 U a₀ - B)

namespace AuxNs3358
variable {S : A.M.Sub ι} {T : A.M.Sub κ} {B B' : ℝ}

theorem aux_sym_302 {U : A.M.Sub Unit} (hU : U ∈ A.aux_decl_72) : A.AuxNs3358 U (A.sumDef_134 (fun _ : Unit => U) 0) := by
  refine ⟨Unit, inferInstance, fun _ => U, 0, fun _ => hU, fun S' a' => ?_⟩
  rw [aux_eq_lem_13057, sub_self]
  exact aux_sym_57.aux_sym_89 (Equiv.refl _) aux_eq_lem_1975 fun _ => rfl

theorem empty [IsEmpty ι] (S : A.M.Sub ι) : A.AuxNs3358 S 0 := by
  refine ⟨ι, inferInstance, isEmptyElim, 0, isEmptyElim, fun S' a' => ?_⟩
  rw [aux_eq_zero_lem_686, sub_self, aux_eq_lem_13290 (aux_sym_10033.aux_sym_3244 _) S]
  exact aux_sym_57.aux_sym_89 (Equiv.refl _) aux_eq_lem_1975 fun _ => rfl

theorem aux_lem_12247 (h : A.AuxNs3358 S B) (hT : ∀ {μ : Type} [Fintype μ] (S' : A.M.Sub μ) (a' : μ → ℝ),
    A.aux_sym_57 (aux_decl_764 T S') (Sum.elim 0 a') (aux_decl_764 S S') (Sum.elim 0 a') 0) : A.AuxNs3358 T B := by
  obtain ⟨ν, _, U, a₀, hU, h⟩ := h
  exact ⟨ν, inferInstance, U, a₀, hU, fun S' a' => ((hT S' a').trans (h S' a')).mono (by simp)⟩

theorem aux_decl_290 (h : A.AuxNs3358 S B) (e : ι ≃ κ) : A.AuxNs3358 (aux_decl_290 e S) B :=
  h.aux_lem_12247 fun _ _ => aux_sym_57.left e.symm (aux_eq_lem_13609 rfl) fun _ => rfl

theorem flat {Q : A.M.Sub (ι ⊕ κ)} (h : A.AuxNs3358 Q B) : A.AuxNs3358 (flat Q) B := h.aux_lem_12247 fun _ _ => aux_sym_57.flat Q

theorem aux_sym_8652 {Q : A.M.Sub (ι ⊕ κ)} (h : A.AuxNs3358 Q B) : A.AuxNs3358 (aux_sym_8652 Q) B := h.aux_lem_12247 fun _ _ => aux_sym_57.aux_sym_8652 Q

theorem aux_decl_764 (h : A.AuxNs3358 S B) (h' : A.AuxNs3358 T B') : A.AuxNs3358 (aux_decl_764 S T) (B + B') := by
  obtain ⟨ν, _, U, a, hU, h⟩ := h
  obtain ⟨ν', _, U', a', hU', h'⟩ := h'
  refine ⟨ν' ⊕ ν, inferInstance, Sum.elim U' U, Sum.elim a' a, Sum.forall.2 ⟨hU', hU⟩, fun V c => ?_⟩
  rw [aux_eq_lem_9513, aux_eq_lem_888, ← Sum.elim_zero_zero]
  refine ((((aux_sym_57.aux_lem_58.trans (h _ _)).trans aux_sym_57.swap).trans (h' _ _)).trans aux_sym_57.aux_lem_24480).mono ?_
  linarith

theorem aux_sym_5050 (h : A.AuxNs3358 S B) (n : ℕ) : A.AuxNs3358 (aux_sym_5050 n S) (n * B) := by
  induction n with
  | zero => simpa using empty (aux_sym_279.aux_sym_5050 0 S)
  | succ n ih =>
    rw [← aux_eq_lem_11510, Nat.cast_succ, add_mul, one_mul, add_comm _ B]
    exact (h.aux_decl_764 ih).aux_decl_290 _

theorem aux_sym_4418 (h : A.AuxNs3358 S B) {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) : ∃ B', A.AuxNs3358 (aux_sym_4418 g S) B' := by
  obtain ⟨ν, _, U, a, hU, h⟩ := h
  obtain ⟨r, hr⟩ := Finite.exists_le fun p : κ × ι => Real.log |(g p.1 p.2 : ℝ)|
  let U' : ν ⊕ κ → A.M.Sub Unit := Sum.elim U fun _ => ⊥
  let a' : ν ⊕ κ → ℝ := Sum.elim (fun j => a j + r) 0
  let d : ℝ := -matrixLogFinsetDef g - r * aux_sym_3844.aux_sym_6360 S + (A.sumDef_134 U a - B) + r * aux_sym_3844.aux_sym_6360 (aux_sym_10033.aux_sym_3244 U)
  refine ⟨A.sumDef_134 U' a' - d, ν ⊕ κ, inferInstance, U', a', Sum.forall.2 ⟨hU, fun _ => A.aux_mem_lem_1256⟩,
    fun V c => ?_⟩
  have gate : A.aux_sym_57 (aux_sym_279.aux_decl_764 (aux_sym_279.aux_sym_4418 g S) V) (Sum.elim 0 c) (aux_sym_279.aux_decl_764 S (aux_sym_279.aux_decl_764 ⊥ V))
      (Sum.elim (fun _ => r) (Sum.elim 0 c)) (-matrixLogFinsetDef g + 0) :=
    (aux_sym_57.aux_decl_172 hg fun k i _ => by simpa using hr (k, i)).trans aux_sym_57.aux_lem_58
  have down : A.aux_sym_57 (aux_sym_279.aux_decl_764 S (aux_sym_279.aux_decl_764 (⊥ : A.M.Sub κ) V)) (Sum.elim (fun _ => r) (Sum.elim 0 c)) _
      (Sum.elim 0 (Sum.elim (fun _ => -r) fun j => c j - r)) _ :=
    aux_sym_57.shift (-r) (by rintro (i | i | i) <;> simp [sub_eq_add_neg])
  have up : A.aux_sym_57 (aux_sym_279.aux_decl_764 (aux_sym_10033.aux_sym_3244 U) (aux_sym_279.aux_decl_764 (⊥ : A.M.Sub κ) V))
      (Sum.elim a (Sum.elim (fun _ => -r) fun j => c j - r)) _ (Sum.elim (fun j => a j + r) (Sum.elim 0 c)) _ :=
    aux_sym_57.shift r (by rintro (i | i | i) <;> simp)
  rw [aux_eq_lem_9513, aux_eq_lem_12432]
  refine ((((gate.trans down).trans (h _ _)).trans up).trans aux_sym_57.aux_lem_24480).mono (le_of_eq ?_)
  simp only [d, aux_sym_3844.aux_eq_lem_431]
  ring

theorem bound (h : A.AuxNs3358 S B) {V : μ → A.M.Sub Unit} (hV : ∀ j, V j ∈ A.aux_decl_72) {c : μ → ℝ} {X y}
    (hc : A.AuxNs2679 (ι ⊕ μ) (aux_sym_279.aux_decl_764 S (aux_sym_10033.aux_sym_3244 V)) (Sum.elim 0 c) 0 X y) :
    X ≠ ∞ ∧ X.toReal + y - A.sumDef_134 V c ≤ B := by
  obtain ⟨ν, _, U, a, hU, h⟩ := h
  obtain ⟨X', y', hX, hy, hc'⟩ := h _ _ X y hc
  rw [← aux_eq_lem_9513] at hc'
  obtain ⟨hX', hle⟩ := hc'.aux_le_lem_613 (Sum.forall.2 ⟨hU, hV⟩)
  rw [aux_eq_lem_888] at hle
  have := ENNReal.toReal_mono hX' hX
  exact ⟨ne_top_of_le_ne_top hX' hX, by linarith⟩

theorem aux_ne_lem_17 {Q : A.M.Sub (ι ⊕ κ)} (h : A.AuxNs3358 Q B) : A.auxDef_10820 (aux_sym_2340 ι κ) Q ≠ ∞ := by
  obtain ⟨X', h'⟩ := AuxNs2679.aux_lem_33068 (aux_sym_279.flat Q) 0
  obtain ⟨X, h₀⟩ := AuxNs2679.aux_lem_33068 (aux_sym_279.aux_sym_8652 Q) 0
  obtain ⟨X'', hX, hc⟩ := h'.aux_lem_140 h₀
  rw [Sum.elim_zero_zero] at hc
  have hc' := hc.aux_sym_89 (T := aux_sym_279.aux_decl_764 Q (aux_sym_10033.aux_sym_3244 (isEmptyElim : Empty → A.M.Sub Unit)))
    (b := Sum.elim 0 0) (Equiv.sumEmpty _ Empty).symm (aux_eq_lem_13609 aux_eq_lem_12032) (by rintro (i | i) <;> rfl)
  exact ne_top_of_le_ne_top (h.bound isEmptyElim hc').1 ((le_add_self.trans le_self_add).trans hX)

end AuxNs3358

theorem aux_exists_lem_13 {S : A.M.Sub ι} (h : A.AuxNs457 S) : ∃ B, A.AuxNs3358 S B := by
  refine of_matrix_lem_379 (P := fun ι _ S => ∃ B, A.AuxNs3358 S B) ?_ ?_ ?_ ?_ ?_ h
  · exact fun U hU => ⟨_, AuxNs3358.aux_sym_302 hU⟩
  · rintro ι κ _ _ S S' - - ⟨B, h⟩ ⟨B', h'⟩
    exact ⟨_, h.aux_decl_764 h'⟩
  · rintro ι κ _ _ e S - ⟨B, h⟩
    exact ⟨_, h.aux_decl_290 e⟩
  · rintro ι κ _ _ g S - hg ⟨B, h⟩
    exact h.aux_sym_4418 hg
  · rintro ι κ _ _ S - ⟨B, h⟩
    exact ⟨⟨_, h.flat⟩, _, h.aux_sym_8652⟩

theorem matrix_le_lem_2 [DecidableEq ι] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.auxDef_10820 t S ≤ A.auxDef_10820 (aux_sym_2340 κ ι) (aux_sym_4418 (Matrix.fromRows t (1 : Matrix ι ι ℤ)) S) := by
  refine ENNReal.tsum_le_tsum fun ℓ => mul_le_mul_right ?_ _
  have split : Matrix.fromCols (0 : Matrix ι κ ℤ) (1 : Matrix ι ι ℤ) *
      Matrix.fromRows t (1 : Matrix ι ι ℤ) = 1 := by
    simp [Matrix.fromCols_mul_fromRows]
  have := le_of_matrix_lem_185 ℓ (aux_sym_2340 κ ι) (Matrix.fromRows t (1 : Matrix ι ι ℤ)) S
  rwa [matrix_eq_lem_36, eq_zero_of_matrix_lem_19 ℓ split, add_zero] at this

end aux_sym_279
end aux_sym_4249
