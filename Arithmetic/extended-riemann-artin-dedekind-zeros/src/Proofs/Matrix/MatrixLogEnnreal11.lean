module

public import Proofs.Matrix.MatrixLogEnnreal10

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
      A.aux_sym_57 (aux_decl_764 S S') (Sum.elim 0 a') (aux_decl_764 (aux_sym_10033.aux_sym_3244 U) S') (Sum.elim a₀ a')
        (A.sumDef_134 U a₀ - B)

namespace AuxNs3358
variable {S : A.M.Sub ι} {T : A.M.Sub κ} {B B' : ℝ}

theorem aux_sym_302 {U : A.M.Sub Unit} (hU : U ∈ A.aux_decl_72) :
    A.AuxNs3358 U (A.sumDef_134 (fun _ : Unit => U) 0) :=
  ⟨Unit, inferInstance, fun _ => U, 0, fun _ => hU, fun _ _ => by
    rw [sub_self, aux_sym_10005.aux_eq_lem_13057]
    exact aux_sym_57.aux_sym_89 (Equiv.refl _) aux_sym_10005.aux_eq_lem_1975 fun _ => rfl⟩

theorem empty [IsEmpty ι] (S : A.M.Sub ι) : A.AuxNs3358 S 0 :=
  ⟨ι, inferInstance, fun _ => ⊥, 0, fun _ => A.aux_mem_lem_1256, fun _ _ => by
    rw [aux_eq_zero_lem_686, sub_zero, aux_sym_10005.aux_eq_lem_13290 (aux_sym_10033.aux_sym_3244 _) S]
    exact aux_sym_57.aux_sym_89 (Equiv.refl _) aux_sym_10005.aux_eq_lem_1975 fun _ => rfl⟩

theorem aux_lem_12247 (h : A.AuxNs3358 S B) (hT : ∀ {μ : Type} [Fintype μ] (S' : A.M.Sub μ) (a' : μ → ℝ),
    A.aux_sym_57 (aux_decl_764 T S') (Sum.elim 0 a') (aux_decl_764 S S') (Sum.elim 0 a') 0) : A.AuxNs3358 T B := by
  obtain ⟨ν, _, U, a₀, hU, hL⟩ := h
  exact ⟨ν, inferInstance, U, a₀, hU, fun S' a' =>
    ((hT S' a').trans (hL S' a')).mono (zero_add _).ge⟩

theorem aux_decl_290 (h : A.AuxNs3358 S B) (e : ι ≃ κ) : A.AuxNs3358 (aux_decl_290 e S) B :=
  h.aux_lem_12247 fun _ _ => aux_sym_57.left e.symm (aux_sym_10005.aux_eq_lem_13609 rfl) fun _ => rfl

theorem flat {Q : A.M.Sub (ι ⊕ κ)} (h : A.AuxNs3358 Q B) : A.AuxNs3358 (flat Q) B :=
  h.aux_lem_12247 fun _ _ => aux_sym_57.flat Q

theorem aux_sym_8652 {Q : A.M.Sub (ι ⊕ κ)} (h : A.AuxNs3358 Q B) : A.AuxNs3358 (aux_sym_8652 Q) B :=
  h.aux_lem_12247 fun _ _ => aux_sym_57.aux_sym_8652 Q

theorem aux_decl_764 (h : A.AuxNs3358 S B) (h' : A.AuxNs3358 T B') : A.AuxNs3358 (aux_decl_764 S T) (B + B') := by
  obtain ⟨ν, _, U, a₀, hU, hL⟩ := h
  obtain ⟨ν', _, U', h_step_29319, hU', hL'⟩ := h'
  refine ⟨ν' ⊕ ν, inferInstance, Sum.elim U' U, Sum.elim h_step_29319 a₀, ?_, fun S' a' => ?_⟩
  · rintro (j | j)
    exacts [hU' j, hU j]
  · rw [aux_sym_10005.aux_eq_lem_9513, aux_eq_lem_888, ← Sum.elim_zero_zero]
    refine ((((aux_sym_57.aux_lem_58.trans (hL _ _)).trans aux_sym_57.swap).trans (hL' _ _)).trans
      aux_sym_57.aux_lem_24480).mono ?_
    linarith

theorem aux_sym_5050 (h : A.AuxNs3358 S B) (n : ℕ) : A.AuxNs3358 (aux_sym_5050 n S) (n * B) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    exact empty _
  | succ n ih =>
    rw [← aux_sym_10005.aux_eq_lem_11510, Nat.cast_succ, add_one_mul, add_comm (_ * B)]
    exact (h.aux_decl_764 ih).aux_decl_290 _

theorem aux_sym_4418 (h : A.AuxNs3358 S B) {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) :
    ∃ B', A.AuxNs3358 (aux_sym_4418 g S) B' := by
  obtain ⟨ν, _, U, a₀, hU, hL⟩ := h
  obtain ⟨r, hr⟩ := Finite.exists_le fun p : κ × ι => Real.log |(g p.1 p.2 : ℝ)|
  refine ⟨A.sumDef_134 (Sum.elim U fun _ : κ => ⊥) (Sum.elim (fun j => a₀ j + r) 0) -
      (-matrixLogFinsetDef g - r * aux_sym_3844.aux_sym_6360 S + (A.sumDef_134 U a₀ - B) + r * aux_sym_3844.aux_sym_6360 (aux_sym_10033.aux_sym_3244 U)),
    ν ⊕ κ, inferInstance, Sum.elim U fun _ => ⊥, Sum.elim (fun j => a₀ j + r) 0, ?_,
    fun S' a' => ?_⟩
  · rintro (j | j)
    exacts [hU j, A.aux_mem_lem_1256]
  rw [sub_sub_cancel, aux_sym_10005.aux_eq_lem_9513, aux_sym_10005.aux_eq_lem_12432]
  refine ((((((aux_sym_57.aux_decl_172 (a := fun _ => r) hg fun k i _ => by simpa using hr (k, i)).trans
    aux_sym_57.aux_lem_58).trans
    (aux_sym_57.shift (-r) (a' := Sum.elim 0 (Sum.elim (fun _ => -r) fun m => a' m - r)) ?_)).trans
    (hL _ _)).trans (aux_sym_57.shift r ?_)).trans aux_sym_57.aux_lem_24480).mono (le_of_eq ?_)
  iterate 2 rintro (_ | _ | _) <;> simp [sub_eq_add_neg]
  simp only [aux_sym_3844.aux_eq_lem_431]
  ring

theorem bound (h : A.AuxNs3358 S B) {V : μ → A.M.Sub Unit} (hV : ∀ j, V j ∈ A.aux_decl_72) {c : μ → ℝ} {X y}
    (hc : A.AuxNs2679 (ι ⊕ μ) (aux_sym_279.aux_decl_764 S (aux_sym_10033.aux_sym_3244 V)) (Sum.elim 0 c) 0 X y) :
    X ≠ ∞ ∧ X.toReal + y - A.sumDef_134 V c ≤ B := by
  obtain ⟨ν, _, U, a₀, hU, hL⟩ := h
  obtain ⟨X', y', hX, hy, hc'⟩ := hL (aux_sym_10033.aux_sym_3244 V) c X y hc
  rw [← aux_sym_10005.aux_eq_lem_9513] at hc'
  obtain ⟨aux_sym_8036, hle⟩ := hc'.aux_le_lem_613 (by rintro (j | j); exacts [hU j, hV j])
  rw [aux_eq_lem_888] at hle
  have := ENNReal.toReal_mono aux_sym_8036 hX
  exact ⟨ne_top_of_le_ne_top aux_sym_8036 hX, by linarith⟩

theorem aux_ne_lem_17 {Q : A.M.Sub (ι ⊕ κ)} (h : A.AuxNs3358 Q B) : A.auxDef_10820 (aux_sym_2340 ι κ) Q ≠ ∞ := by
  obtain ⟨X₁, h₁⟩ := AuxNs2679.aux_lem_33068 (aux_sym_279.flat Q) 0
  obtain ⟨X₂, h₂⟩ := AuxNs2679.aux_lem_33068 (aux_sym_279.aux_sym_8652 Q) 0
  obtain ⟨X, hX, hQ⟩ := h₁.aux_lem_140 h₂
  rw [Sum.elim_zero_zero] at hQ
  have hc := hQ.aux_sym_89 (Equiv.sumEmpty (ι ⊕ κ) Empty).symm
    (aux_sym_10005.aux_eq_lem_13609 (aux_sym_10005.aux_eq_lem_12032 (S := Q) (T := aux_sym_10033.aux_sym_3244 fun _ : Empty => ⊥)))
    (b := Sum.elim 0 0) (by rintro (i | i) <;> rfl)
  exact ne_top_of_le_ne_top (h.bound (fun j : Empty => j.elim) hc).1
    ((le_add_self.trans le_self_add).trans hX)

end AuxNs3358

theorem aux_exists_lem_13 {S : A.M.Sub ι} (h : A.AuxNs457 S) : ∃ B, A.AuxNs3358 S B :=
  of_matrix_lem_379 (P := fun _ _ S => ∃ B, A.AuxNs3358 S B) (fun _ hU => ⟨_, AuxNs3358.aux_sym_302 hU⟩)
    (fun _ _ _ _ ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, h.aux_decl_764 h'⟩) (fun e _ _ ⟨B, h⟩ => ⟨B, h.aux_decl_290 e⟩)
    (fun _ _ _ hg ⟨_, h⟩ => h.aux_sym_4418 hg) (fun _ _ ⟨B, h⟩ => ⟨⟨B, h.flat⟩, ⟨B, h.aux_sym_8652⟩⟩) h

theorem matrix_le_lem_2 [DecidableEq ι] (t : Matrix κ ι ℤ) (S : A.M.Sub ι) :
    A.auxDef_10820 t S ≤ A.auxDef_10820 (aux_sym_2340 κ ι) (aux_sym_4418 (Matrix.fromRows t (1 : Matrix ι ι ℤ)) S) := by
  have hs : Matrix.fromCols (0 : Matrix ι κ ℤ) (1 : Matrix ι ι ℤ) *
      Matrix.fromRows t (1 : Matrix ι ι ℤ) = 1 := by
    simp [Matrix.fromCols_mul_fromRows]
  refine ENNReal.tsum_le_tsum fun ℓ => ?_
  gcongr
  have := A.le_of_matrix_lem_185 ℓ (aux_sym_2340 κ ι) (Matrix.fromRows t 1) S
  rwa [aux_sym_10005.matrix_eq_lem_36, A.eq_zero_of_matrix_lem_19 ℓ hs, add_zero] at this

end aux_sym_279
end aux_sym_4249
