module
public import Proofs.Matrix.MatrixLogEnnreal13

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
namespace aux_sym_279
namespace AuxNs4840
variable {A : aux_sym_279} {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] {α s s' : ℝ}

omit [Fintype ι] in
private theorem aux_mem_lem_2537 (S : A.M.Sub ι) : (fun _ : ι => (0 : A.M.W)) ∈ S.1 := S.1.zero_mem

private theorem aux_eq_lem_14723 (S : A.M.Sub ι) (T : A.M.Sub κ) : flat (aux_decl_764 S T) = T :=
  aux_eq_lem_3783 fun x => by
    rw [aux_iff_lem_1693, aux_iff_lem_229]
    simp [aux_mem_lem_2537]

private theorem aux_eq_lem_1723 (S : A.M.Sub ι) (T : A.M.Sub κ) : aux_sym_8652 (aux_decl_764 S T) = S :=
  aux_eq_lem_3783 fun x => by
    rw [aux_iff_lem_293]
    constructor
    · rintro ⟨z, hz⟩
      exact ((aux_iff_lem_229 _ _ _).1 hz).1
    · intro hx
      exact ⟨0, (aux_iff_lem_229 _ _ _).2 ⟨hx, aux_mem_lem_2537 T⟩⟩

private theorem aux_eq_lem_12609 (S : A.M.Sub ι) (T : A.M.Sub κ) : aux_sym_3844.aux_sym_6360 (aux_decl_764 S T) = aux_sym_3844.aux_sym_6360 S + aux_sym_3844.aux_sym_6360 T := by
  have h := aux_eq_lem_12018 (aux_decl_764 S T)
  rw [aux_eq_lem_14723, aux_eq_lem_1723] at h
  linarith

theorem aux_lem_3315 {S : A.M.Sub ι} {T : A.M.Sub κ} (hS : A.AuxNs4499 S α s) (hT : A.AuxNs4499 T α s') :
    A.AuxNs4499 (aux_decl_764 S T) α (s + s') := by
  have h1 : A.AuxNs4499 (flat (aux_decl_764 S T)) α s' := by rw [aux_eq_lem_14723]; exact hT
  have h2 : A.AuxNs4499 (aux_sym_8652 (aux_decl_764 S T)) α s := by rw [aux_eq_lem_1723]; exact hS
  exact (AuxNs4499.aux_lem_140 h1 h2).mono (by linarith [ENNReal.toReal_nonneg (a := A.auxDef_10820 (aux_sym_2340 ι κ) (aux_decl_764 S T))])

def auxDef_4806 (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) : A.M.Sub ((ι ⊕ μ) ⊕ (κ ⊕ ν)) :=
  aux_decl_290 (Equiv.sumSumSumComm ι κ μ ν) (aux_decl_764 X (aux_decl_764 Y Z))

theorem aux_iff_lem_1608 (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) (x : ι ⊕ μ → A.M.W)
    (z : κ ⊕ ν → A.M.W) : Sum.elim x z ∈ (auxDef_4806 X Y Z).1 ↔
      Sum.elim (fun i => x (.inl i)) (fun k => z (.inl k)) ∈ X.1 ∧ (fun m => x (.inr m)) ∈ Y.1 ∧
        (fun n => z (.inr n)) ∈ Z.1 := by
  have h : (fun j => Sum.elim x z (Equiv.sumSumSumComm ι κ μ ν (.inl j))) =
      Sum.elim (fun i => x (.inl i)) (fun k => z (.inl k)) := by
    funext j; cases j <;> rfl
  rw [auxDef_4806, aux_iff_lem_1709, aux_iff_lem_229, aux_iff_lem_229, h]
  rfl

theorem aux_eq_lem_12820 (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) :
    flat (auxDef_4806 X Y Z) = aux_decl_764 (flat X) Z :=
  aux_eq_lem_3783 fun z => by
    rw [aux_iff_lem_1693, aux_iff_lem_1608, aux_iff_lem_229, aux_iff_lem_1693]
    simp [aux_mem_lem_2537]

theorem aux_eq_lem_4945 (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) :
    aux_sym_8652 (auxDef_4806 X Y Z) = aux_decl_764 (aux_sym_8652 X) Y :=
  aux_eq_lem_3783 fun x => by
    rw [aux_iff_lem_293, aux_iff_lem_229, aux_iff_lem_293]
    constructor
    · rintro ⟨z, hz⟩
      rw [aux_iff_lem_1608] at hz
      exact ⟨⟨fun k => z (.inl k), hz.1⟩, hz.2.1⟩
    · rintro ⟨⟨z, hz⟩, hy⟩
      refine ⟨Sum.elim z 0, ?_⟩
      rw [aux_iff_lem_1608]
      exact ⟨hz, hy, aux_mem_lem_2537 Z⟩

private theorem aux_eq_lem_9493 (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) :
    A.auxDef_10820 (aux_sym_2340 (ι ⊕ μ) (κ ⊕ ν)) (auxDef_4806 X Y Z) = A.auxDef_10820 (aux_sym_2340 ι κ) X + A.auxDef_10820 (aux_sym_2340 μ ν) (aux_decl_764 Y Z) := by
  have e1 : ∀ i, Equiv.sumSumSumComm ι κ μ ν (.inl (.inl i)) = .inl (.inl i) := fun _ => rfl
  have e2 : ∀ i, Equiv.sumSumSumComm ι κ μ ν (.inl (.inr i)) = .inr (.inl i) := fun _ => rfl
  have aux_sym_7858 : ∀ i, Equiv.sumSumSumComm ι κ μ ν (.inr (.inl i)) = .inl (.inr i) := fun _ => rfl
  have aux_sym_755 : ∀ i, Equiv.sumSumSumComm ι κ μ ν (.inr (.inr i)) = .inr (.inr i) := fun _ => rfl
  have h : ∀ k i, aux_sym_2340 (ι ⊕ μ) (κ ⊕ ν) ((Equiv.refl _) k) (Equiv.sumSumSumComm ι κ μ ν i) =
      Matrix.fromBlocks (aux_sym_2340 ι κ) 0 0 (aux_sym_2340 μ ν) k i := by
    rintro (k | k) ((i | i) | (i | i)) <;> simp only [Equiv.refl_apply] <;>
      (first | rw [e1] | rw [e2] | rw [aux_sym_7858] | rw [aux_sym_755]) <;> simp [aux_sym_2340, Matrix.fromBlocks] <;> split_ifs <;> simp_all
  rw [auxDef_4806, eq_of_matrix_lem_486 _ _ h, matrix_eq_lem_153]

theorem aux_le_lem_9457 (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) :
    A.auxDef_10820 (aux_sym_2340 ι κ) X ≤ A.auxDef_10820 (aux_sym_2340 _ _) (auxDef_4806 X Y Z) := by
  rw [aux_eq_lem_9493]
  exact le_self_add

theorem aux_lem_28601 {X : A.M.Sub (ι ⊕ κ)} {Y : A.M.Sub μ} {Z : A.M.Sub ν} (hX : A.AuxNs457 X) (hY : A.AuxNs457 Y)
    (aux_sym_5944 : A.AuxNs457 Z) (hopen : A.AuxNs4499 (aux_decl_764 (flat X) Z) α s') (h_step_45469 : A.AuxNs4499 (aux_decl_764 (aux_sym_8652 X) Y) α s) :
    A.AuxNs4499 (aux_decl_764 X (aux_decl_764 Y Z)) α (s + s' + A.aux_sym_358 (aux_sym_2340 ι κ) X) := by
  have h1 : A.AuxNs4499 (flat (auxDef_4806 X Y Z)) α s' := by rw [aux_eq_lem_12820]; exact hopen
  have h2 : A.AuxNs4499 (aux_sym_8652 (auxDef_4806 X Y Z)) α s := by rw [aux_eq_lem_4945]; exact h_step_45469
  have hfin : A.auxDef_10820 (aux_sym_2340 (ι ⊕ μ) (κ ⊕ ν)) (auxDef_4806 X Y Z) ≠ ∞ := by
    rw [aux_eq_lem_9493]
    exact ENNReal.add_ne_top.2 ⟨ne_of_matrix_lem_4 _ hX, ne_of_matrix_lem_4 _ (aux_lem_33532 hY aux_sym_5944)⟩
  have hle := ENNReal.toReal_mono hfin (aux_le_lem_9457 X Y Z)
  rw [← aux_eq_lem_10292 (ne_of_matrix_lem_4 _ hX)] at hle
  have h3 : A.AuxNs4499 (auxDef_4806 X Y Z) α (s + s' + A.aux_sym_358 (aux_sym_2340 ι κ) X) :=
    (AuxNs4499.aux_lem_140 h1 h2).mono (by linarith)
  exact (AuxNs199.symm ⟨Equiv.sumSumSumComm ι κ μ ν, rfl⟩ : AuxNs199 (auxDef_4806 X Y Z) (aux_decl_764 X (aux_decl_764 Y Z))).aux_lem_14596 h3

theorem aux_lem_1733 {X : A.M.Sub (ι ⊕ κ)} (hX : A.AuxNs457 X) (hmid : A.AuxNs4499 (aux_decl_764 (flat X) (aux_sym_8652 X)) α s)
    (q : ℕ) :
    A.AuxNs4499 (aux_decl_764 (aux_sym_8652 X) (aux_sym_5050 q X)) α (α * aux_sym_3844.aux_sym_6360 (aux_sym_8652 X) + q * (s + A.aux_sym_358 (aux_sym_2340 ι κ) X)) := by
  induction q with
  | zero =>
    exact ((aux_lem_13587 (aux_sym_8652 X) (aux_sym_5050 0 X)).symm.aux_lem_14596 (AuxNs4499.aux_lem_33068 _ α)).mono (by simp)
  | succ q ih =>
    have h_step_43446 : A.AuxNs457 (aux_sym_8652 X) := of_matrix_lem_316 _ hX
    have h1 := aux_lem_28601 hX (aux_lem_20549 q hX) h_step_43446 hmid ih
    have hiso : AuxNs199 (aux_decl_764 X (aux_decl_764 (aux_sym_5050 q X) (aux_sym_8652 X))) (aux_decl_764 (aux_sym_8652 X) (aux_sym_5050 (q + 1) X)) :=
      ((aux_lem_3147 X (aux_sym_5050 q X) (aux_sym_8652 X)).symm.trans (aux_lem_6525 _ _)).trans
        ((AuxNs199.aux_sym_169 _).aux_decl_764 (aux_lem_26501 q X))
    exact (hiso.aux_lem_14596 h1).mono (le_of_eq (by push_cast; ring))

theorem aux_lem_26388 {X : A.M.Sub (ι ⊕ κ)} (hX : A.AuxNs457 X) (hmid : A.AuxNs4499 (aux_decl_764 (flat X) (aux_sym_8652 X)) α s)
    (q : ℕ) : A.AuxNs4499 (aux_sym_5050 (q + 1) X) α (α * aux_sym_3844.aux_sym_6360 X + q * s + (q + 1) * A.aux_sym_358 (aux_sym_2340 ι κ) X) := by
  have h0 : A.AuxNs4499 (aux_decl_764 (flat X) (aux_sym_5050 0 X)) α (α * aux_sym_3844.aux_sym_6360 (flat X)) :=
    (aux_lem_13587 (flat X) (aux_sym_5050 0 X)).symm.aux_lem_14596 (AuxNs4499.aux_lem_33068 _ α)
  have h1 := aux_lem_28601 hX (aux_lem_20549 q hX) (aux_lem_20549 0 hX) h0 (aux_lem_1733 hX hmid q)
  have hiso : AuxNs199 (aux_decl_764 X (aux_decl_764 (aux_sym_5050 q X) (aux_sym_5050 0 X))) (aux_sym_5050 (q + 1) X) :=
    ((AuxNs199.aux_sym_169 X).aux_decl_764 (aux_lem_13587 _ _)).trans (aux_lem_26501 q X)
  have h_step_26491 := aux_eq_lem_12018 X
  exact (hiso.aux_lem_14596 h1).mono (le_of_eq (by linear_combination (-α) * h_step_26491))

theorem sum_lem_187 {θ : Type} [Fintype θ] {I : A.M.Sub ι} {K : A.M.Sub κ} {U : μ → A.M.Sub Unit}
    {S : A.M.Sub ν} {T : A.M.Sub θ} (hU : ∀ j, U j ∈ A.aux_decl_72) (hc : AuxNs199 (aux_decl_764 (aux_decl_764 I K) (aux_sym_10033.aux_sym_3244 U)) (aux_decl_764 S T))
    (hl : aux_sym_3844.aux_sym_6360 K + aux_sym_3844.aux_sym_6360 I = aux_sym_3844.aux_sym_6360 S) (n : ℕ) (h : A.AuxNs4499 (aux_sym_5050 n S) α s) :
    A.AuxNs4499 (aux_decl_764 (aux_sym_5050 n K) (aux_sym_5050 n I)) α (s - n * ∑ j, Real.binEntropy (aux_sym_3844.aux_sym_6360 (U j))) := by
  have hT : aux_sym_3844.aux_sym_6360 T = ∑ j, aux_sym_3844.aux_sym_6360 (U j) := by
    have h' := hc.aux_sym_9251
    simp only [aux_eq_lem_12609, sum_eq_lem_866] at h'
    linarith
  have h2 : A.AuxNs4499 (aux_decl_764 (aux_sym_5050 n S) (aux_sym_5050 n T)) α (s + α * (n * aux_sym_3844.aux_sym_6360 T)) := by
    have h' := aux_lem_3315 h (AuxNs4499.aux_lem_33068 (aux_sym_5050 n T) α)
    rwa [aux_eq_lem_15610] at h'
  have aux_sym_7635 : AuxNs199 (aux_decl_764 (aux_sym_5050 n S) (aux_sym_5050 n T)) (aux_sym_5050 n (aux_decl_764 S T)) := (aux_lem_28009 n S T).symm
  have aux_sym_4725 : AuxNs199 (aux_sym_5050 n (aux_decl_764 S T)) (aux_sym_5050 n (aux_decl_764 (aux_decl_764 I K) (aux_sym_10033.aux_sym_3244 U))) := hc.symm.aux_sym_5050 n
  have aux_sym_5959 : AuxNs199 (aux_sym_5050 n (aux_decl_764 (aux_decl_764 I K) (aux_sym_10033.aux_sym_3244 U))) (aux_decl_764 (aux_sym_5050 n (aux_decl_764 I K)) (aux_sym_5050 n (aux_sym_10033.aux_sym_3244 U))) :=
    aux_lem_28009 n _ _
  have aux_sym_6145 : AuxNs199 (aux_sym_5050 n (aux_decl_764 I K)) (aux_decl_764 (aux_sym_5050 n K) (aux_sym_5050 n I)) :=
    (aux_lem_28009 n I K).trans (aux_lem_6525 _ _)
  have aux_sym_8537 : AuxNs199 (aux_decl_764 (aux_sym_5050 n (aux_decl_764 I K)) (aux_sym_5050 n (aux_sym_10033.aux_sym_3244 U)))
      (aux_decl_764 (aux_decl_764 (aux_sym_5050 n K) (aux_sym_5050 n I)) (aux_sym_5050 n (aux_sym_10033.aux_sym_3244 U))) := aux_sym_6145.aux_decl_764 (AuxNs199.aux_sym_169 _)
  have h3 := (aux_sym_7635.trans (aux_sym_4725.trans (aux_sym_5959.trans aux_sym_8537))).aux_lem_14596 h2
  rw [aux_eq_lem_4634] at h3
  have h4 := AuxNs4499.aux_sym_2695 (U := fun p : μ × Fin n => U p.1) (fun p => hU p.1) h3
  refine h4.mono (le_of_eq ?_)
  simp only [sumDef_134, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hT]
  ring

end AuxNs4840
end aux_sym_279
end aux_sym_4249
