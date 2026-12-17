module

public import Proofs.Matrix.MatrixLogEnnreal7

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
namespace aux_sym_279
namespace AuxNs4840
variable {A : aux_sym_279} {ι κ μ ν : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν] {α s s' : ℝ}

theorem aux_lem_3315 {S : A.M.Sub ι} {T : A.M.Sub κ} (hS : A.AuxNs4499 S α s) (hT : A.AuxNs4499 T α s') :
    A.AuxNs4499 (aux_decl_764 S T) α (s + s') := by
  have h1 : flat (aux_decl_764 S T) = T := aux_eq_lem_3783 fun x => by
    rw [aux_iff_lem_1693, aux_iff_lem_229]
    exact and_iff_right S.1.zero_mem
  have h2 : aux_sym_8652 (aux_decl_764 S T) = S := aux_eq_lem_3783 fun x => by
    simp only [aux_iff_lem_293, aux_iff_lem_229]
    exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨0, h, T.1.zero_mem⟩⟩
  exact (AuxNs4499.aux_lem_140 (h1.symm ▸ hT) (h2.symm ▸ hS)).mono (le_add_of_nonneg_right ENNReal.toReal_nonneg)

def auxDef_4806 (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) : A.M.Sub ((ι ⊕ μ) ⊕ (κ ⊕ ν)) :=
  aux_decl_290 (Equiv.sumSumSumComm ι κ μ ν) (aux_decl_764 X (aux_decl_764 Y Z))

theorem aux_iff_lem_1608 (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) (x : ι ⊕ μ → A.M.W)
    (z : κ ⊕ ν → A.M.W) : Sum.elim x z ∈ (auxDef_4806 X Y Z).1 ↔
      Sum.elim (fun i => x (.inl i)) (fun k => z (.inl k)) ∈ X.1 ∧ (fun m => x (.inr m)) ∈ Y.1 ∧
        (fun n => z (.inr n)) ∈ Z.1 := by
  rw [auxDef_4806, aux_iff_lem_1709, aux_iff_lem_229, aux_iff_lem_229]
  refine and_congr (iff_of_eq ?_) Iff.rfl
  congr 1
  ext (i | k) <;> rfl

theorem aux_eq_lem_12820 (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) :
    flat (auxDef_4806 X Y Z) = aux_decl_764 (flat X) Z :=
  aux_eq_lem_3783 fun x => by
    rw [aux_iff_lem_1693, aux_iff_lem_1608, aux_iff_lem_229, aux_iff_lem_1693]
    exact and_congr Iff.rfl (and_iff_right Y.1.zero_mem)

theorem aux_eq_lem_4945 (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) :
    aux_sym_8652 (auxDef_4806 X Y Z) = aux_decl_764 (aux_sym_8652 X) Y :=
  aux_eq_lem_3783 fun x => by
    simp only [aux_iff_lem_293, aux_iff_lem_1608, aux_iff_lem_229]
    exact ⟨fun ⟨z, h, h', _⟩ => ⟨⟨_, h⟩, h'⟩, fun ⟨⟨z, h⟩, h'⟩ => ⟨Sum.elim z 0, h, h', Z.1.zero_mem⟩⟩

theorem aux_le_lem_9457 (X : A.M.Sub (ι ⊕ κ)) (Y : A.M.Sub μ) (Z : A.M.Sub ν) :
    A.auxDef_10820 (aux_sym_2340 ι κ) X ≤ A.auxDef_10820 (aux_sym_2340 _ _) (auxDef_4806 X Y Z) := by
  rw [auxDef_4806, eq_of_matrix_lem_486 _ (.refl _) (t := Matrix.fromBlocks (aux_sym_2340 ι κ) 0 0 (aux_sym_2340 μ ν)), matrix_eq_lem_153]
  · exact le_self_add
  · rintro (k | k) ((i | i) | (i | i))
    case h.inl.inl.inl => by_cases hi : i = k <;> simp [aux_sym_2340, Equiv.sumSumSumComm, hi]
    case h.inr.inr.inl => by_cases hi : i = k <;> simp [aux_sym_2340, Equiv.sumSumSumComm, hi]
    all_goals simp [aux_sym_2340]

theorem aux_lem_28601 {X : A.M.Sub (ι ⊕ κ)} {Y : A.M.Sub μ} {Z : A.M.Sub ν} (hX : A.AuxNs457 X) (hY : A.AuxNs457 Y)
    (aux_sym_5944 : A.AuxNs457 Z) (hopen : A.AuxNs4499 (aux_decl_764 (flat X) Z) α s') (h_step_45469 : A.AuxNs4499 (aux_decl_764 (aux_sym_8652 X) Y) α s) :
    A.AuxNs4499 (aux_decl_764 X (aux_decl_764 Y Z)) α (s + s' + A.aux_sym_358 (aux_sym_2340 ι κ) X) := by
  rw [← aux_eq_lem_12820 X Y Z] at hopen
  rw [← aux_eq_lem_4945 X Y Z] at h_step_45469
  have hw : A.AuxNs457 (auxDef_4806 X Y Z) := of_matrix_lem_316 _ (aux_lem_33532 hX (aux_lem_33532 hY aux_sym_5944))
  refine (AuxNs199.symm ⟨_, rfl⟩).aux_lem_14596 ((hopen.aux_lem_140 h_step_45469).mono ?_)
  rw [aux_eq_lem_10292 (ne_of_matrix_lem_4 _ hX)]
  gcongr
  · exact ne_of_matrix_lem_4 _ hw
  · exact aux_le_lem_9457 X Y Z

theorem aux_lem_1733 {X : A.M.Sub (ι ⊕ κ)} (hX : A.AuxNs457 X) (hmid : A.AuxNs4499 (aux_decl_764 (flat X) (aux_sym_8652 X)) α s)
    (q : ℕ) :
    A.AuxNs4499 (aux_decl_764 (aux_sym_8652 X) (aux_sym_5050 q X)) α (α * aux_sym_3844.aux_sym_6360 (aux_sym_8652 X) + q * (s + A.aux_sym_358 (aux_sym_2340 ι κ) X)) := by
  induction q with
  | zero => simpa using (aux_lem_13587 _ (aux_sym_5050 0 X)).symm.aux_lem_14596 (AuxNs4499.aux_lem_33068 (aux_sym_8652 X) α)
  | succ q ih =>
    have h := aux_lem_28601 hX (aux_lem_20549 q hX) (of_matrix_lem_316 _ hX) hmid ih
    have e : AuxNs199 (aux_decl_764 X (aux_decl_764 (aux_sym_5050 q X) (aux_sym_8652 X))) (aux_decl_764 (aux_sym_8652 X) (aux_sym_5050 (q + 1) X)) :=
      (aux_lem_3147 _ _ _).symm.trans (((aux_lem_26501 q X).aux_decl_764 (.aux_sym_169 _)).trans (aux_lem_6525 _ _))
    refine (e.aux_lem_14596 h).mono (le_of_eq ?_)
    push_cast
    ring

theorem aux_lem_26388 {X : A.M.Sub (ι ⊕ κ)} (hX : A.AuxNs457 X) (hmid : A.AuxNs4499 (aux_decl_764 (flat X) (aux_sym_8652 X)) α s)
    (q : ℕ) : A.AuxNs4499 (aux_sym_5050 (q + 1) X) α (α * aux_sym_3844.aux_sym_6360 X + q * s + (q + 1) * A.aux_sym_358 (aux_sym_2340 ι κ) X) := by
  have h := aux_lem_28601 hX (aux_lem_20549 q hX) (aux_sym_9692 (ι := Empty))
    ((aux_lem_13587 _ _).symm.aux_lem_14596 (AuxNs4499.aux_lem_33068 (flat X) α)) (aux_lem_1733 hX hmid q)
  have e : AuxNs199 (aux_decl_764 X (aux_decl_764 (aux_sym_5050 q X) (⊥ : A.M.Sub Empty))) (aux_sym_5050 (q + 1) X) :=
    ((AuxNs199.aux_sym_169 X).aux_decl_764 (aux_lem_13587 _ _)).trans (aux_lem_26501 q X)
  refine (e.aux_lem_14596 h).mono (le_of_eq ?_)
  rw [← aux_eq_lem_12018 X]
  ring

theorem sum_lem_187 {θ : Type} [Fintype θ] {I : A.M.Sub ι} {K : A.M.Sub κ} {U : μ → A.M.Sub Unit}
    {S : A.M.Sub ν} {T : A.M.Sub θ} (hU : ∀ j, U j ∈ A.aux_decl_72) (hc : AuxNs199 (aux_decl_764 (aux_decl_764 I K) (aux_sym_10033.aux_sym_3244 U)) (aux_decl_764 S T))
    (hl : aux_sym_3844.aux_sym_6360 K + aux_sym_3844.aux_sym_6360 I = aux_sym_3844.aux_sym_6360 S) (n : ℕ) (h : A.AuxNs4499 (aux_sym_5050 n S) α s) :
    A.AuxNs4499 (aux_decl_764 (aux_sym_5050 n K) (aux_sym_5050 n I)) α (s - n * ∑ j, Real.binEntropy (aux_sym_3844.aux_sym_6360 (U j))) := by
  have hT : aux_sym_3844.aux_sym_6360 T = ∑ j, aux_sym_3844.aux_sym_6360 (U j) := by
    have := hc.aux_sym_9251
    simp only [aux_sym_3844.aux_eq_lem_431, sum_eq_lem_866] at this
    linarith
  have e : AuxNs199 (aux_decl_764 (aux_sym_5050 n S) (aux_sym_5050 n T))
      (aux_decl_764 (aux_decl_764 (aux_sym_5050 n K) (aux_sym_5050 n I)) (aux_sym_10033.aux_sym_3244 fun p : μ × Fin n => U p.1)) := by
    rw [← aux_eq_lem_4634]
    exact (aux_lem_28009 n S T).symm.trans <| (hc.symm.aux_sym_5050 n).trans <|
      (aux_lem_28009 n (aux_decl_764 I K) (aux_sym_10033.aux_sym_3244 U)).trans <|
        ((aux_lem_28009 n I K).trans (aux_lem_6525 _ _)).aux_decl_764 (.aux_sym_169 _)
  have h' := AuxNs4499.aux_sym_2695 (U := fun p : μ × Fin n => U p.1) (fun p => hU p.1)
    (e.aux_lem_14596 (aux_lem_3315 h (AuxNs4499.aux_lem_33068 (aux_sym_5050 n T) α)))
  refine h'.mono (le_of_eq ?_)
  simp only [sumDef_134, aux_eq_lem_15610, hT, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, Finset.sum_add_distrib]
  ring

end AuxNs4840
end aux_sym_279
end aux_sym_4249
