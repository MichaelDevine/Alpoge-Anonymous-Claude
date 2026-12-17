module

public import Proofs.Topology.FilterEnnrealNnrealNonempty2
public import Proofs.Matrix.MatrixTendstoEventuallyEq2
public import Proofs.Matrix.MatrixFinsetSumEq
public import Proofs.General.EnnrealEq
public import Proofs.Matrix.MatrixEnnrealCardLe

@[expose] public section

open Finset
open scoped NNReal ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs2136
open AuxStruct26 AuxStruct26.Sub

section lattice
variable (M : AuxStruct318.{0} ℚ) {σ : Type} [Fintype σ] (K : M.toAuxStruct26.Sub σ)

def auxDef_13309 (X : M.toAuxStruct26.Sub σ) : ℝ := (M.rel X K).toReal

variable {M K} {T X Y : M.toAuxStruct26.Sub σ}

theorem aux_le_lem_908 (h : X ≤ Y) (hY : M.rel Y K ≠ ∞) : auxDef_13309 M K X ≤ auxDef_13309 M K Y :=
  ENNReal.toReal_mono hY (M.aux_le_lem_5168 h K)

theorem aux_eq_lem_4458 (hT : M.rel T K ≠ ∞) (hX : K ≤ X) (hY : K ≤ Y) (hX' : X ≤ T) (hY' : Y ≤ T) :
    auxDef_13309 M K (X ⊓ Y) = auxDef_13309 M K X + auxDef_13309 M K Y - auxDef_13309 M K (X ⊔ Y) := by
  have fin {Z : M.toAuxStruct26.Sub σ} (h : Z ≤ T) : M.rel Z K ≠ ∞ := ne_top_of_le_ne_top hT (M.aux_le_lem_5168 h K)
  have h := congrArg ENNReal.toReal (M.aux_eq_lem_11512 hX hY)
  rw [sup_idem, inf_idem, ENNReal.toReal_add (fin hX') (fin hY'),
    ENNReal.toReal_add (fin (sup_le hX' hY')) (fin (inf_le_left.trans hX'))] at h
  simp only [auxDef_13309]
  linarith

theorem aux_le_lem_1214 {a b c d : M.toAuxStruct26.Sub σ} (ha : K ≤ a) (hb : K ≤ b) (hc : K ≤ c) (hd : K ≤ d)
    (hT : M.rel ((a ⊔ b) ⊔ (c ⊔ d)) K ≠ ∞) :
    auxDef_13309 M K (a ⊓ c) + auxDef_13309 M K (b ⊓ d) - auxDef_13309 M K ((a ⊔ b) ⊓ (c ⊔ d)) ≤ auxDef_13309 M K (a ⊓ d) := by
  have fin {Z : M.toAuxStruct26.Sub σ} (h : Z ≤ a ⊔ b) : M.rel Z K ≠ ∞ :=
    ne_top_of_le_ne_top hT (M.aux_le_lem_5168 (h.trans le_sup_left) K)
  have aux_sym_4634 := aux_eq_lem_4458 (fin le_rfl) (le_inf ha hc) (le_inf hb hd) (inf_le_left.trans le_sup_left)
    (inf_le_left.trans le_sup_right)
  have meet : auxDef_13309 M K ((a ⊓ c) ⊓ (b ⊓ d)) ≤ auxDef_13309 M K (a ⊓ d) :=
    aux_le_lem_908 (inf_le_inf inf_le_left inf_le_right) (fin (inf_le_left.trans le_sup_left))
  have join : auxDef_13309 M K ((a ⊓ c) ⊔ (b ⊓ d)) ≤ auxDef_13309 M K ((a ⊔ b) ⊓ (c ⊔ d)) :=
    aux_le_lem_908 (le_inf (sup_le_sup inf_le_left inf_le_left) (sup_le_sup inf_le_right inf_le_right))
      (fin inf_le_left)
  linarith
end lattice

section aux_sym_3327
variable {M : AuxStruct26.{0} ℚ} {ι σ : Type} [Fintype ι] [Fintype σ]

theorem le_of_matrix_lem_77 (q : Matrix σ ι ℚ) (U : ι → M.Sub Unit) (i : ι) : aux_sym_139 (fun m => q m i) (U i) ≤ aux_sym_3327 q U :=
  le_sup (f := fun i => aux_sym_139 (fun m => q m i) (U i)) (mem_univ i)

theorem aux_le_lem_1026 (v : σ → ℚ) (U : M.Sub Unit) : aux_sym_139 v U ≤ pow σ U := by
  simpa only [aux_eq_lem_16223, aux_sym_139] using le_of_matrix_lem_94 (Matrix.of fun i (_ : Unit) => v i) U

theorem matrix_eq_lem_342 [DecidableEq σ] (K : M.Sub Unit) : aux_sym_6674 (1 : Matrix σ σ ℚ) (fun _ => K) = pow σ K := by
  rw [aux_lem_486, aux_sym_6674]
  congr 1
  funext k
  congr 1
  funext _ m
  simp [aux_sym_10991, Matrix.one_apply, eq_comm]

theorem matrix_eq_lem_307 [DecidableEq σ] (U : M.Sub Unit) : aux_sym_3327 (1 : Matrix σ σ ℚ) (fun _ => U) = pow σ U :=
  (AuxNs2498.matrix_eq_lem_307 _).trans (matrix_eq_lem_342 U)
end aux_sym_3327

section span
variable {C R : Type} [Preorder C] [Preorder R] {r : AuxNs1445 C R} (ρ : AuxNs2179 r) (k : R)
  {ι ι' σ : Type} [Fintype ι] [Fintype ι'] [Fintype σ]

def aux_decl_369 (a : ι → C) (v : Matrix σ ι ℚ) : ρ.Sub σ := aux_sym_3327 v (ρ.U ∘ a) ⊔ pow σ (ρ.K k)

theorem aux_le_lem_10551 (a : ι → C) (v : Matrix σ ι ℚ) : pow σ (ρ.K k) ≤ aux_decl_369 ρ k a v := le_sup_right

theorem le_of_matrix_lem_119 (a : ι → C) (v : Matrix σ ι ℚ) (i : ι) : aux_sym_139 (fun m => v m i) (ρ.U (a i)) ≤ aux_decl_369 ρ k a v :=
  (le_of_matrix_lem_77 v (ρ.U ∘ a) i).trans le_sup_left

theorem aux_le_lem {a : ι → C} {v : Matrix σ ι ℚ} {T : ρ.Sub σ} (hK : pow σ (ρ.K k) ≤ T)
    (h : ∀ i, aux_sym_139 (fun m => v m i) (ρ.U (a i)) ≤ T) : aux_decl_369 ρ k a v ≤ T :=
  sup_le (Finset.sup_le fun i _ => h i) hK

theorem aux_lem_26003 (a : ι → C) (v : Matrix σ ι ℚ) :
    ρ.M.rel (aux_decl_369 ρ k a v) (pow σ (ρ.K k)) = r.N (fun _ : σ => k) a v := by
  classical
  have h := ρ.rel_eq a (fun _ : σ => k) 1 v
  rw [Matrix.one_mul] at h
  rw [aux_decl_369, ρ.M.aux_eq_lem_15046, ← matrix_eq_lem_342]
  exact h

theorem ne_of_matrix_lem_2 (a : ι → C) (v : Matrix σ ι ℚ) : ρ.M.rel (aux_decl_369 ρ k a v) (pow σ (ρ.K k)) ≠ ∞ := by
  rw [aux_lem_26003]
  exact ENNReal.coe_ne_top

theorem eq_of_matrix_lem_793 (a : ι → C) (v : Matrix σ ι ℚ) :
    auxDef_13309 ρ.M.toAuxStruct318 (pow σ (ρ.K k)) (aux_decl_369 ρ k a v) = r.N (fun _ : σ => k) a v :=
  congrArg ENNReal.toReal (aux_lem_26003 ρ k a v)

theorem eq_of_matrix_lem_54 (a : ι → C) (a' : ι' → C) (v : Matrix σ ι ℚ) (v' : Matrix σ ι' ℚ) :
    aux_decl_369 ρ k (Sum.elim a a') (Matrix.fromCols v v') = aux_decl_369 ρ k a v ⊔ aux_decl_369 ρ k a' v' := by
  rw [aux_decl_369, Sum.comp_elim, AuxNs2498.aux_sym_8394, sup_sup_distrib_right]
  rfl

theorem matrix_lem_75 (a : ι → C) (a' : ι' → C) (v : Matrix σ ι ℚ) (v' : Matrix σ ι' ℚ) :
    auxDef_13309 ρ.M.toAuxStruct318 (pow σ (ρ.K k)) (aux_decl_369 ρ k a v ⊓ aux_decl_369 ρ k a' v') =
      r.N (fun _ : σ => k) a v + r.N (fun _ : σ => k) a' v' -
        r.N (fun _ : σ => k) (Sum.elim a a') (Matrix.fromCols v v') := by
  have hT := ne_of_matrix_lem_2 ρ k (Sum.elim a a') (Matrix.fromCols v v')
  rw [eq_of_matrix_lem_54] at hT
  rw [aux_eq_lem_4458 hT (aux_le_lem_10551 ..) (aux_le_lem_10551 ..) le_sup_left le_sup_right, ← eq_of_matrix_lem_54, eq_of_matrix_lem_793, eq_of_matrix_lem_793,
    eq_of_matrix_lem_793]

theorem aux_eq_lem_11818 [DecidableEq σ] (c : C) : aux_decl_369 ρ k (fun _ : σ => c) 1 = pow σ (ρ.U c ⊔ ρ.K k) := by
  rw [aux_eq_lem_14886, ← matrix_eq_lem_307 (ρ.U c)]
  rfl
end span

theorem card_eq_lem_192 {C R : Type} [Preorder C] [Preorder R] (r : AuxNs1445 C R) (k : R) (c : C) (σ : Type) [Fintype σ]
    [DecidableEq σ] : (r.N (fun _ : σ => k) (fun _ : σ => c) 1 : ℝ) = Fintype.card σ * r.aux_sym_62 k c := by
  obtain ⟨ρ⟩ := r.aux_nonempty_lem_31
  have h (τ : Type) [Fintype τ] [DecidableEq τ] : (r.N (fun _ : τ => k) (fun _ : τ => c) 1 : ℝ) =
      Fintype.card τ * (ρ.M.rel (ρ.U c ⊔ ρ.K k) (ρ.K k)).toReal := by
    rw [← eq_of_matrix_lem_793 ρ, aux_eq_lem_11818, auxDef_13309, ρ.M.card_eq_lem_202, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  rw [AuxNs1445.aux_sym_62, h σ, h Unit, Fintype.card_unit, Nat.cast_one, one_mul]

section aux_sym_2441
variable {C C' R : Type} {r : aux_sym_9784 (C × C') R} (ρ : AuxNs2179 r) (k : Tag R)
  {ι κ ι' κ' σ σ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] [Fintype σ] [Fintype σ']

def aux_sym_2441 (a : ι → Tag C) (v : Matrix σ ι ℚ) (a' : ι' → Tag C') (v' : Matrix σ' ι' ℚ) : ρ.Sub (σ × σ') :=
  aux_decl_369 ρ k (fun i : ι × ι' => (a i.1).mul (a' i.2)) (Matrix.kroneckerMap (· * ·) v v')

theorem le_of_matrix_lem_67 (a : ι → Tag C) (v : Matrix σ ι ℚ) (a' : ι' → Tag C') (v' : Matrix σ' ι' ℚ) :
    pow (σ × σ') (ρ.K k) ≤ aux_sym_2441 ρ k a v a' v' := le_sup_right

theorem le_of_matrix_lem_43 (a : ι → Tag C) (v : Matrix σ ι ℚ) (a' : ι' → Tag C') (v' : Matrix σ' ι' ℚ) (i : ι) (j : ι') :
    aux_sym_139 (fun m : σ × σ' => v m.1 i * v' m.2 j) (ρ.U ((a i).mul (a' j))) ≤ aux_sym_2441 ρ k a v a' v' :=
  le_of_matrix_lem_119 ρ k (fun i : ι × ι' => (a i.1).mul (a' i.2)) (Matrix.kroneckerMap (· * ·) v v') (i, j)

theorem matrix_lem_22 (a : ι → Tag C) (b : κ → Tag C) (v : Matrix σ ι ℚ) (w : Matrix σ κ ℚ) (a' : ι' → Tag C')
    (v' : Matrix σ' ι' ℚ) :
    aux_sym_2441 ρ k a v a' v' ⊔ aux_sym_2441 ρ k b w a' v' = aux_sym_2441 ρ k (Sum.elim a b) (Matrix.fromCols v w) a' v' := by
  refine le_antisymm (sup_le (aux_le_lem ρ k (aux_le_lem_10551 ..) fun i => ?_) (aux_le_lem ρ k (aux_le_lem_10551 ..) fun i => ?_))
    (aux_le_lem ρ k (le_sup_of_le_left (aux_le_lem_10551 ..)) ?_)
  · exact le_of_matrix_lem_43 ρ k (Sum.elim a b) (Matrix.fromCols v w) a' v' (.inl i.1) i.2
  · exact le_of_matrix_lem_43 ρ k (Sum.elim a b) (Matrix.fromCols v w) a' v' (.inr i.1) i.2
  · rintro ⟨i | i, j⟩
    · exact le_sup_of_le_left (le_of_matrix_lem_43 ρ k a v a' v' i j)
    · exact le_sup_of_le_right (le_of_matrix_lem_43 ρ k b w a' v' i j)

theorem matrix_lem_38 (a : ι → Tag C) (v : Matrix σ ι ℚ) (a' : ι' → Tag C') (b' : κ' → Tag C') (v' : Matrix σ' ι' ℚ)
    (w' : Matrix σ' κ' ℚ) :
    aux_sym_2441 ρ k a v a' v' ⊔ aux_sym_2441 ρ k a v b' w' = aux_sym_2441 ρ k a v (Sum.elim a' b') (Matrix.fromCols v' w') := by
  refine le_antisymm (sup_le (aux_le_lem ρ k (aux_le_lem_10551 ..) fun i => ?_) (aux_le_lem ρ k (aux_le_lem_10551 ..) fun i => ?_))
    (aux_le_lem ρ k (le_sup_of_le_left (aux_le_lem_10551 ..)) ?_)
  · exact le_of_matrix_lem_43 ρ k a v (Sum.elim a' b') (Matrix.fromCols v' w') i.1 (.inl i.2)
  · exact le_of_matrix_lem_43 ρ k a v (Sum.elim a' b') (Matrix.fromCols v' w') i.1 (.inr i.2)
  · rintro ⟨i, j | j⟩
    · exact le_sup_of_le_left (le_of_matrix_lem_43 ρ k a v a' v' i j)
    · exact le_sup_of_le_right (le_of_matrix_lem_43 ρ k a v b' w' i j)
end aux_sym_2441

theorem matrix_le_lem_37 {C R : Type} (r : aux_sym_9784 C R) (k : Tag R) {c₀ : C} (hc : ∀ c, r.matrixOptionDef_3 c c₀) {ι σ : Type}
    [Fintype ι] [Fintype σ] [DecidableEq σ] (a : ι → C) (v : Matrix σ ι ℚ) {c : ℝ} (h0 : 0 ≤ c) :
    (r.N (fun _ : σ => k) (Sum.elim (fun i => ⟨a i, c⟩) fun _ : σ => ⟨c₀, 0⟩) (Matrix.fromCols v 1) : ℝ) +
        r.N (fun _ : σ => k) (fun i => ⟨a i, 0⟩) v ≤
      r.N (fun _ : σ => k) (fun i => ⟨a i, c⟩) v + r.N (fun _ : σ => k) (fun _ : σ => ⟨c₀, 0⟩) 1 := by
  obtain ⟨ρ⟩ := r.aux_nonempty_lem_31
  have high : aux_decl_369 ρ k (fun i => ⟨a i, 0⟩) v ≤ aux_decl_369 ρ k (fun i => ⟨a i, c⟩) v :=
    aux_le_lem ρ k (aux_le_lem_10551 ..) fun i =>
      (aux_lem_25864 _ (ρ.fld_2986 (show (⟨a i, 0⟩ : Tag C) ≤ ⟨a i, c⟩ from ⟨rfl, h0⟩))).trans
        (le_of_matrix_lem_119 ρ k (fun i => ⟨a i, c⟩) v i)
  have plain : aux_decl_369 ρ k (fun i => ⟨a i, 0⟩) v ≤ aux_decl_369 ρ k (fun _ : σ => ⟨c₀, 0⟩) 1 := by
    refine aux_le_lem ρ k (aux_le_lem_10551 ..) fun i => (aux_le_lem_1026 ..).trans ?_
    rw [aux_eq_lem_11818]
    simpa [AuxNs2179.low] using aux_lem_22845 (ι := σ) (ρ.aux_le_lem_1341 (hc (a i)) 0 fun _ : Unit => k)
  have meet := aux_le_lem_908 (le_inf high plain)
    (ne_top_of_le_ne_top (ne_of_matrix_lem_2 ρ k _ v) (ρ.M.aux_le_lem_5168 inf_le_left _))
  rw [matrix_lem_75, eq_of_matrix_lem_793] at meet
  linarith

end aux_sym_4249.AuxNs65.AuxNs2136
