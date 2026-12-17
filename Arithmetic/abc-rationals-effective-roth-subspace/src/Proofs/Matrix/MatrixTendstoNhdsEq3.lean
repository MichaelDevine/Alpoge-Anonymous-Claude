module

public import Proofs.Measure.MeasureMatrixTendstoDefs3
public import Proofs.Topology.TendstoEventuallyNhdsLe4
public import Proofs.Matrix.MatrixEnnrealCardLe

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs1472
open AuxStruct26 AuxStruct26.Sub
universe u
variable {R : Type} [CommRing R] {ι κ κ' : Type} [Fintype ι] [Fintype κ] [Fintype κ']

section PP
variable {M : AuxStruct26.{u} R}

theorem matrix_finset_eq_lem_2 (U : M.Sub Unit) :
    U.pow ι = Finset.univ.sup fun j : ι => U.map (matrixDef_26 R fun _ : Unit => j).transpose := by
  classical
  refine le_antisymm (le_trans (Finset.le_inf fun j _ x hx => aux_iff_lem_77.2 (aux_lem_614.1 hx j))
    (finset_le_of_matrix_sum_lem _ _ (matrix_sum_eq_lem R ι) fun j =>
      Finset.le_sup (f := fun j : ι => U.map (matrixDef_26 R fun _ : Unit => j).transpose) (Finset.mem_univ j)))
    (Finset.sup_le fun j _ => ?_)
  simpa only [aux_eq_lem_16223] using le_of_matrix_lem_94 (matrixDef_26 R fun _ : Unit => j).transpose U

theorem matrix_eq_lem_157 [DecidableEq ι] [DecidableEq κ] (A : M.Sub ι) (B : M.Sub κ) :
    A.aux_sym_6126 B = A.map (Matrix.fromRows 1 0) ⊔ B.map (Matrix.fromRows 0 1) := by
  rw [← matrix_eq_lem_72, Matrix.fromCols_fromRows_eq_fromBlocks, Matrix.fromBlocks_one, Sub.aux_lem_78]

theorem eq_of_matrix_lem_54 (v : Matrix ι κ R) (v' : Matrix ι κ' R) (U : κ ⊕ κ' → M.Sub Unit) :
    aux_decl_369 (Matrix.fromCols v v') U = aux_decl_369 v (fun i => U (.inl i)) ⊔ aux_decl_369 v' fun i => U (.inr i) := by
  classical
  simp only [aux_decl_369, ← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl

theorem of_matrix_lem_353 (v : Matrix ι κ R) (U V : κ → M.Sub Unit) :
    (aux_decl_369 v fun i => U i ⊔ V i) = aux_decl_369 v U ⊔ aux_decl_369 v V := by
  simp only [aux_decl_369, aux_sym_139, Sub.of_matrix_lem_4]
  exact Finset.sup_sup

theorem aux_le_lem_1026 (v : ι → R) (U : M.Sub Unit) : U.aux_sym_139 v ≤ U.pow ι := by
  have h := le_of_matrix_lem_94 (Matrix.of fun i (_ : Unit) => v i) U
  rwa [aux_eq_lem_16223] at h

omit [Fintype ι] in
theorem aux_sym_6073 [DecidableEq ι] {v : Matrix ι κ R} : AuxNs3403 v ↔ ∃ s : Matrix κ ι R, v * s = 1 := by
  refine exists_congr fun s => ?_
  simp only [← Matrix.ext_iff, Matrix.one_apply]
  congr!

theorem matrix_lem_91 [DecidableEq ι] (t : Matrix ι κ R) : AuxNs3403 (Matrix.fromCols t (1 : Matrix ι ι R)) :=
  aux_sym_6073.2 ⟨Matrix.fromRows 0 1, by simp [Matrix.fromCols_mul_fromRows]⟩
end PP

variable {N : AuxStruct262.{u} R}

theorem aux_ne_lem_71 (A B : N.L ι) : N.rel A.1 B.1 ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(N.fin _ A.2).1, (N.fin _ B.2).2⟩) (N.aux_le_lem_7259 _ _ _)

theorem aux_eq_lem_6490 (A B : N.L ι) : (N.rel A.1 B.1).toReal = AuxStruct315.rel A B := by
  let O : N.L ι := ⟨_, N.aux_sym_2712 ι⟩
  let C := A ⊓ B
  have h₁ : N.rel A.1 C.1 + N.rel C.1 O.1 = N.rel A.1 O.1 + N.rel (A ⊓ O).1 (C ⊓ O).1 := by
    rw [← N.fld_2898 C.1, ← N.fld_2898 A.1 O.1]
    exact (N.rel_add inf_le_left inf_le_left).symm.trans
      (N.rel_add (inf_le_inf_right _ inf_le_left) inf_le_left)
  have h₂ : N.rel O.1 C.1 = N.rel O.1 A.1 + N.rel (A ⊓ O).1 (C ⊓ O).1 := by
    rw [← N.fld_2898 O.1 C.1, ← N.fld_2898 O.1 A.1, inf_comm O.1, inf_comm O.1]
    exact N.rel_add (inf_le_inf_right _ inf_le_left) inf_le_right
  have h₁' := congrArg ENNReal.toReal h₁
  have h₂' := congrArg ENNReal.toReal h₂
  rw [ENNReal.toReal_add (aux_ne_lem_71 _ _) (aux_ne_lem_71 _ _)] at h₁' h₂'
  rw [ENNReal.toReal_add (aux_ne_lem_71 _ _) (aux_ne_lem_71 _ _)] at h₁'
  rw [← N.fld_2898]
  change (N.rel A.1 C.1).toReal = (N.rel A.1 O.1).toReal - (N.rel O.1 A.1).toReal -
    ((N.rel C.1 O.1).toReal - (N.rel O.1 C.1).toReal)
  linarith

theorem ennreal_eq_lem_30 (A B : N.L ι) : ENNReal.ofReal (AuxStruct315.aux_decl_247 A B) = N.rel A.1 B.1 + N.rel B.1 A.1 := by
  rw [AuxStruct315.aux_eq_lem_3486, ← aux_eq_lem_6490, ← aux_eq_lem_6490, ← ENNReal.toReal_add (aux_ne_lem_71 _ _) (aux_ne_lem_71 _ _),
    ENNReal.ofReal_toReal (ENNReal.add_ne_top.2 ⟨aux_ne_lem_71 _ _, aux_ne_lem_71 _ _⟩)]

theorem aux_lem_21994 (a : ℕ → N.L ι)
    (h : ∀ ε > (0 : ℝ≥0∞), ∃ k, ∀ m ≥ k, ∀ n ≥ k, N.rel (a m).1 (a n).1 + N.rel (a n).1 (a m).1 < ε) :
    ∃ b : N.L ι, Tendsto (fun n => N.rel (a n).1 b.1 + N.rel b.1 (a n).1) atTop (𝓝 0) := by
  obtain ⟨b, hb⟩ := AuxStruct315.aux_lem_21994 a fun ε hε => by
    obtain ⟨k, hk⟩ := h (.ofReal ε) (ENNReal.ofReal_pos.2 hε)
    exact ⟨k, fun m hm n hn => (ENNReal.ofReal_lt_ofReal_iff hε).1 (ennreal_eq_lem_30 (a m) (a n) ▸ hk m hm n hn)⟩
  exact ⟨b, by simpa only [ennreal_eq_lem_30, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hb⟩

theorem aux_sym_1234 {a : ℕ → N.toAuxStruct26.Sub ι} (ha : ∀ n, a n ∈ N.L ι) (anti : Antitone a) (c : N.L ι)
    (hc : ∀ n, c.1 ≤ a n) : ∃ b ∈ N.L ι, (∀ n, b ≤ a n) ∧ Tendsto (fun n => N.rel (a n) b) atTop (𝓝 0) := by
  obtain ⟨b, hb, hb'⟩ := N.complete.down a anti
    (ne_top_of_le_ne_top (aux_ne_lem_71 ⟨_, ha 0⟩ c) (iSup_le fun n => N.aux_le_lem_9646 _ (hc n)))
  exact ⟨b, N.closed a b ha (by simpa only [hb, add_zero] using hb'), fun n => N.strict (hb n), hb'⟩

theorem aux_lem_18303 (A : N.L ι) : N.shift 0 ι A = A := AuxNs3889.aux_lem_18303 A

def auxDef_9026 (N : AuxStruct262.{u} R) (φ : ℝ) (ι : Type) [Fintype ι] : N.L ι := N.shift (-φ) ι ⟨_, N.aux_sym_2712 ι⟩

@[simp] theorem aux_eq_lem_9778 (φ : ℝ) : (auxDef_9026 N φ ι).1 = N.auxDef_3261 φ ι := rfl

theorem aux_mem_lem_1920 (φ : ℝ) : N.auxDef_3261 φ ι ∈ N.L ι := (auxDef_9026 N φ ι).2

theorem aux_eq_lem_7191 : N.auxDef_3261 0 ι = N.o.pow ι := by rw [AuxStruct262.auxDef_3261, neg_zero, aux_lem_18303]

theorem aux_eq_lem_7514 (s φ : ℝ) : N.shift s ι (auxDef_9026 N φ ι) = auxDef_9026 N (φ - s) ι := by
  rw [auxDef_9026, auxDef_9026, ← N.shift_add, neg_sub, sub_eq_add_neg]

theorem aux_lem_5018 : Antitone fun φ => N.auxDef_3261 φ ι := fun φ φ' h => by
  have := (N.shift (-φ') ι).monotone (show (⟨_, N.aux_sym_2712 ι⟩ : N.L ι) ≤ N.shift (φ' - φ) ι ⟨_, N.aux_sym_2712 ι⟩ from
    (N.fld_1308 (φ' - φ) ι (sub_nonneg.2 h)).1)
  rwa [← N.shift_add, show -φ' + (φ' - φ) = -φ by ring] at this

theorem le_of_matrix_lem_124 (t : Matrix κ ι R) (φ : ℝ) : (N.auxDef_3261 φ ι).map t ≤ N.auxDef_3261 φ κ := by
  have h := N.aux_sym_10422 (-φ) t ⟨_, N.aux_sym_2712 ι⟩ ⟨_, N.aux_sym_2712 κ⟩
  simp only [sup_eq_right.2 (le_of_matrix_lem_94 t N.o)] at h
  exact le_sup_left.trans h.ge

theorem aux_eq_lem_1585 (φ : ℝ) : (N.auxDef_3261 φ Unit).pow ι = N.auxDef_3261 φ ι := by
  refine le_antisymm ?_ fun x hx => aux_lem_614.2 fun j => ?_
  · rw [matrix_finset_eq_lem_2]
    exact Finset.sup_le fun j _ => le_of_matrix_lem_124 _ φ
  · exact aux_iff_lem_77.1 (iff_of_matrix_lem_7.1 (le_of_matrix_lem_124 (matrixDef_26 R fun _ : Unit => j) φ) hx)

theorem aux_eq_lem_4706 (s φ : ℝ) (A : N.L ι) :
    (N.shift s ι (A ⊔ auxDef_9026 N φ ι)).1 = (N.shift s ι A).1 ⊔ N.auxDef_3261 (φ - s) ι := by
  rw [OrderIso.map_sup, aux_eq_lem_7514]
  rfl

end aux_sym_4249.AuxNs1472
