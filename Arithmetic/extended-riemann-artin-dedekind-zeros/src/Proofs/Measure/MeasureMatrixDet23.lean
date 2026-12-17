module

public import Proofs.Measure.MeasureMatrixDetEq8
public import Proofs.WittVector.WittMatrixDet25
public import Proofs.Measure.MeasureFilterDist28
public import Proofs.Measure.MeasureMatrixDetExists
public import Proofs.WittVector.WittMatrixDet24

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829.MeasureMatrixNs25
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 Matrix aux_sym_10207.AuxNs2450

section Blocks
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} {n : ℕ} {ζ : aux_sym_4249.AuxNs1028.AuxNs5297 W n} {ξ : matrixZmodNnrealDef_2 W n}
  {κ : ℝ} {ι : Type} [Fintype ι] [DecidableEq ι]

def aux_decl_439 (a : ι × Fin n → ℝ≥0) : (ι ⊕ ι) × Fin n → ℝ≥0 := fun q => Sum.elim (fun α => a (α, q.2)) (fun _ => 0) q.1

def aux_decl_357 (a : ι × Fin n → ℝ≥0) : (ι ⊕ ι) × Fin n → ℝ≥0 := fun q => Sum.elim (fun _ => 0) (fun α => a (α, q.2)) q.1

def wt (a : ι × Fin n → ℝ≥0) : (ι ⊕ ι) × Fin n → ℝ≥0 :=
  fun q => Sum.elim (fun α => a (α, q.2)) (fun α => a (α, q.2)) q.1

theorem eq_of_nnreal_lem_99 (a : ι × Fin n → ℝ≥0) : aux_decl_439 a + aux_decl_357 a = wt a := by
  funext ⟨i, j⟩
  cases i <;> simp [aux_decl_439, aux_decl_357, wt]

def matrixFinsetDef_12 (w : Matrix ι ι (AuxNs265 p)) (s : Finset ι) : Matrix (ι ⊕ ι) (ι ⊕ ι) (AuxNs265 p) :=
  Matrix.fromBlocks w (Matrix.of fun α β => if α ∈ s then w α β else 0) 0 w

theorem of_matrix_det_lem_31 {w : Matrix ι ι (AuxNs265 p)} (hw : IsUnit w.det) (s : Finset ι) : AuxNs564 (matrixFinsetDef_12 w s) :=
  aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs100.AuxNs3195.of_matrix_det_lem_2
    (by rw [matrixFinsetDef_12, Matrix.det_fromBlocks_zero₂₁]; exact hw.mul hw)

theorem eq_of_matrix_finset_lem_7 (w : Matrix ι ι (AuxNs265 p)) {s : Finset ι} {α : ι} (hα : α ∉ s) :
    matrixFinsetDef_12 w (insert α s) = (matrixFinsetDef_12 w s).updateRow (Sum.inl α)
      (matrixFinsetDef_12 w s (Sum.inl α) + ((p : AuxNs265 p) ^ 0 * 1) • matrixFinsetDef_12 w s (Sum.inr α)) := by
  ext (i | i) (j | j) <;>
    simp only [matrixFinsetDef_12, Matrix.updateRow_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Matrix.of_apply, Finset.mem_insert, Matrix.zero_apply, Sum.inl.injEq, reduceCtorEq, if_false, pow_zero,
      one_mul, mul_zero, add_zero, zero_add] <;>
    split_ifs <;> simp_all

theorem eq_of_matrix_det_lem_30 (hξ : MatrixZmodNnrealStruct ζ ξ κ) {w : Matrix ι ι (AuxNs265 p)} (hw : IsUnit w.det)
    (Z : ι ⊕ ι → aux_sym_1797 → ZMod (p ^ n)) (aux_sym_5944 : AuxNs2909 fun ω α => Z α ω) (a : ι × Fin n → ℝ≥0) (s : Finset ι) :
    ξ Z (matrixFinsetDef_12 w s) (wt a) = ξ Z (matrixFinsetDef_12 w ∅) (wt a) := by
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert α₀ s₀ hα ih =>
    rw [eq_of_matrix_finset_lem_7 w hα, hξ.aux_sym_4519 Z (matrixFinsetDef_12 w s₀) (wt a) (Sum.inl α₀) (Sum.inr α₀) 0 1 Sum.inl_ne_inr aux_sym_5944
      (of_matrix_det_lem_31 hw s₀) (fun k => le_of_eq rfl), ih]

theorem eq_of_matrix_zmod_lem (hξ : MatrixZmodNnrealStruct ζ ξ κ) {w : Matrix ι ι (AuxNs265 p)} (hw : IsUnit w.det)
    {M : Matrix (ι ⊕ ι) (ι ⊕ ι) (AuxNs265 p)} (hM : AuxNs564 M) (e : ι ↪ ι ⊕ ι) (L : Matrix ι (ι ⊕ ι) ℤ)
    (hML : M.submatrix e id = w * L.map (Int.cast : ℤ → AuxNs265 p))
    (Z : ι ⊕ ι → aux_sym_1797 → ZMod (p ^ n)) (aux_sym_5944 : AuxNs2909 fun ω α => Z α ω) (Y : ι → aux_sym_1797 → ZMod (p ^ n))
    (hY : ∀ α ω, ∑ β, (L α β : ZMod (p ^ n)) * Z β ω = Y α ω) (h_step_21911 : AuxNs2909 fun ω α => Y α ω)
    (b : (ι ⊕ ι) × Fin n → ℝ≥0) (a : ι × Fin n → ℝ≥0) (aux_sym_989 : ∀ q, q.1 ∉ Set.range e → b q = 0)
    (hba : ∀ q, b (e q.1, q.2) = a q) :
    ξ Z M b = ξ Y w a := by
  have hw' : AuxNs564 w := aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs100.AuxNs3195.of_matrix_det_lem_2 hw
  have h_step_10613 : AuxNs2909 fun ω α => ∑ β, (L α β : ZMod (p ^ n)) * Z β ω := by
    simp only [hY]
    exact h_step_21911
  have aux_sym_3375 := hξ.pull Z L w a aux_sym_5944 h_step_10613 hw'
  have hY' : (fun α ω => ∑ β, (L α β : ZMod (p ^ n)) * Z β ω) = Y := funext fun α => funext fun ω => hY α ω
  rw [hY'] at aux_sym_3375
  have hb : (fun q : ι × Fin n => b (e q.1, q.2)) = a := funext hba
  rw [hξ.sub Z M e b aux_sym_5944 hM aux_sym_989, hML, hb, aux_sym_3375]

theorem zmod_of_matrix_det_lem_4 (hξ : MatrixZmodNnrealStruct ζ ξ κ) {w : Matrix ι ι (AuxNs265 p)} (hw : IsUnit w.det) (a : ι × Fin n → ℝ≥0) :
    Le (fun E : aux_sym_1797 → ι → ZMod (p ^ n) => ξ (fun α ω => E ω α) w a)
      (fun E : aux_sym_1797 → ι → ZMod (p ^ n) => ξ (fun α ω => E ω α) w a) := by
  intro E E' h_step_266
  show ξ (fun α ω => E ω α + E' ω α) w a ⊞₂ ξ (fun α ω => E' ω α) w a =
    ξ (fun α ω => E ω α) w a ⊞₂ ξ (fun α ω => E' ω α) w a
  set Z : ι ⊕ ι → aux_sym_1797 → ZMod (p ^ n) := Sum.elim (fun α ω => E ω α) (fun α ω => E' ω α) with h_step_28647
  have aux_sym_5944 : AuxNs2909 fun ω α => Z α ω := by
    have h := aux_sym_1069.aux_lem_17925 h_step_266 (Equiv.sumArrowEquivProdArrow ι ι (ZMod (p ^ n))).symm
    convert h using 1
    funext ω β
    cases β <;> rfl
  have hE : AuxNs2909 fun ω α => E ω α := aux_sym_1069.aux_sym_9113 h_step_266
  have h_step_42058 : AuxNs2909 fun ω α => E' ω α := aux_sym_1069.aux_sym_10511 h_step_266
  have hS : AuxNs2909 fun ω α => E ω α + E' ω α := by
    have h := AuxNs2909.comp h_step_266 (aux_lem_30302 (AddMonoidHom.fst (ι → ZMod (p ^ n)) (ι → ZMod (p ^ n)) +
      AddMonoidHom.snd (ι → ZMod (p ^ n)) (ι → ZMod (p ^ n))) fun y => ⟨(y, 0), by simp⟩)
    convert h using 1
    funext ω α
    simp
  have h_step_17229 : ∀ q : (ι ⊕ ι) × Fin n, q.1 ∉ Set.range (⟨Sum.inl, Sum.inl_injective⟩ : ι ↪ ι ⊕ ι) → aux_decl_439 a q = 0 := by
    rintro ⟨i | i, j⟩ h
    · exact absurd ⟨i, rfl⟩ h
    · rfl
  have hr0 : ∀ q : (ι ⊕ ι) × Fin n, q.1 ∉ Set.range (⟨Sum.inr, Sum.inr_injective⟩ : ι ↪ ι ⊕ ι) → aux_decl_357 a q = 0 := by
    rintro ⟨i | i, j⟩ h
    · rfl
    · exact absurd ⟨i, rfl⟩ h
  have h1 : ξ Z (matrixFinsetDef_12 w Finset.univ) (aux_decl_439 a) = ξ (fun α ω => E ω α + E' ω α) w a :=
    eq_of_matrix_zmod_lem hξ hw (of_matrix_det_lem_31 hw _) ⟨Sum.inl, Sum.inl_injective⟩ (Matrix.fromCols 1 1)
      (by ext α (β | β) <;> simp [matrixFinsetDef_12, Matrix.mul_apply, Matrix.one_apply])
      Z aux_sym_5944 _ (fun α ω => by simp [Fintype.sum_sum_type, h_step_28647, Matrix.one_apply]) hS (aux_decl_439 a) a h_step_17229 fun q => rfl
  have h2 : ξ Z (matrixFinsetDef_12 w Finset.univ) (aux_decl_357 a) = ξ (fun α ω => E' ω α) w a :=
    eq_of_matrix_zmod_lem hξ hw (of_matrix_det_lem_31 hw _) ⟨Sum.inr, Sum.inr_injective⟩ (Matrix.fromCols 0 1)
      (by ext α (β | β) <;> simp [matrixFinsetDef_12, Matrix.mul_apply, Matrix.one_apply])
      Z aux_sym_5944 _ (fun α ω => by simp [Fintype.sum_sum_type, h_step_28647, Matrix.one_apply]) h_step_42058 (aux_decl_357 a) a hr0 fun q => rfl
  have h3 : ξ Z (matrixFinsetDef_12 w ∅) (aux_decl_439 a) = ξ (fun α ω => E ω α) w a :=
    eq_of_matrix_zmod_lem hξ hw (of_matrix_det_lem_31 hw _) ⟨Sum.inl, Sum.inl_injective⟩ (Matrix.fromCols 1 0)
      (by ext α (β | β) <;> simp [matrixFinsetDef_12, Matrix.mul_apply, Matrix.one_apply])
      Z aux_sym_5944 _ (fun α ω => by simp [Fintype.sum_sum_type, h_step_28647, Matrix.one_apply]) hE (aux_decl_439 a) a h_step_17229 fun q => rfl
  have h4 : ξ Z (matrixFinsetDef_12 w ∅) (aux_decl_357 a) = ξ (fun α ω => E' ω α) w a :=
    eq_of_matrix_zmod_lem hξ hw (of_matrix_det_lem_31 hw _) ⟨Sum.inr, Sum.inr_injective⟩ (Matrix.fromCols 0 1)
      (by ext α (β | β) <;> simp [matrixFinsetDef_12, Matrix.mul_apply, Matrix.one_apply])
      Z aux_sym_5944 _ (fun α ω => by simp [Fintype.sum_sum_type, h_step_28647, Matrix.one_apply]) h_step_42058 (aux_decl_357 a) a hr0 fun q => rfl
  calc ξ (fun α ω => E ω α + E' ω α) w a ⊞₂ ξ (fun α ω => E' ω α) w a
      = ξ Z (matrixFinsetDef_12 w Finset.univ) (aux_decl_439 a) ⊞₂ ξ Z (matrixFinsetDef_12 w Finset.univ) (aux_decl_357 a) := by rw [h1, h2]
    _ = ξ Z (matrixFinsetDef_12 w Finset.univ) (wt a) := by
      rw [← hξ.add Z _ _ _ aux_sym_5944 (of_matrix_det_lem_31 hw _), eq_of_nnreal_lem_99]
    _ = ξ Z (matrixFinsetDef_12 w ∅) (wt a) := eq_of_matrix_det_lem_30 hξ hw Z aux_sym_5944 a _
    _ = ξ Z (matrixFinsetDef_12 w ∅) (aux_decl_439 a) ⊞₂ ξ Z (matrixFinsetDef_12 w ∅) (aux_decl_357 a) := by
      rw [← eq_of_nnreal_lem_99, hξ.add Z _ _ _ aux_sym_5944 (of_matrix_det_lem_31 hw _)]
    _ = ξ (fun α ω => E ω α) w a ⊞₂ ξ (fun α ω => E' ω α) w a := by rw [h3, h4]

theorem zmod_of_matrix_det_lem_5 (hξ : MatrixZmodNnrealStruct ζ ξ κ) {w : Matrix ι ι (AuxNs265 p)} (hw : IsUnit w.det) (a : ι × Fin n → ℝ≥0) :
    Eqv (fun E : aux_sym_1797 → ι → ZMod (p ^ n) => ξ (fun α ω => E ω α) w a) := fun g E hE =>
  hξ.aux_sym_2144 (fun α ω => E ω α) w a g hE
    (aux_sym_10207.AuxNs2450.AuxNs4129.AuxNs100.AuxNs3195.of_matrix_det_lem_2 hw)

end Blocks

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} {ξ : matrixZmodNnrealDef_2 W (m + 1)} {Z : Fin (r + 1) → aux_sym_1797 → ZMod (p ^ (m + 1))}
  {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem zmod_lem_131 (hU : IsOpen U) (hUI : U ⊆ aux_decl_165 p) (ok : AuxNs149 p (aux_sym_9676 U) lam) (hξ : auxDef_1628 S U lam m ξ)
    (hc : nnrealDef_51 (m + 1) c) (x : AuxNs265 p) :
    AuxStruct273 (fun E : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ (m + 1)) => ξ (fun α ω => E ω α) (matrixDef_314 r x) (aux_decl_62 (m + 1) c)) ∧
      Le (fun E : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ (m + 1)) => ξ (fun α ω => E ω α) (matrixDef_314 r x) (aux_decl_62 (m + 1) c))
        (fun E : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ (m + 1)) => ξ (fun α ω => E ω α) (matrixDef_314 r x) (aux_decl_62 (m + 1) c)) := by
  have hw : IsUnit (matrixDef_314 (R := AuxNs265 p) r x).det := by rw [det_eq_lem_36]; exact isUnit_one
  exact ⟨⟨zmod_of_matrix_det_lem_5 hξ.2 hw _, fun E hE => MeasureMatrixNs58.of_matrix_det_lem_30 hξ.2 hw _ hE⟩, zmod_of_matrix_det_lem_4 hξ.2 hw _⟩

end aux_sym_10207.AuxNs829.MeasureMatrixNs25
