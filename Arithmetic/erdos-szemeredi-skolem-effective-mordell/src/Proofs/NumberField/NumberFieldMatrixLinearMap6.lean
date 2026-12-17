import Proofs.NumberField.NumberFieldMatrixComplex2
import Proofs.Matrix.MatrixLinearMapComplex17
import Proofs.Scheme.SchemeMvpolyPolyLe

open Module Matrix AuxNs2092.K aux_sym_1701 aux_sym_9917
open AuxNs1944
open scoped InnerProductSpace
noncomputable section
namespace aux_sym_4240

variable {n n' : Type} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n'] {Ω : Matrix n n ℂ}
  {Ω' : Matrix n' n' ℂ} {M : AuxStruct297} [NumberField M] {e : aux_sym_4014 →+* ℂ} {ε : ℚ → aux_sym_4014}

theorem aux_lem_13960 : matrixComplexDef_58 Ω Ω (LinearMap.id : aux_sym_9092 n →ₗ[ℚ] aux_sym_9092 n) := ⟨1, fun _ => (one_mulVec _).symm⟩

omit [DecidableEq n] [DecidableEq n'] in
theorem of_matrix_linear_map_lem_5 {m : Type} [Fintype m] [DecidableEq m] {W : Matrix m m ℂ} {φ : aux_sym_9092 n →ₗ[ℚ] aux_sym_9092 n'}
    {ψ : aux_sym_9092 n' →ₗ[ℚ] aux_sym_9092 m} (k : matrixComplexDef_58 Ω Ω' φ) (k' : matrixComplexDef_58 Ω' W ψ) : matrixComplexDef_58 Ω W (ψ ∘ₗ φ) := by
  obtain ⟨A, p⟩ := k
  obtain ⟨B, q⟩ := k'
  exact ⟨B * A, fun a => by rw [LinearMap.comp_apply, q, p, mulVec_mulVec]⟩

section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {m : ι → Type} [∀ i, Fintype (m i)]
  [∀ i, DecidableEq (m i)] {W : ∀ i, Matrix (m i) (m i) ℂ}

def inj (i : ι) : aux_sym_9092 (m i) →ₗ[ℚ] aux_sym_9092 (Σ i, m i) where
  toFun a := aux_sym_229 (Pi.single i a)
  map_add' a b := by rw [Pi.single_add]; rfl
  map_smul' c a := by rw [Pi.single_smul]; rfl

set_option linter.unusedSectionVars false

theorem aux_eq_lem_11936 (i j : ι) (a : aux_sym_9092 (m j)) : aux_sym_3763 i (inj j a) = Pi.single (M := fun i => aux_sym_9092 (m i)) j a i :=
  rfl

theorem aux_lem_31260 (i : ι) : matrixComplexDef_58 (blockDiagonal' W) (W i) (aux_sym_3763 i) :=
  ⟨LinearMap.toMatrix' (LinearMap.funLeft ℂ ℂ (Sigma.mk i)), fun a => by
    rw [LinearMap.toMatrix'_mulVec]
    exact (aux_eq_lem_3141 (aux_sym_152 a) i).symm⟩

theorem aux_lem_32734 (i : ι) : matrixComplexDef_58 (W i) (blockDiagonal' W) (inj i) :=
  ⟨LinearMap.toMatrix' (LinearMap.pi fun x : Σ i, m i => LinearMap.proj x.2 ∘ₗ
    LinearMap.proj (φ := fun i => m i → ℂ) x.1 ∘ₗ LinearMap.single ℂ (fun i => m i → ℂ) i), fun a => by
    rw [LinearMap.toMatrix'_mulVec]
    funext ⟨j, x⟩
    refine (congrFun (aux_eq_lem_3141 (Ω := W) (aux_sym_152 (inj i a)) j) x).trans ?_
    exact congrFun (Pi.apply_single (fun j => matrixComplexDef_180 (W j)) (fun _ => map_zero _) i a j) x⟩

theorem eq_of_linear_map_lem_47 (y : ∀ i, aux_sym_9092 (m i) →ₗ[ℚ] aux_sym_9092 (m i)) (i a) : aux_sym_3763 i (linearMapDef_36 y a) = y i (aux_sym_3763 i a) := rfl

end

end aux_sym_4240

end
