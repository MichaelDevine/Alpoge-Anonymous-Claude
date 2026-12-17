module

public import Proofs.Measure.MeasureIntermediateFieldMatrixLt
public import Proofs.Matrix.MatrixSubmoduleAlgHom5
public import Proofs.Measure.MeasureMatrixZmod14

@[expose] public section

noncomputable section
namespace aux_sym_4249
open AuxNs6263

universe u

theorem aux_sym_3844.BaseChange.eq_of_matrix_zmod_lem_36 (P : Nat.Primes) [Fact P.1.Prime] {M : aux_sym_3844.{u} (ZMod P.1)} {N : aux_sym_3844.{u} (aux_sym_7243 P)}
    (B : aux_sym_3844.BaseChange M N) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι (aux_sym_7243 P)) (A : M.Sub ι) :
    aux_sym_3844.aux_sym_6360 (M := N) ((B.app ι A).map (t.map (· ^ P.1))) = aux_sym_3844.aux_sym_6360 (M := N) ((B.app ι A).map t) := by
  classical
  let S : Set (aux_sym_7243 P) := Set.range fun q : κ × ι => t q.1 q.2
  let F : IntermediateField (ZMod P.1) (aux_sym_7243 P) := IntermediateField.adjoin (ZMod P.1) S
  have : FiniteDimensional (ZMod P.1) F :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  let b := Module.finBasis (ZMod P.1) F
  let aux_sym_410 : Matrix κ ι F := fun k i => ⟨t k i, IntermediateField.subset_adjoin _ _ ⟨(k, i), rfl⟩⟩
  have : CharP (aux_sym_7243 P) P.1 := charP_of_injective_algebraMap (algebraMap (ZMod P.1) (aux_sym_7243 P)).injective P.1
  have : CharP F P.1 := charP_of_injective_algebraMap (algebraMap (ZMod P.1) F).injective P.1
  let σ : F →ₐ[ZMod P.1] F :=
    { frobenius F P.1 with
      commutes' := fun c => by
        change (algebraMap (ZMod P.1) F c) ^ P.1 = algebraMap (ZMod P.1) F c
        rw [← map_pow, ZMod.pow_card] }
  have h1 : aux_sym_410.map F.val = t := by ext k i; rfl
  have h2 : (aux_sym_410.map σ).map F.val = t.map (· ^ P.1) := by
    ext k i
    change ((σ (aux_sym_410 k i) : F) : aux_sym_7243 P) = t k i ^ P.1
    change (((aux_sym_410 k i) ^ P.1 : F) : aux_sym_7243 P) = t k i ^ P.1
    rfl
  have r1 := B.reg F b aux_sym_410 A
  have r2 := B.reg F b (aux_sym_410.map σ) A
  have aux_sym_8248 := card_of_matrix_alg_hom_lem (M := M) σ b b aux_sym_410 A
  rw [h1] at r1
  rw [h2] at r2
  change _ = aux_sym_3844.aux_sym_6360 (M := M) ((AuxStruct26.Sub.aux_decl_151 fun _ => A).map (matrixDef_203 b aux_sym_410)) at r1
  change _ = aux_sym_3844.aux_sym_6360 (M := M) ((AuxStruct26.Sub.aux_decl_151 fun _ => A).map (matrixDef_203 b (aux_sym_410.map σ))) at r2
  have pos : (0 : ℝ) < Fintype.card (Fin (Module.finrank (ZMod P.1) F)) := by
    rw [Fintype.card_fin]
    exact_mod_cast Module.finrank_pos
  refine mul_left_cancel₀ pos.ne' ?_
  rw [r1, r2]
  exact mul_left_cancel₀ pos.ne' aux_sym_8248

end aux_sym_4249
