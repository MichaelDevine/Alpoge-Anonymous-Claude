module

public import Proofs.Measure.MeasureMatrixTendstoDefs
public import Proofs.Measure.MeasureMatrixFilterEq2
public import Proofs.Measure.MeasureFilterEnnrealIff
import Proofs.Submodule.SubmoduleTendstoNhds

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
universe u

namespace AuxStruct318
variable {R : Type} [CommRing R] (M : AuxStruct318.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ]
theorem aux_le_lem_7259 (A B C : M.toAuxStruct26.Sub ι) : M.rel A C ≤ M.rel A B + M.rel B C := AuxNs2399.aux_le_lem_7259 M A B C
theorem aux_le_lem_8682 (A B C : M.toAuxStruct26.Sub ι) : M.rel (A ⊓ C) (B ⊓ C) ≤ M.rel A B := AuxNs2399.aux_le_lem_8682 M A B C
theorem aux_le_lem_7067 (A B C : M.toAuxStruct26.Sub ι) : M.rel (A ⊔ C) (B ⊔ C) ≤ M.rel A B := AuxNs2399.aux_le_lem_7067 M A B C
theorem aux_le_lem_1306 (t : Matrix κ ι R) (A B : M.toAuxStruct26.Sub ι) : M.rel (A.map t) (B.map t) ≤ M.rel A B :=
  AuxNs2399.aux_le_lem_1306 M t A B
theorem le_of_matrix_lem_122 (t : Matrix κ ι R) (A B : M.toAuxStruct26.Sub κ) : M.rel (A.aux_sym_254 t) (B.aux_sym_254 t) ≤ M.rel A B :=
  AuxNs2399.le_of_matrix_lem_122 M t A B
end AuxStruct318
namespace AuxStruct318
variable {R : Type} [CommRing R]
theorem aux_lem_6750 (M : AuxStruct318.{u} R) (h : M.AuxNs416) : ∃ (N : AuxStruct328.{u} R) (φ : M.toAuxStruct26.Hom N.toAuxStruct26),
    (∀ ι [Fintype ι], Function.Surjective (φ.app ι)) ∧
    ∀ ι [Fintype ι] (A B : M.toAuxStruct26.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := AuxNs2399.aux_lem_6750 M h
def _root_.aux_sym_4249.AuxStruct26.Hom.AuxNs235 {M : AuxStruct26.{u} R} {N : AuxStruct318.{u} R} (φ : M.Hom N.toAuxStruct26) : Prop :=
  ∀ ι [Fintype ι] (B : N.toAuxStruct26.Sub ι), ∀ ε > 0, ∃ A, N.rel (φ.app ι A) B + N.rel B (φ.app ι A) < ε
theorem AuxNs416.aux_lem_21994 {M : AuxStruct318.{u} R} (h : M.AuxNs416) {ι : Type} [Fintype ι]
    (A : ℕ → M.toAuxStruct26.Sub ι) (hA : ∀ ε > 0, ∃ k, ∀ m ≥ k, ∀ n ≥ k, M.rel (A m) (A n) ≤ ε) :
    ∃ B, Tendsto (fun n => M.rel (A n) B + M.rel B (A n)) atTop (𝓝 0) :=
  (AuxNs2399.aux_lem_21994 h (AuxNs2399.aux_iff_lem_24.2 hA)).imp fun _ => AuxNs2399.tendsto_nhds_iff_of_filter_lem.1
theorem of_tendsto_nhds_lem_20 {M : AuxStruct318.{u} R} (h : ∀ ι [Fintype ι] (A : ℕ → M.toAuxStruct26.Sub ι),
    (∀ ε > 0, ∃ k, ∀ m ≥ k, ∀ n ≥ k, M.rel (A m) (A n) ≤ ε) →
    ∃ B, Tendsto (fun n => M.rel (A n) B + M.rel B (A n)) atTop (𝓝 0)) : M.AuxNs416 :=
  AuxNs2399.of_tendsto_nhds_lem_20 fun ι _ A hA => (h ι A (AuxNs2399.aux_iff_lem_24.1 hA)).imp fun _ => AuxNs2399.tendsto_nhds_iff_of_filter_lem.2
theorem _root_.aux_sym_4249.AuxStruct26.Hom.AuxNs235.aux_sym_383 {M : AuxStruct26.{u} R} {N P : AuxStruct328.{u} R} {φ : M.Hom N.toAuxStruct26}
    (hφ : AuxStruct26.Hom.AuxNs235 (N := N.toAuxStruct318) φ) (ψ : M.Hom P.toAuxStruct26) (c : ℝ≥0)
    (h : ∀ ι [Fintype ι] A B, P.rel (ψ.app ι A) (ψ.app ι B) = c * N.rel (φ.app ι A) (φ.app ι B)) :
    ∃! χ : N.toAuxStruct26.Hom P.toAuxStruct26, (∀ ι [Fintype ι] A, χ.app ι (φ.app ι A) = ψ.app ι A) ∧
      ∀ ι [Fintype ι] A B, P.rel (χ.app ι A) (χ.app ι B) = c * N.rel A B := AuxNs2399.aux_lem_131 hφ h
theorem eq_of_matrix_lem_599 (M : AuxStruct318.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι M.toAuxStruct26.subalgebraDef_25)
    (A : M.toAuxStruct26.Sub ι) (B : M.toAuxStruct26.Sub κ) : M.rel (A.matrixDef_198 t ⊔ B) B = M.rel A (B.matrixComapDef t) :=
  (AuxNs2399.aux_eq_lem_15046 M _ B).trans (AuxNs2399.eq_of_matrix_lem_843 M t A B)
theorem aux_eq_lem_16451 (M : AuxStruct318.{u} R) {ι : Type} [Fintype ι] (f : M.toAuxStruct26.subalgebraDef_25) (A B : M.toAuxStruct26.Sub ι) :
    M.rel (A.linearMapDef_4 f ⊔ B) B = M.rel A (B.linearMapComapDef_2 f) :=
  (AuxNs2399.aux_eq_lem_15046 M _ B).trans (AuxNs2399.aux_eq_lem_9466 M f A B)
theorem sum_eq_lem_805 (M : AuxStruct318.{u} R) {ι J : Type} [Fintype ι] [Fintype J] (A B : J → M.toAuxStruct26.Sub ι) :
    M.rel (AuxStruct26.Sub.aux_decl_151 A) (AuxStruct26.Sub.aux_decl_151 B) = ∑ j, M.rel (A j) (B j) := AuxNs2399.sum_eq_lem_805 M A B
theorem card_eq_lem_75 (M : AuxStruct318.{u} R) {ι κ : Type} [Fintype ι] [Fintype κ] (A B : M.toAuxStruct26.Sub κ) :
    M.rel (A.aux_sym_6674 ι) (B.aux_sym_6674 ι) = Fintype.card ι * M.rel A B := AuxNs2399.card_eq_lem_75 M A B
theorem aux_eq_lem_9896 (M : AuxStruct318.{u} R) :
    ∃ (N : AuxStruct328.{u} R) (φ : M.toAuxStruct26.Hom N.toAuxStruct26), AuxStruct26.Hom.AuxNs235 (N := N.toAuxStruct318) φ ∧
      ∀ ι [Fintype ι] (A B : M.toAuxStruct26.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B := AuxNs2399.aux_lem_5432 M
theorem aux_lem_5432 (M : AuxStruct318.{u} R) : ∃ (N : AuxStruct328.{u} R) (φ : M.toAuxStruct26.Hom N.toAuxStruct26),
    ∀ ι [Fintype ι] (A B : M.toAuxStruct26.Sub ι), N.rel (φ.app ι A) (φ.app ι B) = M.rel A B :=
  let ⟨N, φ, h⟩ := M.aux_eq_lem_9896
  ⟨N, φ, h.2⟩
end AuxStruct318

end aux_sym_4249
