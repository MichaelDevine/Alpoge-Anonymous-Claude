module

public import Proofs.Measure.MeasureGaloisNumberField244
public import Proofs.Galois.GaloisNumberFieldAlgHom9
public import Proofs.Finset.FinsetSum28

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable (E : AuxNs3964 L)

def aux_sym_1039 (V : (L ≃ₐ[ℚ] L) × ℕ) : ℕ := V.2 / E.m₁ + 1

def auxDef_11666 (V : (L ≃ₐ[ℚ] L) × ℕ) (k : ℕ) : (L ≃ₐ[ℚ] L) × ℕ := (E.aux_sym_2504 ^ k * V.1, V.2 - k * E.m₁)

def aux_sym_6684 (f : AuxNs2220 L) (V : (L ≃ₐ[ℚ] L) × ℕ) (k : ℕ) : ℕ :=
  if k < E.aux_sym_1039 V then f (E.auxDef_11666 V k).1 (E.auxDef_11666 V k).2 else 0

open Classical in
def algHomDef_72 (f : AuxNs2220 L) (V : (L ≃ₐ[ℚ] L) × ℕ) (k : ℕ) : ℝ :=
  if ∀ k' < k, E.aux_sym_6684 f V k' = 0 then E.expDef_32 (E.auxDef_11666 V k).2 / E.P else E.expDef_32 (E.auxDef_11666 V k).2

def algHomDef_215 (f : AuxNs2220 L) (V : (L ≃ₐ[ℚ] L) × ℕ) : ℕ → ℝ :=
  aux_sym_141.aux_sym_239.aux_decl_341 (E.aux_sym_1039 V) (E.aux_sym_6684 f V) (E.algHomDef_72 f V)

def algHomDef_200 (f : AuxNs2220 L) (V : (L ≃ₐ[ℚ] L) × ℕ) (k : ℕ) : ℕ → ℝ :=
  aux_sym_141.aux_sym_239.auxDef_1280 (E.aux_sym_1039 V) (E.aux_sym_6684 f V) (E.algHomDef_72 f V) (E.g.β / E.sc.T) k

def sumDef_185 {ι : Type} [Fintype ι] (f : ι → AuxNs2220 L) : AuxNs2220 L := fun τ j => ∑ a, f a τ j

structure AlgHomStruct2 {ι : Type} [Fintype ι] (f : ι → AuxNs2220 L) (n m F : ℕ) (Λ : ℝ) : Prop where
  aux_sym_1418 : 1 ≤ n
  n_le_m : n ≤ m
  fld_2323 : F ≤ m
  fld_90 : (m : ℝ) ≤ E.Z
  aux_sym_2600 : m ≤ E.sc.n
  depth_le : ∀ a τ j, f a τ j ≤ n
  fld_2655 : ∀ a τ j, f a τ j ≠ 0 → j + E.m₁ < E.aux_sym_7328
  disjoint : ∀ a b, a ≠ b → ∀ τ j, f a τ j = 0 ∨ f b τ j = 0
  alg_hom_fld_12 : ∀ a, ∀ x y : (L ≃ₐ[ℚ] L) × ℕ, f a x.1 x.2 ≠ 0 → f a y.1 y.2 ≠ 0 → E.auxDef_12773 x = E.auxDef_12773 y → x = y
  aux_sym_2897 : ∀ V, E.algHomFinsetSumDef_4 (sumDef_185 f) V ≤ F
  aux_sym_4953 : ∀ a τ j, f a τ j ≠ 0 → E.expDef_32 (j + 1) ≤ Λ
  fld_872 : (F : ℝ) * Λ / E.P ≤ E.A
  fld_2153 : 0 ≤ Λ

def auxDef_2186 (i : ℕ) : ℕ := (E.aux_sym_7328 - 1 - i) / E.m₁

end aux_sym_10207.AuxNs3964

end
