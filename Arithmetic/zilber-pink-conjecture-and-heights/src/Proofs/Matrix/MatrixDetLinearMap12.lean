module
public import Proofs.Derivation.DerivationMatrixDet4

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

open scoped ContDiff
open aux_sym_5167.AuxStruct51

def auxDef_11426 (M : ℕ) : ℂ := exp (2 * Real.pi * I / (8 * M ^ 2))

def aux_sym_7552 (g M : ℕ) : Subalgebra ℚ (aux_sym_765 g) :=
  sInf {S | algebraMap ℂ (aux_sym_765 g) (auxDef_11426 M) ∈ S ∧ (∀ c, aux_sym_3115 M c ∈ S) ∧ (∀ E, matrixDetDef_33 M E ∈ S) ∧
    ∀ F ∈ S, ∀ (f : Frame g M) (i : optionDef_95 g),
      cardDef_99 (Function.update (fun s => aux_sym_3115 M (f s)) i F) ∈ S}

def auxDef_4810 {M : ℕ} (a b : aux_sym_10374 g M) : Prop :=
  ∀ j, (a.1 j : ℕ) % 2 = (b.1 j : ℕ) % 2 ∧ (a.2 j : ℕ) % 2 = (b.2 j : ℕ) % 2

structure AuxStruct158 (g M : ℕ) where
  map : (optionDef_95 g → ℂ) → optionDef_95 g → ℂ
  contDiffOn : ContDiffOn ℂ ∞ map (aux_sym_1936 g)
  mapsTo : Set.MapsTo map (aux_sym_1936 g) (aux_sym_1936 g)
  surjOn : Set.SurjOn map (aux_sym_1936 g) (aux_sym_1936 g)
  act : Matrix (Fin g) (Fin g) ℂ → Matrix (Fin g) (Fin g) ℂ
  factor : Matrix (Fin g) (Fin g) ℂ → ℂ
  fld_2967 : ∀ x : aux_sym_1936 g, matrixDef_67 (map x) = act (matrixDef_67 x.1)
  map_none : ∀ x : aux_sym_1936 g, map x none = x.1 none * factor (matrixDef_67 x.1)
  aux_sym_4023 : ∀ τ, AuxNs1421 τ → factor τ ≠ 0
  perm : Equiv.Perm (aux_sym_10374 g M)
  fld_424 : Equiv.Perm (aux_sym_10374 g 2)
  exponent : aux_sym_10374 g M → ℕ
  fld_377 : ℕ
  fld_849 : ℕ
  fld_809 : ∀ a s, auxDef_11568 a s → auxDef_11568 (perm a) (fld_424 s)
  fld_1841 : ∀ a b, auxDef_4810 a b → auxDef_4810 (perm a) (perm b)
  aux_sym_3965 : ∀ τ, AuxNs1421 τ → ∀ a,
    matrixComplexDef_138 M τ a = auxDef_11426 M ^ exponent a * factor τ * matrixComplexDef_138 M (act τ) (perm a)
  aux_sym_10466 : ∀ τ, AuxNs1421 τ → ∀ E : Fin g → aux_sym_10374 g M,
    matrixDetComplexDef_47 M τ E = auxDef_11426 M ^ (fld_849 + ∑ i, exponent (E i)) * factor τ ^ (g + 2) *
      matrixDetComplexDef_47 M (act τ) (perm ∘ E)
  det_linear_map_fld : ∀ x : aux_sym_1936 g, LinearMap.det (fderiv ℂ map x : (optionDef_95 g → ℂ) →ₗ[ℂ] optionDef_95 g → ℂ) =
    auxDef_11426 M ^ fld_377 * factor (matrixDef_67 x.1) ^ (2 * g + 3)

def AuxStruct158.aux_decl_258 {M : ℕ} (Γ : AuxStruct158 g M) : aux_sym_765 g →ₐ[ℂ] aux_sym_765 g :=
  AuxNs6910.aux_decl_258 Γ.map Γ.contDiffOn Γ.mapsTo

def AuxNs4809 (g M : ℕ) (c : ℝ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, AuxNs1421 τ → ∃ Γ : AuxStruct158 g M, AuxNs1503 c (Γ.act τ)

def auxDef_358 : Prop :=
  ∀ g : ℕ, ∃ c : ℝ, 0 < c ∧ ∀ M : ℕ, 0 < M → 4 ∣ M → AuxNs4809 g M c

end aux_sym_5167.aux_sym_6953
