module
public import Proofs.WittSubspace.FieldArtinGaloisStable

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

theorem ArtinGaloisStableNs.artin_galois_mem_of_matrix_lem_14 {T : Closed2} {ω : Module.Basis D ℤ O} {P : Nat.Primes} {𝔓 : Ideal O}
    {u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)} {f : ℕ} (val_fld_6550 : ArtinGaloisStableNs T ω P 𝔓 u f) {Γ : Type} [Group Γ]
    (a : T.ConvexMeasureNs1594 Γ) (a' : val_fld_6550.T'.ConvexMeasureNs1594 Γ)
    (ha : ∀ (g : Γ) {κ : Type} [Fintype κ], ∀ S ∈ val_fld_6550.T'.C κ, val_fld_6550.J κ (a'.app g S) = a.app g (val_fld_6550.J κ S))
    (g : Γ) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : val_fld_6550.T'.Sub κ) (hS : S ∈ val_fld_6550.T'.C κ) :
    a'.app g (val_fld_6550.iso κ' (((val_fld_6550.iso κ).symm S).map t)) = val_fld_6550.iso κ' (((val_fld_6550.iso κ).symm (a'.app g S)).map t) := by
  apply (val_fld_6550.J κ').injective
  rw [ha g _ (val_fld_6550.prop_fld_2064 t S hS), val_fld_6550.matrix_fld_8, val_fld_6550.matrix_fld_8, ha g S hS, matrixMatrixDef_244, matrixMatrixDef_244,
    a.map g _ _ ((val_fld_6550.core_arithmetic_eq_zero_lem_1004 S).1 hS).1]

end AnalyticZeroFree.Field
