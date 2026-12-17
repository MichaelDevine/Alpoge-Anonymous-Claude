import Proofs.Finset.FinsetSumLe31

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs301
open aux_sym_6671 AuxNs4961 AuxNs5415 Matrix
variable (S : aux_sym_10109)
structure aux_sym_9597 {D D' : AuxStruct54} (𝒰 : Set (aux_sym_5898 D'.n)) (R : ℕ) (α : aux_sym_2639.aux_sym_3340 D D') : Prop where
  hom : D.Hom D' α ∧ ∃ U₀, Top.AuxNs3660 D' U₀ ∧ (∀ a, α *ᵥ a ∈ U₀) ∧ (∃ N ≤ R, D'.AuxNs313 U₀ N) ∧ ∀ γ ∈ D'.aux_sym_5807 3,
    D'.Sub (U₀.map (aux_sym_5088 γ).mulVecLin) → aux_sym_2902.AuxNs4273 (U₀.map (aux_sym_5088 γ).mulVecLin) (R * R ^ 2) → U₀.map (aux_sym_5088 γ).mulVecLin ∈ 𝒰
  aux_sym_9322 : aux_sym_1382 D' R ∧ auxDef_5478 D' R
  ht : aux_sym_6835 R (auxDef_491 S D D' α) ∧ aux_sym_6835 R (auxDef_11930 S D')
def cardSumDef_15 : Prop := ∀ (D : AuxStruct54) R R' (ι : Type) [Fintype ι] (E : ι → AuxStruct54) (α : ∀ j, aux_sym_2639.aux_sym_3340 D (E j)) (β : ∀ j, aux_sym_2639.aux_sym_3340 (E j) D) (𝒰 : ∀ j, Set (aux_sym_5898 (E j).n)),
  aux_sym_6058 R → R ≤ R' → D.n ≤ R → Fintype.card ι ≤ R → (∀ j, aux_sym_9597 S (𝒰 j) R (α j) ∧ AuxNs4330 R (β j) ∧ ∀ W ∈ 𝒰 j, aux_sym_6835 R' (auxDef_11189 S (E j) W) ∧ ∀ j', ∀ W' ∈ 𝒰 j',
    aux_sym_6835 R' (auxDef_14013 S (E j) (E j') W W')) → (∀ U y, aux_sym_6671.E.AuxNs5436 D U y → Minimal (fun V => D.AuxNs458 V y ∧ V ≠ ⊥) U → ∀ a ∈ U,
      ∑ j, β j *ᵥ α j *ᵥ a = a) → aux_sym_6835 (A 99 R') (auxDef_6674 S D)
end aux_sym_4729.AuxNs301
