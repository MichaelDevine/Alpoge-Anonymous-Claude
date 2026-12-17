import Proofs.MvPolynomial.MvpolyMatrixFinrank26
import Proofs.NumberField.NumberFieldMvpolyMatrix126

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.M
open aux_sym_6671 aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_3000
open AuxNs6498 (aux_sym_360 AuxNs38 DerivationMatrixDetStruct AuxNs1678)
open AuxNs3532 (aux_sym_9993 auxDef_10180 CoprimeStruct)
variable (F : ℕ → ℕ) (S : aux_sym_10109)
def auxDef_6810 : Prop := ∀ (D : AuxStruct54) R, aux_sym_2788 D R → ∃ (s : AuxNs38) (l : ℕ) (H : aux_sym_6671.aux_sym_7836.AuxNs4060 s.N l), ∃ ν 𝒬 E₀, aux_sym_4729.C.MvpolyPrimeFinsetStruct (F R) s H ν 𝒬 ∧ aux_sym_7961.aux_sym_5171 D s E₀
def aux_sym_5618 : Prop := aux_sym_6624 S fun _ _ _ _ o m R => aux_sym_4729.C.aux_sym_10453 (F R) o m
def aux_sym_9571 : Prop := aux_sym_8139 S fun D 𝔱 _ o m x R => ∀ ε, aux_sym_9993 (S.C D) o m ε → ∃ (s : AuxNs38) (l : ℕ) (H : aux_sym_6671.aux_sym_7836.AuxNs4060 s.N l) (μ : Fin l → ℤ)
  (N₀ : ℕ) (K : aux_sym_6424) (W : aux_sym_2206.aux_sym_1752 D (S.C D) s K), auxDef_10180 s H μ ∧ (aux_sym_270 s.L (F R) ∧ N₀ ≤ F R ∧ K ≤ aux_sym_10787 (F R) ∧ aux_sym_4729.C.optionDef_38 (F R) W) ∧ R.factorial ∣ N₀ ∧
    aux_sym_10787 R ≤ K ∧ W.AuxNs5052 H N₀ ∧ W.primeDef_54 N₀ ∧ W.aux_sym_6097 o m ε.symm ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ N₀ → ∀ (v : aux_sym_360 p) r m₀ δ,
      CoprimeStruct (S.C D) 𝔱 o m x v K r m₀ δ → W.AuxNs635 N₀ v
def auxDef_4949 : Prop := aux_sym_8139 S fun D 𝔱 _ o m x R => ∀ ε, aux_sym_9993 (S.C D) o m ε → ∃ (s : AuxNs38) (l : ℕ) (H : aux_sym_6671.aux_sym_7836.AuxNs4060 s.N l) (μ : Fin l → ℤ)
  (N₀ : ℕ) (K : aux_sym_6424) (𝒢 : Set (DerivationMatrixDetStruct (S.C D) s K N₀)), auxDef_10180 s H μ ∧ (aux_sym_270 s.L (F R) ∧ N₀ ≤ F R ∧ K ≤ aux_sym_10787 (F R) ∧ ∀ g ∈ 𝒢, aux_sym_4729.C.AuxNs2430 (F R) g) ∧
    0 < N₀ ∧ R.factorial ∣ N₀ ∧ aux_sym_10787 R ≤ K ∧ AuxNs1678 (S.C D) s 𝒢 ∧ ∀ (p : ℕ) [Fact p.Prime], ¬ p ∣ N₀ → ∀ (v : aux_sym_360 p) r m₀ δ,
      CoprimeStruct (S.C D) 𝔱 o m x v K r m₀ δ → ∃ 𝒜, AuxNs6498.AuxStruct302 v (S.C D) s H 𝒜 𝒢 r (3 * m₀) (o.pr x) 𝔱 o m ε.symm

end aux_sym_4729.M
