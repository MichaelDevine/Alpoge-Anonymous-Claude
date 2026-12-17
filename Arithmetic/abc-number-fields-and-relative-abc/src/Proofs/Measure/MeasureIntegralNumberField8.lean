import Proofs.General.AuxLemmas1363
import Proofs.NumberField.NumberFieldLogEnnreal8

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.Box
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

def ennrealNnrealFinsetDef_2 (A : AuxStruct6) (ℓ : Nat.Primes) (y z : A.M.F) (R : ℕ) (i : ℤ) : ℝ≥0∞ :=
  (A.aux_sym_68 ℓ).T.rel (A.B.aux_sym_2528 ℓ ((y ⊞₂ z).step (i : ℝ)))
    ((Finset.Icc (-(R : ℤ)) R).sup fun j => A.B.aux_sym_2528 ℓ (y.step (j : ℝ) ⊓ z.step ((i - j : ℤ) : ℝ)))

def AuxNs6669 : Prop :=
  ∀ (A : AuxStruct6) (ℓ : Nat.Primes) (y z : A.M.F) (R : ℕ), aux_sym_10033.AuxNs2652 y R → aux_sym_10033.AuxNs2652 z R →
    A.B.aux_sym_139 ℓ y z = ∑ i ∈ Finset.Ioc (-(2 * R : ℤ)) (2 * R), (ennrealNnrealFinsetDef_2 A ℓ y z R i).toReal

def AuxNs1010 : Prop :=
  ∀ (A : AuxStruct6) (y z : A.M.F) (R : ℕ) (i : ℤ), A.AuxNs1526 y → A.AuxNs1526 z → aux_sym_10033.AuxNs2652 y R → aux_sym_10033.AuxNs2652 z R →
    (∀ ℓ, ennrealNnrealFinsetDef_2 A ℓ y z R i ≠ ∞) ∧ Summable fun ℓ : Nat.Primes => Real.log ℓ * (ennrealNnrealFinsetDef_2 A ℓ y z R i).toReal

def AuxNs6605 : Prop :=
  ∀ (A : AuxStruct6) (y z : A.M.F) (R : ℕ), 1 ≤ R → A.AuxNs1526 y → A.AuxNs1526 z → aux_sym_10033.AuxNs2652 y R → aux_sym_10033.AuxNs2652 z R →
    aux_sym_2669 (fun ℓ => A.B.aux_sym_139 ℓ y z) (A.D y + A.D z - A.D (y ⊞₂ z) + 2000 * R * Real.log (2 * R))

def AuxNs6520 : Prop :=
  ∀ (A : AuxStruct6) (y z : A.M.F) (R : ℕ) (P : Nat.Primes) (s : Finset (A.AuxStruct4 →+* AuxNs265 P)) (i : ℤ), A.AuxNs1526 y →
    A.AuxNs1526 z → aux_sym_10033.AuxNs2652 y R → aux_sym_10033.AuxNs2652 z R →
    ∑ τ ∈ s, AuxStruct315.rel ((A.auxDef_6224 ⟨P, τ⟩ (y ⊞₂ z)).step (i : ℝ)) ((A.auxDef_6224 ⟨P, τ⟩ y ⊞₂ A.auxDef_6224 ⟨P, τ⟩ z).step (i : ℝ)) ≤
      A.dim * (ennrealNnrealFinsetDef_2 A P y z R i).toReal

def AuxNs3374 : Prop :=
  ∀ (A : AuxStruct6) (y z : A.M.F) (R : ℕ) (P : Nat.Primes) (s : Finset (A.AuxStruct4 →+* AuxNs265 P)), A.AuxNs1526 y → A.AuxNs1526 z →
    aux_sym_10033.AuxNs2652 y R → aux_sym_10033.AuxNs2652 z R →
    ∑ τ ∈ s, ∫ p, |p.1 - p.2| ∂aux_sym_6440.aux_decl_825 (A.auxDef_6224 ⟨P, τ⟩ (y ⊞₂ z)) (A.auxDef_6224 ⟨P, τ⟩ y ⊞₂ A.auxDef_6224 ⟨P, τ⟩ z) ≤
      A.dim * (2 * A.B.aux_sym_139 P y z)

def AuxNs5509 : Prop :=
  ∀ (A : AuxStruct6) (y z : A.M.F) (R : ℕ), 1 ≤ R → A.AuxNs1526 y → A.AuxNs1526 z → aux_sym_10033.AuxNs2652 y R → aux_sym_10033.AuxNs2652 z R →
    A.AuxNs1162 (fun P => dist (A.auxDef_6224 P (y ⊞₂ z)) (A.auxDef_6224 P y ⊞₂ A.auxDef_6224 P z) ^ 2) (fun ℓ => 8 * R * A.B.aux_sym_139 ℓ y z) ∧
    A.AuxNs1162 (fun P => aux_sym_6129 (A.auxDef_6224 P y) (A.auxDef_6224 P z) - aux_sym_6129 y z) (fun ℓ => 4 * R * A.B.aux_sym_139 ℓ y z)

end aux_sym_5167.aux_sym_10058.AuxNs263.Box
