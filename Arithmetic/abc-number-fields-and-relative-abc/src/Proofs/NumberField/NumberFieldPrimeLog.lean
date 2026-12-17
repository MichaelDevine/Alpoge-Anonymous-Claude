import Proofs.WittVector.WittNumberFieldMatrix5
import Proofs.Topology.ZmodPrimeFilter15

noncomputable section
namespace aux_sym_5167.aux_sym_10058
open scoped NNReal BigOperators
open aux_sym_4249 aux_sym_4249.AuxNs1028 NumberField aux_sym_5167.E aux_sym_5167.E.AuxNs3967
open aux_sym_4249.AuxNs4096 (aux_sym_7815 AuxStruct286)
open aux_sym_4249.AuxNs4096.AuxNs5507 (aux_decl_877)

def primeFinsetDef_15 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : aux_sym_1256.zmodPrimeDef_17 p) (n : ℕ) (η : ℝ) (Λ : Finset ℝ), 0 < n → 0 < η → η < 1 / 4 →
    (∀ l ∈ Λ, 2 ≤ l ∧ 2 * l ≤ p) → (∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → aux_sym_1256.aux_sym_231 η l ≤ aux_sym_1256.lo η l') → 7 ≤ p →
    ∃ 𝒥 : aux_sym_1256.AuxNs1114 W n η Λ, (𝒥.zmodDistNnrealDef_4 ∧ zmodDistNnrealDef_5 𝒥) ∧ ∀ l : Λ, ∃ S : aux_sym_1256.AuxNs2966 W n l η,
      E.AuxNs6906.auxDef_12567 S ∧ ∀ (j : Fin n) E, AuxNs2909 E →
        𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = S.aux_decl_62 (S.T.G (j + 1) E)

def logFinsetCardDef_3 : Prop :=
  ∀ {A : aux_sym_279} (d : AuxNs273 A) (n : ℕ) (J t : ℝ) (𝔖 : Finset ℝ), 0 < n → 10 ^ 6 * ((aux_sym_5687 2000 n : ℝ) + 1) ^ 3 ≤ t →
    t ^ (E.AuxNs6720.auxDef_154 n * 530) ≤ J → 5 * (2 * Real.log J + 4) ^ n ≤ √t →
    (∀ z ∈ 𝔖, t ^ 2 ≤ z ∧ z ≤ 2 * J) → 100 * (n : ℝ) * 𝔖.card ≤ t ^ 3 →
    ∃ S : AuxNs1460 d n, aux_sym_25 S (E.AuxNs6720.auxDef_154 n) J t ∧ aux_sym_6058 n (E.AuxNs6720.auxDef_154 n) (E.AuxNs6720.auxDef_154 n * 530) S.c₀ J t ∧
      S.sizes = 𝔖 ∧ S.c₀ = 2000 ∧
      ∃ ξ : ∀ P : Nat.Primes, matrixZmodNnrealDef_2 (p := P) (A.res P) n, ∀ P ∈ S.W, AuxNs4129 (S.ζ' P) (ξ P) S.κ' S.lam

def auxDef_8191 : Prop := primeFinsetDef_15 → logFinsetCardDef_3

end aux_sym_5167.aux_sym_10058
