import Proofs.WittVector.WittMvpolyMatrix72
import Proofs.WittVector.WittMvpolyMatrix70

noncomputable section
namespace aux_sym_4781.AuxNs4098.AuxNs2724
open aux_sym_5167 aux_sym_5167.AuxNs191 aux_sym_5167.AuxNs191.AuxNs380
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167
open scoped ENNReal

def auxDef_5342 (p : ℕ) {m : ℕ} (α : Fin (m + 1) → ℕ) : ℕ := ∑ j : Fin (m + 1), p ^ (j : ℕ) * α j

def expEnnrealNnrealDef_2 (p m : ℕ) (θ c : ℝ) : ℝ≥0∞ :=
  ∑' α : Fin (m + 1) → ℕ, ENNReal.ofReal (Real.exp (-(c * auxDef_5342 p α / (θ * p ^ m))))

def expEnnrealDef : Prop := ∀ (p m : ℕ) (θ c : ℝ), 2 ≤ p → 0 < θ → 0 < c → expEnnrealNnrealDef_2 p m θ 1 ≠ 0 ∧
    expEnnrealNnrealDef_2 p m θ 1 ≠ ⊤ ∧
  expEnnrealNnrealDef_2 p m θ c ≤ ENNReal.ofReal (Real.exp (2 * c / θ) / c ^ (m + 1)) * expEnnrealNnrealDef_2 p m θ 1

def sumDef_208 : Prop := ∀ (p N q b X m : ℕ) (θ : ℝ), 2 ≤ p → 1 ≤ N → 8 * (q + 1) * N ≤ 2 ^ b →
    16 ≤ X →
  m + 1 = X ^ 2 * (2 * b) → 8 * (N : ℝ) ≤ θ → ∃ S : ℕ, (S : ℝ) ≤
      N * (m + 1) * (1 + 2 / X) * θ * p ^ m ∧
    q * ∑ i : Fin N, Set.ncard {a : Fin N → Fin (m + 1) → ℕ | ∑ k, auxDef_5342 p (a k) = S ∧
        (auxDef_5342 p (a i) : ℝ) < (m + 1) * (1 - 1 / X) * θ * p ^ m} <
      Set.ncard {a : Fin N → Fin (m + 1) → ℕ | ∑ k, auxDef_5342 p (a k) = S}

def wittMatrixPrimeDef_5 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (N q b X m : ℕ) (θ : ℝ)
    (aux_sym_2554 : Fin q → Matrix (Fin N) (Fin N) (WittVector p K)), 1 ≤ N → 8 * (q + 1) * N ≤ 2 ^ b →
             16 ≤ X →
    m + 1 = X ^ 2 * (2 * b) → 8 * (N : ℝ) ≤ θ →
    ∃ (P₀ : AuxStruct4 K fun _ : Fin N => m + 1) (γ : ℝ), P₀ ≠ 0 ∧
        P₀ ∈ submoduleDef_85 p (fun _ : Fin N => m + 1) K 1 γ ∧
      γ ≤ N * (m + 1) * (1 + 2 / X) * θ ∧ ∀ f i,
          ev K (fun _ : Fin N => m + 1) (wittMatrixRingHomDef_4 p K m N (aux_sym_2554 f)) P₀ ∈
        submoduleDef_52 p (fun _ : Fin N => m + 1) K (aux_sym_5845 {i}) ((m + 1) * (1 - 1 / X) * θ)

def auxDef_2951 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (ι : Type) [Fintype ι] [DecidableEq ι]
      (N m r c : ℕ)
    (u : Fin N → ι) (W : aux_sym_3628 p (Fin N) (AuxStruct4 K fun _ : ι => m + 1)) (Q : AuxStruct4 K fun _ : Fin N => m + 1)
    (γ : ℝ), m ≤ r →
    (∀ k, ∀ l < m + 1, (W k).coeff l ∈ submoduleDef_45 p (fun _ : ι => m + 1) K 1
        ((p : ℝ) ^ (l + 1) / (p : ℝ) ^ (m + 1))) →
    Q ∈ submoduleDef_45 p (fun _ : Fin N => m + 1) K 1 γ →
        (∀ k, Q ∈ submoduleDef_52 p (fun _ : Fin N => m + 1) K (aux_sym_5845 {k}) c) →
    ∃ Q' ∈ submoduleDef_45 p (fun _ : ι => m + 1) K 1 ((r + 1) * γ),
      ev K (fun _ : Fin N => m + 1) (fun k => aux_sym_3790 p (fun _ : ι => m + 1) K (u k) ^ r * W k) Q =
        (∏ k, aux_sym_2528 p (fun _ : ι => m + 1) K (X (u k)) ^ ((r - m) * c)) * Q'

def _root_.aux_sym_4781.AuxNs4098.wittPrimeCoeffDef_14 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (S : Type) [CommRing S] [CharP S p] (r m : ℕ), m ≤ r →
      ∀ (u : WittVector p S),
    ∀ j ≤ m, (u ^ r).coeff j = (WittVector.teichmuller p
        (u.coeff 0) ^ (r - m) * wittFinsetCoeffDef_6 p r m u).coeff j

def auxDef_935 : Prop := wittPrimeCoeffDef_14 → auxDef_2951
def auxDef_12774 : Prop := expEnnrealDef → sumDef_208
def auxDef_12890 : Prop := sumDef_208 → wittMatrixPrimeDef_5

end aux_sym_4781.AuxNs4098.AuxNs2724
