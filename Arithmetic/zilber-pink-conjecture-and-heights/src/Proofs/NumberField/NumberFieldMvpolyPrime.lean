import Proofs.NumberField.NumberFieldMvpolyPrime2
import Proofs.NumberField.NumberFieldMvpolyPrime6

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxStruct12
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField aux_sym_10514
open aux_sym_4249.AuxNs4096 (aux_sym_7815 finrankSubmoduleDef_10)

def AuxNs1878 : Prop := AuxNs5972 → AuxNs4403 → AuxNs4345 → logDef_131 → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → AuxNs265 p) (ρ : κ → MvPolynomial ι (AuxNs265 p)) (pl : ℕ → ι)
    (x : AuxStruct7 ι Unit s k) (N : ℝ) (dp : aux_sym_10993 ι s (aux_sym_1120 ι n s k) → aux_sym_6157 ι κ Unit s → ℝ) (dq : Fin s → Unit → ℝ),
    (∀ c, (ρ c).totalDegree ≤ k ∧ eval z (ρ c) = 0) →
    aux_sym_5464 k < p → (aux_sym_5464 k : ℝ) ≤ N → N ^ 3 ≤ p →
    (∀ i : Fin s, dp (.inr (.inl i)) (.inr (.inr (.inl (i, ())))) = dq i ()) → AuxNs4035 x dq →
    E.sumDef_13 (listDef_82 ι κ Unit n s k x) (auxDef_13695 p (aux_sym_2524 ι κ Unit n s) N (mvpolyDef_76 (s := s) (k := k) n z ρ pl)) dp (1 / (aux_sym_5464 k : ℝ)) →
    ∀ i : Fin s, auxDef_13695 p (aux_sym_2524 ι κ Unit n s) N (mvpolyDef_76 (s := s) (k := k) n z ρ pl) (aux_sym_10233 κ n i) (aux_sym_1660 κ n x i) ≤ aux_sym_8628 k s i / aux_sym_5464 k

def AuxNs5318 : Prop := AuxNs5972 → AuxNs5497 → AuxNs4403 → AuxNs4345 → primeProdDef_3 → AuxNs1878 → logDef_131 → ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (n s k : ℕ),
  Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → s ≤ k →
  ∀ (p : ℕ) [Fact p.Prime] (z : ι → AuxNs265 p) (ρ : κ → MvPolynomial ι (AuxNs265 p)) (pl : ℕ → ι)
    (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (x : AuxStruct7 ι Unit s k) (N : ℝ)
    (dp : aux_sym_10993 ι s (aux_sym_1120 ι n s k) → aux_sym_6157 ι κ Unit s → ℝ) (dq : Fin s → Unit → ℝ),
    (∀ c, (ρ c).totalDegree ≤ k ∧ eval z (ρ c) = 0) →
    aux_sym_5464 k < p → (aux_sym_5464 k : ℝ) ≤ N → N ^ 3 ≤ p →
    (∀ i : Fin s, dp (.inr (.inl i)) (.inr (.inr (.inl (i, ())))) = dq i ()) → AuxNs4035 x dq →
    E.sumDef_13 (listDef_82 ι κ Unit n s k x) (auxDef_13695 p (aux_sym_2524 ι κ Unit n s) N (mvpolyDef_76 (s := s) (k := k) n z ρ pl)) dp (1 / (aux_sym_5464 k : ℝ)) →
    auxDef_4726 x (fun j _ => g j) τ γ → mvpolyPrimeDef_17 p n s k z ρ pl g τ γ

end aux_sym_5167.aux_sym_10058.AuxStruct12
