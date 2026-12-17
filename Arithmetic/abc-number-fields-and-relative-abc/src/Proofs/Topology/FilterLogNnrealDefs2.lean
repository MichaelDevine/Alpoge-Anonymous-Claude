import Proofs.Topology.ZmodPrimeTendstoLe

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_4249.AuxNs1028.AuxNs5013

structure aux_sym_6058 (n b C : ℕ) (c₀ J t : ℝ) : Prop where
  aux_sym_1586 : Real.log J ≤ t
  aux_sym_1946 : 20 ≤ J
  fld_723 : 20 ≤ b
  fld_360 : (C : ℝ) ≤ t ∧ 11 * (n : ℝ) + 20 ≤ t ∧ c₀ ≤ t ^ 2
  fld_1602 : t ^ C ≤ J
  fld_24 : t ^ (10 * (b + 30)) ≤ J

structure AuxNs1686 {A : aux_sym_279} (d : AuxNs273 A) (n : ℕ) where
  b : ℕ
  C : ℕ
  c₀ : ℝ
  J : ℝ
  hA : d.aux_decl_646 c₀
  aux_sym_9862 : aux_sym_6058 n b C c₀ J (Real.log J)
  ζ : ∀ P : Nat.Primes, AuxNs5297 (p := P) (A.res P) n
  ζ' : ∀ P : Nat.Primes, AuxNs5297 (p := P) (A.res P) n
  aux_sym_7346 : AuxNs4072 d b C J (aux_sym_8493 (1 / 2) (aux_sym_36 J) (Real.log J ^ b)) ζ
  aux_sym_5309 : ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
    AuxNs4096.AuxNs3623.AuxNs5031 (aux_sym_36 J) (aux_sym_8493 (1 / 2) (aux_sym_36 J) (Real.log J ^ b)) (aux_sym_7722 b J)
        (ζ' P) (ζ P)

namespace AuxNs1686
variable {A : aux_sym_279} {d : AuxNs273 A} {n : ℕ}
def t (W : AuxNs1686 d n) : ℝ := Real.log W.J
def Λ (W : AuxNs1686 d n) : Finset ℝ := aux_sym_8493 (1 / 2) (aux_sym_36 W.J) (Real.log W.J ^ W.b)
end AuxNs1686

def aux_sym_8380 : ℝ := 10 ^ 30
def aux_sym_7269 {A : aux_sym_279} (d : AuxNs273 A) (n : ℕ) : Filter (AuxNs1686 d n) := Filter.principal {W | aux_sym_8380 ≤ W.t}

class aux_sym_5701 (Q x : ℝ) (w : outParam ℤ) : Prop where
  le : |x| ≤ Q ^ w

end aux_sym_5167.E
