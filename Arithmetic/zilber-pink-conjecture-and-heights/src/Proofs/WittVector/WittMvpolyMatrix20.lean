import Proofs.General.ExpLogEnnreal
import Proofs.MvPolynomial.MvpolyPrimeFinset2
import Proofs.WittVector.WittMvpolyPoly89
import Foundations.MvPolynomial.MvpolyPolySubmoduleLe2
import Foundations.MvPolynomial.MvpolyPolyEnnrealEq2
import Foundations.WittVector.WittMvpolyPoly9

namespace aux_sym_5167.AuxNs2379
def auxDef_9730 (l : ℕ) : ℕ := 2 ^ (l - 3)
def auxDef_9395 (l : ℕ) : ℕ := (16 * l + 34) * (auxDef_9730 l + 1) ^ 2
def auxDef_14221 (l : ℕ) : ℕ := aux_sym_9444.aux_decl_936 2 (auxDef_9730 l) (auxDef_9395 l)
end aux_sym_5167.AuxNs2379

open MvPolynomial
noncomputable section
namespace aux_sym_5167.AuxNs2379
open aux_sym_4249.AuxNs4096.aux_sym_9450

section Defs
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)
def aux_decl_784 (B' : Matrix (Fin 2) (Fin 2) (WittVector p K)) : AuxStruct4 K (auxDef_2553 2 (m + 1)) →ₐ[K] AuxStruct4 K (auxDef_2553 2 (m + 1)) :=
  ev K _ (aux_sym_6310.aux_sym_47 B' (aux_sym_3790 p (auxDef_2553 2 (m + 1)) K))
def aux_sym_7565 (e : ℕ) : AuxStruct4 K (auxDef_2553 2 (m + 1)) →ₐ[K] AuxStruct4 K (auxDef_2553 2 (m + 1)) :=
  ev K _ ![WittVector.teichmuller p ((aux_sym_3790 p (auxDef_2553 2 (m + 1)) K 0).coeff 0) *
      aux_sym_6310.aux_sym_3211 p (aux_sym_3790 p (auxDef_2553 2 (m + 1)) K 0).coeff ^ e, aux_sym_3790 p (auxDef_2553 2 (m + 1)) K 1]
def aux_sym_2671 (e : ℕ) : aux_sym_3628 p (Fin 2) (AuxStruct4 K (auxDef_2553 3 (m + 1))) :=
  ![aux_sym_3790 p (auxDef_2553 3 (m + 1)) K 1 ^ e * aux_sym_3790 p (auxDef_2553 3 (m + 1)) K 2, aux_sym_3790 p (auxDef_2553 3 (m + 1)) K 0]
def auxDef_4684 (e g : ℕ) (Q : AuxStruct4 K (auxDef_2553 2 (m + 1))) : Prop :=
  ∀ a ∈ (aux_sym_7565 p K m e Q).support, g + aux_sym_8248 p a 0 ≤ (e + 1) * a ⟨(0, 0), Nat.succ_pos m⟩
end Defs

def finsuppDef_17 (p m : ℕ) (a : aux_sym_87 (auxDef_2553 2 (m + 1))) : ℕ :=
  Finsupp.weight (fun v : aux_sym_384 (auxDef_2553 2 (m + 1)) => v.1.2 * p ^ v.1.2) a

def wittMatrixPrimeDef_3 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m : ℕ) (B' : Matrix (Fin 2) (Fin 2) (WittVector p K))
  (a : aux_sym_87 (auxDef_2553 2 (m + 1))), ∀ b ∈ (aux_decl_784 p K m B' (monomial a 1)).support,
    aux_sym_8248 p b 0 + aux_sym_8248 p b 1 = aux_sym_8248 p a 0 + aux_sym_8248 p a 1 ∧ finsuppDef_17 p m b ≤ finsuppDef_17 p m a

def primeDef_71 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m : ℕ) (e : ℕ) (a : aux_sym_87 (auxDef_2553 2 (m + 1))),
  (∀ b ∈ (aux_sym_7565 p K m e (monomial a 1)).support, b ⟨(0, 0), Nat.succ_pos m⟩ = aux_sym_8248 p a 0 ∧ aux_sym_8248 p b 1 = aux_sym_8248 p a 1 ∧
    finsuppDef_17 p m b ≤ finsuppDef_17 p m a) ∧ auxDef_4684 p K m 1 0 (monomial a 1)

def AuxNs5696 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m : ℕ) (q D i N : ℕ) (T : ℝ)
  (B' : Fin q → Matrix (Fin 2) (Fin 2) (WittVector p K)), 2 ≤ q → 0 < T → 1 ≤ m → 1 ≤ i → AuxNs1240 q m D i N T →
  ∃ P : AuxStruct4 K (auxDef_2553 2 (m + 1)), P ≠ 0 ∧ P ∈ submoduleDef_85 p _ K 1 N ∧ ∀ v, aux_decl_784 p K m (B' v) P ∈ submoduleDef_52 p _ K (aux_sym_5845 {0}) (D + i) ∧
    ∀ e, 1 ≤ e → auxDef_4684 p K m e ((e - 1) * (D * p ^ m)) (aux_decl_784 p K m (B' v) P)

def primeDef_87 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m : ℕ) (e g : ℕ) (Q : AuxStruct4 K (auxDef_2553 2 (m + 1))),
  ¬ p ∣ e → auxDef_4684 p K m e g Q → X (aux_decl_227 m) ^ g ∣ ev K _ (aux_sym_2671 p K m e) Q

def auxDef_5921 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m : ℕ) (B B' : Matrix (Fin 2) (Fin 2) (WittVector p K))
  (e g : ℕ) (P : AuxStruct4 K (auxDef_2553 2 (m + 1))) (I : aux_sym_87 (auxDef_2553 2 (m + 1))), B' * B = 1 →
  X (aux_decl_227 m) ^ g ∣ ev K _ (aux_sym_6310.aux_sym_47 B' (aux_sym_2671 p K m e)) P →
  X (aux_decl_227 m) ^ g ∣ X (aux_decl_227 m) ^ ((e + m) * (aux_sym_8248 p I 0 + aux_sym_8248 p I 1)) * ev K _ (aux_sym_6310.aux_sym_47 B' (aux_sym_2671 p K m e)) (D p K I P)

def AuxNs3761 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (m : ℕ) (D i N : ℕ) (T : ℝ), 0 < T → 1 ≤ m →
  1 ≤ i → AuxNs1240 3 m D i N T → ∃ P : AuxStruct4 K (auxDef_2553 2 (m + 1)), P ≠ 0 ∧ P ∈ submoduleDef_85 p _ K 1 N ∧
    (∀ j : Fin 2, P ∈ submoduleDef_45 p _ K (aux_sym_5845 {j}) (N - D - i)) ∧
    ∀ (v : Fin 3) (e : ℕ), ¬ p ∣ e → P ∈ submoduleComapIInfDef_2 p K m v e ((e - 1) * D)

def auxDef_5790 : Prop := sumDef_117 → wittMatrixPrimeDef_3 → primeDef_71 → AuxNs5696
def auxDef_4016 : Prop := AuxNs5696 → primeDef_87 → auxDef_5921 → AuxNs3761
def auxDef_13142 : Prop := logDef_83 → AuxNs3761 → aux_sym_9444.AuxNs5078 → auxDef_8966 4 auxDef_9730 auxDef_14221

theorem aux_lem_9756 (mean : ennrealNnrealSumDef_4) (tail : sumDef_218) (pole : auxDef_4608) (count : auxDef_3891)
    (aux_sym_7415 : logDef_83) (frame : wittMatrixPrimeDef_3) (aux_sym_7565 : primeDef_71) (ex : auxDef_5790) (aux_sym_2671 : primeDef_87)
    (deriv : auxDef_5921) (aux : auxDef_4016) (cert : auxDef_13142) :
    AuxNs3761 ∧ (aux_sym_9444.AuxNs5078 → auxDef_8966 4 auxDef_9730 auxDef_14221) :=
  have h := aux (ex (count mean (pole tail)) frame aux_sym_7565) aux_sym_2671 deriv
  ⟨h, cert aux_sym_7415 h⟩

end aux_sym_5167.AuxNs2379
