import Proofs.MvPolynomial.MvpolyNnrealCard2
import Proofs.General.Log4
import Proofs.MvPolynomial.MvpolyPrimeFinset2

namespace aux_sym_5167.AuxNs258
open E aux_sym_349 aux_sym_9444
def aux_sym_4564 (n m : ℕ) : ℕ := (100 * m ^ 3) ^ (200 * AuxNs6906.auxDef_13677 n)
def auxDef_10039 (a k : ℕ) : ℕ := aux_sym_4564 a (2 * k * aux_sym_5792.aux_decl_712 (a ^ 2) a (20 * k ^ 4))
def auxDef_11267 (a k : ℕ) : ℕ := (2 * k + 2) ^ (20 * (a + 1) ^ 4)
def aux_sym_3224 (F : ℕ → ℕ → ℕ) (a k : ℕ) : ℕ := (F (5 * a ^ 2) (auxDef_11267 a k) + 1) * auxDef_11267 a k
def auxDef_10945 : ℕ → ℕ → ℕ := AuxStruct14.auxDef_13421 (aux_sym_3224 auxDef_10039)
def size (d t : ℕ) : ℕ := aux_sym_10515 (auxDef_12660 AuxNs306.aux_decl_149 AuxNs306.auxDef_1065 auxDef_9187 d t)
def auxDef_4400 (B : ℕ → ℕ → ℕ) (d t : ℕ) : ℕ :=
  aux_sym_5446 F.auxDef_4394 d t (B (AuxStruct14.aux_sym_16 d t) (size d t)) ((B (AuxStruct14.aux_sym_16 d t) (size d t) + 1) * size d t)
end aux_sym_5167.AuxNs258

noncomputable section
namespace aux_sym_5167.AuxNs258
open E aux_sym_349 aux_sym_4249 AuxStruct14 aux_sym_9444 E.AuxNs6906

def finsetDef_199 : Prop := ∀ {A : aux_sym_279} (d : AuxNs273 A), d.aux_decl_646 2000 → ∀ (n : ℕ) (J t : ℝ) (𝔖 : Finset ℝ), 0 < n →
  10 ^ 6 * ((aux_sym_5687 2000 n : ℝ) + 1) ^ 3 ≤ t → t ^ auxDef_13677 n ≤ J → Real.log J ≤ t → (∀ z ∈ 𝔖, t ^ 2 ≤ z ∧ z ≤ 2 * J) →
  100 * (n : ℝ) * 𝔖.card ≤ t ^ 3 → ∃ S : AuxNs1460 d n, aux_sym_25 S (auxDef_12698 n) J t ∧
    aux_sym_6058 n (auxDef_12698 n) (auxDef_12698 n * auxDef_1777 n) S.c₀ J t ∧ S.sizes = 𝔖
def auxDef_9135 : Prop := logDef_127 → finsetDef_199
def auxDef_12365 : Prop := finsetDef_199 → cardDef_107 auxDef_10039
def auxDef_789 : Prop := auxDef_2544 aux_sym_9927 → ∀ F, cardDef_107 F → cardDef_135 mvpolyPrimeLogDef_3 (AuxNs258.aux_sym_3224 F)
def auxDef_6727 : Prop := auxDef_8966 AuxNs306.aux_decl_149 AuxNs306.auxDef_1065 auxDef_9187 → ∀ B, cardDef_135 AuxStruct12 B →
  ∀ d t : ℕ, aux_sym_4157.aux_sym_6738 d (1 / (t + 1)) (AuxNs258.auxDef_4400 B d t)
def AuxNs6786 : Prop := ∀ d t : ℕ, AuxNs258.auxDef_4400 AuxNs258.auxDef_10945 d t < aux_sym_4157.aux_sym_8097 2 (5 * 10 ^ 5 * 2 ^ d * (t + 2) - 1)
def auxDef_2375 : Prop := ∀ n A x : ℕ, A < aux_sym_4157.aux_sym_8097 2 x → aux_sym_4157.aux_sym_6738 1 (1 / (n + 1)) A →
  aux_sym_4157.NaturalInequalityAtInternal (1 / (n + 1)) (aux_sym_4157.aux_sym_8097 3 (x + 1) : ℕ)

theorem aux_lem_24948 (hS : auxDef_2544 aux_sym_9927) (hC : auxDef_8966 AuxNs306.aux_decl_149 AuxNs306.auxDef_1065 auxDef_9187) (hL : logDef_127)
    (h₀ : auxDef_9135) (h₁ : AuxNs258.auxDef_12365) (h₂ : AuxNs258.auxDef_789) (h₃ : auxDef_3064) (h₄ : AuxNs258.auxDef_6727) (h₅ : AuxNs258.AuxNs6786)
    (h₆ : AuxNs258.auxDef_2375) (n : ℕ) :
    aux_sym_4157.NaturalInequalityAtInternal (1 / (n + 1)) (aux_sym_4157.aux_sym_8097 3 (5 * 10 ^ 5 * 2 ^ 1 * (n + 2) - 1 + 1) : ℕ) :=
  h₆ n _ _ (h₅ 1 n) (h₄ hC _ (h₃ _ (h₂ hS _ (h₁ (h₀ hL)))) 1 n)

end aux_sym_5167.AuxNs258
