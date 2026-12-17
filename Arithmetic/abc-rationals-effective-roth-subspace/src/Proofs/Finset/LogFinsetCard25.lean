import Proofs.ZMod.ZmodPrimeLog5
import Proofs.Topology.ZmodPrimeFilter12
import Proofs.Metric.ZmodDistLogDefs2

namespace aux_sym_5167.AuxNs6095
def auxDef_3990 (n m : ℕ) : ℕ := ((100 * m ^ 3) ^ 200 * 3 ^ (100 * n ^ 2)) ^ (E.AuxNs6720.auxDef_154 n * 530)
end aux_sym_5167.AuxNs6095

noncomputable section
namespace aux_sym_5167.AuxNs6095
open E aux_sym_4249 AuxNs6720

def logFinsetCardDef_2 : Prop := ∀ {A : aux_sym_279} (d : AuxNs273 A), d.aux_decl_646 2000 → ∀ (n : ℕ) (J t : ℝ) (𝔖 : Finset ℝ), 0 < n →
  10 ^ 6 * ((aux_sym_4781.auxDef_12177 2000 n : ℝ) + 1) ^ 3 ≤ t → t ^ (auxDef_154 n * 530) ≤ J → 5 * (2 * Real.log J + 4) ^ n ≤ √t →
  (∀ z ∈ 𝔖, t ^ 2 ≤ z ∧ z ≤ 2 * J) → 100 * (n : ℝ) * 𝔖.card ≤ t ^ 3 → ∃ S : aux_sym_4781.AuxNs2854 d n, aux_sym_4781.CardStruct S (auxDef_154 n) J t ∧
    aux_sym_4781.LogStruct7 n (auxDef_154 n) (auxDef_154 n * 530) S.aux_sym_9884 J t ∧ S.sizes = 𝔖
def logDef_96 : Prop := ∀ (n : ℕ) (Q J : ℝ), 0 < n → 1 ≤ Q → (Q * 3 ^ (100 * n ^ 2)) ^ (auxDef_154 n * 530) ≤ J →
  ∃ t : ℝ, Q ≤ t ∧ t ^ (auxDef_154 n * 530) ≤ J ∧ 5 * (2 * Real.log J + 4) ^ n ≤ √t
def AuxNs6786 : Prop := ∀ j : ℕ, 2 ≤ j → aux_sym_6479.aux_sym_8016 (auxDef_10945 auxDef_3990) j ≤ aux_sym_4157.aux_sym_8097 2 (12 * j + 65)

def auxDef_5900 : Prop := logDef_108 → logFinsetCardDef_2
def auxDef_6627 : Prop := logDef_96 → logFinsetCardDef_2 → auxDef_12971 auxDef_3990
def AuxNs1088 : Prop := aux_sym_6479.auxDef_11104 → auxDef_4604 → AuxNs6786

theorem aux_lem_9466 (span : aux_sym_9444.auxDef_2544 aux_sym_9444.aux_sym_9927) (aux_sym_7086 : AuxNs5507 logDef_136)
    (aux_sym_7546 : auxDef_12365) (loc : auxDef_789) (aux_sym_5556 : aux_sym_6479.auxDef_3064) {L : ℕ → ℕ → ℕ} (rule : auxDef_12971 L) :
    aux_sym_6479.cardDef_135 AuxStruct12 (auxDef_10945 L) :=
  aux_sym_5556 _ (loc span _ (aux_sym_7546 aux_sym_7086 L rule))

section
variable (aux_sym_6549 : ∀ j, 2 ≤ j → aux_sym_6479.coprimeLogDef_4 j (aux_sym_6479.aux_sym_8016 (auxDef_10945 auxDef_3990) j)) (aux_sym_8097 : AuxNs6786)
include aux_sym_6549 aux_sym_8097

theorem aux_lem_2897 (nat : aux_sym_6479.auxDef_8597) (n : ℕ) : aux_sym_4157.NaturalInequalityAtInternal (1 / (n + 1)) (aux_sym_4157.aux_sym_8097 3 (12 * n + 90) : ℕ) :=
  nat n _ (12 * (n + 2) + 65) (aux_sym_8097 _ (by omega)) (aux_sym_6549 _ (by omega))

theorem aux_lem_16802 (h : aux_sym_6479.auxDef_13257) : aux_sym_6479.coprimeLogDef_5 (12 : ℕ) (78 : ℕ) :=
  h 12 65 (by norm_num) fun j hj => ⟨_, aux_sym_8097 j hj, aux_sym_6549 j hj⟩
end

end aux_sym_5167.AuxNs6095
