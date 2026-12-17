module
public import Proofs.Finset.FinsetCardOption26
public import Proofs.Finset.FinsetCardLe19
import Proofs.Finset.FinsetCardOption51
import Proofs.Scheme.SchemeSubmoduleFinset

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs429
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

def aux_sym_6308 [Val] (D j : ℕ) (p : AuxNs841) (l s : ℕ) : Prop := ∃ A : aux_sym_4547 (aux_sym_7815 l), sumProdDef_8 D j p A ∧
  ∀ row st side, aux_sym_1448 s (A row st side) ∧ ∀ a, AuxNs6840 j (j + 1) (A row st side a) ∧ aux_sym_2804 D (A row st side a) ≤ 2 ^ (2 * s)
def aux_sym_7208 [Val] (D j : ℕ) (p : AuxNs841) (l s : ℕ) {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H]
    (fl : G → Equiv.Perm H) (β ld : ℕ) : Prop := ∀ q : H, ∃ A : aux_sym_8605 (aux_sym_7815 l) H G β ld, cardSumProdDef_3 D j p fl (· + q) A ∧
  ∀ st v, aux_sym_1448 s (A st v) ∧ ∀ a, AuxNs6840 j (j + 1) (A st v a) ∧ aux_sym_2804 D (A st v a) ≤ 2 ^ (2 * s)

theorem aux_lem_861 [Val] {D j l s : ℕ} {p : AuxNs841} (h : aux_sym_5642 D j p 4 (2 ^ l) s) :
    aux_sym_6308 D j p l (1000 * (s + 2 ^ l)) := by
  obtain ⟨A, hA, hW⟩ := aux_exists_lem_125 h
  exact ⟨A, hA, hW⟩

def auxDef_6332 {k d : ℕ} (g : Fin d → zmodDef k) (β ld K C C' b n : ℕ) (φ : (Fin (K * n) → F) → SignType × ℤ) : Prop :=
  (∀ v, |(φ v).2| ≤ ((C + C' + b) * n : ℕ)) ∧ ∀ (V : Val) (D j l : ℕ), V.AuxNs346 j φ → (C + C' + b) * n ≤ D →
    n ∣ 2 ^ l → K * n ≤ 2 ^ l → aux_sym_7208 D j ⟨C * 2 ^ l / K, (C + b) * 2 ^ l, C' * 2 ^ l / K, K * 2 ^ l * aux_sym_6360 (2 ^ l)⟩ l
      (K * 2 ^ l * aux_sym_6360 (2 ^ l)) (fun i => Equiv.addRight (g i)) β ld

theorem aux_le_lem_8114 (h : submoduleDef_26) : ∃ K₀ : ℕ, ∀ ν k₀ : ℕ, ∃ k ≥ k₀, ∃ (d : ℕ) (g : Fin d → zmodDef k) (β ld : ℕ),
    0 < d ∧ d ^ ν ≤ 2 ^ k ∧ 0 < β ∧ (ld + 1) * d ≤ K₀ * β ∧ ∃ n₀ b K : ℕ, 0 < K ∧ ∀ C C' n : ℕ, 1 ≤ C →
      K * (C + b) ≤ C' → n₀ * (C + C') ^ 3 ≤ n → ∃ φ, auxDef_6332 g β ld K C C' b n φ := by
  obtain ⟨aux_sym_10459, hR⟩ := h
  refine ⟨aux_sym_10459 + 1, fun ν k₀ => ?_⟩
  obtain ⟨k, hk, d, g, β, ld, hd, h_step_38756, h_step_44397, hg, h_step_42921, n₀, b, hN⟩ := hR ν k₀
  obtain ⟨n₁, hn₁⟩ := AuxNs821.aux_le_lem_10623 b
  have hβ : 0 < β := lt_of_lt_of_le hd h_step_44397
  set K := AuxNs821.aux_sym_1123 (2 ^ k) d β ld with h_step_23840
  have hK0 : 0 < K := by simp only [h_step_23840, AuxNs821.aux_sym_1123]; omega
  refine ⟨k, hk, d, g, β, ld, hd, h_step_38756, hβ, by nlinarith, n₀ + n₁ + 2 * K, b, K, hK0, fun C C' n hC hC' hn => ?_⟩
  have hS : 1 ≤ (C + C') ^ 3 := Nat.one_le_pow _ _ (by omega)
  have h_step_17917 : 1 ≤ C' := le_trans (by nlinarith) hC'
  have e := Nat.mul_le_mul_left (n₀ + n₁ + 2 * K) hS
  obtain ⟨φ, hφ, hA⟩ := AuxNs821.le_of_submodule_lem_28 (J := (C + C' + b) * n) hd hβ hg
    (hN C C' n hC h_step_17917 (by nlinarith) ) le_rfl hC hC' (by nlinarith) (hn₁ (C + C') n (by omega) (by nlinarith))
  exact ⟨φ, hφ, fun V D j l hV hD hm hl q => hA V D j l hV hD hm hl q⟩

lemma aux_sym_6308.mono [Val] {D j l s s' : ℕ} {p p' : AuxNs841} (h : aux_sym_6308 D j p l s) (h0 : s ≤ s') (h1 : p'.e ≤ p.e)
    (h2 : p.b ≤ p'.b) (h3 : p'.ζ ≤ p.ζ) (h4 : p.m ≤ p'.m) : aux_sym_6308 D j p' l s' := by
  obtain ⟨A, ⟨ψ, hψ, hA⟩, hW⟩ := h
  refine ⟨A, ⟨ψ, fun x => (hψ x).mono h1 h2 h3 h4, hA⟩, fun row st side => ⟨aux_lem_18852 (hW row st side).1 h0, fun a => ?_⟩⟩
  obtain ⟨he, hn⟩ := (hW row st side).2 a
  exact ⟨he, hn.trans (pow_le_pow_right₀ (by norm_num) (by omega))⟩
lemma aux_sym_7208.mono [Val] {D j l s s' β ld : ℕ} {p p' : AuxNs841} {H G : Type} [Fintype H] [Fintype G] [AddCommGroup H]
    {fl : G → Equiv.Perm H} (h : aux_sym_7208 D j p l s fl β ld) (h0 : s ≤ s') (h1 : p'.e ≤ p.e) (h2 : p.b ≤ p'.b)
    (h3 : p'.ζ ≤ p.ζ) (h4 : p.m ≤ p'.m) : aux_sym_7208 D j p' l s' fl β ld := by
  intro q
  obtain ⟨A, hA, hW⟩ := h q
  refine ⟨A, fun x => (hA x).mono h1 h2 h3 h4, fun st v => ⟨aux_lem_18852 (hW st v).1 h0, fun a => ?_⟩⟩
  obtain ⟨he, hn⟩ := (hW st v).2 a
  exact ⟨he, hn.trans (pow_le_pow_right₀ (by norm_num) (by omega))⟩

end
end aux_sym_4249.AuxNs385.AuxNs429
