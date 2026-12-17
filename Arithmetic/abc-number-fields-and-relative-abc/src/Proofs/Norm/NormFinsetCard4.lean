module

public import Proofs.Norm.NormFinsetCard
import Proofs.Finset.FinsetCardOption41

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

abbrev aux_sym_6401 (D aux_sym_9860 : Type) :=
  Σ q : aux_sym_941 D aux_sym_9860 ⊕ AuxStruct77 D aux_sym_9860, Fin (q.elim (fun _ => 640) fun _ => 1279)

open aux_sym_4249.AuxNs385.AuxNs429.aux_sym_348 in
theorem star (D aux_sym_9860 : Type) [Fintype D] [Fintype aux_sym_9860] (c : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c', ∀ (𝒜 : AuxNs6218) (X : Type) [Fintype X] (π : D → Equiv.Perm X) nR N K (B : ℕ) (Ψ : ℝ), 𝒜.AuxNs149 → 𝒜.k < 𝒜.km →
    aux_sym_7695 𝒜.𝓕 𝒜.p (𝒜.P.i₀ + 𝒜.k) →
    aux_sym_7322 𝒜 c nR N (fun (k : D × aux_sym_1288 D aux_sym_9860 × aux_sym_1288 D aux_sym_9860) b o => (aux_sym_9551 π k.1 b o, cond b k.2.2 k.2.1)) K Ψ →
    c' * (K + 1) < 𝒜.z → card X * card (D × aux_sym_1288 D aux_sym_9860 × aux_sym_1288 D aux_sym_9860) * Ψ ≤ B ^ 2 → nR ≤ 𝒜.nb →
    c' * card X * 𝒜.Γ.aux_decl_53 c' ≤ 𝒜.nb →
    aux_sym_7322 (𝒜.next 1) c' (nR + c' * card X * 𝒜.z) (N + c' * (B + card X)) (fun (k : aux_sym_6401 D aux_sym_9860) b => aux_sym_4233 π k.1 b)
      (c' * (K + 1)) ((1 + δ) * (Ψ / 640) + c' * card X + c' * (𝒜.z * 𝒜.σ₁)) := by
  obtain ⟨ε, hε, hεδ⟩ : ∃ ε : ℝ, 0 < ε ∧ (1 + ε) ^ 2 = 1 + δ :=
    ⟨√(1 + δ) - 1, sub_pos.2 (Real.lt_sqrt_of_sq_lt (by linarith)), by
      rw [add_sub_cancel, Real.sq_sqrt (by linarith)]⟩
  obtain ⟨t, ht⟩ := exists_nat_ge (1 + δ + 2 * ((1 + ε) * (1 + ε⁻¹)))
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = card (AuxStruct77 D aux_sym_9860) * (14 * c + 1400 + 2) + (14 * c + 1400) := ⟨_, rfl⟩
  obtain ⟨c₂, hn⟩ := norm (aux_sym_941 D aux_sym_9860 ⊕ AuxStruct77 D aux_sym_9860) (Fin 5) aux_sym_199 (by rintro (_ | _) <;> simp)
    (card (aux_sym_941 D aux_sym_9860) * (c₁ + 2) + card (aux_sym_1288 D aux_sym_9860 × aux_sym_1288 D aux_sym_9860) + card (AuxStruct77 D aux_sym_9860 × Fin 4) + 22 * c₁ + 7000) hε
  obtain ⟨c', hc'⟩ : ∃ c', c' = 2 * c₂ + 40 + (t + 4) * card (AuxStruct77 D aux_sym_9860) + t + card (aux_sym_1288 D aux_sym_9860) + c := ⟨_, rfl⟩
  refine ⟨c', fun 𝒜 X _ π nR N K B Ψ ok hk ⟨A, ⟨ψ, hψ, hsplit⟩, hA⟩
    ⟨R, Λ, _, _, cl, n, aux_sym_5829, V, hR, h_step_28406, hst, h_step_55938, hK, hΨ⟩ hz hB hnb aux_sym_2965 => ?_⟩
  have hG : 4 * card (AuxStruct77 D aux_sym_9860) ≤ (t + 4) * card (AuxStruct77 D aux_sym_9860) := Nat.mul_le_mul_right _ (by omega)
  have h_step_47719 : c₂ * (2 * K + 1) + 40 * (K + 1) ≤ c' * (K + 1) :=
    le_trans (by nlinarith) (Nat.mul_le_mul_right (K + 1) (by omega : 2 * c₂ + 40 ≤ c'))
  obtain ⟨V', h_step_38806, s₁⟩ := aux_decl_412 ok hk hψ h_step_28406 (fun k o ω => (hK k o ω).trans (by omega)) (hR.trans hnb)
    (le_trans (by
      rw [Fintype.card_prod, mul_comm (card X)]
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (aux_le_lem_9505 (by omega))) aux_sym_2965)
    (le_trans (by
      rw [Fintype.card_prod, Fintype.card_prod _ X]
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (le_trans (aux_sym_10453.fin.mono (by omega)) aux_le_lem_325)) aux_sym_2965) hst
  obtain ⟨n', hn'⟩ : ∃ n' : aux_sym_2821 D aux_sym_9860 → X → (R ⊕ ((AuxStruct77 D aux_sym_9860 × X) × Fin 𝒜.z) × (Bool ⊕ Unit) → F) → ℕ,
    n' = fun k o ω => n k o fun r => ω (.inl r) := ⟨_, rfl⟩
  rw [← hn'] at s₁
  have h_step_26705 : ∀ k o, aux_sym_3631 𝒜.Γ c (n' k o) := fun k o => hn' ▸ (h_step_55938 k o).comp _
  have hK' : ∀ k o ω, n' k o ω ≤ K := fun k o ω => hn' ▸ hK ..
  have h_step_44832 : ∀ ω, aux_sym_8606 𝒜.σ₁ (aux_sym_10838 aux_sym_5829 (𝒜.P.i₀ + 𝒜.k)) ω → ∑ k, ∑ o, (n' k o ω : ℝ) ^ 2 ≤ Ψ :=
    fun ω hω => hn' ▸ hΨ _ (aux_lem_33467 hω)
  have hμ := fun o => hc₁ ▸ card_lem_80 (fun u b => Sum.inr (u, b)) o h_step_26705
  have aux_sym_6674 : ∀ ω o g row, (aux_sym_255 n' (fun u b => Sum.inr (u, b)) o ω g).2 row ≤
      8 * aux_sym_10091 (aux_sym_255 n' (fun u b => Sum.inr (u, b)) o ω g).1 := fun ω o g row =>
    aux_le_lem_9015 (c := aux_sym_10091 (auxDef_5647 (n' · · ω) o g)) (by have := aux_le_lem_8334 (n := (n' · · ω)) o g; have := hK' (aux_sym_390 g) o ω; omega)
  have s₂ := aux_sym_348.aux_sym_243 (𝒜 := 𝒜.next 1) hA hsplit hμ hK' (by dsimp only; omega) (fun ω hω => aux_decl_269 (h_step_44832 ω hω) hB) s₁
  have s₃ := aux_sym_4661 (𝒜 := 𝒜.next 1) (fun o => (hμ o).map opt) (fun _ _ _ => rfl) s₂
  refine (hn (𝒜.next 1) X X _ _ (fun q b => aux_sym_4233 π q b) _ (2 * K) _ (3 * B) _ _ V' h_step_38806
    (fun q b => (aux_sym_4233 π q b).injective)
    (fun q p o => (card_lem_67 (fun k o => (h_step_26705 k o).mono (by omega)) hμ (fun o => (hμ o).map opt) q p o).mono (by omega))
    (s₃.mono (by omega) le_rfl) (fun q p o ω => aux_lem_4494 (fun _ _ => rfl) (aux_sym_6674 ω) (hK' · · ω) q p o)
    (by dsimp only; omega)
    (fun ω hω => (sum_lem_235 (fun _ _ => rfl) (aux_sym_6674 ω)).trans (Nat.mul_le_mul_left 3 (aux_decl_269 (h_step_44832 ω hω) hB)))
    fun ω hω => card_sum_le_lem_55 (𝒜 := 𝒜.next 1) hε (fun k o => (hK' k o ω).trans (by dsimp only; omega)) (aux_le_lem_3735 hω)
      (h_step_44832 ω hω)).mono (by omega) ?_ ?_ (by omega) ?_
  · have : card (AuxStruct77 D aux_sym_9860) * 3 ≤ c' := by omega
    rw [Fintype.card_sum, Fintype.card_prod,        Fintype.card_prod, Fintype.card_prod _ X, Fintype.card_fin,
      show card (Bool ⊕ Unit) = 3 by simp]
    nlinarith [Nat.mul_le_mul_right (card           X * 𝒜.z) this]
  · nlinarith [Nat.mul_le_mul_right B (by omega : 31 ≤ c'),
      Nat.mul_le_mul_right (card X) (by omega : 4 * card (AuxStruct77 D aux_sym_9860) ≤ c')]
  · have pos : 0 ≤ (1 + ε) * (1 + ε⁻¹) := by positivity
    have h1 : ((1 + δ) * card (AuxStruct77 D aux_sym_9860) + c₂ : ℝ) ≤ c' := by
      have : t * card (AuxStruct77 D aux_sym_9860) + c₂ ≤ c' := by rw [add_mul] at hc'; omega
      refine le_trans ?_ (Nat.cast_le.2 this); push_cast; gcongr; linarith
    have h2 : (2 * ((1 + ε) * (1 + ε⁻¹)) : ℝ) ≤ c' :=
      le_trans (by linarith) (Nat.cast_le.2 (by omega : t ≤ c'))
    have h3 := mul_le_mul_of_nonneg_right h1 (card X).cast_nonneg
    have h4 := mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ 𝒜.z * 𝒜.σ₁)
    rw [← hεδ] at h3 ⊢
    dsimp only
    linarith

end
end aux_sym_4249.AuxNs385.AuxNs429
