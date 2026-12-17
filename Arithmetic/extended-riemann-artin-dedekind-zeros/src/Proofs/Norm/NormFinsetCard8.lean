module

public import Proofs.Norm.NormFinsetCard5
import Proofs.Finset.FinsetCardOption91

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
    ∃ c', ∀ (𝒜 : AuxNs6218) (X : Type) [Fintype X] (π : D → Equiv.Perm X) nR N K (B : ℕ) (Ψ : ℝ),
    𝒜.AuxNs149 → 𝒜.k < 𝒜.km →
    aux_sym_7695 𝒜.𝓕 𝒜.p (𝒜.P.i₀ + 𝒜.k) →
    aux_sym_7322 𝒜 c nR N (fun (k : D × aux_sym_1288 D aux_sym_9860 × aux_sym_1288 D aux_sym_9860) b o => (aux_sym_9551 π k.1 b o, cond b k.2.2 k.2.1)) K Ψ →
    c' * (K + 1) < 𝒜.z → card X * card (D × aux_sym_1288 D aux_sym_9860 × aux_sym_1288 D aux_sym_9860) * Ψ ≤ B ^ 2 → nR ≤ 𝒜.nb →
    c' * card X * 𝒜.Γ.aux_decl_53 c' ≤ 𝒜.nb →
    aux_sym_7322 (𝒜.next 1) c' (nR + c' * card X * 𝒜.z) (N + c' * (B + card X))
      (fun (k : aux_sym_6401 D aux_sym_9860) b => aux_sym_4233 π k.1 b)
      (c' * (K + 1)) ((1 + δ) * (Ψ / 640) + c' * card X + c' * (𝒜.z * 𝒜.σ₁)) := by
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = card (AuxStruct77 D aux_sym_9860) * (14 * c + 1400 + 2) + (14 * c + 1400) := ⟨_, rfl⟩
  obtain ⟨ε, hε0, h_step_13664⟩ : ∃ ε : ℝ, 0 < ε ∧ (1 + ε) ^ 2 = 1 + δ :=
    ⟨√(1 + δ) - 1, by simpa using Real.sqrt_lt_sqrt zero_le_one (by linarith : 1 < 1 + δ),
      by simpa using Real.sq_sqrt (by linarith : 0 ≤ 1 + δ)⟩
  obtain ⟨t, ht⟩ := exists_nat_ge (1 + δ + 2 * (1 + ε) * (1 + ε⁻¹))
  obtain ⟨c₂, hc₂⟩ := norm (aux_sym_941 D aux_sym_9860 ⊕ AuxStruct77 D aux_sym_9860) (Fin 5) aux_sym_199 (by rintro (_ | _) <;> simp)
    (card (aux_sym_941 D aux_sym_9860) * (c₁ + 2) + card (aux_sym_1288 D aux_sym_9860 × aux_sym_1288 D aux_sym_9860) + card (AuxStruct77 D aux_sym_9860 × Fin 4) + 22 * c₁ + 7000)
    hε0
  obtain ⟨c', hc'⟩ : ∃ c', c' = 2 * c₂ + 40 + t * card (AuxStruct77 D aux_sym_9860) + 4 * card (AuxStruct77 D aux_sym_9860) + t +
    card (aux_sym_1288 D aux_sym_9860) + c := ⟨_, rfl⟩
  refine ⟨c', fun 𝒜 X _ π nR N K B Ψ ok hk hX h_step_44574 hz hB hnR hnb => ?_⟩
  obtain ⟨R, Λ, _, _, cl, n, aux_sym_5829, V, hR, hV, hS, hO, hK, hΨ⟩ := h_step_44574
  obtain ⟨A, ⟨ψ, hψ, h_step_51863⟩, hA⟩ := hX
  have h2K : 2 * (K + 1) ≤ c' * (K + 1) := Nat.mul_le_mul_right _ (by omega)
  have h_step_47719 : K < 𝒜.z := by omega
  have hzs : 𝒜.z ≤ 𝒜.Γ.aux_decl_53 c' := (Nat.le_self_pow (by omega) _).trans aux_le_lem_325
  obtain ⟨V', hV', hS'⟩ := aux_decl_412 ok hk hψ hV (fun _ _ _ => (hK ..).trans h_step_47719.le)
    (hR.trans hnR)
    (le_trans (by
      rw [Fintype.card_prod, mul_comm (card X)]
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (aux_le_lem_9505 (by omega))) hnb)
    (le_trans (by
      rw [Fintype.card_prod _ (Fin _), Fintype.card_prod (AuxStruct77 D aux_sym_9860) X, Fintype.card_fin]
      exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) hzs) hnb) hS
  set bit := fun u b => (.inr (u, b) : R ⊕ ((AuxStruct77 D aux_sym_9860 × X) × Fin 𝒜.z) × (Bool ⊕ Unit))
  set n' := fun k o (ω : R ⊕ ((AuxStruct77 D aux_sym_9860 × X) × Fin 𝒜.z) × (Bool ⊕ Unit) → F) =>
    n k o fun r => ω (.inl r)
  have aux_sym_1930 : ∀ k o, aux_sym_3631 𝒜.Γ c (n' k o) := fun k o => (hO k o).comp Sum.inl
  have hμ : ∀ o, aux_sym_3631 𝒜.Γ c₁ (aux_sym_255 n' bit o) := fun o => by rw [hc₁]; exact card_lem_80 bit o aux_sym_1930
  have ho : ∀ o, aux_sym_3631 𝒜.Γ c₁ fun ω => opt (aux_sym_255 n' bit o ω) := fun o => (hμ o).map opt
  have h_step_21385 : ∀ k o ω, n' k o ω ≤ K := fun _ _ _ => hK ..
  have hr : ∀ ω o g row, (aux_sym_255 n' bit o ω g).2 row ≤ 8 * aux_sym_10091 (aux_sym_255 n' bit o ω g).1 := fun ω o g _ =>
    aux_le_lem_9015 ((Nat.div_le_self _ _).trans ((min_le_left _ _).trans ((h_step_21385 _ o ω).trans h_step_47719.le)))
  have h_step_20732 : c₂ * (2 * K + 1) ≤ c' * (K + 1) := by
    nlinarith [Nat.mul_le_mul_right (K + 1) (show 2 * c₂ ≤ c' by omega)]
  have aux_sym_10652 := aux_sym_4661 (𝒜 := 𝒜.next 1) ho (by intros; rfl) (aux_sym_243 hA h_step_51863 hμ h_step_21385
    (by show 2 * K ≤ 𝒜.z; omega) (fun ω h => aux_decl_269 (hΨ _ (aux_lem_33467 h)) hB) hS')
  refine (hc₂ (𝒜.next 1) X X _ _ (aux_sym_4233 π · ·)
    (fun q p o ω => aux_sym_2926 π cl (n' · · ω) (aux_sym_255 n' bit · ω) (fun o => opt (aux_sym_255 n' bit o ω)) q p o)
    (2 * K) _ (3 * B) _ _ _ hV' (fun _ _ => Equiv.injective _)
    (fun q p o => (card_lem_67 (fun _ _ => (aux_sym_1930 ..).mono (by omega)) hμ ho q p o).mono (by omega))
    (aux_sym_10652.mono (by omega) le_rfl) (fun q p o ω => aux_lem_4494 (by intros; rfl) (hr ω) (h_step_21385 · · ω) q p o)
    (h_step_20732.trans_lt hz)
    (fun ω h => (sum_lem_235 (by intros; rfl) (hr ω)).trans
      (Nat.mul_le_mul_left 3 (aux_decl_269 (hΨ _ (aux_lem_33467 h)) hB)))
    (fun ω h => card_sum_le_lem_55 (bit := bit) hε0 (fun k o => (h_step_21385 k o ω).trans h_step_47719.le)
      (aux_le_lem_3735 h) (hΨ _ (aux_lem_33467 h)))).mono (by omega) ?_ ?_ h_step_20732 ?_
  · rw [Fintype.card_sum (α := R), Fintype.card_prod _ (Bool ⊕ Unit), Fintype.card_prod _ (Fin _),
      Fintype.card_prod (AuxStruct77 D aux_sym_9860) X, Fintype.card_fin, Fintype.card_sum, Fintype.card_bool,
      Fintype.card_unit]
    nlinarith [Nat.mul_le_mul_right (card X * 𝒜.z) (show 3 * card (AuxStruct77 D aux_sym_9860) ≤ c' by omega)]
  · nlinarith [Nat.mul_le_mul_right B (show 31 ≤ c' by omega),
      Nat.mul_le_mul_right (card X) (show 4 * card (AuxStruct77 D aux_sym_9860) ≤ c' by omega)]
  · have hw : (0 : ℝ) ≤ 𝒜.z * 𝒜.σ₁ := by positivity
    nlinarith [congrArg (· * (Ψ / 640 + card (AuxStruct77 D aux_sym_9860) * card X)) h_step_13664,
      mul_le_mul_of_nonneg_right
        (show 1 + δ ≤ t by linarith [show 0 ≤ 2 * (1 + ε) * (1 + ε⁻¹) by positivity])
        (by positivity : (0 : ℝ) ≤ card (AuxStruct77 D aux_sym_9860) * card X),
      mul_le_mul_of_nonneg_right (show 2 * (1 + ε) * (1 + ε⁻¹) ≤ t by linarith) hw,
      mul_le_mul_of_nonneg_right (show (c₂ : ℝ) + t * card (AuxStruct77 D aux_sym_9860) ≤ c' by
        exact_mod_cast (by omega : c₂ + t * card (AuxStruct77 D aux_sym_9860) ≤ c')) (Nat.cast_nonneg (card X)),
      mul_le_mul_of_nonneg_right (show (t : ℝ) ≤ c' by exact_mod_cast (by omega : t ≤ c')) hw]
end
end aux_sym_4249.AuxNs385.AuxNs429
