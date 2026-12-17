import Proofs.NumberField.NumberFieldPlaceMvpoly39
import Proofs.MvPolynomial.MvpolyPrimeCoprime
import Proofs.NumberField.NumberFieldPlaceMatrix11
import Proofs.General.Card14

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs5223
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField
open aux_sym_5167.aux_sym_349 (aux_sym_2211)
open aux_sym_5167.E.AuxNs5223 (auxDef_1121 auxDef_12142 aux_sym_6521 aux_sym_1981 aux_sym_6686 aux_sym_10288 aux_sym_1369 auxDef_12700 auxDef_709 aux_decl_585 auxDef_6641 aux_sym_671 aux_sym_6111)

theorem aux_lem_5473 (h : numberFieldPlaceDef_8) : numberFieldPlaceDef_13 :=
  fun F _ _ a u hu => h F a u hu

theorem aux_lem_748 (hT : numberFieldFinrankLogDef_28) (hR : numberFieldPlaceDef_8) (hP : AuxNs1286) (hV : numberFieldPlaceRingHomDef_2) (h_step_24145 : numberFieldMvpolyPrimeDef_2)
    (h_step_23605 : numberFieldMvpolyRingHomDef_8) (hK : mvpolyPrimeCardDef_4) (hU : primeCoprimeDef_4) : auxDef_13712 := by
  intro B hA F _ _ ι κ _ _ n s k J hι hκ hn hnk hs aux_sym_5952 z ρ u g τ γ M hz hρ hu aux_sym_7333 h_step_19980
  classical
  obtain ⟨-, hmono, aux_sym_1561, -, -⟩ := hT F
  obtain ⟨hι', hκ', -, hn', hs', h_step_3248, aux_sym_6640⟩ :=
    aux_sym_5167.E.AuxNs5223.aux_sym_7774 ι κ Unit n s k hι hκ (by simp only [Fintype.card_unit]; omega) hn hnk hs
  have h_step_50523 : B (aux_sym_1369 k) + 1 ≤ E.aux_sym_3576 B k := by
    unfold E.aux_sym_3576 aux_sym_1369
    have hA1 : 1 ≤ 10 ^ 4 * k ^ 8 := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc B (1000 * k ^ 8) + 1 ≤ 10 ^ 4 * k ^ 8 * (B (1000 * k ^ 8) + 1) := Nat.le_mul_of_pos_left _ hA1
      _ ≤ (10 ^ 4 * k ^ 8 * (B (1000 * k ^ 8) + 1)) ^ 2 := Nat.le_self_pow (by norm_num) _
  have h_step_15765 : (0 : ℝ) < J :=
    lt_of_lt_of_le (by exact_mod_cast (Nat.succ_pos _).trans_le h_step_50523) ((aux_sym_1561 _).trans aux_sym_5952)
  have aux_sym_9897 : (1 : ℝ) ≤ auxDef_12700 k := by exact_mod_cast (show 1 ≤ auxDef_12700 k by unfold auxDef_12700; omega)
  have hJ' : auxDef_26 (B (aux_sym_1369 k)) F ≤ auxDef_12700 k * J :=
    ((hmono _ _ (Nat.le_of_succ_le h_step_50523)).trans aux_sym_5952).trans (le_mul_of_one_le_left h_step_15765.le aux_sym_9897)
  obtain ⟨h_step_31128, hτ', aux_sym_7039, h_step_42814, h_step_36249⟩ := hP F ι n s k hι hn hnk hs J z u g τ γ M h_step_15765 hz
    (fun j hj => ⟨(hu j hj).1, (hu j hj).2.2.1, (hu j hj).2.2.2⟩) aux_sym_7333 h_step_19980
  obtain ⟨q, hq, aux_sym_5010, aux_sym_3246⟩ := hA F (auxDef_1121 ι Unit s) (auxDef_12142 κ Unit s) n s (aux_sym_1369 k) (auxDef_12700 k * J) hι' hκ' hn hn' hs' hJ'
    (auxDef_11943 s) (fun j => z (u j)) g (auxDef_10361 n k τ u) (auxDef_6641 k γ) (aux_decl_868 s z u M) hτ'
    (fun j hj => ⟨(aux_sym_7039 j hj).1, (aux_sym_7039 j hj).2.2.1, (aux_sym_7039 j hj).2.2.2.1, (aux_sym_7039 j hj).2.2.2.2.1, (aux_sym_7039 j hj).2.2.2.2.2.1⟩)
    h_step_42814 h_step_36249
  have hDiv := aux_lem_5473 hR
  let c : ℕ → 𝓞 F := fun j => if h : z (u j) ≠ 0 then
    Classical.choose (hDiv F ((q : 𝓞 F) ^ (aux_sym_6111 n k q J + aux_sym_10904 q (z (u j)) + 1)) (z (u j)) h) else 0
  have hc : ∀ j < s, ∀ w : InfinitePlace F,
      w (((q : 𝓞 F) ^ (aux_sym_6111 n k q J + aux_sym_10904 q (z (u j)) + 1) - c j * z (u j) : 𝓞 F) : F) ≤ aux_sym_91 F * w (z (u j) : F) := by
    intro j hj w
    have h := (aux_sym_7039 j hj).2.1
    simp only [c, ne_eq, h, not_false_eq_true, ↓reduceDIte]
    exact Classical.choose_spec (hDiv F _ _ h) w
  have h_step_16030 : auxDef_26 ((10 ^ 4 * k ^ 8 * (B (aux_sym_1369 k) + 1)) ^ 2) F ≤ J := aux_sym_5952
  obtain ⟨hadm, -⟩ := hV hT F ι n s k hι hn hnk hs (B (aux_sym_1369 k)) J z u τ q c h_step_16030 hz
    (fun j hj => ⟨(aux_sym_7039 j hj).2.1, (hu j hj).2.1⟩) hq aux_sym_5010 hc
  have h_step_47604 : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4 := fun l => ⟨h_step_31128 l, (hz l).2⟩
  obtain ⟨hrel, h_step_10562⟩ := h_step_24145 F ι κ n s k hι hκ hn hnk hs (E.aux_sym_3576 B k) (B (aux_sym_1369 k)) J z ρ u τ q c h_step_15765 h_step_50523 h_step_47604 hρ hq
  obtain ⟨p, hp, σ, hpq, hunit, hkp, h_step_12634⟩ := aux_sym_3246 (auxDef_10073 n k q J z u c) (auxDef_12334 n k q J τ z u)
    (auxDef_2074 n k τ (auxDef_7055 n k τ ρ) ρ u) hadm hrel h_step_10562
  obtain ⟨aux_sym_7971, h_step_22354⟩ := hU p q ((Nat.coprime_primes hq hp.out).2 (Ne.symm hpq))
  let z' : auxDef_1121 ι Unit s → AuxNs265 p := fun l => (↑aux_sym_7971⁻¹ : AuxNs265 p) ^ auxDef_12334 n k q J τ z u l * σ (auxDef_10073 n k q J z u c l)
  have hz' : ∀ l, ((q : ℕ) : AuxNs265 p) ^ auxDef_12334 n k q J τ z u l * z' l = σ (auxDef_10073 n k q J z u c l) := by
    intro l
    simp only [z']
    rw [← h_step_22354, ← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]
  have aux_sym_5060 := h_step_23605 F ι κ n s k τ ρ u (AuxNs265 p) σ h_step_47604 (fun i => (hρ i).1.1)
  have hK2 : mvpolyPrimeDef_17 p n s (aux_sym_1369 k) z' (auxDef_2074 n k τ (auxDef_7055 n k τ ρ) (fun i => MvPolynomial.map σ (ρ i)) u)
      (auxDef_11943 s) g (auxDef_10361 n k τ u) (auxDef_6641 k γ) := by
    have e : (fun i => MvPolynomial.map σ (auxDef_2074 (s := s) n k τ (auxDef_7055 n k τ ρ) ρ u i)) =
        auxDef_2074 n k τ (auxDef_7055 n k τ ρ) (fun i => MvPolynomial.map σ (ρ i)) u := funext aux_sym_5060.1
    rw [← e]
    exact h_step_12634 z' hz'
  have hmt : ((q : ℕ) : AuxNs265 p) ^ aux_sym_6111 n k q J * z' aux_sym_6521 = 1 := (hz' aux_sym_6521).trans (map_one σ)
  have h_step_2971 := hK ι κ n s k hι hκ hn hnk hs τ γ u g p (fun i => MvPolynomial.map σ (ρ i)) (auxDef_7055 n k τ ρ) h_step_47604
    (fun j hj => ⟨(hu j hj).1, (hu j hj).2.2.1, (aux_sym_7039 j hj).2.2.2.2.2.2⟩) aux_sym_5060.2 _ z' hmt hK2
  have aux_sym_2202 : (fun l => (((q : ℕ) : AuxNs265 p) ^ aux_sym_6111 n k q J) ^ aux_sym_10288 n k τ l * z' (Sum.inl l)) = fun l => σ (z l) := by
    funext l
    rw [← pow_mul]
    exact hz' (Sum.inl l)
  rw [aux_sym_2202] at h_step_2971
  refine ⟨p, hp, σ, ?_, h_step_3248.trans hkp, h_step_2971⟩
  have e : σ (aux_decl_868 s z u M) = σ M * σ (∏ j : Fin s, z (u j)) := by rw [aux_decl_868, map_mul]
  rw [e] at hunit
  exact isUnit_of_mul_isUnit_left hunit

end aux_sym_5167.aux_sym_10058.AuxNs5223
