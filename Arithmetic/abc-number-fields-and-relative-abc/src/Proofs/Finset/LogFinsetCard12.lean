module

public import Proofs.Metric.DistLogFinset
public import Proofs.Topology.FilterExpLogLe2
import Proofs.General.ExpLogLe

@[expose] public section

open Finset

namespace aux_sym_4249.AuxNs389.AuxNs3171
open AuxNs1051

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {κ h k n u J β : ℕ} {pos : Λ → AuxNs119} {hm : aux_sym_340 κ → Λ}
  {L : Fin 3 → (aux_sym_7379 → Fin (2 ^ u)) → ℚ} {H : ℝ}

def logSumDef_16 (u J : ℕ) (L : Fin 3 → (aux_sym_7379 → Fin (2 ^ u)) → ℚ) (H : ℝ) : Prop :=
  ∀ (k : ℕ) (τ : Fin 3 → ℕ), τ 0 ≤ k →
    ∃ (R : Fin (u * k + 1) → (aux_sym_7379 → Fin k → Fin (2 ^ u)) → ℚ) (sz : Fin (u * k + 1) → Fin 4 → ℕ),
      aux_decl_1013 L k τ = ∑ P, R P ∧ ∀ P, (∀ i, 0 < sz P i) ∧ AuxNs3608 (H ^ k) (R P) (aux_decl_662 auxDef_8380 fun i => Fin (sz P i)) ∧
        ∑ z, |(R P z : ℝ)| ≤ H ^ k ∧
        ∑ i, Real.log (sz P i) ≤ (2 * u * k + 2 * u * (k - τ 0) + 3 * k) * Real.log 2 + 3 * k * Real.log J

theorem sum_lem_85 [Nontrivial Λ] (hpos : Function.Injective pos) (hh : 0 < h) (aux_sym_8282 : distSumDef_4 pos hm h)
    (hu : 300 ≤ u) (h_step_35628 : 0 < J) (aux_sym_5952 : (J : ℝ) ≤ 2 ^ (1 / 100 * (u : ℝ))) (hH : logSumDef_16 u J L H)
    (hβ : (3 / 2 * κ ^ 2 + 13 * κ) * Real.log 2 + 1 ≤ β) (hk : 100 * (h * k) ≤ 101 * n)
    (hE : #(univ : Finset Λ).offDiag ≤ n) {τ : Fin 1 → AuxNs4497 (κ * h) k}
    (hτ : τ ∈ aux_sym_4773 (κ * h) k 1 (k * (κ * h) ^ 2 / 100 + 1) (k * (κ * h) ^ 2 / 100 + 1)) :
    ∃ R : (AuxNs2966 (κ * h) → Fin (u * k + 1)) → (aux_sym_340 (κ * h) → Fin k → Fin (2 ^ u)) → ℚ, aux_sym_55 L (τ 0) = ∑ P, R P ∧
      ∀ P, AuxNs3608 ((H ^ k) ^ (κ * h) ^ 2) (push (hm ∘ aux_decl_670) (R P)) (aux_sym_9569 n (aux_sym_9569 β (distFinsetDef_6 pos u))) ∧
        ∀ x, |(R P x : ℝ)| ≤ (H ^ k) ^ (κ * h) ^ 2 := by
  choose R sz hsum hP using fun s : AuxNs2966 (κ * h) => hH k (fun c => τ 0 s c) (Nat.lt_succ_iff.1 (τ 0 s 0).2)
  refine ⟨fun P => aux_decl_423 fun s => R s (P s), ?_, fun P => ⟨?_, fun x => ?_⟩⟩
  · simp only [aux_sym_55, hsum, sum_eq_lem_510]
  · refine AuxNs3608.aux_lem_4719 (of_log_finset_lem_2 hpos aux_sym_8282 _ (fun s => sz s (P s)) (fun s => (hP s _).1)
      (fun s => (hP s _).2.1) (show 0 < u by omega) ?_) (aux_sym_611 _ n β).1
    have h_step_4263 := aux_le_lem_3181 hu h_step_35628 aux_sym_5952 hτ _ fun s => (hP s (P s)).2.2.2
    have hlen := log_le_lem_3 (n := n) (Nat.cast_nonneg κ) (Nat.cast_pos.2 hh) (Nat.cast_nonneg k) (Nat.cast_nonneg u)
      (by exact_mod_cast hk) (by simpa only [Nat.cast_mul] using h_step_4263)
    have hcard : Real.log (Fintype.card (Fin k → Fin (2 ^ u))) = k * u * Real.log 2 := by simp [mul_assoc]
    have h_step_42058 : (#(univ : Finset Λ).offDiag : ℝ) ≤ n := by exact_mod_cast hE
    rw [hcard]
    calc _ ≤ u * (n * ((3 / 2 * κ ^ 2 + 13 * κ) * Real.log 2)) + (u : ℝ) * n := by gcongr
      _ = u * (n * ((3 / 2 * κ ^ 2 + 13 * κ) * Real.log 2 + 1)) := by ring
      _ ≤ u * (n * β) := by gcongr
      _ = _ := by push_cast; rfl
  · calc _ ≤ ∏ s, ∑ z, |(R s (P s) z : ℝ)| := sum_prod_le_lem_9 _ x
      _ ≤ ∏ _s : AuxNs2966 (κ * h), H ^ k := prod_le_prod₀ (fun _ _ => by positivity) fun s _ => (hP s _).2.2.1
      _ = _ := by simp

theorem of_log_finset_lem_3 [Nontrivial Λ] (hpos : Function.Injective pos) (hh : 0 < h) (aux_sym_8282 : distSumDef_4 pos hm h)
    (hu : 300 ≤ u) (h_step_35628 : 0 < J) (aux_sym_5952 : (J : ℝ) ≤ 2 ^ (1 / 100 * (u : ℝ))) (hH : logSumDef_16 u J L H) {e b : ℝ}
    (hL : AuxStruct11 L e b) (hβ : (3 / 2 * κ ^ 2 + 13 * κ) * Real.log 2 + 1 ≤ β) (hn : n ≤ h * k)
    (hk : 100 * (h * k) ≤ 101 * n) (hE : #(univ : Finset Λ).offDiag ≤ n) (θ : ℝ) :
    AuxNs1291 θ (1 / 2 ^ (k * (κ * h) ^ 2 / 100 + 1) + 3 ^ (k * (κ * h) ^ 2) * e ^ (k * (κ * h) ^ 2 / 100 + 1) *
        b ^ (k * (κ * h) ^ 2 - (k * (κ * h) ^ 2 / 100 + 1)))
      ((((k + 1) ^ 3) ^ (κ * h) ^ 2 * (u * k + 1) ^ (κ * h) ^ 2 : ℕ) : ℝ) ((H ^ k) ^ (κ * h) ^ 2)
      (aux_sym_9569 n (push hm (aux_sym_51 κ (Fin (2 ^ u))))) (aux_sym_9569 n (aux_sym_9569 β (distFinsetDef_6 pos u))) := by
  set A := k * (κ * h) ^ 2 / 100 + 1 with hA
  obtain ⟨θ₁, Z, aux_sym_5944⟩ := aux_decl_412 L hL (κ * h) k 1 A A θ
  obtain ⟨r, hr⟩ := aux_eq_lem_7179 (Q := Fin (2 ^ u)) (a := κ) (h := h) (k := k) (j := 1) (n := n) (by omega)
  choose R hsum hR using fun τ : aux_sym_4773 (κ * h) k 1 A A => sum_lem_85 hpos hh aux_sym_8282 hu h_step_35628 aux_sym_5952 hH hβ hk hE τ.2
  let x : (Λ → Fin n → aux_sym_340 κ → Fin (2 ^ u)) → aux_sym_340 (κ * h) → Fin 1 → Fin k → Fin (2 ^ u) :=
    fun z e => r e fun i => z (hm (aux_decl_670 e)) i (aux_decl_670 e)
  refine ⟨aux_sym_4773 (κ * h) k 1 A A × (AuxNs2966 (κ * h) → Fin (u * k + 1)), inferInstance,
    fun t z => R t.1 t.2 fun e => x z e 0, fun _ => θ₁, fun z => Z (x z), ?_, fun t => ⟨?_, fun z => (hR _ _).2 _⟩,
    fun z => ?_⟩
  · have : Fintype.card (aux_sym_4773 (κ * h) k 1 A A) ≤ ((k + 1) ^ 3) ^ (κ * h) ^ 2 := by
      rw [Fintype.card_coe]
      exact (card_le_univ _).trans_eq (by simp)
    rw [Nat.cast_le, Fintype.card_prod]
    exact Nat.mul_le_mul this (by simp)
  · refine AuxNs2818.aux_lem_7599 ?_ (hR t.1 t.2).1
    exact AuxNs2818.sub' (fun _ w e => r e (fun i => w i (aux_decl_670 e)) 0) fun _ => rfl
  · have h1 : aux_sym_9569 n (push hm (aux_sym_51 κ (Fin (2 ^ u)))) z = aux_sym_9569 1 (aux_sym_51 (κ * h) (Fin k → Fin (2 ^ u))) (x z) :=
      hr fun e i => z (hm e) i e
    have h2 : ∑ τ ∈ aux_sym_4773 (κ * h) k 1 A A,
        (aux_decl_529 (X := fun _ _ => Fin k → Fin (2 ^ u)) (fun i => aux_sym_55 L (τ i)) (x z) : ℝ) =
        ∑ t : aux_sym_4773 (κ * h) k 1 A A × (AuxNs2966 (κ * h) → Fin (u * k + 1)), (R t.1 t.2 fun e => x z e 0 : ℝ) := by
      rw [Fintype.sum_prod_type, ← sum_coe_sort]
      refine sum_congr rfl fun τ _ => ?_
      simp [aux_decl_529, hsum τ]
    have h3 := aux_sym_5944 (x z)
    rw [one_mul, h2] at h3
    rw [h1, ← mul_sum]
    exact h3

theorem of_log_lem_21 [Nontrivial Λ] (hpos : Function.Injective pos) (hκ : 20 ≤ κ)
    (aux_sym_8282 : ∀ h, 0 < h → distSumDef_4 pos hm h) (hu : 300 ≤ u) (h_step_35628 : 0 < J) (aux_sym_5952 : (J : ℝ) ≤ 2 ^ (1 / 100 * (u : ℝ)))
    (h_step_6656 : 1 ≤ H) (hH : logSumDef_16 u J L H) (hL : AuxStruct11 L (1 / 2 ^ (1100 * u)) (2 ^ (8 * u)))
    (hβ : (3 / 2 * κ ^ 2 + 13 * κ) * Real.log 2 + 1 ≤ β) :
    AuxNs3436 auxDef_9127 (push hm (aux_sym_51 κ (Fin (2 ^ u)))) (aux_sym_9569 β (distFinsetDef_6 pos u)) := by
  refine AuxNs3436.aux_lem_14633 (aux_sym_8192.aux_sym_9569 β) fun η hη => ?_
  have hu' : (300 : ℝ) ≤ u := by exact_mod_cast hu
  have hκ' : (20 : ℝ) ≤ κ := by exact_mod_cast hκ
  have hlH : 0 ≤ Real.log H := Real.log_nonneg h_step_6656
  obtain ⟨n₁, hn₁⟩ := log_le_lem_173 (16 * κ ^ 2) (3 * u) (by positivity) (by linarith) hη
  obtain ⟨n₂, hn₂⟩ := exp_le_lem_263 (4 * κ ^ 2 * Real.log H) hη
  obtain ⟨n₀, h_step_18002, hE, h₁, h₂⟩ : ∃ n₀ : ℝ, 200 ≤ n₀ ∧ #(univ : Finset Λ).offDiag ≤ n₀ ∧ n₁ ≤ n₀ ∧ n₂ ≤ n₀ :=
    ⟨max (max 200 #(univ : Finset Λ).offDiag) (max n₁ n₂), by simp, by simp, by simp, by simp⟩
  refine ⟨fun C => n₀ * C ^ 3, ⟨n₀, fun _ _ => le_rfl⟩, fun C hC n hn θ => ?_⟩
  replace hn : n₀ * C ^ 3 ≤ n := hn
  have aux_sym_2909 : C ≤ C ^ 3 := le_self_pow₀ hC (by norm_num)
  have hn₀ : n₀ ≤ n := (le_mul_of_one_le_right (by linarith) (hC.trans aux_sym_2909)).trans hn
  have h_step_9951 : 200 * C ≤ n := le_trans (by gcongr) hn
  obtain ⟨h, h_step_24630, h_step_9058⟩ : ∃ h : ℕ, C ≤ h ∧ (h : ℝ) ≤ 2 * C :=
    ⟨⌈C⌉₊, Nat.le_ceil C, by linarith [Nat.ceil_lt_add_one (zero_le_one.trans hC)]⟩
  have hh : 0 < h := by exact_mod_cast (show (0 : ℝ) < h by linarith)
  have h_step_24058 : 100 * h ≤ n := by exact_mod_cast (show (100 : ℝ) * h ≤ n by linarith)
  obtain ⟨k, hnk, aux_sym_11025⟩ : ∃ k, n ≤ h * k ∧ h * k ≤ n + h :=
    ⟨n / h + 1, (Nat.lt_mul_div_succ n hh).le, by rw [mul_add, mul_one]; gcongr; exact Nat.mul_div_le n h⟩
  have aux_sym_969 : k ≤ 2 * n := le_trans (Nat.le_mul_of_pos_left k hh) (by omega)
  have h_step_10645 : (n : ℝ) ≤ h * k := by exact_mod_cast hnk
  have h_step_35448 : (h : ℝ) * k ≤ 2 * n := by exact_mod_cast (show h * k ≤ 2 * n by omega)
  have hN : ((k * (κ * h) ^ 2 : ℕ) : ℝ) = κ ^ 2 * (h * (h * k)) := by push_cast; ring
  refine (of_log_finset_lem_3 hpos hh (aux_sym_8282 h hh) hu h_step_35628 aux_sym_5952 hH hL hβ hnk (by omega)
    (by exact_mod_cast hE.trans hn₀) θ).mono ?_ ?_ ?_
  · refine exp_le_lem_267 (by omega) (by omega) hC ?_
    rw [hN]
    gcongr
    nlinarith
  · refine (aux_le_lem_100 (by omega) (by omega) aux_sym_969).trans (Real.exp_le_exp.2 ?_)
    refine le_trans ?_ (hn₁ C hC n (le_trans (by gcongr) hn))
    have : 0 ≤ Real.log (3 * u * n) := Real.log_nonneg (by nlinarith)
    push_cast
    calc _ ≤ 4 * (κ * (2 * C)) ^ 2 * Real.log (3 * u * n) := by gcongr
      _ = _ := by ring
  · rw [← pow_mul, ← Real.exp_log (zero_lt_one.trans_le h_step_6656), ← Real.exp_nat_mul, Real.exp_le_exp, hN]
    refine le_trans ?_ (hn₂ n n.cast_nonneg (h₂.trans hn₀))
    calc _ ≤ κ ^ 2 * (2 * n * (2 * n)) * Real.log H := by gcongr; linarith
      _ = _ := by ring

end aux_sym_4249.AuxNs389.AuxNs3171
