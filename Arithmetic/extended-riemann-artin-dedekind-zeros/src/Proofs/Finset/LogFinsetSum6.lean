module

public import Proofs.Metric.DistLogFinset3
public import Proofs.Topology.FilterExpLogLe18
import Proofs.General.ExpLogLe16

@[expose] public section

open Finset

namespace aux_sym_4249.AuxNs389.AuxNs3171
open AuxNs1051

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ] {κ h k n u J β : ℕ} {pos : Λ → AuxNs119} {hm : aux_sym_340 κ → Λ}
  {L : Fin 3 → (aux_sym_7379 → Fin (2 ^ u)) → ℚ} {H : ℝ}

def logSumDef_16 (u J : ℕ) (L : Fin 3 → (aux_sym_7379 → Fin (2 ^ u)) → ℚ) (H : ℝ) : Prop :=
  ∀ (k : ℕ) (τ : Fin 3 → ℕ), τ 0 ≤ k →
    ∃ (R : Fin (u * k + 1) → (aux_sym_7379 → Fin k → Fin (2 ^ u)) → ℚ) (sz : Fin (u * k + 1) → Fin 4 → ℕ),
      aux_decl_1013 L k τ = ∑ P, R P ∧ ∀ P, (∀ i, 0 < sz P i) ∧
        AuxNs3608 (H ^ k) (R P) (aux_decl_662 auxDef_8380 fun i => Fin (sz P i)) ∧
        ∑ z, |(R P z : ℝ)| ≤ H ^ k ∧
        ∑ i, Real.log (sz P i) ≤
          (2 * u * k + 2 * u * (k - τ 0) + 3 * k) * Real.log 2 + 3 * k * Real.log J

theorem sum_lem_85 [Nontrivial Λ] (hpos : Function.Injective pos) (hh : 0 < h)
    (aux_sym_8282 : distSumDef_4 pos hm h)
    (hu : 300 ≤ u) (h_step_35628 : 0 < J) (aux_sym_5952 : (J : ℝ) ≤ 2 ^ (1 / 100 * (u : ℝ))) (hH : logSumDef_16 u J L H)
    (hβ : (3 / 2 * κ ^ 2 + 13 * κ) * Real.log 2 + 1 ≤ β) (hk : 100 * (h * k) ≤ 101 * n)
    (hE : #(univ : Finset Λ).offDiag ≤ n) {τ : Fin 1 → AuxNs4497 (κ * h) k}
    (hτ : τ ∈ aux_sym_4773 (κ * h) k 1 (k * (κ * h) ^ 2 / 100 + 1) (k * (κ * h) ^ 2 / 100 + 1)) :
    ∃ R : (AuxNs2966 (κ * h) → Fin (u * k + 1)) → (aux_sym_340 (κ * h) → Fin k → Fin (2 ^ u)) → ℚ,
      aux_sym_55 L (τ 0) = ∑ P, R P ∧
      ∀ P, AuxNs3608 ((H ^ k) ^ (κ * h) ^ 2) (push (hm ∘ aux_decl_670) (R P)) (aux_sym_9569 n (aux_sym_9569 β (distFinsetDef_6 pos u))) ∧
        ∀ x, |(R P x : ℝ)| ≤ (H ^ k) ^ (κ * h) ^ 2 := by
  choose R sz hR using fun s : AuxNs2966 (κ * h) => hH k (fun c => τ 0 s c) (Fin.is_le _)
  refine ⟨fun P => aux_decl_423 fun s => R s (P s),
    (congrArg aux_decl_423 (funext fun s => (hR s).1)).trans (sum_eq_lem_510 _),
    fun P => ⟨?_, fun x => ?_⟩⟩
  · refine (of_log_finset_lem_2 hpos aux_sym_8282 _ _ (fun s => ((hR s).2 (P s)).1)
      (fun s => ((hR s).2 (P s)).2.1) (by omega) (m := n * β) ?_).aux_lem_4719 (aux_sym_611 _ n β).1
    have hX := aux_le_lem_3181 (g := κ * h) hu h_step_35628 aux_sym_5952 hτ _ fun s => ((hR s).2 (P s)).2.2.2
    have hl := log_le_lem_3 (κ := κ) (h := h) (k := k) (n := n) (u := u) (by positivity)
      (by exact_mod_cast hh) (by positivity) (by positivity) (by exact_mod_cast hk)
      (by push_cast at hX; exact hX)
    have h_step_42058 : (#(univ : Finset Λ).offDiag : ℝ) ≤ n := by exact_mod_cast hE
    have hu0 : (0 : ℝ) ≤ u := by positivity
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h_step_42058 hu0,
      mul_le_mul_of_nonneg_left hβ (mul_nonneg hu0 (Nat.cast_nonneg n))]
  · calc |(aux_decl_423 (fun s => R s (P s)) x : ℝ)| ≤ ∏ s, ∑ z, |(R s (P s) z : ℝ)| := sum_prod_le_lem_9 _ x
      _ ≤ ∏ _s : AuxNs2966 (κ * h), H ^ k :=
        prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
          fun s _ => ((hR s).2 (P s)).2.2.1
      _ = _ := by simp

theorem of_log_finset_lem_3 [Nontrivial Λ] (hpos : Function.Injective pos) (hh : 0 < h)
    (aux_sym_8282 : distSumDef_4 pos hm h) (hu : 300 ≤ u) (h_step_35628 : 0 < J) (aux_sym_5952 : (J : ℝ) ≤ 2 ^ (1 / 100 * (u : ℝ)))
    (hH : logSumDef_16 u J L H) {e b : ℝ}
    (hL : AuxStruct11 L e b) (hβ : (3 / 2 * κ ^ 2 + 13 * κ) * Real.log 2 + 1 ≤ β) (hn : n ≤ h * k)
    (hk : 100 * (h * k) ≤ 101 * n) (hE : #(univ : Finset Λ).offDiag ≤ n) (θ : ℝ) :
    AuxNs1291 θ (1 / 2 ^ (k * (κ * h) ^ 2 / 100 + 1) +
        3 ^ (k * (κ * h) ^ 2) * e ^ (k * (κ * h) ^ 2 / 100 + 1) *
        b ^ (k * (κ * h) ^ 2 - (k * (κ * h) ^ 2 / 100 + 1)))
      ((((k + 1) ^ 3) ^ (κ * h) ^ 2 * (u * k + 1) ^ (κ * h) ^ 2 : ℕ) : ℝ) ((H ^ k) ^ (κ * h) ^ 2)
      (aux_sym_9569 n (push hm (aux_sym_51 κ (Fin (2 ^ u))))) (aux_sym_9569 n (aux_sym_9569 β (distFinsetDef_6 pos u))) := by
  obtain ⟨r, hr⟩ :=
    aux_eq_lem_7179 (Q := Fin (2 ^ u)) (a := κ) (k := k) (j := 1) (by simpa using hn)
  obtain ⟨θ₁, Z, aux_sym_5944⟩ :=
    aux_decl_412 L hL (κ * h) k 1 (k * (κ * h) ^ 2 / 100 + 1) (k * (κ * h) ^ 2 / 100 + 1) θ
  choose R hR using fun τ : aux_sym_4773 (κ * h) k 1 _ _ =>
    sum_lem_85 hpos hh aux_sym_8282 hu h_step_35628 aux_sym_5952 hH hβ hk hE τ.2
  refine ⟨_ × (AuxNs2966 (κ * h) → Fin (u * k + 1)), inferInstance,
    fun i x => R i.1 i.2 fun e => r e (fun j => x (hm (aux_decl_670 e)) j (aux_decl_670 e)) 0, fun _ => θ₁,
    fun x => Z fun e => r e fun j => x (hm (aux_decl_670 e)) j (aux_decl_670 e), ?_,
    fun i => ⟨?_, fun _ => (hR i.1).2 i.2 |>.2 _⟩,
    fun x => ?_⟩
  · norm_cast
    rw [Fintype.card_prod, Fintype.card_coe]
    exact Nat.mul_le_mul ((card_le_univ _).trans_eq (by simp)) (by simp)
  · exact (AuxNs2818.sub' (fun _ (w : Fin n → aux_sym_340 κ → Fin (2 ^ u)) e => r e (fun j => w j (aux_decl_670 e)) 0)
      fun _ => rfl).aux_lem_7599 ((hR i.1).2 i.2).1
  · have h1 := aux_sym_5944 fun e => r e fun j => x (hm (aux_decl_670 e)) j (aux_decl_670 e)
    rw [one_mul, ← sum_coe_sort (s := aux_sym_4773 (κ * h) k 1 _ _)] at h1
    beta_reduce
    rw [show (aux_sym_9569 n (push hm (aux_sym_51 κ (Fin (2 ^ u)))) x : ℝ) = _ from
        congrArg _ (hr fun v j => x (hm v) j v),
      ← mul_sum, Fintype.sum_prod_type]
    refine Eq.trans_le ?_ h1
    congr 4
    refine sum_congr rfl fun τ _ => ?_
    rw [aux_decl_529, Fin.prod_univ_one, (hR τ).1, Finset.sum_apply, Rat.cast_sum]

theorem of_log_lem_21 [Nontrivial Λ] (hpos : Function.Injective pos) (hκ : 20 ≤ κ)
    (aux_sym_8282 : ∀ h, 0 < h → distSumDef_4 pos hm h) (hu : 300 ≤ u) (h_step_35628 : 0 < J)
    (aux_sym_5952 : (J : ℝ) ≤ 2 ^ (1 / 100 * (u : ℝ)))
    (h_step_6656 : 1 ≤ H) (hH : logSumDef_16 u J L H) (hL : AuxStruct11 L (1 / 2 ^ (1100 * u)) (2 ^ (8 * u)))
    (hβ : (3 / 2 * κ ^ 2 + 13 * κ) * Real.log 2 + 1 ≤ β) :
    AuxNs3436 auxDef_9127 (push hm (aux_sym_51 κ (Fin (2 ^ u)))) (aux_sym_9569 β (distFinsetDef_6 pos u)) := by
  refine AuxNs3436.aux_lem_14633 (aux_sym_8192.aux_sym_9569 β) fun η hη => ?_
  obtain ⟨n₁, hn₁⟩ := log_le_lem_173 (16 * κ ^ 2) (3 * u) (by positivity) (by norm_cast; omega) hη
  obtain ⟨n₂, hn₂⟩ := exp_le_lem_263 (4 * κ ^ 2 * Real.log H) hη
  obtain ⟨M, h_step_18002, h_step_45233, hM1, hM2⟩ :
      ∃ M : ℝ, 200 ≤ M ∧ #(univ : Finset Λ).offDiag ≤ M ∧ n₁ ≤ M ∧ n₂ ≤ M :=
    ⟨max (max 200 #(univ : Finset Λ).offDiag) (max n₁ n₂),
      by simp only [le_max_iff, le_refl, true_or, or_true, and_self]⟩
  refine ⟨fun C => M * C ^ 3, ⟨_, fun _ _ => le_rfl⟩, fun C hC n hn θ => ?_⟩
  beta_reduce at hn
  have aux_sym_2909 : C ≤ C ^ 3 := le_self_pow₀ hC (by norm_num)
  have h_step_40366 : M ≤ n := by
    nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ hC : (1 : ℝ) ≤ C ^ 3) (by linarith : 0 ≤ M)]
  have h_step_54091 : 200 * C ≤ n := by
    nlinarith [mul_le_mul_of_nonneg_right h_step_18002 (by positivity : (0 : ℝ) ≤ C ^ 3)]
  have aux_sym_9197 : C ≤ ⌈C⌉₊ := Nat.le_ceil C
  have aux_sym_2752 : (⌈C⌉₊ : ℝ) < C + 1 := Nat.ceil_lt_add_one (by linarith)
  generalize ⌈C⌉₊ = h at aux_sym_9197 aux_sym_2752
  have hh : 0 < h := by exact_mod_cast (by linarith : (0 : ℝ) < h)
  have h_step_40367 : 100 * h ≤ n := by exact_mod_cast (by linarith : (100 * h : ℝ) ≤ n)
  have aux_sym_6640 : n ≤ h * (n / h + 1) := (Nat.lt_mul_div_succ n hh).le
  have aux_sym_969 : h * (n / h + 1) ≤ n + h := by
    rw [mul_add, mul_one]; exact Nat.add_le_add_right (Nat.mul_div_le n h) h
  have aux_sym_9068 : n / h + 1 ≤ 2 * n := by have := Nat.div_le_self n h; omega
  generalize n / h + 1 = k at aux_sym_6640 aux_sym_969 aux_sym_9068
  have hE : #(univ : Finset Λ).offDiag ≤ n := by exact_mod_cast h_step_45233.trans h_step_40366
  refine (of_log_finset_lem_3 hpos hh (aux_sym_8282 h hh) hu h_step_35628 aux_sym_5952 hH hL hβ aux_sym_6640 (by omega) hE θ).mono ?_ ?_ ?_
  · refine exp_le_lem_267 (by omega) (by omega) hC ?_
    have := mul_le_mul (by exact_mod_cast hκ : (20 : ℝ) ≤ κ) (by exact_mod_cast hκ : (20 : ℝ) ≤ κ)
      (by norm_num) (by positivity)
    have h2 : (n : ℝ) * C ≤ h * k * h :=
      mul_le_mul (by exact_mod_cast aux_sym_6640) aux_sym_9197 (by positivity) (by positivity)
    push_cast
    nlinarith [mul_le_mul this h2 (by positivity) (by positivity)]
  · refine (aux_le_lem_100 (by omega) (by omega) aux_sym_9068).trans (Real.exp_le_exp.2 ?_)
    have hl := hn₁ C hC n ((mul_le_mul_of_nonneg_right hM1 (by positivity)).trans hn)
    have h0 : 0 ≤ Real.log (3 * u * n) := Real.log_nonneg (by norm_cast; nlinarith)
    have : (h : ℝ) ^ 2 ≤ (2 * C) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 4 * κ ^ 2)) h0]
  · rw [← pow_mul, ← Real.exp_log (by positivity : 0 < H ^ (k * (κ * h) ^ 2)), Real.log_pow]
    refine Real.exp_le_exp.2
      ((mul_le_mul_of_nonneg_right (c := 4 * (κ : ℝ) ^ 2 * n ^ 2) ?_ (Real.log_nonneg h_step_6656)).trans
      ((le_of_eq (by ring)).trans (hn₂ n (by positivity) (hM2.trans h_step_40366))))
    have h2 : (h * k * h : ℝ) ≤ 2 * n * n :=
      mul_le_mul (by exact_mod_cast (by omega : h * k ≤ 2 * n))
        (by exact_mod_cast (by omega : h ≤ n))
        (by positivity) (by positivity)
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ κ ^ 2)]

end aux_sym_4249.AuxNs389.AuxNs3171
