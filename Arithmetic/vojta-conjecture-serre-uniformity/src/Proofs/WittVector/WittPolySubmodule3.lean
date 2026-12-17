module
public import Proofs.WittVector.WittNumberFieldPlace
public import Proofs.WittVector.WittPolySubmoduleEqZero

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.AuxNs207
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 Polynomial aux_sym_5167.V.aux_sym_280

namespace AuxNs3065

theorem of_witt_poly_lem_3 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (η S : Type) [CommRing S]
    [Algebra K S] (x : η → WittVector p S) (g : (WittVector p S)[X]) (θ : WittVector p S) (u : S) (N c n : ℕ)
    (hN : g.natDegree ≤ N) (hg : ∀ k, AuxNs1362 p K n x c (g.coeff k)) (aux_sym_5102 : g.eval θ = 0)
    (hu : u * ((derivative g).eval θ).coeff 0 = 1) (hθ : AuxNs1362 p K n x c (WittVector.teichmuller p (θ.coeff 0)))
    (hu' : AuxNs1362 p K n x c (WittVector.teichmuller p u)) : AuxNs1362 p K n x (aux_decl_717 N c n) θ := by
  rcases subsingleton_or_nontrivial S with hS | hS
  · intro j _
    rw [Subsingleton.elim (θ.coeff j) 0]
    exact Submodule.zero_mem _
  have : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  obtain ⟨mono, one, h_step_29763, -, int, h_step_18727, mulI, -⟩ := aux_sym_10562 p K n η S x
  have h_step_39732 : ∀ {a b : ℕ} {z : WittVector p S}, a ≤ b → AuxNs1362 p K n x a z → AuxNs1362 p K n x b z := by
    intro a b z hab h j hj
    exact mono (by gcongr) (h j hj)
  have h_step_13964 : ∀ a : ℕ, AuxNs1362 p K n x a (0 : WittVector p S) := fun a j _ => by
    simp only [WittVector.zero_coeff]; exact Submodule.zero_mem _
  have h_step_49828 : ∀ {a : ℕ} {z : WittVector p S}, AuxNs1362 p K n x a z → ∀ m : ℕ,
      AuxNs1362 p K n x (m * a : ℕ) (z ^ m) := by
    intro a z hz m
    induction m with
    | zero => simpa using int 1
    | succ m ih => rw [pow_succ, show (m + 1) * a = m * a + a by ring]; exact mulI _ _ _ _ ih hz
  have aux_sym_10013 : ∀ {a : ℝ} {y : S}, y ∈ submoduleDef_114 p K n x a → ∀ m : ℕ, y ^ m ∈ submoduleDef_114 p K n x (m * a) := by
    intro a y hy m
    induction m with
    | zero => simpa using one
    | succ m ih =>
      rw [pow_succ, show ((m + 1 : ℕ) : ℝ) * a = m * a + a by push_cast; ring]
      exact h_step_29763 _ _ _ _ ih hy
  have h_step_50944 : ∀ (C : ℕ) (s : Finset ℕ) (f : ℕ → WittVector p S), (∀ k ∈ s, AuxNs1362 p K n x C (f k)) →
      AuxNs1362 p K n x C (∑ k ∈ s, f k) := fun C s f hf =>
    Finset.sum_induction f (AuxNs1362 p K n x C) (fun a b ha hb => (h_step_18727 C a b ha hb).1) (h_step_13964 C) hf
  have h_step_15943 : ∀ j < n, u ^ p ^ j ∈ submoduleDef_114 p K n x (c * (p : ℝ) ^ (j + 1) / p ^ n) := by
    intro j hj
    have h1 := hu' 0 (by omega)
    rw [WittVector.teichmuller_coeff_zero] at h1
    have h2 := aux_sym_10013 h1 (p ^ j)
    convert h2 using 2
    push_cast; ring
  have main : ∀ j < n, θ.coeff j ∈ submoduleDef_114 p K n x (aux_decl_717 N c j * (p : ℝ) ^ (j + 1) / p ^ n) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
    intro hj
    cases j with
    | zero =>
      have h1 := hθ 0 hj
      rw [WittVector.teichmuller_coeff_zero] at h1
      rw [show aux_decl_717 N c 0 = c from rfl]
      exact h1
    | succ i =>
      have aux_sym_8976 : AuxNs1362 p K n x (aux_decl_717 N c i) (aux_sym_1769 θ (i + 1)) := by
        intro l hl
        by_cases hli : l < i + 1
        · simp only [aux_sym_1769, WittVector.coeff_mk, hli, ite_true]
          exact mono (by gcongr; exact_mod_cast aux_mono_lem_123 N c (show l ≤ i by omega)) (ih l hli hl)
        · simp only [aux_sym_1769, WittVector.coeff_mk, hli, ite_false]
          exact Submodule.zero_mem _
      have aux_sym_1515 : AuxNs1362 p K n x (c + N * aux_decl_717 N c i : ℕ) (g.eval (aux_sym_1769 θ (i + 1))) := by
        rw [eval_eq_sum_range' (Nat.lt_succ_of_le hN)]
        refine h_step_50944 _ _ _ fun k hk => ?_
        have hk' : k ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        exact h_step_39732 (by gcongr) (mulI _ _ _ _ (hg k) (h_step_49828 aux_sym_8976 k))
      have h_step_26491 := coeff_eval_of_witt_lem_2 (j := i + 1) g θ (by omega)
      rw [aux_sym_5102] at h_step_26491
      simp only [WittVector.zero_coeff] at h_step_26491
      have hunit : u ^ p ^ (i + 1) * ((derivative g).eval θ).coeff 0 ^ p ^ (i + 1) = 1 := by
        rw [← mul_pow, hu, one_pow]
      have hcomp : θ.coeff (i + 1) = -(u ^ p ^ (i + 1) * (g.eval (aux_sym_1769 θ (i + 1))).coeff (i + 1)) := by
        linear_combination u ^ p ^ (i + 1) * h_step_26491.symm - θ.coeff (i + 1) * hunit
      rw [hcomp]
      refine Submodule.neg_mem _ ?_
      have aux_sym_8200 := h_step_29763 _ _ _ _ (h_step_15943 (i + 1) hj) (aux_sym_1515 (i + 1) hj)
      refine mono ?_ aux_sym_8200
      have hb : c + (c + N * aux_decl_717 N c i) ≤ aux_decl_717 N c (i + 1) := by
        show _ ≤ 2 * c + (N + 1) * aux_decl_717 N c i
        nlinarith [Nat.zero_le (aux_decl_717 N c i)]
      calc _ = ((c + (c + N * aux_decl_717 N c i) : ℕ) : ℝ) * (p : ℝ) ^ (i + 1 + 1) / p ^ n := by push_cast; ring
        _ ≤ _ := by gcongr
  intro j hj
  exact mono (by gcongr; exact_mod_cast aux_mono_lem_123 N c hj.le) (main j hj)

theorem aux_le_lem_3913 (N c j : ℕ) : aux_decl_717 N c j + c ≤ 2 * (N + c + 3) ^ (j + 1) := by
  induction j with
  | zero => show c + c ≤ 2 * (N + c + 3) ^ (0 + 1); rw [zero_add, pow_one]; omega
  | succ j ih =>
    show 2 * c + (N + 1) * aux_decl_717 N c j + c ≤ 2 * (N + c + 3) ^ (j + 1 + 1)
    rw [pow_succ]
    nlinarith [Nat.zero_le (aux_decl_717 N c j)]

theorem aux_le_lem_1139 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (N c n : ℕ) : aux_decl_717 N c n ≤ G (N + c + n + 1) := by
  have h1 := aux_le_lem_3913 N c n
  have hbase : N + c + 3 ≤ N + c + n + 1 + 2 := by omega
  have h2 : (N + c + 3) ^ (n + 1) ≤ (N + c + n + 1 + 2) ^ (n + 1) := Nat.pow_le_pow_left hbase _
  have h3 : 2 * (N + c + n + 1 + 2) ^ (n + 1) ≤ (N + c + n + 1 + 2) ^ (N + c + n + 1 + 2) := by
    calc 2 * (N + c + n + 1 + 2) ^ (n + 1) ≤ (N + c + n + 1 + 2) * (N + c + n + 1 + 2) ^ (n + 1) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = (N + c + n + 1 + 2) ^ (n + 2) := by ring
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
  have h4 := hG.2 (N + c + n + 1)
  omega

theorem aux_sym_3933 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : b < G b :=
  lt_of_lt_of_le (by omega) ((Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b))

theorem aux_lem_192 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : Monotone fun k => G^[k] b :=
  monotone_nat_of_le_succ fun k => by
    rw [Function.iterate_succ_apply']
    exact (aux_sym_3933 hG _).le

theorem aux_sym_5424 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : G (b + 1) ≤ aux_sym_1727 G b := by
  have hk : ∀ k, b + k ≤ G^[k] b := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply']; have := aux_sym_3933 hG (G^[k] b); omega
  have h2 : G (b + 1) ≤ G^[2] b := by
    rw [Function.iterate_succ_apply', Function.iterate_one]
    exact hG.1 (aux_sym_3933 hG b)
  exact h2.trans (aux_lem_192 hG b (by have := hk 99; omega))

end AuxNs3065

open AuxNs3065 in
theorem aux_lem_16262 : AuxNs3065 := by
  intro G G' aux_sym_5952 N c n
  refine ⟨aux_decl_717 N c n, ?_, ?_⟩
  · calc aux_decl_717 N c n ≤ G (N + c + n + 1) := aux_le_lem_1139 aux_sym_5952.1 N c n
      _ ≤ aux_sym_1727 G (N + c + n) := aux_sym_5424 aux_sym_5952.1 _
      _ ≤ G' (N + c + n) := by simpa using aux_sym_5952.2 (N + c + n)
  · intro p _ K _ _ η S _ _ x g θ u hN hg aux_sym_5102 hu hθ hu'
    exact of_witt_poly_lem_3 p K η S x g θ u N c n hN hg aux_sym_5102 hu hθ hu'

end aux_sym_5167.V.aux_sym_7037.AuxNs207
