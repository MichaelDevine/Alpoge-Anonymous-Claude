module
public import Proofs.Measure.MeasureZmodPrime191

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (aux_sym_4191 AuxNs96 aux_decl_282 eventually_le_lem_39 eventually_le_lem_51 eventually_le_lem_14)
export _root_.aux_sym_4249.aux_sym_1256 (aux_lem_28924 eventually_le_lem_19 eventually_lem_13 aux_lem_1510)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.Sc
export _root_.aux_sym_4249.aux_sym_1256.Sc (AuxNs4597 aux_sym_363 aux_sym_5656 t aux_sym_1530)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.Sc
namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157
@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs4126
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256
open aux_sym_10020

theorem aux_sym_5122 {η : ℝ} (h₀ : 0 ≤ η) (h₁ : η ≤ 1) : aux_sym_197 η ≤ η := by
  have hd : 0 < 1 - η / 4 := by linarith
  have hq : 0 < (1 + η / 2) / (1 - η / 4) := div_pos (by linarith) hd
  refine (Real.log_le_sub_one_of_pos hq).trans ?_
  rw [div_sub_one hd.ne', div_le_iff₀ hd]
  nlinarith

theorem eventually_le_lem_11 :
    ∀ᶠ s : Sc in aux_decl_282, aux_sym_197 s.aux_sym_36 ≤ 1 / 100 ∧ (aux_sym_11024 s.aux_sym_36 s.lam : ℝ) ≤ 2 * s.lam := by
  filter_upwards [aux_lem_1510 100, eventually_lem_13] with s ht hp
  have hu : s.t⁻¹ ≤ 1 / 100 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have h1 : s.aux_sym_36 ≤ 1 / 100 := by
    change s.t⁻¹ ^ 2 ≤ _; nlinarith [inv_nonneg.2 (by linarith : 0 ≤ s.t)]
  refine ⟨(aux_sym_5122 (by change 0 ≤ s.t⁻¹ ^ 2; positivity) (by linarith)).trans h1, ?_⟩
  rw [aux_sym_11024, Real.coe_toNNReal', aux_sym_231]
  exact max_le (by nlinarith [hp.1, hp.2.1]) (by linarith [hp.1, hp.2.1])

theorem aux_le_lem_9914 {C₀ : ℕ} (h₀ : 10 ≤ C₀) {J : ℝ} (aux_sym_5952 : 1 ≤ J) (p : aux_sym_4191 C₀ J) :
    J ^ 2 ≤ (p.1 : ℕ) :=
  (pow_le_pow_right₀ aux_sym_5952 (by omega)).trans p.2.1

open Classical in
theorem finset_card_le_of_prime_lem (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] (m : ℕ) (c : K) :
    (Finset.univ.filter fun i : Fin (m + 1) => auxDef_10778 K i = c).card ≤ (m + 1) / p + 1 := by
  rw [← Finset.card_range ((m + 1) / p + 1)]
  refine Finset.card_le_card_of_injOn (fun i => ((i : ℕ) + 1) / p)
    (fun i _ => Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))) ?_
  intro i hi j hj (hq : ((i : ℕ) + 1) / p = ((j : ℕ) + 1) / p)
  have hm : ((i : ℕ) + 1) % p = ((j : ℕ) + 1) % p := (CharP.natCast_eq_natCast K p).1
    ((Finset.mem_filter.1 hi).2.trans (Finset.mem_filter.1 hj).2.symm)
  have e1 := Nat.div_add_mod ((i : ℕ) + 1) p
  have e2 := Nat.div_add_mod ((j : ℕ) + 1) p
  rw [hq, hm] at e1
  exact Fin.ext (by omega)

theorem zmod_eventually_lem_3 {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in aux_decl_282, ∀ p : aux_sym_4191 C₀ s.J,
    AuxNs96 (auxDef_10778 (AlgebraicClosure (ZMod (p.1 : ℕ))) (m := s.aux_sym_3125 C₀)) s.J⁻¹ := by
  filter_upwards [eventually_le_lem_14 2] with s aux_sym_5952 p c
  have : Fact (p.1 : ℕ).Prime := ⟨p.1.2⟩
  have hc := finset_card_le_of_prime_lem (AlgebraicClosure (ZMod (p.1 : ℕ))) (p.1 : ℕ) (s.aux_sym_3125 C₀) c
  set N := s.aux_sym_3125 C₀ + 1
  have hN : s.J ^ 2 ≤ (N : ℝ) := by
    simp only [N, Sc.aux_sym_3125]; push_cast; linarith [Nat.lt_floor_add_one (s.J ^ (3 * C₀)),
      pow_le_pow_right₀ (by linarith : 1 ≤ s.J) (by omega : 2 ≤ 3 * C₀)]
  have hP : 2 * s.J ≤ ((p.1 : ℕ) : ℝ) := by nlinarith [aux_le_lem_9914 h₀ (by linarith) p]
  have h1 : 1 ≤ (N : ℝ) / (2 * s.J) := by rw [le_div_iff₀ (by positivity)]; nlinarith
  refine (Nat.cast_le.2 hc).trans ?_
  calc ((N / (p.1 : ℕ) + 1 : ℕ) : ℝ) ≤ N / (2 * s.J) + N / (2 * s.J) := by
        push_cast; linarith [(Nat.cast_div_le : ((N / (p.1 : ℕ) : ℕ) : ℝ) ≤ _),
          div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ N) (by positivity) hP]
    _ = s.J⁻¹ * Fintype.card (Fin (s.aux_sym_3125 C₀ + 1)) := by
        rw [Fintype.card_fin]; field_simp; ring

theorem eventually_log_le_lem_4 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (k : ℕ) :
    ∀ᶠ s : Sc in aux_decl_282, ∀ k' ≤ k, 100 * Real.log (s.aux_decl_53 n C₀ k') ≤ s.t ^ 3 := by
  filter_upwards [eventually_le_lem_39 n (by omega : 1 ≤ C₀), eventually_le_lem_14 3, eventually_lem_13,
    aux_lem_1510 (100 * (k + 1) * ((n + 4) * C₀ + 21))] with s hD aux_sym_5952 hp ht k' hk
  have hb : 3 ≤ s.aux_sym_363 n C₀ := by
    have := Nat.le_ceil (s.J ^ ((n + 4) * C₀ + 20))
    have := le_self_pow₀ (show 1 ≤ s.J by linarith) (show (n + 4) * C₀ + 20 ≠ 0 by omega)
    exact_mod_cast (show (3 : ℝ) ≤ s.aux_sym_363 n C₀ by rw [Sc.aux_sym_363]; linarith)
  have hle : s.aux_decl_53 n C₀ k' ≤ s.aux_sym_363 n C₀ ^ (k + 1) := by
    have := Nat.pow_le_pow_right (by omega : 0 < s.aux_sym_363 n C₀) hk
    have := Nat.one_le_pow k' _ (by omega : 0 < s.aux_sym_363 n C₀)
    rw [Sc.aux_decl_53, pow_succ]; nlinarith
  have aux_sym_5417 : Real.log (s.aux_decl_53 n C₀ k') ≤ ((k + 1 : ℕ) : ℝ) * s.AuxNs4597 n C₀ := by
    rw [Sc.AuxNs4597, ← Real.log_pow]
    exact Real.log_le_log (by have := s.aux_le_lem_3922 n C₀ k'; positivity) (by exact_mod_cast hle)
  push_cast at aux_sym_5417
  have h1 := mul_le_mul_of_nonneg_left hD.2.1 (show (0 : ℝ) ≤ k + 1 by positivity)
  have h2 := mul_le_mul_of_nonneg_right ht (show 0 ≤ s.t by linarith [hp.1])
  nlinarith [hp.1]

theorem eventually_log_le_lem_2 (n C₀ : ℕ) :
    ∀ᶠ s : Sc in aux_decl_282, ∀ p : aux_sym_4191 C₀ s.J, Real.log (((p.1 : ℕ) ^ n : ℕ)) ≤ s.J := by
  filter_upwards [aux_lem_28924 (n * (1 + C₀)) 1, eventually_lem_13] with s hl hp p
  have aux_sym_5952 : 0 < s.J := by linarith [hp.1, hp.2.1, hp.2.2]
  have aux_sym_2101 : Real.log ((p.1 : ℕ) : ℝ) ≤ 1 + C₀ * s.t := by
    refine (Real.log_le_log (by exact_mod_cast p.1.2.pos) p.2.2).trans ?_
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Sc.t]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  push_cast; rw [Real.log_pow]
  nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n), (C₀.cast_nonneg : (0 : ℝ) ≤ C₀), hp.2.2]

theorem eventually_le_lem_34 (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in aux_decl_282, ∀ k,
    ((s.aux_sym_3125 C₀ + 1 : ℕ) * (s.aux_decl_53 n C₀ k : ℝ)) / s.aux_decl_53 n C₀ (k + 1) ≤ s.J⁻¹ ^ 4 := by
  filter_upwards [eventually_le_lem_14 6] with s aux_sym_5952 k
  have hY : s.J ^ (3 * C₀) * s.J ^ 4 * 6 ≤ (s.aux_sym_363 n C₀ : ℝ) := by
    rw [Sc.aux_sym_363, ← pow_add]
    nlinarith [Nat.le_ceil (s.J ^ ((n + 4) * C₀ + 20)), pow_succ s.J (3 * C₀ + 4),
      pow_le_pow_right₀ (by linarith : 1 ≤ s.J) (by nlinarith : 3 * C₀ + 4 + 1 ≤ (n + 4) * C₀ + 20),
      (by positivity : 0 ≤ s.J ^ (3 * C₀ + 4))]
  have h_step_44574 : (s.aux_sym_3125 C₀ : ℝ) + 1 ≤ 2 * s.J ^ (3 * C₀) := by
    rw [Sc.aux_sym_3125]; linarith [Nat.floor_le (by positivity : 0 ≤ s.J ^ (3 * C₀)),
      (one_le_pow₀ (by linarith) : 1 ≤ s.J ^ (3 * C₀))]
  have hB1 : 1 ≤ (s.aux_sym_363 n C₀ : ℝ) ^ k :=
    one_le_pow₀ (by exact_mod_cast Nat.ceil_pos.2 (pow_pos (by linarith) _))
  rw [Sc.aux_decl_53, Sc.aux_decl_53, div_le_iff₀ (by positivity), inv_pow, ← div_eq_inv_mul,
    le_div_iff₀ (by positivity)]
  push_cast; rw [pow_succ (s.aux_sym_363 n C₀ : ℝ) k]
  nlinarith [mul_le_mul_of_nonneg_right h_step_44574
      (by positivity : 0 ≤ ((s.aux_sym_363 n C₀ : ℝ) ^ k + 2) * s.J ^ 4),
    mul_le_mul_of_nonneg_left hY (by positivity : 0 ≤ (s.aux_sym_363 n C₀ : ℝ) ^ k),
    (by positivity : 0 ≤ s.J ^ (3 * C₀) * s.J ^ 4)]

theorem eventually_le_lem_8 : ∀ᶠ s : Sc in aux_decl_282, (s.aux_sym_5344 16 : ℝ) = s.aux_sym_1530 16 ∧ s.aux_sym_1530 16 * s.lam ^ 4 ≤ 1 ∧
    s.aux_sym_1530 16 ≤ 1 ∧ s.aux_sym_1530 17 ≤ 1 / 2 ∧ ∀ r : ℕ, r * s.aux_sym_1530 16 ≤ s.lam ^ 4 →
      80 * (r : ℝ) ^ 3 * s.J⁻¹ ≤ 1 ∧ 9 * √r * s.aux_sym_1530 16 ≤ 1 / 2 := by
  filter_upwards [eventually_le_lem_19 2, eventually_le_lem_51 80 60] with s hl aux_sym_5952
  have hu0 : 0 < s.lam⁻¹ := inv_pos.2 (by linarith)
  have hu2 : s.lam⁻¹ ≤ 1 / 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have aux_sym_5406 : ∀ a b : ℕ, s.lam⁻¹ ^ (a + b) * s.lam ^ b = s.lam⁻¹ ^ a := fun a b => by
    rw [pow_add, mul_assoc, ← mul_pow, inv_mul_cancel₀ (by linarith), one_pow, mul_one]
  have h1 : ∀ a : ℕ, s.lam⁻¹ ^ a ≤ 1 := fun a => pow_le_one₀ hu0.le (by linarith)
  simp only [Sc.aux_sym_1530, Sc.aux_sym_5344]
  refine ⟨Real.coe_toNNReal _ (by positivity), (aux_sym_5406 12 4).le.trans (h1 12), h1 16,
    (pow_le_of_le_one hu0.le (by linarith) (by norm_num)).trans hu2, fun r hr => ?_⟩
  have h_step_42213 : (r : ℝ) ≤ s.lam ^ 20 := by
    have := mul_le_mul_of_nonneg_right hr (show 0 ≤ s.lam ^ 16 by positivity)
    rwa [mul_assoc, (aux_sym_5406 0 16 : s.lam⁻¹ ^ 16 * s.lam ^ 16 = _), pow_zero, mul_one,
      ← pow_add] at this
  constructor
  · rw [← div_eq_mul_inv, div_le_one
      ((mul_pos (by norm_num) (pow_pos (by linarith) 60)).trans_le aux_sym_5952)]
    nlinarith [(by simpa [← pow_mul] using pow_le_pow_left₀ (by positivity) h_step_42213 3 :
      (r : ℝ) ^ 3 ≤ s.lam ^ 60)]
  · have hs : √(r : ℝ) ≤ s.lam ^ 10 :=
      Real.sqrt_le_iff.2 ⟨by positivity, by linarith [show (s.lam ^ 10) ^ 2 = s.lam ^ 20 by ring]⟩
    calc 9 * √(r : ℝ) * s.lam⁻¹ ^ 16 ≤ 9 * s.lam ^ 10 * s.lam⁻¹ ^ 16 := by gcongr
      _ = 9 * s.lam⁻¹ ^ 6 := by rw [← aux_sym_5406 6 10]; ring
      _ ≤ 1 / 2 := by linarith [pow_le_pow_left₀ hu0.le hu2 6]

theorem eventually_le_lem_53 (a : ℕ) :
    ∀ᶠ s : Sc in aux_decl_282, 3 + 20 * √(2 * s.t ^ 2 * s.lam + 1) ≤ s.aux_sym_5656 a * s.lam := by
  filter_upwards [aux_lem_28924 (43 ^ 2) (2 * a + 2), eventually_lem_13] with s hl hp
  have hq := Real.sq_sqrt (show 0 ≤ s.lam by linarith)
  have h_step_43822 : 43 * s.t ^ (a + 1) ≤ √s.lam := Real.le_sqrt_of_sq_le
    (by linarith [show (43 * s.t ^ (a + 1)) ^ 2 = 43 ^ 2 * s.t ^ (2 * a + 2) by ring])
  have hsq : √(2 * s.t ^ 2 * s.lam + 1) ≤ 2 * s.t * √s.lam :=
    Real.sqrt_le_iff.2 ⟨mul_nonneg (by linarith [hp.1]) (Real.sqrt_nonneg _),
      by rw [mul_pow, hq]; nlinarith [hp.1, hp.2.1]⟩
  have h := mul_le_mul_of_nonneg_right h_step_43822 (Real.sqrt_nonneg s.lam)
  have h1 : (1 : ℝ) ≤ s.t ^ (a + 1) := one_le_pow₀ (by linarith [hp.1])
  have h_step_9626 : 0 ≤ (s.t - 2) * (√s.lam - 43) := mul_nonneg (by linarith [hp.1]) (by linarith)
  rw [pow_succ] at h
  rw [Sc.aux_sym_5656, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (pow_pos (by linarith [hp.1]) a)]
  calc (3 + 20 * √(2 * s.t ^ 2 * s.lam + 1)) * s.t ^ a ≤ (43 * s.t * √s.lam) * s.t ^ a :=
        mul_le_mul_of_nonneg_right (by nlinarith [hp.1]) (pow_pos (by linarith [hp.1]) a).le
    _ ≤ s.lam := by nlinarith

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs4126
