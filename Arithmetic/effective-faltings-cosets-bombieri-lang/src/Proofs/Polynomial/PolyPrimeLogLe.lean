module
public import Proofs.Polynomial.PolyPrimeCoprime4

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6011
open Polynomial Finset

private lemma aux_sym_602 {α : Type*} [DecidableEq α] (s t : Finset α) (g : α → ℝ)
    (hg : ∀ a, 0 ≤ g a) : ∑ a ∈ s ∪ t, g a ≤ ∑ a ∈ s, g a + ∑ a ∈ t, g a := by
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun a _ => hg a)

private lemma i_union_sum_le_of_finset_lem_3 {α ι : Type*} [DecidableEq α] (s : Finset ι) (t : ι → Finset α)
    (g : α → ℝ) (hg : ∀ a, 0 ≤ g a) : ∑ a ∈ s.biUnion t, g a ≤ ∑ i ∈ s, ∑ a ∈ t i, g a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [biUnion_insert, sum_insert hi]
    exact (aux_sym_602 _ _ g hg).trans (by linarith)

private lemma aux_lem_12889 (n : ℕ) (hn : 1 ≤ n) :
    (4 * Real.log ((n + 1 : ℕ) : ℝ) + 3) / ((n + 1 : ℕ) : ℝ) ^ 2 ≤
      (4 * Real.log n + 8) / n - (4 * Real.log ((n + 1 : ℕ) : ℝ) + 8) / ((n + 1 : ℕ) : ℝ) := by
  have hx : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have ha : 0 ≤ Real.log n := Real.log_nonneg hx
  have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
  have hb : (n : ℝ) * Real.log ((n : ℝ) + 1) ≤ n * Real.log n + 1 := by
    have h1 := Real.log_le_sub_one_of_pos (show 0 < ((n + 1 : ℕ) : ℝ) / n by positivity)
    rw [Real.log_div (by positivity) (by positivity), hcast] at h1
    have h2 : ((n : ℝ) + 1) / n - 1 = 1 / n := by field_simp; ring
    rw [h2] at h1
    have h3 := mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ n)
    rw [mul_sub, mul_one_div_cancel (by linarith)] at h3
    linarith
  rw [hcast]
  set a := Real.log n
  set b := Real.log ((n : ℝ) + 1)
  set x : ℝ := (n : ℝ)
  have h4 : x * b * (x + 1) ≤ (x * a + 1) * (x + 1) := mul_le_mul_of_nonneg_right hb (by linarith)
  have key : 0 ≤ (4 * a + 8) * (x + 1) ^ 2 - (4 * b + 8) * x * (x + 1) - (4 * b + 3) * x := by
    nlinarith
  rw [← sub_nonneg]
  have hx0 : x ≠ 0 := by positivity
  have hx1 : x + 1 ≠ 0 := by positivity
  have : (4 * a + 8) / x - (4 * b + 8) / (x + 1) - (4 * b + 3) / (x + 1) ^ 2 =
      ((4 * a + 8) * (x + 1) ^ 2 - (4 * b + 8) * x * (x + 1) - (4 * b + 3) * x) / (x * (x + 1) ^ 2) := by
    field_simp
  rw [this]
  exact div_nonneg key (by positivity)

private lemma log_sum_le_lem_32 (z N : ℕ) (hz : 1 ≤ z) :
    ∑ l ∈ Ioc z N, (4 * Real.log l + 3) / (l : ℝ) ^ 2 ≤ (4 * Real.log z + 8) / z := by
  rcases le_or_gt z N with h_step_46842 | h_step_46842
  · have aux_sym_749 : ∀ M, z ≤ M → ∑ l ∈ Ioc z M, (4 * Real.log l + 3) / (l : ℝ) ^ 2 ≤
        (4 * Real.log z + 8) / z - (4 * Real.log M + 8) / M := by
      intro M hM
      induction M, hM using Nat.le_induction with
      | base => simp
      | succ M h_step_52167 ih =>
        rw [sum_Ioc_succ_top h_step_52167]
        have := aux_lem_12889 M (hz.trans h_step_52167)
        linarith
    have hN : 0 ≤ (4 * Real.log N + 8) / N := by
      have := Real.log_natCast_nonneg N
      positivity
    linarith [aux_sym_749 N h_step_46842]
  · rw [Ioc_eq_empty (by omega), sum_empty]
    have := Real.log_natCast_nonneg z
    positivity

open scoped Classical in
private lemma prime_log_ne_zero_of_poly_lem (f : ℤ[X]) (z X : ℕ) :
    ∑ p ∈ Finset.range (X + 1) with
        ((p : ℕ).Prime ∧ f.eval ((p : ℕ) : ℤ) ≠ 0 ∧
          ∃ l : ℕ, l.Prime ∧ z < l ∧ (l : ℤ) ^ 2 ∣ f.eval ((p : ℕ) : ℤ)), Real.log p ≤
      auxDef_3628 f X * Real.log X +
        ∑ l ∈ Ioc z X with (l.Prime ∧ l ^ 2 ≤ X),
          ∑ x ∈ range (l ^ 2) with ((l ^ 2 : ℕ) : ℤ) ∣ f.eval ((x : ℕ) : ℤ),
            ∑ p ∈ range (X + 1) with
              ((p : ℕ).Prime ∧ ((p : ℕ) : ℤ) ≡ ((x : ℕ) : ℤ) [ZMOD ((l ^ 2 : ℕ) : ℤ)]), Real.log p := by
  set B := {m ∈ Icc 1 X | polyPrimeEvalDef_15 f m} with hB
  set L := {l ∈ Ioc z X | l.Prime ∧ l ^ 2 ≤ X} with hL
  set R : ℕ → Finset ℕ := fun l => {x ∈ range (l ^ 2) | ((l ^ 2 : ℕ) : ℤ) ∣ f.eval ((x : ℕ) : ℤ)} with hR
  set P : ℕ → ℕ → Finset ℕ := fun l x => {p ∈ range (X + 1) |
    (p : ℕ).Prime ∧ ((p : ℕ) : ℤ) ≡ ((x : ℕ) : ℤ) [ZMOD ((l ^ 2 : ℕ) : ℤ)]} with hP
  have aux_sym_5417 : ∀ p : ℕ, 0 ≤ Real.log p := fun p => Real.log_natCast_nonneg p
  have hsub : {p ∈ range (X + 1) | (p : ℕ).Prime ∧ f.eval ((p : ℕ) : ℤ) ≠ 0 ∧
      ∃ l : ℕ, l.Prime ∧ z < l ∧ (l : ℤ) ^ 2 ∣ f.eval ((p : ℕ) : ℤ)} ⊆
      B ∪ L.biUnion (fun l => (R l).biUnion (P l)) := by
    intro p hp
    simp only [mem_filter, mem_range] at hp
    obtain ⟨hpX, hp, aux_sym_8036, l, hl, h_step_8231, hdvd⟩ := hp
    rcases lt_or_ge p (l ^ 2) with aux_sym_7039 | aux_sym_7039
    · apply mem_union_left
      simp only [hB, mem_filter, mem_Icc]
      exact ⟨⟨hp.one_lt.le, by omega⟩, aux_sym_8036, l, hl, aux_sym_7039, hdvd⟩
    · apply mem_union_right
      have aux_sym_7560 : 0 < l ^ 2 := pow_pos hl.pos 2
      have aux_sym_3024 : ((p % l ^ 2 : ℕ) : ℤ) ≡ (p : ℤ) [ZMOD ((l ^ 2 : ℕ) : ℤ)] := by
        rw [Int.natCast_mod]
        exact Int.mod_modEq _ _
      simp only [mem_biUnion]
      refine ⟨l, ?_, p % l ^ 2, ?_, ?_⟩
      · simp only [hL, mem_filter, mem_Ioc]
        have : l ≤ l ^ 2 := Nat.le_self_pow (by norm_num) l
        exact ⟨⟨h_step_8231, by omega⟩, hl, by omega⟩
      · simp only [hR, mem_filter, mem_range]
        refine ⟨Nat.mod_lt _ aux_sym_7560, ?_⟩
        have h2 := aux_sym_3024.dvd.trans (sub_dvd_eval_sub (p : ℤ) ((p % l ^ 2 : ℕ) : ℤ) f)
        have h3 : ((l ^ 2 : ℕ) : ℤ) ∣ f.eval (p : ℤ) := by push_cast; exact hdvd
        simpa using dvd_sub h3 h2
      · simp only [hP, mem_filter, mem_range]
        exact ⟨by omega, hp, aux_sym_3024.symm⟩
  calc _ ≤ ∑ p ∈ B ∪ L.biUnion (fun l => (R l).biUnion (P l)), Real.log p :=
        sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => aux_sym_5417 p)
    _ ≤ ∑ p ∈ B, Real.log p + ∑ p ∈ L.biUnion (fun l => (R l).biUnion (P l)), Real.log p :=
        aux_sym_602 _ _ _ aux_sym_5417
    _ ≤ auxDef_3628 f X * Real.log X + ∑ l ∈ L, ∑ x ∈ R l, ∑ p ∈ P l x, Real.log p := by
        gcongr ?_ + ?_
        · have h := sum_le_card_nsmul B (fun p : ℕ => Real.log p) (Real.log X) (by
            intro p hp
            simp only [hB, mem_filter, mem_Icc] at hp
            exact Real.log_le_log (by exact_mod_cast hp.1.1) (by exact_mod_cast hp.1.2))
          rw [nsmul_eq_mul] at h
          exact h
        · exact (i_union_sum_le_of_finset_lem_3 _ _ _ aux_sym_5417).trans
            (sum_le_sum fun l _ => i_union_sum_le_of_finset_lem_3 _ _ _ aux_sym_5417)

private lemma prime_log_le_of_poly_lem (hU : primeLogFinsetDef_10) (f : ℤ[X]) (A l X : ℕ) (hl : l.Prime) (h_step_43164 : l ^ 2 ≤ X)
    (hA : aux_sym_6625 f (l ^ 2) ≤ A) :
    ∑ x ∈ range (l ^ 2) with ((l ^ 2 : ℕ) : ℤ) ∣ f.eval ((x : ℕ) : ℤ),
      ∑ p ∈ range (X + 1) with
        ((p : ℕ).Prime ∧ ((p : ℕ) : ℤ) ≡ ((x : ℕ) : ℤ) [ZMOD ((l ^ 2 : ℕ) : ℤ)]), Real.log p ≤
      (A : ℝ) * (2 * X) * ((4 * Real.log l + 3) / (l : ℝ) ^ 2) := by
  have h_step_17229 : (0 : ℝ) < (l : ℝ) ^ 2 := by have := hl.pos; positivity
  have h_step_53439 : (l : ℝ) ^ 2 ≤ X := by exact_mod_cast h_step_43164
  have aux_sym_5417 : 0 ≤ Real.log l := Real.log_natCast_nonneg l
  have e : 2 * Real.log ((l ^ 2 : ℕ) : ℝ) + 3 = 4 * Real.log l + 3 := by
    push_cast
    rw [Real.log_pow]
    push_cast
    ring
  have hq : ((l ^ 2 : ℕ) : ℝ) = (l : ℝ) ^ 2 := by push_cast; ring
  have h1 : 1 ≤ (X : ℝ) / (l : ℝ) ^ 2 := by rw [le_div_iff₀ h_step_17229]; linarith
  have hV0 : 0 ≤ ((X : ℝ) / ((l ^ 2 : ℕ) : ℝ) + 1) * (2 * Real.log ((l ^ 2 : ℕ) : ℝ) + 3) := by
    rw [e, hq]
    have : (0 : ℝ) ≤ 4 * Real.log l + 3 := by linarith
    have : (0 : ℝ) ≤ (X : ℝ) / (l : ℝ) ^ 2 + 1 := by linarith
    positivity
  have hV : ((X : ℝ) / ((l ^ 2 : ℕ) : ℝ) + 1) * (2 * Real.log ((l ^ 2 : ℕ) : ℝ) + 3) ≤
      2 * X * ((4 * Real.log l + 3) / (l : ℝ) ^ 2) := by
    rw [e, hq]
    calc ((X : ℝ) / (l : ℝ) ^ 2 + 1) * (4 * Real.log l + 3) ≤
          (2 * ((X : ℝ) / (l : ℝ) ^ 2)) * (4 * Real.log l + 3) :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ = _ := by ring
  have aux_sym_1386 : 1 ≤ l ^ 2 := Nat.one_le_pow _ _ hl.pos
  calc _ ≤ ∑ x ∈ range (l ^ 2) with ((l ^ 2 : ℕ) : ℤ) ∣ f.eval ((x : ℕ) : ℤ),
          ((X : ℝ) / ((l ^ 2 : ℕ) : ℝ) + 1) * (2 * Real.log ((l ^ 2 : ℕ) : ℝ) + 3) :=
        sum_le_sum fun x _ => hU (l ^ 2) (x : ℤ) X aux_sym_1386
    _ = (aux_sym_6625 f (l ^ 2) : ℝ) *
          (((X : ℝ) / ((l ^ 2 : ℕ) : ℝ) + 1) * (2 * Real.log ((l ^ 2 : ℕ) : ℝ) + 3)) := by
        rw [sum_const, nsmul_eq_mul]
        rfl
    _ ≤ (A : ℝ) * (2 * X * ((4 * Real.log l + 3) / (l : ℝ) ^ 2)) :=
        mul_le_mul (by exact_mod_cast hA) hV hV0 (Nat.cast_nonneg A)
    _ = _ := by ring

theorem aux_lem_16071 (hU : primeLogFinsetDef_10) (hR : AuxNs3562) : polyPrimeLogDef_2 := by
  intro f η hsep aux_sym_8921 hη h_step_48699 h_step_21078
  obtain ⟨Cb, h_step_8670⟩ := h_step_21078
  obtain ⟨C₀, hC₀⟩ := hR f 2 hsep aux_sym_8921 (by norm_num)
  set A : ℕ := C₀ * f.natDegree with hA
  refine ⟨3, 24 * A, fun z hz => ⟨2 * Cb / η, fun X => ?_⟩⟩
  have aux_sym_10234 : 1 ≤ z := by omega
  have h_step_27280 : (3 : ℝ) ≤ z := by exact_mod_cast hz
  have h_step_11475 : 1 ≤ Real.log z := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hX : (0 : ℝ) ≤ X := Nat.cast_nonneg X
  have h_step_19400 : 0 ≤ Real.log X := Real.log_natCast_nonneg X
  have h_step_25833 : η ≠ 0 := hη.ne'
  have h_step_5793 : (auxDef_3628 f X : ℝ) * Real.log X ≤ 2 * Cb / η * (X : ℝ) ^ (1 - η / 2) := by
    have h0 : 0 ≤ Cb * (X : ℝ) ^ (1 - η) := (Nat.cast_nonneg _).trans (h_step_8670 X)
    have h1 := Real.log_le_rpow_div hX (show 0 < η / 2 by linarith)
    have aux_sym_8036 : 1 - η + η / 2 ≠ 0 := (by linarith : (0 : ℝ) < 1 - η + η / 2).ne'
    calc (auxDef_3628 f X : ℝ) * Real.log X ≤ Cb * (X : ℝ) ^ (1 - η) * ((X : ℝ) ^ (η / 2) / (η / 2)) :=
          mul_le_mul (h_step_8670 X) h1 h_step_19400 h0
      _ = 2 * Cb / η * ((X : ℝ) ^ (1 - η) * (X : ℝ) ^ (η / 2)) := by field_simp
      _ = 2 * Cb / η * (X : ℝ) ^ (1 - η / 2) := by
          rw [← Real.rpow_add' hX aux_sym_8036, show 1 - η + η / 2 = 1 - η / 2 by ring]
  have aux_sym_5102 : ∀ l : ℕ, l.Prime → aux_sym_6625 f (l ^ 2) ≤ A := by
    intro l hl
    have := hC₀ l hl.prime.squarefree
    rwa [hl.primeFactors, card_singleton, pow_one] at this
  have hg : ∀ l : ℕ, 0 ≤ (4 * Real.log l + 3) / (l : ℝ) ^ 2 := fun l => by
    have := Real.log_natCast_nonneg l
    positivity
  have hc : (0 : ℝ) ≤ (A : ℝ) * (2 * X) := by positivity
  calc _ ≤ _ := prime_log_ne_zero_of_poly_lem f z X
    _ ≤ 2 * Cb / η * (X : ℝ) ^ (1 - η / 2) + ∑ l ∈ Ioc z X with (l.Prime ∧ l ^ 2 ≤ X),
          (A : ℝ) * (2 * X) * ((4 * Real.log l + 3) / (l : ℝ) ^ 2) := by
        gcongr with l hl
        rw [mem_filter] at hl
        exact prime_log_le_of_poly_lem hU f A l X hl.2.1 hl.2.2 (aux_sym_5102 l hl.2.1)
    _ ≤ 2 * Cb / η * (X : ℝ) ^ (1 - η / 2) + (A : ℝ) * (2 * X) * ((4 * Real.log z + 8) / z) := by
        gcongr
        rw [← mul_sum]
        gcongr
        exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun l _ _ => hg l)).trans
          (log_sum_le_lem_32 z X aux_sym_10234)
    _ ≤ 2 * Cb / η * (X : ℝ) ^ (1 - η / 2) + (A : ℝ) * (2 * X) * (12 * Real.log z / z) := by
        gcongr
        linarith
    _ = _ := by ring

end aux_sym_5167.AuxNs6011
