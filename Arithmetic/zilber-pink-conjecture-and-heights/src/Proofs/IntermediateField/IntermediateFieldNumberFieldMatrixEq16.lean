import Proofs.Galois.GaloisNumberFieldMatrix31
set_option autoImplicit false

noncomputable section
namespace aux_sym_2832.AuxNs6270
open Matrix Complex aux_sym_2832.aux_sym_7288 aux_sym_2832.aux_sym_2594

theorem eq_of_number_field_lem_54 {k : AuxStruct297} [NumberField k] (x : k) (t : ℤ) :
    Height.logHeight₁ (x ^ t) = |(t : ℝ)| * Height.logHeight₁ x := by
  rcases Int.eq_nat_or_neg t with ⟨n, rfl | rfl⟩
  · rw [zpow_natCast, Height.logHeight₁_pow]; simp
  · rw [_root_.zpow_neg, zpow_natCast, Height.logHeight₁_inv, Height.logHeight₁_pow]; simp

theorem eq_zero_of_number_field_lem_7 {k : AuxStruct297} [NumberField k] {x : k} {n : ℕ} (n0 : n ≠ 0) (h : x ^ n = 1) :
    Height.logHeight₁ x = 0 := by
  have := Height.logHeight₁_pow x n
  rw [h, Height.logHeight₁_one] at this
  exact (mul_eq_zero.1 this.symm).resolve_left (Nat.cast_ne_zero.2 n0)

theorem finrank_le_of_number_field_complex_lem_2 (h0 : auxDef_6) {k : AuxStruct297} [NumberField k] (b : k) (X : ℝ) (hb : complexDef_631 ![1, (b : ℂ)] ≤ X) :
    Height.logHeight₁ b ≤ 4 * X * Module.finrank ℚ k := by
  let aux_sym_2416 : Fin 2 → k := ![1, b]
  let v2 : Fin 2 → ℂ := ![1, (b : ℂ)]
  have hw : ∀ q, ((aux_sym_2416 q : k) : ℂ) = v2 q := fun q => by fin_cases q <;> simp [aux_sym_2416, v2]
  let y : Fin 2 × Fin 2 → k := fun p => aux_sym_2416 p.1 / aux_sym_2416 p.2
  have aux_sym_3543 : v2 ≠ 0 := fun h => by simpa [v2] using congrFun h 0
  have hy : ∀ p, ((y p : k) : ℂ) = aux_sym_638 v2 p := fun p => by
    have := map_div₀ k.val (aux_sym_2416 p.1) (aux_sym_2416 p.2)
    simp only [IntermediateField.coe_val] at this
    simp only [y, aux_sym_638, this, hw]
  have h2 := ((h0.1 (Fin 2) v2).2.2.2 k y aux_sym_3543 hy).2
  have hd : (0 : ℝ) < Module.finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
  have hs : Height.logHeight₁ b ≤ ∑ p, Height.logHeight₁ (y p) := by
    have e : y (1, 0) = b := by simp [y, aux_sym_2416]
    rw [← e]
    exact Finset.single_le_sum (f := fun p => Height.logHeight₁ (y p))
      (fun p _ => Height.zero_le_logHeight₁ _) (Finset.mem_univ _)
  have h3 : ∑ p, Height.logHeight₁ (y p) ≤ 4 * complexDef_631 v2 * Module.finrank ℚ k := by
    have e : ht y * Module.finrank ℚ k = ∑ p, Height.logHeight₁ (y p) := by
      rw [ht, div_mul_cancel₀ _ hd.ne']
    rw [← e]
    have : ht y ≤ 4 * complexDef_631 v2 := by
      have h5 := h2
      simp only [Fintype.card_fin] at h5
      norm_num at h5
      linarith
    exact mul_le_mul_of_nonneg_right this hd.le
  have h4 : 4 * complexDef_631 v2 * Module.finrank ℚ k ≤ 4 * X * Module.finrank ℚ k :=
    mul_le_mul_of_nonneg_right (by linarith) hd.le
  linarith

theorem aux_lem_24593 : auxDef_6 → auxDef_3761 → numberFieldFinrankDef_47 → numberFieldFinrankComplexDef_7 := by
  intro h0 h_step_25021 h_step_53364 r
  obtain ⟨aux_sym_2847, hR⟩ := h_step_25021 r
  obtain ⟨aux_sym_10316, hD⟩ := h_step_53364
  refine ⟨(5 + aux_sym_10316) * aux_sym_2847 + aux_sym_10316, ?_⟩
  intro k _ X z hX hz
  have aux_sym_1538 : (1 : ℝ) ≤ Module.finrank ℚ k := by
    have : 0 < Module.finrank ℚ k := Module.finrank_pos
    exact_mod_cast this
  have hX1 : 1 ≤ X := aux_sym_1538.trans hX
  have hX2 : (1 : ℝ) ≤ X + 2 := by linarith
  let β : Fin r → k := fun j => ⟨aux_sym_9078.ex (z j), (hz j).1⟩
  have h_step_45916 : ∀ j, β j ≠ 0 := fun j h => by
    have h' : ((β j : k) : ℂ) = 0 := by rw [h]; rfl
    exact Complex.exp_ne_zero _ h'
  let pr : (Fin r → ℤ) → k := fun a => ∏ j, β j ^ a j
  let ν : (Fin r → ℤ) → ℝ := fun a => Height.logHeight₁ (pr a)
  have h_step_11788 : ∀ a, pr a ≠ 0 := fun a => Finset.prod_ne_zero_iff.2 fun j _ => zpow_ne_zero _ (h_step_45916 j)
  have h_step_12390 : ∀ a, 0 ≤ ν a := fun a => Height.zero_le_logHeight₁ _
  have h_step_9672 : ∀ a (e : ℕ), (((pr a) ^ e : k) : ℂ) =
      Complex.exp (2 * Real.pi * I * (e * ∑ j, z j * (a j : ℂ))) := by
    intro a e
    have h1 : (((pr a) ^ e : k) : ℂ) = (∏ j, aux_sym_9078.ex (z j) ^ a j) ^ e := by
      have h2 := map_pow k.val (pr a) e
      simp only [IntermediateField.coe_val] at h2
      rw [h2]
      congr 1
      have h3 := map_prod k.val (fun j => β j ^ a j) Finset.univ
      simp only [IntermediateField.coe_val, map_zpow₀] at h3
      exact h3
    rw [h1]
    simp only [aux_sym_9078.ex, ← Complex.exp_int_mul, ← Complex.exp_sum, ← Complex.exp_nat_mul]
    congr 1
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hA : ∀ b (e : ℕ), pr b ^ e = 1 ↔ ∃ a : ℤ, (e : ℂ) * ∑ j, z j * (b j : ℂ) = a := by
    intro b e
    have key : pr b ^ e = 1 ↔ Complex.exp (2 * Real.pi * I * (e * ∑ j, z j * (b j : ℂ))) = 1 := by
      rw [← h_step_9672 b e]
      exact ⟨fun h => by simp [h], fun h => Subtype.val_injective (h.trans (show (1 : ℂ) = ((1 : k) : ℂ) from rfl))⟩
    rw [key, Complex.exp_eq_one_iff]
    constructor
    · rintro ⟨m, hm⟩
      refine ⟨m, mul_right_cancel₀ Complex.two_pi_I_ne_zero ?_⟩
      rw [mul_comm] at hm
      exact hm
    · rintro ⟨m, hm⟩
      exact ⟨m, by rw [hm]; ring⟩
  set X' : ℝ := (X + 2) ^ (4 + aux_sym_10316) with hX'
  have h_step_4335 : 1 ≤ X' := one_le_pow₀ hX2
  have h_step_3740 : ∀ a b, pr (a + b) = pr a * pr b := fun a b => by
    simp only [pr, Pi.add_apply]
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ => zpow_add₀ (h_step_45916 j) _ _
  have hsub : ∀ a b, ν (a + b) ≤ ν a + ν b := fun a b => by
    show Height.logHeight₁ (pr (a + b)) ≤ Height.logHeight₁ (pr a) + Height.logHeight₁ (pr b)
    rw [h_step_3740]
    exact Height.logHeight₁_mul_le _ _
  have hhom : ∀ (t : ℤ) a, ν (t • a) = |(t : ℝ)| * ν a := fun t a => by
    show Height.logHeight₁ (pr (t • a)) = |(t : ℝ)| * Height.logHeight₁ (pr a)
    have e : pr (t • a) = pr a ^ t := by
      simp only [pr, Pi.smul_apply, smul_eq_mul, ← Finset.prod_zpow]
      exact Finset.prod_congr rfl fun j _ => by rw [mul_comm, _root_.zpow_mul]
    rw [e, eq_of_number_field_lem_54]
  have h_step_29503 : ∀ i, ν (Pi.single i 1) ≤ X' := fun i => by
    have e : pr (Pi.single i 1) = β i := by
      simp only [pr]
      rw [Finset.prod_eq_single i (fun j _ hj => by simp [Pi.single_apply, hj]) (by simp)]
      simp
    show Height.logHeight₁ (pr (Pi.single i 1)) ≤ X'
    rw [e]
    have h1 := finrank_le_of_number_field_complex_lem_2 h0 (β i) X (hz i).2
    have h2 : 4 * X * Module.finrank ℚ k ≤ 4 * X * X :=
      mul_le_mul_of_nonneg_left hX (by linarith)
    have h3 : 4 * X * X ≤ (X + 2) ^ 2 * (X + 2) ^ 2 := by
      rw [show 4 * X * X = 4 * (X * X) by ring]
      exact mul_le_mul (by nlinarith) (by nlinarith) (by positivity) (by positivity)
    have h4 : (X + 2) ^ 2 * (X + 2) ^ 2 ≤ X' := by
      rw [← pow_add, hX']
      exact pow_le_pow_right₀ hX2 (by omega)
    linarith
  have h_step_17414 : ((Module.finrank ℚ k : ℝ) + 2) ^ aux_sym_10316 ≤ X' :=
    (pow_le_pow_left₀ (by positivity) (by linarith) aux_sym_10316).trans (pow_le_pow_right₀ hX2 (by omega))
  have aux_sym_3898 : ∀ a, ν a * X' < 1 → ν a = 0 := fun a h => by
    obtain ⟨e, he0, -, he⟩ := hD k (pr a) (h_step_11788 a) (by
      have := mul_le_mul_of_nonneg_left h_step_17414 (h_step_12390 a)
      push_cast at this ⊢
      exact lt_of_le_of_lt this h)
    exact eq_zero_of_number_field_lem_7 he0.ne' he
  have h_step_40752 : (X' + 1) ^ aux_sym_2847 ≤ (X + 2) ^ ((5 + aux_sym_10316) * aux_sym_2847 + aux_sym_10316) := by
    have a1 : X' + 1 ≤ (X + 2) ^ (5 + aux_sym_10316) := by
      have : (X + 2) ^ (5 + aux_sym_10316) = X' * (X + 2) := by
        rw [hX']
        ring
      rw [this]
      nlinarith
    calc (X' + 1) ^ aux_sym_2847 ≤ ((X + 2) ^ (5 + aux_sym_10316)) ^ aux_sym_2847 := pow_le_pow_left₀ (by linarith) a1 aux_sym_2847
      _ = (X + 2) ^ ((5 + aux_sym_10316) * aux_sym_2847) := by rw [← pow_mul]
      _ ≤ _ := pow_le_pow_right₀ hX2 (Nat.le_add_right _ _)
  intro n hn
  have aux_sym_1930 : ν n = 0 := by
    obtain ⟨e, a, he, h_step_15935⟩ := hn
    have h1 := congrFun h_step_15935 ()
    simp only [Pi.smul_apply, nsmul_eq_mul] at h1
    exact eq_zero_of_number_field_lem_7 he.ne' ((hA n e).2 ⟨a (), h1⟩)
  obtain ⟨q, hq, hmem⟩ := hR ν X' h_step_4335 hsub hhom h_step_29503 aux_sym_3898 n aux_sym_1930
  refine ⟨q, hq, Submodule.span_mono ?_ hmem⟩
  rintro b ⟨aux_sym_989, h_step_51704⟩
  refine ⟨fun j => (h_step_51704 j).trans h_step_40752, ?_⟩
  obtain ⟨e, he0, h_step_42796, he⟩ := hD k (pr b) (h_step_11788 b) (by
    rw [show Height.logHeight₁ (pr b) = 0 from aux_sym_989, zero_mul]
    exact one_pos)
  obtain ⟨m, hm⟩ := (hA b e).1 he
  refine ⟨e, fun _ => m, he0, ?_, ?_⟩
  · have h1 : (e : ℝ) ≤ ((Module.finrank ℚ k : ℝ) + 2) ^ aux_sym_10316 := by exact_mod_cast h_step_42796
    exact h1.trans ((pow_le_pow_left₀ (by positivity) (by linarith)     aux_sym_10316).trans
      (pow_le_pow_right₀ hX2 (Nat.le_add_left _ _)))
  · funext u
    simp only [Pi.smul_apply, nsmul_eq_mul]
    exact hm

end aux_sym_2832.AuxNs6270
