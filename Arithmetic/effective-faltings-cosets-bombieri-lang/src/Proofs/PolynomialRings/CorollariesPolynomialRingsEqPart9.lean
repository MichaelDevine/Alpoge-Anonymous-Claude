module
public import Proofs.PolynomialRings.CorollariesMvpolyPolyMvpolyPart2

public section

noncomputable section

namespace Corollaries

open Polynomial Finset

open scoped Classical

variable {n : ℕ}

private theorem polynomial_rings_eq_lem_1524 (a b : Fin (n + 1) → ℤ) :
    #(Icc a b) = #(Icc (a 0) (b 0)) * #(Icc (Fin.tail a) (Fin.tail b)) := by
  simp only [Pi.card_Icc, Fin.prod_univ_succ, Fin.tail]

private theorem abs_sum_le_lem_192 (a b : Fin (n + 1) → ℤ) (P : ℤ → (Fin n → ℤ) → Prop) :
    #{x ∈ Icc a b | P (x 0) (Fin.tail x)} ≤
      ∑ y ∈ Icc (Fin.tail a) (Fin.tail b), #{t ∈ Icc (a 0) (b 0) | P t y} := by
  calc #{x ∈ Icc a b | P (x 0) (Fin.tail x)}
      ≤ #((Icc (Fin.tail a) (Fin.tail b)).biUnion fun y =>
          ({t ∈ Icc (a 0) (b 0) | P t y}).image fun t => (Fin.cons t y : Fin (n + 1) → ℤ)) := by
        apply card_le_card
        intro x hx
        rw [mem_filter, mem_Icc] at hx
        obtain ⟨⟨hax, hxb⟩, hP⟩ := hx
        rw [mem_biUnion]
        refine ⟨Fin.tail x, ?_, ?_⟩
        · rw [mem_Icc]
          exact ⟨fun i => hax i.succ, fun i => hxb i.succ⟩
        · rw [mem_image]
          refine ⟨x 0, ?_, Fin.cons_self_tail x⟩
          rw [mem_filter, mem_Icc]
          exact ⟨⟨hax 0, hxb 0⟩, hP⟩
    _ ≤ ∑ y ∈ Icc (Fin.tail a) (Fin.tail b),
          #(({t ∈ Icc (a 0) (b 0) | P t y}).image fun t => (Fin.cons t y : Fin (n + 1) → ℤ)) :=
        card_biUnion_le
    _ ≤ _ := sum_le_sum fun y _ => card_image_le

private theorem abs_le_lem_1348 (a b : Fin (n + 1) → ℤ) (Q : (Fin n → ℤ) → Prop) :
    #{x ∈ Icc a b | Q (Fin.tail x)} ≤
      #(Icc (a 0) (b 0)) * #{y ∈ Icc (Fin.tail a) (Fin.tail b) | Q y} := by
  calc #{x ∈ Icc a b | Q (Fin.tail x)}
      ≤ #(({y ∈ Icc (Fin.tail a) (Fin.tail b) | Q y}).biUnion fun y =>
          (Icc (a 0) (b 0)).image fun t => (Fin.cons t y : Fin (n + 1) → ℤ)) := by
        apply card_le_card
        intro x hx
        rw [mem_filter, mem_Icc] at hx
        obtain ⟨⟨hax, hxb⟩, hQ⟩ := hx
        rw [mem_biUnion]
        refine ⟨Fin.tail x, ?_, ?_⟩
        · rw [mem_filter, mem_Icc]
          exact ⟨⟨fun i => hax i.succ, fun i => hxb i.succ⟩, hQ⟩
        · rw [mem_image]
          exact ⟨x 0, mem_Icc.2 ⟨hax 0, hxb 0⟩, Fin.cons_self_tail x⟩
    _ ≤ ∑ y ∈ {y ∈ Icc (Fin.tail a) (Fin.tail b) | Q y},
          #((Icc (a 0) (b 0)).image fun t => (Fin.cons t y : Fin (n + 1) → ℤ)) :=
        card_biUnion_le
    _ ≤ ∑ y ∈ {y ∈ Icc (Fin.tail a) (Fin.tail b) | Q y}, #(Icc (a 0) (b 0)) :=
        sum_le_sum fun y _ => card_image_le
    _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]

private theorem abs_le_lem_858 {α : Type*} (s : Finset α) (P P₁ P₂ P₃ P₄ : α → Prop)
    (h : ∀ x ∈ s, P x → ((P₁ x ∨ P₂ x) ∨ P₃ x) ∨ P₄ x) :
    #{x ∈ s | P x} ≤ #{x ∈ s | P₁ x} + #{x ∈ s | P₂ x} + #{x ∈ s | P₃ x} + #{x ∈ s | P₄ x} := by
  calc #{x ∈ s | P x}
      ≤ #({x ∈ s | P₁ x} ∪ {x ∈ s | P₂ x} ∪ {x ∈ s | P₃ x} ∪ {x ∈ s | P₄ x}) := by
        apply card_le_card
        intro x hx
        rw [mem_filter] at hx
        simp only [mem_union, mem_filter]
        rcases h x hx.1 hx.2 with ((h | h) | h) | h
        · exact Or.inl (Or.inl (Or.inl ⟨hx.1, h⟩))
        · exact Or.inl (Or.inl (Or.inr ⟨hx.1, h⟩))
        · exact Or.inl (Or.inr ⟨hx.1, h⟩)
        · exact Or.inr ⟨hx.1, h⟩
    _ ≤ _ := by
      refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      refine (card_union_le _ _).trans (Nat.add_le_add_right ?_ _)
      exact card_union_le _ _

private theorem mvpoly_poly_supp_le_lem_78 (P : MvPolynomial (Fin n) ℤ) (y : Fin n → ℤ) {X : ℝ} (hX : 1 ≤ X)
    (hy : ∀ i, |(y i : ℝ)| ≤ X) :
    |(MvPolynomial.eval y P : ℝ)| ≤
      (∑ m ∈ P.support, |(P.coeff m : ℝ)|) * X ^ P.totalDegree := by
  rw [MvPolynomial.eval_eq', sum_mul]
  push_cast
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun m hm => ?_)
  rw [abs_mul]
  gcongr
  rw [abs_prod]
  calc ∏ i, |(y i : ℝ) ^ m i| ≤ ∏ i, X ^ m i := by
        gcongr with i
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hy i) _
    _ = X ^ ∑ i, m i := by rw [prod_pow_eq_pow_sum]
    _ ≤ X ^ P.totalDegree := by
        apply pow_le_pow_right₀ hX
        have := MvPolynomial.le_totalDegree hm
        rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this

private theorem mvpoly_poly_coeff_le_lem_136 (G : Polynomial (MvPolynomial (Fin n) ℤ)) :
    ∃ (A : ℕ) (M : ℝ), 1 ≤ M ∧ ∀ X : ℝ, M ≤ X → ∀ y : Fin n → ℤ, (∀ i, |(y i : ℝ)| ≤ X) →
      ∀ j, |(MvPolynomial.eval y (G.coeff j) : ℝ)| ≤ X ^ A := by
  have hS : ∀ j, 0 ≤ ∑ m ∈ (G.coeff j).support, |((G.coeff j).coeff m : ℝ)| :=
    fun j => sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨(∑ j ∈ range (G.natDegree + 1), (G.coeff j).totalDegree) + 1,
    1 + ∑ j ∈ range (G.natDegree + 1), ∑ m ∈ (G.coeff j).support, |((G.coeff j).coeff m : ℝ)|,
    le_add_of_nonneg_right (sum_nonneg fun j _ => hS j), fun X hX y hy j => ?_⟩
  have hX1 : 1 ≤ X := (le_add_of_nonneg_right (sum_nonneg fun j _ => hS j)).trans hX
  by_cases hj : j ≤ G.natDegree
  · have h_le_hyp_10940 : j ∈ range (G.natDegree + 1) := mem_range.2 (Nat.lt_succ_of_le hj)
    rw [pow_succ']
    refine (mvpoly_poly_supp_le_lem_78 _ _ hX1 hy).trans (mul_le_mul ?_ ?_ (by positivity) (by positivity))
    · exact ((single_le_sum (fun j _ => hS j) h_le_hyp_10940).trans (le_add_of_nonneg_left zero_le_one)).trans
        hX
    · exact pow_le_pow_right₀ hX1 (single_le_sum (f := fun j => (G.coeff j).totalDegree)
      (fun j _ => Nat.zero_le _) h_le_hyp_10940)
  · rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hj), map_zero, Int.cast_zero, abs_zero]
    positivity

theorem polynomial_rings_eq_lem_6152 : IsPolynomialRingsEqPred862 := by
  intro h_step_hyp_47554 h_step_hyp_16146 h_eq_hyp_3144 h_step_hyp_9082 n h_mem_hyp_962 F hF η hη δ hδ
  obtain ⟨c, F₁, rfl, hc, hF₁, hcF, hprim⟩ := h_eq_hyp_3144 n F hF
  obtain ⟨U, V, D, -, hUV, hDF⟩ := h_step_hyp_9082 n F₁ hF₁ hprim
  have h_le_hyp_12628 : 0 < δ / 4 := by positivity
  obtain ⟨z₁, X₁, h₁⟩ := h_mem_hyp_962 c hc η hη (δ / 4) h_le_hyp_12628
  obtain ⟨C₂, h₂⟩ := h_step_hyp_47554 (n + 1) 2 _ hcF η hη
  obtain ⟨C₃, h₃⟩ := h_step_hyp_47554 (n + 1) 2 _ hDF η hη
  obtain ⟨A, M, hM, hcoeff⟩ := mvpoly_poly_coeff_le_lem_136 (MvPolynomial.finSuccEquiv ℤ n F₁)
  obtain ⟨z₀, h₀⟩ := h_step_hyp_16146 (MvPolynomial.finSuccEquiv ℤ n F₁).natDegree A (η / 2) (δ / 4)
    (by positivity) h_le_hyp_12628
  obtain ⟨z, hz⟩ : ∃ z : ℕ, z = max (max z₁ z₀) (⌈4 * (|C₂| + |C₃|) / δ⌉₊ + 1) := ⟨_, rfl⟩
  have hz₁ : z₁ ≤ z := hz ▸ le_max_of_le_left (le_max_left _ _)
  have hz₀ : z₀ ≤ z := hz ▸ le_max_of_le_left (le_max_right _ _)
  have matrix_linear_eq_lem_13028 : 1 ≤ z := hz ▸ le_max_of_le_right (Nat.le_add_left _ _)
  have hzC : 4 * (|C₂| + |C₃|) / δ ≤ z := by
    have : ⌈4 * (|C₂| + |C₃|) / δ⌉₊ ≤ z := hz ▸ le_max_of_le_right (Nat.le_succ _)
    exact (Nat.le_ceil _).trans (by exact_mod_cast this)
  have hzpos : (0 : ℝ) < z := by exact_mod_cast matrix_linear_eq_lem_13028
  have h_step_hyp_11988 : 4 * (|C₂| + |C₃|) ≤ z * δ := (div_le_iff₀ hδ).1 hzC
  have hC₂ : C₂ / z ≤ δ / 4 := by
    rw [div_le_div_iff₀ hzpos (by norm_num)]
    nlinarith [le_abs_self C₂, abs_nonneg C₃]
  have h_lt_hyp_1176 : C₃ / z ≤ δ / 4 := by
    rw [div_le_div_iff₀ hzpos (by norm_num)]
    nlinarith [le_abs_self C₃, abs_nonneg C₂]
  obtain ⟨X₂, h₂'⟩ := h₂ z matrix_linear_eq_lem_13028
  obtain ⟨X₃, h₃'⟩ := h₃ z matrix_linear_eq_lem_13028
  obtain ⟨X₀, h₀'⟩ := h₀ z hz₀
  refine ⟨z, max (max X₁ X₂) (max (max X₃ X₀) (max M 2)), fun X hX a b hB => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hX
  obtain ⟨⟨hX₁, hX₂⟩, ⟨hX₃, h_step_hyp_40824⟩, h_step_hyp_34626, hX2⟩ := hX
  have hBc : (#(Icc a b) : ℝ) = #(Icc (a 0) (b 0)) * #(Icc (Fin.tail a) (Fin.tail b)) := by
    exact_mod_cast polynomial_rings_eq_lem_1524 a b
  have hBt : IsPolynomialRingsLePred194 X η (Fin.tail a) (Fin.tail b) := fun i => hB i.succ
  have hS₁ : (#{x ∈ Icc a b | ∃ p : ℕ, p.Prime ∧ z < p ∧
      (p : ℤ) ^ 2 ∣ MvPolynomial.eval (Fin.tail x) c} : ℝ) ≤ δ / 4 * #(Icc a b) := by
    have h := h₁ X hX₁ _ _ hBt
    have hmono : #{y ∈ Icc (Fin.tail a) (Fin.tail b) | ∃ p : ℕ, p.Prime ∧ z < p ∧
        (p : ℤ) ^ 2 ∣ MvPolynomial.eval y c} ≤ cardDef_46 c z₁ (Fin.tail a) (Fin.tail b) := by
      unfold cardDef_46
      apply card_le_card
      intro y
      simp only [mem_filter]
      rintro ⟨hy, p, hp, h_norm_lt_hyp_2, hd⟩
      exact ⟨hy, p, hp, by omega, hd⟩
    calc (#{x ∈ Icc a b | ∃ p : ℕ, p.Prime ∧ z < p ∧
          (p : ℤ) ^ 2 ∣ MvPolynomial.eval (Fin.tail x) c} : ℝ)
        ≤ ((#(Icc (a 0) (b 0)) * #{y ∈ Icc (Fin.tail a) (Fin.tail b) | ∃ p : ℕ, p.Prime ∧ z < p ∧
            (p : ℤ) ^ 2 ∣ MvPolynomial.eval y c} : ℕ) : ℝ) :=
          Nat.cast_le.2 (abs_le_lem_1348 a b (fun y => ∃ p : ℕ, p.Prime ∧ z < p ∧
            (p : ℤ) ^ (2 : ℕ) ∣ MvPolynomial.eval y c))
      _ ≤ #(Icc (a 0) (b 0)) * (δ / 4 * #(Icc (Fin.tail a) (Fin.tail b))) := by
          push_cast
          gcongr
          exact (Nat.cast_le.2 hmono).trans h
      _ = δ / 4 * #(Icc a b) := by rw [hBc]; ring
  have h_step_hyp_45128 : ∀ y ∈ Icc (Fin.tail a) (Fin.tail b), (#{t ∈ Icc (a 0) (b 0) | ∃ p : ℕ, p.Prime ∧
      z < p ∧ ¬ (p : ℤ) ∣ MvPolynomial.eval y D *
        MvPolynomial.eval y (MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff ∧
      (p : ℤ) ^ 2 ∣ MvPolynomial.eval (Fin.cons t y : Fin (n + 1) → ℤ) F₁} : ℝ) ≤
        δ / 4 * #(Icc (a 0) (b 0)) := by
    intro y hy
    rw [mem_Icc] at hy
    have h_step_hyp_50516 : ∀ i, |(y i : ℝ)| ≤ X + 1 := by
      intro i
      obtain ⟨h1, h2, -⟩ := hB i.succ
      have h3 : (a i.succ : ℝ) ≤ y i := by exact_mod_cast hy.1 i
      have h4 : (y i : ℝ) ≤ b i.succ := by exact_mod_cast hy.2 i
      rw [abs_le]
      constructor <;> linarith
    by_cases h0 : MvPolynomial.eval y D *
        MvPolynomial.eval y (MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff = 0
    · have hempty : ({t ∈ Icc (a 0) (b 0) | ∃ p : ℕ, p.Prime ∧
          z < p ∧ ¬ (p : ℤ) ∣ MvPolynomial.eval y D *
            MvPolynomial.eval y (MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff ∧
          (p : ℤ) ^ 2 ∣ MvPolynomial.eval (Fin.cons t y : Fin (n + 1) → ℤ) F₁}) = ∅ := by
        apply filter_false_of_mem
        rintro t - ⟨p, -, -, hnd, -⟩
        exact hnd (h0 ▸ dvd_zero _)
      rw [hempty, card_empty, Nat.cast_zero]
      positivity
    have hlc : MvPolynomial.eval y (MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff ≠ 0 :=
      right_ne_zero_of_mul h0
    have h_mvpoly_poly_eq_hyp_46 : ((MvPolynomial.finSuccEquiv ℤ n F₁).map (MvPolynomial.eval y)).leadingCoeff =
        MvPolynomial.eval y (MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff :=
      leadingCoeff_map_of_leadingCoeff_ne_zero _ hlc
    have core_arithmetic_eq_zero_lem_46 : (MvPolynomial.finSuccEquiv ℤ n F₁).map (MvPolynomial.eval y) ≠ 0 := by
      intro h
      rw [h, leadingCoeff_zero] at h_mvpoly_poly_eq_hyp_46
      exact hlc h_mvpoly_poly_eq_hyp_46.symm
    have coreArithmeticDef_2274 : U.map (MvPolynomial.eval y) *
        (MvPolynomial.finSuccEquiv ℤ n F₁).map (MvPolynomial.eval y) +
        V.map (MvPolynomial.eval y) *
          derivative ((MvPolynomial.finSuccEquiv ℤ n F₁).map (MvPolynomial.eval y)) =
        Polynomial.C (MvPolynomial.eval y D) := by
      rw [derivative_map, ← Polynomial.map_mul, ← Polynomial.map_mul, ← Polynomial.map_add, hUV,
        Polynomial.map_C]
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ t : ℤ, ((MvPolynomial.finSuccEquiv ℤ n F₁).map (MvPolynomial.eval y)).eval t =
        MvPolynomial.eval (Fin.cons t y : Fin (n + 1) → ℤ) F₁ :=
      fun t => (MvPolynomial.eval_eq_eval_mv_eval' y t F₁).symm
    obtain ⟨ha0, polynomial_rings_eq_lem_496, hw0⟩ := hB 0
    have h_step_hyp_5164 : (0 : ℝ) ≤ X ^ η := Real.rpow_nonneg (by linarith) _
    have hab : a 0 ≤ b 0 := by
      have : (0 : ℝ) ≤ ((b 0 - a 0 : ℤ) : ℝ) := h_step_hyp_5164.trans hw0
      have : (0 : ℤ) ≤ b 0 - a 0 := by exact_mod_cast this
      omega
    obtain ⟨H, h_step_hyp_47006⟩ : ∃ H : ℕ, #(Icc (a 0) (b 0)) = H := ⟨_, rfl⟩
    have hH : (H : ℤ) = b 0 - a 0 + 1 := by
      rw [← h_step_hyp_47006, Int.card_Icc_of_le _ _ (by omega)]
      ring
    have h_ne_zero_hyp_174 : (H : ℝ) = (b 0 : ℝ) - a 0 + 1 := by
      have := congrArg (fun w : ℤ => (w : ℝ)) hH
      push_cast at this
      exact this
    have h_card_eq_hyp_50 : Icc (a 0) (b 0) = Ioc (a 0 - 1) (a 0 - 1 + H) := by
      ext t
      simp only [mem_Icc, mem_Ioc]
      omega
    have deriv_coeff_nat_deg_le_lem_6 : (X + 1) ^ (η / 2) ≤ (H : ℝ) := by
      calc (X + 1) ^ (η / 2) ≤ (X ^ 2) ^ (η / 2) :=
            Real.rpow_le_rpow (by linarith) (by nlinarith) (by positivity)
        _ = X ^ η := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
            congr 1
            push_cast
            ring
        _ ≤ ((b 0 - a 0 : ℤ) : ℝ) := hw0
        _ ≤ H := by
            rw [h_ne_zero_hyp_174]
            push_cast
            linarith
    have key := h₀' (X + 1) (by linarith)
      ((MvPolynomial.finSuccEquiv ℤ n F₁).map (MvPolynomial.eval y))
      (U.map (MvPolynomial.eval y)) (V.map (MvPolynomial.eval y)) (MvPolynomial.eval y D)
      (a 0 - 1) H core_arithmetic_eq_zero_lem_46 natDegree_map_le
      (fun i => by
        rw [Polynomial.coeff_map, Real.rpow_natCast]
        exact hcoeff (X + 1) (by linarith) y h_step_hyp_50516 i)
      coreArithmeticDef_2274 (by push_cast; linarith) (by rw [h_ne_zero_hyp_174]; push_cast; linarith) deriv_coeff_nat_deg_le_lem_6
    rw [h_step_hyp_47006]
    refine le_trans ?_ key
    exact_mod_cast card_le_card (by
      rw [h_card_eq_hyp_50]
      intro t
      simp only [mem_filter]
      rintro ⟨ht, p, hp, h_norm_lt_hyp_2, hnd, hd⟩
      refine ⟨ht, p, hp, h_norm_lt_hyp_2, by rwa [h_mvpoly_poly_eq_hyp_46], ?_⟩
      rwa [matrix_linear_eq_of_mvpoly_poly_lem_12])
  have h_prime_abs_exists_hyp : (#{x ∈ Icc a b | ∃ p : ℕ, p.Prime ∧ z < p ∧ ¬ (p : ℤ) ∣
      MvPolynomial.eval (Fin.tail x) D *
        MvPolynomial.eval (Fin.tail x) (MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff ∧
      (p : ℤ) ^ 2 ∣ MvPolynomial.eval (Fin.cons (x 0) (Fin.tail x) : Fin (n + 1) → ℤ) F₁} : ℝ) ≤
        δ / 4 * #(Icc a b) := by
    calc _ ≤ ((∑ y ∈ Icc (Fin.tail a) (Fin.tail b), #{t ∈ Icc (a 0) (b 0) | ∃ p : ℕ, p.Prime ∧
            z < p ∧ ¬ (p : ℤ) ∣ MvPolynomial.eval y D *
              MvPolynomial.eval y (MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff ∧
            (p : ℤ) ^ 2 ∣ MvPolynomial.eval (Fin.cons t y : Fin (n + 1) → ℤ) F₁} : ℕ) : ℝ) := by
          refine Nat.cast_le.2 (abs_sum_le_lem_192 a b (fun t y => ∃ p : ℕ, p.Prime ∧
            z < p ∧ ¬ (p : ℤ) ∣ MvPolynomial.eval y D *
              MvPolynomial.eval y (MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff ∧
            (p : ℤ) ^ (2 : ℕ) ∣ MvPolynomial.eval (Fin.cons t y : Fin (n + 1) → ℤ) F₁))
      _ ≤ ∑ y ∈ Icc (Fin.tail a) (Fin.tail b), δ / 4 * (#(Icc (a 0) (b 0)) : ℝ) := by
          push_cast
          exact sum_le_sum h_step_hyp_45128
      _ = δ / 4 * #(Icc a b) := by
          rw [sum_const, nsmul_eq_mul, hBc]
          ring
  have hsplit := abs_le_lem_858 (Icc a b)
    (fun x => ∃ p : ℕ, p.Prime ∧ z < p ∧
      (p : ℤ) ^ 2 ∣ MvPolynomial.eval x (MvPolynomial.rename Fin.succ c * F₁))
    (fun x => ∃ p : ℕ, p.Prime ∧ z < p ∧ (p : ℤ) ^ 2 ∣ MvPolynomial.eval (Fin.tail x) c)
    (fun x => ∃ p : ℕ, p.Prime ∧ z < p ∧
      ∀ i, (p : ℤ) ∣ MvPolynomial.eval x (![MvPolynomial.rename Fin.succ c, F₁] i))
    (fun x => ∃ p : ℕ, p.Prime ∧ z < p ∧ ∀ i, (p : ℤ) ∣ MvPolynomial.eval x
      (![MvPolynomial.rename Fin.succ
        ((MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff * D), F₁] i))
    (fun x => ∃ p : ℕ, p.Prime ∧ z < p ∧ ¬ (p : ℤ) ∣
      MvPolynomial.eval (Fin.tail x) D *
        MvPolynomial.eval (Fin.tail x) (MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff ∧
      (p : ℤ) ^ 2 ∣ MvPolynomial.eval (Fin.cons (x 0) (Fin.tail x) : Fin (n + 1) → ℤ) F₁)
    (by
      rintro x - ⟨p, hp, h_norm_lt_hyp_2, hdvd⟩
      have hp' : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have hrc : MvPolynomial.eval x (MvPolynomial.rename Fin.succ c) =
          MvPolynomial.eval (Fin.tail x) c := by
        rw [MvPolynomial.eval_rename]
        rfl
      have h_finrank_le_hyp_54 : MvPolynomial.eval x (MvPolynomial.rename Fin.succ
          ((MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff * D)) =
          MvPolynomial.eval (Fin.tail x) D *
            MvPolynomial.eval (Fin.tail x) (MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff := by
        rw [MvPolynomial.eval_rename, map_mul, mul_comm]
        rfl
      rw [map_mul, hrc] at hdvd
      by_cases hpc : (p : ℤ) ∣ MvPolynomial.eval (Fin.tail x) c
      · by_cases h_step_hyp_43114 : (p : ℤ) ∣ MvPolynomial.eval x F₁
        · refine Or.inl (Or.inl (Or.inr ⟨p, hp, h_norm_lt_hyp_2, ?_⟩))
          intro i
          fin_cases i
          · simpa [hrc] using hpc
          · simpa using h_step_hyp_43114
        · exact Or.inl (Or.inl (Or.inl ⟨p, hp, h_norm_lt_hyp_2, hp'.pow_dvd_of_dvd_mul_right 2 h_step_hyp_43114 hdvd⟩))
      · have hp2 : (p : ℤ) ^ 2 ∣ MvPolynomial.eval x F₁ := hp'.pow_dvd_of_dvd_mul_left 2 hpc hdvd
        by_cases h_nat_deg_hyp : (p : ℤ) ∣ MvPolynomial.eval (Fin.tail x) D *
            MvPolynomial.eval (Fin.tail x) (MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff
        · refine Or.inl (Or.inr ⟨p, hp, h_norm_lt_hyp_2, ?_⟩)
          intro i
          fin_cases i
          · show (p : ℤ) ∣ MvPolynomial.eval x (MvPolynomial.rename Fin.succ
              ((MvPolynomial.finSuccEquiv ℤ n F₁).leadingCoeff * D))
            rw [h_finrank_le_hyp_54]
            exact h_nat_deg_hyp
          · simpa using (dvd_pow_self (p : ℤ) two_ne_zero).trans hp2
        · refine Or.inr ⟨p, hp, h_norm_lt_hyp_2, h_nat_deg_hyp, ?_⟩
          rwa [Fin.cons_self_tail])
  have hS₂ := h₂' X hX₂ a b hB
  have h_mvpoly_poly_eq_hyp_42 := h₃' X hX₃ a b hB
  unfold mvpolyPolyDef_798 at hS₂ h_mvpoly_poly_eq_hyp_42
  unfold cardDef_46
  have hB0 : (0 : ℝ) ≤ #(Icc a b) := Nat.cast_nonneg _
  have h_eq_hyp_2806 := mul_le_mul_of_nonneg_right hC₂ hB0
  have h_eq_hyp_2900 := mul_le_mul_of_nonneg_right h_lt_hyp_1176 hB0
  have h_step_hyp_22218 := (Nat.cast_le (α := ℝ)).2 hsplit
  push_cast at h_step_hyp_22218
  linarith

end Corollaries
