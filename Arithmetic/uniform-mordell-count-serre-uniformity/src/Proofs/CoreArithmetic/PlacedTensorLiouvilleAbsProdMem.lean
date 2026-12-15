module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmetic956
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleAbsSumExists

@[expose] public section

open Finset

namespace PlacedTensorLiouville

namespace CoreArithmeticNs552.WittSubspaceNs1056

section CoreArithmeticNs2644
variable {P : Type} [Fintype P] [DecidableEq P] (f : P → Fin 3 → ℚ)

theorem abs_prod_mem_of_sum_lem (S : Finset P) :
    ∑ w : P → Fin 3, (if ({p | w p = 2} : Finset P) = S then ∏ p, f p (w p) else 0) =
      ∏ p, if p ∈ S then f p 2 else f p 0 + f p 1 := by
  have hp : ∀ p, (if p ∈ S then f p 2 else f p 0 + f p 1) = ∑ c, if (c = 2 ↔ p ∈ S) then f p c else 0 := by
    intro p
    by_cases h : p ∈ S <;> simp [h, Fin.sum_univ_three]
  simp only [hp, Fintype.prod_sum, Fintype.prod_ite_zero]
  refine sum_congr rfl fun w _ => ?_
  congr 1
  simp [Finset.ext_iff]

theorem abs_prod_le_of_sum_lem (hs : ∀ p, ∃ n : ℤ, f p 0 + f p 1 + f p 2 = n) (h2 : ∀ p, ∃ n : ℤ, f p 2 = 2 * n) (A : ℕ) :
    ∑ w : P → Fin 3, (if A ≤ #{p | w p = 2} then ∏ p, f p (w p) else 0) ∈ AddSubgroup.zmultiples (2 ^ A : ℚ) := by
  choose m hm using hs
  choose n hn using h2
  have h_sum_hyp_254 : ∑ w : P → Fin 3, (if A ≤ #{p | w p = 2} then ∏ p, f p (w p) else 0) =
      ∑ S : Finset P, if A ≤ #S then ∏ p, (if p ∈ S then f p 2 else f p 0 + f p 1) else 0 := by
    rw [← sum_fiberwise univ fun w : P → Fin 3 => ({p | w p = 2} : Finset P)]
    refine sum_congr rfl fun S _ => ?_
    rw [← abs_prod_mem_of_sum_lem, sum_congr rfl fun w hw => by rw [(mem_filter.1 hw).2], sum_filter]
    split_ifs <;> simp
  rw [h_sum_hyp_254]
  refine sum_mem fun S _ => ?_
  split_ifs with hS
  · refine ⟨2 ^ (#S - A) * ∏ p, if p ∈ S then n p else m p - 2 * n p, ?_⟩
    have hp : ∀ p, (if p ∈ S then f p 2 else f p 0 + f p 1) =
        (if p ∈ S then 2 else 1) * ((if p ∈ S then n p else m p - 2 * n p : ℤ) : ℚ) := by
      intro p
      split_ifs
      · exact hn p
      · push_cast; linarith [hm p, hn p]
    simp only [hp, prod_mul_distrib, prod_ite_mem, univ_inter, prod_const, zsmul_eq_mul]
    rw [← pow_sub_mul_pow (2 : ℚ) hS]
    push_cast
    ring
  · exact zero_mem _

end CoreArithmeticNs2644

theorem convex_measure_exists_lem_156 (θ : ℝ) (A : ℕ) :
    ∃ m t : ℤ, 0 ≤ (t : ℝ) / 2 ^ A ∧ (t : ℝ) / 2 ^ A ≤ 1 ∧ |θ - m - t / 2 ^ A| ≤ 1 / 2 ^ A := by
  have hp : (0 : ℝ) < 2 ^ A := by positivity
  have h0 := Int.fract_nonneg θ
  have h1 := Int.fract_lt_one θ
  have h2 := Int.floor_le (Int.fract θ * 2 ^ A)
  have h3 := Int.lt_floor_add_one (Int.fract θ * 2 ^ A)
  refine ⟨⌊θ⌋, ⌊Int.fract θ * 2 ^ A⌋, by positivity, ?_, ?_⟩
  · rw [div_le_one hp]; nlinarith
  · rw [Int.self_sub_floor, sub_div' hp.ne', abs_div, abs_of_pos hp, abs_of_nonneg (by linarith)]
    gcongr
    linarith

abbrev ConvexMeasureNs104 (g k j : ℕ) := Fin j → ConvexMeasureIncNs g → Fin k → Fin 3

abbrev MatrixLinearProductsNs (g k j : ℕ) := Fin j × ConvexMeasureIncNs g × Fin k

variable {g k j : ℕ} {Q : Type}

theorem card_lt_lem : Fintype.card (MatrixLinearProductsNs g k j) = j * k * g ^ 2 := by
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun]
  ring

def flat : ConvexMeasureNs104 g k j ≃ (MatrixLinearProductsNs g k j → Fin 3) where
  toFun ω p := ω p.1 p.2.1 p.2.2
  invFun w i s l := w (i, s, l)

def abelian_heights_le_lem_14 (ω : ConvexMeasureNs104 g k j) (c : Fin 3) : ℕ := #{p | flat ω p = c}

theorem abs_sum_eq_lem_12 (ω : ConvexMeasureNs104 g k j) (c : Fin 3) : abelian_heights_le_lem_14 ω c = ∑ i, ∑ s, #{l | ω i s l = c} := by
  simp only [abelian_heights_le_lem_14, card_filter, Fintype.sum_prod_type]
  rfl

def core_arithmetic_eq_lem_22174 (ω : ConvexMeasureNs104 g k j) (i : Fin j) : CoreArithmeticNs2632 g k := fun s c =>
  ⟨#{l | ω i s l = c}, Nat.lt_succ_of_le ((card_le_univ _).trans_eq (Fintype.card_fin k))⟩

theorem core_arithmetic_iff_lem_342 (ω : ConvexMeasureNs104 g k j) (A A' : ℕ) :
    core_arithmetic_eq_lem_22174 ω ∈ abs_le_lem_984 g k j A A' ↔ abelian_heights_le_lem_14 ω 2 < A ∧ abelian_heights_le_lem_14 ω 1 < A' := by
  have h : ∀ i s, ∑ c, #{l | ω i s l = c} = k := fun i s => by
    rw [← card_eq_sum_card_fiberwise (t := univ) fun _ _ => mem_univ _, card_univ, Fintype.card_fin]
  simp [abs_le_lem_984, core_arithmetic_eq_lem_22174, abs_sum_eq_lem_12, h]

variable [Fintype Q] [DecidableEq Q] (L : Fin 3 → (CoreArithmeticNs2748 → Q) → ℚ)

def value_2 (ω : ConvexMeasureNs104 g k j) (x : TensorLiouvilleTellNs g → Fin j → Fin k → Q) : ℚ :=
  ∏ i, sum_prod_eq_of_mvpoly_poly_lem (fun s => abs_sum_exists_of_deg_lem L (ω i s)) fun e => x e i

theorem core_arithmetic_prop_of_sum_lem_26 (h : L 0 + L 1 + L 2 = coreArithmeticDef_1280 Q) (x : TensorLiouvilleTellNs g → Fin j → Fin k → Q) :
    tensorPower j (polynomial_rings_exists_of_prime_lem g (Fin k → Q)) x = ∑ ω : ConvexMeasureNs104 g k j, value_2 L ω x := by
  rw [← prod_eq_lem_362, core_arithmetic_prop_of_sum_lem_150 L h, core_arithmetic_eq_of_sum_lem_38]
  simp only [tensorPower, Finset.sum_apply, Fintype.prod_sum, value_2]

theorem core_arithmetic_prop_of_log_inj_lem (τ : CoreArithmeticNs2632 g k) : core_arithmetic_prop_of_matrix_lem L τ = ∑ w : ConvexMeasureIncNs g → Fin k → Fin 3,
    if ∀ s c, #{l | w s l = c} = τ s c then sum_prod_eq_of_mvpoly_poly_lem fun s => abs_sum_exists_of_deg_lem L (w s) else 0 := by
  simp only [core_arithmetic_prop_of_matrix_lem, abs_eq_of_sum_lem_10]
  rw [core_arithmetic_eq_of_sum_lem_38]
  refine sum_congr rfl fun w _ => ?_
  rw [core_arithmetic_eq_lem_1710]

theorem core_arithmetic_prop_lem_2286 (τ : Fin j → CoreArithmeticNs2632 g k) (x : TensorLiouvilleTellNs g → Fin j → Fin k → Q) :
    sum_eq_lem_390 (X := fun _ _ => Fin k → Q) (fun i => core_arithmetic_prop_of_matrix_lem L (τ i)) x =
      ∑ ω : ConvexMeasureNs104 g k j, if core_arithmetic_eq_lem_22174 ω = τ then value_2 L ω x else 0 := by
  simp only [sum_eq_lem_390, core_arithmetic_prop_of_log_inj_lem, Finset.sum_apply, Fintype.prod_sum, ite_apply, Pi.zero_apply,
    Fintype.prod_ite_zero, value_2]
  refine sum_congr rfl fun ω _ => ?_
  congr 1
  simp only [funext_iff, core_arithmetic_eq_lem_22174, Fin.ext_iff]

theorem sum_mem_lem_2144 (A A' : ℕ) (x : TensorLiouvilleTellNs g → Fin j → Fin k → Q) :
    ∑ τ ∈ abs_le_lem_984 g k j A A', sum_eq_lem_390 (X := fun _ _ => Fin k → Q) (fun i => core_arithmetic_prop_of_matrix_lem L (τ i)) x =
      ∑ ω : ConvexMeasureNs104 g k j, if abelian_heights_le_lem_14 ω 2 < A ∧ abelian_heights_le_lem_14 ω 1 < A' then value_2 L ω x else 0 := by
  simp only [core_arithmetic_prop_lem_2286]
  rw [sum_comm]
  simp only [sum_ite_eq, core_arithmetic_iff_lem_342]

theorem tensor_liouville_eq_lem_180 (ω : ConvexMeasureNs104 g k j) (x : TensorLiouvilleTellNs g → Fin j → Fin k → Q) :
    value_2 L ω x = ∑ E : Fin j → ConvexMeasureIndexNs2 g → Fin k → Q, if ∀ i p, E i (coreArithmeticDef_58 p) = x p i then
      ∏ p : MatrixLinearProductsNs g k j, L (flat ω p) (fun l => E p.1 (coreArithmeticDef_1676 p.2.1 l) p.2.2) else 0 := by
  simp only [value_2, sum_prod_eq_of_mvpoly_poly_lem, Fintype.prod_sum, Fintype.prod_ite_zero, Fintype.prod_prod_type, abs_sum_exists_of_deg_lem]
  refine sum_congr rfl fun E _ => ?_
  congr

variable {L} {e b : ℝ}

theorem core_arithmetic_le_of_sum_lem_42 (h : MatrixLinearNs30 L e b) (A : ℕ) (x : TensorLiouvilleTellNs g → Fin j → Fin k → Q) :
    ∃ n : ℤ, ∑ ω : ConvexMeasureNs104 g k j, (if A ≤ abelian_heights_le_lem_14 ω 2 then value_2 L ω x else 0) = 2 ^ A * n := by
  have hs : ∀ z, ∃ n : ℤ, L 0 z + L 1 z + L 2 z = n := fun z => by
    refine ⟨if ∀ i, z (i, true) = z (i, false) then 1 else 0, (congrFun h.sum z).trans ?_⟩
    rw [coreArithmeticDef_1280]
    split_ifs <;> simp
  suffices H : ∑ ω : ConvexMeasureNs104 g k j, (if A ≤ abelian_heights_le_lem_14 ω 2 then value_2 L ω x else 0) ∈ AddSubgroup.zmultiples (2 ^ A : ℚ) by
    obtain ⟨n, hn⟩ := H
    exact ⟨n, by rw [← hn, mul_comm]; exact zsmul_eq_mul ..⟩
  have hswap : ∑ ω : ConvexMeasureNs104 g k j, (if A ≤ abelian_heights_le_lem_14 ω 2 then value_2 L ω x else 0) =
      ∑ E : Fin j → ConvexMeasureIndexNs2 g → Fin k → Q, if ∀ i p, E i (coreArithmeticDef_58 p) = x p i then
        ∑ w : MatrixLinearProductsNs g k j → Fin 3, (if A ≤ #{p | w p = 2} then
          ∏ p : MatrixLinearProductsNs g k j, L (w p) (fun l => E p.1 (coreArithmeticDef_1676 p.2.1 l) p.2.2) else 0) else 0 := by
    simp only [tensor_liouville_eq_lem_180, ← flat.sum_comp, Finset.ite_sum_zero]
    rw [sum_comm]
    refine sum_congr rfl fun E _ => sum_congr rfl fun ω _ => ?_
    rw [abelian_heights_le_lem_14, ← ite_and, ← ite_and]
    exact if_congr and_comm rfl rfl
  rw [hswap]
  refine sum_mem fun E _ => ?_
  split_ifs
  · exact abs_prod_le_of_sum_lem (fun (p : MatrixLinearProductsNs g k j) c => L c fun l => E p.1 (coreArithmeticDef_1676 p.2.1 l) p.2.2) (fun _ => hs _)
      (fun _ => h.even _) A
  · exact zero_mem _

theorem MatrixLinearNs30.tensor_liouville_le_lem_6 (h : MatrixLinearNs30 L e b) : 0 ≤ e := (sum_nonneg fun _ _ => abs_nonneg _).trans h.small

theorem abs_le_lem_1814 (h : MatrixLinearNs30 L e b) {A' : ℕ} {ω : ConvexMeasureNs104 g k j} (hω : A' ≤ abelian_heights_le_lem_14 ω 1)
    (x : TensorLiouvilleTellNs g → Fin j → Fin k → Q) : |(value_2 L ω x : ℝ)| ≤ e ^ A' * b ^ (j * k * g ^ 2 - A') := by
  have he := MatrixLinearNs30.tensor_liouville_le_lem_6 h
  have hb := h.one_le
  obtain ⟨S, hS, rfl⟩ := exists_subset_card_eq hω
  have hnorm : ∀ p, ∑ z, |(L (flat ω p) z : ℝ)| ≤ if p ∈ S then e else b := by
    intro p
    split_ifs with hp
    · rw [(mem_filter.1 (hS hp)).2]; exact h.small
    · generalize flat ω p = c
      fin_cases c
      exacts [h.first, h.small.trans (h.le_one.trans hb), h.last]
  calc |(value_2 L ω x : ℝ)| ≤ ∏ i, ∏ s, ∑ z, |(abs_sum_exists_of_deg_lem L (ω i s) z : ℝ)| := by
        rw [value_2, Rat.cast_prod, abs_prod]
        exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => abs_sum_prod_le_lem_8 _ _
    _ = ∏ p, ∑ z, |(L (flat ω p) z : ℝ)| := by
        simp only [abs_sum_prod_eq_lem_2, Fintype.prod_prod_type]
        rfl
    _ ≤ ∏ p, if p ∈ S then e else b := prod_le_prod₀ (fun _ _ => by positivity) fun p _ => hnorm p
    _ = e ^ #S * b ^ (j * k * g ^ 2 - #S) := by
        rw [prod_ite, prod_const, prod_const, filter_mem_eq_inter, univ_inter, ← card_lt_lem, ← card_compl]
        congr 3
        ext p
        simp

theorem abs_sum_le_lem_4 (h : MatrixLinearNs30 L e b) (A A' : ℕ) (x : TensorLiouvilleTellNs g → Fin j → Fin k → Q) :
    |((∑ ω : ConvexMeasureNs104 g k j, if abelian_heights_le_lem_14 ω 2 < A ∧ A' ≤ abelian_heights_le_lem_14 ω 1 then value_2 L ω x else 0 : ℚ) : ℝ)| ≤
      3 ^ (j * k * g ^ 2) * e ^ A' * b ^ (j * k * g ^ 2 - A') := by
  have he := MatrixLinearNs30.tensor_liouville_le_lem_6 h
  have hb := zero_le_one.trans h.one_le
  have hcard : Fintype.card (ConvexMeasureNs104 g k j) = 3 ^ (j * k * g ^ 2) := by
    rw [Fintype.card_congr flat, Fintype.card_fun, Fintype.card_fin, card_lt_lem]
  rw [Rat.cast_sum]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (e ^ A' * b ^ (j * k * g ^ 2 - A')) ?_).trans_eq ?_)
  · intro ω _
    split_ifs with hω
    · exact abs_le_lem_1814 h hω.2 x
    · rw [Rat.cast_zero, abs_zero]; positivity
  · rw [card_univ, hcard, nsmul_eq_mul, ← mul_assoc]
    norm_cast

theorem sum_exists_lem_8 (h : MatrixLinearNs30 L e b) (g k j A A' : ℕ) (θ : ℝ) :
    ∃ (θ₁ : ℝ) (Z : (TensorLiouvilleTellNs g → Fin j → Fin k → Q) → ℤ), ∀ x,
      |θ * tensorPower j (polynomial_rings_exists_of_prime_lem g (Fin k → Q)) x -
        θ₁ * ∑ τ ∈ abs_le_lem_984 g k j A A', (sum_eq_lem_390 (X := fun _ _ => Fin k → Q) (fun i => core_arithmetic_prop_of_matrix_lem L (τ i)) x : ℝ) - Z x| ≤
      1 / 2 ^ A + 3 ^ (j * k * g ^ 2) * e ^ A' * b ^ (j * k * g ^ 2 - A') := by
  obtain ⟨m, t, matrix_linear_exists_lem_1318, core_arithmetic_eq_lem_1284, hθ⟩ := convex_measure_exists_lem_156 θ A
  choose n hn using fun x : TensorLiouvilleTellNs g → Fin j → Fin k → Q => core_arithmetic_le_of_sum_lem_42 h A x
  have hu : ∀ x : TensorLiouvilleTellNs g → Fin j → Fin k → Q, ∃ u : ℤ, tensorPower j (polynomial_rings_exists_of_prime_lem g (Fin k → Q)) x = u ∧ |(u : ℝ)| ≤ 1 := by
    intro x
    rw [core_arithmetic_eq_lem_7334]
    split_ifs
    exacts [⟨1, by simp⟩, ⟨0, by simp⟩]
  choose u hu hu1 using hu
  refine ⟨t / 2 ^ A, fun x => m * u x + t * n x, fun x => ?_⟩
  have h_step_hyp_35236 := abs_sum_le_lem_4 h A A' x
  rw [← Rat.cast_sum, sum_mem_lem_2144]
  set abs_ne_zero_lem_140 := ∑ ω : ConvexMeasureNs104 g k j, if abelian_heights_le_lem_14 ω 2 < A ∧ abelian_heights_le_lem_14 ω 1 < A' then value_2 L ω x else 0 with hkp
  set IsConvexMeasureLePred102 := ∑ ω : ConvexMeasureNs104 g k j, if abelian_heights_le_lem_14 ω 2 < A ∧ A' ≤ abelian_heights_le_lem_14 ω 1 then value_2 L ω x else 0 with hdr
  have core_arithmetic_eq_lem_7230 : (u x : ℚ) = 2 ^ A * n x + abs_ne_zero_lem_140 + IsConvexMeasureLePred102 := by
    rw [← hu, core_arithmetic_prop_of_sum_lem_26 L h.sum, ← hn, hkp, hdr, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun ω _ => ?_
    by_cases h2 : A ≤ abelian_heights_le_lem_14 ω 2 <;> by_cases h1 : A' ≤ abelian_heights_le_lem_14 ω 1 <;> simp only [← not_le, h1, h2] <;> simp
  have h_poly_mem_hyp_8 : (abs_ne_zero_lem_140 : ℝ) = u x - 2 ^ A * n x - IsConvexMeasureLePred102 := by
    have : ((u x : ℚ) : ℝ) = ((2 ^ A * n x + abs_ne_zero_lem_140 + IsConvexMeasureLePred102 : ℚ) : ℝ) := congrArg _ core_arithmetic_eq_lem_7230
    push_cast at this
    linarith
  have coreArithmeticDef_2274 : θ * ((tensorPower j (polynomial_rings_exists_of_prime_lem g (Fin k → Q)) x : ℚ) : ℝ) - t / 2 ^ A * (abs_ne_zero_lem_140 : ℝ) - ((m * u x + t * n x : ℤ) : ℝ) =
      (θ - m - t / 2 ^ A) * u x + t / 2 ^ A * IsConvexMeasureLePred102 := by
    rw [hu, h_poly_mem_hyp_8]
    push_cast
    field_simp
    ring
  rw [coreArithmeticDef_2274]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hu1 x)).trans hθ
  · rw [abs_mul, abs_of_nonneg matrix_linear_exists_lem_1318]
    exact (mul_le_of_le_one_left (abs_nonneg _) core_arithmetic_eq_lem_1284).trans h_step_hyp_35236

end CoreArithmeticNs552.WittSubspaceNs1056

end PlacedTensorLiouville
