module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation58
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly96
public import Proofs.Derivation.DerivationMatrixDetEq9
public import Proofs.NumberField.NumberFieldPlaceFinrankEq29
public import Proofs.Finset.FinsetCardSumLe9

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255.IntermediateFieldNumberFieldNs38
open NumberField Module Polynomial IntermediateField aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_4157 AuxNs3019.AuxNs6255 Finset

theorem log_eq_lem_28 {F : Type} [Field F] (w : AbsoluteValue F ℝ) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    Real.log (w (x * y)) = Real.log (w x) + Real.log (w y) := by
  rw [map_mul, Real.log_mul ((w.ne_zero_iff).2 hx) ((w.ne_zero_iff).2 hy)]

theorem log_eq_lem_95 {F : Type} [Field F] (w : AbsoluteValue F ℝ) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    Real.log (w (x / y)) = Real.log (w x) - Real.log (w y) := by
  rw [map_div₀, Real.log_div ((w.ne_zero_iff).2 hx) ((w.ne_zero_iff).2 hy)]

theorem log_eq_lem_44 {F : Type} [Field F] (w : AbsoluteValue F ℝ) (x : F) (n : ℕ) :
    Real.log (w (x ^ n)) = n * Real.log (w x) := by
  rw [map_pow, Real.log_pow]

theorem sum_le_lem_457 {F : Type} [Field F] (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w)
    {A : Type} [Fintype A] [Nonempty A] (f : A → F) : ∃ b, w (∑ a, f a) ≤ w (f b) := by
  classical
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ (fun a => w (f a)) Finset.univ_nonempty
  refine ⟨b, ?_⟩
  have key : ∀ t : Finset A, w (∑ a ∈ t, f a) ≤ w (f b) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | insert i t hi ih =>
      rw [Finset.sum_insert hi]
      exact (hw _ _).trans (max_le (hb i (Finset.mem_univ i)) ih)
  exact key Finset.univ

theorem sum_le_lem_75 {F : Type} [Field F] (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w) {A : Type}
    [Fintype A] [Nonempty A] (aux_sym_3836 : F) (aux_sym_7769 vec : A → F) (m : ℕ) (P μ : ℝ) (hμ : 0 ≤ μ)
    (hc : ∀ b, w (aux_sym_3836 * aux_sym_7769 b ^ m) ≤ P) (aux_sym_7047 : ∀ b, w (vec b) ≤ μ) :
    w (aux_sym_3836 * (∑ b, aux_sym_7769 b * vec b) ^ m) ≤ P * μ ^ m := by
  obtain ⟨b, hb⟩ := sum_le_lem_457 w hw fun b => aux_sym_7769 b * vec b
  have h1 : w (∑ b, aux_sym_7769 b * vec b) ≤ w (aux_sym_7769 b) * μ :=
    hb.trans (by rw [map_mul]; exact mul_le_mul_of_nonneg_left (aux_sym_7047 b) (by positivity))
  calc w (aux_sym_3836 * (∑ b, aux_sym_7769 b * vec b) ^ m) = w aux_sym_3836 * w (∑ b, aux_sym_7769 b * vec b) ^ m := by rw [map_mul, map_pow]
    _ ≤ w aux_sym_3836 * (w (aux_sym_7769 b) * μ) ^ m := by gcongr
    _ = w (aux_sym_3836 * aux_sym_7769 b ^ m) * μ ^ m := by rw [map_mul, map_pow, mul_pow, mul_assoc]
    _ ≤ P * μ ^ m := by gcongr; exact hc b

theorem exp_log_le_lem_56 {F : Type} [Field F] (w : AbsoluteValue F ℝ) {aux_sym_3836 x : F} (hc : aux_sym_3836 ≠ 0) {m : ℕ}
    (hm : 0 < m) {P R : ℝ} (h : w (aux_sym_3836 * x ^ m) ≤ P) (hPR : Real.log P ≤ R) :
    w x ≤ Real.exp ((R - Real.log (w aux_sym_3836)) / m) := by
  by_cases hx : x = 0
  · rw [hx, map_zero]; exact (Real.exp_pos _).le
  have hpos : 0 < w (aux_sym_3836 * x ^ m) := (AbsoluteValue.pos_iff w).2 (mul_ne_zero hc (pow_ne_zero _ hx))
  have hl := (Real.log_le_log hpos h).trans hPR
  rw [log_eq_lem_28 w hc (pow_ne_zero _ hx), log_eq_lem_44] at hl
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [← Real.exp_log ((AbsoluteValue.pos_iff w).2 hx)]
  refine Real.exp_le_exp.2 ?_
  rw [le_div_iff₀ hm']
  linarith

theorem log_le_of_exp_lem_8 {F : Type} [Field F] (w : AbsoluteValue F ℝ) {s q h_step_48954 h_step_6914 h_step_2085 h_step_11515 : F} {lam : ℝ}
    (hs : s = q * (h_step_48954 / h_step_6914 / (h_step_2085 / h_step_11515)) / h_step_2085) (hs0 : s ≠ 0) (h_step_36359 : h_step_48954 ≠ 0) (h_step_9548 : h_step_6914 ≠ 0) (h_step_45449 : h_step_2085 ≠ 0)
    (h_step_24527 : h_step_11515 ≠ 0) (hq : w q ≤ Real.exp lam) :
    Real.log (w s) ≤ lam + Real.log (w h_step_48954) - Real.log (w h_step_6914) - 2 * Real.log (w h_step_2085) + Real.log (w h_step_11515) := by
  have aux_sym_2439 : q ≠ 0 := by rintro rfl; simp at hs; exact hs0 hs
  have hlq : Real.log (w q) ≤ lam := by
    rw [← Real.log_exp lam]; exact Real.log_le_log ((AbsoluteValue.pos_iff w).2 aux_sym_2439) hq
  rw [hs, log_eq_lem_95 w (by positivity) h_step_45449, log_eq_lem_28 w aux_sym_2439 (by positivity), log_eq_lem_95 w (by positivity)
    (by positivity), log_eq_lem_95 w h_step_36359 h_step_9548, log_eq_lem_95 w h_step_45449 h_step_24527]
  linarith

theorem log_le_of_exp_sum_lem {F : Type} [Field F] (w : AbsoluteValue F ℝ)
    (h_step_5487 : aux_sym_5167.aux_sym_9420.aux_sym_5258.sumDef_142) (hw : IsNonarchimedean w) {A : Type} [Fintype A]
    (σ σ' α β : A → F) {s aux_sym_6518 κ₁ d : F} {lam ε₀ ε₁ : ℝ}
    (hs : s = aux_sym_6518 / κ₁ * ((∑ a, α a * σ a) * (∑ b, β b * σ' b) - (∑ b, β b * σ b) * (∑ a, α a * σ' a)) / d ^ 3)
    (hs0 : s ≠ 0) (h_step_30784 : aux_sym_6518 ≠ 0) (hκ₁ : κ₁ ≠ 0) (hd : d ≠ 0)
    (hW : ∀ a b, w (σ a * σ' b - σ' a * σ b) ≤ Real.exp lam ^ 3) (hα : ∀ a, w (α a) ≤ Real.exp ε₀)
    (hβ : ∀ b, w (β b) ≤ Real.exp ε₁) :
    Real.log (w s) ≤ Real.log (w aux_sym_6518) - Real.log (w κ₁) + ε₀ + ε₁ + 3 * lam - 3 * Real.log (w d) := by
  set aux_sym_9497 := (∑ a, α a * σ a) * (∑ b, β b * σ' b) - (∑ b, β b * σ b) * (∑ a, α a * σ' a)
  have h_step_30850 : aux_sym_9497 ≠ 0 := by rintro h; rw [h] at hs; simp at hs; exact hs0 hs
  have aux_sym_1520 := h_step_5487 F w hw A σ σ' α β (Real.exp lam ^ 3) (Real.exp ε₀) (Real.exp ε₁) (by positivity)
    (by positivity) (by positivity) hW hα hβ
  have aux_sym_5417 : Real.log (w aux_sym_9497) ≤ ε₀ + ε₁ + 3 * lam := by
    have := Real.log_le_log ((AbsoluteValue.pos_iff w).2 h_step_30850) aux_sym_1520
    rwa [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_exp, Real.log_exp, Real.log_exp] at this
  rw [hs, log_eq_lem_95 w (by positivity) (pow_ne_zero _ hd), log_eq_lem_28 w (div_ne_zero h_step_30784 hκ₁) h_step_30850,
    log_eq_lem_95 w h_step_30784 hκ₁, log_eq_lem_44]
  push_cast
  linarith

theorem place_log_ne_zero_of_number_field_lem {F : Type} [Field F] [NumberField F]
    (hpf : aux_sym_5167.AuxNs4620.Frame.aux_sym_141.numberFieldPlaceLogDef_8) (X : Finset F) {ι : Type} [Finite ι]
    (ν : ι → FinitePlace F → ℝ) (hν : ∀ i, (Function.mulSupport (ν i)).Finite) :
    ∃ T : Finset (FinitePlace F), (∀ x ∈ X, x ≠ 0 → ∀ w : FinitePlace F, Real.log (w x) ≠ 0 → w ∈ T) ∧
      ∀ i w, ν i w ≠ 1 → w ∈ T := by
  classical
  have h1 : (⋃ x ∈ X.filter (· ≠ 0), Function.support fun w : FinitePlace F => Real.log (w x)).Finite :=
    Set.Finite.biUnion (X.filter (· ≠ 0)).finite_toSet fun x hx =>
      (hpf F x (Finset.mem_filter.1 (Finset.mem_coe.1 hx)).2).1
  have h2 : (⋃ i, Function.mulSupport (ν i)).Finite := Set.finite_iUnion hν
  refine ⟨(h1.union h2).toFinset, fun x hx h0 w hw => ?_, fun i w hw => ?_⟩
  · rw [Set.Finite.mem_toFinset]
    left
    simp only [Set.mem_iUnion]
    exact ⟨x, Finset.mem_filter.2 ⟨hx, h0⟩, hw⟩
  · rw [Set.Finite.mem_toFinset]
    right
    exact Set.mem_iUnion.2 ⟨i, hw⟩

theorem log_eq_lem_101 {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log (min x y) = min (Real.log x) (Real.log y) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, min_eq_left (Real.log_le_log hx h)]
  · rw [min_eq_right h, min_eq_right (Real.log_le_log hy h)]

theorem log_eq_lem_3 {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log (max x y) = max (Real.log x) (Real.log y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (Real.log_le_log hx h)]
  · rw [max_eq_left h, max_eq_left (Real.log_le_log hy h)]

theorem log_eq_lem_55 {x y u v : ℝ} (hx : 0 < x) (hy : 0 < y) (hu : 0 < u) (aux_sym_6589 : 0 < v) :
    Real.log (x * y⁻¹ * u⁻¹ * v) = Real.log x - Real.log y - Real.log u + Real.log v := by
  rw [Real.log_mul (by positivity) aux_sym_6589.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_mul hx.ne' (by positivity), Real.log_inv, Real.log_inv]
  ring

theorem le_of_number_field_place_lem_28 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (n : ℕ) :
    w (n : F) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (FinitePlace.add_le w _ _).trans (max_le ih (by simp))

theorem eq_of_place_lem_95 {F : Type} [Field F] (v : InfinitePlace F) (n : ℕ) :
    v (n : F) = n := by
  rw [← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]


theorem log_sum_lem_9 {A : Type} [Fintype A] (μ : A → ℝ) (e : A → ℕ) (h_step_6124 ν x : ℝ) (m : ℕ)
    (hμ : ∀ b, 0 < μ b) (h_step_27829 : 0 < h_step_6124) (hν : 0 < ν) :
    Real.log ((∏ b, μ b ^ e b) * h_step_6124 ^ m * ν ^ x) =
      ∑ b, (e b : ℝ) * Real.log (μ b) + m * Real.log h_step_6124 + x * Real.log ν := by
  have hp : (∏ b, μ b ^ e b) ≠ 0 := Finset.prod_ne_zero_iff.2 fun b _ => pow_ne_zero _ (hμ b).ne'
  rw [Real.log_mul (mul_ne_zero hp (pow_ne_zero _ h_step_27829.ne')) (Real.rpow_pos_of_pos hν _).ne',
    Real.log_mul hp (pow_ne_zero _ h_step_27829.ne'), Real.log_prod (fun b _ => pow_ne_zero _ (hμ b).ne'),
    Real.log_rpow hν, Real.log_pow]
  simp only [Real.log_pow]

theorem aux_le_lem_5606 {aux_sym_2850 g₂ E h_step_43083 lo ρ h_step_32886 U Q : ℝ} (h_step_22929 : 0 ≤ aux_sym_2850) (hg : 0 ≤ g₂) (hE : 0 ≤ E)
    (h_step_54627 : 0 ≤ lo) (hlo : lo ≤ h_step_43083) (h_step_22640 : 0 ≤ ρ) (hρ : ρ ≤ h_step_43083) (h_step_50576 : 0 ≤ h_step_32886) (h_step_24977 : h_step_32886 ≤ h_step_43083)
    (hU : U = 2 * E + (2 * aux_sym_2850 + 1) * lo) (hQ : Q = ρ + g₂ * U + h_step_32886) :
    2 * Q + 2 * U ≤ 100 * (1 + g₂) * (aux_sym_2850 + 1) * (E + h_step_43083) ∧
      8 * (Q + U) + U ≤ 100 * (1 + g₂) * (aux_sym_2850 + 1) * (E + h_step_43083) := by
  have h_step_14704 : 0 ≤ h_step_43083 := h_step_54627.trans hlo
  have h_step_23455 : 0 ≤ U := by rw [hU]; positivity
  have aux_sym_8118 : U ≤ (2 * aux_sym_2850 + 2) * (E + h_step_43083) := by
    rw [hU]; nlinarith [mul_le_mul_of_nonneg_left hlo (by positivity : (0 : ℝ) ≤ 2 * aux_sym_2850 + 1)]
  have hgU := mul_le_mul_of_nonneg_left aux_sym_8118 hg
  have h_step_17208 : 0 ≤ Q := by rw [hQ]; positivity
  have h1 := mul_nonneg h_step_22929 hE
  have h2 := mul_nonneg h_step_22929 h_step_14704
  have h3 := mul_nonneg hg hE
  have h4 := mul_nonneg hg h_step_14704
  have h5 := mul_nonneg (mul_nonneg hg h_step_22929) hE
  have aux_sym_10106 := mul_nonneg (mul_nonneg hg h_step_22929) h_step_14704
  have h_step_7688 : 8 * (Q + U) + U ≤ 100 * (1 + g₂) * (aux_sym_2850 + 1) * (E + h_step_43083) := by
    rw [hQ]; nlinarith
  exact ⟨by linarith, h_step_7688⟩

open aux_sym_5167.aux_sym_9420.aux_sym_5258.NumberFieldPlaceNs13 in
theorem aux_lem_24006 {F K : Type} [Field F] [Field K] [Algebra F K] {𝓑 : AuxNs143 F K} {M : Type}
    [DecidableEq M] (P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ M)) (j : 𝓑.AuxNs73 ↪ M) (o : M) (a₀ a₁ : 𝓑.AuxNs73) (i : M)
    (z : AuxStruct13 P.L F) (hr0 : aux_sym_177 P j o a₀ a₁ i ≠ 0)
    (m1 : P.pd (.inr i) (aux_sym_177 P j o a₀ a₁ i) / aux_sym_177 P j o a₀ a₁ i ∈ z.A) (aux_sym_1112 : aux_sym_177 P j o a₀ a₁ i ∈ z.A)
    (d0 : aux_sym_5765 P j a₀ i ∈ z.A) (aux_sym_9946 : (aux_sym_5765 P j a₀ i)⁻¹ ∈ z.A)
    (h_step_714 : z.val (aux_sym_177 P j o a₀ a₁ i) = z.val (aux_sym_5765 P j a₁ i) * (z.val (aux_sym_5765 P j a₁ o))⁻¹ *
      (z.val (aux_sym_5765 P j a₀ i))⁻¹ * z.val (aux_sym_5765 P j a₀ o)) :
    z.val (AuxNs336 P j o a₀ a₁ i) =
      z.val (P.pd (.inr i) (aux_sym_177 P j o a₀ a₁ i) / aux_sym_177 P j o a₀ a₁ i) *
        (z.val (aux_sym_5765 P j a₁ i) / z.val (aux_sym_5765 P j a₁ o) /
          (z.val (aux_sym_5765 P j a₀ i) / z.val (aux_sym_5765 P j a₀ o))) / z.val (aux_sym_5765 P j a₀ i) := by
  have hsl' : AuxNs336 P j o a₀ a₁ i = P.pd (.inr i) (aux_sym_177 P j o a₀ a₁ i) / aux_sym_177 P j o a₀ a₁ i *
      aux_sym_177 P j o a₀ a₁ i * (aux_sym_5765 P j a₀ i)⁻¹ := by
    rw [div_mul_cancel₀ _ hr0, ← div_eq_mul_inv]
    rfl
  rw [hsl', aux_lem_585 z (z.A.mul_mem m1 aux_sym_1112) aux_sym_9946, aux_lem_585 z m1 aux_sym_1112, aux_sym_63 z d0 aux_sym_9946, h_step_714]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring

open aux_sym_5167.aux_sym_9420.aux_sym_5258.NumberFieldPlaceNs13 aux_sym_5167.aux_sym_9420.aux_sym_5258.DerivationMatrixNs7 in
theorem sum_eq_lem_891 {F K : Type} [Field F] [Field K] [Algebra F K] {𝓑 : AuxNs143 F K} {M : Type}
    [DecidableEq M] (P : AuxNs216 𝓑.D (𝓑.AuxNs73 ⊕ M)) (j : 𝓑.AuxNs73 ↪ M) {o i : M} (a₀ a₁ : 𝓑.AuxNs73)
    (z : AuxStruct13 P.L F) (hi : i ∉ Set.range j) (h_step_8510 : o ≠ i)
    (d0 : aux_sym_5765 P j a₀ i ∈ z.A) (h_step_42966 : (aux_sym_5765 P j a₀ i)⁻¹ ∈ z.A) (d1 : aux_sym_5765 P j a₁ i ∈ z.A)
    (e0 : aux_sym_5765 P j a₀ o ∈ z.A) (e1 : aux_sym_5765 P j a₁ o ∈ z.A) (h_step_44587 : (aux_sym_5765 P j a₁ o)⁻¹ ∈ z.A)
    (hdc : ∀ a b, matrixDef_7 P j a b ∈ z.A)
    (aux_sym_7047 : ∀ b, aux_sym_317 P (.inr i) b ∈ z.A ∧ P.x (.inr i) (𝓑.D (𝓑.s b)) ∈ z.A)
    (h_step_45449 : aux_sym_5765 P j a₀ i ≠ 0) (h_step_24527 : aux_sym_5765 P j a₀ o ≠ 0) (h_step_9548 : aux_sym_5765 P j a₁ o ≠ 0) :
    z.val (AuxNs336 P j o a₀ a₁ i) = z.val (aux_sym_5765 P j a₀ o) / z.val (aux_sym_5765 P j a₁ o) *
      ((∑ b, z.val (matrixDef_7 P j a₀ b) * z.val (aux_sym_317 P (.inr i) b)) *
          (∑ b, z.val (matrixDef_7 P j a₁ b) * z.val (P.x (.inr i) (𝓑.D (𝓑.s b)))) -
        (∑ b, z.val (matrixDef_7 P j a₁ b) * z.val (aux_sym_317 P (.inr i) b)) *
          (∑ b, z.val (matrixDef_7 P j a₀ b) * z.val (P.x (.inr i) (𝓑.D (𝓑.s b))))) /
      z.val (aux_sym_5765 P j a₀ i) ^ 3 := by
  have h_step_22752 : ∀ a, z.val (aux_sym_5765 P j a i) =
      ∑ b, z.val (matrixDef_7 P j a b) * z.val (aux_sym_317 P (.inr i) b) := fun a => by
    unfold aux_sym_5765
    rw [sum_lem_4 z _ _ (fun b _ => z.A.mul_mem (hdc a b) (aux_sym_7047 b).1)]
    exact Finset.sum_congr rfl fun b _ => aux_lem_585 z (hdc a b) (aux_sym_7047 b).1
  have h_step_5357 : ∀ a, (∑ b, matrixDef_7 P j a b * P.x (.inr i) (𝓑.D (𝓑.s b))) ∈ z.A := fun a =>
    z.A.sum_mem fun b _ => z.A.mul_mem (hdc a b) (aux_sym_7047 b).2
  have h_step_47812 : ∀ a, z.val (∑ b, matrixDef_7 P j a b * P.x (.inr i) (𝓑.D (𝓑.s b))) =
      ∑ b, z.val (matrixDef_7 P j a b) * z.val (P.x (.inr i) (𝓑.D (𝓑.s b))) := fun a => by
    rw [sum_lem_4 z _ _ (fun b _ => z.A.mul_mem (hdc a b) (aux_sym_7047 b).2)]
    exact Finset.sum_congr rfl fun b _ => aux_lem_585 z (hdc a b) (aux_sym_7047 b).2
  have h_step_19544 := aux_eq_lem_14296 P j a₀ a₁ hi h_step_8510 h_step_45449 h_step_24527 h_step_9548
  rw [sum_eq_lem_284 P j hi, sum_eq_lem_284 P j hi] at h_step_19544
  set W : P.L := aux_sym_5765 P j a₀ i * (∑ b, matrixDef_7 P j a₁ b * P.x (.inr i) (𝓑.D (𝓑.s b))) -
    aux_sym_5765 P j a₁ i * (∑ b, matrixDef_7 P j a₀ b * P.x (.inr i) (𝓑.D (𝓑.s b))) with h_step_33335
  have aux_sym_5687 : W ∈ z.A := z.A.sub_mem (z.A.mul_mem d0 (h_step_5357 a₁)) (z.A.mul_mem d1 (h_step_5357 a₀))
  have h_step_7449 : z.val W = (∑ b, z.val (matrixDef_7 P j a₀ b) * z.val (aux_sym_317 P (.inr i) b)) *
        (∑ b, z.val (matrixDef_7 P j a₁ b) * z.val (P.x (.inr i) (𝓑.D (𝓑.s b)))) -
      (∑ b, z.val (matrixDef_7 P j a₁ b) * z.val (aux_sym_317 P (.inr i) b)) *
        (∑ b, z.val (matrixDef_7 P j a₀ b) * z.val (P.x (.inr i) (𝓑.D (𝓑.s b)))) := by
    rw [h_step_33335, aux_lem_432 z (z.A.mul_mem d0 (h_step_5357 a₁)) (z.A.mul_mem d1 (h_step_5357 a₀)),
      aux_lem_585 z d0 (h_step_5357 a₁), aux_lem_585 z d1 (h_step_5357 a₀), h_step_22752, h_step_22752, h_step_47812, h_step_47812]
  have hsl' : AuxNs336 P j o a₀ a₁ i = aux_sym_5765 P j a₀ o * (aux_sym_5765 P j a₁ o)⁻¹ * W *
      (aux_sym_5765 P j a₀ i)⁻¹ ^ 3 := by
    rw [h_step_19544]
    simp only [div_eq_mul_inv, inv_pow]
  rw [hsl', aux_lem_585 z (z.A.mul_mem (z.A.mul_mem e0 h_step_44587) aux_sym_5687) (z.A.pow_mem h_step_42966 3),
    aux_lem_585 z (z.A.mul_mem e0 h_step_44587) aux_sym_5687, aux_lem_585 z e0 h_step_44587, aux_sym_63 z e1 h_step_44587, aux_lem_531 z h_step_42966,
    aux_sym_63 z d0 h_step_42966, h_step_7449]
  simp only [div_eq_mul_inv, inv_pow]

end AuxNs3019.AuxNs6255.IntermediateFieldNumberFieldNs38
