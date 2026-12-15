module
public import Proofs.ArtinGalois.CurvesArtinGaloisKernel
public import Proofs.ArtinGalois.CurvesCardStruct24
public import Proofs.CoreArithmetic.CoreArithmeticNs3814CoreArithmeticEq
public import Proofs.WittSubspace.WittSubspaceValuesNs2ValuesPolynomialRingsEq
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs308CardLeSum

@[expose] public section

noncomputable section
namespace Corollaries.Curves.WittSubspaceNs952
open NumberField Module Polynomial IntermediateField Arithmetic2.V Arithmetic2.V.EffectiveForm AbcStatement Corollaries.Curves Finset

theorem log_eq_lem_50 {F : Type} [Field F] (w : AbsoluteValue F ℝ) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    Real.log (w (x * y)) = Real.log (w x) + Real.log (w y) := by
  rw [map_mul, Real.log_mul ((w.ne_zero_iff).2 hx) ((w.ne_zero_iff).2 hy)]

theorem log_eq_lem_214 {F : Type} [Field F] (w : AbsoluteValue F ℝ) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    Real.log (w (x / y)) = Real.log (w x) - Real.log (w y) := by
  rw [map_div₀, Real.log_div ((w.ne_zero_iff).2 hx) ((w.ne_zero_iff).2 hy)]

theorem log_eq_lem_90 {F : Type} [Field F] (w : AbsoluteValue F ℝ) (x : F) (n : ℕ) :
    Real.log (w (x ^ n)) = n * Real.log (w x) := by
  rw [map_pow, Real.log_pow]

theorem sum_exists_lem_342 {F : Type} [Field F] (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w)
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

theorem sum_le_lem_268 {F : Type} [Field F] (w : AbsoluteValue F ℝ) (hw : IsNonarchimedean w) {A : Type}
    [Fintype A] [Nonempty A] (IsNormLePred22 : F) (supp_coeff_eq_lem_16 vec : A → F) (m : ℕ) (P μ : ℝ) (hμ : 0 ≤ μ)
    (hc : ∀ b, w (IsNormLePred22 * supp_coeff_eq_lem_16 b ^ m) ≤ P) (abelianHeightsDef_556 : ∀ b, w (vec b) ≤ μ) :
    w (IsNormLePred22 * (∑ b, supp_coeff_eq_lem_16 b * vec b) ^ m) ≤ P * μ ^ m := by
  obtain ⟨b, hb⟩ := sum_exists_lem_342 w hw fun b => supp_coeff_eq_lem_16 b * vec b
  have h1 : w (∑ b, supp_coeff_eq_lem_16 b * vec b) ≤ w (supp_coeff_eq_lem_16 b) * μ :=
    hb.trans (by rw [map_mul]; exact mul_le_mul_of_nonneg_left (abelianHeightsDef_556 b) (by positivity))
  calc w (IsNormLePred22 * (∑ b, supp_coeff_eq_lem_16 b * vec b) ^ m) = w IsNormLePred22 * w (∑ b, supp_coeff_eq_lem_16 b * vec b) ^ m := by rw [map_mul, map_pow]
    _ ≤ w IsNormLePred22 * (w (supp_coeff_eq_lem_16 b) * μ) ^ m := by gcongr
    _ = w (IsNormLePred22 * supp_coeff_eq_lem_16 b ^ m) * μ ^ m := by rw [map_mul, map_pow, mul_pow, mul_assoc]
    _ ≤ P * μ ^ m := by gcongr; exact hc b

theorem log_exp_le_lem_76 {F : Type} [Field F] (w : AbsoluteValue F ℝ) {IsNormLePred22 x : F} (hc : IsNormLePred22 ≠ 0) {m : ℕ}
    (hm : 0 < m) {P R : ℝ} (h : w (IsNormLePred22 * x ^ m) ≤ P) (hPR : Real.log P ≤ R) :
    w x ≤ Real.exp ((R - Real.log (w IsNormLePred22)) / m) := by
  by_cases hx : x = 0
  · rw [hx, map_zero]; exact (Real.exp_pos _).le
  have hpos : 0 < w (IsNormLePred22 * x ^ m) := (AbsoluteValue.pos_iff w).2 (mul_ne_zero hc (pow_ne_zero _ hx))
  have hl := (Real.log_le_log hpos h).trans hPR
  rw [log_eq_lem_50 w hc (pow_ne_zero _ hx), log_eq_lem_90] at hl
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [← Real.exp_log ((AbsoluteValue.pos_iff w).2 hx)]
  refine Real.exp_le_exp.2 ?_
  rw [le_div_iff₀ hm']
  linarith

theorem log_le_of_exp_lem_12 {F : Type} [Field F] (w : AbsoluteValue F ℝ) {s q h_step_hyp_55286 h_step_hyp_7848 h_step_hyp_2434 h_step_hyp_13060 : F} {lam : ℝ}
    (hs : s = q * (h_step_hyp_55286 / h_step_hyp_7848 / (h_step_hyp_2434 / h_step_hyp_13060)) / h_step_hyp_2434) (hs0 : s ≠ 0) (h_integrable_hyp_120 : h_step_hyp_55286 ≠ 0) (h_eq_hyp_1652 : h_step_hyp_7848 ≠ 0) (h_coeff_eq_zero_hyp_8 : h_step_hyp_2434 ≠ 0)
    (h_eq_hyp_4324 : h_step_hyp_13060 ≠ 0) (hq : w q ≤ Real.exp lam) :
    Real.log (w s) ≤ lam + Real.log (w h_step_hyp_55286) - Real.log (w h_step_hyp_7848) - 2 * Real.log (w h_step_hyp_2434) + Real.log (w h_step_hyp_13060) := by
  have polynomial_rings_eq_lem_1442 : q ≠ 0 := by rintro rfl; simp at hs; exact hs0 hs
  have hlq : Real.log (w q) ≤ lam := by
    rw [← Real.log_exp lam]; exact Real.log_le_log ((AbsoluteValue.pos_iff w).2 polynomial_rings_eq_lem_1442) hq
  rw [hs, log_eq_lem_214 w (by positivity) h_coeff_eq_zero_hyp_8, log_eq_lem_50 w polynomial_rings_eq_lem_1442 (by positivity), log_eq_lem_214 w (by positivity)
    (by positivity), log_eq_lem_214 w h_integrable_hyp_120 h_eq_hyp_1652, log_eq_lem_214 w h_coeff_eq_zero_hyp_8 h_eq_hyp_4324]
  linarith

theorem witt_subspace_prop_of_exp_sum_lem {F : Type} [Field F] (w : AbsoluteValue F ℝ)
    (h_val_hyp_30 : Arithmetic2.CoreArithmeticNs3454.CoreArithmeticNs2000.SumStruct96) (hw : IsNonarchimedean w) {A : Type} [Fintype A]
    (σ σ' α β : A → F) {s inf_place_fld_8 κ₁ d : F} {lam ε₀ ε₁ : ℝ}
    (hs : s = inf_place_fld_8 / κ₁ * ((∑ a, α a * σ a) * (∑ b, β b * σ' b) - (∑ b, β b * σ b) * (∑ a, α a * σ' a)) / d ^ 3)
    (hs0 : s ≠ 0) (h_le_hyp_8596 : inf_place_fld_8 ≠ 0) (hκ₁ : κ₁ ≠ 0) (hd : d ≠ 0)
    (hW : ∀ a b, w (σ a * σ' b - σ' a * σ b) ≤ Real.exp lam ^ 3) (hα : ∀ a, w (α a) ≤ Real.exp ε₀)
    (hβ : ∀ b, w (β b) ≤ Real.exp ε₁) :
    Real.log (w s) ≤ Real.log (w inf_place_fld_8) - Real.log (w κ₁) + ε₀ + ε₁ + 3 * lam - 3 * Real.log (w d) := by
  set ArtinGaloisNs2734 := (∑ a, α a * σ a) * (∑ b, β b * σ' b) - (∑ b, β b * σ b) * (∑ a, α a * σ' a)
  have h_prod_ne_zero_hyp_6 : ArtinGaloisNs2734 ≠ 0 := by rintro h; rw [h] at hs; simp at hs; exact hs0 hs
  have combinatoricsGraphDef_132 := h_val_hyp_30 F w hw A σ σ' α β (Real.exp lam ^ 3) (Real.exp ε₀) (Real.exp ε₁) (by positivity)
    (by positivity) (by positivity) hW hα hβ
  have diff_on_diff_exists_lem_8 : Real.log (w ArtinGaloisNs2734) ≤ ε₀ + ε₁ + 3 * lam := by
    have := Real.log_le_log ((AbsoluteValue.pos_iff w).2 h_prod_ne_zero_hyp_6) combinatoricsGraphDef_132
    rwa [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_exp, Real.log_exp, Real.log_exp] at this
  rw [hs, log_eq_lem_214 w (by positivity) (pow_ne_zero _ hd), log_eq_lem_50 w (div_ne_zero h_le_hyp_8596 hκ₁) h_prod_ne_zero_hyp_6,
    log_eq_lem_214 w h_le_hyp_8596 hκ₁, log_eq_lem_90]
  push_cast
  linarith

theorem fin_place_log_ne_zero_lem {F : Type} [Field F] [NumberField F]
    (hpf : Arithmetic2.AbelianHeightsRootsNs.Frame.Local2.InfPlaceFinPlaceLogStruct4) (X : Finset F) {ι : Type} [Finite ι]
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

theorem log_eq_lem_226 {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log (min x y) = min (Real.log x) (Real.log y) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, min_eq_left (Real.log_le_log hx h)]
  · rw [min_eq_right h, min_eq_right (Real.log_le_log hy h)]

theorem log_eq_lem_6 {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    Real.log (max x y) = max (Real.log x) (Real.log y) := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (Real.log_le_log hx h)]
  · rw [max_eq_left h, max_eq_left (Real.log_le_log hy h)]

theorem log_eq_lem_124 {x y u v : ℝ} (hx : 0 < x) (hy : 0 < y) (hu : 0 < u) (core_arithmetic_eq_lem_15176 : 0 < v) :
    Real.log (x * y⁻¹ * u⁻¹ * v) = Real.log x - Real.log y - Real.log u + Real.log v := by
  rw [Real.log_mul (by positivity) core_arithmetic_eq_lem_15176.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_mul hx.ne' (by positivity), Real.log_inv, Real.log_inv]
  ring

theorem witt_subspace_le_of_fin_place_lem_100 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) (n : ℕ) :
    w (n : F) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact (FinitePlace.add_le w _ _).trans (max_le ih (by simp))

theorem witt_subspace_eq_of_inf_place_lem_58 {F : Type} [Field F] (v : InfinitePlace F) (n : ℕ) :
    v (n : F) = n := by
  rw [← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]


theorem log_sum_prod_eq_lem_4 {A : Type} [Fintype A] (μ : A → ℝ) (e : A → ℕ) (h_inj_hyp_46 ν x : ℝ) (m : ℕ)
    (hμ : ∀ b, 0 < μ b) (h_step_hyp_31552 : 0 < h_inj_hyp_46) (hν : 0 < ν) :
    Real.log ((∏ b, μ b ^ e b) * h_inj_hyp_46 ^ m * ν ^ x) =
      ∑ b, (e b : ℝ) * Real.log (μ b) + m * Real.log h_inj_hyp_46 + x * Real.log ν := by
  have hp : (∏ b, μ b ^ e b) ≠ 0 := Finset.prod_ne_zero_iff.2 fun b _ => pow_ne_zero _ (hμ b).ne'
  rw [Real.log_mul (mul_ne_zero hp (pow_ne_zero _ h_step_hyp_31552.ne')) (Real.rpow_pos_of_pos hν _).ne',
    Real.log_mul hp (pow_ne_zero _ h_step_hyp_31552.ne'), Real.log_prod (fun b _ => pow_ne_zero _ (hμ b).ne'),
    Real.log_rpow hν, Real.log_pow]
  simp only [Real.log_pow]

theorem witt_subspace_le_lem_702 {abelianHeightsDef_240 g₂ E h_eq_hyp_7516 lo ρ h_step_hyp_37248 U Q : ℝ} (h_ne_zero_hyp_806 : 0 ≤ abelianHeightsDef_240) (hg : 0 ≤ g₂) (hE : 0 ≤ E)
    (h_le_hyp_15048 : 0 ≤ lo) (hlo : lo ≤ h_eq_hyp_7516) (h_lt_hyp_894 : 0 ≤ ρ) (hρ : ρ ≤ h_eq_hyp_7516) (h_le_hyp_13980 : 0 ≤ h_step_hyp_37248) (h_mem_hyp_1964 : h_step_hyp_37248 ≤ h_eq_hyp_7516)
    (hU : U = 2 * E + (2 * abelianHeightsDef_240 + 1) * lo) (hQ : Q = ρ + g₂ * U + h_step_hyp_37248) :
    2 * Q + 2 * U ≤ 100 * (1 + g₂) * (abelianHeightsDef_240 + 1) * (E + h_eq_hyp_7516) ∧
      8 * (Q + U) + U ≤ 100 * (1 + g₂) * (abelianHeightsDef_240 + 1) * (E + h_eq_hyp_7516) := by
  have h_le_hyp_4022 : 0 ≤ h_eq_hyp_7516 := h_le_hyp_15048.trans hlo
  have h_le_hyp_6554 : 0 ≤ U := by rw [hU]; positivity
  have val_fld_4958 : U ≤ (2 * abelianHeightsDef_240 + 2) * (E + h_eq_hyp_7516) := by
    rw [hU]; nlinarith [mul_le_mul_of_nonneg_left hlo (by positivity : (0 : ℝ) ≤ 2 * abelianHeightsDef_240 + 1)]
  have hgU := mul_le_mul_of_nonneg_left val_fld_4958 hg
  have h_ne_zero_hyp_604 : 0 ≤ Q := by rw [hQ]; positivity
  have h1 := mul_nonneg h_ne_zero_hyp_806 hE
  have h2 := mul_nonneg h_ne_zero_hyp_806 h_le_hyp_4022
  have h3 := mul_nonneg hg hE
  have h4 := mul_nonneg hg h_le_hyp_4022
  have h5 := mul_nonneg (mul_nonneg hg h_ne_zero_hyp_806) hE
  have core_arithmetic_eq_lem_23628 := mul_nonneg (mul_nonneg hg h_ne_zero_hyp_806) h_le_hyp_4022
  have h_eq_hyp_1326 : 8 * (Q + U) + U ≤ 100 * (1 + g₂) * (abelianHeightsDef_240 + 1) * (E + h_eq_hyp_7516) := by
    rw [hQ]; nlinarith
  exact ⟨by linarith, h_eq_hyp_1326⟩

open Arithmetic2.CoreArithmeticNs3454.CoreArithmeticNs2000.WittSubspaceValuesNs2 in
theorem witt_subspace_prop_lem_704 {F K : Type} [Field F] [Field K] [Algebra F K] {𝓑 : CombinatoricsGraphNs10 F K} {M : Type}
    [DecidableEq M] (P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ M)) (j : 𝓑.WittSubspaceNs16 ↪ M) (o : M) (a₀ a₁ : 𝓑.WittSubspaceNs16) (i : M)
    (z : CoreArithmeticNs62 P.L F) (hr0 : artin_galois_eq_lem_56 P j o a₀ a₁ i ≠ 0)
    (m1 : P.pd (.inr i) (artin_galois_eq_lem_56 P j o a₀ a₁ i) / artin_galois_eq_lem_56 P j o a₀ a₁ i ∈ z.A) (log_sum_prod_exists_lem : artin_galois_eq_lem_56 P j o a₀ a₁ i ∈ z.A)
    (d0 : combinatoricsGraphDef_376 P j a₀ i ∈ z.A) (abelian_heights_eq_lem_2914 : (combinatoricsGraphDef_376 P j a₀ i)⁻¹ ∈ z.A)
    (h_step_hyp_868 : z.val (artin_galois_eq_lem_56 P j o a₀ a₁ i) = z.val (combinatoricsGraphDef_376 P j a₁ i) * (z.val (combinatoricsGraphDef_376 P j a₁ o))⁻¹ *
      (z.val (combinatoricsGraphDef_376 P j a₀ i))⁻¹ * z.val (combinatoricsGraphDef_376 P j a₀ o)) :
    z.val (MatrixLinearNs108 P j o a₀ a₁ i) =
      z.val (P.pd (.inr i) (artin_galois_eq_lem_56 P j o a₀ a₁ i) / artin_galois_eq_lem_56 P j o a₀ a₁ i) *
        (z.val (combinatoricsGraphDef_376 P j a₁ i) / z.val (combinatoricsGraphDef_376 P j a₁ o) /
          (z.val (combinatoricsGraphDef_376 P j a₀ i) / z.val (combinatoricsGraphDef_376 P j a₀ o))) / z.val (combinatoricsGraphDef_376 P j a₀ i) := by
  have hsl' : MatrixLinearNs108 P j o a₀ a₁ i = P.pd (.inr i) (artin_galois_eq_lem_56 P j o a₀ a₁ i) / artin_galois_eq_lem_56 P j o a₀ a₁ i *
      artin_galois_eq_lem_56 P j o a₀ a₁ i * (combinatoricsGraphDef_376 P j a₀ i)⁻¹ := by
    rw [div_mul_cancel₀ _ hr0, ← div_eq_mul_inv]
    rfl
  rw [hsl', artin_galois_mem_lem_24 z (z.A.mul_mem m1 log_sum_prod_exists_lem) abelian_heights_eq_lem_2914, artin_galois_mem_lem_24 z m1 log_sum_prod_exists_lem, abs_ne_zero_lem z d0 abelian_heights_eq_lem_2914, h_step_hyp_868]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring

open Arithmetic2.CoreArithmeticNs3454.CoreArithmeticNs2000.WittSubspaceValuesNs2 Arithmetic2.CoreArithmeticNs3454.CoreArithmeticNs2000.CoreArithmeticNs3814 in
theorem witt_subspace_prop_lem_966 {F K : Type} [Field F] [Field K] [Algebra F K] {𝓑 : CombinatoricsGraphNs10 F K} {M : Type}
    [DecidableEq M] (P : MatrixLinearDefsNs2 𝓑.D (𝓑.WittSubspaceNs16 ⊕ M)) (j : 𝓑.WittSubspaceNs16 ↪ M) {o i : M} (a₀ a₁ : 𝓑.WittSubspaceNs16)
    (z : CoreArithmeticNs62 P.L F) (hi : i ∉ Set.range j) (h_le_hyp_2316 : o ≠ i)
    (d0 : combinatoricsGraphDef_376 P j a₀ i ∈ z.A) (h_finrank_le_hyp_128 : (combinatoricsGraphDef_376 P j a₀ i)⁻¹ ∈ z.A) (d1 : combinatoricsGraphDef_376 P j a₁ i ∈ z.A)
    (e0 : combinatoricsGraphDef_376 P j a₀ o ∈ z.A) (e1 : combinatoricsGraphDef_376 P j a₁ o ∈ z.A) (h_step_hyp_50370 : (combinatoricsGraphDef_376 P j a₁ o)⁻¹ ∈ z.A)
    (hdc : ∀ a b, matrixDef_28 P j a b ∈ z.A)
    (abelianHeightsDef_556 : ∀ b, suppCoeffDef P (.inr i) b ∈ z.A ∧ P.x (.inr i) (𝓑.D (𝓑.s b)) ∈ z.A)
    (h_coeff_eq_zero_hyp_8 : combinatoricsGraphDef_376 P j a₀ i ≠ 0) (h_eq_hyp_4324 : combinatoricsGraphDef_376 P j a₀ o ≠ 0) (h_eq_hyp_1652 : combinatoricsGraphDef_376 P j a₁ o ≠ 0) :
    z.val (MatrixLinearNs108 P j o a₀ a₁ i) = z.val (combinatoricsGraphDef_376 P j a₀ o) / z.val (combinatoricsGraphDef_376 P j a₁ o) *
      ((∑ b, z.val (matrixDef_28 P j a₀ b) * z.val (suppCoeffDef P (.inr i) b)) *
          (∑ b, z.val (matrixDef_28 P j a₁ b) * z.val (P.x (.inr i) (𝓑.D (𝓑.s b)))) -
        (∑ b, z.val (matrixDef_28 P j a₁ b) * z.val (suppCoeffDef P (.inr i) b)) *
          (∑ b, z.val (matrixDef_28 P j a₀ b) * z.val (P.x (.inr i) (𝓑.D (𝓑.s b))))) /
      z.val (combinatoricsGraphDef_376 P j a₀ i) ^ 3 := by
  have h_step_hyp_25738 : ∀ a, z.val (combinatoricsGraphDef_376 P j a i) =
      ∑ b, z.val (matrixDef_28 P j a b) * z.val (suppCoeffDef P (.inr i) b) := fun a => by
    unfold combinatoricsGraphDef_376
    rw [sum_mem_lem_4 z _ _ (fun b _ => z.A.mul_mem (hdc a b) (abelianHeightsDef_556 b).1)]
    exact Finset.sum_congr rfl fun b _ => artin_galois_mem_lem_24 z (hdc a b) (abelianHeightsDef_556 b).1
  have h_step_hyp_6142 : ∀ a, (∑ b, matrixDef_28 P j a b * P.x (.inr i) (𝓑.D (𝓑.s b))) ∈ z.A := fun a =>
    z.A.sum_mem fun b _ => z.A.mul_mem (hdc a b) (abelianHeightsDef_556 b).2
  have h_step_hyp_54024 : ∀ a, z.val (∑ b, matrixDef_28 P j a b * P.x (.inr i) (𝓑.D (𝓑.s b))) =
      ∑ b, z.val (matrixDef_28 P j a b) * z.val (P.x (.inr i) (𝓑.D (𝓑.s b))) := fun a => by
    rw [sum_mem_lem_4 z _ _ (fun b _ => z.A.mul_mem (hdc a b) (abelianHeightsDef_556 b).2)]
    exact Finset.sum_congr rfl fun b _ => artin_galois_mem_lem_24 z (hdc a b) (abelianHeightsDef_556 b).2
  have h_eq_hyp_3444 := deriv_eq_of_mvpoly_poly_lem_192 P j a₀ a₁ hi h_le_hyp_2316 h_coeff_eq_zero_hyp_8 h_eq_hyp_4324 h_eq_hyp_1652
  rw [sum_eq_lem_836 P j hi, sum_eq_lem_836 P j hi] at h_eq_hyp_3444
  set W : P.L := combinatoricsGraphDef_376 P j a₀ i * (∑ b, matrixDef_28 P j a₁ b * P.x (.inr i) (𝓑.D (𝓑.s b))) -
    combinatoricsGraphDef_376 P j a₁ i * (∑ b, matrixDef_28 P j a₀ b * P.x (.inr i) (𝓑.D (𝓑.s b))) with h_eq_hyp_5796
  have coreArithmeticDef_1512 : W ∈ z.A := z.A.sub_mem (z.A.mul_mem d0 (h_step_hyp_6142 a₁)) (z.A.mul_mem d1 (h_step_hyp_6142 a₀))
  have h_step_hyp_8462 : z.val W = (∑ b, z.val (matrixDef_28 P j a₀ b) * z.val (suppCoeffDef P (.inr i) b)) *
        (∑ b, z.val (matrixDef_28 P j a₁ b) * z.val (P.x (.inr i) (𝓑.D (𝓑.s b)))) -
      (∑ b, z.val (matrixDef_28 P j a₁ b) * z.val (suppCoeffDef P (.inr i) b)) *
        (∑ b, z.val (matrixDef_28 P j a₀ b) * z.val (P.x (.inr i) (𝓑.D (𝓑.s b)))) := by
    rw [h_eq_hyp_5796, artin_galois_mem_lem_14 z (z.A.mul_mem d0 (h_step_hyp_6142 a₁)) (z.A.mul_mem d1 (h_step_hyp_6142 a₀)),
      artin_galois_mem_lem_24 z d0 (h_step_hyp_6142 a₁), artin_galois_mem_lem_24 z d1 (h_step_hyp_6142 a₀), h_step_hyp_25738, h_step_hyp_25738, h_step_hyp_54024, h_step_hyp_54024]
  have hsl' : MatrixLinearNs108 P j o a₀ a₁ i = combinatoricsGraphDef_376 P j a₀ o * (combinatoricsGraphDef_376 P j a₁ o)⁻¹ * W *
      (combinatoricsGraphDef_376 P j a₀ i)⁻¹ ^ 3 := by
    rw [h_eq_hyp_3444]
    simp only [div_eq_mul_inv, inv_pow]
  rw [hsl', artin_galois_mem_lem_24 z (z.A.mul_mem (z.A.mul_mem e0 h_step_hyp_50370) coreArithmeticDef_1512) (z.A.pow_mem h_finrank_le_hyp_128 3),
    artin_galois_mem_lem_24 z (z.A.mul_mem e0 h_step_hyp_50370) coreArithmeticDef_1512, artin_galois_mem_lem_24 z e0 h_step_hyp_50370, abs_ne_zero_lem z e1 h_step_hyp_50370, artin_galois_eq_zero_lem_8 z h_finrank_le_hyp_128,
    abs_ne_zero_lem z d0 h_finrank_le_hyp_128, h_step_hyp_8462]
  simp only [div_eq_mul_inv, inv_pow]

end Corollaries.Curves.WittSubspaceNs952
