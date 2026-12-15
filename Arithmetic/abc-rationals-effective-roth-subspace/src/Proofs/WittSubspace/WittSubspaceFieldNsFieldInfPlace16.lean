import Proofs.PolynomialRings.WittSubspaceFieldNsFieldPolynomialRingsLe

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696.WittSubspaceFieldNs
open Arithmetic2 Arithmetic2.Roth Arithmetic2.Roth.Subspace2
open _root_.NumberField Arithmetic2 MvPolynomial PolynomialRingsFieldNs WittSubspaceNs696.PolynomialRingsFieldNs

section Field
variable {F : Type} [Field F] [NumberField F]

def infPlaceDef_16 {d q : ℕ} (num : InfinitePlace F → Fin d) (h_eq_hyp_2504 : InfinitePlace F → Fin q)
    (ρ : Fin d) : Fin q :=
  h_eq_hyp_2504 (Function.invFun num ρ)

open Classical in
def infPlaceDef_50 {d N : ℕ} (num : InfinitePlace F → Fin d) (c : InfinitePlace F → Fin N → ℝ)
    (ρ : Fin d) (i : Fin N) :
    ℝ :=
  if ρ ∈ Set.range num then c (Function.invFun num ρ) i else 0

theorem witt_subspace_eq_of_inf_place_inj_lem_4 {d q : ℕ} {num : InfinitePlace F → Fin d}
    (hnum : Function.Injective num)
    (h_eq_hyp_2504 : InfinitePlace F → Fin q) (w : InfinitePlace F) : infPlaceDef_16 num h_eq_hyp_2504 (num w) = h_eq_hyp_2504 w := by
  unfold infPlaceDef_16
  rw [Function.leftInverse_invFun hnum w]

theorem witt_subspace_eq_of_inf_place_inj_lem_8 {d N : ℕ} {num : InfinitePlace F → Fin d} (hnum : Function.Injective num)
    (c : InfinitePlace F → Fin N → ℝ) (w : InfinitePlace F) (i : Fin N) : infPlaceDef_50 num c (num w) i =
        c w i := by
  unfold infPlaceDef_50
  rw [if_pos ⟨w, rfl⟩, Function.leftInverse_invFun hnum w]

theorem witt_subspace_eq_zero_of_inf_place_lem_10 {d N : ℕ} {num : InfinitePlace F → Fin d}
    (c : InfinitePlace F → Fin N → ℝ) {ρ : Fin d}
    (hρ : ρ ∉ Set.range num) (i : Fin N) : infPlaceDef_50 num c ρ i = 0 := by
  unfold infPlaceDef_50
  rw [if_neg hρ]

theorem witt_subspace_le_of_inf_place_lem_24 {d N : ℕ} (num : InfinitePlace F → Fin d) {c : InfinitePlace F → Fin N → ℝ}
    (hc1 : ∀ w i, c w i ≤ 1) (norm_le_lem_26 : ∀ w i, -(2 * (d : ℝ) * N) ≤ c w i) (ρ : Fin d) (i : Fin N) :
    -(2 * d * N : ℝ) ≤ infPlaceDef_50 num c ρ i ∧ infPlaceDef_50 num c ρ i ≤ 1 := by
  unfold infPlaceDef_50
  split_ifs
  · exact ⟨norm_le_lem_26 _ _, hc1 _ _⟩
  · exact ⟨neg_nonpos.2 (by positivity), zero_le_one⟩

def absSumMatrixDef {N q d t : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (val_fld_3768 : Fin d → Fin q)
    (y : Fin (N - 1) → Fin N → 𝓞 F) (ε : Fin d → 𝓞 F) (θ : 𝓞 F) (sumDef_606 : Fin q × Fin N → 𝓞 F)
    (y' : Fin q × Fin N × Fin (N - 1) → 𝓞 F) (A : Fin q → 𝓞 F)
    (a cc gg s₀ t₀ : 𝓞 F) : MatrixLinearNs966 N q d → 𝓞 F
  | .inl (b, i) => y b i
  | .inr (.inl ρ) => ε ρ
  | .inr (.inr (.inl (ρ, i, b))) => ε ρ * ∑ j, B (val_fld_3768 ρ) i j * y b j
  | .inr (.inr (.inr (.inl ρ))) => ε ρ * θ
  | .inr (.inr (.inr (.inr (.inl g)))) => sumDef_606 g
  | .inr (.inr (.inr (.inr (.inr (.inl x))))) => y' x
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl g)))))) => A g
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr k)))))) =>
    ![θ, (∑ ρ, ε ρ) ^ coreArithmeticDef_430 N q d t * θ, (∑ ρ, ε ρ) ^ coreArithmeticDef_430 N q d t * θ * ∏ g, sumDef_606 g ^ coreArithmeticDef_2922 N q t,
      a, cc, gg, s₀, t₀] k

theorem witt_subspace_eq_lem_3104 {N q d : ℕ} (z : MatrixLinearNs966 N q d → 𝓞 F) (j : Fin N) :
    eval z (mvpolyPolyMatrixDef_156 (𝓞 F) j) = mvpolyPolyDef_418 (fun b i => z (MatrixLinearNs966.y b i)) j := by
  unfold mvpolyPolyMatrixDef_156 mvpolyPolyDef_418
  rw [map_mul, map_pow, map_neg, map_one, RingHom.map_det]
  congr 2
  ext b i
  simp [RingHom.mapMatrix_apply]

theorem witt_subspace_prop_of_matrix_sum_lem_6 {N q d t : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F))
    (val_fld_3768 : Fin d → Fin q)
    (y : Fin (N - 1) → Fin N → 𝓞 F) (ε : Fin d → 𝓞 F) (θ : 𝓞 F) (sumDef_606 : Fin q × Fin N → 𝓞 F)
    (y' : Fin q × Fin N × Fin (N - 1) → 𝓞 F) (A : Fin q → 𝓞 F)
    (a cc gg s₀ t₀ : 𝓞 F) (M M₀ : ℤ) (combinatoricsGraphDef_306 : ℕ) (j₁ j₂ : Fin N)
    (hy' : ∀ g i b, (M : 𝓞 F) ^ prod_eq_lem_196 N q t * ∑ j, B g i j * y b j =
        sumDef_606 (g, i) ^ prod_eq_lem_196 N q t * y' (g, i, b))
    (hA : ∑ g, A g * ∏ g' ∈ Finset.univ.erase g, ∏ i, sumDef_606 (g', i) ^ coreArithmeticDef_2922 N q t = (M : 𝓞 F) ^ coreArithmeticDef_1526 N q t)
    (h₁ : (M₀ : 𝓞 F) * mvpolyPolyDef_418 y j₁ = gg * a) (h₂ : (M₀ : 𝓞 F) * (mvpolyPolyDef_418 y j₂ + (combinatoricsGraphDef_306 : 𝓞 F) * mvpolyPolyDef_418 y j₁) =
        gg * cc)
    (hb : s₀ * a + t₀ * cc = (M₀ : 𝓞 F)) (x : MatrixLinearStruct120 N q d) :
    eval (absSumMatrixDef (t := t) B val_fld_3768 y ε θ sumDef_606 y' A a cc gg s₀ t₀)
        (mvpolyPolyMatrixDef_64 N q d t (𝓞 F) B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ x) = 0 := by
  rcases x with ⟨ρ, i, b⟩ | ρ | k | ⟨g, i, b⟩ | k
  · simp [mvpolyPolyMatrixDef_64, mvpolyPolyAbsDef_72, monoDef_8, absSumMatrixDef]
  · simp [mvpolyPolyMatrixDef_64, mvpolyPolyAbsDef_72, absSumMatrixDef]
  · fin_cases k
    · simp [mvpolyPolyMatrixDef_64, mvpolyPolyAbsDef_72, absSumMatrixDef]
    · simp [mvpolyPolyMatrixDef_64, mvpolyPolyAbsDef_72, absSumMatrixDef, mvpolyPolyProdDef_20, Fintype.prod_prod_type]
  · simp only [mvpolyPolyMatrixDef_64, mvpolyPolyAbsDef_72, monoDef_8, map_sub, map_mul, map_pow, map_sum, eval_C, eval_X, absSumMatrixDef]
    exact sub_eq_zero.2 (hy' g i b)
  · fin_cases k
    · simp only [mvpolyPolyMatrixDef_64, mvpolyPolyAbsDef_72, mvpolyPolyMatrixDef_38, mvpolyPolyProdDef_20, Fin.zero_eta, Matrix.cons_val_zero, map_sub, map_mul,
          map_pow, map_sum,
        map_prod, eval_C, eval_X, absSumMatrixDef]
      exact sub_eq_zero.2 hA
    · simp [mvpolyPolyMatrixDef_64, mvpolyPolyAbsDef_72, absSumMatrixDef, witt_subspace_eq_lem_3104, h₁]
    · simp [mvpolyPolyMatrixDef_64, mvpolyPolyAbsDef_72, absSumMatrixDef, witt_subspace_eq_lem_3104, h₂]
    · simp [mvpolyPolyMatrixDef_64, mvpolyPolyAbsDef_72, absSumMatrixDef, hb]

end Field

theorem witt_subspace_le_lem_934 (N q d t : ℕ) :
    0 ≤ 1 / (2 * (coreArithmeticDef_430 N q d t : ℝ)) ∧ 1 / (2 * (coreArithmeticDef_430 N q d t : ℝ)) ≤ 1 ∧
      1 / (2 * (coreArithmeticDef_430 N q d t : ℝ)) * coreArithmeticDef_430 N q d t ≤ 1 := by
  rcases Nat.eq_zero_or_pos (coreArithmeticDef_430 N q d t) with h | h
  · simp [h]
  · have he : (1 : ℝ) ≤ coreArithmeticDef_430 N q d t := by exact_mod_cast h
    refine ⟨by positivity, ?_, ?_⟩
    · rw [div_le_one (by positivity)]
      linarith
    · rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
      linarith

theorem witt_subspace_le_lem_380 {N q d t : ℕ} (hd : 1 ≤ d) : N * kappa8 N q ≤ kappa11 N q d t := by
  have h0 : N ≤ N ^ 2 := Nat.le_self_pow (by norm_num) N
  have h1 : N ≤ 2 * d * N ^ 2 := by nlinarith
  calc N * kappa8 N q ≤ 2 * d * N ^ 2 * kappa8 N q := Nat.mul_le_mul_right _ h1
    _ ≤ 2 * d * N ^ 2 * (kappa9 N q t + kappa8 N q) := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    _ ≤ kappa11 N q d t := Nat.le_succ _

theorem witt_subspace_le_lem_274 (N q d t : ℕ) : 2 * d * N ^ 2 * kappa9 N q t ≤ kappa11 N q d t :=
  le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) (Nat.le_succ _)

theorem witt_subspace_le_lem_1194 {N q d t : ℕ} : 2 * d * N ≤ kappa11 N q d t := by
  have hs : 1 ≤ kappa9 N q t + kappa8 N q := by unfold kappa8; omega
  have h1 : N ≤ N ^ 2 * (kappa9 N q t + kappa8 N q) := by
    rcases Nat.eq_zero_or_pos N with h | h
    · simp [h]
    · nlinarith
  calc 2 * d * N ≤ 2 * d * (N ^ 2 * (kappa9 N q t + kappa8 N q)) := Nat.mul_le_mul_left _ h1
    _ = 2 * d * N ^ 2 * (kappa9 N q t + kappa8 N q) := by ring
    _ ≤ kappa11 N q d t := Nat.le_succ _

theorem witt_subspace_le_lem_884 {N q d t : ℕ} (hN : 1 ≤ N) : 8 * d * N + 8 ≤ coreArithmeticDef_2932 N q d t := by
  have hA : 2 * d * N ≤ kappa11 N q d t := witt_subspace_le_lem_1194
  unfold coreArithmeticDef_2932
  nlinarith [Nat.zero_le (kappa11 N q d t * coreArithmeticDef_430 N q d t),
    Nat.zero_le (coreArithmeticDef_1526 N q t * coreArithmeticDef_166 N q t * (8 * d * N + 8))]

theorem witt_subspace_le_lem_810 {N q t : ℕ} (hN : 1 ≤ N) : N * N + kappa6 N q + N * prod_eq_lem_196 N q t ≤
    coreArithmeticDef_1526 N q t := by
  have hs : kappa6 N q + 4 ≤ kappa8 N q := by unfold kappa8; omega
  have hr : 0 < prod_eq_lem_196 N q t := by unfold prod_eq_lem_196; positivity
  have hs1 : 0 < kappa8 N q := by omega
  have hNN : 0 < N * N := Nat.mul_pos hN hN
  have e1 : N * N ≤ N * N * (kappa8 N q * prod_eq_lem_196 N q t) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hs1 hr)
  have e2 : kappa6 N q ≤ N * N * (kappa8 N q * prod_eq_lem_196 N q t) :=
    le_trans (by omega : kappa6 N q ≤ kappa8 N q) (le_trans (Nat.le_mul_of_pos_right _ hr)
      (Nat.le_mul_of_pos_left _ hNN))
  have matrix_linear_eq_lem_9940 : N * prod_eq_lem_196 N q t ≤ N * N * (kappa8 N q * prod_eq_lem_196 N q t) :=
    calc N * prod_eq_lem_196 N q t ≤ N * prod_eq_lem_196 N q t * (N * kappa8 N q) :=
          Nat.le_mul_of_pos_right _ (Nat.mul_pos hN hs1)
      _ = N * N * (kappa8 N q * prod_eq_lem_196 N q t) := by ring
  unfold coreArithmeticDef_1526 kappa9
  calc N * N + kappa6 N q + N * prod_eq_lem_196 N q t ≤ 3 * (N * N * (kappa8 N q * prod_eq_lem_196 N q t)) := by omega
    _ ≤ (16 * (t + 1)) * (N * N * (kappa8 N q * prod_eq_lem_196 N q t)) := Nat.mul_le_mul_right _          (by omega)
    _ = 16 * N * kappa8 N q * (t + 1) * N * prod_eq_lem_196 N q t := by ring

theorem witt_subspace_le_lem_696 (artinGaloisDef_324 cN mvpoly_poly_eq_lem_1628 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) {N q d t u : ℕ} (hN : 1 ≤ N)
    {L hh x₀ x₁ : ℝ}
    (h_step_hyp_26740 : 1 ≤ hh) (hL : L ≤ hh - 1) (h₀ : x₀ ≤ cN N q d t u * hh) (h₁ : x₁ ≤ mvpoly_poly_eq_lem_1628 N q d t u * hh) :
    1 + (N : ℝ) * N + ((coreArithmeticDef_430 N q d t + 1 : ℕ) : ℝ) * d +
        (((kappa6 N q : ℕ) : ℝ) * 1 + (N : ℝ) * prod_eq_lem_196 N q t) + L +
      ((prod_eq_lem_196 N q t + coreArithmeticDef_1526 N q t : ℕ) : ℝ) * x₀ + x₁ ≤ wittSubspaceDef_808 artinGaloisDef_324 cN mvpoly_poly_eq_lem_1628 N q d t u * hh := by
  have hg := witt_subspace_le_lem_810 (q := q) (t := t) hN
  have log_height_abs_le_lem : N * N + (coreArithmeticDef_430 N q d t + 1) * d + kappa6 N q + N * prod_eq_lem_196 N q t + 1 +
      (prod_eq_lem_196 N q t + coreArithmeticDef_1526 N q t) * cN N q d t u + mvpoly_poly_eq_lem_1628 N q d t u ≤ wittSubspaceDef_808 artinGaloisDef_324 cN mvpoly_poly_eq_lem_1628 N q d t u := by
    unfold wittSubspaceDef_808
    nlinarith [Nat.zero_le (coreArithmeticDef_430 N q d t * d * cN N q d t u), Nat.zero_le (d * cN N q d t u),
      Nat.zero_le ((coreArithmeticDef_1526 N q t + prod_eq_lem_196 N q t + coreArithmeticDef_430 N q d t * d + d) * mvpoly_poly_eq_lem_1628 N q d t u),
      Nat.zero_le ((coreArithmeticDef_1526 N q t + prod_eq_lem_196 N q t + coreArithmeticDef_430 N q d t * d + d + 4) * artinGaloisDef_324 N q d t u)]
  have h_le_hyp_8752 : ((N * N + (coreArithmeticDef_430 N q d t + 1) * d + kappa6 N q + N * prod_eq_lem_196 N q t + 1 +
      (prod_eq_lem_196 N q t + coreArithmeticDef_1526 N q t) * cN N q d t u + mvpoly_poly_eq_lem_1628 N q d t u : ℕ) : ℝ) ≤
               wittSubspaceDef_808 artinGaloisDef_324 cN mvpoly_poly_eq_lem_1628 N q d t u := by
    exact_mod_cast log_height_abs_le_lem
  push_cast at h_le_hyp_8752 ⊢
  have hC : (0 : ℝ) ≤ (N : ℝ) * N + ((coreArithmeticDef_430 N q d t : ℝ) + 1) * d + kappa6 N q + N * prod_eq_lem_196 N q t := by
    positivity
  have linear_recurrence_eq_lem_486 := le_mul_of_one_le_right hC h_step_hyp_26740
  have linear_recurrence_eq_lem_500 := mul_le_mul_of_nonneg_left h₀ (by positivity : (0 : ℝ) ≤ (prod_eq_lem_196 N q t : ℝ) + coreArithmeticDef_1526 N q t)
  have linear_recurrence_eq_lem_320 := mul_le_mul_of_nonneg_right h_le_hyp_8752 (by linarith : (0 : ℝ) ≤ hh)
  nlinarith

theorem exp_le_lem_530 (N : ℕ) : (N.factorial : ℝ) ≤ Real.exp ((N : ℝ) * N) := by
  have hNe : (N : ℝ) ≤ Real.exp N := by linarith [Real.add_one_le_exp (N : ℝ)]
  calc (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
    _ ≤ Real.exp N ^ N := pow_le_pow_left₀ (Nat.cast_nonneg _) hNe N
    _ = Real.exp ((N : ℝ) * N) := (Real.exp_nat_mul _ N).symm

theorem witt_subspace_le_lem_384 {N q d t : ℕ} (hN : 2 ≤ N) (core_arithmetic_eq_lem_3242 : 1 ≤ d) {c' : Fin d → Fin N → ℝ}
    (hc : ∀ ρ i, -(2 * d * N : ℝ) ≤ c' ρ i ∧ c' ρ i ≤ 1) {h' : ℝ} (h0 : 0 ≤ h') (hle : h' ≤ N)
    {IsPolynomialRingsNeZeroPred10 : ℝ} (h_le_hyp_11796 : (N : ℝ) ≤ IsPolynomialRingsNeZeroPred10) (h_step_hyp_11562 : (kappa11 N q d t : ℝ) ≤ IsPolynomialRingsNeZeroPred10) (heR : (coreArithmeticDef_430 N q d t : ℝ) ≤ IsPolynomialRingsNeZeroPred10)
    (h_step_hyp_28538 : (coreArithmeticDef_2932 N q d t : ℝ) ≤ IsPolynomialRingsNeZeroPred10) (h_le_hyp_12960 : 10 ≤ IsPolynomialRingsNeZeroPred10) (l : MatrixLinearNs966 N q d) :
    absSumDef_10 N q d t c' h' l ≤ 5 * IsPolynomialRingsNeZeroPred10 ^ 2 := by
  have h_ne_zero_hyp_1368 : (0 : ℝ) ≤ kappa11 N q d t := Nat.cast_nonneg _
  have he0 : (0 : ℝ) ≤ coreArithmeticDef_430 N q d t := Nat.cast_nonneg _
  obtain ⟨t0, t1, t2⟩ := witt_subspace_le_lem_934 N q d t
  have h_finrank_le_hyp_132 : (1 : ℝ) ≤ d := by exact_mod_cast core_arithmetic_eq_lem_3242
  have hq4 : 1 / (4 * (d : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have polynomial_rings_eq_lem_1442 : 0 ≤ 1 / (4 * (d : ℝ)) := by positivity
  have h_step_hyp_12108 : (kappa11 N q d t : ℝ) * coreArithmeticDef_430 N q d t ≤ IsPolynomialRingsNeZeroPred10 ^ 2 := by
    rw [sq]; exact mul_le_mul h_step_hyp_11562 heR he0 (by linarith)
  have h_le_hyp_6334 : IsPolynomialRingsNeZeroPred10 ≤ IsPolynomialRingsNeZeroPred10 ^ 2 := by nlinarith
  have hcc : (1 + 1 / (4 * (d : ℝ))) * h' ≤ 2 * N := by nlinarith
  rcases l with ⟨b, i⟩ | ρ | ⟨ρ, i, b⟩ | ρ | g | x | g | k
  · show (2 : ℝ) ≤ _
    nlinarith
  · show 2 * (kappa11 N q d t : ℝ) + 1 / (2 * coreArithmeticDef_430 N q d t) ≤ _
    nlinarith
  · show 2 * (kappa11 N q d t : ℝ) + c' ρ i + 1 / (2 * coreArithmeticDef_430 N q d t) ≤ _
    nlinarith [(hc ρ i).2]
  · show 3 * (kappa11 N q d t : ℝ) - (kappa9 N q t * ∑ i, c' ρ i + N * kappa8 N q) + 1 / (2 * coreArithmeticDef_430 N q d t) ≤ _
    have hs : -((N : ℝ) * (2 * d * N)) ≤ ∑ i, c' ρ i := by
      have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => (hc ρ i).1)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      linarith
    have hl : (0 : ℝ) ≤ kappa9 N q t := Nat.cast_nonneg _
    have h_step_hyp_25724 : ((2 * d * N ^ 2 * kappa9 N q t : ℕ) : ℝ) ≤ kappa11 N q d t := by
      exact_mod_cast witt_subspace_le_lem_274 N q d t
    push_cast at h_step_hyp_25724
    have linear_recurrence_eq_lem_486 := mul_le_mul_of_nonneg_left hs hl
    have h_supp_mem_hyp_60 : (0 : ℝ) ≤ (N : ℝ) * kappa8 N q := by positivity
    nlinarith
  · show (coreArithmeticDef_2932 N q d t : ℝ) ≤ _
    nlinarith
  · show (coreArithmeticDef_2932 N q d t : ℝ) ≤ _
    nlinarith
  · show (coreArithmeticDef_2932 N q d t : ℝ) ≤ _
    nlinarith
  · fin_cases k
    · show 2 * (kappa11 N q d t : ℝ) ≤ _
      nlinarith
    · show (2 * (kappa11 N q d t : ℝ) + 1 / (2 * coreArithmeticDef_430 N q d t)) * coreArithmeticDef_430 N q d t + 2 * kappa11 N q d t ≤ _
      nlinarith
    · show (coreArithmeticDef_2932 N q d t : ℝ) ≤ _
      nlinarith
    · show (1 + 1 / (4 * (d : ℝ))) * h' ≤ _
      nlinarith
    · show (1 + 1 / (4 * (d : ℝ))) * h' ≤ _
      nlinarith
    · show (N : ℝ) ≤ _
      nlinarith
    · show (coreArithmeticDef_2932 N q d t : ℝ) ≤ _
      nlinarith
    · show (coreArithmeticDef_2932 N q d t : ℝ) ≤ _
      nlinarith

theorem witt_subspace_le_lem_156 {N q d t u : ℕ} (hN : 2 ≤ N) (core_arithmetic_eq_lem_3242 : 1 ≤ d) {c' : Fin d → Fin N → ℝ}
    (hc : ∀ ρ i, -(2 * d * N : ℝ) ≤ c' ρ i ∧ c' ρ i ≤ 1) {h' : ℝ} (h0 : 0 ≤ h') (hle : h' ≤ N)
    (l : MatrixLinearNs966 N q d) : absSumDef_10 N q d t c' h' l ≤ polynomialRingsDef_92 N q d t u := by
  obtain ⟨hNB, -, -, hAB, heB, hwB, h_step_hyp_48100⟩ := polynomial_rings_le_lem_664 N q d t u
  have val_fld_2436 : 5 * polynomialRingsDef_98 N q d t u ^ 2 ≤ 20 * polynomialRingsDef_98 N q d t u ^ 4 := by
    have : polynomialRingsDef_98 N q d t u ^ 2 ≤ polynomialRingsDef_98 N q d t u ^ 4 :=
        Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have h_le_hyp_14672 : 5 * (polynomialRingsDef_98 N q d t u : ℝ) ^ 2 ≤ polynomialRingsDef_92 N q d t u := by
    exact_mod_cast val_fld_2436.trans (polynomial_rings_le_lem_480 N q d t u)
  exact (witt_subspace_le_lem_384 hN core_arithmetic_eq_lem_3242 hc h0 hle (by exact_mod_cast hNB) (by exact_mod_cast hAB)
      (by exact_mod_cast heB)
    (by exact_mod_cast hwB) (by exact_mod_cast h_step_hyp_48100) l).trans h_le_hyp_14672

theorem witt_subspace_le_lem_1226 {N q d A e B : ℕ} (hN : N ≤ B) (hq : q ≤ B) (hd : d ≤ B) (hA : A ≤ B)
    (he : e ≤ B)
    (h_step_hyp_48100 : 10 ≤ B) : d * (2 * A * e + 1 + 2 * A) + 3 * d * N + 2 + q * d * (N * N + N) ≤
        20 * B ^ 4 := by
  have hB1 : 1 ≤ B := by omega
  have hb2 : B ≤ B * B := Nat.le_mul_of_pos_right _ hB1
  have h_mem_hyp_4052 : B * B ≤ B * B * B := Nat.le_mul_of_pos_right _ hB1
  have h_step_hyp_38566 : B * B * B ≤ B * B * B * B := Nat.le_mul_of_pos_right _ hB1
  calc d * (2 * A * e + 1 + 2 * A) + 3 * d * N + 2 + q * d * (N * N + N)
      ≤ B * (2 * B * B + 1 + 2 * B) + 3 * B * B + 2 + B * B * (B * B + B) := by gcongr
    _ ≤ 20 * B ^ 4 := by nlinarith

theorem witt_subspace_le_lem_764 (N q d t u : ℕ) :
    d * (2 * kappa11 N q d t * coreArithmeticDef_430 N q d t + 1 + 2 * kappa11 N q d t) + 3 * d * N + 2 + q * d * (N * N + N) ≤
      polynomialRingsDef_92 N q d t u := by
  obtain ⟨hN, hq, hd, hA, he, -, h_step_hyp_48100⟩ := polynomial_rings_le_lem_664 N q d t u
  exact (witt_subspace_le_lem_1226 hN hq hd hA he h_step_hyp_48100).trans (polynomial_rings_le_lem_480 N q d t u)

section Field
variable {F : Type} [Field F] [NumberField F]

theorem prod_le_lem_108 {N q d t : ℕ} (hN : 1 ≤ N) {J : ℝ} (matrix_eq_zero_lem_168 : 0 ≤ J) {ψ : 𝓞 F}
    {sumDef_606 : Fin q × Fin N → 𝓞 F}
    (hψ : WittSubspaceNs70.logHeightFinrankDef_2 ψ ≤ ((2 * kappa11 N q d t + 1 / (2 * coreArithmeticDef_430 N q d t)) * coreArithmeticDef_430 N q d t + 2 * kappa11 N q d t) * J)
    (hu : ∀ g, WittSubspaceNs70.logHeightFinrankDef_2 (sumDef_606 g) ≤ (8 * d * N + 8) * J) :
    WittSubspaceNs70.logHeightFinrankDef_2 (ψ * ∏ g, sumDef_606 g ^ coreArithmeticDef_2922 N q t) ≤ (coreArithmeticDef_2932 N q d t : ℝ) * J := by
  have hsum : ∑ g, WittSubspaceNs70.logHeightFinrankDef_2 (sumDef_606 g ^ coreArithmeticDef_2922 N q t) ≤
      (coreArithmeticDef_166 N q t : ℝ) * coreArithmeticDef_1526 N q t * ((8 * d * N + 8) * J) := by
    calc ∑ g, WittSubspaceNs70.logHeightFinrankDef_2 (sumDef_606 g ^ coreArithmeticDef_2922 N q t)
        ≤ ∑ _g : Fin q × Fin N, (coreArithmeticDef_1526 N q t : ℝ) * ((8 * d * N + 8) * J) :=
          Finset.sum_le_sum fun g _ => (abs_le_lem_486 _ _).trans
              (mul_le_mul (by exact_mod_cast abs_le_lem_216 q t hN)
            (hu g) (WittSubspaceNs696.PolynomialRingsFieldNs.log_height_ne_zero_lem_4 _) (Nat.cast_nonneg _))
      _ = (coreArithmeticDef_166 N q t : ℝ) * coreArithmeticDef_1526 N q t * ((8 * d * N + 8) * J) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          simp only [Fintype.card_prod, Fintype.card_fin, coreArithmeticDef_166]
          push_cast
          ring
  have hle := (polynomial_rings_le_lem_316 ψ _).trans (add_le_add hψ ((abs_sum_prod_le_lem_4 _ _).trans hsum))
  obtain ⟨-, -, t2⟩ := witt_subspace_le_lem_934 N q d t
  have hw : ((2 * kappa11 N q d t + 1 / (2 * coreArithmeticDef_430 N q d t)) * coreArithmeticDef_430 N q d t + 2 * kappa11 N q d t : ℝ) +
      (coreArithmeticDef_166 N q t : ℝ) * coreArithmeticDef_1526 N q t * (8 * d * N + 8) ≤ coreArithmeticDef_2932 N q d t := by
    unfold coreArithmeticDef_2932
    push_cast
    have h_ne_zero_hyp_1368 : (0 : ℝ) ≤ kappa11 N q d t := Nat.cast_nonneg _
    have he0 : (0 : ℝ) ≤ coreArithmeticDef_430 N q d t := Nat.cast_nonneg _
    have h_step_hyp_12108 : (0 : ℝ) ≤ kappa11 N q d t * coreArithmeticDef_430 N q d t := mul_nonneg h_ne_zero_hyp_1368 he0
    have val_fld_4070 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    nlinarith
  calc WittSubspaceNs70.logHeightFinrankDef_2 (ψ * ∏ g, sumDef_606 g ^ coreArithmeticDef_2922 N q t)
      ≤ ((2 * kappa11 N q d t + 1 / (2 * coreArithmeticDef_430 N q d t)) * coreArithmeticDef_430 N q d t + 2 * kappa11 N q d t) * J +
        (coreArithmeticDef_166 N q t : ℝ) * coreArithmeticDef_1526 N q t * ((8 * d * N + 8) * J) := hle
    _ = (((2 * kappa11 N q d t + 1 / (2 * coreArithmeticDef_430 N q d t)) * coreArithmeticDef_430 N q d t + 2 * kappa11 N q d t : ℝ) +
        (coreArithmeticDef_166 N q t : ℝ) * coreArithmeticDef_1526 N q t * (8 * d * N + 8)) * J := by ring
    _ ≤ (coreArithmeticDef_2932 N q d t : ℝ) * J := mul_le_mul_of_nonneg_right hw matrix_eq_zero_lem_168

theorem witt_subspace_prop_of_inf_place_fin_place_lem_24 {N q d t u : ℕ} (hN : 2 ≤ N) (core_arithmetic_eq_lem_3242 : 1 ≤ d)
    {B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)} {h_eq_hyp_2504 : InfinitePlace F → Fin q}
    {y : Fin (N - 1) → Fin N → 𝓞 F}
    {c : InfinitePlace F → Fin N → ℝ} {J : ℝ} {num : InfinitePlace F → Fin d} {ε : Fin d → 𝓞 F}
    {θ : 𝓞 F}
    (matrix_eq_zero_lem_168 : 0 ≤ J) (hI : InfPlaceMatrixStruct2 N q d t B h_eq_hyp_2504 y c J num ε θ)
    {T : Finset (FinitePlace F)} {a : FinitePlace F → Fin N → ℕ} {o : ℝ} {sumDef_606 : Fin q × Fin N → 𝓞 F}
    {y' : Fin q × Fin N × Fin (N - 1) → 𝓞 F} {A : Fin q → 𝓞 F} {M : ℤ}
    (hF : FinPlaceMatrixStruct N q d t B T a y o J sumDef_606 y' A M)
    {o' : ℝ} {j₁ j₂ : Fin N} {combinatoricsGraphDef_306 : ℕ} {M₀ : ℤ} {a' cc gg s₀ t₀ : 𝓞 F} {h' : ℝ}
    (hP : WittSubspaceStruct46 N q d t u y o' J j₁ j₂ combinatoricsGraphDef_306 M₀ a' cc gg s₀ t₀ h') (l : MatrixLinearNs966 N q d) :
    WittSubspaceNs70.logHeightFinrankDef_2 (absSumMatrixDef (t := t) B (infPlaceDef_16 num h_eq_hyp_2504) y ε θ sumDef_606 y' A a' cc gg s₀ t₀ l) ≤
      absSumDef_10 N q d t (infPlaceDef_50 num c) h' l * J := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h_step_hyp_35968 : ((8 * d * N + 8 : ℕ) : ℝ) ≤ coreArithmeticDef_2932 N q d t := by
    exact_mod_cast witt_subspace_le_lem_884 (q := q) (t := t) (by omega)
  push_cast at h_step_hyp_35968
  rcases l with ⟨b, i⟩ | ρ | ⟨ρ, i, b⟩ | ρ | g | x | g | k
  · show WittSubspaceNs70.logHeightFinrankDef_2 (y b i) ≤ 2 * J
    have h_dvd_hyp_98 : 1 / (8 * (N : ℝ)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    nlinarith [hI.prop_fld_1130 b i]
  · exact hI.prop_fld_934 ρ
  · show WittSubspaceNs70.logHeightFinrankDef_2 (ε ρ * ∑ j, B (infPlaceDef_16 num h_eq_hyp_2504 ρ) i j * y b j) ≤
      (2 * kappa11 N q d t + infPlaceDef_50 num c ρ i + 1 / (2 * coreArithmeticDef_430 N q d t)) * J
    by_cases hρ : ρ ∈ Set.range num
    · obtain ⟨w, rfl⟩ := hρ
      rw [witt_subspace_eq_of_inf_place_inj_lem_4 hI.inj, witt_subspace_eq_of_inf_place_inj_lem_8 hI.inj]
      exact hI.prop_fld_1220 w i b
    · rw [hI.zero ρ hρ, zero_mul, log_height_eq_zero_lem_14, witt_subspace_eq_zero_of_inf_place_lem_10 c hρ, add_zero]
      exact mul_nonneg (by positivity) matrix_eq_zero_lem_168
  · show WittSubspaceNs70.logHeightFinrankDef_2 (ε ρ * θ) ≤
      (3 * kappa11 N q d t - (kappa9 N q t * ∑ i, infPlaceDef_50 num c ρ i + N * kappa8 N q) +
          1 / (2 * coreArithmeticDef_430 N q d t)) * J
    by_cases hρ : ρ ∈ Set.range num
    · obtain ⟨w, rfl⟩ := hρ
      simp only [witt_subspace_eq_of_inf_place_inj_lem_8 hI.inj]
      exact hI.prop_fld_1624 w
    · rw [hI.zero ρ hρ, zero_mul, log_height_eq_zero_lem_14]
      simp only [witt_subspace_eq_zero_of_inf_place_lem_10 c hρ, Finset.sum_const_zero, mul_zero, zero_add]
      have hA : ((N * kappa8 N q : ℕ) : ℝ) ≤ kappa11 N q d t := by
        exact_mod_cast witt_subspace_le_lem_380 (t := t) core_arithmetic_eq_lem_3242
      push_cast at hA
      have t0 := (witt_subspace_le_lem_934 N q d t).1
      have h_ne_zero_hyp_1368 : (0 : ℝ) ≤ kappa11 N q d t := Nat.cast_nonneg _
      exact mul_nonneg (by nlinarith) matrix_eq_zero_lem_168
  · show WittSubspaceNs70.logHeightFinrankDef_2 (sumDef_606 g) ≤ (coreArithmeticDef_2932 N q d t : ℝ) * J
    exact (hF.prop_fld_1522 g).trans (mul_le_mul_of_nonneg_right h_step_hyp_35968 matrix_eq_zero_lem_168)
  · exact hF.prop_fld_346 x
  · exact hF.prop_fld_1764 g
  · fin_cases k
    · exact hI.prop_fld_2284
    · exact hI.val_fld_1152
    · exact prod_le_lem_108 (by omega) matrix_eq_zero_lem_168 hI.val_fld_1152 hF.prop_fld_1522
    · exact hP.prop_fld_1350
    · exact hP.prop_fld_624
    · exact hP.prop_fld_1372
    · exact hP.prop_fld_478
    · exact hP.prop_fld_842

theorem det_card_le_of_matrix_lem_10 {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (f : Fin q) :
    WittSubspaceNs70.logHeightFinrankDef_2 (B f).det ≤ (N : ℝ) * N + N * Real.log (matrixMatrixDef_218 B) := by
  have h_ne_zero_hyp_280 : 0 < matrixMatrixDef_218 B := lt_of_lt_of_le one_pos (mvpoly_poly_matrix_le_lem B)
  have diff_on_diff_exists_lem_8 : 0 ≤ Real.log (matrixMatrixDef_218 B) := Real.log_nonneg (mvpoly_poly_matrix_le_lem B)
  refine log_exp_le_lem_52 _ (by positivity) ?_
  have h := det_le_of_matrix_lem_10 (B f) (fun i j => polynomial_rings_le_of_matrix_lem_2 B f i j)
  rw [Fintype.card_fin] at h
  refine h.trans ?_
  rw [Real.exp_add, Real.exp_nat_mul (Real.log (matrixMatrixDef_218 B)) N, Real.exp_log h_ne_zero_hyp_280]
  exact mul_le_mul_of_nonneg_right (exp_le_lem_530 N) (pow_nonneg h_ne_zero_hyp_280.le _)

end Field

end ExplicitBounds.WittSubspaceNs696.WittSubspaceFieldNs
