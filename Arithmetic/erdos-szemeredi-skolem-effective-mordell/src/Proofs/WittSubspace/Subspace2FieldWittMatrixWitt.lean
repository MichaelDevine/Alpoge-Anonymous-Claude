module
public import Proofs.PolynomialRings.Subspace2FieldPolynomialRingsLe

@[expose] public section

noncomputable section
namespace Arithmetic2.Roth.Subspace2
open NumberField Arithmetic2 MvPolynomial PolynomialRingsFieldNs

section Field
variable {F : Type} [Field F] [NumberField F]

private def wittMatrixWittDef_6 {d q : ℕ} (num : InfinitePlace F → Fin d) (h_eq_hyp_2504 : InfinitePlace F → Fin q) (ρ : Fin d) : Fin q :=
  h_eq_hyp_2504 (Function.invFun num ρ)

open Classical in
private def infPlaceDef_26 {d N : ℕ} (num : InfinitePlace F → Fin d) (c : InfinitePlace F → Fin N → ℝ) (ρ : Fin d) (i : Fin N) :
    ℝ :=
  if ρ ∈ Set.range num then c (Function.invFun num ρ) i else 0

private theorem witt_subspace_eq_of_inf_place_inj_lem {d q : ℕ} {num : InfinitePlace F → Fin d} (hnum : Function.Injective num)
    (h_eq_hyp_2504 : InfinitePlace F → Fin q) (w : InfinitePlace F) : wittMatrixWittDef_6 num h_eq_hyp_2504 (num w) = h_eq_hyp_2504 w := by
  unfold wittMatrixWittDef_6
  rw [Function.leftInverse_invFun hnum w]

private theorem witt_subspace_eq_of_inf_place_inj_lem_6 {d N : ℕ} {num : InfinitePlace F → Fin d} (hnum : Function.Injective num)
    (c : InfinitePlace F → Fin N → ℝ) (w : InfinitePlace F) (i : Fin N) : infPlaceDef_26 num c (num w) i = c w i := by
  unfold infPlaceDef_26
  rw [if_pos ⟨w, rfl⟩, Function.leftInverse_invFun hnum w]

private theorem witt_subspace_eq_zero_of_inf_place_lem_6 {d N : ℕ} {num : InfinitePlace F → Fin d} (c : InfinitePlace F → Fin N → ℝ) {ρ : Fin d}
    (hρ : ρ ∉ Set.range num) (i : Fin N) : infPlaceDef_26 num c ρ i = 0 := by
  unfold infPlaceDef_26
  rw [if_neg hρ]

private theorem witt_subspace_le_of_inf_place_lem_36 {d N : ℕ} (num : InfinitePlace F → Fin d) {c : InfinitePlace F → Fin N → ℝ}
    (hc1 : ∀ w i, c w i ≤ 1) (norm_le_lem_26 : ∀ w i, -(2 * (d : ℝ) * N) ≤ c w i) (ρ : Fin d) (i : Fin N) :
    -(2 * d * N : ℝ) ≤ infPlaceDef_26 num c ρ i ∧ infPlaceDef_26 num c ρ i ≤ 1 := by
  unfold infPlaceDef_26
  split_ifs
  · exact ⟨norm_le_lem_26 _ _, hc1 _ _⟩
  · exact ⟨neg_nonpos.2 (by positivity), zero_le_one⟩

private def absSumMatrixDef_2 {N q d t : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (val_fld_3768 : Fin d → Fin q)
    (y : Fin (N - 1) → Fin N → 𝓞 F) (ε : Fin d → 𝓞 F) (θ : 𝓞 F) (sumDef_606 : MatrixLinearStruct60 N q (kappa5 N t) → 𝓞 F)
    (y' : MatrixLinearStruct60 N q (kappa5 N t) × Fin N × Fin (N - 1) → 𝓞 F) (A : MatrixLinearStruct60 N q (kappa5 N t) → 𝓞 F)
    (a cc gg s₀ t₀ : 𝓞 F) : MatrixLinearNs1618 N q d (kappa5 N t) → 𝓞 F
  | .inl (b, i) => y b i
  | .inr (.inl ρ) => ε ρ
  | .inr (.inr (.inl (ρ, i, b))) => ε ρ * ∑ j, B (val_fld_3768 ρ) i j * y b j
  | .inr (.inr (.inr (.inl ρ))) => ε ρ * θ
  | .inr (.inr (.inr (.inr (.inl g)))) => sumDef_606 g
  | .inr (.inr (.inr (.inr (.inr (.inl x))))) => y' x
  | .inr (.inr (.inr (.inr (.inr (.inr (.inl g)))))) => A g
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr k)))))) =>
    ![θ, (∑ ρ, ε ρ) ^ kappa13 N q d t * θ, (∑ ρ, ε ρ) ^ kappa13 N q d t * θ * ∏ g, sumDef_606 g ^ sumDef_402 N q t g,
      a, cc, gg, s₀, t₀] k

private theorem witt_subspace_eq_lem_1804 {N q d r₁ : ℕ} (z : MatrixLinearNs1618 N q d r₁ → 𝓞 F) (j : Fin N) :
    eval z (mvpolyPolyMatrixDef_48 (𝓞 F) j) = mvpolyPolyDef_418 (fun b i => z (MatrixLinearNs1618.y b i)) j := by
  unfold mvpolyPolyMatrixDef_48 mvpolyPolyDef_418
  rw [map_mul, map_pow, map_neg, map_one, RingHom.map_det]
  congr 2
  ext b i
  simp [RingHom.mapMatrix_apply]

private theorem witt_subspace_prop_of_matrix_sum_lem_2 {N q d t : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (val_fld_3768 : Fin d → Fin q)
    (y : Fin (N - 1) → Fin N → 𝓞 F) (ε : Fin d → 𝓞 F) (θ : 𝓞 F) (sumDef_606 : MatrixLinearStruct60 N q (kappa5 N t) → 𝓞 F)
    (y' : MatrixLinearStruct60 N q (kappa5 N t) × Fin N × Fin (N - 1) → 𝓞 F) (A : MatrixLinearStruct60 N q (kappa5 N t) → 𝓞 F)
    (a cc gg s₀ t₀ : 𝓞 F) (M M₀ : ℤ) (combinatoricsGraphDef_306 : ℕ) (j₁ j₂ : Fin N)
    (hy' : ∀ g i b, (M : 𝓞 F) ^ kappa5 N t * ∑ j, B g.1 i j * y b j = sumDef_606 g ^ (g.2 i : ℕ) * y' (g, i, b))
    (hA : ∑ g, A g * ∏ g' ∈ Finset.univ.erase g, sumDef_606 g' ^ sumDef_402 N q t g' = (M : 𝓞 F) ^ kappa15 N q t)
    (h₁ : (M₀ : 𝓞 F) * mvpolyPolyDef_418 y j₁ = gg * a) (h₂ : (M₀ : 𝓞 F) * (mvpolyPolyDef_418 y j₂ + (combinatoricsGraphDef_306 : 𝓞 F) * mvpolyPolyDef_418 y j₁) = gg * cc)
    (hb : s₀ * a + t₀ * cc = (M₀ : 𝓞 F)) (x : MvpolyPolyMatrixStruct60 N q d (kappa5 N t)) :
    eval (absSumMatrixDef_2 B val_fld_3768 y ε θ sumDef_606 y' A a cc gg s₀ t₀) (mvpolyPolyMatrixDef_46 N q d t (𝓞 F) B val_fld_3768 M M₀ combinatoricsGraphDef_306 j₁ j₂ x) = 0 := by
  rcases x with ⟨ρ, i, b⟩ | ρ | k | ⟨g, i, b⟩ | k
  · simp [mvpolyPolyMatrixDef_46, mvpolyPolyAbsDef_54, mvpolyPolyMatrixDef_118, absSumMatrixDef_2]
  · simp [mvpolyPolyMatrixDef_46, mvpolyPolyAbsDef_54, absSumMatrixDef_2]
  · fin_cases k
    · simp [mvpolyPolyMatrixDef_46, mvpolyPolyAbsDef_54, absSumMatrixDef_2]
    · simp [mvpolyPolyMatrixDef_46, mvpolyPolyAbsDef_54, absSumMatrixDef_2]
  · simp only [mvpolyPolyMatrixDef_46, mvpolyPolyAbsDef_54, mvpolyPolyMatrixDef_118, map_sub, map_mul, map_pow, map_sum, eval_C, eval_X, absSumMatrixDef_2]
    exact sub_eq_zero.2 (hy' g i b)
  · fin_cases k
    · simp only [mvpolyPolyMatrixDef_46, mvpolyPolyAbsDef_54, mvpolyPolyMatrixDef_30, Fin.zero_eta, Matrix.cons_val_zero, map_sub, map_mul, map_pow, map_sum,
        map_prod, eval_C, eval_X, absSumMatrixDef_2]
      exact sub_eq_zero.2 hA
    · simp [mvpolyPolyMatrixDef_46, mvpolyPolyAbsDef_54, absSumMatrixDef_2, witt_subspace_eq_lem_1804, h₁]
    · simp [mvpolyPolyMatrixDef_46, mvpolyPolyAbsDef_54, absSumMatrixDef_2, witt_subspace_eq_lem_1804, h₂]
    · simp [mvpolyPolyMatrixDef_46, mvpolyPolyAbsDef_54, absSumMatrixDef_2, hb]

end Field

private theorem witt_subspace_le_lem_418 (N q d t : ℕ) :
    0 ≤ 1 / (2 * (kappa13 N q d t : ℝ)) ∧ 1 / (2 * (kappa13 N q d t : ℝ)) ≤ 1 ∧
      1 / (2 * (kappa13 N q d t : ℝ)) * kappa13 N q d t ≤ 1 := by
  rcases Nat.eq_zero_or_pos (kappa13 N q d t) with h | h
  · simp [h]
  · have he : (1 : ℝ) ≤ kappa13 N q d t := by exact_mod_cast h
    refine ⟨by positivity, ?_, ?_⟩
    · rw [div_le_one (by positivity)]
      linarith
    · rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
      linarith

private theorem witt_subspace_le_lem_1088 {N q d t : ℕ} (hd : 1 ≤ d) : N * kappa8 N q ≤ kappa11 N q d t := by
  have h0 : N ≤ N ^ 2 := Nat.le_self_pow (by norm_num) N
  have h1 : N ≤ 2 * d * N ^ 2 := by nlinarith
  calc N * kappa8 N q ≤ 2 * d * N ^ 2 * kappa8 N q := Nat.mul_le_mul_right _ h1
    _ ≤ 2 * d * N ^ 2 * (kappa9 N q t + kappa8 N q) := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    _ ≤ kappa11 N q d t := Nat.le_succ _

private theorem witt_subspace_le_lem_1294 (N q d t : ℕ) : 2 * d * N ^ 2 * kappa9 N q t ≤ kappa11 N q d t :=
  le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) (Nat.le_succ _)

private theorem witt_subspace_le_lem_1048 {N q d t : ℕ} : 2 * d * N ≤ kappa11 N q d t := by
  have hs : 1 ≤ kappa9 N q t + kappa8 N q := by unfold kappa8; omega
  have h1 : N ≤ N ^ 2 * (kappa9 N q t + kappa8 N q) := by
    rcases Nat.eq_zero_or_pos N with h | h
    · simp [h]
    · nlinarith
  calc 2 * d * N ≤ 2 * d * (N ^ 2 * (kappa9 N q t + kappa8 N q)) := Nat.mul_le_mul_left _ h1
    _ = 2 * d * N ^ 2 * (kappa9 N q t + kappa8 N q) := by ring
    _ ≤ kappa11 N q d t := Nat.le_succ _

private theorem witt_subspace_le_lem_1318 {N q d t : ℕ} (hN : 1 ≤ N) : 8 * d * N + 8 ≤ kappa21 N q d t := by
  have hA : 2 * d * N ≤ kappa11 N q d t := witt_subspace_le_lem_1048
  unfold kappa21
  nlinarith [Nat.zero_le (kappa11 N q d t * kappa13 N q d t),
    Nat.zero_le (kappa15 N q t * kappa20 N q t * (8 * d * N + 8))]

private theorem sum_le_lem_196 {N q t : ℕ} (g : MatrixLinearStruct60 N q (kappa5 N t)) : sumDef_402 N q t g ≤ kappa15 N q t := by
  have hs : ∑ i, (g.2 i : ℕ) ≤ N * kappa5 N t :=
    calc ∑ i, (g.2 i : ℕ) ≤ ∑ _i : Fin N, kappa5 N t := Finset.sum_le_sum fun i _ => Nat.lt_succ_iff.1 (g.2 i).2
      _ = N * kappa5 N t := by simp
  unfold sumDef_402 kappa15
  calc kappa9 N q t * ((∑ i, (g.2 i : ℕ)) - 1) - kappa8 N q ≤ kappa9 N q t * ((∑ i, (g.2 i : ℕ)) - 1) := Nat.sub_le _ _
    _ ≤ kappa9 N q t * (N * kappa5 N t) := Nat.mul_le_mul_left _ (le_trans (Nat.sub_le _ _) hs)
    _ = kappa9 N q t * N * kappa5 N t := by ring

private theorem witt_subspace_le_lem_634 {N q t : ℕ} (hN : 1 ≤ N) : N * N + kappa6 N q + N * kappa5 N t ≤ kappa15 N q t := by
  have hs : kappa6 N q + 4 ≤ kappa8 N q := by unfold kappa8; omega
  have hr : 0 < kappa5 N t := pow_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) hN) (Nat.succ_pos N))
    (Nat.succ_pos t)) 2
  have hs1 : 0 < kappa8 N q := by omega
  have hNN : 0 < N * N := Nat.mul_pos hN hN
  have e1 : N * N ≤ N * N * (kappa8 N q * kappa5 N t) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hs1 hr)
  have e2 : kappa6 N q ≤ N * N * (kappa8 N q * kappa5 N t) :=
    le_trans (by omega : kappa6 N q ≤ kappa8 N q) (le_trans (Nat.le_mul_of_pos_right _ hr)
      (Nat.le_mul_of_pos_left _ hNN))
  have matrix_linear_eq_lem_9940 : N * kappa5 N t ≤ N * N * (kappa8 N q * kappa5 N t) :=
    calc N * kappa5 N t ≤ N * kappa5 N t * (N * kappa8 N q) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hN hs1)
      _ = N * N * (kappa8 N q * kappa5 N t) := by ring
  unfold kappa15 kappa9
  calc N * N + kappa6 N q + N * kappa5 N t ≤ 3 * (N * N * (kappa8 N q * kappa5 N t)) := by omega
    _ ≤ (16 * (t + 1)) * (N * N * (kappa8 N q * kappa5 N t)) := Nat.mul_le_mul_right _        (by omega)
    _ = 16 * N * kappa8 N q * (t + 1) * N * kappa5 N t := by ring

private theorem witt_subspace_le_lem_950 (artinGaloisDef_324 cN mvpoly_poly_eq_lem_1628 : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) {N q d t u : ℕ} (hN : 1 ≤ N) {L hh x₀ x₁ : ℝ}
    (h_step_hyp_26740 : 1 ≤ hh) (hL : L ≤ hh - 1) (h₀ : x₀ ≤ cN N q d t u * hh) (h₁ : x₁ ≤ mvpoly_poly_eq_lem_1628 N q d t u * hh) :
    1 + (N : ℝ) * N + ((kappa13 N q d t + 1 : ℕ) : ℝ) * d + (((kappa6 N q : ℕ) : ℝ) * 1 + (N : ℝ) * kappa5 N t) + L +
      ((kappa5 N t + kappa15 N q t : ℕ) : ℝ) * x₀ + x₁ ≤ kappa23 artinGaloisDef_324 cN mvpoly_poly_eq_lem_1628 N q d t u * hh := by
  have hg := witt_subspace_le_lem_634 (q := q) (t := t) hN
  have log_height_abs_le_lem : N * N + (kappa13 N q d t + 1) * d + kappa6 N q + N * kappa5 N t + 1 +
      (kappa5 N t + kappa15 N q t) * cN N q d t u + mvpoly_poly_eq_lem_1628 N q d t u ≤ kappa23 artinGaloisDef_324 cN mvpoly_poly_eq_lem_1628 N q d t u := by
    unfold kappa23
    nlinarith [Nat.zero_le (kappa13 N q d t * d * cN N q d t u), Nat.zero_le (d * cN N q d t u),
      Nat.zero_le ((kappa15 N q t + kappa5 N t + kappa13 N q d t * d + d) * mvpoly_poly_eq_lem_1628 N q d t u),
      Nat.zero_le ((kappa15 N q t + kappa5 N t + kappa13 N q d t * d + d + 4) * artinGaloisDef_324 N q d t u)]
  have h_le_hyp_8752 : ((N * N + (kappa13 N q d t + 1) * d + kappa6 N q + N * kappa5 N t + 1 +
      (kappa5 N t + kappa15 N q t) * cN N q d t u + mvpoly_poly_eq_lem_1628 N q d t u : ℕ) : ℝ) ≤ kappa23 artinGaloisDef_324 cN mvpoly_poly_eq_lem_1628 N q d t u := by
    exact_mod_cast log_height_abs_le_lem
  push_cast at h_le_hyp_8752 ⊢
  have hC : (0 : ℝ) ≤ (N : ℝ) * N + ((kappa13 N q d t : ℝ) + 1) * d + kappa6 N q + N * kappa5 N t := by positivity
  have linear_recurrence_eq_lem_486 := le_mul_of_one_le_right hC h_step_hyp_26740
  have linear_recurrence_eq_lem_500 := mul_le_mul_of_nonneg_left h₀ (by positivity : (0 : ℝ) ≤ (kappa5 N t : ℝ) + kappa15 N q t)
  have linear_recurrence_eq_lem_320 := mul_le_mul_of_nonneg_right h_le_hyp_8752 (by linarith : (0 : ℝ) ≤ hh)
  nlinarith

private theorem exp_le_lem_530 (N : ℕ) : (N.factorial : ℝ) ≤ Real.exp ((N : ℝ) * N) := by
  have hNe : (N : ℝ) ≤ Real.exp N := by linarith [Real.add_one_le_exp (N : ℝ)]
  calc (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast Nat.factorial_le_pow N
    _ ≤ Real.exp N ^ N := pow_le_pow_left₀ (Nat.cast_nonneg _) hNe N
    _ = Real.exp ((N : ℝ) * N) := (Real.exp_nat_mul _ N).symm

private theorem witt_subspace_le_lem_942 {N q d t : ℕ} (hN : 2 ≤ N) (core_arithmetic_eq_lem_3242 : 1 ≤ d) {c' : Fin d → Fin N → ℝ}
    (hc : ∀ ρ i, -(2 * d * N : ℝ) ≤ c' ρ i ∧ c' ρ i ≤ 1) {h' : ℝ} (h0 : 0 ≤ h') (hle : h' ≤ N)
    {IsPolynomialRingsNeZeroPred10 : ℝ} (h_le_hyp_11796 : (N : ℝ) ≤ IsPolynomialRingsNeZeroPred10) (h_step_hyp_11562 : (kappa11 N q d t : ℝ) ≤ IsPolynomialRingsNeZeroPred10) (heR : (kappa13 N q d t : ℝ) ≤ IsPolynomialRingsNeZeroPred10)
    (h_step_hyp_28538 : (kappa21 N q d t : ℝ) ≤ IsPolynomialRingsNeZeroPred10) (h_le_hyp_12960 : 10 ≤ IsPolynomialRingsNeZeroPred10) (l : MatrixLinearNs1618 N q d (kappa5 N t)) :
    absSumDef_2 N q d t c' h' l ≤ 5 * IsPolynomialRingsNeZeroPred10 ^ 2 := by
  have h_ne_zero_hyp_1368 : (0 : ℝ) ≤ kappa11 N q d t := Nat.cast_nonneg _
  have he0 : (0 : ℝ) ≤ kappa13 N q d t := Nat.cast_nonneg _
  obtain ⟨t0, t1, t2⟩ := witt_subspace_le_lem_418 N q d t
  have h_finrank_le_hyp_132 : (1 : ℝ) ≤ d := by exact_mod_cast core_arithmetic_eq_lem_3242
  have hq4 : 1 / (4 * (d : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have polynomial_rings_eq_lem_1442 : 0 ≤ 1 / (4 * (d : ℝ)) := by positivity
  have h_step_hyp_12108 : (kappa11 N q d t : ℝ) * kappa13 N q d t ≤ IsPolynomialRingsNeZeroPred10 ^ 2 := by
    rw [sq]; exact mul_le_mul h_step_hyp_11562 heR he0 (by linarith)
  have h_le_hyp_6334 : IsPolynomialRingsNeZeroPred10 ≤ IsPolynomialRingsNeZeroPred10 ^ 2 := by nlinarith
  have hcc : (1 + 1 / (4 * (d : ℝ))) * h' ≤ 2 * N := by nlinarith
  rcases l with ⟨b, i⟩ | ρ | ⟨ρ, i, b⟩ | ρ | g | x | g | k
  · show (2 : ℝ) ≤ _
    nlinarith
  · show 2 * (kappa11 N q d t : ℝ) + 1 / (2 * kappa13 N q d t) ≤ _
    nlinarith
  · show 2 * (kappa11 N q d t : ℝ) + c' ρ i + 1 / (2 * kappa13 N q d t) ≤ _
    nlinarith [(hc ρ i).2]
  · show 3 * (kappa11 N q d t : ℝ) - (kappa9 N q t * ∑ i, c' ρ i + N * kappa8 N q) + 1 / (2 * kappa13 N q d t) ≤ _
    have hs : -((N : ℝ) * (2 * d * N)) ≤ ∑ i, c' ρ i := by
      have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => (hc ρ i).1)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
      linarith
    have hl : (0 : ℝ) ≤ kappa9 N q t := Nat.cast_nonneg _
    have h_step_hyp_25724 : ((2 * d * N ^ 2 * kappa9 N q t : ℕ) : ℝ) ≤ kappa11 N q d t := by exact_mod_cast witt_subspace_le_lem_1294 N q d t
    push_cast at h_step_hyp_25724
    have linear_recurrence_eq_lem_486 := mul_le_mul_of_nonneg_left hs hl
    have h_supp_mem_hyp_60 : (0 : ℝ) ≤ (N : ℝ) * kappa8 N q := by positivity
    nlinarith
  · show (kappa21 N q d t : ℝ) ≤ _
    nlinarith
  · show (kappa21 N q d t : ℝ) ≤ _
    nlinarith
  · show (kappa21 N q d t : ℝ) ≤ _
    nlinarith
  · fin_cases k
    · show 2 * (kappa11 N q d t : ℝ) ≤ _
      nlinarith
    · show (2 * (kappa11 N q d t : ℝ) + 1 / (2 * kappa13 N q d t)) * kappa13 N q d t + 2 * kappa11 N q d t ≤ _
      nlinarith
    · show (kappa21 N q d t : ℝ) ≤ _
      nlinarith
    · show (1 + 1 / (4 * (d : ℝ))) * h' ≤ _
      nlinarith
    · show (1 + 1 / (4 * (d : ℝ))) * h' ≤ _
      nlinarith
    · show (N : ℝ) ≤ _
      nlinarith
    · show (kappa21 N q d t : ℝ) ≤ _
      nlinarith
    · show (kappa21 N q d t : ℝ) ≤ _
      nlinarith

private theorem witt_subspace_le_lem_778 {N q d t u : ℕ} (hN : 2 ≤ N) (core_arithmetic_eq_lem_3242 : 1 ≤ d) {c' : Fin d → Fin N → ℝ}
    (hc : ∀ ρ i, -(2 * d * N : ℝ) ≤ c' ρ i ∧ c' ρ i ≤ 1) {h' : ℝ} (h0 : 0 ≤ h') (hle : h' ≤ N)
    (l : MatrixLinearNs1618 N q d (kappa5 N t)) : absSumDef_2 N q d t c' h' l ≤ kappa22 N q d t u := by
  obtain ⟨hNB, -, -, hAB, heB, hwB, h_step_hyp_48100⟩ := polynomial_rings_le_lem_1626 N q d t u
  have val_fld_2436 : 5 * polynomialRingsDef_760 N q d t u ^ 2 ≤ 20 * polynomialRingsDef_760 N q d t u ^ 4 := by
    have : polynomialRingsDef_760 N q d t u ^ 2 ≤ polynomialRingsDef_760 N q d t u ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have h_le_hyp_14672 : 5 * (polynomialRingsDef_760 N q d t u : ℝ) ^ 2 ≤ kappa22 N q d t u := by
    exact_mod_cast val_fld_2436.trans (polynomial_rings_le_lem_714 N q d t u)
  exact (witt_subspace_le_lem_942 hN core_arithmetic_eq_lem_3242 hc h0 hle (by exact_mod_cast hNB) (by exact_mod_cast hAB) (by exact_mod_cast heB)
    (by exact_mod_cast hwB) (by exact_mod_cast h_step_hyp_48100) l).trans h_le_hyp_14672

private theorem witt_subspace_le_lem_1226 {N q d A e B : ℕ} (hN : N ≤ B) (hq : q ≤ B) (hd : d ≤ B) (hA : A ≤ B) (he : e ≤ B)
    (h_step_hyp_48100 : 10 ≤ B) : d * (2 * A * e + 1 + 2 * A) + 3 * d * N + 2 + q * d * (N * N + N) ≤ 20 * B ^ 4 := by
  have hB1 : 1 ≤ B := by omega
  have hb2 : B ≤ B * B := Nat.le_mul_of_pos_right _ hB1
  have h_mem_hyp_4052 : B * B ≤ B * B * B := Nat.le_mul_of_pos_right _ hB1
  have h_step_hyp_38566 : B * B * B ≤ B * B * B * B := Nat.le_mul_of_pos_right _ hB1
  calc d * (2 * A * e + 1 + 2 * A) + 3 * d * N + 2 + q * d * (N * N + N)
      ≤ B * (2 * B * B + 1 + 2 * B) + 3 * B * B + 2 + B * B * (B * B + B) := by gcongr
    _ ≤ 20 * B ^ 4 := by nlinarith

private theorem witt_subspace_le_lem_1270 (N q d t u : ℕ) :
    d * (2 * kappa11 N q d t * kappa13 N q d t + 1 + 2 * kappa11 N q d t) + 3 * d * N + 2 + q * d * (N * N + N) ≤
      kappa22 N q d t u := by
  obtain ⟨hN, hq, hd, hA, he, -, h_step_hyp_48100⟩ := polynomial_rings_le_lem_1626 N q d t u
  exact (witt_subspace_le_lem_1226 hN hq hd hA he h_step_hyp_48100).trans (polynomial_rings_le_lem_714 N q d t u)

section Field
variable {F : Type} [Field F] [NumberField F]

private theorem prod_le_lem_108 {N q d t : ℕ} (hN : 1 ≤ N) {J : ℝ} (matrix_eq_zero_lem_168 : 0 ≤ J) {ψ : 𝓞 F} {sumDef_606 : MatrixLinearStruct60 N q (kappa5 N t) → 𝓞 F}
    (hψ : WittSubspaceNs70.logHeightFinrankDef_2 ψ ≤ ((2 * kappa11 N q d t + 1 / (2 * kappa13 N q d t)) * kappa13 N q d t + 2 * kappa11 N q d t) * J)
    (hu : ∀ g, WittSubspaceNs70.logHeightFinrankDef_2 (sumDef_606 g) ≤ (8 * d * N + 8) * J) :
    WittSubspaceNs70.logHeightFinrankDef_2 (ψ * ∏ g, sumDef_606 g ^ sumDef_402 N q t g) ≤ (kappa21 N q d t : ℝ) * J := by
  have hsum : ∑ g, WittSubspaceNs70.logHeightFinrankDef_2 (sumDef_606 g ^ sumDef_402 N q t g) ≤
      (kappa20 N q t : ℝ) * kappa15 N q t * ((8 * d * N + 8) * J) := by
    calc ∑ g, WittSubspaceNs70.logHeightFinrankDef_2 (sumDef_606 g ^ sumDef_402 N q t g)
        ≤ ∑ _g : MatrixLinearStruct60 N q (kappa5 N t), (kappa15 N q t : ℝ) * ((8 * d * N + 8) * J) :=
          Finset.sum_le_sum fun g _ => (abs_le_lem_486 _ _).trans (mul_le_mul (by exact_mod_cast sum_le_lem_196 g)
            (hu g) (log_height_ne_zero_lem_4 _) (Nat.cast_nonneg _))
      _ = (kappa20 N q t : ℝ) * kappa15 N q t * ((8 * d * N + 8) * J) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          simp only [MatrixLinearStruct60, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, kappa20]
          push_cast
          ring
  have hle := (polynomial_rings_le_lem_316 ψ _).trans (add_le_add hψ ((abs_sum_prod_le_lem_4 _ _).trans hsum))
  obtain ⟨-, -, t2⟩ := witt_subspace_le_lem_418 N q d t
  have hw : ((2 * kappa11 N q d t + 1 / (2 * kappa13 N q d t)) * kappa13 N q d t + 2 * kappa11 N q d t : ℝ) +
      (kappa20 N q t : ℝ) * kappa15 N q t * (8 * d * N + 8) ≤ kappa21 N q d t := by
    unfold kappa21
    push_cast
    have h_ne_zero_hyp_1368 : (0 : ℝ) ≤ kappa11 N q d t := Nat.cast_nonneg _
    have he0 : (0 : ℝ) ≤ kappa13 N q d t := Nat.cast_nonneg _
    have h_step_hyp_12108 : (0 : ℝ) ≤ kappa11 N q d t * kappa13 N q d t := mul_nonneg h_ne_zero_hyp_1368 he0
    have val_fld_4070 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    nlinarith
  calc WittSubspaceNs70.logHeightFinrankDef_2 (ψ * ∏ g, sumDef_606 g ^ sumDef_402 N q t g)
      ≤ ((2 * kappa11 N q d t + 1 / (2 * kappa13 N q d t)) * kappa13 N q d t + 2 * kappa11 N q d t) * J +
        (kappa20 N q t : ℝ) * kappa15 N q t * ((8 * d * N + 8) * J) := hle
    _ = (((2 * kappa11 N q d t + 1 / (2 * kappa13 N q d t)) * kappa13 N q d t + 2 * kappa11 N q d t : ℝ) +
        (kappa20 N q t : ℝ) * kappa15 N q t * (8 * d * N + 8)) * J := by ring
    _ ≤ (kappa21 N q d t : ℝ) * J := mul_le_mul_of_nonneg_right hw matrix_eq_zero_lem_168

private theorem witt_subspace_prop_of_inf_place_fin_place_lem_4 {N q d t u : ℕ} (hN : 2 ≤ N) (core_arithmetic_eq_lem_3242 : 1 ≤ d)
    {B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)} {h_eq_hyp_2504 : InfinitePlace F → Fin q} {y : Fin (N - 1) → Fin N → 𝓞 F}
    {c : InfinitePlace F → Fin N → ℝ} {J : ℝ} {num : InfinitePlace F → Fin d} {ε : Fin d → 𝓞 F} {θ : 𝓞 F}
    (matrix_eq_zero_lem_168 : 0 ≤ J) (hI : InfPlaceMatrixStruct N q d t B h_eq_hyp_2504 y c J num ε θ)
    {T : Finset (FinitePlace F)} {a : FinitePlace F → Fin N → ℕ} {o : ℝ} {sumDef_606 : MatrixLinearStruct60 N q (kappa5 N t) → 𝓞 F}
    {y' : MatrixLinearStruct60 N q (kappa5 N t) × Fin N × Fin (N - 1) → 𝓞 F} {A : MatrixLinearStruct60 N q (kappa5 N t) → 𝓞 F} {M : ℤ}
    (hF : FinPlaceMatrixStruct6 N q d t B T a y o J sumDef_606 y' A M)
    {o' : ℝ} {j₁ j₂ : Fin N} {combinatoricsGraphDef_306 : ℕ} {M₀ : ℤ} {a' cc gg s₀ t₀ : 𝓞 F} {h' : ℝ}
    (hP : WittSubspaceStruct162 N q d t u y o' J j₁ j₂ combinatoricsGraphDef_306 M₀ a' cc gg s₀ t₀ h') (l : MatrixLinearNs1618 N q d (kappa5 N t)) :
    WittSubspaceNs70.logHeightFinrankDef_2 (absSumMatrixDef_2 B (wittMatrixWittDef_6 num h_eq_hyp_2504) y ε θ sumDef_606 y' A a' cc gg s₀ t₀ l) ≤
      absSumDef_2 N q d t (infPlaceDef_26 num c) h' l * J := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h_step_hyp_35968 : ((8 * d * N + 8 : ℕ) : ℝ) ≤ kappa21 N q d t := by exact_mod_cast witt_subspace_le_lem_1318 (q := q) (t := t) (by omega)
  push_cast at h_step_hyp_35968
  rcases l with ⟨b, i⟩ | ρ | ⟨ρ, i, b⟩ | ρ | g | x | g | k
  · show WittSubspaceNs70.logHeightFinrankDef_2 (y b i) ≤ 2 * J
    have h_dvd_hyp_98 : 1 / (8 * (N : ℝ)) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    nlinarith [hI.prop_fld_1130 b i]
  · exact hI.prop_fld_934 ρ
  · show WittSubspaceNs70.logHeightFinrankDef_2 (ε ρ * ∑ j, B (wittMatrixWittDef_6 num h_eq_hyp_2504 ρ) i j * y b j) ≤
      (2 * kappa11 N q d t + infPlaceDef_26 num c ρ i + 1 / (2 * kappa13 N q d t)) * J
    by_cases hρ : ρ ∈ Set.range num
    · obtain ⟨w, rfl⟩ := hρ
      rw [witt_subspace_eq_of_inf_place_inj_lem hI.inj, witt_subspace_eq_of_inf_place_inj_lem_6 hI.inj]
      exact hI.prop_fld_1220 w i b
    · rw [hI.zero ρ hρ, zero_mul, log_height_eq_zero_lem_14, witt_subspace_eq_zero_of_inf_place_lem_6 c hρ, add_zero]
      exact mul_nonneg (by positivity) matrix_eq_zero_lem_168
  · show WittSubspaceNs70.logHeightFinrankDef_2 (ε ρ * θ) ≤
      (3 * kappa11 N q d t - (kappa9 N q t * ∑ i, infPlaceDef_26 num c ρ i + N * kappa8 N q) + 1 / (2 * kappa13 N q d t)) * J
    by_cases hρ : ρ ∈ Set.range num
    · obtain ⟨w, rfl⟩ := hρ
      simp only [witt_subspace_eq_of_inf_place_inj_lem_6 hI.inj]
      exact hI.prop_fld_1624 w
    · rw [hI.zero ρ hρ, zero_mul, log_height_eq_zero_lem_14]
      simp only [witt_subspace_eq_zero_of_inf_place_lem_6 c hρ, Finset.sum_const_zero, mul_zero, zero_add]
      have hA : ((N * kappa8 N q : ℕ) : ℝ) ≤ kappa11 N q d t := by exact_mod_cast witt_subspace_le_lem_1088 (t := t) core_arithmetic_eq_lem_3242
      push_cast at hA
      have t0 := (witt_subspace_le_lem_418 N q d t).1
      have h_ne_zero_hyp_1368 : (0 : ℝ) ≤ kappa11 N q d t := Nat.cast_nonneg _
      exact mul_nonneg (by nlinarith) matrix_eq_zero_lem_168
  · show WittSubspaceNs70.logHeightFinrankDef_2 (sumDef_606 g) ≤ (kappa21 N q d t : ℝ) * J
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

private theorem det_card_le_of_matrix_lem_10 {q N : ℕ} (B : Fin q → Matrix (Fin N) (Fin N) (𝓞 F)) (f : Fin q) :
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

theorem witt_subspace_le_lem_28 : IsWittSubspaceEqPred1432 := by
  intro artinGaloisDef_324 cN mvpoly_poly_eq_lem_1628 convexMeasureDef_844 cardDef_78 h_step_hyp_16184 h_step_hyp_60154 h_step_hyp_14402 h_abs_hyp_8 N q d t u hN F _ _ hd B diff_det_eq_of_matrix_lem_6 T h_eq_hyp_2504 IsArtinGaloisExistsPred252 y hli c a J hc1 norm_le_lem_26
    artin_galois_le_lem_3434 val_fld_6406 h_log_hyp_492 h_step_hyp_30152 hinf hfin hvol matrix_eq_zero_lem_168 ξ hξ h_step_hyp_50086 h_step_hyp_21378
  have core_arithmetic_eq_lem_3242 : 1 ≤ d := hd ▸ Module.finrank_pos
  have hdisc : 0 ≤ Real.log |(discr F : ℝ)| :=
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  have hlH : 0 ≤ Real.log (matrixMatrixDef_218 B) := Real.log_nonneg (mvpoly_poly_matrix_le_lem B)
  have h_step_hyp_26740 : 1 ≤ finPlaceDiscrLogDef_2 B := by unfold finPlaceDiscrLogDef_2; linarith
  have h_step_hyp_14410 : Real.log (matrixMatrixDef_218 B) ≤ finPlaceDiscrLogDef_2 B - 1 := by unfold finPlaceDiscrLogDef_2; linarith
  have hY : artinGaloisDef_324 N q d t u + cN N q d t u + mvpoly_poly_eq_lem_1628 N q d t u + 1 ≤ kappa23 artinGaloisDef_324 cN mvpoly_poly_eq_lem_1628 N q d t u := by
    unfold kappa23; exact Nat.le_mul_of_pos_left _ (by positivity)
  have val_fld_4034 : 4 ≤ kappa23 artinGaloisDef_324 cN mvpoly_poly_eq_lem_1628 N q d t u := by
    unfold kappa23
    exact le_trans (by omega : 4 ≤ 4 * 1) (Nat.mul_le_mul (by omega) (by omega))
  have hcF : ∀ k : ℕ, k ≤ kappa23 artinGaloisDef_324 cN mvpoly_poly_eq_lem_1628 N q d t u → (k : ℝ) * finPlaceDiscrLogDef_2 B ≤ J := fun k hk =>
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by linarith)) matrix_eq_zero_lem_168
  have val_fld_6672 : 4 ≤ J := by
    have h_le_hyp_3848 : (4 : ℝ) ≤ kappa23 artinGaloisDef_324 cN mvpoly_poly_eq_lem_1628 N q d t u := by exact_mod_cast val_fld_4034
    nlinarith
  have h_lt_hyp_1466 : 0 ≤ J := by linarith
  obtain ⟨num, ε, θ, hI⟩ := convexMeasureDef_844 N q d t u hN F hd B diff_det_eq_of_matrix_lem_6 h_eq_hyp_2504 y hli c J hc1 norm_le_lem_26 hinf (hcF _ (by omega))
  obtain ⟨sumDef_606, y', A, M, hF⟩ :=
    cardDef_78 N q d t u hN F hd B diff_det_eq_of_matrix_lem_6 T IsArtinGaloisExistsPred252 y hli a J artin_galois_le_lem_3434 val_fld_6406 h_log_hyp_492 h_step_hyp_30152 hfin hI.prop_fld_1130 (hcF _ (by omega))
  obtain ⟨j₁, j₂, combinatoricsGraphDef_306, M₀, a', cc, gg, s₀, t₀, h', hP⟩ :=
    h_step_hyp_16184 N q d t u hN F hd B y hli J hI.prop_fld_1130 (hcF _ (by omega)) ξ hξ h_step_hyp_50086 h_step_hyp_21378
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have core_arithmetic_exists_lem_758 : 0 < ((u : ℝ) + 1) * ((N : ℝ) - 1) := mul_pos (by positivity) (by linarith)
  have h_le_hyp_3592 : 0 ≤ h' := by
    by_contra hneg
    push_neg at hneg
    have := mul_nonpos_of_nonneg_of_nonpos core_arithmetic_exists_lem_758.le hneg.le
    linarith [hP.h_pos]
  have h_le_hyp_2026 : artinGaloisDef M ≤ J := hF.prop_fld_1724.trans (hcF _ (by omega))
  have h_step_hyp_54798 : artinGaloisDef M₀ ≤ J := hP.prop_fld_136.trans (hcF _ (by omega))
  have hsize := witt_subspace_prop_of_inf_place_fin_place_lem_4 hN core_arithmetic_eq_lem_3242 h_lt_hyp_1466 hI hF hP
  refine ⟨absSumMatrixDef_2 B (wittMatrixWittDef_6 num h_eq_hyp_2504) y ε θ sumDef_606 y' A a' cc gg s₀ t₀, wittMatrixWittDef_6 num h_eq_hyp_2504, M, M₀, combinatoricsGraphDef_306, j₁, j₂,
    infPlaceDef_26 num c, h', ?_⟩
  refine
    { rel := ?_
      coeff := ?_
      size := hsize
      weight := ?_
      IsCoreArithmeticLtPred24 := witt_subspace_le_of_inf_place_lem_36 num hc1 norm_le_lem_26
      hb := h_le_hyp_3592
      core_arithmetic_le_lem_5736 := hP.core_arithmetic_le_lem_5736
      mvpoly_poly_matrix_exists_lem_12 := hP.mvpoly_poly_matrix_exists_lem_12
      norm_lt_of_prime_lem := ?_
      ne := ?_
      small := ?_ }
  · exact witt_subspace_prop_of_matrix_sum_lem_2 B (wittMatrixWittDef_6 num h_eq_hyp_2504) y ε θ sumDef_606 y' A a' cc gg s₀ t₀ M M₀ combinatoricsGraphDef_306 j₁ j₂ hF.prop_fld_1492 hF.sum_prod_mem_fld
      hP.PrimeStruct136 hP.mvpoly_poly_exists_of_finrank_lem_4 hP.ncard_eq_lem_16
  · intro x m
    refine log_exp_le_lem_52 _ (mul_nonneg (Nat.cast_nonneg _) (by linarith)) ?_
    exact (coeff_le_of_mvpoly_poly_lem_40 _ m).trans ((polynomial_rings_le_of_matrix_lem hN B (wittMatrixWittDef_6 num h_eq_hyp_2504) M M₀ combinatoricsGraphDef_306 hP.core_arithmetic_le_lem_5736 j₁ j₂ x).trans
      ((log_exp_le_of_matrix_lem_2 (by omega) B M M₀).trans (Real.exp_le_exp.2
        (witt_subspace_le_lem_950 artinGaloisDef_324 cN mvpoly_poly_eq_lem_1628 (by omega) h_step_hyp_26740 h_step_hyp_14410 hF.prop_fld_1724 hP.prop_fld_136))))
  · exact witt_subspace_le_lem_778 hN core_arithmetic_eq_lem_3242 (witt_subspace_le_of_inf_place_lem_36 num hc1 norm_le_lem_26) h_le_hyp_3592 hP.h_le
  · have h_le_hyp_14672 : ∀ n : ℕ, n ≤ kappa22 N q d t u → (n : ℝ) * J ≤ kappa22 N q d t u * J := fun n hn =>
      mul_le_mul_of_nonneg_right (by exact_mod_cast hn) h_lt_hyp_1466
    obtain ⟨hNB, -, h_step_hyp_38314, -, -, hwB, h_step_hyp_48100⟩ := polynomial_rings_le_lem_1626 N q d t u
    have h_deg_hyp_22 : d * kappa21 N q d t ≤ kappa22 N q d t u := by
      have := polynomial_rings_le_lem_714 N q d t u
      have h2 : d * kappa21 N q d t ≤ polynomialRingsDef_760 N q d t u * polynomialRingsDef_760 N q d t u := Nat.mul_le_mul h_step_hyp_38314 hwB
      have h3 : polynomialRingsDef_760 N q d t u * polynomialRingsDef_760 N q d t u ≤ polynomialRingsDef_760 N q d t u ^ 4 := by
        rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
      omega
    have h_le_hyp_7720 : 2 * d * N ≤ kappa22 N q d t u := by
      have := polynomial_rings_le_lem_714 N q d t u
      have h2 : d * N ≤ polynomialRingsDef_760 N q d t u * polynomialRingsDef_760 N q d t u := Nat.mul_le_mul h_step_hyp_38314 hNB
      have h3 : polynomialRingsDef_760 N q d t u * polynomialRingsDef_760 N q d t u ≤ polynomialRingsDef_760 N q d t u ^ 4 := by
        rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
      have : 2 * d * N = 2 * (d * N) := by ring
      omega
    intro j hj
    cases j with
    | zero =>
      have hz : absSumMatrixDef_2 B (wittMatrixWittDef_6 num h_eq_hyp_2504) y ε θ sumDef_606 y' A a' cc gg s₀ t₀ (absDef_166 0) =
          (∑ ρ, ε ρ) ^ kappa13 N q d t * θ * ∏ g, sumDef_606 g ^ sumDef_402 N q t g := rfl
      rw [hz]
      have hφ : WittSubspaceNs70.logHeightFinrankDef_2 ((∑ ρ, ε ρ) ^ kappa13 N q d t * θ * ∏ g, sumDef_606 g ^ sumDef_402 N q t g) ≤ (kappa21 N q d t : ℝ) * J :=
        hsize (MatrixLinearNs1618.val_exists_lem)
      have h_ne_zero_hyp_1598 : Algebra.norm ℤ ((∑ ρ, ε ρ) ^ kappa13 N q d t * θ) ≠ 0 := Algebra.norm_ne_zero_iff.2 hI.core_arithmetic_ne_zero_lem_418
      have hu0 : ∀ g, Algebra.norm ℤ (sumDef_606 g) ≠ 0 := fun g => Algebra.norm_ne_zero_iff.2 (hF.core_arithmetic_ne_zero_lem_16 g)
      have hnorm : (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ kappa13 N q d t * θ * ∏ g, sumDef_606 g ^ sumDef_402 N q t g) : ℝ) =
          (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ kappa13 N q d t * θ) : ℝ) *
            ∏ g, ((Algebra.norm ℤ (sumDef_606 g) : ℤ) : ℝ) ^ sumDef_402 N q t g := by
        simp only [map_mul, map_prod, map_pow]
        push_cast
        ring
      have hsum : Real.log |(Algebra.norm ℤ ((∑ ρ, ε ρ) ^ kappa13 N q d t * θ) : ℝ)| +
          ∑ g, (sumDef_402 N q t g : ℝ) * Real.log |(Algebra.norm ℤ (sumDef_606 g) : ℝ)| ≤
          artinGaloisDef (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ kappa13 N q d t * θ * ∏ g, sumDef_606 g ^ sumDef_402 N q t g)) := by
        refine le_trans (le_of_eq ?_) (log_abs_ne_zero_lem_10 _)
        rw [hnorm]
        simp only [Real.log_abs]
        rw [Real.log_mul (by exact_mod_cast h_ne_zero_hyp_1598)
          (Finset.prod_ne_zero_iff.2 fun g _ => pow_ne_zero _ (by exact_mod_cast hu0 g)),
          Real.log_prod (fun g _ => pow_ne_zero _ (by exact_mod_cast hu0 g))]
        simp only [Real.log_pow]
      refine ⟨?_, h_step_hyp_60154 N q d t u _ _ _ _ _ J hN core_arithmetic_eq_lem_3242 (by linarith) hvol hI.val_fld_740 hF.wittSubspaceDef_534 hsum⟩
      calc artinGaloisDef (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ kappa13 N q d t * θ * ∏ g, sumDef_606 g ^ sumDef_402 N q t g))
          ≤ d * WittSubspaceNs70.logHeightFinrankDef_2 ((∑ ρ, ε ρ) ^ kappa13 N q d t * θ * ∏ g, sumDef_606 g ^ sumDef_402 N q t g) := (h_abs_hyp_8 d F hd _).1
        _ ≤ d * ((kappa21 N q d t : ℝ) * J) := mul_le_mul_of_nonneg_left hφ (Nat.cast_nonneg _)
        _ = ((d * kappa21 N q d t : ℕ) : ℝ) * J := by push_cast; ring
        _ ≤ _ := h_le_hyp_14672 _ h_deg_hyp_22
    | succ j =>
      have hz : absSumMatrixDef_2 B (wittMatrixWittDef_6 num h_eq_hyp_2504) y ε θ sumDef_606 y' A a' cc gg s₀ t₀ (absDef_166 (j + 1)) = cc := rfl
      rw [hz]
      have h_step_hyp_42596 : Algebra.norm ℤ cc ≠ 0 := Algebra.norm_ne_zero_iff.2 hP.val_fld_62
      refine ⟨?_, h_step_hyp_14402 N q d t u h' _ J hN core_arithmetic_eq_lem_3242 (by linarith) hP.h_pos hP.h_le
        (hP.norm.trans (log_abs_ne_zero_lem_10 _)) (j + 1) (by omega) hj⟩
      have h_finrank_le_hyp_132 : (1 : ℝ) ≤ d := by exact_mod_cast core_arithmetic_eq_lem_3242
      have hq4 : 1 / (4 * (d : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      have hcc : (1 + 1 / (4 * (d : ℝ))) * h' * J ≤ 2 * N * J :=
        mul_le_mul_of_nonneg_right (by nlinarith [hP.h_le]) h_lt_hyp_1466
      calc artinGaloisDef (Algebra.norm ℤ cc) ≤ d * WittSubspaceNs70.logHeightFinrankDef_2 cc := (h_abs_hyp_8 d F hd _).1
        _ ≤ d * (2 * N * J) := mul_le_mul_of_nonneg_left (hP.prop_fld_624.trans hcc) (Nat.cast_nonneg _)
        _ = ((2 * d * N : ℕ) : ℝ) * J := by push_cast; ring
        _ ≤ _ := h_le_hyp_14672 _ h_le_hyp_7720
  · show Algebra.norm ℤ ((∑ ρ, ε ρ) ^ kappa13 N q d t * θ) * Algebra.norm ℤ gg * Algebra.norm ℤ cc * M * M₀ *
      ∏ f, Algebra.norm ℤ (B f).det ≠ 0
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) hF.val_fld_6148) hP.val_fld_3598) ?_
    · exact Algebra.norm_ne_zero_iff.2 hI.core_arithmetic_ne_zero_lem_418
    · exact Algebra.norm_ne_zero_iff.2 hP.prop_fld_1524
    · exact Algebra.norm_ne_zero_iff.2 hP.val_fld_62
    · exact Finset.prod_ne_zero_iff.2 fun f _ => Algebra.norm_ne_zero_iff.2 (diff_det_eq_of_matrix_lem_6 f)
  · show artinGaloisDef (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ kappa13 N q d t * θ) * Algebra.norm ℤ gg * Algebra.norm ℤ cc * M * M₀ *
      ∏ f, Algebra.norm ℤ (B f).det) ≤ kappa22 N q d t u * J
    have h1 := log_abs_le_lem_66 (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ kappa13 N q d t * θ) * Algebra.norm ℤ gg *
      Algebra.norm ℤ cc * M * M₀) (∏ f, Algebra.norm ℤ (B f).det)
    have h2 := log_abs_le_lem_66 (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ kappa13 N q d t * θ) * Algebra.norm ℤ gg *
      Algebra.norm ℤ cc * M) M₀
    have h3 := log_abs_le_lem_66 (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ kappa13 N q d t * θ) * Algebra.norm ℤ gg *
      Algebra.norm ℤ cc) M
    have h4 := log_abs_le_lem_66 (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ kappa13 N q d t * θ) * Algebra.norm ℤ gg) (Algebra.norm ℤ cc)
    have h5 := log_abs_le_lem_66 (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ kappa13 N q d t * θ)) (Algebra.norm ℤ gg)
    have core_arithmetic_eq_lem_23628 := mvpoly_poly_tot_deg_le_lem_210 Finset.univ (fun f => Algebra.norm ℤ (B f).det)
    have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have h_finrank_le_hyp_132 : (1 : ℝ) ≤ d := by exact_mod_cast core_arithmetic_eq_lem_3242
    obtain ⟨-, -, t2⟩ := witt_subspace_le_lem_418 N q d t
    have mvpoly_poly_eq_lem_1986 : artinGaloisDef (Algebra.norm ℤ ((∑ ρ, ε ρ) ^ kappa13 N q d t * θ)) ≤
        d * ((2 * kappa11 N q d t * kappa13 N q d t + 1 + 2 * kappa11 N q d t) * J) := by
      refine (h_abs_hyp_8 d F hd _).1.trans (mul_le_mul_of_nonneg_left (hI.val_fld_1152.trans ?_) core_arithmetic_exists_lem_828)
      refine mul_le_mul_of_nonneg_right ?_ h_lt_hyp_1466
      nlinarith
    have polynomial_rings_eq_lem_4406 : artinGaloisDef (Algebra.norm ℤ gg) ≤ d * (N * J) :=
      (h_abs_hyp_8 d F hd _).1.trans (mul_le_mul_of_nonneg_left hP.prop_fld_1372 core_arithmetic_exists_lem_828)
    have hq4 : 1 / (4 * (d : ℝ)) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have polynomial_rings_eq_lem_3516 : artinGaloisDef (Algebra.norm ℤ cc) ≤ d * (2 * N * J) :=
      (h_abs_hyp_8 d F hd _).1.trans (mul_le_mul_of_nonneg_left (hP.prop_fld_624.trans
        (mul_le_mul_of_nonneg_right (by nlinarith [hP.h_le]) h_lt_hyp_1466)) core_arithmetic_exists_lem_828)
    have h_coeff_eq_hyp_4 : Real.log (matrixMatrixDef_218 B) ≤ J := by
      have := hcF 1 (by omega)
      push_cast at this
      linarith
    have val_fld_2500 : ∑ f, artinGaloisDef (Algebra.norm ℤ (B f).det) ≤ q * (d * ((N : ℝ) * N + N * J)) := by
      calc ∑ f, artinGaloisDef (Algebra.norm ℤ (B f).det) ≤ ∑ _f : Fin q, d * ((N : ℝ) * N + N * J) :=
            Finset.sum_le_sum fun f _ => (h_abs_hyp_8 d F hd _).1.trans (mul_le_mul_of_nonneg_left
              ((det_card_le_of_matrix_lem_10 B f).trans (by
                have := mul_le_mul_of_nonneg_left h_coeff_eq_hyp_4 (Nat.cast_nonneg (α := ℝ) N)
                linarith only [this])) core_arithmetic_exists_lem_828)
        _ = _ := by simp
    have h_le_hyp_3118 : (d : ℝ) * (2 * kappa11 N q d t * kappa13 N q d t + 1 + 2 * kappa11 N q d t) + 3 * d * N + 2 +
        q * d * (N * N + N) ≤ kappa22 N q d t u := by
      have h := (Nat.cast_le (α := ℝ)).2 (witt_subspace_le_lem_1270 N q d t u)
      have e : ((d * (2 * kappa11 N q d t * kappa13 N q d t + 1 + 2 * kappa11 N q d t) + 3 * d * N + 2 +
          q * d * (N * N + N) : ℕ) : ℝ) = (d : ℝ) * (2 * kappa11 N q d t * kappa13 N q d t + 1 + 2 * kappa11 N q d t) +
          3 * d * N + 2 + q * d * (N * N + N) := by push_cast; ring
      rw [e] at h
      exact h
    have hJ1 : (1 : ℝ) ≤ J := by linarith
    have polynomial_rings_eq_lem_1442 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have val_fld_4070 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have e1 : (q : ℝ) * (d * ((N : ℝ) * N + N * J)) ≤ q * d * (N * N + N) * J := by
      have h := le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ N * N) hJ1
      have h' := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ q * d)
      linarith only [h']
    have e2 := mul_le_mul_of_nonneg_right h_le_hyp_3118 h_lt_hyp_1466
    linarith only [h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, val_fld_2500, h_le_hyp_2026, h_step_hyp_54798, e1, e2]

end Arithmetic2.Roth.Subspace2
