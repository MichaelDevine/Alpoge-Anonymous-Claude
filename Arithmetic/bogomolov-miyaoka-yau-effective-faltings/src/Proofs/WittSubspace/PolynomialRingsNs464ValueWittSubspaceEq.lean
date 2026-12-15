module
public import Proofs.PolynomialRings.PolynomialRingsNs464WittSubspace270

@[expose] public section

noncomputable section
namespace Arithmetic2.PolynomialRingsNs264.PolynomialRingsNs464
open AbcStatement NumberField MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Arithmetic2.V.MatrixLinearNs1664

section Value
variable {G : ℕ → ℕ} {g₁ : ℕ} {τ K F : Type} [Field K] [Field F] {y : τ → K} (z : CoreArithmeticNs62 K F)

private theorem witt_subspace_eq_lem_2582 {c : K} (h : c ∈ z.A) : z.val c = z.φ ⟨c, h⟩ :=
  dite_eq_left_of_eq_true (eq_true h)

private theorem witt_subspace_eq_zero_lem_178 : z.val 1 = 1 := by rw [witt_subspace_eq_lem_2582 z (one_mem _)]; exact map_one z.φ

private theorem matrix_linear_eq_zero_lem_688 : z.val 0 = 0 := by rw [witt_subspace_eq_lem_2582 z (zero_mem _)]; exact map_zero z.φ

private theorem matrix_linear_eq_lem_4102 {a c : K} (ha : a ∈ z.A) (hc : c ∈ z.A) :
    z.val (a * c) = z.val a * z.val c := by
  rw [witt_subspace_eq_lem_2582 z ha, witt_subspace_eq_lem_2582 z hc, witt_subspace_eq_lem_2582 z (mul_mem ha hc), ← map_mul]; rfl

private theorem witt_subspace_ne_zero_lem_68 {a : K} (ha : a ∈ z.A) (ha' : a⁻¹ ∈ z.A) (h0 : a ≠ 0) :
    z.val a⁻¹ = (z.val a)⁻¹ ∧ z.val a ≠ 0 := by
  have h : z.val a * z.val a⁻¹ = 1 := by rw [← matrix_linear_eq_lem_4102 z ha ha', mul_inv_cancel₀ h0, witt_subspace_eq_zero_lem_178]
  exact ⟨(inv_eq_of_mul_eq_one_right h).symm, left_ne_zero_of_mul_eq_one h⟩

private theorem witt_subspace_eq_of_mvpoly_poly_lem_230 {σ : Type} (ξ : σ → K) (hξ : ∀ i, ξ i ∈ z.A) (p : MvPolynomial σ ℤ) :
    z.val (aeval ξ p) = aeval (fun i => z.val (ξ i)) p := by
  let h_mem_hyp_3112 : σ → z.A := fun i => ⟨ξ i, hξ i⟩
  have h1 : aeval ξ p = z.A.subtype (aeval h_mem_hyp_3112 p) := by
    simp only [aeval_def]
    rw [eval₂_comp_left, RingHom.ext_int (z.A.subtype.comp (algebraMap ℤ z.A)) (algebraMap ℤ K)]
    rfl
  have hmem : aeval ξ p ∈ z.A := by rw [h1]; exact (aeval h_mem_hyp_3112 p).2
  have h2 : (⟨aeval ξ p, hmem⟩ : z.A) = aeval h_mem_hyp_3112 p := Subtype.ext h1
  have h3 : (⇑z.φ ∘ h_mem_hyp_3112) = fun i => z.val (ξ i) := funext fun i => (witt_subspace_eq_lem_2582 z (hξ i)).symm
  rw [witt_subspace_eq_lem_2582 z hmem, h2]
  simp only [aeval_def]
  rw [eval₂_comp_left, RingHom.ext_int (z.φ.comp (algebraMap ℤ z.A)) (algebraMap ℤ F), h3]

theorem witt_subspace_mem_lem_362 (hG : CoreArithmeticNs3170 G) (hz : IsWittSubspaceMemPred14 (G g₁) y z) {c : K} (hc : AlgOfSize g₁ y c) :
    c ∈ z.A := by
  have hg : g₁ ≤ G g₁ := by
    have h1 : g₁ < (g₁ + 2) ^ (g₁ + 2) :=
      lt_of_lt_of_le (by omega : g₁ < g₁ + 2) (Nat.le_self_pow (by omega) _)
    exact (h1.trans_le (hG.2 g₁)).le
  obtain ⟨H, hH, ⟨hd, hs⟩, core_arithmetic_eq_lem_15176⟩ := hc
  exact hz c ⟨H, hH, ⟨hd.trans hg, hs.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, core_arithmetic_eq_lem_15176⟩

theorem witt_subspace_eq_lem_806 (hG : CoreArithmeticNs3170 G) (hz : IsWittSubspaceMemPred14 (G g₁) y z) {a c : K}
    (ha : AlgOfSize g₁ y a) (hc : AlgOfSize g₁ y c) : z.val (a * c) = z.val a * z.val c :=
  matrix_linear_eq_lem_4102 z (witt_subspace_mem_lem_362 z hG hz ha) (witt_subspace_mem_lem_362 z hG hz hc)

theorem witt_subspace_ne_zero_lem_44 (hG : CoreArithmeticNs3170 G) (hz : IsWittSubspaceMemPred14 (G g₁) y z) {c : K}
    (hc : AlgOfSize g₁ y c) (hci : AlgOfSize g₁ y c⁻¹) (h0 : c ≠ 0) :
    z.val c⁻¹ = (z.val c)⁻¹ ∧ z.val c ≠ 0 :=
  witt_subspace_ne_zero_lem_68 z (witt_subspace_mem_lem_362 z hG hz hc) (witt_subspace_mem_lem_362 z hG hz hci) h0

end Value

section WittSubspaceNs360
variable {F : Type} [Field F] [NumberField F]

private theorem witt_subspace_le_of_fin_place_lem_122 (w : FinitePlace F) (n : ℕ) : w (n : F) ≤ 1 := by
  have h : ((n : 𝓞 F) : F) = n := by simp
  rw [← h, ← FinitePlace.mk_maximalIdeal w, FinitePlace.mk_apply]
  exact FinitePlace.norm_le_one F w.maximalIdeal _

omit [NumberField F] in
private theorem inf_place_fin_place_eq_lem (w : InfinitePlace F) (n : ℕ) : w (n : F) = n := by
  rw [← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]

theorem witt_subspace_eq_of_fin_place_lem_80 (w : FinitePlace F) (S : ℝ) : matrixLinearDef_886 w.1 S = 1 := by
  have h : IsNonarchimedean (w.1 : F → ℝ) := fun a b => FinitePlace.add_le w a b
  simp only [matrixLinearDef_886, h, ite_true]

omit [NumberField F] in
theorem witt_subspace_eq_of_inf_place_lem_60 (w : InfinitePlace F) (S : ℝ) : matrixLinearDef_886 w.1 S = S := by
  suffices hn : ¬ IsNonarchimedean (w.1 : F → ℝ) by simp only [matrixLinearDef_886, hn, ite_false]
  intro h
  have h1 := h 1 1
  have h2 : w.1 ((1 : F) + 1) = 2 := by
    have := inf_place_fin_place_eq_lem w 2
    norm_num at this
    rw [one_add_one_eq_two]
    exact this
  rw [h2, map_one, max_self] at h1
  norm_num at h1

omit [NumberField F] in
theorem witt_subspace_le_of_inf_place_lem_50 (w : InfinitePlace F) {S R N : ℕ} (hS : S ≤ R) (hN : 0 < N)
    {a X : ℝ} (hX : 0 ≤ X) (h : w (N : F) * a ≤ matrixLinearDef_886 w.1 S * X) : a ≤ R * X := by
  rw [witt_subspace_eq_of_inf_place_lem_60, inf_place_fin_place_eq_lem] at h
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hSR : (S : ℝ) * X ≤ R * X := mul_le_mul_of_nonneg_right (by exact_mod_cast hS) hX
  rcases le_or_gt 0 a with ha | ha
  · nlinarith
  · nlinarith

private theorem witt_subspace_le_of_fin_place_lem_10 (w : FinitePlace F) {S N : ℕ} (hN : 0 < N) (h_le_hyp_12420 : N ≤ S) :
    w (S.factorial : F) ≤ w (N : F) := by
  obtain ⟨q, hq⟩ := Nat.dvd_factorial hN h_le_hyp_12420
  rw [hq, Nat.cast_mul, map_mul]
  calc w (N : F) * w (q : F) ≤ w (N : F) * 1 :=
        mul_le_mul_of_nonneg_left (witt_subspace_le_of_fin_place_lem_122 w q) (apply_nonneg _ _)
    _ = w (N : F) := mul_one _

theorem witt_subspace_le_of_fin_place_lem_128 (w : FinitePlace F) {S N : ℕ} (hN : 0 < N) (h_le_hyp_12420 : N ≤ S)
    {a X : ℝ} (ha : 0 ≤ a) (h : w (N : F) * a ≤ matrixLinearDef_886 w.1 S * X) : w (S.factorial : F) * a ≤ X := by
  rw [witt_subspace_eq_of_fin_place_lem_80, one_mul] at h
  exact (mul_le_mul_of_nonneg_right (witt_subspace_le_of_fin_place_lem_10 w hN h_le_hyp_12420) ha).trans h

theorem witt_subspace_eq_of_fin_place_lem_58 (w : FinitePlace F) {S : ℕ} (h : w (S.factorial : F) = 1)
    {N : ℕ} (hN : 0 < N) (h_le_hyp_12420 : N ≤ S) : w (N : F) = 1 :=
  le_antisymm (witt_subspace_le_of_fin_place_lem_122 w N) (h ▸ witt_subspace_le_of_fin_place_lem_10 w hN h_le_hyp_12420)

end WittSubspaceNs360

private theorem witt_subspace_eq_of_mvpoly_poly_lem_242 {σ L : Type} [CommRing L] {g : MvPolynomial σ ℤ} {d : ℕ}
    (hg : g.IsHomogeneous d) (c : L) (y : σ → L) :
    aeval (fun i => c * y i) g = c ^ d * aeval y g := by
  conv_lhs => rw [g.as_sum]
  conv_rhs => rw [g.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hd : ∑ i ∈ s.support, s i = d := by
    have := hg (mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  rw [aeval_monomial, aeval_monomial, Finsupp.prod, Finsupp.prod]
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd]
  ring
theorem witt_subspace_exists_of_fin_place_lem_16 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {P : Pair} {T : Fin P.n → Fin (P.M + 1)}
    {g₁ m k t N : ℕ} {u : Fin t → P.K} {f : Fin N → P.K} (log_height_finrank_log_le_lem_8 : Sized2 P T g₁ m k u f) {F : Type}
    [Field F] [NumberField F] (z : CoreArithmeticNs62 P.K F) (hz : IsWittSubspaceMemPred14 (G g₁) (P.x ∘ T) z)
    (w : FinitePlace F) (hD : ¬ WittSubspaceNs1084.IsInfPlaceFinPlaceFinPlaceExistsPred P (fun b => z.val (P.x b)) w) (b : Fin (P.M + 1))
    (hb : ∀ b', w (z.val (P.x b')) ≤ w (z.val (P.x b))) :
    ∃ j, aeval (fun i => P.x i / P.x b) (P.g j) ≠ 0 ∧
      w (z.val (aeval (fun i => P.x i / P.x b) (P.g j))⁻¹) ≤ 1 := by
  set y : Fin (P.M + 1) → F := fun b' => z.val (P.x b') with hy
  have hmem : ∀ {c : P.K}, AlgOfSize g₁ (P.x ∘ T) c → c ∈ z.A := fun hc =>
    witt_subspace_mem_lem_362 z hG hz hc
  obtain ⟨j, hj⟩ : ∃ j, ∀ b', w (y b') ^ P.deg j ≤ w (aeval y (P.g j)) := by
    simpa only [WittSubspaceNs1084.IsInfPlaceFinPlaceFinPlaceExistsPred, not_forall, not_exists, not_lt] using hD
  have hyb : 1 ≤ w (y b) := by
    have h0 := hb 0
    rwa [P.x_zero, witt_subspace_eq_zero_lem_178, map_one] at h0
  have h_ne_zero_hyp_1638 : y b ≠ 0 := by
    intro h
    rw [h, map_zero] at hyb
    norm_num at hyb
  have hinv : z.val (P.x b)⁻¹ = (y b)⁻¹ :=
    (witt_subspace_ne_zero_lem_68 z (hmem (log_height_finrank_log_le_lem_8.coord b).1) (hmem (log_height_finrank_log_le_lem_8.coord b).2) (P.x_ne b)).1
  have h_eq_hyp_4880 : ∀ i, z.val (P.x i / P.x b) = (y b)⁻¹ * y i := fun i => by
    rw [div_eq_mul_inv, matrix_linear_eq_lem_4102 z (hmem (log_height_finrank_log_le_lem_8.coord i).1) (hmem (log_height_finrank_log_le_lem_8.coord b).2), hinv, mul_comm]
  have zmodDef_48 :
      z.val (aeval (fun i => P.x i / P.x b) (P.g j)) = (y b)⁻¹ ^ P.deg j * aeval y (P.g j) := by
    rw [witt_subspace_eq_of_mvpoly_poly_lem_230 z _ (fun i => hmem (log_height_finrank_log_le_lem_8.ratio i b)) (P.g j)]
    simp only [h_eq_hyp_4880]
    exact witt_subspace_eq_of_mvpoly_poly_lem_242 (P.homogeneous j) _ y
  have matrix_linear_le_lem_796 : 1 ≤ w (z.val (aeval (fun i => P.x i / P.x b) (P.g j))) := by
    rw [zmodDef_48, map_mul, map_pow, map_inv₀]
    have hpos : 0 < w (y b) ^ P.deg j := pow_pos (lt_of_lt_of_le one_pos hyb) _
    rw [inv_pow, ← div_eq_inv_mul, one_le_div hpos]
    exact hj b
  have coeff_ne_zero_of_val_lem : aeval (fun i => P.x i / P.x b) (P.g j) ≠ 0 := by
    intro h
    rw [h, matrix_linear_eq_zero_lem_688, map_zero] at matrix_linear_le_lem_796
    norm_num at matrix_linear_le_lem_796
  refine ⟨j, coeff_ne_zero_of_val_lem, ?_⟩
  rw [(witt_subspace_ne_zero_lem_44 z hG hz (log_height_finrank_log_le_lem_8.form j b).1 (log_height_finrank_log_le_lem_8.form j b).2 coeff_ne_zero_of_val_lem).1, map_inv₀]
  exact inv_le_one_of_one_le₀ matrix_linear_le_lem_796

end Arithmetic2.PolynomialRingsNs264.PolynomialRingsNs464
