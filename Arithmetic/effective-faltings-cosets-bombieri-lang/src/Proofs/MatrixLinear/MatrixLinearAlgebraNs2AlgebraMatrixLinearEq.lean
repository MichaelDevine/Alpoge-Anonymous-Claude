module
public import Proofs.MatrixLinear.MatrixLinearNs12PolynomialRingsEq

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs12.MatrixLinearAlgebraNs2
open Module AbcStatement Filter Arithmetic2.V.MatrixLinearNs1664.WittSubspaceNs58

section Algebra
variable {K : Type} [Field K] [CharZero K]

theorem matrix_linear_eq_lem_13190 {ι : Type} [Fintype ι] (f g : ι → K) (v h : Derivation ℚ K K) :
    sumDef_378 f g (v + h) = sumDef_378 f g v + sumDef_378 f g h := by
  simp only [sumDef_378, Derivation.add_apply, add_div, mul_add, Finset.sum_add_distrib]

theorem matrix_linear_eq_zero_lem_382 {ι : Type} [Fintype ι] (f g : ι → K) (a : K) (v : Derivation ℚ K K) :
    sumDef_378 f g (a • v) = a * sumDef_378 f g v := by
  simp only [sumDef_378, Derivation.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem matrix_linear_eq_lem_13532 {ι : Type} [Fintype ι] (f g : ι → K) (v : Derivation ℚ K K) :
    sumDef_378 f g (-v) = -sumDef_378 f g v := by
  simp only [sumDef_378, Derivation.neg_apply, neg_div, mul_neg, Finset.sum_neg_distrib]

theorem matrix_linear_eq_of_submodule_lem_120 {ι ι' κ : Type} [Fintype ι] [Fintype ι'] {f g : ι → K} {f' g' : ι' → K}
    {b : κ → Derivation ℚ K K} (h : ∀ x, sumDef_378 f g (b x) = sumDef_378 f' g' (b x)) {v : Derivation ℚ K K}
    (core_arithmetic_eq_lem_15176 : v ∈ Submodule.span K (Set.range b)) : sumDef_378 f g v = sumDef_378 f' g' v := by
  induction core_arithmetic_eq_lem_15176 using Submodule.span_induction with
  | mem x hx => obtain ⟨y, rfl⟩ := hx; exact h y
  | zero => simp [sumDef_378]
  | add x y _ _ hx hy => rw [matrix_linear_eq_lem_13190, matrix_linear_eq_lem_13190, hx, hy]
  | smul a x _ hx => rw [matrix_linear_eq_zero_lem_382, matrix_linear_eq_zero_lem_382, hx]

theorem matrix_linear_eq_lem_9644 {n : ℕ} (f γ : Fin n → K) {l : Fin n} (hl : γ l ≠ 0) (v : Derivation ℚ K K) :
    sumDef_378 f γ v = γ l * sumDef_378 f (fun k => γ k / γ l) v := by
  simp only [sumDef_378, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by field_simp

theorem sum_eq_lem_2106 (bracket : MatrixLinearStruct192) {n : ℕ} (f γ e φ : Fin n → K) {l : Fin n} (hl : γ l ≠ 0)
    (he : ∀ k (D : Derivation ℚ K K), D (γ k / γ l) = e k * (D (φ k) / φ k)) (x y : Derivation ℚ K K)
    (hx : sumDef_378 f γ x = 0) (hy : sumDef_378 f γ y = 0) :
    sumDef_378 f γ ⁅x, y⁆ = ∑ k, γ l * e k * (x (f k) / f k * (y (φ k) / φ k) - x (φ k) / φ k * (y (f k) / f k)) := by
  have hx' : sumDef_378 f (fun k => γ k / γ l) x = 0 := by
    rw [matrix_linear_eq_lem_9644 f γ hl] at hx; exact (mul_eq_zero.1 hx).resolve_left hl
  have hy' : sumDef_378 f (fun k => γ k / γ l) y = 0 := by
    rw [matrix_linear_eq_lem_9644 f γ hl] at hy; exact (mul_eq_zero.1 hy).resolve_left hl
  rw [matrix_linear_eq_lem_9644 f γ hl, bracket K (Fin n) f _ x y hx' hy', submoduleSumDef_2, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [he k y, he k x]; ring

def IsMatrixLinearExistsPred114 {n : ℕ} (g : Fin n → K) (χ : Fin n → Fin 3) (k : Fin n) : K :=
  if χ k = 0 then 0 else if χ k = 1 then g k else 1 + g k

def matrixLinearDef_542 {n : ℕ} (f g : Fin n → K) (χ : Fin n → Fin 3) (k : Fin n) : K :=
  if χ k = 0 then f k else if χ k = 1 then g k else 1 + g k

theorem matrix_linear_eq_lem_4798 {n : ℕ} (f g : Fin n → K) (χ : Fin n → Fin 3) (k : Fin n)
    (h0 : χ k = 0 → g k = 0) (h1 : χ k = 1 → g k ≠ 0) (h2 : χ k ≠ 0 → χ k ≠ 1 → 1 + g k ≠ 0)
    (D : Derivation ℚ K K) : D (g k) = IsMatrixLinearExistsPred114 g χ k * (D (matrixLinearDef_542 f g χ k) / matrixLinearDef_542 f g χ k) := by
  unfold IsMatrixLinearExistsPred114 matrixLinearDef_542
  by_cases c0 : χ k = 0
  · simp [c0, h0 c0]
  by_cases c1 : χ k = 1
  · simp only [if_neg c0, if_pos c1]; field_simp [h1 c1]
  · simp only [if_neg c0, if_neg c1]
    have h := h2 c0 c1
    rw [map_add, Derivation.map_one_eq_zero, zero_add]
    field_simp

theorem matrix_linear_eq_zero_lem_484 {n : ℕ} (f g : Fin n → K) (χ : Fin n → Fin 3) (k : Fin n) :
    (χ k = 0 → IsMatrixLinearExistsPred114 g χ k = 0 ∧ matrixLinearDef_542 f g χ k = f k) ∧
    (χ k = 1 → IsMatrixLinearExistsPred114 g χ k = g k ∧ matrixLinearDef_542 f g χ k = g k) ∧
    (χ k = 2 → IsMatrixLinearExistsPred114 g χ k = 1 + g k ∧ matrixLinearDef_542 f g χ k = 1 + g k) := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> simp +decide [IsMatrixLinearExistsPred114, matrixLinearDef_542, h]

end Algebra

section CoreArithmeticNs908

theorem matrix_det_card_le_lem_14 {F ι κ : Type} [Field F] [Fintype κ] [DecidableEq κ] (w : AbsoluteValue F ℝ) (A : ι → κ → F) :
    0 ≤ combinatorics_graph_le_lem_16 w A :=
  Real.iSup_nonneg fun _ => w.nonneg _

theorem matrix_linear_eq_lem_5896 {w : AbsoluteValue ℚ ℝ} (hw : IsNonarchimedean w) {x : ℚ} (hx : w x < 1) :
    w (1 + x) = 1 := by
  have h1 : w (1 + x) ≤ 1 := (hw 1 x).trans (by rw [map_one]; exact max_le le_rfl hx.le)
  have h2 : (1 : ℝ) ≤ max (w (1 + x)) (w (-x)) := by
    have := hw (1 + x) (-x); rwa [add_neg_cancel_right, map_one] at this
  rw [map_neg_eq_map] at h2
  rcases le_max_iff.1 h2 with h | h
  · exact le_antisymm h1 h
  · exact absurd h (not_le.2 hx)

theorem matrix_linear_prop_of_matrix_det_lem_30 {ι κ τ : Type} [Fintype ι] [Fintype κ] [Fintype τ] [DecidableEq κ] (w : AbsoluteValue ℚ ℝ)
    (N : ℝ) (hN : ∀ (A : ι → κ ⊕ Unit → ℚ) (c : Unit → τ → ℚ) (l : τ → ι), 0 < combinatorics_graph_le_lem_16 w A →
      (∀ b t, w (c b t) ≤ 1) → (∀ b a, ∑ t, c b t * A (l t) (.inl a) = 0) →
      w (Matrix.of fun b a => ∑ t, c b t * A (l t) (.inr a)).det * combinatorics_graph_le_lem_16 w (fun α => A α ∘ .inl) ≤
        matrixLinearDef_886 w N * combinatorics_graph_le_lem_16 w A)
    (A : ι → κ ⊕ Unit → ℚ) (γ : τ → ℚ) (l : τ → ι) (ρ : ℚ) (B : ℝ) (hA : 0 < combinatorics_graph_le_lem_16 w A) (hρ : ρ ≠ 0)
    (hγ : ∀ k, w (γ k) ≤ w ρ) (h_eq_hyp_7468 : w ρ ≤ B) (det_exists_lem_30 : ∀ a, ∑ k, γ k * A (l k) (.inl a) = 0) :
    w (∑ k, γ k * A (l k) (.inr ())) * combinatorics_graph_le_lem_16 w (fun α => A α ∘ .inl) ≤ matrixLinearDef_886 w N * B * combinatorics_graph_le_lem_16 w A := by
  have h_norm_lt_hyp_30 : 0 < w ρ := w.pos_iff.2 hρ
  have hsum : ∀ x, ∑ k, γ k / ρ * A (l k) x = (∑ k, γ k * A (l k) x) / ρ := fun x => by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun k _ => by ring
  have h := hN A (fun _ k => γ k / ρ) l hA
    (fun _ k => by rw [map_div₀, div_le_one h_norm_lt_hyp_30]; exact hγ k)
    (fun _ a => by rw [hsum, det_exists_lem_30 a, zero_div])
  rw [Matrix.det_unique, Matrix.of_apply, hsum, map_div₀] at h
  set S := w (∑ k, γ k * A (l k) (.inr ()))
  set V₁ := combinatorics_graph_le_lem_16 w (fun α => A α ∘ .inl)
  have hV₁ : 0 ≤ V₁ := matrix_det_card_le_lem_14 w _
  have hS : 0 ≤ S := w.nonneg _
  have hs : 0 ≤ matrixLinearDef_886 w N := by
    by_contra hneg
    have h0 : 0 ≤ S / w ρ * V₁ := by positivity
    nlinarith [mul_neg_of_neg_of_pos (not_le.1 hneg) hA]
  calc S * V₁ = w ρ * (S / w ρ * V₁) := by field_simp
    _ ≤ w ρ * (matrixLinearDef_886 w N * combinatorics_graph_le_lem_16 w A) := mul_le_mul_of_nonneg_left h h_norm_lt_hyp_30.le
    _ ≤ B * (matrixLinearDef_886 w N * combinatorics_graph_le_lem_16 w A) := mul_le_mul_of_nonneg_right h_eq_hyp_7468 (mul_nonneg hs hA.le)
    _ = matrixLinearDef_886 w N * B * combinatorics_graph_le_lem_16 w A := by ring

theorem matrix_linear_prop_of_matrix_det_lem_72 {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] [DecidableEq κ] [DecidableEq μ] {n : ℕ}
    (w : AbsoluteValue ℚ ℝ) (N : ℝ)
    (hN : ∀ (A : ι → κ ⊕ μ → ℚ) (c : Fin n ⊕ Fin n → ℚ) (l r : Fin n ⊕ Fin n → ι), 0 < combinatorics_graph_le_lem_16 w A →
      (∀ t, w (c t) ≤ 1) →
      (∀ a x, ∑ t, c t * A (l t) (.inl a) * A (r t) x = 0 ∧ ∑ t, c t * A (l t) x * A (r t) (.inl a) = 0) →
      w (Matrix.of fun a b => ∑ t, c t * A (l t) (.inr a) * A (r t) (.inr b)).det *
        combinatorics_graph_le_lem_16 w (fun α => A α ∘ .inl) ^ 2 ≤ matrixLinearDef_886 w N * combinatorics_graph_le_lem_16 w A ^ 2)
    (A : ι → κ ⊕ μ → ℚ) (C : Fin n → ℚ) (mvpoly_poly_le_of_submodule_lem h_step_hyp_9190 : Fin n → ι) (ρ : ℚ) (B : ℝ) (hA : 0 < combinatorics_graph_le_lem_16 w A) (hρ : ρ ≠ 0)
    (hC : ∀ k, w (C k) ≤ w ρ) (h_eq_hyp_7468 : w ρ ≤ B)
    (h_integral_hyp_2 : ∀ a x, ∑ k, (C k * A (mvpoly_poly_le_of_submodule_lem k) (.inl a) * A (h_step_hyp_9190 k) x - C k * A (h_step_hyp_9190 k) (.inl a) * A (mvpoly_poly_le_of_submodule_lem k) x) = 0 ∧
      ∑ k, (C k * A (mvpoly_poly_le_of_submodule_lem k) x * A (h_step_hyp_9190 k) (.inl a) - C k * A (h_step_hyp_9190 k) x * A (mvpoly_poly_le_of_submodule_lem k) (.inl a)) = 0) :
    w (Matrix.of fun a b => ∑ k, (C k * A (mvpoly_poly_le_of_submodule_lem k) (.inr a) * A (h_step_hyp_9190 k) (.inr b) -
        C k * A (h_step_hyp_9190 k) (.inr a) * A (mvpoly_poly_le_of_submodule_lem k) (.inr b))).det * combinatorics_graph_le_lem_16 w (fun α => A α ∘ .inl) ^ 2 ≤
      matrixLinearDef_886 w N * B ^ Fintype.card μ * combinatorics_graph_le_lem_16 w A ^ 2 := by
  have h_norm_lt_hyp_30 : 0 < w ρ := w.pos_iff.2 hρ
  set c : Fin n ⊕ Fin n → ℚ := Sum.elim (fun k => C k / ρ) fun k => -(C k / ρ)
  set l : Fin n ⊕ Fin n → ι := Sum.elim mvpoly_poly_le_of_submodule_lem h_step_hyp_9190
  set r : Fin n ⊕ Fin n → ι := Sum.elim h_step_hyp_9190 mvpoly_poly_le_of_submodule_lem
  have key : ∀ x y, ∑ t, c t * A (l t) x * A (r t) y =
      (∑ k, (C k * A (mvpoly_poly_le_of_submodule_lem k) x * A (h_step_hyp_9190 k) y - C k * A (h_step_hyp_9190 k) x * A (mvpoly_poly_le_of_submodule_lem k) y)) / ρ := fun x y => by
    simp only [c, l, r, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    rw [Finset.sum_div, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have h := hN A c l r hA
    (fun t => by
      rcases t with k | k
      · simp only [c, Sum.elim_inl]; rw [map_div₀, div_le_one h_norm_lt_hyp_30]; exact hC k
      · simp only [c, Sum.elim_inr]; rw [map_neg_eq_map, map_div₀, div_le_one h_norm_lt_hyp_30]; exact hC k)
    (fun a x => ⟨by rw [key, (h_integral_hyp_2 a x).1, zero_div], by rw [key, (h_integral_hyp_2 a x).2, zero_div]⟩)
  set M := Matrix.of fun a b => ∑ k, (C k * A (mvpoly_poly_le_of_submodule_lem k) (.inr a) * A (h_step_hyp_9190 k) (.inr b) -
    C k * A (h_step_hyp_9190 k) (.inr a) * A (mvpoly_poly_le_of_submodule_lem k) (.inr b))
  have hM : (Matrix.of fun a b => ∑ t, c t * A (l t) (.inr a) * A (r t) (.inr b)) = ρ⁻¹ • M := by
    ext a b; simp only [Matrix.of_apply, key, Matrix.smul_apply, smul_eq_mul, M]; ring
  rw [hM, Matrix.det_smul, map_mul, map_pow, map_inv₀] at h
  set S := w M.det
  set V₁ := combinatorics_graph_le_lem_16 w (fun α => A α ∘ .inl)
  have hV₁ : 0 ≤ V₁ ^ 2 := sq_nonneg _
  have hS : 0 ≤ S := w.nonneg _
  have hp : 0 < w ρ ^ Fintype.card μ := pow_pos h_norm_lt_hyp_30 _
  have hs : 0 ≤ matrixLinearDef_886 w N := by
    by_contra hneg
    have h0 : 0 ≤ (w ρ)⁻¹ ^ Fintype.card μ * S * V₁ ^ 2 := by positivity
    nlinarith [mul_neg_of_neg_of_pos (not_le.1 hneg) (pow_pos hA 2)]
  calc S * V₁ ^ 2 = w ρ ^ Fintype.card μ * ((w ρ)⁻¹ ^ Fintype.card μ * S * V₁ ^ 2) := by
        rw [inv_pow]; field_simp
    _ ≤ w ρ ^ Fintype.card μ * (matrixLinearDef_886 w N * combinatorics_graph_le_lem_16 w A ^ 2) := mul_le_mul_of_nonneg_left h hp.le
    _ ≤ B ^ Fintype.card μ * (matrixLinearDef_886 w N * combinatorics_graph_le_lem_16 w A ^ 2) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h_norm_lt_hyp_30.le h_eq_hyp_7468 _) (mul_nonneg hs (pow_pos hA 2).le)
    _ = matrixLinearDef_886 w N * B ^ Fintype.card μ * combinatorics_graph_le_lem_16 w A ^ 2 := by ring

end CoreArithmeticNs908

section Values
variable (𝒮 : MatrixLinearNs708)

theorem sum_eq_lem_1676 (values : SchemesCurvesNs258) {τ : Type} [Fintype τ] (a b : τ → 𝒮.𝔸.L) :
    ∀ᶠ i in 𝒮.U, 𝒮.𝔸.val i (∑ k, a k * b k) = ∑ k, 𝒮.𝔸.val i (a k) * 𝒮.𝔸.val i (b k) := by
  have h := (values 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸).2.2.2.2.2.2.1 (Bool × τ)
    (fun p => if p.1 then a p.2 else b p.2) (∑ k, MvPolynomial.X (true, k) * MvPolynomial.X (false, k))
  simpa using h

theorem sum_eq_lem_562 (values : SchemesCurvesNs258) {τ : Type} [Fintype τ] (a b c d e : τ → 𝒮.𝔸.L) :
    ∀ᶠ i in 𝒮.U, 𝒮.𝔸.val i (∑ k, (a k * b k * c k - a k * d k * e k)) =
      ∑ k, (𝒮.𝔸.val i (a k) * 𝒮.𝔸.val i (b k) * 𝒮.𝔸.val i (c k) -
        𝒮.𝔸.val i (a k) * 𝒮.𝔸.val i (d k) * 𝒮.𝔸.val i (e k)) := by
  have h := (values 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸).2.2.2.2.2.2.1 (Fin 5 × τ) (fun p => ![a, b, c, d, e] p.1 p.2)
    (∑ k, (MvPolynomial.X (0, k) * MvPolynomial.X (1, k) * MvPolynomial.X (2, k) -
      MvPolynomial.X (0, k) * MvPolynomial.X (3, k) * MvPolynomial.X (4, k)))
  simpa using h

theorem matrix_linear_eq_of_prime_lem (X : MatrixLinearNs598 𝒮) {κ : Type} (Φ : Finset X.K) (v : κ → Derivation ℚ X.K X.K) (i : ℕ)
    (w : Option Nat.Primes) {f : X.K} (hf : f ∈ Φ) (h : X.MatrixLinearNs2364 i w f) (a : κ) :
    polynomial_rings_eq_lem_4394 X Φ (matrixLinearDef_634 X v) i w ⟨f, hf⟩ a = 𝒮.𝔸.val i (X.ι (v a f / f)) := by
  unfold polynomial_rings_eq_lem_4394; exact if_pos h

theorem log_sum_eq_lem_10 (X : MatrixLinearNs598 𝒮) {κ : Type} [Fintype κ] [DecidableEq κ] (Φ : Finset X.K)
    (u : κ → Derivation ℚ X.K X.K) (i : ℕ) :
    (∑ᶠ w, Real.log (combinatorics_graph_le_lem_16 (norm_iff_lem w) (polynomial_rings_eq_lem_4394 X Φ (matrixLinearDef_634 X u) i w) ^ 2)) / 𝒮.J i =
      2 * (matrixLinearDef_1496 X Φ u i / 𝒮.J i) := by
  simp only [Real.log_pow, matrixLinearDef_1496]
  rw [← mul_finsum]; push_cast; ring

end Values

end Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs12.MatrixLinearAlgebraNs2

namespace Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs12
open Module AbcStatement Filter Arithmetic2.V.MatrixLinearNs1664.WittSubspaceNs58 MatrixLinearAlgebraNs2

theorem witt_subspace_eq_lem_1968 : WittSubspaceNs1070 := by
  intro values card_le_lem_860 val_fld_2906 val_fld_5104 forms h_step_hyp_32452 bracket 𝒮 X Φ n r c r' f₀ g₀ b v t μ 𝒯 hΦ hb core_arithmetic_eq_lem_15176 ht h_mem_hyp_2074
    hinv det_exists_lem_30 hlast h_integral_hyp_2 diff_det_eq_of_matrix_lem_6 h_step_hyp_14498 h_step_hyp_47216
  classical
  obtain ⟨hq, -, -, coeff_ne_zero_of_val_lem, -, -, -, h_det_ne_zero_hyp_36⟩ := values 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸
  obtain ⟨matrix_linear_eq_lem_8968, hnon, -⟩ := card_le_lem_860
  have hb₁ : WittSubspaceNs64 X fun x : Fin r ⊕ Fin c => b (.inl x) :=
    ⟨fun _ => hb.1 _, hb.2.comp Sum.inl Sum.inl_injective⟩
  have hu : WittSubspaceNs64 X fun a : Fin r => b (.inl (.inl a)) :=
    ⟨fun _ => hb.1 _, hb.2.comp (fun a : Fin r => Sum.inl (Sum.inl a)) (Sum.inl_injective.comp Sum.inl_injective)⟩
  obtain ⟨hV, h_tendsto_hyp_72⟩ := val_fld_2906 𝒮 X Φ _ b r' v hΦ hb core_arithmetic_eq_lem_15176 h_mem_hyp_2074
  obtain ⟨hV₁, h_step_hyp_62850⟩ := val_fld_2906 𝒮 X Φ _ (fun x : Fin r ⊕ Fin c => b (.inl x)) (r + c)
    (fun j => b (.inl (finSumFinEquiv.symm j))) hΦ hb₁
    ⟨fun _ => hb₁.1 _, hb₁.2.comp _ finSumFinEquiv.symm.injective⟩
    (congrArg (Submodule.span X.K) (finSumFinEquiv.symm.surjective.range_comp _).symm)
  obtain ⟨h_step_hyp_53970, h_step_hyp_6470⟩ := val_fld_2906 𝒮 X Φ _ (fun a : Fin r => b (.inl (.inl a))) r
    (fun a => b (.inl (.inl a))) hΦ hu hu rfl
  obtain ⟨N₁, hN₁⟩ := forms Φ (Fin r ⊕ Fin c) Unit (Fin n)
  obtain ⟨N₂, hN₂⟩ := h_step_hyp_32452 Φ (Fin r) (Fin c) (Fin n ⊕ Fin n)
  have h_step_hyp_48690 : ∀ p ∈ 𝒯, ∀ z ∈ Submodule.span X.K (Set.range b), sumDef_378 p.1 p.2 z = sumDef_378 f₀ g₀ z :=
    fun p hp _ hz => matrix_linear_eq_of_submodule_lem_120 (h_step_hyp_14498 p hp).1 hz
  have hmem : ∀ x y : Fin r ⊕ Fin c, ⁅b (.inl x), b (.inl y)⁆ ∈ Submodule.span X.K (Set.range b) := fun x y =>
    hinv _ (Submodule.subset_span ⟨_, rfl⟩) _ (Submodule.subset_span ⟨_, rfl⟩)
  have h_step_hyp_55884 : ∀ p ∈ 𝒯, ∀ x, sumDef_378 p.1 p.2 (b (.inl x)) = 0 := fun p hp x => ((h_step_hyp_14498 p hp).1 _).trans (det_exists_lem_30 x)
  have matrixLinearDef_1242 : ∀ p ∈ 𝒯, ∀ z, ∑ k, t * X.ι (p.2 k) * X.ι (b z (p.1 k) / p.1 k) =
      t * X.ι (sumDef_378 f₀ g₀ (b z)) := by
    intro p hp z
    rw [← (h_step_hyp_14498 p hp).1 z, sumDef_378, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_mul]; ring
  obtain ⟨C, hC⟩ : ∃ C : (Fin n → X.K) × (Fin n → X.K) → Fin n → (Fin n → Fin 3) → Fin n → 𝒮.𝔸.L,
      C = fun p l χ k => t * X.ι (p.2 l * IsMatrixLinearExistsPred114 (fun k => p.2 k / p.2 l) χ k) := ⟨_, rfl⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : (Fin n → X.K) × (Fin n → X.K) → Fin n → (Fin n → Fin 3) → Fin n → X.K,
      φ = fun p l χ k => matrixLinearDef_542 p.1 (fun k => p.2 k / p.2 l) χ k := ⟨_, rfl⟩
  have h_mem_hyp_4234 : ∀ p ∈ 𝒯, ∀ (l : Fin n) (χ : Fin n → Fin 3), p.2 l ≠ 0 →
      (∀ k, χ k = 0 → p.2 k / p.2 l = 0) → (∀ k, χ k = 1 → p.2 k / p.2 l ≠ 0) →
      (∀ k, χ k ≠ 0 → χ k ≠ 1 → 1 + p.2 k / p.2 l ≠ 0) → ∀ x y : Fin r ⊕ Fin c,
      ∑ k, (C p l χ k * X.ι (b (.inl x) (p.1 k) / p.1 k) * X.ι (b (.inl y) (φ p l χ k) / φ p l χ k) -
        C p l χ k * X.ι (b (.inl x) (φ p l χ k) / φ p l χ k) * X.ι (b (.inl y) (p.1 k) / p.1 k)) =
        t * X.ι (sumDef_378 f₀ g₀ ⁅b (.inl x), b (.inl y)⁆) := by
    intro p hp l χ hl h0 h1 h2 x y
    subst hC hφ
    rw [← h_step_hyp_48690 p hp _ (hmem x y), sum_eq_lem_2106 bracket p.1 p.2 _ _ hl
      (fun k D => matrix_linear_eq_lem_4798 p.1 (fun k => p.2 k / p.2 l) χ k (h0 k) (h1 k) (h2 k) D) _ _
      (h_step_hyp_55884 p hp x) (h_step_hyp_55884 p hp y), map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by simp only [map_mul, map_sub]; ring
  obtain ⟨IsExpNormAbsExistsPred2, h_step_hyp_51416⟩ : ∃ IsExpNormAbsExistsPred2 : Matrix (Fin c) (Fin c) 𝒮.𝔸.L,
      IsExpNormAbsExistsPred2 = Matrix.of fun a a' => t * X.ι (sumDef_378 f₀ g₀ ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆) := ⟨_, rfl⟩
  have hML : IsExpNormAbsExistsPred2.det =
      t ^ c * X.ι (Matrix.of fun a a' => sumDef_378 f₀ g₀ ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆).det := by
    have h : IsExpNormAbsExistsPred2 = t • X.ι.mapMatrix (Matrix.of fun a a' => sumDef_378 f₀ g₀ ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆) := by
      ext a a'; simp [h_step_hyp_51416]
    rw [h, Matrix.det_smul, Fintype.card_fin, RingHom.map_det]
  have PolynomialRingsNs1206 : ∀ᶠ i in 𝒮.U, 𝒮.𝔸.val i 0 = 0 := (hq 0).mono fun i h => by simpa using h
  have h_eventually_hyp_150 : ∀ᶠ i in 𝒮.U, ∀ p ∈ 𝒯, ∀ k, t * X.ι (p.2 k) ≠ 0 → 𝒮.𝔸.val i (t * X.ι (p.2 k)) ≠ 0 :=
    (eventually_all_finset 𝒯).2 fun p _ => eventually_all.2 fun k => by
      by_cases h0 : t * X.ι (p.2 k) = 0
      · exact Eventually.of_forall fun i h => (h h0).elim
      · exact (coeff_ne_zero_of_val_lem _ h0).mono fun i hi _ => hi
  have contDef_52 : ∀ᶠ i in 𝒮.U, ∀ p ∈ 𝒯, ∀ z, 𝒮.𝔸.val i (∑ k, t * X.ι (p.2 k) * X.ι (b z (p.1 k) / p.1 k)) =
      ∑ k, 𝒮.𝔸.val i (t * X.ι (p.2 k)) * 𝒮.𝔸.val i (X.ι (b z (p.1 k) / p.1 k)) :=
    (eventually_all_finset 𝒯).2 fun p _ => eventually_all.2 fun z => sum_eq_lem_1676 𝒮 values _ _
  have h_eventually_hyp_28 : ∀ᶠ i in 𝒮.U, ∀ p ∈ 𝒯, ∀ k l, 𝒮.𝔸.val i (t * X.ι (p.2 l) * X.ι (p.2 k / p.2 l)) =
      𝒮.𝔸.val i (t * X.ι (p.2 l)) * 𝒮.𝔸.val i (X.ι (p.2 k / p.2 l)) :=
    (eventually_all_finset 𝒯).2 fun p _ => eventually_all.2 fun k => eventually_all.2 fun l => 𝒮.𝔸.val_mul _ _
  have h_eventually_hyp : ∀ᶠ i in 𝒮.U, ∀ p ∈ 𝒯, ∀ k l,
      𝒮.𝔸.val i (1 + X.ι (p.2 k / p.2 l)) = 1 + 𝒮.𝔸.val i (X.ι (p.2 k / p.2 l)) :=
    (eventually_all_finset 𝒯).2 fun p _ => eventually_all.2 fun k => eventually_all.2 fun l =>
      (𝒮.𝔸.val_add 1 _).mp (𝒮.𝔸.val_one.mono fun i h1 h => by rw [h, h1])
  have h_eventually_hyp_142 : ∀ᶠ i in 𝒮.U, ∀ p ∈ 𝒯, ∀ k l, 𝒮.𝔸.val i (t * X.ι (p.2 l) + t * X.ι (p.2 k)) =
      𝒮.𝔸.val i (t * X.ι (p.2 l)) + 𝒮.𝔸.val i (t * X.ι (p.2 k)) :=
    (eventually_all_finset 𝒯).2 fun p _ => eventually_all.2 fun k => eventually_all.2 fun l => 𝒮.𝔸.val_add _ _
  have h_eventually_hyp_82 : ∀ᶠ i in 𝒮.U, ∀ p ∈ 𝒯, ∀ (l : Fin n) (χ : Fin n → Fin 3) (x y : Fin r ⊕ Fin c),
      𝒮.𝔸.val i (∑ k, (C p l χ k * X.ι (b (.inl x) (p.1 k) / p.1 k) *
          X.ι (b (.inl y) (φ p l χ k) / φ p l χ k) -
        C p l χ k * X.ι (b (.inl x) (φ p l χ k) / φ p l χ k) * X.ι (b (.inl y) (p.1 k) / p.1 k))) =
      ∑ k, (𝒮.𝔸.val i (C p l χ k) * 𝒮.𝔸.val i (X.ι (b (.inl x) (p.1 k) / p.1 k)) *
          𝒮.𝔸.val i (X.ι (b (.inl y) (φ p l χ k) / φ p l χ k)) -
        𝒮.𝔸.val i (C p l χ k) * 𝒮.𝔸.val i (X.ι (b (.inl x) (φ p l χ k) / φ p l χ k)) *
          𝒮.𝔸.val i (X.ι (b (.inl y) (p.1 k) / p.1 k))) :=
    (eventually_all_finset 𝒯).2 fun p _ => eventually_all.2 fun l => eventually_all.2 fun χ =>
      eventually_all.2 fun x => eventually_all.2 fun y => sum_eq_lem_562 𝒮 values _ _ _ _ _
  have h_det_eventually_hyp : ∀ᶠ i in 𝒮.U, 𝒮.𝔸.val i IsExpNormAbsExistsPred2.det = (IsExpNormAbsExistsPred2.map (𝒮.𝔸.val i)).det := h_det_ne_zero_hyp_36 (Fin c) IsExpNormAbsExistsPred2
  have IsCompactNormExistsPred : ∀ᶠ i in 𝒮.U, ∀ w,
      padicNormAbsPrimeDef w (𝒮.𝔸.val i (t * X.ι (sumDef_378 f₀ g₀ (b (.inr ()))))) *
          combinatorics_graph_le_lem_16 (norm_iff_lem w) (polynomial_rings_eq_lem_4394 X Φ (matrixLinearDef_634 X fun x : Fin r ⊕ Fin c => b (.inl x)) i w) ≤
        matrixLinearDef_886 (norm_iff_lem w) N₁ * bound 𝒮 μ i w ^ 1 * combinatorics_graph_le_lem_16 (norm_iff_lem w) (polynomial_rings_eq_lem_4394 X Φ (matrixLinearDef_634 X b) i w) ∧
      padicNormAbsPrimeDef w (𝒮.𝔸.val i
          (t ^ c * X.ι (Matrix.of fun a a' => sumDef_378 f₀ g₀ ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆).det)) *
          combinatorics_graph_le_lem_16 (norm_iff_lem w) (polynomial_rings_eq_lem_4394 X Φ (matrixLinearDef_634 X fun a : Fin r => b (.inl (.inl a))) i w) ^ 2 ≤
        matrixLinearDef_886 (norm_iff_lem w) N₂ * bound 𝒮 μ i w ^ c *
          combinatorics_graph_le_lem_16 (norm_iff_lem w) (polynomial_rings_eq_lem_4394 X Φ (matrixLinearDef_634 X fun x : Fin r ⊕ Fin c => b (.inl x)) i w) ^ 2 := by
    filter_upwards [h_step_hyp_47216, PolynomialRingsNs1206, h_eventually_hyp_150, contDef_52, h_eventually_hyp_28, h_eventually_hyp, h_eventually_hyp_142, h_eventually_hyp_82, h_det_eventually_hyp, hV, hV₁] with
      i hs e0 h_step_hyp_47232 h_step_hyp_42102 h_eventually_hyp_182 h_step_hyp_2482 prop_fld_132 h_step_hyp_39916 h_eventually_hyp_132 h_eq_hyp_7176 h_step_hyp_57106
    intro w
    obtain ⟨p, hp, h_eq_hyp_6708⟩ := hs w
    obtain ⟨k₀, hk₀⟩ : ∃ k, p.2 k ≠ 0 := by
      by_contra hcon; push_neg at hcon
      apply hlast; rw [← (h_step_hyp_14498 p hp).1]; simp [sumDef_378, hcon]
    obtain ⟨l, -, hl⟩ := Finset.exists_max_image Finset.univ
      (fun k => norm_iff_lem w (𝒮.𝔸.val i (t * X.ι (p.2 k)))) ⟨k₀, Finset.mem_univ _⟩
    have hle : ∀ k, norm_iff_lem w (𝒮.𝔸.val i (t * X.ι (p.2 k))) ≤ norm_iff_lem w (𝒮.𝔸.val i (t * X.ι (p.2 l))) :=
      fun k => hl k (Finset.mem_univ _)
    have h_lt_hyp_184 : 0 < norm_iff_lem w (𝒮.𝔸.val i (t * X.ι (p.2 l))) :=
      lt_of_lt_of_le ((norm_iff_lem w).pos_iff.2 (h_step_hyp_47232 p hp k₀ (mul_ne_zero ht ((map_ne_zero _).2 hk₀)))) (hle k₀)
    have hρ : 𝒮.𝔸.val i (t * X.ι (p.2 l)) ≠ 0 := (norm_iff_lem w).pos_iff.1 h_lt_hyp_184
    have h_ne_zero_hyp_1462 : p.2 l ≠ 0 := by
      intro h0; apply hρ; rw [h0, map_zero, mul_zero, e0]
    have h_eq_hyp_7468 : norm_iff_lem w (𝒮.𝔸.val i (t * X.ι (p.2 l))) ≤ bound 𝒮 μ i w := by rw [matrix_linear_eq_lem_8968]; exact (h_eq_hyp_6708 l).2.2
    have hA : ∀ z, ∑ k, 𝒮.𝔸.val i (t * X.ι (p.2 k)) * polynomial_rings_eq_lem_4394 X Φ (matrixLinearDef_634 X b) i w ⟨p.1 k, (h_eq_hyp_6708 k).1⟩ z =
        𝒮.𝔸.val i (t * X.ι (sumDef_378 f₀ g₀ (b z))) := fun z => by
      rw [← matrixLinearDef_1242 p hp z, h_step_hyp_42102 p hp z]
      exact Finset.sum_congr rfl fun k _ => by simp only [matrix_linear_eq_of_prime_lem 𝒮 X Φ b i w (h_eq_hyp_6708 k).1 (h_eq_hyp_6708 k).2.1]
    refine ⟨?_, ?_⟩
    ·
      have h := matrix_linear_prop_of_matrix_det_lem_30 (norm_iff_lem w) N₁ (hN₁ ℚ (norm_iff_lem w)) (polynomial_rings_eq_lem_4394 X Φ (matrixLinearDef_634 X b) i w)
        (fun k => 𝒮.𝔸.val i (t * X.ι (p.2 k))) (fun k => ⟨p.1 k, (h_eq_hyp_6708 k).1⟩) _ _ (h_eq_hyp_7176.1 w) hρ hle h_eq_hyp_7468
        (fun a => (hA (.inl a)).trans (by rw [det_exists_lem_30 a, map_zero, mul_zero, e0]))
      rw [hA, matrix_linear_eq_lem_8968] at h
      rw [pow_one]; exact h
    ·
      obtain ⟨χ, hχ⟩ : ∃ χ : Fin n → Fin 3, χ = fun k =>
          if p.2 k / p.2 l = 0 then 0 else if X.MatrixLinearNs2364 i w (p.2 k / p.2 l) then 1 else 2 := ⟨_, rfl⟩
      have h_mem_hyp_3830 : ∀ k, (χ k = 0 ∧ p.2 k / p.2 l = 0) ∨
          (χ k = 1 ∧ p.2 k / p.2 l ≠ 0 ∧ X.MatrixLinearNs2364 i w (p.2 k / p.2 l)) ∨
          (χ k = 2 ∧ p.2 k / p.2 l ≠ 0 ∧ ¬ X.MatrixLinearNs2364 i w (p.2 k / p.2 l)) := by
        intro k; subst hχ
        by_cases h0 : p.2 k / p.2 l = 0
        · exact Or.inl ⟨by simp only [if_pos h0], h0⟩
        · by_cases h1 : X.MatrixLinearNs2364 i w (p.2 k / p.2 l)
          · exact Or.inr (Or.inl ⟨by simp only [if_neg h0, if_pos h1], h0, h1⟩)
          · exact Or.inr (Or.inr ⟨by simp only [if_neg h0, if_neg h1], h0, h1⟩)
      have ex := fun k => matrix_linear_eq_zero_lem_484 p.1 (fun k => p.2 k / p.2 l) χ k
      have h_step_hyp_53510 : ∀ k, C p l χ k = t * X.ι (p.2 l * IsMatrixLinearExistsPred114 (fun k => p.2 k / p.2 l) χ k) :=
        fun k => by rw [hC]
      have h_eq_hyp_1516 : ∀ k, φ p l χ k = matrixLinearDef_542 p.1 (fun k => p.2 k / p.2 l) χ k := fun k => by rw [hφ]
      have norm_le_lem_26 : ∀ k, ¬ X.MatrixLinearNs2364 i w (p.2 k / p.2 l) →
          (∃ q, w = some q) ∧ 1 + p.2 k / p.2 l ∈ Φ ∧ X.MatrixLinearNs2364 i w (1 + p.2 k / p.2 l) ∧
            1 + p.2 k / p.2 l ≠ 0 := by
        intro k hna
        simp only [MatrixLinearNs598.MatrixLinearNs2364, not_forall] at hna
        obtain ⟨q, hwq, _, hne1⟩ := hna
        subst hwq
        have hmul := h_eventually_hyp_182 p hp k l
        rw [mul_assoc, ← map_mul, mul_div_cancel₀ _ h_ne_zero_hyp_1462] at hmul
        have hg1 : norm_iff_lem (some q) (𝒮.𝔸.val i (X.ι (p.2 k / p.2 l))) ≤ 1 := by
          have h := hle k
          rw [hmul, map_mul] at h
          exact (mul_le_iff_le_one_right h_lt_hyp_184).1 h
        have hlt : norm_iff_lem (some q) (𝒮.𝔸.val i (X.ι (p.2 k / p.2 l))) < 1 :=
          lt_of_le_of_ne hg1 (by rw [matrix_linear_eq_lem_8968]; exact hne1)
        have h1 : norm_iff_lem (some q) (𝒮.𝔸.val i (X.ι (1 + p.2 k / p.2 l))) = 1 := by
          rw [map_add, map_one, h_step_hyp_2482 p hp k l]; exact matrix_linear_eq_lem_5896 (hnon q) hlt
        have h_step_hyp_11710 : 1 + p.2 k / p.2 l ≠ 0 := by
          intro h0; rw [h0, map_zero, e0, map_zero] at h1; exact zero_ne_one h1
        refine ⟨⟨q, rfl⟩, ((h_step_hyp_14498 p hp).2 k l).2.resolve_left h_step_hyp_11710, ?_, h_step_hyp_11710⟩
        intro q' hq' _
        cases hq'
        rw [← matrix_linear_eq_lem_8968]; exact h1
      have h0 : ∀ k, χ k = 0 → p.2 k / p.2 l = 0 := fun k h => by
        rcases h_mem_hyp_3830 k with ⟨_, hg⟩ | ⟨h', -⟩ | ⟨h', -⟩
        · exact hg
        · exact absurd (h.symm.trans h') (by decide)
        · exact absurd (h.symm.trans h') (by decide)
      have h1 : ∀ k, χ k = 1 → p.2 k / p.2 l ≠ 0 := fun k h => by
        rcases h_mem_hyp_3830 k with ⟨h', -⟩ | ⟨_, hg, -⟩ | ⟨h', -⟩
        · exact absurd (h.symm.trans h') (by decide)
        · exact hg
        · exact absurd (h.symm.trans h') (by decide)
      have h2 : ∀ k, χ k ≠ 0 → χ k ≠ 1 → 1 + p.2 k / p.2 l ≠ 0 := fun k c0 c1 => by
        rcases h_mem_hyp_3830 k with ⟨h', -⟩ | ⟨h', -⟩ | ⟨_, hg, hna⟩
        · exact absurd h' c0
        · exact absurd h' c1
        · exact (norm_le_lem_26 k hna).2.2.2
      have hφ' : ∀ k, φ p l χ k ∈ Φ ∧ X.MatrixLinearNs2364 i w (φ p l χ k) := by
        intro k; rw [h_eq_hyp_1516 k]
        rcases h_mem_hyp_3830 k with ⟨h, -⟩ | ⟨h, hg, ha⟩ | ⟨h, hg, hna⟩
        · rw [((ex k).1 h).2]; exact ⟨(h_eq_hyp_6708 k).1, (h_eq_hyp_6708 k).2.1⟩
        · rw [((ex k).2.1 h).2]; exact ⟨((h_step_hyp_14498 p hp).2 k l).1.resolve_left hg, ha⟩
        · rw [((ex k).2.2 h).2]; exact ⟨(norm_le_lem_26 k hna).2.1, (norm_le_lem_26 k hna).2.2.1⟩
      have h_le_hyp_9172 : ∀ k, norm_iff_lem w (𝒮.𝔸.val i (C p l χ k)) ≤ norm_iff_lem w (𝒮.𝔸.val i (t * X.ι (p.2 l))) := by
        intro k; rw [h_step_hyp_53510 k]
        rcases h_mem_hyp_3830 k with ⟨h, -⟩ | ⟨h, -, -⟩ | ⟨h, hg, hna⟩
        · simp only [((ex k).1 h).1, mul_zero, map_zero, e0]; exact h_lt_hyp_184.le
        · simp only [((ex k).2.1 h).1]; rw [mul_div_cancel₀ _ h_ne_zero_hyp_1462]; exact hle k
        · obtain ⟨⟨q, hq⟩, -⟩ := norm_le_lem_26 k hna
          simp only [((ex k).2.2 h).1]
          rw [mul_add, mul_one, mul_div_cancel₀ _ h_ne_zero_hyp_1462, map_add, mul_add, prop_fld_132 p hp k l]
          subst hq
          exact ((hnon q) _ _).trans (max_le le_rfl (hle k))
      have hB : ∀ x y : Fin r ⊕ Fin c, ∑ k, (𝒮.𝔸.val i (C p l χ k) *
            polynomial_rings_eq_lem_4394 X Φ (matrixLinearDef_634 X fun x : Fin r ⊕ Fin c => b (.inl x)) i w ⟨p.1 k, (h_eq_hyp_6708 k).1⟩ x *
            polynomial_rings_eq_lem_4394 X Φ (matrixLinearDef_634 X fun x : Fin r ⊕ Fin c => b (.inl x)) i w ⟨φ p l χ k, (hφ' k).1⟩ y -
          𝒮.𝔸.val i (C p l χ k) *
            polynomial_rings_eq_lem_4394 X Φ (matrixLinearDef_634 X fun x : Fin r ⊕ Fin c => b (.inl x)) i w ⟨φ p l χ k, (hφ' k).1⟩ x *
            polynomial_rings_eq_lem_4394 X Φ (matrixLinearDef_634 X fun x : Fin r ⊕ Fin c => b (.inl x)) i w ⟨p.1 k, (h_eq_hyp_6708 k).1⟩ y) =
          𝒮.𝔸.val i (t * X.ι (sumDef_378 f₀ g₀ ⁅b (.inl x), b (.inl y)⁆)) := fun x y => by
        rw [← h_mem_hyp_4234 p hp l χ h_ne_zero_hyp_1462 h0 h1 h2 x y, h_step_hyp_39916 p hp l χ x y]
        exact Finset.sum_congr rfl fun k _ => by
          simp only [matrix_linear_eq_of_prime_lem 𝒮 X Φ _ i w (h_eq_hyp_6708 k).1 (h_eq_hyp_6708 k).2.1, matrix_linear_eq_of_prime_lem 𝒮 X Φ _ i w (hφ' k).1 (hφ' k).2]
      have h := matrix_linear_prop_of_matrix_det_lem_72 (norm_iff_lem w) N₂ (hN₂ ℚ (norm_iff_lem w))
        (polynomial_rings_eq_lem_4394 X Φ (matrixLinearDef_634 X fun x : Fin r ⊕ Fin c => b (.inl x)) i w)
        (fun k => 𝒮.𝔸.val i (C p l χ k)) (fun k => ⟨p.1 k, (h_eq_hyp_6708 k).1⟩) (fun k => ⟨φ p l χ k, (hφ' k).1⟩)
        _ _ (h_step_hyp_57106.1 w) hρ h_le_hyp_9172 h_eq_hyp_7468
        (fun a x => ⟨(hB (.inl a) x).trans (by rw [h_integral_hyp_2 a x, map_zero, mul_zero, e0]),
          (hB x (.inl a)).trans (by rw [← lie_skew, matrix_linear_eq_lem_13532, h_integral_hyp_2 a x, neg_zero, map_zero, mul_zero, e0])⟩)
      have h_step_hyp_1626 : (Matrix.of fun a a' : Fin c => ∑ k, (𝒮.𝔸.val i (C p l χ k) *
            polynomial_rings_eq_lem_4394 X Φ (matrixLinearDef_634 X fun x : Fin r ⊕ Fin c => b (.inl x)) i w ⟨p.1 k, (h_eq_hyp_6708 k).1⟩ (.inr a) *
            polynomial_rings_eq_lem_4394 X Φ (matrixLinearDef_634 X fun x : Fin r ⊕ Fin c => b (.inl x)) i w ⟨φ p l χ k, (hφ' k).1⟩ (.inr a') -
          𝒮.𝔸.val i (C p l χ k) *
            polynomial_rings_eq_lem_4394 X Φ (matrixLinearDef_634 X fun x : Fin r ⊕ Fin c => b (.inl x)) i w ⟨φ p l χ k, (hφ' k).1⟩ (.inr a) *
            polynomial_rings_eq_lem_4394 X Φ (matrixLinearDef_634 X fun x : Fin r ⊕ Fin c => b (.inl x)) i w ⟨p.1 k, (h_eq_hyp_6708 k).1⟩ (.inr a'))).det =
          𝒮.𝔸.val i
            (t ^ c * X.ι (Matrix.of fun a a' => sumDef_378 f₀ g₀ ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆).det) := by
        rw [← hML, h_eventually_hyp_132]; congr 1; ext a a'
        rw [Matrix.of_apply, hB (.inr a) (.inr a'), h_step_hyp_51416]; rfl
      rw [h_step_hyp_1626, matrix_linear_eq_lem_8968, Fintype.card_fin] at h
      exact h
  have lin := val_fld_5104 𝒮
    (fun i w => combinatorics_graph_le_lem_16 (norm_iff_lem w) (polynomial_rings_eq_lem_4394 X Φ (matrixLinearDef_634 X fun x : Fin r ⊕ Fin c => b (.inl x)) i w))
    (fun i w => combinatorics_graph_le_lem_16 (norm_iff_lem w) (polynomial_rings_eq_lem_4394 X Φ (matrixLinearDef_634 X b) i w)) _ _ μ N₁ 1
    (t * X.ι (sumDef_378 f₀ g₀ (b (.inr ())))) (mul_ne_zero ht ((map_ne_zero _).2 hlast))
    (by
      filter_upwards [IsCompactNormExistsPred, hV, hV₁] with i hL core_arithmetic_eq_lem_15176 hv₁
      exact ⟨hv₁.2, core_arithmetic_eq_lem_15176.2, fun w => ⟨hv₁.1 w, core_arithmetic_eq_lem_15176.1 w, (hL w).1⟩⟩) h_step_hyp_62850 h_tendsto_hyp_72
  have matrix_linear_eq_lem_10708 := val_fld_5104 𝒮
    (fun i w => combinatorics_graph_le_lem_16 (norm_iff_lem w) (polynomial_rings_eq_lem_4394 X Φ (matrixLinearDef_634 X fun a : Fin r => b (.inl (.inl a))) i w) ^ 2)
    (fun i w => combinatorics_graph_le_lem_16 (norm_iff_lem w) (polynomial_rings_eq_lem_4394 X Φ (matrixLinearDef_634 X fun x : Fin r ⊕ Fin c => b (.inl x)) i w) ^ 2) _ _ μ N₂ c
    (t ^ c * X.ι (Matrix.of fun a a' => sumDef_378 f₀ g₀ ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆).det)
    (mul_ne_zero (pow_ne_zero _ ht) ((map_ne_zero _).2 diff_det_eq_of_matrix_lem_6))
    (by
      filter_upwards [IsCompactNormExistsPred, hV₁, h_step_hyp_53970] with i hL hv₁ hv₀
      refine ⟨hv₀.2.subset fun w hw => ?_, hv₁.2.subset fun w hw => ?_,
        fun w => ⟨pow_pos (hv₀.1 w) 2, pow_pos (hv₁.1 w) 2, (hL w).2⟩⟩
      all_goals (rw [Function.mem_support] at hw ⊢; rw [Real.log_pow] at hw; exact right_ne_zero_of_mul hw))
    ((h_step_hyp_6470.const_mul 2).congr fun i => (log_sum_eq_lem_10 𝒮 X Φ _ i).symm)
    ((h_step_hyp_62850.const_mul 2).congr fun i => (log_sum_eq_lem_10 𝒮 X Φ _ i).symm)
  push_cast at lin matrix_linear_eq_lem_10708
  linarith

end Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs12
