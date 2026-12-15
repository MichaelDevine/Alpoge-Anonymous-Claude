module
public import Proofs.MatrixLinear.MatrixLinearNs2264AbsSumExists

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs2264.CoreArithmeticNs524
open Module AbcStatement Filter Matrix Arithmetic2.V.MatrixLinearNs1664.WittSubspaceNs58 Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs12

section Algebra
variable {K : Type} [Field K] [CharZero K] {r : ℕ}

def matrixDef_186 (v : Fin r → Derivation ℚ K K) (f : Fin r → K) : Matrix (Fin r) (Fin r) K :=
  Matrix.of fun a k => v a (f k) / f k

def det_sum_exists_lem (v : Fin r → Derivation ℚ K K) (f : Fin r → K) (a : Fin r) : Derivation ℚ K K :=
  ∑ b, (matrixDef_186 v f)⁻¹ a b • v b

theorem matrix_linear_eq_lem_10198 (v : Fin r → Derivation ℚ K K) (f : Fin r → K) (a : Fin r) (g : K) :
    matrixDef_186 v (Function.update f a g) = (matrixDef_186 v f).updateCol a fun b => v b g / g := by
  ext b k
  by_cases h : k = a
  · subst h; simp [matrixDef_186, Matrix.updateCol_apply]
  · simp [matrixDef_186, Matrix.updateCol_apply, Function.update_apply, h]

theorem deriv_eq_of_mvpoly_poly_lem_28 (v : Fin r → Derivation ℚ K K) (f : Fin r → K) (a : Fin r) (g : K) :
    det_sum_exists_lem v f a g = ∑ b, (matrixDef_186 v f)⁻¹ a b * v b g := by
  have h := congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := ℚ) (A := K) (M := K))
    (fun b => (matrixDef_186 v f)⁻¹ a b • v b) Finset.univ) g
  simpa [det_sum_exists_lem, Derivation.coeFnAddMonoidHom_apply, Finset.sum_apply, Derivation.smul_apply] using h

theorem det_eq_lem_372 (v : Fin r → Derivation ℚ K K) (f : Fin r → K) (hf : (matrixDef_186 v f).det ≠ 0) (a : Fin r)
    {g : K} (hg : g ≠ 0) :
    det_sum_exists_lem v f a g * (matrixDef_186 v f).det = g * (matrixDef_186 v (Function.update f a g)).det := by
  have hc : ((matrixDef_186 v f)⁻¹ *ᵥ fun b => v b g / g) a =
      ((matrixDef_186 v f).det)⁻¹ * (matrixDef_186 v (Function.update f a g)).det := by
    rw [Matrix.inv_def, Matrix.smul_mulVec, ← Matrix.cramer_eq_adjugate_mulVec, matrix_linear_eq_lem_10198]
    simp [Matrix.cramer_apply, Ring.inverse_eq_inv']
  have hs : ∑ b, (matrixDef_186 v f)⁻¹ a b * v b g = g * ((matrixDef_186 v f)⁻¹ *ᵥ fun b => v b g / g) a := by
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    field_simp
  rw [deriv_eq_of_mvpoly_poly_lem_28, hs, hc]
  field_simp


theorem matrix_linear_eq_lem_2640 (D : Fin r → Derivation ℚ K K) {m : ℕ} (a : Fin (m + 1) → Fin r) (y : K) :
    abs_sum_exists_of_deg_lem (D ∘ a) y = D (a 0) (abs_sum_exists_of_deg_lem (D ∘ Fin.tail a) y) := by
  simp [abs_sum_exists_of_deg_lem, List.ofFn_succ, Function.comp_def, Fin.tail]

theorem matrix_linear_lt_lem_74 (D : Fin r → Derivation ℚ K K) (a : Fin 0 → Fin r) (y : K) : abs_sum_exists_of_deg_lem (D ∘ a) y = y := by
  simp [abs_sum_exists_of_deg_lem]

theorem matrix_linear_le_lem_1700 (D : Fin r → Derivation ℚ K K) (φ : K → ℝ) (hφ : ∀ z, 0 ≤ φ z) {e : ℝ} (he : 1 ≤ e)
    {x : K} (hx : φ x ≤ 1) {m : ℕ}
    (core_arithmetic_exists_lem_630 : ∀ j < m, ∀ (a : Fin j → Fin r) (b : Fin r),
      φ (D b (abs_sum_exists_of_deg_lem (D ∘ a) x)) ≤ e * max 1 (φ (abs_sum_exists_of_deg_lem (D ∘ a) x)) ^ 2) :
    ∀ j ≤ m, ∀ a : Fin j → Fin r, φ (abs_sum_exists_of_deg_lem (D ∘ a) x) * e ≤ e ^ 2 ^ j := by
  intro j
  induction j with
  | zero =>
    intro _ a
    rw [matrix_linear_lt_lem_74, pow_zero, pow_one]
    exact mul_le_of_le_one_left (by linarith) hx
  | succ j ih =>
    intro hj a
    rw [matrix_linear_eq_lem_2640]
    have h1 := core_arithmetic_exists_lem_630 j (by omega) (Fin.tail a) (a 0)
    have h2 := ih (by omega) (Fin.tail a)
    have ht := hφ (abs_sum_exists_of_deg_lem (D ∘ Fin.tail a) x)
    have h3 : e * max 1 (φ (abs_sum_exists_of_deg_lem (D ∘ Fin.tail a) x)) ≤ e ^ 2 ^ j := by
      rw [mul_max_of_nonneg _ _ (by linarith), mul_one]
      exact max_le (le_self_pow₀ he (by positivity)) (by linarith [mul_comm (φ (abs_sum_exists_of_deg_lem (D ∘ Fin.tail a) x)) e])
    calc φ (D (a 0) (abs_sum_exists_of_deg_lem (D ∘ Fin.tail a) x)) * e
        ≤ e * max 1 (φ (abs_sum_exists_of_deg_lem (D ∘ Fin.tail a) x)) ^ 2 * e := mul_le_mul_of_nonneg_right h1 (by linarith)
      _ = (e * max 1 (φ (abs_sum_exists_of_deg_lem (D ∘ Fin.tail a) x))) ^ 2 := by ring
      _ ≤ (e ^ 2 ^ j) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (by linarith) (le_max_of_le_left zero_le_one)) h3 2
      _ = e ^ 2 ^ (j + 1) := by rw [← pow_mul, pow_succ]

end Algebra

theorem matrix_linear_eq_of_prime_lem_60 {q : Nat.Primes} (hna : IsNonarchimedean (norm_iff_lem (some q))) {s : ℚ}
    (hs : norm_iff_lem (some q) s < 1) : norm_iff_lem (some q) (1 + s) = 1 := by
  have h := IsNonarchimedean.add_eq_max_of_ne (f := norm_iff_lem (some q)) (hna := hna)
    (f_neg := fun z => AbsoluteValue.map_neg _ z) (a := 1) (b := s) (by rw [map_one]; exact hs.ne')
  rw [h, map_one]
  exact max_eq_left hs.le

theorem combinatorics_graph_le_of_prime_lem_40 {𝒮 : MatrixLinearNs708} (X : MatrixLinearNs598 𝒮) (card_le_lem_860 : WittSubspaceNs188) (i : ℕ) (w : Option Nat.Primes)
    (Φ' : Finset X.K) (D : Derivation ℚ X.K X.K) (V V' : ℝ) (hV' : 0 ≤ V')
    (h_eq_hyp_322 : ∀ g ∈ Φ', X.MatrixLinearNs2364 i w g →
      norm_iff_lem w (𝒮.𝔸.val i (X.ι (D g))) * V ≤ norm_iff_lem w (𝒮.𝔸.val i (X.ι g)) * V')
    (y : X.K) (hmem : y ≠ 0 → y ∈ Φ' ∧ (1 + y ≠ 0 → 1 + y ∈ Φ') ∧ (1 + y⁻¹ ≠ 0 → 1 + y⁻¹ ∈ Φ'))
    (h0 : 𝒮.𝔸.val i 0 = 0) (hm1 : 𝒮.𝔸.val i (-1) = -1)
    (hy1 : 𝒮.𝔸.val i (X.ι (1 + y)) = 1 + 𝒮.𝔸.val i (X.ι y))
    (hy2 : 𝒮.𝔸.val i (X.ι (1 + y⁻¹)) = 1 + (𝒮.𝔸.val i (X.ι y))⁻¹)
    (h_eq_hyp_7082 : y ≠ 0 → 𝒮.𝔸.val i (X.ι (D y)) = -(𝒮.𝔸.val i (X.ι y)) ^ 2 * 𝒮.𝔸.val i (X.ι (D (1 + y⁻¹)))) :
    norm_iff_lem w (𝒮.𝔸.val i (X.ι (D y))) * V ≤ max 1 (norm_iff_lem w (𝒮.𝔸.val i (X.ι y))) ^ 2 * V' := by
  obtain ⟨t, ht⟩ : ∃ t, 𝒮.𝔸.val i (X.ι y) = t := ⟨_, rfl⟩
  rw [ht] at hy1 hy2 h_eq_hyp_7082 ⊢
  have hM : 1 ≤ max 1 (norm_iff_lem w t) := le_max_left _ _
  have h_step_hyp_15548 : norm_iff_lem w t ≤ max 1 (norm_iff_lem w t) := le_max_right _ _
  have hM2 : max 1 (norm_iff_lem w t) ≤ max 1 (norm_iff_lem w t) ^ 2 := by nlinarith
  by_cases hy : y = 0
  · have hD : D y = 0 := by rw [hy, map_zero]
    rw [hD, map_zero, h0, map_zero, zero_mul]
    exact mul_nonneg (by positivity) hV'
  obtain ⟨hyΦ, h_step_hyp_35642, h2Φ⟩ := hmem hy
  have h_step_hyp_22832 : y = -1 → t = -1 := fun h => by rw [← ht, h, map_neg, map_one, hm1]
  by_cases hw : ∃ q, w = some q ∧ q ∉ 𝒮.E i
  · obtain ⟨q, rfl, hq⟩ := hw
    have hna := card_le_lem_860.2.1 q
    have h_step_hyp_57908 : ∀ g, norm_iff_lem (some q) (𝒮.𝔸.val i (X.ι g)) = 1 → X.MatrixLinearNs2364 i (some q) g := by
      intro g h q' hq' _
      cases hq'
      rw [← card_le_lem_860.1]
      exact h
    rcases lt_trichotomy (norm_iff_lem (some q) t) 1 with hlt | heq | hgt
    · have hne1 : 1 + y ≠ 0 := by
        intro h
        have h' := h_step_hyp_22832 (by linear_combination h)
        rw [h', AbsoluteValue.map_neg, map_one] at hlt
        exact lt_irrefl _ hlt
      have hg : norm_iff_lem (some q) (𝒮.𝔸.val i (X.ι (1 + y))) = 1 := by
        rw [hy1]; exact matrix_linear_eq_of_prime_lem_60 hna hlt
      have hk := h_eq_hyp_322 (1 + y) (h_step_hyp_35642 hne1) (h_step_hyp_57908 _ hg)
      have hD : D (1 + y) = D y := by rw [map_add, Derivation.map_one_eq_zero, zero_add]
      rw [hD, hg, one_mul] at hk
      calc _ ≤ V' := hk
        _ ≤ _ := le_mul_of_one_le_left hV' (one_le_pow₀ hM)
    · have hk := h_eq_hyp_322 y hyΦ (h_step_hyp_57908 _ (by rw [ht]; exact heq))
      rw [ht, heq, one_mul] at hk
      calc _ ≤ V' := hk
        _ ≤ _ := le_mul_of_one_le_left hV' (one_le_pow₀ hM)
    · have matrix_linear_exists_lem_1318 : t ≠ 0 := by
        intro h; rw [h, map_zero] at hgt; linarith
      have hne1 : 1 + y⁻¹ ≠ 0 := by
        intro h
        have hy' : y = -1 := by
          have : y⁻¹ = -1 := by linear_combination h
          rw [← inv_inv y, this, inv_neg, inv_one]
        rw [h_step_hyp_22832 hy', AbsoluteValue.map_neg, map_one] at hgt
        exact lt_irrefl _ hgt
      have hinv : norm_iff_lem (some q) t⁻¹ < 1 := by
        rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hgt
      have hg : norm_iff_lem (some q) (𝒮.𝔸.val i (X.ι (1 + y⁻¹))) = 1 := by
        rw [hy2]; exact matrix_linear_eq_of_prime_lem_60 hna hinv
      have hk := h_eq_hyp_322 (1 + y⁻¹) (h2Φ hne1) (h_step_hyp_57908 _ hg)
      rw [hg, one_mul] at hk
      rw [h_eq_hyp_7082 hy, map_mul, AbsoluteValue.map_neg, map_pow, max_eq_right hgt.le, mul_assoc]
      exact mul_le_mul_of_nonneg_left hk (by positivity)
  · have hk := h_eq_hyp_322 y hyΦ (fun q hq h_ne_zero_hyp_1862 => absurd ⟨q, hq, h_ne_zero_hyp_1862⟩ hw)
    rw [ht] at hk
    calc _ ≤ norm_iff_lem w t * V' := hk
      _ ≤ _ := mul_le_mul_of_nonneg_right (h_step_hyp_15548.trans hM2) hV'


theorem _root_.Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs2264.matrix_linear_eq_lem_12686 : IsMatrixLinearEqPred1778 := by
  intro values card_le_lem_860 val_fld_2906 𝒮 X Φ S r m v hΦ core_arithmetic_eq_lem_15176
  classical
  obtain ⟨hq, hneg, hinv, -, -, -, -, diff_det_eq_of_matrix_lem_6⟩ := values 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸
  let P : Finset (Fin r → X.K) := Fintype.piFinset fun _ => Φ
  let Y : Finset X.K := P.biUnion fun f => (Finset.range m).biUnion fun j =>
    (Finset.univ : Finset (Fin j → Fin r)).biUnion fun a => S.image fun x => abs_sum_exists_of_deg_lem (det_sum_exists_lem v f ∘ a) x
  let Φ' : Finset X.K := Φ ∪ (Y.biUnion fun y => {y, 1 + y, y⁻¹, 1 + y⁻¹}).filter (· ≠ 0)
  let P' : Finset (Fin r → X.K) := Fintype.piFinset fun _ => Φ'
  have hsub : Φ ⊆ Φ' := Finset.subset_union_left
  have h_ne_zero_hyp_496 : ∀ g ∈ Φ', g ≠ 0 := by
    intro g hg
    rcases Finset.mem_union.1 hg with h | h
    · exact hΦ.1 g h
    · exact (Finset.mem_filter.1 h).2
  have h_mem_hyp_1052 : ∀ y ∈ Y, y ≠ 0 → y ∈ Φ' ∧ (1 + y ≠ 0 → 1 + y ∈ Φ') ∧ (1 + y⁻¹ ≠ 0 → 1 + y⁻¹ ∈ Φ') := by
    intro y hy hy0
    refine ⟨?_, fun h => ?_, fun h => ?_⟩ <;>
      exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨y, hy, by simp⟩, by assumption⟩)
  have h_lt_hyp_550 : ∀ f ∈ P, ∀ j < m, ∀ (a : Fin j → Fin r), ∀ x ∈ S, abs_sum_exists_of_deg_lem (det_sum_exists_lem v f ∘ a) x ∈ Y :=
    fun f hf j hj a x hx => Finset.mem_biUnion.2 ⟨f, hf, Finset.mem_biUnion.2 ⟨j, Finset.mem_range.2 hj,
      Finset.mem_biUnion.2 ⟨a, Finset.mem_univ _, Finset.mem_image.2 ⟨x, hx, rfl⟩⟩⟩⟩
  refine ⟨Φ', fun f => (matrixDef_186 v f)⁻¹,
    ⟨h_ne_zero_hyp_496, fun k => ⟨hsub (hΦ.2 k).1, hsub (hΦ.2 k).2.1, hsub (hΦ.2 k).2.2⟩⟩, hsub, ?_⟩
  have hvol := (val_fld_2906 𝒮 X Φ (Fin r) v r v hΦ core_arithmetic_eq_lem_15176 core_arithmetic_eq_lem_15176 rfl).1
  have e0 : ∀ᶠ i in 𝒮.U, 𝒮.𝔸.val i 0 = 0 := by
    filter_upwards [hq 0] with i h
    simpa using h
  have h_eventually_hyp_114 : ∀ᶠ i in 𝒮.U, 𝒮.𝔸.val i (-1) = -1 := by
    filter_upwards [hq (-1)] with i h
    simpa using h
  have h_eventually_hyp_132 : ∀ᶠ i in 𝒮.U, ∀ f ∈ P', 𝒮.𝔸.val i (X.ι (matrixDef_186 v f).det) =
      ((Matrix.of fun b a => X.ι (v a (f b) / f b)).map (𝒮.𝔸.val i)).det := by
    rw [Filter.eventually_all_finset]
    intro f _
    have hι : X.ι (matrixDef_186 v f).det = (Matrix.of fun b a => X.ι (v a (f b) / f b)).det := by
      rw [RingHom.map_det, ← Matrix.det_transpose]
      congr 1
    rw [hι]
    exact diff_det_eq_of_matrix_lem_6 (Fin r) _
  have h_eventually_hyp_182 : ∀ᶠ i in 𝒮.U, ∀ f ∈ P, ∀ a : Fin r, ∀ g ∈ Φ',
      𝒮.𝔸.val i (X.ι (det_sum_exists_lem v f a g) * X.ι (matrixDef_186 v f).det) =
        𝒮.𝔸.val i (X.ι (det_sum_exists_lem v f a g)) * 𝒮.𝔸.val i (X.ι (matrixDef_186 v f).det) ∧
      𝒮.𝔸.val i (X.ι g * X.ι (matrixDef_186 v (Function.update f a g)).det) =
        𝒮.𝔸.val i (X.ι g) * 𝒮.𝔸.val i (X.ι (matrixDef_186 v (Function.update f a g)).det) := by
    rw [Filter.eventually_all_finset]
    intro f _
    rw [Filter.eventually_all]
    intro a
    rw [Filter.eventually_all_finset]
    intro g _
    exact (𝒮.𝔸.val_mul _ _).and (𝒮.𝔸.val_mul _ _)
  have mvpolyPolyMvpolyDef_202 : ∀ᶠ i in 𝒮.U, ∀ y ∈ Y, 𝒮.𝔸.val i (X.ι (1 + y)) = 1 + 𝒮.𝔸.val i (X.ι y) ∧
      𝒮.𝔸.val i (X.ι (1 + y⁻¹)) = 1 + (𝒮.𝔸.val i (X.ι y))⁻¹ := by
    rw [Filter.eventually_all_finset]
    intro y _
    filter_upwards [𝒮.𝔸.val_add 1 (X.ι y), 𝒮.𝔸.val_add 1 (X.ι y)⁻¹, hinv (X.ι y), 𝒮.𝔸.val_one]
      with i h1 h2 h3 h4
    simp only [map_add, map_one, map_inv₀]
    exact ⟨by rw [h1, h4], by rw [h2, h3, h4]⟩
  have coreArithmeticDef_430 : ∀ᶠ i in 𝒮.U, ∀ f ∈ P, ∀ a : Fin r, ∀ y ∈ Y,
      𝒮.𝔸.val i (-(X.ι y) ^ 2 * X.ι (det_sum_exists_lem v f a (1 + y⁻¹))) =
        -(𝒮.𝔸.val i (X.ι y)) ^ 2 * 𝒮.𝔸.val i (X.ι (det_sum_exists_lem v f a (1 + y⁻¹))) := by
    rw [Filter.eventually_all_finset]
    intro f _
    rw [Filter.eventually_all]
    intro a
    rw [Filter.eventually_all_finset]
    intro y _
    filter_upwards [𝒮.𝔸.val_mul (-(X.ι y) ^ 2) (X.ι (det_sum_exists_lem v f a (1 + y⁻¹))), hneg ((X.ι y) ^ 2),
      𝒮.𝔸.val_mul (X.ι y) (X.ι y)] with i h1 h2 h3
    rw [h1, h2, sq (X.ι y), h3]
    ring
  filter_upwards [hvol, e0, h_eventually_hyp_114, h_eventually_hyp_132, h_eventually_hyp_182, mvpolyPolyMvpolyDef_202, coreArithmeticDef_430] with i hvol e0 h_eventually_hyp_114 h_eventually_hyp_132 h_eventually_hyp_182 mvpolyPolyMvpolyDef_202 coreArithmeticDef_430
  intro w
  obtain ⟨V, h_mem_hyp_744⟩ : ∃ V, combinatorics_graph_le_lem_16 (norm_iff_lem w) (polynomial_rings_eq_lem_4394 X Φ (matrixLinearDef_634 X v) i w) = V := ⟨_, rfl⟩
  obtain ⟨V', h_step_hyp_18040⟩ : ∃ V', combinatorics_graph_le_lem_16 (norm_iff_lem w) (polynomial_rings_eq_lem_4394 X Φ' (matrixLinearDef_634 X v) i w) = V' := ⟨_, rfl⟩
  have hV : 0 < V := h_mem_hyp_744 ▸ hvol.1 w
  have artin_galois_le_lem_3434 : ∀ (Ψ : Finset X.K) (f : Fin r → Ψ), (∀ k, X.MatrixLinearNs2364 i w (f k)) →
      (Matrix.of fun b a => polynomial_rings_eq_lem_4394 X Ψ (matrixLinearDef_634 X v) i w (f b) a) =
        (Matrix.of fun b a => X.ι (v a (f b) / f b)).map (𝒮.𝔸.val i) := by
    intro Ψ f hf
    ext b a
    simp [polynomial_rings_eq_lem_4394, hf b, matrixLinearDef_634]
  have coeff_ne_zero_of_val_lem : Nonempty (Fin r → Φ) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have h0 : combinatorics_graph_le_lem_16 (norm_iff_lem w) (polynomial_rings_eq_lem_4394 X Φ (matrixLinearDef_634 X v) i w) = 0 := Real.iSup_of_isEmpty _
    rw [h_mem_hyp_744] at h0
    linarith
  obtain ⟨linear_recurrence_eq_lem_96, core_arithmetic_eq_zero_lem_46⟩ := exists_eq_ciSup_of_finite
    (f := fun f : Fin r → Φ => norm_iff_lem w (Matrix.of fun b a => polynomial_rings_eq_lem_4394 X Φ (matrixLinearDef_634 X v) i w (f b) a).det)
  have h_ne_zero_hyp_494 : norm_iff_lem w (Matrix.of fun b a => polynomial_rings_eq_lem_4394 X Φ (matrixLinearDef_634 X v) i w (linear_recurrence_eq_lem_96 b) a).det = V := by
    rw [← h_mem_hyp_744]; exact core_arithmetic_eq_zero_lem_46
  have h_step_hyp_17822 : ∀ k, X.MatrixLinearNs2364 i w (linear_recurrence_eq_lem_96 k) := by
    intro k
    by_contra hk
    have h0 : (Matrix.of fun b a => polynomial_rings_eq_lem_4394 X Φ (matrixLinearDef_634 X v) i w (linear_recurrence_eq_lem_96 b) a).det = 0 :=
      Matrix.det_eq_zero_of_row_eq_zero k fun a => by simp [polynomial_rings_eq_lem_4394, hk]
    rw [h0, map_zero] at h_ne_zero_hyp_494
    linarith
  let artinGaloisDef_144 : Fin r → X.K := fun k => linear_recurrence_eq_lem_96 k
  have h_mem_hyp_3496 : artinGaloisDef_144 ∈ P := Fintype.mem_piFinset.2 fun k => (linear_recurrence_eq_lem_96 k).2
  have h_mem_hyp_3338 : artinGaloisDef_144 ∈ P' := Fintype.mem_piFinset.2 fun k => hsub (linear_recurrence_eq_lem_96 k).2
  have h_matrix_det_eq_zero_hyp : norm_iff_lem w (𝒮.𝔸.val i (X.ι (matrixDef_186 v artinGaloisDef_144).det)) = V := by
    rw [h_eventually_hyp_132 artinGaloisDef_144 h_mem_hyp_3338, ← h_ne_zero_hyp_494, artin_galois_le_lem_3434 Φ linear_recurrence_eq_lem_96 h_step_hyp_17822]
  have h_eq_hyp_2374 : (matrixDef_186 v artinGaloisDef_144).det ≠ 0 := by
    intro h
    rw [h, map_zero, e0, map_zero] at h_matrix_det_eq_zero_hyp
    linarith
  have hle : ∀ f ∈ P', (∀ k, X.MatrixLinearNs2364 i w (f k)) → norm_iff_lem w (𝒮.𝔸.val i (X.ι (matrixDef_186 v f).det)) ≤ V' := by
    intro f hf matrix_eq_lem_2288
    have h_inj_hyp_240 : ∀ k, f k ∈ Φ' := Fintype.mem_piFinset.1 hf
    let f' : Fin r → Φ' := fun k => ⟨f k, h_inj_hyp_240 k⟩
    rw [h_eventually_hyp_132 f hf, ← artin_galois_le_lem_3434 Φ' f' matrix_eq_lem_2288, ← h_step_hyp_18040]
    exact le_ciSup (f := fun f : Fin r → Φ' => norm_iff_lem w (Matrix.of fun b a => polynomial_rings_eq_lem_4394 X Φ' (matrixLinearDef_634 X v) i w (f b) a).det)
      (Set.finite_range _).bddAbove f'
  have h_exp_le_hyp_62 : V ≤ V' := by
    rw [← h_matrix_det_eq_zero_hyp]; exact hle artinGaloisDef_144 h_mem_hyp_3338 h_step_hyp_17822
  refine ⟨artinGaloisDef_144, fun k => ⟨(linear_recurrence_eq_lem_96 k).2, h_step_hyp_17822 k⟩, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 h_eq_hyp_2374), ?_⟩
  intro x hx hx1 a
  have h_eq_hyp_322 : ∀ b : Fin r, ∀ g ∈ Φ', X.MatrixLinearNs2364 i w g →
      norm_iff_lem w (𝒮.𝔸.val i (X.ι (det_sum_exists_lem v artinGaloisDef_144 b g))) * V ≤ norm_iff_lem w (𝒮.𝔸.val i (X.ι g)) * V' := by
    intro b g hg hga
    have coreArithmeticDef_2274 := congrArg (fun z => norm_iff_lem w (𝒮.𝔸.val i (X.ι z))) (det_eq_lem_372 v artinGaloisDef_144 h_eq_hyp_2374 b (h_ne_zero_hyp_496 g hg))
    simp only [map_mul] at coreArithmeticDef_2274
    rw [(h_eventually_hyp_182 artinGaloisDef_144 h_mem_hyp_3496 b g hg).1, (h_eventually_hyp_182 artinGaloisDef_144 h_mem_hyp_3496 b g hg).2, map_mul, map_mul, h_matrix_det_eq_zero_hyp] at coreArithmeticDef_2274
    have mvpoly_poly_ideal_exists_lem_42 : Function.update artinGaloisDef_144 b g ∈ P' := Fintype.mem_piFinset.2 fun k => by
      by_cases hk : k = b
      · subst hk; simpa using hg
      · simpa [Function.update_apply, hk] using hsub (linear_recurrence_eq_lem_96 k).2
    have h_le_hyp_7502 : ∀ k, X.MatrixLinearNs2364 i w (Function.update artinGaloisDef_144 b g k) := by
      intro k
      by_cases hk : k = b
      · subst hk; simpa using hga
      · simpa [Function.update_apply, hk] using h_step_hyp_17822 k
    rw [coreArithmeticDef_2274]
    exact mul_le_mul_of_nonneg_left (hle _ mvpoly_poly_ideal_exists_lem_42 h_le_hyp_7502) ((norm_iff_lem w).nonneg _)
  have core_arithmetic_exists_lem_630 : ∀ j < m, ∀ (a : Fin j → Fin r) (b : Fin r),
      norm_iff_lem w (𝒮.𝔸.val i (X.ι (det_sum_exists_lem v artinGaloisDef_144 b (abs_sum_exists_of_deg_lem (det_sum_exists_lem v artinGaloisDef_144 ∘ a) x)))) ≤
        V' / V * max 1 (norm_iff_lem w (𝒮.𝔸.val i (X.ι (abs_sum_exists_of_deg_lem (det_sum_exists_lem v artinGaloisDef_144 ∘ a) x)))) ^ 2 := by
    intro j hj a b
    have h_eq_hyp_3080 := h_lt_hyp_550 artinGaloisDef_144 h_mem_hyp_3496 j hj a x hx
    have h_eq_hyp_7082 : abs_sum_exists_of_deg_lem (det_sum_exists_lem v artinGaloisDef_144 ∘ a) x ≠ 0 → 𝒮.𝔸.val i (X.ι (det_sum_exists_lem v artinGaloisDef_144 b (abs_sum_exists_of_deg_lem (det_sum_exists_lem v artinGaloisDef_144 ∘ a) x))) =
        -(𝒮.𝔸.val i (X.ι (abs_sum_exists_of_deg_lem (det_sum_exists_lem v artinGaloisDef_144 ∘ a) x))) ^ 2 *
          𝒮.𝔸.val i (X.ι (det_sum_exists_lem v artinGaloisDef_144 b (1 + (abs_sum_exists_of_deg_lem (det_sum_exists_lem v artinGaloisDef_144 ∘ a) x)⁻¹))) := by
      intro hy0
      have hK : det_sum_exists_lem v artinGaloisDef_144 b (abs_sum_exists_of_deg_lem (det_sum_exists_lem v artinGaloisDef_144 ∘ a) x) = -(abs_sum_exists_of_deg_lem (det_sum_exists_lem v artinGaloisDef_144 ∘ a) x) ^ 2 *
          det_sum_exists_lem v artinGaloisDef_144 b (1 + (abs_sum_exists_of_deg_lem (det_sum_exists_lem v artinGaloisDef_144 ∘ a) x)⁻¹) := by
        rw [map_add, Derivation.map_one_eq_zero, zero_add, Derivation.leibniz_inv, smul_eq_mul]
        field_simp
      rw [hK, map_mul, map_neg, map_pow, coreArithmeticDef_430 artinGaloisDef_144 h_mem_hyp_3496 b _ h_eq_hyp_3080]
    have h := combinatorics_graph_le_of_prime_lem_40 X card_le_lem_860 i w Φ' (det_sum_exists_lem v artinGaloisDef_144 b) V V' (hV.le.trans h_exp_le_hyp_62) (h_eq_hyp_322 b) _ (h_mem_hyp_1052 _ h_eq_hyp_3080) e0 h_eventually_hyp_114
      (mvpolyPolyMvpolyDef_202 _ h_eq_hyp_3080).1 (mvpolyPolyMvpolyDef_202 _ h_eq_hyp_3080).2 h_eq_hyp_7082
    rw [div_mul_eq_mul_div, le_div_iff₀ hV]
    linarith
  have he : 1 ≤ V' / V := by rw [le_div_iff₀ hV, one_mul]; exact h_exp_le_hyp_62
  have h_step_hyp_8388 : norm_iff_lem w (𝒮.𝔸.val i (X.ι x)) ≤ 1 := by rw [card_le_lem_860.1]; exact hx1
  have hch := matrix_linear_le_lem_1700 (det_sum_exists_lem v artinGaloisDef_144) (fun z => norm_iff_lem w (𝒮.𝔸.val i (X.ι z))) (fun z => (norm_iff_lem w).nonneg _) he
    h_step_hyp_8388 core_arithmetic_exists_lem_630 m le_rfl a
  rw [h_mem_hyp_744, h_step_hyp_18040, ← card_le_lem_860.1]
  change norm_iff_lem w (𝒮.𝔸.val i (X.ι (abs_sum_exists_of_deg_lem (det_sum_exists_lem v artinGaloisDef_144 ∘ a) x))) * V ^ 2 ^ m ≤ V' ^ 2 ^ m
  have hA := (norm_iff_lem w).nonneg (𝒮.𝔸.val i (X.ι (abs_sum_exists_of_deg_lem (det_sum_exists_lem v artinGaloisDef_144 ∘ a) x)))
  have h1 : norm_iff_lem w (𝒮.𝔸.val i (X.ι (abs_sum_exists_of_deg_lem (det_sum_exists_lem v artinGaloisDef_144 ∘ a) x))) ≤ (V' / V) ^ 2 ^ m :=
    le_trans (le_mul_of_one_le_right hA he) hch
  calc norm_iff_lem w (𝒮.𝔸.val i (X.ι (abs_sum_exists_of_deg_lem (det_sum_exists_lem v artinGaloisDef_144 ∘ a) x))) * V ^ 2 ^ m
      ≤ (V' / V) ^ 2 ^ m * V ^ 2 ^ m := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = V' ^ 2 ^ m := by rw [div_pow, div_mul_cancel₀ _ (by positivity)]

end Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs2264.CoreArithmeticNs524
