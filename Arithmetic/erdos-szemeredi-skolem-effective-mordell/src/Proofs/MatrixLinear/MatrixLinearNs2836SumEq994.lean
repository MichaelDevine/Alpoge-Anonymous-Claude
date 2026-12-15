module
public import Proofs.MatrixLinear.MatrixLinearNs2836MatrixLinearNe
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836
open MvPolynomial Arithmetic2.V.EffectiveForm NumberField Height Module Fintype Matrix

namespace WittSubspaceNs850

variable {𝒞 : Cone} {g : ℕ} (𝓗 : WittSubspaceLawsNs2 𝒞 g)

theorem sum_eq_lem_994 (hL : 𝓗.CoreArithmeticNs134) {F : Type} [Field F] [CharZero F] {x : 𝒞.θ ⊕ 𝒞.η → F} (hx : 𝓗.IsWittSubspaceExistsPred6 x)
    {v : 𝒞.θ ⊕ 𝒞.η → F} (core_arithmetic_eq_lem_15176 : WittSubspaceLawsNs2.ConvexMeasureConeNs6 𝒞 x v) (a : 𝒞.θ) (E₀ : Fin g → 𝓗.E) (e e' : 𝓗.E) :
    aeval x (𝓗.D E₀) ^ 2 * 𝓗.derivDef_2 x a v e e' =
      ∑ i, ∑ j, 𝓗.wittSubspaceDef_16 x E₀ e i * 𝓗.wittSubspaceDef_16 x E₀ e' j * 𝓗.derivDef_2 x a v (E₀ i) (E₀ j) := by
  obtain ⟨-, -, -, h⟩ := hL F x hx
  have hc (e e' : 𝓗.E) := (h v core_arithmetic_eq_lem_15176 a e e').2.2 E₀
  have hs (e e' : 𝓗.E) := (h v core_arithmetic_eq_lem_15176 a e e').1
  calc aeval x (𝓗.D E₀) ^ 2 * 𝓗.derivDef_2 x a v e e'
        = aeval x (𝓗.D E₀) * (aeval x (𝓗.D E₀) * 𝓗.derivDef_2 x a v e e') := by ring
    _ = ∑ i, 𝓗.wittSubspaceDef_16 x E₀ e i * (aeval x (𝓗.D E₀) * 𝓗.derivDef_2 x a v e' (E₀ i)) := by
        rw [hc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hs (E₀ i) e']
        ring
    _ = ∑ i, ∑ j, 𝓗.wittSubspaceDef_16 x E₀ e i * 𝓗.wittSubspaceDef_16 x E₀ e' j * 𝓗.derivDef_2 x a v (E₀ i) (E₀ j) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hs (E₀ j) (E₀ i)]
        ring

theorem sum_mem_lem_934 {F τ : Type} [Fintype τ] [Field F] (x : 𝒞.θ ⊕ 𝒞.η → F) (a : 𝒞.θ) (c : τ → F)
    (v : τ → 𝒞.θ ⊕ 𝒞.η → F) (e e' : 𝓗.E) :
    𝓗.derivDef_2 x a (∑ t, c t • v t) e e' = ∑ t, c t * 𝓗.derivDef_2 x a (v t) e e' := by
  simp only [WittSubspaceLawsNs2.derivDef_2, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun c' _ => ?_
  ring

theorem sum_prop_lem_80 {F τ : Type} [Fintype τ] [Field F] {x : 𝒞.θ ⊕ 𝒞.η → F} (c : τ → F)
    {v : τ → 𝒞.θ ⊕ 𝒞.η → F} (core_arithmetic_eq_lem_15176 : ∀ t, WittSubspaceLawsNs2.ConvexMeasureConeNs6 𝒞 x (v t)) :
    WittSubspaceLawsNs2.ConvexMeasureConeNs6 𝒞 x (∑ t, c t • v t) := by
  intro G hG
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun t _ => ?_
  simp only [mul_assoc, ← Finset.mul_sum, core_arithmetic_eq_lem_15176 t G hG, mul_zero]

theorem abelian_heights_le_lem_322 {G G' : ℕ → ℕ} (hG : Lift G G') {s k t : ℕ} (hk : k ≤ s) (ht : t ≤ s * s) :
    G s + s + k * G (s + s * s) + k * t * s ≤ G' s := by
  have hg := hG.1
  have h1 : s ≤ G^[1] s := hg.core_arithmetic_le_lem_262 1 s
  have val_fld_2938 : G s ≤ G^[1] s := by simp
  have h2 : s * s ≤ G^[2] s := hg.tensor_liouville_le_lem_8 h1 h1
  have h3 : s + s * s ≤ G^[3] s := hg.log_le_lem_14 (hg.up h1 (by norm_num)) h2
  have h4 : G (s + s * s) ≤ G^[4] s := hg.abelian_heights_le_lem_2 h3
  have h_le_hyp_14932 : k ≤ G^[4] s := hg.up (hk.trans h1) (by norm_num)
  have h5 : k * G (s + s * s) ≤ G^[5] s := hg.tensor_liouville_le_lem_8 h_le_hyp_14932 h4
  have matrix_linear_prop_lem_1010 : t ≤ G^[4] s := hg.up (ht.trans h2) (by norm_num)
  have h_step_hyp_6076 : k * t ≤ G^[5] s := hg.tensor_liouville_le_lem_8 h_le_hyp_14932 matrix_linear_prop_lem_1010
  have core_arithmetic_eq_lem_23628 : k * t * s ≤ G^[6] s := hg.tensor_liouville_le_lem_8 h_step_hyp_6076 (hg.up h1 (by norm_num))
  have h2' : G s + s ≤ G^[2] s := hg.log_le_lem_14 val_fld_2938 h1
  have h_ne_zero_hyp_922 : G s + s + k * G (s + s * s) ≤ G^[6] s := hg.log_le_lem_14 (hg.up h2' (by norm_num)) (hg.up h5 (by norm_num))
  exact hG.le (hg.log_le_lem_14 h_ne_zero_hyp_922 core_arithmetic_eq_lem_23628) (by norm_num)

end WittSubspaceNs850

open WittSubspaceNs850 in
public theorem witt_subspace_exists_lem_160 : WittSubspaceNs850 := by
  intro G G' hG h_le_hyp_10642 h_le_hyp_9776 s g N k 𝒞 𝓗 τ L L' _ _ _ _ _ _ _ _ y x a₀ E₀ T v col hsize hL h_step_hyp_58940 core_arithmetic_eq_lem_15176 A hrank
  obtain ⟨-, hL2, val_fld_4420, val_fld_1586⟩ := hL L' x h_step_hyp_58940.isOpen
  have h_eq_hyp_3386 : aeval x (𝓗.D E₀) ≠ 0 := h_step_hyp_58940.ne_zero.1
  have hx1 : x (.inl a₀) = 1 := by rw [h_step_hyp_58940.base, h_step_hyp_58940.one, map_one]
  set H := 𝓗.wittSubspaceDef_16 x E₀ with hH
  set B : τ → Matrix (Fin g) (Fin g) L' :=
    fun t => Matrix.of fun i j => 𝓗.derivDef_2 x a₀ (v t) (E₀ i) (E₀ j) / aeval x (𝓗.D E₀) ^ 2 with hB
  have h_mem_hyp_2742 (e : 𝓗.E) (t : τ) (e' : 𝓗.E) : H e ⬝ᵥ B t *ᵥ H e' = 𝓗.derivDef_2 x a₀ (v t) e e' := by
    have h2 := sum_eq_lem_994 𝓗 hL h_step_hyp_58940.isOpen (core_arithmetic_eq_lem_15176 t).1 a₀ E₀ e e'
    rw [← mul_right_inj' (pow_ne_zero 2 h_eq_hyp_3386), h2]
    simp only [hH, dotProduct, mulVec, hB, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have val_fld_5152 : aeval x (𝓗.D E₀) ^ 2 ≠ 0 := pow_ne_zero 2 h_eq_hyp_3386
    first | (field_simp; ring) | field_simp
  have heq : (fun e (q : τ × 𝓗.E) => H e ⬝ᵥ B q.1 *ᵥ H q.2) = A := funext fun e => funext fun q => h_mem_hyp_2742 e q.1 q.2
  have h_step_hyp_47240 : IsMatrixLinearNeZeroPred64 (fun e (q : τ × 𝓗.E) => H e ⬝ᵥ B q.1 *ᵥ H q.2) col := by rw [heq]; exact hrank
  have h_lt_hyp_224 : k ≤ g := by
    obtain ⟨row, artin_galois_le_lem_3434⟩ := Function.ne_iff.1 hrank.1
    have hfac : (Matrix.of fun i j => A (row i) (col j)) =
        (Matrix.of fun i l => H (row i) l) * (Matrix.of fun l j => (B (col j).1 *ᵥ H (col j).2) l) := by
      ext i j
      rw [Matrix.mul_apply, ← heq]
      rfl
    have diff_det_eq_of_matrix_lem_6 : (Matrix.of fun i j => A (row i) (col j)).det ≠ 0 := artin_galois_le_lem_3434
    rw [hfac] at diff_det_eq_of_matrix_lem_6
    have hrk := Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 diff_det_eq_of_matrix_lem_6))
    have h2 := Matrix.rank_mul_le_left (Matrix.of fun i l => H (row i) l)
      (Matrix.of fun l j => (B (col j).1 *ᵥ H (col j).2) l)
    have h3 := Matrix.rank_le_width (Matrix.of fun i l => H (row i) l)
    simp only [Fintype.card_fin] at hrk h3
    omega
  have hsym (t : τ) : (B t).IsSymm := Matrix.IsSymm.ext fun i j => by
    simp only [hB, Matrix.of_apply, (val_fld_1586 (v t) (core_arithmetic_eq_lem_15176 t).1 a₀ (E₀ i) (E₀ j)).1]
  have h_step_hyp_60176 {v' : 𝒞.θ ⊕ 𝒞.η → L'} (ht : WittSubspaceLawsNs2.ConvexMeasureConeNs6 𝒞 x v')
      (h0 : ∀ i j, 𝓗.derivDef_2 x a₀ v' (E₀ i) (E₀ j) = 0) (e e' : 𝓗.E) : 𝓗.derivDef_2 x a₀ v' e e' = 0 := by
    have h2 := sum_eq_lem_994 𝓗 hL h_step_hyp_58940.isOpen ht a₀ E₀ e e'
    simp only [h0, mul_zero, Finset.sum_const_zero] at h2
    exact (mul_eq_zero.1 h2).resolve_left (pow_ne_zero 2 h_eq_hyp_3386)
  have hind : LinearIndependent L' B := by
    rw [Fintype.linearIndependent_iff]
    intro c hc t₀
    have htan := sum_prop_lem_80 c fun t => (core_arithmetic_eq_lem_15176 t).1
    have ha₀ : (∑ t, c t • v t) (.inl a₀) = 0 := by
      simp [Finset.sum_apply, (core_arithmetic_eq_lem_15176 _).2.1]
    have h0 (i j : Fin g) : 𝓗.derivDef_2 x a₀ (∑ t, c t • v t) (E₀ i) (E₀ j) = 0 := by
      have hij := congrFun (congrFun hc i) j
      simp only [Matrix.sum_apply, Matrix.smul_apply, hB, Matrix.of_apply, smul_eq_mul, Matrix.zero_apply] at hij
      rw [sum_mem_lem_934]
      calc ∑ t, c t * 𝓗.derivDef_2 x a₀ (v t) (E₀ i) (E₀ j)
          = (∑ t, c t * (𝓗.derivDef_2 x a₀ (v t) (E₀ i) (E₀ j) / aeval x (𝓗.D E₀) ^ 2)) * aeval x (𝓗.D E₀) ^ 2 := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun t _ => ?_
            field_simp
        _ = 0 := by rw [hij, zero_mul]
    have core_arithmetic_eq_lem_7230 := h_step_hyp_58940.injective _ htan ha₀ (h_step_hyp_60176 htan h0) (T t₀)
    simpa [Finset.sum_apply, (core_arithmetic_eq_lem_15176 _).2.2] using core_arithmetic_eq_lem_7230
  have h_mem_hyp_2074 : Submodule.span L' (Set.range H) = ⊤ := by
    refine eq_top_iff.2 fun w _ => ?_
    rw [pi_eq_sum_univ w]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    have hj : (fun i => if j = i then (1 : L') else 0) = (aeval x (𝓗.D E₀))⁻¹ • H (E₀ j) := by
      funext i
      simp only [Pi.smul_apply, smul_eq_mul, hH]
      by_cases hji : j = i
      · subst hji
        simp [WittSubspaceLawsNs2.wittSubspaceDef_16, h_eq_hyp_3386]
      · rw [if_neg hji, hL2 E₀ j i hji, mul_zero]
    rw [hj]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  have h_le_hyp_15172 : card τ ≤ g * g := by
    have := hind.fintype_card_le_finrank
    simpa [Module.finrank_matrix] using this
  have hnum := hsize.matrix_linear_le_lem_2140
  rw [Fintype.card_sum] at hnum
  have hgs : g ≤ s := by omega
  have matrix_linear_exists_of_surj_lem : k ≤ s := h_lt_hyp_224.trans hgs
  have h_mem_hyp_4058 : card τ ≤ s * s := h_le_hyp_15172.trans (Nat.mul_le_mul hgs hgs)
  have hτ1 : 1 ≤ card τ := Fintype.card_pos
  have h_prod_le_hyp_10 : (2 * card τ - 2) * k ≤ 2 * g ^ 3 := by
    calc (2 * card τ - 2) * k ≤ (2 * (g * g)) * g := Nat.mul_le_mul (by omega) h_lt_hyp_224
      _ = 2 * g ^ 3 := by ring
  obtain ⟨hvol, h_step_hyp_61518⟩ := h_le_hyp_9776 s g k 𝓗.E τ L' H B col _ (by omega) hsym hind h_mem_hyp_2074 h_step_hyp_47240
    (h_step_hyp_58940.positive _ h_prod_le_hyp_10)
  rw [heq] at h_step_hyp_61518
  have h_step_hyp_7434 := h_step_hyp_58940.polynomial_rings_eq_lem_5214
  set r : 𝒞.θ × 𝓗.E × 𝓗.E × 𝒞.θ → L' := fun q => aeval x (𝓗.R q.1 q.2.1 q.2.2.1 q.2.2.2)
  have h_eq_hyp_5408 := h_le_hyp_10642 (s + s * s) g 𝒞.θ 𝓗.E τ L' (x ∘ Sum.inl) (fun t => v t ∘ Sum.inl) H B r (by omega) hvol
    (fun a e e' => val_fld_4420 a e e') (fun a e e' t => by
      show x (.inl a) ^ 2 * _ = 𝓗.derivDef_2 x a (v t) e e'
      rw [h_mem_hyp_2742, (val_fld_1586 (v t) (core_arithmetic_eq_lem_15176 t).1 a₀ e e').2.1 a, hx1, one_pow, one_mul])
    (Function.ne_iff.2 ⟨a₀, by simp [hx1]⟩)
  have hC := abelian_heights_le_lem_322 hG matrix_linear_exists_of_surj_lem h_mem_hyp_4058
  have h_mem_hyp_258 : ((G s + s + k * G (s + s * s) + k * card τ * s : ℕ) : ℝ) * finrank ℚ L' ≤ (G' s : ℝ) * finrank ℚ L' :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hC) (Nat.cast_nonneg _)
  push_cast at h_mem_hyp_258
  have h_eq_hyp_9428 : (((2 * card τ - 2) * k : ℕ) : ℝ) = (2 * card τ - 2) * k := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [h_eq_hyp_9428] at h_step_hyp_61518
  have h1 := mul_le_mul_of_nonneg_left h_eq_hyp_5408 (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
  have h2 := mul_le_mul_of_nonneg_left h_step_hyp_7434 (by positivity : (0 : ℝ) ≤ k * card τ)
  refine ⟨h_lt_hyp_224, ?_⟩
  linarith
