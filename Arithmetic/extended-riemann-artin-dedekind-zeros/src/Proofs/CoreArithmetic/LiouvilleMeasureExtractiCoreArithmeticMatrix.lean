module

public import Proofs.TensorLiouville.LiouvilleMeasureExtractiNormLe1004Part2
import Proofs.CoreArithmetic.CoreArithmeticNs1648MulCoreArithmeticEqPart2
import Proofs.CoreArithmetic.CoreArithmeticNs1648LogExpCardPart2
import Proofs.CoreArithmetic.CoreArithmeticNs1520MatrixEq2176Part2

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction

variable {A B ι κ ι' κ' : Type} [Fintype A] [Fintype B] [Fintype ι] [Fintype κ] [Fintype ι']
  [Fintype κ'] (F : Flat)

theorem core_arithmetic_prop_of_matrix_lem_118 {s R G : ℝ} (hG : 0 < G) (b : κ → TensorLiouvilleTellNs A) (a : ι → TensorLiouvilleTellNs A) (m : Matrix κ ι ℚ)
    (b' : κ' → TensorLiouvilleTellNs B) (a' : ι' → TensorLiouvilleTellNs B) (m' : Matrix κ' ι' ℚ) (hR : 0 ≤ R)
    (hb : ∀ k, (b k).sum_mem_of_ideal_lem_10 ≤ R) (ha : ∀ i, (a i).sum_mem_of_ideal_lem_10 ≤ R)
    (hb' : ∀ k, (b' k).sum_mem_of_ideal_lem_10 ≤ R) (ha' : ∀ i, (a' i).sum_mem_of_ideal_lem_10 ≤ R) [Nonempty A] [Nonempty B] :
    let P := (poly_exists_lem_16 s (fun k : κ × κ' => (b k.1).mul (b' k.2))
      (fun i : ι × ι' => (a i.1).mul (a' i.2)) (Matrix.kroneckerMap (· * ·) m m')).ex F G
    let Q := (poly_exists_lem_16 s b a m).ex F G * (poly_exists_lem_16 s b' a' m').ex F G
    Q ≤ P ∧ P ≤ Q * Real.exp (7 * R *
      (Real.log (Fintype.card (ι × ι')) + Real.log (Fintype.card (κ × κ'))) / G) := by
  have n := TensorLiouvilleTellNs.norm_le_lem_1134 (A := A)
  have n' := TensorLiouvilleTellNs.norm_le_lem_1134 (A := B)
  refine ⟨CoreArithmeticNs1648.matrix_le_lem_122 F b a m b' a' m' hG, ?_⟩
  refine (CoreArithmeticNs1648.matrix_log_le_of_norm_lem F b a m b' a' m' hG hR (fun k l => (n _ l).trans (hb k))
    (fun i l => (n _ l).trans (ha i)) (fun k l => (n' _ l).trans (hb' k))
    (fun i l => (n' _ l).trans (ha' i))).trans ?_
  have := Real.pi_le_four
  gcongr
  · exact mul_nonneg (CoreArithmeticNs3752.exp_ne_zero_lem_4 ..) (CoreArithmeticNs3752.exp_ne_zero_lem_4 ..)
  · linarith

theorem core_arithmetic_eq_lem_12244 (s G : ℝ) (t u : TensorLiouvilleTellNs A) (t' u' : TensorLiouvilleTellNs B) :
    (mvpoly_poly_eq_lem_28 s (t.mul t') (u.mul u')).ex F G = (mvpoly_poly_eq_lem_28 s t u).ex F G * (mvpoly_poly_eq_lem_28 s t' u').ex F G :=
  CoreArithmeticNs1648.core_arithmetic_eq_lem_12244 F s G t u t' u'
theorem exp_eq_of_matrix_lem_16 (s G c d : ℝ) (b : κ → TensorLiouvilleTellNs A) (a : ι → TensorLiouvilleTellNs A) (m : Matrix κ ι ℚ) :
    (poly_exists_lem_16 s (fun k => (b k).up d) (fun i => (a i).up c) m).ex F G =
      Real.exp ((c + d) / G) * (poly_exists_lem_16 s b a m).ex F G := by
  rw [exp_eq_of_matrix_lem_6, add_comm]
theorem prod_eq_lem_190 {P : Type} [Fintype P] [DecidableEq P] {A : P → Type} [∀ p, Fintype (A p)]
    (s G : ℝ) (t u : ∀ p, TensorLiouvilleTellNs (A p)) :
    (mvpoly_poly_eq_lem_28 s (TensorLiouvilleTellNs.coreArithmeticDef_34 t) (TensorLiouvilleTellNs.coreArithmeticDef_34 u)).ex F G = ∏ p, (mvpoly_poly_eq_lem_28 s (t p) (u p)).ex F G :=
  CoreArithmeticNs1648.prod_eq_lem_190 F s G t u
theorem card_le_lem_536 {P : Type} [Fintype P] [DecidableEq P] (s : ℝ) {G : ℝ} (hG : 0 < G)
    (t : TensorLiouvilleTellNs A) (a : ι → TensorLiouvilleTellNs A) :
    (poly_exists_lem_16 s (fun _ : Unit => t) a fun _ _ => 1).ex F G ^ Fintype.card P ≤
      (poly_exists_lem_16 s (fun _ : Unit => TensorLiouvilleTellNs.coreArithmeticDef_34 fun _ : P => t) (fun f : P → ι => TensorLiouvilleTellNs.coreArithmeticDef_34 fun p => a (f p))
        fun _ _ => 1).ex F G :=
  CoreArithmeticNs1648.card_le_lem_536 F hG t a
theorem core_arithmetic_prop_lem_502 (s s' : ℝ) (t u : TensorLiouvilleTellNs A) : (mvpoly_poly_eq_lem_28 (s + s') t u).TensorLiouvilleNs146
    ((mvpoly_poly_eq_lem_28 s (TensorLiouvilleTellNs.polynomialRingsDef_20 A) u).mul ((mvpoly_poly_eq_lem_28 s' t (TensorLiouvilleTellNs.polynomialRingsDef_20 A)).shift !₂[0, s])) :=
  CoreArithmeticNs1648.core_arithmetic_prop_lem_502 s s' t u

theorem core_arithmetic_prop_lem_1980 (s : ℝ) (τ u : TensorLiouvilleTellNs A) : (mvpoly_poly_eq_lem_28 s τ u).TensorLiouvilleNs146 ((mvpoly_poly_eq_lem_28 s (TensorLiouvilleTellNs.polynomialRingsDef_20 A) u).mul
    ((mvpoly_poly_eq_lem_28 0 τ (TensorLiouvilleTellNs.polynomialRingsDef_20 A)).shift !₂[0, s])) := by
  simpa using core_arithmetic_prop_lem_502 s 0 τ u

variable {S C R C' R' : Type} {𝒜 ℬ : S → Type} [∀ σ, Fintype (𝒜 σ)] [∀ σ, Fintype (ℬ σ)]
  {𝒰 : Filter S} [𝒰.NeBot] {s : ℝ} {u : C → ∀ σ, TensorLiouvilleTellNs (𝒜 σ)} {t : R → ∀ σ, TensorLiouvilleTellNs (𝒜 σ)}
  {u' : C' → ∀ σ, TensorLiouvilleTellNs (ℬ σ)} {t' : R' → ∀ σ, TensorLiouvilleTellNs (ℬ σ)}

theorem TensorLiouvilleNs54.mul (hs : 0 < s) {r : PolynomialRingsNs2058 C R} {r' : PolynomialRingsNs2058 C' R'} {r₂ : PolynomialRingsNs2058 (C × C') (R × R')}
    (h : TensorLiouvilleNs54 F 𝒰 s u t r) (h' : TensorLiouvilleNs54 F 𝒰 s u' t' r')
    (h₂ : TensorLiouvilleNs54 F 𝒰 s (fun c σ => (u c.1 σ).mul (u' c.2 σ)) (fun k σ => (t k.1 σ).mul (t' k.2 σ)) r₂)
    (hu : CombinatoricsGraphNs74 𝒰 u) (ht : CombinatoricsGraphNs74 𝒰 t) (hu' : CombinatoricsGraphNs74 𝒰 u') (ht' : CombinatoricsGraphNs74 𝒰 t')
    (hA : ∀ᶠ σ in 𝒰, Nonempty (𝒜 σ) ∧ Nonempty (ℬ σ))
    (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ) (b' : κ' → Tag R') (a' : ι' → Tag C')
    (m' : Matrix κ' ι' ℚ) :
    r₂.N (fun k : κ × κ' => (b k.1).mul (b' k.2)) (fun i : ι × ι' => (a i.1).mul (a' i.2))
      (Matrix.kroneckerMap (· * ·) m m') = r.N b a m * r'.N b' a' m' := by
  obtain ⟨ρ, hρ, h0, h_step_hyp_51088, h_eq_hyp_5982⟩ := CoreArithmeticNs558.tendsto_norm_le_lem hu ht (fun i => (a i).c) (b · |>.c)
  obtain ⟨ρ', h_le_hyp_10960, h_deriv_hyp_28, h_eq_hyp_3064, h_step_hyp_49528⟩ :=
    CoreArithmeticNs558.tendsto_norm_le_lem hu' ht' (fun i => (a' i).c) (b' · |>.c)
  have l₂ := h₂ (fun k : κ × κ' => (b k.1).mul (b' k.2)) (fun i : ι × ι' => (a i.1).mul (a' i.2))
    (Matrix.kroneckerMap (· * ·) m m')
  simp only [Tag.mul, mul_add, neg_add, ← CoreArithmeticNs1520.core_arithmetic_eq_lem_14304] at l₂
  rw [← NNReal.coe_inj, NNReal.coe_mul]
  have l := (h b a m).mul (h' b' a' m')
  refine le_antisymm (le_of_tendsto_of_tendsto l₂ (CoreArithmeticNs558.tendsto_exp_eq_lem_2 (s := s) l
    (hρ.add h_le_hyp_10960 |>.trans (by simp)) (Real.log (Fintype.card (ι × ι')) +
      Real.log (Fintype.card (κ × κ')))) ?_) (le_of_tendsto_of_tendsto l l₂ ?_) <;>
    filter_upwards [hA] with σ ⟨_, _⟩
  · exact CoreArithmeticNs1648.matrix_log_le_of_norm_lem F (fun k => (t (b k).c σ).up (-(s * (b k).h)))
      (fun i => (u (a i).c σ).up (s * (a i).h)) m (fun k => (t' (b' k).c σ).up (-(s * (b' k).h)))
      (fun i => (u' (a' i).c σ).up (s * (a' i).h)) m' hs (add_nonneg (h0 σ) (h_deriv_hyp_28 σ))
      (fun k l => (h_eq_hyp_5982 σ k l).trans (le_add_of_nonneg_right (h_deriv_hyp_28 σ)))
      (fun i l => (h_step_hyp_51088 σ i l).trans (le_add_of_nonneg_right (h_deriv_hyp_28 σ)))
      (fun k l => (h_step_hyp_49528 σ k l).trans (le_add_of_nonneg_left (h0 σ)))
      (fun i l => (h_eq_hyp_3064 σ i l).trans (le_add_of_nonneg_left (h0 σ)))
  · exact CoreArithmeticNs1648.matrix_le_lem_122 F (fun k => (t (b k).c σ).up (-(s * (b k).h)))
      (fun i => (u (a i).c σ).up (s * (a i).h)) m (fun k => (t' (b' k).c σ).up (-(s * (b' k).h)))
      (fun i => (u' (a' i).c σ).up (s * (a' i).h)) m' hs

private theorem TensorLiouvilleNs54.core_arithmetic_prop_of_tendsto_norm_lem (hs : 0 < s) {r : PolynomialRingsNs2058 C R} (h : TensorLiouvilleNs54 F 𝒰 s u t r) {τ t₀ : R}
    {ρ : S → ℝ} (hρ : Tendsto ρ 𝒰 (𝓝 0)) (h0 : ∀ σ, 0 ≤ ρ σ)
    (hY : ∀ᶠ σ in 𝒰, ∃ Y : CoreArithmeticNs3752, Y.T ≠ 0 ∧ Y.IsMatrixDetNeZeroPred8 F ≤ 0 ∧ (∀ v, ‖Y.y v‖ ≤ ρ σ) ∧
      (t τ σ).TensorLiouvilleNs146 (CoreArithmeticNs1648.coreArithmeticDef_1396 (t t₀ σ) Y)) : r.CoreArithmeticNs898 τ t₀ := by
  intro ι κ _ _ b a m c
  have e : ∀ (x : R) σ, (fun o : Option κ => (t (o.elim ⟨x, c⟩ b).c σ).up
      (-(s * (o.elim ⟨x, c⟩ b).h))) =
      fun o => o.elim ((t x σ).up (-(s * c))) fun k => (t (b k).c σ).up (-(s * (b k).h)) := by
    intro x σ; funext o; cases o <;> rfl
  have l := h (fun o => o.elim ⟨τ, c⟩ b) a m
  have l₀ := CoreArithmeticNs558.tendsto_exp_eq_lem_2 (s := s) (h (fun o => o.elim ⟨t₀, c⟩ b) a m) hρ
    (Real.log 2)
  simp only [e] at l l₀
  refine NNReal.coe_le_coe.1 (le_of_tendsto_of_tendsto l l₀ ?_)
  filter_upwards [hY] with σ ⟨Y, hT, core_arithmetic_eq_lem_15176, hy, hi⟩
  refine (CoreArithmeticNs1648.log_exp_le_of_matrix_norm_lem_2 F hi hT (h0 σ) hy hs _ _ _ m).trans
    (mul_le_mul_of_nonneg_right (CoreArithmeticNs3752.TensorLiouvilleNs146.combinatorics_graph_le_lem_722 F (tensor_liouville_prop_of_matrix_lem_8 (fun o => ?_) (fun _ => .core_arithmetic_eq_lem_114 _) m)
      hs) (by positivity))
  exact o.rec ((TensorLiouvilleTellNs.TensorLiouvilleNs146.core_arithmetic_eq_lem_114 _).up (by linarith)) fun _ => .core_arithmetic_eq_lem_114 _

omit [𝒰.NeBot] in
private theorem norm_ne_zero_lem_14 {τ t₀ : R} (h₀ : ∀ᶠ σ in 𝒰, (TensorLiouvilleTellNs.polynomialRingsDef_20 _).TensorLiouvilleNs146 (t t₀ σ))
    (hg : ∀ᶠ σ in 𝒰, (t τ σ).wittSubspaceDef_534 F ≤ 0) : ∀ᶠ σ in 𝒰, ∃ Y : CoreArithmeticNs3752, Y.T ≠ 0 ∧ Y.IsMatrixDetNeZeroPred8 F ≤ 0 ∧
      (∀ v, ‖Y.y v‖ ≤ (t τ σ).sum_mem_of_ideal_lem_10) ∧ (t τ σ).TensorLiouvilleNs146 (CoreArithmeticNs1648.coreArithmeticDef_1396 (t t₀ σ) Y) := by
  filter_upwards [h₀, hg] with σ h₁ h₂
  obtain ⟨Y, hT, core_arithmetic_eq_lem_15176, hy, hi⟩ :=
    CoreArithmeticNs1648.deriv_exists_of_mvpoly_poly_lem_14 F (t τ σ) (TensorLiouvilleTellNs.norm_le_lem_1004 _) (TensorLiouvilleTellNs.norm_le_lem_1134 _)
  exact ⟨Y, hT, core_arithmetic_eq_lem_15176 ▸ h₂, hy, hi.trans (CoreArithmeticNs1648.core_arithmetic_eq_lem_11366 h₁ Y)⟩

theorem TensorLiouvilleNs54.core_arithmetic_prop_lem_3234 (hs : 0 < s) {r : PolynomialRingsNs2058 C R} (h : TensorLiouvilleNs54 F 𝒰 s u t r) (ht : CombinatoricsGraphNs74 𝒰 t)
    {τ t₀ : R} (h₀ : ∀ᶠ σ in 𝒰, (TensorLiouvilleTellNs.polynomialRingsDef_20 _).TensorLiouvilleNs146 (t t₀ σ))
    (hg : ∀ᶠ σ in 𝒰, (t τ σ).wittSubspaceDef_534 F ≤ 0) : r.CoreArithmeticNs898 τ t₀ :=
  h.core_arithmetic_prop_of_tendsto_norm_lem F hs (ht τ) (fun _ => TensorLiouvilleTellNs.norm_le_lem_1004 _) (norm_ne_zero_lem_14 F h₀ hg)

theorem TensorLiouvilleNs54.core_arithmetic_prop_lem_2014 (hs : 0 < s) {tensorLiouvilleDef_56 : C → ∀ σ, TensorLiouvilleTellNs (𝒜 σ × ℬ σ)} {r₂ : PolynomialRingsNs2058 C (R × R')}
    (h : TensorLiouvilleNs54 F 𝒰 s tensorLiouvilleDef_56 (fun k σ => (t k.1 σ).mul (t' k.2 σ)) r₂) (ht : CombinatoricsGraphNs74 𝒰 t) {τ t₀ : R}
    (h₀ : ∀ᶠ σ in 𝒰, (TensorLiouvilleTellNs.polynomialRingsDef_20 _).TensorLiouvilleNs146 (t t₀ σ)) (hg : ∀ᶠ σ in 𝒰, (t τ σ).wittSubspaceDef_534 F ≤ 0)
    (k : R') : r₂.CoreArithmeticNs898 (τ, k) (t₀, k) :=
  h.core_arithmetic_prop_of_tendsto_norm_lem F hs (ht τ) (fun _ => TensorLiouvilleTellNs.norm_le_lem_1004 _) <| (norm_ne_zero_lem_14 F h₀ hg).mono
    fun _ ⟨Y, hT, core_arithmetic_eq_lem_15176, hy, hi⟩ =>
      ⟨Y, hT, core_arithmetic_eq_lem_15176, hy, (hi.mul (.core_arithmetic_eq_lem_114 _)).trans (CoreArithmeticNs1648.abs_lt_lem_32 _ _ _)⟩
theorem TensorLiouvilleNs54.core_arithmetic_prop_lem_3216 (hs : 0 < s) {tensorLiouvilleDef_56 : C → ∀ σ, TensorLiouvilleTellNs (𝒜 σ × ℬ σ)} {r₂ : PolynomialRingsNs2058 C (R × R')}
    (h : TensorLiouvilleNs54 F 𝒰 s tensorLiouvilleDef_56 (fun k σ => (t k.1 σ).mul (t' k.2 σ)) r₂) (ht : CombinatoricsGraphNs74 𝒰 t') {τ t₀ : R'}
    (h₀ : ∀ᶠ σ in 𝒰, (TensorLiouvilleTellNs.polynomialRingsDef_20 _).TensorLiouvilleNs146 (t' t₀ σ)) (hg : ∀ᶠ σ in 𝒰, (t' τ σ).wittSubspaceDef_534 F ≤ 0)
    (k : R) : r₂.CoreArithmeticNs898 (k, τ) (k, t₀) :=
  h.core_arithmetic_prop_of_tendsto_norm_lem F hs (ht τ) (fun _ => TensorLiouvilleTellNs.norm_le_lem_1004 _) <| (norm_ne_zero_lem_14 F h₀ hg).mono
    fun _ ⟨Y, hT, core_arithmetic_eq_lem_15176, hy, hi⟩ =>
      ⟨Y, hT, core_arithmetic_eq_lem_15176, hy, ((TensorLiouvilleTellNs.TensorLiouvilleNs146.core_arithmetic_eq_lem_114 _).mul hi).trans (CoreArithmeticNs1648.abs_lt_lem_236 _ _ _)⟩

theorem CoreArithmeticNs760.CoreArithmeticNs898.core_arithmetic_eq_lem_22914 {r : PolynomialRingsNs2058 C R} {u u₀ : C} (h : r.matrix_lt_lem.CoreArithmeticNs898 u u₀) :
    r.MatrixStruct16 u u₀ := by
  intro ι κ _ _ b a m c
  simpa only [CoreArithmeticNs1520.core_arithmetic_eq_of_matrix_lem_62] using CoreArithmeticNs1520.core_arithmetic_lt_lem_292 h b a m c

end PlacedTensorLiouville.LiouvilleMeasureExtraction
