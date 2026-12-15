import Proofs.CoreArithmetic.CoreArithmeticNs3352CoreArithmetic186
import Proofs.PolynomialRings.CoreArithmeticNs3352CombinatoricsGraphLe

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1968.MatrixLinearNs1352
open Matrix MvPowerSeries CoreArithmeticNs1734 CoreArithmeticNs1734.CoreArithmeticNs2402 CoreArithmeticNs1734.MatrixLinearNs1352
open W (CombinatoricsGraphNs186)
open W.MatrixLinearNs852 (mono mvpoly_poly_eq_lem_20 mvpoly_poly_eq_lem mul TensorLiouvilleStruct26 sum_prod_mem_of_mvpoly_poly_lem matrix_linear_prop_of_mvpoly_poly_lem_16 matrix_linear_eq_lem_8390 IsCoreArithmeticExistsPred22)
open PureShimuraBounds (A ContainsSpecialLinear)
open PureShimuraBounds.CoreArithmeticNs3352 (finrank_card_eq_zero_of_submodule_abs_lem mono_le_lem_34 mono_eq_lem_118 abelian_heights_le_lem_14 norm_sum_le_lem_24 norm_le_lem polyDef_8)

section
variable (ρ α β : Type) [Fintype ρ] [Fintype α] [Fintype β]
def cardDef_58 : ℕ := Fintype.card ρ + (Fintype.card ρ * (Fintype.card (ρ × β) + Fintype.card ρ) + Fintype.card (ρ × α))
def IsMatrixCardIffPred : ℕ := Fintype.card (Option α) * (cardDef_58 ρ (Option α) β + Fintype.card (Option α))
theorem matrix_eq_zero_of_card_lem : ∀ (B : ℝ) (M : Matrix ρ α ℂ) (M' : Matrix ρ β ℂ),
    1 ≤ B → (∀ i j, ArtinGaloisNs2100 B (M i j)) → (∀ i j, ArtinGaloisNs2100 B (M' i j)) → ∃ L : Matrix α α ℂ, (∀ i j, CombinatoricsGraphNs186 (cardDef_58 ρ α β * B) (L i j)) ∧
      ∀ a, (∃ c, M *ᵥ a = M' *ᵥ c) ↔ L *ᵥ a = 0 := by
  classical
  rw [cardDef_58]
  set r := Fintype.card ρ with hr
  intro B M M' WittSubspaceNs1172 h h'
  obtain ⟨d, d0, hd⟩ := den (fun z : ρ × α => M z.1 z.2) fun z => h _ _
  obtain ⟨d', h_finrank_le_hyp_128, hd'⟩ := den (fun z : ρ × β => M' z.1 z.2) fun z => h' _ _
  have H := matrix_linear_eq_lem_8390 β ρ (fun j i => d' * M' i j) _ r (by positivity) (fun j i => hd' (i, j))
    ((Submodule.finrank_le _).trans (Module.finrank_fintype_fun_eq_card ℂ).le)
  have e0 : ∀ v : ρ → ℂ, (∀ j, (fun i => d' * M' i j) ⬝ᵥ v = 0) ↔ v ᵥ* M' = 0 := fun v =>
    (forall_congr' fun j => by simp [dotProduct, vecMul, mul_assoc, ← Finset.mul_sum, h_finrank_le_hyp_128, mul_comm (v _)]).trans funext_iff.symm
  simp only [e0] at H
  set S := {v : ρ → ℂ | v ᵥ* M' = 0 ∧ ∀ j, CombinatoricsGraphNs186 (r * (Fintype.card (ρ × β) * B + r)) (v j)}
  obtain ⟨f, f1, f2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℂ ((fun v => v ᵥ* (d • M)) '' S)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le ((Fintype.card_fin _).trans_le
    ((Submodule.finrank_le (Submodule.span ℂ ((fun v => v ᵥ* (d • M)) '' S))).trans (Module.finrank_fintype_fun_eq_card ℂ).le))
  have sp : ∀ {κ : Type} [Fintype κ] (T : Set (κ → ℂ)) (a : κ → ℂ), (∀ v ∈ T, v ⬝ᵥ a = 0) →
      ∀ v ∈ Submodule.span ℂ T, v ⬝ᵥ a = 0 := fun T a h v core_arithmetic_eq_lem_15176 => by
    induction core_arithmetic_eq_lem_15176 using Submodule.span_induction with
    | mem v core_arithmetic_eq_lem_15176 => exact h v core_arithmetic_eq_lem_15176
    | zero => simp
    | add u v _ _ a b => rw [add_dotProduct, a, b, add_zero]
    | smul c v _ a => rw [smul_dotProduct, a, smul_zero]
  have row : ∀ i, Function.extend e f 0 i ∈ (fun v => v ᵥ* (d • M)) '' S := fun i => by
    by_cases z : ∃ l, e l = i
    · obtain ⟨l, rfl⟩ := z
      rw [e.injective.extend_apply]; exact f1 l
    · rw [Function.extend_apply' _ _ _ z]
      exact ⟨0, ⟨zero_vecMul _, fun _ => mvpoly_poly_eq_lem_20⟩, zero_vecMul _⟩
  refine ⟨of (Function.extend e f 0), fun i j => ?_, fun a => ⟨fun ⟨c, hc⟩ => funext fun i => ?_, fun z => ?_⟩⟩
  · obtain ⟨v, core_arithmetic_eq_lem_15176, e⟩ := row i
    have := matrix_linear_prop_of_mvpoly_poly_lem_16 (B' := r) Finset.univ (fun _ => 1) (fun l => v l * (d * M l j)) (fun l _ => mul (core_arithmetic_eq_lem_15176.2 l) (hd (l, j))) (by
      simp only [Int.cast_one, abs_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      linarith [Real.add_one_le_exp (r : ℝ)])
    rw [of_apply, ← e]
    simp only [Int.cast_one, one_mul] at this
    refine mono this ?_
    have abelianHeightsDef_526 : (0 : ℝ) ≤ r := r.cast_nonneg
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left WittSubspaceNs1172 abelianHeightsDef_526, mul_le_mul_of_nonneg_left WittSubspaceNs1172 (mul_nonneg abelianHeightsDef_526 abelianHeightsDef_526)]
  · obtain ⟨v, core_arithmetic_eq_lem_15176, e⟩ := row i
    refine (congrArg (· ⬝ᵥ a) e).symm.trans ?_
    rw [← dotProduct_mulVec, smul_mulVec, hc, dotProduct_smul, dotProduct_mulVec, core_arithmetic_eq_lem_15176.1, zero_dotProduct, smul_zero]
    rfl
  · by_contra hc
    obtain ⟨φ, h_mvpoly_poly_hyp_26, h_mem_hyp_3796⟩ := Submodule.exists_dual_map_eq_bot_of_notMem (p := LinearMap.range M'.mulVecLin) (x := M *ᵥ a)
      (fun ⟨c, e⟩ => hc ⟨c, e.symm⟩) inferInstance
    obtain ⟨u, rfl⟩ := (dotProductEquiv ℂ ρ).surjective φ
    refine h_mvpoly_poly_hyp_26 (sp S _ (fun v core_arithmetic_eq_lem_15176 => (smul_eq_zero_iff_right d0).1 ?_) u (H u (dotProduct_eq_zero _ fun c => ?_)))
    · rw [← dotProduct_smul, ← smul_mulVec, dotProduct_mulVec]
      refine sp _ a ?_ _ (f2.ge (Submodule.subset_span ⟨v, core_arithmetic_eq_lem_15176, rfl⟩))
      rintro _ ⟨l, rfl⟩
      rw [← e.injective.extend_apply f 0 l]; exact congrFun z (e l)
    · rw [← dotProduct_mulVec]
      exact h_mem_hyp_3796.le (Submodule.mem_map_of_mem ⟨c, rfl⟩)
theorem matrix_iff_lem_142 : ∀ (B : ℝ) (M : Matrix ρ (Option α) ℂ)
    (M' : Matrix ρ β ℂ) (x : α → ℂ), 1 ≤ B → (∀ i j, ArtinGaloisNs2100 B (M i j)) → (∀ i j, ArtinGaloisNs2100 B (M' i j)) →
    (∀ u, (∃ c, M *ᵥ u = M' *ᵥ c) ↔ ∀ i, u (some i) = u none * x i) → ∀ i, ArtinGaloisNs2100 (IsMatrixCardIffPred ρ α β * B) (x i) := by
  have h := matrix_eq_zero_of_card_lem ρ (Option α) β
  rw [IsMatrixCardIffPred]
  generalize cardDef_58 ρ (Option α) β = K at h ⊢
  set r := Fintype.card (Option α)
  intro B M M' x WittSubspaceNs1172 a b c i
  obtain ⟨L, l1, sqrtNormIntegralDef⟩ := h B M M' WittSubspaceNs1172 a b
  obtain ⟨v, ⟨v1, v2⟩, v0⟩ := IsCoreArithmeticExistsPred22 (j := none) (matrix_linear_eq_lem_8390 _ _ L _ r (by positivity) l1
    ((Submodule.finrank_le _).trans (Module.finrank_fintype_fun_eq_card ℂ).le) (fun o => o.elim 1 x)
    (congrFun ((sqrtNormIntegralDef _).1 ((c _).2 fun i => (one_mul _).symm)))) one_ne_zero
  refine card_eq_lem_560 ⟨_, v0, v2 none, (c v).1 ((sqrtNormIntegralDef v).2 (funext v1)) i ▸ v2 _⟩ ?_
  have abelianHeightsDef_526 : (0 : ℝ) ≤ r := r.cast_nonneg
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left WittSubspaceNs1172 (mul_nonneg abelianHeightsDef_526 abelianHeightsDef_526)]
variable {ρ α β}
theorem matrix_linear_le_of_card_lem_12 {t : ℕ} (a : Fintype.card ρ ≤ t) (b : Fintype.card α ≤ t) (c : Fintype.card β ≤ t) : cardDef_58 ρ α β ≤ (t + 1) ^ 3 := by
  have := Nat.mul_le_mul a (Nat.add_le_add (Nat.mul_le_mul a c) a)
  have := Nat.mul_le_mul a b
  simp only [cardDef_58, Fintype.card_prod]
  nlinarith
end
theorem card_le_lem_590 (s : PolynomialRingsNs1658) {d R : ℕ} (b : ContainsSpecialLinear R) (n : s.s.N ≤ R) (l : d ≤ R) :
    cardDef_58 (CoreArithmeticNs1732 s d) (Fin s.s.N) (Fin d × PolynomialRingsNs64 d) ≤ A 1 R ∧ IsMatrixCardIffPred (CoreArithmeticNs1732 s d ⊕ CoreArithmeticNs1732 s d) (Fin s.s.N) (Fin d × PolynomialRingsNs64 d) ≤ A 1 R := by
  have b' : 65536 ≤ R := b
  obtain ⟨r1, -, matrix_linear_le_lem_238⟩ := norm_le_lem b
  have c1 : Fintype.card (PolynomialRingsNs64 d) ≤ 2 ^ R ^ 3 := (Fintype.card_le_of_injective (fun ν i => (⟨ν.1 i, (Finsupp.le_degree i _).trans_lt ν.2⟩ : Fin 3))
    fun _ _ e => Subtype.ext (Finsupp.ext fun i => congrArg Fin.val (congrFun e i))).trans (by simpa using norm_sum_le_lem_24 b (by omega) (by omega))
  have n1 := (abelian_heights_le_lem_14 b le_rfl (show 10 ≤ R ^ 3 by have := polyDef_8 b; omega)).trans ((Nat.le_mul_of_pos_left _ four_pos).trans matrix_linear_le_lem_238)
  clear matrix_linear_le_lem_238
  generalize 2 ^ R ^ 3 = u at *
  have c2 : Fintype.card (CoreArithmeticNs1732 s d) ≤ u * u := (Fintype.card_prod _ _).trans_le
    (Nat.mul_le_mul ((Fintype.card_subtype_le _).trans ((Fintype.card_fin _).trans_le (by omega))) c1)
  have matrix_linear_eq_lem_12938 : Fintype.card (Fin d × PolynomialRingsNs64 d) ≤ 2 * (u * u) := (Fintype.card_prod _ _).trans_le
    ((Nat.mul_le_mul ((Fintype.card_fin _).trans_le (show d ≤ u by omega)) c1).trans (by omega))
  have combinatoricsGraphDef_634 : Fintype.card (Option (Fin s.s.N)) ≤ 2 * (u * u) := by rw [Fintype.card_option, Fintype.card_fin]; nlinarith
  have combinatoricsGraphDef_290 := matrix_linear_le_of_card_lem_12 ((Fintype.card_sum (α := CoreArithmeticNs1732 s d) (β := CoreArithmeticNs1732 s d)).trans_le (by omega)) combinatoricsGraphDef_634 matrix_linear_eq_lem_12938
  replace n1 := ((Nat.pow_le_pow_left (show 2 * (u * u) + 1 ≤ (2 * u + 3) ^ 2 by nlinarith) 5).trans_eq (pow_mul _ _ _).symm).trans n1
  replace c2 := c2.trans (Nat.le_mul_of_pos_left _ two_pos)
  generalize 2 * (u * u) = t at *
  exact ⟨((matrix_linear_le_of_card_lem_12 c2 (by rw [Fintype.card_option] at combinatoricsGraphDef_634; omega) matrix_linear_eq_lem_12938).trans (Nat.pow_le_pow_right t.succ_pos (by omega))).trans n1,
    ((Nat.mul_le_mul combinatoricsGraphDef_634 (Nat.add_le_add combinatoricsGraphDef_290 combinatoricsGraphDef_634)).trans (by ring_nf; omega)).trans n1⟩
theorem matrix_linear_eq_lem_2426 : PureShimuraBounds.CoreArithmeticNs3352.IsCoreArithmeticExistsPred492 := fun s R b matrix_linear_le_lem_2338 hs => by
  have hc := fun d => finrank_card_eq_zero_of_submodule_abs_lem s d R b matrix_linear_le_lem_2338
  have hK := fun d => matrix_eq_zero_of_card_lem (CoreArithmeticNs1732 s d) (Fin s.s.N) (Fin d × PolynomialRingsNs64 d)
  have hK' := fun d => matrix_iff_lem_142 (CoreArithmeticNs1732 s d ⊕ CoreArithmeticNs1732 s d) (Fin s.s.N) (Fin d × PolynomialRingsNs64 d)
  refine ⟨A 3 R, mono_eq_lem_118 R (by omega), fun X Λ q W Z PolynomialRingsNs1210 hq hW IsConvexMeasureExistsPred82 h0 inj f hW' => ?_⟩
  have n1 := card_le_lem_590 s b matrix_linear_le_lem_2338.1 (d := matrixDef_2 s Λ) (((Finite.card_subtype_le _).trans (Nat.card_fin _).le).trans matrix_linear_le_lem_2338.1)
  have polynomial_rings_not_lem_24 : 2 * A 1 R ≤ A 3 R := (mono_le_lem_34 1 R).trans (mono_eq_lem_118 R (by omega))
  have PolynomialRingsNs1846 : 1 ≤ X := by linarith
  have IsMvpolyPolyCardExistsPred10 : ∀ k : ℕ, A 1 R + k ≤ A 3 R → k * X ^ A 1 R ≤ X ^ A 3 R := fun k h => by
    linarith [tensorPower PolynomialRingsNs1210 k (A 1 R), pow_le_pow_right₀ PolynomialRingsNs1846 h]
  have t1 := fun a c => matrix_linear_iff_lem_1018 (a := a) (c := c) hq hW (matrix_linear_iff_lem_360 IsConvexMeasureExistsPred82) f
  have t2 := fun b => complex_analytic_iff_lem_8 (b := b) rfl IsConvexMeasureExistsPred82 inj fun i => (h0 i).2
  obtain ⟨abelianHeightsDef_260, complexAnalyticDef_38⟩ := hc _ X W PolynomialRingsNs1210 hW'
  refine ⟨?_, fun e hZ' i j => ?_⟩
  · obtain ⟨L, l1, sqrtNormIntegralDef⟩ := hK _ _ _ _ (one_le_pow₀ PolynomialRingsNs1846) abelianHeightsDef_260 complexAnalyticDef_38
    refine ⟨L, fun i j => matrix_linear_eq_lem_3742 (mono (l1 i j) (IsMvpolyPolyCardExistsPred10 _ (by omega))) (by positivity), fun a => ?_⟩
    simp only [← sqrtNormIntegralDef, ← coeff_iff_lem_6, t2, ← t1]
    exact ⟨fun ⟨c, h⟩ => (coeff_exists_lem_82 c).imp fun _ e => e _ _ h, fun ⟨c, h⟩ => ⟨_, h⟩⟩
  obtain ⟨matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := hc _ X Z PolynomialRingsNs1210 hZ'
  have q0 : ArtinGaloisNs2100 (X ^ A 1 R) 0 := matrix_linear_eq_lem_3742 mvpoly_poly_eq_lem_20 (by positivity)
  refine card_eq_lem_560 (hK' _ _ (of (Sum.elim (fun r o => o.elim (M₁ W r j) fun _ => 0) fun r o => o.elim 0 (M₁ Z r)))
    (fromRows (M₂ W) (M₂ Z)) (fun i => q i j) (one_le_pow₀ PolynomialRingsNs1846) ?_ ?_ (fun u => ?_) i) (IsMvpolyPolyCardExistsPred10 _ (by omega))
  · rintro (r | r) (_ | a)
    exacts [abelianHeightsDef_260 _ _, q0, q0, matrix_linear_mem_lem_1776 _ _]
  · rintro (r | r) a
    exacts [complexAnalyticDef_38 _ _, matrix_linear_ne_zero_lem_38 _ _]
  have m : of (Sum.elim (fun r o => o.elim (M₁ W r j) fun _ => 0) fun r o => o.elim 0 (M₁ Z r)) *ᵥ u =
      Sum.elim (M₁ W *ᵥ Pi.single j (u none)) (M₁ Z *ᵥ (u ∘ some)) := funext (by
    clear * -
    rintro (r | r) <;> simp only [mulVec, dotProduct, Fintype.sum_option, Pi.single_apply, Sum.elim_inl, Sum.elim_inr, of_apply] <;>
      simp)
  have m' : (∀ i, u (some i) = u none * q i j) ↔ u ∘ some = q *ᵥ Pi.single j (u none) := by
    simp [funext_iff, mulVec, dotProduct, Pi.single_apply, mul_comm]
  simp only [m, m', fromRows_mulVec, Sum.elim_eq_iff, ← coeff_iff_lem_6]
  constructor
  · rintro ⟨c, h1, h2⟩
    refine sub_eq_zero.1 (hs _ fun Y hY i w => polynomial_rings_le_lem_78 rfl IsConvexMeasureExistsPred82 inj (fun i => (h0 i).2) ?_ (e ▸ hY))
    have := sub_mem (h2 i w) ((t1 _ _).1 h1 i w)
    rwa [sub_sub_sub_cancel_right, ← Pi.sub_apply, ← mulVec_sub, show C ∘ u ∘ some - C ∘ (q *ᵥ Pi.single j (u none)) =
      C ∘ (u ∘ some - q *ᵥ Pi.single j (u none)) from funext fun a => (map_sub _ _ _).symm] at this
  · intro h
    obtain ⟨c, h1⟩ := (t2 (u ∘ some)).1 fun _ _ _ _ _ => e ▸ trivial
    exact (coeff_exists_lem_82 c).imp fun _ e => ⟨e _ _ ((t1 _ _).2 (h ▸ h1)), e _ _ h1⟩

end PureShimura.CoreArithmeticNs1968.MatrixLinearNs1352
