module
public import Proofs.AbelianHeights.CorollariesPrimeStruct88

@[expose] public section

namespace Corollaries

open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical

private noncomputable def matrixLinearDef_378 {R : Type} [CommRing R] {W : WeierstrassCurve.Affine R} :
    W.Point → R
  | .zero => 0
  | .some _ y _ => y

private lemma abelian_heights_eq_lem_1518 {F : Type} [Field F] {W : WeierstrassCurve.Affine F} (P : W.Point)
    (hP : P ≠ 0) : ∃ h : W.Nonsingular (P.xRep 0) (matrixLinearDef_378 P), P = .some _ _ h := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y h => exact ⟨h, rfl⟩

private lemma abelian_heights_eq_lem_474 {F : Type} [Field F] {W : WeierstrassCurve.Affine F} {x y x' y' : F}
    {h : W.Nonsingular x y} {h' : W.Nonsingular x' y'} (hx : x = x') (hy : y = y') :
    Point.some x y h = Point.some x' y' h' := by
  subst hx hy
  rfl

section Transfer

variable {A K L : Type} [CommRing A] [Field K] [Field L] (τ : A →+* K) (σ : A →+* L)
  (W : WeierstrassCurve A)

private lemma abelian_heights_prop_of_inj_lem_2 (hτ : Function.Injective τ) {x y : A}
    (h : (W.map τ).toAffine.Equation (τ x) (τ y)) : (W.map σ).toAffine.Equation (σ x) (σ y) :=
  ((map_equation (W := W.toAffine) (hf := hτ) x y).mp h).map σ

private lemma integral_le_of_convex_lem (hτ : Function.Injective τ) {x₁ y₁ x₂ y₂ : A}
    (h₁ : (W.map τ).toAffine.Equation (τ x₁) (τ y₁))
    (h₂ : (W.map τ).toAffine.Equation (τ x₂) (τ y₂))
    (hu₁ : τ (x₁ - x₂) ≠ 0 → IsUnit (x₁ - x₂))
    (hu₂ : τ (y₁ - W.toAffine.negY x₁ y₁) ≠ 0 → IsUnit (y₁ - W.toAffine.negY x₁ y₁))
    (hxy : ¬(τ x₁ = τ x₂ ∧ τ y₁ = (W.map τ).toAffine.negY (τ x₂) (τ y₂))) :
    ∃ ℓ : A, (W.map τ).toAffine.slope (τ x₁) (τ x₂) (τ y₁) (τ y₂) = τ ℓ ∧
      (W.map σ).toAffine.slope (σ x₁) (σ x₂) (σ y₁) (σ y₂) = σ ℓ ∧
      ¬(σ x₁ = σ x₂ ∧ σ y₁ = (W.map σ).toAffine.negY (σ x₂) (σ y₂)) := by
  classical
  by_cases hx : τ x₁ = τ x₂
  · have hy : τ y₁ ≠ (W.map τ).toAffine.negY (τ x₂) (τ y₂) := fun hy => hxy ⟨hx, hy⟩
    have h_step_hyp_19990 : τ y₁ = τ y₂ := Y_eq_of_Y_ne h₁ h₂ hx hy
    obtain rfl : x₁ = x₂ := hτ hx
    obtain rfl : y₁ = y₂ := hτ h_step_hyp_19990
    have coeff_ne_zero_of_val_lem : τ (y₁ - W.toAffine.negY x₁ y₁) ≠ 0 := by
      rw [map_sub, ← map_negY]
      exact sub_ne_zero.mpr hy
    obtain ⟨u, hu⟩ := hu₂ coeff_ne_zero_of_val_lem
    have hσ : σ (y₁ - W.toAffine.negY x₁ y₁) ≠ 0 := by
      rw [← hu]
      exact (u.isUnit.map σ).ne_zero
    refine ⟨(3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁) * ↑u⁻¹, ?_, ?_, ?_⟩
    · rw [slope_of_Y_ne rfl hy, map_mul, map_units_inv, hu]
      simp [div_eq_mul_inv, map_ofNat τ]
    · have h_step_hyp_11542 : σ y₁ ≠ (W.map σ).toAffine.negY (σ x₁) (σ y₁) := by
        rw [map_negY]
        exact fun h => hσ (by rw [map_sub, h, sub_self])
      rw [slope_of_Y_ne rfl h_step_hyp_11542, map_mul, map_units_inv, hu]
      simp [div_eq_mul_inv, map_ofNat σ]
    · rintro ⟨-, h⟩
      exact hσ (by rw [map_sub, h, map_negY, sub_self])
  · have coeff_ne_zero_of_val_lem : τ (x₁ - x₂) ≠ 0 := by
      rw [map_sub]
      exact sub_ne_zero.mpr hx
    obtain ⟨u, hu⟩ := hu₁ coeff_ne_zero_of_val_lem
    have hσ : σ (x₁ - x₂) ≠ 0 := by
      rw [← hu]
      exact (u.isUnit.map σ).ne_zero
    have h_step_hyp_32424 : σ x₁ ≠ σ x₂ := fun h => hσ (by rw [map_sub, h, sub_self])
    refine ⟨(y₁ - y₂) * ↑u⁻¹, ?_, ?_, fun h => h_step_hyp_32424 h.1⟩
    · rw [slope_of_X_ne hx, map_mul, map_units_inv, hu, map_sub, map_sub, div_eq_mul_inv]
    · rw [slope_of_X_ne h_step_hyp_32424, map_mul, map_units_inv, hu, map_sub, map_sub, div_eq_mul_inv]

private lemma abelian_heights_prop_of_inj_lem_4 (hτ : Function.Injective τ) {x₁ y₁ x₂ y₂ x₃ y₃ : A}
    {h₁ : (W.map τ).toAffine.Nonsingular (τ x₁) (τ y₁)}
    {h₂ : (W.map τ).toAffine.Nonsingular (τ x₂) (τ y₂)}
    {h₃ : (W.map τ).toAffine.Nonsingular (τ x₃) (τ y₃)}
    (h₁' : (W.map σ).toAffine.Nonsingular (σ x₁) (σ y₁))
    (h₂' : (W.map σ).toAffine.Nonsingular (σ x₂) (σ y₂))
    (h₃' : (W.map σ).toAffine.Nonsingular (σ x₃) (σ y₃))
    (hu₁ : τ (x₁ - x₂) ≠ 0 → IsUnit (x₁ - x₂))
    (hu₂ : τ (y₁ - W.toAffine.negY x₁ y₁) ≠ 0 → IsUnit (y₁ - W.toAffine.negY x₁ y₁))
    (hsum : Point.some _ _ h₁ + Point.some _ _ h₂ = Point.some _ _ h₃) :
    Point.some _ _ h₁' + Point.some _ _ h₂' = Point.some _ _ h₃' := by
  classical
  have hxy : ¬(τ x₁ = τ x₂ ∧ τ y₁ = (W.map τ).toAffine.negY (τ x₂) (τ y₂)) := by
    rintro ⟨hx, hy⟩
    rw [Point.add_of_Y_eq hx hy] at hsum
    exact Point.some_ne_zero h₃ hsum.symm
  obtain ⟨ℓ, h_step_hyp_42618, h_le_hyp_9604, hxy'⟩ := integral_le_of_convex_lem τ σ W hτ h₁.1 h₂.1 hu₁ hu₂ hxy
  rw [Point.add_some hxy] at hsum
  rw [Point.add_some hxy']
  obtain ⟨hx₃, h_ne_zero_hyp_1500⟩ := Point.some.inj hsum
  rw [h_step_hyp_42618, map_addX] at hx₃
  rw [h_step_hyp_42618, map_addY] at h_ne_zero_hyp_1500
  have ex : x₃ = W.toAffine.addX x₁ x₂ ℓ := (hτ hx₃).symm
  have mvpolyPolyMvpolyDef_202 : y₃ = W.toAffine.addY x₁ x₂ y₁ ℓ := (hτ h_ne_zero_hyp_1500).symm
  exact abelian_heights_eq_lem_474 (by rw [h_le_hyp_9604, map_addX, ex]) (by rw [h_le_hyp_9604, map_addY, mvpolyPolyMvpolyDef_202])

private lemma abelian_heights_eq_zero_of_inj_lem (hτ : Function.Injective τ) {x₁ y₁ x₂ y₂ : A}
    {h₁ : (W.map τ).toAffine.Nonsingular (τ x₁) (τ y₁)}
    {h₂ : (W.map τ).toAffine.Nonsingular (τ x₂) (τ y₂)}
    (h₁' : (W.map σ).toAffine.Nonsingular (σ x₁) (σ y₁))
    (h₂' : (W.map σ).toAffine.Nonsingular (σ x₂) (σ y₂))
    (hsum : Point.some _ _ h₁ + Point.some _ _ h₂ = 0) :
    Point.some _ _ h₁' + Point.some _ _ h₂' = 0 := by
  classical
  have hxy : τ x₁ = τ x₂ ∧ τ y₁ = (W.map τ).toAffine.negY (τ x₂) (τ y₂) := by
    by_contra hxy
    rw [Point.add_some hxy] at hsum
    exact Point.some_ne_zero _ hsum
  obtain ⟨hx, hy⟩ := hxy
  rw [map_negY] at hy
  obtain rfl : x₁ = x₂ := hτ hx
  obtain rfl : y₁ = W.toAffine.negY x₁ y₂ := hτ hy
  exact Point.add_of_Y_eq rfl (by rw [map_negY])

private lemma abelian_heights_prop_of_prime_inj_lem_10 (hτ : Function.Injective τ) (p : ℕ) (hp : p.Prime)
    (MatrixLinearNs360 : WeierstrassCurve K) (hW : W.map τ = MatrixLinearNs360) (IsCoreArithmeticLePred120 : WeierstrassCurve L) (h_mem_hyp_660 : W.map σ = IsCoreArithmeticLePred120)
    (T : MatrixLinearNs360.toAffine.Point) (h_step_hyp_30152 : addOrderOf T = p) (x y : ℕ → A)
    (hxy : ∀ k, 0 < k → k < p → ∃ h, k • T = Point.some (W' := MatrixLinearNs360.toAffine) (τ (x k)) (τ (y k)) h)
    (hΔ : IsUnit W.Δ)
    (hu₁ : ∀ k, 0 < k → k < p → τ (x k - x 1) ≠ 0 → IsUnit (x k - x 1))
    (hu₂ : ∀ k, 0 < k → k < p → τ (y k - W.toAffine.negY (x k) (y k)) ≠ 0 →
      IsUnit (y k - W.toAffine.negY (x k) (y k))) :
    ∃ T' : IsCoreArithmeticLePred120.toAffine.Point, addOrderOf T' = p ∧
      ∀ k, 0 < k → k < p → (k • T').xRep 0 = σ (x k) := by
  subst hW h_mem_hyp_660
  have h_le_hyp_11504 : (W.map σ).Δ ≠ 0 := by
    rw [map_Δ]
    exact (hΔ.map σ).ne_zero
  have hns : ∀ k, 0 < k → k < p → (W.map σ).toAffine.Nonsingular (σ (x k)) (σ (y k)) := by
    intro k hk hkp
    obtain ⟨h, -⟩ := hxy k hk hkp
    exact (equation_iff_nonsingular_of_Δ_ne_zero h_le_hyp_11504).mp (abelian_heights_prop_of_inj_lem_2 τ σ W hτ h.1)
  have hp1 : 1 < p := hp.one_lt
  have hmul : ∀ k (hk : 0 < k) (hkp : k < p), k • Point.some _ _ (hns 1 one_pos hp1) =
      Point.some _ _ (hns k hk hkp) := by
    intro k hk hkp
    induction k with
    | zero => exact absurd hk (lt_irrefl 0)
    | succ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · rw [succ_nsmul, ih hn (by omega)]
        obtain ⟨h₁, e₁⟩ := hxy n hn (by omega)
        obtain ⟨h₂, e₂⟩ := hxy 1 one_pos hp1
        obtain ⟨h₃, e₃⟩ := hxy (n + 1) hk hkp
        have hsum : Point.some _ _ h₁ + Point.some _ _ h₂ = Point.some _ _ h₃ := by
          rw [← e₁, ← e₂, ← e₃, one_nsmul, succ_nsmul]
        exact abelian_heights_prop_of_inj_lem_4 τ σ W hτ _ _ _ (hu₁ n hn (by omega)) (hu₂ n hn (by omega)) hsum
  refine ⟨Point.some _ _ (hns 1 one_pos hp1), ?_, fun k hk hkp => by rw [hmul k hk hkp]; rfl⟩
  have := Fact.mk hp
  refine addOrderOf_eq_prime ?_ (Point.some_ne_zero _)
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have hq : 0 < q := by omega
  rw [succ_nsmul, hmul q hq (by omega)]
  obtain ⟨h₁, e₁⟩ := hxy q hq (by omega)
  obtain ⟨h₂, e₂⟩ := hxy 1 one_pos hp1
  have hsum : Point.some _ _ h₁ + Point.some _ _ h₂ = 0 := by
    rw [← e₁, ← e₂, one_nsmul, ← succ_nsmul, ← h_step_hyp_30152, addOrderOf_nsmul_eq_zero]
  exact abelian_heights_eq_zero_of_inj_lem τ σ W hτ _ _ hsum

end Transfer

private noncomputable def abelianHeightsDef_670 {R : Type} [CommRing R] (W : WeierstrassCurve R) (x : ℕ → R)
    (h : R) (p : ℕ) : WeierstrassCurve R where
  a₁ := W.a₁
  a₂ := W.a₂
  a₃ := W.a₃
  a₄ := W.a₄ - 5 * (∑ k ∈ Finset.Ico 1 p, (6 * x k ^ 2 + W.b₂ * x k + W.b₄)) * h
  a₆ := W.a₆ - W.b₂ * (∑ k ∈ Finset.Ico 1 p, (6 * x k ^ 2 + W.b₂ * x k + W.b₄)) * h -
    7 * (∑ k ∈ Finset.Ico 1 p,
      (10 * x k ^ 3 + 2 * W.b₂ * x k ^ 2 + 3 * W.b₄ * x k + W.b₆)) * h

private lemma abelian_heights_eq_lem_298 {R F : Type} [CommRing R] [Field F] (σ : R →+* F)
    (W : WeierstrassCurve R) (WF : WeierstrassCurve F) (hW : W.map σ = WF) (x : ℕ → R) (h : R)
    (hh : h * 2 = 1) (p : ℕ) (T : WF.toAffine.Point)
    (hx : ∀ k ∈ Finset.Ico 1 p, (k • T).xRep 0 = σ (x k)) :
    wittSubspaceDef_1010 WF p T = (abelianHeightsDef_670 W x h p).map σ := by
  subst hW
  have h_le_hyp_13238 : σ h = 2⁻¹ := eq_inv_of_mul_eq_one_left (by simpa [map_ofNat σ] using congrArg σ hh)
  have ht : wittSubspaceDef_686 (W.map σ) p T =
      σ (∑ k ∈ Finset.Ico 1 p, (6 * x k ^ 2 + W.b₂ * x k + W.b₄)) := by
    rw [wittSubspaceDef_686, map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hx k hk]
    simp [map_b₂, map_b₄, map_ofNat σ]
  have hw : wittSubspaceDef_488 (W.map σ) p T = σ (∑ k ∈ Finset.Ico 1 p,
      (10 * x k ^ 3 + 2 * W.b₂ * x k ^ 2 + 3 * W.b₄ * x k + W.b₆)) := by
    rw [wittSubspaceDef_488, map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hx k hk]
    simp [map_b₂, map_b₄, map_b₆, map_ofNat σ]
  ext <;> simp only [wittSubspaceDef_1010, abelianHeightsDef_670, ht, hw, h_le_hyp_13238, WeierstrassCurve.map_a₁,
    WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄,
    WeierstrassCurve.map_a₆, map_b₂, map_sub, map_mul, map_ofNat σ] <;> ring

private lemma abelian_heights_eq_lem_1762 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (j₀ : ℤ) :
    (abelianHeightsDef_358 j₀ (0 : R)).map f = abelianHeightsDef_358 j₀ (0 : S) := by
  unfold abelianHeightsDef_358
  split_ifs <;> ext <;> simp only [WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
    WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, map_zero, map_neg,
    map_mul, map_ofNat]

private lemma abelian_heights_ne_zero_lem_208 {K : Type} [Field K] [CharZero K] (j₀ : ℤ) :
    (abelianHeightsDef_358 j₀ (0 : K)).Δ ≠ 0 := by
  unfold abelianHeightsDef_358
  split_ifs <;> simp only [Δ, b₂, b₄, b₆, b₈] <;> norm_num

private lemma coeff_eq_of_witt_lem_94 {K : Type} [Field K] [CharZero K] (j₀ : ℤ) (p : ℕ)
    (hp : p.Prime) (T : (abelianHeightsDef_358 j₀ (0 : K)).toAffine.Point) (h_step_hyp_30152 : addOrderOf T = p)
    (θ e : K) (he : e ≠ 0) :
    ∃ (A : Subalgebra ℚ K) (ρ : A →+* ℂ) (T' : (abelianHeightsDef_358 j₀ (0 : ℂ)).toAffine.Point)
      (xA : ℕ → A) (h_mvpoly_poly_hyp_146 eA : A), addOrderOf T' = p ∧ (h_mvpoly_poly_hyp_146 : K) = θ ∧ (eA : K) = e ∧ ρ eA ≠ 0 ∧
      ∀ k, 0 < k → k < p → ((xA k : A) : K) = (k • T).xRep 0 ∧ (k • T').xRep 0 = ρ (xA k) := by
  have hΔ : (abelianHeightsDef_358 j₀ (0 : K)).Δ ≠ 0 := abelian_heights_ne_zero_lem_208 j₀
  set X : ℕ → K := fun k => (k • T).xRep 0 with hX
  set Y : ℕ → K := fun k => matrixLinearDef_378 (k • T) with hY
  set S₀ : Set K := {θ, e, e⁻¹, (abelianHeightsDef_358 j₀ (0 : K)).Δ⁻¹} with h_eq_hyp_2056
  set S : Set K := S₀ ∪ X '' Set.Iio p ∪ Y '' Set.Iio p ∪ (fun k => (X k - X 1)⁻¹) '' Set.Iio p ∪
    (fun k => (Y k - (abelianHeightsDef_358 j₀ (0 : K)).toAffine.negY (X k) (Y k))⁻¹) '' Set.Iio p with hS
  have h_finite_hyp_166 : S.Finite :=
    ((((Set.toFinite S₀).union ((Set.finite_Iio p).image _)).union
      ((Set.finite_Iio p).image _)).union ((Set.finite_Iio p).image _)).union
      ((Set.finite_Iio p).image _)
  set A := Algebra.adjoin ℚ S with hA
  have : Algebra.FiniteType ℚ A := Algebra.FiniteType.adjoin_of_finite h_finite_hyp_166
  have m₀ : ∀ c ∈ S₀, c ∈ A := fun c hc => Algebra.subset_adjoin
    (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _ hc))))
  have mvpolyPolyProdDef_8 : ∀ k < p, X k ∈ A := fun k hk => Algebra.subset_adjoin (Set.mem_union_left _
    (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_right _ ⟨k, hk, rfl⟩))))
  have sumDef_106 : ∀ k < p, Y k ∈ A := fun k hk => Algebra.subset_adjoin (Set.mem_union_left _
    (Set.mem_union_left _ (Set.mem_union_right _ ⟨k, hk, rfl⟩)))
  have h_lt_hyp_1082 : ∀ k < p, (X k - X 1)⁻¹ ∈ A := fun k hk => Algebra.subset_adjoin
    (Set.mem_union_left _ (Set.mem_union_right _ ⟨k, hk, rfl⟩))
  have h_lt_hyp_292 : ∀ k < p, (Y k - (abelianHeightsDef_358 j₀ (0 : K)).toAffine.negY (X k) (Y k))⁻¹ ∈ A := fun k hk =>
    Algebra.subset_adjoin (Set.mem_union_right _ ⟨k, hk, rfl⟩)
  let τ : A →+* K := A.val.toRingHom
  have hτ : Function.Injective τ := Subtype.val_injective
  let CoreArithmeticNs2938 : WeierstrassCurve A := abelianHeightsDef_358 j₀ (0 : A)
  have h_step_hyp_45492 : CoreArithmeticNs2938.map τ = abelianHeightsDef_358 j₀ (0 : K) := abelian_heights_eq_lem_1762 τ j₀
  have h_step_hyp_37130 : CoreArithmeticNs2938.toAffine.map τ = (abelianHeightsDef_358 j₀ (0 : K)).toAffine := h_step_hyp_45492
  let xA : ℕ → A := fun k => if h : k < p then ⟨X k, mvpolyPolyProdDef_8 k h⟩ else 0
  let mvpolyPolyDef_1426 : ℕ → A := fun k => if h : k < p then ⟨Y k, sumDef_106 k h⟩ else 0
  have hxA : ∀ k < p, τ (xA k) = X k := fun k hk => by simp [xA, hk, τ]
  have hyA : ∀ k < p, τ (mvpolyPolyDef_1426 k) = Y k := fun k hk => by simp [mvpolyPolyDef_1426, hk, τ]
  have hxy : ∀ k, 0 < k → k < p →
      ∃ h, k • T = Point.some (W' := (abelianHeightsDef_358 j₀ (0 : K)).toAffine) (τ (xA k)) (τ (mvpolyPolyDef_1426 k)) h := by
    intro k hk hkp
    have coeff_ne_zero_of_val_lem : k • T ≠ 0 := nsmul_ne_zero_of_lt_addOrderOf hk.ne' (by rw [h_step_hyp_30152]; exact hkp)
    obtain ⟨h, e⟩ := abelian_heights_eq_lem_1518 _ coeff_ne_zero_of_val_lem
    rw [hxA k hkp, hyA k hkp]
    exact ⟨h, e⟩
  have hp1 : 1 < p := hp.one_lt
  have hu₁ : ∀ k, 0 < k → k < p → τ (xA k - xA 1) ≠ 0 → IsUnit (xA k - xA 1) := by
    intro k _ hkp coeff_ne_zero_of_val_lem
    rw [map_sub, hxA k hkp, hxA 1 hp1] at coeff_ne_zero_of_val_lem
    refine IsUnit.of_mul_eq_one ⟨_, h_lt_hyp_1082 k hkp⟩ (Subtype.ext ?_)
    change τ (xA k - xA 1) * (X k - X 1)⁻¹ = 1
    rw [map_sub, hxA k hkp, hxA 1 hp1]
    exact mul_inv_cancel₀ coeff_ne_zero_of_val_lem
  have hu₂ : ∀ k, 0 < k → k < p → τ (mvpolyPolyDef_1426 k - CoreArithmeticNs2938.toAffine.negY (xA k) (mvpolyPolyDef_1426 k)) ≠ 0 →
      IsUnit (mvpolyPolyDef_1426 k - CoreArithmeticNs2938.toAffine.negY (xA k) (mvpolyPolyDef_1426 k)) := by
    intro k _ hkp coeff_ne_zero_of_val_lem
    rw [map_sub, ← map_negY, h_step_hyp_37130, hxA k hkp, hyA k hkp] at coeff_ne_zero_of_val_lem
    refine IsUnit.of_mul_eq_one ⟨_, h_lt_hyp_292 k hkp⟩ (Subtype.ext ?_)
    change τ (mvpolyPolyDef_1426 k - CoreArithmeticNs2938.toAffine.negY (xA k) (mvpolyPolyDef_1426 k)) *
      (Y k - (abelianHeightsDef_358 j₀ (0 : K)).toAffine.negY (X k) (Y k))⁻¹ = 1
    rw [map_sub, ← map_negY, h_step_hyp_37130, hxA k hkp, hyA k hkp]
    exact mul_inv_cancel₀ coeff_ne_zero_of_val_lem
  have h_le_hyp_11824 : IsUnit CoreArithmeticNs2938.Δ := by
    refine IsUnit.of_mul_eq_one ⟨(abelianHeightsDef_358 j₀ (0 : K)).Δ⁻¹, m₀ _ (by simp [h_eq_hyp_2056])⟩ (Subtype.ext ?_)
    change τ CoreArithmeticNs2938.Δ * (abelianHeightsDef_358 j₀ (0 : K)).Δ⁻¹ = 1
    rw [← map_Δ, h_step_hyp_45492]
    exact mul_inv_cancel₀ hΔ
  let eA : A := ⟨e, m₀ _ (by simp [h_eq_hyp_2056])⟩
  have h_step_hyp_44916 : IsUnit eA := by
    refine IsUnit.of_mul_eq_one ⟨e⁻¹, m₀ _ (by simp [h_eq_hyp_2056])⟩ (Subtype.ext ?_)
    change e * e⁻¹ = 1
    exact mul_inv_cancel₀ he
  obtain ⟨M, hM⟩ := Ideal.exists_maximal A
  let := Ideal.Quotient.field M
  have : Algebra.FiniteType ℚ (A ⧸ M) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℚ M) (Ideal.Quotient.mkₐ_surjective ℚ M)
  have : Module.Finite ℚ (A ⧸ M) := finite_of_finite_type_of_isJacobsonRing ℚ (A ⧸ M)
  have : NumberField (A ⧸ M) := NumberField.of_module_finite ℚ (A ⧸ M)
  let ρ : A →+* ℂ := (Classical.arbitrary ((A ⧸ M) →+* ℂ)).comp (Ideal.Quotient.mk M)
  obtain ⟨T', hT', h_le_hyp_15124⟩ := abelian_heights_prop_of_prime_inj_lem_10 τ ρ CoreArithmeticNs2938 hτ p hp _ h_step_hyp_45492
    (abelianHeightsDef_358 j₀ (0 : ℂ)) (abelian_heights_eq_lem_1762 ρ j₀) T h_step_hyp_30152 xA mvpolyPolyDef_1426 hxy h_le_hyp_11824 hu₁ hu₂
  exact ⟨A, ρ, T', xA, ⟨θ, m₀ _ (by simp [h_eq_hyp_2056])⟩, eA, hT', rfl, rfl, (h_step_hyp_44916.map ρ).ne_zero,
    fun k hk hkp => ⟨hxA k hkp, h_le_hyp_15124 k hk hkp⟩⟩

private lemma abelian_heights_dvd_of_prime_lem_34 {p l : ℕ} (hp : p.Prime) (g : ℤ)
    (h : (p : ℤ) ∣ (l : ℤ) * g + 1) : ¬ p ∣ l := by
  intro hl
  have hl' : (p : ℤ) ∣ (l : ℤ) * g := dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hl) g
  have h1 : (p : ℤ) ∣ 1 := by
    have := dvd_sub h hl'
    rwa [add_sub_cancel_left] at this
  have : p ∣ 1 := Int.natCast_dvd_natCast.mp (by simpa using h1)
  exact hp.one_lt.ne' (Nat.dvd_one.mp this)

theorem abelian_heights_prop_of_prime_lem_54
    (hC : ∀ (p : ℕ) (j₀ a b : ℤ) (l : ℕ) (θ : ℂ) (T₀ : (abelianHeightsDef_358 j₀ (0 : ℂ)).toAffine.Point),
      p.Prime → 5 ≤ p → IsAbelianHeightsEqZeroPred p j₀ a b l θ → addOrderOf T₀ = p →
      (l • T₀).xRep 0 = abelianHeightsDef_506 j₀ θ (T₀.xRep 0) →
      ∃ θ' : ℂ, (j₀ = 1728 ∧ θ' ^ 2 + 1 = 0 ∧
          (wittSubspaceDef_1010 (abelianHeightsDef_358 j₀ (0 : ℂ)) p T₀).c₄ = (a + b * θ') ^ 4 * 1296 ∧
          (wittSubspaceDef_1010 (abelianHeightsDef_358 j₀ (0 : ℂ)) p T₀).c₆ = 0) ∨
        (j₀ = 0 ∧ θ' ^ 2 + θ' + 1 = 0 ∧ (wittSubspaceDef_1010 (abelianHeightsDef_358 j₀ (0 : ℂ)) p T₀).c₄ = 0 ∧
          (wittSubspaceDef_1010 (abelianHeightsDef_358 j₀ (0 : ℂ)) p T₀).c₆ = (a + b * θ') ^ 6 * 46656)) :
    PrimeStruct88 := by
  intro K _ _ p j₀ a b l θ T₀ hp prop_fld_1748 h_step_hyp_44144 h_step_hyp_30152 h_step_hyp_53306
  have hl : ¬ p ∣ l := by
    rcases h_step_hyp_44144 with ⟨⟨-, -, -, hdvd⟩ | ⟨-, -, -, hdvd⟩, -⟩
    · exact abelian_heights_dvd_of_prime_lem_34 hp l (by rw [← sq]; exact hdvd)
    · exact abelian_heights_dvd_of_prime_lem_34 hp (l + 1) (by convert hdvd using 1; ring)
  set r := l % p with hr
  have hr0 : 0 < r := Nat.pos_of_ne_zero fun h => hl (Nat.dvd_of_mod_eq_zero h)
  have hrp : r < p := Nat.mod_lt _ hp.pos
  have hlr : ∀ {G : Type} [AddCommGroup G] (P : G), addOrderOf P = p → l • P = r • P := by
    intro G _ P hP
    rw [hr, ← hP, mod_addOrderOf_nsmul]
  have key : ∀ (E : ∀ (F : Type) [CommRing F], F → F → F → F),
      (∀ (F G : Type) [CommRing F] [CommRing G] (f : F →+* G) (u v w : F),
        f (E F u v w) = E G (f u) (f v) (f w)) →
      (∀ (h_step_hyp_11416 : ℂ) (T' : (abelianHeightsDef_358 j₀ (0 : ℂ)).toAffine.Point), IsAbelianHeightsEqZeroPred p j₀ a b l h_step_hyp_11416 →
        addOrderOf T' = p → (l • T').xRep 0 = abelianHeightsDef_506 j₀ h_step_hyp_11416 (T'.xRep 0) →
        E ℂ h_step_hyp_11416 (wittSubspaceDef_1010 (abelianHeightsDef_358 j₀ (0 : ℂ)) p T').c₄
          (wittSubspaceDef_1010 (abelianHeightsDef_358 j₀ (0 : ℂ)) p T').c₆ = 0) →
      E K θ (wittSubspaceDef_1010 (abelianHeightsDef_358 j₀ (0 : K)) p T₀).c₄
        (wittSubspaceDef_1010 (abelianHeightsDef_358 j₀ (0 : K)) p T₀).c₆ = 0 := by
    intro E hE hz
    by_contra coeff_ne_zero_of_val_lem
    obtain ⟨A, ρ, T', xA, h_mvpoly_poly_hyp_146, eA, hT', h_step_hyp_13372, h_step_hyp_44916, h_step_hyp_12360, hx⟩ :=
      coeff_eq_of_witt_lem_94 j₀ p hp T₀ h_step_hyp_30152 θ _ coeff_ne_zero_of_val_lem
    let τ : A →+* K := A.val.toRingHom
    have hh : algebraMap ℚ A 2⁻¹ * 2 = 1 := by
      rw [← map_ofNat (algebraMap ℚ A) 2, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one]
    set V := abelianHeightsDef_670 (abelianHeightsDef_358 j₀ (0 : A)) xA (algebraMap ℚ A 2⁻¹) p with hV
    have hVK : wittSubspaceDef_1010 (abelianHeightsDef_358 j₀ (0 : K)) p T₀ = V.map τ :=
      abelian_heights_eq_lem_298 τ _ _ (abelian_heights_eq_lem_1762 τ j₀) xA _ hh p T₀ fun k hk => by
        rw [Finset.mem_Ico] at hk
        exact (hx k (by omega) hk.2).1.symm
    have h_step_hyp_10878 : wittSubspaceDef_1010 (abelianHeightsDef_358 j₀ (0 : ℂ)) p T' = V.map ρ :=
      abelian_heights_eq_lem_298 ρ _ _ (abelian_heights_eq_lem_1762 ρ j₀) xA _ hh p T' fun k hk => by
        rw [Finset.mem_Ico] at hk
        exact (hx k (by omega) hk.2).2
    have heq : eA = E A h_mvpoly_poly_hyp_146 V.c₄ V.c₆ := by
      apply Subtype.val_injective
      change (eA : K) = τ (E A h_mvpoly_poly_hyp_146 V.c₄ V.c₆)
      rw [h_step_hyp_44916, hE A K τ, ← map_c₄, ← map_c₆, ← hVK, show τ h_mvpoly_poly_hyp_146 = θ from h_step_hyp_13372]
    apply h_step_hyp_12360
    rw [heq, hE A ℂ ρ, ← map_c₄, ← map_c₆, ← h_step_hyp_10878]
    have hx1 := hx 1 one_pos hp.one_lt
    have hxr := hx r hr0 hrp
    have h_eq_hyp_3458 : ((xA r : A) : K) = abelianHeightsDef_506 j₀ θ ((xA 1 : A) : K) := by
      rw [hxr.1, hx1.1, one_nsmul, ← h_step_hyp_53306, hlr T₀ h_step_hyp_30152]
    apply hz
    · rcases h_step_hyp_44144 with ⟨⟨hj, hθ, h1, h2⟩ | ⟨hj, hθ, h1, h2⟩, h3⟩
      · have h_step_hyp_39574 : h_mvpoly_poly_hyp_146 ^ 2 + 1 = 0 := Subtype.val_injective (by
          change (h_mvpoly_poly_hyp_146 : K) ^ 2 + 1 = 0
          rw [h_step_hyp_13372, hθ])
        refine ⟨Or.inl ⟨hj, ?_, h1, h2⟩, h3⟩
        simpa using congrArg ρ h_step_hyp_39574
      · have h_step_hyp_39574 : h_mvpoly_poly_hyp_146 ^ 2 + h_mvpoly_poly_hyp_146 + 1 = 0 := Subtype.val_injective (by
          change (h_mvpoly_poly_hyp_146 : K) ^ 2 + (h_mvpoly_poly_hyp_146 : K) + 1 = 0
          rw [h_step_hyp_13372, hθ])
        refine ⟨Or.inr ⟨hj, ?_, h1, h2⟩, h3⟩
        simpa using congrArg ρ h_step_hyp_39574
    · exact hT'
    · have h_eq_hyp_8490 : T'.xRep 0 = ρ (xA 1) := by simpa using hx1.2
      simp only [hlr T' hT', hxr.2, h_eq_hyp_8490]
      unfold abelianHeightsDef_506 at h_eq_hyp_3458 ⊢
      split_ifs at h_eq_hyp_3458 ⊢ with hj
      · have : xA r = -xA 1 := Subtype.val_injective (by
          change ((xA r : A) : K) = -((xA 1 :    A) : K)
          exact h_eq_hyp_3458)
        rw [this, map_neg]
      · have : xA r = h_mvpoly_poly_hyp_146 * xA 1 := Subtype.val_injective (by
          change ((xA r : A) : K) = (h_mvpoly_poly_hyp_146 : K) * ((xA 1 : A) : K)
          rw [h_step_hyp_13372]
          exact h_eq_hyp_3458)
        rw [this, map_mul]
  rcases h_step_hyp_44144 with ⟨⟨rfl, hθ, -, -⟩ | ⟨rfl, hθ, -, -⟩, -⟩
  · have core_arithmetic_eq_lem_18972 := key (fun F _ _ _ w => w) (fun _ _ _ _ _ _ _ _ => rfl) fun h_step_hyp_11416 T' h_step_hyp_40296 hT' h_eq_hyp_3458 => by
      obtain ⟨θ', h⟩ := hC p 1728 a b l h_step_hyp_11416 T' hp prop_fld_1748 h_step_hyp_40296 hT' h_eq_hyp_3458
      rcases h with ⟨-, -, -, core_arithmetic_eq_lem_23628⟩ | ⟨h0, -⟩
      · exact core_arithmetic_eq_lem_23628
      · norm_num at h0
    have matrix_linear_eq_lem_662 := key (fun F _ u v _ => (v - ((a : F) + (b : F) * u) ^ 4 * 1296) *
        (v - ((a : F) - (b : F) * u) ^ 4 * 1296))
      (fun _ _ _ _ f _ _ _ => by simp [map_sub, map_mul, map_pow, map_add, map_intCast,
        map_ofNat]) fun h_step_hyp_11416 T' h_step_hyp_40296 hT' h_eq_hyp_3458 => by
        obtain ⟨θ', h⟩ := hC p 1728 a b l h_step_hyp_11416 T' hp prop_fld_1748 h_step_hyp_40296 hT' h_eq_hyp_3458
        have h_cont_hyp_32 : h_step_hyp_11416 ^ 2 + 1 = 0 := by
          rcases h_step_hyp_40296 with ⟨⟨-, h, -⟩ | ⟨h0, -⟩, -⟩
          · exact h
          · norm_num at h0
        rcases h with ⟨-, h_step_hyp_27092, h4, -⟩ | ⟨h0, -⟩
        · have hm : (θ' - h_step_hyp_11416) * (θ' + h_step_hyp_11416) = 0 := by linear_combination h_step_hyp_27092 - h_cont_hyp_32
          rcases mul_eq_zero.mp hm with h | h
          · rw [h4, show θ' = h_step_hyp_11416 by linear_combination    h]
            ring
          · rw [h4, show θ' = -h_step_hyp_11416 by linear_combination   h]
            ring
        · norm_num at h0
    rcases mul_eq_zero.mp matrix_linear_eq_lem_662 with h | h
    · exact ⟨θ, Or.inl ⟨rfl, hθ, by linear_combination h, core_arithmetic_eq_lem_18972⟩⟩
    · exact ⟨-θ, Or.inl ⟨rfl, by linear_combination hθ, by linear_combination h, core_arithmetic_eq_lem_18972⟩⟩
  · have matrix_linear_eq_lem_662 := key (fun F _ _ v _ => v) (fun _ _ _ _ _ _ _ _ => rfl) fun h_step_hyp_11416 T' h_step_hyp_40296 hT' h_eq_hyp_3458 => by
      obtain ⟨θ', h⟩ := hC p 0 a b l h_step_hyp_11416 T' hp prop_fld_1748 h_step_hyp_40296 hT' h_eq_hyp_3458
      rcases h with ⟨h0, -⟩ | ⟨-, -, h4, -⟩
      · norm_num at h0
      · exact h4
    have core_arithmetic_eq_lem_18972 := key (fun F _ u _ w => (w - ((a : F) + (b : F) * u) ^ 6 * 46656) *
        (w - ((a : F) + (b : F) * (-1 - u)) ^ 6 * 46656))
      (fun _ _ _ _ f _ _ _ => by simp [map_sub, map_mul, map_pow, map_add, map_intCast,
        map_ofNat, map_neg, map_one]) fun h_step_hyp_11416 T' h_step_hyp_40296 hT' h_eq_hyp_3458 => by
        obtain ⟨θ', h⟩ := hC p 0 a b l h_step_hyp_11416 T' hp prop_fld_1748 h_step_hyp_40296 hT' h_eq_hyp_3458
        have h_cont_hyp_32 : h_step_hyp_11416 ^ 2 + h_step_hyp_11416 + 1 = 0 := by
          rcases h_step_hyp_40296 with ⟨⟨h0, -⟩ | ⟨-, h, -⟩, -⟩
          · norm_num at h0
          · exact h
        rcases h with ⟨h0, -⟩ | ⟨-, h_step_hyp_27092, -, core_arithmetic_eq_lem_23628⟩
        · norm_num at h0
        · have hm : (θ' - h_step_hyp_11416) * (θ' + h_step_hyp_11416 + 1) = 0 := by linear_combination h_step_hyp_27092 - h_cont_hyp_32
          rcases mul_eq_zero.mp hm with h | h
          · rw [core_arithmetic_eq_lem_23628, show θ' = h_step_hyp_11416 by linear_combination h]
            ring
          · rw [core_arithmetic_eq_lem_23628, show θ' = -1 - h_step_hyp_11416 by linear_combination h]
            ring
    rcases mul_eq_zero.mp core_arithmetic_eq_lem_18972 with h | h
    · exact ⟨θ, Or.inr ⟨rfl, hθ, matrix_linear_eq_lem_662, by linear_combination h⟩⟩
    · exact ⟨-1 - θ, Or.inr ⟨rfl, by linear_combination hθ, matrix_linear_eq_lem_662, by linear_combination h⟩⟩

end Corollaries
