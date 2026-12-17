module
public import Proofs.Weierstrass.WeierstrassPowerSeriesLaurent

@[expose] public section

namespace AuxNs3019

open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical

private noncomputable def auxDef_3203 {R : Type} [CommRing R] {W : WeierstrassCurve.Affine R} :
    W.Point → R
  | .zero => 0
  | .some _ y _ => y

private lemma eq_of_weierstrass_lem_51 {F : Type} [Field F] {W : WeierstrassCurve.Affine F} (P : W.Point)
    (hP : P ≠ 0) : ∃ h : W.Nonsingular (P.xRep 0) (auxDef_3203 P), P = .some _ _ h := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y h => exact ⟨h, rfl⟩

private lemma aux_eq_lem_2638 {F : Type} [Field F] {W : WeierstrassCurve.Affine F} {x y x' y' : F}
    {h : W.Nonsingular x y} {h' : W.Nonsingular x' y'} (hx : x = x') (hy : y = y') :
    Point.some x y h = Point.some x' y' h' := by
  subst hx hy
  rfl

section Transfer

variable {A K L : Type} [CommRing A] [Field K] [Field L] (τ : A →+* K) (σ : A →+* L)
  (W : WeierstrassCurve A)

private lemma aux_lem_7845 (hτ : Function.Injective τ) {x y : A}
    (h : (W.map τ).toAffine.Equation (τ x) (τ y)) : (W.map σ).toAffine.Equation (σ x) (σ y) :=
  ((map_equation (W := W.toAffine) (hf := hτ) x y).mp h).map σ

private lemma aux_lem_32321 (hτ : Function.Injective τ) {x₁ y₁ x₂ y₂ : A}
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
    have h_step_17688 : τ y₁ = τ y₂ := Y_eq_of_Y_ne h₁ h₂ hx hy
    obtain rfl : x₁ = x₂ := hτ hx
    obtain rfl : y₁ = y₂ := hτ h_step_17688
    have aux_sym_8036 : τ (y₁ - W.toAffine.negY x₁ y₁) ≠ 0 := by
      rw [map_sub, ← map_negY]
      exact sub_ne_zero.mpr hy
    obtain ⟨u, hu⟩ := hu₂ aux_sym_8036
    have hσ : σ (y₁ - W.toAffine.negY x₁ y₁) ≠ 0 := by
      rw [← hu]
      exact (u.isUnit.map σ).ne_zero
    refine ⟨(3 * x₁ ^ 2 + 2 * W.a₂ * x₁ + W.a₄ - W.a₁ * y₁) * ↑u⁻¹, ?_, ?_, ?_⟩
    · rw [slope_of_Y_ne rfl hy, map_mul, map_units_inv, hu]
      simp [div_eq_mul_inv, map_ofNat τ]
    · have h_step_10138 : σ y₁ ≠ (W.map σ).toAffine.negY (σ x₁) (σ y₁) := by
        rw [map_negY]
        exact fun h => hσ (by rw [map_sub, h, sub_self])
      rw [slope_of_Y_ne rfl h_step_10138, map_mul, map_units_inv, hu]
      simp [div_eq_mul_inv, map_ofNat σ]
    · rintro ⟨-, h⟩
      exact hσ (by rw [map_sub, h, map_negY, sub_self])
  · have aux_sym_8036 : τ (x₁ - x₂) ≠ 0 := by
      rw [map_sub]
      exact sub_ne_zero.mpr hx
    obtain ⟨u, hu⟩ := hu₁ aux_sym_8036
    have hσ : σ (x₁ - x₂) ≠ 0 := by
      rw [← hu]
      exact (u.isUnit.map σ).ne_zero
    have h_step_28580 : σ x₁ ≠ σ x₂ := fun h => hσ (by rw [map_sub, h, sub_self])
    refine ⟨(y₁ - y₂) * ↑u⁻¹, ?_, ?_, fun h => h_step_28580 h.1⟩
    · rw [slope_of_X_ne hx, map_mul, map_units_inv, hu, map_sub, map_sub, div_eq_mul_inv]
    · rw [slope_of_X_ne h_step_28580, map_mul, map_units_inv, hu, map_sub, map_sub, div_eq_mul_inv]

private lemma aux_eq_lem_5707 (hτ : Function.Injective τ) {x₁ y₁ x₂ y₂ x₃ y₃ : A}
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
  obtain ⟨ℓ, h_step_37624, h_step_34211, hxy'⟩ := aux_lem_32321 τ σ W hτ h₁.1 h₂.1 hu₁ hu₂ hxy
  rw [Point.add_some hxy] at hsum
  rw [Point.add_some hxy']
  obtain ⟨hx₃, h_step_41241⟩ := Point.some.inj hsum
  rw [h_step_37624, map_addX] at hx₃
  rw [h_step_37624, map_addY] at h_step_41241
  have ex : x₃ = W.toAffine.addX x₁ x₂ ℓ := (hτ hx₃).symm
  have aux_sym_5223 : y₃ = W.toAffine.addY x₁ x₂ y₁ ℓ := (hτ h_step_41241).symm
  exact aux_eq_lem_2638 (by rw [h_step_34211, map_addX, ex]) (by rw [h_step_34211, map_addY, aux_sym_5223])

private lemma aux_eq_zero_lem_1593 (hτ : Function.Injective τ) {x₁ y₁ x₂ y₂ : A}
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

private lemma lt_of_weierstrass_prime_lem_2 (hτ : Function.Injective τ) (p : ℕ) (hp : p.Prime)
    (aux_sym_1217 : WeierstrassCurve K) (hW : W.map τ = aux_sym_1217) (aux_sym_2901 : WeierstrassCurve L) (h_step_8035 : W.map σ = aux_sym_2901)
    (T : aux_sym_1217.toAffine.Point) (h_step_26621 : addOrderOf T = p) (x y : ℕ → A)
    (hxy : ∀ k, 0 < k → k < p → ∃ h, k • T = Point.some (W' := aux_sym_1217.toAffine) (τ (x k)) (τ (y k)) h)
    (hΔ : IsUnit W.Δ)
    (hu₁ : ∀ k, 0 < k → k < p → τ (x k - x 1) ≠ 0 → IsUnit (x k - x 1))
    (hu₂ : ∀ k, 0 < k → k < p → τ (y k - W.toAffine.negY (x k) (y k)) ≠ 0 →
      IsUnit (y k - W.toAffine.negY (x k) (y k))) :
    ∃ T' : aux_sym_2901.toAffine.Point, addOrderOf T' = p ∧
      ∀ k, 0 < k → k < p → (k • T').xRep 0 = σ (x k) := by
  subst hW h_step_8035
  have h_step_41326 : (W.map σ).Δ ≠ 0 := by
    rw [map_Δ]
    exact (hΔ.map σ).ne_zero
  have hns : ∀ k, 0 < k → k < p → (W.map σ).toAffine.Nonsingular (σ (x k)) (σ (y k)) := by
    intro k hk hkp
    obtain ⟨h, -⟩ := hxy k hk hkp
    exact (equation_iff_nonsingular_of_Δ_ne_zero h_step_41326).mp (aux_lem_7845 τ σ W hτ h.1)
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
        exact aux_eq_lem_5707 τ σ W hτ _ _ _ (hu₁ n hn (by omega)) (hu₂ n hn (by omega)) hsum
  refine ⟨Point.some _ _ (hns 1 one_pos hp1), ?_, fun k hk hkp => by rw [hmul k hk hkp]; rfl⟩
  have := Fact.mk hp
  refine addOrderOf_eq_prime ?_ (Point.some_ne_zero _)
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  have hq : 0 < q := by omega
  rw [succ_nsmul, hmul q hq (by omega)]
  obtain ⟨h₁, e₁⟩ := hxy q hq (by omega)
  obtain ⟨h₂, e₂⟩ := hxy 1 one_pos hp1
  have hsum : Point.some _ _ h₁ + Point.some _ _ h₂ = 0 := by
    rw [← e₁, ← e₂, one_nsmul, ← succ_nsmul, ← h_step_26621, addOrderOf_nsmul_eq_zero]
  exact aux_eq_zero_lem_1593 τ σ W hτ _ _ hsum

end Transfer

private noncomputable def weierstrassFinsetSumDef_5 {R : Type} [CommRing R] (W : WeierstrassCurve R) (x : ℕ → R)
    (h : R) (p : ℕ) : WeierstrassCurve R where
  a₁ := W.a₁
  a₂ := W.a₂
  a₃ := W.a₃
  a₄ := W.a₄ - 5 * (∑ k ∈ Finset.Ico 1 p, (6 * x k ^ 2 + W.b₂ * x k + W.b₄)) * h
  a₆ := W.a₆ - W.b₂ * (∑ k ∈ Finset.Ico 1 p, (6 * x k ^ 2 + W.b₂ * x k + W.b₄)) * h -
    7 * (∑ k ∈ Finset.Ico 1 p,
      (10 * x k ^ 3 + 2 * W.b₂ * x k ^ 2 + 3 * W.b₄ * x k + W.b₆)) * h

private lemma eq_of_weierstrass_ring_hom_lem_4 {R F : Type} [CommRing R] [Field F] (σ : R →+* F)
    (W : WeierstrassCurve R) (WF : WeierstrassCurve F) (hW : W.map σ = WF) (x : ℕ → R) (h : R)
    (hh : h * 2 = 1) (p : ℕ) (T : WF.toAffine.Point)
    (hx : ∀ k ∈ Finset.Ico 1 p, (k • T).xRep 0 = σ (x k)) :
    weierstrassDef_74 WF p T = (weierstrassFinsetSumDef_5 W x h p).map σ := by
  subst hW
  have h_step_47735 : σ h = 2⁻¹ := eq_inv_of_mul_eq_one_left (by simpa [map_ofNat σ] using congrArg σ hh)
  have ht : weierstrassFinsetSumDef_4 (W.map σ) p T =
      σ (∑ k ∈ Finset.Ico 1 p, (6 * x k ^ 2 + W.b₂ * x k + W.b₄)) := by
    rw [weierstrassFinsetSumDef_4, map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hx k hk]
    simp [map_b₂, map_b₄, map_ofNat σ]
  have hw : weierstrassFinsetSumDef_3 (W.map σ) p T = σ (∑ k ∈ Finset.Ico 1 p,
      (10 * x k ^ 3 + 2 * W.b₂ * x k ^ 2 + 3 * W.b₄ * x k + W.b₆)) := by
    rw [weierstrassFinsetSumDef_3, map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hx k hk]
    simp [map_b₂, map_b₄, map_b₆, map_ofNat σ]
  ext <;> simp only [weierstrassDef_74, weierstrassFinsetSumDef_5, ht, hw, h_step_47735, WeierstrassCurve.map_a₁,
    WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄,
    WeierstrassCurve.map_a₆, map_b₂, map_sub, map_mul, map_ofNat σ] <;> ring

private lemma eq_of_ring_hom_lem_251 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (j₀ : ℤ) :
    (aux_sym_4300 j₀ (0 : R)).map f = aux_sym_4300 j₀ (0 : S) := by
  unfold aux_sym_4300
  split_ifs <;> ext <;> simp only [WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
    WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆, map_zero, map_neg,
    map_mul, map_ofNat]

private lemma aux_ne_zero_lem_632 {K : Type} [Field K] [CharZero K] (j₀ : ℤ) :
    (aux_sym_4300 j₀ (0 : K)).Δ ≠ 0 := by
  unfold aux_sym_4300
  split_ifs <;> simp only [Δ, b₂, b₄, b₆, b₈] <;> norm_num

private lemma aux_lem_29186 {K : Type} [Field K] [CharZero K] (j₀ : ℤ) (p : ℕ)
    (hp : p.Prime) (T : (aux_sym_4300 j₀ (0 : K)).toAffine.Point) (h_step_26621 : addOrderOf T = p)
    (θ e : K) (he : e ≠ 0) :
    ∃ (A : Subalgebra ℚ K) (ρ : A →+* ℂ) (T' : (aux_sym_4300 j₀ (0 : ℂ)).toAffine.Point)
      (xA : ℕ → A) (h_step_50156 eA : A), addOrderOf T' = p ∧ (h_step_50156 : K) = θ ∧ (eA : K) = e ∧ ρ eA ≠ 0 ∧
      ∀ k, 0 < k → k < p → ((xA k : A) : K) = (k • T).xRep 0 ∧ (k • T').xRep 0 = ρ (xA k) := by
  have hΔ : (aux_sym_4300 j₀ (0 : K)).Δ ≠ 0 := aux_ne_zero_lem_632 j₀
  set X : ℕ → K := fun k => (k • T).xRep 0 with hX
  set Y : ℕ → K := fun k => auxDef_3203 (k • T) with hY
  set S₀ : Set K := {θ, e, e⁻¹, (aux_sym_4300 j₀ (0 : K)).Δ⁻¹} with h_step_11691
  set S : Set K := S₀ ∪ X '' Set.Iio p ∪ Y '' Set.Iio p ∪ (fun k => (X k - X 1)⁻¹) '' Set.Iio p ∪
    (fun k => (Y k - (aux_sym_4300 j₀ (0 : K)).toAffine.negY (X k) (Y k))⁻¹) '' Set.Iio p with hS
  have h_step_39743 : S.Finite :=
    ((((Set.toFinite S₀).union ((Set.finite_Iio p).image _)).union
      ((Set.finite_Iio p).image _)).union ((Set.finite_Iio p).image _)).union
      ((Set.finite_Iio p).image _)
  set A := Algebra.adjoin ℚ S with hA
  have : Algebra.FiniteType ℚ A := Algebra.FiniteType.adjoin_of_finite h_step_39743
  have m₀ : ∀ c ∈ S₀, c ∈ A := fun c hc => Algebra.subset_adjoin
    (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_left _ hc))))
  have aux_sym_1718 : ∀ k < p, X k ∈ A := fun k hk => Algebra.subset_adjoin (Set.mem_union_left _
    (Set.mem_union_left _ (Set.mem_union_left _ (Set.mem_union_right _ ⟨k, hk, rfl⟩))))
  have aux_sym_1612 : ∀ k < p, Y k ∈ A := fun k hk => Algebra.subset_adjoin (Set.mem_union_left _
    (Set.mem_union_left _ (Set.mem_union_right _ ⟨k, hk, rfl⟩)))
  have h_step_26784 : ∀ k < p, (X k - X 1)⁻¹ ∈ A := fun k hk => Algebra.subset_adjoin
    (Set.mem_union_left _ (Set.mem_union_right _ ⟨k, hk, rfl⟩))
  have h_step_7398 : ∀ k < p, (Y k - (aux_sym_4300 j₀ (0 : K)).toAffine.negY (X k) (Y k))⁻¹ ∈ A := fun k hk =>
    Algebra.subset_adjoin (Set.mem_union_right _ ⟨k, hk, rfl⟩)
  let τ : A →+* K := A.val.toRingHom
  have hτ : Function.Injective τ := Subtype.val_injective
  let aux_sym_7915 : WeierstrassCurve A := aux_sym_4300 j₀ (0 : A)
  have h_step_40153 : aux_sym_7915.map τ = aux_sym_4300 j₀ (0 : K) := eq_of_ring_hom_lem_251 τ j₀
  have h_step_32794 : aux_sym_7915.toAffine.map τ = (aux_sym_4300 j₀ (0 : K)).toAffine := h_step_40153
  let xA : ℕ → A := fun k => if h : k < p then ⟨X k, aux_sym_1718 k h⟩ else 0
  let aux_sym_10926 : ℕ → A := fun k => if h : k < p then ⟨Y k, aux_sym_1612 k h⟩ else 0
  have hxA : ∀ k < p, τ (xA k) = X k := fun k hk => by simp [xA, hk, τ]
  have hyA : ∀ k < p, τ (aux_sym_10926 k) = Y k := fun k hk => by simp [aux_sym_10926, hk, τ]
  have hxy : ∀ k, 0 < k → k < p →
      ∃ h, k • T = Point.some (W' := (aux_sym_4300 j₀ (0 : K)).toAffine) (τ (xA k)) (τ (aux_sym_10926 k)) h := by
    intro k hk hkp
    have aux_sym_8036 : k • T ≠ 0 := nsmul_ne_zero_of_lt_addOrderOf hk.ne' (by rw [h_step_26621]; exact hkp)
    obtain ⟨h, e⟩ := eq_of_weierstrass_lem_51 _ aux_sym_8036
    rw [hxA k hkp, hyA k hkp]
    exact ⟨h, e⟩
  have hp1 : 1 < p := hp.one_lt
  have hu₁ : ∀ k, 0 < k → k < p → τ (xA k - xA 1) ≠ 0 → IsUnit (xA k - xA 1) := by
    intro k _ hkp aux_sym_8036
    rw [map_sub, hxA k hkp, hxA 1 hp1] at aux_sym_8036
    refine IsUnit.of_mul_eq_one ⟨_, h_step_26784 k hkp⟩ (Subtype.ext ?_)
    change τ (xA k - xA 1) * (X k - X 1)⁻¹ = 1
    rw [map_sub, hxA k hkp, hxA 1 hp1]
    exact mul_inv_cancel₀ aux_sym_8036
  have hu₂ : ∀ k, 0 < k → k < p → τ (aux_sym_10926 k - aux_sym_7915.toAffine.negY (xA k) (aux_sym_10926 k)) ≠ 0 →
      IsUnit (aux_sym_10926 k - aux_sym_7915.toAffine.negY (xA k) (aux_sym_10926 k)) := by
    intro k _ hkp aux_sym_8036
    rw [map_sub, ← map_negY, h_step_32794, hxA k hkp, hyA k hkp] at aux_sym_8036
    refine IsUnit.of_mul_eq_one ⟨_, h_step_7398 k hkp⟩ (Subtype.ext ?_)
    change τ (aux_sym_10926 k - aux_sym_7915.toAffine.negY (xA k) (aux_sym_10926 k)) *
      (Y k - (aux_sym_4300 j₀ (0 : K)).toAffine.negY (X k) (Y k))⁻¹ = 1
    rw [map_sub, ← map_negY, h_step_32794, hxA k hkp, hyA k hkp]
    exact mul_inv_cancel₀ aux_sym_8036
  have h_step_42466 : IsUnit aux_sym_7915.Δ := by
    refine IsUnit.of_mul_eq_one ⟨(aux_sym_4300 j₀ (0 : K)).Δ⁻¹, m₀ _ (by simp [h_step_11691])⟩ (Subtype.ext ?_)
    change τ aux_sym_7915.Δ * (aux_sym_4300 j₀ (0 : K)).Δ⁻¹ = 1
    rw [← map_Δ, h_step_40153]
    exact mul_inv_cancel₀ hΔ
  let eA : A := ⟨e, m₀ _ (by simp [h_step_11691])⟩
  have h_step_39651 : IsUnit eA := by
    refine IsUnit.of_mul_eq_one ⟨e⁻¹, m₀ _ (by simp [h_step_11691])⟩ (Subtype.ext ?_)
    change e * e⁻¹ = 1
    exact mul_inv_cancel₀ he
  obtain ⟨M, hM⟩ := Ideal.exists_maximal A
  let := Ideal.Quotient.field M
  have : Algebra.FiniteType ℚ (A ⧸ M) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℚ M) (Ideal.Quotient.mkₐ_surjective ℚ M)
  have : Module.Finite ℚ (A ⧸ M) := finite_of_finite_type_of_isJacobsonRing ℚ (A ⧸ M)
  have : NumberField (A ⧸ M) := NumberField.of_module_finite ℚ (A ⧸ M)
  let ρ : A →+* ℂ := (Classical.arbitrary ((A ⧸ M) →+* ℂ)).comp (Ideal.Quotient.mk M)
  obtain ⟨T', hT', h_step_54937⟩ := lt_of_weierstrass_prime_lem_2 τ ρ aux_sym_7915 hτ p hp _ h_step_40153
    (aux_sym_4300 j₀ (0 : ℂ)) (eq_of_ring_hom_lem_251 ρ j₀) T h_step_26621 xA aux_sym_10926 hxy h_step_42466 hu₁ hu₂
  exact ⟨A, ρ, T', xA, ⟨θ, m₀ _ (by simp [h_step_11691])⟩, eA, hT', rfl, rfl, (h_step_39651.map ρ).ne_zero,
    fun k hk hkp => ⟨hxA k hkp, h_step_54937 k hk hkp⟩⟩

private lemma of_prime_lem_124 {p l : ℕ} (hp : p.Prime) (g : ℤ)
    (h : (p : ℤ) ∣ (l : ℤ) * g + 1) : ¬ p ∣ l := by
  intro hl
  have hl' : (p : ℤ) ∣ (l : ℤ) * g := dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hl) g
  have h1 : (p : ℤ) ∣ 1 := by
    have := dvd_sub h hl'
    rwa [add_sub_cancel_left] at this
  have : p ∣ 1 := Int.natCast_dvd_natCast.mp (by simpa using h1)
  exact hp.one_lt.ne' (Nat.dvd_one.mp this)

theorem of_prime_complex_lem_9
    (hC : ∀ (p : ℕ) (j₀ a b : ℤ) (l : ℕ) (θ : ℂ) (T₀ : (aux_sym_4300 j₀ (0 : ℂ)).toAffine.Point),
      p.Prime → 5 ≤ p → auxDef_806 p j₀ a b l θ → addOrderOf T₀ = p →
      (l • T₀).xRep 0 = aux_sym_6330 j₀ θ (T₀.xRep 0) →
      ∃ θ' : ℂ, (j₀ = 1728 ∧ θ' ^ 2 + 1 = 0 ∧
          (weierstrassDef_74 (aux_sym_4300 j₀ (0 : ℂ)) p T₀).c₄ = (a + b * θ') ^ 4 * 1296 ∧
          (weierstrassDef_74 (aux_sym_4300 j₀ (0 : ℂ)) p T₀).c₆ = 0) ∨
        (j₀ = 0 ∧ θ' ^ 2 + θ' + 1 = 0 ∧ (weierstrassDef_74 (aux_sym_4300 j₀ (0 : ℂ)) p T₀).c₄ = 0 ∧
          (weierstrassDef_74 (aux_sym_4300 j₀ (0 : ℂ)) p T₀).c₆ = (a + b * θ') ^ 6 * 46656)) :
    primeDef_90 := by
  intro K _ _ p j₀ a b l θ T₀ hp aux_sym_8215 h_step_38998 h_step_26621 h_step_47203
  have hl : ¬ p ∣ l := by
    rcases h_step_38998 with ⟨⟨-, -, -, hdvd⟩ | ⟨-, -, -, hdvd⟩, -⟩
    · exact of_prime_lem_124 hp l (by rw [← sq]; exact hdvd)
    · exact of_prime_lem_124 hp (l + 1) (by convert hdvd using 1; ring)
  set r := l % p with hr
  have hr0 : 0 < r := Nat.pos_of_ne_zero fun h => hl (Nat.dvd_of_mod_eq_zero h)
  have hrp : r < p := Nat.mod_lt _ hp.pos
  have hlr : ∀ {G : Type} [AddCommGroup G] (P : G), addOrderOf P = p → l • P = r • P := by
    intro G _ P hP
    rw [hr, ← hP, mod_addOrderOf_nsmul]
  have key : ∀ (E : ∀ (F : Type) [CommRing F], F → F → F → F),
      (∀ (F G : Type) [CommRing F] [CommRing G] (f : F →+* G) (u v w : F),
        f (E F u v w) = E G (f u) (f v) (f w)) →
      (∀ (h_step_10021 : ℂ) (T' : (aux_sym_4300 j₀ (0 : ℂ)).toAffine.Point), auxDef_806 p j₀ a b l h_step_10021 →
        addOrderOf T' = p → (l • T').xRep 0 = aux_sym_6330 j₀ h_step_10021 (T'.xRep 0) →
        E ℂ h_step_10021 (weierstrassDef_74 (aux_sym_4300 j₀ (0 : ℂ)) p T').c₄
          (weierstrassDef_74 (aux_sym_4300 j₀ (0 : ℂ)) p T').c₆ = 0) →
      E K θ (weierstrassDef_74 (aux_sym_4300 j₀ (0 : K)) p T₀).c₄
        (weierstrassDef_74 (aux_sym_4300 j₀ (0 : K)) p T₀).c₆ = 0 := by
    intro E hE hz
    by_contra aux_sym_8036
    obtain ⟨A, ρ, T', xA, h_step_50156, eA, hT', h_step_11789, h_step_39651, h_step_10896, hx⟩ :=
      aux_lem_29186 j₀ p hp T₀ h_step_26621 θ _ aux_sym_8036
    let τ : A →+* K := A.val.toRingHom
    have hh : algebraMap ℚ A 2⁻¹ * 2 = 1 := by
      rw [← map_ofNat (algebraMap ℚ A) 2, ← map_mul, inv_mul_cancel₀ two_ne_zero, map_one]
    set V := weierstrassFinsetSumDef_5 (aux_sym_4300 j₀ (0 : A)) xA (algebraMap ℚ A 2⁻¹) p with hV
    have hVK : weierstrassDef_74 (aux_sym_4300 j₀ (0 : K)) p T₀ = V.map τ :=
      eq_of_weierstrass_ring_hom_lem_4 τ _ _ (eq_of_ring_hom_lem_251 τ j₀) xA _ hh p T₀ fun k hk => by
        rw [Finset.mem_Ico] at hk
        exact (hx k (by omega) hk.2).1.symm
    have h_step_9551 : weierstrassDef_74 (aux_sym_4300 j₀ (0 : ℂ)) p T' = V.map ρ :=
      eq_of_weierstrass_ring_hom_lem_4 ρ _ _ (eq_of_ring_hom_lem_251 ρ j₀) xA _ hh p T' fun k hk => by
        rw [Finset.mem_Ico] at hk
        exact (hx k (by omega) hk.2).2
    have heq : eA = E A h_step_50156 V.c₄ V.c₆ := by
      apply Subtype.val_injective
      change (eA : K) = τ (E A h_step_50156 V.c₄ V.c₆)
      rw [h_step_39651, hE A K τ, ← map_c₄, ← map_c₆, ← hVK, show τ h_step_50156 = θ from h_step_11789]
    apply h_step_10896
    rw [heq, hE A ℂ ρ, ← map_c₄, ← map_c₆, ← h_step_9551]
    have hx1 := hx 1 one_pos hp.one_lt
    have hxr := hx r hr0 hrp
    have h_step_19593 : ((xA r : A) : K) = aux_sym_6330 j₀ θ ((xA 1 : A) : K) := by
      rw [hxr.1, hx1.1, one_nsmul, ← h_step_47203, hlr T₀ h_step_26621]
    apply hz
    · rcases h_step_38998 with ⟨⟨hj, hθ, h1, h2⟩ | ⟨hj, hθ, h1, h2⟩, h3⟩
      · have h_step_34950 : h_step_50156 ^ 2 + 1 = 0 := Subtype.val_injective (by
          change (h_step_50156 : K) ^ 2 + 1 = 0
          rw [h_step_11789, hθ])
        refine ⟨Or.inl ⟨hj, ?_, h1, h2⟩, h3⟩
        simpa using congrArg ρ h_step_34950
      · have h_step_34950 : h_step_50156 ^ 2 + h_step_50156 + 1 = 0 := Subtype.val_injective (by
          change (h_step_50156 : K) ^ 2 + (h_step_50156 : K) + 1 = 0
          rw [h_step_11789, hθ])
        refine ⟨Or.inr ⟨hj, ?_, h1, h2⟩, h3⟩
        simpa using congrArg ρ h_step_34950
    · exact hT'
    · have h_step_48525 : T'.xRep 0 = ρ (xA 1) := by simpa using hx1.2
      simp only [hlr T' hT', hxr.2, h_step_48525]
      unfold aux_sym_6330 at h_step_19593 ⊢
      split_ifs at h_step_19593 ⊢ with hj
      · have : xA r = -xA 1 := Subtype.val_injective (by
          change ((xA r : A) : K) = -((xA 1 :    A) : K)
          exact h_step_19593)
        rw [this, map_neg]
      · have : xA r = h_step_50156 * xA 1 := Subtype.val_injective (by
          change ((xA r : A) : K) = (h_step_50156 : K) * ((xA 1 : A) : K)
          rw [h_step_11789]
          exact h_step_19593)
        rw [this, map_mul]
  rcases h_step_38998 with ⟨⟨rfl, hθ, -, -⟩ | ⟨rfl, hθ, -, -⟩, -⟩
  · have aux_sym_8197 := key (fun F _ _ _ w => w) (fun _ _ _ _ _ _ _ _ => rfl) fun h_step_10021 T' h_step_35573 hT' h_step_19593 => by
      obtain ⟨θ', h⟩ := hC p 1728 a b l h_step_10021 T' hp aux_sym_8215 h_step_35573 hT' h_step_19593
      rcases h with ⟨-, -, -, aux_sym_10106⟩ | ⟨h0, -⟩
      · exact aux_sym_10106
      · norm_num at h0
    have aux_sym_755 := key (fun F _ u v _ => (v - ((a : F) + (b : F) * u) ^ 4 * 1296) *
        (v - ((a : F) - (b : F) * u) ^ 4 * 1296))
      (fun _ _ _ _ f _ _ _ => by simp [map_sub, map_mul, map_pow, map_add, map_intCast,
        map_ofNat]) fun h_step_10021 T' h_step_35573 hT' h_step_19593 => by
        obtain ⟨θ', h⟩ := hC p 1728 a b l h_step_10021 T' hp aux_sym_8215 h_step_35573 hT' h_step_19593
        have h_step_5732 : h_step_10021 ^ 2 + 1 = 0 := by
          rcases h_step_35573 with ⟨⟨-, h, -⟩ | ⟨h0, -⟩, -⟩
          · exact h
          · norm_num at h0
        rcases h with ⟨-, h_step_23956, h4, -⟩ | ⟨h0, -⟩
        · have hm : (θ' - h_step_10021) * (θ' + h_step_10021) = 0 := by linear_combination h_step_23956 - h_step_5732
          rcases mul_eq_zero.mp hm with h | h
          · rw [h4, show θ' = h_step_10021 by linear_combination    h]
            ring
          · rw [h4, show θ' = -h_step_10021 by linear_combination   h]
            ring
        · norm_num at h0
    rcases mul_eq_zero.mp aux_sym_755 with h | h
    · exact ⟨θ, Or.inl ⟨rfl, hθ, by linear_combination h, aux_sym_8197⟩⟩
    · exact ⟨-θ, Or.inl ⟨rfl, by linear_combination hθ, by linear_combination h, aux_sym_8197⟩⟩
  · have aux_sym_755 := key (fun F _ _ v _ => v) (fun _ _ _ _ _ _ _ _ => rfl) fun h_step_10021 T' h_step_35573 hT' h_step_19593 => by
      obtain ⟨θ', h⟩ := hC p 0 a b l h_step_10021 T' hp aux_sym_8215 h_step_35573 hT' h_step_19593
      rcases h with ⟨h0, -⟩ | ⟨-, -, h4, -⟩
      · norm_num at h0
      · exact h4
    have aux_sym_8197 := key (fun F _ u _ w => (w - ((a : F) + (b : F) * u) ^ 6 * 46656) *
        (w - ((a : F) + (b : F) * (-1 - u)) ^ 6 * 46656))
      (fun _ _ _ _ f _ _ _ => by simp [map_sub, map_mul, map_pow, map_add, map_intCast,
        map_ofNat, map_neg, map_one]) fun h_step_10021 T' h_step_35573 hT' h_step_19593 => by
        obtain ⟨θ', h⟩ := hC p 0 a b l h_step_10021 T' hp aux_sym_8215 h_step_35573 hT' h_step_19593
        have h_step_5732 : h_step_10021 ^ 2 + h_step_10021 + 1 = 0 := by
          rcases h_step_35573 with ⟨⟨h0, -⟩ | ⟨-, h, -⟩, -⟩
          · norm_num at h0
          · exact h
        rcases h with ⟨h0, -⟩ | ⟨-, h_step_23956, -, aux_sym_10106⟩
        · norm_num at h0
        · have hm : (θ' - h_step_10021) * (θ' + h_step_10021 + 1) = 0 := by linear_combination h_step_23956 - h_step_5732
          rcases mul_eq_zero.mp hm with h | h
          · rw [aux_sym_10106, show θ' = h_step_10021 by linear_combination h]
            ring
          · rw [aux_sym_10106, show θ' = -1 - h_step_10021 by linear_combination h]
            ring
    rcases mul_eq_zero.mp aux_sym_8197 with h | h
    · exact ⟨θ, Or.inr ⟨rfl, hθ, aux_sym_755, by linear_combination h⟩⟩
    · exact ⟨-1 - θ, Or.inr ⟨rfl, by linear_combination hθ, aux_sym_755, by linear_combination h⟩⟩

end AuxNs3019
