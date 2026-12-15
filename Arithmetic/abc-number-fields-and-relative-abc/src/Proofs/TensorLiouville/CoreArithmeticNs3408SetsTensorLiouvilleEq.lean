module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmetic940

@[expose] public section

open Bornology Real
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3408

theorem tensor_liouville_eq_lem_776 (θ : ℝ) (p q : EuclideanPlaneR2) : coreArithmeticDef_940 θ (p + q) = coreArithmeticDef_940 θ p + coreArithmeticDef_940 θ q := by
  simp only [coreArithmeticDef_940, PiLp.add_apply]; ring

theorem tensor_liouville_eq_lem_486 (θ : ℝ) (p q : EuclideanPlaneR2) : coreArithmeticDef_940 θ (p - q) = coreArithmeticDef_940 θ p - coreArithmeticDef_940 θ q := by
  simp only [coreArithmeticDef_940, PiLp.sub_apply]; ring

theorem tensor_liouville_eq_zero_lem_38 (θ t : ℝ) (p : EuclideanPlaneR2) : coreArithmeticDef_940 θ (t • p) = t * coreArithmeticDef_940 θ p := by
  simp only [coreArithmeticDef_940, PiLp.smul_apply, smul_eq_mul]; ring

theorem tensor_liouville_eq_zero_lem_46 (θ : ℝ) : coreArithmeticDef_940 θ 0 = 0 := by simp [coreArithmeticDef_940]

theorem tensor_liouville_eq_lem_728 (θ a b : ℝ) : coreArithmeticDef_940 θ !₂[a, b] = a * cos θ + b * sin θ := by simp [coreArithmeticDef_940]

theorem norm_eq_lem_284 (θ : ℝ) (p : EuclideanPlaneR2) : coreArithmeticDef_940 (θ + π) p = -coreArithmeticDef_940 θ p := by
  simp only [coreArithmeticDef_940, cos_add_pi, sin_add_pi]; ring

theorem euclid_norm_eq_lem (p : EuclideanPlaneR2) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

theorem norm_abs_le_lem_144 (p : EuclideanPlaneR2) : ‖p‖ = √(p 0 ^ 2 + p 1 ^ 2) := by
  rw [← euclid_norm_eq_lem, sqrt_sq (norm_nonneg p)]

theorem norm_abs_le_lem_18 (θ : ℝ) (p : EuclideanPlaneR2) : |coreArithmeticDef_940 θ p| ≤ ‖p‖ := by
  refine abs_le_of_sq_le_sq ?_ (norm_nonneg p)
  rw [euclid_norm_eq_lem, coreArithmeticDef_940]
  nlinarith [sin_sq_add_cos_sq θ, sq_nonneg (p 0 * sin θ - p 1 * cos θ)]

theorem tensor_liouville_le_lem_222 (θ : ℝ) (p q : EuclideanPlaneR2) : coreArithmeticDef_940 θ p ≤ coreArithmeticDef_940 θ q + dist p q := by
  have h := (le_abs_self _).trans (norm_abs_le_lem_18 θ (p - q))
  rw [tensor_liouville_eq_lem_486, ← dist_eq_norm] at h
  linarith

theorem cont_eq_lem_104 (p : EuclideanPlaneR2) : Continuous fun θ => coreArithmeticDef_940 θ p := by
  unfold coreArithmeticDef_940; fun_prop

theorem cont_norm_le_lem (θ : ℝ) : Continuous (coreArithmeticDef_940 θ) := by
  unfold coreArithmeticDef_940; fun_prop

theorem norm_abs_le_lem_34 (θ θ' : ℝ) (p : EuclideanPlaneR2) : coreArithmeticDef_940 θ p ≤ coreArithmeticDef_940 θ' p + 2 * ‖p‖ * dist θ θ' := by
  have key : ∀ (i : Fin 2) (x : ℝ), |x| ≤ |θ - θ'| → p i * x ≤ ‖p‖ * |θ - θ'| := fun i x hx =>
    (le_abs_self _).trans <| (abs_mul _ _).trans_le <|
      mul_le_mul (PiLp.norm_apply_le p i) hx (abs_nonneg _) (norm_nonneg _)
  have h0 := key 0 _ (abs_cos_sub_cos_le θ θ')
  have h1 := key 1 _ (abs_sin_sub_sin_le θ θ')
  rw [Real.dist_eq, coreArithmeticDef_940, coreArithmeticDef_940]
  linarith

section sets
variable {K K' : Set EuclideanPlaneR2} {θ : ℝ}

theorem tensor_liouville_eq_lem_14 (hK : IsBounded K) (θ : ℝ) : BddAbove (coreArithmeticDef_940 θ '' K) := by
  obtain ⟨R, hR⟩ := hK.exists_norm_le
  refine ⟨R, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact (le_abs_self _).trans ((norm_abs_le_lem_18 θ p).trans (hR p hp))

theorem tensor_liouville_le_lem_12 (hK : IsBounded K) {p : EuclideanPlaneR2} (hp : p ∈ K) (θ : ℝ) : coreArithmeticDef_940 θ p ≤ coreArithmeticDef_100 K θ :=
  le_csSup (tensor_liouville_eq_lem_14 hK θ) ⟨p, hp, rfl⟩

theorem tensor_liouville_le_lem_72 (coeff_ne_zero_of_val_lem : K.Nonempty) {c : ℝ} (h : ∀ p ∈ K, coreArithmeticDef_940 θ p ≤ c) : coreArithmeticDef_100 K θ ≤ c :=
  csSup_le (coeff_ne_zero_of_val_lem.image _) (by rintro _ ⟨p, hp, rfl⟩; exact h p hp)

theorem tensor_liouville_le_lem_158 : coreArithmeticDef_100 ∅ = fun _ => 0 := by
  funext θ; simp [coreArithmeticDef_100]

theorem tensor_liouville_le_lem_196 (h : K ⊆ K') (coeff_ne_zero_of_val_lem : K.Nonempty) (hK' : IsBounded K') (θ : ℝ) : coreArithmeticDef_100 K θ ≤ coreArithmeticDef_100 K' θ :=
  tensor_liouville_le_lem_72 coeff_ne_zero_of_val_lem fun _ hp => tensor_liouville_le_lem_12 hK' (h hp) θ

theorem tensor_liouville_eq_lem_818 (p : EuclideanPlaneR2) (θ : ℝ) : coreArithmeticDef_100 {p} θ = coreArithmeticDef_940 θ p := by simp [coreArithmeticDef_100]

theorem tensor_liouville_eq_lem_98 (K : Set EuclideanPlaneR2) : Function.Periodic (coreArithmeticDef_100 K) (2 * π) := fun θ => by
  have : coreArithmeticDef_940 (θ + 2 * π) = coreArithmeticDef_940 θ := by
    funext p; simp only [coreArithmeticDef_940, cos_add_two_pi, sin_add_two_pi]
  rw [coreArithmeticDef_100, coreArithmeticDef_100, this]

theorem cont_abs_eq_lem_2 (hK : IsBounded K) : Continuous (coreArithmeticDef_100 K) := by
  rcases K.eq_empty_or_nonempty with rfl | coeff_ne_zero_of_val_lem
  · rw [tensor_liouville_le_lem_158]; exact continuous_const
  obtain ⟨R, hR⟩ := hK.exists_norm_le
  refine (LipschitzWith.of_le_add_mul' (2 * R) fun θ θ' => tensor_liouville_le_lem_72 coeff_ne_zero_of_val_lem fun p hp => ?_).continuous
  have h1 := norm_abs_le_lem_34 θ θ' p
  have h2 := tensor_liouville_le_lem_12 hK hp θ'
  have h3 := mul_le_mul_of_nonneg_right (hR p hp) (dist_nonneg (x := θ) (y := θ'))
  linarith

open Pointwise in
theorem tensor_liouville_eq_lem_102 (hK : IsBounded K) (hK' : IsBounded K') (h : K.Nonempty) (h' : K'.Nonempty) (θ : ℝ) :
    coreArithmeticDef_100 (K + K') θ = coreArithmeticDef_100 K θ + coreArithmeticDef_100 K' θ := by
  have himage : coreArithmeticDef_940 θ '' (K + K') = coreArithmeticDef_940 θ '' K + coreArithmeticDef_940 θ '' K' :=
    Set.image_image2_distrib (tensor_liouville_eq_lem_776 θ)
  rw [coreArithmeticDef_100, himage, csSup_add (h.image _) (tensor_liouville_eq_lem_14 hK θ) (h'.image _) (tensor_liouville_eq_lem_14 hK' θ)]
  rfl

open Pointwise in
theorem tensor_liouville_eq_lem_378 (K : Set EuclideanPlaneR2) {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) : coreArithmeticDef_100 (t • K) θ = t * coreArithmeticDef_100 K θ := by
  have himage : coreArithmeticDef_940 θ '' (t • K) = t • coreArithmeticDef_940 θ '' K := by
    rw [← Set.image_smul, ← Set.image_smul, Set.image_image, Set.image_image]
    exact Set.image_congr fun p _ => tensor_liouville_eq_zero_lem_38 θ t p
  rw [coreArithmeticDef_100, himage, Real.sSup_smul_of_nonneg ht]
  rfl

theorem abs_eq_lem_56 (hK : IsBounded K) : coreArithmeticDef_100 (convexHull ℝ K) = coreArithmeticDef_100 K := by
  rcases K.eq_empty_or_nonempty with rfl | coeff_ne_zero_of_val_lem
  · rw [convexHull_empty]
  funext θ
  refine le_antisymm (tensor_liouville_le_lem_72 coeff_ne_zero_of_val_lem.convexHull fun p hp => ?_)
    (tensor_liouville_le_lem_196 (subset_convexHull ℝ K) coeff_ne_zero_of_val_lem (isBounded_convexHull.2 hK) θ)
  have matrixLinearDef_1242 : IsLinearMap ℝ (coreArithmeticDef_940 θ) := ⟨tensor_liouville_eq_lem_776 θ, tensor_liouville_eq_zero_lem_38 θ⟩
  exact convexHull_min (fun q hq => tensor_liouville_le_lem_12 hK hq θ) (convex_halfSpace_le matrixLinearDef_1242 (coreArithmeticDef_100 K θ)) hp

end sets

section families
variable {V : Type} [Fintype V] {θ : ℝ}

theorem tensor_liouville_le_lem_4 (y : V → EuclideanPlaneR2) : IsBounded (Set.range y) := (Set.finite_range y).isBounded

theorem tensor_liouville_le_lem_242 (y : V → EuclideanPlaneR2) (v : V) (θ : ℝ) : coreArithmeticDef_940 θ (y v) ≤ coreArithmeticDef_100 (Set.range y) θ :=
  tensor_liouville_le_lem_12 (tensor_liouville_le_lem_4 y) ⟨v, rfl⟩ θ

omit [Fintype V] in
theorem tensor_liouville_le_lem_92 [Nonempty V] {y : V → EuclideanPlaneR2} {c : ℝ} (h : ∀ v, coreArithmeticDef_940 θ (y v) ≤ c) :
    coreArithmeticDef_100 (Set.range y) θ ≤ c :=
  tensor_liouville_le_lem_72 (Set.range_nonempty y) (by rintro _ ⟨v, rfl⟩; exact h v)

theorem cont_eq_lem_306 (y : V → EuclideanPlaneR2) : Continuous (coreArithmeticDef_100 (Set.range y)) :=
  cont_abs_eq_lem_2 (tensor_liouville_le_lem_4 y)

omit [Fintype V] in
theorem tensor_liouville_eq_lem_930 (y : V → EuclideanPlaneR2) (θ : ℝ) :
    coreArithmeticDef_100 (Set.range y) θ = ⨆ v, (y v 0 * cos θ + y v 1 * sin θ) := by
  rw [coreArithmeticDef_100, ← Set.range_comp]
  rfl

theorem tensor_liouville_eq_lem_752 [Nonempty V] (y : V → EuclideanPlaneR2) (c : EuclideanPlaneR2) (θ : ℝ) :
    coreArithmeticDef_100 (Set.range fun v => y v + c) θ = coreArithmeticDef_100 (Set.range y) θ + coreArithmeticDef_940 θ c := by
  refine le_antisymm (tensor_liouville_le_lem_92 fun v => ?_) (le_sub_iff_add_le.1 (tensor_liouville_le_lem_92 fun v => ?_))
  · rw [tensor_liouville_eq_lem_776]
    exact add_le_add_left (tensor_liouville_le_lem_242 y v θ) _
  · rw [le_sub_iff_add_le, ← tensor_liouville_eq_lem_776]
    exact tensor_liouville_le_lem_242 (fun v => y v + c) v θ

theorem tensor_liouville_eq_lem_228 [Nonempty V] (y : V → EuclideanPlaneR2) (b : EuclideanPlaneR2) (θ : ℝ) :
    coreArithmeticDef_100 (Set.range fun o : Option V => o.elim b y) θ = max (coreArithmeticDef_940 θ b) (coreArithmeticDef_100 (Set.range y) θ) := by
  refine le_antisymm (tensor_liouville_le_lem_92 ?_) (max_le ?_ (tensor_liouville_le_lem_92 fun v => ?_))
  · rintro (_ | v)
    · exact le_max_left _ _
    · exact (tensor_liouville_le_lem_242 y v θ).trans (le_max_right _ _)
  · exact tensor_liouville_le_lem_242 (fun o : Option V => o.elim b y) none θ
  · exact tensor_liouville_le_lem_242 (fun o : Option V => o.elim b y) (some v) θ

theorem tensor_liouville_lt_lem_28 (p q : EuclideanPlaneR2) (θ : ℝ) : coreArithmeticDef_100 (Set.range ![p, q]) θ = max (coreArithmeticDef_940 θ p) (coreArithmeticDef_940 θ q) := by
  refine le_antisymm (tensor_liouville_le_lem_92 fun i => ?_)
    (max_le (tensor_liouville_le_lem_242 ![p, q] 0 θ) (tensor_liouville_le_lem_242 ![p, q] 1 θ))
  fin_cases i <;> simp

theorem tensor_liouville_eq_lem_384 (p q r : EuclideanPlaneR2) (θ : ℝ) :
    coreArithmeticDef_100 (Set.range ![p, q, r]) θ = max (coreArithmeticDef_940 θ p) (max (coreArithmeticDef_940 θ q) (coreArithmeticDef_940 θ r)) := by
  refine le_antisymm (tensor_liouville_le_lem_92 fun i => ?_) (max_le (tensor_liouville_le_lem_242 ![p, q, r] 0 θ)
    (max_le (tensor_liouville_le_lem_242 ![p, q, r] 1 θ) (tensor_liouville_le_lem_242 ![p, q, r] 2 θ)))
  fin_cases i <;> simp

end families

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3408
