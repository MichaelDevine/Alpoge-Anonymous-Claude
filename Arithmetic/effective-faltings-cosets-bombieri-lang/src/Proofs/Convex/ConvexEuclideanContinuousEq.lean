module

public import Proofs.Integration.Integral

@[expose] public section

open Bornology Real
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs5795

theorem aux_eq_lem_13105 (θ : ℝ) (p q : AuxNs119) : aux_sym_3581 θ (p + q) = aux_sym_3581 θ p + aux_sym_3581 θ q := by
  simp only [aux_sym_3581, PiLp.add_apply]; ring

theorem aux_eq_lem_8386 (θ : ℝ) (p q : AuxNs119) : aux_sym_3581 θ (p - q) = aux_sym_3581 θ p - aux_sym_3581 θ q := by
  simp only [aux_sym_3581, PiLp.sub_apply]; ring

theorem aux_eq_lem_8158 (θ t : ℝ) (p : AuxNs119) : aux_sym_3581 θ (t • p) = t * aux_sym_3581 θ p := by
  simp only [aux_sym_3581, PiLp.smul_apply, smul_eq_mul]; ring

theorem aux_eq_zero_lem_1202 (θ : ℝ) : aux_sym_3581 θ 0 = 0 := by simp [aux_sym_3581]

theorem aux_eq_lem_12343 (θ a b : ℝ) : aux_sym_3581 θ !₂[a, b] = a * cos θ + b * sin θ := by simp [aux_sym_3581]

theorem aux_eq_lem_9875 (θ : ℝ) (p : AuxNs119) : aux_sym_3581 (θ + π) p = -aux_sym_3581 θ p := by
  simp only [aux_sym_3581, cos_add_pi, sin_add_pi]; ring

theorem norm_eq_lem_9 (p : AuxNs119) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

theorem norm_eq_lem_122 (p : AuxNs119) : ‖p‖ = √(p 0 ^ 2 + p 1 ^ 2) := by
  rw [← norm_eq_lem_9, sqrt_sq (norm_nonneg p)]

theorem norm_le_lem_43 (θ : ℝ) (p : AuxNs119) : |aux_sym_3581 θ p| ≤ ‖p‖ := by
  refine abs_le_of_sq_le_sq ?_ (norm_nonneg p)
  rw [norm_eq_lem_9, aux_sym_3581]
  nlinarith [sin_sq_add_cos_sq θ, sq_nonneg (p 0 * sin θ - p 1 * cos θ)]

theorem dist_le_lem_298 (θ : ℝ) (p q : AuxNs119) : aux_sym_3581 θ p ≤ aux_sym_3581 θ q + dist p q := by
  have h := (le_abs_self _).trans (norm_le_lem_43 θ (p - q))
  rw [aux_eq_lem_8386, ← dist_eq_norm] at h
  linarith

theorem continuous_lem_50 (p : AuxNs119) : Continuous fun θ => aux_sym_3581 θ p := by
  unfold aux_sym_3581; fun_prop

theorem continuous_lem_11 (θ : ℝ) : Continuous (aux_sym_3581 θ) := by
  unfold aux_sym_3581; fun_prop

theorem dist_norm_le_lem_2 (θ θ' : ℝ) (p : AuxNs119) : aux_sym_3581 θ p ≤ aux_sym_3581 θ' p + 2 * ‖p‖ * dist θ θ' := by
  have key : ∀ (i : Fin 2) (x : ℝ), |x| ≤ |θ - θ'| → p i * x ≤ ‖p‖ * |θ - θ'| := fun i x hx =>
    (le_abs_self _).trans <| (abs_mul _ _).trans_le <|
      mul_le_mul (PiLp.norm_apply_le p i) hx (abs_nonneg _) (norm_nonneg _)
  have h0 := key 0 _ (abs_cos_sub_cos_le θ θ')
  have h1 := key 1 _ (abs_sin_sub_sin_le θ θ')
  rw [Real.dist_eq, aux_sym_3581, aux_sym_3581]
  linarith

section sets
variable {K K' : Set AuxNs119} {θ : ℝ}

theorem aux_lem_394 (hK : IsBounded K) (θ : ℝ) : BddAbove (aux_sym_3581 θ '' K) := by
  obtain ⟨R, hR⟩ := hK.exists_norm_le
  refine ⟨R, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact (le_abs_self _).trans ((norm_le_lem_43 θ p).trans (hR p hp))

theorem aux_le_lem_192 (hK : IsBounded K) {p : AuxNs119} (hp : p ∈ K) (θ : ℝ) : aux_sym_3581 θ p ≤ aux_decl_429 K θ :=
  le_csSup (aux_lem_394 hK θ) ⟨p, hp, rfl⟩

theorem aux_le_lem_2254 (aux_sym_8036 : K.Nonempty) {c : ℝ} (h : ∀ p ∈ K, aux_sym_3581 θ p ≤ c) : aux_decl_429 K θ ≤ c :=
  csSup_le (aux_sym_8036.image _) (by rintro _ ⟨p, hp, rfl⟩; exact h p hp)

theorem aux_eq_lem_9297 : aux_decl_429 ∅ = fun _ => 0 := by
  funext θ; simp [aux_decl_429]

theorem aux_le_lem_7122 (h : K ⊆ K') (aux_sym_8036 : K.Nonempty) (hK' : IsBounded K') (θ : ℝ) : aux_decl_429 K θ ≤ aux_decl_429 K' θ :=
  aux_le_lem_2254 aux_sym_8036 fun _ hp => aux_le_lem_192 hK' (h hp) θ

theorem aux_eq_lem_13936 (p : AuxNs119) (θ : ℝ) : aux_decl_429 {p} θ = aux_sym_3581 θ p := by simp [aux_decl_429]

theorem aux_lem_3022 (K : Set AuxNs119) : Function.Periodic (aux_decl_429 K) (2 * π) := fun θ => by
  have : aux_sym_3581 (θ + 2 * π) = aux_sym_3581 θ := by
    funext p; simp only [aux_sym_3581, cos_add_two_pi, sin_add_two_pi]
  rw [aux_decl_429, aux_decl_429, this]

theorem continuous_lem_33 (hK : IsBounded K) : Continuous (aux_decl_429 K) := by
  rcases K.eq_empty_or_nonempty with rfl | aux_sym_8036
  · rw [aux_eq_lem_9297]; exact continuous_const
  obtain ⟨R, hR⟩ := hK.exists_norm_le
  refine (LipschitzWith.of_le_add_mul' (2 * R) fun θ θ' => aux_le_lem_2254 aux_sym_8036 fun p hp => ?_).continuous
  have h1 := dist_norm_le_lem_2 θ θ' p
  have h2 := aux_le_lem_192 hK hp θ'
  have h3 := mul_le_mul_of_nonneg_right (hR p hp) (dist_nonneg (x := θ) (y := θ'))
  linarith

open Pointwise in
theorem aux_lem_3124 (hK : IsBounded K) (hK' : IsBounded K') (h : K.Nonempty) (h' : K'.Nonempty) (θ : ℝ) :
    aux_decl_429 (K + K') θ = aux_decl_429 K θ + aux_decl_429 K' θ := by
  have himage : aux_sym_3581 θ '' (K + K') = aux_sym_3581 θ '' K + aux_sym_3581 θ '' K' :=
    Set.image_image2_distrib (aux_eq_lem_13105 θ)
  rw [aux_decl_429, himage, csSup_add (h.image _) (aux_lem_394 hK θ) (h'.image _) (aux_lem_394 hK' θ)]
  rfl

open Pointwise in
theorem aux_eq_lem_6527 (K : Set AuxNs119) {t : ℝ} (ht : 0 ≤ t) (θ : ℝ) : aux_decl_429 (t • K) θ = t * aux_decl_429 K θ := by
  have himage : aux_sym_3581 θ '' (t • K) = t • aux_sym_3581 θ '' K := by
    rw [← Set.image_smul, ← Set.image_smul, Set.image_image, Set.image_image]
    exact Set.image_congr fun p _ => aux_eq_lem_8158 θ t p
  rw [aux_decl_429, himage, Real.sSup_smul_of_nonneg ht]
  rfl

theorem convex_eq_lem (hK : IsBounded K) : aux_decl_429 (convexHull ℝ K) = aux_decl_429 K := by
  rcases K.eq_empty_or_nonempty with rfl | aux_sym_8036
  · rw [convexHull_empty]
  funext θ
  refine le_antisymm (aux_le_lem_2254 aux_sym_8036.convexHull fun p hp => ?_)
    (aux_le_lem_7122 (subset_convexHull ℝ K) aux_sym_8036 (isBounded_convexHull.2 hK) θ)
  have aux_sym_8385 : IsLinearMap ℝ (aux_sym_3581 θ) := ⟨aux_eq_lem_13105 θ, aux_eq_lem_8158 θ⟩
  exact convexHull_min (fun q hq => aux_le_lem_192 hK hq θ) (convex_halfSpace_le aux_sym_8385 (aux_decl_429 K θ)) hp

end sets

section families
variable {V : Type} [Fintype V] {θ : ℝ}

theorem aux_lem_113 (y : V → AuxNs119) : IsBounded (Set.range y) := (Set.finite_range y).isBounded

theorem aux_le_lem_9286 (y : V → AuxNs119) (v : V) (θ : ℝ) : aux_sym_3581 θ (y v) ≤ aux_decl_429 (Set.range y) θ :=
  aux_le_lem_192 (aux_lem_113 y) ⟨v, rfl⟩ θ

omit [Fintype V] in
theorem aux_le_lem_3019 [Nonempty V] {y : V → AuxNs119} {c : ℝ} (h : ∀ v, aux_sym_3581 θ (y v) ≤ c) :
    aux_decl_429 (Set.range y) θ ≤ c :=
  aux_le_lem_2254 (Set.range_nonempty y) (by rintro _ ⟨v, rfl⟩; exact h v)

theorem continuous_lem_185 (y : V → AuxNs119) : Continuous (aux_decl_429 (Set.range y)) :=
  continuous_lem_33 (aux_lem_113 y)

omit [Fintype V] in
theorem i_sup_eq_lem_72 (y : V → AuxNs119) (θ : ℝ) :
    aux_decl_429 (Set.range y) θ = ⨆ v, (y v 0 * cos θ + y v 1 * sin θ) := by
  rw [aux_decl_429, ← Set.range_comp]
  rfl

theorem aux_eq_lem_12915 [Nonempty V] (y : V → AuxNs119) (c : AuxNs119) (θ : ℝ) :
    aux_decl_429 (Set.range fun v => y v + c) θ = aux_decl_429 (Set.range y) θ + aux_sym_3581 θ c := by
  refine le_antisymm (aux_le_lem_3019 fun v => ?_) (le_sub_iff_add_le.1 (aux_le_lem_3019 fun v => ?_))
  · rw [aux_eq_lem_13105]
    exact add_le_add_left (aux_le_lem_9286 y v θ) _
  · rw [le_sub_iff_add_le, ← aux_eq_lem_13105]
    exact aux_le_lem_9286 (fun v => y v + c) v θ

theorem option_eq_lem_5 [Nonempty V] (y : V → AuxNs119) (b : AuxNs119) (θ : ℝ) :
    aux_decl_429 (Set.range fun o : Option V => o.elim b y) θ = max (aux_sym_3581 θ b) (aux_decl_429 (Set.range y) θ) := by
  refine le_antisymm (aux_le_lem_3019 ?_) (max_le ?_ (aux_le_lem_3019 fun v => ?_))
  · rintro (_ | v)
    · exact le_max_left _ _
    · exact (aux_le_lem_9286 y v θ).trans (le_max_right _ _)
  · exact aux_le_lem_9286 (fun o : Option V => o.elim b y) none θ
  · exact aux_le_lem_9286 (fun o : Option V => o.elim b y) (some v) θ

theorem aux_eq_lem_10107 (p q : AuxNs119) (θ : ℝ) : aux_decl_429 (Set.range ![p, q]) θ = max (aux_sym_3581 θ p) (aux_sym_3581 θ q) := by
  refine le_antisymm (aux_le_lem_3019 fun i => ?_)
    (max_le (aux_le_lem_9286 ![p, q] 0 θ) (aux_le_lem_9286 ![p, q] 1 θ))
  fin_cases i <;> simp

theorem aux_eq_lem_6708 (p q r : AuxNs119) (θ : ℝ) :
    aux_decl_429 (Set.range ![p, q, r]) θ = max (aux_sym_3581 θ p) (max (aux_sym_3581 θ q) (aux_sym_3581 θ r)) := by
  refine le_antisymm (aux_le_lem_3019 fun i => ?_) (max_le (aux_le_lem_9286 ![p, q, r] 0 θ)
    (max_le (aux_le_lem_9286 ![p, q, r] 1 θ) (aux_le_lem_9286 ![p, q, r] 2 θ)))
  fin_cases i <;> simp

end families

end aux_sym_4249.AuxNs65.AuxNs5795
