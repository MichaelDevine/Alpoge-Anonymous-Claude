module
public import Proofs.PolynomialRings.WittSubspaceNs58LogLePred30

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs1664.WittSubspaceNs58
open NumberField Module AbcStatement Filter MvPolynomial

private theorem matrix_linear_ne_zero_lem_130 {K ι : Type} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]
    {d : ι → Derivation ℚ K K} {u : ι → K} (h : abelianHeightsDef_608 d u ≠ 0) (k : ι) : u k ≠ 0 := by
  intro hk
  apply h
  exact Matrix.det_eq_zero_of_column_eq_zero k fun a => by simp [hk]

private theorem matrix_linear_eq_lem_12408 {K₀ K ι : Type} [Field K₀] [CharZero K₀] [Field K] [CharZero K] [Fintype ι]
    [DecidableEq ι] (j : K₀ →+* K) (d₀ : ι → Derivation ℚ K₀ K₀) (d : ι → Derivation ℚ K K)
    (h : ∀ a x, j (d₀ a x) = d a (j x)) (u : ι → K₀) : j (abelianHeightsDef_608 d₀ u) = abelianHeightsDef_608 d (j ∘ u) := by
  unfold abelianHeightsDef_608
  rw [RingHom.map_det]
  congr 1
  ext a k
  simp [RingHom.mapMatrix_apply, map_div₀, h]

theorem matrix_linear_eventually_lem_162 : IsPolynomialRingsEqPred1574 := by
  intro value points relation constants val_fld_1434 frames core_arithmetic_eq_lem_3742 gate 𝒮 X B _ ξ hξ ε hε
  have h_lt_hyp_1466 : ∀ᶠ i in 𝒮.U, 0 ≤ 𝒮.J i := 𝒮.tendsto.eventually_ge_atTop 0
  rcases Nat.eq_zero_or_pos X.s with hs | hs
  · have : IsEmpty (Fin X.s) := by rw [hs]; infer_instance
    filter_upwards [𝒮.𝔸.val_one, h_lt_hyp_1466] with i h1 matrix_eq_zero_lem_168 b
    have h_step_hyp_5298 : ∀ β, abelianHeightsDef_608 X.D (ξ β) = 1 := fun β => Matrix.det_isEmpty
    calc _ = ∑ᶠ _ : Option Nat.Primes, (0 : ℝ) := finsum_congr fun w => by
            cases w <;> simp [h_step_hyp_5298, h1, padicNormAbsPrimeDef]
      _ = 0 := finsum_zero
      _ ≤ ε * 𝒮.J i := mul_nonneg hε.le matrix_eq_zero_lem_168
  classical
  have coeff_ne_zero_of_val_lem : ∀ β k, ξ β k ≠ 0 := fun β k => matrix_linear_ne_zero_lem_130 (hξ β) k
  obtain ⟨K₀, h_step_hyp_12778, h_step_hyp_36338, j, inf_place_fld_8, T₀, y₀, h_submodule_eq_hyp_6, hfg, hbasis, hT, hy, hκ⟩ :=
    constants X.K X.κ X.s X.T (B × Fin X.s) (fun p => ξ p.1 p.2) X.basis
  obtain ⟨h_poly_hyp_58, h_step_hyp_25694⟩ : ∃ h_poly_hyp_58 : B → Fin X.s → K₀, ∀ β k, j (h_poly_hyp_58 β k) = ξ β k :=
    ⟨fun β k => y₀ (β, k), fun β k => congrFun hy (β, k)⟩
  obtain ⟨D₀, h_step_hyp_49940, h_step_hyp_7858⟩ := core_arithmetic_eq_lem_3742 K₀ inf_place_fld_8 X.s T₀ hbasis
  have hres : ∀ a x, j (D₀ a x) = X.D a (j x) :=
    val_fld_1434 K₀ X.K j inf_place_fld_8 X.κ X.s T₀ D₀ X.D hbasis hκ ⟨h_step_hyp_49940, h_step_hyp_7858⟩ (by rw [hT]; exact ⟨X.vertical, X.dual⟩)
  have h_step_hyp_5298 : ∀ β, j (abelianHeightsDef_608 D₀ (h_poly_hyp_58 β)) = abelianHeightsDef_608 X.D (ξ β) := fun β => by
    rw [matrix_linear_eq_lem_12408 j D₀ X.D hres]
    congr 1
    funext k
    exact h_step_hyp_25694 β k
  have h_step_hyp_19986 : ∀ β k, h_poly_hyp_58 β k ≠ 0 := fun β k h => coeff_ne_zero_of_val_lem β k (by rw [← h_step_hyp_25694 β k, h, map_zero])
  have h_step_hyp_49916 : ∀ β, abelianHeightsDef_608 D₀ (h_poly_hyp_58 β) ≠ 0 := fun β h => hξ β (by rw [← h_step_hyp_5298 β, h, map_zero])
  let X₀ : PolynomialRingsNs44 :=
    { K := K₀, κ := inf_place_fld_8, val_fld_5326 := h_submodule_eq_hyp_6, fg := hfg, s := X.s, T := T₀, basis := hbasis, D := D₀,
      vertical := h_step_hyp_49940, dual := h_step_hyp_7858 }
  obtain ⟨S, G, h_step_hyp_9288, h_step_hyp_57512, h_step_hyp_47444, hgate⟩ := gate X₀ hs B h_poly_hyp_58 h_step_hyp_19986 h_step_hyp_49916
  choose MatrixLinearNs774 h_mem_hyp_1704 using fun g : K₀ => 𝒮.𝔸.bounded (X.ι (j g))
  obtain ⟨e, he⟩ := hgate ε hε (∑ g ∈ G, |MatrixLinearNs774 g|)
  obtain ⟨c, hc, hrel⟩ := relation 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸 X.K X.ι X.κ X.s X.T 𝒮.tendsto
    (fun y hy => by obtain ⟨x, rfl⟩ := X.combinatorics_graph_eq_lem_462 y hy; exact ⟨x, (X.mem_iff x).2 hy, rfl⟩) X.basis.1 e
  obtain ⟨ρ, hρ, hgate'⟩ := he 1 (Set.mem_singleton 1) c hc
  let G' : Finset K₀ := G ∪ Finset.univ.image (fun p : B × Fin X.s => h_poly_hyp_58 p.1 p.2) ∪
    Finset.univ.image (fun β => abelianHeightsDef_608 D₀ (h_poly_hyp_58 β))
  have prop_fld_1290 : ∀ g ∈ G, g ∈ G' := fun g hg => Finset.mem_union_left _ (Finset.mem_union_left _ hg)
  have h_mem_hyp_3558 : ∀ β k, h_poly_hyp_58 β k ∈ G' := fun β k =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (β, k))))
  have coeff_deg_iff_lem : ∀ β, abelianHeightsDef_608 D₀ (h_poly_hyp_58 β) ∈ G' := fun β =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ β))
  have h_le_hyp_4602 : ∀ᶠ i in 𝒮.U, 1 ≤ ρ * 𝒮.J i := by
    filter_upwards [𝒮.tendsto.eventually_ge_atTop ρ⁻¹] with i hi
    calc (1 : ℝ) = ρ * ρ⁻¹ := (mul_inv_cancel₀ hρ.ne').symm
      _ ≤ ρ * 𝒮.J i := mul_le_mul_of_nonneg_left hi hρ.le
  have h_eventually_hyp_154 : ∀ᶠ i in 𝒮.U, ∀ y ∈ S, ht (𝒮.𝔸.val i (X.ι (j y))) ≤ ρ * 𝒮.J i :=
    (eventually_all_finset S).2 fun y hy => (X.mem_iff _).1 (hκ y (h_step_hyp_9288 y hy)) ρ hρ
  have h_step_hyp_51324 : ∀ᶠ i in 𝒮.U, ∀ g ∈ G, ht (𝒮.𝔸.val i (X.ι (j g))) ≤ MatrixLinearNs774 g * 𝒮.J i :=
    (eventually_all_finset G).2 fun g _ => h_mem_hyp_1704 g
  have h_eventually_hyp_184 : ∀ᶠ i in 𝒮.U, ∀ β k, 𝒮.𝔸.val i (X.ι (ξ β k)) ≠ 0 :=
    eventually_all.2 fun β => eventually_all.2 fun k =>
      (value 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸).2.2.2.1 _ ((map_ne_zero X.ι).2 (coeff_ne_zero_of_val_lem β k))
  filter_upwards [points 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸 K₀ (X.ι.comp j) G', h_lt_hyp_1466, h_le_hyp_4602, h_eventually_hyp_154, h_step_hyp_51324, h_eventually_hyp_184, hrel]
    with i h_step_hyp_21172 matrix_eq_zero_lem_168 h_step_hyp_15330 h_card_hyp_122 h_step_hyp_31806 hui h_step_hyp_48904 b
  obtain ⟨z, hz⟩ := h_step_hyp_21172
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨a, b', matrix_eq_lem_1888⟩ := frames B (Fin X.s) (fun β => 𝒮.𝔸.val i (X.ι (abelianHeightsDef_608 X.D (ξ β))))
    (fun β k => 𝒮.𝔸.val i (X.ι (ξ β k))) hui b
  have hfz : ε * ((1 : ℕ) : ℝ) * 𝒮.J i ≤
      infPlaceFinPlaceDef_4 (fun β => z.val (abelianHeightsDef_608 D₀ (h_poly_hyp_58 β))) (fun β k => z.val (h_poly_hyp_58 β k)) a b' := by
    have e1 : (fun β => z.val (abelianHeightsDef_608 D₀ (h_poly_hyp_58 β))) = fun β => 𝒮.𝔸.val i (X.ι (abelianHeightsDef_608 X.D (ξ β))) :=
      funext fun β => by rw [(hz _ (coeff_deg_iff_lem β)).2, RingHom.comp_apply, h_step_hyp_5298]
    have e2 : (fun β k => z.val (h_poly_hyp_58 β k)) = fun β k => 𝒮.𝔸.val i (X.ι (ξ β k)) :=
      funext fun β => funext fun k => by rw [(hz _ (h_mem_hyp_3558 β k)).2, RingHom.comp_apply, h_step_hyp_25694]
    rw [e1, e2, matrix_eq_lem_1888, Nat.cast_one, mul_one]
    convert hlt.le
  have hdisc : 1 + Real.log |((discr ℚ : ℤ) : ℝ)| ≤ ρ * 𝒮.J i := by
    rw [NumberField.discr_rat]
    simpa using h_step_hyp_15330
  have h_step_hyp_45532 : ∀ y ∈ S, ht (z.val y) ≤ ρ * 𝒮.J i := fun y hy => by
    rw [(hz y (prop_fld_1290 y (h_step_hyp_57512 hy))).2]
    exact h_card_hyp_122 y hy
  have h_step_hyp_8710 : ∀ g ∈ G, ht (z.val g) ≤ (∑ g ∈ G, |MatrixLinearNs774 g|) * 𝒮.J i := fun g hg => by
    rw [(hz g (prop_fld_1290 g hg)).2]
    refine (h_step_hyp_31806 g hg).trans (mul_le_mul_of_nonneg_right ?_ matrix_eq_zero_lem_168)
    exact (le_abs_self _).trans (Finset.single_le_sum (f := fun g => |MatrixLinearNs774 g|) (fun g _ => abs_nonneg _) hg)
  obtain ⟨H, h_ne_zero_hyp_280, h_tot_deg_hyp_2, h_ne_zero_hyp_124, h_step_hyp_12052⟩ := hgate' ℚ (Module.finrank_self ℚ) z (𝒮.J i)
    (fun g hg => (hz g (prop_fld_1290 g hg)).1) hdisc h_step_hyp_45532 h_step_hyp_8710 a b' hfz
  have h_eq_hyp_6356 : (fun k => z.val (T₀ k)) = fun k => 𝒮.𝔸.val i (X.ι (X.T k)) := funext fun k => by
    rw [(hz _ (prop_fld_1290 _ (h_step_hyp_47444 k))).2, RingHom.comp_apply, ← hT]
    rfl
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : eval (fun k => 𝒮.𝔸.val i (X.ι (X.T k))) H = 0 := by
    rw [← h_eq_hyp_6356]
    exact h_step_hyp_12052
  exact h_ne_zero_hyp_280 (h_step_hyp_48904 H h_tot_deg_hyp_2 h_ne_zero_hyp_124 matrix_linear_eq_of_mvpoly_poly_lem_12)

end Arithmetic2.V.MatrixLinearNs1664.WittSubspaceNs58
