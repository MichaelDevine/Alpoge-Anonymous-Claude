module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace24

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_6479.AuxNs370
open NumberField Module aux_sym_4157 Filter MvPolynomial

private theorem aux_ne_zero_lem_170 {K ι : Type} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]
    {d : ι → Derivation ℚ K K} {u : ι → K} (h : aux_sym_7846 d u ≠ 0) (k : ι) : u k ≠ 0 := by
  intro hk
  apply h
  exact Matrix.det_eq_zero_of_column_eq_zero k fun a => by simp [hk]

private theorem eq_of_derivation_ring_hom_lem_29 {K₀ K ι : Type} [Field K₀] [CharZero K₀] [Field K] [CharZero K] [Fintype ι]
    [DecidableEq ι] (j : K₀ →+* K) (d₀ : ι → Derivation ℚ K₀ K₀) (d : ι → Derivation ℚ K K)
    (h : ∀ a x, j (d₀ a x) = d a (j x)) (u : ι → K₀) : j (aux_sym_7846 d₀ u) = aux_sym_7846 d (j ∘ u) := by
  unfold aux_sym_7846
  rw [RingHom.map_det]
  congr 1
  ext a k
  simp [RingHom.mapMatrix_apply, map_div₀, h]

theorem aux_lem_29727 : auxDef_13280 := by
  intro value points relation constants aux_sym_2581 frames aux_sym_1777 gate 𝒮 X B _ ξ hξ ε hε
  have h_step_35628 : ∀ᶠ i in 𝒮.U, 0 ≤ 𝒮.J i := 𝒮.tendsto.eventually_ge_atTop 0
  rcases Nat.eq_zero_or_pos X.s with hs | hs
  · have : IsEmpty (Fin X.s) := by rw [hs]; infer_instance
    filter_upwards [𝒮.𝔸.val_one, h_step_35628] with i h1 aux_sym_5952 b
    have h_step_4656 : ∀ β, aux_sym_7846 X.D (ξ β) = 1 := fun β => Matrix.det_isEmpty
    calc _ = ∑ᶠ _ : Option Nat.Primes, (0 : ℝ) := finsum_congr fun w => by
            cases w <;> simp [h_step_4656, h1, aux_sym_5179]
      _ = 0 := finsum_zero
      _ ≤ ε * 𝒮.J i := mul_nonneg hε.le aux_sym_5952
  classical
  have aux_sym_8036 : ∀ β k, ξ β k ≠ 0 := fun β k => aux_ne_zero_lem_170 (hξ β) k
  obtain ⟨K₀, h_step_11293, h_step_32060, j, aux_sym_6518, T₀, y₀, h_step_26347, hfg, hbasis, hT, hy, hκ⟩ :=
    constants X.K X.κ X.s X.T (B × Fin X.s) (fun p => ξ p.1 p.2) X.basis
  obtain ⟨h_step_30717, h_step_22707⟩ : ∃ h_step_30717 : B → Fin X.s → K₀, ∀ β k, j (h_step_30717 β k) = ξ β k :=
    ⟨fun β k => y₀ (β, k), fun β k => congrFun hy (β, k)⟩
  obtain ⟨D₀, h_step_44193, h_step_6919⟩ := aux_sym_1777 K₀ aux_sym_6518 X.s T₀ hbasis
  have hres : ∀ a x, j (D₀ a x) = X.D a (j x) :=
    aux_sym_2581 K₀ X.K j aux_sym_6518 X.κ X.s T₀ D₀ X.D hbasis hκ ⟨h_step_44193, h_step_6919⟩ (by rw [hT]; exact ⟨X.vertical, X.dual⟩)
  have h_step_4656 : ∀ β, j (aux_sym_7846 D₀ (h_step_30717 β)) = aux_sym_7846 X.D (ξ β) := fun β => by
    rw [eq_of_derivation_ring_hom_lem_29 j D₀ X.D hres]
    congr 1
    funext k
    exact h_step_22707 β k
  have h_step_17685 : ∀ β k, h_step_30717 β k ≠ 0 := fun β k h => aux_sym_8036 β k (by rw [← h_step_22707 β k, h, map_zero])
  have h_step_44172 : ∀ β, aux_sym_7846 D₀ (h_step_30717 β) ≠ 0 := fun β h => hξ β (by rw [← h_step_4656 β, h, map_zero])
  let X₀ : AuxStruct16 :=
    { K := K₀, κ := aux_sym_6518, fld_2344 := h_step_26347, fg := hfg, s := X.s, T := T₀, basis := hbasis, D := D₀,
      vertical := h_step_44193, dual := h_step_6919 }
  obtain ⟨S, G, h_step_8165, h_step_50900, h_step_41943, hgate⟩ := gate X₀ hs B h_step_30717 h_step_17685 h_step_44172
  choose aux_sym_2711 h_step_21196 using fun g : K₀ => 𝒮.𝔸.bounded (X.ι (j g))
  obtain ⟨e, he⟩ := hgate ε hε (∑ g ∈ G, |aux_sym_2711 g|)
  obtain ⟨c, hc, hrel⟩ := relation 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸 X.K X.ι X.κ X.s X.T 𝒮.tendsto
    (fun y hy => by obtain ⟨x, rfl⟩ := X.aux_sym_1139 y hy; exact ⟨x, (X.mem_iff x).2 hy, rfl⟩) X.basis.1 e
  obtain ⟨ρ, hρ, hgate'⟩ := he 1 (Set.mem_singleton 1) c hc
  let G' : Finset K₀ := G ∪ Finset.univ.image (fun p : B × Fin X.s => h_step_30717 p.1 p.2) ∪
    Finset.univ.image (fun β => aux_sym_7846 D₀ (h_step_30717 β))
  have aux_sym_6167 : ∀ g ∈ G, g ∈ G' := fun g hg => Finset.mem_union_left _ (Finset.mem_union_left _ hg)
  have h_step_45952 : ∀ β k, h_step_30717 β k ∈ G' := fun β k =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (β, k))))
  have aux_sym_6454 : ∀ β, aux_sym_7846 D₀ (h_step_30717 β) ∈ G' := fun β =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ β))
  have h_step_16697 : ∀ᶠ i in 𝒮.U, 1 ≤ ρ * 𝒮.J i := by
    filter_upwards [𝒮.tendsto.eventually_ge_atTop ρ⁻¹] with i hi
    calc (1 : ℝ) = ρ * ρ⁻¹ := (mul_inv_cancel₀ hρ.ne').symm
      _ ≤ ρ * 𝒮.J i := mul_le_mul_of_nonneg_left hi hρ.le
  have h_step_37550 : ∀ᶠ i in 𝒮.U, ∀ y ∈ S, ht (𝒮.𝔸.val i (X.ι (j y))) ≤ ρ * 𝒮.J i :=
    (eventually_all_finset S).2 fun y hy => (X.mem_iff _).1 (hκ y (h_step_8165 y hy)) ρ hρ
  have h_step_45444 : ∀ᶠ i in 𝒮.U, ∀ g ∈ G, ht (𝒮.𝔸.val i (X.ι (j g))) ≤ aux_sym_2711 g * 𝒮.J i :=
    (eventually_all_finset G).2 fun g _ => h_step_21196 g
  have h_step_45383 : ∀ᶠ i in 𝒮.U, ∀ β k, 𝒮.𝔸.val i (X.ι (ξ β k)) ≠ 0 :=
    eventually_all.2 fun β => eventually_all.2 fun k =>
      (value 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸).2.2.2.1 _ ((map_ne_zero X.ι).2 (aux_sym_8036 β k))
  filter_upwards [points 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸 K₀ (X.ι.comp j) G', h_step_35628, h_step_16697, h_step_37550, h_step_45444, h_step_45383, hrel]
    with i h_step_18726 aux_sym_5952 h_step_13541 h_step_38964 h_step_28050 hui h_step_43273 b
  obtain ⟨z, hz⟩ := h_step_18726
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨a, b', aux_sym_6822⟩ := frames B (Fin X.s) (fun β => 𝒮.𝔸.val i (X.ι (aux_sym_7846 X.D (ξ β))))
    (fun β k => 𝒮.𝔸.val i (X.ι (ξ β k))) hui b
  have hfz : ε * ((1 : ℕ) : ℝ) * 𝒮.J i ≤
      aux_sym_5267 (fun β => z.val (aux_sym_7846 D₀ (h_step_30717 β))) (fun β k => z.val (h_step_30717 β k)) a b' := by
    have e1 : (fun β => z.val (aux_sym_7846 D₀ (h_step_30717 β))) = fun β => 𝒮.𝔸.val i (X.ι (aux_sym_7846 X.D (ξ β))) :=
      funext fun β => by rw [(hz _ (aux_sym_6454 β)).2, RingHom.comp_apply, h_step_4656]
    have e2 : (fun β k => z.val (h_step_30717 β k)) = fun β k => 𝒮.𝔸.val i (X.ι (ξ β k)) :=
      funext fun β => funext fun k => by rw [(hz _ (h_step_45952 β k)).2, RingHom.comp_apply, h_step_22707]
    rw [e1, e2, aux_sym_6822, Nat.cast_one, mul_one]
    convert hlt.le
  have hdisc : 1 + Real.log |((discr ℚ : ℤ) : ℝ)| ≤ ρ * 𝒮.J i := by
    rw [NumberField.discr_rat]
    simpa using h_step_13541
  have h_step_40194 : ∀ y ∈ S, ht (z.val y) ≤ ρ * 𝒮.J i := fun y hy => by
    rw [(hz y (aux_sym_6167 y (h_step_50900 hy))).2]
    exact h_step_38964 y hy
  have h_step_7652 : ∀ g ∈ G, ht (z.val g) ≤ (∑ g ∈ G, |aux_sym_2711 g|) * 𝒮.J i := fun g hg => by
    rw [(hz g (aux_sym_6167 g hg)).2]
    refine (h_step_28050 g hg).trans (mul_le_mul_of_nonneg_right ?_ aux_sym_5952)
    exact (le_abs_self _).trans (Finset.single_le_sum (f := fun g => |aux_sym_2711 g|) (fun g _ => abs_nonneg _) hg)
  obtain ⟨H, h_step_8519, h_step_22732, h_step_3871, h_step_10615⟩ := hgate' ℚ (Module.finrank_self ℚ) z (𝒮.J i)
    (fun g hg => (hz g (aux_sym_6167 g hg)).1) hdisc h_step_40194 h_step_7652 a b' hfz
  have h_step_36618 : (fun k => z.val (T₀ k)) = fun k => 𝒮.𝔸.val i (X.ι (X.T k)) := funext fun k => by
    rw [(hz _ (aux_sym_6167 _ (h_step_41943 k))).2, RingHom.comp_apply, ← hT]
    rfl
  have aux_sym_398 : eval (fun k => 𝒮.𝔸.val i (X.ι (X.T k))) H = 0 := by
    rw [← h_step_36618]
    exact h_step_10615
  exact h_step_8519 (h_step_43273 H h_step_22732 h_step_3871 aux_sym_398)

end aux_sym_5167.V.aux_sym_6479.AuxNs370
