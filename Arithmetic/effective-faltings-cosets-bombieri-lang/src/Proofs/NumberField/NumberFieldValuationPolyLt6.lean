module

public import Proofs.NumberField.NumberFieldPolyRingHom11
public import Proofs.NumberField.NumberFieldValuationPolyLt3
public import Proofs.NumberField.NumberFieldPlaceValuation16
public import Proofs.NumberField.NumberFieldPlaceIdealLe11
public import Proofs.NumberField.NumberFieldPlaceIdealLe12
public import Proofs.NumberField.NumberFieldPlaceIdealEq9

public section

namespace AuxNs3019.AuxNs1893

open NumberField IsDedekindDomain Module Polynomial aux_sym_4157 aux_sym_5167.V.aux_sym_7037 AuxNs3904

variable {F : Type} [Field F] [NumberField F]

private theorem aux_lt_lem_1133 (y : F) :
    {v : HeightOneSpectrum (𝓞 F) | 1 < v.valuation F y}.Finite :=
  HeightOneSpectrum.Support.finite (𝓞 F) y

private theorem aux_lt_lem_1294 {y : F} (hy : y ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F y < 1}.Finite :=
  (aux_lt_lem_1133 y⁻¹).subset fun v aux_sym_6589 => by
    simp only [Set.mem_ofPred_eq, map_inv₀] at aux_sym_6589 ⊢
    exact one_lt_inv₀ ((Valuation.pos_iff _).2 hy) |>.2 aux_sym_6589

private theorem sum_eq_of_finset_lem_28 {α : Type*} {P : α → Prop}
    [DecidablePred P] {T : Finset α} (hT : ∀ v, P v → v ∈ T) (g : α → ℝ) :
    ∑ᶠ (v) (_ : P v), g v = ∑ v ∈ T, if P v then g v else 0 := by
  rw [← Finset.sum_filter]
  exact finsum_cond_eq_sum_of_cond_iff _ fun {v} _ => by simpa using hT v

private theorem finrank_ideal_lt_of_finset_lem_2 {y : F} {T : Finset (HeightOneSpectrum (𝓞 F))}
    (hT : ∀ v, 1 < v.valuation F y → v ∈ T) :
    ∑ v ∈ T, (if 1 < v.valuation F y then 1 else 0 : ℝ) * Real.log (Ideal.absNorm v.asIdeal) =
      finrank ℚ F * finrankIdealLogDef_7 y := by
  rw [finrankIdealLogDef_7, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 finrank_pos.ne'),
    sum_eq_of_finset_lem_28 hT]
  simp only [ite_mul, one_mul, zero_mul]

private theorem finrank_ideal_lt_of_finset_lem {y : F} {T : Finset (HeightOneSpectrum (𝓞 F))}
    (hT : ∀ v, v.valuation F y < 1 → v ∈ T) :
    ∑ v ∈ T, (if v.valuation F y < 1 then 1 else 0 : ℝ) * Real.log (Ideal.absNorm v.asIdeal) =
      finrank ℚ F * sumDef_48 y := by
  rw [sumDef_48, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 finrank_pos.ne'),
    sum_eq_of_finset_lem_28 hT]
  simp only [ite_mul, one_mul, zero_mul]

private theorem aux_lt_lem_1155 {v : HeightOneSpectrum (𝓞 F)} {y : F}
    (h : aux_sym_9305 v y ≠ 0) : v.valuation F y < 1 := by
  have hy : v.valuation F y ≠ 0 := fun hy => h (by simp [aux_sym_9305, hy])
  rw [← WithZero.exp_log hy, ← WithZero.exp_zero, WithZero.exp_lt_exp]
  unfold aux_sym_9305 at h
  omega

private theorem finrank_ideal_mem_of_finset_lem_4 {y : F} {T : Finset (HeightOneSpectrum (𝓞 F))}
    (hT : ∀ v, v.valuation F y < 1 → v ∈ T) :
    ∑ v ∈ T, (aux_sym_9305 v y : ℝ) * Real.log (Ideal.absNorm v.asIdeal) =
      finrank ℚ F * aux_sym_5075 y := by
  rw [aux_sym_5075, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 finrank_pos.ne')]
  refine (finsum_eq_sum_of_support_subset _ fun v aux_sym_6589 => hT v ?_).symm
  exact aux_lt_lem_1155 (Nat.cast_ne_zero.1 (left_ne_zero_of_mul aux_sym_6589))

open scoped Classical in
private noncomputable def polyAlgHomFinsetDef_4 (τ : F ≃ₐ[ℚ] F) {M : ℕ} (p : Fin M → F)
    (A B : F[X]) (v : HeightOneSpectrum (𝓞 F)) (z : F) : ℝ :=
  (if 1 < v.valuation F z then 1 else 0) + (if 1 < v.valuation F (τ z) then 1 else 0) +
    ((∑ i, (aux_sym_9305 v (z - p i) : ℝ)) + aux_sym_9305 v (aux_sym_9266 A B z (τ z))) / 2 +
      ∑ ρ ∈ algHomFinsetDef_11 τ p \ Finset.univ.image p, (if v.valuation F (z - ρ) < 1 then 1 else 0)

private theorem le_of_poly_alg_hom_lem_2 (τ : F ≃ₐ[ℚ] F) {M : ℕ} (p : Fin M → F) (A B : F[X])
    (v : HeightOneSpectrum (𝓞 F)) (z : F) : 0 ≤ polyAlgHomFinsetDef_4 τ p A B v z := by
  unfold polyAlgHomFinsetDef_4
  positivity

private theorem aux_le_lem_3166 {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    2 * (4 * g ^ 2 + 4 * g + 2) * (2 * g + 1) ≤ G' g := by
  have h₁ : g + 1000 ≤ G^[2 + 1] g := hG.1.aux_sym_266 (hG.1.aux_sym_582 2 g) (hG.1.aux_le_lem_4309 g)
  have h₂ : 4 ≤ G^[2 + 1] g := hG.1.up ((by norm_num : 4 ≤ 1000).trans (hG.1.aux_le_lem_4309 g))
    (by norm_num)
  refine hG.le (le_trans ?_ (hG.1.aux_sym_32 h₁ h₂)) (by norm_num)
  ring_nf
  nlinarith [Nat.zero_le g, Nat.zero_le (g ^ 2), Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 4)]

open scoped Classical in
theorem aux_lem_15257 : auxDef_4551 := by
  intro G G' hG h_step_54407 g F _ _ τ M p A B hM hp hA hB hpL z hsq hz h_step_51729
  have h_step_46787 : ∀ ρ ∈ algHomFinsetDef_11 τ p, ht ρ ≤ g := by
    intro ρ hρ
    rcases Finset.mem_union.1 hρ with h | h <;> obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
    · exact hp i
    · exact (aux_sym_6345 F τ (p i)).le.trans (hp i)
  have h_step_53903 : (algHomFinsetDef_11 τ p).card ≤ 2 * g := by
    refine (Finset.card_union_le _ _).trans ?_
    have h₁ := Finset.card_image_le (s := Finset.univ) (f := p)
    have h₂ := Finset.card_image_le (s := Finset.univ) (f := fun i => τ (p i))
    simp only [Finset.card_univ, Fintype.card_fin] at h₁ h₂
    omega
  set Y : Finset F := algHomFinsetDef_11 τ p ∪
    (algHomFinsetDef_11 τ p ×ˢ algHomFinsetDef_11 τ p).image (fun x => x.1 - x.2) ∪
      (Finset.range (g + 1)).image A.coeff ∪ (Finset.range (g + 1)).image B.coeff with hY
  have h_step_27310 : Y.card ≤ 4 * g ^ 2 + 4 * g + 2 := by
    have hD : ((algHomFinsetDef_11 τ p ×ˢ algHomFinsetDef_11 τ p).image fun x : F × F => x.1 - x.2).card ≤
        2 * g * (2 * g) :=
      Finset.card_image_le.trans (Finset.card_product _ _ ▸ Nat.mul_le_mul h_step_53903 h_step_53903)
    have hC (P : F[X]) : ((Finset.range (g + 1)).image P.coeff).card ≤ g + 1 :=
      Finset.card_image_le.trans (Finset.card_range _).le
    calc Y.card ≤ 2 * g + 2 * g * (2 * g) + (g + 1) + (g + 1) :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans
            (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add h_step_53903 hD))
              (hC A))) (hC B))
      _ = 4 * g ^ 2 + 4 * g + 2 := by ring
  have h_step_24362 : ∀ y ∈ Y, ht y ≤ 2 * g + 1 := by
    have aux_sym_5417 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    intro y hy
    rcases Finset.mem_union.1 hy with hy | hy
    · rcases Finset.mem_union.1 hy with hy | hy
      · rcases Finset.mem_union.1 hy with hy | hy
        · linarith [h_step_46787 y hy]
        · obtain ⟨⟨ρ, ρ'⟩, h_step_2917, rfl⟩ := Finset.mem_image.1 hy
          obtain ⟨hρ, h_step_39170⟩ := Finset.mem_product.1 h_step_2917
          linarith [log_le_lem_657 ρ ρ', h_step_46787 ρ hρ, h_step_46787 ρ' h_step_39170]
      · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hy
        linarith [hA.2 k]
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hy
      linarith [hB.2 k]
  obtain ⟨S, h_step_24194, h_step_22142⟩ := h_step_54407 F Y (2 * g + 1) h_step_24362
  have h_step_52168 (v : HeightOneSpectrum (𝓞 F)) (aux_sym_6589 : v ∉ S) :
      (∀ ρ ∈ algHomFinsetDef_11 τ p, v.valuation F ρ ≤ 1) ∧
      (∀ ρ ∈ algHomFinsetDef_11 τ p, ∀ ρ' ∈ algHomFinsetDef_11 τ p, ρ ≠ ρ' → v.valuation F (ρ - ρ') = 1) ∧
      (∀ k, v.valuation F (A.coeff k) ≤ 1) ∧ ∀ k, v.valuation F (B.coeff k) ≤ 1 := by
    have hunit (y : F) (hy : y ∈ Y) : v.valuation F y ≤ 1 := by
      by_cases h0 : y = 0
      · simp [h0]
      · exact (h_step_22142 v aux_sym_6589 y hy h0).le
    have hcoeff (P : F[X]) (hP : AuxNs3725 g P)
        (hmem : ∀ k ≤ g, P.coeff k ∈ Y) (k : ℕ) : v.valuation F (P.coeff k) ≤ 1 := by
      by_cases hk : k ≤ g
      · exact hunit _ (hmem k hk)
      · rw [coeff_eq_zero_of_natDegree_lt (by have := hP.1; omega)]
        simp
    refine ⟨fun ρ hρ => hunit ρ (by rw [hY]; simp [hρ]), fun ρ hρ ρ' h_step_39170 aux_sym_8036 => ?_,
      hcoeff A hA fun k hk => ?_, hcoeff B hB fun k hk => ?_⟩
    · refine h_step_22142 v aux_sym_6589 _ ?_ (sub_ne_zero.2 aux_sym_8036)
      rw [hY]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem (fun x : F × F => x.1 - x.2) (Finset.mk_mem_product hρ h_step_39170))))
    · rw [hY]
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega))))
    · rw [hY]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega)))
  have hzρ (ρ : F) (hρ : ρ ∈ algHomFinsetDef_11 τ p) : z - ρ ≠ 0 :=
    fun h => hz (sub_eq_zero.1 h ▸ hρ)
  have h_step_2415 (i : Fin M) : z - p i ≠ 0 :=
    hzρ _ (Finset.mem_union_left _ (Finset.mem_image_of_mem p (Finset.mem_univ i)))
  have hL (v : HeightOneSpectrum (𝓞 F)) : 0 ≤ Real.log (Ideal.absNorm v.asIdeal) :=
    Real.log_natCast_nonneg _
  have h_step_21006 : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
  have hT : {v : HeightOneSpectrum (𝓞 F) | 1 < v.valuation F z ∨ 1 < v.valuation F (τ z) ∨
      (∃ ρ ∈ algHomFinsetDef_11 τ p, v.valuation F (z - ρ) < 1) ∨
        v.valuation F (aux_sym_9266 A B z (τ z)) < 1}.Finite := by
    simp only [Set.ofPred_or]
    exact (aux_lt_lem_1133 z).union ((aux_lt_lem_1133 _).union
      ((((algHomFinsetDef_11 τ p).finite_toSet.biUnion fun ρ hρ =>
        aux_lt_lem_1294 (hzρ ρ hρ)).subset fun v aux_sym_6589 => by
          obtain ⟨ρ, hρ, h⟩ := aux_sym_6589
          exact Set.mem_biUnion hρ h).union (aux_lt_lem_1294 h_step_51729)))
  set T := hT.toFinset
  have h_step_2236 : {v : HeightOneSpectrum (𝓞 F) |
      1 < v.valuation F z ∨ ∃ ρ ∈ algHomFinsetDef_11 τ p, v.valuation F (z - ρ) < 1} ⊆
      {v | 1 < v.valuation F z ∨ 1 < v.valuation F (τ z) ∨
        (∃ ρ ∈ algHomFinsetDef_11 τ p, v.valuation F (z - ρ) < 1) ∨
          v.valuation F (aux_sym_9266 A B z (τ z)) < 1} := by
    rintro v (h | h)
    exacts [Or.inl h, Or.inr (Or.inr (Or.inl h))]
  have hK := hT.subset h_step_2236
  have hlocal : ∀ v ∈ hK.toFinset, v ∉ S → Real.log (Ideal.absNorm v.asIdeal) ≤
      polyAlgHomFinsetDef_4 τ p A B v z * Real.log (Ideal.absNorm v.asIdeal) := by
    intro v h_step_6579 h_step_36671
    obtain ⟨h1, h2, h3, h4⟩ := h_step_52168 v h_step_36671
    exact le_mul_of_one_le_left (hL v) (aux_lem_12834 F τ M p A B v z h1 h2 h3 h4
      hpL hsq hz h_step_51729 (hK.mem_toFinset.1 h_step_6579))
  have h_step_40890 : ∑ v ∈ hK.toFinset, Real.log (Ideal.absNorm v.asIdeal) ≤
      ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) +
        ∑ v ∈ T, polyAlgHomFinsetDef_4 τ p A B v z * Real.log (Ideal.absNorm v.asIdeal) := by
    rw [← Finset.sum_filter_add_sum_filter_not hK.toFinset (· ∈ S)]
    refine add_le_add (Finset.sum_le_sum_of_subset_of_nonneg
      (fun v aux_sym_6589 => (Finset.mem_filter.1 aux_sym_6589).2) fun v _ _ => hL v) ?_
    refine (Finset.sum_le_sum fun v aux_sym_6589 => hlocal v (Finset.mem_filter.1 aux_sym_6589).1
      (Finset.mem_filter.1 aux_sym_6589).2).trans (Finset.sum_le_sum_of_subset_of_nonneg ?_
        fun v _ _ => mul_nonneg (le_of_poly_alg_hom_lem_2 ..) (hL v))
    intro v aux_sym_6589
    exact hT.mem_toFinset.2 (h_step_2236 (hK.mem_toFinset.1 (Finset.mem_filter.1 aux_sym_6589).1))
  have hsplit : ∑ v ∈ T, polyAlgHomFinsetDef_4 τ p A B v z * Real.log (Ideal.absNorm v.asIdeal) =
      finrank ℚ F * (finrankIdealLogDef_7 z + finrankIdealLogDef_7 (τ z) +
        (∑ i, aux_sym_5075 (z - p i) + aux_sym_5075 (aux_sym_9266 A B z (τ z))) / 2 +
          ∑ ρ ∈ algHomFinsetDef_11 τ p \ Finset.univ.image p, sumDef_48 (z - ρ)) := by
    simp only [polyAlgHomFinsetDef_4, add_mul, div_mul_eq_mul_div, Finset.sum_mul,
      Finset.sum_add_distrib, ← Finset.sum_div]
    rw [Finset.sum_comm (s := T), Finset.sum_comm (s := T),
      finrank_ideal_lt_of_finset_lem_2 fun v h => hT.mem_toFinset.2 (Or.inl h),
      finrank_ideal_lt_of_finset_lem_2 fun v h => hT.mem_toFinset.2 (Or.inr (Or.inl h)),
      finrank_ideal_mem_of_finset_lem_4 fun v h => hT.mem_toFinset.2 (Or.inr (Or.inr (Or.inr h))),
      Finset.sum_congr rfl fun i _ => finrank_ideal_mem_of_finset_lem_4 fun v h =>
        hT.mem_toFinset.2 (Or.inr (Or.inr (Or.inl ⟨p i, ?_, h⟩))),
      Finset.sum_congr rfl fun ρ hρ => finrank_ideal_lt_of_finset_lem fun v h =>
        hT.mem_toFinset.2 (Or.inr (Or.inr (Or.inl ⟨ρ, (Finset.mem_sdiff.1 hρ).1, h⟩)))]
    · rw [← Finset.mul_sum, ← Finset.mul_sum]
      ring
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem p (Finset.mem_univ i))
  have h_step_13691 : finrankIdealLogDef_7 z + finrankIdealLogDef_7 (τ z) +
      (∑ i, aux_sym_5075 (z - p i) + aux_sym_5075 (aux_sym_9266 A B z (τ z))) / 2 +
        ∑ ρ ∈ algHomFinsetDef_11 τ p \ Finset.univ.image p, sumDef_48 (z - ρ) ≤
      ht z + ht (τ z) + ((∑ i, ht (z - p i)) + ht (aux_sym_9266 A B z (τ z))) / 2 +
        ∑ ρ ∈ algHomFinsetDef_11 τ p \ Finset.univ.image p, ht (z - ρ) := by
    gcongr with i _ ρ hρ
    exacts [aux_lem_7177 F z, aux_lem_7177 F (τ z),
      (aux_lem_28195 F _).2 (h_step_2415 i), (aux_lem_28195 F _).2 h_step_51729,
      aux_lem_19834 F _ (hzρ ρ (Finset.mem_sdiff.1 hρ).1)]
  have h_step_50900 : aux_decl_841 S ≤ G' g := by
    have hN : ((2 * (4 * g ^ 2 + 4 * g + 2) * (2 * g + 1) : ℕ) : ℝ) ≤ G' g :=
      by exact_mod_cast aux_le_lem_3166 hG g
    have h_step_43800 : (Y.card : ℝ) ≤ 4 * g ^ 2 + 4 * g + 2 := by exact_mod_cast h_step_27310
    push_cast at hN
    nlinarith [h_step_24194, (Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  calc finrankIdealLogDef_9 (algHomFinsetDef_11 τ p) z
      = (∑ v ∈ hK.toFinset, Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F := by
        rw [← finsum_mem_eq_finite_toFinset_sum]
        rfl
    _ ≤ (∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) +
          finrank ℚ F * (ht z + ht (τ z) + ((∑ i, ht (z - p i)) +
            ht (aux_sym_9266 A B z (τ z))) / 2 +
              ∑ ρ ∈ algHomFinsetDef_11 τ p \ Finset.univ.image p, ht (z - ρ))) / finrank ℚ F := by
        gcongr
        exact h_step_40890.trans (by rw [hsplit]; gcongr)
    _ = aux_decl_841 S + (ht z + ht (τ z) + ((∑ i, ht (z - p i)) +
            ht (aux_sym_9266 A B z (τ z))) / 2 +
              ∑ ρ ∈ algHomFinsetDef_11 τ p \ Finset.univ.image p, ht (z - ρ)) := by
        rw [add_div, mul_div_cancel_left₀ _ h_step_21006.ne', aux_decl_841]
    _ ≤ _ := by linarith

end AuxNs3019.AuxNs1893
