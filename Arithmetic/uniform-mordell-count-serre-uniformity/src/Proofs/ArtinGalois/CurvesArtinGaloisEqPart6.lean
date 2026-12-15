module
public import Proofs.ArtinGalois.CurvesDefsArtinGalois1298
public import Proofs.ArtinGalois.ArtinGaloisBoundsNsBoundsArtinGalois2406

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial IntermediateField Arithmetic2.V Arithmetic2.V.EffectiveForm AbcStatement Corollaries.CoreArithmeticNs1128 Finset
  ArtinGaloisBoundsNs

theorem artin_galois_eq_lem_578 : IsArtinGaloisEqPred1770 := by
  intro hB hV _ G G' h_step_hyp_58680 h_step_hyp_11990 hMod h_prod_eq_hyp_14 F K _ _ _ _ 𝓑 P y g H hS
  classical
  obtain ⟨h_step_hyp_55074, hG'⟩ := h_step_hyp_58680
  obtain ⟨hlt, -, -, hmono, h_step_hyp_16020, h_step_hyp_48100, -⟩ := hB G h_step_hyp_55074
  have hm : 𝓑.m + 1 ≤ g := by
    have h1 := hS.model.natDegree_eq
    rw [Module.finrank_eq_card_basis 𝓑.ω, Fintype.card_fin] at h1
    rw [← h1]
    exact hS.degree.1
  have hH : 0 ≤ H := by
    have h0 : 0 ≤ height_2 P := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => log_height_le_lem_88 _
    exact h0.trans hS.height_le
  have hci : Fintype.card 𝓑.WittSubspaceNs16 ≤ g := hS.card_le
  set X := G^[9] g with h_step_hyp_53260
  have hGX : ∀ i ≤ 9, G^[i] g ≤ X := fun i hi => hmono i 9 g g hi le_rfl
  have h_le_hyp_4214 : 10 ^ 9 ≤ X := (h_step_hyp_48100 g).trans (hGX 3 (by norm_num))
  have h_ne_zero_hyp_1006 : X ^ 10 ≤ G' g :=
    ((h_step_hyp_16020 9 g X 10 le_rfl (le_trans (by norm_num) h_le_hyp_4214)).2.2.1).trans
      ((hmono 10 99 g g (by norm_num) le_rfl).trans (hG' g))
  have h_le_hyp_14764 : G g ≤ X := hGX 1 (by norm_num)
  have h_le_hyp_526 : G (G g) ≤ X := hGX 2 (by norm_num)
  have h_step_hyp_34330 : G^[3] g ≤ X := hGX 3 (by norm_num)
  have val_fld_4290 : 1 ≤ G^[3] g := le_trans (by norm_num) (h_step_hyp_48100 g)
  have h_le_hyp_13138 : g < G g := hlt g
  have hX1 : 1 ≤ X := le_trans (by norm_num) h_le_hyp_4214
  have h_step_hyp_30444 : X ≤ X ^ 10 := Nat.le_self_pow (by norm_num) X
  have h_le_hyp_4610 : X ≤ G' g := h_step_hyp_30444.trans h_ne_zero_hyp_1006
  have h_step_hyp_23878 : X * (1 + X) ≤ G' g := by
    refine le_trans ?_ h_ne_zero_hyp_1006
    calc X * (1 + X) ≤ X * (X * X) := Nat.mul_le_mul_left _ (by nlinarith)
      _ = X ^ 3 := by ring
      _ ≤ X ^ 10 := Nat.pow_le_pow_right hX1 (by norm_num)
  have h_le_hyp_11490 : (1 : ℝ) ≤ G' g := by exact_mod_cast hX1.trans h_le_hyp_4610
  have h_step_hyp_7694 : H ≤ G' g * (1 + H) := by nlinarith
  have h_le_hyp_5346 : (X : ℝ) * (1 + H) ≤ G' g * (1 + H) := by
    have : (X : ℝ) ≤ G' g := by exact_mod_cast h_le_hyp_4610
    nlinarith
  have hM' := hMod F K 𝓑 P y g H hS
  have e1 : ∀ a, ∃ c : Fin (𝓑.m + 1) → Option (Fin (𝓑.m + 1)) → F[X],
      (∀ l i, (c l i).natDegree ≤ X ∧ ∀ j, ht ((c l i).coeff j) ≤ X * (1 + H)) ∧
        𝓑.s a = ∑ l, ∑ i, aeval 𝓑.t (c l i) * 𝓑.ω l * 𝓑.artinGaloisDef_1298 i := fun a => (hM' a a).1
  have e2 : ∀ a, ∃ c : Fin (𝓑.m + 1) → Option (Fin (𝓑.m + 1)) → F[X],
      (∀ l i, (c l i).natDegree ≤ X ∧ ∀ j, ht ((c l i).coeff j) ≤ X * (1 + H)) ∧
        𝓑.t ^ 2 * 𝓑.s a =
          ∑ l, ∑ i, aeval 𝓑.t⁻¹ (c l i) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l) * 𝓑.artinGaloisDef_300 i :=
    fun a => (hM' a a).2.1
  have matrix_linear_eq_lem_9940 : ∀ a b, ∃ c : Fin (𝓑.m + 1) →
      Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1)) → F[X],
      (∀ l i, (c l i).natDegree ≤ X ∧ ∀ j, ht ((c l i).coeff j) ≤ X * (1 + H)) ∧
        𝓑.detMatrixDef a b = ∑ l, ∑ i, aeval 𝓑.t (c l i) * 𝓑.ω l * artinGaloisDef_1380 𝓑.artinGaloisDef_1298 i :=
    fun a b => (hM' a b).2.2.1
  have matrix_linear_eq_lem_662 : ∀ a b, ∃ c : Fin (𝓑.m + 1) →
      Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1)) → F[X],
      (∀ l i, (c l i).natDegree ≤ X ∧ ∀ j, ht ((c l i).coeff j) ≤ X * (1 + H)) ∧
        𝓑.t ^ 6 * 𝓑.detMatrixDef a b =
          ∑ l, ∑ i, aeval 𝓑.t⁻¹ (c l i) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l) * artinGaloisDef_1380 𝓑.artinGaloisDef_300 i :=
    fun a b => (hM' a b).2.2.2
  choose cF hcF using e1
  choose artinGaloisDef_324 h_mem_hyp_3966 using e2
  choose coreArithmeticDef_1054 h_step_hyp_42952 using matrix_linear_eq_lem_9940
  choose h_step_hyp_47948 h_step_hyp_53432 using matrix_linear_eq_lem_662
  have matrix_linear_exists_lem_1318 : 𝓑.t ≠ 0 := fun h => 𝓑.transcendental (h ▸ isAlgebraic_zero)
  obtain ⟨h_step_hyp_27314, h_exists_hyp_40⟩ : ∃ f : Option (Fin (𝓑.m + 1)) → K, f = fun i => i.elim 𝓑.t 𝓑.ω := ⟨_, rfl⟩
  obtain ⟨h_step_hyp_46842, h_step_hyp_59942⟩ : ∃ f : Option (Fin (𝓑.m + 1)) → K,
    f = fun i => i.elim 𝓑.t⁻¹ fun l => 𝓑.ω l / 𝓑.t ^ 𝓑.d l := ⟨_, rfl⟩
  obtain ⟨h_step_hyp_29174, h_mem_hyp_4072⟩ : ∃ h_step_hyp_29174 : Finset K, h_step_hyp_29174 = univ.image h_step_hyp_27314 ∪ univ.image h_step_hyp_46842 := ⟨_, rfl⟩
  obtain ⟨Ξ, h_step_hyp_60028⟩ : ∃ Ξ : Finset K, Ξ = (h_step_hyp_29174 ∪ h_step_hyp_29174.image (· + 1)).filter fun u => 𝓑.D u ≠ 0 := ⟨_, rfl⟩
  have hD1 : ∀ u, 𝓑.D (u + 1) = 𝓑.D u := fun u => by
    rw [map_add, Derivation.map_one_eq_zero, add_zero]
  have h_ne_zero_hyp_1140 : ∀ u ∈ h_step_hyp_29174, 𝓑.D u ≠ 0 → u ∈ Ξ ∧ u + 1 ∈ Ξ := fun u hu hD => by
    subst h_step_hyp_60028
    exact ⟨mem_filter.2 ⟨mem_union_left _ hu, hD⟩,
      mem_filter.2 ⟨mem_union_right _ (mem_image_of_mem (· + 1) hu), by rw [hD1]; exact hD⟩⟩
  have h_step_hyp_888 : ∀ i, 𝓑.D (h_step_hyp_27314 i) ≠ 0 → h_step_hyp_27314 i ∈ Ξ ∧ h_step_hyp_27314 i + 1 ∈ Ξ := fun i =>
    h_ne_zero_hyp_1140 _ (by rw [h_mem_hyp_4072]; exact mem_union_left _ (mem_image_of_mem h_step_hyp_27314 (mem_univ i)))
  have h_step_hyp_44910 : ∀ i, 𝓑.D (h_step_hyp_46842 i) ≠ 0 → h_step_hyp_46842 i ∈ Ξ ∧ h_step_hyp_46842 i + 1 ∈ Ξ := fun i =>
    h_ne_zero_hyp_1140 _ (by rw [h_mem_hyp_4072]; exact mem_union_right _ (mem_image_of_mem h_step_hyp_46842 (mem_univ i)))
  have h_card_le_hyp_282 : Ξ.card ≤ 4 * (𝓑.m + 2) := by
    have h0 : h_step_hyp_29174.card ≤ 2 * (𝓑.m + 2) := by
      rw [h_mem_hyp_4072]
      refine (card_union_le _ _).trans ?_
      refine (add_le_add card_image_le card_image_le).trans ?_
      simp only [card_univ, Fintype.card_option, Fintype.card_fin]
      omega
    rw [h_step_hyp_60028]
    refine (card_filter_le _ _).trans ((card_union_le _ _).trans ?_)
    have := card_image_le (s := h_step_hyp_29174) (f := (· + 1))
    omega
  have hg1 : 1 ≤ g := by omega
  have h_le_hyp_724 : g ≤ G g := h_le_hyp_13138.le
  have hHG : H ≤ G g * (1 + H) := by
    have : (1 : ℝ) ≤ G g := by exact_mod_cast (show 1 ≤ G g by omega)
    nlinarith
  have h_step_hyp_14068 := (h_step_hyp_11990 F K P 𝓑.t y 𝓑.D g H hS.model 𝓑.prop_fld_716 hS.degree hS.height_le).2
  have hR1 := (h_step_hyp_11990 F K P 𝓑.t y 𝓑.D (G g) (G g * (1 + H)) hS.model 𝓑.prop_fld_716
    ⟨hS.degree.1.trans h_le_hyp_724, fun i => (hS.degree.2 i).trans h_le_hyp_724⟩ (hS.height_le.trans hHG)).2
  have IsMvpolyPolyCoeffNeZeroPred : CoreArithmeticNs42 F 𝓑.t y g H 𝓑.t := artin_galois_exists_lem_984 hg1 hH
  have rω : ∀ l, CoreArithmeticNs42 F 𝓑.t y g H (𝓑.ω l) := fun l => (hS.basis l).1
  have r1 : CoreArithmeticNs42 F 𝓑.t y (G g) (G g * (1 + H)) 1 := by
    have := (hS.basis 0).1
    rw [𝓑.prop_fld_1652] at this
    exact artin_galois_prop_lem_2054 this h_le_hyp_724 hHG
  have h_step_hyp_56186 : CoreArithmeticNs42 F 𝓑.t y g H 𝓑.t⁻¹ := by simpa using artin_galois_prop_lem_1296 (y := y) matrix_linear_exists_lem_1318 (n := 1) hg1 hH
  have h_step_hyp_53930 : ∀ i, CoreArithmeticNs42 F 𝓑.t y (G g) (G g * (1 + H)) (h_step_hyp_27314 i) := by
    subst h_exists_hyp_40
    rintro (_ | l)
    · exact artin_galois_prop_lem_2054 IsMvpolyPolyCoeffNeZeroPred h_le_hyp_724 hHG
    · exact artin_galois_prop_lem_2054 (rω l) h_le_hyp_724 hHG
  have hRI : ∀ i, CoreArithmeticNs42 F 𝓑.t y (G g) (G g * (1 + H)) (h_step_hyp_46842 i) := by
    subst h_step_hyp_59942
    rintro (_ | l)
    · exact artin_galois_prop_lem_2054 h_step_hyp_56186 h_le_hyp_724 hHG
    · exact (h_step_hyp_14068 _ _ (rω l) (artin_galois_prop_lem_1296 matrix_linear_exists_lem_1318 (hS.card_le_lem_162 l) hH)).1 _ (.inr (.inl (div_eq_mul_inv _ _)))
  have h_step_hyp_23090 : (G (G g) : ℝ) * (1 + G g * (1 + H)) ≤ G' g * (1 + H) := by
    have a1 : (G (G g) : ℝ) ≤ X := by exact_mod_cast h_le_hyp_526
    have a2 : (G g : ℝ) ≤ X := by exact_mod_cast h_le_hyp_14764
    have a3 : ((X * (1 + X) : ℕ) : ℝ) ≤ G' g := by exact_mod_cast h_step_hyp_23878
    push_cast at a3
    have h_step_hyp_61424 : (0 : ℝ) ≤ X := Nat.cast_nonneg _
    calc (G (G g) : ℝ) * (1 + G g * (1 + H)) ≤ X * (1 + X * (1 + H)) := by gcongr
      _ ≤ X * (1 + X) * (1 + H) := by nlinarith [mul_nonneg h_step_hyp_61424 hH]
      _ ≤ G' g * (1 + H) := by gcongr
  have h_ne_zero_hyp_1836 : ∀ u ∈ Ξ, 𝓑.D u ≠ 0 ∧ CoreArithmeticNs42 F 𝓑.t y (G' g) (G' g * (1 + H)) u := by
    intro u hu
    rw [h_step_hyp_60028, mem_filter] at hu
    refine ⟨hu.2, ?_⟩
    have hbase : ∀ v ∈ h_step_hyp_29174, CoreArithmeticNs42 F 𝓑.t y (G g) (G g * (1 + H)) v := by
      intro v core_arithmetic_eq_lem_15176
      rw [h_mem_hyp_4072, mem_union, mem_image, mem_image] at core_arithmetic_eq_lem_15176
      rcases core_arithmetic_eq_lem_15176 with ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩
      exacts [h_step_hyp_53930 i, hRI i]
    rcases mem_union.1 hu.1 with core_arithmetic_eq_lem_15176 | core_arithmetic_eq_lem_15176
    · exact artin_galois_prop_lem_2054 (hbase u core_arithmetic_eq_lem_15176) (h_le_hyp_14764.trans h_le_hyp_4610)
        (by have : (G g : ℝ) ≤ G' g := by exact_mod_cast h_le_hyp_14764.trans h_le_hyp_4610
            nlinarith)
    · obtain ⟨v, hv', rfl⟩ := mem_image.1 core_arithmetic_eq_lem_15176
      exact artin_galois_prop_lem_2054 ((hR1 v 1 (hbase v hv') r1).1 (v + 1) (.inl rfl)) (h_le_hyp_526.trans h_le_hyp_4610) h_step_hyp_23090
  obtain ⟨Q, hQ⟩ : ∃ Q : Finset F[X], Q =
      (univ.image fun x : Fin (𝓑.m + 1) × Fin (𝓑.m + 1) × Fin (𝓑.m + 1) =>
        𝓑.table x.1 x.2.1 x.2.2) ∪
      (univ.image fun x : 𝓑.WittSubspaceNs16 × Fin (𝓑.m + 1) × Option (Fin (𝓑.m + 1)) => cF x.1 x.2.1 x.2.2) ∪
      (univ.image fun x : 𝓑.WittSubspaceNs16 × Fin (𝓑.m + 1) × Option (Fin (𝓑.m + 1)) => artinGaloisDef_324 x.1 x.2.1 x.2.2) ∪
      (univ.image fun x : 𝓑.WittSubspaceNs16 × 𝓑.WittSubspaceNs16 × Fin (𝓑.m + 1) ×
        (Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1))) =>
          coreArithmeticDef_1054 x.1 x.2.1 x.2.2.1 x.2.2.2) ∪
      (univ.image fun x : 𝓑.WittSubspaceNs16 × 𝓑.WittSubspaceNs16 × Fin (𝓑.m + 1) ×
        (Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1))) =>
          h_step_hyp_47948 x.1 x.2.1 x.2.2.1 x.2.2.2) := ⟨_, rfl⟩
  have h_step_hyp_55370 : ∀ l l' a, 𝓑.table l l' a ∈ Q := fun l l' a => by
    rw [hQ]; simp only [mem_union, mem_image, mem_univ, true_and]
    exact .inl (.inl (.inl (.inl ⟨(l, l', a), rfl⟩)))
  have hQF : ∀ a l i, cF a l i ∈ Q := fun a l i => by
    rw [hQ]; simp only [mem_union, mem_image, mem_univ, true_and]
    exact .inl (.inl (.inl (.inr ⟨(a, l, i), rfl⟩)))
  have h_lt_hyp_1592 : ∀ a l i, artinGaloisDef_324 a l i ∈ Q := fun a l i => by
    rw [hQ]; simp only [mem_union, mem_image, mem_univ, true_and]
    exact .inl (.inl (.inr ⟨(a, l, i), rfl⟩))
  have hQW : ∀ a b l i, coreArithmeticDef_1054 a b l i ∈ Q := fun a b l i => by
    rw [hQ]; simp only [mem_union, mem_image, mem_univ, true_and]
    exact .inl (.inr ⟨(a, b, l, i), rfl⟩)
  have h_mem_hyp_3962 : ∀ a b l i, h_step_hyp_47948 a b l i ∈ Q := fun a b l i => by
    rw [hQ]; simp only [mem_union, mem_image, mem_univ, true_and]
    exact .inr ⟨(a, b, l, i), rfl⟩
  have hQp : ∀ p ∈ Q, p.natDegree ≤ X + 2 * g ∧ ∀ j, ht (p.coeff j) ≤ G' g * (1 + H) := by
    intro p hp
    rw [hQ] at hp
    simp only [mem_union, mem_image, mem_univ, true_and] at hp
    rcases hp with (((⟨x, rfl⟩ | ⟨x, rfl⟩) | ⟨x, rfl⟩) | ⟨x, rfl⟩) | ⟨x, rfl⟩
    · refine ⟨?_, fun j => (hS.table _ _ _ j).trans h_step_hyp_7694⟩
      by_cases h0 : 𝓑.table x.1 x.2.1 x.2.2 = 0
      · rw [h0, natDegree_zero]; omega
      · have := 𝓑.nat_deg_ne_zero_fld _ _ _ h0
        have := hS.card_le_lem_162 x.1
        have := hS.card_le_lem_162 x.2.1
        omega
    · exact ⟨((hcF _).1 _ _).1.trans (by omega), fun j => (((hcF _).1 _ _).2 j).trans h_le_hyp_5346⟩
    · exact ⟨((h_mem_hyp_3966 _).1 _ _).1.trans (by omega), fun j => (((h_mem_hyp_3966 _).1 _ _).2 j).trans h_le_hyp_5346⟩
    · exact ⟨((h_step_hyp_42952 _ _).1 _ _).1.trans (by omega), fun j => (((h_step_hyp_42952 _ _).1 _ _).2 j).trans h_le_hyp_5346⟩
    · exact ⟨((h_step_hyp_53432 _ _).1 _ _).1.trans (by omega), fun j => (((h_step_hyp_53432 _ _).1 _ _).2 j).trans h_le_hyp_5346⟩
  have h_eq_hyp_2828 : 𝓑.m + 1 + 1 ≤ X := by omega
  have h_le_hyp_14942 : 𝓑.m + 1 ≤ X := by omega
  have h_subset_hyp_160 : Fintype.card 𝓑.WittSubspaceNs16 ≤ X := by omega
  have h_card_hyp_172 : Q.card ≤ 5 * X ^ 6 := by
    have h_step_hyp_45552 : X ^ 3 ≤ X ^ 6 := Nat.pow_le_pow_right hX1 (by norm_num)
    have h_le_hyp_8950 : X ^ 4 ≤ X ^ 6 := Nat.pow_le_pow_right hX1 (by norm_num)
    have c1 : (univ.image fun x : Fin (𝓑.m + 1) × Fin (𝓑.m + 1) × Fin (𝓑.m + 1) =>
        𝓑.table x.1 x.2.1 x.2.2).card ≤ X ^ 6 := by
      refine card_image_le.trans ?_
      simp only [card_univ, Fintype.card_prod, Fintype.card_fin]
      calc (𝓑.m + 1) * ((𝓑.m + 1) * (𝓑.m + 1)) ≤ X * (X * X) := by gcongr
        _ = X ^ 3 := by ring
        _ ≤ X ^ 6 := h_step_hyp_45552
    have c2 : ∀ f : 𝓑.WittSubspaceNs16 → Fin (𝓑.m + 1) → Option (Fin (𝓑.m + 1)) → F[X],
        (univ.image fun x : 𝓑.WittSubspaceNs16 × Fin (𝓑.m + 1) × Option (Fin (𝓑.m + 1)) =>
          f x.1 x.2.1 x.2.2).card ≤ X ^ 6 := by
      intro f
      refine card_image_le.trans ?_
      simp only [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_option]
      calc Fintype.card 𝓑.WittSubspaceNs16 * ((𝓑.m + 1) * (𝓑.m + 1 + 1)) ≤ X * (X * X) := by gcongr
        _ = X ^ 3 := by ring
        _ ≤ X ^ 6 := h_step_hyp_45552
    have matrix_linear_eq_lem_12938 : ∀ f : 𝓑.WittSubspaceNs16 → 𝓑.WittSubspaceNs16 → Fin (𝓑.m + 1) →
        Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1)) → F[X],
        (univ.image fun x : 𝓑.WittSubspaceNs16 × 𝓑.WittSubspaceNs16 × Fin (𝓑.m + 1) ×
          (Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1))) =>
            f x.1 x.2.1 x.2.2.1 x.2.2.2).card ≤ X ^ 6 := by
      intro f
      refine card_image_le.trans ?_
      simp only [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_option]
      calc Fintype.card 𝓑.WittSubspaceNs16 * (Fintype.card 𝓑.WittSubspaceNs16 * ((𝓑.m + 1) *
            ((𝓑.m + 1 + 1) * ((𝓑.m + 1 + 1) * (𝓑.m + 1 + 1))))) ≤
            X * (X * (X * (X * (X * X)))) := by gcongr
        _ = X ^ 6 := by ring
    rw [hQ]
    have hU : ∀ s t : Finset F[X], (s ∪ t).card ≤ s.card + t.card := fun s t => card_union_le s t
    refine (hU _ _).trans ?_
    refine (Nat.add_le_add_right (hU _ _) _).trans ?_
    refine (Nat.add_le_add_right (Nat.add_le_add_right (hU _ _) _) _).trans ?_
    refine (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (hU _ _) _) _)
      _).trans ?_
    have := c2 cF
    have := c2 artinGaloisDef_324
    have := matrix_linear_eq_lem_12938 coreArithmeticDef_1054
    have := matrix_linear_eq_lem_12938 h_step_hyp_47948
    omega
  obtain ⟨S, h_step_hyp_43226⟩ : ∃ S : Finset F, S =
      Q.biUnion fun p => ((range (X + 2 * g + 1)).image p.coeff).filter (· ≠ 0) := ⟨_, rfl⟩
  have h_card_le_hyp_104 : S.card ≤ Q.card * (X + 2 * g + 1) := by
    rw [h_step_hyp_43226]
    refine card_biUnion_le.trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (X + 2 * g + 1) fun p _ => ?_).trans (by simp)
    exact (card_filter_le _ _).trans (card_image_le.trans (by simp))
  have hSp : ∀ c ∈ S, c ≠ 0 ∧ ht c ≤ G' g * (1 + H) := by
    intro c hc
    rw [h_step_hyp_43226, mem_biUnion] at hc
    obtain ⟨p, hp, hc⟩ := hc
    rw [mem_filter, mem_image] at hc
    obtain ⟨⟨j, -, rfl⟩, hc0⟩ := hc
    exact ⟨hc0, (hQp p hp).2 j⟩
  have h_eq_hyp_4264 : ∀ (w : AbsoluteValue F ℝ) (ν : ℝ), 0 ≤ ν → (∀ c ∈ S, w c ≤ ν) → ∀ p ∈ Q, ∀ j,
      w (p.coeff j) ≤ ν := by
    intro w ν hν h_sum_hyp_278 p hp j
    by_cases h0 : p.coeff j = 0
    · rw [h0, map_zero]; exact hν
    by_cases hj : j ≤ X + 2 * g
    · refine h_sum_hyp_278 _ ?_
      rw [h_step_hyp_43226, mem_biUnion]
      exact ⟨p, hp, mem_filter.2 ⟨mem_image.2 ⟨j, mem_range.2 (by omega), rfl⟩, h0⟩⟩
    · exact absurd (coeff_eq_zero_of_natDegree_lt (by have := (hQp p hp).1; omega)) h0
  have hcard : Ξ.card + S.card ≤ G' g := by
    refine le_trans ?_ h_ne_zero_hyp_1006
    have h7 : X ≤ X ^ 7 := Nat.le_self_pow (by norm_num) X
    have h3 : 24 ≤ X ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left h_le_hyp_4214 3)
    have h_dvd_hyp_30 : 24 * X ^ 7 ≤ X ^ 3 * X ^ 7 := Nat.mul_le_mul_right _ h3
    have hS' : S.card ≤ 5 * X ^ 6 * (4 * X) :=
      h_card_le_hyp_104.trans (Nat.mul_le_mul h_card_hyp_172 (by omega))
    have e1 : 5 * X ^ 6 * (4 * X) = 20 * X ^ 7 := by ring
    have e2 : X ^ 10 = X ^ 3 * X ^ 7 := by ring
    rw [e1] at hS'
    rw [e2]
    omega
  refine ⟨Ξ, S, hcard, h_ne_zero_hyp_1836, hSp, ?_⟩
  intro O H' hP h_analytic_order_hyp w
  obtain ⟨prop_fld_2140, -, h_step_hyp_25710⟩ := hP
  have hO : IsArtinGaloisExistsPred262 O := (hV F K).1 O
  have h_mem_hyp_2992 : 𝓑.t ∈ O.1 := (h_step_hyp_25710 _ (.inl rfl)).1
  have h_mem_hyp_572 : ∀ l, 𝓑.ω l ∈ O.1 := fun l => (h_step_hyp_25710 _ (.inr (.inr (.inl ⟨l, rfl⟩)))).1
  have h_step_hyp_58820 : ∀ l, 𝓑.dual l ∈ O.1 := fun l => (h_step_hyp_25710 _ (.inr (.inr (.inr ⟨l, rfl⟩)))).1
  have h_eq_hyp_2826 : ∀ a, 𝓑.s a ∈ O.1 := fun a => mul_mem (pow_mem h_mem_hyp_2992 _) (h_step_hyp_58820 _)
  have h_det_mem_hyp_6 : ∀ a b, 𝓑.detMatrixDef a b ∈ O.1 := fun a b =>
    sub_mem (mul_mem (h_eq_hyp_2826 a) (prop_fld_2140 _ (h_eq_hyp_2826 b))) (mul_mem (h_eq_hyp_2826 b) (prop_fld_2140 _ (h_eq_hyp_2826 a)))
  have h_step_hyp_290 := h_prod_eq_hyp_14 F K 𝓑 P y g H hS O w
  have hN : (𝓑.m + 1) * ((𝓑.m + 1 + 1) * ((X + 1) * G^[3] g * 1)) * G^[3] g ≤ G' g := by
    refine le_trans ?_ h_ne_zero_hyp_1006
    have h5 : 2 ≤ X ^ 5 := le_trans (by norm_num) (Nat.pow_le_pow_left h_le_hyp_4214 5)
    calc (𝓑.m + 1) * ((𝓑.m + 1 + 1) * ((X + 1) * G^[3] g * 1)) * G^[3] g
        ≤ X * (X * ((2 * X) * X * 1)) * X := by gcongr; omega
      _ = 2 * X ^ 5 := by ring
      _ ≤ X ^ 5 * X ^ 5 := Nat.mul_le_mul_right _ h5
      _ = X ^ 10 := by ring
  have matrix_linear_eq_lem_5150 : 1 + G^[3] g + G^[3] g ≤ G' g := by
    have h_eq_hyp_32 : 3 * X ≤ X ^ 9 * X :=
      Nat.mul_le_mul_right _ (le_trans (by norm_num) (Nat.pow_le_pow_left h_le_hyp_4214 9))
    have e : X ^ 10 = X ^ 9 * X := by ring
    omega
  have hsplit : ∀ ν : ℝ, 1 ≤ ν → (∀ c ∈ S, w c ≤ ν) → ∃ gen : Option (Fin (𝓑.m + 1)) → K,
      (∀ i, 𝓑.D (gen i) ≠ 0 → gen i ∈ Ξ ∧ gen i + 1 ∈ Ξ) ∧ ∃ i, 𝓑.D (gen i) ≠ 0 ∧
      (∀ a, IsInfPlaceFinPlaceLePred w ((𝓑.m + 1) * ((𝓑.m + 1 + 1) * ((X + 1) * G^[3] g * 1)) * G^[3] g)
        (value_2 O (𝓑.s a)) (ν ^ (1 + G^[3] g + G^[3] g) * w (value_2 O (𝓑.D (gen i) / gen i)))) ∧
      (ν = 1 → IsNonarchimedean w → ∃ u, (u = gen i ∨ u = gen i + 1) ∧ w (value_2 O u) = 1 ∧
        𝓑.D u = 𝓑.D (gen i) ∧ ∀ a b, w (value_2 O (𝓑.s a)) ≤ w (value_2 O (𝓑.D u)) ∧
          w (value_2 O (𝓑.detMatrixDef a b)) ≤ w (value_2 O (𝓑.D u)) ^ 3) := by
    intro ν hν h_sum_hyp_278
    have h_lt_hyp_468 : (0 : ℝ) ≤ ν := zero_le_one.trans hν
    have h_lt_hyp_282 := h_eq_hyp_4264 w ν h_lt_hyp_468 h_sum_hyp_278
    have h_eq_hyp_5854 := h_step_hyp_290 ν hν (fun l l' a j => h_lt_hyp_282 _ (h_step_hyp_55370 l l' a) j) h_mem_hyp_2992 h_mem_hyp_572
    have h_step_hyp_14490 : (1 : ℝ) ≤ ν ^ G^[3] g := one_le_pow₀ hν
    by_cases core_arithmetic_eq_lem_1284 : w (value_2 O 𝓑.t) ≤ 1
    · have hDF : ∀ i, 𝓑.D (h_step_hyp_27314 i) = 𝓑.artinGaloisDef_1298 i := by
        subst h_exists_hyp_40
        rintro (_ | l)
        · exact 𝓑.prop_fld_716
        · rfl
      have hgen : ∀ i, h_step_hyp_27314 i ∈ O.1 ∧ 𝓑.D (h_step_hyp_27314 i) ∈ O.1 ∧
          IsInfPlaceFinPlaceLePred w (G^[3] g) (value_2 O (h_step_hyp_27314 i)) (ν ^ G^[3] g) := by
        subst h_exists_hyp_40
        rintro (_ | l)
        · refine ⟨h_mem_hyp_2992, ?_, artin_galois_prop_lem_2986 w core_arithmetic_eq_lem_1284 val_fld_4290 h_step_hyp_14490⟩
          change 𝓑.D 𝓑.t ∈ O.1
          rw [𝓑.prop_fld_716]
          exact one_mem _
        · exact ⟨h_mem_hyp_572 l, prop_fld_2140 _ (h_mem_hyp_572 l), h_eq_hyp_5854.1 core_arithmetic_eq_lem_1284 l⟩
      obtain ⟨i, h_le_hyp_12454, h1, h2⟩ := combinatorics_graph_le_lem_2556 𝓑 hO w hν (n := X) h_mem_hyp_2992 core_arithmetic_eq_lem_1284 (one_mem _)
        (by rw [schemes_curves_eq_lem_3934 hO]; exact one_ne_zero) 𝓑.ω (fun l => ⟨h_mem_hyp_572 l, h_eq_hyp_5854.1 core_arithmetic_eq_lem_1284 l⟩) h_step_hyp_27314
        𝓑.artinGaloisDef_1298 hgen
        (fun i => ⟨hDF i ▸ (hgen i).2.1, by rw [schemes_curves_eq_lem_3934 hO, map_one, one_mul, hDF]⟩)
        ⟨none, by rw [hDF]; change value_2 O 1 ≠ 0; rw [schemes_curves_eq_lem_3934 hO]; exact one_ne_zero⟩
        (fun i hD => h_analytic_order_hyp _ (h_step_hyp_888 i hD).1) h_eq_hyp_2826 h_det_mem_hyp_6
        (fun a => ⟨cF a, fun l i => ⟨((hcF a).1 l i).1, h_lt_hyp_282 _ (hQF a l i)⟩,
          by rw [one_mul]; exact (hcF a).2⟩)
        (fun a b => ⟨coreArithmeticDef_1054 a b, fun l i => ⟨((h_step_hyp_42952 a b).1 l i).1, h_lt_hyp_282 _ (hQW a b l i)⟩,
          by rw [one_pow, one_mul]; exact (h_step_hyp_42952 a b).2⟩)
      exact ⟨h_step_hyp_27314, h_step_hyp_888, i, h_le_hyp_12454, h1, h2⟩
    · have h_val_eq_hyp_8 : 1 < w (value_2 O 𝓑.t) := lt_of_not_ge core_arithmetic_eq_lem_1284
      have htv : value_2 O 𝓑.t ≠ 0 := fun h => by rw [h, map_zero] at h_val_eq_hyp_8; linarith
      obtain ⟨h_step_hyp_61226, h_step_hyp_19210⟩ := schemes_curves_mem_lem_108 hO h_mem_hyp_2992 htv
      have hxw : w (value_2 O 𝓑.t⁻¹) ≤ 1 := by
        rw [h_step_hyp_19210, map_inv₀]
        exact inv_le_one_of_one_le₀ h_val_eq_hyp_8.le
      have h_mem_hyp_2528 : ∀ l, 𝓑.ω l / 𝓑.t ^ 𝓑.d l ∈ O.1 := fun l => by
        rw [div_eq_mul_inv, ← inv_pow]
        exact mul_mem (h_mem_hyp_572 l) (pow_mem h_step_hyp_61226 _)
      have h_mem_hyp_990 : 𝓑.t ^ 2 * 𝓑.D 𝓑.t⁻¹ = algebraMap F K (-1) := by
        rw [Derivation.leibniz_inv, 𝓑.prop_fld_716, smul_eq_mul, mul_one, map_neg, map_one, mul_neg,
          ← mul_pow, mul_inv_cancel₀ matrix_linear_exists_lem_1318, one_pow]
      have h_step_hyp_42244 : value_2 O (𝓑.t ^ 2) * value_2 O (𝓑.D 𝓑.t⁻¹) = -1 := by
        rw [← core_arithmetic_ne_zero_lem_250 hO (pow_mem h_mem_hyp_2992 2) (prop_fld_2140 _ h_step_hyp_61226), h_mem_hyp_990, artin_galois_eq_lem_1346 hO]
      have hgen : ∀ i, h_step_hyp_46842 i ∈ O.1 ∧ 𝓑.D (h_step_hyp_46842 i) ∈ O.1 ∧
          IsInfPlaceFinPlaceLePred w (G^[3] g) (value_2 O (h_step_hyp_46842 i)) (ν ^ G^[3] g) := by
        subst h_step_hyp_59942
        rintro (_ | l)
        · exact ⟨h_step_hyp_61226, prop_fld_2140 _ h_step_hyp_61226, artin_galois_prop_lem_2986 w hxw val_fld_4290 h_step_hyp_14490⟩
        · exact ⟨h_mem_hyp_2528 l, prop_fld_2140 _ (h_mem_hyp_2528 l), h_eq_hyp_5854.2 h_val_eq_hyp_8.le l⟩
      have core_arithmetic_eq_lem_15176 : ∀ i, 𝓑.artinGaloisDef_300 i ∈ O.1 ∧
          w (value_2 O (𝓑.artinGaloisDef_300 i)) = w (value_2 O (𝓑.t ^ 2)) * w (value_2 O (𝓑.D (h_step_hyp_46842 i))) := by
        subst h_step_hyp_59942
        rintro (_ | l)
        · refine ⟨one_mem _, ?_⟩
          change w (value_2 O 1) = w (value_2 O (𝓑.t ^ 2)) * w (value_2 O (𝓑.D 𝓑.t⁻¹))
          rw [← map_mul, h_step_hyp_42244, schemes_curves_eq_lem_3934 hO]
          simp
        · refine ⟨mul_mem (pow_mem h_mem_hyp_2992 2) (prop_fld_2140 _ (h_mem_hyp_2528 l)), ?_⟩
          change w (value_2 O (𝓑.t ^ 2 * 𝓑.D (𝓑.ω l / 𝓑.t ^ 𝓑.d l))) =
            w (value_2 O (𝓑.t ^ 2)) * w (value_2 O (𝓑.D (𝓑.ω l / 𝓑.t ^ 𝓑.d l)))
          rw [core_arithmetic_ne_zero_lem_250 hO (pow_mem h_mem_hyp_2992 2) (prop_fld_2140 _ (h_mem_hyp_2528 l)), map_mul]
      have hpos : ∃ i, value_2 O (𝓑.D (h_step_hyp_46842 i)) ≠ 0 := ⟨none, by
        subst h_step_hyp_59942
        change value_2 O (𝓑.D 𝓑.t⁻¹) ≠ 0
        intro h
        rw [h, mul_zero] at h_step_hyp_42244
        norm_num at h_step_hyp_42244⟩
      obtain ⟨i, h_le_hyp_12454, h1, h2⟩ := combinatorics_graph_le_lem_2556 𝓑 hO w hν (n := X) h_step_hyp_61226 hxw (pow_mem h_mem_hyp_2992 2)
        (by rw [core_arithmetic_eq_lem_20810 hO h_mem_hyp_2992]; exact pow_ne_zero _ htv) (fun l => 𝓑.ω l / 𝓑.t ^ 𝓑.d l)
        (fun l => ⟨h_mem_hyp_2528 l, h_eq_hyp_5854.2 h_val_eq_hyp_8.le l⟩) h_step_hyp_46842 𝓑.artinGaloisDef_300 hgen core_arithmetic_eq_lem_15176 hpos
        (fun i hD => h_analytic_order_hyp _ (h_step_hyp_44910 i hD).1) h_eq_hyp_2826 h_det_mem_hyp_6
        (fun a => ⟨artinGaloisDef_324 a, fun l i => ⟨((h_mem_hyp_3966 a).1 l i).1, h_lt_hyp_282 _ (h_lt_hyp_1592 a l i)⟩, (h_mem_hyp_3966 a).2⟩)
        (fun a b => ⟨h_step_hyp_47948 a b, fun l i => ⟨((h_step_hyp_53432 a b).1 l i).1, h_lt_hyp_282 _ (h_mem_hyp_3962 a b l i)⟩,
          by rw [← pow_mul]; exact (h_step_hyp_53432 a b).2⟩)
      exact ⟨h_step_hyp_46842, h_step_hyp_44910, i, h_le_hyp_12454, h1, h2⟩
  refine ⟨fun ν hν h_sum_hyp_278 => ?_, fun hw hS1 => ?_⟩
  · obtain ⟨gen, hmem, i, h_le_hyp_12454, h1, -⟩ := hsplit ν hν h_sum_hyp_278
    refine ⟨gen i, (hmem i h_le_hyp_12454).1, fun a => artin_galois_prop_lem_2406 w (h1 a) hN ?_
      (mul_nonneg (pow_nonneg (zero_le_one.trans hν) _) (w.nonneg _))⟩
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hν matrix_linear_eq_lem_5150) (w.nonneg _)
  · obtain ⟨gen, hmem, i, h_le_hyp_12454, -, h2⟩ := hsplit 1 le_rfl hS1
    obtain ⟨u, hu, hu1, -, hb⟩ := h2 rfl hw
    refine ⟨u, ?_, hu1, hb⟩
    rcases hu with rfl | rfl
    exacts [(hmem i h_le_hyp_12454).1, (hmem i h_le_hyp_12454).2]

end Corollaries.Curves
