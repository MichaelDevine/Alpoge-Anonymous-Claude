module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation75
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation71

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
open NumberField Module Polynomial IntermediateField aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_4157 AuxNs3019.aux_sym_2892 Finset
  AuxNs1026

theorem aux_lem_1953 : auxDef_11350 := by
  intro hB hV _ G G' h_step_51950 h_step_10557 hMod h_step_36524 F K _ _ _ _ 𝓑 P y g H hS
  classical
  obtain ⟨h_step_48755, hG'⟩ := h_step_51950
  obtain ⟨hlt, -, -, hmono, h_step_14142, h_step_42554, -⟩ := hB G h_step_48755
  have hm : 𝓑.m + 1 ≤ g := by
    have h1 := hS.model.natDegree_eq
    rw [Module.finrank_eq_card_basis 𝓑.ω, Fintype.card_fin] at h1
    rw [← h1]
    exact hS.degree.1
  have hH : 0 ≤ H := by
    have h0 : 0 ≤ aux_decl_136 P := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => aux_sym_6339 _
    exact h0.trans hS.height_le
  have hci : Fintype.card 𝓑.AuxNs73 ≤ g := hS.card_le
  set X := G^[9] g with h_step_47152
  have hGX : ∀ i ≤ 9, G^[i] g ≤ X := fun i hi => hmono i 9 g g hi le_rfl
  have h_step_15383 : 10 ^ 9 ≤ X := (h_step_42554 g).trans (hGX 3 (by norm_num))
  have h_step_27857 : X ^ 10 ≤ G' g :=
    ((h_step_14142 9 g X 10 le_rfl (le_trans (by norm_num) h_step_15383)).2.2.1).trans
      ((hmono 10 99 g g (by norm_num) le_rfl).trans (hG' g))
  have h_step_53526 : G g ≤ X := hGX 1 (by norm_num)
  have h_step_1894 : G (G g) ≤ X := hGX 2 (by norm_num)
  have h_step_30253 : G^[3] g ≤ X := hGX 3 (by norm_num)
  have aux_sym_7114 : 1 ≤ G^[3] g := le_trans (by norm_num) (h_step_42554 g)
  have h_step_47354 : g < G g := hlt g
  have hX1 : 1 ≤ X := le_trans (by norm_num) h_step_15383
  have h_step_26865 : X ≤ X ^ 10 := Nat.le_self_pow (by norm_num) X
  have h_step_16732 : X ≤ G' g := h_step_26865.trans h_step_27857
  have h_step_21161 : X * (1 + X) ≤ G' g := by
    refine le_trans ?_ h_step_27857
    calc X * (1 + X) ≤ X * (X * X) := Nat.mul_le_mul_left _ (by nlinarith)
      _ = X ^ 3 := by ring
      _ ≤ X ^ 10 := Nat.pow_le_pow_right hX1 (by norm_num)
  have h_step_41258 : (1 : ℝ) ≤ G' g := by exact_mod_cast hX1.trans h_step_16732
  have h_step_6764 : H ≤ G' g * (1 + H) := by nlinarith
  have h_step_19165 : (X : ℝ) * (1 + H) ≤ G' g * (1 + H) := by
    have : (X : ℝ) ≤ G' g := by exact_mod_cast h_step_16732
    nlinarith
  have hM' := hMod F K 𝓑 P y g H hS
  have e1 : ∀ a, ∃ c : Fin (𝓑.m + 1) → Option (Fin (𝓑.m + 1)) → F[X],
      (∀ l i, (c l i).natDegree ≤ X ∧ ∀ j, ht ((c l i).coeff j) ≤ X * (1 + H)) ∧
        𝓑.s a = ∑ l, ∑ i, aeval 𝓑.t (c l i) * 𝓑.ω l * 𝓑.optionDef_123 i := fun a => (hM' a a).1
  have e2 : ∀ a, ∃ c : Fin (𝓑.m + 1) → Option (Fin (𝓑.m + 1)) → F[X],
      (∀ l i, (c l i).natDegree ≤ X ∧ ∀ j, ht ((c l i).coeff j) ≤ X * (1 + H)) ∧
        𝓑.t ^ 2 * 𝓑.s a =
          ∑ l, ∑ i, aeval 𝓑.t⁻¹ (c l i) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l) * 𝓑.optionDef_23 i :=
    fun a => (hM' a a).2.1
  have aux_sym_7858 : ∀ a b, ∃ c : Fin (𝓑.m + 1) →
      Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1)) → F[X],
      (∀ l i, (c l i).natDegree ≤ X ∧ ∀ j, ht ((c l i).coeff j) ≤ X * (1 + H)) ∧
        𝓑.aux_decl_280 a b = ∑ l, ∑ i, aeval 𝓑.t (c l i) * 𝓑.ω l * auxDef_12205 𝓑.optionDef_123 i :=
    fun a b => (hM' a b).2.2.1
  have aux_sym_755 : ∀ a b, ∃ c : Fin (𝓑.m + 1) →
      Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1)) → F[X],
      (∀ l i, (c l i).natDegree ≤ X ∧ ∀ j, ht ((c l i).coeff j) ≤ X * (1 + H)) ∧
        𝓑.t ^ 6 * 𝓑.aux_decl_280 a b =
          ∑ l, ∑ i, aeval 𝓑.t⁻¹ (c l i) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l) * auxDef_12205 𝓑.optionDef_23 i :=
    fun a b => (hM' a b).2.2.2
  choose cF hcF using e1
  choose aux_sym_2016 h_step_51065 using e2
  choose aux_sym_3954 h_step_37944 using aux_sym_7858
  choose h_step_42412 h_step_47311 using aux_sym_755
  have aux_sym_9449 : 𝓑.t ≠ 0 := fun h => 𝓑.transcendental (h ▸ isAlgebraic_zero)
  obtain ⟨h_step_24157, h_step_5033⟩ : ∃ f : Option (Fin (𝓑.m + 1)) → K, f = fun i => i.elim 𝓑.t 𝓑.ω := ⟨_, rfl⟩
  obtain ⟨h_step_41385, h_step_53056⟩ : ∃ f : Option (Fin (𝓑.m + 1)) → K,
    f = fun i => i.elim 𝓑.t⁻¹ fun l => 𝓑.ω l / 𝓑.t ^ 𝓑.d l := ⟨_, rfl⟩
  obtain ⟨h_step_25781, h_step_52352⟩ : ∃ h_step_25781 : Finset K, h_step_25781 = univ.image h_step_24157 ∪ univ.image h_step_41385 := ⟨_, rfl⟩
  obtain ⟨Ξ, h_step_53136⟩ : ∃ Ξ : Finset K, Ξ = (h_step_25781 ∪ h_step_25781.image (· + 1)).filter fun u => 𝓑.D u ≠ 0 := ⟨_, rfl⟩
  have hD1 : ∀ u, 𝓑.D (u + 1) = 𝓑.D u := fun u => by
    rw [map_add, Derivation.map_one_eq_zero, add_zero]
  have h_step_31262 : ∀ u ∈ h_step_25781, 𝓑.D u ≠ 0 → u ∈ Ξ ∧ u + 1 ∈ Ξ := fun u hu hD => by
    subst h_step_53136
    exact ⟨mem_filter.2 ⟨mem_union_left _ hu, hD⟩,
      mem_filter.2 ⟨mem_union_right _ (mem_image_of_mem (· + 1) hu), by rw [hD1]; exact hD⟩⟩
  have h_step_735 : ∀ i, 𝓑.D (h_step_24157 i) ≠ 0 → h_step_24157 i ∈ Ξ ∧ h_step_24157 i + 1 ∈ Ξ := fun i =>
    h_step_31262 _ (by rw [h_step_52352]; exact mem_union_left _ (mem_image_of_mem h_step_24157 (mem_univ i)))
  have h_step_39648 : ∀ i, 𝓑.D (h_step_41385 i) ≠ 0 → h_step_41385 i ∈ Ξ ∧ h_step_41385 i + 1 ∈ Ξ := fun i =>
    h_step_31262 _ (by rw [h_step_52352]; exact mem_union_right _ (mem_image_of_mem h_step_41385 (mem_univ i)))
  have h_step_34264 : Ξ.card ≤ 4 * (𝓑.m + 2) := by
    have h0 : h_step_25781.card ≤ 2 * (𝓑.m + 2) := by
      rw [h_step_52352]
      refine (card_union_le _ _).trans ?_
      refine (add_le_add card_image_le card_image_le).trans ?_
      simp only [card_univ, Fintype.card_option, Fintype.card_fin]
      omega
    rw [h_step_53136]
    refine (card_filter_le _ _).trans ((card_union_le _ _).trans ?_)
    have := card_image_le (s := h_step_25781) (f := (· + 1))
    omega
  have hg1 : 1 ≤ g := by omega
  have h_step_2695 : g ≤ G g := h_step_47354.le
  have hHG : H ≤ G g * (1 + H) := by
    have : (1 : ℝ) ≤ G g := by exact_mod_cast (show 1 ≤ G g by omega)
    nlinarith
  have h_step_12408 := (h_step_10557 F K P 𝓑.t y 𝓑.D g H hS.model 𝓑.fld_969 hS.degree hS.height_le).2
  have hR1 := (h_step_10557 F K P 𝓑.t y 𝓑.D (G g) (G g * (1 + H)) hS.model 𝓑.fld_969
    ⟨hS.degree.1.trans h_step_2695, fun i => (hS.degree.2 i).trans h_step_2695⟩ (hS.height_le.trans hHG)).2
  have aux_sym_638 : aux_sym_96 F 𝓑.t y g H 𝓑.t := aux_lem_31758 hg1 hH
  have rω : ∀ l, aux_sym_96 F 𝓑.t y g H (𝓑.ω l) := fun l => (hS.basis l).1
  have r1 : aux_sym_96 F 𝓑.t y (G g) (G g * (1 + H)) 1 := by
    have := (hS.basis 0).1
    rw [𝓑.fld_2087] at this
    exact aux_lem_21971 this h_step_2695 hHG
  have h_step_49741 : aux_sym_96 F 𝓑.t y g H 𝓑.t⁻¹ := by simpa using aux_lem_13100 (y := y) aux_sym_9449 (n := 1) hg1 hH
  have h_step_47733 : ∀ i, aux_sym_96 F 𝓑.t y (G g) (G g * (1 + H)) (h_step_24157 i) := by
    subst h_step_5033
    rintro (_ | l)
    · exact aux_lem_21971 aux_sym_638 h_step_2695 hHG
    · exact aux_lem_21971 (rω l) h_step_2695 hHG
  have hRI : ∀ i, aux_sym_96 F 𝓑.t y (G g) (G g * (1 + H)) (h_step_41385 i) := by
    subst h_step_53056
    rintro (_ | l)
    · exact aux_lem_21971 h_step_49741 h_step_2695 hHG
    · exact (h_step_12408 _ _ (rω l) (aux_lem_13100 aux_sym_9449 (hS.aux_sym_1636 l) hH)).1 _ (.inr (.inl (div_eq_mul_inv _ _)))
  have h_step_20443 : (G (G g) : ℝ) * (1 + G g * (1 + H)) ≤ G' g * (1 + H) := by
    have a1 : (G (G g) : ℝ) ≤ X := by exact_mod_cast h_step_1894
    have a2 : (G g : ℝ) ≤ X := by exact_mod_cast h_step_53526
    have a3 : ((X * (1 + X) : ℕ) : ℝ) ≤ G' g := by exact_mod_cast h_step_21161
    push_cast at a3
    have h_step_54353 : (0 : ℝ) ≤ X := Nat.cast_nonneg _
    calc (G (G g) : ℝ) * (1 + G g * (1 + H)) ≤ X * (1 + X * (1 + H)) := by gcongr
      _ ≤ X * (1 + X) * (1 + H) := by nlinarith [mul_nonneg h_step_54353 hH]
      _ ≤ G' g * (1 + H) := by gcongr
  have h_step_48830 : ∀ u ∈ Ξ, 𝓑.D u ≠ 0 ∧ aux_sym_96 F 𝓑.t y (G' g) (G' g * (1 + H)) u := by
    intro u hu
    rw [h_step_53136, mem_filter] at hu
    refine ⟨hu.2, ?_⟩
    have hbase : ∀ v ∈ h_step_25781, aux_sym_96 F 𝓑.t y (G g) (G g * (1 + H)) v := by
      intro v aux_sym_6589
      rw [h_step_52352, mem_union, mem_image, mem_image] at aux_sym_6589
      rcases aux_sym_6589 with ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩
      exacts [h_step_47733 i, hRI i]
    rcases mem_union.1 hu.1 with aux_sym_6589 | aux_sym_6589
    · exact aux_lem_21971 (hbase u aux_sym_6589) (h_step_53526.trans h_step_16732)
        (by have : (G g : ℝ) ≤ G' g := by exact_mod_cast h_step_53526.trans h_step_16732
            nlinarith)
    · obtain ⟨v, hv', rfl⟩ := mem_image.1 aux_sym_6589
      exact aux_lem_21971 ((hR1 v 1 (hbase v hv') r1).1 (v + 1) (.inl rfl)) (h_step_1894.trans h_step_16732) h_step_20443
  obtain ⟨Q, hQ⟩ : ∃ Q : Finset F[X], Q =
      (univ.image fun x : Fin (𝓑.m + 1) × Fin (𝓑.m + 1) × Fin (𝓑.m + 1) =>
        𝓑.table x.1 x.2.1 x.2.2) ∪
      (univ.image fun x : 𝓑.AuxNs73 × Fin (𝓑.m + 1) × Option (Fin (𝓑.m + 1)) => cF x.1 x.2.1 x.2.2) ∪
      (univ.image fun x : 𝓑.AuxNs73 × Fin (𝓑.m + 1) × Option (Fin (𝓑.m + 1)) => aux_sym_2016 x.1 x.2.1 x.2.2) ∪
      (univ.image fun x : 𝓑.AuxNs73 × 𝓑.AuxNs73 × Fin (𝓑.m + 1) ×
        (Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1))) =>
          aux_sym_3954 x.1 x.2.1 x.2.2.1 x.2.2.2) ∪
      (univ.image fun x : 𝓑.AuxNs73 × 𝓑.AuxNs73 × Fin (𝓑.m + 1) ×
        (Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1))) =>
          h_step_42412 x.1 x.2.1 x.2.2.1 x.2.2.2) := ⟨_, rfl⟩
  have h_step_49029 : ∀ l l' a, 𝓑.table l l' a ∈ Q := fun l l' a => by
    rw [hQ]; simp only [mem_union, mem_image, mem_univ, true_and]
    exact .inl (.inl (.inl (.inl ⟨(l, l', a), rfl⟩)))
  have hQF : ∀ a l i, cF a l i ∈ Q := fun a l i => by
    rw [hQ]; simp only [mem_union, mem_image, mem_univ, true_and]
    exact .inl (.inl (.inl (.inr ⟨(a, l, i), rfl⟩)))
  have h_step_38780 : ∀ a l i, aux_sym_2016 a l i ∈ Q := fun a l i => by
    rw [hQ]; simp only [mem_union, mem_image, mem_univ, true_and]
    exact .inl (.inl (.inr ⟨(a, l, i), rfl⟩))
  have hQW : ∀ a b l i, aux_sym_3954 a b l i ∈ Q := fun a b l i => by
    rw [hQ]; simp only [mem_union, mem_image, mem_univ, true_and]
    exact .inl (.inr ⟨(a, b, l, i), rfl⟩)
  have h_step_51031 : ∀ a b l i, h_step_42412 a b l i ∈ Q := fun a b l i => by
    rw [hQ]; simp only [mem_union, mem_image, mem_univ, true_and]
    exact .inr ⟨(a, b, l, i), rfl⟩
  have hQp : ∀ p ∈ Q, p.natDegree ≤ X + 2 * g ∧ ∀ j, ht (p.coeff j) ≤ G' g * (1 + H) := by
    intro p hp
    rw [hQ] at hp
    simp only [mem_union, mem_image, mem_univ, true_and] at hp
    rcases hp with (((⟨x, rfl⟩ | ⟨x, rfl⟩) | ⟨x, rfl⟩) | ⟨x, rfl⟩) | ⟨x, rfl⟩
    · refine ⟨?_, fun j => (hS.table _ _ _ j).trans h_step_6764⟩
      by_cases h0 : 𝓑.table x.1 x.2.1 x.2.2 = 0
      · rw [h0, natDegree_zero]; omega
      · have := 𝓑.poly_fld_10 _ _ _ h0
        have := hS.aux_sym_1636 x.1
        have := hS.aux_sym_1636 x.2.1
        omega
    · exact ⟨((hcF _).1 _ _).1.trans (by omega), fun j => (((hcF _).1 _ _).2 j).trans h_step_19165⟩
    · exact ⟨((h_step_51065 _).1 _ _).1.trans (by omega), fun j => (((h_step_51065 _).1 _ _).2 j).trans h_step_19165⟩
    · exact ⟨((h_step_37944 _ _).1 _ _).1.trans (by omega), fun j => (((h_step_37944 _ _).1 _ _).2 j).trans h_step_19165⟩
    · exact ⟨((h_step_47311 _ _).1 _ _).1.trans (by omega), fun j => (((h_step_47311 _ _).1 _ _).2 j).trans h_step_19165⟩
  have h_step_16289 : 𝓑.m + 1 + 1 ≤ X := by omega
  have h_step_54269 : 𝓑.m + 1 ≤ X := by omega
  have h_step_31711 : Fintype.card 𝓑.AuxNs73 ≤ X := by omega
  have h_step_52983 : Q.card ≤ 5 * X ^ 6 := by
    have h_step_40211 : X ^ 3 ≤ X ^ 6 := Nat.pow_le_pow_right hX1 (by norm_num)
    have h_step_32027 : X ^ 4 ≤ X ^ 6 := Nat.pow_le_pow_right hX1 (by norm_num)
    have c1 : (univ.image fun x : Fin (𝓑.m + 1) × Fin (𝓑.m + 1) × Fin (𝓑.m + 1) =>
        𝓑.table x.1 x.2.1 x.2.2).card ≤ X ^ 6 := by
      refine card_image_le.trans ?_
      simp only [card_univ, Fintype.card_prod, Fintype.card_fin]
      calc (𝓑.m + 1) * ((𝓑.m + 1) * (𝓑.m + 1)) ≤ X * (X * X) := by gcongr
        _ = X ^ 3 := by ring
        _ ≤ X ^ 6 := h_step_40211
    have c2 : ∀ f : 𝓑.AuxNs73 → Fin (𝓑.m + 1) → Option (Fin (𝓑.m + 1)) → F[X],
        (univ.image fun x : 𝓑.AuxNs73 × Fin (𝓑.m + 1) × Option (Fin (𝓑.m + 1)) =>
          f x.1 x.2.1 x.2.2).card ≤ X ^ 6 := by
      intro f
      refine card_image_le.trans ?_
      simp only [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_option]
      calc Fintype.card 𝓑.AuxNs73 * ((𝓑.m + 1) * (𝓑.m + 1 + 1)) ≤ X * (X * X) := by gcongr
        _ = X ^ 3 := by ring
        _ ≤ X ^ 6 := h_step_40211
    have aux_sym_10146 : ∀ f : 𝓑.AuxNs73 → 𝓑.AuxNs73 → Fin (𝓑.m + 1) →
        Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1)) → F[X],
        (univ.image fun x : 𝓑.AuxNs73 × 𝓑.AuxNs73 × Fin (𝓑.m + 1) ×
          (Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1))) =>
            f x.1 x.2.1 x.2.2.1 x.2.2.2).card ≤ X ^ 6 := by
      intro f
      refine card_image_le.trans ?_
      simp only [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_option]
      calc Fintype.card 𝓑.AuxNs73 * (Fintype.card 𝓑.AuxNs73 * ((𝓑.m + 1) *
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
    have := c2 aux_sym_2016
    have := aux_sym_10146 aux_sym_3954
    have := aux_sym_10146 h_step_42412
    omega
  obtain ⟨S, h_step_38171⟩ : ∃ S : Finset F, S =
      Q.biUnion fun p => ((range (X + 2 * g + 1)).image p.coeff).filter (· ≠ 0) := ⟨_, rfl⟩
  have h_step_15706 : S.card ≤ Q.card * (X + 2 * g + 1) := by
    rw [h_step_38171]
    refine card_biUnion_le.trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (X + 2 * g + 1) fun p _ => ?_).trans (by simp)
    exact (card_filter_le _ _).trans (card_image_le.trans (by simp))
  have hSp : ∀ c ∈ S, c ≠ 0 ∧ ht c ≤ G' g * (1 + H) := by
    intro c hc
    rw [h_step_38171, mem_biUnion] at hc
    obtain ⟨p, hp, hc⟩ := hc
    rw [mem_filter, mem_image] at hc
    obtain ⟨⟨j, -, rfl⟩, hc0⟩ := hc
    exact ⟨hc0, (hQp p hp).2 j⟩
  have h_step_24194 : ∀ (w : AbsoluteValue F ℝ) (ν : ℝ), 0 ≤ ν → (∀ c ∈ S, w c ≤ ν) → ∀ p ∈ Q, ∀ j,
      w (p.coeff j) ≤ ν := by
    intro w ν hν h_step_44530 p hp j
    by_cases h0 : p.coeff j = 0
    · rw [h0, map_zero]; exact hν
    by_cases hj : j ≤ X + 2 * g
    · refine h_step_44530 _ ?_
      rw [h_step_38171, mem_biUnion]
      exact ⟨p, hp, mem_filter.2 ⟨mem_image.2 ⟨j, mem_range.2 (by omega), rfl⟩, h0⟩⟩
    · exact absurd (coeff_eq_zero_of_natDegree_lt (by have := (hQp p hp).1; omega)) h0
  have hcard : Ξ.card + S.card ≤ G' g := by
    refine le_trans ?_ h_step_27857
    have h7 : X ≤ X ^ 7 := Nat.le_self_pow (by norm_num) X
    have h3 : 24 ≤ X ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left h_step_15383 3)
    have h_step_7205 : 24 * X ^ 7 ≤ X ^ 3 * X ^ 7 := Nat.mul_le_mul_right _ h3
    have hS' : S.card ≤ 5 * X ^ 6 * (4 * X) :=
      h_step_15706.trans (Nat.mul_le_mul h_step_52983 (by omega))
    have e1 : 5 * X ^ 6 * (4 * X) = 20 * X ^ 7 := by ring
    have e2 : X ^ 10 = X ^ 3 * X ^ 7 := by ring
    rw [e1] at hS'
    rw [e2]
    omega
  refine ⟨Ξ, S, hcard, h_step_48830, hSp, ?_⟩
  intro O H' hP h_step_55859 w
  obtain ⟨aux_sym_9857, -, h_step_22719⟩ := hP
  have hO : ringHomAlgHomDef_42 O := (hV F K).1 O
  have h_step_38711 : 𝓑.t ∈ O.1 := (h_step_22719 _ (.inl rfl)).1
  have h_step_6962 : ∀ l, 𝓑.ω l ∈ O.1 := fun l => (h_step_22719 _ (.inr (.inr (.inl ⟨l, rfl⟩)))).1
  have h_step_52063 : ∀ l, 𝓑.dual l ∈ O.1 := fun l => (h_step_22719 _ (.inr (.inr (.inr ⟨l, rfl⟩)))).1
  have h_step_16278 : ∀ a, 𝓑.s a ∈ O.1 := fun a => mul_mem (pow_mem h_step_38711 _) (h_step_52063 _)
  have h_step_11963 : ∀ a b, 𝓑.aux_decl_280 a b ∈ O.1 := fun a b =>
    sub_mem (mul_mem (h_step_16278 a) (aux_sym_9857 _ (h_step_16278 b))) (mul_mem (h_step_16278 b) (aux_sym_9857 _ (h_step_16278 a)))
  have h_step_228 := h_step_36524 F K 𝓑 P y g H hS O w
  have hN : (𝓑.m + 1) * ((𝓑.m + 1 + 1) * ((X + 1) * G^[3] g * 1)) * G^[3] g ≤ G' g := by
    refine le_trans ?_ h_step_27857
    have h5 : 2 ≤ X ^ 5 := le_trans (by norm_num) (Nat.pow_le_pow_left h_step_15383 5)
    calc (𝓑.m + 1) * ((𝓑.m + 1 + 1) * ((X + 1) * G^[3] g * 1)) * G^[3] g
        ≤ X * (X * ((2 * X) * X * 1)) * X := by gcongr; omega
      _ = 2 * X ^ 5 := by ring
      _ ≤ X ^ 5 * X ^ 5 := Nat.mul_le_mul_right _ h5
      _ = X ^ 10 := by ring
  have aux_sym_4200 : 1 + G^[3] g + G^[3] g ≤ G' g := by
    have h_step_256 : 3 * X ≤ X ^ 9 * X :=
      Nat.mul_le_mul_right _ (le_trans (by norm_num) (Nat.pow_le_pow_left h_step_15383 9))
    have e : X ^ 10 = X ^ 9 * X := by ring
    omega
  have hsplit : ∀ ν : ℝ, 1 ≤ ν → (∀ c ∈ S, w c ≤ ν) → ∃ gen : Option (Fin (𝓑.m + 1)) → K,
      (∀ i, 𝓑.D (gen i) ≠ 0 → gen i ∈ Ξ ∧ gen i + 1 ∈ Ξ) ∧ ∃ i, 𝓑.D (gen i) ≠ 0 ∧
      (∀ a, auxDef_4924 w ((𝓑.m + 1) * ((𝓑.m + 1 + 1) * ((X + 1) * G^[3] g * 1)) * G^[3] g)
        (aux_sym_42 O (𝓑.s a)) (ν ^ (1 + G^[3] g + G^[3] g) * w (aux_sym_42 O (𝓑.D (gen i) / gen i)))) ∧
      (ν = 1 → IsNonarchimedean w → ∃ u, (u = gen i ∨ u = gen i + 1) ∧ w (aux_sym_42 O u) = 1 ∧
        𝓑.D u = 𝓑.D (gen i) ∧ ∀ a b, w (aux_sym_42 O (𝓑.s a)) ≤ w (aux_sym_42 O (𝓑.D u)) ∧
          w (aux_sym_42 O (𝓑.aux_decl_280 a b)) ≤ w (aux_sym_42 O (𝓑.D u)) ^ 3) := by
    intro ν hν h_step_44530
    have h_step_12390 : (0 : ℝ) ≤ ν := zero_le_one.trans hν
    have h_step_7225 := h_step_24194 w ν h_step_12390 h_step_44530
    have h_step_33678 := h_step_228 ν hν (fun l l' a j => h_step_7225 _ (h_step_49029 l l' a) j) h_step_38711 h_step_6962
    have h_step_12780 : (1 : ℝ) ≤ ν ^ G^[3] g := one_le_pow₀ hν
    by_cases aux_sym_799 : w (aux_sym_42 O 𝓑.t) ≤ 1
    · have hDF : ∀ i, 𝓑.D (h_step_24157 i) = 𝓑.optionDef_123 i := by
        subst h_step_5033
        rintro (_ | l)
        · exact 𝓑.fld_969
        · rfl
      have hgen : ∀ i, h_step_24157 i ∈ O.1 ∧ 𝓑.D (h_step_24157 i) ∈ O.1 ∧
          auxDef_4924 w (G^[3] g) (aux_sym_42 O (h_step_24157 i)) (ν ^ G^[3] g) := by
        subst h_step_5033
        rintro (_ | l)
        · refine ⟨h_step_38711, ?_, aux_lem_32111 w aux_sym_799 aux_sym_7114 h_step_12780⟩
          change 𝓑.D 𝓑.t ∈ O.1
          rw [𝓑.fld_969]
          exact one_mem _
        · exact ⟨h_step_6962 l, aux_sym_9857 _ (h_step_6962 l), h_step_33678.1 aux_sym_799 l⟩
      obtain ⟨i, h_step_44711, h1, h2⟩ := aux_lem_27505 𝓑 hO w hν (n := X) h_step_38711 aux_sym_799 (one_mem _)
        (by rw [aux_lem_32152 hO]; exact one_ne_zero) 𝓑.ω (fun l => ⟨h_step_6962 l, h_step_33678.1 aux_sym_799 l⟩) h_step_24157
        𝓑.optionDef_123 hgen
        (fun i => ⟨hDF i ▸ (hgen i).2.1, by rw [aux_lem_32152 hO, map_one, one_mul, hDF]⟩)
        ⟨none, by rw [hDF]; change aux_sym_42 O 1 ≠ 0; rw [aux_lem_32152 hO]; exact one_ne_zero⟩
        (fun i hD => h_step_55859 _ (h_step_735 i hD).1) h_step_16278 h_step_11963
        (fun a => ⟨cF a, fun l i => ⟨((hcF a).1 l i).1, h_step_7225 _ (hQF a l i)⟩,
          by rw [one_mul]; exact (hcF a).2⟩)
        (fun a b => ⟨aux_sym_3954 a b, fun l i => ⟨((h_step_37944 a b).1 l i).1, h_step_7225 _ (hQW a b l i)⟩,
          by rw [one_pow, one_mul]; exact (h_step_37944 a b).2⟩)
      exact ⟨h_step_24157, h_step_735, i, h_step_44711, h1, h2⟩
    · have h_step_46994 : 1 < w (aux_sym_42 O 𝓑.t) := lt_of_not_ge aux_sym_799
      have htv : aux_sym_42 O 𝓑.t ≠ 0 := fun h => by rw [h, map_zero] at h_step_46994; linarith
      obtain ⟨h_step_54173, h_step_16990⟩ := aux_eq_lem_3603 hO h_step_38711 htv
      have hxw : w (aux_sym_42 O 𝓑.t⁻¹) ≤ 1 := by
        rw [h_step_16990, map_inv₀]
        exact inv_le_one_of_one_le₀ h_step_46994.le
      have h_step_32639 : ∀ l, 𝓑.ω l / 𝓑.t ^ 𝓑.d l ∈ O.1 := fun l => by
        rw [div_eq_mul_inv, ← inv_pow]
        exact mul_mem (h_step_6962 l) (pow_mem h_step_54173 _)
      have h_step_12262 : 𝓑.t ^ 2 * 𝓑.D 𝓑.t⁻¹ = algebraMap F K (-1) := by
        rw [Derivation.leibniz_inv, 𝓑.fld_969, smul_eq_mul, mul_one, map_neg, map_one, mul_neg,
          ← mul_pow, mul_inv_cancel₀ aux_sym_9449, one_pow]
      have h_step_37256 : aux_sym_42 O (𝓑.t ^ 2) * aux_sym_42 O (𝓑.D 𝓑.t⁻¹) = -1 := by
        rw [← aux_lem_10141 hO (pow_mem h_step_38711 2) (aux_sym_9857 _ h_step_54173), h_step_12262, aux_sym_1622 hO]
      have hgen : ∀ i, h_step_41385 i ∈ O.1 ∧ 𝓑.D (h_step_41385 i) ∈ O.1 ∧
          auxDef_4924 w (G^[3] g) (aux_sym_42 O (h_step_41385 i)) (ν ^ G^[3] g) := by
        subst h_step_53056
        rintro (_ | l)
        · exact ⟨h_step_54173, aux_sym_9857 _ h_step_54173, aux_lem_32111 w hxw aux_sym_7114 h_step_12780⟩
        · exact ⟨h_step_32639 l, aux_sym_9857 _ (h_step_32639 l), h_step_33678.2 h_step_46994.le l⟩
      have aux_sym_6589 : ∀ i, 𝓑.optionDef_23 i ∈ O.1 ∧
          w (aux_sym_42 O (𝓑.optionDef_23 i)) = w (aux_sym_42 O (𝓑.t ^ 2)) * w (aux_sym_42 O (𝓑.D (h_step_41385 i))) := by
        subst h_step_53056
        rintro (_ | l)
        · refine ⟨one_mem _, ?_⟩
          change w (aux_sym_42 O 1) = w (aux_sym_42 O (𝓑.t ^ 2)) * w (aux_sym_42 O (𝓑.D 𝓑.t⁻¹))
          rw [← map_mul, h_step_37256, aux_lem_32152 hO]
          simp
        · refine ⟨mul_mem (pow_mem h_step_38711 2) (aux_sym_9857 _ (h_step_32639 l)), ?_⟩
          change w (aux_sym_42 O (𝓑.t ^ 2 * 𝓑.D (𝓑.ω l / 𝓑.t ^ 𝓑.d l))) =
            w (aux_sym_42 O (𝓑.t ^ 2)) * w (aux_sym_42 O (𝓑.D (𝓑.ω l / 𝓑.t ^ 𝓑.d l)))
          rw [aux_lem_10141 hO (pow_mem h_step_38711 2) (aux_sym_9857 _ (h_step_32639 l)), map_mul]
      have hpos : ∃ i, aux_sym_42 O (𝓑.D (h_step_41385 i)) ≠ 0 := ⟨none, by
        subst h_step_53056
        change aux_sym_42 O (𝓑.D 𝓑.t⁻¹) ≠ 0
        intro h
        rw [h, mul_zero] at h_step_37256
        norm_num at h_step_37256⟩
      obtain ⟨i, h_step_44711, h1, h2⟩ := aux_lem_27505 𝓑 hO w hν (n := X) h_step_54173 hxw (pow_mem h_step_38711 2)
        (by rw [aux_lem_26912 hO h_step_38711]; exact pow_ne_zero _ htv) (fun l => 𝓑.ω l / 𝓑.t ^ 𝓑.d l)
        (fun l => ⟨h_step_32639 l, h_step_33678.2 h_step_46994.le l⟩) h_step_41385 𝓑.optionDef_23 hgen aux_sym_6589 hpos
        (fun i hD => h_step_55859 _ (h_step_39648 i hD).1) h_step_16278 h_step_11963
        (fun a => ⟨aux_sym_2016 a, fun l i => ⟨((h_step_51065 a).1 l i).1, h_step_7225 _ (h_step_38780 a l i)⟩, (h_step_51065 a).2⟩)
        (fun a b => ⟨h_step_42412 a b, fun l i => ⟨((h_step_47311 a b).1 l i).1, h_step_7225 _ (h_step_51031 a b l i)⟩,
          by rw [← pow_mul]; exact (h_step_47311 a b).2⟩)
      exact ⟨h_step_41385, h_step_39648, i, h_step_44711, h1, h2⟩
  refine ⟨fun ν hν h_step_44530 => ?_, fun hw hS1 => ?_⟩
  · obtain ⟨gen, hmem, i, h_step_44711, h1, -⟩ := hsplit ν hν h_step_44530
    refine ⟨gen i, (hmem i h_step_44711).1, fun a => aux_lem_25806 w (h1 a) hN ?_
      (mul_nonneg (pow_nonneg (zero_le_one.trans hν) _) (w.nonneg _))⟩
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hν aux_sym_4200) (w.nonneg _)
  · obtain ⟨gen, hmem, i, h_step_44711, -, h2⟩ := hsplit 1 le_rfl hS1
    obtain ⟨u, hu, hu1, -, hb⟩ := h2 rfl hw
    refine ⟨u, ?_, hu1, hb⟩
    rcases hu with rfl | rfl
    exacts [(hmem i h_step_44711).1, (hmem i h_step_44711).2]

end AuxNs3019.AuxNs6255
