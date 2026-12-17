module

public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly55
public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly64

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs5618

open MvPolynomial aux_sym_5167.V.aux_sym_7037 Fintype AuxNs2876.AuxNs523 AuxNs4832

public theorem aux_sym_2772 : AuxNs4832 := by
  intro hW G hG hT E s ρ n ι α β L _ _ _ _ _ _ w θ u Z hw hcard hX cone
  classical
  obtain ⟨⟨⟨h_step_32240, h_step_50180, -, -, h_step_20468, h_step_53547, -, -, -, -, -, -⟩, -⟩, -, -, -, -, -⟩ := id hT
  obtain ⟨c0, hc0⟩ := hW E.K L s ρ n ι α β w θ u Z hX cone
  let E' : AuxNs1828 := AuxNs1828.mk L (Option E.τ) (fun o => o.elim Z fun i => algebraMap E.K L (E.y i))
    (AuxNs5803.aux_lem_23211 E L Z hX).1
  set lt : Option ι → L := AuxNs5803.aux_sym_2772 Z w with hlt
  set d := cone.F.natDegree with hd
  have hs : 2 ≤ s := by have := cone.size.1; have := cone.ne_zero.1; have := cone.ne_zero.2.1; omega
  have hds : d ≤ s := cone.size.2.1.1
  have hns : n ≤ s := by have := cone.size.1; omega
  have h_step_22058 : (s + 2) ^ (s + 2) ≤ G s := hG.2 s
  have h_step_33812 : (s + 2) ^ 3 ≤ (s + 2) ^ (s + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h_step_32201 : (s + 2) ^ 3 = s * (s * s) + 6 * (s * s) + 12 * s + 8 := by ring
  have h0 : aux_sym_9536 s E'.y 0 := by
    refine ⟨X none, fun h => ?_, aux_lem_27466 (by omega) (mvpoly_lem_226 none), by simp⟩
    have h1 := congrArg (MvPolynomial.eval fun _ => (1 : ℤ)) h
    simp at h1
  have hy1 : ∀ i, aux_sym_9536 (G s) E'.y (E'.y i) := (h_step_32240 E' s 0 0 h0 h0).2.2.2.2.1
  have h_step_55390 : ∀ o, aux_sym_9536 (G s) E'.y (lt o) := by
    rintro (_ | l)
    · exact hy1 none
    · exact aux_lem_3156 (hG.aux_sym_117 s).le (alg_hom_lem_136 Z (hw.2.2 l))
  have aux_sym_4336 : ∀ j, aux_sym_9536 (G (G s)) E'.y (auxDef_10969 cone j) := by
    intro j
    have h_step_19072 : ∀ q, aux_sym_388 (ρ + 3) (aux_sym_3969 ρ θ u
        (X : Option ι → MvPolynomial (Option ι) ℤ) q) := fun q => by
      simp only [aux_sym_3969]
      exact aux_lem_27466 (by omega)
        (aux_lem_8754 (aux_lem_8754 (aux_lem_8754 (mvpoly_lem_226 _) (mvpoly_lem_226 _)) (aux_lem_9332 (mvpoly_lem_226 _) ρ))
          (mvpoly_lem_226 _))
    have h_step_12338 : ∀ q, aux_sym_388 (s + (ρ + 3)) (C (cone.ℓ j q) * aux_sym_3969 ρ θ u
        (X : Option ι → MvPolynomial (Option ι) ℤ) q) := fun q =>
      aux_lem_8754 (mvpoly_lem_66 _ (by have := cone.size.2.2.1 j q; have := @Nat.lt_two_pow_self s; omega)) (h_step_19072 q)
    have hsum := ((aux_lem_31905 (Option ι) (β × α × α) (s + (ρ + 3)) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1
      Finset.univ _ fun q _ => h_step_12338 q).1
    refine (h_step_50180 E' (G s) (Option ι)).1 lt _ h_step_55390 ⟨_, 1, aux_lem_27466 ?_ hsum, ?_, by simp, ?_⟩
    · rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod]
      have hc3 : Fintype.card β * (Fintype.card α * Fintype.card α) ≤ s * (s * s) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
      nlinarith [hc3, h_step_33812, h_step_32201, h_step_22058]
    · simpa using mvpoly_lem_66 (σ := Option ι) (g := G s) 1 (by simp [Nat.one_le_two_pow])
    · simp [auxDef_10969, AuxNs5803.aux_sym_4531, aux_sym_3969, hlt]
  have hden : aeval lt (rename some cone.den) = algebraMap E.K L (aeval w cone.den) := by
    rw [aeval_rename, show lt ∘ some = algebraMap E.K L ∘ w from rfl, aeval_algebraMap_apply]
  have aux_sym_5406 : ∀ i ≤ s, aux_sym_9536 (G (G s)) E'.y (cone.y ^ i) := by
    intro i hi
    have his : i * s ≤ G s := by
      have : i * s ≤ s * s := Nat.mul_le_mul_right s hi
      nlinarith [h_step_33812, h_step_32201, h_step_22058]
    refine (h_step_50180 E' (G s) (Option ι)).1 lt _ h_step_55390 ⟨cone.Y ^ i, (rename some cone.den) ^ i,
      aux_lem_27466 his (aux_lem_9332 cone.size.2.2.2.1 i), aux_lem_27466 his (aux_lem_9332
        ((aux_lem_31905 ι (Option ι) s s cone.den cone.den).2.2.2.2.2.2.2.2.2.1 cone.size.2.2.2.2 some) i), ?_, ?_⟩
    · rw [map_pow, hden]
      exact pow_ne_zero _ ((map_ne_zero _).2 cone.ne_zero.2.2)
    · rw [map_pow, map_pow, hden, ← mul_pow, cone.aux_sym_2013.1]
  set g2 := G (G s) with hg2
  have aux_sym_4074 : s + 2 ≤ g2 := hG.aux_le_lem_9459 2 s
  have hτ : Fintype.card E'.τ ≤ g2 := by
    change Fintype.card (Option E.τ) ≤ g2
    rw [Fintype.card_option]
    have := hw.1
    omega
  have hFc : E'.AuxStruct302 g2 (auxDef_10969 cone) := ⟨hτ, by rw [Fintype.card_fin]; omega, aux_sym_4336⟩
  have h_step_9177 : E'.AuxStruct302 g2 (fun i : Fin d => cone.y ^ (i : ℕ)) :=
    ⟨hτ, by rw [Fintype.card_fin]; omega, fun i => aux_sym_5406 i (by have := i.2; omega)⟩
  have h_step_28085 : ∀ o, aux_sym_9536 g2 E'.y (lt o) := fun o => aux_lem_3156 (hG.aux_sym_117 _).le (h_step_55390 o)
  obtain ⟨F', h_step_5346, h_step_38775, h_step_3157⟩ := poly_aeval_eq_zero_lem_7 cone
  have hmem : ∀ o, lt o ∈ Submodule.span (gen (auxDef_10969 cone)) (Set.range fun i : Fin d => cone.y ^ (i : ℕ)) :=
    fun o => submodule_mem_of_intermediate_field_lem _ h_step_5346 h_step_38775 h_step_3157 (cone.aux_sym_2013.2 o)
  choose a ha hx using fun o =>
    h_step_53547 E' g2 (Fin (n + 2)) (Fin d) (auxDef_10969 cone) _ (lt o) hFc h_step_9177 (h_step_28085 o) (hmem o)
  have h_step_2723 : E'.AuxStruct302 (G g2) (auxDef_10969 cone) := ⟨hFc.1.trans (hG.aux_sym_117 _).le, hFc.2.1.trans (hG.aux_sym_117 _).le,
    fun j => aux_lem_3156 (hG.aux_sym_117 _).le (hFc.2.2 j)⟩
  choose p q hp hq aux_sym_2439 hpq using fun o j =>
    h_step_20468 E' (G g2) (Fin (n + 2)) (auxDef_10969 cone) (a o j) h_step_2723 (ha o j).2 (ha o j).1
  obtain ⟨D₀, h_step_18154, h_step_51649, h_step_26444, h_step_19176, aux_sym_8526⟩ := aux_lem_6477 (auxDef_10969 cone) cone.y lt a p q hp hq aux_sym_2439 hpq hx
  have hN : Fintype.card (Option ι) * d + 1 ≤ G^[4] s := by
    have h1 : Fintype.card (Option ι) * d + 1 ≤ G s := by
      rw [Fintype.card_option]
      have := hw.2.1
      have : (Fintype.card ι + 1) * d ≤ (s + 1) * s := Nat.mul_le_mul (by omega) hds
      nlinarith [h_step_33812, h_step_32201, h_step_22058]
    exact h1.trans (hG.aux_sym_3857 (i := 1) (by norm_num) le_rfl)
  have h_step_28395 : G (G g2) = G^[4] s := rfl
  have h_step_34892 : (Fintype.card (Option ι) * d + 1) * G (G g2) + d ≤ G^[2000] s := by
    rw [h_step_28395]
    exact hG.up (hG.aux_sym_266 (hG.up (hG.aux_sym_351 hN le_rfl) (by norm_num : 5 ≤ 6))
      (hds.trans (hG.aux_sym_582 6 s))) (by norm_num)
  set m := D₀.totalDegree with hm
  have h_step_31870 : homogeneousComponent m D₀ ≠ 0 := mvpoly_ne_zero_lem_11 h_step_19176
  have h_step_39816 : (homogeneousComponent m D₀).IsHomogeneous m := homogeneousComponent_isHomogeneous m D₀
  have h_step_21322 : (homogeneousComponent m D₀).totalDegree = m := h_step_39816.totalDegree h_step_31870
  set κ : Fin (n + 2) → E.K := fun j => AuxNs5803.aux_sym_4531 cone.ℓ ρ θ u (fun o : Option ι => o.elim 1 w) j
    with hκ
  have aux_sym_8343 : auxDef_10969 cone = fun j => Z * algebraMap E.K L (κ j) := funext (alg_hom_option_eq_lem cone)
  refine ⟨homogeneousComponent m D₀, fun o => aux_decl_374 cone.wt (m + o.elim 1 fun _ => 0) (h_step_18154 o),
    aux_lem_27466 h_step_34892 (of_mvpoly_lem_212 h_step_51649 m), fun o => ?_, h_step_31870, by rw [h_step_21322]; exact h_step_39816,
    fun o i => ?_, fun o => ?_⟩
  · have h1 := of_mvpoly_poly_lem_49 (wt := cone.wt) (j := m + o.elim 1 fun _ => 0) (h_step_26444 o)
    exact ⟨h1.1.trans h_step_34892, fun k => aux_lem_27466 h_step_34892 (h1.2 k)⟩
  · rw [coeff_le_of_mvpoly_poly_lem_4]
    split_ifs with hi
    · right
      exact ⟨_, by rw [h_step_21322, mul_comm i, Nat.sub_add_cancel hi], homogeneousComponent_isHomogeneous _ _⟩
    · left; rfl
  · have aux_sym_6910 : lt o = Z ^ (o.elim 1 fun _ => 0) * algebraMap E.K L (o.elim 1 w) := by
      cases o <;> simp [hlt, AuxNs5803.aux_sym_2772]
    have h1 := aux_sym_8526 o
    rw [aux_sym_8343, hc0, aux_sym_6910] at h1
    have h2 := alg_hom_aeval_of_mvpoly_lem_4 hX κ c0 (o.elim 1 w) cone.wt (o.elim 1 fun _ => 0) m D₀ (h_step_18154 o) h1
    rw [aux_sym_636, aux_sym_8343, hc0, aux_sym_6910]
    exact h2

end aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs5618
