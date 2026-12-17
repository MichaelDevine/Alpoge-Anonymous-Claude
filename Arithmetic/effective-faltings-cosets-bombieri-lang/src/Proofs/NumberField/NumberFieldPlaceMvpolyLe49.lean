module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyEq40
public import Proofs.MvPolynomial.MvpolyAlgHomFinset13
public import Proofs.General.AuxLeLemmas63
public import Proofs.NumberField.NumberFieldMvpolyPolyLe22
public import Proofs.MvPolynomial.MvpolyAlgHomFinset6
public import Proofs.NumberField.NumberFieldPlaceValuationNeZero

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs6300
open NumberField Height Module MvPolynomial AuxNs4389 aux_sym_5167.V.aux_sym_7037

theorem aux_decl_119 {g r e n g₂ Gg AuxStruct77 A B d : ℕ} (hr : r + 1 ≤ g) (h1 : (g + 1) * (g + 1) ≤ g₂ + 1)
    (h2 : (g + 2) * n ≤ A) (h3 : (g + 1) * (n * Gg * d + AuxStruct77) ≤ B) {hz hs aux_sym_10091 L aux_sym_5344 h_step_34083 h_step_29011 aux_sym_8567 : ℝ}
    (h_step_18726 : 0 ≤ hz) (hbc : 0 ≤ aux_sym_10091) (hL : 1 ≤ L) (h_step_7003 : aux_sym_5344 ≤ d * Gg) (h_step_38918 : 0 ≤ aux_sym_5344) (h_step_53037 : h_step_34083 ≤ aux_sym_10091)
    (h_step_30614 : h_step_29011 ≤ n * h_step_34083 + (1 / (g₂ + 1 : ℝ) * hz + n * (aux_sym_10091 + aux_sym_5344) + AuxStruct77 * L))
    (hS : aux_sym_8567 ≤ (r + 1) * (1 / (g₂ + 1 : ℝ) * hz + n * (aux_sym_10091 + aux_sym_5344) + AuxStruct77 * L))
    (hsplit : e * hz - hs ≤ h_step_29011 + aux_sym_8567) :
    (e - 1 / (g + 1) : ℝ) * hz ≤ hs + A * aux_sym_10091 + B * L := by
  have hg1 : (0 : ℝ) < g + 1 := by positivity
  have hg2 : (0 : ℝ) < g₂ + 1 := by positivity
  have hR : (r : ℝ) + 2 ≤ g + 1 := by exact_mod_cast (by omega : r + 2 ≤ g + 1)
  have h_step_48525 : ((g : ℝ) + 1) * (g + 1) ≤ g₂ + 1 := by exact_mod_cast h1
  have h2' : ((g : ℝ) + 2) * n ≤ A := by exact_mod_cast h2
  have h_step_54981 : ((g : ℝ) + 1) * (n * Gg * d + AuxStruct77) ≤ B := by exact_mod_cast h3
  have h_step_14704 : (0 : ℝ) ≤ L := by linarith
  have aux_sym_1930 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have h_step_47073 : 0 ≤ 1 / (g₂ + 1 : ℝ) * hz + n * (aux_sym_10091 + aux_sym_5344) + AuxStruct77 * L :=
    add_nonneg (add_nonneg (mul_nonneg (by positivity) h_step_18726) (mul_nonneg aux_sym_1930 (add_nonneg hbc h_step_38918)))
      (mul_nonneg (Nat.cast_nonneg _) h_step_14704)
  have f2 : (n : ℝ) * h_step_34083 ≤ n * aux_sym_10091 := mul_le_mul_of_nonneg_left h_step_53037 aux_sym_1930
  have aux_sym_2616 : (r + 2 : ℝ) * (1 / (g₂ + 1 : ℝ) * hz + n * (aux_sym_10091 + aux_sym_5344) + AuxStruct77 * L) ≤
      (g + 1) * (1 / (g₂ + 1 : ℝ) * hz + n * (aux_sym_10091 + aux_sym_5344) + AuxStruct77 * L) := mul_le_mul_of_nonneg_right hR h_step_47073
  have aux_sym_3991 : ((g : ℝ) + 1) / (g₂ + 1) * hz ≤ 1 / (g + 1) * hz := by
    refine mul_le_mul_of_nonneg_right ?_ h_step_18726
    rw [div_le_div_iff₀ hg2 hg1]
    linarith
  have aux_sym_2362 : ((g : ℝ) + 2) * n * aux_sym_10091 ≤ A * aux_sym_10091 := mul_le_mul_of_nonneg_right h2' hbc
  have aux_sym_3657 : aux_sym_5344 ≤ d * Gg * L := h_step_7003.trans (le_mul_of_one_le_right (by positivity) hL)
  have h_step_53102 : ((g : ℝ) + 1) * n * aux_sym_5344 ≤ (g + 1) * n * (d * Gg * L) :=
    mul_le_mul_of_nonneg_left aux_sym_3657 (mul_nonneg hg1.le aux_sym_1930)
  have h_step_23586 : ((g : ℝ) + 1) * (n * Gg * d + AuxStruct77) * L ≤ B * L := mul_le_mul_of_nonneg_right h_step_54981 h_step_14704
  have e1 : (e - 1 / (g + 1) : ℝ) * hz = e * hz - 1 / (g + 1) * hz := by ring
  have e2 : (g + 1 : ℝ) * (1 / (g₂ + 1 : ℝ) * hz + n * (aux_sym_10091 + aux_sym_5344) + AuxStruct77 * L) =
      (g + 1) / (g₂ + 1) * hz + (g + 1) * n * aux_sym_10091 + (g + 1) * n * aux_sym_5344 + (g + 1) * AuxStruct77 * L := by ring
  have aux_sym_7858 : (r + 2 : ℝ) * (1 / (g₂ + 1 : ℝ) * hz + n * (aux_sym_10091 + aux_sym_5344) + AuxStruct77 * L) =
      (1 / (g₂ + 1 : ℝ) * hz + n * (aux_sym_10091 + aux_sym_5344) + AuxStruct77 * L) + (r + 1) * (1 / (g₂ + 1 : ℝ) * hz + n * (aux_sym_10091 + aux_sym_5344) + AuxStruct77 * L) := by
    ring
  have aux_sym_755 : ((g : ℝ) + 2) * n * aux_sym_10091 = n * aux_sym_10091 + (g + 1) * n * aux_sym_10091 := by ring
  have aux_sym_6595 : ((g : ℝ) + 1) * n * (d * Gg * L) + (g + 1) * AuxStruct77 * L = (g + 1) * (n * Gg * d + AuxStruct77) * L := by ring
  rw [e1]
  linarith

theorem aux_lem_11709 {G G' : ℕ → ℕ} (aux_sym_5952 : AuxNs156 1 G G') (hT : AuxNs210 G) (h_step_5478 : mvpolyAevalDef_94 G)
    (h_step_32314 : numberFieldMvpolyFinsetDef_4 G) (h_step_5189 : numberFieldPlaceMvpolyDef_8 G) (h_step_36565 : intermediateFieldNumberFieldPlaceDef_9 G)
    (h_step_16236 : numberFieldMvpolyFinrankDef_33 G (auxDef_4561 G)) : numberFieldMvpolyFinrankDef_31 G' (auxDef_4561 G') := by
  intro g k _ _ θ r ι _ ρ hρ ω AuxStruct114 aux_sym_2720 aux_sym_446 h_step_15124 K _ _ o ξ hg h_step_12015 ι' _ σ e hσ hcard h_step_34880 h_step_49337 hno
  classical
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have h_step_48755 : aux_sym_8606 G := aux_sym_5952.1
  have hlt : ∀ b, b < G b := (aux_lem_6251 G h_step_48755).1
  obtain ⟨hb1, hb2, h_step_52102, -, h_step_53896, h_step_30172, h_step_34718, h_step_2926, h_step_30001, h_step_28541, -, -⟩ := aux_sym_5639 aux_sym_5952 g 0
  have h_step_47391 : r + 1 ≤ g := h_step_15124.2.2.2.1
  have h_step_21252 : Fintype.card ι ≤ g := h_step_15124.2.2.1
  have h_step_52872 : ξ o = 1 := hg.1.2.1
  have aux_sym_755 : G (G^[3] g) = G^[4] g := (Function.iterate_succ_apply' G 3 g).symm
  have aux_sym_6595 : G (G^[4] g) = G^[5] g := (Function.iterate_succ_apply' G 4 g).symm
  have h_step_33036 : G (G^[6] g) = G^[7] g := (Function.iterate_succ_apply' G 6 g).symm
  have aux_sym_10718 : g + 1 ≤ G^[4] g := h_step_53896
  have aux_sym_8244 : g ≤ G^[3] g := hb1.trans hb2
  have aux_sym_4651 : G^[6] g ≤ G' g := by
    have := hlt (G^[6] g)
    rw [h_step_33036] at this
    exact this.le.trans ((Nat.le_mul_of_pos_left _ (by omega)).trans h_step_28541)
  obtain ⟨Φ, T, hΦ₁⟩ := h_step_32314 g k θ r ι ρ hρ ω AuxStruct114 aux_sym_2720 aux_sym_446 h_step_15124 K o ξ hg
  have hΦ : Φ.AuxNs3915 (G^[3] g) (fun _ : Unit => θ) ∅ T := aux_lem_24726 hΦ₁ hb2
  set y := finsetDef_443 (fun _ : Unit => θ) ∅ ξ T with hy
  choose σ' h_step_25372 hσ' using h_step_34880
  have h_step_11270 : ∀ i, mvpolyAevalDef_56 (G^[3] g) (fun _ : Unit => θ) (σ i) := fun i => by
    obtain ⟨p, hp, he⟩ := of_mvpoly_lem_241 ⟨σ' i, h_step_25372 i, hσ' i⟩
    exact ⟨p, aux_sym_6714 aux_sym_8244 hp, he⟩
  obtain ⟨i₀, hi₀⟩ := AuxNs3691.aeval_ne_zero_lem_5 ω hno h_step_52872
  have he : e ≤ g := by
    have aux_sym_8036 : σ i₀ ≠ 0 := fun h0 => hi₀ (by rw [h0, map_zero])
    rw [← (hσ i₀).totalDegree aux_sym_8036, ← hσ' i₀]
    exact (mvpoly_le_lem_112 θ _).trans (h_step_25372 i₀).1
  have h_step_55692 : Fintype.card (↥(∅ : Finset Unit) ⊕ ↥T) ≤ G^[4] g := by
    have : T.card ≤ r + 1 := (Finset.card_le_univ T).trans (by simp)
    simp only [Fintype.card_sum, Finset.coe_sort_coe, Fintype.card_coe, Finset.card_empty, zero_add]
    omega
  obtain ⟨h, hh, aux_sym_8602, aux_sym_2202⟩ := aux_lem_593 h_step_5478 h_step_15124.1 hg.2.1 y hΦ.2.2.2.2.1 (G^[4] g) h_step_55692 (by omega)
    (aux_sym_10705 (by omega) (alg_hom_of_mvpoly_aeval_lem h_step_15124.2.1 y))
    (fun l => aux_sym_10705 h_step_52102 (hΦ.2.2.2.2.2.2 l).1)
  obtain ⟨H, m, h_step_53716, h_step_13588, h_step_10615⟩ := mvpoly_option_eq_lem_5 o h hh
  rw [aux_sym_6595] at h_step_53716
  set q' : MvPolynomial (Option (Fin (r + 1))) ℤ := X (some o) * H with hq'
  have h_step_52518 : aux_sym_388 (G^[6] g) q' :=
    aux_sym_6714 h_step_34718 (aux_lem_8754 (mvpoly_lem_226 (some o)) h_step_53716)
  set q : MvPolynomial (Fin (r + 1)) k := aux_sym_9076 θ q' with h_step_4024
  have h_step_12378 : q = X o * aux_sym_9076 θ H := by
    simp only [h_step_4024, hq', aux_sym_9076, map_mul, aeval_X, Option.elim]
  have hqhom : q.IsHomogeneous (1 + m) := by
    rw [h_step_12378]
    exact (isHomogeneous_X k o).mul (h_step_13588 k θ)
  have h_step_22643 : aeval ξ q ≠ 0 := by
    rw [h_step_12378, map_mul, aeval_X, h_step_52872, one_mul, aeval_of_mvpoly_lem_96, h_step_10615 K _ ξ h_step_52872]
    exact aux_sym_8602
  have hcos := h_step_16236 (G^[6] g) k θ r ι Unit ρ hρ ω AuxStruct114 aux_sym_2720 aux_sym_446 (aux_sym_7476 h_step_15124 (by omega)) (fun _ => q)
    (fun _ => ⟨_, hqhom⟩) (by simp only [Fintype.card_unit]; omega) (fun _ => ⟨q', h_step_52518, rfl⟩)
  refine ⟨q, 1 + m, ⟨q', aux_sym_6714 aux_sym_4651 h_step_52518, rfl⟩, hqhom, h_step_22643, ?_⟩
  intro F E _ _ _ _ _ _ _ _ z P hP
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h_step_1537, h_step_50757⟩ := aux_sym_5639 aux_sym_5952 g (finrank ℚ F)
  have hbc := ω.le_of_number_field_lem_72 z
  have hL := AuxNs3590.log_le_lem_414 F
  have h_step_46627 := logHeight_nonneg z
  have h_step_11618 := logHeight_nonneg fun i => aeval z (σ i)
  by_cases hqz : aeval z q = 0
  · have hon : P.aux_sym_7508 fun _ : Unit => q := (AuxNs3590.AuxStruct13.AuxNs346.aux_sym_7477 (fun _ => ⟨_, hqhom⟩) hP).2 fun _ =>
      (aeval_algebraMap_eq_zero_iff_of_injective (B := E) (h := (algebraMap F E).injective)).2 hqz
    rcases hcos F E z P hP hon with h' | h'
    · exact Or.inl h'
    · right
      unfold auxDef_4561 at h' ⊢
      rw [h_step_33036] at h'
      have aux_sym_5336 : (e : ℝ) * logHeight z ≤ (g : ℝ) * (G^[7] g * ω.aux_sym_2182 z +
          G (G^[6] g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)) :=
        mul_le_mul (by exact_mod_cast he) h' h_step_46627 (Nat.cast_nonneg _)
      have c1 : ((g * G^[7] g : ℕ) : ℝ) ≤ G' g := by exact_mod_cast h_step_28541
      have c2 : ((g * G (G^[6] g + finrank ℚ F) : ℕ) : ℝ) ≤ G' (g + finrank ℚ F) := by exact_mod_cast h_step_50757
      push_cast at c1 c2
      have aux_sym_5555 : (g : ℝ) * (G^[7] g * ω.aux_sym_2182 z + G (G^[6] g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|))
          ≤ G' g * ω.aux_sym_2182 z + G' (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
        rw [mul_add, ← mul_assoc, ← mul_assoc]
        exact add_le_add (mul_le_mul_of_nonneg_right c1 hbc) (mul_le_mul_of_nonneg_right c2 (by linarith))
      have aux_sym_3657 : 0 ≤ 1 / (g + 1 : ℝ) * logHeight z := mul_nonneg (by positivity) h_step_46627
      nlinarith
  · right
    have h_step_49849 : z o ≠ 0 := fun h0 => hqz (by rw [h_step_12378]; simp only [map_mul, aeval_X, h0, zero_mul])
    have hzρ : ∀ i, aeval z (ρ i) = 0 := fun i =>
      (aeval_algebraMap_eq_zero_iff_of_injective (B := E) (h := (algebraMap F E).injective)).1
        (AuxNs3590.AuxStruct13.AuxNs346.aeval_lem_2 hρ hP i)
    obtain ⟨x, hx⟩ : ∃ x : Fin (r + 1) → F, x = fun l => z l / z o := ⟨_, rfl⟩
    have hxs : x = (z o)⁻¹ • z := by
      rw [hx]
      funext l
      simp [div_eq_inv_mul]
    have hxo : x o = 1 := by rw [hx]; exact div_self h_step_49849
    have hspec : ∀ p : MvPolynomial (Fin (r + 1)) k, aeval ξ p = 0 → aeval x p = 0 := by
      rw [hx]
      exact AuxNs3691.aeval_eq_zero_of_mvpoly_lem_15 ω hρ hg z hzρ h_step_49849
    have hxq : aeval x q ≠ 0 := by
      rw [hxs, AuxNs3691.aeval_eq_of_mvpoly_lem_114 hqhom]
      exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero h_step_49849)) hqz
    have hxh : aeval (fun v : Option (Fin (r + 1)) => v.elim (algebraMap k F θ) x) h ≠ 0 := by
      rw [← h_step_10615 F _ x hxo, ← aeval_of_mvpoly_lem_96]
      intro h0
      exact hxq (by rw [h_step_12378, map_mul, h0, mul_zero])
    obtain ⟨aux_sym_9791, hD, h_step_11845, h_step_2303⟩ := aux_sym_2202 F x hspec hxh
    have hD' : auxDef_6647 (G (G^[3] g)) y aux_sym_9791 := by rw [aux_sym_755]; exact hD
    have hmem : ∀ a, aux_sym_9536 (G^[4] g) y a → a ∈ aux_sym_9791.A := fun a ha => (hD a ha).1
    have h_step_11789 : algebraMap k K θ ∈ aux_sym_9791.A := hmem _ (aux_sym_10705 (by omega) (alg_hom_of_mvpoly_aeval_lem h_step_15124.2.1 y))
    have h_step_50307 : ∀ l, ξ l ∈ aux_sym_9791.A := fun l => hmem _ (aux_sym_10705 h_step_52102 (hΦ.2.2.2.2.2.2 l).1)
    have h_step_33003 : ∀ i, aux_sym_9791.val (aeval ξ (σ i)) = aeval x (σ i) := fun i => by
      rw [← hσ' i, (aeval_eq_of_mvpoly_alg_hom_lem_13 aux_sym_9791 h_step_11789 h_step_11845 ξ h_step_50307 (σ' i)).2]
      exact congrArg (fun f => aeval f (aux_sym_9076 θ (σ' i))) (funext h_step_2303)
    have hsize : ∀ b, ξ b ≠ 0 → ∀ p, mvpolyAevalDef_56 g (fun _ : Unit => θ) p →
        aux_sym_9536 (G^[3] g) y (aeval (fun l => ξ l / ξ b) p) := fun b hb p hp =>
      AuxNs4442.aeval_of_mvpoly_lem_77 hT h_step_48755 hΦ₁ hb (of_mvpoly_lem_288 hb1 hp)
    have h_step_25704 : aeval x (σ i₀) ≠ 0 := by
      have hs := hsize o (by rw [h_step_52872]; exact one_ne_zero) _ (of_mvpoly_lem_241 ⟨σ' i₀, h_step_25372 i₀, hσ' i₀⟩)
      have h_step_26704 : (fun l => ξ l / ξ o) = ξ := funext fun l => by rw [h_step_52872, div_one]
      rw [h_step_26704] at hs
      rw [← h_step_33003]
      exact (hD _ (aux_sym_10705 h_step_52102 hs)).2 hi₀
    have h_step_206 : ∀ b, x b ≠ 0 → ξ b ≠ 0 ∧ ∀ l, ξ l / ξ b ∈ aux_sym_9791.A ∧ aux_sym_9791.val (ξ l / ξ b) = x l / x b := by
      intro b hxb
      have h_step_29888 : ξ b ≠ 0 := fun h0 => hxb (by simpa using hspec (X b) (by simpa using h0))
      refine ⟨h_step_29888, fun l => ?_⟩
      have hA : ξ l / ξ b ∈ aux_sym_9791.A := hmem _ (by rw [← aux_sym_755]; exact AuxNs4442.aux_lem_2721 hT hΦ h_step_29888 l)
      refine ⟨hA, ?_⟩
      have hm := AuxNs3691.aux_lem_585 aux_sym_9791 hA (h_step_50307 b)
      rw [div_mul_cancel₀ _ h_step_29888, h_step_2303, h_step_2303] at hm
      rw [eq_div_iff hxb]
      exact hm.symm
    have h_step_2118 : ∀ b, x b ≠ 0 → ∀ i, aux_sym_9791.val (aeval (fun l => ξ l / ξ b) (σ i)) =
        aeval (fun l => x l / x b) (σ i) := fun b hxb i => by
      obtain ⟨-, hc⟩ := h_step_206 b hxb
      rw [← hσ' i, (aeval_eq_of_mvpoly_alg_hom_lem_13 aux_sym_9791 h_step_11789 h_step_11845 _ (fun l => (hc l).1) (σ' i)).2]
      exact congrArg (fun f => aeval f (aux_sym_9076 θ (σ' i))) (funext fun l => (hc l).2)
    obtain ⟨T₀, S, aux_sym_4323, hT₀, hS, hsplit⟩ := AuxNs3691.aux_lem_15662 ω σ hσ x hxo i₀ h_step_25704
    have h_step_30614 := h_step_5189 (G^[3] g) Unit k (fun _ => θ) r ι ρ hρ ω K o ξ Φ ∅ T hΦ h_step_12015 ι' σ e hσ (hcard.trans aux_sym_8244) h_step_11270
      hno F aux_sym_9791 hD' T₀
    have hhx : logHeight x = logHeight z := by
      rw [hxs]
      exact logHeight_smul_eq_logHeight z (inv_ne_zero h_step_49849)
    have h_step_11653 : logHeight (fun i => aeval x (σ i)) = logHeight (fun i => aeval z (σ i)) := by
      have : (fun i => aeval x (σ i)) = ((z o)⁻¹ ^ e) • fun i => aeval z (σ i) := by
        funext i
        rw [hxs, AuxNs3691.aeval_eq_of_mvpoly_lem_114 (hσ i)]
        rfl
      rw [this]
      exact logHeight_smul_eq_logHeight _ (pow_ne_zero _ (inv_ne_zero h_step_49849))
    have h_step_26270 : ω.aux_sym_2182 x = ω.aux_sym_2182 z := by
      rw [hxs]
      exact AuxNs3691.eq_of_number_field_lem_22 ω z (inv_ne_zero h_step_49849)
    have h_step_9040 : ∑ w ∈ T₀, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) ≤ ω.aux_sym_2182 z := by
      have h := AuxNs5524.place_ideal_le_of_number_field_lem_5 ω x o hxo hg.1.1 (· ∈ T₀) hT₀
      have e1 : (∑ᶠ w : FinitePlace F, if w ∈ T₀ then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) =
          ∑ w ∈ T₀, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := by
        rw [finsum_eq_sum_of_support_subset _ (s := T₀) ?_]
        · exact Finset.sum_congr rfl fun w hw => if_pos hw
        · intro w hw
          by_contra h'
          exact (Function.mem_support.1 hw) (if_neg h')
      rw [← h_step_26270]
      exact e1.symm.le.trans (by convert h)
    simp only [sumDef_4, AuxNs3590.numberFieldMvpolyFinrankDef_63, h_step_2303, h_step_33003, h_step_11845, aux_sym_755, Fintype.sum_unique] at h_step_30614
    rw [hhx, h_step_26270] at h_step_30614
    rw [hhx, h_step_11653] at hsplit
    set AuxStruct50 : Finset (Fin (r + 1)) := Finset.univ.filter fun b => ω.Λ b = ∅ ∧ x b ≠ 0 with hBs
    have h_step_30259 : ∀ w ∈ S, aux_sym_4323 w ∈ AuxStruct50 := fun w hw => by
      obtain ⟨h1, h2, -⟩ := hS w hw
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h1, h2⟩
    set aux_sym_3121 : ℝ := ω.numberFieldMvpolyFinrankDef_63 G (G^[3] g) (fun _ : Unit => aux_sym_9791.val (algebraMap k K θ)) fun l => aux_sym_9791.val (ξ l) with h_step_25955
    have hint : ∀ b ∈ AuxStruct50, ∑ w ∈ S.filter (fun w => aux_sym_4323 w = b),
        -Real.log (⨆ i, w (aeval (fun l => x l / x (aux_sym_4323 w)) (σ i))) ≤ aux_sym_3121 := by
      intro b hb
      obtain ⟨hΛ, hxb⟩ := (Finset.mem_filter.1 hb).2
      obtain ⟨h_step_29888, hc⟩ := h_step_206 b hxb
      have hI := h_step_36565 (G^[3] g) Unit k (fun _ => θ) r ι ρ hρ ω K o ξ Φ ∅ T hΦ b hΛ h_step_29888 ι' σ (hcard.trans aux_sym_8244)
        (fun i => hsize b h_step_29888 _ (of_mvpoly_lem_241 ⟨σ' i, h_step_25372 i, hσ' i⟩))
        (AuxNs3691.intermediate_field_le_of_mvpoly_aeval_lem ω hρ hg.1 Φ h_step_49337 hΛ h_step_29888) F aux_sym_9791 hD' (S.filter fun w => aux_sym_4323 w = b)
        (fun w hw l => by
          obtain ⟨h_step_53232, h_step_19795⟩ := Finset.mem_filter.1 hw
          rw [(hc l).2, ← h_step_19795]
          exact (hS w h_step_53232).2.2.1 l)
      refine le_of_eq_of_le (Finset.sum_congr rfl fun w hw => ?_) hI
      rw [(Finset.mem_filter.1 hw).2]
      simp only [h_step_2118 b hxb]
    have h_step_53826 : ∑ w ∈ S, -Real.log (⨆ i, w (aeval (fun l => x l / x (aux_sym_4323 w)) (σ i))) ≤ (r + 1) * aux_sym_3121 := by
      rw [← Finset.sum_fiberwise_of_maps_to h_step_30259]
      refine (Finset.sum_le_sum hint).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      have h_step_47073 : 0 ≤ aux_sym_3121 := by
        have a1 := logHeight_nonneg (fun l => aux_sym_9791.val (ξ l))
        have a2 := ω.le_of_number_field_lem_72 (fun l => aux_sym_9791.val (ξ l))
        have a3 : 0 ≤ ∑ _j : Unit, logHeight₁ (aux_sym_9791.val (algebraMap k K θ)) :=
          Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
        have hL' := AuxNs3590.log_le_lem_414 F
        simp only [h_step_25955, AuxNs3590.numberFieldMvpolyFinrankDef_63]
        exact add_nonneg (add_nonneg (mul_nonneg (by positivity) a1) (mul_nonneg (Nat.cast_nonneg _)
          (add_nonneg a2 a3))) (mul_nonneg (Nat.cast_nonneg _) (by linarith))
      have h_step_21567 : (AuxStruct50.card : ℝ) ≤ r + 1 := by
        have : AuxStruct50.card ≤ r + 1 := (Finset.card_le_univ AuxStruct50).trans (by simp)
        exact_mod_cast this
      exact mul_le_mul_of_nonneg_right h_step_21567 h_step_47073
    have h_step_14684 : aux_sym_3121 = 1 / ((G^[3] g : ℕ) + 1 : ℝ) * logHeight z +
        (G^[4] g : ℕ) * (ω.aux_sym_2182 z + logHeight₁ (algebraMap k F θ)) +
        (G (G^[3] g + finrank ℚ F) : ℕ) * (1 + Real.log |(discr F : ℝ)|) := by
      simp only [h_step_25955, AuxNs3590.numberFieldMvpolyFinrankDef_63, h_step_2303, h_step_11845, aux_sym_755, Fintype.sum_unique]
      rw [hhx, h_step_26270]
    rw [h_step_14684] at h_step_53826
    exact aux_decl_119 (n := G^[4] g) (g₂ := G^[3] g) (Gg := G g) (AuxStruct77 := G (G^[3] g + finrank ℚ F)) (A := G' g)
      (B := auxDef_4561 G' g (finrank ℚ F)) (d := finrank ℚ F) h_step_47391 h_step_30172 h_step_30001 (by unfold auxDef_4561; exact h_step_1537) h_step_46627 hbc hL
      (aux_le_lem_4823 hT h_step_15124.2.1 F) (zero_le_logHeight₁ _) h_step_9040 h_step_30614 h_step_53826 hsplit

end AuxNs3019.AuxNs3294.AuxNs6300
