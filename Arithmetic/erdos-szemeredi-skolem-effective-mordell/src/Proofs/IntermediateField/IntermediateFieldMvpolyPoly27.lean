module

public import Proofs.IntermediateField.IntermediateFieldMvpolyPolyLt

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs5618.AuxNs268

open MvPolynomial aux_sym_5167.V.aux_sym_7037 Fintype aux_sym_5167.AuxNs2876 AuxNs523 AuxNs5278

public theorem aux_lem_23018 : AuxNs5278 := by
  intro G hG hT E s F Y κ _ x hτ hκ h_step_6425 h_step_9688 hF hx
  classical
  obtain ⟨⟨⟨-, h_step_50180, -, -, h_step_20468, h_step_53547, -, -, -, -, hInt, -⟩, -⟩, -, -, -, -, h_step_32314⟩ := hT
  have hbv : (auxDef_417 s F Y hτ h_step_6425 h_step_9688 hF).auxDef_4476 = auxDef_7830 E := aux_eq_lem_14615 hτ h_step_6425 h_step_9688 hF
  have h_step_40064 : (auxDef_417 s F Y hτ h_step_6425 h_step_9688 hF).aevalDef_3 = Y := aux_eq_lem_3279 hτ h_step_6425 h_step_9688 hF
  have hdisc := poly_eq_lem_9 hτ h_step_6425 h_step_9688 hF
  set Res := F.resultant F.derivative F.natDegree (F.natDegree - 1)
  have hms : (F.map (mvpolyRingHomCardDef E)).natDegree ≤ s := Polynomial.natDegree_map_le.trans h_step_9688.1
  have hindep : AlgebraicIndependent ℚ (auxDef_7830 E) := E.indep.comp _ (equivFin E.τ).symm.injective
  have h_step_25222 : Res ≠ 0 := fun h => (auxDef_417 s F Y hτ h_step_6425 h_step_9688 hF).aux_ne_zero_lem_217 (by rw [hdisc, h]; exact map_zero _)
  have h_step_32443 : aeval (auxDef_7830 E) (map (algebraMap ℤ ℚ) (mvpolyRingHomCardDef E Res)) = aeval E.y Res := by
    rw [aeval_map_algebraMap, aeval_eq_of_mvpoly_lem_129]
  have hRK : aeval E.y Res ≠ 0 := by
    rw [← h_step_32443]
    intro h
    apply h_step_25222
    have h0 : map (algebraMap ℤ ℚ) (mvpolyRingHomCardDef E Res) = 0 := hindep (by rw [h, map_zero])
    have h1 : mvpolyRingHomCardDef E Res = 0 :=
      MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (by rw [h0, map_zero])
    rw [← eq_of_mvpoly_lem_72 Res, h1, map_zero]
  have hg : (s + 1) ≤ G s := hG.aux_sym_117 s
  have fin : ∀ {k y : ℕ}, k ≤ 39 → y ≤ G^[k] (s + 1) → y ≤ G^[40] s := fun hk hy =>
    hy.trans ((hG.aux_sym_3857 hk hg).trans (le_of_eq (Function.iterate_succ_apply G 39 s).symm))
  have aux_sym_3211 : 1 ≤ G^[1] (s + 1) := (show 1 ≤ (s + 1) by omega).trans (hG.aux_sym_582 1 (s + 1))
  have h2g : 2 * (s + 1) + 1 ≤ G^[2] (s + 1) := by
    have a1 : (s + 1) + (s + 1) ≤ G^[1] (s + 1) := hG.aux_sym_266 (i := 0) le_rfl le_rfl
    have a2 : (s + 1) + (s + 1) + 1 ≤ G^[2] (s + 1) := hG.aux_sym_266 (i := 1) a1 aux_sym_3211
    omega
  have hg1 : G (2 * (s + 1) + 1) ≤ G^[3] (s + 1) := hG.aux_le_lem_6 h2g
  have hg2 : G (G (G (2 * (s + 1) + 1))) ≤ G^[5] (s + 1) := hG.aux_le_lem_6 (hG.aux_le_lem_6 hg1)
  have h_step_53528 : (s + 1) ≤ G (2 * (s + 1) + 1) := (show (s + 1) ≤ 2 * (s + 1) + 1 by omega).trans (hG.aux_sym_117 _).le
  have h_step_21241 : 8 * (s + 1) ^ 2 ≤ G^[3] (s + 1) := by
    have hsq : (s + 1) ^ 2 ≤ G^[2] (s + 1) := by rw [sq]; exact hG.up (hG.aux_sym_351 (i := 0) le_rfl le_rfl) (by norm_num)
    exact hG.aux_sym_351 (le_trans (by norm_num) (hG.aux_le_lem_4309 (s + 1)) : 8 ≤ G^[2] (s + 1)) hsq
  have h_step_13530 : E.AuxStruct302 (s + 1) (auxDef_7830 E) :=
    ⟨hτ.trans (Nat.le_succ s), by rw [Fintype.card_fin]; exact hτ.trans (Nat.le_succ s),
      fun k => aux_lem_3156 (show 1 ≤ s + 1 by omega) (aux_lem_13324 E.y _)⟩
  have hxi : ∀ l, IsIntegral (subalgebraDef_35 (auxDef_7830 E)) (x l) := fun l => by
    have h := (auxDef_417 s F Y hτ h_step_6425 h_step_9688 hF).aux_lem_9531 (hx l).2.1
    rwa [hbv] at h
  obtain ⟨aux_sym_10678, aux_sym_4170, hN1, h_step_41453, aux_sym_6200⟩ := mvpoly_poly_eq_zero_of_card_lem_2 hG hInt h_step_20468 E (s + 1) (card E.τ) (auxDef_7830 E) h_step_13530 x
    (hκ.trans (Nat.le_succ s)) (fun l => aux_lem_3156 (Nat.le_succ s) (hx l).2.2)
    (fun l => aux_lem_2606 _ (hxi l))
  have h_step_40667 : ∀ l, ∃ c : Fin (F.map (mvpolyRingHomCardDef E)).natDegree → MvPolynomial (Fin (card E.τ)) ℚ,
      aeval E.y Res * x l = ∑ j, aeval (auxDef_7830 E) (c j) * Y ^ (j : ℕ) := fun l => by
    obtain ⟨c, hc⟩ := mvpoly_poly_eq_lem_50 (auxDef_417 s F Y hτ h_step_6425 h_step_9688 hF) ⟨x l, (hx l).1⟩
      ((auxDef_417 s F Y hτ h_step_6425 h_step_9688 hF).aux_lem_9531 (hx l).2.1)
    rw [hbv, h_step_40064, hdisc] at hc
    exact ⟨c, by rw [← h_step_32443]; exact hc⟩
  choose c hc using h_step_40667
  have h_step_28320 : aux_sym_9536 (2 * s + 1) E.y Y := of_mvpoly_poly_lem_77 E.y F h_step_6425 h_step_9688 ((hF F).mpr dvd_rfl)
  have h_step_10633 : ∀ j : Fin (F.map (mvpolyRingHomCardDef E)).natDegree, aux_sym_9536 (G (2 * s + 1)) E.y (Y ^ (j : ℕ)) := fun j => by
    have hq : AuxNs6360 (2 * s + 1) (fun _ : Unit => Y) (Y ^ (j : ℕ)) := by
      refine ⟨X () ^ (j : ℕ), 1, aux_lem_27466 (by have := j.2; omega) (aux_lem_9332 (mvpoly_lem_226 ()) _), ?_,
        by simp, by simp⟩
      rw [← C_1]; exact mvpoly_lem_66 1 Nat.one_le_two_pow
    exact (h_step_50180 E (2 * s + 1) Unit).1 (fun _ => Y) _ (fun _ => h_step_28320) hq
  have h_step_51692 : s + 1 ≤ G (2 * s + 1) := (show s + 1 ≤ 2 * s + 1 by omega).trans (hG.aux_sym_117 _).le
  have hg1 : G (2 * s + 1) ≤ G^[3] (s + 1) := hG.aux_le_lem_6 (by omega)
  have hθ : E.AuxStruct302 (G (2 * s + 1)) (fun j : Fin (F.map (mvpolyRingHomCardDef E)).natDegree => Y ^ (j : ℕ)) :=
    ⟨by omega, by rw [Fintype.card_fin]; omega, h_step_10633⟩
  have hy : E.AuxStruct302 (G (2 * s + 1)) E.y :=
    ⟨by omega, by omega, fun i => aux_lem_3156 (by omega) (aux_lem_13324 E.y i)⟩
  have hgen : gen (auxDef_7830 E) = gen E.y := by
    show IntermediateField.adjoin ℚ (Set.range (E.y ∘ (equivFin E.τ).symm)) = _
    rw [(equivFin E.τ).symm.surjective.range_comp]
  have hmem : ∀ l, x l ∈ Submodule.span (gen E.y) (Set.range fun j : Fin (F.map (mvpolyRingHomCardDef E)).natDegree => Y ^ (j : ℕ)) := fun l => by
    have hx' : x l = ∑ j, (aeval E.y Res)⁻¹ * aeval (auxDef_7830 E) (c l j) * Y ^ (j : ℕ) := by
      have h0 : x l = (aeval E.y Res)⁻¹ * (aeval E.y Res * x l) := by
        rw [← mul_assoc, inv_mul_cancel₀ hRK, one_mul]
      rw [h0, hc l, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [hx']
    refine Submodule.sum_mem _ fun j _ => ?_
    have aux_sym_7472 : (aeval E.y Res)⁻¹ * aeval (auxDef_7830 E) (c l j) ∈ gen E.y := by
      rw [← hgen, ← h_step_32443]
      exact mul_mem (inv_mem (aeval_mem_lem_26 _ _)) (aeval_mem_lem_26 _ _)
    exact Submodule.smul_mem _ (⟨_, aux_sym_7472⟩ : gen E.y) (Submodule.subset_span ⟨j, rfl⟩)
  have aux_sym_8282 := fun l => aux_lem_4483 hG h_step_53547 h_step_20468 E (G (2 * s + 1)) _ Y (x l) hθ hy
    (aux_lem_3156 (by omega) (hx l).2.2) (hmem l)
  choose a p q hxa hpq using aux_sym_8282
  have hden : ∀ l j, ∃ aux_sym_6833 : ℕ, aux_sym_6833 ≠ 0 ∧ ∃ aux_sym_7755 : MvPolynomial (Fin (card E.τ)) ℤ,
      map (algebraMap ℤ ℚ) aux_sym_7755 = (aux_sym_6833 : MvPolynomial (Fin (card E.τ)) ℚ) * c l j :=
    fun l j => mvpoly_alg_hom_ne_zero_lem_3 _
  choose aux_sym_6833 hnc aux_sym_7755 hcz using hden
  have h_step_47133 : ∀ l j, aeval (auxDef_7830 E) (aux_sym_7755 l j) = aux_sym_6833 l j * aeval (auxDef_7830 E) (c l j) := fun l j => by
    rw [← aeval_map_algebraMap ℚ, hcz, map_mul, map_natCast]
  have huniq : ∀ l j, aeval E.y Res * a l j = aeval (auxDef_7830 E) (c l j) := by
    intro l
    have h := eq_zero_of_sum_lem_5 (auxDef_7830 E) (F.map (mvpolyRingHomCardDef E)) (h_step_6425.map _) Y (aeval_eval_iff_of_mvpoly_lem hF)
      (fun j => aeval E.y Res * a l j - aeval (auxDef_7830 E) (c l j))
      (fun j => C ((aux_sym_6833 l j : ℕ) : ℤ) * (mvpolyRingHomCardDef E Res * mvpolyRingHomCardDef E (p l j)) - mvpolyRingHomCardDef E (q l j) * aux_sym_7755 l j)
      (fun j => C ((aux_sym_6833 l j : ℕ) : ℤ) * mvpolyRingHomCardDef E (q l j))
      (fun j => by
        rw [map_mul, aeval_C, aeval_eq_of_mvpoly_lem_129]
        exact mul_ne_zero (by simpa using hnc l j) (hpq l j).2.2.2.1)
      (fun j => by
        have e1 : aeval (auxDef_7830 E) (C ((aux_sym_6833 l j : ℕ) : ℤ) * mvpolyRingHomCardDef E (q l j)) = (aux_sym_6833 l j : E.K) * aeval E.y (q l j) := by
          rw [map_mul, aeval_C, aeval_eq_of_mvpoly_lem_129]; simp
        have e2 : aeval (auxDef_7830 E) (C ((aux_sym_6833 l j : ℕ) : ℤ) * (mvpolyRingHomCardDef E Res * mvpolyRingHomCardDef E (p l j)) - mvpolyRingHomCardDef E (q l j) * aux_sym_7755 l j) =
            (aux_sym_6833 l j : E.K) * (aeval E.y Res * aeval E.y (p l j)) -
              aeval E.y (q l j) * ((aux_sym_6833 l j : E.K) * aeval (auxDef_7830 E) (c l j)) := by
          rw [map_sub, map_mul, map_mul, map_mul, aeval_C, aeval_eq_of_mvpoly_lem_129, aeval_eq_of_mvpoly_lem_129, aeval_eq_of_mvpoly_lem_129, h_step_47133]
          simp
        rw [e1, e2, ← (hpq l j).2.2.2.2]
        ring)
      (by
        simp only [sub_mul, Finset.sum_sub_distrib]
        rw [← hc l, show ∑ j, aeval E.y Res * a l j * Y ^ (j : ℕ) = aeval E.y Res * ∑ j, a l j * Y ^ (j : ℕ) by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring, ← hxa l, sub_self])
    exact fun j => sub_eq_zero.mp (h j)
  have hrel : ∀ l j, map (algebraMap ℤ ℚ) (mvpolyRingHomCardDef E (q l j)) * c l j =
      map (algebraMap ℤ ℚ) (mvpolyRingHomCardDef E Res * mvpolyRingHomCardDef E (p l j)) := fun l j => hindep (by
    simp only [map_mul, aeval_map_algebraMap, aeval_eq_of_mvpoly_lem_129, ← huniq l j, ← (hpq l j).2.2.2.2]
    ring)
  have h_step_38659 : ∀ l j, ∃ h_step_24899 : ℕ, 0 < h_step_24899 ∧ h_step_24899 ≤ 2 ^ G (G (G (2 * s + 1))) ∧
      ∃ d : MvPolynomial (Fin (card E.τ)) ℤ, map (algebraMap ℤ ℚ) d = (h_step_24899 : MvPolynomial (Fin (card E.τ)) ℚ) * c l j :=
    fun l j => by
      have h_step_20504 : mvpolyRingHomCardDef E (q l j) ≠ 0 := fun h => (hpq l j).2.2.2.1 (by rw [← aeval_eq_of_mvpoly_lem_129, h, map_zero])
      obtain ⟨m0, hm0⟩ := exists_coeff_ne_zero h_step_20504
      obtain ⟨h_step_24899, h_step_19525, h_step_54314, d, hd⟩ := mvpoly_lem_267 _ _ (c l j) (hrel l j) hm0
      refine ⟨h_step_24899, h_step_19525, h_step_54314.trans ?_, d, hd⟩
      exact (Finset.single_le_sum (fun a _ => Nat.zero_le _) (mem_support_iff.mpr hm0)).trans
        (aux_sym_10023 _ (hpq l j).2.2.1).2
  choose AuxStruct65 h_step_16341 h_step_6915 d hd using h_step_38659
  set N2 : ℕ := ∏ t : κ × Fin (F.map (mvpolyRingHomCardDef E)).natDegree, AuxStruct65 t.1 t.2 with hN2
  have h_step_46860 : 0 < N2 := Finset.prod_pos fun t _ => h_step_16341 t.1 t.2
  set aux_sym_491 : κ → Fin (F.map (mvpolyRingHomCardDef E)).natDegree → ℕ := fun l j => ∏ t ∈ Finset.univ.erase (l, j), AuxStruct65 t.1 t.2
  have h_step_37758 : ∀ l j, N2 = AuxStruct65 l j * aux_sym_491 l j := fun l j =>
    (Finset.mul_prod_erase _ (fun t : κ × Fin (F.map (mvpolyRingHomCardDef E)).natDegree => AuxStruct65 t.1 t.2) (Finset.mem_univ (l, j))).symm
  set D : κ → Fin (F.map (mvpolyRingHomCardDef E)).natDegree → MvPolynomial (Fin (card E.τ)) ℤ := fun l j => C ((aux_sym_10678 * aux_sym_491 l j : ℕ) : ℤ) * d l j with hD
  have h_step_2288 : ∀ l j, aeval (auxDef_7830 E) (d l j) = AuxStruct65 l j * aeval (auxDef_7830 E) (c l j) := fun l j =>
    aeval_eq_of_mvpoly_alg_hom_lem_22 _ (hd l j)
  have h_step_41128 : ∀ l j, aeval E.y (mvpolyRingHomCardDef_2 E (D l j)) = ((aux_sym_10678 * N2 : ℕ) : E.K) * aeval (auxDef_7830 E) (c l j) := fun l j => by
    have e1 : aeval (auxDef_7830 E) (D l j) = ((aux_sym_10678 * aux_sym_491 l j : ℕ) : E.K) * aeval (auxDef_7830 E) (d l j) := by
      simp only [hD]
      rw [map_mul, aeval_C]
      simp
    rw [aeval_eq_of_mvpoly_card_lem, e1, h_step_2288, h_step_37758 l j]
    push_cast
    ring
  have h_step_3412 : aux_sym_10678 ≤ G^[9] (s + 1) := h_step_41453
  have h_step_46574 : ∀ l j, AuxStruct65 l j ≤ G^[6] (s + 1) := fun l j =>
    (h_step_6915 l j).trans (hG.aux_sym_1341 (hG.aux_le_lem_6 (hG.aux_le_lem_6 hg1)))
  have h_step_18668 : card (κ × Fin (F.map (mvpolyRingHomCardDef E)).natDegree) ≤ G^[6] (s + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    exact hG.up (hG.aux_sym_351 (i := 0) (show card κ ≤ s + 1 by omega) (show (F.map (mvpolyRingHomCardDef E)).natDegree ≤ s + 1 by omega))
      (by norm_num)
  have h_step_39149 : 0 < G^[6] (s + 1) := lt_of_lt_of_le (Nat.succ_pos s) (hG.aux_sym_582 6 _)
  have h_step_50736 : N2 ≤ G^[7] (s + 1) := by
    have h1 : N2 ≤ G^[6] (s + 1) ^ card (κ × Fin (F.map (mvpolyRingHomCardDef E)).natDegree) := by
      rw [hN2]
      have := Finset.prod_le_pow_card Finset.univ (fun t : κ × Fin (F.map (mvpolyRingHomCardDef E)).natDegree => AuxStruct65 t.1 t.2) (G^[6] (s + 1))
        fun t _ => h_step_46574 t.1 t.2
      simpa using this
    exact h1.trans ((Nat.pow_le_pow_right h_step_39149 h_step_18668).trans (hG.aux_sym_32 le_rfl le_rfl))
  have hN : aux_sym_10678 * N2 ≤ G^[10] (s + 1) := hG.aux_sym_351 h_step_3412 (hG.up h_step_50736 (by norm_num))
  have h_step_36387 : aux_sym_10678 * N2 ≤ 2 ^ G^[10] (s + 1) := hN.trans Nat.lt_two_pow_self.le
  have h_step_24090 : aux_sym_388 (8 * (s + 1) ^ 2) Res := by
    have h := (auxDef_417 s F Y hτ h_step_6425 h_step_9688 hF).aux_lem_8658
    rw [hdisc] at h
    have h2 := aux_sym_10023 (equivFin E.τ).symm h
    rwa [show rename (equivFin E.τ).symm (mvpolyRingHomCardDef E Res) = Res from eq_of_mvpoly_lem_72 Res] at h2
  have h_step_46571 : ∀ l j, aux_sym_388 (G^[14] (s + 1)) (mvpolyRingHomCardDef_2 E (D l j)) := fun l j => by
    have h_step_21788 : aux_sym_388 (G^[5] (s + 1)) (p l j) := aux_lem_27466 (hG.aux_le_lem_6 (hG.aux_le_lem_6 hg1)) (hpq l j).2.1
    have h_step_40234 : aux_sym_388 (G^[5] (s + 1)) (q l j) := aux_lem_27466 (hG.aux_le_lem_6 (hG.aux_le_lem_6 hg1)) (hpq l j).2.2.1
    have h_step_13424 : aux_sym_388 (G^[12] (s + 1)) (C ((aux_sym_10678 * N2 : ℕ) : ℤ) * (Res * p l j)) := by
      have h1 : aux_sym_388 (G^[10] (s + 1)) (C ((aux_sym_10678 * N2 : ℕ) : ℤ) : MvPolynomial E.τ ℤ) :=
        mvpoly_lem_66 _ (by rw [Int.natAbs_natCast]; exact h_step_36387)
      have h2 := aux_lem_8754 h1 (aux_lem_8754 h_step_24090 h_step_21788)
      refine aux_lem_27466 ?_ h2
      have e1 : 8 * (s + 1) ^ 2 + G^[5] (s + 1) ≤ G^[11] (s + 1) :=
        hG.aux_sym_266 (hG.up h_step_21241 (by norm_num)) (hG.up le_rfl (by norm_num))
      exact hG.aux_sym_266 (hG.up le_rfl (by norm_num)) e1
    have aux_sym_6589 : aeval E.y (q l j) * aeval E.y (mvpolyRingHomCardDef_2 E (D l j)) =
        aeval E.y (C ((aux_sym_10678 * N2 : ℕ) : ℤ) * (Res * p l j)) := by
      rw [h_step_41128, map_mul, map_mul, aeval_C, ← huniq l j, ← (hpq l j).2.2.2.2]
      simp only [algebraMap_int_eq, eq_intCast, Int.cast_natCast]
      ring
    have hquot : AuxNs6360 (G^[12] (s + 1)) E.y (aeval E.y (mvpolyRingHomCardDef_2 E (D l j))) :=
      ⟨_, _, h_step_13424, aux_lem_27466 (hG.up le_rfl (by norm_num)) h_step_40234, (hpq l j).2.2.2.1, aux_sym_6589⟩
    have aux_sym_2965 := (h_step_50180 E (G^[12] (s + 1)) E.τ).1 E.y _
      (fun i => aux_lem_3156 ((show 1 ≤ s + 1 by omega).trans (hG.aux_sym_582 12 _)) (aux_lem_13324 E.y i)) hquot
    have hb := h_step_32314 E (G (G^[12] (s + 1))) (mvpolyRingHomCardDef_2 E (D l j))
      (hτ.trans ((Nat.le_succ s).trans ((hG.aux_sym_582 12 _).trans (hG.aux_sym_117 _).le))) aux_sym_2965
    rwa [← Function.iterate_succ_apply' G 12, ← Function.iterate_succ_apply' G 13] at hb
  refine ⟨aux_sym_10678 * N2, fun l => ∑ j, Polynomial.C (mvpolyRingHomCardDef_2 E (D l j)) * Polynomial.X ^ (j : ℕ),
    fun l => ((aux_sym_4170 l).scaleRoots (C (N2 : ℤ))).map (mvpolyRingHomCardDef_2 E), Nat.mul_pos hN1 h_step_46860, fin (k := 10) (by norm_num) hN,
    h_step_25222, fun l => ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · exact of_mvpoly_poly_lem_116 (fin (k := 14) (by norm_num) le_rfl) (poly_sum_of_mvpoly_lem_5 _ (h_step_46571 l)
      (hms.trans ((Nat.le_succ s).trans (hG.aux_sym_582 14 _))))
  · have hn : ∀ k ≤ (aux_sym_4170 l).natDegree, N2 ^ k ≤ 2 ^ G^[10] (s + 1) := fun k hk =>
      ((Nat.pow_le_pow_right h_step_46860 (hk.trans (aux_sym_6200 l).2.1.1)).trans
        ((Nat.pow_le_pow_left (h_step_50736.trans (hG.up le_rfl (by norm_num))) _).trans
          (hG.aux_sym_32 le_rfl le_rfl))).trans Nat.lt_two_pow_self.le
    have aux_sym_9897 := of_mvpoly_poly_lem_110 (aux_sym_4170 l) N2 (aux_sym_6200 l).2.1 hn
    have hle : G^[9] (s + 1) + G^[10] (s + 1) ≤ G^[40] s :=
      fin (k := 11) (by norm_num) (hG.aux_sym_266 (hG.up le_rfl (by norm_num)) le_rfl)
    exact of_mvpoly_poly_lem_116 hle (of_mvpoly_poly_lem_100 _ aux_sym_9897)
  · exact ((Polynomial.monic_scaleRoots_iff _).mpr (aux_sym_6200 l).1).map _
  · simp only [Polynomial.eval₂_finset_sum, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, h_step_41128]
    rw [mul_assoc, hc l, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  · rw [aeval_eval_eq_of_mvpoly_lem_12]
    have h := Polynomial.scaleRoots_eval₂_eq_zero (aeval (auxDef_7830 E)).toRingHom (s := C (N2 : ℤ)) (aux_sym_6200 l).2.2
    have e : ((aux_sym_10678 * N2 : ℕ) : E.K) * x l = (aeval (auxDef_7830 E)).toRingHom (C (N2 : ℤ)) * ((aux_sym_10678 : E.K) * x l) := by
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
      rw [show (algebraMap ℤ E.K) (N2 : ℤ) = (N2 : E.K) by simp]
      push_cast
      ring
    rw [e]
    exact h

end aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs5618.AuxNs268
