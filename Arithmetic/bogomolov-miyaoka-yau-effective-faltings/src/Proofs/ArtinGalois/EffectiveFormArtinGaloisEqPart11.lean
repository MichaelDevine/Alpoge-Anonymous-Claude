import Proofs.ArtinGalois.EffectiveFormCoreArithmeticNs156
import Proofs.CoreArithmetic.CoreArithmeticNs3548TensorLiouvilleEq
import Proofs.ArtinGalois.CoreArithmeticNs3548OrdArtinGaloisEq

noncomputable section
namespace Arithmetic2.EffectiveForm
open CoreArithmeticNs3662 CoreArithmeticNs3548
open scoped NNReal Classical IntermediateField

theorem artin_galois_eq_lem_9124 : IsArtinGaloisEqPred340 := by
  intro CoreArithmeticNs2082 IsCoreArithmeticLePred128 h_step_hyp_45622 L Ω _ _ _ τ hB r x h_step_hyp_23722 hlt
  have IsExpNormAbsExistsPred2 := IsCoreArithmeticLePred128.mean L Ω τ hB
  haveI := hB.char
  haveI : CharZero Ω := (RingHom.charZero_iff (algebraMap L Ω).injective).1 hB.char
  obtain ⟨N, -, h_step_hyp_16150, -⟩ := IsExpNormAbsExistsPred2.level IsLogExistsPred8 ((Finset.range (2 * r)).image x)
  have hmem : ∀ i, i < 2 * r → x i ∈ N.1 := fun i hi =>
    h_step_hyp_16150 _ (Finset.mem_image_of_mem x (Finset.mem_range.2 hi))
  have h_le_hyp_11726 : τ ∈ N.1 := N.1.algebraMap_mem ⟨τ, IntermediateField.mem_adjoin_simple_self L τ⟩
  obtain ⟨h_mem_hyp_2010, π, -, -, h_step_hyp_30152, h_eq_hyp_8354, -⟩ := IsExpNormAbsExistsPred2.card_le_lem_860 N
  haveI := h_mem_hyp_2010
  obtain ⟨convexMeasureDef_132, hsN⟩ : ∃ convexMeasureDef_132 : Fin r → N.1, ∀ i, (convexMeasureDef_132 i : Ω) = x (2 * (i : ℕ)) :=
    ⟨fun i => ⟨x (2 * (i : ℕ)), hmem _ (by have := i.2; omega)⟩, fun i => rfl⟩
  obtain ⟨core_arithmetic_eq_lem_25240, h_eq_hyp_1834⟩ : ∃ core_arithmetic_eq_lem_25240 : Fin r → N.1, ∀ i, (core_arithmetic_eq_lem_25240 i : Ω) = x (2 * (i : ℕ) + 1) :=
    ⟨fun i => ⟨x (2 * (i : ℕ) + 1), hmem _ (by have := i.2; omega)⟩, fun i => rfl⟩
  obtain ⟨h_step_hyp_37566, h_step_hyp_43408⟩ : ∃ h_step_hyp_37566 : N.1, (h_step_hyp_37566 : Ω) = τ := ⟨⟨τ, h_le_hyp_11726⟩, rfl⟩
  have h_le_hyp_8702 : τ ≠ 0 := fun h => hB.trans (by rw [h]; exact isAlgebraic_zero)
  have h_ne_zero_hyp_2084 : h_step_hyp_37566 ≠ 0 := fun h => h_le_hyp_8702 (by rw [← h_step_hyp_43408, h]; rfl)
  have hs : ∃ i, convexMeasureDef_132 i ≠ 0 := by
    obtain ⟨i, hi, hx⟩ := h_step_hyp_23722.1
    refine ⟨⟨i, hi⟩, fun h0 => hx ?_⟩
    have := hsN ⟨i, hi⟩
    rw [h0] at this
    exact this.symm
  have ht : ∃ i, core_arithmetic_eq_lem_25240 i ≠ 0 := by
    obtain ⟨i, hi, hx⟩ := h_step_hyp_23722.2
    refine ⟨⟨i, hi⟩, fun h0 => hx ?_⟩
    have := h_eq_hyp_1834 ⟨i, hi⟩
    rw [h0] at this
    exact this.symm
  obtain ⟨CoreArithmeticNs3580, hDs⟩ : ∃ D : SchemesCurvesNs8 L N.1, ∀ P, D P = artinGaloisDef_498 convexMeasureDef_132 hs P :=
    ⟨Finsupp.ofSupportFinite _ (supp_prop_lem_4 (k := L) CoreArithmeticNs2082 convexMeasureDef_132 hs), fun P => rfl⟩
  obtain ⟨PolynomialRingsNs280, h_step_hyp_24056⟩ : ∃ D : SchemesCurvesNs8 L N.1, ∀ P, D P = artinGaloisDef_498 core_arithmetic_eq_lem_25240 ht P :=
    ⟨Finsupp.ofSupportFinite _ (supp_prop_lem_4 (k := L) CoreArithmeticNs2082 core_arithmetic_eq_lem_25240 ht), fun P => rfl⟩
  have hpτ : (Function.support fun P : Place L N.1 => max 0 (-P.nat_deg_exists_lem h_step_hyp_37566)).Finite :=
    (CoreArithmeticNs2082.val_fld_6160 L N.1 h_step_hyp_37566 h_ne_zero_hyp_2084).subset fun P hP h0 => hP (by simp [h0])
  obtain ⟨h_step_hyp_31170, h_mem_hyp_1184⟩ : ∃ D : SchemesCurvesNs8 L N.1, ∀ P, D P = max 0 (-P.nat_deg_exists_lem h_step_hyp_37566) :=
    ⟨Finsupp.ofSupportFinite _ hpτ, fun P => rfl⟩
  have hfr : (0 : ℝ) < Module.finrank L⟮τ⟯ N.1 := by
    haveI := N.2
    exact_mod_cast Module.finrank_pos
  have hlm : ∀ (a : Fin r → N.1) (h : ∃ i, a i ≠ 0) (D : SchemesCurvesNs8 L N.1), (∀ P, D P = artinGaloisDef_498 a h P) →
      artinGaloisDef_58 L τ (fun i => (a i : Ω)) = (D.deg_ne_lem : ℝ) / Module.finrank L⟮τ⟯ N.1 := by
    intro a h D hD
    obtain ⟨ψ, hψ, hψs⟩ := artin_galois_eq_lem_1320 D
    have e : (fun b : ArtinGaloisDefsNs6 L τ => Real.log (⨆ i, (b.1 (a i : Ω) : ℝ))) = fun b => ψ (π b) * b.tensor_liouville_prop_lem_2 N :=
      funext fun b => by rw [hψ, hD]; exact log_eq_lem_28 IsExpNormAbsExistsPred2 N π h_step_hyp_30152 a h b
    show integrable_integral_eq_of_tendsto_lem (fun b : ArtinGaloisDefsNs6 L τ => Real.log (⨆ i, (b.1 (a i : Ω) : ℝ))) = _
    rw [e, (h_eq_hyp_8354 ψ).2, hψs]
    rfl
  have sum_eq_lem_1098 : (fun i : Fin r => x (2 * (i : ℕ))) = fun i => (convexMeasureDef_132 i : Ω) := funext fun i => (hsN i).symm
  have measurableDef_2 : (fun i : Fin r => x (2 * (i : ℕ) + 1)) = fun i => (core_arithmetic_eq_lem_25240 i : Ω) := funext fun i => (h_eq_hyp_1834 i).symm
  rw [sum_eq_lem_1098, measurableDef_2, hlm convexMeasureDef_132 hs CoreArithmeticNs3580 hDs, hlm core_arithmetic_eq_lem_25240 ht PolynomialRingsNs280 h_step_hyp_24056] at hlt
  have IsPolyCoeffNatDegLePred6 : CoreArithmeticNs3580.deg_ne_lem < PolynomialRingsNs280.deg_ne_lem := by
    have := (div_lt_div_iff_of_pos_right hfr).1 hlt
    exact_mod_cast this
  obtain ⟨n, hn1, hn'⟩ : ∃ n : ℕ, 1 ≤ n ∧ h_step_hyp_31170.deg_ne_lem + 2 * (genus L N.1 : ℤ) + 3 ≤ (n : ℤ) :=
    ⟨(h_step_hyp_31170.deg_ne_lem + 2 * (genus L N.1 : ℤ) + 2).toNat + 1, by omega, by
      have := Int.self_le_toNat (h_step_hyp_31170.deg_ne_lem + 2 * (genus L N.1 : ℤ) + 2); push_cast; linarith⟩
  obtain ⟨E, hE⟩ : ∃ E : SchemesCurvesNs8 L N.1, ∀ P, E P = n * PolynomialRingsNs280 P - n * CoreArithmeticNs3580 P - h_step_hyp_31170 P :=
    ⟨n • PolynomialRingsNs280 - n • CoreArithmeticNs3580 - h_step_hyp_31170, fun P => by simp⟩
  have h_finrank_le_hyp_124 : E.deg_ne_lem = n * PolynomialRingsNs280.deg_ne_lem - n * CoreArithmeticNs3580.deg_ne_lem - h_step_hyp_31170.deg_ne_lem := by
    unfold SchemesCurvesNs8.deg_ne_lem
    have hsub : ∀ D ∈ [E, PolynomialRingsNs280, CoreArithmeticNs3580, h_step_hyp_31170], D.support ⊆ CoreArithmeticNs3580.support ∪ PolynomialRingsNs280.support ∪ h_step_hyp_31170.support ∪ E.support := by
      intro D hD P hP
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hD
      rcases hD with rfl | rfl | rfl | rfl <;> simp [hP]
    rw [supp_sum_mem_lem_62 E (hsub E (by simp)), supp_sum_mem_lem_62 PolynomialRingsNs280 (hsub PolynomialRingsNs280 (by simp)), supp_sum_mem_lem_62 CoreArithmeticNs3580 (hsub CoreArithmeticNs3580 (by simp)),
      supp_sum_mem_lem_62 h_step_hyp_31170 (hsub h_step_hyp_31170 (by simp))]
    simp only [hE, Finset.sum_sub_distrib, Finset.mul_sum]
  have h_step_hyp_1750 : 2 * (genus L N.1 : ℤ) + 3 ≤ E.deg_ne_lem := by
    rw [h_finrank_le_hyp_124]
    have h1 : CoreArithmeticNs3580.deg_ne_lem + 1 ≤ PolynomialRingsNs280.deg_ne_lem := IsPolyCoeffNatDegLePred6
    nlinarith [mul_nonneg (Nat.cast_nonneg n : (0 : ℤ) ≤ n) (sub_nonneg.2 h1)]
  have h_le_hyp_1704 := CoreArithmeticNs2082.val_fld_3828 L N.1 E (by linarith)
  have coeff_ne_zero_of_val_lem : matrixDef_200 L E ≠ ⊥ := by
    intro h0
    rw [h0, finrank_bot] at h_le_hyp_1704
    push_cast at h_le_hyp_1704
    linarith
  obtain ⟨f, h_mem_hyp_170, core_arithmetic_eq_zero_lem_46⟩ := Submodule.exists_mem_ne_zero_of_ne_bot coeff_ne_zero_of_val_lem
  have hfo := (CoreArithmeticNs2082.val_fld_2362 L N.1 E f).1 h_mem_hyp_170
  have hint : ∀ (l i : Fin r) (e : ℕ), e ≤ 1 → x (2 * (l : ℕ) + 1) ≠ 0 →
      IsIntegral (Subring.closure (Set.range (algebraMap L Ω) ∪
        Set.range fun j : Fin r => x (2 * (j : ℕ) + 1) / x (2 * (l : ℕ) + 1)))
        ((f : Ω) * x (2 * (i : ℕ)) ^ n * τ ^ e / x (2 * (l : ℕ) + 1) ^ n) := by
    intro l i e he core_arithmetic_prop_lem_1342
    have htl' : core_arithmetic_eq_lem_25240 l ≠ 0 := fun h0 => core_arithmetic_prop_lem_1342 (by rw [← h_eq_hyp_1834 l, h0]; rfl)
    rw [← mem_integralClosure_iff, ← Subalgebra.mem_toSubring, ← iInf_valuationSubring_superset,
      Subring.mem_iInf]
    rintro ⟨V, hV⟩
    have hy : algebraMap N.1 Ω (f * convexMeasureDef_132 i ^ n * h_step_hyp_37566 ^ e / core_arithmetic_eq_lem_25240 l ^ n) =
        (f : Ω) * x (2 * (i : ℕ)) ^ n * τ ^ e / x (2 * (l : ℕ) + 1) ^ n := by
      rw [map_div₀, map_mul, map_mul, map_pow, map_pow, map_pow]
      show (f : Ω) * (convexMeasureDef_132 i : Ω) ^ n * (h_step_hyp_37566 : Ω) ^ e / (core_arithmetic_eq_lem_25240 l : Ω) ^ n = _
      rw [hsN i, h_eq_hyp_1834 l, h_step_hyp_43408]
    rw [← hy]
    show algebraMap N.1 Ω (f * convexMeasureDef_132 i ^ n * h_step_hyp_37566 ^ e / core_arithmetic_eq_lem_25240 l ^ n) ∈ V
    rw [← ValuationSubring.mem_comap]
    by_cases hW : V.comap (algebraMap N.1 Ω) = ⊤
    · rw [hW]
      exact ValuationSubring.mem_top _
    have hk : ∀ c : L, algebraMap L N.1 c ∈ V.comap (algebraMap N.1 Ω) := fun c => by
      rw [ValuationSubring.mem_comap]
      have e : algebraMap N.1 Ω (algebraMap L N.1 c) = algebraMap L Ω c := rfl
      rw [e]
      exact hV (Or.inl ⟨c, rfl⟩)
    let P : Place L N.1 := ⟨V.comap (algebraMap N.1 Ω), hk, hW⟩
    show f * convexMeasureDef_132 i ^ n * h_step_hyp_37566 ^ e / core_arithmetic_eq_lem_25240 l ^ n ∈ P.R
    rw [CoreArithmeticNs2082.val_fld_892 L N.1 P]
    unfold Place.suppSumProdDef
    by_cases hsi : convexMeasureDef_132 i = 0
    · left
      rw [hsi, zero_pow (by omega), mul_zero, zero_mul, zero_div]
    right
    have log_height_finrank_le_lem_62 : ∀ j, core_arithmetic_eq_lem_25240 j ≠ 0 → P.nat_deg_exists_lem (core_arithmetic_eq_lem_25240 l) ≤ P.nat_deg_exists_lem (core_arithmetic_eq_lem_25240 j) := by
      intro j hj
      have h_step_hyp_9060 : core_arithmetic_eq_lem_25240 j / core_arithmetic_eq_lem_25240 l ∈ P.R := by
        show core_arithmetic_eq_lem_25240 j / core_arithmetic_eq_lem_25240 l ∈ V.comap (algebraMap N.1 Ω)
        rw [ValuationSubring.mem_comap, map_div₀]
        have := hV (Or.inr ⟨j, rfl⟩)
        beta_reduce at this
        show (core_arithmetic_eq_lem_25240 j : Ω) / (core_arithmetic_eq_lem_25240 l : Ω) ∈ V
        rw [h_eq_hyp_1834 j, h_eq_hyp_1834 l]
        exact this
      have IsSumExistsPred28 := (CoreArithmeticNs2082.val_fld_892 L N.1 P _).1 h_step_hyp_9060
      unfold Place.suppSumProdDef at IsSumExistsPred28
      rcases IsSumExistsPred28 with h0 | h0
      · exact absurd h0 (div_ne_zero hj htl')
      · rw [sum_prod_ne_zero_lem_10 CoreArithmeticNs2082 P hj htl'] at h0
        linarith
    have matrix_eq_lem_1888 : f * convexMeasureDef_132 i ^ n ≠ 0 := mul_ne_zero core_arithmetic_eq_zero_lem_46 (pow_ne_zero _ hsi)
    have hnum : f * convexMeasureDef_132 i ^ n * h_step_hyp_37566 ^ e ≠ 0 := mul_ne_zero matrix_eq_lem_1888 (pow_ne_zero _ h_ne_zero_hyp_2084)
    rw [sum_prod_ne_zero_lem_10 CoreArithmeticNs2082 P hnum (pow_ne_zero _ htl'), artin_galois_ne_zero_lem_4 CoreArithmeticNs2082 P matrix_eq_lem_1888 (pow_ne_zero _ h_ne_zero_hyp_2084),
      artin_galois_ne_zero_lem_4 CoreArithmeticNs2082 P core_arithmetic_eq_zero_lem_46 (pow_ne_zero _ hsi), artin_galois_eq_lem_18 CoreArithmeticNs2082 P hsi, artin_galois_eq_lem_18 CoreArithmeticNs2082 P h_ne_zero_hyp_2084, artin_galois_eq_lem_18 CoreArithmeticNs2082 P htl']
    have h1 := hfo P
    unfold Place.suppSumProdDef at h1
    rcases h1 with h1 | h1
    · exact absurd h1 core_arithmetic_eq_zero_lem_46
    rw [hE, hDs, h_step_hyp_24056, h_mem_hyp_1184] at h1
    have h2 := artin_galois_le_lem_2886 convexMeasureDef_132 hs P hsi
    have h3 : artinGaloisDef_498 core_arithmetic_eq_lem_25240 ht P ≤ -P.nat_deg_exists_lem (core_arithmetic_eq_lem_25240 l) := artin_galois_le_lem_260 core_arithmetic_eq_lem_25240 ht P fun j hj => by
      have := log_height_finrank_le_lem_62 j hj
      linarith
    have h4 : 0 ≤ max 0 (-P.nat_deg_exists_lem h_step_hyp_37566) + (e : ℤ) * P.nat_deg_exists_lem h_step_hyp_37566 := by
      have hm1 := le_max_left (0 : ℤ) (-P.nat_deg_exists_lem h_step_hyp_37566)
      have matrix_linear_eq_zero_lem_508 := le_max_right (0 : ℤ) (-P.nat_deg_exists_lem h_step_hyp_37566)
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 he with rfl | rfl
      · push_cast; linarith
      · push_cast; linarith
    have h5 : (0 : ℤ) ≤ n * (artinGaloisDef_498 convexMeasureDef_132 hs P + P.nat_deg_exists_lem (convexMeasureDef_132 i)) :=
      mul_nonneg (Nat.cast_nonneg _) (by linarith)
    have core_arithmetic_eq_lem_23628 : (0 : ℤ) ≤ n * (-P.nat_deg_exists_lem (core_arithmetic_eq_lem_25240 l) - artinGaloisDef_498 core_arithmetic_eq_lem_25240 ht P) :=
      mul_nonneg (Nat.cast_nonneg _) (by linarith)
    nlinarith
  have hG : ∀ T : Fin r × Fin r × Fin 2, ∃ G : List L, x (2 * (T.1 : ℕ) + 1) ≠ 0 →
      IsIntegral (Subring.closure ((algebraMap L Ω) '' {a | a ∈ G} ∪
        Set.range fun j : Fin r => x (2 * (j : ℕ) + 1) / x (2 * (T.1 : ℕ) + 1)))
        ((f : Ω) * x (2 * (T.2.1 : ℕ)) ^ n * τ ^ (T.2.2 : ℕ) / x (2 * (T.1 : ℕ) + 1) ^ n) := by
    intro T
    by_cases core_arithmetic_prop_lem_1342 : x (2 * (T.1 : ℕ) + 1) = 0
    · exact ⟨[], fun h => absurd core_arithmetic_prop_lem_1342 h⟩
    · obtain ⟨G, hG⟩ := abs_mem_lem_178 _ (hint T.1 T.2.1 T.2.2 (by have := T.2.2.2; omega) core_arithmetic_prop_lem_1342)
      exact ⟨G, fun _ => hG⟩
  choose G h_step_hyp_31806 using hG
  obtain ⟨h_mem_hyp_4352, h_step_hyp_51624⟩ : ∃ h_mem_hyp_4352 : List L, ∀ T, ∀ a ∈ G T, a ∈ h_mem_hyp_4352 :=
    ⟨(Finset.univ : Finset (Fin r × Fin r × Fin 2)).toList.flatMap G, fun T a ha =>
      List.mem_flatMap.2 ⟨T, Finset.mem_toList.2 (Finset.mem_univ _), ha⟩⟩
  have polynomial_rings_eq_lem_148 : ∀ l : ℕ, Subring.closure ((algebraMap L Ω) '' {a | a ∈ h_mem_hyp_4352} ∪
      Set.range fun j : Fin r => x (2 * (j : ℕ) + 1) / x (2 * l + 1)) ≤
      (Algebra.adjoin ℚ (Set.range fun u => if u % 2 = 0 then (fun i => algebraMap L Ω (h_mem_hyp_4352.getD i 0)) (u / 2)
        else core_arithmetic_prop_lem_2 r x u / x (2 * l + 1))).toSubring := by
    intro l
    rw [Subring.closure_le]
    rintro w (⟨a, ha, rfl⟩ | ⟨j, rfl⟩)
    · obtain ⟨k, hk, hka⟩ := List.getElem_of_mem ha
      refine Algebra.subset_adjoin ⟨2 * k, ?_⟩
      have h1 : (2 * k) % 2 = 0 := by omega
      have h2 : 2 * k / 2 = k := by omega
      simp [h1, h2, List.getElem?_eq_getElem hk, hka]
    · refine Algebra.subset_adjoin ⟨2 * (j : ℕ) + 1, ?_⟩
      have h1 : (2 * (j : ℕ) + 1) % 2 = 1 := by omega
      have h2 : 2 * (j : ℕ) + 1 < 2 * r := by have := j.2; omega
      simp [h1, core_arithmetic_prop_lem_2, h2]
  have h_eq_hyp_6184 : ∀ T : Fin r × Fin r × Fin 2, ∃ M : ℕ, x (2 * (T.1 : ℕ) + 1) ≠ 0 →
      CoreArithmeticNs156 M ((f : Ω) * x (2 * (T.2.1 : ℕ)) ^ n * τ ^ (T.2.2 : ℕ) / x (2 * (T.1 : ℕ) + 1) ^ n)
        (fun u => if u % 2 = 0 then (fun i => algebraMap L Ω (h_mem_hyp_4352.getD i 0)) (u / 2)
          else core_arithmetic_prop_lem_2 r x u / x (2 * (T.1 : ℕ) + 1)) := by
    intro T
    by_cases core_arithmetic_prop_lem_1342 : x (2 * (T.1 : ℕ) + 1) = 0
    · exact ⟨0, fun h => absurd core_arithmetic_prop_lem_1342 h⟩
    have h2 := artin_galois_prop_lem_24 (R₂ := Algebra.adjoin ℚ (Set.range fun u => if u % 2 = 0 then
        (fun i => algebraMap L Ω (h_mem_hyp_4352.getD i 0)) (u / 2) else core_arithmetic_prop_lem_2 r x u / x (2 * (T.1 : ℕ) + 1)))
      Subtype.val_injective (fun a => ⟨⟨a.1, polynomial_rings_eq_lem_148 _ (abs_le_lem_686 _ (h_step_hyp_51624 T) a.2)⟩, rfl⟩) (h_step_hyp_31806 T core_arithmetic_prop_lem_1342)
    obtain ⟨M, hM⟩ := (h_step_hyp_45622.ex _ _).1 h2
    exact ⟨M, fun _ => hM⟩
  choose M hM using h_eq_hyp_6184
  refine ⟨n, Finset.univ.sup M, fun i => h_mem_hyp_4352.getD i 0, ?_⟩
  unfold IsArtinGaloisExistsPred4
  refine ⟨(f : Ω), fun h0 => core_arithmetic_eq_zero_lem_46 (Subtype.ext h0), fun l hl i hi e he => ?_⟩
  by_cases core_arithmetic_prop_lem_1342 : x (2 * l + 1) = 0
  · exact Or.inl core_arithmetic_prop_lem_1342
  · exact Or.inr (h_step_hyp_45622.mono (Finset.le_sup (Finset.mem_univ ((⟨l, hl⟩, ⟨i, hi⟩, ⟨e, by omega⟩) :
      Fin r × Fin r × Fin 2))) (hM (⟨l, hl⟩, ⟨i, hi⟩, ⟨e, by omega⟩) core_arithmetic_prop_lem_1342))

end Arithmetic2.EffectiveForm
