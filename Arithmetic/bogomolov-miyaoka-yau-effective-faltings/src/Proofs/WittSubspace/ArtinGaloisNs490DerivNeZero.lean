import Proofs.WittSubspace.ArtinGaloisNs490ArtinGaloisNs20

noncomputable section

namespace Arithmetic2.MilnorWood.ArtinGaloisNs490

open NumberField Module Polynomial MeasureTheory Height IntermediateField
open scoped LaurentSeries ENNReal Real
open Arithmetic2.MilnorWood.Field Arithmetic2.MilnorWood.Genus

namespace WittSubspaceNs884

theorem deriv_ne_zero_lem_22 {F : Type} [Field F] (a : F) :
    LaurentSeries.derivative F (algebraMap F F⸨X⸩ a + HahnSeries.single 1 1) = 1 := by
  ext n
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, matrix_linear_le_lem_1900]
  simp only [HahnSeries.coeff_add, HahnSeries.coeff_single, HahnSeries.coeff_one, Nat.cast_one,
    Ring.choose_one_right]
  rcases eq_or_ne n 0 with rfl | h0
  · simp
  · rcases eq_or_ne n (-1) with rfl | h1
    · simp
    · have h2 : n + 1 ≠ 0 := by omega
      have h3 : n + 1 ≠ 1 := by omega
      simp [h0, h2, h3]

def artinGaloisDef_46 {F L M : Type} [Field F] [Field L] [Algebra F L] [AddCommGroup M] [Module L M]
    [Module F M] (CoreArithmeticNs646 : Derivation F L M) : Derivation ℤ L M where
  toFun := CoreArithmeticNs646
  map_add' := CoreArithmeticNs646.map_add
  map_smul' n x := by
    simp only [RingHom.id_apply]
    have h1 := int_smul_eq_zsmul (inferInstance : Module ℤ M) n (CoreArithmeticNs646 x)
    exact (map_zsmul CoreArithmeticNs646 n x).trans h1.symm
  map_one_eq_zero' := CoreArithmeticNs646.map_one_eq_zero
  leibniz' := CoreArithmeticNs646.leibniz

theorem witt_subspace_eq_lem_262 {F L M : Type} [Field F] [Field L] [Algebra F L] [AddCommGroup M] [Module L M]
    [Module F M] (CoreArithmeticNs646 : Derivation F L M) (f : L) :
    artinGaloisDef_46 CoreArithmeticNs646 f = CoreArithmeticNs646 f := rfl

theorem witt_subspace_eq_lem_1374 {F : Type} [Field F] (A : Subalgebra F F⸨X⸩) :
    Arithmetic2.MilnorWood.extend_2 A F = A := by
  have : (fun y : F⸨X⸩ => y.map (algebraMap F F)) = id := by
    funext y; ext n; simp
  simp only [Arithmetic2.MilnorWood.extend_2, this, Set.image_id]
  exact Algebra.adjoin_eq _

theorem val_lt_of_ideal_prime_lem_2 {F : Type} [Field F] (w : AbsoluteValue F ℝ) (O : ValuationSubring F⸨X⸩)
    (hO : ∀ c, algebraMap F F⸨X⸩ c ∈ O ↔ w c ≤ 1) (a : F) (ha : w a < 1) :
    O.valuation (algebraMap F F⸨X⸩ a) < 1 := by
  refine lt_of_le_of_ne ((O.valuation_le_one_iff _).2 ((hO a).2 ha.le)) fun h1 => ?_
  have ha0 : a ≠ 0 := by rintro rfl; simp at h1
  have hinv : algebraMap F F⸨X⸩ a⁻¹ ∈ O := by
    rw [← O.valuation_le_one_iff, map_inv₀, map_inv₀, h1, inv_one]
  have h2 := (hO _).1 hinv
  rw [map_inv₀, inv_le_one₀ (w.pos ha0)] at h2
  linarith

end WittSubspaceNs884

theorem witt_subspace_eq_lem_168 : IsWittSubspaceEqPred1470 := by
  intro h_step_hyp_10566 polynomialRingsDef_528 matrix_linear_nonempty_lem_12 gen red abs_eq_zero_lem_442 idealMatrixDetDef witt_subspace_le_lem_1198 sum F _ _ e R G N a b p hN hR h_eq_hyp_8004 hb hab hp diff_on_diff_exists_lem_8
  set G' := G.map (Int.castRingHom F) with hG'
  obtain ⟨K, _, _, x, y, h_step_hyp_40516⟩ := polynomialRingsDef_528 F G'
  have h_step_hyp_58940 : ArtinGaloisNs20 (e + 1) G' := h_eq_hyp_8004 F (by exact_mod_cast hN)
  have hgen : IsFinrankEventuallyPred F K (e + 1) := gen F K (e + 1) G' x y h_step_hyp_58940 h_step_hyp_40516
  have hb2 : b ^ 2 = G'.eval a := by
    rw [hab, Polynomial.aeval_def, hG', Polynomial.eval_map, algebraMap_int_eq]
  obtain ⟨j, hj⟩ := matrix_linear_nonempty_lem_12 F K G' x y h_step_hyp_58940.1 h_step_hyp_58940.2.1 (by rw [h_step_hyp_58940.2.2.1]; omega) h_step_hyp_40516 a b hb hb2
  have ht : ∃ t, (j t).order = 1 := ⟨x - algebraMap F K a, by
    rw [map_sub, hj.1, AlgHom.commutes, add_sub_cancel_left, HahnSeries.order_single one_ne_zero]⟩
  obtain ⟨hpc, h_step_hyp_26672⟩ := h_step_hyp_10566.core_arithmetic_le_lem_5394 F K (e + 1) j (Nat.succ_pos e) hgen ht
  refine ⟨regularOff j, hpc,
    fun w h_le_hyp_9900 hws => h_step_hyp_26672 w hws (red F K (e + 1) G N x y w h_eq_hyp_8004 h_le_hyp_9900 h_step_hyp_40516), fun h hle => ?_⟩
  rw [WittSubspaceNs884.witt_subspace_eq_lem_1374] at hle
  have core_arithmetic_prop_lem_2620 : ∀ f : K, j f ∈ Subfield.closure (regularOff j : Set F⸨X⸩) := by
    intro f
    obtain ⟨c, hc0, hc, hcf⟩ := (h_step_hyp_10566.card_le_of_prime_lem_16 F K (e + 1) j hgen ht).2.2 f
    have h1 : j c ∈ regularOff j := Algebra.subset_adjoin ⟨c, hc, rfl⟩
    have h2 : j (c * f) ∈ regularOff j := Algebra.subset_adjoin ⟨c * f, hcf, rfl⟩
    have hjc : j c ≠ 0 := (map_ne_zero j).mpr hc0
    have : j f = j (c * f) / j c := by rw [map_mul]; field_simp
    rw [this]
    exact Subfield.div_mem _ (Subfield.subset_closure h2) (Subfield.subset_closure h1)
  have polynomial_rings_eq_lem_148 : Subfield.closure {j x, j y} ≤ Subfield.closure (regularOff j : Set F⸨X⸩) := by
    rw [Subfield.closure_le]
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    exacts [core_arithmetic_prop_lem_2620 x, core_arithmetic_prop_lem_2620 y]
  obtain ⟨CoreArithmeticNs646, hD0⟩ := abs_eq_zero_lem_442 F
  have h_coeff_ne_zero_hyp_14 : WittSubspaceNs884.artinGaloisDef_46 CoreArithmeticNs646 (j x) = 1 := by
    rw [WittSubspaceNs884.witt_subspace_eq_lem_262, hD0, hj.1, WittSubspaceNs884.deriv_ne_zero_lem_22]
  have hY : j y ≠ 0 := by
    intro h0
    have := hj.2.2.1
    rw [h0, HahnSeries.coeff_zero] at this
    exact hb this.symm
  have h_mem_hyp_2592 : j y ^ 2 = G.eval₂ (Int.castRingHom F⸨X⸩) (j x) := by
    rw [← map_pow, h_step_hyp_40516.2.1, ← Polynomial.aeval_algHom_apply, hG', Polynomial.aeval_def,
      Polynomial.eval₂_map]
    congr 1
    exact RingHom.ext_int _ _
  have h_step_hyp_26368 : ∀ q : F[X], q.natDegree + 1 ≤ e + 1 →
      IsPluriform 1 (regularOff j) (j (aeval x q / y)) ∧
        (j (aeval x q / y)).coeff 0 = q.eval a / b :=
    fun q hq => idealMatrixDetDef F K (e + 1) G' q x y a b j h_step_hyp_58940 h_step_hyp_40516 hgen hj hq
  let η : InfinitePlace F → F⸨X⸩ := fun v => j (aeval x (p v) / y)
  let h_fin_place_finite_hyp_12 : FinitePlace F → F[X] := fun v => if v a < 1 then C (R : F) else C (R : F) * X ^ e
  let θ : FinitePlace F → F⸨X⸩ := fun v => j (aeval x (h_fin_place_finite_hyp_12 v) / y)
  have h_diff_hyp_96 : ∀ v, (h_fin_place_finite_hyp_12 v).natDegree + 1 ≤ e + 1 := by
    intro v
    simp only [h_fin_place_finite_hyp_12]
    split_ifs
    · simp
    · have := Polynomial.natDegree_C_mul_X_pow_le (R : F) e
      omega
  have h_ne_zero_hyp_2022 : ∀ v, (θ v).coeff 0 = R * (if v a < 1 then 1 else a ^ e) / b := by
    intro v
    rw [(h_step_hyp_26368 _ (h_diff_hyp_96 v)).2]
    simp only [h_fin_place_finite_hyp_12]
    split_ifs <;> simp
  have hη : ∀ v, IsPluriform 1 (regularOff j) (η v) ∧ (η v).coeff 0 ≠ 0 ∧
      ∀ σ, InfinitePlace.mk σ = v → HasUnitMass 1 (regularOff j) (η v) σ := by
    intro v
    obtain ⟨IsPolyCoeffNatDegLePred6, coeff_ne_zero_of_val_lem, hm⟩ := hp v
    have hq : (p v).natDegree + 1 ≤ e + 1 := by omega
    obtain ⟨h1, h2⟩ := h_step_hyp_26368 _ hq
    refine ⟨h1, by rw [h2]; exact div_ne_zero coeff_ne_zero_of_val_lem hb, fun σ hσ => ?_⟩
    apply witt_subspace_le_lem_1198 F K (e + 1) G' (p v) x y a b j h_step_hyp_58940 h_step_hyp_40516 hgen hj hq σ
    rw [hG', Polynomial.map_map, RingHom.ext_int (σ.comp (Int.castRingHom F)) (Int.castRingHom ℂ)]
    exact hm σ hσ
  have hθ : ∀ v : FinitePlace F, IsPluriform 1 (regularOff j) (θ v) ∧ (θ v).coeff 0 ≠ 0 ∧
      IsIntegralForm 1 (regularOff j) (θ v) v.1 := by
    intro v
    refine ⟨(h_step_hyp_26368 _ (h_diff_hyp_96 v)).1, ?_, fun O hO => ?_⟩
    · rw [h_ne_zero_hyp_2022]
      have hR' : (R : F) ≠ 0 := by exact_mod_cast hR
      split_ifs with core_arithmetic_eq_lem_15176
      · simpa using div_ne_zero hR' hb
      · have ha : a ≠ 0 := by
          rintro rfl
          exact core_arithmetic_eq_lem_15176 (by simp)
        exact div_ne_zero (mul_ne_zero hR' (pow_ne_zero _ ha)) hb
    · obtain ⟨val_fld_1682, polynomial_rings_mem_of_mvpoly_poly_lem_170⟩ := diff_on_diff_exists_lem_8 F⸨X⸩ (WittSubspaceNs884.artinGaloisDef_46 CoreArithmeticNs646) O (j x) (j y) hY h_mem_hyp_2592
      simp only [pow_one]
      by_cases core_arithmetic_eq_lem_15176 : v a < 1
      · obtain ⟨u, hu, zmodDef_48⟩ := polynomial_rings_mem_of_mvpoly_poly_lem_170 (WittSubspaceNs884.val_lt_of_ideal_prime_lem_2 v.1 O hO a core_arithmetic_eq_lem_15176)
        refine ⟨u, polynomial_rings_eq_lem_148 hu, ?_⟩
        rw [h_coeff_ne_zero_hyp_14, mul_one, WittSubspaceNs884.witt_subspace_eq_lem_262, hD0] at zmodDef_48
        convert zmodDef_48 using 2
        simp [θ, h_fin_place_finite_hyp_12, core_arithmetic_eq_lem_15176]
      · obtain ⟨u, hu, zmodDef_48⟩ := val_fld_1682
        refine ⟨u, polynomial_rings_eq_lem_148 hu, ?_⟩
        rw [h_coeff_ne_zero_hyp_14, mul_one, WittSubspaceNs884.witt_subspace_eq_lem_262, hD0] at zmodDef_48
        convert zmodDef_48 using 2
        simp [θ, h_fin_place_finite_hyp_12, core_arithmetic_eq_lem_15176]
  obtain ⟨hfin, hsum⟩ := sum F a b e R (fun v => (θ v).coeff 0) hb hR h_ne_zero_hyp_2022
  have key := hle η θ hη hθ hfin
  have e1 : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v ((η v).coeff 0)) =
      ∑ v : InfinitePlace F, (v.mult : ℝ) * (Real.log (v ((p v).eval a)) - Real.log (v b)) := by
    refine Finset.sum_congr rfl fun v _ => ?_
    have hq : (p v).natDegree + 1 ≤ e + 1 := by have := (hp v).1; omega
    rw [(h_step_hyp_26368 _ hq).2, map_div₀, Real.log_div (InfinitePlace.pos_iff.2 (hp v).2.1).ne'
      (InfinitePlace.pos_iff.2 hb).ne']
  have e2 : ∑ v : InfinitePlace F, (v.mult : ℝ) * (Real.log (v ((p v).eval a)) - e * log⁺ (v a)) =
      ∑ v : InfinitePlace F, (v.mult : ℝ) * (Real.log (v ((p v).eval a)) - Real.log (v b)) +
        ∑ v : InfinitePlace F, (v.mult : ℝ) * (Real.log (v b) - e * log⁺ (v a)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e2]
  rw [e1] at key
  linarith

end Arithmetic2.MilnorWood.ArtinGaloisNs490
