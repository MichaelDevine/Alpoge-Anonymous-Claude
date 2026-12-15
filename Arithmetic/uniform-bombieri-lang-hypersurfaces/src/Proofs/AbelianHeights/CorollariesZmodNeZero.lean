module
public import Proofs.AbelianHeights.CorollariesAbsZmodPred12
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart17

@[expose] public section

namespace Corollaries

open IsDedekindDomain NumberField WeierstrassCurve Module

private theorem zmod_ne_zero_of_prime_lem_18 (p : ℕ) [Fact p.Prime] (c : Option (ZMod p))
    (k : (ZMod p)ˣ) : (k : ZMod p) • IsAbsZmodPropPred12 p c ≠ 0 := by
  intro h
  cases c with
  | none => simpa [IsAbsZmodPropPred12] using congrFun h 1
  | some t => simpa [IsAbsZmodPropPred12] using congrFun h 0

private theorem zmod_eq_of_prime_lem_54 (p : ℕ) [Fact p.Prime] :
    Set.BijOn (fun coreArithmeticDef_926 : Option (ZMod p) × (ZMod p)ˣ => (coreArithmeticDef_926.2 : ZMod p) • IsAbsZmodPropPred12 p coreArithmeticDef_926.1)
      Set.univ (Finset.univ.erase (0 : Fin 2 → ZMod p) : Set (Fin 2 → ZMod p)) := by
  refine ⟨fun coreArithmeticDef_926 _ => ?_, fun coreArithmeticDef_926 _ h_computable_hyp_40 _ h => ?_, fun v core_arithmetic_eq_lem_15176 => ?_⟩
  · simpa using zmod_ne_zero_of_prime_lem_18 p coreArithmeticDef_926.1 coreArithmeticDef_926.2
  · obtain ⟨c, k⟩ := coreArithmeticDef_926
    obtain ⟨c', k'⟩ := h_computable_hyp_40
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    rcases c with _ | t <;> rcases c' with _ | t' <;>
      simp only [IsAbsZmodPropPred12, Fin.isValue, Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul, mul_zero,
        mul_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, Prod.mk.injEq, true_and,
        reduceCtorEq, false_and, Units.ne_zero, Option.some.injEq] at h0 h1 ⊢
    · exact Units.ext h1
    · exact k'.ne_zero h0.symm
    · exact ⟨mul_left_cancel₀ k'.ne_zero (h0 ▸ h1), Units.ext h0⟩
  · have abs_sum_le_lem_246 : v ≠ 0 := by simpa using core_arithmetic_eq_lem_15176
    by_cases h0 : v 0 = 0
    · have h1 : v 1 ≠ 0 := by
        intro h1
        exact abs_sum_le_lem_246 (funext fun i => by fin_cases i <;> simp [h0, h1])
      refine ⟨(none, Units.mk0  (v 1) h1), Set.mem_univ _, funext fun i => ?_⟩
      fin_cases i <;> simp [IsAbsZmodPropPred12, h0]
    · refine ⟨(some (v 1 / v    0), Units.mk0 (v 0) h0), Set.mem_univ _, funext fun i => ?_⟩
      fin_cases i <;> simp [IsAbsZmodPropPred12, mul_div_cancel₀ _ h0]

open Classical in
private theorem zmod_iff_of_prime_lem_4 {F : Type} [Field F]
    {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {e : (Fin 2 → ZMod p) →+ SchemesCurvesStruct92 W}
    (he : IsInjZmodEqZeroPred W p e) (T : SchemesCurvesStruct92 W) :
    T ∈ (Finset.univ.erase (0 : Fin 2 → ZMod p)).image e ↔ p • T = 0 ∧ T ≠ 0 := by
  constructor
  · intro hT
    obtain ⟨v, core_arithmetic_eq_lem_15176, rfl⟩ := Finset.mem_image.mp hT
    refine ⟨?_, fun h => Finset.ne_of_mem_erase core_arithmetic_eq_lem_15176 (he.1 (h.trans (map_zero e).symm))⟩
    rw [← map_nsmul, show p • v = 0 from funext fun i => by simp, map_zero]
  · rintro ⟨h1, h2⟩
    obtain ⟨v, rfl⟩ := AddMonoidHom.mem_range.mp (he.2 T h1)
    exact Finset.mem_image.mpr ⟨v, Finset.mem_erase.mpr
      ⟨fun h => h2 (by rw [h, map_zero]), Finset.mem_univ _⟩, rfl⟩

open Classical in
private theorem prod_zmod_mem_of_prime_lem_2 {F : Type} [Field F]
    {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime]
    {e e' : (Fin 2 → ZMod p) →+ SchemesCurvesStruct92 W}
    (he : IsInjZmodEqZeroPred W p e) (matrix_linear_eq_zero_lem_1192 : IsInjZmodEqZeroPred W p e') :
    ∏ v ∈ Finset.univ.erase (0 : Fin 2 → ZMod p), abelianHeightsDef_502 _ p (e v) =
      ∏ v ∈ Finset.univ.erase (0 : Fin 2 → ZMod p), abelianHeightsDef_502 _ p (e' v) := by
  rw [← Finset.prod_image he.1.injOn, ← Finset.prod_image matrix_linear_eq_zero_lem_1192.1.injOn]
  congr 1
  ext T
  rw [zmod_iff_of_prime_lem_4 he, zmod_iff_of_prime_lem_4 matrix_linear_eq_zero_lem_1192]

open Classical in
private theorem zmod_prop_of_prime_prod_lem {F : Type} [Field F]
    {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {e : (Fin 2 → ZMod p) →+ SchemesCurvesStruct92 W}
    (he : IsInjZmodEqZeroPred W p e) :
    ∏ v ∈ Finset.univ.erase (0 : Fin 2 → ZMod p), abelianHeightsDef_502 _ p (e v) =
      ∏ c : Option (ZMod p), abelianHeightsDef_502 (W.baseChange (AlgebraicClosure F)) p
        (e (IsAbsZmodPropPred12 p c)) ^ (p - 1) := by
  have h_step_hyp_30152 (u : Fin 2 → ZMod p) (hu : u ≠ 0) : addOrderOf (e u) = p := by
    refine addOrderOf_eq_prime ?_ fun h => hu (he.1 (h.trans (map_zero e).symm))
    rw [← map_nsmul, show p • u = 0 from funext fun i => by simp, map_zero]
  have hk (c : Option (ZMod p)) (k : (ZMod p)ˣ) :
      abelianHeightsDef_502 _ p (e ((k : ZMod p) • IsAbsZmodPropPred12 p c)) = abelianHeightsDef_502 _ p (e (IsAbsZmodPropPred12 p c)) := by
    have hc : IsAbsZmodPropPred12 p c ≠ 0 := by simpa using zmod_ne_zero_of_prime_lem_18 p c 1
    refine abelian_heights_eq_lem_324 _ _ p _ _ Fact.out (h_step_hyp_30152 _ hc)
      (h_step_hyp_30152 _ (zmod_ne_zero_of_prime_lem_18 p c k))
      (AddSubgroup.mem_zmultiples_iff.mpr ⟨(k : ZMod p).val, ?_⟩)
    rw [natCast_zsmul, ← map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
  have hb := zmod_eq_of_prime_lem_54 p
  rw [← Finset.prod_nbij (s := Finset.univ) (fun coreArithmeticDef_926 => (coreArithmeticDef_926.2 : ZMod p) • IsAbsZmodPropPred12 p coreArithmeticDef_926.1)
    (fun coreArithmeticDef_926 _ => hb.mapsTo (Set.mem_univ coreArithmeticDef_926)) (by simpa using hb.injOn) (by simpa using hb.surjOn)
    (fun _ _ => rfl), Finset.univ_product_univ.symm, Finset.prod_product]
  simp only [hk, Finset.prod_const, Finset.card_univ, ZMod.card_units]

open Classical in
theorem zmod_eq_of_prime_prod_lem (h_step_hyp_44922 : PrimeProdZmodStruct) {F : Type} [Field F] [NumberField F]
    (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime] (hΔ : W.Δ ≠ 0) (hp : 3 ≤ p)
    (e : (Fin 2 → ZMod p) →+ SchemesCurvesStruct92 W) (he : IsInjZmodEqZeroPred W p e) :
    (p : AlgebraicClosure F) ^ (12 * (p - 1)) * ∏ c : Option (ZMod p),
      abelianHeightsDef_502 (W.baseChange (AlgebraicClosure F)) p (e (IsAbsZmodPropPred12 p c)) ^ (p - 1) = 1 := by
  obtain ⟨e', matrix_linear_eq_zero_lem_1192, mvpoly_poly_tot_deg_le_lem_206⟩ := h_step_hyp_44922 F W p hΔ hp
  rw [← zmod_prop_of_prime_prod_lem he, prod_zmod_mem_of_prime_lem_2 he matrix_linear_eq_zero_lem_1192]
  exact mvpoly_poly_tot_deg_le_lem_206

end Corollaries
