import Proofs.ArtinGalois.MatrixLinearNs1896ContainsSpecialLinear
import Proofs.ArtinGalois.MatrixLinearNs1896DegreeConvexMeasureEq
import Proofs.CoreArithmetic.CoreArithmeticNs3662ValuesLogIff4

noncomputable section

namespace Arithmetic2.Parshin.MatrixLinearNs1896

open Module CoreArithmeticNs3662 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

theorem artin_galois_eq_lem_9820 : IsCoreArithmeticEqPred184 := by
  intro ⟨_, hA⟩ hG hL hM L Ω K _ _ _ _ _ t x ht hx B hB W _ _ _ G D c ch hc A
  have := hx.closed
  obtain ⟨g1, g2⟩ := hG Ω K x hx W G
  rw [hc.span] at g1 g2
  obtain ⟨s, rfl⟩ := IsNoetherian.noetherian A
  induction s using Finset.induction_on with
  | empty => simp [hc.bot.1, artin_galois_prop_lem_1338 hA hx]
  | insert w s _ ih =>
  rw [Finset.coe_insert]
  by_cases hw : w ∈ Submodule.span K (s : Set W)
  · rwa [Submodule.span_insert_eq_span hw]
  rw [Submodule.span_insert, sup_comm]
  generalize Submodule.span K (s : Set W) = A at ih hw
  obtain ⟨M, hS⟩ := (hL L Ω K t x ht hx W G A w).1 hc.span hw
  obtain ⟨f, linear_recurrence_eq_lem_96, f1⟩ := LinearMap.exists_extend_of_notMem (0 : A →ₗ[K] K) hw 1
  have coreArithmeticDef_1330 : ∀ z ∈ A, f z = 0 := fun z hz => LinearMap.congr_fun linear_recurrence_eq_lem_96 ⟨z, hz⟩
  have abs_exists_lem_394 : w ∈ A ⊔ K ∙ w := Submodule.mem_sup_right (Submodule.mem_span_singleton_self w)
  have dec : ∀ v ∈ A ⊔ K ∙ w, ∃ z ∈ A, v = f v • w + z := fun v core_arithmetic_eq_lem_15176 => by
    obtain ⟨z, hz, y, hy, rfl⟩ := Submodule.mem_sup.1 core_arithmetic_eq_lem_15176
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
    exact ⟨z, hz, by simp [coreArithmeticDef_1330 z hz, f1, add_comm]⟩
  have ker : (A ⊔ K ∙ w) ⊓ LinearMap.ker f = A := le_antisymm (fun v core_arithmetic_eq_lem_15176 => by
    obtain ⟨z, hz, e⟩ := dec v core_arithmetic_eq_lem_15176.1
    rwa [e, LinearMap.mem_ker.1 core_arithmetic_eq_lem_15176.2, zero_smul, zero_add]) fun z hz => ⟨Submodule.mem_sup_left hz, coreArithmeticDef_1330 z hz⟩
  have im : ∀ a, a ∈ (A ⊔ K ∙ w).map f := fun a => ⟨a • w, Submodule.smul_mem _ _ abs_exists_lem_394, by simp [f1]⟩
  have hU := submodule_deg_le_lem hA hx g1 (le_top : A ⊔ K ∙ w ≤ ⊤)
  obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := (hA.degree Ω K x hx W K K).schemes_curves_prop_lem_1224 _ f _ hU
  obtain ⟨matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_1208⟩ := (hA.degree Ω K x hx K K K).line _ _ 1 witt_subspace_eq_lem_336 (im 1) one_ne_zero
  have e1 : (A ⊔ K ∙ w).map f = K ∙ (1 : K) :=
    le_antisymm (fun a _ => Submodule.mem_span_singleton.2 ⟨a, by simp⟩) fun a _ => im a
  have polynomial_rings_iff_lem_218 := hM L Ω K t x ht hx B hB M (fun p => (coreArithmeticDef_68 (expDef_2 p.1 (G : Set W)) f (A ⊔ K ∙ w) 1)⁻¹) fun p u hu => by
    have iso := p.1.isEquiv_valuation_valuationSubring
    have coreArithmeticDef_2634 : ∀ v, v ∈ convex_measure_mem_lem_12 p.1.valuationSubring 1 (G : Set W) ↔ expDef_2 p.1 (G : Set W) v ≤ 1 := fun v => by
      simp only [mvpoly_poly_weighted_homog_iff_lem, g2 p v trivial, iso.le_one_iff_le_one]
    have st : ∀ a, p.1 a * coreArithmeticDef_68 (expDef_2 p.1 (G : Set W)) f (A ⊔ K ∙ w) 1 ≤ 1 ↔ p.1 a ≤ p.1 u := fun a => by
      rw [iso a u, hu, ← hS.2 _ (fun l => p.artin_galois_exists_lem_4 _) a, ← matrix_linear_eq_zero_lem_1018 (witt_subspace_eq_lem_336.1 p) a (im 1), smul_eq_mul, mul_one]
      refine ⟨fun h => ?_, fun ⟨z, hz, h⟩ => ?_⟩
      · obtain ⟨v, core_arithmetic_eq_lem_15176, rfl, e⟩ := ((hA.norm K W K p.1).prop_fld_1910 _ f _ (hU.1 p)).2 a (im a)
        obtain ⟨z, hz, e'⟩ := dec v core_arithmetic_eq_lem_15176
        exact ⟨z, hz, e' ▸ (coreArithmeticDef_2634 v).2 (e.trans_le h)⟩
      · have := matrix_linear_le_lem_744 (ν := expDef_2 p.1 (G : Set W)) f (add_mem (Submodule.smul_mem _ a abs_exists_lem_394) (Submodule.mem_sup_left hz))
        rw [show f (a • w + z) = a by simp [f1, coreArithmeticDef_1330 z hz]] at this
        exact this.trans ((coreArithmeticDef_2634 _).1 h)
    obtain ⟨a, a0, ha⟩ := artin_galois_ne_zero_lem_410 (witt_subspace_eq_lem_336.1 p) (im 1) one_ne_zero
    have a1 : p.1 a ≠ 0 := by simpa using a0
    beta_reduce at ha
    rw [← ha] at st ⊢
    refine le_antisymm ?_ (map_inv₀ p.1 a ▸ (st a⁻¹).1 (by simp [a1]))
    rw [← one_div, le_div_iff₀ (zero_lt_iff.2 a1)]
    exact (st u).2 le_rfl
  have e2 : (fun p : ArtinGaloisDefsNs6 Ω x => matrixLinearDef_900 (coreArithmeticDef_68 (expDef_2 p.1 (G : Set W)) f (A ⊔ K ∙ w) 1)⁻¹) =
      (-1 : ℝ) • fun p => matrixLinearDef_900 (coreArithmeticDef_68 (expDef_2 p.1 (G : Set W)) f (A ⊔ K ∙ w) 1) := funext fun p => by simp [log_le_lem_40]
  rw [e2, (hA.mean Ω K x hx).val_fld_2324.smul _ _ matrix_linear_ne_zero_lem_334] at polynomial_rings_iff_lem_218
  have matrix_linear_eq_lem_9940 := (hc.step A w M hS).1.right hB (convex_measure_eq_lem_120 K t)
  rw [map_sub, map_sub] at matrix_linear_eq_lem_9940
  rw [ker, e1, core_arithmetic_exists_lem_1208, submoduleDef_186] at core_arithmetic_exists_lem_182
  rw [Submodule.finrank_sup_span_singleton hw]
  push_cast
  linarith

end Arithmetic2.Parshin.MatrixLinearNs1896
