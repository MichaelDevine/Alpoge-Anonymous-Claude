import Proofs.PolynomialRings.MatrixLinearNs1998InjTypeclass
import Proofs.CoreArithmetic.CoreArithmeticNs1282CoreArithmeticNs428

set_option autoImplicit false
namespace PolynomialRingsNs1080.CoreArithmeticNs1282
open MatrixLinearNs1998

theorem core_arithmetic_eq_lem_18274 : IsPolynomialRingsIffPred30 := by
  intro Γ ι _ κ _ n
  refine ⟨core_arithmetic_iff_lem_652.2 core_arithmetic_exists_lem_436, fun h => core_arithmetic_iff_lem_652.2 (core_arithmetic_eq_lem_15446 h), fun h => ⟨core_arithmetic_iff_lem_652.2 (core_arithmetic_iff_lem_652.1 h).opt, fun h' => core_arithmetic_iff_lem_652.2 ((core_arithmetic_iff_lem_652.1 h).polynomial_rings_eq_lem_74 h'),
    fun h' => ⟨core_arithmetic_iff_lem_652.2 ((core_arithmetic_iff_lem_652.1 h).sum_prod_mem_of_mvpoly_poly_lem (core_arithmetic_iff_lem_652.1 h')), core_arithmetic_iff_lem_652.2 ((core_arithmetic_iff_lem_652.1 h).core_arithmetic_prop_lem_8 (core_arithmetic_iff_lem_652.1 h'))⟩⟩, fun _ => .rfl,
    fun v => derivDef (u := fun a => InjTypeclass.cd (v a).1) (v := fun a => InjTypeclass.cd (v a).2), fun w i h h' => ?_,
    fun v h => ⟨convexMeasureDef_34 Primrec.succ h, (convexMeasureDef_34 mvpoly_poly_coeff_ne_zero_lem h :), (convexMeasureDef_34 card_abs_prod_le_lem h :), fun v' h' => ?_, fun A h' => deriv_eq_lem_18 core_arithmetic_eq_zero_lem_70 h' h⟩, _, Primrec.const 0, fun _ => rfl⟩
  · obtain ⟨g, p, q⟩ := deriv_eq_lem_18 (core_arithmetic_eq_lem_8710 0) h h'
    exact ⟨g, p, fun a => (core_arithmetic_exists_lem_24 (InjTypeclass.cd ∘ w a) (i a)).trans (q a)⟩
  · obtain ⟨g, p, q⟩ := h
    obtain ⟨g', p', q'⟩ := h'
    exact ⟨_, Primrec.eq.comp p p', fun a => by rw [← q, ← q']; exact InjTypeclass.inj.eq_iff.symm⟩

end PolynomialRingsNs1080.CoreArithmeticNs1282
