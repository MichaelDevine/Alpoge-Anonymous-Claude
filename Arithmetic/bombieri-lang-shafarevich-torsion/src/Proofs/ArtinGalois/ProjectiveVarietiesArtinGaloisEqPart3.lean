import Proofs.CoreArithmetic.ProjectiveVarietiesCoreArithmeticNs14
import Proofs.MatrixLinear.MatrixLinearNs1832LogCardSum

set_option autoImplicit false

namespace ProjectiveVarieties

theorem artin_galois_eq_lem_3726 : CoreArithmeticNs14 → CoreArithmeticStruct16 → IsPolynomialRingsIffPred42 → MvpolyPolyCoeffStruct := fun o _ _ N n d a b E J _ _ _ G hG hM => by
  obtain ⟨R, _, _, l, x, hl, ht, hS⟩ := MatrixLinearNs1832.core_arithmetic_nonempty_lem o.sat (gen G) hM
  obtain ⟨e, γ, hγ⟩ := hM.canonical
  have hγ' := ((o.sat N E (gen G)).2.2.2.2.2.1 n a b e γ).1 hγ
  obtain ⟨S, hb⟩ := MatrixLinearNs1832.MatrixLinearStruct10 (n := n) o.sat o.gen o.val_fld_4424 o.derive x l hl G hG hS ht fun hx => by
    obtain ⟨w, c, h1, h2, -⟩ := hγ'.2 R _ x hx.1 hx.2
    exact ⟨w, h1, h2⟩
  obtain ⟨D, hD⟩ := (o.val_fld_4424 E R).2.1 n _ hb.1
  refine ⟨R, inferInstance, inferInstance, l, S, x, D, ⟨fun h => ?_, hS⟩, hl, ht, ?_, hb, hD⟩
  · simpa [hl] using congrFun h l
  · rw [← ht]
    exact IntermediateField.fg_adjoin_of_finite (Set.finite_range x)

end ProjectiveVarieties
