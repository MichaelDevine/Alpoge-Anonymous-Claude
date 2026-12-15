import Proofs.CoreArithmetic.ProjectiveVarietiesCoreArithmetic590
import Proofs.CoreArithmetic.ProjectiveVarietiesCoreArithmeticNs14

namespace ProjectiveVarieties

theorem core_arithmetic_eq_lem_20722 : SmoothHypersurfaces.CoreArithmeticStruct220 ∧ NormStruct10 :=
  have z := SmoothHypersurfaces.core_arithmetic_eq_lem_19960
  have y := SmoothHypersurfaces.core_arithmetic_prop_lem_590
  have f := SmoothHypersurfaces.core_arithmetic_prop_lem_2436
  have ev := y.val_fld_898 z.IsMvpolyPolyAbsEventuallyPred z.val_fld_860 z.val_fld_6496 z.val_fld_4980 f.val_fld_4424
  have be := y.below z.val_fld_5198 z.val_fld_5348 (y.nat_deg_ne_zero_of_coeff_lem z.val_fld_3974)
  ⟨⟨y.val_fld_6454 z.compactness, y.val_fld_2244 z.val_fld_5374,
    y.val_fld_328 z.core_arithmetic_eq_lem_18594 (y.reg z.evaluation f.val_fld_4424) y.val_fld_3238, y.submoduleSubmoduleDef_18 z.val_fld_3556 f.val_fld_4424,
    y.val_fld_1978 z.polynomial_rings_eq_lem_3246 z.val_fld_390 ev (y.val_fld_6024 z.val_fld_3118) be y.absDef_402⟩,
    core_arithmetic_prop_lem_590.val_fld_1978 z.polynomial_rings_eq_lem_3246 z.val_fld_390 ev (core_arithmetic_prop_lem_590.val_fld_6024 z.val_fld_3118) be y.absDef_402⟩

theorem core_arithmetic_eq_lem_15082 : CoreArithmeticNs14 := core_arithmetic_prop_lem_2386 SmoothHypersurfaces.core_arithmetic_prop_lem_2436 core_arithmetic_eq_lem_20722.1 (SmoothHypersurfaces.CoreArithmeticNs3214.core_arithmetic_eq_lem_18732 SmoothHypersurfaces.CoreArithmeticNs3214.core_arithmetic_eq_lem_22030) core_arithmetic_eq_lem_20722.2 core_arithmetic_prop_lem_764 core_arithmetic_prop_lem_2436 core_arithmetic_prop_lem_3072

end ProjectiveVarieties
