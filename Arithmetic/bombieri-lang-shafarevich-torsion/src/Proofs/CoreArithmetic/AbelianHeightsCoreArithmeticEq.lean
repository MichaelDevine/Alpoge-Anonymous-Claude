module
public import Proofs.PolynomialRings.AbelianHeightsMvpolyPolyTot
public import Proofs.CoreArithmetic.AbelianHeightsCoreArithmeticEqPart31

@[expose] public section

namespace Arithmetic2.AbelianHeights

theorem core_arithmetic_eq_lem_18792 : Primrec₂ fun a b : ℕ => a ^ b :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

theorem core_arithmetic_eq_lem_10010 : Primrec polynomialRingsDef_918 :=
  core_arithmetic_eq_lem_18792.comp (Primrec.nat_add.comp Primrec.id (Primrec.const 2)) (Primrec.const 2)

theorem core_arithmetic_eq_lem_20102 : Primrec polynomialRingsDef_102 :=
  Primrec.nat_mul.comp (Primrec.const 8)
    (core_arithmetic_eq_lem_18792.comp (Primrec.nat_add.comp Primrec.id (Primrec.const 2)) (Primrec.const 3))

theorem core_arithmetic_eq_lem_25762 : Primrec polynomialRingsDef_1198 :=
  Primrec.nat_mul.comp (Primrec.const 2)
    (core_arithmetic_eq_lem_18792.comp (Primrec.nat_add.comp Primrec.id (Primrec.const 1)) (Primrec.const 4))

theorem core_arithmetic_eq_lem_11696 : Primrec₂ polynomialRingsDef_476 :=
  Primrec.nat_mul.comp Primrec.snd
    (Primrec.nat_add.comp (Primrec.nat_add.comp (core_arithmetic_eq_lem_25762.comp Primrec.fst)
      Primrec.fst) (Primrec.const 1))

theorem core_arithmetic_eq_lem_11478 : Primrec₂ polynomialRingsDef_62 :=
  Primrec.nat_add.comp
    (Primrec.nat_add.comp Primrec.snd
      (Primrec.nat_mul.comp
        (Primrec.nat_add.comp
          (Primrec.nat_add.comp
            (Primrec.nat_add.comp
              (Primrec.nat_add.comp (core_arithmetic_eq_lem_25762.comp Primrec.fst) Primrec.fst)
              (Primrec.const 1))
            core_arithmetic_eq_lem_11696)
          Primrec.snd)
        Primrec.snd))
    (Primrec.nat_mul.comp Primrec.snd Primrec.fst)

theorem computable_prop_lem_6 {T : ℕ → ℕ} (hT : Computable T) :
    Computable₂ (polynomialRingsDef_720 T) :=
  Primrec.nat_add.to_comp.comp Computable.snd
    (Primrec.nat_mul.to_comp.comp (hT.comp Computable.fst)
      (Primrec.nat_add.to_comp.comp core_arithmetic_eq_lem_11696.to_comp (Computable.const 1)))

theorem computable_prop_lem_52 {T C : ℕ → ℕ} (hT : Computable T)
    (hC : Computable C) : Computable₂ (polynomialRingsDef_484 T C) :=
  Primrec.nat_add.to_comp.comp
    (Primrec.nat_add.to_comp.comp
      (Primrec.nat_add.to_comp.comp Computable.snd core_arithmetic_eq_lem_11478.to_comp)
      Computable.fst)
    (Primrec.nat_mul.to_comp.comp
      (Primrec.nat_add.to_comp.comp core_arithmetic_eq_lem_11696.to_comp (Computable.const 1))
      (Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp Computable.fst (hT.comp Computable.fst))
        (hC.comp Computable.fst)))

theorem core_arithmetic_prop_lem_324 (h₁ : MvpolyPolyTotDegStruct46)
    (h₂ : MvpolyPolyDegStruct2) (h₃ : MvpolyPolyDegStruct) (h₄ : IsPolynomialRingsEqPred966) :
    MvpolyPolyTotDegStruct22 polynomialRingsDef_918 polynomialRingsDef_102 :=
  h₄ h₁ h₂ h₃

theorem core_arithmetic_prop_lem_3510 (h₁ : MvpolyPolyTotDegStruct46)
    (h₂ : MvpolyPolyDegStruct2) (h₃ : MvpolyPolyDegStruct) (h₄ : IsPolynomialRingsEqPred966) :
    IsComputableExistsPred226 :=
  ⟨polynomialRingsDef_918, polynomialRingsDef_102, core_arithmetic_eq_lem_10010.to_comp,
    core_arithmetic_eq_lem_20102.to_comp, core_arithmetic_prop_lem_324 h₁ h₂ h₃ h₄⟩

theorem core_arithmetic_eq_lem_3250 (h₁ : MvpolyPolyTotDegStruct46)
    (h₂ : MvpolyPolyDegStruct2) (h₃ : MvpolyPolyDegStruct) (h₄ : IsPolynomialRingsEqPred966)
    (h₅ : IsCoreArithmeticEqPred2274) :
    PrimeStruct84 (polynomialRingsDef_720 polynomialRingsDef_918)
      (polynomialRingsDef_484 polynomialRingsDef_918 polynomialRingsDef_102) (fun _ _ => 0) :=
  h₅ _ _ (core_arithmetic_prop_lem_324 h₁ h₂ h₃ h₄)

theorem core_arithmetic_prop_lem_728 (h₁ : MvpolyPolyTotDegStruct46)
    (h₂ : MvpolyPolyDegStruct2) (h₃ : MvpolyPolyDegStruct) (h₄ : IsPolynomialRingsEqPred966)
    (h₅ : IsCoreArithmeticEqPred2274) : IsComputableExistsPred168 :=
  ⟨_, _, _, computable_prop_lem_6 core_arithmetic_eq_lem_10010.to_comp,
    computable_prop_lem_52 core_arithmetic_eq_lem_10010.to_comp
      core_arithmetic_eq_lem_20102.to_comp,
    (Primrec₂.const 0).to_comp,
    core_arithmetic_eq_lem_3250 h₁ h₂ h₃ h₄ h₅⟩

end Arithmetic2.AbelianHeights
