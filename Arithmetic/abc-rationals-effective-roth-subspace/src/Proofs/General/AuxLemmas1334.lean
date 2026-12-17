import Proofs.MvPolynomial.MvpolyPolyComplexLe6
import Proofs.General.AuxLemmas1318
import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrank26
import Proofs.NumberField.NumberFieldFinrankPrime2
import Proofs.NumberField.NumberFieldFinrankPrime3
import Proofs.NumberField.NumberFieldFinrankPrimeLe5
import Proofs.NumberField.NumberFieldFinrankPrimeEq
import Proofs.NumberField.NumberFieldFinrankFinset7
import Proofs.NumberField.NumberFieldFinrankPrime4
import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly91
import Proofs.NumberField.NumberFieldAlgHom6
import Proofs.IntermediateField.IntermediateFieldNumberFieldFinrankEq8
import Proofs.NumberField.NumberFieldPadicMatrix3
import Proofs.IntermediateField.IntermediateFieldNumberFieldIdealEq3
import Proofs.Galois.GaloisNumberFieldPlaceEq6
import Proofs.Galois.GaloisNumberFieldIdealEq
import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly92
import Proofs.IntermediateField.IntermediateFieldPolyFinrankMem4

section

namespace aux_sym_4781.aux_sym_2335.AuxStruct14
open aux_sym_5167 aux_sym_5167.V aux_sym_5167.V.AuxNs5038 aux_sym_5167.AuxNs105.AuxNs3439.AuxNs219 aux_sym_2335.AuxNs6373

theorem aux_lem_18092 (k : AuxStruct341) (count : AuxNs6373.complexNormExpDef_21 auxDef_9616) :
    CountsFiveExponentials2 := by
  have core := AuxNs6373.aux_lem_22189 _ AuxNs2405.AuxNs247.aux_lem_14424
      (AuxNs6373.aux_lem_16803 AuxNs6373.auxDef_7172 _ k.discriminant k.generated count)
  have h : finrankPrimeDef_4 fiveExponentialsConstantInternal := fun d g m hm =>
    AuxNs239.aux_lem_14835 (core d g m hm) subset_rfl
        (aux_sym_2335.aux_le_lem_408 (aux_lem_21871.1 d g) (Nat.cast_nonneg m) _)
  exact ⟨h, AuxNs6373.aux_lem_8221 _ h, AuxNs6373.aux_lem_21930 _
      (AuxNs6373.aux_lem_8221 _ h),
    AuxNs6373.aux_lem_14492 _ (AuxNs2405.AuxNs247.aux_lem_9546
        AuxNs2405.AuxNs247.aux_lem_10933 AuxNs2405.AuxNs247.aux_lem_11822) h,
            fun d l g hl K _ _ hK =>
      (AuxNs6373.aux_lem_29026 _ (AuxNs6373.aux_lem_31081 _
          AuxNs2405.AuxNs247.aux_lem_21481 AuxNs2405.AuxNs247.aux_lem_3068 h) d
              l g hl K hK).trans
        (aux_sym_2335.aux_le_lem_408 (aux_lem_21871.2 d l g) (abs_nonneg _) _)⟩

theorem aux_lem_3717 (k : AuxStruct341) (s : AuxNs5867) (aux_sym_2624 : aux_sym_9190.AuxNs4048.auxDef_12697) :
    CountsFiveExponentials2 :=
  have aux_sym_2021 := s.aux_sym_2021 k.aux_sym_8186 k.short
      (s.frames s.cut (s.step s.aux_sym_2690 (s.aux_sym_5421 k.aux_sym_5528) k.mono s.height aux_sym_2624))
  have linear := s.linear k.aux_sym_8186 (s.speed k.aux_sym_8186 k.roots.dual k.roots.product k.roots.separation
    k.roots.vector (s.aux_sym_4807 k.aux_sym_8186 (k.roots.roots k.aux_sym_8186)))
  aux_lem_18092 k (aux_lem_24338 k.aux_sym_4606 linear
    (s.aux_sym_2534 k.roots.aux_sym_939 k.roots.aux_sym_1606 k.roots.split
    (s.integral k.aux_sym_7738 k.radical k.roots.aux_sym_939 k.roots.strict))
        (s.count s.avoid s.cells (s.cluster k.aux_sym_8186 aux_sym_2021 s.aux_sym_9998)))

end aux_sym_4781.aux_sym_2335.AuxStruct14
