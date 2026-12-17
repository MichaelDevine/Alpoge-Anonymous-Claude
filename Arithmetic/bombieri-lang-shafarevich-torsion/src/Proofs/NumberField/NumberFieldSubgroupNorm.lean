import Proofs.Scheme.SchemeNumberFieldRingHom2

namespace AuxNs372

open NumberField AuxNs1944
variable {K : AuxStruct297}

def AuxNs79.aux_decl_456 {w : AuxNs5604 K} (E : AuxNs79 w) : Subgroup (AuxNs181 K) where
  carrier := {g | ∀ z, ‖E.e (g.1 z)‖ = ‖E.e z‖}
  one_mem' _ := rfl
  mul_mem' {a b} ha hb z := (ha (b.1 z)).trans (hb z)
  inv_mem' {a} ha z := by
    rw [← ha]
    exact congrArg (fun y => ‖E.e y‖) (a.1.apply_symm_apply z)

abbrev AuxNs79.AuxNs3849 {w : AuxNs5604 K} (E : AuxNs79 w) (g : AuxNs181 K) : Prop := ringHomPrimeNormDef_7 E.e 1 g.1

variable [NumberField K]
end AuxNs372
