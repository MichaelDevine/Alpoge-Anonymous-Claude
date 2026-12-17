module

public import Proofs.Measure.MeasureMatrixSubmoduleLe

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_4249
universe u

namespace AuxStruct26
variable {R : Type} [CommRing R] {M : AuxStruct26.{u} R} {ι : Type} [Fintype ι]

namespace Sub

def aux_sym_241 (U : M.Sub Unit) : Submodule R M.W := U.1.comap (LinearMap.pi fun _ => LinearMap.id)

variable {U V : M.Sub Unit} {w : M.W}
theorem aux_iff_lem_1499 {x : Unit → M.W} : x ∈ U.1 ↔ x () ∈ U.aux_sym_241 := Iff.rfl
theorem aux_lem_11169 (h : U ≤ V) : U.aux_sym_241 ≤ V.aux_sym_241 := fun _ hw => h hw
theorem aux_le_lem_9455 (h : ∀ w ∈ U.aux_sym_241, w ∈ V.aux_sym_241) : U ≤ V := fun x hx => h (x ()) hx
theorem aux_iff_lem_830 : w ∈ (U ⊓ V).aux_sym_241 ↔ w ∈ U.aux_sym_241 ∧ w ∈ V.aux_sym_241 := Iff.rfl
theorem aux_iff_lem_143 : w ∈ (U ⊔ V).aux_sym_241 ↔ ∃ a ∈ U.aux_sym_241, ∃ b ∈ V.aux_sym_241, a + b = w :=
  aux_iff_lem_4.trans ⟨fun ⟨a, ha, b, hb, e⟩ => ⟨a (), ha, b (), hb, congrFun e ()⟩,
    fun ⟨a, ha, b, hb, e⟩ => ⟨fun _ => a, ha, fun _ => b, hb, funext fun _ => e⟩⟩
theorem aux_iff_lem_1491 : w ∈ (U ⊔ V).aux_sym_241 ↔ ∃ a ∈ U.aux_sym_241, w - a ∈ V.aux_sym_241 :=
  aux_iff_lem_143.trans ⟨fun ⟨a, ha, b, hb, e⟩ => ⟨a, ha, by rwa [← e, add_sub_cancel_left]⟩,
    fun ⟨a, ha, hb⟩ => ⟨a, ha, _, hb, add_sub_cancel a w⟩⟩
theorem aux_mem_lem_1218 (w : M.W) : w ∈ (⊤ : M.Sub Unit).aux_sym_241 := trivial
theorem aux_sym_7702 : w ∈ (⊥ : M.Sub Unit).aux_sym_241 ↔ w = 0 :=
  aux_sym_334.trans ⟨fun h => congrFun h (), fun h => funext fun _ => h⟩
theorem iff_of_matrix_lem_36 {t : Matrix Unit ι R} {A : M.Sub ι} :
    w ∈ (A.map t).aux_sym_241 ↔ ∃ x ∈ A.1, aux_sym_47 M.W t x () = w :=
  ⟨fun ⟨x, hx, e⟩ => ⟨x, hx, congrFun e ()⟩, fun ⟨x, hx, e⟩ => ⟨x, hx, funext fun _ => e⟩⟩
theorem aux_iff_lem_1848 {f : M.subalgebraDef_25} : w ∈ (U.linearMapDef_4 f).aux_sym_241 ↔ ∃ v ∈ U.aux_sym_241, f.1 v = w :=
  ⟨fun ⟨x, hx, e⟩ => ⟨x (), hx, congrFun e ()⟩, fun ⟨v, aux_sym_6589, e⟩ => ⟨fun _ => v, aux_sym_6589, funext fun _ => e⟩⟩
theorem aux_iff_lem_1065 {f : M.subalgebraDef_25} : w ∈ (U.linearMapComapDef_2 f).aux_sym_241 ↔ f.1 w ∈ U.aux_sym_241 := Iff.rfl
end Sub
end AuxStruct26

end aux_sym_4249
