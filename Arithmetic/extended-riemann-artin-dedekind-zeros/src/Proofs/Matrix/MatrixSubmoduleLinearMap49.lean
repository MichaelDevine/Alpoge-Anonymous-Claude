module

public import Proofs.Measure.MeasureMatrixSubmoduleLe3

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

private theorem aux_iff_lem_299 : w ∈ U.aux_sym_241 ↔ (fun _ : Unit => w) ∈ U.1 := Iff.rfl

theorem aux_iff_lem_1499 {x : Unit → M.W} : x ∈ U.1 ↔ x () ∈ U.aux_sym_241 := Iff.rfl

theorem aux_lem_11169 (h : U ≤ V) : U.aux_sym_241 ≤ V.aux_sym_241 := fun _ hw => Sub.aux_iff_lem_16.mp h hw

theorem aux_le_lem_9455 (h : ∀ w ∈ U.aux_sym_241, w ∈ V.aux_sym_241) : U ≤ V :=
  Sub.aux_iff_lem_16.mpr fun _ hx => aux_iff_lem_1499.mpr (h _ (aux_iff_lem_1499.mp hx))

theorem aux_iff_lem_830 : w ∈ (U ⊓ V).aux_sym_241 ↔ w ∈ U.aux_sym_241 ∧ w ∈ V.aux_sym_241 := by
  rw [aux_iff_lem_299, Sub.aux_eq_lem_33, Submodule.mem_inf]; rfl

theorem aux_iff_lem_143 : w ∈ (U ⊔ V).aux_sym_241 ↔ ∃ a ∈ U.aux_sym_241, ∃ b ∈ V.aux_sym_241, a + b = w := by
  rw [aux_iff_lem_299, Sub.aux_eq_lem_241, Submodule.mem_sup]
  exact ⟨fun ⟨y, hy, z, hz, e⟩ => ⟨_, hy, _, hz, congrFun e ()⟩,
    fun ⟨a, ha, b, hb, e⟩ => ⟨_, ha, _, hb, funext fun _ => e⟩⟩

theorem aux_iff_lem_1491 : w ∈ (U ⊔ V).aux_sym_241 ↔ ∃ a ∈ U.aux_sym_241, w - a ∈ V.aux_sym_241 := by
  simp [aux_iff_lem_143, ← eq_sub_iff_add_eq']

theorem aux_mem_lem_1218 (w : M.W) : w ∈ (⊤ : M.Sub Unit).aux_sym_241 := by
  simp [aux_iff_lem_299]

theorem aux_sym_7702 : w ∈ (⊥ : M.Sub Unit).aux_sym_241 ↔ w = 0 := by
  simp [aux_iff_lem_299, funext_iff]

theorem iff_of_matrix_lem_36 {t : Matrix Unit ι R} {A : M.Sub ι} :
    w ∈ (A.map t).aux_sym_241 ↔ ∃ x ∈ A.1, aux_sym_47 M.W t x () = w := by
  simp [aux_iff_lem_299, funext_iff, Unique.forall_iff]

theorem aux_iff_lem_1848 {f : M.subalgebraDef_25} : w ∈ (U.linearMapDef_4 f).aux_sym_241 ↔ ∃ v ∈ U.aux_sym_241, f.1 v = w := by
  rw [aux_iff_lem_299, Sub.aux_iff_lem_152]
  exact ⟨fun ⟨x, hx, e⟩ => ⟨_, hx, congrFun e ()⟩, fun ⟨v, aux_sym_6589, e⟩ => ⟨_, aux_sym_6589, funext fun _ => e⟩⟩

theorem aux_iff_lem_1065 {f : M.subalgebraDef_25} : w ∈ (U.linearMapComapDef_2 f).aux_sym_241 ↔ f.1 w ∈ U.aux_sym_241 := Iff.rfl
end Sub
end AuxStruct26

end aux_sym_4249
