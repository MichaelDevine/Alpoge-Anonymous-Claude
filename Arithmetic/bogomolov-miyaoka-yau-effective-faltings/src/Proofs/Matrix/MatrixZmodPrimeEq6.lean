import Proofs.NumberField.NumberFieldMatrixFinrank17
import Proofs.IntermediateField.IntermediateFieldMatrixAlgHomEq

namespace aux_sym_5167.aux_sym_10058
open aux_sym_4249

theorem matrix_lem_140 (A : aux_sym_279) (P : Nat.Primes) :
    ∃ r : AuxNs353 A.toAuxStruct53 (A.aux_sym_6286 P) (aux_sym_7243 P), ∀ {ι κ : Type} [Fintype ι] [Fintype κ]
      (t : Matrix κ ι (aux_sym_7243 P)) (S : A.M.Sub ι),
      aux_sym_3844.aux_sym_6360 (M := r.res.M) ((r.red S).map (t.map fun x => x ^ (P : ℕ))) = aux_sym_3844.aux_sym_6360 (M := r.res.M) ((r.red S).map t) := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  obtain ⟨r, hr⟩ := matrix_card_exists_lem (K' := aux_sym_7243 P) (auxDef_13964 (ZMod P) (auxDef_7195 A P))
  exact ⟨r, fun t S => by simpa only [ZMod.card] using hr t S⟩

noncomputable def auxDef_9502 (A : aux_sym_279) (P : Nat.Primes) : AuxNs353 A.toAuxStruct53 (A.aux_sym_6286 P) (aux_sym_7243 P) :=
  (matrix_lem_140 A P).choose

noncomputable def _root_.aux_sym_4249.aux_sym_279.auxDef_12977 (A : aux_sym_279) : aux_sym_279 :=
  { A with
    res := fun P => (auxDef_9502 A P).res
    red := fun P => (auxDef_9502 A P).red
    aux_sym_9838 := fun P => (auxDef_9502 A P).aux_sym_9838
    aux_sym_4630 := fun P => (auxDef_9502 A P).aux_sym_4630
    aux_sym_510 := fun P => (auxDef_9502 A P).aux_sym_510
    aux_sym_1430 := fun P => (auxDef_9502 A P).aux_sym_1430
    aux_sym_8319 := fun P => (auxDef_9502 A P).aux_sym_8319 }

theorem aux_lem_13499 (A : aux_sym_279) : matrixDef_145 A.auxDef_12977 :=
  fun P _ _ _ _ t S => (matrix_lem_140 A P).choose_spec t S

def _root_.aux_sym_4249.AuxNs273.auxDef_12977 {A : aux_sym_279} (d : AuxNs273 A) : AuxNs273 A.auxDef_12977 :=
  { d with }

theorem aux_lem_16742 : auxDef_13781 := fun ⟨A⟩ => ⟨A.auxDef_12977, aux_lem_13499 A⟩

end aux_sym_5167.aux_sym_10058
