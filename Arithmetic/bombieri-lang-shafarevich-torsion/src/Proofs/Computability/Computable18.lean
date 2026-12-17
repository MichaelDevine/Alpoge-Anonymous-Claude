import Proofs.Galois.GaloisNumberFieldFinrank
import Proofs.NumberField.NumberFieldMvpolyFinrankLt

namespace AuxNs4304

open AuxNs2565

def auxDef_8878 (e C : ℕ → ℕ → ℕ) (g k N d : ℕ) : ℕ :=
  (auxDef_2374 e C g N (auxDef_12209 g k N d) + 1) * auxDef_12209 g k N d

def computableDef_165 : Prop :=
  (∀ e C, (AuxNs2475 e C → ∀ g k N n, auxDef_5135 g N →
      AuxNs4178 g k N n (auxDef_12512 e C g k N n) (·.natAbs ≤ n)) ∧ (Computable e → Computable₂ C →
        Computable fun x : (ℕ × ℕ) × ℕ × ℕ => auxDef_12512 e C x.1.1 x.1.2 x.2.1 x.2.2)) ∧
  ∀ e C : ℕ → ℕ → ℕ, (∀ g k N d, auxDef_5135 g N → (∀ t ≤ auxDef_12209 g k N d, numberFieldMvpolyMatrixDef_39 t (e t) (C t)) →
      AuxNs4178 g k N d (auxDef_8878 e C g k N d) fun _ => True) ∧ (Computable₂ e → Computable₂ C →
        Computable fun x : (ℕ × ℕ) × ℕ × ℕ => auxDef_8878 e C x.1.1 x.1.2 x.2.1 x.2.2)

attribute [local irreducible] Computable in
theorem aux_lem_24162 : computableDef_165 := by
  refine ⟨fun e C => ⟨fun h _ k _ n level => aux_le_lem_2005 h level k n, fun he hC =>
    computable_lem_436 he hC (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)⟩, fun e C =>
    ⟨fun g k N d level h => of_galois_number_field_lem_15 level fun _ _ L _ _ _ _ o η deg _ aux_sym_1167 _ =>
      ((aux_lem_17274 e C).1 g N _ level.1 level.2.1).1 (.trans (by decide) level.2.2) h L o η deg trivial aux_sym_1167,
      fun he hC => ?_⟩⟩
  have hd : Computable fun x : (ℕ × ℕ) × ℕ × ℕ => auxDef_12209 x.1.1 x.1.2 x.2.1 x.2.2 := by
    unfold auxDef_12209
    fun_prop
  exact aux_sym_9224.aux_sym_7783.mul (aux_sym_9224.aux_sym_7783.add (computable_lem_272 (by fun_prop) (by fun_prop) he hC hd) (.const 1)) hd

end AuxNs4304
