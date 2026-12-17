module
public import Proofs.WittVector.WittDerivationKaehler

@[expose] public section

namespace aux_sym_5167.aux_sym_6953.AuxNs60

@[ext]
private structure AuxNs3060 (p : ℕ) {K : Type} [CommRing K] (ε : K) where
  fst : K
  snd : K

namespace AuxNs3060

variable {p : ℕ} {K : Type} [CommRing K] {ε : K}

private instance : Zero (AuxNs3060 p ε) := ⟨⟨0, 0⟩⟩

private instance : One (AuxNs3060 p ε) := ⟨⟨1, 0⟩⟩

private instance : Add (AuxNs3060 p ε) :=
  ⟨fun v w => ⟨v.fst + w.fst, v.snd + w.snd - ε * aux_decl_454 p v.fst w.fst⟩⟩

private instance : Neg (AuxNs3060 p ε) :=
  ⟨fun v => ⟨-v.fst, -v.snd + ε * aux_decl_454 p v.fst (-v.fst)⟩⟩

private instance : Mul (AuxNs3060 p ε) :=
  ⟨fun v w => ⟨v.fst * w.fst, v.fst ^ p * w.snd + w.fst ^ p * v.snd⟩⟩

private theorem aux_eq_lem_274 : (0 : AuxNs3060 p ε) = ⟨0, 0⟩ := rfl

private theorem aux_eq_lem_142 : (1 : AuxNs3060 p ε) = ⟨1, 0⟩ := rfl

private theorem aux_eq_lem_260 (v w : AuxNs3060 p ε) :
    v + w = ⟨v.fst + w.fst, v.snd + w.snd - ε * aux_decl_454 p v.fst w.fst⟩ := rfl

private theorem aux_eq_lem_30 (v : AuxNs3060 p ε) :
    -v = ⟨-v.fst, -v.snd + ε * aux_decl_454 p v.fst (-v.fst)⟩ := rfl

private theorem aux_eq_lem_86 (v w : AuxNs3060 p ε) :
    v * w = ⟨v.fst * w.fst, v.fst ^ p * w.snd + w.fst ^ p * v.snd⟩ := rfl

private abbrev primeDef [hp : Fact p.Prime] [CharP K p] (h : auxDef_1842) :
    CommRing (AuxNs3060 p ε) :=
  CommRing.ofMinimalAxioms
    (fun u v w => by
      ext
      · simp only [aux_eq_lem_260]; ring
      · simp only [aux_eq_lem_260]
        linear_combination (-ε) * (h p hp.out K u.fst v.fst w.fst).2.1)
    (fun v => by ext <;> simp [aux_eq_lem_274, aux_eq_lem_260, aux_eq_zero_lem_233])
    (fun v => by
      ext
      · simp [aux_eq_lem_30, aux_eq_lem_260, aux_eq_lem_274]
      · simp only [aux_eq_lem_30, aux_eq_lem_260, aux_eq_lem_274]
        rw [(h p hp.out K (-v.fst) v.fst 0).1]; ring)
    (fun u v w => by ext <;> simp only [aux_eq_lem_86] <;> ring)
    (fun v w => by ext <;> simp only [aux_eq_lem_86] <;> ring)
    (fun v => by ext <;> simp [aux_eq_lem_142, aux_eq_lem_86])
    (fun u v w => by
      ext
      · simp only [aux_eq_lem_260, aux_eq_lem_86]; ring
      · simp only [aux_eq_lem_260, aux_eq_lem_86]
        rw [add_pow_char, (h p hp.out K v.fst w.fst u.fst).2.2]; ring)

end AuxNs3060

theorem aux_lem_19573 : auxDef_1002 := by
  intro h p _ K _ _ ε
  let := AuxNs3060.primeDef (ε := ε) h
  refine ⟨AuxNs3060 p ε, inferInstance,
    { toFun := AuxNs3060.fst, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }, AuxNs3060.snd, ⟨fun _ _ => rfl, fun _ _ => rfl⟩,
    fun v w hvw => AuxNs3060.ext (congrArg Prod.fst hvw) (congrArg Prod.snd hvw),
    fun x => ⟨⟨x.1, x.2⟩, rfl⟩⟩

end aux_sym_5167.aux_sym_6953.AuxNs60
