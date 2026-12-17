module
public import Proofs.Polynomial.PolyPrimeLog3
public import Proofs.Computability.Computable105

@[expose] public section

namespace AuxNs3019

variable {α : Type} [Primcodable α]

private theorem computable_lem_529 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem computable_lem_807 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem computable_lem_414 : Computable fun p : ℕ × ℕ => auxDef_7795 p.1 :=
  aux_lem_19378.1.comp Computable.fst

private theorem computable_lem_277 : Computable₂ auxDef_13089 :=
  show Computable fun p : ℕ × ℕ => (p.2 + auxDef_349) * auxDef_7795 p.1 from
    computable_lem_807 (computable_lem_529 Computable.snd (Computable.const _)) computable_lem_414

private theorem computable_lem_863 : Computable₂ auxDef_8342 :=
  show Computable fun p : ℕ × ℕ => (7 * p.2 + auxDef_349) * auxDef_7795 p.1 from
    computable_lem_807
      (computable_lem_529 (computable_lem_807 (Computable.const 7) Computable.snd) (Computable.const _))
      computable_lem_414

private theorem computable_lem_117 : Computable₂ auxDef_10348 :=
  show Computable fun p : ℕ × ℕ => 2 * (8 * auxDef_7795 p.1 * (2 * p.2 + 20) + 1) + 1 from
    computable_lem_529 (computable_lem_807 (Computable.const 2)
      (computable_lem_529 (computable_lem_807 (computable_lem_807 (Computable.const 8)
        computable_lem_414)
        (computable_lem_529 (computable_lem_807 (Computable.const 2) Computable.snd)
          (Computable.const 20))) (Computable.const 1))) (Computable.const 1)

theorem aux_lem_31739 : computableDef_61 :=
  ⟨computable_lem_277, computable_lem_863,
    computable_lem_117⟩

end AuxNs3019
