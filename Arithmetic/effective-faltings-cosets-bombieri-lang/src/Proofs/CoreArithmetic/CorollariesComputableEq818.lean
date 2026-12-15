module
public import Proofs.ArtinGalois.CorollariesLogHeightDiscr

@[expose] public section

namespace Corollaries

variable {α : Type} [Primcodable α]

private theorem computable_eq_lem_818 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a + g a :=
  Primrec.nat_add.to_comp.comp hf hg

private theorem computable_eq_lem_1218 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a * g a :=
  Primrec.nat_mul.to_comp.comp hf hg

private theorem computable_eq_lem_1184 {f g : α → ℕ} (hf : Computable f) (hg : Computable g) :
    Computable fun a => f a ^ g a :=
  (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hf hg

private theorem sum_mem_lem_1504 (f : ℕ → ℕ) (n : ℕ) :
    ∑ e ∈ Finset.range (n + 1), f e =
      Nat.rec (motive := fun _ => ℕ) (f 0) (fun k s => f (k + 1) + s) n := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih, add_comm]

private theorem computable_sum_mem_lem_16 {f : ℕ → ℕ} (hf : Computable f) :
    Computable fun d => ∑ e ∈ Finset.range (d + 1), f e := by
  have step : Computable₂ fun (_ : ℕ) (q : ℕ × ℕ) => f (q.1 + 1) + q.2 :=
    computable_eq_lem_818 (hf.comp (computable_eq_lem_818 (Computable.fst.comp Computable.snd)
      (Computable.const 1))) (Computable.snd.comp Computable.snd)
  exact (Computable.nat_rec Computable.id (Computable.const (f 0)) step).of_eq fun d =>
    (sum_mem_lem_1504 f d).symm

private theorem computable_eq_lem_966 : Computable₂ abelianHeightsDef_456 :=
  show Computable fun p : ℕ × ℕ =>
      3 ^ p.2 * (p.1 * (2 ^ (p.1 + 1) * 9 ^ (p.1 * p.2) + 1) ^ (p.1 + 1)) from
    computable_eq_lem_1218 (computable_eq_lem_1184 (Computable.const 3) Computable.snd)
      (computable_eq_lem_1218 Computable.fst
        (computable_eq_lem_1184
          (computable_eq_lem_818
            (computable_eq_lem_1218
              (computable_eq_lem_1184 (Computable.const 2)
                (computable_eq_lem_818 Computable.fst (Computable.const 1)))
              (computable_eq_lem_1184 (Computable.const 9)
                (computable_eq_lem_1218 Computable.fst Computable.snd)))
            (Computable.const 1))
          (computable_eq_lem_818 Computable.fst (Computable.const 1))))

private theorem computable_prop_lem_18 {B : ℕ → ℕ → ℕ} (hB : Computable₂ B) :
    Computable (sumDef_58 B) :=
  show Computable fun d => (d + 1) * (∑ e ∈ Finset.range (d + 1), B e 1 + 1) from
    computable_eq_lem_1218 (computable_eq_lem_818 Computable.id (Computable.const 1))
      (computable_eq_lem_818 (computable_sum_mem_lem_16 (hB.comp Computable.id (Computable.const 1)))
        (Computable.const 1))

private theorem computable_prop_lem_28 {A : ℕ → ℕ → ℕ} {C : ℕ → ℕ} (hA : Computable₂ A)
    (hC : Computable C) : Computable (sumDef_84 A C) :=
  computable_sum_mem_lem_16 (computable_eq_lem_818 (hA.comp Computable.id (Computable.const 0)) hC)

private theorem computable_prop_lem_104 {A : ℕ → ℕ → ℕ} {C : ℕ → ℕ} (hA : Computable₂ A)
    (hC : Computable C) : Computable (artinGaloisDef_1132 A C) :=
  have hM := computable_prop_lem_28 hA hC
  show Computable fun d =>
      2 * (5 + sumDef_84 A C d + sumDef_84 A C d * sumDef_84 A C d * d) from
    computable_eq_lem_1218 (Computable.const 2)
      (computable_eq_lem_818 (computable_eq_lem_818 (Computable.const 5) hM)
        (computable_eq_lem_1218 (computable_eq_lem_1218 hM hM) Computable.id))

private theorem computable_prop_lem_54 {A : ℕ → ℕ → ℕ} {C g : ℕ → ℕ} (hA : Computable₂ A)
    (hC : Computable C) (hg : Computable g) : Computable (artinGaloisDef_1456 A C g) :=
  have hK := computable_prop_lem_104 hA hC
  show Computable fun d => artinGaloisDef_1132 A C d * g d + artinGaloisDef_1132 A C d + 1 from
    computable_eq_lem_818 (computable_eq_lem_818 (computable_eq_lem_1218 hK hg) hK) (Computable.const 1)

theorem core_arithmetic_eq_lem_20318 : IsComputableEqPred62 :=
  ⟨computable_prop_lem_18 computable_eq_lem_966, fun _ _ hA hC =>
    computable_prop_lem_54 hA hC (computable_prop_lem_18 computable_eq_lem_966)⟩

end Corollaries
