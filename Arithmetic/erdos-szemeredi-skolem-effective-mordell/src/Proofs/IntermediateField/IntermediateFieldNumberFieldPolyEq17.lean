module
public import Proofs.NumberField.NumberFieldPoly5
public import Proofs.Finset.FinsetCardCoeffDefs
public import Proofs.Computability.ComputableLe6
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace63
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyLe20
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly49
public import Proofs.NumberField.NumberFieldPoly4

@[expose] public section

noncomputable section

open NumberField IsDedekindDomain Module aux_sym_4157 Polynomial IntermediateField aux_sym_6463.V AuxNs4718
open aux_sym_5167.V.aux_sym_7037
open scoped Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {G : ℕ → ℕ} {s : AuxNs1294} {d b : ℕ} {Ω : Type}

theorem AuxStruct320.AuxNs5898.aux_eq_lem_7066 (hG : aux_sym_8606 G) (hT : AuxStruct81) (hs : s.AuxNs5898 b) (hd : d ≤ b)
    {V : AuxStruct320 s d Ω} (hV : V.AuxNs5898 b) :
    ∃ W : AuxNs1083 hT s d Ω, W.toAuxStruct320 = V ∧ W.AuxNs5898 (aux_sym_1727^[6] G b) := by
  have h_step_51704 : b ≤ aux_sym_1727^[5] G b := hG.aux_le_lem_1728 5 le_rfl
  have key : ∀ (k : AuxNs175 s.σ.g) (o : Ω), ∃ (f : Fin (auxDef_6044 s.σ.g k.1) → (V.X o).K)
      (lam : Fin (auxDef_6044 s.σ.g k.1) → ℝ),
      AuxStruct253 ((V.X o).aux_sym_4787 k.1) (((V.C o).aux_sym_2690 hT).aux_decl_422 ((V.X o).aux_sym_4787 k.1) k.1)
        (((V.C o).aux_sym_2690 hT).norm s.aux_sym_4591 k.1)
        ((aux_sym_1727^[5] G (aux_sym_1727^[5] G b) : ℕ) * ((discr (V.X o).F).natAbs : ℝ) ^ aux_sym_1727^[5] G (aux_sym_1727^[5] G b)) f lam ∧
      ∀ a, (V.X o).AuxNs5980 (V.J o) (V.e o) (V.aux_sym_7090 s.σ.aux_decl_918) k.1 (aux_sym_1727^[5] G (aux_sym_1727^[5] G b)) (f a) ∧
        0 < lam a ∧ |Real.log (lam a)| ≤ (aux_sym_1727^[5] G (aux_sym_1727^[5] G b) : ℕ) * V.J o := fun k o =>
    (hV.aux_lem_377 hG hs hd o).aux_lem_14362 hG (hs.mono h_step_51704) hT (hd.trans h_step_51704) (V.aux_lem_395 o)
      (V.size_le o) k
  choose f lam hf using key
  have hL : aux_sym_1727^[5] G (aux_sym_1727^[5] G b) ≤ aux_sym_1727^[6] G b := by
    have h1 := hG.aux_le_lem_10429 (i := 1) (k := 5) (l := 5) (b := b)
      (x := aux_sym_1727^[5] G ((aux_sym_1727^[5] G)^[1] b)) le_rfl le_rfl
    rw [Function.iterate_one] at h1
    exact hG.aux_le_lem_2422 (k := 5) (n := 1 + 1) (by norm_num) h1
  generalize aux_sym_1727^[5] G (aux_sym_1727^[5] G b) = L at hf hL
  refine ⟨{ toAuxStruct320 := V
            f := fun o i => f i.1 o i.2
            lam := fun o i => lam i.1 o i.2
            aux_sym_7170 := L
            aux_sym_10485 := (L : ℝ)
            reduced := fun o k => (hf k o).1
            bounded := fun i => aux_lem_18672 fun o => ((hf i.1 o).2 i.2).1
            aux_sym_9855 := fun o i => ((hf i.1 o).2 i.2).2.1
            aux_sym_2587 := fun o i => ((hf i.1 o).2 i.2).2.2 }, rfl, ?_⟩
  exact ⟨hV.mono (hG.aux_le_lem_1728 6 le_rfl), fun o i => ((hf i.1 o).2 i.2).1.mono hL, hL, Nat.cast_le.2 hL⟩

end aux_sym_5167.aux_sym_3096
