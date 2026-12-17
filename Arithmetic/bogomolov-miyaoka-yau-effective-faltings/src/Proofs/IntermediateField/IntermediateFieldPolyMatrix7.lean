import Proofs.Valuation.ValuationAlgHomSubringEq2
import Proofs.IntermediateField.IntermediateFieldValuationPoly14
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2
import Proofs.IntermediateField.IntermediateFieldPolyAlgHom5

namespace aux_sym_5167.AuxNs6291.AuxNs6813

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem aux_lem_17210 : auxDef_13566 := by
  intro hP hG hK hD hB L Ω F _ _ _ _ _ _ b S V hb hV f a hf ha
  have k := hK L Ω F b S V hb hV
  have aux_sym_8905 := hP L Ω b hb
  have g : ∀ i, AuxNs4021 b (V.v i) f := fun i => (hf _).2 ⟨i, rfl⟩
  have gp := fun i => hG L Ω F b hb _ f (g i)
  have f1 := fun i => (k.aux_sym_3533 i f).1 (g i)
  obtain ⟨d, e, e1, ind, co, aux_sym_6283, h_step_34343⟩ := hB L Ω F b S V hb hV f hf
  have ne : ∀ q, aux_sym_10007 b q = 1 → q ≠ 0 := fun q h h0 => by simp [(aux_sym_8905.zero q).2 h0] at h
  obtain ⟨p, q, aux_sym_1323, h⟩ := co (Fin d) fun j => a * e j
  have p1 := fun j l => ((h j).2 l).trans (iff_of_valuation_nnreal_lem_6.2 fun i => hV.aux_le_lem_6363 (ha i) (e1 i j))
  choose p' hp using fun j l => aux_sym_8905.red _ (p1 j l)
  obtain ⟨q', hq⟩ := aux_sym_8905.red q aux_sym_1323.le
  have q0 : q' ≠ 0 := fun h0 => ((aux_sym_8905.size _ _ hq).2.1 h0).ne aux_sym_1323
  have tr := (gp S.pos.some).2.1
  obtain ⟨P₀, Q₀, u1, aux_sym_8753⟩ := hD Ω Unit (fun _ => F) (fun _ => f) (fun _ => a) d (fun j _ => e j)
    (Matrix.of fun l j => p j l) q (fun _ => tr) (fun p h => ind p (h ())) (fun u => by
      obtain ⟨p, q, aux_sym_1323, h⟩ := co Unit u
      exact ⟨p (), q, ne q aux_sym_1323, fun _ => (h ()).1⟩) (ne q aux_sym_1323) fun j _ => by rw [mul_assoc, (h j).1]; rfl
  obtain ⟨P, Q, d1, d2⟩ := hD L S.ι S.K (fun i => V.red i f) (fun i => V.red i a) d (fun j i => V.red i (e j))
    (Matrix.of fun l j => p' j l) q' (fun i => of_alg_hom_lem_203 (f1 i).2) aux_sym_6283 h_step_34343 q0 fun j i => by
      have h1 : ∀ l, V.v i (aeval f (p j l)) ≤ 1 := fun l => ((gp i).1 _).trans_le (p1 j l)
      have := congrArg (V.red i) (h j).1
      rw [hV.aux_sym_6601 _ _ _ (((gp i).1 q).trans aux_sym_1323).le (hV.aux_le_lem_6363 (ha i) (e1 i j)), hV.aux_sym_6601 _ _ _ (ha i) (e1 i j),
        k.poly i f _ _ (f1 i).1 hq, k.sum _ _ _ _ fun l _ => hV.aux_le_lem_6363 (h1 l) (e1 i l), ← mul_assoc] at this
      exact this.trans (Finset.sum_congr rfl fun l _ => by
        rw [hV.aux_sym_6601 _ _ _ (h1 l) (e1 i l), k.poly i f _ _ (f1 i).1 (hp j l)]; rfl)
  have aux_sym_9569 : ∀ n : ℕ, aux_decl_898 b (q ^ n) (q' ^ n) := fun n => by
    induction n with
    | zero => simpa using aux_sym_8905.lift 1
    | succ n ih => rw [pow_succ, pow_succ]; exact aux_sym_8905.aux_sym_6601 _ _ _ _ ih hq
  refine ⟨_, _, _, _, P, Q, aux_sym_8905.aux_sym_615 d (Matrix.of fun l j => p j l) _ fun l j => hp j l, aux_sym_9569 d, pow_ne_zero _ q0, ?_,
    d1, d2⟩
  simp only [Finset.univ_unique, Finset.prod_singleton] at u1
  refine mul_right_cancel₀ (b := aeval f (Q₀ default)) (fun h0 => tr ⟨_, (aux_sym_8753 _).1, h0⟩) ?_
  rw [← map_mul, u1, map_mul, ← (aux_sym_8753 _).2]
  ring

end aux_sym_5167.AuxNs6291.AuxNs6813
