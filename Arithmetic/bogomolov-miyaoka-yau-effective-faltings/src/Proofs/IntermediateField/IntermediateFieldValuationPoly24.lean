import Proofs.Valuation.ValuationAlgHomSubringEq2
import Proofs.IntermediateField.IntermediateFieldValuationPoly14
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2
import Proofs.IntermediateField.IntermediateFieldPolyAlgHom5

namespace aux_sym_5167.AuxNs6291.AuxNs6813

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem aux_lem_12678 : auxDef_5940 := by
  intro hC hP hI hG hA hO hK L Ω F _ _ _ _ _ _ b S V hb hV f hf
  have k := hK L Ω F b S V hb hV
  have aux_sym_8905 := hP L Ω b hb
  obtain ⟨i₀⟩ := S.pos
  have g : ∀ i, AuxNs4021 b (V.v i) f := fun i => (hf _).2 ⟨i, rfl⟩
  have gp := fun i => hG L Ω F b hb _ f (g i)
  have f1 := fun i => ((k.aux_sym_3533 i f).1 (g i)).1
  obtain ⟨d, e, hs, on⟩ := hO L Ω F b hb f S.ι V.v i₀ (hC.aux_sym_5160 Ω F f ((hI L Ω F b hb _ f).2 (g i₀)).2.2.1).1 hf
  have nm : ∀ p : Fin d → Polynomial Ω, valuationNnrealFinsetDef_2 V.v (∑ j, aeval f (p j) * e j) = Finset.univ.sup fun j => aux_sym_10007 b (p j) :=
    fun p => by
      have := on fun j => aeval (AdjoinSimple.gen Ω f) (p j)
      simpa only [Algebra.smul_def, Valuation.comap_apply, ← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen,
        (gp i₀).1] using this
  have le : ∀ (p : Fin d → Polynomial Ω) j, aux_sym_10007 b (p j) ≤ valuationNnrealFinsetDef_2 V.v (∑ j, aeval f (p j) * e j) := fun p j =>
    nm p ▸ Finset.le_sup (f := fun j => aux_sym_10007 b (p j)) (Finset.mem_univ j)
  have e1 : ∀ i j, V.v i (e j) ≤ 1 := fun i j => by
    have := on (Pi.single j 1)
    simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true] at this
    refine (le_of_valuation_nnreal_lem_3 _ _ i).trans (this.trans_le (Finset.sup_le fun l _ => ?_))
    split_ifs <;> simp
  have co : ∀ (J : Type) [Finite J] (a : J → F), ∃ (p : J → Fin d → Polynomial Ω) (q : Polynomial Ω), aux_sym_10007 b q = 1 ∧
      ∀ k, aeval f q * a k = ∑ j, aeval f (p k j) * e j ∧ ∀ j, aux_sym_10007 b (p k j) ≤ valuationNnrealFinsetDef_2 V.v (a k) := fun J _ a => by
    choose r hr using fun k => (Submodule.mem_span_range_iff_exists_fun _).1 (hs.ge (Submodule.mem_top (x := a k)))
    obtain ⟨p, q, aux_sym_1323, h⟩ := (gp i₀).2.2 (J × Fin d) fun x => r x.1 x.2
    refine ⟨fun k j => p (k, j), q, aux_sym_1323, fun k => ⟨?_, fun j => ?_⟩⟩
    · rw [← hr k, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by
        rw [← (h (k, j)).2, Algebra.smul_def, ← mul_assoc, mul_comm (aeval f q)]; rfl
    · rw [← hr k, on, ← (h (k, j)).1]
      exact Finset.le_sup (f := fun j => V.v i₀ (r k j)) (Finset.mem_univ j)
  have aux_sym_3555 : ∀ (p : Fin d → Polynomial Ω) (p' : Fin d → Polynomial L), (∀ j, aux_decl_898 b (p j) (p' j)) → ∀ i,
      V.red i (∑ j, aeval f (p j) * e j) = ∑ j, aeval (V.red i f) (p' j) * V.red i (e j) ∧
        V.v i (∑ j, aeval f (p j) * e j) ≤ 1 := fun p p' h i => by
    have h1 : ∀ j, V.v i (aeval f (p j)) ≤ 1 := fun j => ((gp i).1 _).trans_le (aux_sym_8905.size _ _ (h j)).1
    have := hV.sum_lem_128 Finset.univ _ fun j _ => hV.aux_le_lem_6363 (h1 j) (e1 i j)
    exact ⟨this.1.trans (Finset.sum_congr rfl fun j _ => by
      rw [hV.aux_sym_6601 _ _ _ (h1 j) (e1 i j), k.poly i f _ _ (f1 i) (h j)]), this.2⟩
  refine ⟨d, e, e1, fun p h => funext fun j => (aux_sym_8905.zero _).1 ?_, co, fun p h => funext fun j => ?_, fun u => ?_⟩
  · exact nonpos_iff_eq_zero.1 ((le p j).trans (iff_of_valuation_nnreal_lem_6.2 fun i => by simp [h]))
  · have := aux_sym_3555 _ p fun j => aux_sym_8905.lift (p j)
    exact (aux_sym_8905.size _ _ (aux_sym_8905.lift (p j))).2.2 ((le (fun j => (p j).map (algebraMap L Ω)) j).trans_lt
      ((iff_of_valuation_nnreal_lem_8 zero_lt_one).2 fun i => (hV.aux_sym_2057 _ _ (this i).2).1 ((this i).1.trans (h i))))
  · choose c c1 c2 using fun i => hV.fld_1338 i (u i)
    obtain ⟨a, ha⟩ := hA L Ω F b hb S.ι V.v hV.inj k.fld_1013 c 1 zero_lt_one
    have a1 : ∀ i, V.v i a ≤ 1 := fun i => by simpa using hV.aux_le_lem_9934 (ha i).le (c1 i)
    obtain ⟨p, q, aux_sym_1323, h⟩ := co Unit fun _ => a
    choose p' hp using fun j => aux_sym_8905.red _ (((h ()).2 j).trans (iff_of_valuation_nnreal_lem_6.2 a1))
    obtain ⟨q', hq⟩ := aux_sym_8905.red q aux_sym_1323.le
    refine ⟨p', q', fun h0 => ((aux_sym_8905.size _ _ hq).2.1 h0).ne aux_sym_1323, fun i => ?_⟩
    rw [← (aux_sym_3555 _ p' hp i).1, ← (h ()).1, hV.aux_sym_6601 _ _ _ (((gp i).1 q).trans aux_sym_1323).le (a1 i), k.poly i f _ _ (f1 i) hq,
      (hV.aux_iff_lem_1135 (a1 i) (c1 i)).2 (ha i), c2]

end aux_sym_5167.AuxNs6291.AuxNs6813
