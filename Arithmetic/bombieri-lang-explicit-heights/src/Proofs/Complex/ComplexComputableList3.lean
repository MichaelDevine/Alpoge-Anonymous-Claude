import Proofs.Calculus.DetComplexDeriv2

noncomputable section

namespace aux_sym_5167.AuxNs5782

open V.aux_sym_956

namespace AuxNs5169

theorem list_lem_7 (cl : MvpolyMatrixDetStruct3) (dl : RingHomComplexComputableStruct) (aux_sym_4070 : MatrixDetComputableStruct) :
    AuxNs125 fun (a : (ℕ × List ℕ) × List AuxNs44) η => AuxNs141 a.1.1 a.1.2 a.2 η := by
  have h_step_18917 : Primrec fun p : ((ℕ × List ℕ) × List AuxNs44) × ℕ => p.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hmem : PrimrecPred fun p : ((ℕ × List ℕ) × List AuxNs44) × ℕ => p.2 ∈ p.1.1.2 :=
    (PrimrecRel.comp Primrec.nat_lt (Primrec.list_idxOf.comp Primrec.snd h_step_18917) (Primrec.list_length.comp h_step_18917)).of_eq
      fun _ => List.idxOf_lt_length_iff
  have hQ : Primrec fun p : ((ℕ × List ℕ) × List AuxNs44) × ℕ => p.1.2.getD p.2 [] :=
    (Primrec.list_getD []).comp (Primrec.snd.comp Primrec.fst) Primrec.snd
  have hs := of_complex_computable_lem_8 cl aux_sym_4070 hQ (aux_sym_4070.var Computable.snd) (of_computable_list_lem_5 aux_sym_4070 h_step_18917)
  exact of_complex_lem_185 (aux_sym_4070.below (aux_sym_4070.or (complex_lem_384 dl hmem) hs)
    (Primrec.fst.comp Primrec.fst).to_comp).1 fun _ _ => Iff.rfl

theorem aux_lem_28464 (cl : MvpolyMatrixDetStruct3) (dl : RingHomComplexComputableStruct) (aux_sym_4070 : MatrixDetComputableStruct) :
    AuxNs125 fun (a : AuxStruct7) η => a.2.AuxNs91 a.1.1 a.1.2 η := by
  have hlen : Primrec fun a : AuxStruct7 => a.2.2.1.length :=
    Primrec.list_length.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
  have c1 : AuxNs125 fun (a : AuxStruct7) x => a.2.1.val (aux_sym_357 a.1.2 x) ≠ 0 :=
    of_complex_lem_185 (aux_sym_4070.not (aux_sym_4070.eq (aux_lem_23807 aux_sym_4070) (aux_sym_4070.int (Computable.const 0)))) fun _ _ => by simp
  have c2 : AuxNs125 fun (a : AuxStruct7) x => a.2.aux_sym_271 a.1.1 a.1.2 x 0 = 1 :=
    of_complex_lem_185 (aux_sym_4070.eq (of_complex_computable_lem_6 aux_sym_4070 (aux_lem_27140 aux_sym_4070) (Primrec.id.pair (Primrec.const 0)))
      (aux_sym_4070.int (Computable.const 1))) fun _ _ => by simp
  have aux_sym_10146 : AuxNs125 fun (a : AuxStruct7) (_ : ℕ → ℂ) => a.2.2.2.1.length = a.2.2.1.length :=
    complex_lem_384 dl (PrimrecRel.comp Primrec.eq
      (Primrec.list_length.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))) hlen)
  have aux_sym_10046 : AuxNs125 fun (a : AuxStruct7) x => ∀ j < a.2.2.1.length, a.2.aux_sym_271 a.1.1 a.1.2 x j ≠ 0 ∧
      AuxNs1551 (a.2.2.2.1.getD j []) (a.2.aux_sym_271 a.1.1 a.1.2 x j) (aux_sym_357 a.1.2 x) := by
    have r1 : AuxNs125 fun (p : AuxStruct7 × ℕ) x => p.1.2.aux_sym_271 p.1.1.1 p.1.1.2 x p.2 ≠ 0 :=
      of_complex_lem_185 (aux_sym_4070.not (aux_sym_4070.eq (aux_lem_27140 aux_sym_4070) (aux_sym_4070.int (Computable.const 0)))) fun _ _ => by simp
    have hQ : Primrec fun p : AuxStruct7 × ℕ => p.1.2.2.2.1.getD p.2 [] :=
      (Primrec.list_getD []).comp
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))) Primrec.snd
    have r2 : AuxNs125 fun (p : AuxStruct7 × ℕ) x =>
        AuxNs1551 (p.1.2.2.2.1.getD p.2 []) (p.1.2.aux_sym_271 p.1.1.1 p.1.1.2 x p.2) (aux_sym_357 p.1.1.2 x) :=
      of_complex_computable_lem_8 cl aux_sym_4070 hQ (aux_lem_27140 aux_sym_4070)
        (of_complex_computable_lem_6 aux_sym_4070 (aux_lem_13126 aux_sym_4070) ((Primrec.fst.comp Primrec.fst).pair Primrec.snd))
    exact (aux_sym_4070.below (aux_sym_4070.and r1 r2) hlen.to_comp).1
  have aux_sym_4544 : AuxNs125 fun (a : AuxStruct7) x =>
      ∀ i < a.1.1, x i = 0 ∨ ∃ j < a.2.2.1.length, x i = a.2.aux_sym_271 a.1.1 a.1.2 x j := by
    have s : AuxNs125 fun (q : (AuxStruct7 × ℕ) × ℕ) x => x q.1.2 = q.1.1.2.aux_sym_271 q.1.1.1.1 q.1.1.1.2 x q.2 :=
      aux_sym_4070.eq (aux_sym_4070.var (Primrec.snd.comp Primrec.fst).to_comp)
        (of_complex_computable_lem_6 aux_sym_4070 (aux_lem_27140 aux_sym_4070) ((Primrec.fst.comp Primrec.fst).pair Primrec.snd))
    have z : AuxNs125 fun (p : AuxStruct7 × ℕ) x => x p.2 = 0 :=
      of_complex_lem_185 (aux_sym_4070.eq (aux_sym_4070.var Computable.snd) (aux_sym_4070.int (Computable.const 0))) fun _ _ => by simp
    exact (aux_sym_4070.below (aux_sym_4070.or z (aux_sym_4070.below s (hlen.comp Primrec.fst).to_comp).2) computable_lem_588.to_comp).1
  have aux_sym_6327 : AuxNs125 fun (a : AuxStruct7) x => ∀ l < a.1.2.length, AuxNs1551 (a.2.2.2.2.2.2.1.getD l [])
      (aux_sym_357 a.1.2 x l) (aux_sym_357 (List.range a.1.2.length) fun i =>
        a.2.aux_sym_198 a.1.1 a.1.2 x (i + 1) / a.2.aux_sym_198 a.1.1 a.1.2 x 0) := by
    have hQ : Primrec fun p : AuxStruct7 × ℕ => p.1.2.2.2.2.2.2.1.getD p.2 [] :=
      (Primrec.list_getD []).comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))))) Primrec.snd
    have hψ : aux_sym_170 fun (q : (AuxStruct7 × ℕ) × ℕ) x =>
        q.1.1.2.aux_sym_198 q.1.1.1.1 q.1.1.1.2 x (q.2 + 1) / q.1.1.2.aux_sym_198 q.1.1.1.1 q.1.1.1.2 x 0 :=
      aux_sym_4070.div (of_complex_computable_lem_6 aux_sym_4070 (aux_lem_32199 aux_sym_4070) ((Primrec.fst.comp Primrec.fst).pair (Primrec.succ.comp Primrec.snd)))
        (of_complex_computable_lem_6 aux_sym_4070 (aux_lem_32199 aux_sym_4070) ((Primrec.fst.comp Primrec.fst).pair (Primrec.const 0)))
    have hpk := aux_sym_4070.pick (T := fun p : AuxStruct7 × ℕ => List.range p.1.1.2.length)
      (Primrec.list_range.comp (Primrec.list_length.comp (computable_lem_770.comp Primrec.fst))).to_comp hψ
    exact (aux_sym_4070.below (of_complex_computable_lem_8 cl aux_sym_4070 hQ (aux_lem_13126 aux_sym_4070) hpk)
      (Primrec.list_length.comp computable_lem_770).to_comp).1
  have aux_sym_4200 : Primrec fun ν : (AuxStruct7 × ℕ) × ℕ => ν.1.1.2.2.2.2.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))))))
  have he : Primrec fun ν : (AuxStruct7 × ℕ) × ℕ => (ν.1.1.2.2.2.2.2.2.2.getD ν.1.2 []).getD ν.2 (0, []) :=
    (Primrec.list_getD (0, [])).comp ((Primrec.list_getD []).comp aux_sym_4200 (Primrec.snd.comp Primrec.fst)) Primrec.snd
  have hL : aux_sym_170 fun (ν : (AuxStruct7 × ℕ) × ℕ) (_ : ℕ → ℂ) =>
      (((ν.1.1.2.2.2.2.2.2.2.getD ν.1.2 []).getD ν.2 (0, [])).1 : ℂ) + 1 :=
    aux_lem_3520 (complex_of_computable_lem_2 aux_sym_4070 (Primrec.succ.comp (Primrec.fst.comp he))) fun _ _ => by simp
  have ha : Primrec fun z : (((AuxStruct7 × ℕ) × ℕ) × (AuxNs44 × List (List ℕ))) × ℕ => z.1.1.1.1 :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
  have hb : Primrec fun z : (((AuxStruct7 × ℕ) × ℕ) × (AuxNs44 × List (List ℕ))) × ℕ => z.1.1.2 :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have aux_sym_1515 := aux_sym_4070.val (Primrec.fst.comp (Primrec.snd (α := (AuxStruct7 × ℕ) × ℕ) (β := AuxNs44 × List (List ℕ)))).to_comp
    (aux_sym_4070.div (of_complex_computable_lem_6 aux_sym_4070 (aux_lem_27140 aux_sym_4070) (ha.pair Primrec.snd)) (of_complex_computable_lem_6 aux_sym_4070 (aux_lem_27140 aux_sym_4070) (ha.pair hb)))
  have hrange : Primrec fun w : ((AuxStruct7 × ℕ) × ℕ) × (AuxNs44 × List (List ℕ)) => List.range w.1.1.1.2.2.2.2.1 :=
    Primrec.list_range.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
      (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))))))
  have aux_sym_8200 := aux_sym_4070.prod (of_complex_computable_lem_6 aux_sym_4070 (list_lem_16 cl aux_sym_4070) (ha.pair (hb.pair ((Primrec.list_getD []).comp
    (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)))) hrange.to_comp
  have hsum := aux_sym_4070.sum (aux_sym_4070.mul aux_sym_1515 aux_sym_8200) (Primrec.snd.comp he).to_comp
  have aux_sym_6317 := (aux_sym_4070.below (aux_sym_4070.below (aux_sym_4070.eq (aux_sym_4070.mul hL (of_complex_computable_lem_6 aux_sym_4070 (aux_lem_32199 aux_sym_4070) Primrec.fst)) hsum)
    (hlen.comp Primrec.fst).to_comp).1 (Primrec.succ.comp (Primrec.list_length.comp computable_lem_770)).to_comp).1
  exact of_complex_lem_185 (aux_sym_4070.and c1 (aux_sym_4070.and c2 (aux_sym_4070.and aux_sym_10146 (aux_sym_4070.and aux_sym_10046 (aux_sym_4070.and aux_sym_4544 (aux_sym_4070.and aux_sym_6327 aux_sym_6317))))))
    fun _ _ => Iff.rfl

end AuxNs5169

theorem aux_lem_9761 : AuxNs5169 := fun cl dl aux_sym_4070 =>
  ⟨AuxNs5169.aux_lem_28464 cl dl aux_sym_4070, AuxNs5169.list_lem_7 cl dl aux_sym_4070⟩

end aux_sym_5167.AuxNs5782
