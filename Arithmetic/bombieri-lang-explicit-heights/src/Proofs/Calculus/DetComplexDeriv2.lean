import Proofs.Calculus.ComplexDerivComputable

noncomputable section

namespace aux_sym_5167.AuxNs5782.AuxNs5169

open V.aux_sym_956

abbrev AuxStruct7 : Type := (ℕ × List ℕ) × AuxNs5881

theorem computable_lem_588 : Primrec fun a : AuxStruct7 => a.1.1 := Primrec.fst.comp Primrec.fst

theorem computable_lem_770 : Primrec fun a : AuxStruct7 => a.1.2 := Primrec.snd.comp Primrec.fst

theorem aux_lem_13126 (aux_sym_4070 : MatrixDetComputableStruct) : aux_sym_170 fun (p : AuxStruct7 × ℕ) x => aux_sym_357 p.1.1.2 x p.2 :=
  of_computable_list_lem_5 aux_sym_4070 computable_lem_770

theorem aux_lem_23807 (aux_sym_4070 : MatrixDetComputableStruct) : aux_sym_170 fun (a : AuxStruct7) x => a.2.1.val (aux_sym_357 a.1.2 x) :=
  aux_sym_4070.val (Primrec.fst.comp Primrec.snd).to_comp (aux_lem_13126 aux_sym_4070)

theorem aux_lem_27140 (aux_sym_4070 : MatrixDetComputableStruct) : aux_sym_170 fun (p : AuxStruct7 × ℕ) x => p.1.2.aux_sym_271 p.1.1.1 p.1.1.2 x p.2 := by
  have h1 : aux_sym_170 fun (p : AuxStruct7 × ℕ) (x : ℕ → ℂ) => 1 / p.1.2.1.val (aux_sym_357 p.1.1.2 x) :=
    aux_lem_3520 (aux_sym_4070.div (aux_sym_4070.int (Computable.const 1)) (of_complex_computable_lem_6 aux_sym_4070 (aux_lem_23807 aux_sym_4070) Primrec.fst)) fun _ _ => by simp
  have h2 : aux_sym_170 fun (p : (AuxStruct7 × ℕ) × ℕ) x => aux_sym_357 (List.range p.1.1.1.1) x p.2 :=
    of_computable_list_lem_5 aux_sym_4070 (Primrec.list_range.comp (computable_lem_588.comp Primrec.fst))
  have hc : Primrec fun p : AuxStruct7 × ℕ => p.1.2.2.1.getD p.2 [] :=
    (Primrec.list_getD []).comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))) Primrec.snd
  exact aux_lem_3520 (aux_sym_4070.val hc.to_comp (aux_sym_4070.cons h1 h2)) fun _ _ => rfl

theorem aux_lem_30467 (cl : MvpolyMatrixDetStruct3) (aux_sym_4070 : MatrixDetComputableStruct) : aux_sym_170 fun (p : AuxStruct7 × ℕ × ℕ) x => p.1.2.AuxNs336 p.1.1.1 p.1.1.2 x p.2.1 p.2.2 := by
  have aux_sym_6589 : aux_sym_170 fun (q : (AuxStruct7 × ℕ × ℕ) × ℕ) x =>
      aux_decl_83 (q.1.1.2.aux_sym_271 q.1.1.1.1 q.1.1.1.2 x q.1.2.2) (fun i => aux_sym_357 q.1.1.1.2 x i) q.2 :=
    aux_sym_4070.cons (of_complex_computable_lem_6 aux_sym_4070 (aux_lem_27140 aux_sym_4070) (Primrec.fst.pair (Primrec.snd.comp Primrec.snd)))
      (of_complex_computable_lem_6 aux_sym_4070 (aux_lem_13126 aux_sym_4070) ((Primrec.fst.comp Primrec.fst).pair Primrec.snd))
  have he : Primrec fun p : AuxStruct7 × ℕ × ℕ => p.1.2.2.2.1.getD p.2.2 [] :=
    (Primrec.list_getD []).comp
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))))
      (Primrec.snd.comp Primrec.snd)
  have d1 := cl.deriv.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.snd)).to_comp he.to_comp
  have d0 := cl.deriv.comp (Computable.const 0) he.to_comp
  exact aux_lem_3520 (aux_sym_4070.sub (aux_sym_4070.int (Computable.const 0)) (aux_sym_4070.div (aux_sym_4070.val d1 aux_sym_6589) (aux_sym_4070.val d0 aux_sym_6589)))
    fun _ _ => by rw [Int.cast_zero]; rfl

theorem aux_lem_32199 (aux_sym_4070 : MatrixDetComputableStruct) : aux_sym_170 fun (p : AuxStruct7 × ℕ) x => p.1.2.aux_sym_198 p.1.1.1 p.1.1.2 x p.2 := by
  have hj : aux_sym_170 fun (q : (AuxStruct7 × ℕ) × ℕ) x => q.1.1.2.aux_sym_271 q.1.1.1.1 q.1.1.1.2 x q.2 :=
    of_complex_computable_lem_6 aux_sym_4070 (aux_lem_27140 aux_sym_4070) ((Primrec.fst.comp Primrec.fst).pair Primrec.snd)
  have hf : Primrec fun p : AuxStruct7 × ℕ => p.1.2.2.2.2.2.1.getD p.2 ([], []) :=
    (Primrec.list_getD ([], [])).comp
      (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp
        (Primrec.snd.comp Primrec.fst))))))
      Primrec.snd
  exact aux_lem_3520 (aux_sym_4070.div (aux_sym_4070.val (Primrec.fst.comp hf).to_comp hj) (aux_sym_4070.val (Primrec.snd.comp hf).to_comp hj))
    fun _ _ => rfl

theorem list_lem_16 (cl : MvpolyMatrixDetStruct3) (aux_sym_4070 : MatrixDetComputableStruct) : aux_sym_170 fun (p : AuxStruct7 × ℕ × List ℕ) x => p.1.2.aux_sym_14 p.1.1.1 p.1.1.2 x p.2.1 p.2.2 := by
  have hI : Primrec fun e : (AuxStruct7 × ℕ × List ℕ) × ℕ × ℕ => e.1.2.2.getD e.2.1 0 :=
    (Primrec.list_getD 0).comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) (Primrec.fst.comp Primrec.snd)
  have ha : Primrec fun e : (AuxStruct7 × ℕ × List ℕ) × ℕ × ℕ => e.1.1 := Primrec.fst.comp Primrec.fst
  have hb : Primrec fun e : (AuxStruct7 × ℕ × List ℕ) × ℕ × ℕ => e.1.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hl : Primrec fun e : (AuxStruct7 × ℕ × List ℕ) × ℕ × ℕ => e.2.2 := Primrec.snd.comp Primrec.snd
  have h_step_13270 := of_complex_computable_lem_6 aux_sym_4070 (aux_lem_30467 cl aux_sym_4070) (ha.pair (hl.pair hI))
  have aux_sym_1795 := of_complex_computable_lem_6 aux_sym_4070 (aux_lem_30467 cl aux_sym_4070) (ha.pair (hl.pair hb))
  have aux_sym_2016 := of_complex_computable_lem_6 aux_sym_4070 (aux_lem_27140 aux_sym_4070) (ha.pair hI)
  have aux_sym_519 := of_complex_computable_lem_6 aux_sym_4070 (aux_lem_27140 aux_sym_4070) (ha.pair hb)
  have h_step_1308 := aux_sym_4070.div (aux_sym_4070.sub (aux_sym_4070.mul h_step_13270 aux_sym_519) (aux_sym_4070.mul aux_sym_2016 aux_sym_1795)) (aux_sym_4070.pow aux_sym_519 (Computable.const 2))
  exact aux_lem_3520 (aux_sym_4070.det (Primrec.list_length.comp (computable_lem_770.comp Primrec.fst)).to_comp h_step_1308) fun _ _ => rfl

end aux_sym_5167.AuxNs5782.AuxNs5169
