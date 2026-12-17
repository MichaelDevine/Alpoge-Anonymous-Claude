module
public import Proofs.MvPolynomial.MvpolyIdealPrime
public import Proofs.Computability.ComputableListOption2

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open AuxNs2550 ComputableListNs2

private theorem computable_lem_666 : Primrec AuxNs2933.auxDef_4368 :=
  Primrec.of_equiv (e := AuxNs2933.auxDef_4368)

private theorem computable_lem_698 : Primrec fun s : AuxNs2933 => (AuxNs2933.auxDef_4368 s).2.2 :=
  Primrec.snd.comp (Primrec.snd.comp computable_lem_666)

private theorem computable_lem_12 : Primrec AuxNs2933.aux_sym_2463 :=
  (Primrec.fst.comp computable_lem_666).of_eq fun _ => rfl

private theorem computable_lem_796 : Primrec AuxNs2933.others :=
  (Primrec.fst.comp (Primrec.snd.comp computable_lem_666)).of_eq fun _ => rfl

private theorem computable_lem_205 : Primrec AuxNs2933.degree :=
  ((computable_lem_51 _ _ fun _ => rfl).comp (computable_lem_580.comp
    (computable_lem_698))).of_eq fun _ => rfl

private theorem computable_lem_559 : Primrec AuxNs2933.leading :=
  ((computable_lem_51 _ _ fun _ => rfl).comp (computable_lem_580.comp
    (computable_lem_589.comp (computable_lem_698)))).of_eq fun _ => rfl

private theorem computable_lem_575 : Primrec AuxNs2933.remainder :=
  ((computable_lem_51 _ _ fun _ => rfl).comp (computable_lem_580.comp
    (computable_lem_589.comp (computable_lem_589.comp
    (computable_lem_698))))).of_eq fun _ => rfl

private theorem computable_lem_363 : Primrec AuxNs2933.denominator :=
  ((computable_lem_51 _ _ fun _ => rfl).comp (computable_lem_580.comp
    (computable_lem_589.comp (computable_lem_589.comp (computable_lem_589.comp
    (computable_lem_698)))))).of_eq fun _ => rfl

private theorem computable_lem_37 : Primrec AuxNs2933.aux_sym_7772 :=
  ((computable_lem_51 _ _ fun _ => rfl).comp (computable_lem_580.comp
    (computable_lem_589.comp (computable_lem_589.comp (computable_lem_589.comp
    (computable_lem_589.comp (computable_lem_698))))))).of_eq fun _ => rfl

private theorem computable_lem_187 : Primrec AuxNs2933.delta :=
  ((computable_lem_51 _ _ fun _ => rfl).comp (computable_lem_580.comp
    (computable_lem_589.comp (computable_lem_589.comp (computable_lem_589.comp
    (computable_lem_589.comp (computable_lem_589.comp
    (computable_lem_698)))))))).of_eq fun _ => rfl

private theorem computable_lem_171 : Primrec AuxNs2933.discriminant :=
  ((computable_lem_51 _ _ fun _ => rfl).comp (computable_lem_580.comp
    (computable_lem_589.comp (computable_lem_589.comp (computable_lem_589.comp
    (computable_lem_589.comp (computable_lem_589.comp (computable_lem_589.comp
    (computable_lem_698))))))))).of_eq fun _ => rfl

private theorem computable_lem_257 : Primrec AuxNs2933.aux_sym_1393 :=
  ((computable_lem_51 _ _ fun _ => rfl).comp (computable_lem_580.comp
    (computable_lem_589.comp (computable_lem_589.comp (computable_lem_589.comp
    (computable_lem_589.comp (computable_lem_589.comp (computable_lem_589.comp
    (computable_lem_589.comp (computable_lem_698)))))))))).of_eq fun _ => rfl

private theorem computable_lem_300 : Primrec AuxNs2933.aux_sym_394 :=
  ((computable_lem_51 _ _ fun _ => rfl).comp (computable_lem_580.comp
    (computable_lem_589.comp (computable_lem_589.comp (computable_lem_589.comp
    (computable_lem_589.comp (computable_lem_589.comp (computable_lem_589.comp
    (computable_lem_589.comp (computable_lem_589.comp
    (computable_lem_698))))))))))).of_eq fun _ => rfl

private theorem computable_lem_199 : Primrec AuxNs2933.membership :=
  ((computable_lem_51 _ _ fun _ => rfl).comp (computable_lem_580.comp
    (computable_lem_589.comp (computable_lem_589.comp (computable_lem_589.comp
    (computable_lem_589.comp (computable_lem_589.comp (computable_lem_589.comp
    (computable_lem_589.comp (computable_lem_589.comp (computable_lem_589.comp
    (computable_lem_698)))))))))))).of_eq fun _ => rfl

private theorem computable_lem_566 : Primrec AuxNs2933.fld_619 :=
  ((computable_lem_51 _ _ fun _ => rfl).comp (computable_lem_580.comp
    (computable_lem_589.comp (computable_lem_589.comp (computable_lem_589.comp
    (computable_lem_589.comp (computable_lem_589.comp (computable_lem_589.comp
    (computable_lem_589.comp (computable_lem_589.comp (computable_lem_589.comp
    (computable_lem_589.comp (computable_lem_698))))))))))))).of_eq fun _ => rfl

private theorem computable_lem_443 : Primrec AuxNs2933.cover :=
  ((computable_lem_51 _ _ fun _ => rfl).comp (computable_lem_589.comp
    (computable_lem_589.comp (computable_lem_589.comp (computable_lem_589.comp
    (computable_lem_589.comp (computable_lem_589.comp (computable_lem_589.comp
    (computable_lem_589.comp (computable_lem_589.comp (computable_lem_589.comp
    (computable_lem_589.comp (computable_lem_698))))))))))))).of_eq fun _ => rfl

private theorem aux_eq_lem_10855 (n : ℕ) (s : AuxNs2933) :
    s.aux_decl_1012 n = fun i => !((n :: s.others).contains i) := by
  funext i
  by_cases hi : i = n <;> simp [AuxNs2933.aux_decl_1012, hi]

private theorem aux_eq_lem_2742 (n : ℕ) (s : AuxNs2933) :
    (fun i => s.aux_decl_1012 n i || i == n) =
      fun i => !((s.others.filter fun a => decide (¬ a = n)).contains i) := by
  funext i
  rw [Bool.eq_iff_iff]
  by_cases hi : i = n
  · subst hi
    simp [AuxNs2933.aux_decl_1012]
  · simp [AuxNs2933.aux_decl_1012, hi]

private theorem computable_lem_570 (h : computableListDef_11) {α : Type*} [Primcodable α]
    {N : α → ℕ} {S : α → AuxNs2933} {F : α → AuxNs2550} (hN : Computable N)
    (hS : Computable S) (hF : Computable F) :
    Computable fun a => listDef_14 (N a + 1) ((S a).aux_decl_1012 (N a)) (F a) := by
  have hu := h.2.2.2.2.2.2.2.2.2.2.2.1
  refine (hu.comp ((Primrec.nat_add.to_comp.comp hN (Computable.const 1)).pair
    ((Primrec.list_cons.to_comp.comp hN
    (computable_lem_796.to_comp.comp hS)).pair hF))).of_eq fun a => ?_
  simp only [aux_eq_lem_10855]

private theorem computable_lem_641 (h : computableListDef_11) {α : Type*} [Primcodable α]
    {N : α → ℕ} {S : α → AuxNs2933} {F : α → AuxNs2550} (hN : Computable N)
    (hS : Computable S) (hF : Computable F) :
    Computable fun a => listDef_14 (N a + 1) (fun i => (S a).aux_decl_1012 (N a) i || i == N a) (F a) := by
  have hu := h.2.2.2.2.2.2.2.2.2.2.2.1
  have h_step_5932 : Computable fun a => (S a).others.filter fun b => decide (¬ b = N a) :=
    (PrimrecRel.listFilter Primrec.eq.not).to_comp.comp (computable_lem_796.to_comp.comp hS) hN
  refine (hu.comp ((Primrec.nat_add.to_comp.comp hN (Computable.const 1)).pair
    (h_step_5932.pair hF))).of_eq fun a => ?_
  simp only [aux_eq_lem_2742]

private theorem computable_lem_209 (h : computableListDef_11) :
    Computable fun p : ℕ × AuxNs2933 => p.2.auxDef_5703 p.1 := by
  obtain ⟨aux_sym_1264, -, hmul, aux_sym_5406, -, h_step_18435, -⟩ := h
  exact aux_sym_1264.comp (hmul.comp (computable_lem_559.to_comp.comp Computable.snd)
    (aux_sym_5406.comp (h_step_18435.comp Computable.fst) (computable_lem_205.to_comp.comp Computable.snd)))
    (computable_lem_575.to_comp.comp Computable.snd)

private theorem computable_lem_382 (h : computableListDef_11) :
    Computable fun p : ℕ × AuxNs2933 => p.2.equations p.1 := by
  have hG := computable_lem_209 h
  obtain ⟨aux_sym_1264, hneg, hmul, -, -, h_step_18435, -⟩ := h
  have hg : Computable₂ fun (p : ℕ × AuxNs2933) (x : ℕ × AuxNs2550) =>
      aux_sym_60 (mul p.2.denominator (aux_sym_353 x.1)) x.2 :=
    aux_sym_1264.comp (hmul.comp (computable_lem_363.to_comp.comp (Computable.snd.comp Computable.fst))
      (h_step_18435.comp (Computable.fst.comp Computable.snd)))
      (hneg.comp (Computable.snd.comp Computable.snd))
  exact Primrec.list_cons.to_comp.comp hG (computable_of_list_lem_10
    (computable_list_lem_23.to_comp.comp (computable_lem_796.to_comp.comp Computable.snd)
      (computable_lem_37.to_comp.comp Computable.snd)) hg)

private theorem computable_list_lt_lem (h : computableListDef_11) :
    Computable fun x : ℕ × AuxNs2933 × List AuxNs2550 × List AuxNs2550 =>
      (x.2.1.aux_sym_2463.length == x.1 && decide x.2.1.others.Nodup &&
        x.2.1.others.all (· < x.1) && decide (0 < x.2.1.degree) &&
        x.2.1.aux_sym_7772.length == x.2.1.others.length &&
        listDef_14 (x.1 + 1) (x.2.1.aux_decl_1012 x.1) x.2.1.leading &&
        listDef_14 (x.1 + 1) (fun i => x.2.1.aux_decl_1012 x.1 i || i == x.1) x.2.1.remainder &&
        x.2.1.remainder.all (fun t => t.1.getD x.1 0 < x.2.1.degree) &&
        listDef_14 (x.1 + 1) (x.2.1.aux_decl_1012 x.1) x.2.1.denominator &&
        x.2.1.aux_sym_7772.all (listDef_14 (x.1 + 1) fun i => x.2.1.aux_decl_1012 x.1 i || i == x.1) &&
        listDef_14 (x.1 + 1) (x.2.1.aux_decl_1012 x.1) x.2.1.discriminant) := by
  have hn : Computable fun x : ℕ × AuxNs2933 × List AuxNs2550 × List AuxNs2550 => x.1 :=
    Computable.fst
  have hs : Computable fun x : ℕ × AuxNs2933 × List AuxNs2550 × List AuxNs2550 => x.2.1 :=
    Computable.fst.comp Computable.snd
  refine computable_lem_279 (computable_lem_279 (computable_lem_279 (computable_lem_279 (computable_lem_279
    (computable_lem_279 (computable_lem_279 (computable_lem_279 (computable_lem_279 (computable_lem_279 ?_ ?_) ?_) ?_)
      ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · exact Primrec.beq.to_comp.comp
      (Primrec.list_length.to_comp.comp (computable_lem_12.to_comp.comp hs)) hn
  · exact computable_list_lem_27.comp (computable_lem_796.to_comp.comp hs)
  · exact computable_of_list_lem_20
      (p := fun (x : ℕ × AuxNs2933 × List AuxNs2550 × List AuxNs2550) (i : ℕ) => decide (i < x.1))
      (computable_lem_796.to_comp.comp hs)
      (Primrec.nat_lt.decide.to_comp.comp Computable.snd (hn.comp Computable.fst))
  · exact Primrec.nat_lt.decide.to_comp.comp (Computable.const 0)
      (computable_lem_205.to_comp.comp hs)
  · exact Primrec.beq.to_comp.comp
      (Primrec.list_length.to_comp.comp (computable_lem_37.to_comp.comp hs))
      (Primrec.list_length.to_comp.comp (computable_lem_796.to_comp.comp hs))
  · exact computable_lem_570 h hn hs (computable_lem_559.to_comp.comp hs)
  · exact computable_lem_641 h hn hs (computable_lem_575.to_comp.comp hs)
  · exact computable_of_list_lem_20 (p := fun (x : ℕ × AuxNs2933 × List AuxNs2550 × List AuxNs2550)
        (t : List ℕ × ℤ) => decide (t.1.getD x.1 0 < x.2.1.degree))
      (computable_lem_575.to_comp.comp hs)
      (Primrec.nat_lt.decide.to_comp.comp ((Primrec.list_getD 0).to_comp.comp
        (Computable.fst.comp Computable.snd) (hn.comp Computable.fst))
        (computable_lem_205.to_comp.comp (hs.comp Computable.fst)))
  · exact computable_lem_570 h hn hs (computable_lem_363.to_comp.comp hs)
  · exact computable_of_list_lem_20 (computable_lem_37.to_comp.comp hs)
      (computable_lem_641 h (hn.comp Computable.fst) (hs.comp Computable.fst)
        Computable.snd)
  · exact computable_lem_570 h hn hs (computable_lem_171.to_comp.comp hs)

private theorem computable_list_lem_25 (h : computableListDef_11) :
    Computable fun x : ℕ × AuxNs2933 × List AuxNs2550 × List AuxNs2550 =>
      (auxDef_6451 (x.1 + 1) (add (mul x.2.1.aux_sym_1393.1 (x.2.1.auxDef_5703 x.1))
          (mul x.2.1.aux_sym_1393.2 (aux_decl_121 x.1 (x.2.1.auxDef_5703 x.1)))) x.2.1.discriminant &&
        auxDef_6451 (x.1 + 1) (mul x.2.1.leading x.2.1.aux_sym_394.1) x.2.1.delta &&
        auxDef_6451 (x.1 + 1) (mul x.2.1.denominator x.2.1.aux_sym_394.2.1) x.2.1.delta &&
        auxDef_6451 (x.1 + 1) (mul x.2.1.discriminant x.2.1.aux_sym_394.2.2.1) x.2.1.delta &&
        auxDef_6451 (x.1 + 1) (mul (mul (aux_decl_121 x.1 (x.2.1.auxDef_5703 x.1))
          (pow x.2.1.denominator x.2.1.others.length)) x.2.1.aux_sym_394.2.2.2) x.2.1.delta) := by
  have hn : Computable fun x : ℕ × AuxNs2933 × List AuxNs2550 × List AuxNs2550 => x.1 :=
    Computable.fst
  have hs : Computable fun x : ℕ × AuxNs2933 × List AuxNs2550 × List AuxNs2550 => x.2.1 :=
    Computable.fst.comp Computable.snd
  have hG := (computable_lem_209 h).comp (hn.pair hs)
  obtain ⟨aux_sym_1264, -, hmul, aux_sym_5406, -, -, hpd, -, -, -, heq, -⟩ := h
  have hm := Primrec.nat_add.to_comp.comp hn (Computable.const 1)
  have h_step_3071 := computable_lem_187.to_comp.comp hs
  have hq := computable_lem_300.to_comp.comp hs
  have h_step_21523 := hpd.comp hn hG
  refine computable_lem_279 (computable_lem_279 (computable_lem_279 (computable_lem_279 ?_ ?_) ?_) ?_) ?_
  · exact (heq.comp (hm.pair ((aux_sym_1264.comp
      (hmul.comp (Computable.fst.comp (computable_lem_257.to_comp.comp hs)) hG)
      (hmul.comp (Computable.snd.comp (computable_lem_257.to_comp.comp hs)) h_step_21523)).pair
      (computable_lem_171.to_comp.comp hs)))).of_eq fun _ => rfl
  · exact (heq.comp (hm.pair ((hmul.comp (computable_lem_559.to_comp.comp hs)
      (Computable.fst.comp hq)).pair h_step_3071))).of_eq fun _ => rfl
  · exact (heq.comp (hm.pair ((hmul.comp (computable_lem_363.to_comp.comp hs)
      (Computable.fst.comp (Computable.snd.comp hq))).pair h_step_3071))).of_eq fun _ => rfl
  · exact (heq.comp (hm.pair ((hmul.comp (computable_lem_171.to_comp.comp hs)
      (Computable.fst.comp (Computable.snd.comp (Computable.snd.comp hq)))).pair h_step_3071))).of_eq
      fun _ => rfl
  · exact (heq.comp (hm.pair ((hmul.comp (hmul.comp h_step_21523
      (aux_sym_5406.comp (computable_lem_363.to_comp.comp hs)
        (Primrec.list_length.to_comp.comp (computable_lem_796.to_comp.comp hs))))
      (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp hq)))).pair h_step_3071))).of_eq
      fun _ => rfl

private theorem computable_list_lem_29 (h : computableListDef_11) :
    Computable fun x : ℕ × AuxNs2933 × List AuxNs2550 × List AuxNs2550 =>
      (x.2.1.membership.length == x.2.2.1.length &&
        ((x.2.2.1.map (trunc x.1)).zip x.2.1.membership).all (fun y =>
          y.2.length == (x.2.1.equations x.1).length &&
            auxDef_6451 (x.1 + 1) (mul x.2.1.delta y.1) (aux_decl_468 (y.2.zip (x.2.1.equations x.1))))) := by
  have hn : Computable fun x : ℕ × AuxNs2933 × List AuxNs2550 × List AuxNs2550 => x.1 :=
    Computable.fst
  have hs : Computable fun x : ℕ × AuxNs2933 × List AuxNs2550 × List AuxNs2550 => x.2.1 :=
    Computable.fst.comp Computable.snd
  have hρ : Computable fun x : ℕ × AuxNs2933 × List AuxNs2550 × List AuxNs2550 => x.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have heqs := (computable_lem_382 h).comp (hn.pair hs)
  obtain ⟨-, -, hmul, -, -, -, -, aux_sym_6778, aux_sym_2720, -, heq, -⟩ := h
  have h_step_2570 : Computable₂ fun (x : ℕ × AuxNs2933 × List AuxNs2550 × List AuxNs2550)
      (p : AuxNs2550) => trunc x.1 p := by
    have hT := aux_sym_6778.comp (hn.comp Computable.fst) Computable.snd
    exact hT
  have aux_sym_5060 := computable_of_list_lem_10 hρ h_step_2570
  have h_step_46102 : Computable₂ fun (x : ℕ × AuxNs2933 × List AuxNs2550 × List AuxNs2550)
      (y : AuxNs2550 × List AuxNs2550) =>
      (y.2.length == (x.2.1.equations x.1).length &&
        auxDef_6451 (x.1 + 1) (mul x.2.1.delta y.1) (aux_decl_468 (y.2.zip (x.2.1.equations x.1)))) := by
    have hT := computable_lem_279 (Primrec.beq.to_comp.comp
        (Primrec.list_length.to_comp.comp (Computable.snd.comp Computable.snd))
        (Primrec.list_length.to_comp.comp (heqs.comp Computable.fst)))
      (heq.comp ((Primrec.nat_add.to_comp.comp (hn.comp Computable.fst) (Computable.const 1)).pair
        ((hmul.comp (computable_lem_187.to_comp.comp (hs.comp Computable.fst))
          (Computable.fst.comp Computable.snd)).pair
        (aux_sym_2720.comp (computable_list_lem_23.to_comp.comp (Computable.snd.comp Computable.snd)
          (heqs.comp Computable.fst))))))
    exact hT
  refine computable_lem_279 ?_ ?_
  · exact (Primrec.beq.to_comp.comp
      (Primrec.list_length.to_comp.comp (computable_lem_199.to_comp.comp hs))
      (Primrec.list_length.to_comp.comp hρ)).of_eq fun _ => rfl
  · exact (computable_of_list_lem_20
      (computable_list_lem_23.to_comp.comp aux_sym_5060 (computable_lem_199.to_comp.comp hs)) h_step_46102).of_eq
      fun _ => rfl

private theorem computable_list_lem_24 (h : computableListDef_11) :
    Computable fun x : ℕ × AuxNs2933 × List AuxNs2550 × List AuxNs2550 =>
      (x.2.1.cover.length == (x.2.1.equations x.1).length &&
        ((x.2.1.equations x.1).zip x.2.1.cover).all (fun y =>
          y.2.1.length == x.2.2.1.length && y.2.2.length == x.2.2.2.length &&
            auxDef_6451 x.1 (mul (pow (listDef_36 x.1 x.2.1.aux_sym_2463 x.2.1.delta) x.2.1.fld_619)
                    (pow (listDef_36 x.1 x.2.1.aux_sym_2463 y.1) x.2.1.fld_619))
              (add (aux_decl_468 (y.2.1.zip x.2.2.1)) (aux_decl_468 (y.2.2.zip x.2.2.2))))) := by
  have hn : Computable fun x : ℕ × AuxNs2933 × List AuxNs2550 × List AuxNs2550 => x.1 :=
    Computable.fst
  have hs : Computable fun x : ℕ × AuxNs2933 × List AuxNs2550 × List AuxNs2550 => x.2.1 :=
    Computable.fst.comp Computable.snd
  have hρ : Computable fun x : ℕ × AuxNs2933 × List AuxNs2550 × List AuxNs2550 => x.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp Computable.snd)
  have he : Computable fun x : ℕ × AuxNs2933 × List AuxNs2550 × List AuxNs2550 => x.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp Computable.snd)
  have heqs := (computable_lem_382 h).comp (hn.pair hs)
  obtain ⟨aux_sym_1264, -, hmul, aux_sym_5406, -, -, -, -, aux_sym_2720, hsub, heq, -⟩ := h
  have hx : Computable fun q : (ℕ × AuxNs2933 × List AuxNs2550 × List AuxNs2550) ×
      (AuxNs2550 × (List AuxNs2550 × List AuxNs2550)) => q.1 := Computable.fst
  have hy : Computable fun q : (ℕ × AuxNs2933 × List AuxNs2550 × List AuxNs2550) ×
      (AuxNs2550 × (List AuxNs2550 × List AuxNs2550)) => q.2 := Computable.snd
  have h_step_19430 : ∀ {F : (ℕ × AuxNs2933 × List AuxNs2550 × List AuxNs2550) ×
      (AuxNs2550 × (List AuxNs2550 × List AuxNs2550)) → AuxNs2550}, Computable F →
      Computable fun q => listDef_36 q.1.1 q.1.2.1.aux_sym_2463 (F q) := fun hF =>
    (hsub.comp ((hn.comp hx).pair ((computable_lem_12.to_comp.comp (hs.comp hx)).pair hF))).of_eq
      fun _ => rfl
  have hce := computable_lem_566.to_comp.comp (hs.comp hx)
  have h_step_46102 : Computable₂ fun (x : ℕ × AuxNs2933 × List AuxNs2550 × List AuxNs2550)
      (y : AuxNs2550 × (List AuxNs2550 × List AuxNs2550)) =>
      (y.2.1.length == x.2.2.1.length && y.2.2.length == x.2.2.2.length &&
        auxDef_6451 x.1 (mul (pow (listDef_36 x.1 x.2.1.aux_sym_2463 x.2.1.delta) x.2.1.fld_619)
                (pow (listDef_36 x.1 x.2.1.aux_sym_2463 y.1) x.2.1.fld_619))
          (add (aux_decl_468 (y.2.1.zip x.2.2.1)) (aux_decl_468 (y.2.2.zip x.2.2.2)))) := by
    have hT := computable_lem_279 (computable_lem_279
      (Primrec.beq.to_comp.comp
        (Primrec.list_length.to_comp.comp (Computable.fst.comp (Computable.snd.comp hy)))
        (Primrec.list_length.to_comp.comp (hρ.comp hx)))
      (Primrec.beq.to_comp.comp
        (Primrec.list_length.to_comp.comp (Computable.snd.comp (Computable.snd.comp hy)))
        (Primrec.list_length.to_comp.comp (he.comp hx))))
      (heq.comp ((hn.comp hx).pair ((hmul.comp
          (aux_sym_5406.comp (h_step_19430 (computable_lem_187.to_comp.comp (hs.comp hx))) hce)
          (aux_sym_5406.comp (h_step_19430 (Computable.fst.comp hy)) hce)).pair
        (aux_sym_1264.comp
          (aux_sym_2720.comp (computable_list_lem_23.to_comp.comp (Computable.fst.comp (Computable.snd.comp hy))
            (hρ.comp hx)))
          (aux_sym_2720.comp (computable_list_lem_23.to_comp.comp (Computable.snd.comp (Computable.snd.comp hy))
            (he.comp hx)))))))
    exact hT
  refine computable_lem_279 ?_ ?_
  · exact (Primrec.beq.to_comp.comp
      (Primrec.list_length.to_comp.comp (computable_lem_443.to_comp.comp hs))
      (Primrec.list_length.to_comp.comp heqs)).of_eq fun _ => rfl
  · exact (computable_of_list_lem_20
      (computable_list_lem_23.to_comp.comp heqs (computable_lem_443.to_comp.comp hs)) h_step_46102).of_eq
      fun _ => rfl

private theorem computable_list_lem_14 (h : computableListDef_11) :
    Computable fun x : ℕ × AuxNs2933 × List AuxNs2550 × List AuxNs2550 =>
      x.2.1.check x.1 x.2.2.1 x.2.2.2 := by
  have hA := computable_list_lt_lem h
  have hB := computable_list_lem_25 h
  have hC := computable_list_lem_29 h
  have hD := computable_list_lem_24 h
  refine (computable_lem_279 (computable_lem_279 (computable_lem_279 hA hB) hC) hD).of_eq fun x => ?_
  simp only [AuxNs2933.check, Bool.and_assoc]

private theorem computable_lem_217 (h : computableListDef_11) :
    Computable fun p : ℕ × AuxNs2933 => p.2.size p.1 := by
  have heqs := computable_lem_382 h
  have hsize := h.2.2.2.2.2.2.2.2.2.2.2.2
  have hl := computable_sum_of_list_lem_2 (computable_of_list_lem_10 (g := fun (_ : ℕ × AuxNs2933) (z : ℤ) =>
    z.natAbs) (computable_lem_12.to_comp.comp Computable.snd)
    (computable_lem_519.to_comp.comp Computable.snd))
  have hp := computable_sum_of_list_lem_2 (computable_of_list_lem_10
    (g := fun (p : ℕ × AuxNs2933) (q : AuxNs2550) => AuxNs2550.size (p.1 + 1) q)
    (Primrec.list_cons.to_comp.comp (computable_lem_187.to_comp.comp Computable.snd) heqs)
    (hsize.comp (Primrec.nat_add.to_comp.comp (Computable.fst.comp Computable.fst)
      (Computable.const 1)) Computable.snd))
  exact Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp
    (Primrec.nat_add.to_comp.comp Computable.fst (Computable.const 1)) hl) hp

theorem aux_lem_31985 : auxDef_4128 := by
  intro h
  have h_step_45082 := computable_list_lem_14 h
  have aux_sym_4289 := computable_lem_217 h
  obtain ⟨aux_sym_1264, -, -, -, hconst, -, -, -, aux_sym_2720, hsub, heq, -⟩ := h
  refine ⟨?_, ?_⟩
  · simp only [listDef_71]
    have hn : Computable fun y : ℕ × List AuxNs2550 × listDef_37 => y.1 := Computable.fst
    have hρ : Computable fun y : ℕ × List AuxNs2550 × listDef_37 => y.2.1 :=
      Computable.fst.comp Computable.snd
    have hS : Computable fun y : ℕ × List AuxNs2550 × listDef_37 => y.2.2.1 :=
      Computable.fst.comp (Computable.snd.comp Computable.snd)
    have hA : Computable fun y : ℕ × List AuxNs2550 × listDef_37 => y.2.2.2.1 :=
      Computable.fst.comp (Computable.snd.comp (Computable.snd.comp Computable.snd))
    have hB : Computable fun y : ℕ × List AuxNs2550 × listDef_37 => y.2.2.2.2.1 :=
      Computable.fst.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp
        Computable.snd)))
    have hz : Computable fun y : ℕ × List AuxNs2550 × listDef_37 => y.2.2.2.2.2 :=
      Computable.snd.comp (Computable.snd.comp (Computable.snd.comp (Computable.snd.comp
        Computable.snd)))
    have hg : Computable₂ fun (y : ℕ × List AuxNs2550 × listDef_37) (s : AuxNs2933) =>
        s.auxDef_7038 y.1 := by
      have hT := hsub.comp ((hn.comp Computable.fst).pair
        ((computable_lem_12.to_comp.comp Computable.snd).pair
          (computable_lem_187.to_comp.comp Computable.snd)))
      exact hT
    have h_step_25383 := computable_of_list_lem_10 hS hg
    have h_step_46102 : Computable₂ fun (y : ℕ × List AuxNs2550 × listDef_37) (t : ℕ) =>
        (y.2.2.1.getD t default).check y.1 y.2.1
          ((y.2.2.1.map (AuxNs2933.auxDef_7038 y.1)).take t) := by
      have hT := h_step_45082.comp ((hn.comp Computable.fst).pair
        (((Primrec.list_getD default).to_comp.comp (hS.comp Computable.fst) Computable.snd).pair
          ((hρ.comp Computable.fst).pair
            (Primrec.list_take.to_comp.comp Computable.snd (h_step_25383.comp Computable.fst)))))
      exact hT
    refine computable_lem_279 (computable_lem_279 (computable_lem_279 (computable_lem_279 ?_ ?_) ?_) ?_) ?_
    · exact (Primrec.not.to_comp.comp (Primrec.beq.to_comp.comp hz (Computable.const 0))).of_eq
        fun _ => rfl
    · exact (Primrec.beq.to_comp.comp (Primrec.list_length.to_comp.comp hA)
        (Primrec.list_length.to_comp.comp hρ)).of_eq fun _ => rfl
    · exact (Primrec.beq.to_comp.comp (Primrec.list_length.to_comp.comp hB)
        (Primrec.list_length.to_comp.comp hS)).of_eq fun _ => rfl
    · exact (heq.comp (hn.pair ((aux_sym_1264.comp (aux_sym_2720.comp (computable_list_lem_23.to_comp.comp hA hρ))
        (aux_sym_2720.comp (computable_list_lem_23.to_comp.comp hB h_step_25383))).pair (hconst.comp hz)))).of_eq
        fun _ => rfl
    · exact (computable_of_list_lem_20 (Primrec.list_range.to_comp.comp
        (Primrec.list_length.to_comp.comp hS)) h_step_46102).of_eq fun _ => rfl
  · have hS : Computable fun y : ℕ × listDef_37 => y.2.1 := Computable.fst.comp Computable.snd
    have hg : Computable₂ fun (y : ℕ × listDef_37) (s : AuxNs2933) => s.size y.1 := by
      have hp : Computable fun p : (ℕ × listDef_37) × AuxNs2933 => (p.1.1, p.2) :=
        (Computable.fst.comp Computable.fst).pair Computable.snd
      have hT := aux_sym_4289.comp hp
      exact hT
    have hsum := computable_sum_of_list_lem_2 (computable_of_list_lem_10 hS hg)
    exact (Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp hsum Computable.fst)
      (Computable.const 1)).of_eq fun y => rfl

end aux_sym_5167.aux_sym_6953
