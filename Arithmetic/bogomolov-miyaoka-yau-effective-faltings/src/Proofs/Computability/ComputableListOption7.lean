module

public import Proofs.MvPolynomial.MvpolyComputableFinset5

@[expose] public section

namespace aux_sym_5167.V.aux_sym_956

open Primrec

variable {α β γ σ : Type} [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable σ]

private lemma computable_of_list_lem_7 {f : α → List β} {g : α → β → Bool} (hf : Primrec f) (hg : Primrec₂ g) :
    Primrec fun a => (f a).all (g a) :=
  (list_foldr (h := fun a p => g a p.1 && p.2) hf (const true)
    (Primrec.and.comp (hg.comp fst (fst.comp snd)) (snd.comp snd)).to₂).of_eq fun a => by
      induction f a <;> simp [*]

private lemma computable_of_list_lem_28 {f : α → List β} {g : α → β → Bool} (hf : Primrec f) (hg : Primrec₂ g) :
    Primrec fun a => (f a).any (g a) :=
  (list_foldr (h := fun a p => g a p.1 || p.2) hf (const false)
    (Primrec.or.comp (hg.comp fst (fst.comp snd)) (snd.comp snd)).to₂).of_eq fun a => by
      induction f a <;> simp [*]

private lemma computable_of_list_lem_6 {f : α → List β} {g : α → β → Bool} (hf : Primrec f)
    (hg : Primrec₂ g) : Primrec fun a => (f a).countP (g a) :=
  (list_foldr (h := fun a p => bif g a p.1 then p.2 + 1 else p.2) hf (const 0)
    (Primrec.cond (hg.comp fst (fst.comp snd)) (succ.comp (snd.comp snd))
      (snd.comp snd)).to₂).of_eq fun a => by
      induction f a with
      | nil => simp
      | cons b l ih => cases h : g a b <;> simp [h, ← ih]

private lemma computable_of_list_lem_12 {f : α → List β} {g : α → β → Bool} (hf : Primrec f)
    (hg : Primrec₂ g) : Primrec fun a => (f a).filter (g a) :=
  (list_foldr (h := fun a p => bif g a p.1 then p.1 :: p.2 else p.2) hf (const [])
    (Primrec.cond (hg.comp fst (fst.comp snd)) (list_cons.comp (fst.comp snd) (snd.comp snd))
      (snd.comp snd)).to₂).of_eq fun a => by
      induction f a with
      | nil => simp
      | cons b l ih => cases h : g a b <;> simp [h, ← ih]

private lemma computable_lem_246 [BEq β] [LawfulBEq β] : Primrec₂ fun a b : β => a == b := by
  classical
  exact (Primrec.eq.decide (α := β)).of_eq fun a b => by
    cases h : (a == b) <;> simp_all

private lemma computable_list_lem_18 [BEq β] [LawfulBEq β] :
    Primrec₂ fun (l : List β) b => l.count b :=
  by
  have h : Primrec fun p : List β × β => p.1.countP fun x => x == p.2 :=
    computable_of_list_lem_6 fst ((computable_lem_246 (β := β)).comp₂ Primrec₂.right (snd.comp₂ Primrec₂.left))
  exact Primrec₂.mk (h.of_eq fun p => List.count_eq_countP.symm)

private lemma computable_list_lem_2 [BEq β] [LawfulBEq β] :
    Primrec₂ fun (l : List β) b => l.contains b :=
  by
  have h : Primrec fun p : List β × β => p.1.any fun x => p.2 == x :=
    computable_of_list_lem_28 fst ((computable_lem_246 (β := β)).comp₂ (snd.comp₂ Primrec₂.left) Primrec₂.right)
  refine Primrec₂.mk (h.of_eq fun ⟨l, b⟩ => ?_)
  induction l with
  | nil => simp
  | cons x l ih => cases h : b == x <;> simp_all

private lemma computable_list_lem_28 [BEq β] [LawfulBEq β] :
    Primrec₂ fun (l : List β) b => l.erase b := by
  have h : Primrec fun p : List β × β => p.1.foldr
      (fun x q => (x :: q.1, bif x == p.2 then q.1 else x :: q.2)) (([] : List β), ([] : List β)) :=
    list_foldr fst (const ([], []))
      (pair (list_cons.comp (fst.comp snd) (fst.comp (snd.comp snd)))
        (Primrec.cond (computable_lem_246.comp (fst.comp snd) (snd.comp fst)) (fst.comp (snd.comp snd))
          (list_cons.comp (fst.comp snd) (snd.comp (snd.comp snd))))).to₂
  refine Primrec₂.mk ((snd.comp h).of_eq fun p => ?_)
  obtain ⟨l, b⟩ := p
  suffices l.foldr (fun x q => (x :: q.1, bif x == b then q.1 else x :: q.2)) ([], []) =
      (l, l.erase b) by simp only [this]
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.foldr_cons, ih, List.erase_cons]
    cases h : x == b <;> simp

private lemma computable_list_lem_31 : Primrec₂ fun (n : ℕ) (b : β) => List.replicate n b :=
  Primrec₂.mk <| (list_map (list_range.comp fst) (snd.comp₂ Primrec₂.left)).of_eq fun p => by
    simp [List.map_const']

private lemma computable_list_lem_26 [Inhabited β] [Inhabited γ] :
    Primrec₂ fun (l : List β) (m : List γ) => l.zip m := by
  have h : Primrec fun p : List β × List γ => (List.range (min p.1.length p.2.length)).map
      fun i => (p.1.getI i, p.2.getI i) :=
    list_map (list_range.comp (nat_min.comp (list_length.comp fst) (list_length.comp snd)))
      (pair (list_getI.comp (fst.comp fst) snd) (list_getI.comp (snd.comp fst) snd)).to₂
  refine Primrec₂.mk (h.of_eq fun p => ?_)
  apply List.ext_getElem
  · simp
  · intro n h1 h2
    simp only [List.length_map, List.length_range] at h1
    simp [List.getI_eq_getElem _ (lt_of_lt_of_le h1 (min_le_left _ _)),
      List.getI_eq_getElem _ (lt_of_lt_of_le h1 (min_le_right _ _))]

private lemma computable_list_lem_17 [Inhabited β] : Primrec fun l : List β => l.zipIdx :=
  (computable_list_lem_26.comp Primrec.id (list_range.comp list_length)).of_eq fun l => by
    simp [List.zipIdx_eq_zip_range', List.range_eq_range']

private lemma computable_list_lem_32 [Inhabited β] [Inhabited γ] {f : α → List β} {g : α → List γ}
    {h : α → β → γ → σ} (hf : Primrec f) (hg : Primrec g)
    (hh : Primrec₂ fun a (p : β × γ) => h a p.1 p.2) :
    Primrec fun a => List.zipWith (h a) (f a) (g a) :=
  (list_map (computable_list_lem_26.comp hf hg) hh).of_eq fun a => by
    generalize f a = l
    generalize g a = m
    induction l generalizing m with
    | nil => simp
    | cons x l ih => cases m <;> simp [ih]

private lemma computable_list_lem_20 : Primrec fun L : List (List β) => L.sections :=
  (list_foldr (h := fun _ p => p.2.flatMap fun s => p.1.map fun b => b :: s) Primrec.id
    (const [[]]) (list_flatMap (snd.comp snd) (list_map (fst.comp (snd.comp fst))
      (list_cons.comp₂ Primrec₂.right (snd.comp₂ Primrec₂.left))).to₂).to₂).of_eq fun L => by
    induction L with
    | nil => rfl
    | cons l L ih => simp only [id] at ih ⊢; simp_all [List.sections]

private lemma computable_list_lem_9 : Primrec₂ fun l m : List ℕ => l.isPerm m := by
  have h : Primrec₂ fun l m : List ℕ => (l ++ m).all fun x => l.count x == m.count x :=
    computable_of_list_lem_7 (list_append.comp fst snd) (computable_lem_246.comp₂
      (computable_list_lem_18.comp₂ (fst.comp₂ Primrec₂.left) Primrec₂.right)
      (computable_list_lem_18.comp₂ (snd.comp₂ Primrec₂.left) Primrec₂.right))
  refine h.of_eq fun l m => ?_
  rw [Bool.eq_iff_iff, List.isPerm_iff, List.perm_iff_count]
  simp only [List.all_eq_true, beq_iff_eq]
  constructor
  · intro H a
    by_cases ha : a ∈ l ++ m
    · exact H a ha
    · simp only [List.mem_append, not_or] at ha
      rw [List.count_eq_zero_of_not_mem ha.1, List.count_eq_zero_of_not_mem ha.2]
  · exact fun H a _ => H a


private lemma computable_list_lem_33 :
    Primrec₂ fun m m' : Bool × List ℕ => (xor m.1 m'.1, m.2 ++ m'.2) :=
  Primrec₂.mk <| pair ((dom_bool₂ xor).comp (fst.comp fst) (fst.comp snd))
    (list_append.comp (snd.comp fst) (snd.comp snd))

private lemma computable_lem_644 : Primrec₂ AuxNs44.aux_sym_60 := by
  have h : Primrec fun p : AuxNs44 × AuxNs44 => p.1 ++ p.2.map fun m => (!m.1, m.2) :=
    list_append.comp fst (list_map snd (pair (Primrec.not.comp (fst.comp snd))
      (snd.comp snd)).to₂)
  exact Primrec₂.mk (h.of_eq fun _ => rfl)

private lemma computable_lem_463 : Primrec₂ AuxNs44.mul := by
  have h : Primrec fun p : AuxNs44 × AuxNs44 =>
      p.1.flatMap fun m => p.2.map fun m' => (xor m.1 m'.1, m.2 ++ m'.2) :=
    list_flatMap fst (list_map (snd.comp fst) (computable_list_lem_33.comp (snd.comp fst) snd).to₂).to₂
  exact Primrec₂.mk (h.of_eq fun _ => rfl)

private lemma computable_lem_93 : Primrec₂ AuxNs44.aux_decl_81 := by
  have h : Primrec fun x : ℕ × AuxNs44 =>
      x.2.flatMap fun m => List.replicate (m.2.count x.1) (m.1, m.2.erase x.1) :=
    list_flatMap snd (computable_list_lem_31.comp (computable_list_lem_18.comp (snd.comp snd) (fst.comp fst))
      (pair (fst.comp snd) (computable_list_lem_28.comp (snd.comp snd) (fst.comp fst)))).to₂
  exact Primrec₂.mk (h.of_eq fun _ => rfl)

private lemma computable_lem_653 : Primrec₂ AuxNs44.aux_decl_262 := by
  have h : Primrec fun x : List AuxNs44 × List AuxNs44 => (List.zipWith AuxNs44.mul x.1 x.2).flatten :=
    list_flatten.comp (computable_list_lem_32 (h := fun _ => AuxNs44.mul) fst snd
      (computable_lem_463.comp (fst.comp snd) (snd.comp snd)).to₂)
  exact Primrec₂.mk (h.of_eq fun _ => rfl)

private lemma computable_lem_803 : Primrec AuxNs44.auxDef_130 := by
  have h : Primrec fun p : AuxNs44 => p.all fun m =>
      p.countP (fun m' => m'.1 && m'.2.isPerm m.2) == p.countP fun m' => !m'.1 && m'.2.isPerm m.2 :=
    computable_of_list_lem_7 .id (computable_lem_246.comp
      (computable_of_list_lem_6 fst (Primrec.and.comp (fst.comp snd)
        (computable_list_lem_9.comp (snd.comp snd) (snd.comp (snd.comp fst)))).to₂)
      (computable_of_list_lem_6 fst (Primrec.and.comp (Primrec.not.comp (fst.comp snd))
        (computable_list_lem_9.comp (snd.comp snd) (snd.comp (snd.comp fst)))).to₂)).to₂
  exact h.of_eq fun _ => rfl

private lemma computable_list_lem_15 : Primrec fun x : ℕ × List ℕ × AuxNs44 => x.2.2.listDef_72 x.1 x.2.1 := by
  have h : Primrec fun x : ℕ × List ℕ × AuxNs44 =>
      x.2.2.all fun m => m.2.all fun i => decide (i < x.1) || x.2.1.contains i :=
    computable_of_list_lem_7 (snd.comp snd) (computable_of_list_lem_7 (snd.comp snd) (Primrec.or.comp
      (nat_lt.decide.comp snd (fst.comp (fst.comp fst)))
      (computable_list_lem_2.comp (fst.comp (snd.comp (fst.comp fst))) snd)).to₂).to₂
  exact h.of_eq fun _ => rfl

private lemma computable_lem_329 : Primrec₂ AuxNs44.auxDef_159 := by
  have h : Primrec fun x : ℕ × AuxNs44 => x.2.listDef_72 x.1 [] && !x.2.auxDef_130 :=
    Primrec.and.comp (computable_list_lem_15.comp (pair fst (pair (const []) snd)))
      (Primrec.not.comp (computable_lem_803.comp snd))
  exact Primrec₂.mk (h.of_eq fun _ => rfl)

private lemma computable_lem_680 : Primrec₂ AuxNs44.aux_decl_332 := by
  have h : Primrec fun x : ℕ × List AuxNs44 => (false, List.replicate x.2.length x.1) ::
      x.2.zipIdx.flatMap fun c => c.1.map fun m =>
        (m.1, m.2.filter (fun i => decide (i < x.1)) ++ List.replicate c.2 x.1) :=
    list_cons.comp (pair (const false) (computable_list_lem_31.comp (list_length.comp snd) fst))
      (list_flatMap (computable_list_lem_17.comp snd) (list_map (fst.comp snd) (pair (fst.comp snd)
        (list_append.comp
          (computable_of_list_lem_12 (snd.comp snd)
            (nat_lt.decide.comp snd (fst.comp (fst.comp (fst.comp fst)))).to₂)
          (computable_list_lem_31.comp (snd.comp (snd.comp fst)) (fst.comp (fst.comp fst))))).to₂).to₂)
  exact Primrec₂.mk (h.of_eq fun _ => rfl)

private instance h_step_38852 : Primcodable AuxNs4737 := inferInstance

private instance h_step_30819 : Primcodable AuxNs5049 := inferInstance

private lemma computable_lem_35 : Primrec AuxNs4737.aux_sym_1281 :=
  (list_append.comp fst (fst.comp snd)).of_eq fun _ => rfl

private lemma computable_lem_451 : Primrec fun x : AuxNs4737 × ℕ × ℕ => x.1.aux_sym_16 x.2.1 x.2.2 := by
  have aux_sym_2167 : Primrec fun x : AuxNs4737 × ℕ × ℕ => x.1.2.1 := fst.comp (snd.comp fst)
  have aux_sym_9551 : Primrec fun x : AuxNs4737 × ℕ × ℕ => x.1.2.2.1 := fst.comp (snd.comp (snd.comp fst))
  have pj : Primrec fun x : AuxNs4737 × ℕ × ℕ => x.1.2.2.2.1 :=
    fst.comp (snd.comp (snd.comp (snd.comp fst)))
  have pt : Primrec fun x : AuxNs4737 × ℕ × ℕ => x.1.2.2.2.2 :=
    snd.comp (snd.comp (snd.comp (snd.comp fst)))
  have aux_sym_6909 : Primrec fun x : AuxNs4737 × ℕ × ℕ => x.1.aux_sym_1281 := computable_lem_35.comp fst
  have pa : Primrec fun x : AuxNs4737 × ℕ × ℕ => x.2.1 := fst.comp snd
  have aux_sym_1137 : Primrec fun x : AuxNs4737 × ℕ × ℕ => x.2.2 := snd.comp snd
  have c1 : Primrec fun x : AuxNs4737 × ℕ × ℕ => x.1.1.length + x.2.1 == x.2.2 :=
    computable_lem_246.comp (nat_add.comp (list_length.comp (fst.comp fst)) pa) aux_sym_1137
  have c2 : Primrec fun x : AuxNs4737 × ℕ × ℕ => x.1.2.2.1.length == x.1.2.1.length :=
    computable_lem_246.comp (list_length.comp aux_sym_9551) (list_length.comp aux_sym_2167)
  have aux_sym_10146 : Primrec fun x : AuxNs4737 × ℕ × ℕ => x.1.2.2.2.1.length == x.1.2.1.length :=
    computable_lem_246.comp (list_length.comp pj) (list_length.comp aux_sym_2167)
  have aux_sym_10046 : Primrec fun x : AuxNs4737 × ℕ × ℕ => x.1.2.2.2.2.length == x.2.2 + 1 :=
    computable_lem_246.comp (list_length.comp pt) (succ.comp aux_sym_1137)
  have aux_sym_4544 : Primrec fun x : AuxNs4737 × ℕ × ℕ =>
      x.1.aux_sym_1281.all fun i => decide (x.2.2 < i) && x.1.aux_sym_1281.count i == 1 :=
    computable_of_list_lem_7 aux_sym_6909 (Primrec.and.comp (nat_lt.decide.comp (aux_sym_1137.comp fst) snd)
      (computable_lem_246.comp (computable_list_lem_18.comp (aux_sym_6909.comp fst) snd) (const 1))).to₂
  have aux_sym_6327 : Primrec fun x : AuxNs4737 × ℕ × ℕ => x.1.2.2.1.all (AuxNs44.listDef_72 x.2.1 x.1.aux_sym_1281) :=
    computable_of_list_lem_7 aux_sym_9551 (computable_list_lem_15.comp (pair (pa.comp fst) (pair (aux_sym_6909.comp fst) snd))).to₂
  have aux_sym_6317 : Primrec fun x : AuxNs4737 × ℕ × ℕ =>
      x.1.2.2.2.1.all fun c => c.all (AuxNs44.listDef_72 x.2.1 x.1.aux_sym_1281) :=
    computable_of_list_lem_7 pj (computable_of_list_lem_7 snd (computable_list_lem_15.comp
      (pair (pa.comp (fst.comp fst)) (pair (aux_sym_6909.comp (fst.comp fst)) snd))).to₂).to₂
  have aux_sym_4986 : Primrec fun x : AuxNs4737 × ℕ × ℕ => x.1.2.2.2.2.all fun t =>
      x.1.aux_sym_1281.contains t.1 && x.1.aux_sym_1281.contains t.2.1 && x.1.aux_sym_1281.contains t.2.2 :=
    computable_of_list_lem_7 pt (Primrec.and.comp (Primrec.and.comp
      (computable_list_lem_2.comp (aux_sym_6909.comp fst) (fst.comp snd))
      (computable_list_lem_2.comp (aux_sym_6909.comp fst) (fst.comp (snd.comp snd))))
      (computable_list_lem_2.comp (aux_sym_6909.comp fst) (snd.comp (snd.comp snd)))).to₂
  exact (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp c1 c2) aux_sym_10146) aux_sym_10046) aux_sym_4544) aux_sym_6327) aux_sym_6317) aux_sym_4986).of_eq
    fun _ => rfl

private lemma computable_lem_378 : Primrec AuxNs4737.listDef_88 := by
  have aux_sym_2167 : Primrec fun C : AuxNs4737 => C.2.1 := fst.comp snd
  have aux_sym_9551 : Primrec fun C : AuxNs4737 => C.2.2.1 := fst.comp (snd.comp snd)
  have pj : Primrec fun C : AuxNs4737 => C.2.2.2.1 := fst.comp (snd.comp (snd.comp snd))
  have pt : Primrec fun C : AuxNs4737 => C.2.2.2.2 := snd.comp (snd.comp (snd.comp snd))
  have hA : Primrec fun C : AuxNs4737 =>
      C.aux_sym_1281.map fun i => ([(false, [i, i + 1]), (true, [])] : AuxNs44) :=
    list_map computable_lem_35 (list_cons.comp (pair (const false)
      (list_cons.comp snd (list_cons.comp (succ.comp snd) (const []))))
      (const [(true, [])])).to₂
  have hD : Primrec fun C : AuxNs4737 =>
      C.2.2.1.zipIdx.flatMap fun r => C.2.2.2.1.zipIdx.map fun c =>
        (AuxNs44.aux_decl_262 (C.2.1.map fun l => r.1.aux_decl_81 l) c.1).aux_sym_60
          (if r.2 = c.2 then [(false, [])] else []) :=
    list_flatMap (computable_list_lem_17.comp aux_sym_9551) (list_map (computable_list_lem_17.comp (pj.comp fst))
      (computable_lem_644.comp
        (computable_lem_653.comp (list_map (aux_sym_2167.comp (fst.comp fst))
          (computable_lem_93.comp snd (fst.comp (snd.comp (fst.comp fst)))).to₂) (fst.comp snd))
        (Primrec.ite (Primrec.eq.comp (snd.comp (snd.comp fst)) (snd.comp snd))
          (const [(false, [])]) (const []))).to₂).to₂
  have hE : Primrec fun C : AuxNs4737 => C.2.2.2.2.zipIdx.map fun t =>
      ([(false, [t.1.2.1, t.2]), (true, [t.1.1]), (false, [t.1.2.2])] : AuxNs44) :=
    list_map (computable_list_lem_17.comp pt) (list_cons.comp
      (pair (const false) (list_cons.comp (fst.comp (snd.comp (fst.comp snd)))
        (list_cons.comp (snd.comp snd) (const []))))
      (list_cons.comp (pair (const true) (list_cons.comp (fst.comp (fst.comp snd)) (const [])))
        (list_cons.comp (pair (const false)
          (list_cons.comp (snd.comp (snd.comp (fst.comp snd))) (const []))) (const [])))).to₂
  exact (list_append.comp (list_append.comp (list_append.comp hA aux_sym_9551) hD) hE).of_eq fun _ => rfl

private lemma computable_lem_318 : Primrec fun x : AuxNs5049 × ℕ => x.1.equations x.2 := by
  have h : Primrec fun x : AuxNs5049 × ℕ => x.1.1 :: x.1.2.1.zipIdx.map fun d =>
      (d.1.1.mul [(false, [x.2 + 1 + d.2])]).aux_sym_60 d.1.2 :=
    list_cons.comp (fst.comp fst) (list_map (computable_list_lem_17.comp (fst.comp (snd.comp fst)))
      (computable_lem_644.comp (computable_lem_463.comp (fst.comp (fst.comp snd))
        (list_cons.comp (pair (const false) (list_cons.comp
          (nat_add.comp (succ.comp (snd.comp fst)) (snd.comp snd)) (const []))) (const [])))
        (snd.comp (fst.comp snd))).to₂)
  exact h.of_eq fun _ => rfl

private lemma computable_lem_166 : Primrec AuxNs5049.auxDef_10059 := by
  have h : Primrec fun P : AuxNs5049 => (P.2.2.1.map fun C => C.aux_sym_1281.map (· + 1)).sections :=
    computable_list_lem_20.comp (list_map (fst.comp (snd.comp snd))
      (list_map (computable_lem_35.comp snd) (succ.comp snd).to₂).to₂)
  exact h.of_eq fun _ => rfl

private lemma computable_lem_139 : Primrec AuxNs5049.listDef_88 := by
  have h : Primrec fun P : AuxNs5049 => P.2.2.1.flatMap AuxNs4737.listDef_88 ++
      P.2.2.2.1.map fun c => c.1.aux_sym_60 c.2 :=
    list_append.comp (list_flatMap (fst.comp (snd.comp snd)) (computable_lem_378.comp snd).to₂)
      (list_map (fst.comp (snd.comp (snd.comp snd)))
        (computable_lem_644.comp (fst.comp snd) (snd.comp snd)).to₂)
  exact h.of_eq fun _ => rfl

private lemma computable_lem_733 : Primrec fun x : AuxNs5049 × ℕ × ℕ => x.1.check x.2.1 x.2.2 := by
  have pa : Primrec fun x : AuxNs5049 × ℕ × ℕ => x.2.1 := fst.comp snd
  have aux_sym_1137 : Primrec fun x : AuxNs5049 × ℕ × ℕ => x.2.2 := snd.comp snd
  have pE : Primrec fun x : AuxNs5049 × ℕ × ℕ => x.1.2.2.2.1 :=
    fst.comp (snd.comp (snd.comp (snd.comp fst)))
  have h_step_7399 : Primrec fun x : AuxNs5049 × ℕ × ℕ => x.1.2.2.2.2 :=
    snd.comp (snd.comp (snd.comp (snd.comp fst)))
  have aux_sym_10198 : Primrec fun x : AuxNs5049 × ℕ × ℕ => x.1.auxDef_10059 := computable_lem_166.comp fst
  have aux_sym_1102 : Primrec fun x : AuxNs5049 × ℕ × ℕ => x.1.listDef_88 := computable_lem_139.comp fst
  have d1 : Primrec fun x : AuxNs5049 × ℕ × ℕ => x.1.1.listDef_72 (x.2.2 + 1) [] :=
    computable_list_lem_15.comp (pair (succ.comp aux_sym_1137) (pair (const []) (fst.comp fst)))
  have d2 : Primrec fun x : AuxNs5049 × ℕ × ℕ =>
      x.1.2.1.all fun d => d.1.auxDef_159 x.2.2 && d.2.listDef_72 (x.2.2 + 1) [] :=
    computable_of_list_lem_7 (fst.comp (snd.comp fst)) (Primrec.and.comp
      (computable_lem_329.comp (aux_sym_1137.comp fst) (fst.comp snd))
      (computable_list_lem_15.comp (pair (succ.comp (aux_sym_1137.comp fst)) (pair (const []) (snd.comp snd))))).to₂
  have d3 : Primrec fun x : AuxNs5049 × ℕ × ℕ => x.1.2.2.1.all (·.aux_sym_16 x.2.1 x.2.2) :=
    computable_of_list_lem_7 (fst.comp (snd.comp (snd.comp fst)))
      (computable_lem_451.comp (pair snd (pair (pa.comp fst) (aux_sym_1137.comp fst)))).to₂
  have aux_sym_5663 : Primrec fun x : AuxNs5049 × ℕ × ℕ => x.1.2.2.2.1.length == x.1.auxDef_10059.length :=
    computable_lem_246.comp (list_length.comp pE) (list_length.comp aux_sym_10198)
  have aux_sym_6133 : Primrec fun x : AuxNs5049 × ℕ × ℕ => (x.1.2.2.2.1.zip x.1.auxDef_10059).all fun c =>
      c.1.1.auxDef_159 x.2.1 && c.1.2.listDef_72 x.2.1 c.2 && c.1.2.all fun m => m.2.any (x.2.1 ≤ ·) :=
    computable_of_list_lem_7 (computable_list_lem_26.comp pE aux_sym_10198) (Primrec.and.comp (Primrec.and.comp
      (computable_lem_329.comp (pa.comp fst) (fst.comp (fst.comp snd)))
      (computable_list_lem_15.comp (pair (pa.comp fst) (pair (snd.comp snd) (snd.comp (fst.comp snd))))))
      (computable_of_list_lem_7 (snd.comp (fst.comp snd)) (computable_of_list_lem_28 (snd.comp snd)
        (nat_le.decide.comp (pa.comp (fst.comp (fst.comp fst))) snd).to₂).to₂)).to₂
  have aux_sym_7310 : Primrec fun x : AuxNs5049 × ℕ × ℕ => x.1.2.2.2.2.length == x.1.listDef_88.length :=
    computable_lem_246.comp (list_length.comp h_step_7399) (list_length.comp aux_sym_1102)
  have h_step_52562 : Primrec fun x : AuxNs5049 × ℕ × ℕ => (x.1.2.2.2.2.zip x.1.listDef_88).all fun q =>
      q.1.1.auxDef_159 x.2.2 &&
        ((q.1.1.mul q.2).aux_sym_60 (AuxNs44.aux_decl_262 q.1.2 (x.1.equations x.2.2))).auxDef_130 :=
    computable_of_list_lem_7 (computable_list_lem_26.comp h_step_7399 aux_sym_1102) (Primrec.and.comp
      (computable_lem_329.comp (aux_sym_1137.comp fst) (fst.comp (fst.comp snd)))
      (computable_lem_803.comp (computable_lem_644.comp (computable_lem_463.comp (fst.comp (fst.comp snd))
        (snd.comp snd)) (computable_lem_653.comp (snd.comp (fst.comp snd))
          (computable_lem_318.comp (pair (fst.comp fst) (aux_sym_1137.comp fst))))))).to₂
  exact (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (Primrec.and.comp (Primrec.and.comp d1 d2) d3) aux_sym_5663) aux_sym_6133) aux_sym_7310) h_step_52562).of_eq fun _ => rfl

private lemma computable_lem_656 : Primrec₂ listDef_16 := by
  have p1 : Primrec fun x : (ℕ × ℕ × List AuxNs44) × List AuxNs5049 => x.1.1 := fst.comp fst
  have aux_sym_1137 : Primrec fun x : (ℕ × ℕ × List AuxNs44) × List AuxNs5049 => x.1.1 + x.1.2.1 :=
    nat_add.comp p1 (fst.comp (snd.comp fst))
  have h : Primrec fun x : (ℕ × ℕ × List AuxNs44) × List AuxNs5049 =>
      ((AuxNs44.aux_decl_332 (x.1.1 + x.1.2.1) x.1.2.2).aux_sym_60
        (x.2.foldr (fun P q => P.1.mul q) [(false, [])])).auxDef_130 &&
        x.2.all (·.check x.1.1 (x.1.1 + x.1.2.1)) :=
    Primrec.and.comp (computable_lem_803.comp (computable_lem_644.comp
      (computable_lem_680.comp aux_sym_1137 (snd.comp (snd.comp fst)))
      (list_foldr snd (const [(false, [])])
        (computable_lem_463.comp (fst.comp (fst.comp snd)) (snd.comp snd)).to₂)))
      (computable_of_list_lem_7 snd (computable_lem_733.comp (pair snd (pair (p1.comp fst) (aux_sym_1137.comp fst)))).to₂)
  exact Primrec₂.mk (h.of_eq fun _ => rfl)

theorem aux_lem_31747 : computableDef_18 := by
  have h := option_casesOn (Primrec.decode (α := ℕ × ℕ × List AuxNs44) |>.comp fst) (const true)
    (option_casesOn (Primrec.decode₂ (α := List AuxNs5049) |>.comp (snd.comp fst)) (const false)
      (computable_lem_656.comp (snd.comp fst) snd).to₂).to₂
  refine Primrec₂.mk (h.of_eq fun x => ?_)
  unfold listOptionDef
  dsimp only
  cases (Encodable.decode x.1 : Option (ℕ × ℕ × List AuxNs44)) <;>
    cases Encodable.decode₂ (List AuxNs5049) x.2 <;> rfl

end aux_sym_5167.V.aux_sym_956
