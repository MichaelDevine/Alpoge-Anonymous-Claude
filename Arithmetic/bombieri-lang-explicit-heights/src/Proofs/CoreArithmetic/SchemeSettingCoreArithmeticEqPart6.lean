module

public import Proofs.PolynomialRings.SchemeSettingSearchProcedure

@[expose] public section

namespace Arithmetic2.V.SchemeSetting

open Primrec

variable {α β γ σ : Type} [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable σ]

private lemma core_arithmetic_eq_lem_4520 {f : α → List β} {g : α → β → Bool} (hf : Primrec f) (hg : Primrec₂ g) :
    Primrec fun a => (f a).all (g a) :=
  (list_foldr (h := fun a p => g a p.1 && p.2) hf (const true)
    (Primrec.and.comp (hg.comp fst (fst.comp snd)) (snd.comp snd)).to₂).of_eq fun a => by
      induction f a <;> simp [*]

private lemma core_arithmetic_eq_lem_21922 {f : α → List β} {g : α → β → Bool} (hf : Primrec f) (hg : Primrec₂ g) :
    Primrec fun a => (f a).any (g a) :=
  (list_foldr (h := fun a p => g a p.1 || p.2) hf (const false)
    (Primrec.or.comp (hg.comp fst (fst.comp snd)) (snd.comp snd)).to₂).of_eq fun a => by
      induction f a <;> simp [*]

private lemma core_arithmetic_eq_lem_4048 {f : α → List β} {g : α → β → Bool} (hf : Primrec f)
    (hg : Primrec₂ g) : Primrec fun a => (f a).countP (g a) :=
  (list_foldr (h := fun a p => bif g a p.1 then p.2 + 1 else p.2) hf (const 0)
    (Primrec.cond (hg.comp fst (fst.comp snd)) (succ.comp (snd.comp snd))
      (snd.comp snd)).to₂).of_eq fun a => by
      induction f a with
      | nil => simp
      | cons b l ih => cases h : g a b <;> simp [h, ← ih]

private lemma core_arithmetic_eq_lem_6066 {f : α → List β} {g : α → β → Bool} (hf : Primrec f)
    (hg : Primrec₂ g) : Primrec fun a => (f a).filter (g a) :=
  (list_foldr (h := fun a p => bif g a p.1 then p.1 :: p.2 else p.2) hf (const [])
    (Primrec.cond (hg.comp fst (fst.comp snd)) (list_cons.comp (fst.comp snd) (snd.comp snd))
      (snd.comp snd)).to₂).of_eq fun a => by
      induction f a with
      | nil => simp
      | cons b l ih => cases h : g a b <;> simp [h, ← ih]

private lemma core_arithmetic_eq_lem_7656 [BEq β] [LawfulBEq β] : Primrec₂ fun a b : β => a == b := by
  classical
  exact (Primrec.eq.decide (α := β)).of_eq fun a b => by
    cases h : (a == b) <;> simp_all

private lemma core_arithmetic_eq_lem_14540 [BEq β] [LawfulBEq β] :
    Primrec₂ fun (l : List β) b => l.count b :=
  by
  have h : Primrec fun p : List β × β => p.1.countP fun x => x == p.2 :=
    core_arithmetic_eq_lem_4048 fst ((core_arithmetic_eq_lem_7656 (β := β)).comp₂ Primrec₂.right (snd.comp₂ Primrec₂.left))
  exact Primrec₂.mk (h.of_eq fun p => List.count_eq_countP.symm)

private lemma core_arithmetic_eq_lem_2248 [BEq β] [LawfulBEq β] :
    Primrec₂ fun (l : List β) b => l.contains b :=
  by
  have h : Primrec fun p : List β × β => p.1.any fun x => p.2 == x :=
    core_arithmetic_eq_lem_21922 fst ((core_arithmetic_eq_lem_7656 (β := β)).comp₂ (snd.comp₂ Primrec₂.left) Primrec₂.right)
  refine Primrec₂.mk (h.of_eq fun ⟨l, b⟩ => ?_)
  induction l with
  | nil => simp
  | cons x l ih => cases h : b == x <;> simp_all

private lemma core_arithmetic_eq_lem_20806 [BEq β] [LawfulBEq β] :
    Primrec₂ fun (l : List β) b => l.erase b := by
  have h : Primrec fun p : List β × β => p.1.foldr
      (fun x q => (x :: q.1, bif x == p.2 then q.1 else x :: q.2)) (([] : List β), ([] : List β)) :=
    list_foldr fst (const ([], []))
      (pair (list_cons.comp (fst.comp snd) (fst.comp (snd.comp snd)))
        (Primrec.cond (core_arithmetic_eq_lem_7656.comp (fst.comp snd) (snd.comp fst)) (fst.comp (snd.comp snd))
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

private lemma abs_lt_lem_472 : Primrec₂ fun (n : ℕ) (b : β) => List.replicate n b :=
  Primrec₂.mk <| (list_map (list_range.comp fst) (snd.comp₂ Primrec₂.left)).of_eq fun p => by
    simp [List.map_const']

private lemma core_arithmetic_eq_lem_18560 [Inhabited β] [Inhabited γ] :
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

private lemma core_arithmetic_eq_lem_14132 [Inhabited β] : Primrec fun l : List β => l.zipIdx :=
  (core_arithmetic_eq_lem_18560.comp Primrec.id (list_range.comp list_length)).of_eq fun l => by
    simp [List.zipIdx_eq_zip_range', List.range_eq_range']

private lemma core_arithmetic_eq_lem_23780 [Inhabited β] [Inhabited γ] {f : α → List β} {g : α → List γ}
    {h : α → β → γ → σ} (hf : Primrec f) (hg : Primrec g)
    (hh : Primrec₂ fun a (p : β × γ) => h a p.1 p.2) :
    Primrec fun a => List.zipWith (h a) (f a) (g a) :=
  (list_map (core_arithmetic_eq_lem_18560.comp hf hg) hh).of_eq fun a => by
    generalize f a = l
    generalize g a = m
    induction l generalizing m with
    | nil => simp
    | cons x l ih => cases m <;> simp [ih]

private lemma core_arithmetic_eq_lem_15502 : Primrec fun L : List (List β) => L.sections :=
  (list_foldr (h := fun _ p => p.2.flatMap fun s => p.1.map fun b => b :: s) Primrec.id
    (const [[]]) (list_flatMap (snd.comp snd) (list_map (fst.comp (snd.comp fst))
      (list_cons.comp₂ Primrec₂.right (snd.comp₂ Primrec₂.left))).to₂).to₂).of_eq fun L => by
    induction L with
    | nil => rfl
    | cons l L ih => simp only [id] at ih ⊢; simp_all [List.sections]

private lemma core_arithmetic_eq_lem_8424 : Primrec₂ fun l m : List ℕ => l.isPerm m := by
  have h : Primrec₂ fun l m : List ℕ => (l ++ m).all fun x => l.count x == m.count x :=
    core_arithmetic_eq_lem_4520 (list_append.comp fst snd) (core_arithmetic_eq_lem_7656.comp₂
      (core_arithmetic_eq_lem_14540.comp₂ (fst.comp₂ Primrec₂.left) Primrec₂.right)
      (core_arithmetic_eq_lem_14540.comp₂ (snd.comp₂ Primrec₂.left) Primrec₂.right))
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


private lemma core_arithmetic_eq_lem_24826 :
    Primrec₂ fun m m' : Bool × List ℕ => (xor m.1 m'.1, m.2 ++ m'.2) :=
  Primrec₂.mk <| pair ((dom_bool₂ xor).comp (fst.comp fst) (fst.comp snd))
    (list_append.comp (snd.comp fst) (snd.comp snd))

private lemma core_arithmetic_eq_lem_19054 : Primrec₂ SearchProcedure.core_arithmetic_prop_lem_12 := by
  have h : Primrec fun p : SearchProcedure × SearchProcedure => p.1 ++ p.2.map fun m => (!m.1, m.2) :=
    list_append.comp fst (list_map snd (pair (Primrec.not.comp (fst.comp snd))
      (snd.comp snd)).to₂)
  exact Primrec₂.mk (h.of_eq fun _ => rfl)

private lemma core_arithmetic_eq_lem_13948 : Primrec₂ SearchProcedure.mul := by
  have h : Primrec fun p : SearchProcedure × SearchProcedure =>
      p.1.flatMap fun m => p.2.map fun m' => (xor m.1 m'.1, m.2 ++ m'.2) :=
    list_flatMap fst (list_map (snd.comp fst) (core_arithmetic_eq_lem_24826.comp (snd.comp fst) snd).to₂).to₂
  exact Primrec₂.mk (h.of_eq fun _ => rfl)

private lemma core_arithmetic_eq_lem_2846 : Primrec₂ SearchProcedure.tendsto_exists_lem := by
  have h : Primrec fun x : ℕ × SearchProcedure =>
      x.2.flatMap fun m => List.replicate (m.2.count x.1) (m.1, m.2.erase x.1) :=
    list_flatMap snd (abs_lt_lem_472.comp (core_arithmetic_eq_lem_14540.comp (snd.comp snd) (fst.comp fst))
      (pair (fst.comp snd) (core_arithmetic_eq_lem_20806.comp (snd.comp snd) (fst.comp fst)))).to₂
  exact Primrec₂.mk (h.of_eq fun _ => rfl)

private lemma core_arithmetic_eq_lem_19252 : Primrec₂ SearchProcedure.sum_eq_lem_42 := by
  have h : Primrec fun x : List SearchProcedure × List SearchProcedure => (List.zipWith SearchProcedure.mul x.1 x.2).flatten :=
    list_flatten.comp (core_arithmetic_eq_lem_23780 (h := fun _ => SearchProcedure.mul) fst snd
      (core_arithmetic_eq_lem_13948.comp (fst.comp snd) (snd.comp snd)).to₂)
  exact Primrec₂.mk (h.of_eq fun _ => rfl)

private lemma core_arithmetic_eq_lem_23612 : Primrec SearchProcedure.polynomialRingsDef_22 := by
  have h : Primrec fun p : SearchProcedure => p.all fun m =>
      p.countP (fun m' => m'.1 && m'.2.isPerm m.2) == p.countP fun m' => !m'.1 && m'.2.isPerm m.2 :=
    core_arithmetic_eq_lem_4520 .id (core_arithmetic_eq_lem_7656.comp
      (core_arithmetic_eq_lem_4048 fst (Primrec.and.comp (fst.comp snd)
        (core_arithmetic_eq_lem_8424.comp (snd.comp snd) (snd.comp (snd.comp fst)))).to₂)
      (core_arithmetic_eq_lem_4048 fst (Primrec.and.comp (Primrec.not.comp (fst.comp snd))
        (core_arithmetic_eq_lem_8424.comp (snd.comp snd) (snd.comp (snd.comp fst)))).to₂)).to₂
  exact h.of_eq fun _ => rfl

private lemma abs_lt_lem_250 : Primrec fun x : ℕ × List ℕ × SearchProcedure => x.2.2.IsAbsLtPred28 x.1 x.2.1 := by
  have h : Primrec fun x : ℕ × List ℕ × SearchProcedure =>
      x.2.2.all fun m => m.2.all fun i => decide (i < x.1) || x.2.1.contains i :=
    core_arithmetic_eq_lem_4520 (snd.comp snd) (core_arithmetic_eq_lem_4520 (snd.comp snd) (Primrec.or.comp
      (nat_lt.decide.comp snd (fst.comp (fst.comp fst)))
      (core_arithmetic_eq_lem_2248.comp (fst.comp (snd.comp (fst.comp fst))) snd)).to₂).to₂
  exact h.of_eq fun _ => rfl

private lemma core_arithmetic_eq_lem_10054 : Primrec₂ SearchProcedure.polynomialRingsDef_24 := by
  have h : Primrec fun x : ℕ × SearchProcedure => x.2.IsAbsLtPred28 x.1 [] && !x.2.polynomialRingsDef_22 :=
    Primrec.and.comp (abs_lt_lem_250.comp (pair fst (pair (const []) snd)))
      (Primrec.not.comp (core_arithmetic_eq_lem_23612.comp snd))
  exact Primrec₂.mk (h.of_eq fun _ => rfl)

private lemma core_arithmetic_lt_lem_704 : Primrec₂ SearchProcedure.coeff_le_lem_2 := by
  have h : Primrec fun x : ℕ × List SearchProcedure => (false, List.replicate x.2.length x.1) ::
      x.2.zipIdx.flatMap fun c => c.1.map fun m =>
        (m.1, m.2.filter (fun i => decide (i < x.1)) ++ List.replicate c.2 x.1) :=
    list_cons.comp (pair (const false) (abs_lt_lem_472.comp (list_length.comp snd) fst))
      (list_flatMap (core_arithmetic_eq_lem_14132.comp snd) (list_map (fst.comp snd) (pair (fst.comp snd)
        (list_append.comp
          (core_arithmetic_eq_lem_6066 (snd.comp snd)
            (nat_lt.decide.comp snd (fst.comp (fst.comp (fst.comp fst)))).to₂)
          (abs_lt_lem_472.comp (snd.comp (snd.comp fst)) (fst.comp (fst.comp fst))))).to₂).to₂)
  exact Primrec₂.mk (h.of_eq fun _ => rfl)

private instance h_step_hyp_43978 : Primcodable PolynomialRingsNs1598 := inferInstance

private instance h_step_hyp_34956 : Primcodable PolynomialRingsNs1712 := inferInstance

private lemma core_arithmetic_eq_lem_1132 : Primrec PolynomialRingsNs1598.complex_analytic_eq_lem_98 :=
  (list_append.comp fst (fst.comp snd)).of_eq fun _ => rfl

private lemma core_arithmetic_eq_lem_13616 : Primrec fun x : PolynomialRingsNs1598 × ℕ × ℕ => x.1.combinatoricsGraphDef x.2.1 x.2.2 := by
  have coreArithmeticDef_584 : Primrec fun x : PolynomialRingsNs1598 × ℕ × ℕ => x.1.2.1 := fst.comp (snd.comp fst)
  have combinatorics_graph_eq_lem_5482 : Primrec fun x : PolynomialRingsNs1598 × ℕ × ℕ => x.1.2.2.1 := fst.comp (snd.comp (snd.comp fst))
  have pj : Primrec fun x : PolynomialRingsNs1598 × ℕ × ℕ => x.1.2.2.2.1 :=
    fst.comp (snd.comp (snd.comp (snd.comp fst)))
  have pt : Primrec fun x : PolynomialRingsNs1598 × ℕ × ℕ => x.1.2.2.2.2 :=
    snd.comp (snd.comp (snd.comp (snd.comp fst)))
  have logSuppCoeffDef : Primrec fun x : PolynomialRingsNs1598 × ℕ × ℕ => x.1.complex_analytic_eq_lem_98 := core_arithmetic_eq_lem_1132.comp fst
  have pa : Primrec fun x : PolynomialRingsNs1598 × ℕ × ℕ => x.2.1 := fst.comp snd
  have matrix_linear_eq_lem_1198 : Primrec fun x : PolynomialRingsNs1598 × ℕ × ℕ => x.2.2 := snd.comp snd
  have c1 : Primrec fun x : PolynomialRingsNs1598 × ℕ × ℕ => x.1.1.length + x.2.1 == x.2.2 :=
    core_arithmetic_eq_lem_7656.comp (nat_add.comp (list_length.comp (fst.comp fst)) pa) matrix_linear_eq_lem_1198
  have c2 : Primrec fun x : PolynomialRingsNs1598 × ℕ × ℕ => x.1.2.2.1.length == x.1.2.1.length :=
    core_arithmetic_eq_lem_7656.comp (list_length.comp combinatorics_graph_eq_lem_5482) (list_length.comp coreArithmeticDef_584)
  have matrix_linear_eq_lem_12938 : Primrec fun x : PolynomialRingsNs1598 × ℕ × ℕ => x.1.2.2.2.1.length == x.1.2.1.length :=
    core_arithmetic_eq_lem_7656.comp (list_length.comp pj) (list_length.comp coreArithmeticDef_584)
  have combinatoricsGraphDef_634 : Primrec fun x : PolynomialRingsNs1598 × ℕ × ℕ => x.1.2.2.2.2.length == x.2.2 + 1 :=
    core_arithmetic_eq_lem_7656.comp (list_length.comp pt) (succ.comp matrix_linear_eq_lem_1198)
  have combinatoricsGraphDef_290 : Primrec fun x : PolynomialRingsNs1598 × ℕ × ℕ =>
      x.1.complex_analytic_eq_lem_98.all fun i => decide (x.2.2 < i) && x.1.complex_analytic_eq_lem_98.count i == 1 :=
    core_arithmetic_eq_lem_4520 logSuppCoeffDef (Primrec.and.comp (nat_lt.decide.comp (matrix_linear_eq_lem_1198.comp fst) snd)
      (core_arithmetic_eq_lem_7656.comp (core_arithmetic_eq_lem_14540.comp (logSuppCoeffDef.comp fst) snd) (const 1))).to₂
  have polynomial_rings_prop_lem_1164 : Primrec fun x : PolynomialRingsNs1598 × ℕ × ℕ => x.1.2.2.1.all (SearchProcedure.IsAbsLtPred28 x.2.1 x.1.complex_analytic_eq_lem_98) :=
    core_arithmetic_eq_lem_4520 combinatorics_graph_eq_lem_5482 (abs_lt_lem_250.comp (pair (pa.comp fst) (pair (logSuppCoeffDef.comp fst) snd))).to₂
  have matrix_linear_prop_lem_1382 : Primrec fun x : PolynomialRingsNs1598 × ℕ × ℕ =>
      x.1.2.2.2.1.all fun c => c.all (SearchProcedure.IsAbsLtPred28 x.2.1 x.1.complex_analytic_eq_lem_98) :=
    core_arithmetic_eq_lem_4520 pj (core_arithmetic_eq_lem_4520 snd (abs_lt_lem_250.comp
      (pair (pa.comp (fst.comp fst)) (pair (logSuppCoeffDef.comp (fst.comp fst)) snd))).to₂).to₂
  have matrix_linear_prop_lem_1058 : Primrec fun x : PolynomialRingsNs1598 × ℕ × ℕ => x.1.2.2.2.2.all fun t =>
      x.1.complex_analytic_eq_lem_98.contains t.1 && x.1.complex_analytic_eq_lem_98.contains t.2.1 && x.1.complex_analytic_eq_lem_98.contains t.2.2 :=
    core_arithmetic_eq_lem_4520 pt (Primrec.and.comp (Primrec.and.comp
      (core_arithmetic_eq_lem_2248.comp (logSuppCoeffDef.comp fst) (fst.comp snd))
      (core_arithmetic_eq_lem_2248.comp (logSuppCoeffDef.comp fst) (fst.comp (snd.comp snd))))
      (core_arithmetic_eq_lem_2248.comp (logSuppCoeffDef.comp fst) (snd.comp (snd.comp snd)))).to₂
  exact (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp c1 c2) matrix_linear_eq_lem_12938) combinatoricsGraphDef_634) combinatoricsGraphDef_290) polynomial_rings_prop_lem_1164) matrix_linear_prop_lem_1382) matrix_linear_prop_lem_1058).of_eq
    fun _ => rfl

private lemma core_arithmetic_eq_lem_11590 : Primrec PolynomialRingsNs1598.polynomialRingsDef_1160 := by
  have coreArithmeticDef_584 : Primrec fun C : PolynomialRingsNs1598 => C.2.1 := fst.comp snd
  have combinatorics_graph_eq_lem_5482 : Primrec fun C : PolynomialRingsNs1598 => C.2.2.1 := fst.comp (snd.comp snd)
  have pj : Primrec fun C : PolynomialRingsNs1598 => C.2.2.2.1 := fst.comp (snd.comp (snd.comp snd))
  have pt : Primrec fun C : PolynomialRingsNs1598 => C.2.2.2.2 := snd.comp (snd.comp (snd.comp snd))
  have hA : Primrec fun C : PolynomialRingsNs1598 =>
      C.complex_analytic_eq_lem_98.map fun i => ([(false, [i, i + 1]), (true, [])] : SearchProcedure) :=
    list_map core_arithmetic_eq_lem_1132 (list_cons.comp (pair (const false)
      (list_cons.comp snd (list_cons.comp (succ.comp snd) (const []))))
      (const [(true, [])])).to₂
  have hD : Primrec fun C : PolynomialRingsNs1598 =>
      C.2.2.1.zipIdx.flatMap fun r => C.2.2.2.1.zipIdx.map fun c =>
        (SearchProcedure.sum_eq_lem_42 (C.2.1.map fun l => r.1.tendsto_exists_lem l) c.1).core_arithmetic_prop_lem_12
          (if r.2 = c.2 then [(false, [])] else []) :=
    list_flatMap (core_arithmetic_eq_lem_14132.comp combinatorics_graph_eq_lem_5482) (list_map (core_arithmetic_eq_lem_14132.comp (pj.comp fst))
      (core_arithmetic_eq_lem_19054.comp
        (core_arithmetic_eq_lem_19252.comp (list_map (coreArithmeticDef_584.comp (fst.comp fst))
          (core_arithmetic_eq_lem_2846.comp snd (fst.comp (snd.comp (fst.comp fst)))).to₂) (fst.comp snd))
        (Primrec.ite (Primrec.eq.comp (snd.comp (snd.comp fst)) (snd.comp snd))
          (const [(false, [])]) (const []))).to₂).to₂
  have hE : Primrec fun C : PolynomialRingsNs1598 => C.2.2.2.2.zipIdx.map fun t =>
      ([(false, [t.1.2.1, t.2]), (true, [t.1.1]), (false, [t.1.2.2])] : SearchProcedure) :=
    list_map (core_arithmetic_eq_lem_14132.comp pt) (list_cons.comp
      (pair (const false) (list_cons.comp (fst.comp (snd.comp (fst.comp snd)))
        (list_cons.comp (snd.comp snd) (const []))))
      (list_cons.comp (pair (const true) (list_cons.comp (fst.comp (fst.comp snd)) (const [])))
        (list_cons.comp (pair (const false)
          (list_cons.comp (snd.comp (snd.comp (fst.comp snd))) (const []))) (const [])))).to₂
  exact (list_append.comp (list_append.comp (list_append.comp hA combinatorics_graph_eq_lem_5482) hD) hE).of_eq fun _ => rfl

private lemma core_arithmetic_eq_lem_9710 : Primrec fun x : PolynomialRingsNs1712 × ℕ => x.1.equations x.2 := by
  have h : Primrec fun x : PolynomialRingsNs1712 × ℕ => x.1.1 :: x.1.2.1.zipIdx.map fun d =>
      (d.1.1.mul [(false, [x.2 + 1 + d.2])]).core_arithmetic_prop_lem_12 d.1.2 :=
    list_cons.comp (fst.comp fst) (list_map (core_arithmetic_eq_lem_14132.comp (fst.comp (snd.comp fst)))
      (core_arithmetic_eq_lem_19054.comp (core_arithmetic_eq_lem_13948.comp (fst.comp (fst.comp snd))
        (list_cons.comp (pair (const false) (list_cons.comp
          (nat_add.comp (succ.comp (snd.comp fst)) (snd.comp snd)) (const []))) (const [])))
        (snd.comp (fst.comp snd))).to₂)
  exact h.of_eq fun _ => rfl

private lemma core_arithmetic_eq_lem_4916 : Primrec PolynomialRingsNs1712.polynomialRingsDef_906 := by
  have h : Primrec fun P : PolynomialRingsNs1712 => (P.2.2.1.map fun C => C.complex_analytic_eq_lem_98.map (· + 1)).sections :=
    core_arithmetic_eq_lem_15502.comp (list_map (fst.comp (snd.comp snd))
      (list_map (core_arithmetic_eq_lem_1132.comp snd) (succ.comp snd).to₂).to₂)
  exact h.of_eq fun _ => rfl

private lemma core_arithmetic_eq_lem_4138 : Primrec PolynomialRingsNs1712.polynomialRingsDef_1160 := by
  have h : Primrec fun P : PolynomialRingsNs1712 => P.2.2.1.flatMap PolynomialRingsNs1598.polynomialRingsDef_1160 ++
      P.2.2.2.1.map fun c => c.1.core_arithmetic_prop_lem_12 c.2 :=
    list_append.comp (list_flatMap (fst.comp (snd.comp snd)) (core_arithmetic_eq_lem_11590.comp snd).to₂)
      (list_map (fst.comp (snd.comp (snd.comp snd)))
        (core_arithmetic_eq_lem_19054.comp (fst.comp snd) (snd.comp snd)).to₂)
  exact h.of_eq fun _ => rfl

private lemma core_arithmetic_eq_lem_21200 : Primrec fun x : PolynomialRingsNs1712 × ℕ × ℕ => x.1.check x.2.1 x.2.2 := by
  have pa : Primrec fun x : PolynomialRingsNs1712 × ℕ × ℕ => x.2.1 := fst.comp snd
  have matrix_linear_eq_lem_1198 : Primrec fun x : PolynomialRingsNs1712 × ℕ × ℕ => x.2.2 := snd.comp snd
  have pE : Primrec fun x : PolynomialRingsNs1712 × ℕ × ℕ => x.1.2.2.2.1 :=
    fst.comp (snd.comp (snd.comp (snd.comp fst)))
  have h_step_hyp_8410 : Primrec fun x : PolynomialRingsNs1712 × ℕ × ℕ => x.1.2.2.2.2 :=
    snd.comp (snd.comp (snd.comp (snd.comp fst)))
  have abelianHeightsDef_792 : Primrec fun x : PolynomialRingsNs1712 × ℕ × ℕ => x.1.polynomialRingsDef_906 := core_arithmetic_eq_lem_4916.comp fst
  have contDef_4 : Primrec fun x : PolynomialRingsNs1712 × ℕ × ℕ => x.1.polynomialRingsDef_1160 := core_arithmetic_eq_lem_4138.comp fst
  have d1 : Primrec fun x : PolynomialRingsNs1712 × ℕ × ℕ => x.1.1.IsAbsLtPred28 (x.2.2 + 1) [] :=
    abs_lt_lem_250.comp (pair (succ.comp matrix_linear_eq_lem_1198) (pair (const []) (fst.comp fst)))
  have d2 : Primrec fun x : PolynomialRingsNs1712 × ℕ × ℕ =>
      x.1.2.1.all fun d => d.1.polynomialRingsDef_24 x.2.2 && d.2.IsAbsLtPred28 (x.2.2 + 1) [] :=
    core_arithmetic_eq_lem_4520 (fst.comp (snd.comp fst)) (Primrec.and.comp
      (core_arithmetic_eq_lem_10054.comp (matrix_linear_eq_lem_1198.comp fst) (fst.comp snd))
      (abs_lt_lem_250.comp (pair (succ.comp (matrix_linear_eq_lem_1198.comp fst)) (pair (const []) (snd.comp snd))))).to₂
  have d3 : Primrec fun x : PolynomialRingsNs1712 × ℕ × ℕ => x.1.2.2.1.all (·.combinatoricsGraphDef x.2.1 x.2.2) :=
    core_arithmetic_eq_lem_4520 (fst.comp (snd.comp (snd.comp fst)))
      (core_arithmetic_eq_lem_13616.comp (pair snd (pair (pa.comp fst) (matrix_linear_eq_lem_1198.comp fst)))).to₂
  have core_arithmetic_le_lem_3474 : Primrec fun x : PolynomialRingsNs1712 × ℕ × ℕ => x.1.2.2.2.1.length == x.1.polynomialRingsDef_906.length :=
    core_arithmetic_eq_lem_7656.comp (list_length.comp pE) (list_length.comp abelianHeightsDef_792)
  have combinatorics_graph_eq_lem_3330 : Primrec fun x : PolynomialRingsNs1712 × ℕ × ℕ => (x.1.2.2.2.1.zip x.1.polynomialRingsDef_906).all fun c =>
      c.1.1.polynomialRingsDef_24 x.2.1 && c.1.2.IsAbsLtPred28 x.2.1 c.2 && c.1.2.all fun m => m.2.any (x.2.1 ≤ ·) :=
    core_arithmetic_eq_lem_4520 (core_arithmetic_eq_lem_18560.comp pE abelianHeightsDef_792) (Primrec.and.comp (Primrec.and.comp
      (core_arithmetic_eq_lem_10054.comp (pa.comp fst) (fst.comp (fst.comp snd)))
      (abs_lt_lem_250.comp (pair (pa.comp fst) (pair (snd.comp snd) (snd.comp (fst.comp snd))))))
      (core_arithmetic_eq_lem_4520 (snd.comp (fst.comp snd)) (core_arithmetic_eq_lem_21922 (snd.comp snd)
        (nat_le.decide.comp (pa.comp (fst.comp (fst.comp fst))) snd).to₂).to₂)).to₂
  have matrix_eq_zero_lem_198 : Primrec fun x : PolynomialRingsNs1712 × ℕ × ℕ => x.1.2.2.2.2.length == x.1.polynomialRingsDef_1160.length :=
    core_arithmetic_eq_lem_7656.comp (list_length.comp h_step_hyp_8410) (list_length.comp contDef_4)
  have h_eq_hyp_9174 : Primrec fun x : PolynomialRingsNs1712 × ℕ × ℕ => (x.1.2.2.2.2.zip x.1.polynomialRingsDef_1160).all fun q =>
      q.1.1.polynomialRingsDef_24 x.2.2 &&
        ((q.1.1.mul q.2).core_arithmetic_prop_lem_12 (SearchProcedure.sum_eq_lem_42 q.1.2 (x.1.equations x.2.2))).polynomialRingsDef_22 :=
    core_arithmetic_eq_lem_4520 (core_arithmetic_eq_lem_18560.comp h_step_hyp_8410 contDef_4) (Primrec.and.comp
      (core_arithmetic_eq_lem_10054.comp (matrix_linear_eq_lem_1198.comp fst) (fst.comp (fst.comp snd)))
      (core_arithmetic_eq_lem_23612.comp (core_arithmetic_eq_lem_19054.comp (core_arithmetic_eq_lem_13948.comp (fst.comp (fst.comp snd))
        (snd.comp snd)) (core_arithmetic_eq_lem_19252.comp (snd.comp (fst.comp snd))
          (core_arithmetic_eq_lem_9710.comp (pair (fst.comp fst) (matrix_linear_eq_lem_1198.comp fst))))))).to₂
  exact (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (Primrec.and.comp (Primrec.and.comp d1 d2) d3) core_arithmetic_le_lem_3474) combinatorics_graph_eq_lem_3330) matrix_eq_zero_lem_198) h_eq_hyp_9174).of_eq fun _ => rfl

private lemma core_arithmetic_eq_lem_19374 : Primrec₂ polynomialRingsDef_118 := by
  have p1 : Primrec fun x : (ℕ × ℕ × List SearchProcedure) × List PolynomialRingsNs1712 => x.1.1 := fst.comp fst
  have matrix_linear_eq_lem_1198 : Primrec fun x : (ℕ × ℕ × List SearchProcedure) × List PolynomialRingsNs1712 => x.1.1 + x.1.2.1 :=
    nat_add.comp p1 (fst.comp (snd.comp fst))
  have h : Primrec fun x : (ℕ × ℕ × List SearchProcedure) × List PolynomialRingsNs1712 =>
      ((SearchProcedure.coeff_le_lem_2 (x.1.1 + x.1.2.1) x.1.2.2).core_arithmetic_prop_lem_12
        (x.2.foldr (fun P q => P.1.mul q) [(false, [])])).polynomialRingsDef_22 &&
        x.2.all (·.check x.1.1 (x.1.1 + x.1.2.1)) :=
    Primrec.and.comp (core_arithmetic_eq_lem_23612.comp (core_arithmetic_eq_lem_19054.comp
      (core_arithmetic_lt_lem_704.comp matrix_linear_eq_lem_1198 (snd.comp (snd.comp fst)))
      (list_foldr snd (const [(false, [])])
        (core_arithmetic_eq_lem_13948.comp (fst.comp (fst.comp snd)) (snd.comp snd)).to₂)))
      (core_arithmetic_eq_lem_4520 snd (core_arithmetic_eq_lem_21200.comp (pair snd (pair (p1.comp fst) (matrix_linear_eq_lem_1198.comp fst)))).to₂)
  exact Primrec₂.mk (h.of_eq fun _ => rfl)

theorem core_arithmetic_eq_lem_24572 : IsPolynomialRingsEqPred100 := by
  have h := option_casesOn (Primrec.decode (α := ℕ × ℕ × List SearchProcedure) |>.comp fst) (const true)
    (option_casesOn (Primrec.decode₂ (α := List PolynomialRingsNs1712) |>.comp (snd.comp fst)) (const false)
      (core_arithmetic_eq_lem_19374.comp (snd.comp fst) snd).to₂).to₂
  refine Primrec₂.mk (h.of_eq fun x => ?_)
  unfold polynomialRingsDef_86
  dsimp only
  cases (Encodable.decode x.1 : Option (ℕ × ℕ × List SearchProcedure)) <;>
    cases Encodable.decode₂ (List PolynomialRingsNs1712) x.2 <;> rfl

end Arithmetic2.V.SchemeSetting
