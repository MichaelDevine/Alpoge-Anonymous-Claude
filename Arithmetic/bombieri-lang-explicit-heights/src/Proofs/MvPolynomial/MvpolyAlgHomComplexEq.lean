import Proofs.MvPolynomial.MvpolyComplexComputableEq3

namespace aux_sym_5167.AuxNs5782

namespace AuxNs3763

open MvPolynomial V.aux_sym_956

theorem mvpoly_aeval_eq_lem_127 {σ : Type} (y : ℕ → MvPolynomial σ ℤ) (p : AuxNs44) :
    p.val y = aeval y (p.val (X : ℕ → MvPolynomial ℕ ℤ)) := by
  simp [AuxNs44.val, map_list_sum, map_list_prod, List.map_map, Function.comp_def, apply_ite]

theorem mem_of_list_lem_68 {β : Type} {l : List β} {i : ℕ} (d : β) (h : i < l.length) : l.getD i d ∈ l := by
  rw [List.getD_eq_getElem _ _ h]
  exact List.getElem_mem h

theorem complex_ne_zero_of_computable_list_lem (hC : mvpolyCoeffMultisetDef) (aux_sym_7773 : MvpolyMatrixDetStruct3) (h_step_54773 : AuxNs1838) {α : Type} [Primcodable α]
    {E : α → List AuxNs44} (hE : Computable E) :
    REPred fun a => ∀ z : ℕ → ℂ, ∃ c ∈ E a, c.val z ≠ 0 := by
  have hP : ComputablePred fun b : α × (ℕ × List AuxNs44) =>
      ∑ i ∈ Finset.range (E b.1).length, (b.2.2.getD i []).val (X : ℕ → MvPolynomial ℕ ℤ) *
        ((E b.1).getD i []).val (X : ℕ → MvPolynomial ℕ ℤ) = ((b.2.1 + 1 : ℕ) : MvPolynomial ℕ ℤ) := by
    refine (aux_sym_7773.isZero (aux_sym_7773.sub (aux_sym_7773.sum (Computable.list_length.comp (hE.comp .fst))
      (aux_sym_7773.mul
        (p := fun q : (α × (ℕ × List AuxNs44)) × ℕ => (q.1.2.2.getD q.2 []).val (X : ℕ → MvPolynomial ℕ ℤ))
        (q := fun q : (α × (ℕ × List AuxNs44)) × ℕ => ((E q.1.1).getD q.2 []).val (X : ℕ → MvPolynomial ℕ ℤ))
        ⟨fun q => q.1.2.2.getD q.2 [], (Primrec.list_getD []).to_comp.comp
          (Computable.snd.comp (Computable.snd.comp .fst)) .snd, fun _ => rfl⟩
        ⟨fun q => (E q.1.1).getD q.2 [], (Primrec.list_getD []).to_comp.comp
          (hE.comp (Computable.fst.comp .fst)) .snd, fun _ => rfl⟩))
      (aux_sym_7773.sum (n := fun b : α × (ℕ × List AuxNs44) => b.2.1 + 1)
        (Computable.succ.comp (Computable.fst.comp .snd))
        (aux_sym_7773.int (f := fun _ : (α × (ℕ × List AuxNs44)) × ℕ => (1 : ℤ)) (Computable.const 1))))).of_eq
      fun b => ?_
    simp [sub_eq_zero]
  refine (h_step_54773.ex hP.to_re).of_eq fun a => ?_
  constructor
  · rintro ⟨⟨e, G⟩, hb⟩ z
    by_contra hz
    simp only [not_exists, not_and, ne_eq, not_not] at hz
    have h0 := congrArg (aeval z) hb
    simp only [map_sum, map_mul, map_natCast] at h0
    have hs : ∑ i ∈ Finset.range (E a).length, aeval z ((G.getD i []).val (X : ℕ → MvPolynomial ℕ ℤ)) *
        aeval z (((E a).getD i []).val (X : ℕ → MvPolynomial ℕ ℤ)) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        rw [← aeval_eq_lem_120 z ((E a).getD i []), hz _ (mem_of_list_lem_68 _ (Finset.mem_range.1 hi)), mul_zero]
    rw [hs] at h0
    exact Nat.cast_add_one_ne_zero e (by push_cast at h0; exact h0.symm)
  · intro hz
    have hF : ∀ z : ℕ → ℂ, ∃ i : Fin (E a).length,
        aeval z (((E a)[i]).val (X : ℕ → MvPolynomial ℕ ℤ)) ≠ 0 := by
      intro z
      obtain ⟨c, hc, aux_sym_8036⟩ := hz z
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
      exact ⟨⟨i, hi⟩, by rwa [← aeval_eq_lem_120]⟩
    obtain ⟨d, hd, g, hg⟩ := aux_lem_7117 _ hF
    choose r hr using fun i => (hC [] []).2.2.2.2.2.2 (g i)
    refine ⟨(d - 1, List.ofFn r), ?_⟩
    dsimp only
    rw [Nat.sub_add_cancel hd, Finset.sum_range, ← hg]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn, (hr i).1,
      List.getD_eq_getElem _ _ i.isLt]
    rfl

theorem ne_zero_of_mvpoly_complex_lem_7 (T : List ℕ) (D : AuxNs44) (x : ℕ → ℂ) (hg : AuxNs4317 T x)
    (hD : D.val (aux_sym_357 (List.range T.length) (X : ℕ → MvPolynomial ℕ ℤ)) ≠ 0) : D.val (aux_sym_357 T x) ≠ 0 := by
  let g : ℕ → MvPolynomial (Fin T.length) ℤ := fun l => if h : l < T.length then X ⟨l, h⟩ else 0
  let Q := aeval g (D.val (X : ℕ → MvPolynomial ℕ ℤ))
  have hQ : rename Fin.val Q = D.val (aux_sym_357 (List.range T.length) (X : ℕ → MvPolynomial ℕ ℤ)) := by
    rw [mvpoly_aeval_eq_lem_127 (aux_sym_357 (List.range T.length) X)]
    change ((rename Fin.val).comp (aeval g)) _ = _
    rw [comp_aeval]
    congr 2
    funext l
    rw [aux_lem_29110]
    simp only [g, List.length_range, List.getElem_range]
    split_ifs <;> simp
  have aux_sym_1515 : D.val (aux_sym_357 T x) = aeval (fun l : Fin T.length => x (T.get l)) Q := by
    rw [aeval_eq_lem_120 (aux_sym_357 T x)]
    simp only [Q]
    rw [aeval_eq_bind₁ g, aeval_bind₁]
    congr 2
    funext l
    rw [aux_lem_29110]
    simp only [g]
    split_ifs <;> simp
  intro h0
  have h_step_17208 : Q ≠ 0 := by
    rintro h
    apply hD
    rw [← hQ, h, map_zero]
  have : map (algebraMap ℤ ℚ) Q = 0 :=
    (algebraicIndependent_iff.1 hg) _ (by rw [aeval_map_algebraMap, ← aux_sym_1515, h0])
  exact h_step_17208 (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (by rw [this, map_zero]))

end AuxNs3763

open MvPolynomial V.aux_sym_956 AuxNs3763 in
theorem aux_lem_30457 : AuxNs3763 := by
  intro hC aux_sym_7773 h_step_54773 hDL h_step_31947 aux_sym_8661 α _ R hR
  obtain ⟨E, hE, hRE⟩ := hR
  refine ⟨(complex_ne_zero_of_computable_list_lem hC aux_sym_7773 h_step_54773 hE).of_eq fun a => ?_, fun T hT => ?_⟩
  · rw [complex_iff_of_list_lem]
    exact forall_congr' fun x => not_congr (hRE a x).symm
  · have h1 : AuxNs344 fun (b : α × AuxNs44) x => R b.1 x :=
      hDL.comp (f := Prod.fst) (v := fun p => p.2) ⟨E, hE, hRE⟩ .fst .snd
    have h2 : AuxNs344 fun (b : α × AuxNs44) (x : ℕ → ℂ) => ¬ aeval x (aeval
        (fun l => aux_sym_357 (T b.1) (X : ℕ → MvPolynomial ℕ ℤ) l) (b.2.val (X : ℕ → MvPolynomial ℕ ℤ))) = 0 :=
      (hDL.zero (mvpoly_aeval_of_computable_lem aux_sym_7773 hT)).2
    obtain ⟨E', h_step_42058, h_step_13244⟩ := hDL.and h1 h2
    have hB : ComputablePred fun b : α × AuxNs44 =>
        ¬ aeval (fun l => aux_sym_357 (List.range (T b.1).length) (X : ℕ → MvPolynomial ℕ ℤ) l)
          (b.2.val (X : ℕ → MvPolynomial ℕ ℤ)) = 0 :=
      (aux_sym_7773.isZero (mvpoly_aeval_of_computable_lem aux_sym_7773 (T := fun a => List.range (T a).length)
        (Primrec.list_range.to_comp.comp (Computable.list_length.comp hT)))).not
    refine (h_step_54773.ex (h_step_54773.and hB.to_re (complex_ne_zero_of_computable_list_lem hC aux_sym_7773 h_step_54773 h_step_42058))).of_eq fun a => ?_
    simp only [complex_iff_of_list_lem, ← h_step_13244, not_and, not_not, mvpoly_aeval_eq_of_list_lem]
    constructor
    · rintro ⟨D, hD, aux_sym_6589⟩ x hx hg
      exact ne_zero_of_mvpoly_complex_lem_7 (T a) D x hg (by rwa [mvpoly_aeval_eq_lem_127]) (aux_sym_6589 x hx)
    · intro h
      obtain ⟨D, hD1, aux_sym_8433⟩ := aux_sym_8661 (E a) (T a) fun x hs hg => h x ((hRE a x).2 hs) hg
      exact ⟨D, by rwa [mvpoly_aeval_eq_lem_127] at hD1, fun x hx => aux_sym_8433 x ((hRE a x).1 hx)⟩

end aux_sym_5167.AuxNs5782
