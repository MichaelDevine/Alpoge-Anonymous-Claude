import Proofs.PolynomialRings.SearchHeightsMvpolyPolyEq

namespace Arithmetic2.SearchHeights

namespace PolynomialRingsNs1288

open MvPolynomial V.SchemeSetting

theorem mvpoly_poly_eq_lem_2414 {σ : Type} (y : ℕ → MvPolynomial σ ℤ) (p : SearchProcedure) :
    p.val y = aeval y (p.val (X : ℕ → MvPolynomial ℕ ℤ)) := by
  simp [SearchProcedure.val, map_list_sum, map_list_prod, List.map_map, Function.comp_def, apply_ite]

theorem computable_exists_lem_52 {β : Type} {l : List β} {i : ℕ} (d : β) (h : i < l.length) : l.getD i d ∈ l := by
  rw [List.getD_eq_getElem _ _ h]
  exact List.getElem_mem h

theorem linear_recurrence_exists_of_computable_lem (hC : IsMvpolyPolyDerivIffPred) (val_fld_4704 : MvpolyPolyStruct146) (h_finrank_le_hyp_168 : LinearRecurrenceNs44) {α : Type} [Primcodable α]
    {E : α → List SearchProcedure} (hE : Computable E) :
    REPred fun a => ∀ z : ℕ → ℂ, ∃ c ∈ E a, c.val z ≠ 0 := by
  have hP : ComputablePred fun b : α × (ℕ × List SearchProcedure) =>
      ∑ i ∈ Finset.range (E b.1).length, (b.2.2.getD i []).val (X : ℕ → MvPolynomial ℕ ℤ) *
        ((E b.1).getD i []).val (X : ℕ → MvPolynomial ℕ ℤ) = ((b.2.1 + 1 : ℕ) : MvPolynomial ℕ ℤ) := by
    refine (val_fld_4704.isZero (val_fld_4704.sub (val_fld_4704.sum (Computable.list_length.comp (hE.comp .fst))
      (val_fld_4704.mul
        (p := fun q : (α × (ℕ × List SearchProcedure)) × ℕ => (q.1.2.2.getD q.2 []).val (X : ℕ → MvPolynomial ℕ ℤ))
        (q := fun q : (α × (ℕ × List SearchProcedure)) × ℕ => ((E q.1.1).getD q.2 []).val (X : ℕ → MvPolynomial ℕ ℤ))
        ⟨fun q => q.1.2.2.getD q.2 [], (Primrec.list_getD []).to_comp.comp
          (Computable.snd.comp (Computable.snd.comp .fst)) .snd, fun _ => rfl⟩
        ⟨fun q => (E q.1.1).getD q.2 [], (Primrec.list_getD []).to_comp.comp
          (hE.comp (Computable.fst.comp .fst)) .snd, fun _ => rfl⟩))
      (val_fld_4704.sum (n := fun b : α × (ℕ × List SearchProcedure) => b.2.1 + 1)
        (Computable.succ.comp (Computable.fst.comp .snd))
        (val_fld_4704.int (f := fun _ : (α × (ℕ × List SearchProcedure)) × ℕ => (1 : ℤ)) (Computable.const 1))))).of_eq
      fun b => ?_
    simp [sub_eq_zero]
  refine (h_finrank_le_hyp_168.ex hP.to_re).of_eq fun a => ?_
  constructor
  · rintro ⟨⟨e, G⟩, hb⟩ z
    by_contra hz
    simp only [not_exists, not_and, ne_eq, not_not] at hz
    have h0 := congrArg (aeval z) hb
    simp only [map_sum, map_mul, map_natCast] at h0
    have hs : ∑ i ∈ Finset.range (E a).length, aeval z ((G.getD i []).val (X : ℕ → MvPolynomial ℕ ℤ)) *
        aeval z (((E a).getD i []).val (X : ℕ → MvPolynomial ℕ ℤ)) = 0 :=
      Finset.sum_eq_zero fun i hi => by
        rw [← mvpoly_poly_eq_lem_1990 z ((E a).getD i []), hz _ (computable_exists_lem_52 _ (Finset.mem_range.1 hi)), mul_zero]
    rw [hs] at h0
    exact Nat.cast_add_one_ne_zero e (by push_cast at h0; exact h0.symm)
  · intro hz
    have hF : ∀ z : ℕ → ℂ, ∃ i : Fin (E a).length,
        aeval z (((E a)[i]).val (X : ℕ → MvPolynomial ℕ ℤ)) ≠ 0 := by
      intro z
      obtain ⟨c, hc, coeff_ne_zero_of_val_lem⟩ := hz z
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
      exact ⟨⟨i, hi⟩, by rwa [← mvpoly_poly_eq_lem_1990]⟩
    obtain ⟨d, hd, g, hg⟩ := core_arithmetic_eq_lem_5504 _ hF
    choose r hr using fun i => (hC [] []).2.2.2.2.2.2 (g i)
    refine ⟨(d - 1, List.ofFn r), ?_⟩
    dsimp only
    rw [Nat.sub_add_cancel hd, Finset.sum_range, ← hg]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn, (hr i).1,
      List.getD_eq_getElem _ _ i.isLt]
    rfl

theorem linear_recurrence_ne_zero_of_mvpoly_poly_lem_2 (T : List ℕ) (D : SearchProcedure) (x : ℕ → ℂ) (hg : ArtinGaloisNs1996 T x)
    (hD : D.val (IsCoreArithmeticExistsPred22 (List.range T.length) (X : ℕ → MvPolynomial ℕ ℤ)) ≠ 0) : D.val (IsCoreArithmeticExistsPred22 T x) ≠ 0 := by
  let g : ℕ → MvPolynomial (Fin T.length) ℤ := fun l => if h : l < T.length then X ⟨l, h⟩ else 0
  let Q := aeval g (D.val (X : ℕ → MvPolynomial ℕ ℤ))
  have hQ : rename Fin.val Q = D.val (IsCoreArithmeticExistsPred22 (List.range T.length) (X : ℕ → MvPolynomial ℕ ℤ)) := by
    rw [mvpoly_poly_eq_lem_2414 (IsCoreArithmeticExistsPred22 (List.range T.length) X)]
    change ((rename Fin.val).comp (aeval g)) _ = _
    rw [comp_aeval]
    congr 2
    funext l
    rw [coeff_iff_lem_86]
    simp only [g, List.length_range, List.getElem_range]
    split_ifs <;> simp
  have zmodDef_48 : D.val (IsCoreArithmeticExistsPred22 T x) = aeval (fun l : Fin T.length => x (T.get l)) Q := by
    rw [mvpoly_poly_eq_lem_1990 (IsCoreArithmeticExistsPred22 T x)]
    simp only [Q]
    rw [aeval_eq_bind₁ g, aeval_bind₁]
    congr 2
    funext l
    rw [coeff_iff_lem_86]
    simp only [g]
    split_ifs <;> simp
  intro h0
  have h_ne_zero_hyp_604 : Q ≠ 0 := by
    rintro h
    apply hD
    rw [← hQ, h, map_zero]
  have : map (algebraMap ℤ ℚ) Q = 0 :=
    (algebraicIndependent_iff.1 hg) _ (by rw [aeval_map_algebraMap, ← zmodDef_48, h0])
  exact h_ne_zero_hyp_604 (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (by rw [this, map_zero]))

end PolynomialRingsNs1288

open MvPolynomial V.SchemeSetting PolynomialRingsNs1288 in
theorem linear_recurrence_eq_lem_928 : PolynomialRingsNs1288 := by
  intro hC val_fld_4704 h_finrank_le_hyp_168 hDL h_step_hyp_36224 val_fld_5316 α _ R hR
  obtain ⟨E, hE, hRE⟩ := hR
  refine ⟨(linear_recurrence_exists_of_computable_lem hC val_fld_4704 h_finrank_le_hyp_168 hE).of_eq fun a => ?_, fun T hT => ?_⟩
  · rw [polynomial_rings_iff_lem_486]
    exact forall_congr' fun x => not_congr (hRE a x).symm
  · have h1 : LinearRecurrenceNs10 fun (b : α × SearchProcedure) x => R b.1 x :=
      hDL.comp (f := Prod.fst) (v := fun p => p.2) ⟨E, hE, hRE⟩ .fst .snd
    have h2 : LinearRecurrenceNs10 fun (b : α × SearchProcedure) (x : ℕ → ℂ) => ¬ aeval x (aeval
        (fun l => IsCoreArithmeticExistsPred22 (T b.1) (X : ℕ → MvPolynomial ℕ ℤ) l) (b.2.val (X : ℕ → MvPolynomial ℕ ℤ))) = 0 :=
      (hDL.zero (mvpoly_poly_eq_of_computable_lem_2 val_fld_4704 hT)).2
    obtain ⟨E', h_exp_le_hyp_114, h_step_hyp_15012⟩ := hDL.and h1 h2
    have hB : ComputablePred fun b : α × SearchProcedure =>
        ¬ aeval (fun l => IsCoreArithmeticExistsPred22 (List.range (T b.1).length) (X : ℕ → MvPolynomial ℕ ℤ) l)
          (b.2.val (X : ℕ → MvPolynomial ℕ ℤ)) = 0 :=
      (val_fld_4704.isZero (mvpoly_poly_eq_of_computable_lem_2 val_fld_4704 (T := fun a => List.range (T a).length)
        (Primrec.list_range.to_comp.comp (Computable.list_length.comp hT)))).not
    refine (h_finrank_le_hyp_168.ex (h_finrank_le_hyp_168.and hB.to_re (linear_recurrence_exists_of_computable_lem hC val_fld_4704 h_finrank_le_hyp_168 h_exp_le_hyp_114))).of_eq fun a => ?_
    simp only [polynomial_rings_iff_lem_486, ← h_step_hyp_15012, not_and, not_not, mvpoly_poly_eq_lem_364]
    constructor
    · rintro ⟨D, hD, core_arithmetic_eq_lem_15176⟩ x hx hg
      exact linear_recurrence_ne_zero_of_mvpoly_poly_lem_2 (T a) D x hg (by rwa [mvpoly_poly_eq_lem_2414]) (core_arithmetic_eq_lem_15176 x hx)
    · intro h
      obtain ⟨D, hD1, val_fld_5152⟩ := val_fld_5316 (E a) (T a) fun x hs hg => h x ((hRE a x).2 hs) hg
      exact ⟨D, by rwa [mvpoly_poly_eq_lem_2414] at hD1, fun x hx => val_fld_5152 x ((hRE a x).1 hx)⟩

end Arithmetic2.SearchHeights
