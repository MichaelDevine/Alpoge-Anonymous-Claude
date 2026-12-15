import Proofs.MatrixLinear.PolynomialRingsNs2128LawsMvpolyPolyEq

noncomputable section

namespace Arithmetic2.SearchHeights.PolynomialRingsNs2128

open MvPolynomial V.SchemeSetting V.EffectiveForm

def mvpolyPolySuppDef_64 {τ : Type} (P : MvPolynomial τ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem coeff_sum_mem_of_mvpoly_poly_lem_74 {τ : Type} (P : MvPolynomial τ ℤ) {s : Finset (τ →₀ ℕ)} (h : P.support ⊆ s) :
    mvpolyPolySuppDef_64 P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by simp [notMem_support_iff.mp ha]

theorem polynomial_rings_le_of_mvpoly_poly_lem_108 {τ : Type} (P Q : MvPolynomial τ ℤ) : mvpolyPolySuppDef_64 (P + Q) ≤ mvpolyPolySuppDef_64 P + mvpolyPolySuppDef_64 Q := by
  classical
  have h1 := coeff_sum_mem_of_mvpoly_poly_lem_74 P (Finset.subset_union_left (s₂ := Q.support))
  have h2 := coeff_sum_mem_of_mvpoly_poly_lem_74 Q (Finset.subset_union_right (s₁ := P.support))
  rw [coeff_sum_mem_of_mvpoly_poly_lem_74 (P + Q) support_add, h1, h2, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by
    rw [show (P + Q).coeff a = P.coeff a + Q.coeff a by simp]
    exact Int.natAbs_add_le _ _

theorem mvpoly_poly_supp_eq_lem_42 {τ : Type} (P : MvPolynomial τ ℤ) : mvpolyPolySuppDef_64 (-P) = mvpolyPolySuppDef_64 P := by
  simp [mvpolyPolySuppDef_64]

theorem mvpoly_poly_supp_eq_zero_lem_20 {τ : Type} (d : τ →₀ ℕ) : mvpolyPolySuppDef_64 (monomial d (1 : ℤ)) = 1 := by
  classical
  simp [mvpolyPolySuppDef_64, support_monomial]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_58 {τ τ' : Type} {f : τ → τ'} (hf : Function.Injective f) (H : MvPolynomial τ ℤ) :
    mvpolyPolySuppDef_64 (rename f H) = mvpolyPolySuppDef_64 H := by
  classical
  unfold mvpolyPolySuppDef_64
  rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  exact Finset.sum_congr rfl fun d _ => by rw [coeff_rename_mapDomain f hf]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_104 {τ : Type} (v : ℕ → MvPolynomial τ ℤ) (core_arithmetic_eq_lem_15176 : ∀ i, v i = 0 ∨ ∃ t, v i = X t)
    (L : List ℕ) : (L.map v).prod = 0 ∨
      ∃ d : τ →₀ ℕ, (L.map v).prod = monomial d 1 ∧ (d.sum fun _ e => e) = L.length := by
  induction L with
  | nil => exact Or.inr ⟨0, by simp, by simp⟩
  | cons i L ih =>
    rw [List.map_cons, List.prod_cons]
    rcases core_arithmetic_eq_lem_15176 i with h | ⟨t, ht⟩
    · exact Or.inl (by simp [h])
    rcases ih with h | ⟨d, hd, IsPolyCoeffNatDegLePred6⟩
    · exact Or.inl (by simp [h])
    refine Or.inr ⟨Finsupp.single t 1 + d, by rw [ht, hd, X, monomial_mul_monomial, one_mul], ?_⟩
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), IsPolyCoeffNatDegLePred6, Finsupp.sum_single_index rfl,
      List.length_cons]
    omega

theorem supp_coeff_le_of_mvpoly_poly_lem_22 {τ : Type} (v : ℕ → MvPolynomial τ ℤ) (core_arithmetic_eq_lem_15176 : ∀ i, v i = 0 ∨ ∃ t, v i = X t)
    (b : Bool) (L : List ℕ) :
    ((if b then -1 else 1) * (L.map v).prod).totalDegree ≤ L.length ∧
      mvpolyPolySuppDef_64 ((if b then -1 else 1) * (L.map v).prod) ≤ 1 := by
  have h_step_hyp_63322 : ∀ q : MvPolynomial τ ℤ, (if b then -1 else 1) * q = if b then -q else q := fun q => by
    cases b <;> simp
  rw [h_step_hyp_63322]
  rcases polynomial_rings_eq_of_mvpoly_poly_lem_104 v core_arithmetic_eq_lem_15176 L with h | ⟨d, hd, IsPolyCoeffNatDegLePred6⟩
  · rw [h]; cases b <;> simp [mvpolyPolySuppDef_64]
  · rw [hd]
    have h1 : (monomial d (1 : ℤ)).totalDegree ≤ L.length := by
      rw [totalDegree_monomial d one_ne_zero, IsPolyCoeffNatDegLePred6]
    cases b
    · exact ⟨h1, (mvpoly_poly_supp_eq_zero_lem_20 d).le⟩
    · simp only [ite_true]
      rw [totalDegree_neg, mvpoly_poly_supp_eq_lem_42]
      exact ⟨h1, (mvpoly_poly_supp_eq_zero_lem_20 d).le⟩

theorem polynomial_rings_prop_of_mvpoly_poly_lem_792 {τ : Type} (c : SearchProcedure) (v : ℕ → MvPolynomial τ ℤ) (core_arithmetic_eq_lem_15176 : ∀ i, v i = 0 ∨ ∃ t, v i = X t) :
    Bounded2 (SearchHeights.size c) (c.val v) := by
  have key : ∀ c : SearchProcedure, (c.val v).totalDegree ≤ SearchHeights.size c ∧ mvpolyPolySuppDef_64 (c.val v) ≤ SearchHeights.size c := by
    intro c
    induction c with
    | nil => simp [SearchProcedure.val, SearchHeights.size, mvpolyPolySuppDef_64]
    | cons m c ih =>
      have hv' : SearchProcedure.val v (m :: c) = (if m.1 then -1 else 1) * (m.2.map v).prod + SearchProcedure.val v c := by
        simp [SearchProcedure.val]
      have hs : SearchHeights.size (m :: c) = m.2.length + 1 + SearchHeights.size c := by
        simp [SearchHeights.size]
      obtain ⟨t1, t2⟩ := supp_coeff_le_of_mvpoly_poly_lem_22 v core_arithmetic_eq_lem_15176 m.1 m.2
      rw [hv', hs]
      refine ⟨(totalDegree_add _ _).trans (max_le (by omega) (by omega)), (polynomial_rings_le_of_mvpoly_poly_lem_108 _ _).trans (by omega)⟩
  exact ⟨(key c).1, (key c).2.trans (Nat.lt_two_pow_self).le⟩

theorem mvpoly_poly_exists_of_computable_lem (hC : IsMvpolyPolyDerivIffPred) (hE : LinearRecurrenceNs44) : ∃ l : ℕ → List SearchProcedure, Computable l ∧
    ∀ s, ∀ n ≤ s, ∀ H : MvPolynomial (Fin n) ℤ, Bounded2 s H → ∃ c ∈ l s, c.val X = rename Fin.val H := by
  obtain ⟨t1, core_arithmetic_eq_lem_1284, h_val_eq_hyp_8⟩ := hE.IsLinearRecurrenceIffPred (β := ℕ)
  obtain ⟨t2, polynomial_rings_eq_lem_2624, h_le_hyp_9150⟩ := hE.IsLinearRecurrenceIffPred (β := Bool × List ℕ)
  refine ⟨fun s => (List.range (2 ^ s + 1)).flatMap fun k => t2 ([false, true].flatMap fun b =>
    ((List.range (s + 1)).flatMap fun k => t1 (List.range s, k)).map fun w => (b, w), k), by fun_prop, ?_⟩
  intro s n hn H hH
  obtain ⟨r, hr, hlen, hsupp⟩ := (hC [] []).2.2.2.2.2.2 (rename Fin.val H)
  refine ⟨r, ?_, hr⟩
  simp only [List.mem_flatMap, List.mem_range]
  refine ⟨r.length, ?_, (h_le_hyp_9150 _ _ _).2 ⟨rfl, fun m hm => ?_⟩⟩
  · rw [hlen]
    have := polynomial_rings_eq_of_mvpoly_poly_lem_58 Fin.val_injective H
    unfold mvpolyPolySuppDef_64 at this
    rw [this]
    exact Nat.lt_succ_of_le hH.2
  · obtain ⟨b, w⟩ := m
    have hm' := hsupp _ hm
    have h_step_hyp_960 : w.length ≤ s := by
      have h1 := le_totalDegree hm'
      rw [show ((Multiset.toFinsupp (w : Multiset ℕ)).sum fun _ e => e) = w.length from
        Multiset.toFinsupp_sum_eq _] at h1
      exact h1.trans ((totalDegree_rename_le _ _).trans hH.1)
    have hw : ∀ i ∈ w, i < s := by
      classical
      intro i hi
      have hiv : i ∈ (rename Fin.val H).vars :=
        (mem_vars_iff_mem_support i).2 ⟨_, hm', by rw [Multiset.toFinsupp_support]; simpa using hi⟩
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (vars_rename Fin.val H hiv)
      exact j.isLt.trans_le hn
    simp only [List.mem_flatMap, List.mem_map, List.mem_cons, List.mem_range]
    exact ⟨b, by cases b <;> simp, w, ⟨w.length, Nat.lt_succ_of_le h_step_hyp_960,
      (h_val_eq_hyp_8 _ _ _).2 ⟨rfl, fun i hi => List.mem_range.2 (hw i hi)⟩⟩, rfl⟩

end Arithmetic2.SearchHeights.PolynomialRingsNs2128
