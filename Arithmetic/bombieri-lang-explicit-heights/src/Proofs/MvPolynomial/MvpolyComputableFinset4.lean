import Proofs.MvPolynomial.MvpolyMatrixDet139

noncomputable section

namespace aux_sym_5167.AuxNs5782.AuxNs6314

open MvPolynomial V.aux_sym_956 V.aux_sym_7037

def coeffSumDef_11 {τ : Type} (P : MvPolynomial τ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem coeff_sum_eq_of_finset_lem_12 {τ : Type} (P : MvPolynomial τ ℤ) {s : Finset (τ →₀ ℕ)} (h : P.support ⊆ s) :
    coeffSumDef_11 P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by simp [notMem_support_iff.mp ha]

theorem le_of_mvpoly_lem_113 {τ : Type} (P Q : MvPolynomial τ ℤ) : coeffSumDef_11 (P + Q) ≤ coeffSumDef_11 P + coeffSumDef_11 Q := by
  classical
  have h1 := coeff_sum_eq_of_finset_lem_12 P (Finset.subset_union_left (s₂ := Q.support))
  have h2 := coeff_sum_eq_of_finset_lem_12 Q (Finset.subset_union_right (s₁ := P.support))
  rw [coeff_sum_eq_of_finset_lem_12 (P + Q) support_add, h1, h2, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by
    rw [show (P + Q).coeff a = P.coeff a + Q.coeff a by simp]
    exact Int.natAbs_add_le _ _

theorem eq_of_mvpoly_lem_291 {τ : Type} (P : MvPolynomial τ ℤ) : coeffSumDef_11 (-P) = coeffSumDef_11 P := by
  simp [coeffSumDef_11]

theorem aux_lem_20747 {τ : Type} (d : τ →₀ ℕ) : coeffSumDef_11 (monomial d (1 : ℤ)) = 1 := by
  classical
  simp [coeffSumDef_11, support_monomial]

theorem eq_of_mvpoly_lem_15 {τ τ' : Type} {f : τ → τ'} (hf : Function.Injective f) (H : MvPolynomial τ ℤ) :
    coeffSumDef_11 (rename f H) = coeffSumDef_11 H := by
  classical
  unfold coeffSumDef_11
  rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  exact Finset.sum_congr rfl fun d _ => by rw [coeff_rename_mapDomain f hf]

theorem aux_sym_1185 {τ : Type} (v : ℕ → MvPolynomial τ ℤ) (aux_sym_6589 : ∀ i, v i = 0 ∨ ∃ t, v i = X t)
    (L : List ℕ) : (L.map v).prod = 0 ∨
      ∃ d : τ →₀ ℕ, (L.map v).prod = monomial d 1 ∧ (d.sum fun _ e => e) = L.length := by
  induction L with
  | nil => exact Or.inr ⟨0, by simp, by simp⟩
  | cons i L ih =>
    rw [List.map_cons, List.prod_cons]
    rcases aux_sym_6589 i with h | ⟨t, ht⟩
    · exact Or.inl (by simp [h])
    rcases ih with h | ⟨d, hd, aux_sym_8921⟩
    · exact Or.inl (by simp [h])
    refine Or.inr ⟨Finsupp.single t 1 + d, by rw [ht, hd, X, monomial_mul_monomial, one_mul], ?_⟩
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), aux_sym_8921, Finsupp.sum_single_index rfl,
      List.length_cons]
    omega

theorem aux_lem_8007 {τ : Type} (v : ℕ → MvPolynomial τ ℤ) (aux_sym_6589 : ∀ i, v i = 0 ∨ ∃ t, v i = X t)
    (b : Bool) (L : List ℕ) :
    ((if b then -1 else 1) * (L.map v).prod).totalDegree ≤ L.length ∧
      coeffSumDef_11 ((if b then -1 else 1) * (L.map v).prod) ≤ 1 := by
  have h_step_56076 : ∀ q : MvPolynomial τ ℤ, (if b then -1 else 1) * q = if b then -q else q := fun q => by
    cases b <;> simp
  rw [h_step_56076]
  rcases aux_sym_1185 v aux_sym_6589 L with h | ⟨d, hd, aux_sym_8921⟩
  · rw [h]; cases b <;> simp [coeffSumDef_11]
  · rw [hd]
    have h1 : (monomial d (1 : ℤ)).totalDegree ≤ L.length := by
      rw [totalDegree_monomial d one_ne_zero, aux_sym_8921]
    cases b
    · exact ⟨h1, (aux_lem_20747 d).le⟩
    · simp only [ite_true]
      rw [totalDegree_neg, eq_of_mvpoly_lem_291]
      exact ⟨h1, (aux_lem_20747 d).le⟩

theorem of_mvpoly_lem_317 {τ : Type} (c : AuxNs44) (v : ℕ → MvPolynomial τ ℤ) (aux_sym_6589 : ∀ i, v i = 0 ∨ ∃ t, v i = X t) :
    aux_sym_388 (AuxNs5782.size c) (c.val v) := by
  have key : ∀ c : AuxNs44, (c.val v).totalDegree ≤ AuxNs5782.size c ∧ coeffSumDef_11 (c.val v) ≤ AuxNs5782.size c := by
    intro c
    induction c with
    | nil => simp [AuxNs44.val, AuxNs5782.size, coeffSumDef_11]
    | cons m c ih =>
      have hv' : AuxNs44.val v (m :: c) = (if m.1 then -1 else 1) * (m.2.map v).prod + AuxNs44.val v c := by
        simp [AuxNs44.val]
      have hs : AuxNs5782.size (m :: c) = m.2.length + 1 + AuxNs5782.size c := by
        simp [AuxNs5782.size]
      obtain ⟨t1, t2⟩ := aux_lem_8007 v aux_sym_6589 m.1 m.2
      rw [hv', hs]
      refine ⟨(totalDegree_add _ _).trans (max_le (by omega) (by omega)), (le_of_mvpoly_lem_113 _ _).trans (by omega)⟩
  exact ⟨(key c).1, (key c).2.trans (Nat.lt_two_pow_self).le⟩

theorem mvpoly_computable_le_lem (hC : mvpolyCoeffMultisetDef) (hE : AuxNs1838) : ∃ l : ℕ → List AuxNs44, Computable l ∧
    ∀ s, ∀ n ≤ s, ∀ H : MvPolynomial (Fin n) ℤ, aux_sym_388 s H → ∃ c ∈ l s, c.val X = rename Fin.val H := by
  obtain ⟨t1, aux_sym_799, h_step_46994⟩ := hE.aux_sym_6779 (β := ℕ)
  obtain ⟨t2, aux_sym_4050, h_step_32630⟩ := hE.aux_sym_6779 (β := Bool × List ℕ)
  refine ⟨fun s => (List.range (2 ^ s + 1)).flatMap fun k => t2 ([false, true].flatMap fun b =>
    ((List.range (s + 1)).flatMap fun k => t1 (List.range s, k)).map fun w => (b, w), k), by fun_prop, ?_⟩
  intro s n hn H hH
  obtain ⟨r, hr, hlen, hsupp⟩ := (hC [] []).2.2.2.2.2.2 (rename Fin.val H)
  refine ⟨r, ?_, hr⟩
  simp only [List.mem_flatMap, List.mem_range]
  refine ⟨r.length, ?_, (h_step_32630 _ _ _).2 ⟨rfl, fun m hm => ?_⟩⟩
  · rw [hlen]
    have := eq_of_mvpoly_lem_15 Fin.val_injective H
    unfold coeffSumDef_11 at this
    rw [this]
    exact Nat.lt_succ_of_le hH.2
  · obtain ⟨b, w⟩ := m
    have hm' := hsupp _ hm
    have h_step_792 : w.length ≤ s := by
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
    exact ⟨b, by cases b <;> simp, w, ⟨w.length, Nat.lt_succ_of_le h_step_792,
      (h_step_46994 _ _ _).2 ⟨rfl, fun i hi => List.mem_range.2 (hw i hi)⟩⟩, rfl⟩

end aux_sym_5167.AuxNs5782.AuxNs6314
