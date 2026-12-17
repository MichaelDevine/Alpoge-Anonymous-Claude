module
public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly60

@[expose] public section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial

private noncomputable def mvpolyCoeffListDef_2 {n : ℕ} (f : MvPolynomial (Fin n) ℤ) : AuxNs2550 :=
  f.support.toList.map fun m => (List.ofFn fun i : Fin n => m i, f.coeff m)

private theorem list_eq_lem_39 {n : ℕ} (m : Fin n →₀ ℕ) (i : Fin n) :
    (List.ofFn fun j : Fin n => m j).getD i 0 = m i := by
  simp

private theorem eq_of_mvpoly_lem_171 {n : ℕ} (f : MvPolynomial (Fin n) ℤ) :
    (mvpolyCoeffListDef_2 f).aux_sym_131 n = f := by
  unfold mvpolyCoeffListDef_2 AuxNs2550.aux_sym_131
  rw [List.map_map, Finset.sum_map_toList]
  conv_rhs => rw [f.as_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Function.comp_apply, list_eq_lem_39, monomial_eq]
  rw [Finsupp.prod_fintype _ _ (fun i => pow_zero (X i : MvPolynomial (Fin n) ℤ))]

private theorem eq_of_mvpoly_lem_260 {n : ℕ} (f : MvPolynomial (Fin n) ℤ) :
    ∀ t ∈ mvpolyCoeffListDef_2 f, ∃ m ∈ f.support, ∀ i : Fin n, t.1.getD i 0 = m i := by
  intro t ht
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 ht
  exact ⟨m, Finset.mem_toList.1 hm, list_eq_lem_39 m⟩

private theorem mvpoly_ideal_eq_zero_lem_3 (h_step_33321 : AuxNs6066) {n : ℕ} :
    ∀ (l : List AuxNs2550) (f : MvPolynomial (Fin n) ℤ),
      f ∈ Ideal.ofList (l.map (AuxNs2550.aux_sym_131 n)) →
      ∃ cs : List AuxNs2550, cs.length = l.length ∧ (AuxNs2550.aux_decl_468 (cs.zip l)).aux_sym_131 n = f
  | [], f, hf => by
    have aux_sym_706 : f = 0 := by simpa [Ideal.ofList] using hf
    exact ⟨[], rfl, by simp [aux_sym_706, AuxNs2550.aux_decl_468, AuxNs2550.aux_sym_131]⟩
  | a :: l, f, hf => by
    have h_step_10179 : {x | x ∈ (a :: l).map (AuxNs2550.aux_sym_131 n)} =
        insert (a.aux_sym_131 n) {x | x ∈ l.map (AuxNs2550.aux_sym_131 n)} := by
      ext x
      simp
    rw [Ideal.ofList, h_step_10179, Ideal.mem_span_insert] at hf
    obtain ⟨b, z, hz, rfl⟩ := hf
    obtain ⟨cs, hlen, hcs⟩ := mvpoly_ideal_eq_zero_lem_3 h_step_33321 l z hz
    refine ⟨mvpolyCoeffListDef_2 b :: cs, by simp [hlen], ?_⟩
    have hsum := h_step_33321.2.2.2.2.2.2.2.2.2.1 n
    rw [hsum, List.zip_cons_cons, List.map_cons, List.sum_cons, ← hsum, hcs,
      eq_of_mvpoly_lem_171]

theorem aux_lem_5842 : mvpolyIdealListDef := fun h_step_33321 =>
  ⟨fun _ f => ⟨mvpolyCoeffListDef_2 f, eq_of_mvpoly_lem_171 f, eq_of_mvpoly_lem_260 f⟩,
    fun _ l f hf => mvpoly_ideal_eq_zero_lem_3 h_step_33321 l f hf⟩

end aux_sym_5167.aux_sym_6953
