module
public import Proofs.CombinatoricsGraph.ArtinGaloisNs258SumMem1774

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.Neron.ArtinGaloisNs258

variable {L K : Type} [CommRing L] [CommRing K] [Algebra L K]

omit [CommRing L] [CommRing K] [Algebra L K] in
theorem deg_exists_lem_2 {g : ℕ} (α : Fin (g + 1) →₀ ℕ) : α.degree = α 0 + α.tail.degree := by
  rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fin.sum_univ_succ]
  simp [Finsupp.tail_apply]

omit [CommRing L] [CommRing K] [Algebra L K] in
theorem core_arithmetic_exists_of_deg_lem_2 {g : ℕ} {t : Fin g →₀ ℕ} (ht : t.degree = 1) :
    ∃ j, t = Finsupp.single j 1 := by
  have matrix_linear_exists_lem_1318 : t ≠ 0 := by
    rintro rfl
    simp at ht
  obtain ⟨j, hj⟩ : ∃ j, t j ≠ 0 := by
    by_contra! h
    exact matrix_linear_exists_lem_1318 (Finsupp.ext h)
  have hle : t j ≤ 1 := by
    rw [← ht, Finsupp.degree_eq_sum]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have h_prod_hyp_2 : Finsupp.single j 1 ≤ t := by
    intro i
    rw [Finsupp.single_apply]
    split_ifs with h
    · subst h
      omega
    · exact Nat.zero_le _
  have IsPolyCoeffNatDegLePred6 : (t - Finsupp.single j 1).degree = 0 := by
    have := congrArg Finsupp.degree (add_tsub_cancel_of_le h_prod_hyp_2)
    rw [map_add, Finsupp.degree_single, ht] at this
    omega
  refine ⟨j, ?_⟩
  rw [← add_tsub_cancel_of_le h_prod_hyp_2, (Finsupp.degree_eq_zero_iff _).1 IsPolyCoeffNatDegLePred6, add_zero]

theorem core_arithmetic_mem_lem_1156 {g : ℕ} (D : Fin g → Derivation L K K) : artinGaloisDef_1332 D 0 = 1 := by
  simp [artinGaloisDef_1332]

theorem core_arithmetic_mem_lem_1192 (R : Subring K) (D : Derivation L K K) (hD : ∀ r ∈ R, D r ∈ R) (n : ℕ) :
    ∀ r ∈ R, ((D : K →ₗ[L] K) ^ n) r ∈ R := by
  induction n with
  | zero => intro r hr; simpa using hr
  | succ n ih =>
    intro r hr
    rw [pow_succ', Module.End.mul_apply]
    exact hD _ (ih r hr)

theorem core_arithmetic_mem_lem_428 (R : Subring K) {g : ℕ} (D : Fin g → Derivation L K K)
    (hD : ∀ j, ∀ r ∈ R, D j r ∈ R) (α : Fin g →₀ ℕ) : ∀ r ∈ R, artinGaloisDef_1332 D α r ∈ R := by
  induction g with
  | zero =>
    intro r hr
    have : α = 0 := Subsingleton.elim _ _
    rw [this, core_arithmetic_mem_lem_1156]
    exact hr
  | succ g ih =>
    intro r hr
    rw [combinatorics_graph_eq_lem_5156, Module.End.mul_apply]
    exact core_arithmetic_mem_lem_1192 R (D 0) (hD 0) _ _ (ih (fun i => D i.succ) (fun j => hD j.succ) α.tail r hr)

theorem core_arithmetic_eq_zero_lem_660 (D : Derivation L K K) {x : K} (hx : D x = 0) {n : ℕ} (hn : n ≠ 0) :
    ((D : K →ₗ[L] K) ^ n) x = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [pow_succ, Module.End.mul_apply, Derivation.coeFn_coe, hx, map_zero]

theorem core_arithmetic_eq_zero_lem_954 {g : ℕ} (D : Fin g → Derivation L K K) {x : K} (hx : ∀ j, D j x = 0)
    {α : Fin g →₀ ℕ} (hα : α ≠ 0) : artinGaloisDef_1332 D α x = 0 := by
  induction g with
  | zero => exact absurd (Subsingleton.elim α 0) hα
  | succ g ih =>
    rw [combinatorics_graph_eq_lem_5156, Module.End.mul_apply]
    by_cases ht : α.tail = 0
    · rw [ht, core_arithmetic_mem_lem_1156, Module.End.one_apply]
      refine core_arithmetic_eq_zero_lem_660 _ (hx 0) fun h0 => hα ?_
      rw [← Finsupp.cons_tail α, h0, ht, Finsupp.cons_zero_zero]
    · rw [ih (fun i => D i.succ) (fun j => hx j.succ) ht, map_zero]

theorem core_arithmetic_eq_lem_19994 {g : ℕ} (D : Fin g → Derivation L K K) (x : K) (j : Fin g) :
    artinGaloisDef_1332 D (Finsupp.single j 1) x = D j x := by
  induction g with
  | zero => exact j.elim0
  | succ g ih =>
    refine Fin.cases ?_ (fun j' => ?_) j
    · rw [← Finsupp.cons_zero_eq_single_zero, combinatorics_graph_eq_lem_5156, Finsupp.cons_zero, Finsupp.tail_cons,
        core_arithmetic_mem_lem_1156, Module.End.mul_apply, Module.End.one_apply, pow_one, Derivation.coeFn_coe]
    · rw [← Finsupp.cons_zero_single_eq_single_succ, combinatorics_graph_eq_lem_5156, Finsupp.cons_zero, Finsupp.tail_cons,
        pow_zero, one_mul, ih (fun i => D i.succ) j']

theorem core_arithmetic_eq_zero_of_deg_lem {g : ℕ} (D : Fin g → Derivation L K K) {x : K}
    (hx : ∀ j k, D k (D j x) = 0) {α : Fin g →₀ ℕ} (hα : 2 ≤ α.degree) : artinGaloisDef_1332 D α x = 0 := by
  induction g with
  | zero =>
    rw [Subsingleton.elim α 0] at hα
    simp at hα
  | succ g ih =>
    rw [combinatorics_graph_eq_lem_5156, Module.End.mul_apply]
    rw [deg_exists_lem_2] at hα
    rcases Nat.lt_or_ge α.tail.degree 2 with h | h
    · interval_cases htd : α.tail.degree
      · rw [(Finsupp.degree_eq_zero_iff _).1 htd, core_arithmetic_mem_lem_1156, Module.End.one_apply]
        obtain ⟨m, hm⟩ : ∃ m, α 0 = m + 1 := ⟨α 0 - 1, by omega⟩
        rw [hm, pow_succ, Module.End.mul_apply]
        exact core_arithmetic_eq_zero_lem_660 _ (hx 0 0) (by omega)
      · obtain ⟨j, hj⟩ := core_arithmetic_exists_of_deg_lem_2 htd
        rw [hj, core_arithmetic_eq_lem_19994]
        exact core_arithmetic_eq_zero_lem_660 _ (hx j.succ 0) (by omega)
    · rw [ih (fun i => D i.succ) (fun j k => hx j.succ k.succ) h, map_zero]

end Arithmetic2.AbelianHeights.Neron.ArtinGaloisNs258
