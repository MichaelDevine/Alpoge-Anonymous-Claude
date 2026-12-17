module
public import Proofs.General.AuxLeLemmas21

@[expose] public section

namespace AuxNs3019.AuxNs3294.AuxNs638
open MvPolynomial aux_sym_5167.V.aux_sym_7037

private noncomputable def aux_decl_325 (N : ℕ) (H : MvPolynomial Unit ℤ) : Fin (N + 1) → ℤ :=
  fun v => H.coeff (Finsupp.single () v)

private def box (N : ℕ) : Finset (Fin (N + 1) → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(2 ^ N : ℤ)) (2 ^ N)

private theorem mem_of_mvpoly_lem_116 {N : ℕ} {H : MvPolynomial Unit ℤ} (hH : aux_sym_388 N H) :
    aux_decl_325 N H ∈ box N := by
  refine Fintype.mem_piFinset.2 fun v => Finset.mem_Icc.2 (abs_le.1 ?_)
  have : (H.coeff (Finsupp.single () (v : ℕ))).natAbs ≤ 2 ^ N := by
    by_cases ha : Finsupp.single () (v : ℕ) ∈ H.support
    · exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha).trans hH.2
    · simp [notMem_support_iff.1 ha]
  rw [aux_decl_325, Int.abs_eq_natAbs]
  exact_mod_cast this

private theorem aux_lem_28210 (N : ℕ) : Set.InjOn (aux_decl_325 N) {H | aux_sym_388 N H} := by
  have key : ∀ P : MvPolynomial Unit ℤ, aux_sym_388 N P → ∀ a ∈ P.support,
      ∃ v : Fin (N + 1), Finsupp.single () (v : ℕ) = a := fun P hP a ha =>
    ⟨⟨a (), Nat.lt_succ_of_le ((Finsupp.le_degree () a).trans ((le_totalDegree ha).trans hP.1))⟩,
      (Finsupp.unique_single a).symm⟩
  intro H hH H' h_step_47210 h
  ext a
  by_cases ha : a ∈ H.support
  · obtain ⟨v, rfl⟩ := key H hH a ha
    exact congrFun h v
  by_cases ha' : a ∈ H'.support
  · obtain ⟨v, rfl⟩ := key H' h_step_47210 a ha'
    exact congrFun h v
  rw [notMem_support_iff.1 ha, notMem_support_iff.1 ha']

private theorem card_lem (N : ℕ) : (box N).card = (2 ^ (N + 1) + 1) ^ (N + 1) := by
  rw [box, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Int.card_Icc]
  congr 1
  have h : (2 : ℤ) ^ N = ((2 ^ N : ℕ) : ℤ) := by push_cast; rfl
  rw [h, pow_succ]
  omega

private theorem poly_le_lem_3 {N : ℕ} {H : MvPolynomial Unit ℤ} (hH : aux_sym_388 N H) :
    (uniqueAlgEquiv ℤ Unit H).natDegree ≤ N := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun n hn => ?_
  rw [coeff_uniqueAlgEquiv]
  by_contra h
  have := (le_totalDegree (mem_support_iff.2 h)).trans hH.1
  simp at this
  omega

private noncomputable def aux_sym_137 (E : Type) [Field E] (H : MvPolynomial Unit ℤ) : Polynomial E :=
  (uniqueAlgEquiv ℤ Unit H).map (algebraMap ℤ E)

private theorem aeval_eval_eq_of_mvpoly_lem_2 {E : Type} [Field E] (H : MvPolynomial Unit ℤ) (t : E) :
    aeval (fun _ : Unit => t) H = (aux_sym_137 E H).eval t := by
  rw [aux_sym_137, Polynomial.eval_map, eval₂_const_uniqueAlgEquiv, aeval_def]

private theorem iff_of_mvpoly_lem_16 {E : Type} [Field E] [CharZero E] (H : MvPolynomial Unit ℤ) :
    aux_sym_137 E H = 0 ↔ H = 0 := by
  rw [aux_sym_137, Polynomial.map_eq_zero_iff (RingHom.injective_int _),
    map_eq_zero_iff _ (uniqueAlgEquiv ℤ Unit).injective]

private theorem aux_le_lem_100 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (N : ℕ) :
    (2 ^ (N + 1) + 1) ^ (N + 1) * N ≤ G^[2] N := by
  have h1 : (2 ^ (N + 1) + 1) ^ (N + 1) * N ≤ 2 ^ ((N + 2) ^ 2) := by
    calc (2 ^ (N + 1) + 1) ^ (N + 1) * N ≤ (2 ^ (N + 2)) ^ (N + 1) * 2 ^ (N + 2) := by
          gcongr
          · have := Nat.one_le_two_pow (n := N + 1)
            rw [pow_succ 2 (N + 1)]
            omega
          · exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      _ = 2 ^ ((N + 2) ^ 2) := by
          rw [← pow_mul, ← pow_add]
          ring_nf
  have h2 : (N + 2) ^ 2 ≤ G^[1] N :=
    (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 N)
  exact h1.trans (hG.aux_sym_1341 h2)

theorem finset_card_iff_lem_10 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (N : ℕ) (E : Type) [Field E]
    [CharZero E] :
    ∃ V : Finset E, V.card ≤ G^[2] N ∧ ∀ t, t ∈ V ↔ aux_sym_6190 N fun _ : Unit => t := by
  classical
  have hfin : {H : MvPolynomial Unit ℤ | aux_sym_388 N H}.Finite :=
    Set.Finite.of_injOn (f := aux_decl_325 N) (t := ↑(box N)) (fun _ hH => mem_of_mvpoly_lem_116 hH)
      (aux_lem_28210 N) (box N).finite_toSet
  have hcard : hfin.toFinset.card ≤ (2 ^ (N + 1) + 1) ^ (N + 1) := card_lem N ▸
    Finset.card_le_card_of_injOn (aux_decl_325 N) (fun _ hH => mem_of_mvpoly_lem_116 (hfin.mem_toFinset.1 hH))
      fun _ hH _ h_step_47210 h => aux_lem_28210 N (hfin.mem_toFinset.1 hH) (hfin.mem_toFinset.1 h_step_47210) h
  refine ⟨hfin.toFinset.biUnion fun H => (aux_sym_137 E H).roots.toFinset, ?_, fun t => ?_⟩
  · calc _ ≤ ∑ H ∈ hfin.toFinset, (aux_sym_137 E H).roots.toFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ _H ∈ hfin.toFinset, N := Finset.sum_le_sum fun H hH =>
          (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
            (Polynomial.natDegree_map_le.trans (poly_le_lem_3 (hfin.mem_toFinset.1 hH))))
      _ = hfin.toFinset.card * N := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (2 ^ (N + 1) + 1) ^ (N + 1) * N := Nat.mul_le_mul_right _ hcard
      _ ≤ G^[2] N := aux_le_lem_100 hG N
  · simp only [Finset.mem_biUnion, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
      Multiset.mem_toFinset, Polynomial.mem_roots', ne_eq, iff_of_mvpoly_lem_16,
      Polynomial.IsRoot.def, ← aeval_eval_eq_of_mvpoly_lem_2]
    exact ⟨fun ⟨H, hH, aux_sym_8036, ht⟩ => ⟨H, aux_sym_8036, hH, ht⟩, fun ⟨H, aux_sym_8036, hH, ht⟩ => ⟨H, hH, aux_sym_8036, ht⟩⟩

end AuxNs3019.AuxNs3294.AuxNs638
