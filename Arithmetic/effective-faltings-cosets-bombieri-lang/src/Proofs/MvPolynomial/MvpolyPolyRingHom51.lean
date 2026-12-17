module
public import Proofs.MvPolynomial.MvpolyPolyMatrix48

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.MvpolyPolyNs7
open MvPolynomial aux_sym_5167.V.aux_sym_7037

section Count
variable {σ : Type} [Fintype σ] {e : ℕ}

private def aux_sym_176 (v : σ → Fin (e + 1)) : σ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => v i

private theorem eq_of_mvpoly_lem_150 {H : MvPolynomial σ ℤ} (hH : aux_sym_388 e H) {a : σ →₀ ℕ} (ha : a ∈ H.support) :
    ∃ v : σ → Fin (e + 1), aux_sym_176 v = a :=
  ⟨fun i => ⟨a i, Nat.lt_succ_of_le ((Finsupp.le_degree i a).trans ((le_totalDegree ha).trans hH.1))⟩,
    Finsupp.ext fun i => by simp [aux_sym_176]⟩

private theorem coeff_le_of_mvpoly_lem_32 {H : MvPolynomial σ ℤ} (hH : aux_sym_388 e H) (a : σ →₀ ℕ) :
    (H.coeff a).natAbs ≤ 2 ^ e := by
  by_cases ha : a ∈ H.support
  · exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) ha).trans hH.2
  · simp [notMem_support_iff.1 ha]

private theorem eq_of_mvpoly_coeff_lem_7 {H H' : MvPolynomial σ ℤ} (hH : aux_sym_388 e H) (h_step_47210 : aux_sym_388 e H')
    (h : ∀ v : σ → Fin (e + 1), H.coeff (aux_sym_176 v) = H'.coeff (aux_sym_176 v)) : H = H' := by
  ext a
  by_cases ha : a ∈ H.support
  · obtain ⟨v, rfl⟩ := eq_of_mvpoly_lem_150 hH ha
    exact h v
  by_cases ha' : a ∈ H'.support
  · obtain ⟨v, rfl⟩ := eq_of_mvpoly_lem_150 h_step_47210 ha'
    exact h v
  rw [notMem_support_iff.1 ha, notMem_support_iff.1 ha']

private theorem finset_coeff_mem_of_mvpoly_lem_4 {H : MvPolynomial σ ℤ} (hH : aux_sym_388 e H) (v : σ → Fin (e + 1)) :
    H.coeff (aux_sym_176 v) ∈ Finset.Icc (-(2 ^ e : ℤ)) (2 ^ e) := by
  have := coeff_le_of_mvpoly_lem_32 hH (aux_sym_176 v)
  exact Finset.mem_Icc.2 (abs_le.1 (by rw [Int.abs_eq_natAbs]; exact_mod_cast this))

private theorem aux_lem_33502 (σ : Type) [Fintype σ] (e : ℕ) :
    {H : MvPolynomial σ ℤ | aux_sym_388 e H}.Finite :=
  Set.Finite.of_injOn (f := fun H v => H.coeff (aux_sym_176 v))
    (t := Set.univ.pi fun _ : σ → Fin (e + 1) => (Finset.Icc (-(2 ^ e : ℤ)) (2 ^ e) : Set ℤ))
    (fun H hH v _ => finset_coeff_mem_of_mvpoly_lem_4 hH v) (fun H hH H' h_step_47210 h => eq_of_mvpoly_coeff_lem_7 hH h_step_47210 (congrFun h))
    (Set.Finite.pi fun _ => Finset.finite_toSet _)

private theorem aux_le_lem_10509 :
    (aux_lem_33502 σ e).toFinset.card ≤ (2 * 2 ^ e + 1) ^ (e + 1) ^ Fintype.card σ := by
  classical
  calc (aux_lem_33502 σ e).toFinset.card
      ≤ (Fintype.piFinset fun _ : σ → Fin (e + 1) => Finset.Icc (-(2 ^ e : ℤ)) (2 ^ e)).card := by
        refine Finset.card_le_card_of_injOn (fun H v => H.coeff (aux_sym_176 v)) (fun H hH => ?_)
          (fun H hH H' h_step_47210 h => ?_)
        · exact Fintype.mem_piFinset.2 fun v => finset_coeff_mem_of_mvpoly_lem_4 ((Set.Finite.mem_toFinset (aux_lem_33502 σ e)).1 hH) v
        · exact eq_of_mvpoly_coeff_lem_7 ((Set.Finite.mem_toFinset (aux_lem_33502 σ e)).1 hH) ((Set.Finite.mem_toFinset (aux_lem_33502 σ e)).1 h_step_47210)
            (congrFun h)
    _ = (2 * 2 ^ e + 1) ^ (e + 1) ^ Fintype.card σ := by
        rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Int.card_Icc]
        congr 1
        have h : ((2 : ℤ) ^ e) = ((2 ^ e : ℕ) : ℤ) := by push_cast; rfl
        rw [h]
        omega

end Count

section Roots
variable {τ K : Type} [Fintype τ] [Field K]

private def aux_sym_9076 (y : τ → K) (H : MvPolynomial (Option τ) ℤ) : Polynomial K :=
  Polynomial.map (aeval y : MvPolynomial τ ℤ →ₐ[ℤ] K).toRingHom (optionEquivLeft ℤ τ H)

private theorem aeval_eval_eq_of_mvpoly_lem_18 (y : τ → K) (x : K) (H : MvPolynomial (Option τ) ℤ) :
    (aux_sym_9076 y H).eval x = aeval (fun o : Option τ => o.elim x y) H := by
  have : (Polynomial.evalRingHom x).comp ((Polynomial.mapRingHom
      (aeval y : MvPolynomial τ ℤ →ₐ[ℤ] K).toRingHom).comp (optionEquivLeft ℤ τ).toAlgHom.toRingHom) =
      (aeval fun o : Option τ => o.elim x y).toRingHom := by
    refine MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun o => ?_
    cases o <;> simp
  exact RingHom.congr_fun this H

private theorem poly_le_of_mvpoly_option_lem_3 (y : τ → K) (H : MvPolynomial (Option τ) ℤ) :
    (aux_sym_9076 y H).natDegree ≤ H.totalDegree :=
  Polynomial.natDegree_map_le.trans ((natDegree_optionEquivLeft (p := H)).trans_le (degreeOf_le_totalDegree H none))

private theorem ne_zero_of_mvpoly_option_lem_5 [CharZero K] {y : τ → K} (hy : AlgebraicIndependent ℚ y)
    {H : MvPolynomial (Option τ) ℤ} (hH : H ≠ 0) : aux_sym_9076 y H ≠ 0 := by
  have hinj : Function.Injective (aeval y : MvPolynomial τ ℤ →ₐ[ℤ] K) :=
    algebraicIndependent_iff_injective_aeval.1 (hy.restrictScalars (RingHom.injective_int (algebraMap ℤ ℚ)))
  exact (Polynomial.map_ne_zero_iff hinj).2 ((map_ne_zero_iff _ (optionEquivLeft ℤ τ).injective).2 hH)

end Roots

private theorem aux_le_lem_100 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {c m : ℕ} (hc : c ≤ m) :
    (2 * 2 ^ m + 1) ^ (m + 1) ^ (c + 1) * m ≤ G^[3] m := by
  set a := G m
  have h1 : (m + 2) ^ (m + 2) ≤ a := hG.2 m
  have hbase : 2 * 2 ^ m + 1 ≤ a := by
    have : 2 ^ (m + 2) ≤ (m + 2) ^ (m + 2) := Nat.pow_le_pow_left (by omega) _
    have h4 : 2 ^ (m + 2) = 4 * 2 ^ m := by rw [pow_add]; ring
    have h5 : 0 < 2 ^ m := by positivity
    omega
  have aux_sym_4200 : (m + 1) ^ (c + 1) ≤ a :=
    ((Nat.pow_le_pow_right (by omega) (by omega : c + 1 ≤ m + 2)).trans
      (Nat.pow_le_pow_left (by omega : m + 1 ≤ m + 2) _)).trans h1
  have hm : m ≤ a := ((Nat.le_self_pow (by omega : m + 2 ≠ 0) (m + 2)).trans' (by omega : m ≤ m + 2)).trans h1
  have hpos : 0 < a := by omega
  have aux_sym_6294 : ∀ b, b ≤ G b := fun b =>
    ((Nat.le_self_pow (by omega : b + 2 ≠ 0) (b + 2)).trans' (by omega : b ≤ b + 2)).trans (hG.2 b)
  calc (2 * 2 ^ m + 1) ^ (m + 1) ^ (c + 1) * m ≤ a ^ a * a :=
        Nat.mul_le_mul ((Nat.pow_le_pow_left hbase _).trans (Nat.pow_le_pow_right hpos aux_sym_4200)) hm
    _ = a ^ (a + 1) := by rw [pow_succ]
    _ ≤ (a + 2) ^ (a + 2) := (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    _ ≤ G a := hG.2 a
    _ ≤ G (G a) := aux_sym_6294 _
    _ = G^[3] m := rfl

theorem finset_card_le_lem_75 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {τ K : Type} [Fintype τ] [Field K] [CharZero K]
    (y : τ → K) (hy : AlgebraicIndependent ℚ y) (m : ℕ) (hτ : Fintype.card τ ≤ m) :
    ∃ S : Finset K, S.card ≤ G^[3] m ∧ ∀ x, aux_sym_9536 m y x → x ∈ S := by
  classical
  set B := (aux_lem_33502 (Option τ) m).toFinset
  refine ⟨B.biUnion fun H => (aux_sym_9076 y H).roots.toFinset, ?_, ?_⟩
  · calc (B.biUnion fun H => (aux_sym_9076 y H).roots.toFinset).card
        ≤ ∑ H ∈ B, (aux_sym_9076 y H).roots.toFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ _H ∈ B, m := Finset.sum_le_sum fun H hH =>
          (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
            ((poly_le_of_mvpoly_option_lem_3 y H).trans ((Set.Finite.mem_toFinset (aux_lem_33502 (Option τ) m)).1 hH).1))
      _ = B.card * m := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (2 * 2 ^ m + 1) ^ (m + 1) ^ (Fintype.card τ + 1) * m := by
          refine Nat.mul_le_mul_right _ ?_
          simpa [Fintype.card_option] using aux_le_lem_10509 (σ := Option τ) (e := m)
      _ ≤ G^[3] m := aux_le_lem_100 hG hτ
  · rintro x ⟨H, aux_sym_8036, hb, aux_sym_398⟩
    refine Finset.mem_biUnion.2 ⟨H, (Set.Finite.mem_toFinset (aux_lem_33502 (Option τ) m)).2 hb, ?_⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (ne_zero_of_mvpoly_option_lem_5 hy aux_sym_8036), Polynomial.IsRoot,
      aeval_eval_eq_of_mvpoly_lem_18]
    exact aux_sym_398

end AuxNs3019.AuxNs3294.MvpolyPolyNs7
