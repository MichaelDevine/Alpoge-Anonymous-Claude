module

public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs3

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.AuxNs32
open MvPolynomial

private lemma aux_le_lem_4787 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : b + 1 ≤ G b := by
  have h1 : b + 1 ≤ (b + 2) ^ (b + 2) :=
    calc b + 1 ≤ b + 2 := by omega
      _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
  exact h1.trans (hG.2 b)

private lemma aux_sym_6714 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : aux_sym_388 g P) :
    aux_sym_388 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private lemma aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : aux_sym_9536 g y x) : aux_sym_9536 g' y x := by
  obtain ⟨H, h0, hb, he⟩ := hx
  exact ⟨H, h0, aux_sym_6714 h hb, he⟩

private lemma aux_sym_6756 {E : AuxNs1828} {g g' : ℕ} {ι : Type} [Fintype ι] {w : ι → E.K} (h : g ≤ g')
    (hw : E.AuxStruct302 g w) : E.AuxStruct302 g' w :=
  ⟨hw.1.trans h, hw.2.1.trans h, fun l => aux_sym_10705 h (hw.2.2 l)⟩

private lemma sum_le_lem_287 {ι : Type} (s : ι →₀ ℕ) (i : ι) : s i ≤ s.sum fun _ e => e := by
  classical
  by_cases h : i ∈ s.support
  · exact Finset.single_le_sum (f := fun j => s j) (fun _ _ => Nat.zero_le _) h
  · rw [Finsupp.notMem_support_iff.1 h]
    exact Nat.zero_le _

private lemma aux_lem_17869 {σ : Type} (s : σ →₀ ℕ) (e : ℤ) (g : ℕ) (hs : (s.sum fun _ k => k) ≤ g)
    (he : e.natAbs ≤ 1) : aux_sym_388 g (monomial s e) := by
  classical
  refine ⟨(totalDegree_monomial_le s e).trans hs, ?_⟩
  calc ∑ a ∈ (monomial s e).support, ((monomial s e).coeff a).natAbs
      ≤ ∑ a ∈ ({s} : Finset (σ →₀ ℕ)), ((monomial s e).coeff a).natAbs :=
        Finset.sum_le_sum_of_subset support_monomial_subset
    _ = e.natAbs := by simp
    _ ≤ 2 ^ g := he.trans Nat.one_le_two_pow

private lemma aeval_of_sum_lem {G : ℕ → ℕ} (hR : aux_sym_309 G) (E : AuxNs1828) {g : ℕ} {κ : Type} (w : κ → E.K)
    (hw : ∀ l, aux_sym_9536 g E.y (w l)) (s : κ →₀ ℕ) (e : ℤ) (hs : (s.sum fun _ k => k) ≤ g)
    (he : e.natAbs ≤ 1) : aux_sym_9536 (G g) E.y (aeval w (monomial s e)) := by
  refine (hR E g κ).1 w _ hw ⟨monomial s e, 1, aux_lem_17869 s e g hs he, ?_, by simp, by simp⟩
  simpa using aux_lem_17869 (0 : κ →₀ ℕ) 1 g (by simp) (by simp)

private lemma mvpoly_le_lem_63 {σ τ R : Type} [CommRing R] (F : σ → MvPolynomial τ R)
    (hF : ∀ i, (F i).totalDegree ≤ 1) (P : MvPolynomial σ R) : (bind₁ F P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans (le_trans ?_ (le_totalDegree hs))
  rw [Finsupp.sum]
  exact Finset.sum_le_sum fun i _ =>
    (totalDegree_pow _ _).trans (by simpa using Nat.mul_le_mul_left (s i) (hF i))

private lemma mvpoly_le_lem_341 {σ R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (P : MvPolynomial σ R) : (map f P).totalDegree ≤ P.totalDegree := by
  classical
  exact Finset.sup_mono (support_map_subset f P)

private lemma aux_lem_3951 {A K : Type} [Field A] [Field K] [Algebra A K] {ι κ : Type} (z : ι → K)
    (u : κ → K) (x : K) (hz : ∀ i, IsIntegral (Algebra.adjoin A (Set.range u)) (z i))
    (hx : IsIntegral (Algebra.adjoin A (Set.range z)) x) : IsIntegral (Algebra.adjoin A (Set.range u)) x := by
  let R := Algebra.adjoin A (Set.range u)
  let S := Algebra.adjoin R (Set.range z)
  have : Algebra.IsIntegral R S := Algebra.IsIntegral.adjoin (by rintro _ ⟨i, rfl⟩; exact hz i)
  have hle : ∀ t ∈ Algebra.adjoin A (Set.range z), t ∈ S := fun t ht =>
    (Algebra.adjoin_le (s := Set.range z) (S := S.restrictScalars A) Algebra.subset_adjoin) ht
  let φ : Algebra.adjoin A (Set.range z) →+* S :=
    { toFun := fun t => ⟨t.1, hle t.1 t.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hxS : IsIntegral S x := by
    obtain ⟨p, hp, he⟩ := hx
    refine ⟨p.map φ, hp.map φ, ?_⟩
    rw [Polynomial.eval₂_map]
    exact he
  exact isIntegral_trans (R := R) (A := S) x hxS

private lemma mvpoly_aeval_ne_zero_of_intermediate_field_lem_6 {K : Type} [Field K] [CharZero K] {γ κ : Type} (A : IntermediateField ℚ K) (c : γ → K)
    (h_step_54585 : ∀ i, c i ∈ A) (v : κ → K) (P : MvPolynomial (γ ⊕ κ) ℤ) (he : aeval (Sum.elim c v) P = 0) (i0 : κ)
    (hd : aeval (Sum.elim c v) (pderiv (.inr i0) P) ≠ 0) :
    ∃ Q : MvPolynomial κ A, Q ≠ 0 ∧ Q.totalDegree ≤ P.totalDegree ∧ aeval v Q = 0 := by
  classical
  let F : γ ⊕ κ → MvPolynomial κ A := Sum.elim (fun i => C ⟨c i, h_step_54585 i⟩) X
  let φ : MvPolynomial (γ ⊕ κ) ℤ → MvPolynomial κ A := fun R => bind₁ F (map (algebraMap ℤ A) R)
  have aux_sym_398 : ∀ R, aeval v (φ R) = aeval (Sum.elim c v) R := by
    intro R
    simp only [φ]
    have hF : (fun s => aeval v (F s)) = Sum.elim c v := by
      funext s
      cases s <;> simp [F]
    rw [aeval_bind₁, aeval_map_algebraMap, hF]
  have hpd : ∀ R, pderiv i0 (φ R) = φ (pderiv (.inr i0) R) := by
    intro R
    induction R using MvPolynomial.induction_on with
    | C a => simp [φ]
    | add p q hp hq => simp only [φ, map_add] at hp hq ⊢; rw [hp, hq]
    | mul_X p n hp =>
      simp only [φ, map_mul, Derivation.leibniz, smul_eq_mul, map_add] at hp ⊢
      rw [hp]
      cases n with
      | inl j => simp [F, pderiv_X]
      | inr j => by_cases h : j = i0 <;> simp [F, pderiv_X, h]
  refine ⟨φ P, fun h0 => hd ?_, ?_, by rw [aux_sym_398, he]⟩
  · rw [← aux_sym_398, ← hpd, h0, map_zero, map_zero]
  · refine (mvpoly_le_lem_63 F ?_ _).trans (mvpoly_le_lem_341 _ _)
    rintro (i | i)
    · simp [F]
    · simp [F]

private def aux_sym_10904 {ι : Type} [Fintype ι] {D : ℕ} (β : ι → Fin (D + 1)) : ι →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (β i : ℕ)

private lemma aux_injective_lem_124 {ι : Type} [Fintype ι] {D : ℕ} : Function.Injective (aux_sym_10904 (ι := ι) (D := D)) := by
  intro β β' h
  funext i
  exact Fin.ext (by simpa [aux_sym_10904] using DFunLike.congr_fun h i)

private def mono {K : Type} [CommRing K] {ι : Type} [Fintype ι] (x : K) (z : ι → K) (N D : ℕ) :
    Fin N × (ι → Fin (D + 1)) → K :=
  fun p => x ^ (p.1 : ℕ) * ∏ i, z i ^ (p.2 i : ℕ)

private lemma aeval_mem_lem_2 {A K : Type} [Field A] [Field K] [Algebra A K] {ι : Type} [Fintype ι]
    (z : ι → K) (x : K) (N D : ℕ) (q : MvPolynomial ι A) (hq : q.totalDegree ≤ D) (j : Fin N) :
    aeval z q * x ^ (j : ℕ) ∈ Submodule.span A (Set.range (mono x z N D)) := by
  classical
  rw [q.as_sum, map_sum, Finset.sum_mul]
  refine Submodule.sum_mem _ fun s hs => ?_
  have hsi : ∀ i, s i < D + 1 := fun i => Nat.lt_succ_of_le ((sum_le_lem_287 s i).trans ((le_totalDegree hs).trans hq))
  have : aeval z (monomial s (q.coeff s)) * x ^ (j : ℕ) =
      q.coeff s • mono x z N D (j, fun i => ⟨s i, hsi i⟩) := by
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Algebra.smul_def, mono]
    ring
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)


private lemma poly_submodule_mem_of_mvpoly_lem {A K : Type} [Field A] [Field K] [Algebra A K] {ι : Type} [Fintype ι] {r : ℕ}
    (z : ι → K) (ℓ : Fin r → ι → ℤ) (x : K) (D : ℕ) (W : Polynomial (MvPolynomial (Fin r) A))
    (h_step_52881 : W.Monic) (h_step_16388 : ∀ k, (W.coeff k).totalDegree ≤ D)
    (h_step_10076 : W.eval₂ (aeval fun k => ∑ i, (ℓ k i : K) * z i).toRingHom x = 0) :
    -x ^ W.natDegree ∈ Submodule.span A (Set.range (mono x z W.natDegree D)) := by
  classical
  let L : Fin r → MvPolynomial ι A := fun k => ∑ i, C (ℓ k i : A) * X i
  have hL : ∀ k, (L k).totalDegree ≤ 1 := fun k =>
    (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => (totalDegree_mul _ _).trans (le_of_eq (by rw [totalDegree_C, totalDegree_X, zero_add])))
  have h_step_51729 : (fun k => aeval z (L k)) = fun k => ∑ i, (ℓ k i : K) * z i := by
    funext k
    simp [L]
  have h2 : ∑ i ∈ Finset.range W.natDegree, aeval (fun k => ∑ i, (ℓ k i : K) * z i) (W.coeff i) * x ^ i +
      x ^ W.natDegree = 0 := by
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, h_step_52881.coeff_natDegree] at h_step_10076
    simpa using h_step_10076
  have hsum : -x ^ W.natDegree = ∑ j : Fin W.natDegree, aeval z (bind₁ L (W.coeff j)) * x ^ (j : ℕ) := by
    rw [← Finset.sum_range (fun j => aeval z (bind₁ L (W.coeff j)) * x ^ j)]
    simp only [aeval_bind₁, h_step_51729]
    linear_combination (-1 : K) * h2
  rw [hsum]
  exact Submodule.sum_mem _ fun j _ =>
    aeval_mem_lem_2 z x _ D _ ((mvpoly_le_lem_63 L hL _).trans (h_step_16388 j)) j

section Relation
variable {A : Type} [Field A] {ι : Type} [Fintype ι] [DecidableEq ι] {N D : ℕ} (a : Fin N × (ι → Fin (D + 1)) → A)

private def sumDef_50 (j : Fin N) : MvPolynomial ι A :=
  ∑ β, monomial (aux_sym_10904 β) (a (j, β))

private def auxDef_3921 : Polynomial (MvPolynomial ι A) :=
  Polynomial.X ^ N + ∑ j : Fin N, Polynomial.C (sumDef_50 a j) * Polynomial.X ^ (j : ℕ)

private lemma poly_lem_162 : (auxDef_3921 a).Monic :=
  Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)

private lemma poly_eq_lem_54 : (auxDef_3921 a).natDegree = N := by
  rw [auxDef_3921, Polynomial.natDegree_add_eq_left_of_degree_lt, Polynomial.natDegree_X_pow]
  rw [Polynomial.degree_X_pow]
  exact Polynomial.degree_sum_fin_lt _

private lemma coeff_lt_lem_10 (k : ℕ) :
    (auxDef_3921 a).coeff k = if h : k < N then sumDef_50 a ⟨k, h⟩ else if k = N then 1 else 0 := by
  simp only [auxDef_3921, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul_X_pow]
  by_cases h1 : k < N
  · have hk : k ≠ N := by omega
    simp only [h1, hk, ↓reduceDIte, ↓reduceIte, zero_add]
    rw [Fintype.sum_eq_single ⟨k, h1⟩ fun j hj => ?_]
    · simp
    · simp only [ite_eq_right_iff]
      intro h
      exact absurd (Fin.ext h.symm) hj
  · have hz : ∀ j : Fin N, (if k = (j : ℕ) then sumDef_50 a j else 0) = 0 := fun j => by
      have := j.isLt
      simp only [ite_eq_right_iff]
      intro h
      omega
    simp only [h1, ↓reduceDIte, hz, Finset.sum_const_zero, add_zero]

private lemma mvpoly_card_le_lem_15 (j : Fin N) : (sumDef_50 a j).totalDegree ≤ Fintype.card ι * D := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun β _ => (totalDegree_monomial_le _ _).trans ?_)
  rw [Finsupp.sum_fintype _ _ (by simp)]
  calc ∑ i, id (aux_sym_10904 β i) = ∑ i, (β i : ℕ) := by simp [aux_sym_10904]
    _ ≤ ∑ _i : ι, D := Finset.sum_le_sum fun i _ => Nat.lt_succ_iff.mp (β i).isLt
    _ = Fintype.card ι * D := by simp

private lemma aux_sym_10027 (j : Fin N) (s : ι →₀ ℕ) :
    (sumDef_50 a j).coeff s = 0 ∨ ∃ p, (sumDef_50 a j).coeff s = a p := by
  classical
  simp only [sumDef_50, coeff_sum, coeff_monomial]
  by_cases h : ∃ β : ι → Fin (D + 1), aux_sym_10904 β = s
  · obtain ⟨β, rfl⟩ := h
    refine Or.inr ⟨(j, β), ?_⟩
    rw [Fintype.sum_eq_single β fun β' hβ' => ?_]
    · simp
    · simp only [ite_eq_right_iff]
      intro h
      exact absurd (aux_injective_lem_124 h) hβ'
  · refine Or.inl (Finset.sum_eq_zero fun β _ => ?_)
    simp only [ite_eq_right_iff]
    intro h'
    exact absurd ⟨β, h'⟩ h

private lemma aux_sym_453 (k : ℕ) (s : ι →₀ ℕ) :
    ((auxDef_3921 a).coeff k).coeff s = 0 ∨ ((auxDef_3921 a).coeff k).coeff s = 1 ∨
      ∃ p, ((auxDef_3921 a).coeff k).coeff s = a p := by
  classical
  rw [coeff_lt_lem_10]
  split_ifs with h1 h2
  · rcases aux_sym_10027 a _ s with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  · rw [coeff_one]
    split_ifs
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
  · exact Or.inl (by simp)

private lemma mvpoly_card_le_lem_18 (k : ℕ) :
    ((auxDef_3921 a).coeff k).totalDegree ≤ Fintype.card ι * D := by
  rw [coeff_lt_lem_10]
  split_ifs
  · exact mvpoly_card_le_lem_15 a _
  · simp
  · simp

private lemma aeval_eval_eq_zero_of_alg_hom_lem {K : Type} [Field K] [Algebra A K] (z : ι → K) (x : K)
    (h : -x ^ N = ∑ p, algebraMap A K (a p) * mono x z N D p) :
    (auxDef_3921 a).eval₂ (aeval z).toRingHom x = 0 := by
  have hc : ∀ j, aeval z (sumDef_50 a j) = ∑ β, algebraMap A K (a (j, β)) * ∏ i, z i ^ (β i : ℕ) := by
    intro j
    simp [sumDef_50, aeval_monomial, aux_sym_10904, Finsupp.prod_fintype]
  have hs : ∑ j : Fin N, aeval z (sumDef_50 a j) * x ^ (j : ℕ) = -x ^ N := by
    rw [h, Fintype.sum_prod_type]
    simp only [hc, Finset.sum_mul, mono]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [auxDef_3921, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum,
    Polynomial.eval₂_mul, Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [hs]
  ring

end Relation

private theorem mvpoly_poly_eq_zero_lem_19 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (h_step_38491 : mvpolyPolyCoeffDef_6) (hR : aux_sym_309 G)
    (aux_sym_9857 : AuxNs595 G) (hS : Span G) (hN : AuxNs990 G) (E : AuxNs1828) (g : ℕ) (γ ι : Type) [Fintype γ]
    [Fintype ι] (c : γ → E.K) (z : ι → E.K) (x : E.K) (hc : E.AuxStruct302 g c) (hz : E.AuxStruct302 g z)
    (hx : aux_sym_9536 g E.y x) (hxi : IsIntegral (Algebra.adjoin (gen c) (Set.range z)) x) :
    ∃ W : Polynomial (MvPolynomial ι (gen c)), W.Monic ∧ W.natDegree ≤ G (G (G (G (G (G g))))) ∧
      (∀ k, (W.coeff k).totalDegree ≤ G (G (G (G (G (G g))))) ∧
        ∀ a, aux_sym_9536 (G (G (G (G (G (G g)))))) E.y ((W.coeff k).coeff a : E.K)) ∧
      W.eval₂ (aeval z).toRingHom x = 0 := by
  classical
  have aux_sym_8526 := aux_le_lem_4787 hG
  obtain ⟨r, ℓ, hu, hind, hint⟩ := hN E g γ ι c z hc hz
  have hxu := aux_lem_3951 z _ x hint hxi
  have h1 := aux_sym_8526 g
  have h2 := aux_sym_8526 (G g)
  have h3 := aux_sym_8526 (G (G g))
  have hw1 : E.AuxStruct302 (G (G g)) (fun o : Option (Fin r) => o.elim x fun k => ∑ i, (ℓ k i : E.K) * z i) := by
    refine ⟨by have := hc.1; omega, ?_, ?_⟩
    · have := hu.2.1
      simp only [Fintype.card_option, Fintype.card_fin] at this ⊢
      omega
    · rintro (_ | k)
      · exact aux_sym_10705 (by omega) hx
      · exact aux_sym_10705 (by omega) (hu.2.2 k)
  have h_step_32633 : ¬ AlgebraicIndependent (gen c)
      (fun o : Option (Fin r) => o.elim x fun k => ∑ i, (ℓ k i : E.K) * z i) :=
    fun h => (AlgebraicIndependent.option_iff.1 h).2 hxu.isAlgebraic
  obtain ⟨P, hPb, hPe, i0, h_step_28935⟩ :=
    aux_sym_9857 E (G (G g)) γ (Option (Fin r)) c _ (aux_sym_6756 (by omega) hc) hw1 h_step_32633
  obtain ⟨Q, h_step_17208, h_step_17269, hQe⟩ := mvpoly_aeval_ne_zero_of_intermediate_field_lem_6 (gen c) c
    (fun i => IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩) _ P hPe i0 h_step_28935
  obtain ⟨W, h_step_52881, h_step_2295, h_step_16388, h_step_10076⟩ :=
    h_step_38491 (gen c) E.K (Fin r) _ x (G (G (G g))) Q hind hxu h_step_17208 (h_step_17269.trans hPb.1) hQe
  have hmem := poly_submodule_mem_of_mvpoly_lem z ℓ x _ W h_step_52881 h_step_16388 h_step_10076
  set D := G (G (G g))
  set N := W.natDegree
  have h_step_234 : g ≤ D := by omega
  have hcard := hz.2.1
  have h4 := aux_sym_8526 D
  have h5 := aux_sym_8526 (G D)
  have aux_sym_10106 := aux_sym_8526 (G (G D))
  have aux_sym_8433 : (D + 2) ^ (D + 2) ≤ G D := hG.2 D
  have hsq : (D + 2) * (D + 2) ≤ (D + 2) ^ (D + 2) := by
    rw [← pow_two]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hm : Fintype.card ι * D ≤ D * D := Nat.mul_le_mul_right _ (by omega)
  have h_step_3639 : D + D * D ≤ (D + 2) * (D + 2) := by nlinarith
  have aux_sym_8921 : N + Fintype.card ι * D ≤ G D :=
    calc N + Fintype.card ι * D ≤ D + D * D := Nat.add_le_add h_step_2295 hm
      _ ≤ (D + 2) * (D + 2) := h_step_3639
      _ ≤ (D + 2) ^ (D + 2) := hsq
      _ ≤ G D := aux_sym_8433
  have hw : ∀ l, aux_sym_9536 (G D) E.y ((fun o : Option ι => o.elim x z) l) := by
    rintro (_ | i)
    · exact aux_sym_10705 (by omega) hx
    · exact aux_sym_10705 (by omega) (hz.2.2 i)
  have hmono : ∀ p, aux_sym_9536 (G (G D)) E.y (mono x z N D p) := by
    intro p
    have hβ : ∑ i, (p.2 i : ℕ) ≤ Fintype.card ι * D :=
      calc ∑ i, (p.2 i : ℕ) ≤ ∑ _i : ι, D := Finset.sum_le_sum fun i _ => Nat.lt_succ_iff.mp (p.2 i).isLt
        _ = Fintype.card ι * D := by simp
    have hp1 := p.1.isLt
    have hs : ((Finsupp.equivFunOnFinite.symm fun o : Option ι => o.elim (p.1 : ℕ) fun i => (p.2 i : ℕ)).sum
        fun _ k => k) ≤ G D := by
      rw [Finsupp.sum_fintype _ _ (by simp)]
      simp only [Finsupp.coe_equivFunOnFinite_symm, Fintype.sum_option, Option.elim_none, Option.elim_some]
      omega
    have := aeval_of_sum_lem hR E _ hw _ 1 hs (by simp)
    convert this using 1
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp)]
    simp [mono, Fintype.prod_option]
  have hneg : aux_sym_9536 (G (G D)) E.y (-x ^ N) := by
    have := aeval_of_sum_lem hR E _ hw (Finsupp.single none N) (-1) (by simp; omega) (by simp)
    convert this using 1
    simp [aeval_monomial]
  have aux_sym_9871 : E.AuxStruct302 (G (G D)) (mono x z N D) := by
    refine ⟨by have := hc.1; omega, ?_, hmono⟩
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun]
    have aux_sym_5406 : (D + 1) ^ Fintype.card ι ≤ (D + 2) ^ (D + 1) :=
      (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have : N * (D + 1) ^ Fintype.card ι ≤ (D + 2) ^ (D + 2) := by
      rw [show D + 2 = D + 1 + 1 by rfl, pow_succ']
      exact Nat.mul_le_mul (by omega) aux_sym_5406
    omega
  obtain ⟨a, ha, hsum⟩ := hS E (G (G D)) γ (Fin N × (ι → Fin (D + 1))) c (mono x z N D) (-x ^ N)
    (aux_sym_6756 (by omega) hc) aux_sym_9871 hneg hmem
  let a' : Fin N × (ι → Fin (D + 1)) → gen c := fun p => ⟨a p, (ha p).1⟩
  refine ⟨auxDef_3921 a', poly_lem_162 a', ?_, fun k => ⟨?_, fun s => ?_⟩, aeval_eval_eq_zero_of_alg_hom_lem a' z x hsum⟩
  · rw [poly_eq_lem_54]
    omega
  · refine (mvpoly_card_le_lem_18 a' k).trans (hm.trans ?_)
    have : D * D ≤ G D := le_trans (by nlinarith) (hsq.trans aux_sym_8433)
    omega
  · have hcst : ∀ e : ℤ, e.natAbs ≤ 1 → aux_sym_9536 (G (G (G D))) E.y (e : E.K) := fun e he => by
      simpa using aeval_of_sum_lem hR E (g := G (G D)) (fun t : Empty => t.elim) (fun t => t.elim) 0 e
        (by simp) he
    rcases aux_sym_453 a' k s with h | h | ⟨p, h⟩
    · rw [h]
      simpa using hcst 0 (by simp)
    · rw [h]
      simpa using hcst 1 (by simp)
    · rw [h]
      exact (ha p).2

theorem aux_lem_6178 : auxDef_14075 := by
  intro G G' hL h_step_38491 hR aux_sym_9857 hS hN E g γ ι _ _ c z x hc hz hx hxi
  obtain ⟨W, h_step_52881, h_step_2295, h_step_16388, h_step_10076⟩ := mvpoly_poly_eq_zero_lem_19 hL.1 h_step_38491 hR aux_sym_9857 hS hN E g γ ι c z x hc hz hx hxi
  have hle : G (G (G (G (G (G g))))) ≤ G' g := by
    refine le_trans ?_ (hL.2 g)
    have aux_sym_8526 : id ≤ G := fun b => (Nat.le_succ b).trans (aux_le_lem_4787 hL.1 b)
    exact Function.monotone_iterate_of_id_le aux_sym_8526 (show 6 ≤ 99 by norm_num) g
  exact ⟨W, h_step_52881, h_step_2295.trans hle, fun k => ⟨(h_step_16388 k).1.trans hle, fun a => aux_sym_10705 hle ((h_step_16388 k).2 a)⟩, h_step_10076⟩

end aux_sym_5167.V.aux_sym_7037.AuxNs32
