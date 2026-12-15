module

public import Proofs.ArtinGalois.EffectiveFormArtinGaloisNs758

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.PolynomialRingsNs10
open MvPolynomial

private lemma artin_galois_le_lem_1652 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : b + 1 ≤ G b := by
  have h1 : b + 1 ≤ (b + 2) ^ (b + 2) :=
    calc b + 1 ≤ b + 2 := by omega
      _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
  exact h1.trans (hG.2 b)

private lemma witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) :
    Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private lemma artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, h0, hb, he⟩ := hx
  exact ⟨H, h0, witt_subspace_prop_of_mvpoly_poly_lem_190 h hb, he⟩

private lemma artin_galois_prop_lem_1888 {E : ArtinGaloisNs758} {g g' : ℕ} {ι : Type} [Fintype ι] {w : ι → E.K} (h : g ≤ g')
    (hw : E.ConvexMeasureNs1988 g w) : E.ConvexMeasureNs1988 g' w :=
  ⟨hw.1.trans h, hw.2.1.trans h, fun l => artin_galois_prop_lem_3028 h (hw.2.2 l)⟩

private lemma supp_le_lem_28 {ι : Type} (s : ι →₀ ℕ) (i : ι) : s i ≤ s.sum fun _ e => e := by
  classical
  by_cases h : i ∈ s.support
  · exact Finset.single_le_sum (f := fun j => s j) (fun _ _ => Nat.zero_le _) h
  · rw [Finsupp.notMem_support_iff.1 h]
    exact Nat.zero_le _

private lemma polynomial_rings_prop_lem_1102 {σ : Type} (s : σ →₀ ℕ) (e : ℤ) (g : ℕ) (hs : (s.sum fun _ k => k) ≤ g)
    (he : e.natAbs ≤ 1) : Bounded2 g (monomial s e) := by
  classical
  refine ⟨(totalDegree_monomial_le s e).trans hs, ?_⟩
  calc ∑ a ∈ (monomial s e).support, ((monomial s e).coeff a).natAbs
      ≤ ∑ a ∈ ({s} : Finset (σ →₀ ℕ)), ((monomial s e).coeff a).natAbs :=
        Finset.sum_le_sum_of_subset support_monomial_subset
    _ = e.natAbs := by simp
    _ ≤ 2 ^ g := he.trans Nat.one_le_two_pow

private lemma artin_galois_prop_lem_2056 {G : ℕ → ℕ} (hR : WittSubspaceNs60 G) (E : ArtinGaloisNs758) {g : ℕ} {κ : Type} (w : κ → E.K)
    (hw : ∀ l, AlgOfSize g E.y (w l)) (s : κ →₀ ℕ) (e : ℤ) (hs : (s.sum fun _ k => k) ≤ g)
    (he : e.natAbs ≤ 1) : AlgOfSize (G g) E.y (aeval w (monomial s e)) := by
  refine (hR E g κ).1 w _ hw ⟨monomial s e, 1, polynomial_rings_prop_lem_1102 s e g hs he, ?_, by simp, by simp⟩
  simpa using polynomial_rings_prop_lem_1102 (0 : κ →₀ ℕ) 1 g (by simp) (by simp)

private lemma mvpoly_poly_tot_deg_le_lem_52 {σ τ R : Type} [CommRing R] (F : σ → MvPolynomial τ R)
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

private lemma tot_deg_le_of_mvpoly_poly_lem_354 {σ R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (P : MvPolynomial σ R) : (map f P).totalDegree ≤ P.totalDegree := by
  classical
  exact Finset.sup_mono (support_map_subset f P)

private lemma artin_galois_prop_lem_370 {A K : Type} [Field A] [Field K] [Algebra A K] {ι κ : Type} (z : ι → K)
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

private lemma mvpoly_poly_tot_deg_ne_zero_lem_30 {K : Type} [Field K] [CharZero K] {γ κ : Type} (A : IntermediateField ℚ K) (c : γ → K)
    (h_step_hyp_61688 : ∀ i, c i ∈ A) (v : κ → K) (P : MvPolynomial (γ ⊕ κ) ℤ) (he : aeval (Sum.elim c v) P = 0) (i0 : κ)
    (hd : aeval (Sum.elim c v) (pderiv (.inr i0) P) ≠ 0) :
    ∃ Q : MvPolynomial κ A, Q ≠ 0 ∧ Q.totalDegree ≤ P.totalDegree ∧ aeval v Q = 0 := by
  classical
  let F : γ ⊕ κ → MvPolynomial κ A := Sum.elim (fun i => C ⟨c i, h_step_hyp_61688 i⟩) X
  let φ : MvPolynomial (γ ⊕ κ) ℤ → MvPolynomial κ A := fun R => bind₁ F (map (algebraMap ℤ A) R)
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ R, aeval v (φ R) = aeval (Sum.elim c v) R := by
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
  refine ⟨φ P, fun h0 => hd ?_, ?_, by rw [matrix_linear_eq_of_mvpoly_poly_lem_12, he]⟩
  · rw [← matrix_linear_eq_of_mvpoly_poly_lem_12, ← hpd, h0, map_zero, map_zero]
  · refine (mvpoly_poly_tot_deg_le_lem_52 F ?_ _).trans (tot_deg_le_of_mvpoly_poly_lem_354 _ _)
    rintro (i | i)
    · simp [F]
    · simp [F]

private def polynomialRingsDef_1234 {ι : Type} [Fintype ι] {D : ℕ} (β : ι → Fin (D + 1)) : ι →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (β i : ℕ)

private lemma mvpoly_poly_inj_eq_lem_8 {ι : Type} [Fintype ι] {D : ℕ} : Function.Injective (polynomialRingsDef_1234 (ι := ι) (D := D)) := by
  intro β β' h
  funext i
  exact Fin.ext (by simpa [polynomialRingsDef_1234] using DFunLike.congr_fun h i)

private def mono {K : Type} [CommRing K] {ι : Type} [Fintype ι] (x : K) (z : ι → K) (N D : ℕ) :
    Fin N × (ι → Fin (D + 1)) → K :=
  fun p => x ^ (p.1 : ℕ) * ∏ i, z i ^ (p.2 i : ℕ)

private lemma matrix_linear_mem_of_nat_deg_lem {A K : Type} [Field A] [Field K] [Algebra A K] {ι : Type} [Fintype ι]
    (z : ι → K) (x : K) (N D : ℕ) (q : MvPolynomial ι A) (hq : q.totalDegree ≤ D) (j : Fin N) :
    aeval z q * x ^ (j : ℕ) ∈ Submodule.span A (Set.range (mono x z N D)) := by
  classical
  rw [q.as_sum, map_sum, Finset.sum_mul]
  refine Submodule.sum_mem _ fun s hs => ?_
  have hsi : ∀ i, s i < D + 1 := fun i => Nat.lt_succ_of_le ((supp_le_lem_28 s i).trans ((le_totalDegree hs).trans hq))
  have : aeval z (monomial s (q.coeff s)) * x ^ (j : ℕ) =
      q.coeff s • mono x z N D (j, fun i => ⟨s i, hsi i⟩) := by
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Algebra.smul_def, mono]
    ring
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)


private lemma submodule_nat_deg_mem_of_mvpoly_poly_lem_2 {A K : Type} [Field A] [Field K] [Algebra A K] {ι : Type} [Fintype ι] {r : ℕ}
    (z : ι → K) (ℓ : Fin r → ι → ℤ) (x : K) (D : ℕ) (W : Polynomial (MvPolynomial (Fin r) A))
    (h_step_hyp_59764 : W.Monic) (h_cont_hyp_88 : ∀ k, (W.coeff k).totalDegree ≤ D)
    (h_eq_hyp_1750 : W.eval₂ (aeval fun k => ∑ i, (ℓ k i : K) * z i).toRingHom x = 0) :
    -x ^ W.natDegree ∈ Submodule.span A (Set.range (mono x z W.natDegree D)) := by
  classical
  let L : Fin r → MvPolynomial ι A := fun k => ∑ i, C (ℓ k i : A) * X i
  have hL : ∀ k, (L k).totalDegree ≤ 1 := fun k =>
    (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => (totalDegree_mul _ _).trans (le_of_eq (by rw [totalDegree_C, totalDegree_X, zero_add])))
  have h_step_hyp_58444 : (fun k => aeval z (L k)) = fun k => ∑ i, (ℓ k i : K) * z i := by
    funext k
    simp [L]
  have h2 : ∑ i ∈ Finset.range W.natDegree, aeval (fun k => ∑ i, (ℓ k i : K) * z i) (W.coeff i) * x ^ i +
      x ^ W.natDegree = 0 := by
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, h_step_hyp_59764.coeff_natDegree] at h_eq_hyp_1750
    simpa using h_eq_hyp_1750
  have hsum : -x ^ W.natDegree = ∑ j : Fin W.natDegree, aeval z (bind₁ L (W.coeff j)) * x ^ (j : ℕ) := by
    rw [← Finset.sum_range (fun j => aeval z (bind₁ L (W.coeff j)) * x ^ j)]
    simp only [aeval_bind₁, h_step_hyp_58444]
    linear_combination (-1 : K) * h2
  rw [hsum]
  exact Submodule.sum_mem _ fun j _ =>
    matrix_linear_mem_of_nat_deg_lem z x _ D _ ((mvpoly_poly_tot_deg_le_lem_52 L hL _).trans (h_cont_hyp_88 j)) j

section Relation
variable {A : Type} [Field A] {ι : Type} [Fintype ι] [DecidableEq ι] {N D : ℕ} (a : Fin N × (ι → Fin (D + 1)) → A)

private def mvpolyPolySuppDef_20 (j : Fin N) : MvPolynomial ι A :=
  ∑ β, monomial (polynomialRingsDef_1234 β) (a (j, β))

private def polyPolyDef_2 : Polynomial (MvPolynomial ι A) :=
  Polynomial.X ^ N + ∑ j : Fin N, Polynomial.C (mvpolyPolySuppDef_20 a j) * Polynomial.X ^ (j : ℕ)

private lemma poly_deg_nat_deg_eq_lem : (polyPolyDef_2 a).Monic :=
  Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)

private lemma poly_coeff_deg_lt_lem_2 : (polyPolyDef_2 a).natDegree = N := by
  rw [polyPolyDef_2, Polynomial.natDegree_add_eq_left_of_degree_lt, Polynomial.natDegree_X_pow]
  rw [Polynomial.degree_X_pow]
  exact Polynomial.degree_sum_fin_lt _

private lemma artin_galois_lt_of_coeff_lem_2 (k : ℕ) :
    (polyPolyDef_2 a).coeff k = if h : k < N then mvpolyPolySuppDef_20 a ⟨k, h⟩ else if k = N then 1 else 0 := by
  simp only [polyPolyDef_2, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul_X_pow]
  by_cases h1 : k < N
  · have hk : k ≠ N := by omega
    simp only [h1, hk, ↓reduceDIte, ↓reduceIte, zero_add]
    rw [Fintype.sum_eq_single ⟨k, h1⟩ fun j hj => ?_]
    · simp
    · simp only [ite_eq_right_iff]
      intro h
      exact absurd (Fin.ext h.symm) hj
  · have hz : ∀ j : Fin N, (if k = (j : ℕ) then mvpolyPolySuppDef_20 a j else 0) = 0 := fun j => by
      have := j.isLt
      simp only [ite_eq_right_iff]
      intro h
      omega
    simp only [h1, ↓reduceDIte, hz, Finset.sum_const_zero, add_zero]

private lemma card_tot_deg_sum_le_lem (j : Fin N) : (mvpolyPolySuppDef_20 a j).totalDegree ≤ Fintype.card ι * D := by
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun β _ => (totalDegree_monomial_le _ _).trans ?_)
  rw [Finsupp.sum_fintype _ _ (by simp)]
  calc ∑ i, id (polynomialRingsDef_1234 β i) = ∑ i, (β i : ℕ) := by simp [polynomialRingsDef_1234]
    _ ≤ ∑ _i : ι, D := Finset.sum_le_sum fun i _ => Nat.lt_succ_iff.mp (β i).isLt
    _ = Fintype.card ι * D := by simp

private lemma coeff_exists_lem_88 (j : Fin N) (s : ι →₀ ℕ) :
    (mvpolyPolySuppDef_20 a j).coeff s = 0 ∨ ∃ p, (mvpolyPolySuppDef_20 a j).coeff s = a p := by
  classical
  simp only [mvpolyPolySuppDef_20, coeff_sum, coeff_monomial]
  by_cases h : ∃ β : ι → Fin (D + 1), polynomialRingsDef_1234 β = s
  · obtain ⟨β, rfl⟩ := h
    refine Or.inr ⟨(j, β), ?_⟩
    rw [Fintype.sum_eq_single β fun β' hβ' => ?_]
    · simp
    · simp only [ite_eq_right_iff]
      intro h
      exact absurd (mvpoly_poly_inj_eq_lem_8 h) hβ'
  · refine Or.inl (Finset.sum_eq_zero fun β _ => ?_)
    simp only [ite_eq_right_iff]
    intro h'
    exact absurd ⟨β, h'⟩ h

private lemma coeff_exists_lem_4 (k : ℕ) (s : ι →₀ ℕ) :
    ((polyPolyDef_2 a).coeff k).coeff s = 0 ∨ ((polyPolyDef_2 a).coeff k).coeff s = 1 ∨
      ∃ p, ((polyPolyDef_2 a).coeff k).coeff s = a p := by
  classical
  rw [artin_galois_lt_of_coeff_lem_2]
  split_ifs with h1 h2
  · rcases coeff_exists_lem_88 a _ s with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  · rw [coeff_one]
    split_ifs
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
  · exact Or.inl (by simp)

private lemma card_coeff_tot_deg_le_lem (k : ℕ) :
    ((polyPolyDef_2 a).coeff k).totalDegree ≤ Fintype.card ι * D := by
  rw [artin_galois_lt_of_coeff_lem_2]
  split_ifs
  · exact card_tot_deg_sum_le_lem a _
  · simp
  · simp

private lemma artin_galois_eq_zero_of_sum_lem_24 {K : Type} [Field K] [Algebra A K] (z : ι → K) (x : K)
    (h : -x ^ N = ∑ p, algebraMap A K (a p) * mono x z N D p) :
    (polyPolyDef_2 a).eval₂ (aeval z).toRingHom x = 0 := by
  have hc : ∀ j, aeval z (mvpolyPolySuppDef_20 a j) = ∑ β, algebraMap A K (a (j, β)) * ∏ i, z i ^ (β i : ℕ) := by
    intro j
    simp [mvpolyPolySuppDef_20, aeval_monomial, polynomialRingsDef_1234, Finsupp.prod_fintype]
  have hs : ∑ j : Fin N, aeval z (mvpolyPolySuppDef_20 a j) * x ^ (j : ℕ) = -x ^ N := by
    rw [h, Fintype.sum_prod_type]
    simp only [hc, Finset.sum_mul, mono]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [polyPolyDef_2, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum,
    Polynomial.eval₂_mul, Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [hs]
  ring

end Relation

private theorem mvpoly_poly_coeff_le_lem_106 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (h_step_hyp_43588 : MvpolyPolyCoeffStruct20) (hR : WittSubspaceNs60 G)
    (prop_fld_2140 : ArtinGaloisNs148 G) (hS : Span G) (hN : PolynomialRingsNs292 G) (E : ArtinGaloisNs758) (g : ℕ) (γ ι : Type) [Fintype γ]
    [Fintype ι] (c : γ → E.K) (z : ι → E.K) (x : E.K) (hc : E.ConvexMeasureNs1988 g c) (hz : E.ConvexMeasureNs1988 g z)
    (hx : AlgOfSize g E.y x) (hxi : IsIntegral (Algebra.adjoin (gen c) (Set.range z)) x) :
    ∃ W : Polynomial (MvPolynomial ι (gen c)), W.Monic ∧ W.natDegree ≤ G (G (G (G (G (G g))))) ∧
      (∀ k, (W.coeff k).totalDegree ≤ G (G (G (G (G (G g))))) ∧
        ∀ a, AlgOfSize (G (G (G (G (G (G g)))))) E.y ((W.coeff k).coeff a : E.K)) ∧
      W.eval₂ (aeval z).toRingHom x = 0 := by
  classical
  have coreArithmeticDef_2274 := artin_galois_le_lem_1652 hG
  obtain ⟨r, ℓ, hu, hind, hint⟩ := hN E g γ ι c z hc hz
  have hxu := artin_galois_prop_lem_370 z _ x hint hxi
  have h1 := coreArithmeticDef_2274 g
  have h2 := coreArithmeticDef_2274 (G g)
  have h3 := coreArithmeticDef_2274 (G (G g))
  have hw1 : E.ConvexMeasureNs1988 (G (G g)) (fun o : Option (Fin r) => o.elim x fun k => ∑ i, (ℓ k i : E.K) * z i) := by
    refine ⟨by have := hc.1; omega, ?_, ?_⟩
    · have := hu.2.1
      simp only [Fintype.card_option, Fintype.card_fin] at this ⊢
      omega
    · rintro (_ | k)
      · exact artin_galois_prop_lem_3028 (by omega) hx
      · exact artin_galois_prop_lem_3028 (by omega) (hu.2.2 k)
  have h_lin_indep_not_hyp : ¬ AlgebraicIndependent (gen c)
      (fun o : Option (Fin r) => o.elim x fun k => ∑ i, (ℓ k i : E.K) * z i) :=
    fun h => (AlgebraicIndependent.option_iff.1 h).2 hxu.isAlgebraic
  obtain ⟨P, hPb, hPe, i0, h_eq_hyp_4996⟩ :=
    prop_fld_2140 E (G (G g)) γ (Option (Fin r)) c _ (artin_galois_prop_lem_1888 (by omega) hc) hw1 h_lin_indep_not_hyp
  obtain ⟨Q, h_ne_zero_hyp_604, h_step_hyp_19510, hQe⟩ := mvpoly_poly_tot_deg_ne_zero_lem_30 (gen c) c
    (fun i => IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩) _ P hPe i0 h_eq_hyp_4996
  obtain ⟨W, h_step_hyp_59764, h_mem_hyp_204, h_cont_hyp_88, h_eq_hyp_1750⟩ :=
    h_step_hyp_43588 (gen c) E.K (Fin r) _ x (G (G (G g))) Q hind hxu h_ne_zero_hyp_604 (h_step_hyp_19510.trans hPb.1) hQe
  have hmem := submodule_nat_deg_mem_of_mvpoly_poly_lem_2 z ℓ x _ W h_step_hyp_59764 h_cont_hyp_88 h_eq_hyp_1750
  set D := G (G (G g))
  set N := W.natDegree
  have h_mem_hyp_16 : g ≤ D := by omega
  have hcard := hz.2.1
  have h4 := coreArithmeticDef_2274 D
  have h5 := coreArithmeticDef_2274 (G D)
  have core_arithmetic_eq_lem_23628 := coreArithmeticDef_2274 (G (G D))
  have val_fld_5152 : (D + 2) ^ (D + 2) ≤ G D := hG.2 D
  have hsq : (D + 2) * (D + 2) ≤ (D + 2) ^ (D + 2) := by
    rw [← pow_two]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hm : Fintype.card ι * D ≤ D * D := Nat.mul_le_mul_right _ (by omega)
  have h_eq_hyp_594 : D + D * D ≤ (D + 2) * (D + 2) := by nlinarith
  have IsPolyCoeffNatDegLePred6 : N + Fintype.card ι * D ≤ G D :=
    calc N + Fintype.card ι * D ≤ D + D * D := Nat.add_le_add h_mem_hyp_204 hm
      _ ≤ (D + 2) * (D + 2) := h_eq_hyp_594
      _ ≤ (D + 2) ^ (D + 2) := hsq
      _ ≤ G D := val_fld_5152
  have hw : ∀ l, AlgOfSize (G D) E.y ((fun o : Option ι => o.elim x z) l) := by
    rintro (_ | i)
    · exact artin_galois_prop_lem_3028 (by omega) hx
    · exact artin_galois_prop_lem_3028 (by omega) (hz.2.2 i)
  have hmono : ∀ p, AlgOfSize (G (G D)) E.y (mono x z N D p) := by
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
    have := artin_galois_prop_lem_2056 hR E _ hw _ 1 hs (by simp)
    convert this using 1
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp)]
    simp [mono, Fintype.prod_option]
  have hneg : AlgOfSize (G (G D)) E.y (-x ^ N) := by
    have := artin_galois_prop_lem_2056 hR E _ hw (Finsupp.single none N) (-1) (by simp; omega) (by simp)
    convert this using 1
    simp [aeval_monomial]
  have sumDef_588 : E.ConvexMeasureNs1988 (G (G D)) (mono x z N D) := by
    refine ⟨by have := hc.1; omega, ?_, hmono⟩
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun]
    have deriv_coeff_nat_deg_le_lem_6 : (D + 1) ^ Fintype.card ι ≤ (D + 2) ^ (D + 1) :=
      (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have : N * (D + 1) ^ Fintype.card ι ≤ (D + 2) ^ (D + 2) := by
      rw [show D + 2 = D + 1 + 1 by rfl, pow_succ']
      exact Nat.mul_le_mul (by omega) deriv_coeff_nat_deg_le_lem_6
    omega
  obtain ⟨a, ha, hsum⟩ := hS E (G (G D)) γ (Fin N × (ι → Fin (D + 1))) c (mono x z N D) (-x ^ N)
    (artin_galois_prop_lem_1888 (by omega) hc) sumDef_588 hneg hmem
  let a' : Fin N × (ι → Fin (D + 1)) → gen c := fun p => ⟨a p, (ha p).1⟩
  refine ⟨polyPolyDef_2 a', poly_deg_nat_deg_eq_lem a', ?_, fun k => ⟨?_, fun s => ?_⟩, artin_galois_eq_zero_of_sum_lem_24 a' z x hsum⟩
  · rw [poly_coeff_deg_lt_lem_2]
    omega
  · refine (card_coeff_tot_deg_le_lem a' k).trans (hm.trans ?_)
    have : D * D ≤ G D := le_trans (by nlinarith) (hsq.trans val_fld_5152)
    omega
  · have hcst : ∀ e : ℤ, e.natAbs ≤ 1 → AlgOfSize (G (G (G D))) E.y (e : E.K) := fun e he => by
      simpa using artin_galois_prop_lem_2056 hR E (g := G (G D)) (fun t : Empty => t.elim) (fun t => t.elim) 0 e
        (by simp) he
    rcases coeff_exists_lem_4 a' k s with h | h | ⟨p, h⟩
    · rw [h]
      simpa using hcst 0 (by simp)
    · rw [h]
      simpa using hcst 1 (by simp)
    · rw [h]
      exact (ha p).2

theorem artin_galois_eq_lem_1926 : IsArtinGaloisEqPred2224 := by
  intro G G' hL h_step_hyp_43588 hR prop_fld_2140 hS hN E g γ ι _ _ c z x hc hz hx hxi
  obtain ⟨W, h_step_hyp_59764, h_mem_hyp_204, h_cont_hyp_88, h_eq_hyp_1750⟩ := mvpoly_poly_coeff_le_lem_106 hL.1 h_step_hyp_43588 hR prop_fld_2140 hS hN E g γ ι c z x hc hz hx hxi
  have hle : G (G (G (G (G (G g))))) ≤ G' g := by
    refine le_trans ?_ (hL.2 g)
    have coreArithmeticDef_2274 : id ≤ G := fun b => (Nat.le_succ b).trans (artin_galois_le_lem_1652 hL.1 b)
    exact Function.monotone_iterate_of_id_le coreArithmeticDef_2274 (show 6 ≤ 99 by norm_num) g
  exact ⟨W, h_step_hyp_59764, h_mem_hyp_204.trans hle, fun k => ⟨(h_cont_hyp_88 k).1.trans hle, fun a => artin_galois_prop_lem_3028 hle ((h_cont_hyp_88 k).2 a)⟩, h_eq_hyp_1750⟩

end Arithmetic2.V.EffectiveForm.PolynomialRingsNs10
