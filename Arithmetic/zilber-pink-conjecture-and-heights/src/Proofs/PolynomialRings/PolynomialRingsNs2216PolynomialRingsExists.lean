import Proofs.MatrixLinear.QMatrixLinearNs1998
import Proofs.PolynomialRings.MatrixLinearNs1644MatrixLinearLe
import Proofs.CoreArithmetic.ArtinGaloisNs2270MatrixLinearLe
import Proofs.CoreArithmetic.CoreArithmeticNs186PolyIdealPrime
import Proofs.PolynomialRings.PolynomialRingsNs274PolynomialRingsLe

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.Q.PolynomialRingsNs2216
open MvPolynomial PureShimuraBounds PureShimuraBounds.MatrixLinearNs1644
variable {κ : Type} [Fintype κ] {R : ℕ} {η : ℂ}
attribute [local irreducible] PureShimuraBounds.A

theorem polynomial_rings_exists_lem_10 (h : WittSubspaceNs1056 R η) : PolynomialRingsNs410 R η := by
  obtain ⟨P, p0, ⟨d, s⟩, e⟩ := h
  have u : ∀ m : Unit →₀ ℕ, Finsupp.single () (m ()) = m := fun m => Finsupp.ext fun _ => Finsupp.single_eq_same
  have c : ∀ i, (∑ m ∈ P.support, Polynomial.monomial (m ()) (P.coeff m)).coeff i = P.coeff (Finsupp.single () i) := fun i => by
    refine (map_sum (Polynomial.lcoeff ℤ i) _ _).trans ((Finset.sum_eq_single (Finsupp.single () i) (fun m _ n => ?_) fun n => ?_).trans ?_)
    · rw [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, if_neg]
      rintro rfl
      exact n (u m).symm
    · rw [notMem_support_iff.1 n, map_zero, map_zero]
    · simp
  refine ⟨∑ m ∈ P.support, Polynomial.monomial (m ()) (P.coeff m), fun z => p0 (MvPolynomial.ext _ _ fun m => ?_),
    Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i l => (c i).trans (by_contra fun n => ?_), fun i => (c i).symm ▸ s _, ?_⟩
  · have := c (m ())
    rw [z, u] at this
    simpa using this.symm
  · have := PolynomialRingsNs274.card_supp_le_of_tot_deg_lem_4 d (mem_support_iff.2 n) ()
    rw [Finsupp.single_eq_same] at this
    omega
  · rw [aeval_def, eval₂_eq'] at e
    simpa using e
theorem det_deriv_eq_zero_lem {x x' : κ → ℂ} {P : MvPolynomial κ ℂ} (l : 1 ≤ R) (e : Eqv artinGaloisDef_1422 R () x () x') (h : PolynomialRingsNs8 R P) : eval x P = 0 ↔ eval x' P = 0 := by
  have k : ∀ x : κ → ℂ, ev x (rename (fun i => (i, ())) P : MvPolynomial (κ × Unit) ℂ) = eval x P := fun x => eval_rename _ _ _
  have := e _ 0 (coeff_tot_deg_eq_of_mvpoly_poly_lem_12 (f := fun i => (i, ())) l (fun _ _ => congrArg Prod.fst) h) ⟨Nat.zero_le _, fun _ => PolynomialRingsNs274.polynomial_rings_le_lem_102 l⟩
  rwa [k, k, ev, ev, map_zero, map_zero] at this
theorem IsZmodZmodExistsPred (b : ContainsSpecialLinear R) (c : Fintype.card κ ≤ R) (a : PolynomialRingsNs410 R η) {P : MvPolynomial (Option κ) ℤ} (h : MatrixLinearNs466 R P) :
    ∃ Q, PolynomialRingsNs8 (A 2 R) Q ∧ ∀ x, eval x Q = aeval (fun o => o.elim η x) P := by
  refine ⟨bind₁ (fun o => o.elim (C η) X) (map (algebraMap ℤ ℂ) P), mvpoly_poly_inj_le_lem (PolynomialRingsNs274.polynomial_rings_prop_of_mvpoly_poly_lem_34 (R := A (0 + 1) R) (ArtinGaloisNs2270.IsIdealAbsExistsPred c)
    (Fintype.card_option.trans_le (ArtinGaloisNs2270.ad b (ArtinGaloisNs2270.IsIdealAbsExistsPred c) (ArtinGaloisNs2270.IsAbelianHeightsLePred24 b (by decide)))) (ArtinGaloisNs2270.IsAbelianHeightsLePred24 b (by decide)) (fun o => ?_)
    ⟨(Finset.sup_mono (support_map_subset _ _)).trans (ArtinGaloisNs2270.IsIdealAbsExistsPred h.1), fun m => ?_⟩) ((PolynomialRingsNs274.mvpoly_poly_le_lem_174 (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 b)).trans ArtinGaloisNs2270.core_arithmetic_le_lem_2860.le), fun x => ?_⟩
  · cases o
    exacts [PolynomialRingsNs274.mvpoly_poly_le_lem_318 (matrix_linear_le_lem_554 a (ArtinGaloisNs2270.IsIdealAbsExistsPred le_rfl)), mvpoly_poly_eq_lem_2430 (ArtinGaloisNs2270.IsAbelianHeightsLePred24 b (by decide)) _]
  · rw [coeff_map]
    exact matrix_linear_le_lem_554 (PolynomialRingsNs274.polynomial_rings_le_of_abs_lem_8 (h.2 m) (le_trans (by decide) b)) (ArtinGaloisNs2270.IsIdealAbsExistsPred le_rfl)
  · exact (aeval_bind₁ x _ _).trans ((aeval_map_algebraMap ℂ _ _).trans (congrArg (aeval · P) (funext fun o => by cases o <;> simp)))
theorem snd {S : (κ → ℂ) → Prop} (l : 1 ≤ R) (d : IsArtinGaloisEqPred1512 R S) : IsArtinGaloisEqPred1512 R fun w : Unit × (κ → ℂ) => S w.2 :=
  fun _ w _ w' u => d () _ () _ fun P Q a b => by
    let e : κ × Unit → Empty ⊕ κ × Unit := .inr
    have v : ∀ (w : Unit × (κ → ℂ)) P, ev (K := ℂ) w (rename e P) = ev (K := ℂ) w.2 P := fun w P => eval_rename e _ P
    rw [← v, ← v, ← v, ← v]
    exact u _ _ (coeff_tot_deg_eq_of_mvpoly_poly_lem_12 l Sum.inr_injective a) (coeff_tot_deg_eq_of_mvpoly_poly_lem_12 l Sum.inr_injective b)

theorem submoduleDef_248 : IsDiffExistsPred4 := fun κ _ R b c => ⟨fun η 𝓔 a h _ x _ x' e u P p s s0 => by
  obtain ⟨Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := IsZmodZmodExistsPred b c (polynomial_rings_exists_lem_10 a) (h P p)
  have l : 1 ≤ A 9 R := ArtinGaloisNs2270.IsAbelianHeightsLePred24 b (by decide)
  replace witt_subspace_eq_lem_336 : PolynomialRingsNs8 (A 9 R) Q := mvpoly_poly_inj_le_lem witt_subspace_eq_lem_336 (ArtinGaloisNs2270.core_arithmetic_le_lem_5182 (by decide))
  refine (core_arithmetic_exists_lem_182 _).symm.trans ((poly_eq_lem_2 Q x').2 (fun n k => (det_deriv_eq_zero_lem l e ⟨(homogeneousComponent_isHomogeneous n Q).totalDegree_le.trans
    (k.trans witt_subspace_eq_lem_336.1), fun m => ?_⟩).1 ((poly_eq_lem_2 Q x).1 (fun s s0 => (core_arithmetic_exists_lem_182 _).trans (u P p s s0)) n k)) s s0)
  rw [coeff_homogeneousComponent]
  split_ifs
  exacts [witt_subspace_eq_lem_336.2 m, PolynomialRingsNs274.polynomial_rings_le_lem_102 l], fun S d => by
  have id := ((K.CoreArithmeticNs186.polyIdealPrimeDef Unit κ R _ () b (Nat.zero_le _) c (snd (le_trans (by decide) b) d)).2 _ (Or.inl rfl)).2 (·.elim)
  obtain ⟨-, -, ζ, a1, -, -, a3, -⟩ := K.CoreArithmeticNs186.polynomialRingsDef_528 (A 9 R) {z | PolynomialRingsNs410 (A 9 R) z} (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 b) fun _ h => h
  have e : A 1 (A 9 R) ≤ A 10 R := ArtinGaloisNs2270.core_arithmetic_le_lem_2860.le
  choose H h1 h2 using fun g : {f ∈ vanishingIdeal ℂ {x | S x} | PolynomialRingsNs8 (A 9 R) f} => combinatoricsGraphDef_88 K.CoreArithmeticNs186.norm_le_lem_130 a3 (R := A 20 R)
    (ArtinGaloisNs2270.up (ArtinGaloisNs2270.ad b e (ArtinGaloisNs2270.core_arithmetic_le_lem_5182 (by decide)))) (ArtinGaloisNs2270.up (ArtinGaloisNs2270.core_arithmetic_le_lem_90 b (ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 b e) (ArtinGaloisNs2270.up e))) g.2.2
  refine ⟨ζ, artin_galois_eq_zero_lem_728 (matrix_linear_le_lem_554 a1 (ArtinGaloisNs2270.up e)), Set.range H, Set.forall_mem_range.2 h1, fun x => ?_⟩
  simp only [Set.forall_mem_range, h2]
  exact ⟨fun h f z => (id.le.trans (Ideal.span_le.2 fun g m => h ⟨g, m⟩) : _ ≤ RingHom.ker (eval x)) z, fun h g => h g g.2.1⟩⟩
end MixedShimuraBounds.Q.PolynomialRingsNs2216
