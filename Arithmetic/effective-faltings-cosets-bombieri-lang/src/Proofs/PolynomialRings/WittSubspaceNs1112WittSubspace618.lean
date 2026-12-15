module
public import Proofs.ArtinGalois.LogCotangentMvpolyPolyMvpoly

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.WittSubspaceNs1112
open MvPolynomial Arithmetic2.V.EffectiveForm GeneratedCotangent

variable {r : ℕ}

private def wittSubspaceDef_618 : Option (Fin (r + 1)) → ℕ := fun v => v.elim 0 fun _ => 1

private theorem deg_le_lem_10 (d : Option (Fin (r + 1)) →₀ ℕ) :
    Finsupp.weight wittSubspaceDef_618 d ≤ d.degree := by
  rw [Finsupp.degree_eq_weight_one, Finsupp.weight_apply, Finsupp.weight_apply]
  unfold Finsupp.sum
  refine Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ ?_
  rcases i with _ | i <;> simp [wittSubspaceDef_618]

private def IsPolynomialRingsLePred158 (o : Fin (r + 1)) (N : ℕ) (d : Option (Fin (r + 1)) →₀ ℕ) : Option (Fin (r + 1)) →₀ ℕ :=
  d + Finsupp.single (some o) (N - Finsupp.weight wittSubspaceDef_618 d)

private theorem polynomial_rings_eq_lem_2662 (o : Fin (r + 1)) {N : ℕ} {d : Option (Fin (r + 1)) →₀ ℕ}
    (hd : Finsupp.weight wittSubspaceDef_618 d ≤ N) : Finsupp.weight wittSubspaceDef_618 (IsPolynomialRingsLePred158 o N d) = N := by
  rw [IsPolynomialRingsLePred158, map_add, Finsupp.weight_apply (f := Finsupp.single _ _), Finsupp.sum_single_index (by simp)]
  simp only [wittSubspaceDef_618, Option.elim, smul_eq_mul, mul_one]
  omega

private def mvpolyPolySuppDef_58 (o : Fin (r + 1)) (h : MvPolynomial (Option (Fin (r + 1))) ℤ) :
    MvPolynomial (Option (Fin (r + 1))) ℤ :=
  ∑ d ∈ h.support, monomial (IsPolynomialRingsLePred158 o h.totalDegree d) (h.coeff d)

private theorem supp_tot_deg_exists_of_mvpoly_poly_lem (o : Fin (r + 1)) (h : MvPolynomial (Option (Fin (r + 1))) ℤ)
    {e : Option (Fin (r + 1)) →₀ ℕ} (he : e ∈ (mvpolyPolySuppDef_58 o h).support) :
    ∃ d ∈ h.support, IsPolynomialRingsLePred158 o h.totalDegree d = e := by
  classical
  obtain ⟨d, hd, h2⟩ := Finset.mem_biUnion.1 (support_sum he)
  exact ⟨d, hd, (Finset.mem_singleton.1 (support_monomial_subset h2)).symm⟩

private theorem tot_deg_le_of_mvpoly_poly_lem_128 (o : Fin (r + 1)) (h : MvPolynomial (Option (Fin (r + 1))) ℤ) :
    (mvpolyPolySuppDef_58 o h).totalDegree ≤ 2 * h.totalDegree := by
  refine (totalDegree_finsetSum _ _).trans
    (Finset.sup_le fun d hd => (totalDegree_monomial_le _ _).trans ?_)
  change Finsupp.degree (IsPolynomialRingsLePred158 o h.totalDegree d) ≤ _
  have h1 : Finsupp.degree d ≤ h.totalDegree := le_totalDegree hd
  have h2 := deg_le_lem_10 d
  rw [IsPolynomialRingsLePred158, map_add, Finsupp.degree_single]
  omega

private theorem supp_coeff_le_of_mvpoly_poly_lem_36 (o : Fin (r + 1)) (h : MvPolynomial (Option (Fin (r + 1))) ℤ) :
    ∑ e ∈ (mvpolyPolySuppDef_58 o h).support, ((mvpolyPolySuppDef_58 o h).coeff e).natAbs ≤
      ∑ d ∈ h.support, (h.coeff d).natAbs := by
  classical
  calc _ ≤ ∑ e ∈ (mvpolyPolySuppDef_58 o h).support, ∑ d ∈ h.support,
        (if IsPolynomialRingsLePred158 o h.totalDegree d = e then (h.coeff d).natAbs else 0) := by
        refine Finset.sum_le_sum fun e _ => ?_
        rw [mvpolyPolySuppDef_58, coeff_sum]
        refine (Int.natAbs_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun d _ => ?_))
        rw [coeff_monomial]
        split_ifs <;> simp
    _ = ∑ d ∈ h.support, ∑ e ∈ (mvpolyPolySuppDef_58 o h).support,
        (if IsPolynomialRingsLePred158 o h.totalDegree d = e then (h.coeff d).natAbs else 0) := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun d _ => by
        simp only [Finset.sum_ite_eq]
        split_ifs <;> simp

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_662 {σ τ k : Type} [CommRing k] (w : σ → ℕ) (f : σ → MvPolynomial τ k)
    (hf : ∀ v, (f v).IsHomogeneous (w v)) {N : ℕ} (P : MvPolynomial σ ℤ)
    (hP : ∀ d ∈ P.support, Finsupp.weight w d = N) : (aeval f P).IsHomogeneous N := by
  classical
  rw [P.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun d hd => ?_
  rw [aeval_monomial, MvPolynomial.algebraMap_apply, ← hP d hd, Finsupp.weight_apply]
  have IsPolyCoeffNatDegLePred6 : (d.sum fun i c => c • w i) = 0 + ∑ v ∈ d.support, w v * d v := by
    simp [Finsupp.sum, mul_comm]
  rw [IsPolyCoeffNatDegLePred6]
  exact (isHomogeneous_C τ (algebraMap ℤ k (P.coeff d))).mul
    (IsHomogeneous.prod d.support (fun v => f v ^ d v) (fun v => w v * d v) fun v _ => (hf v).pow (d v))

private theorem polynomial_rings_eq_lem_5476 (o : Fin (r + 1)) {R : Type} [CommRing R] (t : R) (x : Fin (r + 1) → R)
    (hx : x o = 1) (N : ℕ) (d : Option (Fin (r + 1)) →₀ ℕ) (c : ℤ) :
    aeval (fun v : Option (Fin (r + 1)) => v.elim t x) (monomial (IsPolynomialRingsLePred158 o N d) c) =
      aeval (fun v : Option (Fin (r + 1)) => v.elim t x) (monomial d c) := by
  rw [aeval_monomial, aeval_monomial, IsPolynomialRingsLePred158, Finsupp.prod_add_index' (fun _ => pow_zero _)
    (fun _ _ _ => pow_add _ _ _), Finsupp.prod_single_index
    (h := fun (v : Option (Fin (r + 1))) (k : ℕ) => v.elim t x ^ k) (pow_zero _)]
  simp [hx]

theorem mvpoly_poly_exists_lem_282 {r : ℕ} (o : Fin (r + 1)) {n : ℕ} (h : MvPolynomial (Option (Fin (r + 1))) ℤ)
    (hh : Bounded2 n h) :
    ∃ (H : MvPolynomial (Option (Fin (r + 1))) ℤ) (m : ℕ), Bounded2 (2 * n) H ∧
      (∀ (k : Type) [CommRing k] (θ : k), (specialise θ H).IsHomogeneous m) ∧
      ∀ (R : Type) [CommRing R] (t : R) (x : Fin (r + 1) → R), x o = 1 →
        aeval (fun v : Option (Fin (r + 1)) => v.elim t x) H = aeval (fun v : Option (Fin (r + 1)) => v.elim t x) h := by
  classical
  refine ⟨mvpolyPolySuppDef_58 o h, h.totalDegree, ⟨?_, ?_⟩, fun k _ θ => ?_, fun R _ t x hx => ?_⟩
  · exact (tot_deg_le_of_mvpoly_poly_lem_128 o h).trans (by have := hh.1; omega)
  · exact (supp_coeff_le_of_mvpoly_poly_lem_36 o h).trans
      (hh.2.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
  · rw [GeneratedCotangent.specialise]
    refine polynomial_rings_prop_of_mvpoly_poly_lem_662 wittSubspaceDef_618 _ (fun v => ?_) _ fun e he => ?_
    · rcases v with _ | l
      exacts [isHomogeneous_C _ θ, isHomogeneous_X _ l]
    · obtain ⟨d, hd, rfl⟩ := supp_tot_deg_exists_of_mvpoly_poly_lem o h he
      exact polynomial_rings_eq_lem_2662 o ((deg_le_lem_10 d).trans (le_totalDegree hd))
  · rw [mvpolyPolySuppDef_58, map_sum]
    conv_rhs => rw [h.as_sum, map_sum]
    exact Finset.sum_congr rfl fun d _ => polynomial_rings_eq_lem_5476 o t x hx _ d _

end Corollaries.LogCotangent.WittSubspaceNs1112
