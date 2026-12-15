module
public import Proofs.ArtinGalois.CurveReductionAlgebraArtinGaloisNs2758

@[expose] public section

noncomputable section

open ArtinGaloisNs1868.V ArtinGaloisNs2170 Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

theorem ArtinGaloisNs1268.mono {R : Type} [CommRing R] {c c' : ℕ} (h : ArtinGaloisNs1268 R c) (hc : c' ≤ c) :
    ArtinGaloisNs1268 R c' :=
  fun i hi hic => h i hi (hic.trans hc)

theorem ArtinGaloisNs1268.inj_exists_lem {R : Type} [CommRing R] {c : ℕ} (h : ArtinGaloisNs1268 R c) :
    Function.Injective fun i : Fin (c + 1) => ((i : ℕ) : R) := by
  have key : ∀ i j : Fin (c + 1), (i : ℕ) < j → ((i : ℕ) : R) ≠ ((j : ℕ) : R) := by
    intro i j hij h_zmod_eq_hyp_14
    refine h (j - i) (by omega) (by omega) ?_
    rw [Nat.cast_sub hij.le, h_zmod_eq_hyp_14, sub_self]
  intro i j hij
  rcases lt_trichotomy (i : ℕ) j with hlt | heq | hgt
  · exact absurd hij (key i j hlt)
  · exact Fin.ext heq
  · exact absurd hij.symm (key j i hgt)

theorem submodule_card_sum_exists_lem (R : Type) [CommRing R] [CharZero R] (c : ℕ) : ArtinGaloisNs1268 R c :=
  fun _ hi _ => Nat.cast_ne_zero.mpr hi.ne'

theorem sum_mem_of_submodule_card_lem {k V io ι : Type} [Field k] [AddCommGroup V] [Module k V] [Fintype io] {c : ℕ}
    (hc : ArtinGaloisNs1268 k c) (e : io → V) (T : Finset ι) (hT : T.card ≤ c) (U : ι → Submodule k V)
    (hU : ∀ j ∈ T, ¬Submodule.span k (Set.range e) ≤ U j) :
    ∃ la : io → Fin (c + 1), ∀ j ∈ T, ∑ a, ((la a : ℕ) : k) • e a ∉ U j := by
  classical
  have hφ : ∀ j, ∃ φ : Module.Dual k V, (j ∈ T → (U j).map φ = ⊥ ∧ ∃ a, φ (e a) ≠ 0) := by
    intro j
    by_cases hj : j ∈ T
    · obtain ⟨a, ha⟩ : ∃ a, e a ∉ U j := by
        by_contra! H
        exact hU j hj (Submodule.span_le.mpr (Set.range_subset_iff.mpr H))
      obtain ⟨φ, hφa, h_step_hyp_29238⟩ := Submodule.exists_dual_map_eq_bot_of_notMem ha inferInstance
      exact ⟨φ, fun _ => ⟨h_step_hyp_29238, a, hφa⟩⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose φ hφ using hφ
  let lin : ι → MvPolynomial io k := fun j => ∑ a, MvPolynomial.C (φ j (e a)) * MvPolynomial.X a
  have artin_galois_eq_lem_6328 : ∀ j (x : io → k), MvPolynomial.eval x (lin j) = φ j (∑ a, x a • e a) := by
    intro j x
    simp [lin, mul_comm]
  have mvpoly_poly_tot_deg_exists_lem_10 : ∀ j ∈ T, lin j ≠ 0 := by
    intro j hj h0
    obtain ⟨a, ha⟩ := (hφ j hj).2
    apply ha
    have := congrArg (fun p : MvPolynomial io k => p.coeff (Finsupp.single a 1)) h0
    simpa [lin, MvPolynomial.coeff_X, Finsupp.single_left_inj one_ne_zero] using this
  let P := ∏ j ∈ T, lin j
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr mvpoly_poly_tot_deg_exists_lem_10
  let S : io → Finset k := fun _ => Finset.univ.image fun i : Fin (c + 1) => ((i : ℕ) : k)
  have IsPolyCoeffNatDegLePred6 : ∀ a, P.degreeOf a < (S a).card := by
    intro a
    rw [Finset.card_image_of_injective _ hc.inj_exists_lem, Finset.card_univ, Fintype.card_fin]
    refine Nat.lt_succ_of_le ((MvPolynomial.degreeOf_le_totalDegree _ _).trans
      ((MvPolynomial.totalDegree_finsetProd _ _).trans ?_))
    refine (Finset.sum_le_card_nsmul _ _ 1 fun j _ => ?_).trans (by simpa using hT)
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun b _ => ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    simp [MvPolynomial.totalDegree_C, MvPolynomial.totalDegree_X]
  obtain ⟨x, hxS, hx⟩ : ∃ x : io → k, (∀ a, x a ∈ S a) ∧ MvPolynomial.eval x P ≠ 0 := by
    by_contra! H
    exact hP (MvPolynomial.eq_zero_of_eval_zero_at_prod_finset P S IsPolyCoeffNatDegLePred6 H)
  have hla : ∀ a, ∃ i : Fin (c + 1), ((i : ℕ) : k) = x a := by
    intro a
    simpa [S] using hxS a
  choose la hla using hla
  refine ⟨la, fun j hj hmem => ?_⟩
  rw [MvPolynomial.eval_prod] at hx
  apply Finset.prod_ne_zero_iff.mp hx j hj
  rw [artin_galois_eq_lem_6328]
  simp_rw [← hla]
  have := Submodule.mem_map_of_mem (f := φ j) hmem
  rwa [(hφ j hj).1, Submodule.mem_bot] at this

theorem submodule_mem_lem_32 {k L io : Type} [CommRing k] [CommRing L] [Algebra k L] [Fintype io]
    {c : ℕ} (e : io → L) (la : io → Fin (c + 1)) :
    submoduleSumDef e la ∈ Submodule.span k (Set.range e) :=
  Submodule.sum_mem _ fun a _ => by
    rw [← nsmul_eq_mul]
    exact nsmul_mem (Submodule.subset_span (Set.mem_range_self a)) _

theorem artin_galois_mem_of_submodule_card_lem {k L io ι : Type} [Field k] [CommRing L] [Algebra k L] [Fintype io]
    {c : ℕ} (hc : ArtinGaloisNs1268 k c) (e : io → L) (T : Finset ι) (hT : T.card ≤ c)
    (U : ι → Submodule k L) (hU : ∀ j ∈ T, ¬Submodule.span k (Set.range e) ≤ U j) :
    ∃ la : io → Fin (c + 1), ∀ j ∈ T, submoduleSumDef e la ∉ U j := by
  obtain ⟨la, hla⟩ := sum_mem_of_submodule_card_lem hc e T hT U hU
  refine ⟨la, fun j hj => ?_⟩
  convert hla j hj using 1
  simp only [submoduleSumDef, Nat.cast_smul_eq_nsmul, nsmul_eq_mul]

end Arithmetic2.CurveReduction
