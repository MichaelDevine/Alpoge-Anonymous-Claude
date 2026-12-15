module

public import Proofs.ArtinGalois.EffectiveFormArtinGaloisNs758

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.PolynomialRingsNs10
open MvPolynomial

variable {σ : Type}

private theorem mvpoly_poly_le_lem_296 {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) :
    Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem supp_coeff_mem_of_mvpoly_poly_lem_120 {P : MvPolynomial σ ℤ} {s : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ s) :
    ∑ a ∈ s, (P.coeff a).natAbs = ∑ a ∈ P.support, (P.coeff a).natAbs :=
  (Finset.sum_subset h fun a _ ha => by simp [notMem_support_iff.mp ha]).symm

private theorem supp_coeff_le_of_mvpoly_poly_lem_98 (P Q : MvPolynomial σ ℤ) :
    ∑ a ∈ (P - Q).support, ((P - Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  rw [← supp_coeff_mem_of_mvpoly_poly_lem_120 (support_sub σ P Q),
    ← supp_coeff_mem_of_mvpoly_poly_lem_120 (s := P.support ∪ Q.support) Finset.subset_union_left,
    ← supp_coeff_mem_of_mvpoly_poly_lem_120 (s := P.support ∪ Q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_sub_le _ _

private theorem supp_coeff_mem_of_mvpoly_poly_lem_74 {τ : Type} {f : σ → τ} (hf : Function.Injective f)
    (P : MvPolynomial σ ℤ) :
    ∑ a ∈ (rename f P).support, ((rename f P).coeff a).natAbs =
      ∑ a ∈ P.support, (P.coeff a).natAbs := by
  classical
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simp [coeff_rename_mapDomain f hf]

private theorem mvpoly_poly_prop_lem_48 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) :
    Bounded2 (g + 1) (X none - rename some P : MvPolynomial (Option σ) ℤ) := by
  refine ⟨(totalDegree_sub _ _).trans (max_le ?_ ?_), (supp_coeff_le_of_mvpoly_poly_lem_98 _ _).trans ?_⟩
  · rw [totalDegree_X]
    omega
  · exact (totalDegree_rename_le _ _).trans (hP.1.trans (Nat.le_succ g))
  · classical
    rw [supp_coeff_mem_of_mvpoly_poly_lem_74 (Option.some_injective σ), support_X, Finset.sum_singleton,
      coeff_X]
    simp only [ite_true, Int.natAbs_one, pow_succ]
    have := hP.2
    have : 1 ≤ 2 ^ g := Nat.one_le_two_pow
    omega

private theorem mvpoly_poly_ne_zero_lem_110 (P : MvPolynomial σ ℤ) :
    (X none - rename some P : MvPolynomial (Option σ) ℤ) ≠ 0 := by
  intro h
  have := congrArg (aeval fun o : Option σ => o.elim (P + 1) X) h
  rw [map_sub, aeval_X, aeval_rename] at this
  simp [Function.comp_def] at this

private def mvpolyPolyDef_902 (σ : Type) :
    MvPolynomial σ ℤ →+* FractionRing (MvPolynomial σ ℚ) :=
  (algebraMap (MvPolynomial σ ℚ) _).comp (map (Int.castRingHom ℚ))

private theorem mvpoly_poly_inj_eq_lem_18 : Function.Injective (mvpolyPolyDef_902 σ) :=
  (IsFractionRing.injective (MvPolynomial σ ℚ) _).comp
    (map_injective _ (Int.castRingHom ℚ).injective_int)

private theorem combinatorics_graph_eq_of_mvpoly_poly_lem_88 {ι A B : Type} [CommRing A] [CommRing B] {_ : Algebra ℤ A}
    {_ : Algebra ℤ B} (φ : A →+* B) (w : ι → A) (H : MvPolynomial ι ℤ) :
    aeval (fun i => φ (w i)) H = φ (aeval w H) := by
  simp only [aeval_def, eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

private def polynomialRingsDef_1082 (σ : Type) [Fintype σ] : ArtinGaloisNs758 where
  K := FractionRing (MvPolynomial σ ℚ)
  τ := σ
  y i := mvpolyPolyDef_902 σ (X i)
  indep := by
    let e : MvPolynomial σ ℚ →ₐ[ℚ] FractionRing (MvPolynomial σ ℚ) :=
      { algebraMap (MvPolynomial σ ℚ) _ with
        commutes' := fun r => DFunLike.congr_fun (RingHom.ext_rat
          ((algebraMap (MvPolynomial σ ℚ) _).comp (algebraMap ℚ _)) (algebraMap ℚ _)) r }
    have hinj : Function.Injective e := IsFractionRing.injective (MvPolynomial σ ℚ) _
    convert (algebraicIndependent_X σ ℚ).map' hinj
    simp only [mvpolyPolyDef_902, RingHom.comp_apply, map_X]
    rfl

private theorem artin_galois_prop_of_mvpoly_poly_lem_342 {τ K : Type} [CommRing K] {g : ℕ} (y : τ → K)
    {P : MvPolynomial τ ℤ} (hP : Bounded2 g P) : AlgOfSize (g + 1) y (aeval y P) := by
  refine ⟨X none - rename some P, mvpoly_poly_ne_zero_lem_110 P, mvpoly_poly_prop_lem_48 hP, ?_⟩
  rw [map_sub, aeval_X, aeval_rename]
  simp [Function.comp_def]

private theorem combinatorics_graph_le_lem_1332 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : b ≤ G b :=
  calc b ≤ (b + 2) ^ (b + 2) := (Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)
    _ ≤ G b := hG.2 b

theorem polynomial_rings_eq_lem_3592 : IsArtinGaloisEqPred314 := by
  intro G G' hGG' h_eq_hyp_3940 g ι _ f hcard hf
  have hz : (polynomialRingsDef_1082 ι).ConvexMeasureNs1988 (g + 1) fun o => mvpolyPolyDef_902 ι (f o) := by
    refine ⟨hcard.trans (Nat.le_succ g), by simpa using hcard, fun o => ?_⟩
    have h : aeval (polynomialRingsDef_1082 ι).y (f o) = mvpolyPolyDef_902 ι (f o) :=
      (combinatorics_graph_eq_of_mvpoly_poly_lem_88 (mvpolyPolyDef_902 ι) X (f o)).trans
        (congrArg _ (aeval_X_left_apply _))
    change AlgOfSize (g + 1) _ (mvpolyPolyDef_902 ι (f o))
    exact h ▸ artin_galois_prop_of_mvpoly_poly_lem_342 (polynomialRingsDef_1082 ι).y (hf o)
  obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, hH⟩ := h_eq_hyp_3940 _ (g + 1) _ _ hz
    ((Fintype.card_congr' rfl : Fintype.card (polynomialRingsDef_1082 ι).τ = Fintype.card ι).trans_lt
      (by simp))
  refine ⟨H, h_ne_zero_hyp_280, mvpoly_poly_le_lem_296 ?_ h_step_hyp_60686, mvpoly_poly_inj_eq_lem_18 ?_⟩
  · have hG := hGG'.1
    calc G (g + 1) ≤ G^[2] g := hG.1 ((Nat.lt_succ_self _).trans_le
        ((Nat.le_self_pow (by omega) _).trans (hG.2 g))).le
      _ ≤ G^[99] g := Function.monotone_iterate_of_id_le (combinatorics_graph_le_lem_1332 hG) (by norm_num) g
      _ ≤ G' g := hGG'.2 g
  · rw [map_zero]
    exact (combinatorics_graph_eq_of_mvpoly_poly_lem_88 _ f H).symm.trans hH

end PolynomialRingsNs10
end Arithmetic2.V.EffectiveForm
