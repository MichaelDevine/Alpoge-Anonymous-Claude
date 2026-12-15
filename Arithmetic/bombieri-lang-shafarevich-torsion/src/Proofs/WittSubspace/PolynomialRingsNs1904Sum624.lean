module
public import Proofs.WittSubspace.PolynomialRingsNs1904PolynomialRingsNs958
public import Proofs.WittSubspace.AbelianHeightsHelpersIdealSubmodule2
public import Proofs.PolynomialRings.PolynomialRingsNs1904PolynomialRingsMvpoly
public import Proofs.PolynomialRings.PolynomialRingsNs1904MvpolyPolyLePart2
public import Proofs.PolynomialRings.PolynomialRingsNs1904PolynomialRingsMem

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.PolynomialRingsNs1904

open MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.ArtinGaloisNs1256 Arithmetic2.AbelianHeights Arithmetic2.MatrixLinearNs88 Fintype
open scoped Nat TensorProduct

variable {g M : ℕ}

def sumDef_624 (G : ℕ → ℕ) (s N schemes_curves_prop_lem_1272 : ℕ) : ℕ := N * schemes_curves_prop_lem_1272 * (G (2 * G (G (2 * G s ^ 2))))!

set_option maxHeartbeats 400000 in
theorem witt_subspace_prop_lem_774 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (hT : IsWittSubspaceEqPred448 G) {s : ℕ}
    (T : PolynomialRingsNs1592 g M) (hs : PolynomialRingsBoundsNs2 T s) {N : ℕ} (hN : 0 < N) (h_supp_mem_hyp_60 : N ∣ (G s)!)
    {F : MatrixLinearNs1642 T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g) g} (hF : T.ComplexAnalyticStruct8 N F)
    (h_step_hyp_46074 : ∀ a, ∃ c, F.coord a = coreArithmeticDef_2682 M c) (hcard : card F.val_fld_466 ≤ s) (i : F.Open)
    (a c : F.val_fld_466) (k L : Type) [Field k] [CommRing L] [Algebra (k ⊗[ℤ] matrixLinearDef_4 (CoreArithmeticStruct348 g) (F.den i)) L]
    [Algebra (matrixLinearDef_4 (CoreArithmeticStruct348 g) (F.den i)) L] (S : Submonoid (k ⊗[ℤ] matrixLinearDef_4 (CoreArithmeticStruct348 g) (F.den i))) [IsLocalization S L]
    (hk : ((G (2 * G (G (2 * G s ^ 2))))! : k) ≠ 0)
    (h_step_hyp_30772 : ∀ b : matrixLinearDef_4 (CoreArithmeticStruct348 g) (F.den i), algebraMap (matrixLinearDef_4 (CoreArithmeticStruct348 g) (F.den i)) L b = algebraMap (k ⊗[ℤ] matrixLinearDef_4 (CoreArithmeticStruct348 g) (F.den i)) L (1 ⊗ₜ b))
    (x : artin_galois_eq_lem_7100 (matrixLinearDef_4 (CoreArithmeticStruct348 g) (F.den i)) F.coord c) (hx : (x : CoreArithmeticStruct348 g) = F.coord a / F.coord c) :
    (1 : L) ⊗ₜ[matrixLinearDef_4 (CoreArithmeticStruct348 g) (F.den i)] x ∈ nonZeroDivisors (L ⊗[matrixLinearDef_4 (CoreArithmeticStruct348 g) (F.den i)] artin_galois_eq_lem_7100 (matrixLinearDef_4 (CoreArithmeticStruct348 g) (F.den i)) F.coord c) := by
  obtain ⟨τ, _, y, hy, ι, _, w, π, hw, hπ, det_exists_lem_30, hl⟩ :=
    MvpolyPolyStruct406 hG hT T hs hN h_supp_mem_hyp_60 hF h_step_hyp_46074 hcard i c
  choose l hla h_ne_zero_hyp_608 using hl
  obtain rfl : π (X (l a)) = x := Subtype.ext ((hla a).trans hx.symm)
  have H : ∀ (k' : Type) [Field k'], ((G (2 * G (G (2 * G s ^ 2))))! : k') ≠ 0 →
      (1 : k') ⊗ₜ[ℤ] π (X (l a)) ∈ nonZeroDivisors (k' ⊗[ℤ] artin_galois_eq_lem_7100 (matrixLinearDef_4 (CoreArithmeticStruct348 g) (F.den i)) F.coord c) :=
    fun k' _ hk' => polynomial_rings_mem_of_mvpoly_poly_lem_64 hG hT.2.2.1 hT.2.1.2.2.2.2.2.2.1
      (ArtinGaloisNs758.mk (CoreArithmeticStruct348 g) τ y hy) w hw π hπ det_exists_lem_30 (l a) (h_ne_zero_hyp_608 a) k' hk'
  exact polynomial_rings_mem_lem_248 H k L S hk h_step_hyp_30772

theorem mvpoly_poly_prime_exists_lem_4 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (hT : IsWittSubspaceEqPred448 G) {s : ℕ} (T : PolynomialRingsNs1592 g M)
    (hs : PolynomialRingsBoundsNs2 T s) {N : ℕ} (hN : 0 < N) (hN₀ : T.N₀ ∣ N) (h_supp_mem_hyp_60 : N ∣ (G s)!)
    {F : MatrixLinearNs1642 T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g) g} (hF : T.ComplexAnalyticStruct8 N F)
    (h_step_hyp_46074 : ∀ a, ∃ c, F.coord a = coreArithmeticDef_2682 M c) (hcard : card F.val_fld_466 ≤ s) :
    ∀ p : ℕ, p.Prime → sumDef_624 G s N F.schemes_curves_prop_lem_1272 < p → ∀ (k : Type) [Field k] [CharP k p] (ω : k),
      Polynomial.aeval ω T.Φ = 0 → ∃ (ρ : F.MatrixLinearNs112 k) (π : MvPolynomial (T.cone.θ ⊕ T.cone.η) k →ₐ[k] ρ.Red),
        Function.Surjective π ∧ RingHom.ker π = T.cone.mvpolyPolyIdealDef_128 T.root ω ∧
        (∀ P, ρ.red (T.cone.zmodDef_152 P) = π (map (Int.castRingHom k) P)) ∧
        ∀ d, ∀ x ∈ ρ.grade d, ∃ P, P.IsWeightedHomogeneous T.cone.mvpolyPolyIdealDef d ∧ π P = x := by
  classical
  intro p hp hpp k _ _ ω hω
  have hpos : 0 < sumDef_624 G s N F.schemes_curves_prop_lem_1272 :=
    Nat.mul_pos (Nat.mul_pos hN hF.val_fld_5708) (Nat.factorial_pos _)
  have hcast : ((sumDef_624 G s N F.schemes_curves_prop_lem_1272 : ℕ) : k) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff k p]
    exact Nat.not_dvd_of_pos_of_lt hpos hpp
  simp only [sumDef_624, Nat.cast_mul, ne_eq, mul_eq_zero, not_or] at hcast
  obtain ⟨⟨h_le_hyp_9864, h_step_hyp_23802⟩, hnk⟩ := hcast
  have h_dvd_hyp_192 : ¬p ∣ T.N₀ := fun h => h_le_hyp_9864 ((CharP.cast_eq_zero_iff k p N).mpr (h.trans hN₀))
  obtain ⟨hprime, hch, hW, -, hreg⟩ := T.fibre p hp h_dvd_hyp_192 k ω hω
  have hsep : (T.Φ.map (Int.castRingHom k)).Separable := by
    have h := (T.prime_separable_dvd_fld p hp h_dvd_hyp_192).map (f := ZMod.castHom (dvd_refl p) k)
    rwa [Polynomial.map_map, RingHom.ext_int ((ZMod.castHom (dvd_refl p) k).comp (Int.castRingHom (ZMod p)))
      (Int.castRingHom k)] at h
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : (T.Φ.map (Int.castRingHom k)).IsRoot ω := by
    rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← algebraMap_int_eq, ← Polynomial.aeval_def]
    exact hω
  obtain ⟨e, he, h_step_hyp_14332⟩ := T.cone.mvpoly_poly_ne_zero_of_prime_lem_10 T.poly_mem_fld hsep witt_subspace_prop_of_mvpoly_poly_lem_138
  let _ : GradedAlgebra (weightedHomogeneousSubmodule k T.cone.mvpolyPolyIdealDef) := weightedGradedAlgebra k T.cone.mvpolyPolyIdealDef
  have matrix_eq_zero_lem_168 := T.cone.submodule_prop_of_mvpoly_poly_lem_2 ω T.weighted_homog_fld_4
  have hden : ∀ i, T.cone.mvpolyPolyMvpolyDef_118 T.root ω (F.den i) ≠ 0 := by
    intro i
    rw [hF.den_eq, PolynomialRingsNs1592.mvpolyPolyDerivDef_4, Cone.mvpoly_poly_ideal_eq_lem_96]
    exact mul_ne_zero ((map_ne_zero_iff _ (algebraMap k _).injective).mpr h_le_hyp_9864)
      fun h => hch _ (T.prop_fld_1976 _) (Ideal.Quotient.eq_zero_iff_mem.mp h)
  refine ⟨{
    Red := MvPolynomial (T.cone.θ ⊕ T.cone.η) k ⧸ T.cone.mvpolyPolyIdealDef_128 T.root ω
    red := T.cone.mvpolyPolyMvpolyDef_118 T.root ω
    grade := idealSubmoduleDef_2 (weightedHomogeneousSubmodule k T.cone.mvpolyPolyIdealDef) (T.cone.mvpolyPolyIdealDef_128 T.root ω)
    IsMatrixLinearIffPred80 := wittSubspaceDef_316 _ _ matrix_eq_zero_lem_168
    prop_fld_456 := ?adjoin
    prop_fld_2044 := ?h_step_hyp_51724
    val_fld_2800 := h_step_hyp_23802
    prop_fld_1772 := hden
    prop_fld_944 := ?jacobian
    matrix_linear_mem_of_val_lem := ?matrix_linear_mem_of_val_lem
    regular := ?regular }, Ideal.Quotient.mkₐ k _, Ideal.Quotient.mkₐ_surjective k _, Ideal.Quotient.mkₐ_ker k _,
    fun P => rfl, fun d c hc => T.cone.weighted_homog_ideal_exists_of_mvpoly_poly_lem hc⟩
  case adjoin =>
    rw [eq_top_iff]
    rintro y -
    obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective y
    induction G using MvPolynomial.induction_on with
    | C a =>
      rw [← MvPolynomial.algebraMap_eq, Ideal.Quotient.mk_algebraMap]
      exact Subalgebra.algebraMap_mem _ a
    | add p q hp hq =>
      rw [map_add]
      exact Subalgebra.add_mem _ hp hq
    | mul_X p v hp =>
      rw [map_mul]
      exact Subalgebra.mul_mem _ hp (Algebra.subset_adjoin ⟨T.cone.zmodDef_152 (X v), by
        rw [Cone.mvpoly_poly_ideal_eq_lem_134, MvPolynomial.map_X]⟩)
  case h_step_hyp_51724 =>
    intro d r hr
    obtain ⟨G, hG, rfl⟩ := T.mvpoly_poly_weighted_homog_eq_lem hF.prop_fld_1128 hr
    exact Submodule.mem_map_of_mem (f := (Ideal.Quotient.mkₐ k _).toLinearMap)
      ((mem_weightedHomogeneousSubmodule _ _ _ _).mpr (mvpoly_poly_weighted_homog_prop_lem_4 _ hG))
  case jacobian =>
    intro f
    rw [hF.deriv_eq_lem_320, Cone.mvpoly_poly_ideal_eq_lem_134]
    exact fun h => hW _ (hF.artinGaloisDef_1556 f).2 (Ideal.Quotient.eq_zero_iff_mem.mp h)
  case matrix_linear_mem_of_val_lem =>
    intro x y hy hxy
    have hunit : IsUnit (algebraMap k (MvPolynomial (T.cone.θ ⊕ T.cone.η) k ⧸ T.cone.mvpolyPolyIdealDef_128 T.root ω)
        (N : k)) := (IsUnit.mk0 _ h_le_hyp_9864).map _
    obtain ⟨a, ha⟩ := hxy (hF.val_fld_904.symm T.k₁)
    obtain ⟨b, hb⟩ := hxy (hF.val_fld_904.symm T.k₂)
    rw [hF.den_eq, Equiv.apply_symm_apply, PolynomialRingsNs1592.mvpolyPolyDerivDef_4, Cone.mvpoly_poly_ideal_eq_lem_96, mul_pow,
      mul_assoc] at ha hb
    have h_eq_hyp_8586 := (RingTheory.Sequence.isWeaklyRegular_cons_iff _ _ _).mp hreg.toIsWeaklyRegular
    have h_eq_hyp_7840 := ((RingTheory.Sequence.isWeaklyRegular_cons_iff _ _ _).mp h_eq_hyp_8586.2).1
    exact witt_subspace_dvd_lem_20 (fun h => hch T.k₁ (T.prop_fld_1976 _) (Ideal.Quotient.eq_zero_iff_mem.mp h)) h_eq_hyp_7840 hy
      ((hunit.pow a).dvd_mul_left.mp ha) ((hunit.pow b).dvd_mul_left.mp hb)
  case regular =>
    intro i L _ _ _ _ hL a c
    have hB : ∀ b : matrixLinearDef_4 (CoreArithmeticStruct348 g) (F.den i), ∃ (m : ℕ) (r : T.cone.MvpolyPolyStruct298),
        algebraMap T.cone.MvpolyPolyStruct298 _ (F.den i) ^ m * b = algebraMap T.cone.MvpolyPolyStruct298 _ r := by
      intro b
      obtain ⟨m, r, hr⟩ := witt_subspace_exists_lem_126
        ((map_ne_zero_iff _ F.injective).mpr (F.den_ne_zero i)) b.2
      exact ⟨m, r, Subtype.ext hr⟩
    obtain ⟨_, S, hS, hcomp⟩ := T.cone.witt_subspace_prop_of_mvpoly_poly_lem_150 he h_step_hyp_14332 (F.den i) hB (hden i) L hL
    exact witt_subspace_prop_lem_774 hG hT T hs hN h_supp_mem_hyp_60 hF h_step_hyp_46074 hcard i a c k L S hnk hcomp _ rfl

end Arithmetic2.AbelianHeights.PolynomialRingsNs1904
