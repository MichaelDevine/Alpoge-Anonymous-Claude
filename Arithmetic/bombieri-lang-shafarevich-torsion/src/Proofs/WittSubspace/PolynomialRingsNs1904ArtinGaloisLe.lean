module
public import Proofs.SchemesCurves.PolynomialRingsNs1904MvpolyPolyIdeal
import Proofs.SchemesCurves.SchemesCurvesRationalNsRationalComputableEq464
import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.PolynomialRingsNs1904
open MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.ArtinGaloisNs1256 Fintype
open scoped Nat

variable {g M : ℕ}

private theorem artin_galois_le_lem_1256 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : b < G b :=
  calc b < b + 2 := by omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
    _ ≤ G b := hG.2 b

private theorem witt_subspace_le_lem_416 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : 4 ≤ G b :=
  calc 4 = 2 ^ 2 := rfl
    _ ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

private theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {a b : ℕ} (h : a ≤ b)
    (hx : AlgOfSize a y x) : AlgOfSize b y x := by
  obtain ⟨H, hH, hb, h0⟩ := hx
  exact ⟨H, hH, (combinatorics_graph_eq_lem_6106 (Option τ) (Option τ) a b H H).1 h hb, h0⟩

private theorem mvpoly_poly_eq_lem_34 {σ : Type} (b : ℕ) : Bounded2 b (1 : MvPolynomial σ ℤ) := by
  have h := (combinatorics_graph_eq_lem_6106 σ σ b b 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  simpa using h

private theorem mvpoly_poly_prop_lem_392 {b : ℕ} (hb : 3 ≤ b) :
    Bounded2 b (X 0 * X 1 * X 2 : MvPolynomial (Fin 3) ℤ) := by
  have h1 : ∀ i : Fin 3, Bounded2 1 (X i : MvPolynomial (Fin 3) ℤ) := (combinatorics_graph_eq_lem_6106 (Fin 3) (Fin 3) 1 1 0 0).2.2.1
  have h2 := (combinatorics_graph_eq_lem_6106 (Fin 3) (Fin 3) 1 1 (X 0) (X 1)).2.2.2.2.2.2.1 (h1 0) (h1 1)
  have h3 := (combinatorics_graph_eq_lem_6106 (Fin 3) (Fin 3) 2 1 (X 0 * X 1) (X 2)).2.2.2.2.2.2.1 h2 (h1 2)
  exact (combinatorics_graph_eq_lem_6106 (Fin 3) (Fin 3) 3 b _ 0).1 hb h3

private theorem witt_subspace_prop_lem_20 {R S : Type*} [CommRing R] [CommRing S] [Subsingleton S]
    (f : R →+* S) : f.Etale := by
  let := f.toAlgebra
  exact RingHom.etale_algebraMap.2 inferInstance

open SchemesCurvesRationalNs in
private theorem witt_subspace_prop_of_mvpoly_poly_lem_196 {K σ ι : Type} [Field K] [CharZero K] (v : σ → K) (e : ι → σ)
    (t : MvPolynomial σ ℤ) (I : Ideal (MvPolynomial σ ℤ)) (hI : ∀ p, p ∈ I ↔ aeval v p = 0)
    (hu : aeval v t ≠ 0) (a : ℤ) (ha : a ≠ 0)
    (het : (aeval fun i => algebraMap (MvPolynomial σ ℤ ⧸ I) (Localization.Away (Ideal.Quotient.mk I (C a * t)))
      (Ideal.Quotient.mk I (X (e i))) : MvPolynomial ι ℤ →ₐ[ℤ] _).toRingHom.Etale)
    (N : ℕ) (hN : N ≠ 0)
    (polynomial_rings_eq_of_mvpoly_poly_lem_560 : Function.Injective (v ∘ e) → Algebra.FormallySmooth (matrixLinearDef_1596 (v ∘ e)) (schemesCurvesDef_704 v e t) →
      Algebra.Smooth (mvpolyPolyIdealDef_44 N (v ∘ e)) (mvpolyPolyMvpolyDef_370 v e t N)) :
    (aeval fun i => algebraMap (MvPolynomial σ ℤ ⧸ I)
      (Localization.Away (Ideal.Quotient.mk I (C (N : ℤ) * t)))
      (Ideal.Quotient.mk I (X (e i))) : MvPolynomial ι ℤ →ₐ[ℤ] _).toRingHom.Etale := by
  have h_mem_hyp_2988 : (mvpolyPolyDef_374 v e t a.natAbs).Etale := (mvpoly_poly_ideal_iff_lem_28 v e t I hI a ha hu).1 het
  have hinj := mvpoly_poly_inj_prop_lem_14 v e t a.natAbs h_mem_hyp_2988
  have h_inj_hyp_28 : Function.Injective (v ∘ e) := fun i j h => X_injective (R := ℤ) (hinj (by simpa using h))
  have := schemes_curves_prop_of_mvpoly_poly_lem_136 v e t a.natAbs h_mem_hyp_2988 hinj
  have := polynomial_rings_eq_of_mvpoly_poly_lem_560 h_inj_hyp_28 inferInstance
  have hU := schemes_curves_prop_lem_252 v e t N
  have h_step_hyp_35400 : Algebra.Etale (mvpolyPolyIdealDef_44 N (v ∘ e)) (mvpolyPolyMvpolyDef_370 v e t N) :=
    Algebra.Etale.iff_formallyUnramified_and_smooth.2 ⟨hU, inferInstance⟩
  have hN' : (N : ℤ) ≠ 0 := by exact_mod_cast hN
  have hcomp : mvpolyPolyDef_374 v e t N = (algebraMap (mvpolyPolyIdealDef_44 N (v ∘ e)) (mvpolyPolyMvpolyDef_370 v e t N)).comp (mvpolyPolyDef_806 v e N) :=
    schemes_curves_eq_of_mvpoly_poly_lem_170 fun i => Subtype.ext (by
      change (mvpolyPolyDef_374 v e t N (X i) : K) = (mvpolyPolyDef_806 v e N (X i) : K)
      rw [mvpoly_poly_ideal_iff_lem_18, mvpoly_poly_inj_ne_zero_lem])
  have hθ : (mvpolyPolyDef_374 v e t N).Etale := by
    rw [hcomp]
    exact RingHom.Etale.stableUnderComposition _ _ (schemes_curves_prop_of_mvpoly_poly_lem_72 v e (N : ℤ) hN' hinj)
      (RingHom.etale_algebraMap.2 h_step_hyp_35400)
  exact (mvpoly_poly_ideal_iff_lem_28 v e t I hI (N : ℤ) hN' hu).2 hθ

theorem witt_subspace_prop_of_mvpoly_poly_lem_52 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (hT : IsWittSubspaceEqPred448 G) {P : PolynomialRingsNs1208 g M}
    {s B : ℕ} (hP : PolynomialRingsNs894 P s) (hsB : s ≤ B) (h_step_hyp_58940 : IsWittSubspaceExistsPred62 g M)
    {c : ℕ} (hc : 0 < c) (W : Frame g M → MvPolynomial P.WittSubspaceNs16 ℤ)
    (hW : ∀ f, aeval P.wittSubspaceDef_824 (W f) = c * algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (combinatoricsGraphDef_520 M f))
    (h_step_hyp_44912 : ∀ f, Bounded2 B (W f)) (D : (Fin g → CoreArithmeticNs3768 g M) → MvPolynomial P.WittSubspaceNs16 ℤ)
    (hD : ∀ E, aeval P.wittSubspaceDef_824 (D E) = c * algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (matrixDetDef_70 M E))
    (h_step_hyp_52604 : ∀ E, Bounded2 B (D E)) {r : ℕ} (ch : Fin r → MvPolynomial P.WittSubspaceNs16 ℤ)
    (hch : ∀ k, ∃ n : (CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M) → ℤ, (∀ σ, n σ ≠ 0 → IsCombinatoricsGraphEqPred32 σ) ∧
      aeval P.wittSubspaceDef_824 (ch k) = algebraMap (combinatoricsGraphDef_64 g) (WittSubspaceStruct322 g) (sumDef_478 M n))
    (h_step_hyp_27886 : ∀ k, Bounded2 B (ch k))
    (h_step_hyp_24238 : ∀ f, (W f).IsWeightedHomogeneous P.mvpolyPolyIdealDef (abelianHeightsDef_282 g))
    (h_eq_hyp_6942 : ∀ E, (D E).IsWeightedHomogeneous P.mvpolyPolyIdealDef (g + 2))
    (h_step_hyp_61516 : ∀ k, (ch k).IsWeightedHomogeneous P.mvpolyPolyIdealDef (4 ^ g))
    (N : ℕ) (hN : (G^[3] B)! ∣ N) :
    ∀ k f E, (aeval fun i : matrixDef_596 g => algebraMap P.coreArithmeticDef_68
      (Localization.Away (Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 (C (N : ℤ) * (ch k * D E * W f))))
      (Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 (X (Sum.inl (f i)))) : MvPolynomial (matrixDef_596 g) ℤ →ₐ[ℤ]
      Localization.Away (Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 (C (N : ℤ) * (ch k * D E * W f)))).toRingHom.Etale := by
  classical
  intro k f E
  have h_step_hyp_56674 : PolynomialRingsNs10.WittSubspaceNs60 G := hT.1.1.2.1
  have hSA : IsMatrixLinearNeZeroPred40 G := hT.2.2.2.2.2.1
  let v : P.WittSubspaceNs16 → CoreArithmeticStruct348 g := fun l => coreArithmeticDef_1292 g (P.wittSubspaceDef_824 l)
  have hI : ∀ p, p ∈ P.mvpolyPolyIdealDef_2 ↔ aeval v p = 0 := by
    intro p
    rw [P.polynomial_rings_iff_of_mvpoly_poly_lem_6, ← SchemesCurvesRationalNs.polynomial_rings_eq_of_mvpoly_poly_lem_142 (coreArithmeticDef_1292 g) P.wittSubspaceDef_824 p,
      map_eq_zero_iff _ (coreArithmeticDef_1292 g).injective]
    exact Iff.rfl
  by_cases hz : Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 (C (N : ℤ) * (ch k * D E * W f)) = 0
  · have : Subsingleton (Localization.Away (Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 (C (N : ℤ) * (ch k * D E * W f)))) :=
      IsLocalization.subsingleton
        (M := Submonoid.powers (Ideal.Quotient.mk P.mvpolyPolyIdealDef_2 (C (N : ℤ) * (ch k * D E * W f))))
        (by rw [hz]; exact Submonoid.mem_powers 0)
    exact witt_subspace_prop_lem_20 _
  have val_fld_4070 : N ≠ 0 := by
    rintro rfl
    apply hz
    simp
  have hu : aeval v (ch k * D E * W f) ≠ 0 := by
    intro h
    apply hz
    rw [Ideal.Quotient.eq_zero_iff_mem, hI, map_mul, h, mul_zero]
  obtain ⟨a, m, artin_galois_eq_lem_7100, eqn, Δ, ha, -, -, -, -, -, -, het⟩ := P.schemes_curves_eq_lem_1968 h_step_hyp_58940.2.2.2.1 h_step_hyp_58940.2.2.2.2.1
    h_step_hyp_58940.2.2.2.2.2.2.2.1 hc W h_step_hyp_24238 hW D h_eq_hyp_6942 hD ch h_step_hyp_61516 hch
  refine witt_subspace_prop_of_mvpoly_poly_lem_196 v (fun i => Sum.inl (f i)) (ch k * D E * W f) P.mvpolyPolyIdealDef_2 hI hu a ha (het k f E)
    N val_fld_4070 fun hinj matrix_eq_lem_1888 => ?_
  obtain ⟨τ, _, y, hy, matrix_linear_le_lem_2438⟩ := hP.sized
  let MatrixLinearNs2122 : ArtinGaloisNs758 := { K := CoreArithmeticStruct348 g, τ := τ, y := y, indep := hy }
  have h_le_hyp_7698 : B < G B := artin_galois_le_lem_1256 hG B
  have h_step_hyp_40434 : G B ≤ G (G B) := hG.1 h_le_hyp_7698.le
  have h4 : 4 ≤ G B := witt_subspace_le_lem_416 hG B
  have hcard : card P.WittSubspaceNs16 ≤ s := by
    have := matrix_linear_le_lem_2438.2.1
    rw [card_sum] at this
    omega
  have zmodDef_48 : ∀ l, AlgOfSize B y (v l) := fun l => artin_galois_prop_lem_3028 hsB (matrix_linear_le_lem_2438.2.2 (Sum.inl l))
  have sumDef_264 : ∀ F : MvPolynomial P.WittSubspaceNs16 ℤ, Bounded2 B F → AlgOfSize (G B) y (aeval v F) := fun F hF =>
    (h_step_hyp_56674 MatrixLinearNs2122 B P.WittSubspaceNs16).1 v (aeval v F) zmodDef_48 ⟨F, 1, hF, mvpoly_poly_eq_lem_34 B, by simp, by simp⟩
  have hinv : AlgOfSize (G (G B)) y (aeval v (ch k * D E * W f))⁻¹ := by
    have e : aeval ![aeval v (ch k), aeval v (D E), aeval v (W f)] (X 0 * X 1 * X 2 : MvPolynomial (Fin 3) ℤ) =
        aeval v (ch k * D E * W f) := by
      simp [map_mul]
    refine (h_step_hyp_56674 MatrixLinearNs2122 (G B) (Fin 3)).1 ![aeval v (ch k), aeval v (D E), aeval v (W f)] _ ?_
      ⟨1, X 0 * X 1 * X 2, mvpoly_poly_eq_lem_34 _, mvpoly_poly_prop_lem_392 (by omega), by rw [e]; exact hu, ?_⟩
    · intro j
      fin_cases j
      exacts [sumDef_264 _ (h_step_hyp_27886 k), sumDef_264 _ (h_step_hyp_52604 E), sumDef_264 _ (h_step_hyp_44912 f)]
    · rw [e, map_one]
      exact mul_inv_cancel₀ hu
  refine hSA MatrixLinearNs2122 (G (G B)) (matrixDef_596 g) (Option P.WittSubspaceNs16) _ _ ⟨?_, ?_, ?_⟩ ⟨?_, ?_, ?_⟩ matrix_eq_lem_1888 N val_fld_4070 hN
  · exact le_trans matrix_linear_le_lem_2438.1 (by omega)
  · exact le_trans (card_le_of_injective _ hinj.of_comp) (by omega)
  · intro i
    exact artin_galois_prop_lem_3028 (by omega) (zmodDef_48 _)
  · exact le_trans matrix_linear_le_lem_2438.1 (by omega)
  · rw [card_option]
    omega
  · intro o
    cases o with
    | none => exact hinv
    | some l => exact artin_galois_prop_lem_3028 (by omega) (zmodDef_48 l)

end Arithmetic2.AbelianHeights.PolynomialRingsNs1904
