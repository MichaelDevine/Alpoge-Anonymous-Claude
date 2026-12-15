module
public import Proofs.PolynomialRings.PolynomialRingsNs1850PolynomialRings826
public import Proofs.PolynomialRings.PolynomialRingsNs1850MvpolyPoly1394
public import Proofs.CombinatoricsGraph.EffectiveFormNormMvpolyPolySupp
public import Proofs.ArtinGalois.GeneratedCotangentSpecialise
public import Proofs.ArtinGalois.GeneratedCotangentPolynomialRingsNs116
public import Proofs.CoreArithmetic.GeneratedCotangentCoreArithmeticLePart2
public import Proofs.PolynomialRings.GeneratedCotangentPolynomialRingsEqPart5
import Proofs.ArtinGalois.GeneratedCotangentArtinGaloisEq

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent.PolynomialRingsNs1850
open NumberField Height Module MvPolynomial Arithmetic2.V.EffectiveForm

private theorem matrix_linear_eq_of_mvpoly_poly_lem_320 {k : Type} [Field k] {r : ℕ} (θ : k) {ι : Type}
    (wittSubspaceDef_1026 : Fin (r + 1) → ι) (h_step_hyp_11416 : ι) {L : Type} [CommRing L] [Algebra k L] (y : ι → L)
    (hy : y h_step_hyp_11416 = algebraMap k L θ) (q : MvPolynomial (Option (Fin (r + 1))) ℤ) :
    aeval y (rename (fun o : Option (Fin (r + 1)) => o.elim h_step_hyp_11416 wittSubspaceDef_1026) q) =
      aeval (y ∘ wittSubspaceDef_1026) (specialise θ q) := by
  rw [aeval_rename,
    polynomial_rings_eq_of_mvpoly_poly_lem_426 θ q (y ∘ fun o : Option (Fin (r + 1)) => o.elim h_step_hyp_11416 wittSubspaceDef_1026) hy]
  rfl

private theorem matrix_linear_le_lem_364 {m n : ℕ} (hn : n ≤ m) :
    n * (3 * m + 4 * (m + 1) ^ 2 + n) ≤ EffectiveForm.IsCoreArithmeticLePred352 m := by
  calc n * (3 * m + 4 * (m + 1) ^ 2 + n) ≤ m * (3 * m + 4 * (m + 1) ^ 2 + m) := by gcongr
    _ ≤ (m + 2) ^ 4 := by nlinarith [Nat.zero_le (m ^ 4), Nat.zero_le (m ^ 3), Nat.zero_le (m ^ 2)]
    _ ≤ EffectiveForm.IsCoreArithmeticLePred352 m := by
      unfold EffectiveForm.IsCoreArithmeticLePred352
      apply Nat.pow_le_pow_right (by omega)
      calc 4 = 2 ^ 2 := rfl
        _ ≤ (m + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ ≤ (m + 2) ^ (m + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem matrix_linear_prop_of_mvpoly_poly_lem_46 {g : ℕ} {k : Type} [Field k] [NumberField k] {θ : k} {r : ℕ}
    {h_step_hyp_20042 : Type} [Fintype h_step_hyp_20042] {ρ : h_step_hyp_20042 → MvPolynomial (Fin (r + 1)) k} (ω : ArtinGaloisHelpersNs4 ρ)
    (hD : PolynomialRingsNs1504 g θ ρ ω) {F : Type} [Field F] [Algebra k F] (z : Fin (r + 1) → F)
    (o : Fin (r + 1)) {ι : Type} [Fintype ι] (T : Finset ι) (x : ι → F) (m : ℕ)
    (hcard : Fintype.card ι ≤ m) (hgm : g ≤ m) (wittSubspaceDef_1026 : Fin (r + 1) → ι) (h_step_hyp_11416 : ι)
    (hxc : ∀ l, x (wittSubspaceDef_1026 l) = z l) (h_step_hyp_17298 : x h_step_hyp_11416 = algebraMap k F θ) (w : ι → MvPowerSeries T F)
    (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (h_step_hyp_10294 : w h_step_hyp_11416 = algebraMap F (MvPowerSeries T F) (x h_step_hyp_11416))
    (Z : PolynomialRingsNs116 k r) (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F)) (ν : Fin Z.n ≃ T)
    (h_mem_hyp_336 : Z.o = o) (h_step_hyp_41830 : ∀ l, e (Z.ξ l) = algebraMap _ _ (w (wittSubspaceDef_1026 l)))
    (h_mvpoly_poly_eq_hyp_4 : ∀ (s : Fin Z.n) (y : Z.K) (Y : MvPowerSeries T F), e y = algebraMap _ _ Y →
      e (Z.D s y) = algebraMap _ _ (MvPowerSeries.pderiv (ν s) Y))
    (abelianHeightsDef_396 : MvPolynomial ι ℤ) (N : T → ι → MvPolynomial ι ℤ)
    (hN : ∀ t j, Bounded2 (4 * (m + 1) ^ 2) (N t j))
    (hDN : ∀ t j, aeval w abelianHeightsDef_396 * MvPowerSeries.pderiv t (w j) = aeval w (N t j)) :
    ∃ P : (Fin Z.n → Fin ω.g) → MvPolynomial ι ℤ, (∀ I, Bounded2 (EffectiveForm.IsCoreArithmeticLePred352 m) (P I)) ∧
      (∀ I, e (Z.mvpolyPolyMvpolyDef (fun a i => Z.sum_eq_lem_32 ω a (Z.D i)) I) *
          algebraMap _ (FractionRing (MvPowerSeries T F)) (aeval w abelianHeightsDef_396) ^ Z.n =
        algebraMap _ _ (aeval w (P I))) ∧
      ∀ I, aeval x (P I) = aeval x abelianHeightsDef_396 ^ Z.n * mvpolyPolyDef_1394 ω z o (polynomialRingsDef_826 w) wittSubspaceDef_1026 ν I := by
  classical
  have h_step_hyp_53530 := hD.artin_galois_le_lem_3206
  choose q hqb hq using hD.artin_galois_exists_lem_762
  have h_step_hyp_19322 : w h_step_hyp_11416 = algebraMap k (MvPowerSeries T F) θ := by
    rw [h_step_hyp_10294, h_step_hyp_17298, MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply]
    rfl
  have h_step_hyp_22396 : ∀ a l, aeval w (rename (fun o' : Option (Fin (r + 1)) => o'.elim h_step_hyp_11416 wittSubspaceDef_1026) (q a o l)) =
      aeval (fun l' => w (wittSubspaceDef_1026 l')) (ω.c a o l) := fun a l => by
    have h := matrix_linear_eq_of_mvpoly_poly_lem_320 θ wittSubspaceDef_1026 h_step_hyp_11416 w h_step_hyp_19322 (q a o l)
    rw [hq] at h
    convert h using 3 <;> first | exact Subsingleton.elim _ _ | rfl
  have hcx : ∀ a l, aeval x (rename (fun o' : Option (Fin (r + 1)) => o'.elim h_step_hyp_11416 wittSubspaceDef_1026) (q a o l)) =
      aeval z (ω.c a o l) := fun a l => by
    rw [matrix_linear_eq_of_mvpoly_poly_lem_320 θ wittSubspaceDef_1026 h_step_hyp_11416 x h_step_hyp_17298, hq, show x ∘ wittSubspaceDef_1026 = z from funext hxc]
  let Q : (Fin Z.n → Fin ω.g) → Matrix (Fin Z.n) (Fin Z.n) (MvPolynomial ι ℤ) := fun I =>
    Matrix.of fun i s => ∑ l,
      rename (fun o' : Option (Fin (r + 1)) => o'.elim h_step_hyp_11416 wittSubspaceDef_1026) (q (I i) o l) * N (ν s) (wittSubspaceDef_1026 l)
  refine ⟨fun I => (Q I).det, fun I => ?_, fun I => ?_, fun I => ?_⟩
  · have hn : Z.n ≤ m := by
      have h := Fintype.card_congr ν
      simp only [Fintype.card_fin, Fintype.card_coe] at h
      exact h ▸ (Finset.card_le_univ T).trans hcard
    have hentry : ∀ i s, Bounded2 (3 * m + 4 * (m + 1) ^ 2) (Q I i s) := by
      intro i s
      have hsum := Bounded2.core_arithmetic_prop_lem_8 Finset.univ _ fun l (_ : l ∈ Finset.univ) =>
        Bounded2.mul (Bounded2.mono hgm
          (Bounded2.rename (fun o' : Option (Fin (r + 1)) => o'.elim h_step_hyp_11416 wittSubspaceDef_1026) (hqb (I i) o l)))
          (hN (ν s) (wittSubspaceDef_1026 l))
      rw [Finset.card_univ, Fintype.card_fin] at hsum
      exact Bounded2.mono (by omega) hsum
    have diff_det_eq_of_matrix_lem_6 := Bounded2.det (Q I) hentry
    rw [Fintype.card_fin] at diff_det_eq_of_matrix_lem_6
    exact Bounded2.mono (matrix_linear_le_lem_364 hn) diff_det_eq_of_matrix_lem_6
  · set A := algebraMap (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))
    have hE : ∀ i s, A (aeval w abelianHeightsDef_396) * e (Z.sum_eq_lem_32 ω (I i) (Z.D s)) = A (aeval w (Q I i s)) := by
      intro i s
      rw [polynomial_rings_prop_of_mvpoly_poly_lem_208 Z ω e (fun l => w (wittSubspaceDef_1026 l)) h_step_hyp_41830 ν h_mvpoly_poly_eq_hyp_4, h_mem_hyp_336, ← map_mul]
      congr 1
      simp only [Q, Matrix.of_apply, map_sum, map_mul, Finset.mul_sum, h_step_hyp_22396]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← hDN]
      ring
    have hs := Matrix.det_smul (e.mapMatrix (Matrix.of fun i s => Z.sum_eq_lem_32 ω (I i) (Z.D s)))
      (A (aeval w abelianHeightsDef_396))
    rw [Fintype.card_fin] at hs
    rw [show Z.mvpolyPolyMvpolyDef (fun a i => Z.sum_eq_lem_32 ω a (Z.D i)) I =
        (Matrix.of fun i s => Z.sum_eq_lem_32 ω (I i) (Z.D s)).det from rfl,
      AlgHom.map_det, mul_comm, ← hs,
      show A (aeval w (Q I).det) = ((A.comp (aeval w).toRingHom).mapMatrix (Q I)).det by
        rw [← RingHom.map_det]; rfl]
    congr 1
    ext i s
    exact hE i s
  · have hs := Matrix.det_smul
      (Matrix.of fun i s => ∑ l, aeval z (ω.c (I i) o l) * polynomialRingsDef_826 w (ν s) (wittSubspaceDef_1026 l)) (aeval x abelianHeightsDef_396)
    rw [Fintype.card_fin] at hs
    rw [mvpolyPolyDef_1394, ← hs, AlgHom.map_det]
    congr 1
    ext i s
    simp only [Q, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.of_apply,
      map_sum, map_mul, smul_eq_mul, Finset.mul_sum, hcx]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← polynomial_rings_eq_of_mvpoly_poly_lem_70 x w hw0 abelianHeightsDef_396 _ (ν s) (wittSubspaceDef_1026 l) (hDN _ _)]
    ring

end Corollaries.GeneratedCotangent.PolynomialRingsNs1850
