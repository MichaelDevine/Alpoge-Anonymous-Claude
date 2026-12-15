module
public import Proofs.PolynomialRings.LogCotangentMvpolyPolyTot
public import Proofs.PolynomialRings.MatrixLinearNs708PolynomialRingsLe
public import Proofs.MatrixLinear.MatrixLinearNs1930MvpolyPolyEq

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.ArtinGaloisNs2394
open MvPolynomial Arithmetic2.V.EffectiveForm

namespace WittSubspaceNs842

theorem artin_galois_prop_lem_1890 {E K τ : Type} [Field E] [CharZero E] [Field K] [Algebra E K] {y : τ → K}
    (hy : AlgebraicIndependent E y) {g : ℕ} {x : K} (hx : AlgOfSize g y x) :
    IsAlgebraic (IntermediateField.adjoin E (Set.range y)) x := by
  obtain ⟨H, h_ne_zero_hyp_280, -, hH⟩ := hx
  have h : IsAlgebraic (Algebra.adjoin E (Set.range y)) x := by
    refine not_not.mp fun h => h_ne_zero_hyp_280 ?_
    have hind := (hy.option_iff_transcendental x).mpr h
    refine MvPolynomial.map_injective (algebraMap ℤ E) (RingHom.injective_int _) (hind ?_)
    rw [aeval_map_algebraMap, map_zero, map_zero]
    exact hH
  exact h.tower_top_of_subalgebra_le (IntermediateField.algebra_adjoin_le_adjoin E _)

theorem matrix_linear_eq_lem_4690 (S : MatrixLinearNs708) {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
    (D : Derivation S.E Ω Ω) (P : S.G.CoreArithmeticNs62 Ω) (n : ℕ) : S.artinGaloisDef_1510 D (n • P) = n • S.artinGaloisDef_1510 D P := by
  funext a
  simp only [MatrixLinearNs708.artinGaloisDef_1510, map_nsmul, Pi.smul_apply]

theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_60 (S : MatrixLinearNs708) {Ω : Type} [Field Ω] [CharZero Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] {P : S.G.CoreArithmeticNs62 Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω}
    {T : Finset (Fin (S.r + 1))} (ho : S.ω.IsAbelianHeightsEqZeroPred8 o ξ) (hP : P.ConvexMeasureNs74 ξ)
    (hb : IsTranscendenceBasis S.E fun t : T => ξ t) {R : ℕ} (hR : R ≠ 0) {o' : Fin (S.r + 1)}
    {val_fld_48 : Fin (S.r + 1) → Ω} (ho' : S.ω.IsAbelianHeightsEqZeroPred8 o' val_fld_48) (hP' : (R • P).ConvexMeasureNs74 val_fld_48) (D : Derivation S.E Ω Ω)
    (hD : ∀ l, D (val_fld_48 l) = 0) : D = 0 := by
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have core_arithmetic_eq_lem_15176 : ∀ a, S.artinGaloisDef_1510 D (R • P) a = 0 := fun a => by
    rw [MatrixLinearNs708.artinGaloisDef_1510, S.G.zmod_eq_lem_400 S.homogeneous a _ hP' ho']
    simp [PolynomialRingsNs1216.value_2, hD]
  have hv' : ∀ a, S.ω.value_2 a o ξ (D.restrictScalars S.k) = 0 := fun a => by
    have h := core_arithmetic_eq_lem_15176 a
    rw [matrix_linear_eq_lem_4690, Pi.smul_apply, nsmul_eq_mul, MatrixLinearNs708.artinGaloisDef_1510, S.G.zmod_eq_lem_400 S.homogeneous a _ hP ho] at h
    exact (mul_eq_zero.1 h).resolve_left (Nat.cast_ne_zero.2 hR)
  have hξ := S.spanning Ω o ξ ho (D.restrictScalars S.k) hv'
  ext f
  rw [Derivation.zero_apply]
  exact MatrixLinearNs1930.matrix_linear_eq_zero_lem_1238 D (S := Set.range fun t : T => ξ t)
    (by rintro _ ⟨t, rfl⟩; exact hξ t) (hb.isAlgebraic_field.isAlgebraic f)

end WittSubspaceNs842

open WittSubspaceNs842 in
theorem polynomial_rings_exists_lem_394 {G : ℕ → ℕ} (hT : PolynomialRingsNs54 G) (val_fld_1746 : PolynomialRingsNs394 G) (hG : CoreArithmeticNs3170 G) (S : MatrixLinearNs708)
    {g : ℕ} {θ : S.k} (hS : S.PolynomialRingsNs1340 g θ) {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra S.k Ω]
    [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] {P : S.G.CoreArithmeticNs62 Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω}
    {T : Finset (Fin (S.r + 1))} (hP : S.PolynomialRingsNs1212 g P o ξ T) (hb : IsTranscendenceBasis S.E fun t : T => ξ t)
    {R : ℕ} (hR : R ≠ 0) (h_le_hyp_1140 : R ≤ g) :
    ∃ (o' : Fin (S.r + 1)) (val_fld_48 : Fin (S.r + 1) → Ω) (T' : Finset (Fin (S.r + 1))),
      S.PolynomialRingsNs1212 (G (G g)) (R • P) o' val_fld_48 T' ∧ IsTranscendenceBasis S.E (fun t : T' => val_fld_48 t) ∧
        ∀ l, AlgOfSize (G g) (fun t : T => ξ t) (val_fld_48 l) := by
  classical
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have hr : S.r + 1 ≤ g := by
    obtain ⟨_, hD, -⟩ := hS
    exact hD.2.2.2.1
  have hcard : Fintype.card T ≤ g := by
    have h := Finset.card_le_univ T
    rw [Fintype.card_fin] at h
    rw [Fintype.card_coe]
    omega
  have h_le_hyp_724 : g ≤ G g := ((Nat.le_self_pow (by omega : g + 2 ≠ 0) (g + 2)).trans' (by omega)).trans (hG.2 g)
  obtain ⟨o', val_fld_48, ho', hP', hs⟩ := val_fld_1746 S g θ hS Ω T (fun t : T => ξ t) 0 (fun _ => P) (fun _ => ξ)
    (fun _ => (R : ℤ)) (by simpa using hcard) hP.2.2.1 fun _ => ⟨hP.2.1, by simpa using h_le_hyp_1140, hP.2.2.2⟩
  have hP'' : (R • P).ConvexMeasureNs74 val_fld_48 := by simpa using hP'
  obtain ⟨T', h_step_hyp_27992, h_step_hyp_31178⟩ := S.polynomial_rings_eq_of_card_lem_10 hT.1.2.2.1 hG
    ((S.artin_galois_iff_lem_510 _).1 hP.2.2.1) (hcard.trans h_le_hyp_724) val_fld_48 (hr.trans h_le_hyp_724) hs
  have hind : AlgebraicIndependent S.E (fun t : T' => val_fld_48 t) := (S.artin_galois_iff_lem_510 _).2 h_step_hyp_27992
  refine ⟨o', val_fld_48, T', ⟨ho', hP'', hind, h_step_hyp_31178⟩, ?_, hs⟩
  rw [hind.isTranscendenceBasis_iff_isAlgebraic]
  refine ⟨fun c => ?_⟩
  by_contra hc
  obtain ⟨D, hD⟩ := MatrixLinearNs1930.matrix_linear_eq_lem_168 (K := Ω) ((hind.option_iff_transcendental c).2 hc)
    fun j => j.elim (1 : Ω) fun _ => 0
  have h_step_hyp_14332 : ∀ l, D (val_fld_48 l) = 0 := fun l =>
    MatrixLinearNs1930.matrix_linear_eq_zero_lem_1238 D (S := Set.range fun t : T' => val_fld_48 t)
      (by rintro _ ⟨t, rfl⟩; simpa using hD (some t)) (artin_galois_prop_lem_1890 hind (h_step_hyp_31178 l))
  have h1 := hD none
  rw [polynomial_rings_eq_zero_of_mvpoly_poly_lem_60 S hP.1 hP.2.1 hb hR ho' hP'' D h_step_hyp_14332] at h1
  simp at h1

end Corollaries.LogCotangent.ArtinGaloisNs2394
