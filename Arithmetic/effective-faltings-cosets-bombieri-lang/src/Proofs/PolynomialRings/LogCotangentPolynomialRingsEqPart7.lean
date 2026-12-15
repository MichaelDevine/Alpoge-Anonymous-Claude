module
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsNs54
public import Proofs.PolynomialRings.EffectiveFormMvpolyPolyCard
public import Proofs.PolynomialRings.EffectiveFormPolynomialRingsMvpoly
public import Proofs.PolynomialRings.GeneratedCotangentPolynomialRingsEq
import Proofs.CombinatoricsGraph.EffectiveFormNormMvpolyPolySupp
import Proofs.CoreArithmetic.PolynomialRingsNs10CoreArithmeticEq

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial Arithmetic2.V.EffectiveForm

namespace PolynomialRingsNs788

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_686 {R A B σ : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (φ : A →+* B) (hφ : ∀ r, φ (algebraMap R A r) = algebraMap R B r)
    (g : σ → A) (P : MvPolynomial σ R) : φ (aeval g P) = aeval (fun s => φ (g s)) P := by
  rw [map_aeval, show φ.comp (algebraMap R A) = algebraMap R B from RingHom.ext hφ]
  rfl

theorem polynomial_rings_eq_lem_6258 {ι F : Type} [Field F] (T : Finset ι) (x : ι → F)
    (w : ι → MvPowerSeries T F)
    (h_mem_hyp_3222 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t) :
    AlgebraicIndependent F (fun t : T => algebraMap _ (FractionRing (MvPowerSeries T F)) (w t)) := by
  set K := FractionRing (MvPowerSeries T F)
  have hinj : Function.Injective (algebraMap (MvPowerSeries T F) K) := IsFractionRing.injective _ _
  rw [algebraicIndependent_iff]
  intro P hP
  have mvpoly_poly_coeff_eq_lem_106 : aeval (fun t : T => algebraMap _ K (w t)) P = algebraMap _ K (aeval (fun t : T => w t) P) :=
    (polynomial_rings_eq_of_mvpoly_poly_lem_686 (algebraMap _ K) (fun r => (IsScalarTower.algebraMap_apply F _ K r).symm) _ P).symm
  rw [mvpoly_poly_coeff_eq_lem_106, map_eq_zero_iff _ hinj] at hP
  simp only [h_mem_hyp_3222] at hP
  set Q : MvPolynomial T F := aeval (fun t : T => C (x t) + X t) P with h_step_hyp_55996
  have hQ : MvPolynomial.coeToMvPowerSeries.ringHom Q =
      aeval (fun t : T => algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t) P := by
    rw [h_step_hyp_55996, polynomial_rings_eq_of_mvpoly_poly_lem_686 _ (fun r => by simp [MvPowerSeries.algebraMap_apply])]
    refine congrArg (fun g => aeval g P) (funext fun t => ?_)
    simp [MvPowerSeries.algebraMap_apply]
  rw [hP, MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_eq_zero_iff] at hQ
  have hshift := polynomial_rings_eq_of_mvpoly_poly_lem_686 (R := F)
    (aeval (fun t : T => (X t - C (x t) : MvPolynomial T F))).toRingHom
    (fun r => by simp) (fun t : T => (C (x t) + X t : MvPolynomial T F)) P
  rw [← h_step_hyp_55996, hQ, map_zero] at hshift
  simpa using hshift.symm

theorem artin_galois_prop_lem_1890 {E K τ : Type} [Field E] [CharZero E] [Field K] [Algebra E K] {y : τ → K}
    (hy : AlgebraicIndependent E y) {g : ℕ} {x : K} (hx : AlgOfSize g y x) :
    IsAlgebraic (Algebra.adjoin E (Set.range y)) x := by
  obtain ⟨H, h_ne_zero_hyp_280, -, hH⟩ := hx
  refine not_not.mp fun h => h_ne_zero_hyp_280 ?_
  have hind := (hy.option_iff_transcendental x).mpr h
  refine MvPolynomial.map_injective (algebraMap ℤ E) (RingHom.injective_int _) (hind ?_)
  rw [aeval_map_algebraMap, map_zero, map_zero]
  exact hH

private theorem polynomial_rings_le_lem_530 (w : ℕ → ℕ) (j m : ℕ) :
    m ≤ (GeneratedCotangent.EffectiveForm.coreArithmeticDef_2284 w)^[j] m :=
  Function.id_le_iterate_of_id_le (fun m => le_max_left m _) j m

theorem witt_subspace_le_lem_236 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : b + 2 ≤ G b :=
  le_trans (Nat.le_self_pow (by omega) (b + 2)) (hG.2 b)

theorem convex_measure_eq_lem_5070 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : b ≤ G b :=
  le_trans (by omega) (witt_subspace_le_lem_236 hG b)

theorem polynomial_rings_le_lem_112 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (j b : ℕ) :
    (GeneratedCotangent.EffectiveForm.coreArithmeticDef_2284 fun M => G (max (G^[51] M) (G (G^[51] M))))^[j] b ≤ G^[54 * j] b := by
  have coreArithmeticDef_2274 := convex_measure_eq_lem_5070 hG
  have deriv_coeff_nat_deg_le_lem_6 : ∀ b, (b + 1) ^ (b + 1) ≤ G b := fun b =>
    le_trans (le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by omega) (by omega))) (hG.2 b)
  have hS : ∀ n b, G (G^[n] b) = G^[n + 1] b := fun n b => (Function.iterate_succ_apply' G n b).symm
  have h_eq_hyp_7540 : ∀ M, GeneratedCotangent.EffectiveForm.coreArithmeticDef_2284 (fun M => G (max (G^[51] M) (G (G^[51] M)))) M ≤
      G^[54] M := by
    intro M
    have hw : G (max (G^[51] M) (G (G^[51] M))) = G^[53] M := by
      rw [max_eq_right (coreArithmeticDef_2274 _), hS, hS]
    simp only [GeneratedCotangent.EffectiveForm.coreArithmeticDef_2284, GeneratedCotangent.EffectiveForm.coreArithmeticDef_1554, hw]
    refine max_le (Function.id_le_iterate_of_id_le coreArithmeticDef_2274 54 M) ?_
    exact (deriv_coeff_nat_deg_le_lem_6 _).trans (hS 53 M).le
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', show 54 * (j + 1) = 54 + 54 * j by ring, Function.iterate_add_apply]
    exact (h_eq_hyp_7540 _).trans ((hG.1.iterate 54) ih)

theorem polynomial_rings_le_lem_658 {G G' : ℕ → ℕ} (matrix_eq_zero_lem_168 : CoreArithmeticNs78 1 G G') (g j : ℕ) (hj : j ≤ g + 1) :
    G^[50] (G ((GeneratedCotangent.EffectiveForm.coreArithmeticDef_2284 fun M => G (max (G^[51] M) (G (G^[51] M))))^[j] (g + 1))) ≤
      G' g := by
  have hG := matrix_eq_zero_lem_168.1
  have coreArithmeticDef_2274 := convex_measure_eq_lem_5070 hG
  have h_le_hyp_9586 : jump G g ≤ G' g := by simpa using matrix_eq_zero_lem_168.2 g
  refine le_trans ?_ h_le_hyp_9586
  have hmono := fun n => hG.1.iterate n
  have h_card_hyp_132 : 52 + 54 * j ≤ G^[99] g := by
    have hy : g + 2 ≤ G g := witt_subspace_le_lem_236 hG g
    have h4 : (G g + 2) ^ 4 ≤ G (G g) :=
      le_trans (Nat.pow_le_pow_right (by omega) (by omega)) (hG.2 (G g))
    have h_le_hyp_118 : 64 ≤ (G g + 2) ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left (show 4 ≤ G g + 2 by omega) 3)
    have he : (G g + 2) ^ 4 = (G g + 2) ^ 3 * (G g + 2) := pow_succ _ _
    have h_step_hyp_53004 : G^[2] g ≤ G^[99] g := Function.monotone_iterate_of_id_le coreArithmeticDef_2274 (by norm_num : 2 ≤ 99) g
    have h2 : G^[2] g = G (G g) := rfl
    have hm := Nat.mul_le_mul_right (G g + 2) h_le_hyp_118
    nlinarith
  calc G^[50] (G ((GeneratedCotangent.EffectiveForm.coreArithmeticDef_2284 fun M => G (max (G^[51] M) (G (G^[51] M))))^[j] (g + 1)))
      = G^[51] ((GeneratedCotangent.EffectiveForm.coreArithmeticDef_2284 fun M => G (max (G^[51] M) (G (G^[51] M))))^[j] (g + 1)) :=
        (Function.iterate_succ_apply G 50 _).symm
    _ ≤ G^[51] (G^[54 * j] (g + 1)) := hmono 51 (polynomial_rings_le_lem_112 hG j _)
    _ ≤ G^[51] (G^[54 * j] (G g)) := hmono 51 (hmono _ (le_trans (by omega) (witt_subspace_le_lem_236 hG g)))
    _ = G^[51 + 54 * j + 1] g := by rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_one]
    _ ≤ G^[G^[99] g] g := Function.monotone_iterate_of_id_le coreArithmeticDef_2274 (by omega) g

theorem polynomial_rings_iff_of_mvpoly_poly_lem_96 {R A B σ : Type*} [CommRing R] [CommRing A] [CommRing B] [Algebra R A]
    [Algebra R B] (f : A →ₐ[R] B) (hf : Function.Injective f) (v : σ → A) (q : MvPolynomial σ R) :
    aeval (fun i => f (v i)) q = 0 ↔ aeval v q = 0 := by
  rw [← comp_aeval_apply, map_eq_zero_iff f hf]

theorem polynomial_rings_eq_of_mvpoly_poly_lem_30 {σ E B : Type*} [CommRing E] [CommRing B] [Algebra E B] (v : σ → B)
    (f : MvPolynomial σ ℤ) : aeval v (map (algebraMap ℤ E) f) = aeval v f :=
  aeval_map_algebraMap E v f

theorem polynomial_rings_eq_of_mvpoly_poly_lem_172 {σ B : Type*} [CommRing B] (P Q : Algebra ℤ B) (v : σ → B) (f : MvPolynomial σ ℤ) :
    @aeval ℤ B σ _ _ P v f = @aeval ℤ B σ _ _ Q v f := by
  have : P = Q := Algebra.algebra_ext P Q fun r =>
    (eq_intCast (@algebraMap ℤ B _ _ P) r).trans (eq_intCast (@algebraMap ℤ B _ _ Q) r).symm
  subst this
  rfl

def polynomialRingsDef_276 (E : Type) {K ι : Type} [Field E] [Field K] [Algebra E K] (w : ι → K) :
    ι → AlgebraicClosure (IntermediateField.adjoin E (Set.range w)) :=
  fun l => IsScalarTower.toAlgHom E (IntermediateField.adjoin E (Set.range w))
    (AlgebraicClosure (IntermediateField.adjoin E (Set.range w)))
    ⟨w l, IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩⟩

theorem polynomial_rings_iff_of_mvpoly_poly_lem_92 {E K ι : Type} [Field E] [Field K] [Algebra E K] (w : ι → K)
    (q : MvPolynomial ι E) : aeval (polynomialRingsDef_276 E w) q = 0 ↔ aeval w q = 0 := by
  let L := IntermediateField.adjoin E (Set.range w)
  let IsCoreArithmeticLePred120 : ι → L := fun l => ⟨w l, IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩⟩
  exact (polynomial_rings_iff_of_mvpoly_poly_lem_96 (IsScalarTower.toAlgHom E L (AlgebraicClosure L)) (algebraMap L _).injective IsCoreArithmeticLePred120 q).trans
    (polynomial_rings_iff_of_mvpoly_poly_lem_96 L.val Subtype.val_injective IsCoreArithmeticLePred120 q).symm

theorem polynomial_rings_eq_lem_2278 {E K ι : Type} [Field E] [Field K] [Algebra E K] (w : ι → K)
    (T : Finset ι) (hind : AlgebraicIndependent E fun t : T => polynomialRingsDef_276 E w t)
    (halg : ∀ l, IsAlgebraic (Algebra.adjoin E (Set.range fun t : T => polynomialRingsDef_276 E w t)) (polynomialRingsDef_276 E w l)) :
    IsTranscendenceBasis E fun t : T => polynomialRingsDef_276 E w t := by
  let L := IntermediateField.adjoin E (Set.range w)
  let Ω := AlgebraicClosure L
  rw [isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic, ← IntermediateField.isAlgebraic_adjoin_iff_top]
  refine ⟨hind, ?_⟩
  set SchemesCurvesNs450 := IntermediateField.adjoin E (Set.range fun t : T => polynomialRingsDef_276 E w t)
  have h_step_hyp_33770 : ∀ l, IsIntegral SchemesCurvesNs450 (polynomialRingsDef_276 E w l) := fun l =>
    (IntermediateField.isAlgebraic_adjoin_iff.2 (halg l)).isIntegral
  set N := IntermediateField.adjoin SchemesCurvesNs450 (Set.range (polynomialRingsDef_276 E w))
  haveI hN : Algebra.IsAlgebraic SchemesCurvesNs450 N :=
    IntermediateField.isAlgebraic_adjoin (by rintro _ ⟨l, rfl⟩; exact h_step_hyp_33770 l)
  have hψ : ∀ y : L, algebraMap L Ω y ∈ N := by
    rintro ⟨y, hy⟩
    refine IntermediateField.adjoin_induction (F := E) (s := Set.range w)
      (p := fun y hy => algebraMap L Ω ⟨y, hy⟩ ∈ N) ?_ ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨l, rfl⟩
      exact IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩
    · intro r
      show algebraMap L Ω (algebraMap E L r) ∈ N
      rw [← IsScalarTower.algebraMap_apply]
      exact N.algebraMap_mem ⟨algebraMap E Ω r, SchemesCurvesNs450.algebraMap_mem r⟩
    · intro y z hy hz h1 h2
      have e : (⟨y + z, add_mem hy hz⟩ : L) = ⟨y, hy⟩ + ⟨z, hz⟩ := rfl
      rw [e, map_add]
      exact add_mem h1 h2
    · intro y hy h1
      have e : (⟨y⁻¹, inv_mem hy⟩ : L) = (⟨y, hy⟩ : L)⁻¹ := rfl
      rw [e, map_inv₀]
      exact inv_mem h1
    · intro y z hy hz h1 h2
      have e : (⟨y * z, mul_mem hy hz⟩ : L) = ⟨y, hy⟩ * ⟨z, hz⟩ := rfl
      rw [e, map_mul]
      exact mul_mem h1 h2
  have h_step_hyp_42152 : ∀ z : Ω, IsAlgebraic N z := by
    intro z
    letI : Algebra L N := ((algebraMap L Ω).codRestrict N hψ).toAlgebra
    haveI : IsScalarTower L N Ω := IsScalarTower.of_algebraMap_eq fun y => rfl
    exact (Algebra.IsAlgebraic.isAlgebraic (R := L) z).extendScalars (RingHom.injective _)
  haveI : Algebra.IsAlgebraic N Ω := ⟨h_step_hyp_42152⟩
  exact Algebra.IsAlgebraic.trans SchemesCurvesNs450 N Ω

end PolynomialRingsNs788

theorem polynomial_rings_eq_lem_3118 : IsPolynomialRingsEqPred550 := by
  classical
  intro G G' matrix_eq_zero_lem_168 hT g ι E _ _ _ x hcard
  have hG : CoreArithmeticNs3170 G := matrix_eq_zero_lem_168.1
  have hL : PolynomialRingsNs10.CoreArithmeticNs134 G := hT.1
  have h_lt_hyp_2162 : Field.PolynomialRingsNs2248 := hT.2.1
  have h_step_hyp_20242 : IsMvpolyPolyPropPred238 (Finset.univ : Finset ι) (fun _ => (0 : MvPolynomial ι ℤ)) x :=
    ⟨fun i hi => absurd (Finset.mem_univ i) hi, fun v core_arithmetic_eq_lem_15176 _ => funext fun l => core_arithmetic_eq_lem_15176 l (Finset.mem_univ l)⟩
  obtain ⟨j, T, ρ, hj, -, hxs, hbs, -, hex⟩ :=
    GeneratedCotangent.EffectiveForm.polynomial_rings_eq_of_mvpoly_poly_lem_264 (m₀ := g + 1) h_step_hyp_20242
      (fun i hi => absurd (Finset.mem_univ i) hi) (fun M => G (max (G^[51] M) (G (G^[51] M))))
  set M := (GeneratedCotangent.EffectiveForm.coreArithmeticDef_2284 fun M => G (max (G^[51] M) (G (G^[51] M))))^[j] (g + 1)
  have h_le_hyp_15442 : g + 1 ≤ M := PolynomialRingsNs788.polynomial_rings_le_lem_530 _ _ _
  have h_step_hyp_41814 : Fintype.card ι ≤ M := hcard.trans h_le_hyp_15442
  have h_step_hyp_13306 : M ≤ G^[51] M := Function.id_le_iterate_of_id_le (PolynomialRingsNs788.convex_measure_eq_lem_5070 hG) _ _
  have hjc : j ≤ g + 1 := hj.trans ((Finset.card_le_univ _).trans hcard)
  obtain ⟨b, polynomial_rings_eq_lem_496, h_step_hyp_6868, hb⟩ := GeneratedCotangent.polynomial_rings_eq_zero_of_mvpoly_poly_lem_142 T ρ x hxs
  let K := FractionRing (MvPowerSeries T E)
  let w' : ι → K := fun l => algebraMap _ K (b l)
  have h_step_hyp_40778 : AlgebraicIndependent E (fun t : T => w' t) :=
    PolynomialRingsNs788.polynomial_rings_eq_lem_6258 T x b h_step_hyp_6868
  let Ω := AlgebraicClosure (IntermediateField.adjoin E (Set.range w'))
  let W : ι → Ω := PolynomialRingsNs788.polynomialRingsDef_276 E w'
  haveI : CharZero Ω := charZero_of_injective_algebraMap (algebraMap E Ω).injective
  have h_eq_hyp_322 : ∀ q : MvPolynomial ι E, aeval W q = 0 ↔ aeval b q = 0 := fun q =>
    (PolynomialRingsNs788.polynomial_rings_iff_of_mvpoly_poly_lem_92 w' q).trans
      (PolynomialRingsNs788.polynomial_rings_iff_of_mvpoly_poly_lem_96 (IsScalarTower.toAlgHom E (MvPowerSeries T E) K)
        (IsFractionRing.injective (MvPowerSeries T E) K) b q)
  have h_step_hyp_26642 : PolynomialRingsNs808 E W x := by
    intro q hq
    have h := PolynomialRingsNs788.polynomial_rings_eq_of_mvpoly_poly_lem_686 (R := E)
      (MvPowerSeries.constantCoeff : MvPowerSeries T E →+* E) (fun r => by simp [MvPowerSeries.algebraMap_apply]) b q
    rw [(h_eq_hyp_322 q).1 hq, map_zero, show (fun s => MvPowerSeries.constantCoeff (b s)) = x from funext polynomial_rings_eq_lem_496] at h
    exact h.symm
  have hspec : Specialises W x := by
    intro f hf
    have h := h_step_hyp_26642 (map (algebraMap ℤ E) f) ((PolynomialRingsNs788.polynomial_rings_eq_of_mvpoly_poly_lem_30 W f).trans hf)
    rwa [PolynomialRingsNs788.polynomial_rings_eq_of_mvpoly_poly_lem_30] at h
  have h_eq_hyp_3024 := fun i (hi : i ∉ T) => (PolynomialRingsNs788.polynomial_rings_eq_of_mvpoly_poly_lem_30 W (ρ i)).symm.trans
    ((h_eq_hyp_322 _).2 ((PolynomialRingsNs788.polynomial_rings_eq_of_mvpoly_poly_lem_30 b (ρ i)).trans
      ((PolynomialRingsNs788.polynomial_rings_eq_of_mvpoly_poly_lem_172 _ _ b (ρ i)).trans (hb i hi))))
  have h_step_hyp_17060 : AlgebraicIndependent E (fun t : T => W t) := by
    let L := IntermediateField.adjoin E (Set.range w')
    have hL' : AlgebraicIndependent E
        (fun t : T => (⟨w' t, IntermediateField.subset_adjoin _ _ ⟨t, rfl⟩⟩ : L)) :=
      AlgebraicIndependent.of_comp L.val h_step_hyp_40778
    exact hL'.map' (f := IsScalarTower.toAlgHom E L Ω) (algebraMap L Ω).injective
  have h_eq_hyp_6332 : AlgebraicIndependent ℚ (fun t : T => W t) := h_step_hyp_17060.restrictScalars (algebraMap ℚ E).injective
  have h_eq_hyp_5342 := h_lt_hyp_2162 ι Ω E T ρ W x hspec h_eq_hyp_3024 hxs
  have hsize : ∀ l, AlgOfSize (G M) (fun t : T => W t) (W l) := hL.schemes_curves_prop_of_mvpoly_poly_lem M ι Ω T ρ W h_step_hyp_41814 hbs h_eq_hyp_5342
  refine ⟨G M, Ω, inferInstance, inferInstance, inferInstance, W, T, ?_, ?_, h_step_hyp_26642, ?_, hsize, ?_⟩
  · exact le_trans (by omega) (h_le_hyp_15442.trans (PolynomialRingsNs788.convex_measure_eq_lem_5070 hG M))
  · exact PolynomialRingsNs788.polynomial_rings_le_lem_658 matrix_eq_zero_lem_168 g j hjc
  · exact PolynomialRingsNs788.polynomial_rings_eq_lem_2278 w' T h_step_hyp_17060 fun l =>
      PolynomialRingsNs788.artin_galois_prop_lem_1890 h_step_hyp_17060 (hsize l)
  · intro h hh coeff_ne_zero_of_val_lem
    exact GeneratedCotangent.EffectiveForm.polynomial_rings_prop_of_mvpoly_poly_lem_446 hL.norm hL.schemes_curves_prop_of_mvpoly_poly_lem h_lt_hyp_2162 hxs
      (fun i hi => (hbs i hi).mono h_step_hyp_13306) (h_step_hyp_41814.trans h_step_hyp_13306) W hspec h_eq_hyp_3024 h_eq_hyp_6332 hex h hh coeff_ne_zero_of_val_lem

end Corollaries.LogCotangent
