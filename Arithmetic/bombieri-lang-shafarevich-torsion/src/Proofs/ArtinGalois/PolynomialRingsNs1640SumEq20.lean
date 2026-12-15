import Proofs.PolynomialRings.CPolynomialRingsEq
import Proofs.PolynomialRings.ConvexMeasureNs2192MatrixLinear2132
import Proofs.PolynomialRings.PolynomialRingsNs1640ComputableAbsExists

set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties.C.PolynomialRingsNs1640
open MvPolynomial NumberField Module IntermediateField SmoothHypersurfaces ProjectiveVarieties.BirationalCase ProjectiveVarieties.B ProjectiveVarieties.B.ConvexMeasureNs2192
variable {N n d c : ℕ} {K : Type} [Field K] [NumberField K]

def Q (P : Ideal (MvPolynomial (Fin (n + 1)) (AlgebraicClosure K))) (I : Ideal (CombinatoricsGraphNs8 N K)) : Prop :=
  ∃ (R : Type) (_ : Field R) (_ : Algebra (AlgebraicClosure K) R) (x : Fin N → R) (t : Fin (n + 1) → R),
    IsFunctionField (I.map (map (algebraMap K (AlgebraicClosure K)))) x ∧ adjoin (AlgebraicClosure K) (Set.range t) = ⊤ ∧
      RingHom.ker (aeval t : _ →ₐ[AlgebraicClosure K] R) = P

theorem sum_eq_lem_20 (artin_galois_le_lem_2234 : IsIdealIffPred12) (gb : IsDerivSumIffPred) (fb : IsIdealCoeffSumExistsPred) (ge : CoreArithmeticNs18) (convexMeasureDef_662 : IsAbelianHeightsExistsPred240) (pb : IsPrimeExistsPred184) {S} {B : ℝ} {I : Ideal (CombinatoricsGraphNs8 N K)}
    (g : BirationalCase.ArtinGaloisNs20 n d S I) (h : LogHeightFinrankCoeffStruct n c B I) : n + 1 ≤ N ∧ ∃ χ : CombinatoricsGraphNs8 (n + 1) K, χ ≠ 0 ∧ χ.totalDegree ≤ c ∧
      (∀ α, Height.logHeight₁ (χ.coeff α) ≤ B) ∧ ∃ P ∈ (Ideal.span {map (algebraMap K (AlgebraicClosure K)) χ}).minimalPrimes, Q P I := by
  classical
  let Ω := AlgebraicClosure K
  obtain ⟨L, R, _, _, _, _, _, x, t, χ, lc, fx, gt, c0, matrix_linear_le_lem_368, supp_coeff_eq_lem_16, ht⟩ := h
  have finrankDef_12 : IsModel n d 0 0 (I.map (map (algebraMap K L))) := up artin_galois_le_lem_2234 fb ⟨g.2.1, g.1.integral, 0, fun _ _ => 1, fun _ _ => by simpa using isHomogeneous_one _ _,
    fun k _ φ y sumDef_200 z => (g.1.smooth k φ y sumDef_200 z).imp fun w q => ⟨1, q.1, q.2, one_ne_zero, fun _ _ => by simp⟩⟩
  obtain ⟨s, polynomial_rings_iff_lem_218, e⟩ := lin_indep_exists_lem artin_galois_le_lem_2234 gb ge finrankDef_12
  obtain ⟨R₀, _, _, x₀, g₀, r₀, u₀⟩ := pb N n d L s _ polynomial_rings_iff_lem_218 (by rw [ideal_prime_eq_lem_6 fb, e]; exact (mvpoly_poly_ideal_eq_zero_lem_18 artin_galois_le_lem_2234 (up artin_galois_le_lem_2234 fb finrankDef_12)).2.1)
  have convexMeasureDef_464 : IsIdealPrimeSchemeEqPred (Subtype.val : s → _) x := ⟨⟨fun z => g₀.1.1 (funext fun l => ((mvpoly_poly_ideal_eq_zero_lem_18 artin_galois_le_lem_2234 finrankDef_12).2.2 l ((fx.1 _ 1 (isHomogeneous_X L l)).2 (by simp [z]))).elim),
    fun p k h => (Iff.of_eq (congrArg (p ∈ ·) e)).trans (fx.1 p k h)⟩, fx.2⟩
  obtain ⟨pt, -, un, ex⟩ := convexMeasureDef_662 N d L R s _ x polynomial_rings_iff_lem_218.1 convexMeasureDef_464
  obtain ⟨ε⟩ := un R₀ x₀ g₀
  let φ : L →ₐ[K] Ω := IsAlgClosed.lift
  obtain ⟨⟨R', _, _, j, li⟩, ex⟩ := ex Ω φ.toRingHom
  have val_fld_28 := (ex R' j (fun a h => (IntermediateField.mem_bot.1 (u₀ _ (h.algHom ε.toAlgHom))).elim fun b q => IntermediateField.mem_bot.2 ⟨b, ε.injective ((ε.commutes b).trans q)⟩) li).1
  let _ : Algebra L Ω := φ.toRingHom.toAlgebra
  have e' : IsAbsExistsPred10 (gen (complexAnalyticDef_134 φ.toRingHom (Subtype.val : s → _))) = I.map (map (algebraMap K Ω)) := (ideal_prime_eq_lem_6 fb _).trans (by
    rw [e, Ideal.map_map]
    exact congrArg (Ideal.map · I) (RingHom.ext fun p => (MvPolynomial.map_map _ _ p).trans (congrArg (map · p) φ.comp_algebraMap)))
  have IsIntegralExistsPred : ∀ p, aeval (j ∘ t) (map φ.toRingHom p) = j (aeval t p) := RingHom.congr_fun (show (aeval (j ∘ t) : _ →ₐ[Ω] R').toRingHom.comp (map φ.toRingHom) = j.comp (aeval t : _ →ₐ[L] R).toRingHom from
    ringHom_ext (fun a => by simp [li.1]) fun i => by simp)
  have gt' : adjoin Ω (Set.range (j ∘ t)) = ⊤ := top_le_iff.1 (li.2.1.ge.trans (adjoin_le_iff.2 (by
    rintro _ ⟨a, rfl⟩
    obtain ⟨p, q, rfl⟩ := (mem_adjoin_range_iff L t a).1 (gt.ge trivial)
    exact (mem_adjoin_range_iff Ω _ _).2 ⟨map φ.toRingHom p, map φ.toRingHom q, by rw [IsIntegralExistsPred, IsIntegralExistsPred, map_div₀]⟩)))
  have fx' : IsFunctionField (I.map (map (algebraMap K Ω))) (j ∘ x) := ⟨fun p k h => (Iff.of_eq (congrArg (p ∈ ·) e')).symm.trans (val_fld_28.1.2 p k h), val_fld_28.2⟩
  have mm : map φ.toRingHom (map (algebraMap K L) χ) = map (algebraMap K Ω) χ :=
    (MvPolynomial.map_map _ _ χ).trans (congrArg (map · χ) φ.comp_algebraMap)
  refine ⟨?_, χ, c0, supp_coeff_eq_lem_16, ht, _, mvpoly_poly_deriv_eq_zero_lem (j ∘ t) gt' (li.2.2.trans (ε.trdeg_eq.trans r₀))
    ((map_ne_zero_iff _ (map_injective _ (algebraMap K Ω).injective)).2 c0) (by rw [← mm, IsIntegralExistsPred, matrix_linear_le_lem_368, map_zero]), R', _, _, _, _, fx', gt', rfl⟩
  have on := ((artin_galois_le_lem_2234 N L _).2.2.2.1 R (algebraMap L R) x).1.2 pt.1
  obtain ⟨w, hw, -⟩ := g.1.smooth R ((algebraMap L R).comp (algebraMap K L)) x on.1 fun f m =>
    (eval₂_map (algebraMap K L) x (algebraMap L R) f).symm.trans (on.2 _ (e.ge (Ideal.mem_map_of_mem _ m)))
  simpa using hw.fintype_card_le_finrank
end ProjectiveVarieties.C.PolynomialRingsNs1640

namespace ProjectiveVarieties.C
open NumberField Module ProjectiveVarieties.B
theorem artin_galois_eq_lem_4506 : PolynomialRingsStruct340 → IsIdealEqPred4 → IsIdealExpCardExistsPred := by
  rintro o ⟨c, cc, hc⟩
  classical
  have ad := fun f g a b => ((o.val_fld_2690 f g).2 a b).1
  have mu := fun f g a b => ((o.val_fld_2690 f g).2 a b).2.1
  have tensorPower := fun f g a b => ((o.val_fld_2690 f g).2 a b).2.2.1
  have c1 := ad _ _ cc (Computable.const 1)
  refine ⟨fun σ => 16 * σ ^ 2 * (c σ + 1) * (c σ + 1) ^ σ + c σ, ad _ _ (mu _ _ (mu _ _ (mu _ _ (Computable.const 16)
    (tensorPower _ _ Computable.id (Computable.const 2))) c1) (tensorPower _ _ c1 Computable.id)) cc, fun σ N n d K _ _ S l => ?_⟩
  have k := fun I g => PolynomialRingsNs1640.sum_eq_lem_20 o.sat o.gen o.field o.schemes_curves_ne_zero_lem_170 o.val_fld_4734 o.val_fld_1260 g (hc σ N n d K S l I g)
  by_cases nN : n + 1 ≤ N
  swap
  · exact ⟨∅, by rw [Finset.card_empty, Nat.cast_zero]; exact (Real.exp_pos _).le, fun I g => (nN (k I g).1).elim⟩
  have u1 : 1 ≤ SmoothHypersurfaces.EffectiveCase.cond_2 S := by
    have a : 0 ≤ ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) := Finset.sum_nonneg fun v _ => Real.log_natCast_nonneg _
    have b := Real.log_intCast_nonneg (discr K)
    rw [SmoothHypersurfaces.EffectiveCase.cond_2, Real.log_abs]
    linarith
  have c0 : (0 : ℝ) ≤ c σ := Nat.cast_nonneg _
  obtain ⟨T, t1, t2⟩ := o.val_fld_420 K ((c σ + 1) * SmoothHypersurfaces.EffectiveCase.cond_2 S) (by nlinarith)
  obtain ⟨F, f1, f2⟩ := PolynomialRingsNs1640.count_2 (algebraMap K (AlgebraicClosure K)) T (m := n + 1) (σ := σ) u1 (by omega) (by omega) t1
  refine ⟨F.image fun P => Classical.epsilon fun J => BirationalCase.ArtinGaloisNs20 n d S J ∧ PolynomialRingsNs1640.Q P J, (Nat.cast_le.2 Finset.card_image_le).trans f1, fun I g => ?_⟩
  obtain ⟨-, χ, x0, supp_coeff_eq_lem_16, ht, P, m, q⟩ := k I g
  obtain ⟨g₁, R₁, _, _, x₁, t₁, f₁, a₁, k₁⟩ := Classical.epsilon_spec (p := fun J => BirationalCase.ArtinGaloisNs20 n d S J ∧ PolynomialRingsNs1640.Q P J) ⟨I, g, q⟩
  obtain ⟨R, _, _, x, t, f, a, e⟩ := q
  obtain ⟨η, w⟩ := ConvexMeasureNs2192.prime_spectrum_ideal_norm_ideal_le_lem_2 t₁ t a₁ a (k₁.trans e.symm)
  exact ⟨_, Finset.mem_image_of_mem _ (f2 χ x0 supp_coeff_eq_lem_16 (fun α => t2 _ ((ht α).trans (by nlinarith))) P m), g₁, R, _, _, _, _, f, ConvexMeasureNs2192.polynomial_rings_eq_lem_5700 f₁ η w⟩
end ProjectiveVarieties.C
