import Proofs.ArtinGalois.SchemesCurvesNsPolynomialRingsLemmas
import Proofs.ArtinGalois.ArtinGaloisNs1410ArtinGaloisLe
import Proofs.ArtinGalois.TCoreArithmeticEq

set_option autoImplicit false

namespace PureShimura.ArtinGaloisNs1350.ArtinGaloisNs1410
open CombinatoricsGraphNs618 PureShimura.TensorLiouvilleNs16.T Matrix

theorem convex_measure_eq_lem_6240 {R Ω : Type} [CommRing R] [Field Ω] (δ : R →+* Ω) (U : ValuationSubring Ω) {S : Subring R} (h : S ≤ U.toSubring.comap δ)
    {g : R} (hg : IsIntegral S g) : δ g ∈ U := by
  let _ := (δ.comp S.subtype).toAlgebra
  exact core_arithmetic_mem_lem_168 (hg.map_of_comp_eq (RingHom.id S) δ rfl) U fun a => h a.2

variable {T : CombinatoricsGraphNs618} {m : T.MatrixLinearNs1644} {V : ValuationSubring ℂ} {K : IntermediateField ℚ ℂ} {σ : Type} {x : σ → T.R}
  (hz : ∀ i, IsIntegral (Subring.closure ((T.IsAbelianHeightsLePred24 V K : Set T.R) ∪ Set.range x)) (m.z i))
include hz

theorem pull (δ : T.R →+* T.Ω) (U : ValuationSubring T.Ω) (h1 : ∀ c : AlgebraicNumbers, c.1 ∈ V → δ (algebraMap AlgebraicNumbers T.R c) ∈ U)
    (h2 : ∀ j, δ (x j) ∈ U) {g : T.R} (hg : IsIntegral (m.A V ⊤) g) : δ g ∈ U := by
  refine convex_measure_eq_lem_6240 δ U (Subring.closure_le.mpr ?_) hg
  rintro _ (⟨c, hc, rfl⟩ | ⟨i, rfl⟩)
  · exact h1 c hc.1
  refine convex_measure_eq_lem_6240 δ U (Subring.closure_le.mpr ?_) (hz i)
  rintro _ (⟨c, hc, rfl⟩ | ⟨i, rfl⟩)
  exacts [h1 c hc.1, h2 i]

theorem artin_galois_iff_of_prime_lem_4 [Algebra AlgebraicNumbers T.Ω] [IsScalarTower AlgebraicNumbers T.R T.Ω] (hx : AlgebraicIndependent AlgebraicNumbers fun j => T.ι (x j))
    (xA : ∀ j, x j ∈ m.A V ⊤) (mvpoly_poly_ideal_eq_zero_lem_18 : (m.coreArithmeticDef_62 V ⊤).IsPrime) (w : ValuationSubring T.Ω) :
    PolynomialRingsNs1066 (V.comap (algebraMap AlgebraicNumbers ℂ)) (fun j => T.ι (x j)) w ↔ m.PolynomialRingsNs106 V w := by
  set O := V.comap (algebraMap AlgebraicNumbers ℂ)
  let o : O →+* m.A V ⊤ := ((algebraMap AlgebraicNumbers T.R).comp O.subtype).codRestrict _ fun c => artin_galois_le_lem_2746 (artin_galois_le_lem_1544.mpr ⟨c, c.2, rfl⟩)
  let θ := MvPolynomial.eval₂Hom o fun j => ⟨x j, xA j⟩
  have h_step_hyp_31266 : ∀ c, θ (.C c) = o c := MvPolynomial.eval₂Hom_C _ _
  have val_fld_4770 : ∀ q, T.ι (θ q).1 = MvPolynomial.aeval (fun j => T.ι (x j)) (q.map O.subtype) :=
    RingHom.congr_fun (f := (T.ι.comp (m.A V ⊤).subtype).comp θ)
      (g := (MvPolynomial.aeval fun j => T.ι (x j)).toRingHom.comp (MvPolynomial.map O.subtype))
      (MvPolynomial.ringHom_ext (fun c => by
        show T.ι (θ (.C c)).1 = MvPolynomial.aeval _ (MvPolynomial.map O.subtype (.C c))
        rw [h_step_hyp_31266, MvPolynomial.map_C, MvPolynomial.aeval_C]
        exact (IsScalarTower.algebraMap_apply AlgebraicNumbers T.R T.Ω c.1).symm) fun j => by simp [θ])
  let _ := θ.toAlgebra
  let _ := ((T.ι.comp (m.A V ⊤).subtype).comp θ).toAlgebra
  have : IsScalarTower (MvPolynomial σ O) (m.A V ⊤) T.Ω := .of_algebraMap_eq fun _ => rfl
  have : Algebra.IsIntegral (MvPolynomial σ O) (m.A V ⊤) := ⟨fun a =>
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom _ (m.A V ⊤) T.Ω) ((IsFractionRing.injective T.R T.Ω).comp Subtype.val_injective)).mp
      (polynomial_rings_prop_lem_1192 fun U hU => pull hz T.ι U (fun c hc => (congrArg (T.ι ·.1) (h_step_hyp_31266 ⟨c, hc⟩)).subst (hU (.C ⟨c, hc⟩)))
        (fun j => (congrArg (T.ι ·.1) (MvPolynomial.eval₂Hom_X' o _ j)).subst (hU (.X j))) isIntegral_algebraMap)⟩
  have gen : ∀ Q : Ideal (m.A V ⊤), m.coreArithmeticDef_62 V ⊤ ≤ Q ↔ RingHom.ker (MvPolynomial.map (IsLocalRing.residue O)) ≤ Q.comap θ := fun Q => by
    rw [MvPolynomial.ker_map, Ideal.map_le_iff_le_comap]
    refine Ideal.span_le.trans ⟨fun h c hc => (h_step_hyp_31266 c).symm.subst (h ⟨c, (val_iff_lem_68 V _ _).mp ((val_lt_of_mvpoly_poly_lem_10 c).mp hc), rfl⟩), ?_⟩
    rintro h a ⟨b, hb, e⟩
    exact ((h_step_hyp_31266 ⟨b, (V.valuation_le_one_iff _).mp hb.le⟩).trans (Subtype.ext e.symm : _ = a)).subst (motive := (· ∈ Q))
      (h ((val_lt_of_mvpoly_poly_lem_10 (⟨b, (V.valuation_le_one_iff _).mp hb.le⟩ : O)).mpr ((val_iff_lem_68 V _ _).mpr hb)))
  refine ⟨fun h => ?_, fun h => ⟨fun c hc => ?_, fun q hq => ?_⟩⟩
  · have mem : ∀ a : m.A V ⊤, T.ι a.1 ∈ w := fun a => pull hz T.ι w
      (fun c hc => by simpa [Algebra.smul_def, ← IsScalarTower.algebraMap_apply] using h.torusFourierDef ((mvpoly_poly_mem_lem_18 0).1.smul (c := c) hc))
      (fun j => by simpa using h.torusFourierDef (q := .X j) (mvpoly_poly_mem_lem_18 _).1) isIntegral_algebraMap
    set Q := (IsLocalRing.maximalIdeal w).comap ((T.ι.comp (m.A V ⊤).subtype).codRestrict w.toSubring mem : _ →+* w)
    have k : ∀ a, a ∈ Q ↔ w.valuation (T.ι a.1) < 1 := fun a => w.valuation_lt_one_iff ⟨_, mem a⟩
    have le : m.coreArithmeticDef_62 V ⊤ ≤ Q := Ideal.span_le.mpr fun a ⟨b, hb, e⟩ => (k a).mpr (by
      rw [e, ← IsScalarTower.algebraMap_apply]; exact h.1 b ((val_iff_lem_68 V _ _).mpr hb))
    refine fun a => ⟨mem a, (k a).symm.trans (SetLike.ext_iff.mp (le.eq_or_lt.resolve_right fun lt =>
      (Ideal.IsIntegral.under_lt_under (R := MvPolynomial σ O) lt).not_ge fun q hq => (gen _).mp le_rfl (by_contra fun n => ?_)) a).symm⟩
    exact ((k _).mp hq).ne ((congrArg w.valuation (val_fld_4770 q)).trans (h.2 _ (mvpoly_poly_coeff_iff_lem_12.mpr n)))
  · rw [IsScalarTower.algebraMap_apply AlgebraicNumbers T.R T.Ω]
    exact (h (o ⟨c, (O.valuation_le_one_iff _).mp hc.le⟩)).2.mpr (Ideal.subset_span ⟨c, (val_iff_lem_68 V _ _).mp hc, rfl⟩)
  · obtain ⟨q, rfl⟩ := mvpoly_poly_coeff_iff_lem_6.mp hq.1
    have := RingHom.ker_isPrime (MvPolynomial.map (σ := σ) (IsLocalRing.residue O))
    obtain ⟨Q, -, e⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := m.A V ⊤)
      (RingHom.ker (MvPolynomial.map (σ := σ) (IsLocalRing.residue O))) fun r hr => by
        have := val_fld_4770 r
        rw [show θ r = 0 from hr, Subring.coe_zero, map_zero, eq_comm, map_eq_zero_iff _ hx,
          map_eq_zero_iff _ (MvPolynomial.map_injective _ Subtype.val_injective)] at this
        exact this ▸ zero_mem _
    rw [← val_fld_4770]
    exact le_antisymm ((w.valuation_le_one_iff _).mpr (h _).1) (not_lt.mp fun l =>
      mvpoly_poly_coeff_iff_lem_12.mp hq (e.le ((gen Q).mpr e.ge ((h _).2.mp l))))

omit hz in
theorem derivSumDef (convexMeasureDef_422 : SchemesCurvesNs.IsFinrankEqPred26) : IsConvexMeasureExistsPred152 := by
  intro T m V K π s p hp _ hG hC A _ _ hE w w' hw hw' f hf h0
  obtain ⟨ev, ⟨γ, hγ⟩, -⟩ := convexMeasureDef_422 T
  obtain ⟨hx, hz, -⟩ := hG.core_arithmetic_eq_lem_22208
  have xA : ∀ j, (π.map (Int.cast : ℤ → T.R) *ᵥ m.z) j ∈ m.A V ⊤ := fun j => sum_mem fun i _ => mul_mem (intCast_mem _ _) (zmodZmodDef_140 i)
  have matrixLinearDef_1328 : ∀ j, (⟨_, xA j⟩ : m.A V ⊤) ∈ (CutOutInWeight m V f).radical := fun j => by
    convert sum_mem fun i (_ : i ∈ Finset.univ) => Ideal.mul_mem_left _ (π j i : m.A V ⊤) (artin_galois_mem_lem_1342 hG hC hE hf i) using 1
    exact Subtype.ext (by simp [mulVec, dotProduct])
  have core_arithmetic_eq_zero_lem_944 : ∀ j, T.PolynomialRingsNs64 1 ((π.map (Int.cast : ℤ → T.R) *ᵥ m.z) j) := fun j t y => by
    have := fun i => m.matrix_linear_mem_lem_1776 i t y
    simp only [mulVec, dotProduct, map_sum, map_mul, map_apply, map_intCast, Finset.mul_sum] at this ⊢
    exact Finset.sum_congr rfl fun i _ => by rw [this, mul_left_comm]
  generalize π.map (Int.cast : ℤ → T.R) *ᵥ m.z = x at *
  let _ : Algebra AlgebraicNumbers T.Ω := (T.ι.comp (algebraMap AlgebraicNumbers T.R)).toAlgebra
  have : IsScalarTower AlgebraicNumbers T.R T.Ω := .of_algebraMap_eq fun _ => rfl
  have : IsAlgClosed AlgebraicNumbers := (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed
  have hX : AlgebraicIndependent AlgebraicNumbers fun j => T.ι (x j) :=
    hx.map' (f := IsScalarTower.toAlgHom AlgebraicNumbers T.R T.Ω) (IsFractionRing.injective _ _)
  have subsetLogPrice := artin_galois_iff_of_prime_lem_4 hz hX xA hG.mvpoly_poly_ideal_eq_zero_lem_18
  let δ : _ → T.R →+* T.Ω := fun i => (Polynomial.eval₂RingHom T.ι (T.ι (x i))⁻¹).comp γ
  have h_step_hyp_32164 : ∀ i j, δ i (x j) = T.ι (x j) / T.ι (x i) := fun i j => by simp [δ, poly_eq_lem_156 ev hγ (core_arithmetic_eq_zero_lem_944 j), div_eq_mul_inv]
  have h_step_hyp_36564 : ∀ i c, δ i (algebraMap AlgebraicNumbers T.R c) = algebraMap AlgebraicNumbers T.Ω c := fun i c =>
    (congrArg (Polynomial.eval₂RingHom _ _) (γ.commutes c)).trans (Polynomial.eval₂_C ..)
  have h_step_hyp_39606 : ∀ i U, m.PolynomialRingsNs106 V U → ∀ g, IsIntegral (m.A V ⊤) g → U.valuation (T.ι g) < 1 → U.valuation (δ i g) < 1 :=
    fun i U hU g hg l => by
      have u : U.valuation (T.ι (x i)) = 1 := by simpa using ((subsetLogPrice U).mpr hU).2 (.X i) (mvpoly_poly_mem_lem_18 _)
      refine (congrArg U.valuation (Polynomial.eval₂_eq_sum_range ..)).trans_lt (U.valuation.map_sum_lt one_ne_zero fun j _ => ?_)
      rw [map_mul, map_pow, map_inv₀, u, inv_one, one_pow, mul_one]
      exact coeff_val_lt_lem ev hγ hU hg l j
  choose N b bi hb using matrixLinearDef_1328
  have H : ∀ U, m.PolynomialRingsNs106 V U → ∀ i, (U.valuation (T.ι f) < 1 → U.valuation (δ i (b i)) < 1) ∧
      (¬ U.valuation (T.ι f) < 1 → U.valuation (δ i (b i) - 1) < 1) := fun U hU i =>
    ⟨fun k => h_step_hyp_39606 i U hU _ (bi i) ((hb i U hU).1 k), fun k => by
      have := h_step_hyp_39606 i U hU (b i - x i ^ N i) ((bi i).sub ((isIntegral_algebraMap (x := (⟨x i, xA i⟩ : m.A V ⊤))).pow _)) ((hb i U hU).2 k)
      rwa [map_sub, map_pow, h_step_hyp_32164, div_self (hX.ne_zero i), one_pow] at this⟩
  by_contra n
  have := artin_galois_prop_of_val_lem_10 (V := V.comap (algebraMap AlgebraicNumbers ℂ)) hX (p := p) (Nat.cast_ne_zero.mpr hp.ne_zero) ((val_iff_lem_68 V _ _).mpr (by simpa using hG.polynomial_rings_eq_zero_of_inj_lem_4.1))
    (fun c hc => core_arithmetic_eq_lem_94 _ hc) (fun i => δ i (b i)) (fun i => polynomial_rings_prop_lem_1192 fun U hU => pull hz (δ i) U
      (fun c hc => h_step_hyp_36564 i c ▸ hU ⟨_, Subring.subset_closure (.inl ⟨c, hc, rfl⟩)⟩)
      (fun j => h_step_hyp_32164 i j ▸ hU ⟨_, Subring.subset_closure (.inr ⟨j, rfl⟩)⟩) (bi i)) 0 (fun U hU => by
        have H := H U ((subsetLogPrice U).mp hU)
        by_cases k : U.valuation (T.ι f) < 1
        · exact ⟨U.valuation.map_sub_lt (by rw [map_pow]; exact pow_lt_one₀ zero_le' ((H 0).1 k) two_ne_zero) ((H 0).1 k),
            fun j => U.valuation.map_sub_lt ((H 0).1 k) ((H j).1 k)⟩
        · refine ⟨?_, fun j => by simpa using U.valuation.map_sub_lt ((H 0).2 k) ((H j).2 k)⟩
          convert U.valuation.map_add_lt (x := (δ 0 (b 0) - 1) ^ 2)
            (by rw [map_pow]; exact pow_lt_one₀ zero_le' ((H 0).2 k) two_ne_zero) ((H 0).2 k) using 2
          ring) ((subsetLogPrice w).mpr hw) ((subsetLogPrice w').mpr hw') ((H w hw 0).1 h0)
  simpa using w'.valuation.map_sub_lt this ((H w' hw' 0).2 n)

end PureShimura.ArtinGaloisNs1350.ArtinGaloisNs1410
