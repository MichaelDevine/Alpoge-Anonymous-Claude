import Proofs.CoreArithmetic.CoreArithmeticNs3354CoreArithmeticExists

namespace Arithmetic2.CoreArithmeticNs50.CoreArithmeticNs2746
open ArtinGaloisNs1868.V IsLocalRing Polynomial CoreArithmeticNs806 CoreArithmeticNs3354

theorem ideal_prime_eq_zero_lem {R S : Type} [CommRing R] [CommRing S] [Algebra R S] [Algebra.IsIntegral R S] (q P : Ideal S) [q.IsPrime]
    [P.IsPrime] (le : q ≤ P) [IsIntegrallyClosed (R ⧸ q.under R)] (n : Ideal R) [n.IsPrime] (h1 : q.under R ≤ n)
    (h2 : n ≤ P.under R) : ∃ r : Ideal S, r.IsPrime ∧ q ≤ r ∧ r ≤ P ∧ r.under R = n := by
  have := Ideal.isPrime_map_quotientMk_of_isPrime le
  have := Ideal.isPrime_map_quotientMk_of_isPrime h1
  obtain ⟨r, h_eq_hyp_1870, _, o⟩ := (P.map (Ideal.Quotient.mk q)).exists_ideal_le_liesOver_of_le
    (p := n.map (Ideal.Quotient.mk (q.under R))) (q := (P.map (Ideal.Quotient.mk q)).under _)
    (Ideal.map_le_iff_le_comap.2 fun g hg => Ideal.mem_map_of_mem (Ideal.Quotient.mk q) (h2 hg))
  refine ⟨r.comap (Ideal.Quotient.mk q), inferInstance, Ideal.mk_ker.ge.trans (Ideal.ker_le_comap _),
    (Ideal.comap_mono h_eq_hyp_1870).trans (Ideal.comap_map_mk le).le, ?_⟩
  rw [← Ideal.comap_map_mk h1, o.over]
  rfl

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {U : ValuationSubring L} {φ : L}

theorem artin_galois_mem_of_mvpoly_poly_lem_90 (g : W[X]) : aeval φ (g.map W.subtype) ∈ tendsto_eq_lem_112 W.toSubring φ := by
  rw [aeval_eq_sum_range]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def, coeff_map]
  exact mul_mem (core_arithmetic_mem_lem_386 (g.coeff i).2) (pow_mem core_arithmetic_mem_lem_604 _)

variable (W φ) in
noncomputable def ev : W[X] →+* tendsto_eq_lem_112 W.toSubring φ :=
  ((aeval φ : K[X] →ₐ[K] L).toRingHom.comp (mapRingHom W.subtype)).codRestrict _ artin_galois_mem_of_mvpoly_poly_lem_90

theorem core_arithmetic_eq_lem_8418 (g : W[X]) : (ev W φ g : L) = aeval φ (g.map W.subtype) := rfl

theorem matrix_linear_eq_lem_2896 (c : W) : (ev W φ (C c) : L) = algebraMap K L c := by simp [core_arithmetic_eq_lem_8418]

theorem ideal_eq_lem_354 : (ev W φ X : L) = φ := by simp [core_arithmetic_eq_lem_8418]

theorem tensor_liouville_le_lem_100 : (ev W φ).IsIntegral := fun b => by
  obtain ⟨p, pm, polynomialRingsDef_452⟩ := core_arithmetic_iff_lem_894.1 b.2
  have : gen W.toSubring {φ} ≤ ((Subring.subtype _).comp (ev W φ)).range :=
    ideal_eventually_lem.2 ⟨fun a ha => ⟨C ⟨a, ha⟩, matrix_linear_eq_lem_2896 _⟩, Set.singleton_subset_iff.2 ⟨X, ideal_eq_lem_354⟩⟩
  obtain ⟨q, e, -, injDef_100⟩ := lifts_and_natDegree_eq_and_monic (f := (Subring.subtype _).comp (ev W φ))
    ((lifts_iff_coeff_lifts _).2 fun n => by rw [coeff_map]; exact this (p.coeff n).2) (pm.map (algebraMap _ L))
  refine ⟨q, injDef_100, Subtype.ext ((hom_eval₂ q (ev W φ) (Subring.subtype _) b).trans ?_)⟩
  rw [← eval_map, e, eval_map]
  exact polynomialRingsDef_452

theorem matrix_linear_dvd_of_ideal_prime_lem (V : Comp2 L W) (matrix_linear_iff_lem_784 : φ ∈ V.V) (tr : Transcendental K φ)
    (h : ∀ x, ∃ a : K, V.V.valuation x = V.V.valuation (algebraMap K L a))
    (hp : ∀ p : K[X], aeval φ p ∈ V.V → ∀ n, p.coeff n ∈ W) (g : W[X]) :
    ∃ c : W, C c ∣ g ∧ V.V.valuation (ev W φ g) = V.V.valuation (ev W φ (C c)) := by
  rcases eq_or_ne g 0 with rfl | matrixLinearDef_936
  · exact ⟨0, by simp, by simp⟩
  obtain ⟨a, ha⟩ := h (ev W φ g)
  have convexMeasureDef_756 : a ∈ W := (V.above a).1 ((V.V.valuation_le_one_iff _).1
    (ha ▸ (V.V.valuation_le_one_iff _).2 (artin_galois_le_lem_1992 V.above matrix_linear_iff_lem_784 (ev W φ g).2)))
  have a0 : a ≠ 0 := fun e => tr ⟨g.map W.subtype, (Polynomial.map_ne_zero_iff W.subtype_injective).2 matrixLinearDef_936,
    by simpa [e, core_arithmetic_eq_lem_8418] using ha⟩
  refine ⟨⟨a, convexMeasureDef_756⟩, (C_dvd_iff_dvd_coeff _ _).2 fun i => ?_, by rw [matrix_linear_eq_lem_2896, ha]⟩
  have := hp (g.map W.subtype * C a⁻¹) (by
    rw [map_mul, aeval_C, map_inv₀, ← div_eq_mul_inv, val_iff_lem_202 _ (by simpa using a0), ← ha, core_arithmetic_eq_lem_8418]) i
  rw [coeff_mul_C, coeff_map] at this
  exact ⟨⟨_, this⟩, Subtype.ext (by
    change _ = a * ((g.coeff i : K) * a⁻¹)
    field_simp)⟩

def polynomial_rings_prop_lem_22 (hU : WittSubspaceWeightNs2 W U) (h : φ ∈ U) : Ideal (tendsto_eq_lem_112 W.toSubring φ) :=
  (maximalIdeal U).comap ((tendsto_eq_lem_112 W.toSubring φ).subtype.codRestrict U fun y => artin_galois_le_lem_1992 hU h y.2)

instance (hU : WittSubspaceWeightNs2 W U) (h : φ ∈ U) : (polynomial_rings_prop_lem_22 hU h).IsPrime := Ideal.comap_isPrime _ _

theorem val_iff_lem_100 {hU : WittSubspaceWeightNs2 W U} {h : φ ∈ U} {y} : y ∈ polynomial_rings_prop_lem_22 hU h ↔ U.valuation y < 1 := U.valuation_lt_one_iff _

variable (U) in
def small {T : ValuationSubring L} (hT : WittSubspaceWeightNs2 W T) (h : φ ∈ T) : Ideal (tendsto_eq_lem_112 W.toSubring φ) where
  carrier := {y | ∀ s ∈ den W U φ, T.valuation y < T.valuation s}
  zero_mem' s hs := by
    have s0 : s ≠ 0 := fun z => by simpa [z] using hs.2
    simpa [zero_lt_iff] using s0
  add_mem' a b s hs := T.valuation.map_add_lt (a s hs) (b s hs)
  smul_mem' c y a s hs := by
    rw [smul_eq_mul, Subring.coe_mul, map_mul]
    exact (mul_le_of_le_one_left' ((T.valuation_le_one_iff _).2 (artin_galois_le_lem_1992 hT h c.2))).trans_lt (a s hs)

instance {T : ValuationSubring L} (hT : WittSubspaceWeightNs2 W T) (h : φ ∈ T) : (small U hT h).IsPrime := by
  refine ⟨(Ideal.ne_top_iff_one _).2 fun c => (c 1 (one_mem _)).false, fun {x y} c => ?_⟩
  by_contra! d
  obtain ⟨s, hs⟩ := not_forall.1 d.1
  obtain ⟨t, ht⟩ := not_forall.1 d.2
  rw [Classical.not_imp, not_lt] at hs ht
  have := c _ (mul_mem hs.1 ht.1)
  rw [Subring.coe_mul, map_mul, map_mul] at this
  exact this.not_ge (mul_le_mul' hs.2 ht.2)

theorem tot_deg_exists_of_mvpoly_poly_lem_2 (z : PolynomialRingsStruct176) (hU : WittSubspaceWeightNs2 W U) (hφ : φ ∈ U) (V : Comp2 L W) (matrix_linear_iff_lem_784 : ConvexMeasureNs1152 K V.V φ)
    (G : ∀ g : W[X], ∃ c : W, C c ∣ g ∧ V.V.valuation (ev W φ g) = V.V.valuation (ev W φ (C c))) :
    ∃ T ∈ tot_deg_sum_prod_exists_lem W φ, core_arithmetic_eq_lem_236 W φ U ≤ T.V.toSubring ∧ ∀ t ∈ den W T.V φ, ∃ s ∈ den W U φ,
      V.V.valuation s ≤ V.V.valuation t := by
  let _ := (ev W φ).toAlgebra
  have : Algebra.IsIntegral W[X] (tendsto_eq_lem_112 W.toSubring φ) := ⟨tensor_liouville_le_lem_100⟩
  set q := small U V.above matrix_linear_iff_lem_784.1
  let p : Ideal W := (q.under W[X]).comap C
  have e : p.map C = q.under W[X] := le_antisymm Ideal.map_comap_le fun g hg => by
    obtain ⟨c, d, hc⟩ := G g
    exact Ideal.mem_of_dvd _ d (Ideal.mem_map_of_mem _ fun s hs => hc.ge.trans_lt (hg s hs))
  have : ValuationRing (W ⧸ p) := Function.Surjective.valuationRing _ Ideal.Quotient.mk_surjective
  have : IsIntegrallyClosed (W[X] ⧸ q.under W[X]) :=
    .of_equiv (p.polynomialQuotientEquivQuotientPolynomial.trans (Ideal.quotEquivOfEq e))
  have ne : ∀ {T : ValuationSubring L} (hT : WittSubspaceWeightNs2 W T) (h : φ ∈ T) (y : tendsto_eq_lem_112 W.toSubring φ),
      ¬ T.valuation y < 1 → (y : L) ∈ den W T φ := fun {T} hT h y hy =>
    ⟨y.2, ((T.valuation_le_one_iff _).2 (artin_galois_le_lem_1992 hT h y.2)).not_lt_iff_eq.1 hy⟩
  obtain ⟨r, _, submoduleMatrixMatrixDef_2, h_eq_hyp_1870, o⟩ := ideal_prime_eq_zero_lem q (polynomial_rings_prop_lem_22 hU hφ)
    (fun y hy => val_iff_lem_100.2 (by_contra fun c => (hy _ (ne hU hφ y c)).false)) ((polynomial_rings_prop_lem_22 V.above matrix_linear_iff_lem_784.1).under W[X])
    (Ideal.comap_mono fun y hy => val_iff_lem_100.2 (by simpa using hy 1 (one_mem _))) fun g hg => by
      obtain ⟨c, d, hc⟩ := G g
      refine Ideal.mem_of_dvd _ d ((val_iff_lem_100 (hU := hU) (h := hφ)).2 ?_)
      have := hc.ge.trans_lt ((val_iff_lem_100 (hU := V.above) (h := matrix_linear_iff_lem_784.1)).1 hg)
      rwa [matrix_linear_eq_lem_2896, coeff_val_iff_lem V.above, ← coeff_val_iff_lem hU, ← matrix_linear_eq_lem_2896 (φ := φ)] at this
  obtain ⟨T, le, ψ, h1, h2⟩ := (z L).1 (tendsto_eq_lem_112 W.toSubring φ) (AlgebraicClosure r.ResidueField)
    ((algebraMap r.ResidueField _).comp (algebraMap _ _))
  have hr : ∀ y : tendsto_eq_lem_112 W.toSubring φ, T.valuation y < 1 ↔ y ∈ r := fun y => by
    rw [← h2 ⟨y, le y.2⟩, h1, RingHom.comp_apply, _root_.map_eq_zero, Ideal.algebraMap_residueField_eq_zero]
  have hg : ∀ g, T.valuation (ev W φ g) < 1 ↔ V.V.valuation (ev W φ g) < 1 := fun g =>
    (hr _).trans ((SetLike.ext_iff.1 o g).trans (val_iff_lem_100 (hU := V.above) (h := matrix_linear_iff_lem_784.1)))
  have hT : WittSubspaceWeightNs2 W T := fun a => ⟨fun ha => by_contra fun c => by
    have := hg (C ⟨a⁻¹, (W.mem_or_inv_mem a).resolve_left c⟩)
    rw [matrix_linear_eq_lem_2896, val_iff_lem_274, val_iff_lem_274, map_inv₀, inv_inv, V.above] at this
    exact (this.2 (.inr c)).elim (fun z => c (by simp_all)) fun n => n ha, fun ha => le (core_arithmetic_mem_lem_386 ha)⟩
  have h_mem_hyp_332 : φ ∈ T := le core_arithmetic_mem_lem_604
  have matrix_linear_ne_zero_lem_350 : ConvexMeasureNs1152 K T φ := by_contra fun c => by
    obtain ⟨a, ha, l⟩ := polynomial_rings_prop_of_mvpoly_poly_lem_470 hT h_mem_hyp_332 c
    have := hg (X - C ⟨a, ha⟩)
    rw [map_sub, AddSubgroupClass.coe_sub, ideal_eq_lem_354, matrix_linear_eq_lem_2896] at this
    exact (matrix_linear_iff_lem_784.2 a).not_gt (this.1 l)
  refine ⟨⟨T, hT, φ, matrix_linear_ne_zero_lem_350⟩, matrix_linear_ne_zero_lem_350, by_contra fun c => ?_, fun t ht => by_contra fun c => ?_⟩
  · obtain ⟨s, hs, l⟩ := core_arithmetic_ne_zero_lem_692 hφ le c
    exact (val_iff_lem_100.1 (h_eq_hyp_1870 ((hr ⟨s, hs.1⟩).1 l))).ne hs.2
  · exact ((hr ⟨t, ht.1⟩).2 (submoduleMatrixMatrixDef_2 fun s hs => not_le.1 fun l => c ⟨s, hs, l⟩)).ne ht.2

end Arithmetic2.CoreArithmeticNs50.CoreArithmeticNs2746
