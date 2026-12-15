import Proofs.CoreArithmetic.SmoothCurveCoreArithmeticStruct160

noncomputable section

namespace Arithmetic2.SmoothCurve

open MilnorWood

namespace SchemesCurvesNs728

open Polynomial

theorem witt_subspace_le_lem_240 {R K : Type} [CommRing R] [Field K] [Algebra R K] (W : ValuationSubring K)
    (hR : ∀ r, algebraMap R K r ∈ W) {φ : K} (hφ : φ ∈ W) {f : K} (hf : f ∈ convex_measure_eq_lem_122 R φ) :
    f ∈ W := by
  have hS' : ∀ s ∈ Algebra.adjoin R {φ}, s ∈ W := by
    intro s hs
    induction hs using Algebra.adjoin_induction with
    | mem x hx => rw [Set.mem_singleton_iff.mp hx]; exact hφ
    | algebraMap r => exact hR r
    | add x y _ _ hx hy => exact W.add_mem _ _ hx hy
    | mul x y _ _ hx hy => exact W.mul_mem _ _ hx hy
  have hS : ∀ s : Algebra.adjoin R {φ}, (s : K) ∈ W := fun s => hS' s.1 s.2
  have hint : IsIntegral (Algebra.adjoin R {φ}) f := hf
  obtain ⟨p, hp, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := hint
  let g : Algebra.adjoin R {φ} →+* W :=
    { toFun := fun s => ⟨s, hS s⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hW : IsIntegral W f := by
    refine ⟨p.map g, hp.map g, ?_⟩
    rw [eval₂_map]
    exact matrix_linear_eq_of_mvpoly_poly_lem_12
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hW
  rw [← hy]
  exact y.2

theorem witt_subspace_mem_lem_512 {R K : Type} [CommRing R] [Field K] [Algebra R K] (t : K) : t ∈ convex_measure_eq_lem_122 R t := by
  show IsIntegral (Algebra.adjoin R {t}) t
  have : t = algebraMap (Algebra.adjoin R {t}) K ⟨t, Algebra.subset_adjoin rfl⟩ := rfl
  rw [this]
  exact isIntegral_algebraMap

theorem mvpoly_poly_val_iff_lem {K : Type} [Field K] (W : ValuationSubring K) {f : K} (hf : f ≠ 0) :
    W.valuation f < 1 ↔ f⁻¹ ∉ W := by
  rw [← W.valuation_le_one_iff, map_inv₀, not_le]
  have h0 : 0 < W.valuation f := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hf)
  rw [one_lt_inv₀ h0]

theorem val_eq_lem {K : Type} [Field K] (W : ValuationSubring K) {f : K} (hf : f ≠ 0)
    (h1 : f ∈ W) (h2 : f⁻¹ ∈ W) : W.valuation f = 1 := by
  refine le_antisymm ((W.valuation_le_one_iff f).mpr h1) ?_
  have h := (W.valuation_le_one_iff _).mpr h2
  rw [map_inv₀] at h
  have h0 : 0 < W.valuation f := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hf)
  exact (inv_le_one₀ h0).mp h

theorem mvpoly_poly_eq_of_irred_lem {R K : Type} [CommRing R] [Field K] [Algebra R K] (A : Subalgebra R K)
    (W : ValuationSubring K) (h : ∀ f ∈ A, f ∈ W) :
    ∃ p : PrimeSpectrum A, ∀ f : A, f ∈ p.asIdeal ↔ W.valuation f.1 < 1 := by
  let g : A →+* W :=
    { toFun := fun f => ⟨f.1, h f.1 f.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  refine ⟨⟨Ideal.comap g (IsLocalRing.maximalIdeal W), inferInstance⟩, fun f => ?_⟩
  exact W.valuation_lt_one_iff (g f)

theorem artin_galois_eq_lem_9116 {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] LaurentSeries k)
    {f : K} (hf : f ≠ 0) : (j f⁻¹).order = -(j f).order := by
  have h1 : j f ≠ 0 := (map_ne_zero j).mpr hf
  have h2 : j f⁻¹ ≠ 0 := (map_ne_zero j).mpr (inv_ne_zero hf)
  have h := HahnSeries.order_mul h1 h2
  rw [← map_mul, mul_inv_cancel₀ hf, map_one, HahnSeries.order_one] at h
  omega

end SchemesCurvesNs728

open SchemesCurvesNs728 in
theorem SchemesCurvesNs728 : IsCoreArithmeticEqPred1916 := by
  intro hB h_step_hyp_56438 h_step_hyp_52528 h_step_hyp_46990 hV h_finrank_le_hyp_18 h_eq_hyp_2758 hGE F _ _ P w O j hO hj hW
  obtain ⟨V, φ, hfoc, J, matrix_eq_zero_lem_168, hfin, hunr⟩ := hW
  obtain ⟨h_witt_le_hyp, hoff, h_step_hyp_30152⟩ := hfoc
  have h_eq_hyp_6974 := hB.words' F P.C
  have hgen : IsFinrankEventuallyPred F P.C.field P.C.genus := h_eq_hyp_6974.2.2.1
  have ht : ∃ t, (j t).order = 1 := hj.1
  have h_ne_zero_hyp_34 : (φ : P.C.field) ≠ 0 := by
    intro h; rw [h, map_zero, HahnSeries.order_zero] at h_step_hyp_30152; exact lt_irrefl _ h_step_hyp_30152
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (j φ).order = -(n : ℤ) := ⟨(-(j φ).order).toNat, by omega⟩
  obtain ⟨matrix_linear_mem_lem_1702, -, h_step_hyp_62656⟩ := h_step_hyp_56438 F P.C.field P.C.genus j hgen ht φ n hoff hn (by omega)
  obtain ⟨G⟩ := hB.val_fld_762 (↥O) P.C.field φ h_ne_zero_hyp_34
  have matrix_linear_exists_of_surj_lem := h_step_hyp_52528 F P.C.field P.C.genus w O j hO hgen ht V φ h_witt_le_hyp
  obtain ⟨hpr, polynomial_rings_eq_of_mvpoly_poly_lem_560⟩ := hB.val_fld_2732 (↥O) P.C.field φ G h_ne_zero_hyp_34
  have h_eq_hyp_288 := hpr fun ψ h => (matrix_linear_exists_of_surj_lem ψ h).2
  have h_step_hyp_40010 := polynomial_rings_eq_of_mvpoly_poly_lem_560 fun ψ h => (matrix_linear_exists_of_surj_lem ψ h).1
  obtain ⟨i, hpb, hgi⟩ := h_finrank_le_hyp_18 F P.C O φ G matrix_linear_mem_lem_1702
  obtain ⟨h_step_hyp_26536, -, nat_deg_eq_of_mvpoly_poly_lem_12, s, hs⟩ :=
    h_step_hyp_46990 F P.C.field P.C.genus w O j hO hgen ht V φ ⟨h_witt_le_hyp, hoff, h_step_hyp_30152⟩
  obtain ⟨h_mem_hyp_1504, e, he⟩ := hB.val_fld_5968 F P.C
  have h_eq_hyp_1750 : ∀ (y : P.C.X) (W : ValuationSubring P.C.field), W.toSubring = localRing y →
      W = (e y).1 := fun y W h => ValuationSubring.toSubring_injective (h.trans (he y).1.symm)
  have mvpoly_poly_supp_mem_lem_114 : ∀ (a : O) (f : P.C.field), (a • f : P.C.field) = algebraMap F P.C.field a * f :=
    fun a f => rfl
  have hvc : ∀ (y : P.C.X) (a : F), a ≠ 0 → (e y).1.valuation (algebraMap F P.C.field a) = 1 :=
    fun y a ha => val_eq_lem _ ((map_ne_zero _).mpr ha) ((e y).2 a)
      (by rw [← map_inv₀]; exact (e y).2 _)
  have het : Algebra.Etale O (convex_measure_eq_lem_122 O (φ : P.C.field) ⧸ J) := by
    have h_step_hyp_50694 : Submodule.torsion O (convex_measure_eq_lem_122 O (φ : P.C.field) ⧸ J) = ⊥ := by
      rw [eq_bot_iff]
      rintro m ⟨⟨a, ha⟩, hm⟩
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective m
      rw [Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem, matrix_eq_zero_lem_168]
      have ha0 : a ≠ 0 := nonZeroDivisors.ne_zero ha
      have hab : a • b ∈ J := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]; exact hm
      rw [matrix_eq_zero_lem_168] at hab
      intro Q hQ
      have h := hab Q hQ
      obtain ⟨y, -, hy⟩ := hQ
      rw [h_eq_hyp_1750 y Q hy] at h ⊢
      have h2 : ((a • b : convex_measure_eq_lem_122 O (φ : P.C.field)) : P.C.field) = algebraMap F P.C.field a * b :=
        rfl
      rw [h2, map_mul, hvc y a (by simpa using ha0), one_mul] at h
      exact h
    have : Module.Flat O (convex_measure_eq_lem_122 O (φ : P.C.field) ⧸ J) :=
      Module.Flat.flat_iff_torsion_eq_bot_of_isBezout.mpr h_step_hyp_50694
    have : Module.Free O (convex_measure_eq_lem_122 O (φ : P.C.field) ⧸ J) := Module.free_of_flat_of_isLocalRing
    have : Module.FinitePresentation O (convex_measure_eq_lem_122 O (φ : P.C.field) ⧸ J) :=
      Module.finitePresentation_of_projective _ _
    exact Algebra.Etale.of_formallyUnramified_of_flat
  have hs0 : ∀ b : convex_measure_eq_lem_122 O (φ : P.C.field)⁻¹, b.1 = (φ : P.C.field)⁻¹ → s b = 0 := by
    intro b hb
    have h0 : (j (φ : P.C.field)⁻¹).coeff 0 = 0 := by
      apply HahnSeries.coeff_eq_zero_of_lt_order
      rw [artin_galois_eq_lem_9116 j h_ne_zero_hyp_34]
      omega
    apply Subtype.ext
    rw [(hs b).2, hb, h0]
    rfl
  obtain ⟨Z, z, hz, hzt, IsConvexMeasureExistsPred82⟩ := hGE O P.C.field φ G J s h_ne_zero_hyp_34 hfin het hs0
  refine ⟨G.X, Z, G.t, i, z, h_step_hyp_40010, h_eq_hyp_288, hpb, hz, hzt, ?_⟩
  set K := P.C.field with h_step_hyp_26958
  have hx : ∀ f, f ∈ (e P.x.polynomial_rings_prop_lem_22).1 ↔ 0 ≤ (j f).order := fun f =>
    ((hj.2 f).trans (by rw [← (he P.x.polynomial_rings_prop_lem_22).1]; exact Iff.rfl)).symm
  have h_step_hyp_61662 : ∀ (y : P.C.X) (r : O), algebraMap O K r ∈ (e y).1 := fun y r => (e y).2 (r : F)
  have h_eq_hyp_9320 := hB.prime_abs_eq_lem F K P.C.genus j hgen ht
  have h_step_hyp_61310 : ∀ y : P.C.X, (∀ f ∈ (e y).1, 0 ≤ (j f).order) → y = P.x.polynomial_rings_prop_lem_22 := by
    intro y hy
    apply e.injective
    apply Subtype.ext
    apply le_antisymm
    · intro f hf; exact (hx f).mpr (hy f hf)
    · intro f hf; exact h_eq_hyp_9320.2 (e y).1 (e y).2 hy f ((hx f).mp hf)
  have h_step_hyp_10300 : ∀ y : P.C.X, y ≠ P.x.polynomial_rings_prop_lem_22 → (φ : K) ∈ (e y).1 := by
    intro y hy
    apply hoff (e y).1 (e y).2
    by_contra hc
    exact hy (h_step_hyp_61310 y fun f hf => not_lt.mp fun h => hc ⟨f, hf, h⟩)
  ext y
  simp only [Set.mem_preimage, Set.mem_insert_iff, Finset.mem_coe]
  rw [IsConvexMeasureExistsPred82]
  have hgp := h_eq_hyp_2758 F P.C O φ G i hpb.w hgi y (e y).1 (he y).1
  constructor
  · rintro (⟨p, h_step_hyp_17242, hyp⟩ | ⟨p, mvpoly_poly_submodule_exists_lem_6, hyp⟩)
    · right
      obtain ⟨h_mem_hyp_2224, hpW⟩ := (hgp.1 p).mp hyp
      have hq : ∀ y' ∈ P.Δ, ∃ q : Ideal (convex_measure_eq_lem_122 O (φ : K)),
          ∀ f, f ∈ q ↔ (e y').1.valuation f.1 < 1 := by
        intro y' hy'
        obtain ⟨q, hq⟩ := mvpoly_poly_eq_of_irred_lem _ _
          (fun f hf => witt_subspace_le_lem_240 _ (h_step_hyp_61662 y') (h_step_hyp_10300 y' (fun h => P.off (h ▸ hy'))) hf)
        exact ⟨q.asIdeal, hq⟩
      choose! q hq using hq
      have hinf : P.Δ.inf q ≤ p.asIdeal := by
        refine le_trans ?_ h_step_hyp_17242
        intro f hf
        rw [Submodule.mem_finsetInf] at hf
        rw [matrix_eq_zero_lem_168]
        rintro Q ⟨y', hy', hQ⟩
        rw [h_eq_hyp_1750 y' Q hQ]
        exact (hq y' hy' f).mp (hf y' hy')
      obtain ⟨y', hy', hqp⟩ := (Ideal.IsPrime.inf_le' p.isPrime).mp hinf
      have hne' : y' ≠ P.x.polynomial_rings_prop_lem_22 := fun h => P.off (h ▸ hy')
      have hφ' := h_step_hyp_10300 y' hne'
      have hfd := (hB.val_fld_3932 F K h_mem_hyp_1504).1 φ matrix_linear_mem_lem_1702
      obtain ⟨-, h_step_hyp_23908, hden, -, -⟩ := hB.closure F K φ matrix_linear_mem_lem_1702 hfd
      have h_step_hyp_20722 : IsDedekindDomain (convex_measure_eq_lem_122 F (φ : K)).toSubring := h_step_hyp_23908
      have h_step_hyp_16372 : IsFractionRing (convex_measure_eq_lem_122 F (φ : K)).toSubring K := by
        refine IsFractionRing.of_field _ K fun z => ?_
        obtain ⟨c, hc, hc0, hcz⟩ := hden z
        have h_step_hyp_61688 : c ∈ convex_measure_eq_lem_122 F (φ : K) := by
          show IsIntegral (Algebra.adjoin F {(φ : K)}) c
          have : c = algebraMap (Algebra.adjoin F {(φ : K)}) K ⟨c, hc⟩ := rfl
          rw [this]
          exact isIntegral_algebraMap
        refine ⟨⟨c * z, hcz⟩, ⟨c, h_step_hyp_61688⟩, ?_⟩
        show z = c * z / c
        exact (mul_div_cancel_left₀ z hc0).symm
      have h_step_hyp_50560 := (hB.val_fld_2674 K (convex_measure_eq_lem_122 F (φ : K)).toSubring h_step_hyp_20722 h_step_hyp_16372).2.2
      have h_le_hyp_7178 : ((convex_measure_eq_lem_122 F (φ : K)).toSubring : Set K) ⊆ (e y).1 :=
        fun f hf => witt_subspace_le_lem_240 _ (e y).2 h_mem_hyp_2224 hf
      have h_subset_hyp_132 : ((convex_measure_eq_lem_122 F (φ : K)).toSubring : Set K) ⊆ (e y').1 :=
        fun f hf => witt_subspace_le_lem_240 _ (e y').2 hφ' hf
      have hle : (e y).1 ≤ (e y').1 := by
        intro f hf
        obtain ⟨t, htA, core_arithmetic_eq_lem_1284, htf⟩ := (h_step_hyp_50560 (e y).1 h_le_hyp_7178).1 f hf
        obtain ⟨a, ha0, hat⟩ := nat_deg_eq_of_mvpoly_poly_lem_12 t htA
        have h_ne_zero_hyp_982 : (a : F) ≠ 0 := by simpa using ha0
        have hnot : ¬ (e y').1.valuation (a • t) < 1 := by
          intro hlt
          have h3 := (hpW _).mp (hqp ((hq y' hy' ⟨_, hat⟩).mpr hlt))
          change (e y).1.valuation (a • t) < 1 at h3
          rw [mvpoly_poly_supp_mem_lem_114, map_mul, hvc y _ h_ne_zero_hyp_982, one_mul, core_arithmetic_eq_lem_1284] at h3
          exact lt_irrefl _ h3
        rw [mvpoly_poly_supp_mem_lem_114, map_mul, hvc y' _ h_ne_zero_hyp_982, one_mul] at hnot
        have matrix_linear_exists_lem_1318 : t ≠ 0 := by rintro rfl; simp at core_arithmetic_eq_lem_1284
        have h_mem_hyp_448 : t ∈ (e y').1 := h_subset_hyp_132 htA
        have h_val_eq_hyp_8 : (e y').1.valuation t = 1 :=
          le_antisymm (((e y').1.valuation_le_one_iff _).mpr h_mem_hyp_448) (not_lt.mp hnot)
        have hf' : f = t⁻¹ * (t * f) := by field_simp
        show f ∈ (e y').1
        rw [← ValuationSubring.valuation_le_one_iff, hf', map_mul, map_inv₀, h_val_eq_hyp_8, inv_one,
          one_mul, ValuationSubring.valuation_le_one_iff]
        exact h_subset_hyp_132 htf
      have h_ne_hyp_332 : (e y').1 ≠ ⊤ := ((hV F P.C y' (e y').1 (he y').1).2.1).mp (P.closed y' hy')
      have h_nonempty_hyp_16 : (e y).1 ≠ ⊤ := fun h => h_ne_hyp_332 (top_le_iff.mp (h ▸ hle))
      have matrix_linear_eq_lem_10524 := ((h_step_hyp_50560 (e y).1 h_le_hyp_7178).2 h_nonempty_hyp_16).2
      have h_step_hyp_848 : (e y).1 = (e y').1 := by
        by_contra hneq
        exact h_ne_hyp_332 (matrix_linear_eq_lem_10524.2 _ (lt_of_le_of_ne hle hneq))
      rw [e.injective (Subtype.ext h_step_hyp_848)]
      exact hy'
    · left
      obtain ⟨h_mem_hyp_2224, hpW⟩ := (hgp.2 p).mp hyp
      by_contra coeff_ne_zero_of_val_lem
      have hb : (φ : K)⁻¹ ∈ convex_measure_eq_lem_122 O (φ : K)⁻¹ := witt_subspace_mem_lem_512 _
      have h1 := (hpW ⟨_, hb⟩).mp (mvpoly_poly_submodule_exists_lem_6 (hs0 ⟨_, hb⟩ rfl))
      rw [mvpoly_poly_val_iff_lem _ (inv_ne_zero h_ne_zero_hyp_34), inv_inv] at h1
      exact h1 (h_step_hyp_10300 y coeff_ne_zero_of_val_lem)
  · rintro (rfl | hy)
    · right
      have hinv : (φ : K)⁻¹ ∈ (e P.x.polynomial_rings_prop_lem_22).1 := by
        rw [hx, artin_galois_eq_lem_9116 j h_ne_zero_hyp_34]; omega
      obtain ⟨p, hp⟩ := mvpoly_poly_eq_of_irred_lem _ _ (fun f hf => witt_subspace_le_lem_240 _ (h_step_hyp_61662 _) hinv hf)
      refine ⟨p, ?_, (hgp.2 p).mpr ⟨hinv, hp⟩⟩
      intro b hb
      rw [hp]
      rw [RingHom.mem_ker] at hb
      have h0 := (hs b).2
      rw [hb] at h0
      by_cases polynomial_rings_eq_lem_496 : (b : K) = 0
      · rw [polynomial_rings_eq_lem_496, map_zero]; exact zero_lt_one
      rw [mvpoly_poly_val_iff_lem _ polynomial_rings_eq_lem_496, hx, artin_galois_eq_lem_9116 j polynomial_rings_eq_lem_496, not_le, neg_lt_zero]
      rcases (hs b).1.lt_or_eq with h | h
      · exact h
      · exfalso
        have h_step_hyp_15650 : j b ≠ 0 := (map_ne_zero j).mpr polynomial_rings_eq_lem_496
        apply h_step_hyp_15650
        rw [← HahnSeries.coeff_order_eq_zero, ← h, ← h0]
        rfl
    · left
      have coeff_ne_zero_of_val_lem : y ≠ P.x.polynomial_rings_prop_lem_22 := fun h => P.off (h ▸ hy)
      have h_mem_hyp_2224 := h_step_hyp_10300 y coeff_ne_zero_of_val_lem
      obtain ⟨p, hp⟩ := mvpoly_poly_eq_of_irred_lem _ _ (fun f hf => witt_subspace_le_lem_240 _ (h_step_hyp_61662 y) h_mem_hyp_2224 hf)
      refine ⟨p, ?_, (hgp.1 p).mpr ⟨h_mem_hyp_2224, hp⟩⟩
      intro f hf
      rw [hp]
      exact (matrix_eq_zero_lem_168 f).mp hf _ ⟨y, hy, (he y).1⟩


end Arithmetic2.SmoothCurve
