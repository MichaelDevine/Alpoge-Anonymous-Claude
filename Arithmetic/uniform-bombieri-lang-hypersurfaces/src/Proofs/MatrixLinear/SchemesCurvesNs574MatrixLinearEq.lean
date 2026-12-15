import Proofs.SchemesCurves.SchemesCurvesNs574SchemesCurvesEq
import Proofs.MatrixLinear.SchemesCurvesNs574MatrixLinearEqPart2
import Proofs.SchemesCurves.SchemesCurvesNs574FinrankPrimeEq
import Proofs.MatrixLinear.SchemesCurvesNs574MvpolyPoly850

namespace Arithmetic2.Hyperbolic.SchemesCurvesNs574

open MvPolynomial TensorProduct Arithmetic2.V.SchemeSetting

variable {k : Type} [Field k] {N : ℕ}

theorem matrix_linear_eq_of_mvpoly_poly_lem_52 {F : Type} [CommRing F] [Algebra k F]
    (φ : MvPolynomial (Fin N) k →ₐ[k] F) (b : Fin N) :
    mvpolyPolyDef_1198 φ (X b - 1) = Pi.single b 1 := by
  funext i
  by_cases h : i = b
  · subst h; simp [mvpolyPolyDef_1198, pderiv_X]
  · simp [mvpolyPolyDef_1198, pderiv_X, h, Ne.symm h]

theorem sum_eq_zero_of_mvpoly_poly_lem_26 {F : Type} [CommRing F] [Algebra k F] {G : MvPolynomial (Fin N) k}
    {e : ℕ} (hG : G.IsHomogeneous e) {z : Fin N → F} (hz : aeval z G = 0) :
    ∑ i, z i * mvpolyPolyDef_1198 (aeval z) G i = 0 := by
  have := congrArg (aeval z) hG.sum_X_mul_pderiv
  simpa [mvpolyPolyDef_1198, map_sum, hz] using this

theorem deriv_eq_of_mvpoly_poly_lem_130 {F : Type} [Field F] [Algebra k F] {G : MvPolynomial (Fin N) k}
    {e : ℕ} (hG : G.IsHomogeneous e) {y : Fin N → F} {b : Fin N} (hb : y b ≠ 0) :
    (fun i => aeval y (pderiv i G)) = (y b) ^ (e - 1) • mvpolyPolyDef_1198 (aeval ((y b)⁻¹ • y)) G := by
  funext i
  simp only [mvpolyPolyDef_1198, Pi.smul_apply, smul_eq_mul]
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_662 (hG.pderiv (i := i)), ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hb,
    one_pow, one_mul]

theorem finrank_submodule_eq_of_sum_lem {F : Type} [Field F] {ι : Type} (z v : Fin N → F)
    (w : ι → Fin N → F) (core_arithmetic_eq_lem_15176 : ∑ i, z i * v i ≠ 0) (hw : ∀ j, ∑ i, z i * w j i = 0) :
    Module.finrank F (Submodule.span F (insert v (Set.range w))) =
      Module.finrank F (Submodule.span F (Set.range w)) + 1 := by
  classical
  let f : (Fin N → F) →ₗ[F] F := ∑ i, z i • LinearMap.proj i
  have hf : ∀ u, f u = ∑ i, z i * u i := fun u => by simp [f]
  have abs_sum_le_lem_246 : v ≠ 0 := by rintro rfl; simp at core_arithmetic_eq_lem_15176
  have h_step_hyp_192 : v ∉ Submodule.span F (Set.range w) := by
    intro hmem
    have hle : Submodule.span F (Set.range w) ≤ LinearMap.ker f := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      simp [hf, hw j]
    exact core_arithmetic_eq_lem_15176 (by simpa [hf] using hle hmem)
  have hdis : Submodule.span F {v} ⊓ Submodule.span F (Set.range w) = ⊥ := by
    rw [← disjoint_iff]
    exact ((Submodule.disjoint_span_singleton' abs_sum_le_lem_246).mpr h_step_hyp_192).symm
  rw [Submodule.span_insert]
  have := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span F {v})
    (Submodule.span F (Set.range w))
  rw [hdis, finrank_bot, add_zero, finrank_span_singleton abs_sum_le_lem_246] at this
  omega

theorem lin_indep_submodule_eq_of_finrank_lem_8 {F V ι : Type} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (v : ι → V) {c : ℕ}
    (hc : Module.finrank F (Submodule.span F (Set.range v)) = c) :
    ∃ μ : Fin c → ι, LinearIndependent F (v ∘ μ) ∧
      Submodule.span F (Set.range (v ∘ μ)) = Submodule.span F (Set.range v) := by
  classical
  obtain ⟨s, hs, h_mem_hyp_2074, hli⟩ := exists_linearIndependent F (Set.range v)
  have : Fintype s := hli.setFinite.fintype
  have hcard : Fintype.card s = c := by
    rw [← hc, ← h_mem_hyp_2074, finrank_span_set_eq_card hli, Set.toFinset_card]
  let e : Fin c ≃ s := (Fintype.equivFinOfCardEq hcard).symm
  have hpre : ∀ a : Fin c, ∃ j, v j = (e a : V) := fun a => hs (e a).2
  choose μ hμ using hpre
  have h_step_hyp_63228 : v ∘ μ = Subtype.val ∘ e := funext hμ
  refine ⟨μ, ?_, ?_⟩
  · rw [h_step_hyp_63228]
    exact hli.comp e e.injective
  · have hr : Set.range (v ∘ μ) = s := by
      rw [h_step_hyp_63228, Set.range_comp, e.range_eq_univ, Set.image_univ, Subtype.range_coe]
    rw [hr, h_mem_hyp_2074]

end Arithmetic2.Hyperbolic.SchemesCurvesNs574

namespace Arithmetic2.Hyperbolic

open MvPolynomial TensorProduct Arithmetic2.V.SchemeSetting SchemesCurvesNs574

theorem matrix_linear_eq_lem_10266 : SchemesCurvesStruct32 := by
  intro k K _ _ _ _ n Y hK hsmooth
  have : CharZero k := (algebraMap k ℂ).charZero
  obtain ⟨r, G, h_step_hyp_61138, h_step_hyp_29986⟩ := mvpoly_poly_ideal_exists_lem_28 (k := k) Y.x
  choose e he using fun j => (h_step_hyp_61138 j).1
  let π : ∀ b, MvPolynomial (Fin (Y.M + 1)) k →ₐ[k] Y.artin_galois_eq_lem_7100 b := fun b =>
    aeval fun i => ⟨Y.x i / Y.x b, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have h_step_hyp_18138 : ∀ b p, ((π b p : Y.artin_galois_eq_lem_7100 b) : K) = aeval (fun i => Y.x i / Y.x b) p := by
    intro b p
    change (Y.artin_galois_eq_lem_7100 b).val (π b p) = _
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    rfl
  have hπ : ∀ b, Function.Surjective (π b) := by
    rintro b ⟨a, ha⟩
    have ha' : a ∈ (aeval (R := k) fun i => Y.x i / Y.x b).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]
      exact ha
    obtain ⟨p, hp⟩ := ha'
    exact ⟨p, Subtype.ext ((h_step_hyp_18138 b p).trans hp)⟩
  let g : ∀ b, Option (Fin r) → MvPolynomial (Fin (Y.M + 1)) k := fun b o => o.elim (X b - 1) G
  have det_exists_lem_30 : ∀ b, Ideal.span (Set.range (g b)) = RingHom.ker (π b) := by
    intro b
    have h1 : RingHom.ker (π b) = RingHom.ker (aeval (R := k) fun i => Y.x i / Y.x b) := by
      ext p
      simp only [RingHom.mem_ker, ← h_step_hyp_18138]
      exact ⟨fun h => by rw [h]; rfl, fun h => Subtype.ext h⟩
    rw [h1, matrix_linear_prop_lem_1678 _ _ (Y.x_ne b), Option.range_eq, Ideal.span_insert, Ideal.span_insert,
      ← h_step_hyp_29986]
    rfl
  have hN : n + 1 ≤ Y.M + 1 := by
    have h_mem_hyp_2074 := finrank_submodule_eq_of_mvpoly_poly_lem (F := K) (π 0) (hπ 0) (g 0) (det_exists_lem_30 0)
    rw [finrank_eq_lem_96 Y hK 0] at h_mem_hyp_2074
    have coeff_ne_zero_of_val_lem : Submodule.span K (Set.range fun j =>
        mvpolyPolyDef_1198 ((IsScalarTower.toAlgHom k (Y.artin_galois_eq_lem_7100 0) K).comp (π 0)) (g 0 j)) ≠ ⊥ := by
      intro h0
      have := (Submodule.span_eq_bot.mp h0) _ ⟨none, rfl⟩
      simp [g, matrix_linear_eq_of_mvpoly_poly_lem_52] at this
    have hpos := Nat.pos_of_ne_zero fun h0 => coeff_ne_zero_of_val_lem (Submodule.finrank_eq_zero.mp h0)
    omega
  refine ⟨{ count := r
            val_fld_3402 := Y.M + 1 - (n + 1)
            eqn := fun j => map (algebraMap k ℂ) (G j)
            dim := by omega
            homogeneous := fun j => ⟨e j, (he j).map _⟩
            smooth := ?_ }, ?_⟩
  · intro y hy0 hy
    have h_mem_hyp_4320 : ∀ j, aeval y (G j) = 0 := fun j => by
      simpa [MvPolynomial.eval_map, aeval_def] using hy j
    obtain ⟨b, hb⟩ : ∃ b, y b ≠ 0 := Function.ne_iff.mp hy0
    set z : Fin (Y.M + 1) → ℂ := (y b)⁻¹ • y with hz
    have hzb : z b = 1 := by simp [z, hb]
    have h_step_hyp_24340 : ∀ j, aeval z (G j) = 0 := fun j => by
      rw [hz, polynomial_rings_eq_of_mvpoly_poly_lem_662 (he j), h_mem_hyp_4320 j, mul_zero]
    have hle : RingHom.ker (π b) ≤ RingHom.ker (aeval (R := k) z) := by
      rw [← det_exists_lem_30 b, Ideal.span_le]
      rintro _ ⟨o, rfl⟩
      cases o with
      | none => simp [g, hzb]
      | some j => exact h_step_hyp_24340 j
    let χ : Y.artin_galois_eq_lem_7100 b →ₐ[k] ℂ := (Ideal.Quotient.liftₐ _ (aeval z) hle).comp
      (Ideal.quotientKerAlgEquivOfSurjective (hπ b)).symm.toAlgHom
    have hχ : ∀ p, χ (π b p) = aeval z p := by
      intro p
      have : (Ideal.quotientKerAlgEquivOfSurjective (hπ b)).symm (π b p) =
          Ideal.Quotient.mk _ p := by
        rw [AlgEquiv.symm_apply_eq]
        rfl
      change Ideal.Quotient.liftₐ _ (aeval z) hle
        ((Ideal.quotientKerAlgEquivOfSurjective (hπ b)).symm (π b p)) = _
      rw [this]
      rfl
    let : Algebra (Y.artin_galois_eq_lem_7100 b) ℂ := χ.toRingHom.toAlgebra
    have : IsScalarTower k (Y.artin_galois_eq_lem_7100 b) ℂ :=
      IsScalarTower.of_algebraMap_eq fun a => (χ.commutes a).symm
    have hφ : (IsScalarTower.toAlgHom k (Y.artin_galois_eq_lem_7100 b) ℂ).comp (π b) = aeval z := by
      ext i
      exact hχ (X i)
    have h_mem_hyp_2074 := finrank_submodule_eq_of_mvpoly_poly_lem (F := ℂ) (π b) (hπ b) (g b) (det_exists_lem_30 b)
    rw [finrank_eq_lem_86 (L := K) (finrank_eq_lem_96 Y hK b), hφ] at h_mem_hyp_2074
    set w : Fin r → Fin (Y.M + 1) → ℂ := fun j => mvpolyPolyDef_1198 (aeval z) (G j) with hw
    have h_step_hyp_53530 : (Set.range fun o => mvpolyPolyDef_1198 (aeval z) (g b o)) =
        insert (Pi.single b 1) (Set.range w) := by
      rw [Option.range_eq]
      simp only [g, Option.elim, matrix_linear_eq_of_mvpoly_poly_lem_52]
      rfl
    have hW : Module.finrank ℂ (Submodule.span ℂ (Set.range w)) = Y.M + 1 - (n + 1) := by
      have := finrank_submodule_eq_of_sum_lem z (Pi.single b 1) w
        (by simp [Pi.single_apply, hzb])
        (fun j => sum_eq_zero_of_mvpoly_poly_lem_26 (he j) (h_step_hyp_24340 j))
      rw [← h_step_hyp_53530] at this
      omega
    obtain ⟨μ, h_step_hyp_27860, h_step_hyp_34758⟩ := lin_indep_submodule_eq_of_finrank_lem_8 w hW
    obtain ⟨h, infPlaceFinPlaceDiscrDef, hh⟩ := matrix_linear_prop_of_mvpoly_poly_lem_244 (F := ℂ) (π b) (hπ b) (g b) (det_exists_lem_30 b)
      (Option.map μ) (by
        rw [hφ]
        intro o
        cases o with
        | none => exact Submodule.subset_span ⟨none, rfl⟩
        | some j =>
          have hj : w j ∈ Submodule.span ℂ (Set.range (w ∘ μ)) :=
            h_step_hyp_34758 ▸ Submodule.subset_span ⟨j, rfl⟩
          refine Submodule.span_mono ?_ hj
          rintro _ ⟨a, rfl⟩
          exact ⟨some a, rfl⟩)
    have h_step_hyp_4096 : aeval z h ≠ 0 := by
      rw [← hφ, AlgHom.comp_apply]
      exact infPlaceFinPlaceDiscrDef
    have hmem : ∀ j, h * G j ∈ Ideal.span (insert (X b - 1) (Set.range (G ∘ μ))) := by
      intro j
      have hj := hh (some j)
      rw [Option.range_eq] at hj
      exact hj
    have hH : ∀ j, ∃ H, aeval y H ≠ 0 ∧ H * G j ∈ Ideal.span (Set.range (G ∘ μ)) := fun j =>
      ideal_exists_of_mvpoly_poly_lem_14 (f := G ∘ μ) (fun a => ⟨e (μ a), he (μ a)⟩) ⟨e j, he j⟩ hb h_step_hyp_4096
        (hmem j)
    choose H h_matrix_mem_hyp_2 h_mem_hyp_2484 using hH
    refine ⟨μ, ?_, map (algebraMap k ℂ) (∏ j, H j), ?_, ?_⟩
    · have hgr : ∀ j, deriv_sum_eq_lem_42 (map (algebraMap k ℂ) (G j)) y = (y b) ^ (e j - 1) • w j := by
        intro j
        rw [hw, ← deriv_eq_of_mvpoly_poly_lem_130 (he j) hb]
        funext i
        simp [deriv_sum_eq_lem_42, pderiv_map, MvPolynomial.eval_map, aeval_def]
      convert h_step_hyp_27860.units_smul fun a => Units.mk0 ((y b) ^ (e (μ a) - 1)) (pow_ne_zero _ hb) using 1
      funext a
      simp [hgr, Units.smul_def]
    · rw [MvPolynomial.eval_map, ← aeval_def, map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun j _ => h_matrix_mem_hyp_2 j
    · intro j
      have h1 : (∏ i, H i) * G j ∈ Ideal.span (Set.range (G ∘ μ)) := by
        obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem H (Finset.mem_univ j)
        rw [hc, mul_comm (H j) c, mul_assoc]
        exact Ideal.mul_mem_left _ _ (h_mem_hyp_2484 j)
      have h2 := Ideal.mem_map_of_mem (MvPolynomial.map (algebraMap k ℂ)) h1
      rw [Ideal.map_span, ← Set.range_comp, map_mul] at h2
      exact h2
  · intro y
    constructor
    · rintro ⟨hy0, hy⟩
      refine ⟨hy0, fun G' d hG' hx => ?_⟩
      have h_mem_hyp_4320 : ∀ j, aeval y (G j) = 0 := fun j => by
        simpa [MvPolynomial.eval_map, aeval_def] using hy j
      have hmem : G' ∈ Ideal.span (Set.range G) := h_step_hyp_29986 ▸ Ideal.subset_span ⟨⟨d, hG'⟩, hx⟩
      have hle : Ideal.span (Set.range G) ≤ RingHom.ker (aeval (R := k) y) := by
        rw [Ideal.span_le]
        rintro _ ⟨j, rfl⟩
        exact h_mem_hyp_4320 j
      exact hle hmem
    · rintro ⟨hy0, hy⟩
      refine ⟨hy0, fun j => ?_⟩
      have := hy (G j) (e j) (he j) (h_step_hyp_61138 j).2
      simpa [MvPolynomial.eval_map, aeval_def] using this

end Arithmetic2.Hyperbolic
