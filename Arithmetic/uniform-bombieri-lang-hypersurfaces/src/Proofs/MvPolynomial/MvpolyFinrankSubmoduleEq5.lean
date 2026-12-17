import Proofs.Derivation.DerivationKaehlerMvpoly4
import Proofs.Derivation.DerivationMvpolySubmoduleNeZero
import Proofs.IntermediateField.IntermediateFieldKaehlerFinrankEq
import Proofs.MvPolynomial.MvpolySubmoduleIdeal13

namespace aux_sym_5167.AuxNs5459.AuxNs4058

open MvPolynomial TensorProduct aux_sym_5167.V.aux_sym_956

variable {k : Type} [Field k] {N : ℕ}

theorem eq_of_mvpoly_alg_hom_lem {F : Type} [CommRing F] [Algebra k F]
    (φ : MvPolynomial (Fin N) k →ₐ[k] F) (b : Fin N) :
    mvpolyAlgHomDef_26 φ (X b - 1) = Pi.single b 1 := by
  funext i
  by_cases h : i = b
  · subst h; simp [mvpolyAlgHomDef_26, pderiv_X]
  · simp [mvpolyAlgHomDef_26, pderiv_X, h, Ne.symm h]

theorem aeval_sum_eq_zero_of_mvpoly_lem_3 {F : Type} [CommRing F] [Algebra k F] {G : MvPolynomial (Fin N) k}
    {e : ℕ} (hG : G.IsHomogeneous e) {z : Fin N → F} (hz : aeval z G = 0) :
    ∑ i, z i * mvpolyAlgHomDef_26 (aeval z) G i = 0 := by
  have := congrArg (aeval z) hG.sum_X_mul_pderiv
  simpa [mvpolyAlgHomDef_26, map_sum, hz] using this

theorem mvpoly_aeval_eq_lem_89 {F : Type} [Field F] [Algebra k F] {G : MvPolynomial (Fin N) k}
    {e : ℕ} (hG : G.IsHomogeneous e) {y : Fin N → F} {b : Fin N} (hb : y b ≠ 0) :
    (fun i => aeval y (pderiv i G)) = (y b) ^ (e - 1) • mvpolyAlgHomDef_26 (aeval ((y b)⁻¹ • y)) G := by
  funext i
  simp only [mvpolyAlgHomDef_26, Pi.smul_apply, smul_eq_mul]
  rw [aeval_eq_of_mvpoly_lem_114 (hG.pderiv (i := i)), ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hb,
    one_pow, one_mul]

theorem finrank_submodule_of_sum_lem {F : Type} [Field F] {ι : Type} (z v : Fin N → F)
    (w : ι → Fin N → F) (aux_sym_6589 : ∑ i, z i * v i ≠ 0) (hw : ∀ j, ∑ i, z i * w j i = 0) :
    Module.finrank F (Submodule.span F (insert v (Set.range w))) =
      Module.finrank F (Submodule.span F (Set.range w)) + 1 := by
  classical
  let f : (Fin N → F) →ₗ[F] F := ∑ i, z i • LinearMap.proj i
  have hf : ∀ u, f u = ∑ i, z i * u i := fun u => by simp [f]
  have aux_sym_10642 : v ≠ 0 := by rintro rfl; simp at aux_sym_6589
  have h_step_144 : v ∉ Submodule.span F (Set.range w) := by
    intro hmem
    have hle : Submodule.span F (Set.range w) ≤ LinearMap.ker f := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      simp [hf, hw j]
    exact aux_sym_6589 (by simpa [hf] using hle hmem)
  have hdis : Submodule.span F {v} ⊓ Submodule.span F (Set.range w) = ⊥ := by
    rw [← disjoint_iff]
    exact ((Submodule.disjoint_span_singleton' aux_sym_10642).mpr h_step_144).symm
  rw [Submodule.span_insert]
  have := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span F {v})
    (Submodule.span F (Set.range w))
  rw [hdis, finrank_bot, add_zero, finrank_span_singleton aux_sym_10642] at this
  omega

theorem submodule_lin_indep_eq_of_finrank_lem_3 {F V ι : Type} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (v : ι → V) {c : ℕ}
    (hc : Module.finrank F (Submodule.span F (Set.range v)) = c) :
    ∃ μ : Fin c → ι, LinearIndependent F (v ∘ μ) ∧
      Submodule.span F (Set.range (v ∘ μ)) = Submodule.span F (Set.range v) := by
  classical
  obtain ⟨s, hs, h_step_26873, hli⟩ := exists_linearIndependent F (Set.range v)
  have : Fintype s := hli.setFinite.fintype
  have hcard : Fintype.card s = c := by
    rw [← hc, ← h_step_26873, finrank_span_set_eq_card hli, Set.toFinset_card]
  let e : Fin c ≃ s := (Fintype.equivFinOfCardEq hcard).symm
  have hpre : ∀ a : Fin c, ∃ j, v j = (e a : V) := fun a => hs (e a).2
  choose μ hμ using hpre
  have h_step_55998 : v ∘ μ = Subtype.val ∘ e := funext hμ
  refine ⟨μ, ?_, ?_⟩
  · rw [h_step_55998]
    exact hli.comp e e.injective
  · have hr : Set.range (v ∘ μ) = s := by
      rw [h_step_55998, Set.range_comp, e.range_eq_univ, Set.image_univ, Subtype.range_coe]
    rw [hr, h_step_26873]

end aux_sym_5167.AuxNs5459.AuxNs4058

namespace aux_sym_5167.AuxNs5459

open MvPolynomial TensorProduct aux_sym_5167.V.aux_sym_956 AuxNs4058

theorem aux_lem_24245 : complexDef_77 := by
  intro k K _ _ _ _ n Y hK hsmooth
  have : CharZero k := (algebraMap k ℂ).charZero
  obtain ⟨r, G, h_step_54096, h_step_26475⟩ := mvpoly_ideal_eq_lem_12 (k := k) Y.x
  choose e he using fun j => (h_step_54096 j).1
  let π : ∀ b, MvPolynomial (Fin (Y.M + 1)) k →ₐ[k] Y.aux_sym_7565 b := fun b =>
    aeval fun i => ⟨Y.x i / Y.x b, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have h_step_16039 : ∀ b p, ((π b p : Y.aux_sym_7565 b) : K) = aeval (fun i => Y.x i / Y.x b) p := by
    intro b p
    change (Y.aux_sym_7565 b).val (π b p) = _
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    rfl
  have hπ : ∀ b, Function.Surjective (π b) := by
    rintro b ⟨a, ha⟩
    have ha' : a ∈ (aeval (R := k) fun i => Y.x i / Y.x b).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]
      exact ha
    obtain ⟨p, hp⟩ := ha'
    exact ⟨p, Subtype.ext ((h_step_16039 b p).trans hp)⟩
  let g : ∀ b, Option (Fin r) → MvPolynomial (Fin (Y.M + 1)) k := fun b o => o.elim (X b - 1) G
  have aux_sym_5181 : ∀ b, Ideal.span (Set.range (g b)) = RingHom.ker (π b) := by
    intro b
    have h1 : RingHom.ker (π b) = RingHom.ker (aeval (R := k) fun i => Y.x i / Y.x b) := by
      ext p
      simp only [RingHom.mem_ker, ← h_step_16039]
      exact ⟨fun h => by rw [h]; rfl, fun h => Subtype.ext h⟩
    rw [h1, ideal_ring_hom_lem_6 _ _ (Y.x_ne b), Option.range_eq, Ideal.span_insert, Ideal.span_insert,
      ← h_step_26475]
    rfl
  have hN : n + 1 ≤ Y.M + 1 := by
    have h_step_26873 := finrank_submodule_eq_of_mvpoly_lem (F := K) (π 0) (hπ 0) (g 0) (aux_sym_5181 0)
    rw [finrank_eq_lem_31 Y hK 0] at h_step_26873
    have aux_sym_8036 : Submodule.span K (Set.range fun j =>
        mvpolyAlgHomDef_26 ((IsScalarTower.toAlgHom k (Y.aux_sym_7565 0) K).comp (π 0)) (g 0 j)) ≠ ⊥ := by
      intro h0
      have := (Submodule.span_eq_bot.mp h0) _ ⟨none, rfl⟩
      simp [g, eq_of_mvpoly_alg_hom_lem] at this
    have hpos := Nat.pos_of_ne_zero fun h0 => aux_sym_8036 (Submodule.finrank_eq_zero.mp h0)
    omega
  refine ⟨{ count := r
            fld_1519 := Y.M + 1 - (n + 1)
            eqn := fun j => map (algebraMap k ℂ) (G j)
            dim := by omega
            homogeneous := fun j => ⟨e j, (he j).map _⟩
            smooth := ?_ }, ?_⟩
  · intro y hy0 hy
    have h_step_55440 : ∀ j, aeval y (G j) = 0 := fun j => by
      simpa [MvPolynomial.eval_map, aeval_def] using hy j
    obtain ⟨b, hb⟩ : ∃ b, y b ≠ 0 := Function.ne_iff.mp hy0
    set z : Fin (Y.M + 1) → ℂ := (y b)⁻¹ • y with hz
    have hzb : z b = 1 := by simp [z, hb]
    have h_step_21571 : ∀ j, aeval z (G j) = 0 := fun j => by
      rw [hz, aeval_eq_of_mvpoly_lem_114 (he j), h_step_55440 j, mul_zero]
    have hle : RingHom.ker (π b) ≤ RingHom.ker (aeval (R := k) z) := by
      rw [← aux_sym_5181 b, Ideal.span_le]
      rintro _ ⟨o, rfl⟩
      cases o with
      | none => simp [g, hzb]
      | some j => exact h_step_21571 j
    let χ : Y.aux_sym_7565 b →ₐ[k] ℂ := (Ideal.Quotient.liftₐ _ (aeval z) hle).comp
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
    let : Algebra (Y.aux_sym_7565 b) ℂ := χ.toRingHom.toAlgebra
    have : IsScalarTower k (Y.aux_sym_7565 b) ℂ :=
      IsScalarTower.of_algebraMap_eq fun a => (χ.commutes a).symm
    have hφ : (IsScalarTower.toAlgHom k (Y.aux_sym_7565 b) ℂ).comp (π b) = aeval z := by
      ext i
      exact hχ (X i)
    have h_step_26873 := finrank_submodule_eq_of_mvpoly_lem (F := ℂ) (π b) (hπ b) (g b) (aux_sym_5181 b)
    rw [finrank_eq_lem_27 (L := K) (finrank_eq_lem_31 Y hK b), hφ] at h_step_26873
    set w : Fin r → Fin (Y.M + 1) → ℂ := fun j => mvpolyAlgHomDef_26 (aeval z) (G j) with hw
    have h_step_47391 : (Set.range fun o => mvpolyAlgHomDef_26 (aeval z) (g b o)) =
        insert (Pi.single b 1) (Set.range w) := by
      rw [Option.range_eq]
      simp only [g, Option.elim, eq_of_mvpoly_alg_hom_lem]
      rfl
    have hW : Module.finrank ℂ (Submodule.span ℂ (Set.range w)) = Y.M + 1 - (n + 1) := by
      have := finrank_submodule_of_sum_lem z (Pi.single b 1) w
        (by simp [Pi.single_apply, hzb])
        (fun j => aeval_sum_eq_zero_of_mvpoly_lem_3 (he j) (h_step_21571 j))
      rw [← h_step_47391] at this
      omega
    obtain ⟨μ, h_step_24621, h_step_30628⟩ := submodule_lin_indep_eq_of_finrank_lem_3 w hW
    obtain ⟨h, aux_sym_8602, hh⟩ := ideal_ne_zero_of_mvpoly_submodule_lem (F := ℂ) (π b) (hπ b) (g b) (aux_sym_5181 b)
      (Option.map μ) (by
        rw [hφ]
        intro o
        cases o with
        | none => exact Submodule.subset_span ⟨none, rfl⟩
        | some j =>
          have hj : w j ∈ Submodule.span ℂ (Set.range (w ∘ μ)) :=
            h_step_30628 ▸ Submodule.subset_span ⟨j, rfl⟩
          refine Submodule.span_mono ?_ hj
          rintro _ ⟨a, rfl⟩
          exact ⟨some a, rfl⟩)
    have h_step_3607 : aeval z h ≠ 0 := by
      rw [← hφ, AlgHom.comp_apply]
      exact aux_sym_8602
    have hmem : ∀ j, h * G j ∈ Ideal.span (insert (X b - 1) (Set.range (G ∘ μ))) := by
      intro j
      have hj := hh (some j)
      rw [Option.range_eq] at hj
      exact hj
    have hH : ∀ j, ∃ H, aeval y H ≠ 0 ∧ H * G j ∈ Ideal.span (Set.range (G ∘ μ)) := fun j =>
      ideal_aeval_ne_zero_of_mvpoly_lem (f := G ∘ μ) (fun a => ⟨e (μ a), he (μ a)⟩) ⟨e j, he j⟩ hb h_step_3607
        (hmem j)
    choose H h_step_26561 h_step_32088 using hH
    refine ⟨μ, ?_, map (algebraMap k ℂ) (∏ j, H j), ?_, ?_⟩
    · have hgr : ∀ j, aux_sym_5438 (map (algebraMap k ℂ) (G j)) y = (y b) ^ (e j - 1) • w j := by
        intro j
        rw [hw, ← mvpoly_aeval_eq_lem_89 (he j) hb]
        funext i
        simp [aux_sym_5438, pderiv_map, MvPolynomial.eval_map, aeval_def]
      convert h_step_24621.units_smul fun a => Units.mk0 ((y b) ^ (e (μ a) - 1)) (pow_ne_zero _ hb) using 1
      funext a
      simp [hgr, Units.smul_def]
    · rw [MvPolynomial.eval_map, ← aeval_def, map_prod]
      exact Finset.prod_ne_zero_iff.mpr fun j _ => h_step_26561 j
    · intro j
      have h1 : (∏ i, H i) * G j ∈ Ideal.span (Set.range (G ∘ μ)) := by
        obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem H (Finset.mem_univ j)
        rw [hc, mul_comm (H j) c, mul_assoc]
        exact Ideal.mul_mem_left _ _ (h_step_32088 j)
      have h2 := Ideal.mem_map_of_mem (MvPolynomial.map (algebraMap k ℂ)) h1
      rw [Ideal.map_span, ← Set.range_comp, map_mul] at h2
      exact h2
  · intro y
    constructor
    · rintro ⟨hy0, hy⟩
      refine ⟨hy0, fun G' d hG' hx => ?_⟩
      have h_step_55440 : ∀ j, aeval y (G j) = 0 := fun j => by
        simpa [MvPolynomial.eval_map, aeval_def] using hy j
      have hmem : G' ∈ Ideal.span (Set.range G) := h_step_26475 ▸ Ideal.subset_span ⟨⟨d, hG'⟩, hx⟩
      have hle : Ideal.span (Set.range G) ≤ RingHom.ker (aeval (R := k) y) := by
        rw [Ideal.span_le]
        rintro _ ⟨j, rfl⟩
        exact h_step_55440 j
      exact hle hmem
    · rintro ⟨hy0, hy⟩
      refine ⟨hy0, fun j => ?_⟩
      have := hy (G j) (e j) (he j) (h_step_54096 j).2
      simpa [MvPolynomial.eval_map, aeval_def] using this

end aux_sym_5167.AuxNs5459
