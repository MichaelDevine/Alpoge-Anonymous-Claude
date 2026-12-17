import Proofs.Derivation.DerivationKaehlerMvpoly8
import Proofs.MvPolynomial.MvpolyFinrankSubmoduleEq5

noncomputable section

open MvPolynomial TensorProduct aux_sym_5167.V.aux_sym_956 aux_sym_5167.AuxNs5459.AuxNs4058

namespace aux_sym_5167.AuxNs5459.AuxNs376.AuxNs2712

variable {k K : Type} [Field k] [Algebra k ℂ] [Field K] [Algebra k K]

theorem mvpoly_alg_hom_eq_zero_lem {n : ℕ} (Y : AuxNs400 k K) (hK : HasTrdeg2 k K n)
    (hsmooth : ∀ b, Algebra.Smooth k (Y.aux_sym_7565 b)) :
    ∃ (C : Cone (Y.M + 1) n) (G : Fin C.count → MvPolynomial (Fin (Y.M + 1)) k),
      (∀ j, C.eqn j = map (algebraMap k ℂ) (G j)) ∧
      (∀ j, ∃ e, (G j).IsHomogeneous e ∧ aeval Y.x (G j) = 0) ∧ mvpolyComplexAevalDef_18 (k := k) Y.x C.aux_sym_8060 := by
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
            smooth := ?_ }, G, fun _ => rfl, fun j => ⟨e j, he j, (h_step_54096 j).2⟩, ?_⟩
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

end aux_sym_5167.AuxNs5459.AuxNs376.AuxNs2712
