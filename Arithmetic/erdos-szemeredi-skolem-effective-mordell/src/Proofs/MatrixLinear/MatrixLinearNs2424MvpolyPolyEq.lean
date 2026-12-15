module
public import Proofs.MatrixLinear.MatrixLinearNs2424MvpolyPolyDeriv

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836.MatrixLinearNs2424

open MvPolynomial Module Fintype

theorem mvpoly_poly_eq_zero_lem_140 {κ σ K : Type} [Field K] [CharZero K] (z : κ → K) (t : σ → κ)
    (hind : AlgebraicIndependent ℚ (z ∘ t)) (k : κ) (hk : IsIntegral (ArtinGaloisNs1256.matrixLinearDef_1596 (z ∘ t)) (z k)) :
    ∃ G : Polynomial (MvPolynomial σ ℚ), G.Monic ∧
      aeval z ((G.map (rename t : MvPolynomial σ ℚ →ₐ[ℚ] MvPolynomial κ ℚ).toRingHom).eval (X k)) = 0 := by
  obtain ⟨p, matrix_linear_eq_lem_7668, hp⟩ := hk
  have hmem : ∀ g, aeval (z ∘ t) g ∈ ArtinGaloisNs1256.matrixLinearDef_1596 (z ∘ t) := fun g => by
    rw [ArtinGaloisNs1256.matrixLinearDef_1596, Algebra.adjoin_range_eq_range_aeval]
    exact ⟨g, rfl⟩
  let IsCoreArithmeticExistsPred468 : MvPolynomial σ ℚ →ₐ[ℚ] ArtinGaloisNs1256.matrixLinearDef_1596 (z ∘ t) := (aeval (z ∘ t)).codRestrict _ hmem
  have hsurj : Function.Surjective IsCoreArithmeticExistsPred468 := by
    rintro ⟨c, hc⟩
    rw [ArtinGaloisNs1256.matrixLinearDef_1596, Algebra.adjoin_range_eq_range_aeval] at hc
    obtain ⟨g, rfl⟩ := hc
    exact ⟨g, rfl⟩
  have hinj : Function.Injective IsCoreArithmeticExistsPred468 := fun a b h =>
    (algebraicIndependent_iff_injective_aeval.mp hind) (congrArg Subtype.val h)
  obtain ⟨G, rfl⟩ := Polynomial.map_surjective IsCoreArithmeticExistsPred468.toRingHom hsurj p
  refine ⟨G, Polynomial.monic_of_injective hinj matrix_linear_eq_lem_7668, ?_⟩
  have key : (aeval z : MvPolynomial κ ℚ →ₐ[ℚ] K).toRingHom.comp
      (rename t : MvPolynomial σ ℚ →ₐ[ℚ] MvPolynomial κ ℚ).toRingHom =
      (algebraMap (ArtinGaloisNs1256.matrixLinearDef_1596 (z ∘ t)) K).comp IsCoreArithmeticExistsPred468.toRingHom := by
    refine RingHom.ext fun g => ?_
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_rename]
    rfl
  have h1 := matrix_linear_eq_of_poly_lem_4 (rename t : MvPolynomial σ ℚ →ₐ[ℚ] MvPolynomial κ ℚ).toRingHom
    (aeval z : MvPolynomial κ ℚ →ₐ[ℚ] K).toRingHom G (X k)
  have h2 : (aeval z : MvPolynomial κ ℚ →ₐ[ℚ] K).toRingHom (X k) = z k := by simp
  have h3 : ((G.map IsCoreArithmeticExistsPred468.toRingHom).map (algebraMap (ArtinGaloisNs1256.matrixLinearDef_1596 (z ∘ t)) K)).eval (z k) = 0 := by
    rw [Polynomial.eval_map]; exact hp
  rw [key, ← Polynomial.map_map, h2, h3] at h1
  exact h1

theorem mvpoly_poly_eq_lem_590 {κ : Type} (p : MvPolynomial κ ℤ) :
    aeval (R := ℤ) (X : κ → MvPolynomial κ ℚ) p = map (Int.castRingHom ℚ) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p r hp hr => simp [hp, hr]
  | mul_X p i hp => simp [hp]

theorem matrix_linear_prop_lem_52 (hA : MvpolyPolyIdealStruct130) (hB : FinrankSubmoduleMatrixStruct) (hC : MvpolyPolyDerivStruct14) :
    MatrixLinearNs2424 := by
  intro K κ μ σ _ _ _ _ _ z t rel q f hind hint hclosed det_exists_lem_30 hq hle hf hcomap
  classical
  haveI := hq
  set φ : MvPolynomial κ ℚ →+* q.ResidueField := algebraMap _ _ with h_step_hyp_7710
  have hφ : ∀ x, φ x = 0 ↔ x ∈ q := fun x => Ideal.algebraMap_residueField_eq_zero
  haveI : CharZero q.ResidueField := charZero_of_injective_ringHom (φ.comp C).injective
  have h_inj_hyp_58 : Function.Injective t := hind.injective.of_comp
  obtain ⟨π, h_step_hyp_15920, hπ⟩ := hA K κ σ z t q f hind hint hclosed hq hle hf hcomap
  obtain ⟨ideal_zmod_eventually_lem, hj0⟩ := hC σ f hf
  set r : μ → κ → q.ResidueField := fun i j => φ (pderiv j (map (Int.castRingHom ℚ) (rel i))) with hr
  let S : Submodule q.ResidueField (κ → q.ResidueField) :=
    { carrier := {v | ∀ i, ∑ j, r i j * v j = 0}
      add_mem' := fun {a b} ha hb i => by
        simp only [Set.mem_setOf_eq] at ha hb
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, ha i, hb i, add_zero]
      zero_mem' := fun i => by simp
      smul_mem' := fun c a ha i => by
        simp only [Set.mem_setOf_eq] at ha
        simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ c, ← Finset.mul_sum, ha i, mul_zero] }
  have h_mem_hyp_2074 : Ideal.span (Set.range fun i => map (Int.castRingHom ℚ) (rel i)) ≤ q := by
    rw [← det_exists_lem_30]; exact hle
  have h_step_hyp_14332 : ∀ v ∈ S, ∀ a ∈ RingHom.ker (aeval (R := ℚ) z), mvpolyPolyDerivDef_10 φ v a = 0 := by
    intro v core_arithmetic_eq_lem_15176 a ha
    rw [det_exists_lem_30] at ha
    refine matrix_linear_eq_zero_of_mvpoly_poly_lem_8 φ v hφ _ ?_ h_mem_hyp_2074 ha
    rintro _ ⟨i, rfl⟩
    exact core_arithmetic_eq_lem_15176 i
  have artin_galois_le_lem_2690 : ∀ a ∈ q, ∃ c, ∀ v ∈ S, mvpolyPolyDerivDef_10 φ v a = c * mvpolyPolyDerivDef_10 φ v π := by
    intro a ha
    obtain ⟨s, hs, b, finrank_le_lem_260⟩ := hπ a ha
    have hs0 : φ s ≠ 0 := fun h => hs ((hφ s).1 h)
    refine ⟨φ b / φ s, fun v core_arithmetic_eq_lem_15176 => ?_⟩
    have h0 := h_step_hyp_14332 v core_arithmetic_eq_lem_15176 _ finrank_le_lem_260
    rw [matrix_linear_eq_of_mvpoly_poly_lem_250, matrix_linear_eq_of_mvpoly_poly_lem_212, matrix_linear_eq_of_mvpoly_poly_lem_212, (hφ a).2 ha, (hφ π).2 h_step_hyp_15920] at h0
    field_simp
    linear_combination h0
  have hfq : rename t f ∈ q := by
    have : f ∈ q.comap (rename t) := hcomap ▸ Ideal.mem_span_singleton_self f
    exact this
  obtain ⟨c, hc⟩ := artin_galois_le_lem_2690 _ hfq
  let Ψ : (κ → q.ResidueField) →ₗ[q.ResidueField] (Option σ → q.ResidueField) :=
    { toFun := fun v o => o.elim (mvpolyPolyDerivDef_10 φ v π) (fun j => v (t j))
      map_add' := fun a b => by
        funext o; cases o <;> simp [mvpolyPolyDerivDef_10, mul_add, Finset.sum_add_distrib]
      map_smul' := fun x a => by
        funext o; cases o <;> simp [mvpolyPolyDerivDef_10, Finset.mul_sum, mul_left_comm] }
  let ℓ : (Option σ → q.ResidueField) →ₗ[q.ResidueField] q.ResidueField :=
    { toFun := fun w => ∑ j, φ (rename t (pderiv j f)) * w (some j) - c * w none
      map_add' := fun a b => by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
      map_smul' := fun x a => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sub, Finset.mul_sum]
        congr 1
        · exact Finset.sum_congr rfl fun j _ => by ring
        · ring }
  have h_step_hyp_6472 : ∀ v ∈ S, ℓ (Ψ v) = 0 := by
    intro v core_arithmetic_eq_lem_15176
    show ∑ j, φ (rename t (pderiv j f)) * v (t j) - c * mvpolyPolyDerivDef_10 φ v π = 0
    rw [← deriv_sum_eq_of_mvpoly_poly_lem_84, hc v core_arithmetic_eq_lem_15176, sub_self]
  have hinj : ∀ v ∈ S, Ψ v = 0 → v = 0 := by
    intro v core_arithmetic_eq_lem_15176 h0
    have nat_deg_lt_fld_2 : mvpolyPolyDerivDef_10 φ v π = 0 := congr_fun h0 none
    have matrix_linear_exists_lem_1318 : ∀ j, v (t j) = 0 := fun j => congr_fun h0 (some j)
    have polynomial_rings_eq_lem_1442 : ∀ a ∈ q, mvpolyPolyDerivDef_10 φ v a = 0 := fun a ha => by
      obtain ⟨c', hc'⟩ := artin_galois_le_lem_2690 a ha
      rw [hc' v core_arithmetic_eq_lem_15176, nat_deg_lt_fld_2, mul_zero]
    have h_eq_hyp_9790 : ∀ g, mvpolyPolyDerivDef_10 φ v (rename t g) = 0 := fun g => by
      rw [deriv_sum_eq_of_mvpoly_poly_lem_84]; simp [matrix_linear_exists_lem_1318]
    funext k
    obtain ⟨G, h_measurable_hyp_90, h_step_hyp_8710⟩ := mvpoly_poly_eq_zero_lem_140 z t hind k (hint k)
    set ρ := (rename t : MvPolynomial σ ℚ →ₐ[ℚ] MvPolynomial κ ℚ).toRingHom with hρ
    have h_card_hyp_48 : (G.map (φ.comp ρ)).eval (φ (X k)) = 0 := by
      rw [← matrix_linear_eq_of_poly_lem_4]; exact (hφ _).2 (hle (RingHom.mem_ker.2 h_step_hyp_8710))
    obtain ⟨H, h_ne_zero_hyp_280, h_le_hyp_1782⟩ := poly_deriv_ne_zero_lem_8 (φ.comp ρ) (φ (X k)) G (h_measurable_hyp_90.map _).ne_zero h_card_hyp_48
    have hd := deriv_eq_of_mvpoly_poly_lem φ v ρ (fun g => h_eq_hyp_9790 g) (X k) H
    have h_mem_hyp_2004 : (H.map ρ).eval (X k) ∈ q := (hφ _).1 (by rw [matrix_linear_eq_of_poly_lem_4]; exact h_ne_zero_hyp_280)
    have coeff_ne_zero_of_val_lem : φ ((H.map ρ).derivative.eval (X k)) ≠ 0 := by
      rw [Polynomial.derivative_map, matrix_linear_eq_of_poly_lem_4]; exact h_le_hyp_1782
    rw [polynomial_rings_eq_lem_1442 _ h_mem_hyp_2004, mvpoly_poly_deriv_eq_lem_22] at hd
    exact (mul_eq_zero.1 hd.symm).resolve_left coeff_ne_zero_of_val_lem
  have hdim : finrank q.ResidueField S ≤ card σ := by
    let h_eq_hyp_334 := Ψ.domRestrict S
    have h_inj_hyp_80 : Function.Injective h_eq_hyp_334 := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro w hw
      exact Subtype.ext (hinj w.1 w.2 hw)
    have hrange : LinearMap.range h_eq_hyp_334 ≤ LinearMap.ker ℓ := by
      rintro _ ⟨w, rfl⟩
      exact h_step_hyp_6472 w.1 w.2
    have hlt : LinearMap.ker ℓ ≠ ⊤ := by
      intro h
      have hmem : (Pi.single (some ideal_zmod_eventually_lem) 1 : Option σ → q.ResidueField) ∈ LinearMap.ker ℓ := h ▸ Submodule.mem_top
      rw [LinearMap.mem_ker] at hmem
      have zmodDef_48 : ℓ (Pi.single (some ideal_zmod_eventually_lem) 1) = φ (rename t (pderiv ideal_zmod_eventually_lem f)) := by
        show ∑ j, φ (rename t (pderiv j f)) * (Pi.single (some ideal_zmod_eventually_lem) 1 : Option σ → q.ResidueField) (some j) -
          c * (Pi.single (some ideal_zmod_eventually_lem) 1 : Option σ → q.ResidueField) none = _
        rw [Finset.sum_eq_single ideal_zmod_eventually_lem (fun j _ hj => by simp [Pi.single_apply, hj]) (by simp)]
        simp
      rw [zmodDef_48, hφ] at hmem
      apply hj0
      have : pderiv ideal_zmod_eventually_lem f ∈ q.comap (rename t) := hmem
      rw [hcomap, Ideal.mem_span_singleton] at this
      exact this
    have h1 := LinearMap.finrank_range_of_inj h_inj_hyp_80
    have h2 := Submodule.finrank_mono hrange
    have h3 := Submodule.finrank_lt hlt
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_option] at h3
    omega
  obtain ⟨B, e, hcard, diff_det_eq_of_matrix_lem_6⟩ := hB q.ResidueField κ μ r (card σ) S
    (Fintype.card_le_of_injective t h_inj_hyp_58) (fun v core_arithmetic_eq_lem_15176 => core_arithmetic_eq_lem_15176) hdim
  refine ⟨B, e, hcard, fun hmem => diff_det_eq_of_matrix_lem_6 ?_⟩
  have h := (hφ _).2 hmem
  rw [RingHom.map_det] at h
  refine Eq.trans ?_ h
  congr 1
  ext i j
  simp only [r, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, pderiv_map]
  congr 1
  exact (mvpoly_poly_eq_lem_590 _).symm

end Arithmetic2.AbelianHeights.MatrixLinearNs2836.MatrixLinearNs2424
