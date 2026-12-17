module
public import Proofs.Derivation.DerivationMvpolyPoly20

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs5786

open MvPolynomial Module Fintype

theorem mvpoly_poly_eq_zero_lem_11 {κ σ K : Type} [Field K] [CharZero K] (z : κ → K) (t : σ → κ)
    (hind : AlgebraicIndependent ℚ (z ∘ t)) (k : κ) (hk : IsIntegral (AuxNs2876.subalgebraDef_35 (z ∘ t)) (z k)) :
    ∃ G : Polynomial (MvPolynomial σ ℚ), G.Monic ∧
      aeval z ((G.map (rename t : MvPolynomial σ ℚ →ₐ[ℚ] MvPolynomial κ ℚ).toRingHom).eval (X k)) = 0 := by
  obtain ⟨p, aux_sym_6094, hp⟩ := hk
  have hmem : ∀ g, aeval (z ∘ t) g ∈ AuxNs2876.subalgebraDef_35 (z ∘ t) := fun g => by
    rw [AuxNs2876.subalgebraDef_35, Algebra.adjoin_range_eq_range_aeval]
    exact ⟨g, rfl⟩
  let aux_sym_9724 : MvPolynomial σ ℚ →ₐ[ℚ] AuxNs2876.subalgebraDef_35 (z ∘ t) := (aeval (z ∘ t)).codRestrict _ hmem
  have hsurj : Function.Surjective aux_sym_9724 := by
    rintro ⟨c, hc⟩
    rw [AuxNs2876.subalgebraDef_35, Algebra.adjoin_range_eq_range_aeval] at hc
    obtain ⟨g, rfl⟩ := hc
    exact ⟨g, rfl⟩
  have hinj : Function.Injective aux_sym_9724 := fun a b h =>
    (algebraicIndependent_iff_injective_aeval.mp hind) (congrArg Subtype.val h)
  obtain ⟨G, rfl⟩ := Polynomial.map_surjective aux_sym_9724.toRingHom hsurj p
  refine ⟨G, Polynomial.monic_of_injective hinj aux_sym_6094, ?_⟩
  have key : (aeval z : MvPolynomial κ ℚ →ₐ[ℚ] K).toRingHom.comp
      (rename t : MvPolynomial σ ℚ →ₐ[ℚ] MvPolynomial κ ℚ).toRingHom =
      (algebraMap (AuxNs2876.subalgebraDef_35 (z ∘ t)) K).comp aux_sym_9724.toRingHom := by
    refine RingHom.ext fun g => ?_
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_rename]
    rfl
  have h1 := eval_eq_of_poly_ring_hom_lem_9 (rename t : MvPolynomial σ ℚ →ₐ[ℚ] MvPolynomial κ ℚ).toRingHom
    (aeval z : MvPolynomial κ ℚ →ₐ[ℚ] K).toRingHom G (X k)
  have h2 : (aeval z : MvPolynomial κ ℚ →ₐ[ℚ] K).toRingHom (X k) = z k := by simp
  have h3 : ((G.map aux_sym_9724.toRingHom).map (algebraMap (AuxNs2876.subalgebraDef_35 (z ∘ t)) K)).eval (z k) = 0 := by
    rw [Polynomial.eval_map]; exact hp
  rw [key, ← Polynomial.map_map, h2, h3] at h1
  exact h1

theorem mvpoly_aeval_eq_lem_31 {κ : Type} (p : MvPolynomial κ ℤ) :
    aeval (R := ℤ) (X : κ → MvPolynomial κ ℚ) p = map (Int.castRingHom ℚ) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p r hp hr => simp [hp, hr]
  | mul_X p i hp => simp [hp]

theorem aux_lem_726 (hA : mvpolyIdealRingHomDef_31) (hB : matrixDetFinrankDef_2) (hC : mvpolyPrimeDef_9) :
    AuxNs5786 := by
  intro K κ μ σ _ _ _ _ _ z t rel q f hind hint hclosed aux_sym_5181 hq hle hf hcomap
  classical
  haveI := hq
  set φ : MvPolynomial κ ℚ →+* q.ResidueField := algebraMap _ _ with h_step_6776
  have hφ : ∀ x, φ x = 0 ↔ x ∈ q := fun x => Ideal.algebraMap_residueField_eq_zero
  haveI : CharZero q.ResidueField := charZero_of_injective_ringHom (φ.comp C).injective
  have h_step_8229 : Function.Injective t := hind.injective.of_comp
  obtain ⟨π, h_step_14037, hπ⟩ := hA K κ σ z t q f hind hint hclosed hq hle hf hcomap
  obtain ⟨aux_sym_3336, hj0⟩ := hC σ f hf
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
  have h_step_26873 : Ideal.span (Set.range fun i => map (Int.castRingHom ℚ) (rel i)) ≤ q := by
    rw [← aux_sym_5181]; exact hle
  have h_step_12634 : ∀ v ∈ S, ∀ a ∈ RingHom.ker (aeval (R := ℚ) z), mvpolyRingHomSumDef φ v a = 0 := by
    intro v aux_sym_6589 a ha
    rw [aux_sym_5181] at ha
    refine eq_zero_of_mvpoly_ideal_lem_4 φ v hφ _ ?_ h_step_26873 ha
    rintro _ ⟨i, rfl⟩
    exact aux_sym_6589 i
  have aux_sym_7893 : ∀ a ∈ q, ∃ c, ∀ v ∈ S, mvpolyRingHomSumDef φ v a = c * mvpolyRingHomSumDef φ v π := by
    intro a ha
    obtain ⟨s, hs, b, aux_sym_8090⟩ := hπ a ha
    have hs0 : φ s ≠ 0 := fun h => hs ((hφ s).1 h)
    refine ⟨φ b / φ s, fun v aux_sym_6589 => ?_⟩
    have h0 := h_step_12634 v aux_sym_6589 _ aux_sym_8090
    rw [eq_of_mvpoly_lem_128, eq_of_mvpoly_lem_108, eq_of_mvpoly_lem_108, (hφ a).2 ha, (hφ π).2 h_step_14037] at h0
    field_simp
    linear_combination h0
  have hfq : rename t f ∈ q := by
    have : f ∈ q.comap (rename t) := hcomap ▸ Ideal.mem_span_singleton_self f
    exact this
  obtain ⟨c, hc⟩ := aux_sym_7893 _ hfq
  let Ψ : (κ → q.ResidueField) →ₗ[q.ResidueField] (Option σ → q.ResidueField) :=
    { toFun := fun v o => o.elim (mvpolyRingHomSumDef φ v π) (fun j => v (t j))
      map_add' := fun a b => by
        funext o; cases o <;> simp [mvpolyRingHomSumDef, mul_add, Finset.sum_add_distrib]
      map_smul' := fun x a => by
        funext o; cases o <;> simp [mvpolyRingHomSumDef, Finset.mul_sum, mul_left_comm] }
  let ℓ : (Option σ → q.ResidueField) →ₗ[q.ResidueField] q.ResidueField :=
    { toFun := fun w => ∑ j, φ (rename t (pderiv j f)) * w (some j) - c * w none
      map_add' := fun a b => by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring
      map_smul' := fun x a => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sub, Finset.mul_sum]
        congr 1
        · exact Finset.sum_congr rfl fun j _ => by ring
        · ring }
  have h_step_5657 : ∀ v ∈ S, ℓ (Ψ v) = 0 := by
    intro v aux_sym_6589
    show ∑ j, φ (rename t (pderiv j f)) * v (t j) - c * mvpolyRingHomSumDef φ v π = 0
    rw [← mvpoly_sum_eq_lem_12, hc v aux_sym_6589, sub_self]
  have hinj : ∀ v ∈ S, Ψ v = 0 → v = 0 := by
    intro v aux_sym_6589 h0
    have aux_sym_5293 : mvpolyRingHomSumDef φ v π = 0 := congr_fun h0 none
    have aux_sym_9449 : ∀ j, v (t j) = 0 := fun j => congr_fun h0 (some j)
    have aux_sym_2439 : ∀ a ∈ q, mvpolyRingHomSumDef φ v a = 0 := fun a ha => by
      obtain ⟨c', hc'⟩ := aux_sym_7893 a ha
      rw [hc' v aux_sym_6589, aux_sym_5293, mul_zero]
    have h_step_55918 : ∀ g, mvpolyRingHomSumDef φ v (rename t g) = 0 := fun g => by
      rw [mvpoly_sum_eq_lem_12]; simp [aux_sym_9449]
    funext k
    obtain ⟨G, h_step_40784, h_step_7652⟩ := mvpoly_poly_eq_zero_lem_11 z t hind k (hint k)
    set ρ := (rename t : MvPolynomial σ ℚ →ₐ[ℚ] MvPolynomial κ ℚ).toRingHom with hρ
    have h_step_17067 : (G.map (φ.comp ρ)).eval (φ (X k)) = 0 := by
      rw [← eval_eq_of_poly_ring_hom_lem_9]; exact (hφ _).2 (hle (RingHom.mem_ker.2 h_step_7652))
    obtain ⟨H, h_step_8519, h_step_6656⟩ := aux_lem_14107 (φ.comp ρ) (φ (X k)) G (h_step_40784.map _).ne_zero h_step_17067
    have hd := eval_eq_of_mvpoly_poly_lem_2 φ v ρ (fun g => h_step_55918 g) (X k) H
    have h_step_25738 : (H.map ρ).eval (X k) ∈ q := (hφ _).1 (by rw [eval_eq_of_poly_ring_hom_lem_9]; exact h_step_8519)
    have aux_sym_8036 : φ ((H.map ρ).derivative.eval (X k)) ≠ 0 := by
      rw [Polynomial.derivative_map, eval_eq_of_poly_ring_hom_lem_9]; exact h_step_6656
    rw [aux_sym_2439 _ h_step_25738, aux_eq_lem_2006] at hd
    exact (mul_eq_zero.1 hd.symm).resolve_left aux_sym_8036
  have hdim : finrank q.ResidueField S ≤ card σ := by
    let h_step_2126 := Ψ.domRestrict S
    have h_step_14171 : Function.Injective h_step_2126 := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro w hw
      exact Subtype.ext (hinj w.1 w.2 hw)
    have hrange : LinearMap.range h_step_2126 ≤ LinearMap.ker ℓ := by
      rintro _ ⟨w, rfl⟩
      exact h_step_5657 w.1 w.2
    have hlt : LinearMap.ker ℓ ≠ ⊤ := by
      intro h
      have hmem : (Pi.single (some aux_sym_3336) 1 : Option σ → q.ResidueField) ∈ LinearMap.ker ℓ := h ▸ Submodule.mem_top
      rw [LinearMap.mem_ker] at hmem
      have aux_sym_1515 : ℓ (Pi.single (some aux_sym_3336) 1) = φ (rename t (pderiv aux_sym_3336 f)) := by
        show ∑ j, φ (rename t (pderiv j f)) * (Pi.single (some aux_sym_3336) 1 : Option σ → q.ResidueField) (some j) -
          c * (Pi.single (some aux_sym_3336) 1 : Option σ → q.ResidueField) none = _
        rw [Finset.sum_eq_single aux_sym_3336 (fun j _ hj => by simp [Pi.single_apply, hj]) (by simp)]
        simp
      rw [aux_sym_1515, hφ] at hmem
      apply hj0
      have : pderiv aux_sym_3336 f ∈ q.comap (rename t) := hmem
      rw [hcomap, Ideal.mem_span_singleton] at this
      exact this
    have h1 := LinearMap.finrank_range_of_inj h_step_14171
    have h2 := Submodule.finrank_mono hrange
    have h3 := Submodule.finrank_lt hlt
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_option] at h3
    omega
  obtain ⟨B, e, hcard, aux_sym_6395⟩ := hB q.ResidueField κ μ r (card σ) S
    (Fintype.card_le_of_injective t h_step_8229) (fun v aux_sym_6589 => aux_sym_6589) hdim
  refine ⟨B, e, hcard, fun hmem => aux_sym_6395 ?_⟩
  have h := (hφ _).2 hmem
  rw [RingHom.map_det] at h
  refine Eq.trans ?_ h
  congr 1
  ext i j
  simp only [r, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, pderiv_map]
  congr 1
  exact (mvpoly_aeval_eq_lem_31 _).symm

end aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs5786
