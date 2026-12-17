import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly79

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs4657.AuxNs5693

open Algebra.TensorProduct IntermediateField
open scoped TensorProduct

section

variable {k F k' F' : Type} [Field k] [Field F] [Algebra k F] [Field k'] [Field F']
  [Algebra k' F'] [Algebra k k'] [Algebra k F'] [Algebra F F'] [IsScalarTower k k' F']
  [IsScalarTower k F F']

variable (k F k' F') in
def auxDef_21 : k' ⊗[k] F →ₐ[k'] F' :=
  productLeftAlgHom (Algebra.ofId k' F') (IsScalarTower.toAlgHom k F F')

theorem alg_hom_eq_lem_405 (c : k') (f : F) :
    auxDef_21 k F k' F' (c ⊗ₜ f) = algebraMap k' F' c * algebraMap F F' f := by
  simp [auxDef_21, Algebra.ofId_apply]


theorem aux_eq_lem_14859 (z : k' ⊗[k] F) :
    auxDef_21 k F k' F' z = productMap (IsScalarTower.toAlgHom k k' F') (IsScalarTower.toAlgHom k F F') z := by
  induction z with
  | tmul c f => simp [auxDef_21, Algebra.ofId_apply]
  | add a b ha hb => simp [map_add, ha, hb]


theorem aux_lem_8595 {L : Type} [Field L] [Algebra k' L] (hL : AuxNs699 k' L)
    (y : Option (Fin 1) → L) : ¬ AlgebraicIndependent k' y := by
  intro hy
  obtain ⟨_, _, x, hx, hfin⟩ := hL
  have halg : Algebra.IsAlgebraic (adjoin k' {x}) L := Algebra.IsAlgebraic.of_finite _ _
  rw [isAlgebraic_adjoin_iff_top] at halg
  have hb : IsTranscendenceBasis k' ![x] := by
    refine isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.mpr
      ⟨algebraicIndependent_iff_transcendental.mpr hx, ?_⟩
    rwa [show Set.range ![x] = {x} by ext; simp [eq_comm]]
  have h1 := hb.cardinalMk_eq_trdeg
  have h2 := hy.cardinalMk_le_trdeg
  rw [← h1] at h2
  simp at h2


theorem injective_of_alg_hom_lem (hE : auxDef_7317) [AuxNs699 k F] [IsAlgClosed k']
    (h_step_31574 : ∃ x : F, Transcendental k' (algebraMap F F' x)) :
    Function.Injective (auxDef_21 k F k' F') := by
  obtain ⟨L, _, _, _, _, _, _, hL, -, h_step_2308⟩ := hE k F k'
  have hφ : Function.Injective (auxDef_21 k F k' L) := by
    intro a b h
    apply h_step_2308
    rwa [← aux_eq_lem_14859, ← aux_eq_lem_14859]
  have : IsDomain (k' ⊗[k] F) := Function.Injective.isDomain (auxDef_21 k F k' L) hφ
  obtain ⟨x, hx⟩ := h_step_31574
  rw [injective_iff_map_eq_zero]
  intro s hs
  by_contra hs0
  set t : k' ⊗[k] F := 1 ⊗ₜ x with h_step_26333
  have h_step_1804 : auxDef_21 k F k' F' t = algebraMap F F' x := by simp [t, alg_hom_eq_lem_405]
  have ht : Transcendental k' t := fun h => hx (h_step_1804 ▸ h.algHom (auxDef_21 k F k' F'))
  have h1 : AlgebraicIndependent k' ![t] := algebraicIndependent_iff_transcendental.mpr ht
  have h2 : ¬ AlgebraicIndependent k' (fun o : Option (Fin 1) => o.elim s ![t]) := fun h =>
    aux_lem_8595 hL _ (h.map' hφ)
  rw [AlgebraicIndependent.option_iff, not_and] at h2
  have h3 : IsAlgebraic (Algebra.adjoin k' (Set.range ![t])) s := not_not.mp (h2 h1)
  obtain ⟨q, aux_sym_2439, hq⟩ :=
    h3.exists_nonzero_coeff_and_aeval_eq_zero (mem_nonZeroDivisors_of_ne_zero hs0)
  have e : Polynomial.aeval s q =
      s * Polynomial.aeval s q.divX + algebraMap _ (k' ⊗[k] F) (q.coeff 0) := by
    calc Polynomial.aeval s q
        = Polynomial.aeval s (Polynomial.X * q.divX + Polynomial.C (q.coeff 0)) := by
          rw [Polynomial.X_mul_divX_add]
      _ = _ := by rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
  have key : auxDef_21 k F k' F' ((q.coeff 0 : Algebra.adjoin k' (Set.range ![t])) : k' ⊗[k] F) = 0 := by
    have := congrArg (auxDef_21 k F k' F') hq
    rw [e, map_add, map_mul, hs, zero_mul, zero_add] at this
    exact this.trans (map_zero _)
  obtain ⟨P, hP⟩ : ∃ P : Polynomial k', Polynomial.aeval t P = (q.coeff 0 : k' ⊗[k] F) := by
    have hr : Set.range ![t] = {t} := by ext; simp
    have hm : ((q.coeff 0 : Algebra.adjoin k' (Set.range ![t])) : k' ⊗[k] F) ∈ Algebra.adjoin k' {t} :=
      hr ▸ (q.coeff 0).2
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hm
    exact hm
  apply hx
  refine ⟨P, ?_, ?_⟩
  · rintro rfl
    apply aux_sym_2439
    exact Subtype.ext (by simpa using hP.symm)
  · rw [← h_step_1804, Polynomial.aeval_algHom_apply, hP]
    exact key


theorem lin_indep_alg_hom_lem_4 (hinj : Function.Injective (auxDef_21 k F k' F')) {ι : Type} (v : ι → F)
    (aux_sym_6589 : LinearIndependent k v) : LinearIndependent k' (algebraMap F F' ∘ v) := by
  have h := Module.Flat.linearIndependent_one_tmul (S := k') aux_sym_6589
  have h' := h.map' (auxDef_21 k F k' F').toLinearMap (LinearMap.ker_eq_bot.mpr hinj)
  convert h' using 1
  ext i
  simp [alg_hom_eq_lem_405]


theorem lin_indep_iff_lem {R A : Type} [Field R] [CommRing A] [Algebra R A] (x : A) :
    Transcendental R x ↔ LinearIndependent R (fun n : ℕ => x ^ n) := by
  have h := Polynomial.linearIndependent_powers_iff_aeval (Algebra.lmul R A x) 1
  have e1 : (fun n : ℕ => ((Algebra.lmul R A x) ^ n) 1) = fun n => x ^ n := by
    ext n
    rw [← map_pow]
    simp
  have e2 : ∀ p : Polynomial R, Polynomial.aeval (Algebra.lmul R A x) p 1 = Polynomial.aeval x p := by
    intro p
    rw [Polynomial.aeval_algHom_apply]
    simp
  rw [e1] at h
  simp only [e2] at h
  rw [h, transcendental_iff]


theorem aux_lem_4755 (hinj : Function.Injective (auxDef_21 k F k' F')) (x : F) (hx : Transcendental k x) :
    Transcendental k' (algebraMap F F' x) := by
  rw [lin_indep_iff_lem] at hx ⊢
  simpa [Function.comp_def] using lin_indep_alg_hom_lem_4 hinj _ hx


theorem of_alg_hom_lem_158 [AuxNs699 k F] [IsAlgClosed k'] (hinj : Function.Injective (auxDef_21 k F k' F'))
    (hgen : adjoin k' (Set.range (algebraMap F F')) = ⊤) : AuxNs699 k' F' := by
  obtain ⟨_, _, x, hx, hfin⟩ := ‹AuxNs699 k F›
  set x' := algebraMap F F' x
  set K := adjoin k ({x} : Set F)
  set K' := adjoin k' ({x'} : Set F')
  have aux_sym_5060 : ∀ c ∈ K, algebraMap F F' c ∈ K' := by
    intro c hc
    have h1 : IsScalarTower.toAlgHom k F F' c ∈ K.map (IsScalarTower.toAlgHom k F F') :=
      ⟨c, hc, rfl⟩
    rw [IntermediateField.adjoin_map, Set.image_singleton] at h1
    have h2 : adjoin k ({IsScalarTower.toAlgHom k F F' x} : Set F') ≤ K'.restrictScalars k := by
      rw [adjoin_le_iff, Set.singleton_subset_iff]
      exact subset_adjoin k' _ (Set.mem_singleton _)
    exact h2 h1
  let φ : K →+* K' := ((algebraMap F F').comp K.val.toRingHom).codRestrict K' fun c => aux_sym_5060 c c.2
  let b := Module.finBasis K F
  set S := Set.range fun i => algebraMap F F' (b i)
  have hint : ∀ y ∈ S, IsIntegral K' y := by
    rintro _ ⟨i, rfl⟩
    exact IsIntegral.map_of_comp_eq φ (algebraMap F F') (by ext; rfl)
      (Algebra.IsIntegral.isIntegral (b i))
  have hfd : FiniteDimensional K' (adjoin K' S) := IntermediateField.finiteDimensional_adjoin hint
  have htop : adjoin K' S = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hy : y ∈ (adjoin K' S).restrictScalars k' := by
      have hle : adjoin k' (Set.range (algebraMap F F')) ≤ (adjoin K' S).restrictScalars k' := by
        rw [adjoin_le_iff]
        rintro _ ⟨f, rfl⟩
        rw [← b.sum_repr f, map_sum]
        refine sum_mem fun i _ => ?_
        rw [Algebra.smul_def, map_mul]
        refine mul_mem ?_ (subset_adjoin K' S ⟨i, rfl⟩)
        exact (adjoin K' S).algebraMap_mem (φ (b.repr f i))
      exact hle (hgen ▸ IntermediateField.mem_top)
    exact hy
  refine ⟨inferInstance, ?_, x', aux_lem_4755 hinj x hx, ?_⟩
  · exact charZero_of_injective_algebraMap (algebraMap k k').injective
  · exact ((IntermediateField.equivOfEq htop).trans IntermediateField.topEquiv).toLinearEquiv.finiteDimensional


end

end aux_sym_5167.AuxNs6291.AuxNs4657.AuxNs5693
