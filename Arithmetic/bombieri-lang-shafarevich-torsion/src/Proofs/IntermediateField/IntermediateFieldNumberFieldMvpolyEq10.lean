module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly46
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationEq4
public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly11
public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly30
public import Proofs.IntermediateField.IntermediateFieldNumberFieldValuationLe5
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyExists

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs1945.AuxNs764
open NumberField IsDedekindDomain MvPolynomial

variable {g M : ℕ} {hM : 0 < M} {L : Type} [Field L] {F : Type} [Field F] [Algebra L F]
  {ρ : MvPolynomial (aux_sym_10374 g M) L →ₐ[L] F}

theorem aux_eq_lem_744 (hρ : ρ (X (aux_sym_5276 hM)) ≠ 0) :
    auxDef_13540 hM ρ (aux_sym_5276 hM) = 1 :=
  Subtype.ext (div_self hρ)

theorem intermediate_field_eq_lem_34 : IntermediateField.adjoin L (Set.range (auxDef_13540 hM ρ)) = ⊤ := by
  apply IntermediateField.map_injective (intermediateFieldMvpolyAlgHomDef_5 hM ρ).val
  rw [IntermediateField.adjoin_map, ← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val,
    ← Set.range_comp]
  rfl

theorem alg_hom_sum_eq_of_ring_hom_lem_2 {L' K' : Type} [Field L'] [Field K'] [Algebra L' K']
    [Algebra (intermediateFieldMvpolyAlgHomDef_5 hM ρ) K'] (j : L →+* L')
    (hj : (algebraMap L' K').comp j =
      (algebraMap (intermediateFieldMvpolyAlgHomDef_5 hM ρ) K').comp (algebraMap L (intermediateFieldMvpolyAlgHomDef_5 hM ρ)))
    (a : aux_sym_10374 g M → L) :
    mvpolyAlgHomSumDef hM ρ (fun c => j (a c)) = algebraMap (intermediateFieldMvpolyAlgHomDef_5 hM ρ) K'
      (∑ c, algebraMap L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) (a c) * auxDef_13540 hM ρ c) := by
  simp only [mvpolyAlgHomSumDef, map_sum, map_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← RingHom.comp_apply (algebraMap L' K') j, hj, RingHom.comp_apply]

theorem alg_hom_sum_lem (a : aux_sym_10374 g M → L) :
    mvpolyAlgHomSumDef hM ρ (L' := L) (K' := intermediateFieldMvpolyAlgHomDef_5 hM ρ) a =
      ∑ c, algebraMap L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) (a c) * auxDef_13540 hM ρ c := by
  simp [mvpolyAlgHomSumDef]

theorem alg_hom_sum_eq_lem_9 (hρ : ρ (X (aux_sym_5276 hM)) ≠ 0) :
    ∑ c, algebraMap L (intermediateFieldMvpolyAlgHomDef_5 hM ρ)
      (if c = aux_sym_5276 hM then 1 else 0) * auxDef_13540 hM ρ c = 1 := by
  simp [apply_ite, ite_mul, aux_eq_lem_744 hρ]

theorem aux_lem_24034 (hA : AuxNs2882) (hP : intermediateFieldMvpolyPolyDef) (hU : AuxNs3141)
    (hG : AuxNs919) : AuxNs764 := by
  intro h_step_11989 _ h_step_10487 _ g M hM L _ _ F _ _ ρ δ hρ aux_sym_8921 halg aux_sym_6778
  obtain ⟨aux_sym_5130, hind, hint⟩ := hA L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) g _ (auxDef_13540 hM ρ)
    intermediate_field_eq_lem_34 aux_sym_6778
  obtain ⟨u, hu⟩ : ∃ u : Fin g → intermediateFieldMvpolyAlgHomDef_5 hM ρ,
      u = fun j => ∑ c, algebraMap L _ (aux_sym_5130 j c) * auxDef_13540 hM ρ c := ⟨_, rfl⟩
  rw [← hu] at hind hint
  let a' : Fin (g + 1) → aux_sym_10374 g M → L :=
    Fin.cons (fun c => if c = aux_sym_5276 hM then 1 else 0) aux_sym_5130
  have h_step_45088 : ∑ c, algebraMap L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) (a' 0 c) * auxDef_13540 hM ρ c = 1 :=
    alg_hom_sum_eq_lem_9 hρ
  have h_step_6716 : ∀ i, ∑ c, algebraMap L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) (a' i.succ c) *
      auxDef_13540 hM ρ c = u i := fun i => by simp [a', hu]
  have hu' : (fun i : Fin g => mvpolyAlgHomSumDef hM ρ (L' := L) (K' := intermediateFieldMvpolyAlgHomDef_5 hM ρ)
      (a' i.succ) / mvpolyAlgHomSumDef hM ρ (a' 0)) = u := by
    funext i
    rw [alg_hom_sum_lem, alg_hom_sum_lem, h_step_45088, div_one, h_step_6716]
  have hfin : FiniteDimensional (IntermediateField.adjoin L (Set.range u))
      (intermediateFieldMvpolyAlgHomDef_5 hM ρ) := by
    have h := (aux_sym_8921 L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) a' (by simp) (by rw [hu']; exact hind)).1
    rwa [hu'] at h
  have aux_sym_8993 : IsTranscendenceBasis L u := by
    obtain ⟨x, hx⟩ := aux_sym_6778
    exact hind.isTranscendenceBasis_of_trdeg_le_of_finite hx.cardinalMk_eq_trdeg.ge
  obtain ⟨θ, f, A, B, D, hadj, h_step_16576, aux_sym_5102, h_step_20222, hD⟩ := hP L _ g u hind hfin
  obtain ⟨S, hS⟩ := hG L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) g u θ f A B D (aux_sym_10374 g M)
    (Fin g × aux_sym_10374 g M) (auxDef_13540 hM ρ) (fun p => aux_sym_5130 p.1 p.2) aux_sym_8993 halg hadj aux_sym_5102 hD
    hint
  refine ⟨S, L, inferInstance, inferInstance, RingHom.id L, ?_⟩
  intro L' K' _ _ _ _ _ b hb j hj w' hw'
  have hbj : b = j := by
    ext x
    apply (algebraMap L' K').injective
    exact (RingHom.congr_fun hb.1 x).symm.trans (RingHom.congr_fun hj x).symm
  subst hbj
  have hc : IsCompositumInternal b (algebraMap L (intermediateFieldMvpolyAlgHomDef_5 hM ρ)) (algebraMap L' K')
      (algebraMap (intermediateFieldMvpolyAlgHomDef_5 hM ρ) K') := by
    rwa [RingHom.comp_id] at hb
  obtain ⟨h_step_5858, h_step_18062, h_step_47028, hf, hB', h_step_19628, h_step_5181, he, hs⟩ :=
    hS L' K' b (algebraMap _ K') hc w' hw'
  letI : Algebra L L' := b.toAlgebra
  letI : Algebra L K' := ((algebraMap (intermediateFieldMvpolyAlgHomDef_5 hM ρ) K').comp
    (algebraMap L (intermediateFieldMvpolyAlgHomDef_5 hM ρ))).toAlgebra
  haveI : IsScalarTower L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower L L' K' := IsScalarTower.of_algebraMap_eq fun x => (RingHom.congr_fun hj x).symm
  let a'' : Fin (g + 1) → aux_sym_10374 g M → L' := fun i c => b (a' i c)
  have aux_sym_8385 : ∀ i, mvpolyAlgHomSumDef hM ρ (K' := K') (a'' i) = algebraMap _ K'
      (∑ c, algebraMap L (intermediateFieldMvpolyAlgHomDef_5 hM ρ) (a' i c) * auxDef_13540 hM ρ c) :=
    fun i => alg_hom_sum_eq_of_ring_hom_lem_2 b hj (a' i)
  have hT : (fun i : Fin g => mvpolyAlgHomSumDef hM ρ (K' := K') (a'' i.succ) /
      mvpolyAlgHomSumDef hM ρ (K' := K') (a'' 0)) = algebraMap _ K' ∘ u := by
    funext i
    rw [aux_sym_8385, aux_sym_8385, h_step_45088, map_one, div_one, h_step_6716]
    rfl
  have htop := AuxNs1271.intermediate_field_alg_hom_eq_of_ring_hom_lem b hc
  have h_step_10328 : FiniteDimensional (IntermediateField.adjoin L' (Set.range (algebraMap _ K' ∘ u))) K' := by
    have h := (aux_sym_8921 L' K' a'' htop (by rw [hT]; exact h_step_5858)).1
    rwa [hT] at h
  obtain ⟨O, h_step_41784, h_step_43160, hrank⟩ := h_step_11989 L' K' g (algebraMap _ K' ∘ u) w' h_step_5858
    (Algebra.IsAlgebraic.of_finite _ _)
  have h_step_35968 : A.map (MvPolynomial.map b) * f.map (MvPolynomial.map b) +
      B.map (MvPolynomial.map b) * Polynomial.derivative (f.map (MvPolynomial.map b)) =
      Polynomial.C (MvPolynomial.map b D) := by
    have h := congrArg (Polynomial.map (MvPolynomial.map b)) h_step_20222
    simpa [Polynomial.map_add, Polynomial.map_mul, Polynomial.derivative_map] using h
  obtain ⟨aux_sym_1515, hres⟩ := hU L' K' g (algebraMap _ K' ∘ u) (algebraMap _ K' θ) w'
    (f.map (MvPolynomial.map b)) (A.map (MvPolynomial.map b)) (B.map (MvPolynomial.map b))
    (MvPolynomial.map b D) O h_step_18062 (h_step_16576.map _) h_step_47028 h_step_35968
    (fun i d => by simpa [Polynomial.coeff_map, MvPolynomial.coeff_map] using hf i d)
    (fun i d => by simpa [Polynomial.coeff_map, MvPolynomial.coeff_map] using hB' i d)
    (fun d => by simpa [MvPolynomial.coeff_map] using h_step_19628 d)
    (by obtain ⟨d, hd⟩ := h_step_5181; exact ⟨d, by simpa [MvPolynomial.coeff_map] using hd⟩)
    h_step_41784 h_step_43160 hrank
  obtain ⟨O', h_step_40423, h_step_206⟩ := h_step_10487 L' K' g w' O (algebraMap _ K' ∘ u) h_step_5858 h_step_10328 h_step_41784 aux_sym_1515 hres
  refine ⟨a'', 0, 1, O', by simp, ?_, ?_, ?_, ?_⟩
  · intro i c
    refine Fin.cases ?_ (fun i => ?_) i
    · by_cases h : c = aux_sym_5276 hM <;> simp [a'', a', h]
    · simpa [a'', a'] using he (i, c)
  · rw [aux_sym_8385, h_step_45088, map_one]
    exact one_ne_zero
  · intro c
    rw [aux_sym_8385, h_step_45088, map_one, div_one, ← SetLike.mem_coe, h_step_40423]
    exact hs O h_step_41784 c
  · convert h_step_206 using 1
    rw [← hT]
    funext i
    simp

end aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs1945.AuxNs764

namespace aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs1945

public theorem aux_lem_2754 : AuxNs764 :=
  AuxNs764.aux_lem_24034 AuxNs764.aux_sym_5028 AuxNs764.aux_lem_16387
    AuxNs764.aux_lem_26764 AuxNs764.aux_lem_33

end aux_sym_5167.aux_sym_6953.AuxNs4886.AuxNs1945
