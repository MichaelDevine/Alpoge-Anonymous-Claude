module
public import Proofs.Galois.GaloisIntermediateFieldNumberField31
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationIff2
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly107

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs3120
open MvPolynomial AuxNs1822

variable (S : AuxNs1802) {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]

private theorem eq_of_intermediate_field_alg_hom_lem_18 {P : S.G.AuxStruct13 K} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → K} (h_step_39708 : P.AuxNs346 ξ)
    (h_step_52872 : ξ o = 1) (hξ : IntermediateField.adjoin S.E (Set.range ξ) = ⊤) {f g : K →ₐ[S.E] K}
    (hfg : S.G.map S.homogeneous (f.restrictScalars S.k) P = S.G.map S.homogeneous (g.restrictScalars S.k) P) :
    f = g := by
  have h1 := S.G.aux_lem_17408 S.homogeneous (f.restrictScalars S.k) h_step_39708
  have h2 := S.G.aux_lem_17408 S.homogeneous (g.restrictScalars S.k) h_step_39708
  rw [hfg] at h1
  obtain ⟨u, -, h_step_54074⟩ := h2.aux_lem_11091 h1
  have hu1 : u = 1 := by simpa [h_step_52872] using (congrFun h_step_54074 o).symm
  have h_step_40667 : (fun i => f (ξ i)) = fun i => g (ξ i) := by
    funext i
    simpa [hu1] using congrFun h_step_54074 i
  ext z
  have hmem : z ∈ IntermediateField.adjoin S.E (Set.range ξ) := hξ ▸ IntermediateField.mem_top
  obtain ⟨a, b, rfl⟩ := (IntermediateField.mem_adjoin_range_iff S.E ξ z).1 hmem
  have hq : ∀ q : MvPolynomial (Fin (S.r + 1)) S.E, f (aeval ξ q) = g (aeval ξ q) := fun q => by
    rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, comp_aeval, comp_aeval, h_step_40667]
  rw [map_div₀, map_div₀, hq a, hq b]

private theorem aux_lem_28708 (τ : K ≃ₐ[S.E] K) (D : Derivation S.E K K) :
    ∃ D' : Derivation S.E K K, ∀ t, D' (τ t) = τ (D t) := by
  refine ⟨Derivation.mk' (τ.toLinearMap.comp (D.toLinearMap.comp τ.symm.toLinearMap)) fun a b => ?_, fun t => ?_⟩
  · show τ (D (τ.symm (a * b))) = a • τ (D (τ.symm b)) + b • τ (D (τ.symm a))
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, AlgEquiv.apply_symm_apply]
  · show τ (D (τ.symm (τ t))) = τ (D t)
    rw [AlgEquiv.symm_apply_apply]

private theorem eq_of_derivation_alg_hom_lem_4 {P : S.G.AuxStruct13 K} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → K} (h : S.ω.auxDef_5983 o ξ)
    (h_step_39708 : P.AuxNs346 ξ) {b : S.G.AuxStruct13 S.E} (τ : K ≃ₐ[S.E] K)
    (hτ : S.G.map S.homogeneous ((τ : K →ₐ[S.E] K).restrictScalars S.k) P = P + S.const K b)
    (D D' : Derivation S.E K K) (hD : ∀ t, D' (τ t) = τ (D t)) (a : Fin S.ω.g) :
    S.ω.aux_sym_42 a o ξ D' = τ (S.ω.aux_sym_42 a o ξ D) := by
  have h1 := S.G.aux_lem_3786 S.homogeneous ((τ : K →ₐ[S.E] K).restrictScalars S.k) a (D.restrictScalars S.k)
    (D'.restrictScalars S.k) (fun t => hD t) P
  have h2 := congrFun (S.eq_zero_of_derivation_lem_93 D' b) a
  change S.G.aux_sym_198 S.homogeneous a (D'.restrictScalars S.k) (S.const K b) = 0 at h2
  have e1 := S.G.aux_lem_11449 S.homogeneous a (D'.restrictScalars S.k) h_step_39708 h
  have e2 := S.G.aux_lem_11449 S.homogeneous a (D.restrictScalars S.k) h_step_39708 h
  rw [hτ, map_add, h2, add_zero, e1, e2] at h1
  exact h1

theorem eq_of_intermediate_field_derivation_lem_2 {P : S.G.AuxStruct13 K}
    (hP : S.AuxNs48 P) {S₀ : AddSubgroup (S.G.AuxStruct13 S.E)} (h_step_11691 : S₀ ≤ S.aux_sym_9847 P) (aux_sym_2075 : AuxNs53 S₀)
    {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → K} (h : S.ω.auxDef_5983 o ξ) (h_step_39708 : P.AuxNs346 ξ) (C : IntermediateField S.E K)
    (hN : ∀ D : Derivation S.E K K,
      AuxNs2099 (fun (D : Derivation S.E K K) a => S.ω.aux_sym_42 a o ξ D) D ↔ ∀ f ∈ C, D f = 0)
    {s : S.G.AuxStruct13 S.E} (hs : s ∈ S₀) (τ : K →ₐ[S.E] K)
    (hτ : S.G.map S.homogeneous (τ.restrictScalars S.k) P = P + S.const K s) (f : K) (hf : f ∈ C) : τ f = f := by
  classical
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap S.E K).injective
  have hξ : IntermediateField.adjoin S.E (Set.range ξ) = ⊤ := AuxNs1802.AuxNs48.aux_sym_5582 S hP h_step_39708 h.2.1
  obtain ⟨T, hT⟩ := AuxNs1802.AuxNs48.aux_lem_14754 S hP
  obtain ⟨m, e', σ, h_step_16004, h_step_21479, h_step_33981⟩ :=
    IntermediateFieldDerivationNs38.aux_lem_4888 (LinearMap.range (derivationLinearMapFinsetDef_2 (E := S.E) S.ω o ξ))
  have h_step_23151 : ∀ (b : S.aux_sym_9847 P) s' a, T (.ofAdd b) (e' s' a) = e' s' a := by
    intro b s' a
    set aux_sym_7745 := T (.ofAdd b)
    have hV : ∀ v ∈ LinearMap.range (derivationLinearMapFinsetDef_2 (E := S.E) S.ω o ξ),
        (fun a => aux_sym_7745 (v a)) ∈ LinearMap.range (derivationLinearMapFinsetDef_2 (E := S.E) S.ω o ξ) := by
      rintro _ ⟨D, rfl⟩
      obtain ⟨D', hD'⟩ := aux_lem_28708 S aux_sym_7745 D
      exact ⟨D', funext fun a => eq_of_derivation_alg_hom_lem_4 S h h_step_39708 aux_sym_7745 (hT b) D D' hD' a⟩
    have h1 := h_step_33981 _ (hV _ (h_step_16004 s'))
    have h3 : ∀ t, aux_sym_7745 (e' s' (σ t)) = if s' = t then 1 else 0 := fun t => by
      rw [h_step_21479]
      split_ifs <;> simp
    have h4 : (∑ t, aux_sym_7745 (e' s' (σ t)) • e' t) = e' s' := by
      simp only [h3, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    exact (congrFun h1 a).trans (congrFun h4 a)
  have h_step_48534 : ∀ D : Derivation S.E K K, (∀ s' a, D (e' s' a) = 0) →
      AuxNs2099 (fun (D : Derivation S.E K K) a => S.ω.aux_sym_42 a o ξ D) D := by
    intro D hD u
    have hu := h_step_33981 _ (LinearMap.mem_range_self (derivationLinearMapFinsetDef_2 (E := S.E) S.ω o ξ) u)
    have h_step_32482 : (fun a => D (derivationLinearMapFinsetDef_2 S.ω o ξ u a)) = ∑ t, D (derivationLinearMapFinsetDef_2 S.ω o ξ u (σ t)) • e' t := by
      funext a
      conv_lhs => rw [hu]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, Derivation.leibniz, hD, mul_zero,
        smul_zero, zero_add]
      refine Finset.sum_congr rfl fun t _ => ?_
      ring
    obtain ⟨s₁, hs₁⟩ := (Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (h_step_16004 t) :
      ∑ t, D (derivationLinearMapFinsetDef_2 S.ω o ξ u (σ t)) • e' t ∈ LinearMap.range (derivationLinearMapFinsetDef_2 (E := S.E) S.ω o ξ))
    exact ⟨s₁, h_step_32482.trans hs₁.symm⟩
  set τ' : Multiplicative S₀ →* (K ≃ₐ[S.E] K) :=
    T.comp (AddMonoidHom.toMultiplicative (AddSubgroup.inclusion h_step_11691)) with hτ'
  set L := IntermediateField.fixedField τ'.range
  have hL : ∀ (y : L) (b : Multiplicative S₀), τ' b y = y := fun y b => by
    have hy := y.2
    rw [IntermediateField.mem_fixedField_iff] at hy
    exact hy _ ⟨b, rfl⟩
  have h_step_44003 : ∀ s' a, e' s' a ∈ L := fun s' a => by
    rw [IntermediateField.mem_fixedField_iff]
    rintro g ⟨b, rfl⟩
    exact h_step_23151 (AddSubgroup.inclusion h_step_11691 (Multiplicative.toAdd b)) s' a
  haveI : CharZero L := charZero_of_injective_algebraMap (algebraMap S.E L).injective
  have halg : IsAlgebraic L f := by
    refine IntermediateFieldDerivationNs38.of_derivation_lem_247 fun D => ?_
    have hst := h_step_48534 (D.restrictScalars S.E) fun s' a => D.map_algebraMap ⟨e' s' a, h_step_44003 s' a⟩
    exact (hN _).1 hst f hf
  have aux_sym_5102 : ∀ b : Multiplicative S₀, τ' b • f ∈ (minpoly L f).rootSet K := by
    intro b
    rw [Polynomial.mem_rootSet]
    refine ⟨minpoly.ne_zero halg.isIntegral, ?_⟩
    let h_step_32496 : K →ₐ[L] K := { ((τ' b : K ≃ₐ[S.E] K) : K →+* K) with commutes' := fun y => hL y b }
    have h1 := Polynomial.aeval_algHom_apply h_step_32496 f (minpoly L f)
    rw [minpoly.aeval, map_zero] at h1
    exact h1
  have hfin : (Set.range fun b : Multiplicative S₀ => τ' b • f).Finite :=
    (Polynomial.rootSet_finite (minpoly L f) K).subset (Set.range_subset_iff.2 aux_sym_5102)
  set b₀ : S.aux_sym_9847 P := AddSubgroup.inclusion h_step_11691 ⟨s, hs⟩
  have h_step_52148 : τ = (T (.ofAdd b₀) : K →ₐ[S.E] K) := eq_of_intermediate_field_alg_hom_lem_18 S h_step_39708 h.2.1 hξ (by rw [hτ, hT b₀]; rfl)
  have h0 := aux_sym_2075.aux_lem_584 τ' hfin (.ofAdd ⟨s, hs⟩)
  rw [h_step_52148]
  exact h0

end AuxNs3019.AuxNs3294.AuxNs3120
