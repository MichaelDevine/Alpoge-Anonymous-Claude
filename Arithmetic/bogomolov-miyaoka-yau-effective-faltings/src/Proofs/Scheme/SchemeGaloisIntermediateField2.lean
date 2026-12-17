import Proofs.Scheme.IntegralSchemeIntermediateFieldDefs

noncomputable section

namespace aux_sym_5167.AuxNs6225.Scheme

open Module AuxNs6291 IntermediateField NumberField AuxNs5946 AuxNs2369 KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

namespace AuxNs4793

theorem galois_lem (F : Type) [Field F] [NumberField F] [Algebra F aux_sym_7787] : IsGalois F aux_sym_7787 := by
  have : IsScalarTower ℚ F aux_sym_7787 := IsScalarTower.of_algebraMap_eq fun x => by
    rw [eq_ratCast (algebraMap ℚ aux_sym_7787), eq_ratCast (algebraMap ℚ F), map_ratCast]
  have : Algebra.IsAlgebraic F aux_sym_7787 := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  have : IsAlgClosure F aux_sym_7787 := ⟨inferInstance, inferInstance⟩
  exact IsAlgClosure.isGalois F aux_sym_7787

theorem submodule_alg_hom_eq_of_number_field_lem (F : Type) [Field F] [NumberField F] [Algebra F aux_sym_7787] {n : ℕ} (c : Fin n → aux_sym_7787)
    (hc : LinearIndependent F c) :
    Submodule.span aux_sym_7787 (Set.range fun γ : aux_sym_7787 ≃ₐ[F] aux_sym_7787 => fun j => γ (c j)) = ⊤ := by
  classical
  have := galois_lem F
  by_contra hT
  obtain ⟨f, aux_sym_706, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hT)
  set Rel : Set (Fin n → aux_sym_7787) :=
    {b | b ≠ 0 ∧ ∀ γ : aux_sym_7787 ≃ₐ[F] aux_sym_7787, ∑ j, b j * γ (c j) = 0} with aux_sym_9300
  have hex : ∃ k, ∃ b ∈ Rel, (Finset.univ.filter fun j => b j ≠ 0).card = k := by
    refine ⟨_, fun j => f (fun i => if j = i then 1 else 0), ⟨?_, fun γ => ?_⟩, rfl⟩
    · intro h
      apply aux_sym_706
      refine LinearMap.ext fun x => ?_
      rw [LinearMap.pi_apply_eq_sum_univ f x, LinearMap.zero_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      have := congrFun h i
      simp only [Pi.zero_apply] at this
      rw [this, smul_zero]
    · have h := hf (Submodule.subset_span ⟨γ, rfl⟩)
      rw [LinearMap.mem_ker, LinearMap.pi_apply_eq_sum_univ f] at h
      simpa [smul_eq_mul, mul_comm] using h
  let aux_sym_5270 := Nat.find hex
  obtain ⟨b, hb, h_step_2843⟩ := Nat.find_spec hex
  have aux_sym_2099 : ∀ b' ∈ Rel, aux_sym_5270 ≤ (Finset.univ.filter fun j => b' j ≠ 0).card :=
    fun b' hb' => Nat.find_min' hex ⟨b', hb', rfl⟩
  obtain ⟨i0, h_step_3861⟩ := Function.ne_iff.1 hb.1
  have aux_sym_8999 : b i0 ≠ 0 := h_step_3861
  set aux_sym_8407 : Fin n → aux_sym_7787 := fun j => (b i0)⁻¹ * b j with hb1
  have h_step_26842 : aux_sym_8407 i0 = 1 := inv_mul_cancel₀ aux_sym_8999
  have h_step_41520 : ∀ j, b j = 0 → aux_sym_8407 j = 0 := fun j h => by simp [hb1, h]
  have h_step_43942 : ∀ γ : aux_sym_7787 ≃ₐ[F] aux_sym_7787, ∑ j, aux_sym_8407 j * γ (c j) = 0 := fun γ => by
    simp only [hb1, mul_assoc, ← Finset.mul_sum, hb.2 γ, mul_zero]
  have hfix : ∀ (δ : aux_sym_7787 ≃ₐ[F] aux_sym_7787) j, δ (aux_sym_8407 j) = aux_sym_8407 j := by
    intro δ
    by_contra aux_sym_8036
    push Not at aux_sym_8036
    set aux_sym_6691 : Fin n → aux_sym_7787 := fun j => aux_sym_8407 j - δ (aux_sym_8407 j) with hb2
    have h_step_45039 : aux_sym_6691 ≠ 0 := by
      obtain ⟨j, hj⟩ := aux_sym_8036
      exact Function.ne_iff.2 ⟨j, sub_ne_zero.2 (Ne.symm hj)⟩
    have h_step_4219 : ∀ γ : aux_sym_7787 ≃ₐ[F] aux_sym_7787, ∑ j, aux_sym_6691 j * γ (c j) = 0 := by
      intro γ
      have h1 := h_step_43942 γ
      have h2 := congrArg δ (h_step_43942 (γ.trans δ.symm))
      simp only [map_sum, map_mul, map_zero, AlgEquiv.trans_apply,
        AlgEquiv.apply_symm_apply] at h2
      simp only [hb2, sub_mul, Finset.sum_sub_distrib, h1, h2, sub_zero]
    have hlt : (Finset.univ.filter fun j => aux_sym_6691 j ≠ 0).card < aux_sym_5270 := by
      show _ < Nat.find hex
      rw [← h_step_2843]
      apply Finset.card_lt_card
      refine (Finset.ssubset_iff_of_subset ?_).2 ⟨i0, ?_, ?_⟩
      · intro j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro hj h
        apply hj
        simp [hb2, h_step_41520 j h]
      · simp [aux_sym_8999]
      · simp [hb2, h_step_26842]
    exact absurd (aux_sym_2099 aux_sym_6691 ⟨h_step_45039, h_step_4219⟩) (not_le.2 hlt)
  have hmem : ∀ j, ∃ a : F, algebraMap F aux_sym_7787 a = aux_sym_8407 j := fun j => by
    have : aux_sym_8407 j ∈ (⊥ : IntermediateField F aux_sym_7787) :=
      (InfiniteGalois.mem_bot_iff_fixed _).2 (fun δ => hfix δ j)
    exact IntermediateField.mem_bot.1 this
  choose a ha using hmem
  have hsum : ∑ j, a j • c j = 0 := by
    have := h_step_43942 AlgEquiv.refl
    simpa [Algebra.smul_def, ha] using this
  have h0 := ha i0
  rw [Fintype.linearIndependent_iff.1 hc a hsum i0, map_zero, h_step_26842] at h0
  exact zero_ne_one h0

section

variable {F K₀ K : Type} [Field F] [Field K₀] [Algebra F K₀] [Field K]
  [Algebra F aux_sym_7787] [Algebra K₀ K] [Algebra aux_sym_7787 K] [Algebra F K] [IsScalarTower F K₀ K]
  [IsScalarTower F aux_sym_7787 K]

theorem alg_hom_sum_eq_of_number_field_lem [NumberField F] (hadj : adjoin aux_sym_7787 (Set.range (algebraMap K₀ K)) = ⊤) (f : K) :
    ∃ a : aux_sym_7787 →₀ K₀, f = a.sum fun c k => algebraMap aux_sym_7787 K c * algebraMap K₀ K k := by
  have := galois_lem F
  have halg : ∀ x ∈ Set.range (algebraMap aux_sym_7787 K), IsAlgebraic K₀ x := by
    rintro _ ⟨c, rfl⟩
    have hc : IsAlgebraic F c := Algebra.IsAlgebraic.isAlgebraic c
    exact (hc.algHom (IsScalarTower.toAlgHom F aux_sym_7787 K)).tower_top K₀
  have htop : IntermediateField.adjoin K₀ (Set.range (algebraMap aux_sym_7787 K)) = ⊤ := by
    set L := IntermediateField.adjoin K₀ (Set.range (algebraMap aux_sym_7787 K)) with hL
    let L' : IntermediateField aux_sym_7787 K := L.toSubfield.toIntermediateField fun c =>
      IntermediateField.subset_adjoin K₀ _ ⟨c, rfl⟩
    have hle : adjoin aux_sym_7787 (Set.range (algebraMap K₀ K)) ≤ L' := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨k, rfl⟩
      exact L.algebraMap_mem k
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ L' := hle (hadj ▸ IntermediateField.mem_top)
    exact hx
  have hf : f ∈ Algebra.adjoin K₀ (Set.range (algebraMap aux_sym_7787 K)) := by
    rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic halg, htop]
    simp
  have aux_sym_446 : (Submonoid.closure (Set.range (algebraMap aux_sym_7787 K)) : Set K) =
      Set.range (algebraMap aux_sym_7787 K) := by
    refine le_antisymm ?_ Submonoid.subset_closure
    intro x hx
    have := (Submonoid.closure_le (S := (algebraMap aux_sym_7787 K).rangeS.toSubmonoid)).2
      (fun y hy => hy) hx
    exact this
  have hf' : f ∈ Submodule.span K₀ (Set.range (algebraMap aux_sym_7787 K)) := by
    have := (Subalgebra.mem_toSubmodule _).2 hf
    rwa [Algebra.adjoin_eq_span, aux_sym_446] at this
  obtain ⟨a, ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hf'
  refine ⟨a, ?_⟩
  rw [← ha]
  simp only [Finsupp.sum, Algebra.smul_def, mul_comm]

theorem lin_indep_alg_hom_eq_of_number_field_lem [NumberField F] (hadj : adjoin aux_sym_7787 (Set.range (algebraMap K₀ K)) = ⊤)
    (f : K) :
    ∃ (m : ℕ) (b : Fin m → aux_sym_7787) (k : Fin m → K₀), LinearIndependent F b ∧
      f = ∑ l, algebraMap aux_sym_7787 K (b l) * algebraMap K₀ K (k l) := by
  obtain ⟨a, rfl⟩ := alg_hom_sum_eq_of_number_field_lem (F := F) hadj f
  set C := Submodule.span F (a.support : Set aux_sym_7787)
  have : FiniteDimensional F C := FiniteDimensional.span_finset F a.support
  let aux_sym_1749 := Module.finBasis F C
  have hmem : ∀ c : a.support, (c : aux_sym_7787) ∈ C := fun c => Submodule.subset_span c.2
  let r : a.support → Fin (Module.finrank F C) → F := fun c => aux_sym_1749.repr ⟨c, hmem c⟩
  refine ⟨_, fun l => (aux_sym_1749 l : aux_sym_7787), fun l => ∑ c : a.support, r c l • a c, ?_, ?_⟩
  · exact aux_sym_1749.linearIndependent.map' C.subtype (Submodule.ker_subtype C)
  · have hc : ∀ c : a.support,
        (c : aux_sym_7787) = ∑ l, algebraMap F aux_sym_7787 (r c l) * (aux_sym_1749 l : aux_sym_7787) := by
      intro c
      have := congrArg Subtype.val (aux_sym_1749.sum_repr ⟨c, hmem c⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul, Algebra.smul_def] at this
      exact this.symm
    rw [Finsupp.sum, ← Finset.sum_coe_sort a.support]
    simp only [hc]
    simp only [map_sum, map_mul, Algebra.smul_def, ← IsScalarTower.algebraMap_apply,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end

end AuxNs4793

namespace AuxNs4793

section

variable {F K₀ K : Type} [Field F] [Field K₀] [Algebra F K₀] [Field K]
  [Algebra F aux_sym_7787] [Algebra K₀ K] [Algebra aux_sym_7787 K] [Algebra F K] [IsScalarTower F K₀ K]
  [IsScalarTower F aux_sym_7787 K]

theorem eq_of_derivation_ring_hom_lem_27 (hadj : adjoin aux_sym_7787 (Set.range (algebraMap K₀ K)) = ⊤) (X : Frame aux_sym_7787 K)
    (d : Derivation F K₀ K₀) (hD : ∀ a, X.D (algebraMap K₀ K a) = algebraMap K₀ K (d a))
    (σ : K ≃+* K) (γ : aux_sym_7787 ≃+* aux_sym_7787)
    (h_step_50796 : ∀ c, σ (algebraMap aux_sym_7787 K c) = algebraMap aux_sym_7787 K (γ c))
    (h_step_41279 : ∀ a, σ (algebraMap K₀ K a) = algebraMap K₀ K a) (x : K) :
    X.D (σ x) = σ (X.D x) := by
  let S : Subfield K :=
    { carrier := {x | X.D (σ x) = σ (X.D x)}
      mul_mem' := by
        intro x y hx hy
        simp only [Set.mem_ofPred_eq] at hx hy ⊢
        rw [map_mul, Derivation.leibniz, Derivation.leibniz, hx, hy]
        simp only [smul_eq_mul, map_add, map_mul]
      one_mem' := by simp
      add_mem' := by
        intro x y hx hy
        simp only [Set.mem_ofPred_eq] at hx hy ⊢
        simp only [map_add, hx, hy]
      zero_mem' := by simp
      neg_mem' := by
        intro x hx
        simp only [Set.mem_ofPred_eq] at hx ⊢
        simp only [map_neg, hx]
      inv_mem' := by
        intro x hx
        simp only [Set.mem_ofPred_eq] at hx ⊢
        rw [map_inv₀, Derivation.leibniz_inv, Derivation.leibniz_inv, hx]
        simp only [smul_eq_mul, map_mul, map_neg, map_pow, map_inv₀] }
  let E : IntermediateField aux_sym_7787 K := S.toIntermediateField fun c => by
    show X.D (σ _) = σ (X.D _)
    rw [h_step_50796, Derivation.map_algebraMap, Derivation.map_algebraMap, map_zero]
  have hle : adjoin aux_sym_7787 (Set.range (algebraMap K₀ K)) ≤ E := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨a, rfl⟩
    show X.D (σ _) = σ (X.D _)
    rw [h_step_41279, hD, h_step_41279]
  have hx : x ∈ E := hle (hadj ▸ IntermediateField.mem_top)
  exact hx

theorem aux_eq_lem_1796 {P Q : aux_sym_9762 aux_sym_7787 K} (h : P.R = Q.R) : P = Q := by
  cases P; cases Q; cases h; rfl

theorem invariant (hL : AuxNs2638) [AuxNs699 aux_sym_7787 K]
    (hadj : adjoin aux_sym_7787 (Set.range (algebraMap K₀ K)) = ⊤) (X : Frame aux_sym_7787 K)
    (d : Derivation F K₀ K₀) (hD : ∀ a, X.D (algebraMap K₀ K a) = algebraMap K₀ K (d a))
    (σ : K ≃+* K) (γ : aux_sym_7787 ≃+* aux_sym_7787)
    (h_step_50796 : ∀ c, σ (algebraMap aux_sym_7787 K c) = algebraMap aux_sym_7787 K (γ c))
    (h_step_41279 : ∀ a, σ (algebraMap K₀ K a) = algebraMap K₀ K a) (w : ℕ) (f : K)
    (hf : f ∈ X.R w 0) : σ f ∈ X.R w 0 := by
  have hcomm := eq_of_derivation_ring_hom_lem_27 hadj X d hD σ γ h_step_50796 h_step_41279
  let φ : AuxNs1877 aux_sym_7787 K K := ⟨σ, γ, h_step_50796⟩
  let ψ : AuxNs1877 aux_sym_7787 K K := ⟨σ.symm, γ.symm, fun c => by
    apply σ.injective
    rw [RingEquiv.apply_symm_apply, h_step_50796, RingEquiv.apply_symm_apply]⟩
  have h_step_14939 : ∀ Q : aux_sym_9762 aux_sym_7787 K, (Q.aux_sym_166 ψ).aux_sym_166 φ = Q := fun Q => by
    apply aux_eq_lem_1796
    ext x
    simp [aux_sym_9762.aux_sym_166, ValuationSubring.mem_comap, φ, ψ]
  have hK : ∀ P : aux_sym_9762 aux_sym_7787 K, X.K (P.aux_sym_166 φ) = X.K P := by
    intro P
    obtain ⟨z, hz⟩ := hL.fld_1474 aux_sym_7787 K P
    have h1 := (hL.fld_2163 aux_sym_7787 K K φ P z).1
    have h2 := (hL.fld_2163 aux_sym_7787 K K φ P (X.D z)).1
    rw [hL.fld_1197 aux_sym_7787 K X P z hz, hL.fld_1197 aux_sym_7787 K X (P.aux_sym_166 φ) (σ z) (h1.trans hz)]
    rw [hcomm]
    exact congrArg Neg.neg h2
  have e : X.R w 0 = aux_sym_2217 aux_sym_7787 ((w : ℤ) • X.K + 0) := rfl
  rw [e, hL.aux_sym_3971 aux_sym_7787 K] at hf ⊢
  intro Q
  obtain ⟨P, rfl⟩ : ∃ P : aux_sym_9762 aux_sym_7787 K, P.aux_sym_166 φ = Q := ⟨_, h_step_14939 Q⟩
  have hP := hf P
  simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.coe_zero, Pi.zero_apply, add_zero,
    smul_eq_mul, hK] at hP ⊢
  unfold aux_sym_9762.aux_decl_218 at hP ⊢
  have h1 := (hL.fld_2163 aux_sym_7787 K K φ P f).1
  rcases hP with h | h
  · left
    show σ f = 0
    rw [h, map_zero]
  · right
    exact h.trans_eq h1.symm

end

end AuxNs4793

theorem AuxNs4793 : auxDef_13140 := by
  intro hL hG h_step_18731 F K₀ _ _ _ _ h_step_36822 K _ _ _ _ _ _ _ _ X d hadj hx hD w
  obtain ⟨⟨ρ, h_step_23285, h_step_22640⟩, -, hind⟩ := hG F K₀ h_step_36822 K X d hadj hx hD
  have hreg : ∀ (w : ℕ) φ, aux_sym_8954 d w φ ↔ algebraMap K₀ K φ ∈ X.R w 0 :=
    h_step_18731 F K₀ h_step_36822 K X d hadj hx hD
  have h_step_26873 : ∀ w : ℕ,
      X.R w 0 = Submodule.span aux_sym_7787 (algebraMap K₀ K '' {φ | aux_sym_8954 d w φ}) := by
    intro w
    apply le_antisymm
    · intro f hf
      obtain ⟨m, b, k, hb, rfl⟩ := AuxNs4793.lin_indep_alg_hom_eq_of_number_field_lem (F := F) hadj f
      have hk : ∀ l, algebraMap K₀ K (k l) ∈ X.R w 0 := by
        intro l
        let aux_sym_6097 : (Fin m → aux_sym_7787) →ₗ[aux_sym_7787] K :=
          ∑ l, (LinearMap.proj l).smulRight (algebraMap K₀ K (k l))
        have h_step_48636 : ∀ v, aux_sym_6097 v = ∑ l, algebraMap aux_sym_7787 K (v l) * algebraMap K₀ K (k l) := by
          intro v
          simp [aux_sym_6097, Algebra.smul_def]
        have hle :
            Submodule.span aux_sym_7787 (Set.range fun γ : aux_sym_7787 ≃ₐ[F] aux_sym_7787 => fun j => γ (b j)) ≤
            (X.R w 0).comap aux_sym_6097 := by
          rw [Submodule.span_le]
          rintro _ ⟨γ, rfl⟩
          show aux_sym_6097 _ ∈ X.R w 0
          rw [h_step_48636]
          have := AuxNs4793.invariant hL hadj X d hD (ρ γ) γ.toRingEquiv (fun c => h_step_23285 γ c)
            (h_step_22640 γ) w _ hf
          simpa [map_sum, map_mul, h_step_23285, h_step_22640] using this
        rw [AuxNs4793.submodule_alg_hom_eq_of_number_field_lem F b hb] at hle
        have := hle (Submodule.mem_top (x := Pi.single l 1))
        simpa [h_step_48636, Pi.single_apply] using this
      refine Submodule.sum_mem _ fun l _ => ?_
      rw [← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k l, (hreg w (k l)).2 (hk l), rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨φ, hφ, rfl⟩
      exact (hreg w φ).1 hφ
  have hgen : finrank aux_sym_7787 (X.R 1 0) = aux_sym_2928 aux_sym_7787 K := by
    have h_step_10213 := hL.aux_sym_3234 aux_sym_7787 K X X.K
    have h_step_41128 := hL.fld_1093 aux_sym_7787 K X
    have h0 : finrank aux_sym_7787 (aux_sym_2217 aux_sym_7787 (X.K - X.K)) = 1 := by
      rw [sub_self]
      have hle := hL.fld_1456 aux_sym_7787 K 0 (by simp [AuxNs84.aux_sym_377])
      have : FiniteDimensional aux_sym_7787 (aux_sym_2217 aux_sym_7787 (0 : AuxNs84 aux_sym_7787 K)) := hL.fld_1753 aux_sym_7787 K 0
      have hpos : 0 < finrank aux_sym_7787 (aux_sym_2217 aux_sym_7787 (0 : AuxNs84 aux_sym_7787 K)) := by
        rw [Module.finrank_pos_iff_exists_ne_zero]
        refine ⟨⟨1, (hL.aux_sym_3971 aux_sym_7787 K 0 1).2 fun P => Or.inr ?_⟩, ?_⟩
        · have := hL.fld_124 aux_sym_7787 K P 1 one_ne_zero
          rw [map_one] at this
          simp [this]
        · intro h
          exact one_ne_zero (congrArg Subtype.val h)
      simp [AuxNs84.aux_sym_377] at hle
      omega
    have hX : X.R 1 0 = aux_sym_2217 aux_sym_7787 X.K := by simp [Frame.R]
    rw [hX]
    rw [h0] at h_step_10213
    omega
  refine ⟨h_step_26873 w, hgen, fun hw hg => ?_⟩
  set g := aux_sym_2928 aux_sym_7787 K with h_step_45057
  let ιF : K₀ →ₗ[F] K := (IsScalarTower.toAlgHom F K₀ K).toLinearMap
  let S : Submodule F K₀ := ((X.R w 0).restrictScalars F).comap ιF
  have hS : ∀ φ, φ ∈ S ↔ aux_sym_8954 d w φ := fun φ => (hreg w φ).symm
  have : FiniteDimensional aux_sym_7787 (X.R w 0) := hL.fld_1753 aux_sym_7787 K _
  have h_step_24921 : finrank aux_sym_7787 (X.R w 0) = dim g w := by
    have e : X.R w 0 = aux_sym_2217 aux_sym_7787 ((w : ℤ) • X.K + 0) := rfl
    have aux_sym_8921 : ((w : ℤ) • X.K + 0).aux_sym_377 = w * (2 * g - 2) := by
      rw [add_zero, ← hL.fld_1093 aux_sym_7787 K X]
      simp only [AuxNs84.aux_sym_377]
      rw [Finsupp.sum_smul_index (fun _ => rfl), Finsupp.mul_sum]
    have hw' : (2 : ℤ) ≤ w := by exact_mod_cast hw
    have hg' : (2 : ℤ) ≤ g := by exact_mod_cast hg
    have := hL.fld_1690 aux_sym_7787 K ((w : ℤ) • X.K + 0) (by
      rw [aux_sym_8921]
      nlinarith [mul_le_mul_of_nonneg_right hw' (show (0 : ℤ) ≤ 2 * g - 2 by linarith)])
    rw [aux_sym_8921] at this
    rw [e]
    show finrank aux_sym_7787 (aux_sym_2217 aux_sym_7787 _) = (2 * w - 1) * (g - 1)
    zify [show 1 ≤ 2 * w by omega, show 1 ≤ g by omega]
    rw [this]
    ring
  have hbound : ∀ (N : ℕ) (e : Fin N → K₀), LinearIndependent F e → (∀ i, e i ∈ S) →
      N ≤ finrank aux_sym_7787 (X.R w 0) := by
    intro N e he hS'
    have hi := hind N e he
    let v : Fin N → X.R w 0 := fun i => ⟨algebraMap K₀ K (e i), hS' i⟩
    have hcomp : algebraMap K₀ K ∘ e = (X.R w 0).subtype ∘ v := rfl
    rw [hcomp] at hi
    have aux_sym_6589 : LinearIndependent aux_sym_7787 v := LinearIndependent.of_comp _ hi
    simpa using aux_sym_6589.fintype_card_le_finrank
  have hfin : FiniteDimensional F S := by
    let aux_sym_9270 := Basis.ofVectorSpace F S
    have : Finite (Basis.ofVectorSpaceIndex F S) := by
      by_contra hinf
      rw [not_finite_iff_infinite] at hinf
      let em := Infinite.natEmbedding (Basis.ofVectorSpaceIndex F S)
      let e : Fin (finrank aux_sym_7787 (X.R w 0) + 1) → K₀ := fun j => (aux_sym_9270 (em j) : K₀)
      have he : LinearIndependent F e :=
        (aux_sym_9270.linearIndependent.comp _ (em.injective.comp Fin.val_injective)).map' S.subtype
          (Submodule.ker_subtype S)
      have := hbound _ e he (fun j => (aux_sym_9270 (em j)).2)
      omega
    exact Module.Finite.of_basis aux_sym_9270
  let aux_sym_1749 := Module.finBasis F S
  let e0 : Fin (finrank F S) → K₀ := fun i => (aux_sym_1749 i : K₀)
  have he0 : LinearIndependent F e0 := aux_sym_1749.linearIndependent.map' S.subtype (Submodule.ker_subtype S)
  have h_step_44837 : Submodule.span F (Set.range e0) = S := by
    have : Set.range e0 = S.subtype '' Set.range aux_sym_1749 := by rw [← Set.range_comp]; rfl
    rw [this, Submodule.span_image, aux_sym_1749.span_eq, Submodule.map_top, Submodule.range_subtype]
  have h_step_22516 : finrank F S ≤ finrank aux_sym_7787 (X.R w 0) := hbound _ e0 he0 (fun i => (aux_sym_1749 i).2)
  have h_step_22545 : finrank aux_sym_7787 (X.R w 0) ≤ finrank F S := by
    have : FiniteDimensional aux_sym_7787 (Submodule.span aux_sym_7787 (Set.range (algebraMap K₀ K ∘ e0))) :=
      FiniteDimensional.span_of_finite aux_sym_7787 (Set.finite_range _)
    have hsub : X.R w 0 ≤ Submodule.span aux_sym_7787 (Set.range (algebraMap K₀ K ∘ e0)) := by
      rw [h_step_26873 w, Submodule.span_le]
      rintro _ ⟨φ, hφ, rfl⟩
      have h_step_28861 : φ ∈ Submodule.span F (Set.range e0) := by rw [h_step_44837]; exact (hS φ).2 hφ
      have hm : ιF φ ∈ (Submodule.span F (Set.range e0)).map ιF :=
        Submodule.mem_map_of_mem h_step_28861
      rw [Submodule.map_span, ← Set.range_comp] at hm
      exact Submodule.span_le_restrictScalars F aux_sym_7787 _ hm
    calc finrank aux_sym_7787 (X.R w 0)
        ≤ finrank aux_sym_7787 (Submodule.span aux_sym_7787 (Set.range (algebraMap K₀ K ∘ e0))) :=
          Submodule.finrank_mono hsub
      _ ≤ Fintype.card (Fin (finrank F S)) := finrank_range_le_card _
      _ = finrank F S := Fintype.card_fin _
  have hN : finrank F S = dim g w := by rw [← h_step_24921]; omega
  have hsurj : Function.Surjective (Fin.cast hN.symm) := fun i => ⟨Fin.cast hN i, by simp⟩
  refine ⟨e0 ∘ Fin.cast hN.symm, he0.comp _ (Fin.cast_injective _), fun φ => ?_⟩
  rw [hsurj.range_comp, h_step_44837, hS]

end aux_sym_5167.AuxNs6225.Scheme
