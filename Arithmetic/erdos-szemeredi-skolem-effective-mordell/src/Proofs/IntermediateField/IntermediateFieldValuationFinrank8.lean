import Proofs.General.AuxDefs40

noncomputable section

namespace aux_sym_5167.AuxNs2369

open aux_sym_7962

namespace AuxNs6165

open Module IntermediateField IsLocalRing

variable {M : AuxNs400}

def aux_decl_313 (ψ : M.K) (A : Subalgebra M.O M.K) : AddSubgroup M.K where
  carrier := {x | auxDef_2247 ψ A x}
  add_mem' {x y} hx hy := by
    have hx' : auxDef_2247 ψ A x := hx
    have hy' : auxDef_2247 ψ A y := hy
    intro P hP hA hψ
    rw [mul_add]
    exact add_mem (hx' P hP hA hψ) (hy' P hP hA hψ)
  zero_mem' := by
    intro P _ _ _
    rw [mul_zero]
    exact P.zero_mem
  neg_mem' {x} hx := by
    have hx' : auxDef_2247 ψ A x := hx
    intro P hP hA hψ
    rw [mul_neg]
    exact neg_mem (hx' P hP hA hψ)

lemma aux_lem_23001 {ψ : M.K} {A : Subalgebra M.O M.K} {a x : M.K} (ha : a ∈ A)
    (hx : auxDef_2247 ψ A x) : auxDef_2247 ψ A (a * x) := by
  intro P hP hA hψ
  rw [mul_left_comm]
  exact mul_mem (hA ha) (hx P hP hA hψ)

lemma eq_of_subalgebra_lem_2 {Γ : aux_sym_2892 M} {Q : ValuationSubring Γ.L} {A : Subalgebra M.O M.K}
    {ψ t x : M.K} (hA : aux_decl_578 Γ Q A) (ht : aux_decl_540 ψ A t) (hx : x ∈ A)
    (aux_sym_6589 : auxDef_2247 ψ A x) : ∃ a' ∈ A, x = t * a' := by
  refine (ht.2 x hx).1 ?_
  refine hA.normal (x * ψ) ?_
  intro P hP h_step_14678
  by_cases hψ : ψ ∈ P
  · exact mul_mem (h_step_14678 hx) hψ
  · rw [mul_comm]
    exact aux_sym_6589 P hP h_step_14678 hψ

lemma aux_lem_4827 {F K : Type} [Field F] [Field K] [Algebra F K] {ψ : K}
    (hψ : Transcendental F ψ) : Transcendental F ψ⁻¹ :=
  fun h => hψ (IsAlgebraic.inv_iff.mp h)

lemma of_subalgebra_lem_19 (h_step_2609 : finrankLinearMapDef_2) {ψ : M.K} (hψ : Transcendental M.F ψ)
    (A : Subalgebra M.O M.K) {r : M.K} (hr : r ∈ aux_sym_354 M.F ψ⁻¹) :
    auxDef_2247 ψ A (ψ⁻¹ * r) := by
  intro P hP _ h_step_29585
  have hinv : ψ⁻¹ ∈ P := (P.mem_or_inv_mem ψ).resolve_left h_step_29585
  have hsub := ((h_step_2609 M.F M.K M.function.1 ψ⁻¹ (aux_lem_4827 hψ)).2.1 P hP).2 hinv
  rw [← mul_assoc, mul_inv_cancel₀ hψ.ne_zero, one_mul]
  exact hsub hr

lemma aux_eq_lem_1203 {F K : Type} [Field F] [Field K] [Algebra F K] (ψ : K) : F⟮ψ⁻¹⟯ = F⟮ψ⟯ := by
  apply le_antisymm
  · rw [adjoin_simple_le_iff]
    exact inv_mem (mem_adjoin_simple_self F ψ)
  · rw [adjoin_simple_le_iff]
    simpa using inv_mem (mem_adjoin_simple_self F ψ⁻¹)

lemma aux_sym_226 {O F ι : Type} [CommRing O] [IsDomain O] [ValuationRing O] [Field F] [Algebra O F]
    [IsFractionRing O F] [Fintype ι] (g : ι → F) (hg : ∃ i, g i ≠ 0) :
    ∃ c : F, c ≠ 0 ∧ ∃ d : ι → O, (∀ i, algebraMap O F (d i) = c * g i) ∧ ∃ i, IsUnit (d i) := by
  classical
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ
    (fun i => ValuationRing.valuation O F (g i)) ⟨hg.choose, Finset.mem_univ _⟩
  have aux_sym_8036 : g i₀ ≠ 0 := by
    intro h
    obtain ⟨i, hi⟩ := hg
    have h1 := hi₀ i (Finset.mem_univ _)
    rw [h, map_zero] at h1
    exact hi ((Valuation.zero_iff _).mp (le_antisymm h1 zero_le))
  have hint : ∀ i, ∃ d : O, algebraMap O F d = (g i₀)⁻¹ * g i := by
    intro i
    rw [← ValuationRing.mem_integer_iff, Valuation.mem_integer_iff, map_mul, map_inv₀]
    rw [inv_mul_le_one₀]
    · exact hi₀ i (Finset.mem_univ _)
    · exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr aux_sym_8036)
  choose d hd using hint
  refine ⟨(g i₀)⁻¹, inv_ne_zero aux_sym_8036, d, hd, i₀, ?_⟩
  have h1 : algebraMap O F (d i₀) = algebraMap O F 1 := by
    rw [hd, inv_mul_cancel₀ aux_sym_8036, map_one]
  rw [IsFractionRing.injective O F h1]
  exact isUnit_one

lemma aux_decl_159 (hPl : AuxNs2209) (h_step_17875 : AuxNs4317) {Γ : aux_sym_2892 M} {Q : ValuationSubring Γ.L}
    {A : Subalgebra M.O M.K} {ψ : M.K} (hA : aux_decl_578 Γ Q A) (t : Γ.V) (ht : aux_decl_540 ψ A t.1)
    (π : M.O) (hπ : π ∈ maximalIdeal M.O) :
    ∃ α : Fin (aux_sym_5593 M.auxDef_206 Q (Γ.ρ t)) → Γ.V, (∀ j, (α j).1 ∈ A) ∧
      ∀ (d : Fin (aux_sym_5593 M.auxDef_206 Q (Γ.ρ t)) → M.O) (y : M.K), y ∈ A →
        auxDef_2247 ψ A (∑ j, algebraMap M.O M.K (d j) * (α j).1 + algebraMap M.O M.K π * y) →
          ∀ j, d j ∈ maximalIdeal M.O := by
  classical
  obtain ⟨-, -, -, hW⟩ := hPl M.auxDef_206 Γ.L (h_step_17875 M Γ).2.1
  have hball : ∀ σ f, f ∈ aux_decl_65 M.auxDef_206 Q σ ↔ Q.valuation f ≤ Q.valuation σ :=
    fun σ => ((hW Q hA.base).2 σ).1
  obtain ⟨v, aux_sym_6589⟩ : ∃ v : Fin (aux_sym_5593 M.auxDef_206 Q (Γ.ρ t)) → Quot (aux_decl_65 M.auxDef_206 Q 1) (aux_decl_65 M.auxDef_206 Q (Γ.ρ t)),
      LinearIndependent M.auxDef_206 v := by
    by_cases hfin : FiniteDimensional M.auxDef_206 (Quot (aux_decl_65 M.auxDef_206 Q 1) (aux_decl_65 M.auxDef_206 Q (Γ.ρ t)))
    · exact ⟨_, (Module.finBasis M.auxDef_206 _).linearIndependent⟩
    · have h0 : aux_sym_5593 M.auxDef_206 Q (Γ.ρ t) = 0 := Module.finrank_of_not_finite hfin
      have : IsEmpty (Fin (aux_sym_5593 M.auxDef_206 Q (Γ.ρ t))) := by
        rw [h0]
        infer_instance
      exact ⟨fun j => (IsEmpty.false j).elim, linearIndependent_empty_type⟩
  have hlift : ∀ j, ∃ a : Γ.V, a.1 ∈ A ∧ ∃ h : Γ.ρ a ∈ aux_decl_65 M.auxDef_206 Q 1,
      Submodule.Quotient.mk ⟨Γ.ρ a, h⟩ = v j := by
    intro j
    obtain ⟨⟨f, hf⟩, hfv⟩ := Submodule.Quotient.mk_surjective _ (v j)
    have h_step_34161 : f ∈ (Q : Set Γ.L) := by
      have h1 := (hball 1 f).1 hf
      rw [map_one] at h1
      exact (Q.valuation_le_one_iff f).1 h1
    rw [← hA.image] at h_step_34161
    obtain ⟨a, h_step_43564, rfl⟩ := h_step_34161
    exact ⟨a, h_step_43564, hf, hfv⟩
  choose α h_step_5380 h_step_12611 h_step_7199 using hlift
  refine ⟨α, h_step_5380, fun d y hy h_step_17180 => ?_⟩
  have hxA : ∑ j, algebraMap M.O M.K (d j) * (α j).1 + algebraMap M.O M.K π * y ∈ A :=
    A.add_mem (A.sum_mem fun j _ => A.mul_mem (A.algebraMap_mem _) (h_step_5380 j))
      (A.mul_mem (A.algebraMap_mem _) hy)
  obtain ⟨a', h_step_50740, hxa⟩ := eq_of_subalgebra_lem_2 hA ht hxA h_step_17180
  have hx1 : (∑ j, ⟨_, Γ.base (d j)⟩ * α j + ⟨_, Γ.base π⟩ * ⟨y, hA.le hy⟩ : Γ.V) =
      t * ⟨a', hA.le h_step_50740⟩ := by
    apply Γ.V.subtype_injective
    simp only [map_add, map_sum, map_mul, ValuationSubring.subtype_apply]
    exact hxa
  have hx2 := congrArg Γ.ρ hx1
  simp only [map_add, map_sum, map_mul, Γ.const, (residue_eq_zero_iff π).mpr hπ, map_zero,
    zero_mul, add_zero] at hx2
  have h_step_37698 : Γ.ρ ⟨a', hA.le h_step_50740⟩ ∈ Q := by
    have : Γ.ρ ⟨a', hA.le h_step_50740⟩ ∈ (Q : Set Γ.L) := by
      rw [← hA.image]
      exact ⟨_, h_step_50740, rfl⟩
    exact this
  have hmem : ∑ j, residue M.O (d j) • Γ.ρ (α j) ∈ aux_decl_65 M.auxDef_206 Q (Γ.ρ t) := by
    rw [hball]
    simp only [Algebra.smul_def]
    rw [hx2, map_mul]
    exact mul_le_of_le_one_right' ((Q.valuation_le_one_iff _).2 h_step_37698)
  have aux_sym_6647 : ∑ j, residue M.O (d j) • v j = 0 := by
    have h1 : ∑ j, residue M.O (d j) • v j = (((aux_decl_65 M.auxDef_206 Q (Γ.ρ t)).submoduleOf
        (aux_decl_65 M.auxDef_206 Q 1)).mkQ (∑ j, residue M.O (d j) • (⟨Γ.ρ (α j), h_step_12611 j⟩ : aux_decl_65 M.auxDef_206 Q 1))) := by
      simp only [map_sum, map_smul, Submodule.mkQ_apply, h_step_7199]
    rw [h1, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    show ((∑ j, residue M.O (d j) • (⟨Γ.ρ (α j), h_step_12611 j⟩ : aux_decl_65 M.auxDef_206 Q 1) : aux_decl_65 M.auxDef_206 Q 1) : Γ.L)
      ∈ aux_decl_65 M.auxDef_206 Q (Γ.ρ t)
    rw [Submodule.coe_sum]
    exact hmem
  intro j
  exact (residue_eq_zero_iff _).mp (Fintype.linearIndependent_iff.mp aux_sym_6589 _ aux_sym_6647 j)

end AuxNs6165

theorem AuxNs6165 : auxDef_5283 := by
  intro h_step_7988 h_step_2609 hPl h_step_17875 _ h_step_35960 M ι _ Γ Q A ψ hA hinj hψ t ht
  classical
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible M.O
  have h_step_23770 : π ∈ IsLocalRing.maximalIdeal M.O := (IsLocalRing.mem_maximalIdeal _).mpr hπ.not_isUnit
  have aux_sym_5293 : π ≠ 0 := hπ.ne_zero
  have h_step_27302 : algebraMap M.O M.K π ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply M.O M.F M.K]
    exact (map_ne_zero _).mpr ((map_ne_zero_iff _ (IsFractionRing.injective M.O M.F)).mpr aux_sym_5293)
  have hl := fun i => AuxNs6165.aux_decl_159 hPl h_step_17875 (hA i) (t i) (ht i) π h_step_23770
  choose α h_step_5380 h_step_41949 using hl
  have happ : ∀ p : (Σ i, Fin (aux_sym_5593 M.auxDef_206 (Q i) ((Γ i).ρ (t i)))), ∃ b ∈ aux_sym_354 M.F ψ⁻¹,
      ∀ k, ∃ a' ∈ A k, auxDef_2247 ψ (A k) (b - (if k = p.1 then
        (algebraMap M.O M.K π)⁻¹ * (α p.1 p.2).1 else 0) - a') := by
    intro p
    refine h_step_35960 M ι Γ Q A ψ hA hinj hψ _ (fun k => ⟨π, aux_sym_5293, ?_⟩)
    split_ifs with h
    · subst h
      rw [Algebra.smul_def, ← mul_assoc, mul_inv_cancel₀ h_step_27302, one_mul]
      exact h_step_5380 _ _
    · rw [smul_zero]
      exact (A k).zero_mem
  choose b h_step_25814 w h_step_3140 hw using happ
  have h_step_54064 : algebraMap M.O M.K π ∈ aux_sym_354 M.F ψ⁻¹ := by
    rw [IsScalarTower.algebraMap_apply M.O M.F M.K]
    exact (aux_sym_354 M.F ψ⁻¹).algebraMap_mem _
  have h_step_7966 : ∀ p, algebraMap M.O M.K π * b p ∈ (aux_sym_354 M.F ψ⁻¹).toSubmodule :=
    fun p => (aux_sym_354 M.F ψ⁻¹).mul_mem h_step_54064 (h_step_25814 p)
  have h_step_20690 := AuxNs6165.aux_lem_4827 hψ
  have h_step_33362 := h_step_2609 M.F M.K M.function.1 ψ⁻¹ h_step_20690
  have hrank := h_step_33362.2.2.2.2
  rw [AuxNs6165.aux_eq_lem_1203] at hrank
  have hind : LinearIndependent M.F (fun p => (Submodule.Quotient.mk
      (⟨algebraMap M.O M.K π * b p, h_step_7966 p⟩ : (aux_sym_354 M.F ψ⁻¹).toSubmodule) :
      Quot (aux_sym_354 M.F ψ⁻¹).toSubmodule
        ((aux_sym_354 M.F ψ⁻¹).toSubmodule.map (LinearMap.mulLeft M.F ψ⁻¹)))) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra aux_sym_8036
    push Not at aux_sym_8036
    obtain ⟨c, -, d, hd, ⟨k₀, j₀⟩, hu⟩ := AuxNs6165.aux_sym_226 (O := M.O) g aux_sym_8036
    have hg' : ((∑ p, g p • (⟨algebraMap M.O M.K π * b p, h_step_7966 p⟩ :
        (aux_sym_354 M.F ψ⁻¹).toSubmodule) : (aux_sym_354 M.F ψ⁻¹).toSubmodule) : M.K) ∈
        (aux_sym_354 M.F ψ⁻¹).toSubmodule.map (LinearMap.mulLeft M.F ψ⁻¹) := by
      have h1 : Submodule.mkQ (((aux_sym_354 M.F ψ⁻¹).toSubmodule.map
          (LinearMap.mulLeft M.F ψ⁻¹)).submoduleOf
          (aux_sym_354 M.F ψ⁻¹).toSubmodule) (∑ p, g p • (⟨algebraMap M.O M.K π * b p, h_step_7966 p⟩ :
          (aux_sym_354 M.F ψ⁻¹).toSubmodule)) = 0 := by
        rw [map_sum]
        simpa only [map_smul, Submodule.mkQ_apply] using hg
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h1
      exact h1
    rw [Submodule.coe_sum] at hg'
    obtain ⟨r, hr, hr'⟩ := Submodule.mem_map.mp hg'
    rw [LinearMap.mulLeft_apply] at hr'
    have hy : ∑ p, algebraMap M.O M.K (d p) * (algebraMap M.O M.K π * b p) =
        ψ⁻¹ * (algebraMap M.F M.K c * r) := by
      rw [mul_left_comm, hr', Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [IsScalarTower.algebraMap_apply M.O M.F M.K, hd p, Submodule.coe_smul, Algebra.smul_def,
        map_mul, mul_assoc]
    have h_step_36781 : algebraMap M.F M.K c * r ∈ aux_sym_354 M.F ψ⁻¹ :=
      (aux_sym_354 M.F ψ⁻¹).mul_mem ((aux_sym_354 M.F ψ⁻¹).algebraMap_mem c) hr
    have hvy := AuxNs6165.of_subalgebra_lem_19 h_step_2609 hψ (A k₀) h_step_36781
    rw [← hy] at hvy
    have h_step_1806 : auxDef_2247 ψ (A k₀) (∑ p, algebraMap M.O M.K (d p) * (algebraMap M.O M.K π * b p
        - (if k₀ = p.1 then (α p.1 p.2).1 else 0) - algebraMap M.O M.K π * w p k₀)) := by
      refine (AuxNs6165.aux_decl_313 ψ (A k₀)).sum_mem fun p _ => ?_
      refine AuxNs6165.aux_lem_23001 ((A k₀).algebraMap_mem _) ?_
      have h1 := AuxNs6165.aux_lem_23001 ((A k₀).algebraMap_mem π) (hw p k₀)
      have he : algebraMap M.O M.K π * b p - (if k₀ = p.1 then (α p.1 p.2).1 else 0) -
          algebraMap M.O M.K π * w p k₀ = algebraMap M.O M.K π * (b p - (if k₀ = p.1 then
          (algebraMap M.O M.K π)⁻¹ * (α p.1 p.2).1 else 0) - w p k₀) := by
        split_ifs
        · rw [mul_sub, mul_sub, ← mul_assoc, mul_inv_cancel₀ h_step_27302, one_mul]
        · ring
      rw [he]
      exact h1
    have hsplit : ∑ p : (Σ i, Fin (aux_sym_5593 M.auxDef_206 (Q i) ((Γ i).ρ (t i)))),
        algebraMap M.O M.K (d p) * (if k₀ = p.1 then (α p.1 p.2).1 else 0) =
        ∑ j, algebraMap M.O M.K (d ⟨k₀, j⟩) * (α k₀ j).1 := by
      rw [Fintype.sum_sigma, Finset.sum_eq_single k₀]
      · simp
      · intro i _ hi
        simp [Ne.symm hi]
      · intro h
        exact absurd (Finset.mem_univ _) h
    have hx : auxDef_2247 ψ (A k₀) (∑ j, algebraMap M.O M.K (d ⟨k₀, j⟩) * (α k₀ j).1 +
        algebraMap M.O M.K π * ∑ p, algebraMap M.O M.K (d p) * w p k₀) := by
      have h1 : auxDef_2247 ψ (A k₀) (_ - _) := (AuxNs6165.aux_decl_313 ψ (A k₀)).sub_mem hvy h_step_1806
      have he : ∑ j, algebraMap M.O M.K (d ⟨k₀, j⟩) * (α k₀ j).1 +
          algebraMap M.O M.K π * ∑ p, algebraMap M.O M.K (d p) * w p k₀ =
          ∑ p, algebraMap M.O M.K (d p) * (algebraMap M.O M.K π * b p) -
          ∑ p, algebraMap M.O M.K (d p) * (algebraMap M.O M.K π * b p
            - (if k₀ = p.1 then (α p.1 p.2).1 else 0) - algebraMap M.O M.K π * w p k₀) := by
        rw [← hsplit, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        ring
      rw [he]
      exact h1
    have hyA : ∑ p, algebraMap M.O M.K (d p) * w p k₀ ∈ A k₀ :=
      (A k₀).sum_mem fun p _ => (A k₀).mul_mem ((A k₀).algebraMap_mem _) (h_step_3140 p k₀)
    have hmax := h_step_41949 k₀ (fun j => d ⟨k₀, j⟩) _ hyA hx j₀
    exact ((IsLocalRing.mem_maximalIdeal _).mp hmax) hu
  have hfd : FiniteDimensional (IntermediateField.adjoin M.F {ψ}) M.K :=
    (h_step_7988 M.F M.K M.function.1).1 ψ hψ
  have hpos : 0 < Module.finrank (IntermediateField.adjoin M.F {ψ}) M.K := Module.finrank_pos
  have : Module.Finite M.F (Quot (aux_sym_354 M.F ψ⁻¹).toSubmodule
      ((aux_sym_354 M.F ψ⁻¹).toSubmodule.map (LinearMap.mulLeft M.F ψ⁻¹))) :=
    Module.finite_of_finrank_pos (hrank ▸ hpos)
  have hcard := hind.fintype_card_le_finrank
  rw [Fintype.card_sigma, hrank] at hcard
  simpa only [Fintype.card_fin] using hcard

end aux_sym_5167.AuxNs2369
