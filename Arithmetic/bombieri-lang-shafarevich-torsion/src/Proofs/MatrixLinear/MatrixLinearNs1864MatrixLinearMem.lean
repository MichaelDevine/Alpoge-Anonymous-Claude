import Mathlib
import Proofs.MatrixLinear.ZDerivMemPred4

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.MatrixLinearNs1640.MatrixLinearNs1864

open AbelianHeightsNs446.MatrixLinearNs1640 AbelianHeightsNs446.MatrixLinearNs1640.Z Module

noncomputable section

theorem matrix_linear_mem_of_submodule_lem_208 {J : Finset (Fin 4)} {V : Submodule ℂ (Fin 4 → ℂ)} (h : IsCompl (absDef_26 J) V)
    (x : Fin 4 → ℂ) : proj h x ∈ absDef_26 J :=
  (Submodule.projectionOnto (absDef_26 J) V h x).2

theorem matrix_linear_iff_of_submodule_lem_30 {J : Finset (Fin 4)} {V : Submodule ℂ (Fin 4 → ℂ)} (h : IsCompl (absDef_26 J) V)
    (x : Fin 4 → ℂ) : proj h x = 0 ↔ x ∈ V :=
  Submodule.projection_apply_eq_zero_iff h

theorem matrix_linear_eq_of_submodule_lem_106 {J : Finset (Fin 4)} {V : Submodule ℂ (Fin 4 → ℂ)} (h : IsCompl (absDef_26 J) V)
    {x : Fin 4 → ℂ} (hx : x ∈ absDef_26 J) : proj h x = x :=
  Submodule.projection_apply_of_mem_left h hx

theorem matrix_linear_mem_of_submodule_lem_184 {J : Finset (Fin 4)} {V : Submodule ℂ (Fin 4 → ℂ)} (h : IsCompl (absDef_26 J) V)
    (x : Fin 4 → ℂ) : x - proj h x ∈ V := by
  rw [← matrix_linear_iff_of_submodule_lem_30 h, map_sub, matrix_linear_eq_of_submodule_lem_106 h (matrix_linear_mem_of_submodule_lem_208 h x), sub_self]

theorem matrix_linear_eq_of_submodule_lem_88 {J : Finset (Fin 4)} {V : Submodule ℂ (Fin 4 → ℂ)} (h : IsCompl (absDef_26 J) V)
    {x y : Fin 4 → ℂ} (hy : y ∈ absDef_26 J) (hxy : x - y ∈ V) : proj h x = y := by
  have h1 : proj h x - y ∈ absDef_26 J := (absDef_26 J).sub_mem (matrix_linear_mem_of_submodule_lem_208 h x) hy
  have h2 : proj h x - y ∈ V := by
    have := V.sub_mem hxy (matrix_linear_mem_of_submodule_lem_184 h x)
    rwa [show x - y - (x - proj h x) = proj h x - y by abel] at this
  have h3 : proj h x - y = 0 := by
    have hd := h.disjoint
    rw [Submodule.disjoint_def] at hd
    exact hd _ h1 h2
  exact sub_eq_zero.mp h3

theorem finrank_card_eq_lem_16 (J : Finset (Fin 4)) : finrank ℂ (absDef_26 J) = J.card := by
  classical
  let f : absDef_26 J →ₗ[ℂ] (J → ℂ) :=
    { toFun := fun v i => (v : Fin 4 → ℂ) i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf : Function.Bijective f := by
    constructor
    · intro v w hvw
      apply Subtype.ext
      funext i
      by_cases hi : i ∈ J
      · exact congrFun hvw ⟨i, hi⟩
      · rw [v.2 i hi, w.2 i hi]
    · intro g
      refine ⟨⟨fun i => if hi : i ∈ J then g ⟨i, hi⟩ else 0, fun i hi => by simp [hi]⟩, ?_⟩
      funext i
      simp [f]
  rw [(LinearEquiv.ofBijective f hf).finrank_eq, Module.finrank_fintype_fun_eq_card,
    Fintype.card_coe]

theorem submodule_exists_lem_92 : absDef_26 (∅ : Finset (Fin 4)) = ⊥ := by
  ext v
  simp only [Submodule.mem_bot]
  constructor
  · intro core_arithmetic_eq_lem_15176
    funext i
    exact core_arithmetic_eq_lem_15176 i (Finset.notMem_empty i)
  · rintro rfl i _
    rfl

theorem artin_galois_eq_zero_of_submodule_card_lem (V : Submodule ℂ (Fin 4 → ℂ)) :
    ∃ J : Finset (Fin 4), IsCompl (absDef_26 J) V := by
  classical
  let S := (Finset.univ : Finset (Finset (Fin 4))).filter fun J => Disjoint (absDef_26 J) V
  have hS : S.Nonempty := ⟨∅, by simp [S, submodule_exists_lem_92]⟩
  obtain ⟨J, h_step_hyp_21432, h_ideal_le_hyp_4⟩ := Finset.exists_max_image S Finset.card hS
  have matrix_eq_zero_lem_168 : Disjoint (absDef_26 J) V := (Finset.mem_filter.mp h_step_hyp_21432).2
  refine ⟨J, matrix_eq_zero_lem_168, ?_⟩
  rw [codisjoint_iff]
  by_contra coeff_ne_zero_of_val_lem
  have : ∃ i : Fin 4, Pi.single i (1 : ℂ) ∉ absDef_26 J ⊔ V := by
    by_contra core_arithmetic_eq_lem_7230
    simp only [not_exists, not_not] at core_arithmetic_eq_lem_7230
    apply coeff_ne_zero_of_val_lem
    rw [eq_top_iff]
    intro x _
    rw [pi_eq_sum_univ x]
    refine Submodule.sum_mem _ fun i _ => ?_
    have := Submodule.smul_mem _ (x i) (core_arithmetic_eq_lem_7230 i)
    convert this using 1
    funext k
    by_cases hk : i = k
    · subst hk; simp
    · simp [Ne.symm hk, hk]
  obtain ⟨i, hi⟩ := this
  have h_step_hyp_1844 : i ∉ J := by
    intro h_step_hyp_1844
    apply hi
    refine Submodule.mem_sup_left fun k hk => ?_
    have : k ≠ i := fun e => hk (e ▸ h_step_hyp_1844)
    simp [this]
  have hdis : Disjoint (absDef_26 (insert i J)) V := by
    rw [Submodule.disjoint_def]
    intro x hx hxV
    have hy : x - x i • Pi.single i (1 : ℂ) ∈ absDef_26 J := by
      intro k hk
      by_cases hki : k = i
      · subst hki; simp
      · have : k ∉ insert i J := by simp [hki, hk]
        simp [hx k this, hki]
    by_cases hxi : x i = 0
    · have : x ∈ absDef_26 J := by
        have := hy
        rwa [hxi, zero_smul, sub_zero] at this
      exact (Submodule.disjoint_def.mp matrix_eq_zero_lem_168) x this hxV
    · exfalso
      apply hi
      have : Pi.single i (1 : ℂ) = (x i)⁻¹ • (-(x - x i • Pi.single i (1 : ℂ)) + x) := by
        rw [neg_sub, sub_add_cancel, smul_smul, inv_mul_cancel₀ hxi, one_smul]
      rw [this]
      refine Submodule.smul_mem _ _ (Submodule.add_mem _ ?_ (Submodule.mem_sup_right hxV))
      exact Submodule.mem_sup_left ((absDef_26 J).neg_mem hy)
  have hmem : insert i J ∈ S := by simp [S, hdis]
  have := h_ideal_le_hyp_4 _ hmem
  rw [Finset.card_insert_of_notMem h_step_hyp_1844] at this
  omega

theorem matrix_inj_eq_lem_52 {l : ℂ} (Λ : AbelianHeightsNs22 l) : Function.Injective (Matrix.toLin' Λ.CoreArithmeticNs1466) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro u hu
  have h2 := congrFun hu 2
  have h3 := congrFun hu 3
  simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, AbelianHeightsNs22.CoreArithmeticNs1466, Fin.sum_univ_two] at h2 h3
  funext k
  fin_cases k
  · exact h2
  · exact h3

theorem finrank_submodule_eq_zero_lem_2 {l : ℂ} (Λ : AbelianHeightsNs22 l) : finrank ℂ Λ.submoduleMatrixDef_18 = 2 := by
  unfold AbelianHeightsNs22.submoduleMatrixDef_18
  rw [LinearMap.finrank_range_of_inj (matrix_inj_eq_lem_52 Λ)]
  simp

theorem matrix_linear_eq_zero_of_submodule_lem_28 {l : ℂ} (Λ : AbelianHeightsNs22 l) {J : Finset (Fin 4)} {V : Submodule ℂ (Fin 4 → ℂ)}
    (h : IsCompl (absDef_26 J) V) (hWV : Λ.submoduleMatrixDef_18 ≤ V) : sig Λ h = 0 := by
  unfold sig
  have : Λ.submoduleMatrixDef_18.map (proj h) = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨w, hw, rfl⟩
    exact (matrix_linear_iff_of_submodule_lem_30 h w).mpr (hWV hw)
  rw [this, finrank_bot]

theorem combinatorics_graph_le_lem_2554 {l : ℂ} (Λ : AbelianHeightsNs22 l) {J : Finset (Fin 4)} {V : Submodule ℂ (Fin 4 → ℂ)}
    (h : IsCompl (absDef_26 J) V) (hWV : ¬ Λ.submoduleMatrixDef_18 ≤ V) : 1 ≤ sig Λ h := by
  unfold sig
  rw [Nat.one_le_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
  intro hb
  apply hWV
  intro w hw
  rw [← matrix_linear_iff_of_submodule_lem_30 h]
  have : proj h w ∈ Λ.submoduleMatrixDef_18.map (proj h) := ⟨w, hw, rfl⟩
  rw [hb] at this
  exact this

theorem matrix_linear_eq_of_submodule_lem_52 {l : ℂ} (Λ : AbelianHeightsNs22 l) {J : Finset (Fin 4)} {V : Submodule ℂ (Fin 4 → ℂ)}
    (h : IsCompl (absDef_26 J) V) (hWV : Λ.submoduleMatrixDef_18 ⊓ V = ⊥) : sig Λ h = 2 := by
  unfold sig
  have hr : Λ.submoduleMatrixDef_18.map (proj h) = LinearMap.range (proj h ∘ₗ Λ.submoduleMatrixDef_18.subtype) := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have hi : Function.Injective (proj h ∘ₗ Λ.submoduleMatrixDef_18.subtype) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    have h1 : (w : Fin 4 → ℂ) ∈ V := (matrix_linear_iff_of_submodule_lem_30 h w).mp hw
    have h2 : (w : Fin 4 → ℂ) ∈ Λ.submoduleMatrixDef_18 ⊓ V := ⟨w.2, h1⟩
    rw [hWV, Submodule.mem_bot] at h2
    exact Subtype.ext h2
  rw [hr, LinearMap.finrank_range_of_inj hi, finrank_submodule_eq_zero_lem_2]

theorem polynomialRingsDef_1234 {l : ℂ} (Λ : AbelianHeightsNs22 l) {J : Finset (Fin 4)} {V : Submodule ℂ (Fin 4 → ℂ)}
    (h : IsCompl (absDef_26 J) V) (c R : ℕ) (h_ne_zero_hyp_1604 : 1 ≤ c)
    (H : ∀ Γ : Finset (Fin 4 → ℂ), (∀ γ ∈ Γ, ∃ la ∈ Λ.MatrixLinearNs596, proj h la = γ) →
      (∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ - γ' ∈ matrixLinearDef_1222 Λ J → γ = γ') → Γ.card * c ≤ R) :
    ∃ m : ℕ, 1 ≤ m ∧ m * c ≤ R ∧ ∀ la ∈ Λ.MatrixLinearNs596, (m : ℂ) • proj h la ∈ matrixLinearDef_1222 Λ J := by
  classical
  let P : AddSubgroup (Fin 4 → ℂ) := Λ.MatrixLinearNs596.map (proj h).toAddMonoidHom
  let Q : AddSubgroup P := (matrixLinearDef_1222 Λ J).addSubgroupOf P
  have hcard : ∀ s : Finset (P ⧸ Q), s.card * c ≤ R := by
    intro s
    let rep : P ⧸ Q → Fin 4 → ℂ := fun g => ((Quotient.out g : P) : Fin 4 → ℂ)
    have hinj : Function.Injective rep := by
      intro g g' hgg
      rw [← Quotient.out_eq g, ← Quotient.out_eq g']
      change (QuotientAddGroup.mk (Quotient.out g) : P ⧸ Q) = QuotientAddGroup.mk (Quotient.out g')
      rw [QuotientAddGroup.eq]
      have : ((Quotient.out g : P) : Fin 4 → ℂ) = ((Quotient.out g' : P) : Fin 4 → ℂ) := hgg
      have : -(Quotient.out g : P) + Quotient.out g' = 0 := by
        apply Subtype.ext
        simp [this]
      rw [this]
      exact Q.zero_mem
    have := H (s.image rep) ?_ ?_
    · rwa [Finset.card_image_of_injective _ hinj] at this
    · intro γ hγ
      obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hγ
      obtain ⟨la, hla, he⟩ := (Quotient.out g : P).2
      exact ⟨la, hla, he⟩
    · intro γ hγ γ' hγ' hd
      obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hγ
      obtain ⟨g', _, rfl⟩ := Finset.mem_image.mp hγ'
      congr 1
      rw [← Quotient.out_eq g, ← Quotient.out_eq g']
      change (QuotientAddGroup.mk (Quotient.out g) : P ⧸ Q) = QuotientAddGroup.mk (Quotient.out g')
      rw [QuotientAddGroup.eq]
      show ((-(Quotient.out g : P) + Quotient.out g' : P) : Fin 4 → ℂ) ∈ matrixLinearDef_1222 Λ J
      have : ((-(Quotient.out g : P) + Quotient.out g' : P) : Fin 4 → ℂ) = -(rep g - rep g') := by
        simp [rep]; abel
      rw [this]
      exact (matrixLinearDef_1222 Λ J).neg_mem hd
  have h0 : (0 : Fin 4 → ℂ) ∈ matrixLinearDef_1222 Λ J := (matrixLinearDef_1222 Λ J).zero_mem
  have hc1 : c ≤ R := by
    have := H {0} (fun γ hγ => ⟨0, Λ.MatrixLinearNs596.zero_mem, by rw [Finset.mem_singleton.mp hγ, map_zero]⟩)
      (fun γ hγ γ' hγ' _ => by rw [Finset.mem_singleton.mp hγ, Finset.mem_singleton.mp hγ'])
    simpa using this
  have hc : c ≠ 0 := by omega
  have hfin : Finite (P ⧸ Q) := by
    by_contra hinf
    rw [not_finite_iff_infinite] at hinf
    obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq (P ⧸ Q) (R + 1)
    have := hcard s
    rw [hs] at this
    have : (R + 1) * 1 ≤ (R + 1) * c := Nat.mul_le_mul_left _ (Nat.one_le_iff_ne_zero.mpr hc)
    omega
  have h_prod_hyp_16 := Fintype.ofFinite (P ⧸ Q)
  refine ⟨Nat.card (P ⧸ Q), Nat.card_pos, ?_, fun la hla => ?_⟩
  · have := hcard Finset.univ
    rwa [Finset.card_univ, ← Nat.card_eq_fintype_card] at this
  · have hx : proj h la ∈ P := ⟨la, hla, rfl⟩
    have hz : (Nat.card (P ⧸ Q) • (QuotientAddGroup.mk ⟨proj h la, hx⟩ : P ⧸ Q)) = 0 :=
      card_nsmul_eq_zero'
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hz
    have : ((Nat.card (P ⧸ Q) • (⟨proj h la, hx⟩ : P) : P) : Fin 4 → ℂ) ∈ matrixLinearDef_1222 Λ J := hz
    rw [AddSubgroup.coe_nsmul] at this
    rwa [Nat.cast_smul_eq_nsmul]

end

end AbelianHeightsNs446.MatrixLinearNs1640.MatrixLinearNs1864
