import Mathlib
import Proofs.Weierstrass.WeierstrassDerivationMvpoly

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.aux_sym_6392.AuxNs4676

open aux_sym_8266.aux_sym_6392 aux_sym_8266.aux_sym_6392.Z Module

noncomputable section

theorem mem_of_submodule_complex_lem_10 {J : Finset (Fin 4)} {V : Submodule ℂ (Fin 4 → ℂ)} (h : IsCompl (auxDef_222 J) V)
    (x : Fin 4 → ℂ) : proj h x ∈ auxDef_222 J :=
  (Submodule.projectionOnto (auxDef_222 J) V h x).2

theorem iff_of_submodule_complex_lem {J : Finset (Fin 4)} {V : Submodule ℂ (Fin 4 → ℂ)} (h : IsCompl (auxDef_222 J) V)
    (x : Fin 4 → ℂ) : proj h x = 0 ↔ x ∈ V :=
  Submodule.projection_apply_eq_zero_iff h

theorem eq_of_submodule_complex_lem_6 {J : Finset (Fin 4)} {V : Submodule ℂ (Fin 4 → ℂ)} (h : IsCompl (auxDef_222 J) V)
    {x : Fin 4 → ℂ} (hx : x ∈ auxDef_222 J) : proj h x = x :=
  Submodule.projection_apply_of_mem_left h hx

theorem mem_of_submodule_complex_lem_9 {J : Finset (Fin 4)} {V : Submodule ℂ (Fin 4 → ℂ)} (h : IsCompl (auxDef_222 J) V)
    (x : Fin 4 → ℂ) : x - proj h x ∈ V := by
  rw [← iff_of_submodule_complex_lem h, map_sub, eq_of_submodule_complex_lem_6 h (mem_of_submodule_complex_lem_10 h x), sub_self]

theorem eq_of_submodule_complex_lem_5 {J : Finset (Fin 4)} {V : Submodule ℂ (Fin 4 → ℂ)} (h : IsCompl (auxDef_222 J) V)
    {x y : Fin 4 → ℂ} (hy : y ∈ auxDef_222 J) (hxy : x - y ∈ V) : proj h x = y := by
  have h1 : proj h x - y ∈ auxDef_222 J := (auxDef_222 J).sub_mem (mem_of_submodule_complex_lem_10 h x) hy
  have h2 : proj h x - y ∈ V := by
    have := V.sub_mem hxy (mem_of_submodule_complex_lem_9 h x)
    rwa [show x - y - (x - proj h x) = proj h x - y by abel] at this
  have h3 : proj h x - y = 0 := by
    have hd := h.disjoint
    rw [Submodule.disjoint_def] at hd
    exact hd _ h1 h2
  exact sub_eq_zero.mp h3

theorem finrank_complex_eq_of_finset_lem (J : Finset (Fin 4)) : finrank ℂ (auxDef_222 J) = J.card := by
  classical
  let f : auxDef_222 J →ₗ[ℂ] (J → ℂ) :=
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

theorem finset_eq_lem_138 : auxDef_222 (∅ : Finset (Fin 4)) = ⊥ := by
  ext v
  simp only [Submodule.mem_bot]
  constructor
  · intro aux_sym_6589
    funext i
    exact aux_sym_6589 i (Finset.notMem_empty i)
  · rintro rfl i _
    rfl

theorem aux_lem_26264 (V : Submodule ℂ (Fin 4 → ℂ)) :
    ∃ J : Finset (Fin 4), IsCompl (auxDef_222 J) V := by
  classical
  let S := (Finset.univ : Finset (Finset (Fin 4))).filter fun J => Disjoint (auxDef_222 J) V
  have hS : S.Nonempty := ⟨∅, by simp [S, finset_eq_lem_138]⟩
  obtain ⟨J, h_step_18954, h_step_19513⟩ := Finset.exists_max_image S Finset.card hS
  have aux_sym_5952 : Disjoint (auxDef_222 J) V := (Finset.mem_filter.mp h_step_18954).2
  refine ⟨J, aux_sym_5952, ?_⟩
  rw [codisjoint_iff]
  by_contra aux_sym_8036
  have : ∃ i : Fin 4, Pi.single i (1 : ℂ) ∉ auxDef_222 J ⊔ V := by
    by_contra aux_sym_3246
    simp only [not_exists, not_not] at aux_sym_3246
    apply aux_sym_8036
    rw [eq_top_iff]
    intro x _
    rw [pi_eq_sum_univ x]
    refine Submodule.sum_mem _ fun i _ => ?_
    have := Submodule.smul_mem _ (x i) (aux_sym_3246 i)
    convert this using 1
    funext k
    by_cases hk : i = k
    · subst hk; simp
    · simp [Ne.symm hk, hk]
  obtain ⟨i, hi⟩ := this
  have h_step_1603 : i ∉ J := by
    intro h_step_1603
    apply hi
    refine Submodule.mem_sup_left fun k hk => ?_
    have : k ≠ i := fun e => hk (e ▸ h_step_1603)
    simp [this]
  have hdis : Disjoint (auxDef_222 (insert i J)) V := by
    rw [Submodule.disjoint_def]
    intro x hx hxV
    have hy : x - x i • Pi.single i (1 : ℂ) ∈ auxDef_222 J := by
      intro k hk
      by_cases hki : k = i
      · subst hki; simp
      · have : k ∉ insert i J := by simp [hki, hk]
        simp [hx k this, hki]
    by_cases hxi : x i = 0
    · have : x ∈ auxDef_222 J := by
        have := hy
        rwa [hxi, zero_smul, sub_zero] at this
      exact (Submodule.disjoint_def.mp aux_sym_5952) x this hxV
    · exfalso
      apply hi
      have : Pi.single i (1 : ℂ) = (x i)⁻¹ • (-(x - x i • Pi.single i (1 : ℂ)) + x) := by
        rw [neg_sub, sub_add_cancel, smul_smul, inv_mul_cancel₀ hxi, one_smul]
      rw [this]
      refine Submodule.smul_mem _ _ (Submodule.add_mem _ ?_ (Submodule.mem_sup_right hxV))
      exact Submodule.mem_sup_left ((auxDef_222 J).neg_mem hy)
  have hmem : insert i J ∈ S := by simp [S, hdis]
  have := h_step_19513 _ hmem
  rw [Finset.card_insert_of_notMem h_step_1603] at this
  omega

theorem matrix_injective_of_complex_lem_2 {l : ℂ} (Λ : AuxNs420 l) : Function.Injective (Matrix.toLin' Λ.aux_sym_3725) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro u hu
  have h2 := congrFun hu 2
  have h3 := congrFun hu 3
  simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, AuxNs420.aux_sym_3725, Fin.sum_univ_two] at h2 h3
  funext k
  fin_cases k
  · exact h2
  · exact h3

theorem finrank_complex_eq_lem_22 {l : ℂ} (Λ : AuxNs420 l) : finrank ℂ Λ.auxDef_13256 = 2 := by
  unfold AuxNs420.auxDef_13256
  rw [LinearMap.finrank_range_of_inj (matrix_injective_of_complex_lem_2 Λ)]
  simp

theorem eq_zero_of_submodule_complex_lem_4 {l : ℂ} (Λ : AuxNs420 l) {J : Finset (Fin 4)} {V : Submodule ℂ (Fin 4 → ℂ)}
    (h : IsCompl (auxDef_222 J) V) (hWV : Λ.auxDef_13256 ≤ V) : sig Λ h = 0 := by
  unfold sig
  have : Λ.auxDef_13256.map (proj h) = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨w, hw, rfl⟩
    exact (iff_of_submodule_complex_lem h w).mpr (hWV hw)
  rw [this, finrank_bot]

theorem aux_lem_27493 {l : ℂ} (Λ : AuxNs420 l) {J : Finset (Fin 4)} {V : Submodule ℂ (Fin 4 → ℂ)}
    (h : IsCompl (auxDef_222 J) V) (hWV : ¬ Λ.auxDef_13256 ≤ V) : 1 ≤ sig Λ h := by
  unfold sig
  rw [Nat.one_le_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
  intro hb
  apply hWV
  intro w hw
  rw [← iff_of_submodule_complex_lem h]
  have : proj h w ∈ Λ.auxDef_13256.map (proj h) := ⟨w, hw, rfl⟩
  rw [hb] at this
  exact this

theorem eq_of_submodule_complex_lem_3 {l : ℂ} (Λ : AuxNs420 l) {J : Finset (Fin 4)} {V : Submodule ℂ (Fin 4 → ℂ)}
    (h : IsCompl (auxDef_222 J) V) (hWV : Λ.auxDef_13256 ⊓ V = ⊥) : sig Λ h = 2 := by
  unfold sig
  have hr : Λ.auxDef_13256.map (proj h) = LinearMap.range (proj h ∘ₗ Λ.auxDef_13256.subtype) := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have hi : Function.Injective (proj h ∘ₗ Λ.auxDef_13256.subtype) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    have h1 : (w : Fin 4 → ℂ) ∈ V := (iff_of_submodule_complex_lem h w).mp hw
    have h2 : (w : Fin 4 → ℂ) ∈ Λ.auxDef_13256 ⊓ V := ⟨w.2, h1⟩
    rw [hWV, Submodule.mem_bot] at h2
    exact Subtype.ext h2
  rw [hr, LinearMap.finrank_range_of_inj hi, finrank_complex_eq_lem_22]

theorem aux_sym_10904 {l : ℂ} (Λ : AuxNs420 l) {J : Finset (Fin 4)} {V : Submodule ℂ (Fin 4 → ℂ)}
    (h : IsCompl (auxDef_222 J) V) (c R : ℕ) (h_step_43986 : 1 ≤ c)
    (H : ∀ Γ : Finset (Fin 4 → ℂ), (∀ γ ∈ Γ, ∃ la ∈ Λ.aux_sym_2064, proj h la = γ) →
      (∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ - γ' ∈ complexFinsetDef_12 Λ J → γ = γ') → Γ.card * c ≤ R) :
    ∃ m : ℕ, 1 ≤ m ∧ m * c ≤ R ∧ ∀ la ∈ Λ.aux_sym_2064, (m : ℂ) • proj h la ∈ complexFinsetDef_12 Λ J := by
  classical
  let P : AddSubgroup (Fin 4 → ℂ) := Λ.aux_sym_2064.map (proj h).toAddMonoidHom
  let Q : AddSubgroup P := (complexFinsetDef_12 Λ J).addSubgroupOf P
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
      show ((-(Quotient.out g : P) + Quotient.out g' : P) : Fin 4 → ℂ) ∈ complexFinsetDef_12 Λ J
      have : ((-(Quotient.out g : P) + Quotient.out g' : P) : Fin 4 → ℂ) = -(rep g - rep g') := by
        simp [rep]; abel
      rw [this]
      exact (complexFinsetDef_12 Λ J).neg_mem hd
  have h0 : (0 : Fin 4 → ℂ) ∈ complexFinsetDef_12 Λ J := (complexFinsetDef_12 Λ J).zero_mem
  have hc1 : c ≤ R := by
    have := H {0} (fun γ hγ => ⟨0, Λ.aux_sym_2064.zero_mem, by rw [Finset.mem_singleton.mp hγ, map_zero]⟩)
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
  have h_step_30417 := Fintype.ofFinite (P ⧸ Q)
  refine ⟨Nat.card (P ⧸ Q), Nat.card_pos, ?_, fun la hla => ?_⟩
  · have := hcard Finset.univ
    rwa [Finset.card_univ, ← Nat.card_eq_fintype_card] at this
  · have hx : proj h la ∈ P := ⟨la, hla, rfl⟩
    have hz : (Nat.card (P ⧸ Q) • (QuotientAddGroup.mk ⟨proj h la, hx⟩ : P ⧸ Q)) = 0 :=
      card_nsmul_eq_zero'
    rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff] at hz
    have : ((Nat.card (P ⧸ Q) • (⟨proj h la, hx⟩ : P) : P) : Fin 4 → ℂ) ∈ complexFinsetDef_12 Λ J := hz
    rw [AddSubgroup.coe_nsmul] at this
    rwa [Nat.cast_smul_eq_nsmul]

end

end aux_sym_8266.aux_sym_6392.AuxNs4676
