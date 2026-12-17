import Proofs.IntermediateField.IntermediateFieldDerivationTrace

namespace aux_sym_5167.AuxNs6291

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F]

private noncomputable def linearMapDef_5 (x : F) : (aux_sym_9762 k F → F) →ₗ[k] (aux_sym_9762 k F → F) where
  toFun α := fun P => x * α P
  map_add' α β := by funext P; simp [mul_add]
  map_smul' c α := by funext P; simp

private theorem aux_eq_lem_182 (x : F) (α : aux_sym_9762 k F → F) :
    linearMapDef_5 x α = fun P => x * α P := rfl

private theorem aux_mem_lem_1891 [AuxNs699 k F] (hM : auxDef_6758) (aux_sym_5944 : auxDef_9554) (x : F)
    {α : aux_sym_9762 k F → F} (hα : α ∈ submoduleDef_28 k F) : linearMapDef_5 x α ∈ submoduleDef_28 k F := by
  by_cases hx : x = 0
  · have h0 : linearMapDef_5 x α = 0 := by funext P; simp [aux_eq_lem_182, hx]
    rw [h0]
    exact Submodule.zero_mem _
  have hle : submoduleDef_28 k F ≤ (submoduleDef_28 k F).comap (linearMapDef_5 x) := by
    unfold submoduleDef_28
    refine Submodule.span_le.mpr fun β hβ => ?_
    refine Submodule.subset_span ?_
    show {P : aux_sym_9762 k F | ¬ P.aux_decl_218 0 (x * β P)}.Finite
    have hβ' : {P : aux_sym_9762 k F | ¬ P.aux_decl_218 0 (β P)}.Finite := hβ
    refine ((aux_sym_5944 k F x hx).union hβ').subset fun P hP => ?_
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    apply hP
    have hx0 : P.aux_decl_218 0 x := Or.inr (by omega)
    simpa using P.aux_sym_1014 hM hx0 h.2
  exact hle hα

private theorem aux_mem_lem_91 [AuxNs699 k F] (hM : auxDef_6758) {x : F} {D E : AuxNs84 k F}
    (hx : ∀ P : aux_sym_9762 k F, P.aux_decl_218 (-(D P)) x) {α : aux_sym_9762 k F → F} (hα : α ∈ submoduleDef_21 E) :
    linearMapDef_5 x α ∈ submoduleDef_21 (D + E) := by
  have hle : submoduleDef_21 E ≤ (submoduleDef_21 (D + E)).comap (linearMapDef_5 x) := by
    unfold submoduleDef_21
    refine Submodule.span_le.mpr fun β hβ => ?_
    refine Submodule.subset_span ?_
    intro P
    have hβ' : P.aux_decl_218 (-(E P)) (β P) := hβ P
    refine P.aux_lem_27824 ?_ (P.aux_sym_1014 hM (hx P) hβ')
    simp only [Finsupp.coe_add, Pi.add_apply]
    omega
  exact hle hα

private theorem aux_mem_lem_594 (x : F) {α : aux_sym_9762 k F → F} (hα : α ∈ aux_decl_431 k F) :
    linearMapDef_5 x α ∈ aux_decl_431 k F := by
  simp only [aux_decl_431, LinearMap.mem_range] at hα ⊢
  obtain ⟨f, rfl⟩ := hα
  exact ⟨x * f, by funext P; simp [aux_eq_lem_182]⟩

private theorem aux_mem_lem_2108 [AuxNs699 k F] (hM : auxDef_6758) {x : F} {D E : AuxNs84 k F}
    (hx : ∀ P : aux_sym_9762 k F, P.aux_decl_218 (-(D P)) x) {α : aux_sym_9762 k F → F} (hα : α ∈ submoduleDef_21 E ⊔ aux_decl_431 k F) :
    linearMapDef_5 x α ∈ submoduleDef_21 (D + E) ⊔ aux_decl_431 k F := by
  have hle : submoduleDef_21 E ⊔ aux_decl_431 k F ≤ (submoduleDef_21 (D + E) ⊔ aux_decl_431 k F).comap (linearMapDef_5 x) :=
    sup_le (fun β hβ => Submodule.mem_sup_left (aux_mem_lem_91 hM hx hβ))
      (fun β hβ => Submodule.mem_sup_right (aux_mem_lem_594 x hβ))
  exact hle hα

private noncomputable def aux_sym_71 [AuxNs699 k F] (hI : auxDef_4706) (hM : auxDef_6758)
    (lam : (aux_sym_9762 k F → F) →ₗ[k] k) (E B : AuxNs84 k F)
    (aux_sym_6910 : ∀ α ∈ submoduleDef_21 E ⊔ aux_decl_431 k F, lam α = 0) :
    aux_sym_2217 k (E + B) →ₗ[k] Module.Dual k (aux_sym_4464 k (-B)) where
  toFun x := Submodule.liftQ _ (lam ∘ₗ linearMapDef_5 (x : F) ∘ₗ (submoduleDef_28 k F).subtype) (by
    intro β hβ
    rw [LinearMap.mem_ker]
    have h := aux_mem_lem_2108 hM ((hI k F (E + B) x).mp x.2) (Submodule.mem_comap.mp hβ)
    rw [add_neg_cancel_right] at h
    exact aux_sym_6910 _ h)
  map_add' x y := by
    refine LinearMap.ext fun q => ?_
    obtain ⟨β, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    simp only [Submodule.liftQ_apply, LinearMap.add_apply, LinearMap.comp_apply,
      Submodule.coe_subtype, Submodule.coe_add, aux_eq_lem_182]
    rw [← map_add]
    congr 1
    funext P
    simp [add_mul]
  map_smul' c x := by
    refine LinearMap.ext fun q => ?_
    obtain ⟨β, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    simp only [Submodule.liftQ_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      Submodule.coe_subtype, SetLike.val_smul, aux_eq_lem_182, RingHom.id_apply]
    rw [← map_smul]
    congr 1
    funext P
    simp

private theorem submodule_eq_of_linear_map_lem [AuxNs699 k F] (hI : auxDef_4706) (hM : auxDef_6758)
    (lam : (aux_sym_9762 k F → F) →ₗ[k] k) (E B : AuxNs84 k F)
    (aux_sym_6910 : ∀ α ∈ submoduleDef_21 E ⊔ aux_decl_431 k F, lam α = 0) (x : aux_sym_2217 k (E + B)) (β : submoduleDef_28 k F) :
    aux_sym_71 hI hM lam E B aux_sym_6910 x (Submodule.Quotient.mk β) = lam (linearMapDef_5 (x : F) β) := rfl

private theorem injective_of_linear_map_lem_2 [AuxNs699 k F] (hI : auxDef_4706) (hM : auxDef_6758) (aux_sym_5944 : auxDef_9554)
    (lam : (aux_sym_9762 k F → F) →ₗ[k] k) (E B : AuxNs84 k F)
    (aux_sym_6910 : ∀ α ∈ submoduleDef_21 E ⊔ aux_decl_431 k F, lam α = 0) (aux_sym_8036 : ∃ α ∈ submoduleDef_28 k F, lam α ≠ 0) :
    Function.Injective (aux_sym_71 hI hM lam E B aux_sym_6910) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  by_contra h0
  have hx0 : (x : F) ≠ 0 := fun h => h0 (Subtype.ext h)
  obtain ⟨α, hα, h_step_17759⟩ := aux_sym_8036
  apply h_step_17759
  have hβ : linearMapDef_5 (x : F)⁻¹ α ∈ submoduleDef_28 k F := aux_mem_lem_1891 hM aux_sym_5944 _ hα
  have h := LinearMap.congr_fun (LinearMap.mem_ker.mp hx) (Submodule.Quotient.mk ⟨_, hβ⟩)
  rw [submodule_eq_of_linear_map_lem, LinearMap.zero_apply] at h
  simpa [aux_eq_lem_182, mul_inv_cancel_left₀ hx0] using h

private theorem aux_eq_lem_3060 [AuxNs699 k F] (hI : auxDef_4706) (aux_sym_5944 : auxDef_9554) (hD : auxDef_6839)
    {B : AuxNs84 k F} (hB : 0 < B.aux_sym_377) : aux_sym_2217 k (-B) = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro f hf
  by_contra h0
  rw [hI k F] at hf
  have hle : ∀ P : aux_sym_9762 k F, B P ≤ aux_decl_448 k f P := by
    intro P
    rw [aux_sym_171 aux_sym_5944 h0]
    have h := (P.aux_iff_lem_967 h0).mp (hf P)
    simp only [Finsupp.coe_neg, Pi.neg_apply, neg_neg] at h
    exact h
  have hnn : 0 ≤ (aux_decl_448 k f - B).aux_sym_377 := by
    unfold AuxNs84.aux_sym_377
    rw [Finsupp.sum]
    exact Finset.sum_nonneg fun P _ => by
      simp only [Finsupp.coe_sub, Pi.sub_apply]
      linarith [hle P]
  rw [AuxNs84.aux_lem_22815, hD k F f h0] at hnn
  omega

theorem aux_lem_11217 : auxDef_9835 := by
  intro h_step_10213 _ _ hI hD aux_sym_5944 hM _ _ _ k F _ _ _ _ lam mu E E' aux_sym_6910 h_step_53620 aux_sym_8036
  by_cases h_step_20609 : ∀ α ∈ submoduleDef_28 k F, mu α = 0
  · refine ⟨0, fun α hα => ?_⟩
    have h0 : (fun P : aux_sym_9762 k F => (0 : F) * α P) = 0 := by funext P; simp
    rw [h_step_20609 α hα, h0, map_zero]
  push Not at h_step_20609
  have hP : Nonempty (aux_sym_9762 k F) := by
    by_contra h
    rw [not_nonempty_iff] at h
    obtain ⟨α, _, hα0⟩ := aux_sym_8036
    apply hα0
    have h0 : α = 0 := funext fun P => (IsEmpty.false P).elim
    rw [h0, map_zero]
  obtain ⟨γ, hγ⟩ := h_step_10213 k F
  set n : ℕ := (3 * γ - E.aux_sym_377 - E'.aux_sym_377).toNat + 1 with hn
  have hn' : 3 * γ - E.aux_sym_377 - E'.aux_sym_377 ≤ ((3 * γ - E.aux_sym_377 - E'.aux_sym_377).toNat : ℤ) := Int.self_le_toNat _
  set B : AuxNs84 k F := Finsupp.single (Classical.arbitrary (aux_sym_9762 k F)) (n : ℤ) with h_step_18648
  have h_step_18310 : B.aux_sym_377 = n := by
    unfold AuxNs84.aux_sym_377
    rw [h_step_18648, Finsupp.sum_single_index rfl]
  have h_step_11450 : aux_sym_2217 k (-B) = ⊥ := aux_eq_lem_3060 hI aux_sym_5944 hD (by rw [h_step_18310]; omega)
  have : FiniteDimensional k (aux_sym_4464 k (-B)) := (hγ (-B)).1
  have hd : (Module.finrank k (Module.Dual k (aux_sym_4464 k (-B))) : ℤ) = n + γ - 1 := by
    rw [Subspace.dual_finrank_eq]
    have h := (hγ (-B)).2
    rw [h_step_11450, finrank_bot, AuxNs84.aux_eq_lem_6122, h_step_18310] at h
    unfold finrankDef_20 at h
    push_cast at h
    omega
  have h1 : E.aux_sym_377 + n + 1 - γ ≤ (Module.finrank k (aux_sym_2217 k (E + B)) : ℤ) := by
    have h := (hγ (E + B)).2
    rw [AuxNs84.aux_lem_25787, h_step_18310] at h
    have : (0 : ℤ) ≤ finrankDef_20 k (E + B) := Int.natCast_nonneg _
    omega
  have h2 : E'.aux_sym_377 + n + 1 - γ ≤ (Module.finrank k (aux_sym_2217 k (E' + B)) : ℤ) := by
    have h := (hγ (E' + B)).2
    rw [AuxNs84.aux_lem_25787, h_step_18310] at h
    have : (0 : ℤ) ≤ finrankDef_20 k (E' + B) := Int.natCast_nonneg _
    omega
  have hi1 := injective_of_linear_map_lem_2 hI hM aux_sym_5944 lam E B aux_sym_6910 aux_sym_8036
  have aux_sym_3241 := injective_of_linear_map_lem_2 hI hM aux_sym_5944 mu E' B h_step_53620 h_step_20609
  set s := LinearMap.range (aux_sym_71 hI hM lam E B aux_sym_6910)
  set t := LinearMap.range (aux_sym_71 hI hM mu E' B h_step_53620)
  have hs : Module.finrank k s = Module.finrank k (aux_sym_2217 k (E + B)) :=
    LinearMap.finrank_range_of_inj hi1
  have ht : Module.finrank k t = Module.finrank k (aux_sym_2217 k (E' + B)) :=
    LinearMap.finrank_range_of_inj aux_sym_3241
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq s t
  have hsup : Module.finrank k ↥(s ⊔ t) ≤ Module.finrank k (Module.Dual k (aux_sym_4464 k (-B))) :=
    Submodule.finrank_le _
  have hinf : s ⊓ t ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hsum
    have hsum' : (Module.finrank k ↥(s ⊔ t) : ℤ) =
        Module.finrank k (aux_sym_2217 k (E + B)) + Module.finrank k (aux_sym_2217 k (E' + B)) := by
      rw [← hs, ← ht]
      exact_mod_cast hsum
    have h_step_17314 : (Module.finrank k ↥(s ⊔ t) : ℤ) ≤ Module.finrank k (Module.Dual k (aux_sym_4464 k (-B))) :=
      by exact_mod_cast hsup
    omega
  obtain ⟨v, aux_sym_6589, aux_sym_10642⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hinf
  obtain ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩⟩ := Submodule.mem_inf.mp aux_sym_6589
  have h_step_31700 : (x₂ : F) ≠ 0 := by
    intro h
    have : x₂ = 0 := Subtype.ext h
    rw [this, map_zero] at hx₂
    exact aux_sym_10642 hx₂.symm
  refine ⟨x₁ / x₂, fun α hα => ?_⟩
  have hβ : linearMapDef_5 (x₂ : F)⁻¹ α ∈ submoduleDef_28 k F := aux_mem_lem_1891 hM aux_sym_5944 _ hα
  have h := LinearMap.congr_fun (hx₁.trans hx₂.symm) (Submodule.Quotient.mk ⟨_, hβ⟩)
  rw [submodule_eq_of_linear_map_lem, submodule_eq_of_linear_map_lem] at h
  have e1 : linearMapDef_5 (x₂ : F) (linearMapDef_5 (x₂ : F)⁻¹ α) = α := by
    funext P
    simp [aux_eq_lem_182, mul_inv_cancel_left₀ h_step_31700]
  have e2 : linearMapDef_5 (x₁ : F) (linearMapDef_5 (x₂ : F)⁻¹ α) = fun P => (x₁ : F) / x₂ * α P := by
    funext P
    simp only [aux_eq_lem_182]
    rw [div_eq_mul_inv, mul_assoc]
  rw [e1, e2] at h
  exact h.symm

end aux_sym_5167.AuxNs6291
