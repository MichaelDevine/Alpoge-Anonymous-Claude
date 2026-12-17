import Mathlib
import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyDefs3

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6929
open Matrix aux_sym_6671.L LieModule LieAlgebra

section aux_sym_956
variable {n : ℕ} (L : MatrixSumStruct n)

def AuxNs5442 (_L : MatrixSumStruct n) : Type := Fin n → ℂ
instance AuxNs5442.h_step_29180 : AddCommGroup (AuxNs5442 L) := inferInstanceAs (AddCommGroup (Fin n → ℂ))
instance AuxNs5442.aux_lem_87 : Module ℂ (AuxNs5442 L) := inferInstanceAs (Module ℂ (Fin n → ℂ))
instance AuxNs5442.aux_decl_204 : FiniteDimensional ℂ (AuxNs5442 L) := inferInstanceAs (FiniteDimensional ℂ (Fin n → ℂ))
def AuxNs5442.v : AuxNs5442 L ≃ₗ[ℂ] (Fin n → ℂ) := LinearEquiv.refl ℂ (Fin n → ℂ)
instance AuxNs5442.aux_sym_8942 : LieRing (AuxNs5442 L) :=
  { AuxNs5442.h_step_29180 L with
    bracket := fun x y => (AuxNs5442.v L).symm (ad L ℂ (AuxNs5442.v L x) *ᵥ AuxNs5442.v L y)
    add_lie := fun x y z => by
      apply (AuxNs5442.v L).injective
      simp only [map_add, LinearEquiv.apply_symm_apply, aux_sym_5935, add_mulVec]
    lie_add := fun x y z => by
      apply (AuxNs5442.v L).injective
      simp only [map_add, LinearEquiv.apply_symm_apply, mulVec_add]
    lie_self := fun x => by
      apply (AuxNs5442.v L).injective
      simp only [map_zero, aux_sym_6513]
    leibniz_lie := fun x y z => by
      apply (AuxNs5442.v L).injective
      simp only [map_add, LinearEquiv.apply_symm_apply]
      exact aux_sym_211 (L := L) _ _ _ }
instance AuxNs5442.la : LieAlgebra ℂ (AuxNs5442 L) :=
  { AuxNs5442.aux_lem_87 L with
    lie_smul := fun c x y => by
      apply (AuxNs5442.v L).injective
      show AuxNs5442.v L ((AuxNs5442.v L).symm (ad L ℂ (AuxNs5442.v L x) *ᵥ AuxNs5442.v L (c • y))) =
        AuxNs5442.v L (c • (AuxNs5442.v L).symm (ad L ℂ (AuxNs5442.v L x) *ᵥ AuxNs5442.v L y))
      simp only [map_smul, LinearEquiv.apply_symm_apply, mulVec_smul] }

theorem AuxNs5442.aux_sym_1028 (x y : AuxNs5442 L) : AuxNs5442.v L ⁅x, y⁆ = ad L ℂ (AuxNs5442.v L x) *ᵥ AuxNs5442.v L y :=
  LinearEquiv.apply_symm_apply _ _

theorem AuxNs5442.aux_decl_12 (x y : AuxNs5442 L) : killingForm ℂ (AuxNs5442 L) x y = AuxNs5442.v L x ⬝ᵥ aux_sym_9261 L ℂ *ᵥ AuxNs5442.v L y := by
  rw [killingForm_apply_apply, trace_eq_lem_82]
  have h : (LieAlgebra.ad ℂ (AuxNs5442 L) x ∘ₗ LieAlgebra.ad ℂ (AuxNs5442 L) y) =
      (AuxNs5442.v L).symm.conj (Matrix.toLin' (ad L ℂ (AuxNs5442.v L x) * ad L ℂ (AuxNs5442.v L y))) := by
    apply LinearMap.ext; intro w
    apply (AuxNs5442.v L).injective
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LieAlgebra.ad_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply, LinearEquiv.symm_symm, Matrix.toLin'_apply, AuxNs5442.aux_sym_1028, mulVec_mulVec]
  rw [h, LinearMap.trace_conj', Matrix.trace_toLin'_eq]

theorem AuxNs5442.complex_of_det_lem (hk : (aux_sym_9261 L ℂ).det ≠ 0) : LieAlgebra.IsKilling ℂ (AuxNs5442 L) := by
  refine ⟨?_⟩
  ext x
  rw [LieIdeal.mem_killingCompl]
  constructor
  · intro h
    have h1 : aux_sym_9261 L ℂ *ᵥ AuxNs5442.v L x = 0 := by
      funext i
      have := h ((AuxNs5442.v L).symm (Pi.single i 1)) (LieSubmodule.mem_top _)
      rw [AuxNs5442.aux_decl_12, LinearEquiv.apply_symm_apply] at this
      simpa [dotProduct, Pi.single_apply] using this
    have hu : IsUnit (aux_sym_9261 L ℂ).det := isUnit_iff_ne_zero.2 hk
    have : AuxNs5442.v L x = 0 := by
      have e : (aux_sym_9261 L ℂ)⁻¹ *ᵥ (aux_sym_9261 L ℂ *ᵥ AuxNs5442.v L x) = AuxNs5442.v L x := by
        rw [mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]
      rw [← e, h1, mulVec_zero]
    refine (LieSubmodule.mem_bot x).2 ?_
    exact (AuxNs5442.v L).injective (this.trans (map_zero _).symm)
  · intro h y _
    rw [(LieSubmodule.mem_bot x).1 h, map_zero]

end aux_sym_956

section Decomp
variable {n : ℕ} (L : MatrixSumStruct n)

structure aux_sym_1271 (T : Submodule ℂ (Fin n → ℂ)) (m : ℕ) (z : Fin m → Fin n → ℂ) (α : Fin m → (Fin n → ℂ) →ₗ[ℂ] ℂ) : Prop where
  aux_sym_1303 : ∀ s ∈ T, ∀ s' ∈ T, ad L ℂ s *ᵥ s' = 0
  aux_sym_5619 : ∀ y, (∀ s ∈ T, ad L ℂ s *ᵥ y = 0) → y ∈ T
  aux_sym_7358 : ∀ s ∈ T, ∀ i, ad L ℂ s *ᵥ z i = α i s • z i
  aux_sym_4680 : ∀ y, ∃ c : Fin m → ℂ, y - ∑ i, c i • z i ∈ T
  ind : ∀ c : Fin m → ℂ, ∑ i, c i • z i ∈ T → c = 0

variable {L} {T : Submodule ℂ (Fin n → ℂ)} {m : ℕ} {z : Fin m → Fin n → ℂ} {α : Fin m → (Fin n → ℂ) →ₗ[ℂ] ℂ}

theorem aux_sym_9784.aux_eq_lem_200 (i : Fin m) (a : ℂ) (w : Fin m → Fin n → ℂ) :
    ∑ k, (Pi.single i a : Fin m → ℂ) k • w k = a • w i := by
  rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk]) (by simp)]
  simp

theorem aux_sym_1271.aux_sym_5845 (hd : aux_sym_1271 L T m z α) (i : Fin m) (a : ℂ) (h : a • z i ∈ T) : a = 0 := by
  have := congrFun (hd.ind (Pi.single i a) (by rwa [aux_sym_9784.aux_eq_lem_200])) i
  simpa using this

theorem aux_sym_1271.aux_lem_17946 (hd : aux_sym_1271 L T m z α) {i j : Fin m} (hij : i ≠ j) (a b : ℂ) (h : a • z i + b • z j ∈ T) :
    a = 0 ∧ b = 0 := by
  have e := hd.ind (Pi.single i a + Pi.single j b) (by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib, aux_sym_9784.aux_eq_lem_200]; exact h)
  have e1 := congrFun e i
  have e2 := congrFun e j
  simp [hij, Ne.symm hij] at e1 e2
  exact ⟨e1, e2⟩

theorem aux_sym_1271.aux_sym_1398 (hd : aux_sym_1271 L T m z α) (i : Fin m) : z i ≠ 0 := by
  intro h0
  have := hd.aux_sym_5845 i 1 (by rw [one_smul, h0]; exact T.zero_mem)
  exact one_ne_zero this

theorem aux_sym_1271.nz (hd : aux_sym_1271 L T m z α) (i : Fin m) : ∃ s ∈ T, α i s ≠ 0 := by
  by_contra hc
  push Not at hc
  have hz : z i ∈ T := hd.aux_sym_5619 _ fun s hs => by rw [hd.aux_sym_7358 s hs i, hc s hs, zero_smul]
  exact one_ne_zero (hd.aux_sym_5845 i 1 (by rwa [one_smul]))

def AuxNs3386 (aux_sym_1303 : ∀ s ∈ T, ∀ s' ∈ T, ad L ℂ s *ᵥ s' = 0) : LieSubalgebra ℂ (AuxNs5442 L) :=
  { T.comap (AuxNs5442.v L).toLinearMap with
    lie_mem' := fun {a b} ha hb => by
      show AuxNs5442.v L ⁅a, b⁆ ∈ T
      rw [AuxNs5442.aux_sym_1028, aux_sym_1303 (AuxNs5442.v L a) ha (AuxNs5442.v L b) hb]; exact T.zero_mem }

theorem AuxNs3386.aux_sym_208 (aux_sym_1303 : ∀ s ∈ T, ∀ s' ∈ T, ad L ℂ s *ᵥ s' = 0) (a : AuxNs5442 L) :
    a ∈ AuxNs3386 (L := L) aux_sym_1303 ↔ AuxNs5442.v L a ∈ T := Iff.rfl

instance AuxNs3386.h_step_37192 (aux_sym_1303 : ∀ s ∈ T, ∀ s' ∈ T, ad L ℂ s *ᵥ s' = 0) : IsLieAbelian (AuxNs3386 (L := L) aux_sym_1303) :=
  ⟨fun a b => by
    apply Subtype.ext
    apply (AuxNs5442.v L).injective
    rw [LieSubalgebra.coe_bracket, AuxNs5442.aux_sym_1028, aux_sym_1303 (AuxNs5442.v L a) a.2 (AuxNs5442.v L b) b.2]
    simp⟩

theorem aux_sym_1271.aux_sym_5874 (hd : aux_sym_1271 L T m z α) : (AuxNs3386 hd.aux_sym_1303).IsCartanSubalgebra := by
  refine ⟨inferInstance, le_antisymm ?_ (LieSubalgebra.le_normalizer _)⟩
  intro x hx
  rw [LieSubalgebra.mem_normalizer_iff] at hx
  obtain ⟨c, hc⟩ := hd.aux_sym_4680 (AuxNs5442.v L x)
  have key : ∀ i, ∀ s ∈ T, c i * α i s = 0 := by
    intro i s hs
    have h1 := hx ((AuxNs5442.v L).symm s) (by rw [AuxNs3386.aux_sym_208, LinearEquiv.apply_symm_apply]; exact hs)
    rw [AuxNs3386.aux_sym_208, AuxNs5442.aux_sym_1028, LinearEquiv.apply_symm_apply, aux_eq_lem_10312] at h1
    have h2 : ad L ℂ s *ᵥ AuxNs5442.v L x ∈ T := by simpa using T.neg_mem h1
    have h3 : ad L ℂ s *ᵥ AuxNs5442.v L x = ∑ i, (c i * α i s) • z i := by
      have : AuxNs5442.v L x = (AuxNs5442.v L x - ∑ i, c i • z i) + ∑ i, c i • z i := by abel
      rw [this, mulVec_add, hd.aux_sym_1303 _ hs _ hc, zero_add, mulVec_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mulVec_smul, hd.aux_sym_7358 s hs i, smul_smul]
    rw [h3] at h2
    exact congrFun (hd.ind _ h2) i
  have c0 : c = 0 := by
    funext i
    obtain ⟨s, hs, aux_sym_8036⟩ := hd.nz i
    exact (mul_eq_zero.1 (key i s hs)).resolve_right aux_sym_8036
  rw [AuxNs3386.aux_sym_208]
  simpa [c0] using hc

theorem aux_sym_1271.aux_sym_208 (hd : aux_sym_1271 L T m z α) (χ : AuxNs3386 hd.aux_sym_1303 → ℂ) (i : Fin m) (hχ : ∀ h, χ h = α i (AuxNs5442.v L h)) :
    (AuxNs5442.v L).symm (z i) ∈ genWeightSpace (AuxNs5442 L) χ := by
  rw [mem_genWeightSpace]
  intro h
  refine ⟨1, ?_⟩
  rw [pow_one, LinearMap.sub_apply, LieModule.toEnd_apply_apply, LinearMap.smul_apply, Module.End.one_apply, hχ]
  apply (AuxNs5442.v L).injective
  rw [map_sub, map_smul, LieSubalgebra.coe_bracket_of_module, AuxNs5442.aux_sym_1028, LinearEquiv.apply_symm_apply, map_zero,
    hd.aux_sym_7358 (AuxNs5442.v L h) h.2 i, sub_self]

def aux_sym_1271.aux_decl_88 (hd : aux_sym_1271 L T m z α) (i : Fin m) : Weight ℂ (AuxNs3386 hd.aux_sym_1303) (AuxNs5442 L) where
  toFun h := α i (AuxNs5442.v L h)
  genWeightSpace_ne_bot' := by
    intro h0
    have h1 := hd.aux_sym_208 _ i fun _ => rfl
    rw [h0, LieSubmodule.mem_bot] at h1
    apply hd.aux_sym_1398 i
    simpa using congrArg (AuxNs5442.v L) h1

theorem aux_sym_1271.aux_sym_6116 (hd : aux_sym_1271 L T m z α) (i : Fin m) (h : AuxNs3386 hd.aux_sym_1303) : hd.aux_decl_88 i h = α i (AuxNs5442.v L h) := rfl

theorem aux_sym_1271.aux_lem_24389 (hd : aux_sym_1271 L T m z α) (i : Fin m) : (hd.aux_decl_88 i).IsNonZero := by
  intro h0
  obtain ⟨s, hs, aux_sym_8036⟩ := hd.nz i
  have := congrFun h0 ⟨(AuxNs5442.v L).symm s, by rw [AuxNs3386.aux_sym_208, LinearEquiv.apply_symm_apply]; exact hs⟩
  apply aux_sym_8036
  simpa [aux_sym_1271.aux_sym_6116] using this

end Decomp

section Roots
open LieAlgebra.IsKilling

theorem aux_sym_9784.aux_le_lem_7169 {K aux_sym_5128 : Type} [Field K] [CharZero K] [LieRing aux_sym_5128] [LieAlgebra K aux_sym_5128] [LieAlgebra.IsKilling K aux_sym_5128]
    [FiniteDimensional K aux_sym_5128] {H : LieSubalgebra K aux_sym_5128} [H.IsCartanSubalgebra] [IsTriangularizable K H aux_sym_5128]
    (α β : Weight K H aux_sym_5128) (hα : α.IsNonZero) : chainLength α β + 1 ≤ Module.finrank K aux_sym_5128 := by
  classical
  let f : Finset.Icc (-(chainBotCoeff α β : ℤ)) (chainTopCoeff α β) → (H → K) := fun k => (k : ℤ) • (α : H → K) + β
  have hf : Function.Injective f := by
    intro a b hab
    obtain ⟨h, hh⟩ : ∃ h, α h ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hα (funext hc)
    have := congrFun hab h
    simp only [f, Pi.add_apply, Pi.smul_apply, zsmul_eq_mul, add_left_inj] at this
    have e : ((a : ℤ) : K) = (b : ℤ) := mul_right_cancel₀ hh this
    exact Subtype.ext (by exact_mod_cast e)
  have hind : iSupIndep fun k => ((genWeightSpace aux_sym_5128 (f k) : LieSubmodule K H aux_sym_5128) : Submodule K aux_sym_5128) :=
    (LieSubmodule.iSupIndep_toSubmodule.2 (iSupIndep_genWeightSpace (R := K) (L := H) (M := aux_sym_5128))).comp hf
  have aux_sym_8036 : ∀ k, ((genWeightSpace aux_sym_5128 (f k) : LieSubmodule K H aux_sym_5128) : Submodule K aux_sym_5128) ≠ ⊥ := by
    intro k
    have hk := Finset.mem_Icc.1 k.2
    have := (rootSpace_zsmul_add_ne_bot_iff α β hα k).2 ⟨hk.2, by omega⟩
    rwa [ne_eq, ← LieSubmodule.toSubmodule_eq_bot] at this
  have h1 := hind.subtype_ne_bot_le_finrank
  rw [Fintype.card_congr (Equiv.subtypeUnivEquiv aux_sym_8036), Fintype.card_coe, Int.card_Icc] at h1
  rw [← chainTopCoeff_add_chainBotCoeff]
  omega

variable {n : ℕ} {L : MatrixSumStruct n} {T : Submodule ℂ (Fin n → ℂ)} {m : ℕ} {z : Fin m → Fin n → ℂ}
  {α : Fin m → (Fin n → ℂ) →ₗ[ℂ] ℂ}

theorem aux_sym_1271.inj (hd : aux_sym_1271 L T m z α) (hk : (aux_sym_9261 L ℂ).det ≠ 0) (i j : Fin m) (h : ∀ s ∈ T, α i s = α j s) :
    i = j := by
  haveI := AuxNs5442.complex_of_det_lem L hk
  haveI := hd.aux_sym_5874
  by_contra hij
  have h1 := finrank_rootSpace_eq_one (hd.aux_decl_88 i) (hd.aux_lem_24389 i)
  have hi : (AuxNs5442.v L).symm (z i) ∈ rootSpace (AuxNs3386 hd.aux_sym_1303) (hd.aux_decl_88 i) := hd.aux_sym_208 _ i fun _ => rfl
  have hj : (AuxNs5442.v L).symm (z j) ∈ rootSpace (AuxNs3386 hd.aux_sym_1303) (hd.aux_decl_88 i) :=
    hd.aux_sym_208 _ j fun x => by rw [aux_sym_1271.aux_sym_6116]; exact h _ x.2
  have aux_sym_8999 : (⟨_, hi⟩ : rootSpace (AuxNs3386 hd.aux_sym_1303) (hd.aux_decl_88 i)) ≠ 0 := by
    intro h0
    apply hd.aux_sym_1398 i
    have := congrArg (fun x : rootSpace (AuxNs3386 hd.aux_sym_1303) (hd.aux_decl_88 i) => AuxNs5442.v L (x : AuxNs5442 L)) h0
    simpa using this
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ aux_sym_8999).1 h1 ⟨_, hj⟩
  have e := congrArg (fun x : rootSpace (AuxNs3386 hd.aux_sym_1303) (hd.aux_decl_88 i) => AuxNs5442.v L (x : AuxNs5442 L)) hc
  simp only [LieSubmodule.coe_smul, map_smul, LinearEquiv.apply_symm_apply] at e
  have := hd.aux_lem_17946 hij c (-1) (by rw [e, neg_one_smul, add_neg_cancel]; exact T.zero_mem)
  exact one_ne_zero (neg_eq_zero.1 this.2)

theorem aux_sym_1271.aux_sym_9896 (hd : aux_sym_1271 L T m z α) (hk : (aux_sym_9261 L ℂ).det ≠ 0) (i j : Fin m)
    (hneg : ∀ s ∈ T, α j s = -α i s) (hkf : z i ⬝ᵥ aux_sym_9261 L ℂ *ᵥ z j ≠ 0) :
    α i (ad L ℂ (z i) *ᵥ z j) ≠ 0 ∧ ∀ k, ∃ a : ℤ, 2 * α k (ad L ℂ (z i) *ᵥ z j) = a * α i (ad L ℂ (z i) *ᵥ z j) ∧
      |a| ≤ n := by
  haveI := AuxNs5442.complex_of_det_lem L hk
  haveI := hd.aux_sym_5874
  set H := AuxNs3386 hd.aux_sym_1303
  have he : (AuxNs5442.v L).symm (z i) ∈ rootSpace H (hd.aux_decl_88 i) := hd.aux_sym_208 _ i fun _ => rfl
  have hf : (AuxNs5442.v L).symm (z j) ∈ rootSpace H (-(hd.aux_decl_88 i)) :=
    hd.aux_sym_208 _ j fun x => by rw [Pi.neg_apply, aux_sym_1271.aux_sym_6116]; exact (hneg _ x.2).symm
  have hl := lie_eq_killingForm_smul_of_mem_rootSpace_of_mem_rootSpace_neg he hf
  obtain ⟨t, ht⟩ : ∃ t : H, t = (cartanEquivDual H).symm (hd.aux_decl_88 i) := ⟨_, rfl⟩
  rw [← ht] at hl
  have hc : ad L ℂ (z i) *ᵥ z j = (z i ⬝ᵥ aux_sym_9261 L ℂ *ᵥ z j) • AuxNs5442.v L (t : AuxNs5442 L) := by
    have := congrArg (AuxNs5442.v L) hl
    rwa [AuxNs5442.aux_sym_1028, map_smul, AuxNs5442.aux_decl_12, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply] at this
  have hti : hd.aux_decl_88 i t ≠ 0 := by rw [ht]; exact root_apply_cartanEquivDual_symm_ne_zero (hd.aux_lem_24389 i)
  have aux_sym_1515 : ∀ k, α k (ad L ℂ (z i) *ᵥ z j) = (z i ⬝ᵥ aux_sym_9261 L ℂ *ᵥ z j) * hd.aux_decl_88 k t := by
    intro k; rw [hc, map_smul, smul_eq_mul, aux_sym_1271.aux_sym_6116]
  refine ⟨by rw [aux_sym_1515]; exact mul_ne_zero hkf hti, fun k => ?_⟩
  refine ⟨(chainLength (hd.aux_decl_88 i) (hd.aux_decl_88 k) : ℤ) - 2 * chainTopCoeff (hd.aux_decl_88 i) (hd.aux_decl_88 k), ?_, ?_⟩
  · have aux_sym_8282 := apply_coroot_eq_cast' (hd.aux_decl_88 i) (hd.aux_decl_88 k)
    have h_step_44255 : (hd.aux_decl_88 k) (coroot (hd.aux_decl_88 i)) = 2 * (hd.aux_decl_88 i t)⁻¹ * hd.aux_decl_88 k t := by
      have hcd : coroot (hd.aux_decl_88 i) = 2 • ((hd.aux_decl_88 i) t)⁻¹ • t := by rw [ht]; rfl
      have e1 : (hd.aux_decl_88 k) (coroot (hd.aux_decl_88 i)) = Weight.toLinear ℂ H (AuxNs5442 L) (hd.aux_decl_88 k) (coroot (hd.aux_decl_88 i)) := rfl
      have e2 : (hd.aux_decl_88 k) t = Weight.toLinear ℂ H (AuxNs5442 L) (hd.aux_decl_88 k) t := rfl
      rw [e1, e2, hcd, map_nsmul, map_smul, smul_eq_mul, nsmul_eq_mul]
      push_cast; ring
    rw [aux_sym_1515, aux_sym_1515, ← aux_sym_8282, h_step_44255]
    field_simp
  · have h1 := aux_sym_9784.aux_le_lem_7169 (hd.aux_decl_88 i) (hd.aux_decl_88 k) (hd.aux_lem_24389 i)
    have h2 := chainTopCoeff_le_chainLength (hd.aux_decl_88 i) (hd.aux_decl_88 k)
    have h3 : Module.finrank ℂ (AuxNs5442 L) = n := by
      show Module.finrank ℂ (Fin n → ℂ) = n
      simp
    rw [h3] at h1
    rw [abs_le]; constructor <;> omega

end Roots

section finrankSubmoduleLinIndepDef_2
open Polynomial
variable {n : ℕ}

theorem aux_sym_9784.eq_of_complex_lem_573 (Δ : aux_sym_5046 n ℂ) {μ : ℂ} {v : Fin n → ℂ} (h : Δ *ᵥ v = μ • v) (k : ℕ) : (Δ ^ k) *ᵥ v = μ ^ k • v := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, pow_succ, mul_comm]

theorem aux_sym_9784.aeval_eval_eq_of_poly_lem_25 (Δ : aux_sym_5046 n ℂ) (p : ℂ[X]) {μ : ℂ} {v : Fin n → ℂ} (h : Δ *ᵥ v = μ • v) :
    aeval Δ p *ᵥ v = p.eval μ • v := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, add_mulVec, hp, hq, eval_add, add_smul]
  | monomial k a =>
    rw [aeval_monomial, eval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_mulVec,
      aux_sym_9784.eq_of_complex_lem_573 Δ h, smul_smul]

def aux_sym_9784.aux_decl_188 (Δ : aux_sym_5046 n ℂ) (S : Finset ℂ) (l : ℂ) : aux_sym_5046 n ℂ := aeval Δ (Lagrange.basis S id l)

theorem aux_sym_9784.sum_eq_of_complex_finset_lem_5 (Δ : aux_sym_5046 n ℂ) {S : Finset ℂ} (hS : S.Nonempty) : ∑ l ∈ S, aux_sym_9784.aux_decl_188 Δ S l = 1 := by
  simp only [aux_sym_9784.aux_decl_188, ← map_sum]
  rw [Lagrange.sum_basis (Set.injOn_id _) hS, map_one]

theorem aux_sym_9784.eq_zero_of_complex_finset_lem_7 (Δ : aux_sym_5046 n ℂ) {S : Finset ℂ} (hn : aeval Δ (Lagrange.nodal S id) = 0) {l : ℂ} (hl : l ∈ S) :
    (Δ - l • 1) * aux_sym_9784.aux_decl_188 Δ S l = 0 := by
  have e1 : Δ - l • 1 = aeval Δ (X - C l) := by
    rw [map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
  have e2 : (X - C l) * Lagrange.basis S id l = C (Lagrange.nodalWeight S id l) * Lagrange.nodal S id := by
    rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div hl, Lagrange.nodal_eq_mul_nodal_erase hl]
    have hx : (X - C l : ℂ[X]) ≠ 0 := X_sub_C_ne_zero l
    simp only [id_eq]
    rw [mul_div_cancel_left₀ _ hx]
    ring
  rw [e1, aux_sym_9784.aux_decl_188, ← map_mul, e2, map_mul, hn, mul_zero]

theorem aux_sym_9784.aux_eq_lem_4524 (Δ : aux_sym_5046 n ℂ) {S : Finset ℂ} {l μ : ℂ} (hl : l ∈ S) (hμ : μ ∈ S) {v : Fin n → ℂ}
    (h : Δ *ᵥ v = μ • v) : aux_sym_9784.aux_decl_188 Δ S l *ᵥ v = if μ = l then v else 0 := by
  rw [aux_sym_9784.aux_decl_188, aux_sym_9784.aeval_eval_eq_of_poly_lem_25 Δ _ h]
  split_ifs with hm
  · subst hm
    have := Lagrange.eval_basis_self (s := S) (v := (id : ℂ → ℂ)) (Set.injOn_id _) hl
    simp only [id_eq] at this
    rw [this, one_smul]
  · have := Lagrange.eval_basis_of_ne (s := S) (v := id) (Ne.symm hm) hμ
    simp only [id] at this
    rw [this, zero_smul]

end finrankSubmoduleLinIndepDef_2

section Delta
open Polynomial
variable {n : ℕ} (δ : aux_sym_5046 n ℚ)

def aux_sym_9784.aux_sym_7769 : aux_sym_5046 n ℂ := δ.map (Rat.cast : ℚ → ℂ)
def aux_sym_9784.aux_sym_251 : Finset ℂ := ((minpoly ℚ δ).aroots ℂ).toFinset
def aux_sym_9784.E (l : ℂ) : Submodule ℂ (Fin n → ℂ) := LinearMap.ker (aux_sym_9784.aux_sym_7769 δ - l • 1).mulVecLin

theorem aux_sym_9784.aux_iff_lem_468 {l : ℂ} {v : Fin n → ℂ} : v ∈ aux_sym_9784.E δ l ↔ aux_sym_9784.aux_sym_7769 δ *ᵥ v = l • v := by
  rw [aux_sym_9784.E, LinearMap.mem_ker, Matrix.mulVecLin_apply, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]

theorem aux_sym_9784.complex_aeval_eq_of_poly_lem_4 (p : ℚ[X]) : aeval (aux_sym_9784.aux_sym_7769 δ) p = (aeval δ p).map (Rat.cast : ℚ → ℂ) := by
  have h := Polynomial.aeval_algHom_apply ((Algebra.ofId ℚ ℂ).mapMatrix (m := Fin n)) δ p
  have e : ∀ M : aux_sym_5046 n ℚ, (Algebra.ofId ℚ ℂ).mapMatrix M = M.map (Rat.cast : ℚ → ℂ) := fun M => by
    ext i j; simp
  rw [e, e] at h
  exact h

theorem aux_sym_9784.int : IsIntegral ℚ δ := IsIntegral.of_finite ℚ δ

theorem aux_sym_9784.alg_hom_complex_lem : ((minpoly ℚ δ).map (algebraMap ℚ ℂ)).Splits := IsAlgClosed.splits _

theorem aux_sym_9784.alg_hom_complex_eq_lem_23 (hsep : (minpoly ℚ δ).Separable) :
    Lagrange.nodal (aux_sym_9784.aux_sym_251 δ) id = (minpoly ℚ δ).map (algebraMap ℚ ℂ) := by
  classical
  have h_step_16576 := (minpoly.monic (aux_sym_9784.int δ)).map (algebraMap ℚ ℂ)
  have hcard := splits_iff_card_roots.1 (aux_sym_9784.alg_hom_complex_lem δ)
  have aux_sym_8200 := prod_multiset_X_sub_C_of_monic_of_roots_card_eq h_step_16576 hcard
  have hnd : ((minpoly ℚ δ).map (algebraMap ℚ ℂ)).roots.Nodup := nodup_roots hsep.map
  rw [Lagrange.nodal_eq, aux_sym_9784.aux_sym_251, aroots_def, Finset.prod_eq_multiset_prod, Multiset.toFinset_val, hnd.dedup]
  simpa using aux_sym_8200

theorem aux_sym_9784.aeval_eq_zero_lem_7 (hsep : (minpoly ℚ δ).Separable) : aeval (aux_sym_9784.aux_sym_7769 δ) (Lagrange.nodal (aux_sym_9784.aux_sym_251 δ) id) = 0 := by
  rw [aux_sym_9784.alg_hom_complex_eq_lem_23 δ hsep, aeval_map_algebraMap, aux_sym_9784.complex_aeval_eq_of_poly_lem_4, minpoly.aeval]
  ext i j; simp

theorem aux_sym_9784.aux_sym_1381 {l : ℂ} : l ∈ aux_sym_9784.aux_sym_251 δ ↔ aeval l (minpoly ℚ δ) = 0 := by
  rw [aux_sym_9784.aux_sym_251, Multiset.mem_toFinset, mem_aroots]
  exact ⟨fun h => h.2, fun h => ⟨(minpoly.ne_zero (aux_sym_9784.int δ)), h⟩⟩

theorem aux_sym_9784.poly_card_eq_lem_6 (hsep : (minpoly ℚ δ).Separable) : (aux_sym_9784.aux_sym_251 δ).card = (minpoly ℚ δ).natDegree := by
  classical
  rw [aux_sym_9784.aux_sym_251, aroots_def, Multiset.toFinset_card_of_nodup (nodup_roots hsep.map),
    splits_iff_card_roots.1 (aux_sym_9784.alg_hom_complex_lem δ), natDegree_map]

theorem aux_sym_9784.aux_lem_22048 (hsep : (minpoly ℚ δ).Separable) (hn : 0 < n) : (aux_sym_9784.aux_sym_251 δ).Nonempty := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [← Finset.card_pos, aux_sym_9784.poly_card_eq_lem_6 δ hsep]
  exact minpoly.natDegree_pos (aux_sym_9784.int δ)

theorem aux_sym_9784.aux_ne_zero_lem_742 {l : ℂ} (hl : l ∈ aux_sym_9784.aux_sym_251 δ) : ∃ v ≠ 0, aux_sym_9784.aux_sym_7769 δ *ᵥ v = l • v := by
  have h1 : aeval l δ.charpoly = 0 := by
    obtain ⟨q, hq⟩ := Matrix.minpoly_dvd_charpoly δ
    rw [hq, map_mul, (aux_sym_9784.aux_sym_1381 δ).1 hl, zero_mul]
  have h2 : (aux_sym_9784.aux_sym_7769 δ).charpoly.eval l = 0 := by
    have e : aux_sym_9784.aux_sym_7769 δ = δ.map (Rat.castHom ℂ) := rfl
    have e2 : (Rat.castHom ℂ) = algebraMap ℚ ℂ := Subsingleton.elim _ _
    rw [e, Matrix.charpoly_map, eval_map, e2, ← aeval_def]
    exact h1
  rw [Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff] at h2
  obtain ⟨v, aux_sym_6589, h⟩ := h2
  refine ⟨v, aux_sym_6589, ?_⟩
  rw [sub_mulVec, sub_eq_zero] at h
  rw [← h]
  simp [Matrix.scalar_apply, Matrix.smul_eq_diagonal_mul]

theorem aux_sym_9784.aux_sym_2526 (hsep : (minpoly ℚ δ).Separable) {l : ℂ} (hl : l ∈ aux_sym_9784.aux_sym_251 δ) (y : Fin n → ℂ) :
    aux_sym_9784.aux_decl_188 (aux_sym_9784.aux_sym_7769 δ) (aux_sym_9784.aux_sym_251 δ) l *ᵥ y ∈ aux_sym_9784.E δ l := by
  have h := congrArg (· *ᵥ y) (aux_sym_9784.eq_zero_of_complex_finset_lem_7 (aux_sym_9784.aux_sym_7769 δ) (aux_sym_9784.aeval_eq_zero_lem_7 δ hsep) hl)
  simp only [← mulVec_mulVec, zero_mulVec] at h
  rw [aux_sym_9784.E, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  exact h

theorem aux_sym_9784.eq_of_complex_lem_985 {l : ℂ} (hl : l ∈ aux_sym_9784.aux_sym_251 δ) {v : Fin n → ℂ} (aux_sym_6589 : v ∈ aux_sym_9784.E δ l) :
    aux_sym_9784.aux_decl_188 (aux_sym_9784.aux_sym_7769 δ) (aux_sym_9784.aux_sym_251 δ) l *ᵥ v = v := by
  rw [aux_sym_9784.aux_eq_lem_4524 _ hl hl ((aux_sym_9784.aux_iff_lem_468 δ).1 aux_sym_6589), if_pos rfl]

theorem aux_sym_9784.eq_zero_of_complex_lem_120 {l μ : ℂ} (hl : l ∈ aux_sym_9784.aux_sym_251 δ) (hμ : μ ∈ aux_sym_9784.aux_sym_251 δ) (aux_sym_8036 : μ ≠ l) {v : Fin n → ℂ}
    (aux_sym_6589 : v ∈ aux_sym_9784.E δ μ) : aux_sym_9784.aux_decl_188 (aux_sym_9784.aux_sym_7769 δ) (aux_sym_9784.aux_sym_251 δ) l *ᵥ v = 0 := by
  rw [aux_sym_9784.aux_eq_lem_4524 _ hl hμ ((aux_sym_9784.aux_iff_lem_468 δ).1 aux_sym_6589), if_neg aux_sym_8036]

theorem aux_sym_9784.trace_finrank_eq_lem (hsep : (minpoly ℚ δ).Separable) {l : ℂ} (hl : l ∈ aux_sym_9784.aux_sym_251 δ) :
    (aux_sym_9784.aux_decl_188 (aux_sym_9784.aux_sym_7769 δ) (aux_sym_9784.aux_sym_251 δ) l).trace = (Module.finrank ℂ (aux_sym_9784.E δ l) : ℂ) := by
  have hp : LinearMap.IsProj (aux_sym_9784.E δ l) (Matrix.toLin' (aux_sym_9784.aux_decl_188 (aux_sym_9784.aux_sym_7769 δ) (aux_sym_9784.aux_sym_251 δ) l)) :=
    ⟨fun y => by rw [Matrix.toLin'_apply]; exact aux_sym_9784.aux_sym_2526 δ hsep hl y,
     fun v aux_sym_6589 => by rw [Matrix.toLin'_apply]; exact aux_sym_9784.eq_of_complex_lem_985 δ hl aux_sym_6589⟩
  rw [← Matrix.trace_toLin'_eq, hp.trace]

theorem aux_sym_9784.finrank_complex_eq_lem_12 (hsep : (minpoly ℚ δ).Separable) (hn : 0 < n) :
    ∑ l ∈ aux_sym_9784.aux_sym_251 δ, Module.finrank ℂ (aux_sym_9784.E δ l) = n := by
  have h := congrArg Matrix.trace (aux_sym_9784.sum_eq_of_complex_finset_lem_5 (aux_sym_9784.aux_sym_7769 δ) (aux_sym_9784.aux_lem_22048 δ hsep hn))
  rw [Matrix.trace_sum, Matrix.trace_one, Fintype.card_fin] at h
  rw [Finset.sum_congr rfl fun l hl => aux_sym_9784.trace_finrank_eq_lem δ hsep hl] at h
  exact_mod_cast h

end Delta

section AuxStruct232
variable {n : ℕ}

def aux_sym_9784.aux_decl_38 (x : Fin n → ℚ) : Fin n → ℂ := fun i => ((x i : ℝ) : ℂ)

theorem aux_sym_9784.complex_eq_lem_196 (x : Fin n → ℚ) (i : Fin n) : aux_sym_9784.aux_decl_38 x i = (x i : ℂ) := by
  simp [aux_sym_9784.aux_decl_38]

theorem aux_sym_9784.complex_eq_lem_3 (q : ℚ) (z : ℂ) : (q : ℂ) * z = q • z := by
  rw [Rat.smul_def]

theorem aux_sym_9784.eq_zero_of_matrix_lem_35 {ι : Type} [Fintype ι] (M : Matrix ι (Fin n) ℚ) (v : Fin n → ℂ) (h : M.map (Rat.cast : ℚ → ℂ) *ᵥ v = 0) :
    v ∈ Submodule.span ℂ (aux_sym_9784.aux_decl_38 '' {a | M *ᵥ a = 0}) := by
  classical
  let b := Module.Free.chooseBasis ℚ ℂ
  let F := Finset.univ.biUnion fun i => (b.repr (v i)).support
  let w : _ → Fin n → ℚ := fun k i => b.repr (v i) k
  have hw : ∀ k, M *ᵥ w k = 0 := by
    intro k; funext q
    have := congrArg (fun u => b.repr (u q) k) h
    simp only [Pi.zero_apply, map_zero, Finsupp.coe_zero, Matrix.mulVec, dotProduct, Matrix.map_apply,
      aux_sym_9784.complex_eq_lem_3, map_sum, map_smul, Finsupp.coe_finset_sum, Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply,
      smul_eq_mul] at this
    exact this
  have aux_sym_6589 : v = ∑ k ∈ F, b k • aux_sym_9784.aux_decl_38 (w k) := by
    funext i
    have e := b.linearCombination_repr (v i)
    rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset (b.repr (v i)) (s := F)
      (fun k hk => Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hk⟩) _ (fun k _ => zero_smul ℚ (b k))] at e
    rw [Finset.sum_apply]
    conv_lhs => rw [← e]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, aux_sym_9784.complex_eq_lem_196, mul_comm, aux_sym_9784.complex_eq_lem_3]
  rw [aux_sym_6589]
  exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨w k, hw k, rfl⟩)

theorem aux_sym_9784.lin_indep_complex_lem_2 {r : ℕ} (u : Fin r → Fin n → ℚ) (hu : LinearIndependent ℚ u) :
    LinearIndependent ℂ fun k => aux_sym_9784.aux_decl_38 (u k) := by
  rw [Fintype.linearIndependent_iff] at hu ⊢
  intro g hg k
  rw [← Module.forall_dual_apply_eq_zero_iff ℚ (g k)]
  intro φ
  refine hu (fun k => φ (g k)) ?_ k
  funext i
  have := congrArg (fun u => φ (u i)) hg
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, aux_sym_9784.complex_eq_lem_196, Pi.zero_apply, map_zero, map_sum] at this
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  rw [← this]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm (g k), aux_sym_9784.complex_eq_lem_3, map_smul, smul_eq_mul, mul_comm]

theorem aux_sym_9784.finrank_submodule_le_lem_10 (W : Submodule ℚ (Fin n → ℚ)) :
    Module.finrank ℚ W ≤ Module.finrank ℂ (Submodule.span ℂ (aux_sym_9784.aux_decl_38 '' (W : Set (Fin n → ℚ)))) := by
  let aux_sym_2422 := Module.finBasis ℚ W
  have hli := aux_sym_9784.lin_indep_complex_lem_2 (fun k => (aux_sym_2422 k : Fin n → ℚ)) (aux_sym_2422.linearIndependent.map' W.subtype W.ker_subtype)
  have h1 := finrank_span_eq_card hli
  rw [Fintype.card_fin] at h1
  rw [← h1]
  apply Submodule.finrank_mono
  apply Submodule.span_mono
  rintro _ ⟨k, rfl⟩
  exact ⟨_, (aux_sym_2422 k).2, rfl⟩

end AuxStruct232

section Setup
open Polynomial
variable {n : ℕ} (L : MatrixSumStruct n) (δ : aux_sym_5046 n ℚ) (𝔱 : Submodule ℚ (Fin n → ℚ))

structure aux_sym_9784.AuxStruct23 : Prop where
  hk : (aux_sym_9261 L ℚ).det ≠ 0
  hδ : ∀ x, δ * ad L ℚ x = ad L ℚ (δ *ᵥ x) * δ
  aux_sym_6395 : δ.det ≠ 0
  ht : ∀ a, a ∈ 𝔱 ↔ δ *ᵥ a = a
  hc : (⨅ x ∈ 𝔱, LinearMap.ker (ad L ℚ x).mulVecLin) = 𝔱
  hsep : (minpoly ℚ δ).Separable
  hreg : n ≤ (minpoly ℚ δ).natDegree - 1 + Module.finrank ℚ 𝔱
  hn : 0 < n

variable {L δ 𝔱}

def aux_sym_9784.T (𝔱 : Submodule ℚ (Fin n → ℚ)) : Submodule ℂ (Fin n → ℂ) := Submodule.span ℂ (aux_sym_9784.aux_decl_38 '' (𝔱 : Set (Fin n → ℚ)))

theorem aux_sym_9784.aux_eq_lem_15646 (x : Fin n → ℚ) : aux_sym_9784.aux_decl_38 x = fun i => (x i : ℂ) := funext fun i => aux_sym_9784.complex_eq_lem_196 x i

theorem aux_sym_9784.complex_eq_lem_641 (x : Fin n → ℚ) : ad L ℂ (aux_sym_9784.aux_decl_38 x) = (ad L ℚ x).map (Rat.cast : ℚ → ℂ) := by
  ext i j
  simp [ad, aux_sym_9784.complex_eq_lem_196, Matrix.sum_apply]

theorem aux_sym_9784.aux_eq_lem_11105 (x : Fin n → ℚ) : aux_sym_9784.aux_sym_7769 δ *ᵥ aux_sym_9784.aux_decl_38 x = aux_sym_9784.aux_decl_38 (δ *ᵥ x) := by
  rw [aux_sym_9784.aux_eq_lem_15646, aux_sym_9784.aux_eq_lem_15646]
  funext i
  have h := (Rat.castHom ℂ).map_mulVec δ x i
  simpa [aux_sym_9784.aux_sym_7769, Function.comp_def] using h.symm

theorem aux_sym_9784.complex_eq_lem_565 (hs : aux_sym_9784.AuxStruct23 L δ 𝔱) (v : Fin n → ℂ) : aux_sym_9784.aux_sym_7769 δ * ad L ℂ v = ad L ℂ (aux_sym_9784.aux_sym_7769 δ *ᵥ v) * aux_sym_9784.aux_sym_7769 δ := by
  let f : (Fin n → ℂ) →ₗ[ℂ] aux_sym_5046 n ℂ := (LinearMap.mulLeft ℂ (aux_sym_9784.aux_sym_7769 δ)).comp (aux_sym_5248 L ℂ)
  let g : (Fin n → ℂ) →ₗ[ℂ] aux_sym_5046 n ℂ := (LinearMap.mulRight ℂ (aux_sym_9784.aux_sym_7769 δ)).comp ((aux_sym_5248 L ℂ).comp (Matrix.toLin' (aux_sym_9784.aux_sym_7769 δ)))
  have hfg : f = g := by
    apply (Pi.basisFun ℂ (Fin n)).ext
    intro i
    have e : (Pi.basisFun ℂ (Fin n)) i = aux_sym_9784.aux_decl_38 (Pi.single i 1) := by
      funext j; simp only [Pi.basisFun_apply, aux_sym_9784.complex_eq_lem_196, Pi.single_apply]; split_ifs <;> simp
    simp only [f, g, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, Matrix.toLin'_apply,
      e, ← aux_eq_lem_15803, aux_sym_9784.aux_eq_lem_11105, aux_sym_9784.complex_eq_lem_641]
    have h := congrArg (fun M : aux_sym_5046 n ℚ => M.map (Rat.castHom ℂ)) (hs.hδ (Pi.single i 1))
    rw [Matrix.map_mul, Matrix.map_mul] at h
    simp only [Rat.coe_castHom] at h
    exact h
  have := LinearMap.congr_fun hfg v
  simpa [f, g, ← aux_eq_lem_15803] using this

theorem aux_sym_9784.complex_mem_lem_44 (hs : aux_sym_9784.AuxStruct23 L δ 𝔱) {a b : ℂ} {u w : Fin n → ℂ} (hu : u ∈ aux_sym_9784.E δ a) (hw : w ∈ aux_sym_9784.E δ b) :
    ad L ℂ u *ᵥ w ∈ aux_sym_9784.E δ (a * b) := by
  rw [aux_sym_9784.aux_iff_lem_468] at *
  rw [mulVec_mulVec, aux_sym_9784.complex_eq_lem_565 hs, ← mulVec_mulVec, hw, hu, aux_sym_8511, mulVec_smul, smul_mulVec, smul_smul, mul_comm]

theorem aux_sym_9784.aux_sym_10381 (hs : aux_sym_9784.AuxStruct23 L δ 𝔱) : aux_sym_9784.T 𝔱 ≤ aux_sym_9784.E δ 1 := by
  rw [aux_sym_9784.T, Submodule.span_le]
  rintro _ ⟨a, ha, rfl⟩
  rw [SetLike.mem_coe, aux_sym_9784.aux_iff_lem_468, aux_sym_9784.aux_eq_lem_11105, (hs.ht a).1 ha, one_smul]

theorem aux_sym_9784.aux_sym_5133 (hs : aux_sym_9784.AuxStruct23 L δ 𝔱) : aux_sym_9784.E δ 1 ≤ aux_sym_9784.T 𝔱 := by
  intro v aux_sym_6589
  rw [aux_sym_9784.aux_iff_lem_468, one_smul] at aux_sym_6589
  have h : (δ - 1).map (Rat.cast : ℚ → ℂ) *ᵥ v = 0 := by
    have e : (δ - 1).map (Rat.cast : ℚ → ℂ) = aux_sym_9784.aux_sym_7769 δ - 1 := by
      ext i j; simp [aux_sym_9784.aux_sym_7769, Matrix.one_apply]; split_ifs <;> simp
    rw [e, sub_mulVec, aux_sym_6589, one_mulVec, sub_self]
  have := aux_sym_9784.eq_zero_of_matrix_lem_35 (δ - 1) v h
  have e2 : {a | (δ - 1) *ᵥ a = 0} = (𝔱 : Set (Fin n → ℚ)) := by
    ext a; simp [sub_mulVec, sub_eq_zero, hs.ht a]
  rwa [e2] at this

theorem aux_sym_9784.aux_eq_lem_9131 (hs : aux_sym_9784.AuxStruct23 L δ 𝔱) : aux_sym_9784.E δ 1 = aux_sym_9784.T 𝔱 := le_antisymm (aux_sym_9784.aux_sym_5133 hs) (aux_sym_9784.aux_sym_10381 hs)

theorem aux_sym_9784.aux_mem_lem_677 (hs : aux_sym_9784.AuxStruct23 L δ 𝔱) {μ : ℂ} {v : Fin n → ℂ} (aux_sym_6589 : v ≠ 0) (h : aux_sym_9784.aux_sym_7769 δ *ᵥ v = μ • v) :
    μ ∈ aux_sym_9784.aux_sym_251 δ := by
  have e := aux_sym_9784.aeval_eval_eq_of_poly_lem_25 (aux_sym_9784.aux_sym_7769 δ) (Lagrange.nodal (aux_sym_9784.aux_sym_251 δ) id) h
  rw [aux_sym_9784.aeval_eq_zero_lem_7 δ hs.hsep, zero_mulVec, eq_comm, smul_eq_zero] at e
  rcases e with e | e
  · rw [Lagrange.eval_nodal, Finset.prod_eq_zero_iff] at e
    obtain ⟨l, hl, e⟩ := e
    rw [id, sub_eq_zero] at e
    rwa [e]
  · exact absurd e aux_sym_6589

theorem aux_sym_9784.aux_lem_4187 (hs : aux_sym_9784.AuxStruct23 L δ 𝔱) : 𝔱 ≠ ⊥ := by
  intro h0
  have h1 := hs.hc
  rw [h0] at h1
  have : (⨅ x ∈ (⊥ : Submodule ℚ (Fin n → ℚ)), LinearMap.ker (ad L ℚ x).mulVecLin) = ⊤ := by
    apply eq_top_iff.2
    intro y _
    simp only [Submodule.mem_iInf, Submodule.mem_bot, LinearMap.mem_ker]
    rintro x rfl
    simp [aux_eq_zero_lem_1359]
  have e := h1.symm.trans this
  have hn := hs.hn
  have : (Pi.single ⟨0, hn⟩ 1 : Fin n → ℚ) ∈ (⊥ : Submodule ℚ (Fin n → ℚ)) := by rw [e]; trivial
  rw [Submodule.mem_bot] at this
  have := congrFun this ⟨0, hn⟩
  simp at this

theorem aux_sym_9784.aux_lem_523 (hs : aux_sym_9784.AuxStruct23 L δ 𝔱) : (1 : ℂ) ∈ aux_sym_9784.aux_sym_251 δ := by
  obtain ⟨a, ha, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (aux_sym_9784.aux_lem_4187 hs)
  refine aux_sym_9784.aux_mem_lem_677 hs (v := aux_sym_9784.aux_decl_38 a) ?_ ?_
  · intro h0; apply ha0; funext i
    have := congrFun h0 i
    rw [aux_sym_9784.complex_eq_lem_196] at this
    simpa using this
  · rw [aux_sym_9784.aux_eq_lem_11105, (hs.ht a).1 ha, one_smul]

theorem aux_sym_9784.finrank_le_lem_56 (hs : aux_sym_9784.AuxStruct23 L δ 𝔱) {l : ℂ} (hl : l ∈ aux_sym_9784.aux_sym_251 δ) : 1 ≤ Module.finrank ℂ (aux_sym_9784.E δ l) := by
  obtain ⟨v, aux_sym_6589, h⟩ := aux_sym_9784.aux_ne_zero_lem_742 δ hl
  rw [Nat.one_le_iff_ne_zero, Ne, Submodule.finrank_eq_zero]
  intro h0
  apply aux_sym_6589
  have : v ∈ aux_sym_9784.E δ l := (aux_sym_9784.aux_iff_lem_468 δ).2 h
  rwa [h0, Submodule.mem_bot] at this

theorem aux_sym_9784.finrank_complex_eq_lem_17 (hs : aux_sym_9784.AuxStruct23 L δ 𝔱) {l : ℂ} (hl : l ∈ aux_sym_9784.aux_sym_251 δ) (h1 : l ≠ 1) :
    Module.finrank ℂ (aux_sym_9784.E δ l) = 1 := by
  classical
  have hsum := aux_sym_9784.finrank_complex_eq_lem_12 δ hs.hsep hs.hn
  rw [← Finset.add_sum_erase _ _ (aux_sym_9784.aux_lem_523 hs)] at hsum
  have hr : Module.finrank ℚ 𝔱 ≤ Module.finrank ℂ (aux_sym_9784.E δ 1) := by rw [aux_sym_9784.aux_eq_lem_9131 hs]; exact aux_sym_9784.finrank_submodule_le_lem_10 𝔱
  have hcard := aux_sym_9784.poly_card_eq_lem_6 δ hs.hsep
  have hce : ((aux_sym_9784.aux_sym_251 δ).erase 1).card = (aux_sym_9784.aux_sym_251 δ).card - 1 := Finset.card_erase_of_mem (aux_sym_9784.aux_lem_523 hs)
  have hreg := hs.hreg
  have hle : ∑ μ ∈ (aux_sym_9784.aux_sym_251 δ).erase 1, Module.finrank ℂ (aux_sym_9784.E δ μ) ≤ ((aux_sym_9784.aux_sym_251 δ).erase 1).card := by omega
  by_contra aux_sym_8036
  have hlt : ((aux_sym_9784.aux_sym_251 δ).erase 1).card < ∑ μ ∈ (aux_sym_9784.aux_sym_251 δ).erase 1, Module.finrank ℂ (aux_sym_9784.E δ μ) := by
    rw [Finset.card_eq_sum_ones]
    refine Finset.sum_lt_sum (fun μ hμ => aux_sym_9784.finrank_le_lem_56 hs (Finset.mem_of_mem_erase hμ)) ⟨l, Finset.mem_erase.2 ⟨h1, hl⟩, ?_⟩
    have := aux_sym_9784.finrank_le_lem_56 hs hl
    omega
  omega

end Setup

section auxDef_12235
open Polynomial
variable {n : ℕ} {L : MatrixSumStruct n} {δ : aux_sym_5046 n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}

theorem aux_sym_9784.ne_zero_of_complex_lem_44 {l : ℂ} (hl : l ∈ aux_sym_9784.aux_sym_251 δ) : aux_sym_9784.aux_decl_188 (aux_sym_9784.aux_sym_7769 δ) (aux_sym_9784.aux_sym_251 δ) l ≠ 0 := by
  obtain ⟨v, aux_sym_6589, h⟩ := aux_sym_9784.aux_ne_zero_lem_742 δ hl
  intro h0; apply aux_sym_6589
  rw [← aux_sym_9784.eq_of_complex_lem_985 δ hl ((aux_sym_9784.aux_iff_lem_468 δ).2 h), h0, zero_mulVec]

def aux_sym_9784.aux_sym_5578 (δ : aux_sym_5046 n ℚ) (l : ℂ) : Fin n → ℂ :=
  if h : ∃ j, aux_sym_9784.aux_decl_188 (aux_sym_9784.aux_sym_7769 δ) (aux_sym_9784.aux_sym_251 δ) l *ᵥ Pi.single j 1 ≠ 0 then aux_sym_9784.aux_decl_188 (aux_sym_9784.aux_sym_7769 δ) (aux_sym_9784.aux_sym_251 δ) l *ᵥ Pi.single h.choose 1
  else 0

theorem aux_sym_9784.aux_lem_30004 {l : ℂ} (hl : l ∈ aux_sym_9784.aux_sym_251 δ) : aux_sym_9784.aux_sym_5578 δ l ≠ 0 := by
  have h : ∃ j, aux_sym_9784.aux_decl_188 (aux_sym_9784.aux_sym_7769 δ) (aux_sym_9784.aux_sym_251 δ) l *ᵥ Pi.single j 1 ≠ 0 := by
    by_contra hc
    push Not at hc
    apply aux_sym_9784.ne_zero_of_complex_lem_44 hl
    ext i j
    have := congrFun (hc j) i
    simpa [Matrix.mulVec_single_one] using this
  rw [aux_sym_9784.aux_sym_5578, dif_pos h]
  exact h.choose_spec

theorem aux_sym_9784.aux_lem_9168 (hsep : (minpoly ℚ δ).Separable) {l : ℂ} (hl : l ∈ aux_sym_9784.aux_sym_251 δ) : aux_sym_9784.aux_sym_5578 δ l ∈ aux_sym_9784.E δ l := by
  rw [aux_sym_9784.aux_sym_5578]
  split_ifs with h
  · exact aux_sym_9784.aux_sym_2526 δ hsep hl _
  · exact (aux_sym_9784.E δ l).zero_mem

theorem aux_sym_9784.complex_eq_lem_494 (hs : aux_sym_9784.AuxStruct23 L δ 𝔱) {l : ℂ} (hl : l ∈ aux_sym_9784.aux_sym_251 δ) (h1 : l ≠ 1) {w : Fin n → ℂ} (hw : w ∈ aux_sym_9784.E δ l) :
    ∃ c : ℂ, w = c • aux_sym_9784.aux_sym_5578 δ l := by
  have hz : (⟨_, aux_sym_9784.aux_lem_9168 hs.hsep hl⟩ : aux_sym_9784.E δ l) ≠ 0 := fun h0 => aux_sym_9784.aux_lem_30004 hl (congrArg Subtype.val h0)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hz).1 (aux_sym_9784.finrank_complex_eq_lem_17 hs hl h1) ⟨w, hw⟩
  exact ⟨c, (congrArg Subtype.val hc).symm⟩

def aux_sym_9784.aux_decl_274 (L : MatrixSumStruct n) (δ : aux_sym_5046 n ℚ) (l : ℂ) : (Fin n → ℂ) →ₗ[ℂ] ℂ :=
  if h : ∃ k, aux_sym_9784.aux_sym_5578 δ l k ≠ 0 then
    { toFun := fun y => (ad L ℂ y *ᵥ aux_sym_9784.aux_sym_5578 δ l) h.choose / aux_sym_9784.aux_sym_5578 δ l h.choose
      map_add' := fun y y' => by simp only [aux_sym_5935, add_mulVec, Pi.add_apply, add_div]
      map_smul' := fun c y => by simp only [aux_sym_8511, smul_mulVec, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_div_assoc] }
  else 0

theorem aux_sym_9784.aux_lem_31898 {l c : ℂ} (hl : l ∈ aux_sym_9784.aux_sym_251 δ) {y : Fin n → ℂ} (h : ad L ℂ y *ᵥ aux_sym_9784.aux_sym_5578 δ l = c • aux_sym_9784.aux_sym_5578 δ l) :
    aux_sym_9784.aux_decl_274 L δ l y = c := by
  have h0 : ∃ k, aux_sym_9784.aux_sym_5578 δ l k ≠ 0 := by
    by_contra hc; push Not at hc; exact aux_sym_9784.aux_lem_30004 hl (funext hc)
  rw [aux_sym_9784.aux_decl_274, dif_pos h0]
  show (ad L ℂ y *ᵥ aux_sym_9784.aux_sym_5578 δ l) h0.choose / aux_sym_9784.aux_sym_5578 δ l h0.choose = c
  rw [h, Pi.smul_apply, smul_eq_mul, mul_div_assoc, div_self h0.choose_spec, mul_one]

theorem aux_sym_9784.of_complex_lem_387 (hs : aux_sym_9784.AuxStruct23 L δ 𝔱) {l : ℂ} (hl : l ∈ aux_sym_9784.aux_sym_251 δ) (h1 : l ≠ 1) {s : Fin n → ℂ} (hs' : s ∈ aux_sym_9784.T 𝔱) :
    ad L ℂ s *ᵥ aux_sym_9784.aux_sym_5578 δ l = aux_sym_9784.aux_decl_274 L δ l s • aux_sym_9784.aux_sym_5578 δ l := by
  have hm : ad L ℂ s *ᵥ aux_sym_9784.aux_sym_5578 δ l ∈ aux_sym_9784.E δ l := by
    have := aux_sym_9784.complex_mem_lem_44 hs (a := 1) (b := l) (by rw [aux_sym_9784.aux_eq_lem_9131 hs]; exact hs') (aux_sym_9784.aux_lem_9168 hs.hsep hl)
    rwa [one_mul] at this
  obtain ⟨c, hc⟩ := aux_sym_9784.complex_eq_lem_494 hs hl h1 hm
  rw [aux_sym_9784.aux_lem_31898 hl hc, hc]

theorem aux_sym_9784.aux_sym_1303 (hs : aux_sym_9784.AuxStruct23 L δ 𝔱) {s s' : Fin n → ℂ} (h : s ∈ aux_sym_9784.T 𝔱) (h' : s' ∈ aux_sym_9784.T 𝔱) : ad L ℂ s *ᵥ s' = 0 := by
  have base : ∀ a ∈ 𝔱, ∀ b ∈ 𝔱, ad L ℚ a *ᵥ b = 0 := by
    intro a ha b hb
    have : b ∈ (⨅ x ∈ 𝔱, LinearMap.ker (ad L ℚ x).mulVecLin) := by rw [hs.hc]; exact hb
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply] at this
    exact this a ha
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    induction h' using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨b, hb, rfl⟩ := hy
      rw [aux_sym_9784.complex_eq_lem_641, aux_sym_9784.aux_eq_lem_15646]
      funext i
      have := (Rat.castHom ℂ).map_mulVec (ad L ℚ a) b i
      rw [base a ha b hb] at this
      simpa [Function.comp_def] using this.symm
    | zero => exact mulVec_zero _
    | add y y' _ _ hy hy' => rw [mulVec_add, hy, hy', add_zero]
    | smul c y _ hy => rw [mulVec_smul, hy, smul_zero]
  | zero => rw [aux_eq_zero_lem_1359, zero_mulVec]
  | add x x' _ _ hx hx' => rw [aux_sym_5935, add_mulVec, hx, hx', add_zero]
  | smul c x _ hx => rw [aux_sym_8511, smul_mulVec, hx, smul_zero]

end auxDef_12235

section AuxNs998
open Polynomial
variable {n : ℕ} {L : MatrixSumStruct n} {δ : aux_sym_5046 n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}

theorem aux_sym_9784.aux_sym_5619 (hs : aux_sym_9784.AuxStruct23 L δ 𝔱) (y : Fin n → ℂ) (hy : ∀ s ∈ aux_sym_9784.T 𝔱, ad L ℂ s *ᵥ y = 0) : y ∈ aux_sym_9784.T 𝔱 := by
  classical
  let aux_sym_3823 := Module.finBasis ℚ 𝔱
  let M : Matrix (Fin (Module.finrank ℚ 𝔱) × Fin n) (Fin n) ℚ := Matrix.of fun p j => ad L ℚ (aux_sym_3823 p.1 : Fin n → ℚ) p.2 j
  have h1 : M.map (Rat.cast : ℚ → ℂ) *ᵥ y = 0 := by
    funext p
    have := congrFun (hy (aux_sym_9784.aux_decl_38 (aux_sym_3823 p.1)) (Submodule.subset_span ⟨_, (aux_sym_3823 p.1).2, rfl⟩)) p.2
    rw [aux_sym_9784.complex_eq_lem_641] at this
    simpa [M, Matrix.mulVec, dotProduct, Matrix.map_apply] using this
  have h2 := aux_sym_9784.eq_zero_of_matrix_lem_35 M y h1
  refine Submodule.span_mono ?_ h2
  rintro _ ⟨a, ha, rfl⟩
  refine ⟨a, ?_, rfl⟩
  have hk : ∀ k, ad L ℚ (aux_sym_3823 k : Fin n → ℚ) *ᵥ a = 0 := by
    intro k; funext i
    have := congrFun (show M *ᵥ a = 0 from ha) (k, i)
    simpa [M, Matrix.mulVec, dotProduct] using this
  show a ∈ 𝔱
  rw [← hs.hc]
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply]
  intro x hx
  have e : x = ∑ k, (aux_sym_3823.repr ⟨x, hx⟩ k) • (aux_sym_3823 k : Fin n → ℚ) := by
    have := congrArg Subtype.val (aux_sym_3823.sum_repr ⟨x, hx⟩)
    rw [Submodule.coe_sum] at this
    simp only [Submodule.coe_smul] at this
    exact this.symm
  rw [e, sum_eq_of_finset_lem_161, sum_mulVec]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [aux_sym_8511, smul_mulVec, hk, smul_zero]

def aux_sym_9784.AuxNs238 (δ : aux_sym_5046 n ℚ) : Finset ℂ := (aux_sym_9784.aux_sym_251 δ).erase 1
def aux_sym_9784.lam (δ : aux_sym_5046 n ℚ) (i : Fin (aux_sym_9784.AuxNs238 δ).card) : ℂ := ((aux_sym_9784.AuxNs238 δ).equivFin.symm i : ℂ)

theorem aux_sym_9784.mem_of_card_lem_8 (i : Fin (aux_sym_9784.AuxNs238 δ).card) : aux_sym_9784.lam δ i ∈ aux_sym_9784.AuxNs238 δ := ((aux_sym_9784.AuxNs238 δ).equivFin.symm i).2
theorem aux_sym_9784.mem_of_card_lem (i : Fin (aux_sym_9784.AuxNs238 δ).card) : aux_sym_9784.lam δ i ∈ aux_sym_9784.aux_sym_251 δ := Finset.mem_of_mem_erase (aux_sym_9784.mem_of_card_lem_8 i)
theorem aux_sym_9784.ne_of_card_lem_7 (i : Fin (aux_sym_9784.AuxNs238 δ).card) : aux_sym_9784.lam δ i ≠ 1 := Finset.ne_of_mem_erase (aux_sym_9784.mem_of_card_lem_8 i)
theorem aux_sym_9784.aux_injective_lem_35 : Function.Injective (aux_sym_9784.lam δ) := fun i j h =>
  (aux_sym_9784.AuxNs238 δ).equivFin.symm.injective (Subtype.ext h)
theorem aux_sym_9784.eq_of_complex_lem_783 {l : ℂ} (hl : l ∈ aux_sym_9784.AuxNs238 δ) : ∃ i, aux_sym_9784.lam δ i = l :=
  ⟨(aux_sym_9784.AuxNs238 δ).equivFin ⟨l, hl⟩, by simp [aux_sym_9784.lam]⟩
theorem aux_sym_9784.sum_eq_of_complex_lem_62 {V : Type} [AddCommMonoid V] (f : ℂ → V) : ∑ i, f (aux_sym_9784.lam δ i) = ∑ l ∈ aux_sym_9784.AuxNs238 δ, f l := by
  rw [← Finset.sum_coe_sort (aux_sym_9784.AuxNs238 δ)]
  exact Fintype.sum_equiv (aux_sym_9784.AuxNs238 δ).equivFin.symm _ _ (fun i => rfl)

theorem aux_sym_9784.eq_of_card_lem_20 (hs : aux_sym_9784.AuxStruct23 L δ 𝔱) (i : Fin (aux_sym_9784.AuxNs238 δ).card) :
    aux_sym_9784.aux_sym_7769 δ *ᵥ aux_sym_9784.aux_sym_5578 δ (aux_sym_9784.lam δ i) = aux_sym_9784.lam δ i • aux_sym_9784.aux_sym_5578 δ (aux_sym_9784.lam δ i) :=
  (aux_sym_9784.aux_iff_lem_468 δ).1 (aux_sym_9784.aux_lem_9168 hs.hsep (aux_sym_9784.mem_of_card_lem i))

theorem aux_sym_9784.aux_decl_456 (hs : aux_sym_9784.AuxStruct23 L δ 𝔱) : aux_sym_1271 L (aux_sym_9784.T 𝔱) (aux_sym_9784.AuxNs238 δ).card (fun i => aux_sym_9784.aux_sym_5578 δ (aux_sym_9784.lam δ i))
    (fun i => aux_sym_9784.aux_decl_274 L δ (aux_sym_9784.lam δ i)) where
  aux_sym_1303 s h1 s' h2 := aux_sym_9784.aux_sym_1303 hs h1 h2
  aux_sym_5619 y hy := aux_sym_9784.aux_sym_5619 hs y hy
  aux_sym_7358 s h i := aux_sym_9784.of_complex_lem_387 hs (aux_sym_9784.mem_of_card_lem i) (aux_sym_9784.ne_of_card_lem_7 i) h
  aux_sym_4680 y := by
    have hc : ∀ i, ∃ c : ℂ, aux_sym_9784.aux_decl_188 (aux_sym_9784.aux_sym_7769 δ) (aux_sym_9784.aux_sym_251 δ) (aux_sym_9784.lam δ i) *ᵥ y = c • aux_sym_9784.aux_sym_5578 δ (aux_sym_9784.lam δ i) := fun i =>
      aux_sym_9784.complex_eq_lem_494 hs (aux_sym_9784.mem_of_card_lem i) (aux_sym_9784.ne_of_card_lem_7 i) (aux_sym_9784.aux_sym_2526 δ hs.hsep (aux_sym_9784.mem_of_card_lem i) y)
    choose c hc using hc
    refine ⟨c, ?_⟩
    have h1 : y = aux_sym_9784.aux_decl_188 (aux_sym_9784.aux_sym_7769 δ) (aux_sym_9784.aux_sym_251 δ) 1 *ᵥ y + ∑ l ∈ aux_sym_9784.AuxNs238 δ, aux_sym_9784.aux_decl_188 (aux_sym_9784.aux_sym_7769 δ) (aux_sym_9784.aux_sym_251 δ) l *ᵥ y := by
      have := congrArg (· *ᵥ y) (aux_sym_9784.sum_eq_of_complex_finset_lem_5 (aux_sym_9784.aux_sym_7769 δ) (aux_sym_9784.aux_lem_22048 δ hs.hsep hs.hn))
      simp only [one_mulVec, sum_mulVec] at this
      rw [← Finset.add_sum_erase _ _ (aux_sym_9784.aux_lem_523 hs)] at this
      exact this.symm
    have h2 : ∑ i, c i • aux_sym_9784.aux_sym_5578 δ (aux_sym_9784.lam δ i) = ∑ l ∈ aux_sym_9784.AuxNs238 δ, aux_sym_9784.aux_decl_188 (aux_sym_9784.aux_sym_7769 δ) (aux_sym_9784.aux_sym_251 δ) l *ᵥ y := by
      rw [← aux_sym_9784.sum_eq_of_complex_lem_62]
      exact Finset.sum_congr rfl fun i _ => (hc i).symm
    rw [h2, sub_eq_iff_eq_add.2 h1, ← aux_sym_9784.aux_eq_lem_9131 hs]
    exact aux_sym_9784.aux_sym_2526 δ hs.hsep (aux_sym_9784.aux_lem_523 hs) y
  ind c hc := by
    funext j
    have e1 : aux_sym_9784.aux_decl_188 (aux_sym_9784.aux_sym_7769 δ) (aux_sym_9784.aux_sym_251 δ) (aux_sym_9784.lam δ j) *ᵥ ∑ i, c i • aux_sym_9784.aux_sym_5578 δ (aux_sym_9784.lam δ i) = c j • aux_sym_9784.aux_sym_5578 δ (aux_sym_9784.lam δ j) := by
      rw [mulVec_sum, Finset.sum_eq_single j]
      · rw [mulVec_smul, aux_sym_9784.aux_eq_lem_4524 _ (aux_sym_9784.mem_of_card_lem j) (aux_sym_9784.mem_of_card_lem j) (aux_sym_9784.eq_of_card_lem_20 hs j), if_pos rfl]
      · intro i _ hij
        rw [mulVec_smul, aux_sym_9784.aux_eq_lem_4524 _ (aux_sym_9784.mem_of_card_lem j) (aux_sym_9784.mem_of_card_lem i) (aux_sym_9784.eq_of_card_lem_20 hs i),
          if_neg (aux_sym_9784.aux_injective_lem_35.ne hij), smul_zero]
      · simp
    have e2 := aux_sym_9784.eq_zero_of_complex_lem_120 δ (aux_sym_9784.mem_of_card_lem j) (aux_sym_9784.aux_lem_523 hs) (Ne.symm (aux_sym_9784.ne_of_card_lem_7 j))
      (by rw [aux_sym_9784.aux_eq_lem_9131 hs]; exact hc)
    rw [e1, smul_eq_zero] at e2
    exact e2.resolve_right (aux_sym_9784.aux_lem_30004 (aux_sym_9784.mem_of_card_lem j))

end AuxNs998

section Pos
open Complex
variable {n : ℕ} {L : MatrixSumStruct n} {δ : aux_sym_5046 n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}

theorem aux_sym_9784.eq_of_complex_lem_835 (B : aux_sym_5046 n ℝ) (z : Fin n → ℂ) :
    (star z ⬝ᵥ B.map ofReal *ᵥ z).re = (fun i => (z i).re) ⬝ᵥ B *ᵥ (fun i => (z i).re) +
      (fun i => (z i).im) ⬝ᵥ B *ᵥ (fun i => (z i).im) := by
  simp only [dotProduct, mulVec, Finset.mul_sum, Complex.re_sum, ← Finset.sum_add_distrib, Matrix.map_apply,
    Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [Complex.mul_re, Complex.mul_im]

theorem aux_sym_9784.aux_lt_lem_1298 (B : aux_sym_5046 n ℝ) (hB : B.PosDef) {z : Fin n → ℂ} (hz : z ≠ 0) : 0 < (star z ⬝ᵥ B.map ofReal *ᵥ z).re := by
  rw [aux_sym_9784.eq_of_complex_lem_835]
  have key : ∀ u : Fin n → ℝ, 0 ≤ u ⬝ᵥ B *ᵥ u ∧ (u ≠ 0 → 0 < u ⬝ᵥ B *ᵥ u) := by
    intro u
    have hp : u ≠ 0 → 0 < u ⬝ᵥ B *ᵥ u := fun hu => by simpa using hB.dotProduct_mulVec_pos hu
    refine ⟨?_, hp⟩
    by_cases hu : u = 0
    · simp [hu]
    · exact (hp hu).le
  by_cases hu : (fun i => (z i).re) = 0
  · have aux_sym_6589 : (fun i => (z i).im) ≠ 0 := by
      intro aux_sym_6589; apply hz; funext i
      have h1 := congrFun hu i; have h2 := congrFun aux_sym_6589 i
      exact Complex.ext h1 h2
    linarith [(key (fun i => (z i).re)).1, (key _).2 aux_sym_6589]
  · linarith [(key _).2 hu, (key (fun i => (z i).im)).1]

theorem aux_sym_9784.aux_lem_548 (hs : aux_sym_9784.AuxStruct23 L δ 𝔱) (x : Fin n → ℝ) (hx : x ∈ aux_sym_8060 L) (hfix : aux_sym_9784.aux_sym_7769 δ *ᵥ aux_sym_135 x = aux_sym_135 x)
    {l : ℂ} {z : Fin n → ℂ} (hz : z ≠ 0) (h : aux_sym_9784.aux_sym_7769 δ *ᵥ z = l • z) : ‖l‖ = 1 := by
  set B : aux_sym_5046 n ℝ := -(aux_sym_9261 L ℝ * (1 + (2 : ℝ) • ad L ℝ x ^ 2))
  set Δ := aux_sym_9784.aux_sym_7769 δ
  set A := ad L ℂ (aux_sym_135 x)
  have hBc : B.map ofReal = -(aux_sym_9261 L ℂ * (1 + (2 : ℂ) • A ^ 2)) := by
    have e : B.map ofReal = (Complex.ofRealHom).mapMatrix B := rfl
    rw [e, two_smul]
    simp only [B, two_smul, map_neg, map_mul, map_add, map_one, map_pow, RingHom.mapMatrix_apply]
    rw [complex_eq_lem_278, show A = (ad L ℝ x).map ofReal from complex_eq_lem_106 x]
    rfl
  have aux_sym_6395 : Δ.det ≠ 0 := by
    have : Δ.det = ((δ.det : ℚ) : ℂ) := by
      rw [show Δ = (Rat.castHom ℂ).mapMatrix δ from rfl, ← RingHom.map_det]; rfl
    rw [this]; exact_mod_cast hs.aux_sym_6395
  have hinv : Δ * Δ⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 aux_sym_6395)
  have hk : Δᵀ * aux_sym_9261 L ℂ * Δ = aux_sym_9261 L ℂ := aux_sym_10576.aux_sym_9261 (fun v => aux_sym_9784.complex_eq_lem_565 hs v) hinv
  have hA : Δ * A = A * Δ := by rw [aux_sym_9784.complex_eq_lem_565 hs, hfix]
  have hA2 : Δ * (1 + (2 : ℂ) • A ^ 2) = (1 + (2 : ℂ) • A ^ 2) * Δ := by
    rw [mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, pow_two, ← mul_assoc, hA,
      mul_assoc, hA, ← mul_assoc]
  have h_step_52112 : Δᵀ * B.map ofReal * Δ = B.map ofReal := by
    rw [hBc, Matrix.mul_neg, Matrix.neg_mul]
    simp only [mul_assoc]
    rw [← hA2]
    simp only [← mul_assoc]
    rw [hk]
  set Q : (Fin n → ℂ) → ℂ := fun w => star w ⬝ᵥ B.map ofReal *ᵥ w
  have h_step_14244 : ∀ w, star (Δ *ᵥ w) = Δ *ᵥ star w := by
    intro w; funext i
    simp [Δ, aux_sym_9784.aux_sym_7769, mulVec, dotProduct, Matrix.map_apply]
  have hQ : Q (Δ *ᵥ z) = Q z := by
    simp only [Q]
    rw [h_step_14244, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, h_step_52112]
  have hQl : Q (Δ *ᵥ z) = (starRingEnd ℂ l * l) * Q z := by
    simp only [Q]
    rw [h, star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul]
    simp only [smul_eq_mul]
    rw [← mul_assoc]
    rfl
  have hpos := aux_sym_9784.aux_lt_lem_1298 B hx.2 hz
  have h_step_17208 : Q z ≠ 0 := fun h0 => by simp only [Q] at h0; rw [h0, Complex.zero_re] at hpos; exact lt_irrefl _ hpos
  have e : starRingEnd ℂ l * l = 1 := by
    have := hQ.symm.trans hQl
    have := mul_right_cancel₀ h_step_17208 (this.symm.trans (one_mul (Q z)).symm)
    exact this
  have e2 : Complex.normSq l = 1 := by
    have := congrArg Complex.re e
    rw [mul_comm, Complex.mul_conj] at this
    exact_mod_cast this
  rw [← Real.sqrt_one, ← e2, Complex.norm_def]

end Pos



section Pair
open aux_sym_6671
variable {n : ℕ} {L : MatrixSumStruct n} {δ : aux_sym_5046 n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}

theorem aux_sym_9784.mem_of_ring_hom_lem_34 (σ : ℂ →+* ℂ) {l : ℂ} (hl : l ∈ aux_sym_9784.aux_sym_251 δ) : σ l ∈ aux_sym_9784.aux_sym_251 δ := by
  rw [aux_sym_9784.aux_sym_1381] at hl ⊢
  have := Polynomial.aeval_algHom_apply σ.toRatAlgHom l (minpoly ℚ δ)
  rw [hl, map_zero] at this
  exact this

theorem aux_sym_9784.aux_sym_4572 {l : ℂ} (h : ‖l‖ = 1) : l ≠ 0 := by rintro rfl; simp at h

theorem aux_sym_9784.eq_of_complex_norm_lem_9 {l : ℂ} (h : ‖l‖ = 1) : star l = l⁻¹ := by
  refine (inv_eq_of_mul_eq_one_left ?_).symm
  rw [show star l = (starRingEnd ℂ) l from rfl, Complex.conj_mul', h]; norm_num

structure aux_sym_9784.aux_sym_10496 (L : MatrixSumStruct n) (δ : aux_sym_5046 n ℚ) (𝔱 : Submodule ℚ (Fin n → ℚ)) : Prop where
  hs : aux_sym_9784.AuxStruct23 L δ 𝔱
  aux_sym_7198 : (aux_sym_9261 L ℂ).det ≠ 0
  hu : ∀ l ∈ aux_sym_9784.aux_sym_251 δ, ‖l‖ = 1

theorem aux_sym_9784.mem_of_card_lem_11 (hy : aux_sym_9784.aux_sym_10496 L δ 𝔱) (i : Fin (aux_sym_9784.AuxNs238 δ).card) : star (aux_sym_9784.lam δ i) ∈ aux_sym_9784.AuxNs238 δ := by
  refine Finset.mem_erase.2 ⟨fun h => aux_sym_9784.ne_of_card_lem_7 i ?_, aux_sym_9784.mem_of_ring_hom_lem_34 (starRingEnd ℂ) (aux_sym_9784.mem_of_card_lem i)⟩
  have := congrArg star h; rwa [star_star, star_one] at this

def aux_sym_9784.aux_sym_6568 (δ : aux_sym_5046 n ℚ) (i : Fin (aux_sym_9784.AuxNs238 δ).card) : Fin (aux_sym_9784.AuxNs238 δ).card :=
  if h : star (aux_sym_9784.lam δ i) ∈ aux_sym_9784.AuxNs238 δ then (aux_sym_9784.eq_of_complex_lem_783 h).choose else i

theorem aux_sym_9784.eq_of_card_lem_2 (hy : aux_sym_9784.aux_sym_10496 L δ 𝔱) (i : Fin (aux_sym_9784.AuxNs238 δ).card) : aux_sym_9784.lam δ (aux_sym_9784.aux_sym_6568 δ i) = star (aux_sym_9784.lam δ i) := by
  rw [aux_sym_9784.aux_sym_6568, dif_pos (aux_sym_9784.mem_of_card_lem_11 hy i)]; exact (aux_sym_9784.eq_of_complex_lem_783 (aux_sym_9784.mem_of_card_lem_11 hy i)).choose_spec

theorem aux_sym_9784.eq_of_card_lem_28 (hy : aux_sym_9784.aux_sym_10496 L δ 𝔱) (i : Fin (aux_sym_9784.AuxNs238 δ).card) : aux_sym_9784.aux_sym_6568 δ (aux_sym_9784.aux_sym_6568 δ i) = i :=
  aux_sym_9784.aux_injective_lem_35 (by rw [aux_sym_9784.eq_of_card_lem_2 hy, aux_sym_9784.eq_of_card_lem_2 hy, star_star])

theorem aux_sym_9784.eq_of_card_lem_14 (hy : aux_sym_9784.aux_sym_10496 L δ 𝔱) (i : Fin (aux_sym_9784.AuxNs238 δ).card) : aux_sym_9784.lam δ i * aux_sym_9784.lam δ (aux_sym_9784.aux_sym_6568 δ i) = 1 := by
  have h := hy.hu _ (aux_sym_9784.mem_of_card_lem i)
  rw [aux_sym_9784.eq_of_card_lem_2 hy, aux_sym_9784.eq_of_complex_norm_lem_9 h, mul_inv_cancel₀ (aux_sym_9784.aux_sym_4572 h)]

theorem aux_sym_9784.aux_eq_lem_35 (hy : aux_sym_9784.aux_sym_10496 L δ 𝔱) {i j : Fin (aux_sym_9784.AuxNs238 δ).card} (h : aux_sym_9784.lam δ i * aux_sym_9784.lam δ j = 1) : j = aux_sym_9784.aux_sym_6568 δ i :=
  aux_sym_9784.aux_injective_lem_35 (by rw [aux_sym_9784.eq_of_card_lem_2 hy, aux_sym_9784.eq_of_complex_norm_lem_9 (hy.hu _ (aux_sym_9784.mem_of_card_lem i))]; exact eq_inv_of_mul_eq_one_right h)

theorem aux_sym_9784.complex_eq_lem_515 (hs : aux_sym_9784.AuxStruct23 L δ 𝔱) {a b : ℂ} {u w : Fin n → ℂ} (hu : u ∈ aux_sym_9784.E δ a) (hw : w ∈ aux_sym_9784.E δ b) :
    (a * b) * (u ⬝ᵥ aux_sym_9261 L ℂ *ᵥ w) = u ⬝ᵥ aux_sym_9261 L ℂ *ᵥ w := by
  set Δ := aux_sym_9784.aux_sym_7769 δ
  have aux_sym_6395 : Δ.det ≠ 0 := by
    have : Δ.det = ((δ.det : ℚ) : ℂ) := by
      rw [show Δ = (Rat.castHom ℂ).mapMatrix δ from rfl, ← RingHom.map_det]; rfl
    rw [this]; exact_mod_cast hs.aux_sym_6395
  have hinv : Δ * Δ⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 aux_sym_6395)
  have hk : Δᵀ * aux_sym_9261 L ℂ * Δ = aux_sym_9261 L ℂ := aux_sym_10576.aux_sym_9261 (fun v => aux_sym_9784.complex_eq_lem_565 hs v) hinv
  rw [aux_sym_9784.aux_iff_lem_468] at hu hw
  calc (a * b) * (u ⬝ᵥ aux_sym_9261 L ℂ *ᵥ w) = (Δ *ᵥ u) ⬝ᵥ aux_sym_9261 L ℂ *ᵥ (Δ *ᵥ w) := by
        rw [hu, hw]; simp only [mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
    _ = u ⬝ᵥ (Δᵀ * aux_sym_9261 L ℂ * Δ) *ᵥ w := by
        rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose]
    _ = _ := by rw [hk]

theorem aux_sym_9784.complex_eq_zero_lem_14 (hs : aux_sym_9784.AuxStruct23 L δ 𝔱) {a b : ℂ} {u w : Fin n → ℂ} (hu : u ∈ aux_sym_9784.E δ a) (hw : w ∈ aux_sym_9784.E δ b)
    (h : a * b ≠ 1) : u ⬝ᵥ aux_sym_9261 L ℂ *ᵥ w = 0 := by
  have := aux_sym_9784.complex_eq_lem_515 hs hu hw
  by_contra h0
  exact h (mul_right_cancel₀ h0 (this.trans (one_mul _).symm))

theorem aux_sym_9784.aux_decl_12 (hy : aux_sym_9784.aux_sym_10496 L δ 𝔱) (i : Fin (aux_sym_9784.AuxNs238 δ).card) :
    aux_sym_9784.aux_sym_5578 δ (aux_sym_9784.lam δ i) ⬝ᵥ aux_sym_9261 L ℂ *ᵥ aux_sym_9784.aux_sym_5578 δ (aux_sym_9784.lam δ (aux_sym_9784.aux_sym_6568 δ i)) ≠ 0 := by
  intro h0
  have hd := aux_sym_9784.aux_decl_456 hy.hs
  have aux_sym_3246 : ∀ y, aux_sym_9784.aux_sym_5578 δ (aux_sym_9784.lam δ i) ⬝ᵥ aux_sym_9261 L ℂ *ᵥ y = 0 := by
    intro y
    obtain ⟨c, hc⟩ := hd.aux_sym_4680 y
    have ht : aux_sym_9784.aux_sym_5578 δ (aux_sym_9784.lam δ i) ⬝ᵥ aux_sym_9261 L ℂ *ᵥ (y - ∑ j, c j • aux_sym_9784.aux_sym_5578 δ (aux_sym_9784.lam δ j)) = 0 := by
      apply aux_sym_9784.complex_eq_zero_lem_14 hy.hs (a := aux_sym_9784.lam δ i) (b := 1) (aux_sym_9784.aux_lem_9168 hy.hs.hsep (aux_sym_9784.mem_of_card_lem i))
      · rw [aux_sym_9784.aux_eq_lem_9131 hy.hs]; exact hc
      · rw [mul_one]; exact aux_sym_9784.ne_of_card_lem_7 i
    have hz : ∀ j, aux_sym_9784.aux_sym_5578 δ (aux_sym_9784.lam δ i) ⬝ᵥ aux_sym_9261 L ℂ *ᵥ aux_sym_9784.aux_sym_5578 δ (aux_sym_9784.lam δ j) = 0 := by
      intro j
      by_cases hj : j = aux_sym_9784.aux_sym_6568 δ i
      · subst hj; exact h0
      · exact aux_sym_9784.complex_eq_zero_lem_14 hy.hs (aux_sym_9784.aux_lem_9168 hy.hs.hsep (aux_sym_9784.mem_of_card_lem i)) (aux_sym_9784.aux_lem_9168 hy.hs.hsep (aux_sym_9784.mem_of_card_lem j))
          (fun e => hj (aux_sym_9784.aux_eq_lem_35 hy e))
    have e : y = (y - ∑ j, c j • aux_sym_9784.aux_sym_5578 δ (aux_sym_9784.lam δ j)) + ∑ j, c j • aux_sym_9784.aux_sym_5578 δ (aux_sym_9784.lam δ j) := by abel
    rw [e, mulVec_add, dotProduct_add, ht, zero_add, Matrix.mulVec_sum, dotProduct_sum]
    exact Finset.sum_eq_zero fun j _ => by rw [mulVec_smul, dotProduct_smul, hz, smul_zero]
  have aux_sym_6589 : aux_sym_9784.aux_sym_5578 δ (aux_sym_9784.lam δ i) ᵥ* aux_sym_9261 L ℂ = 0 := by
    funext k; have := aux_sym_3246 (Pi.single k 1); rw [dotProduct_mulVec, dotProduct_single, mul_one] at this; exact this
  exact aux_sym_9784.aux_lem_30004 (aux_sym_9784.mem_of_card_lem i) (Matrix.eq_zero_of_vecMul_eq_zero hy.aux_sym_7198 aux_sym_6589)

theorem aux_sym_9784.aux_sym_191 (hy : aux_sym_9784.aux_sym_10496 L δ 𝔱) (i : Fin (aux_sym_9784.AuxNs238 δ).card) :
    ∀ s ∈ aux_sym_9784.T 𝔱, aux_sym_9784.aux_decl_274 L δ (aux_sym_9784.lam δ (aux_sym_9784.aux_sym_6568 δ i)) s = -aux_sym_9784.aux_decl_274 L δ (aux_sym_9784.lam δ i) s := by
  intro s hs'
  have e := aux_eq_lem_8861 (L := L) s (aux_sym_9784.aux_sym_5578 δ (aux_sym_9784.lam δ i)) (aux_sym_9784.aux_sym_5578 δ (aux_sym_9784.lam δ (aux_sym_9784.aux_sym_6568 δ i)))
  rw [aux_sym_9784.of_complex_lem_387 hy.hs (aux_sym_9784.mem_of_card_lem i) (aux_sym_9784.ne_of_card_lem_7 i) hs', aux_sym_9784.of_complex_lem_387 hy.hs (aux_sym_9784.mem_of_card_lem _) (aux_sym_9784.ne_of_card_lem_7 _) hs',
    mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at e
  have aux_sym_5270 := aux_sym_9784.aux_decl_12 hy i
  have : (aux_sym_9784.aux_decl_274 L δ (aux_sym_9784.lam δ (aux_sym_9784.aux_sym_6568 δ i)) s + aux_sym_9784.aux_decl_274 L δ (aux_sym_9784.lam δ i) s) *
      (aux_sym_9784.aux_sym_5578 δ (aux_sym_9784.lam δ i) ⬝ᵥ aux_sym_9261 L ℂ *ᵥ aux_sym_9784.aux_sym_5578 δ (aux_sym_9784.lam δ (aux_sym_9784.aux_sym_6568 δ i))) = 0 := by linear_combination e
  rcases mul_eq_zero.1 this with h | h
  · linear_combination h
  · exact absurd h aux_sym_5270

end Pair

section AuxNs5669
open aux_sym_6671
variable {n : ℕ} {L : MatrixSumStruct n} {δ : aux_sym_5046 n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}

theorem aux_sym_9784.ne_of_card_lem_6 (hy : aux_sym_9784.aux_sym_10496 L δ 𝔱) (i : Fin (aux_sym_9784.AuxNs238 δ).card) : aux_sym_9784.aux_sym_6568 δ i ≠ i := by
  intro h
  obtain ⟨s, hs', aux_sym_8036⟩ := (aux_sym_9784.aux_decl_456 hy.hs).nz i
  have hne' : aux_sym_9784.aux_decl_274 L δ (aux_sym_9784.lam δ i) s ≠ 0 := aux_sym_8036
  have := aux_sym_9784.aux_sym_191 hy i s hs'
  rw [h] at this
  exact hne' (by linear_combination this / 2)

def aux_sym_9784.aux_sym_65 (L : MatrixSumStruct n) (δ : aux_sym_5046 n ℚ) (i : Fin (aux_sym_9784.AuxNs238 δ).card) : Fin n → ℂ :=
  ad L ℂ (aux_sym_9784.aux_sym_5578 δ (aux_sym_9784.lam δ i)) *ᵥ aux_sym_9784.aux_sym_5578 δ (aux_sym_9784.lam δ (aux_sym_9784.aux_sym_6568 δ i))
def aux_sym_9784.aux_decl_275 (L : MatrixSumStruct n) (δ : aux_sym_5046 n ℚ) (i : Fin (aux_sym_9784.AuxNs238 δ).card) : ℂ := aux_sym_9784.aux_decl_274 L δ (aux_sym_9784.lam δ i) (aux_sym_9784.aux_sym_65 L δ i)

theorem aux_sym_9784.aux_decl_329 (hy : aux_sym_9784.aux_sym_10496 L δ 𝔱) (i : Fin (aux_sym_9784.AuxNs238 δ).card) :
    aux_sym_9784.aux_decl_275 L δ i ≠ 0 ∧ ∀ k, ∃ a : ℤ, 2 * aux_sym_9784.aux_decl_274 L δ (aux_sym_9784.lam δ k) (aux_sym_9784.aux_sym_65 L δ i) = a * aux_sym_9784.aux_decl_275 L δ i ∧ |a| ≤ n :=
  (aux_sym_9784.aux_decl_456 hy.hs).aux_sym_9896 hy.aux_sym_7198 i (aux_sym_9784.aux_sym_6568 δ i) (aux_sym_9784.aux_sym_191 hy i) (aux_sym_9784.aux_decl_12 hy i)

theorem aux_sym_9784.mem_of_card_lem_2 (hy : aux_sym_9784.aux_sym_10496 L δ 𝔱) (i : Fin (aux_sym_9784.AuxNs238 δ).card) : aux_sym_9784.aux_sym_65 L δ i ∈ aux_sym_9784.T 𝔱 := by
  have := aux_sym_9784.complex_mem_lem_44 hy.hs (aux_sym_9784.aux_lem_9168 hy.hs.hsep (aux_sym_9784.mem_of_card_lem i)) (aux_sym_9784.aux_lem_9168 hy.hs.hsep (aux_sym_9784.mem_of_card_lem (aux_sym_9784.aux_sym_6568 δ i)))
  rw [aux_sym_9784.eq_of_card_lem_14 hy, aux_sym_9784.aux_eq_lem_9131 hy.hs] at this; exact this

theorem aux_sym_9784.eq_of_card_lem_7 (hy : aux_sym_9784.aux_sym_10496 L δ 𝔱) (i : Fin (aux_sym_9784.AuxNs238 δ).card) : aux_sym_9784.aux_decl_275 L δ (aux_sym_9784.aux_sym_6568 δ i) = aux_sym_9784.aux_decl_275 L δ i := by
  have e : aux_sym_9784.aux_sym_65 L δ (aux_sym_9784.aux_sym_6568 δ i) = -aux_sym_9784.aux_sym_65 L δ i := by
    simp only [aux_sym_9784.aux_sym_65]; rw [aux_sym_9784.eq_of_card_lem_28 hy, aux_eq_lem_10312]
  simp only [aux_sym_9784.aux_decl_275]; rw [e, map_neg, aux_sym_9784.aux_sym_191 hy i _ (aux_sym_9784.mem_of_card_lem_2 hy i), neg_neg]

def aux_sym_9784.aux_sym_43 (L : MatrixSumStruct n) (δ : aux_sym_5046 n ℚ) (i : Fin (aux_sym_9784.AuxNs238 δ).card) : ℂ :=
  if i < aux_sym_9784.aux_sym_6568 δ i then 2 / aux_sym_9784.aux_decl_275 L δ i else 1

theorem aux_sym_9784.aux_eq_lem_2142 (hy : aux_sym_9784.aux_sym_10496 L δ 𝔱) (i : Fin (aux_sym_9784.AuxNs238 δ).card) :
    aux_sym_9784.aux_sym_43 L δ i * aux_sym_9784.aux_sym_43 L δ (aux_sym_9784.aux_sym_6568 δ i) * aux_sym_9784.aux_decl_275 L δ i = 2 := by
  have h0 := (aux_sym_9784.aux_decl_329 hy i).1
  by_cases h : i < aux_sym_9784.aux_sym_6568 δ i
  · have h' : ¬ aux_sym_9784.aux_sym_6568 δ i < aux_sym_9784.aux_sym_6568 δ (aux_sym_9784.aux_sym_6568 δ i) := by rw [aux_sym_9784.eq_of_card_lem_28 hy]; exact lt_asymm h
    rw [aux_sym_9784.aux_sym_43, if_pos h, aux_sym_9784.aux_sym_43, if_neg h']; field_simp
  · have h' : aux_sym_9784.aux_sym_6568 δ i < aux_sym_9784.aux_sym_6568 δ (aux_sym_9784.aux_sym_6568 δ i) := by
      rw [aux_sym_9784.eq_of_card_lem_28 hy]; exact lt_of_le_of_ne (not_lt.1 h) (aux_sym_9784.ne_of_card_lem_6 hy i)
    rw [aux_sym_9784.aux_sym_43, if_neg h, aux_sym_9784.aux_sym_43, if_pos h', aux_sym_9784.eq_of_card_lem_7 hy]; field_simp

theorem aux_sym_9784.ne_zero_of_card_lem_4 (hy : aux_sym_9784.aux_sym_10496 L δ 𝔱) (i : Fin (aux_sym_9784.AuxNs238 δ).card) : aux_sym_9784.aux_sym_43 L δ i ≠ 0 := by
  intro h; have := aux_sym_9784.aux_eq_lem_2142 hy i; rw [h] at this; simp at this

def aux_sym_9784.z (L : MatrixSumStruct n) (δ : aux_sym_5046 n ℚ) (i : Fin (aux_sym_9784.AuxNs238 δ).card) : Fin n → ℂ := aux_sym_9784.aux_sym_43 L δ i • aux_sym_9784.aux_sym_5578 δ (aux_sym_9784.lam δ i)

theorem aux_sym_9784.aux_mem_lem_1810 (hy : aux_sym_9784.aux_sym_10496 L δ 𝔱) (i : Fin (aux_sym_9784.AuxNs238 δ).card) : aux_sym_9784.z L δ i ∈ aux_sym_9784.E δ (aux_sym_9784.lam δ i) :=
  Submodule.smul_mem _ _ (aux_sym_9784.aux_lem_9168 hy.hs.hsep (aux_sym_9784.mem_of_card_lem i))

theorem aux_sym_9784.aux_sym_7896 (i : Fin (aux_sym_9784.AuxNs238 δ).card) :
    ad L ℂ (aux_sym_9784.z L δ i) *ᵥ aux_sym_9784.z L δ (aux_sym_9784.aux_sym_6568 δ i) = (aux_sym_9784.aux_sym_43 L δ i * aux_sym_9784.aux_sym_43 L δ (aux_sym_9784.aux_sym_6568 δ i)) • aux_sym_9784.aux_sym_65 L δ i := by
  simp only [aux_sym_9784.z, aux_sym_9784.aux_sym_65, aux_sym_8511, smul_mulVec, mulVec_smul, smul_smul]; rw [mul_comm]

def aux_sym_9784.A (hy : aux_sym_9784.aux_sym_10496 L δ 𝔱) (i j : Fin (aux_sym_9784.AuxNs238 δ).card) : ℤ := Classical.choose ((aux_sym_9784.aux_decl_329 hy i).2 j)

theorem aux_sym_9784.complex_le_of_card_lem_3 (hy : aux_sym_9784.aux_sym_10496 L δ 𝔱) (i j : Fin (aux_sym_9784.AuxNs238 δ).card) :
    aux_sym_9784.aux_decl_274 L δ (aux_sym_9784.lam δ j) (ad L ℂ (aux_sym_9784.z L δ i) *ᵥ aux_sym_9784.z L δ (aux_sym_9784.aux_sym_6568 δ i)) = aux_sym_9784.A hy i j ∧ |aux_sym_9784.A hy i j| ≤ n := by
  obtain ⟨e, hb⟩ := Classical.choose_spec ((aux_sym_9784.aux_decl_329 hy i).2 j)
  refine ⟨?_, hb⟩
  rw [aux_sym_9784.aux_sym_7896, map_smul, smul_eq_mul]
  have hm := aux_sym_9784.aux_eq_lem_2142 hy i
  have h0 := (aux_sym_9784.aux_decl_329 hy i).1
  have e' : 2 * aux_sym_9784.aux_decl_274 L δ (aux_sym_9784.lam δ j) (aux_sym_9784.aux_sym_65 L δ i) = (aux_sym_9784.A hy i j : ℂ) * aux_sym_9784.aux_decl_275 L δ i := e
  linear_combination (aux_sym_9784.aux_sym_43 L δ i * aux_sym_9784.aux_sym_43 L δ (aux_sym_9784.aux_sym_6568 δ i) / 2) * e' + ((aux_sym_9784.A hy i j : ℂ) / 2) * hm

theorem aux_sym_9784.eq_of_card_lem_10 (hy : aux_sym_9784.aux_sym_10496 L δ 𝔱) (i : Fin (aux_sym_9784.AuxNs238 δ).card) : aux_sym_9784.A hy i i = 2 := by
  obtain ⟨e, -⟩ := Classical.choose_spec ((aux_sym_9784.aux_decl_329 hy i).2 i)
  have h0 := (aux_sym_9784.aux_decl_329 hy i).1
  have : ((aux_sym_9784.A hy i i : ℤ) : ℂ) = 2 := by
    rw [aux_sym_9784.A]; apply mul_right_cancel₀ h0; rw [← e]; rfl
  exact_mod_cast this

def aux_sym_9784.R (hy : aux_sym_9784.aux_sym_10496 L δ 𝔱) : AuxNs2394 L (K := ℂ) (aux_sym_9784.T 𝔱) where
  m := (aux_sym_9784.AuxNs238 δ).card
  z := aux_sym_9784.z L δ
  π i := aux_sym_9784.aux_decl_188 (aux_sym_9784.aux_sym_7769 δ) (aux_sym_9784.aux_sym_251 δ) (aux_sym_9784.lam δ i)
  α i := aux_sym_9784.aux_decl_274 L δ (aux_sym_9784.lam δ i)
  aux_sym_6568 := aux_sym_9784.aux_sym_6568 δ
  A := aux_sym_9784.A hy
  dec y := by
    have hs := hy.hs
    refine ⟨?_, fun i => ?_⟩
    · have h1 : y = aux_sym_9784.aux_decl_188 (aux_sym_9784.aux_sym_7769 δ) (aux_sym_9784.aux_sym_251 δ) 1 *ᵥ y + ∑ l ∈ aux_sym_9784.AuxNs238 δ, aux_sym_9784.aux_decl_188 (aux_sym_9784.aux_sym_7769 δ) (aux_sym_9784.aux_sym_251 δ) l *ᵥ y := by
        have := congrArg (· *ᵥ y) (aux_sym_9784.sum_eq_of_complex_finset_lem_5 (aux_sym_9784.aux_sym_7769 δ) (aux_sym_9784.aux_lem_22048 δ hs.hsep hs.hn))
        simp only [one_mulVec, sum_mulVec] at this
        rw [← Finset.add_sum_erase _ _ (aux_sym_9784.aux_lem_523 hs)] at this
        exact this.symm
      have h2 : ∑ i, aux_sym_9784.aux_decl_188 (aux_sym_9784.aux_sym_7769 δ) (aux_sym_9784.aux_sym_251 δ) (aux_sym_9784.lam δ i) *ᵥ y = ∑ l ∈ aux_sym_9784.AuxNs238 δ, aux_sym_9784.aux_decl_188 (aux_sym_9784.aux_sym_7769 δ) (aux_sym_9784.aux_sym_251 δ) l *ᵥ y :=
        aux_sym_9784.sum_eq_of_complex_lem_62 (fun l => aux_sym_9784.aux_decl_188 (aux_sym_9784.aux_sym_7769 δ) (aux_sym_9784.aux_sym_251 δ) l *ᵥ y)
      rw [h2]
      have e : y - ∑ l ∈ aux_sym_9784.AuxNs238 δ, aux_sym_9784.aux_decl_188 (aux_sym_9784.aux_sym_7769 δ) (aux_sym_9784.aux_sym_251 δ) l *ᵥ y = aux_sym_9784.aux_decl_188 (aux_sym_9784.aux_sym_7769 δ) (aux_sym_9784.aux_sym_251 δ) 1 *ᵥ y := by
        rw [sub_eq_iff_eq_add]; exact h1
      rw [e, ← aux_sym_9784.aux_eq_lem_9131 hs]; exact aux_sym_9784.aux_sym_2526 δ hs.hsep (aux_sym_9784.aux_lem_523 hs) y
    · obtain ⟨c, hc⟩ := aux_sym_9784.complex_eq_lem_494 hs (aux_sym_9784.mem_of_card_lem i) (aux_sym_9784.ne_of_card_lem_7 i) (aux_sym_9784.aux_sym_2526 δ hs.hsep (aux_sym_9784.mem_of_card_lem i) y)
      rw [hc, show aux_sym_9784.z L δ i = aux_sym_9784.aux_sym_43 L δ i • aux_sym_9784.aux_sym_5578 δ (aux_sym_9784.lam δ i) from rfl,
        Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (aux_sym_9784.ne_zero_of_card_lem_4 hy i))]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  aux_sym_3763 i := by
    have hs := hy.hs
    refine ⟨smul_ne_zero (aux_sym_9784.ne_zero_of_card_lem_4 hy i) (aux_sym_9784.aux_lem_30004 (aux_sym_9784.mem_of_card_lem i)), aux_sym_9784.eq_of_complex_lem_985 δ (aux_sym_9784.mem_of_card_lem i) (aux_sym_9784.aux_mem_lem_1810 hy i),
      fun j hj => aux_sym_9784.eq_zero_of_complex_lem_120 δ (aux_sym_9784.mem_of_card_lem j) (aux_sym_9784.mem_of_card_lem i) (fun e => hj (aux_sym_9784.aux_injective_lem_35 e.symm)) (aux_sym_9784.aux_mem_lem_1810 hy i),
      fun s h => aux_sym_9784.eq_zero_of_complex_lem_120 δ (aux_sym_9784.mem_of_card_lem i) (aux_sym_9784.aux_lem_523 hs) (aux_sym_9784.ne_of_card_lem_7 i).symm (by rw [aux_sym_9784.aux_eq_lem_9131 hs]; exact h)⟩
  aux_sym_7358 s h := by
    refine ⟨fun s' h' => aux_sym_9784.aux_sym_1303 hy.hs h h', fun i => ⟨?_, aux_sym_9784.aux_sym_191 hy i s h⟩⟩
    simp only [aux_sym_9784.z, mulVec_smul]
    rw [aux_sym_9784.of_complex_lem_387 hy.hs (aux_sym_9784.mem_of_card_lem i) (aux_sym_9784.ne_of_card_lem_7 i) h, smul_comm]
  inj i j h := (aux_sym_9784.aux_decl_456 hy.hs).inj hy.aux_sym_7198 i j h
  co i := ⟨by rw [aux_sym_9784.aux_sym_7896]; exact Submodule.smul_mem _ _ (aux_sym_9784.mem_of_card_lem_2 hy i), aux_sym_9784.eq_of_card_lem_10 hy i,
    fun j => aux_sym_9784.complex_le_of_card_lem_3 hy i j⟩

end AuxNs5669

section Maps
open aux_sym_6671 Polynomial
variable {n : ℕ} {L : MatrixSumStruct n} {δ : aux_sym_5046 n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}

theorem aux_sym_9784.complex_mem_lem_12 (l : ℂ) : aux_sym_9784.aux_decl_188 (aux_sym_9784.aux_sym_7769 δ) (aux_sym_9784.aux_sym_251 δ) l ∈ Algebra.adjoin ℂ {aux_sym_10278.aux_sym_9701 δ} :=
  Polynomial.aeval_mem_adjoin_singleton ℂ (aux_sym_9784.aux_sym_7769 δ)

theorem aux_sym_9784.aux_eq_lem_1058 (σ : ℂ →+* ℂ) (M : aux_sym_5046 n ℂ) (w : Fin n → ℂ) : M.map σ *ᵥ (σ ∘ w) = σ ∘ (M *ᵥ w) :=
  funext fun i => (RingHom.map_mulVec σ M w i).symm

theorem aux_sym_9784.eq_of_ring_hom_complex_lem_5 (σ : ℂ →+* ℂ) : (aux_sym_9784.aux_sym_7769 δ).map σ = aux_sym_9784.aux_sym_7769 δ := by
  ext i j; simp [aux_sym_9784.aux_sym_7769]

theorem aux_sym_9784.mem_of_ring_hom_complex_lem_28 (σ : ℂ →+* ℂ) {l : ℂ} {w : Fin n → ℂ} (hw : w ∈ aux_sym_9784.E δ l) : σ ∘ w ∈ aux_sym_9784.E δ (σ l) := by
  rw [aux_sym_9784.aux_iff_lem_468] at hw ⊢
  rw [← aux_sym_9784.eq_of_ring_hom_complex_lem_5 (δ := δ) σ, aux_sym_9784.aux_eq_lem_1058, hw]
  funext i; simp

theorem aux_sym_9784.eq_of_complex_lem_479 (hs : aux_sym_9784.AuxStruct23 L δ 𝔱) {l : ℂ} (hl : l ∈ aux_sym_9784.aux_sym_251 δ) (M : aux_sym_5046 n ℂ) (h1 : ∀ v ∈ aux_sym_9784.E δ l, M *ᵥ v = v)
    (h0 : ∀ μ ∈ aux_sym_9784.aux_sym_251 δ, μ ≠ l → ∀ v ∈ aux_sym_9784.E δ μ, M *ᵥ v = 0) : M = aux_sym_9784.aux_decl_188 (aux_sym_9784.aux_sym_7769 δ) (aux_sym_9784.aux_sym_251 δ) l := by
  have key : ∀ N : aux_sym_5046 n ℂ, (∀ v ∈ aux_sym_9784.E δ l, N *ᵥ v = v) → (∀ μ ∈ aux_sym_9784.aux_sym_251 δ, μ ≠ l → ∀ v ∈ aux_sym_9784.E δ μ, N *ᵥ v = 0) →
      ∀ y, N *ᵥ y = aux_sym_9784.aux_decl_188 (aux_sym_9784.aux_sym_7769 δ) (aux_sym_9784.aux_sym_251 δ) l *ᵥ y := by
    intro N g1 aux_sym_6713 y
    have hy : y = ∑ μ ∈ aux_sym_9784.aux_sym_251 δ, aux_sym_9784.aux_decl_188 (aux_sym_9784.aux_sym_7769 δ) (aux_sym_9784.aux_sym_251 δ) μ *ᵥ y := by
      have := congrArg (· *ᵥ y) (aux_sym_9784.sum_eq_of_complex_finset_lem_5 (aux_sym_9784.aux_sym_7769 δ) (aux_sym_9784.aux_lem_22048 δ hs.hsep hs.hn))
      simp only [one_mulVec, sum_mulVec] at this
      exact this.symm
    conv_lhs => rw [hy]
    rw [Matrix.mulVec_sum, ← Finset.add_sum_erase _ _ hl, g1 _ (aux_sym_9784.aux_sym_2526 δ hs.hsep hl y)]
    rw [Finset.sum_eq_zero fun μ hμ => aux_sym_6713 μ (Finset.mem_of_mem_erase hμ) (Finset.ne_of_mem_erase hμ) _
      (aux_sym_9784.aux_sym_2526 δ hs.hsep (Finset.mem_of_mem_erase hμ) y), add_zero]
  have e := key M h1 h0
  ext i j
  have := congrFun (e (Pi.single j 1)) i
  simpa [mulVec_single] using this

theorem aux_sym_9784.eq_of_ring_hom_complex_lem_3 (hs : aux_sym_9784.AuxStruct23 L δ 𝔱) (σ : ℂ ≃+* ℂ) {l : ℂ} (hl : l ∈ aux_sym_9784.aux_sym_251 δ) :
    (aux_sym_9784.aux_decl_188 (aux_sym_9784.aux_sym_7769 δ) (aux_sym_9784.aux_sym_251 δ) l).map σ = aux_sym_9784.aux_decl_188 (aux_sym_9784.aux_sym_7769 δ) (aux_sym_9784.aux_sym_251 δ) (σ l) := by
  have aux_sym_8119 : σ l ∈ aux_sym_9784.aux_sym_251 δ := aux_sym_9784.mem_of_ring_hom_lem_34 σ.toRingHom hl
  have back : ∀ {μ : ℂ} {v : Fin n → ℂ}, v ∈ aux_sym_9784.E δ μ → σ.symm ∘ v ∈ aux_sym_9784.E δ (σ.symm μ) ∧ v = σ ∘ (σ.symm ∘ v) :=
    fun aux_sym_6589 => ⟨aux_sym_9784.mem_of_ring_hom_complex_lem_28 σ.symm.toRingHom aux_sym_6589, by funext i; simp⟩
  apply aux_sym_9784.eq_of_complex_lem_479 hs aux_sym_8119
  · intro v aux_sym_6589
    obtain ⟨hw, e⟩ := back aux_sym_6589
    rw [σ.symm_apply_apply] at hw
    have h := aux_sym_9784.aux_eq_lem_1058 σ.toRingHom (aux_sym_9784.aux_decl_188 (aux_sym_9784.aux_sym_7769 δ) (aux_sym_9784.aux_sym_251 δ) l) (σ.symm ∘ v)
    rw [aux_sym_9784.eq_of_complex_lem_985 δ hl hw] at h
    have e2 : (σ.toRingHom : ℂ → ℂ) ∘ (σ.symm ∘ v) = v := by funext i; simp
    rw [e2] at h; exact h
  · intro μ hμ aux_sym_8036 v aux_sym_6589
    obtain ⟨hw, e⟩ := back aux_sym_6589
    have h2 : σ.symm μ ≠ l := fun h => aux_sym_8036 (by rw [← h, σ.apply_symm_apply])
    have h := aux_sym_9784.aux_eq_lem_1058 σ.toRingHom (aux_sym_9784.aux_decl_188 (aux_sym_9784.aux_sym_7769 δ) (aux_sym_9784.aux_sym_251 δ) l) (σ.symm ∘ v)
    rw [aux_sym_9784.eq_zero_of_complex_lem_120 δ hl (aux_sym_9784.mem_of_ring_hom_lem_34 σ.symm.toRingHom hμ) h2 hw] at h
    have e2 : (σ.toRingHom : ℂ → ℂ) ∘ (σ.symm ∘ v) = v := by funext i; simp
    have aux_sym_7858 : (σ.toRingHom : ℂ → ℂ) ∘ (0 : Fin n → ℂ) = 0 := by funext i; simp
    rw [e2, aux_sym_7858] at h; exact h

end Maps

section AuxNs4657
open aux_sym_6671 Polynomial
variable {n : ℕ} {L : MatrixSumStruct n} {δ : aux_sym_5046 n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}

theorem aux_sym_9784.aux_sym_8037 (S : Subring ℂ) (M : aux_sym_5046 n ℂ) (hM : ∀ k i j, (M ^ k) i j ∈ S) (p : ℂ[X])
    (hp : ∀ k, p.coeff k ∈ S) (i j : Fin n) : aeval M p i j ∈ S := by
  rw [aeval_eq_sum_range, Matrix.sum_apply]
  exact S.sum_mem fun k _ => by rw [Matrix.smul_apply, smul_eq_mul]; exact S.mul_mem (hp k) (hM k i j)

theorem aux_sym_9784.complex_eq_lem_193 (k : ℕ) (i j : Fin n) : (aux_sym_9784.aux_sym_7769 δ ^ k) i j = ((δ ^ k) i j : ℂ) := by
  rw [show aux_sym_9784.aux_sym_7769 δ = (Rat.castHom ℂ).mapMatrix δ from rfl, ← map_pow]; rfl

theorem aux_sym_9784.aux_sym_6496 (K : Subfield ℂ) {S : Finset ℂ} (hS : ∀ μ ∈ S, μ ∈ K) (l : ℂ) (hl : l ∈ K) (k : ℕ) :
    (Lagrange.basis S id l).coeff k ∈ K := by
  have hC : ∀ c ∈ K, C c ∈ liftsRing K.subtype := fun c hc => by
    rw [← lifts_iff_liftsRing]; exact ⟨C ⟨c, hc⟩, by simp⟩
  have hX : (X : ℂ[X]) ∈ liftsRing K.subtype := by rw [← lifts_iff_liftsRing]; exact X_mem_lifts _
  have : Lagrange.basis S id l ∈ liftsRing K.subtype := by
    unfold Lagrange.basis
    refine Subring.prod_mem _ fun μ hμ => ?_
    have hμ' := hS μ (Finset.mem_of_mem_erase hμ)
    unfold Lagrange.basisDivisor
    exact Subring.mul_mem _ (hC _ (K.inv_mem (K.sub_mem hl hμ'))) (Subring.sub_mem _ hX (hC _ hμ'))
  rw [← lifts_iff_liftsRing, lifts_iff_coeff_lifts] at this
  obtain ⟨c, hc⟩ := this k
  rw [← hc]; exact c.2

theorem aux_sym_9784.mem_of_subfield_complex_lem_13 (K : Subfield ℂ) (hK : ∀ μ ∈ aux_sym_9784.aux_sym_251 δ, μ ∈ K) {l : ℂ} (hl : l ∈ aux_sym_9784.aux_sym_251 δ) (i j : Fin n) :
    aux_sym_9784.aux_decl_188 (aux_sym_9784.aux_sym_7769 δ) (aux_sym_9784.aux_sym_251 δ) l i j ∈ K :=
  aux_sym_9784.aux_sym_8037 K.toSubring _ (fun k i j => by rw [aux_sym_9784.complex_eq_lem_193]; exact SubfieldClass.ratCast_mem K _) _
    (aux_sym_9784.aux_sym_6496 K hK l (hK l hl)) i j

theorem aux_sym_9784.mem_of_subfield_complex_lem_14 (K : Subfield ℂ) {M : aux_sym_5046 n ℂ} {v : Fin n → ℂ} (hM : ∀ i j, M i j ∈ K) (aux_sym_6589 : ∀ j, v j ∈ K)
    (i : Fin n) : (M *ᵥ v) i ∈ K := by
  simp only [mulVec, dotProduct]; exact K.sum_mem fun j _ => K.mul_mem (hM i j) (aux_sym_6589 j)

theorem aux_sym_9784.mem_of_subfield_complex_lem (K : Subfield ℂ) (hK : ∀ μ ∈ aux_sym_9784.aux_sym_251 δ, μ ∈ K) {l : ℂ} (hl : l ∈ aux_sym_9784.aux_sym_251 δ) (k : Fin n) :
    aux_sym_9784.aux_sym_5578 δ l k ∈ K := by
  unfold aux_sym_9784.aux_sym_5578; split_ifs with h
  · exact aux_sym_9784.mem_of_subfield_complex_lem_14 K (aux_sym_9784.mem_of_subfield_complex_lem_13 K hK hl) (fun j => by rw [Pi.single_apply]; split_ifs; exacts [K.one_mem, K.zero_mem]) k
  · exact K.zero_mem

theorem aux_sym_9784.complex_mem_of_subfield_lem_2 (K : Subfield ℂ) {v : Fin n → ℂ} (aux_sym_6589 : ∀ j, v j ∈ K) (i j : Fin n) : ad L ℂ v i j ∈ K := by
  simp only [ad, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  exact K.sum_mem fun k _ => K.mul_mem (aux_sym_6589 k) (intCast_mem K _)

theorem aux_sym_9784.mem_of_subfield_complex_lem_8 (K : Subfield ℂ) (hK : ∀ μ ∈ aux_sym_9784.aux_sym_251 δ, μ ∈ K) {l : ℂ} (hl : l ∈ aux_sym_9784.aux_sym_251 δ) {y : Fin n → ℂ}
    (hy : ∀ j, y j ∈ K) : aux_sym_9784.aux_decl_274 L δ l y ∈ K := by
  unfold aux_sym_9784.aux_decl_274; split_ifs with h
  · show (ad L ℂ y *ᵥ aux_sym_9784.aux_sym_5578 δ l) h.choose / aux_sym_9784.aux_sym_5578 δ l h.choose ∈ K
    exact K.div_mem (aux_sym_9784.mem_of_subfield_complex_lem_14 K (aux_sym_9784.complex_mem_of_subfield_lem_2 K hy) (aux_sym_9784.mem_of_subfield_complex_lem K hK hl) _) (aux_sym_9784.mem_of_subfield_complex_lem K hK hl _)
  · simp only [LinearMap.zero_apply]; exact K.zero_mem

theorem aux_sym_9784.mem_of_subfield_complex_lem_6 (K : Subfield ℂ) (hK : ∀ μ ∈ aux_sym_9784.aux_sym_251 δ, μ ∈ K) (i : Fin (aux_sym_9784.AuxNs238 δ).card) (k : Fin n) :
    aux_sym_9784.z L δ i k ∈ K := by
  have hz := fun j => aux_sym_9784.mem_of_subfield_complex_lem K hK (aux_sym_9784.mem_of_card_lem (δ := δ) j)
  have aux_sym_9897 : aux_sym_9784.aux_sym_43 L δ i ∈ K := by
    unfold aux_sym_9784.aux_sym_43; split_ifs
    · have h2 : (2 : ℂ) ∈ K := by simpa [one_add_one_eq_two] using K.add_mem K.one_mem K.one_mem
      exact K.div_mem h2 (aux_sym_9784.mem_of_subfield_complex_lem_8 K hK (aux_sym_9784.mem_of_card_lem i) (aux_sym_9784.mem_of_subfield_complex_lem_14 K (aux_sym_9784.complex_mem_of_subfield_lem_2 K (hz i)) (hz (aux_sym_9784.aux_sym_6568 δ i))))
    · exact K.one_mem
  simp only [aux_sym_9784.z, Pi.smul_apply, smul_eq_mul]
  exact K.mul_mem aux_sym_9897 (hz i k)

theorem aux_sym_9784.intermediate_field_complex_mem_lem_5 (μ : ℂ) (h : μ ∈ aux_sym_9784.aux_sym_251 δ) : μ ∈ (IntermediateField.adjoin ℚ ((minpoly ℚ δ).rootSet ℂ)).toSubfield :=
  IntermediateField.subset_adjoin ℚ _ ((mem_rootSet).2 ⟨minpoly.ne_zero (aux_sym_9784.int δ), (aux_sym_9784.aux_sym_1381 δ).1 h⟩)

end AuxNs4657

section h_step_13190
open aux_sym_6671 Polynomial
variable {n : ℕ} {δ : aux_sym_5046 n ℚ} {N : ℕ} {A : aux_sym_5046 n ℤ}

theorem aux_sym_9784.coeff_prod_mem_of_complex_lem {s : Finset ℂ} {r : ℂ → ℂ} (h : ∀ l ∈ s, IsIntegral ℤ (r l)) (k : ℕ) :
    IsIntegral ℤ ((∏ l ∈ s, (X - C (r l))).coeff k) := by
  have : (∏ l ∈ s, (X - C (r l))) ∈ liftsRing (integralClosure ℤ ℂ).toSubring.subtype := by
    refine Subring.prod_mem _ fun l hl => Subring.sub_mem _ ?_ ?_
    · rw [← lifts_iff_liftsRing]; exact X_mem_lifts _
    · rw [← lifts_iff_liftsRing]; exact ⟨C ⟨r l, h l hl⟩, by simp only [coe_mapRingHom, map_C]; rfl⟩
  rw [← lifts_iff_liftsRing, lifts_iff_coeff_lifts] at this
  obtain ⟨c, hc⟩ := this k
  rw [← hc]; exact c.2

theorem aux_sym_9784.aux_sym_8442 (hA : A.map (Int.cast : ℤ → ℚ) = (N : ℚ) • δ) : A.map (Int.cast : ℤ → ℂ) = (N : ℂ) • aux_sym_9784.aux_sym_7769 δ := by
  ext i j
  have := congrFun (congrFun hA i) j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at this
  simp only [aux_sym_9784.aux_sym_7769, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  exact_mod_cast this

theorem aux_sym_9784.aux_lem_24421 (hA : A.map (Int.cast : ℤ → ℚ) = (N : ℚ) • δ) {l : ℂ} (hl : l ∈ aux_sym_9784.aux_sym_251 δ) :
    IsIntegral ℤ ((N : ℂ) * l) := by
  obtain ⟨v, aux_sym_10642, aux_sym_6589⟩ := aux_sym_9784.aux_ne_zero_lem_742 δ hl
  have hAv : A.map (Int.castRingHom ℂ) *ᵥ v = ((N : ℂ) * l) • v := by
    rw [show A.map (Int.castRingHom ℂ) = A.map (Int.cast : ℤ → ℂ) from rfl, aux_sym_9784.aux_sym_8442 hA, smul_mulVec, aux_sym_6589, smul_smul]
  have h1 := Matrix.aeval_self_charpoly (A.map (Int.castRingHom ℂ))
  rw [Matrix.charpoly_map] at h1
  have h2 := aux_sym_9784.aeval_eval_eq_of_poly_lem_25 _ (A.charpoly.map (Int.castRingHom ℂ)) hAv
  rw [h1, zero_mulVec] at h2
  have h3 : aeval ((N : ℂ) * l) (A.charpoly.map (Int.castRingHom ℂ)) = 0 := by
    rcases smul_eq_zero.1 h2.symm with h | h
    · exact h
    · exact absurd h aux_sym_10642
  refine ⟨A.charpoly, A.charpoly_monic, ?_⟩
  rw [aeval_def, eval₂_map] at h3
  rw [← h3]; congr 1

theorem aux_sym_9784.prod_lem_54 (hsep : (minpoly ℚ δ).Separable) :
    (minpoly ℚ δ).map (algebraMap ℚ ℂ) = ∏ l ∈ aux_sym_9784.aux_sym_251 δ, (X - C l) := by
  have hm : ((minpoly ℚ δ).map (algebraMap ℚ ℂ)).Monic := (minpoly.monic (aux_sym_9784.int δ)).map _
  have hc := (splits_iff_card_roots).1 (aux_sym_9784.alg_hom_complex_lem δ)
  have hnd : ((minpoly ℚ δ).map (algebraMap ℚ ℂ)).roots.Nodup := nodup_roots (hsep.map)
  conv_lhs => rw [← prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm hc]
  rw [Finset.prod_eq_multiset_prod]
  congr 2
  rw [aux_sym_9784.aux_sym_251, aroots, Multiset.toFinset_val, Multiset.dedup_eq_self.2 hnd]

theorem aux_sym_9784.aux_sym_3134 (hN : 0 < N) (hsep : (minpoly ℚ δ).Separable) :
    ∏ l ∈ aux_sym_9784.aux_sym_251 δ, (X - C ((N : ℂ) * l)) =
      (C ((N : ℚ) ^ (aux_sym_9784.aux_sym_251 δ).card) * (minpoly ℚ δ).comp (C ((N : ℚ)⁻¹) * X)).map (algebraMap ℚ ℂ) := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [Polynomial.map_mul, map_C, Polynomial.map_comp, aux_sym_9784.prod_lem_54 hsep, prod_comp, Polynomial.map_mul, map_C, map_X]
  simp only [sub_comp, X_comp, C_comp, map_pow, map_natCast, map_inv₀, C_pow]
  rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [show ((N : ℂ[X])) = C (N : ℂ) from (map_natCast C N).symm, mul_sub, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hN', C_1, one_mul, ← C_mul]

theorem aux_sym_9784.complex_coeff_eq_lem_5 (hA : A.map (Int.cast : ℤ → ℚ) = (N : ℚ) • δ) (hN : 0 < N) (hsep : (minpoly ℚ δ).Separable) (k : ℕ) :
    ∃ z : ℤ, (∏ l ∈ aux_sym_9784.aux_sym_251 δ, (X - C ((N : ℂ) * l))).coeff k = (z : ℂ) := by
  have hi := aux_sym_9784.coeff_prod_mem_of_complex_lem (r := fun l => (N : ℂ) * l) (fun l hl => aux_sym_9784.aux_lem_24421 hA hl) k
  rw [aux_sym_9784.aux_sym_3134 hN hsep, coeff_map] at hi ⊢
  have hq := (isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ ℚ ℂ) (algebraMap ℚ ℂ).injective).1 hi
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 hq
  exact ⟨z, by rw [← hz]; simp⟩

theorem aux_sym_9784.poly_complex_eq_lem_15 (hA : A.map (Int.cast : ℤ → ℚ) = (N : ℚ) • δ) (hN : 0 < N) (hsep : (minpoly ℚ δ).Separable) :
    ∃ G : ℤ[X], G.map (Int.castRingHom ℂ) = ∏ l ∈ aux_sym_9784.aux_sym_251 δ, (X - C ((N : ℂ) * l)) ∧
      G.natDegree = (aux_sym_9784.aux_sym_251 δ).card := by
  have hl : (∏ l ∈ aux_sym_9784.aux_sym_251 δ, (X - C ((N : ℂ) * l))) ∈ lifts (Int.castRingHom ℂ) := by
    rw [lifts_iff_coeff_lifts]; intro k
    obtain ⟨z, hz⟩ := aux_sym_9784.complex_coeff_eq_lem_5 hA hN hsep k
    exact ⟨z, by rw [hz]; simp⟩
  have hm : (∏ l ∈ aux_sym_9784.aux_sym_251 δ, (X - C ((N : ℂ) * l))).Monic := monic_prod_of_monic _ _ fun l _ => monic_X_sub_C _
  obtain ⟨G, hG, hd, -⟩ := lifts_and_natDegree_eq_and_monic hl hm
  refine ⟨G, hG, ?_⟩
  rw [hd, natDegree_prod_of_monic _ _ (fun l _ => monic_X_sub_C _)]
  simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]

end h_step_13190

section Res
open aux_sym_6671 Polynomial
variable {n : ℕ} {δ : aux_sym_5046 n ℚ} {N : ℕ} {A : aux_sym_5046 n ℤ}

theorem aux_sym_9784.aux_lem_10755 (δ : aux_sym_5046 n ℚ) (N : ℕ) : ∏ μ ∈ aux_sym_9784.aux_sym_251 δ, (X - C ((N : ℂ) * μ)) =
    (((aux_sym_9784.aux_sym_251 δ).val.map (fun μ => (N : ℂ) * μ)).map (fun a => X - C a)).prod := by
  rw [Finset.prod_eq_multiset_prod, Multiset.map_map]; rfl

theorem aux_sym_9784.complex_eval_mem_lem (hN : 0 < N) {l : ℂ} (hl : l ∈ aux_sym_9784.aux_sym_251 δ) :
    eval ((N : ℂ) * l) (derivative (∏ μ ∈ aux_sym_9784.aux_sym_251 δ, (X - C ((N : ℂ) * μ)))) =
      ∏ μ ∈ (aux_sym_9784.aux_sym_251 δ).erase l, ((N : ℂ) * l - N * μ) := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have hinj : Function.Injective (fun μ : ℂ => (N : ℂ) * μ) := mul_right_injective₀ hN'
  rw [aux_sym_9784.aux_lem_10755, eval_multiset_prod_X_sub_C_derivative (Multiset.mem_map_of_mem _ hl),
    ← Multiset.map_erase _ hinj, Multiset.map_map, Finset.prod_eq_multiset_prod, Finset.erase_val]
  rfl

theorem aux_sym_9784.complex_eval_eq_zero_lem {l : ℂ} (hl : l ∈ aux_sym_9784.aux_sym_251 δ) : eval ((N : ℂ) * l) (∏ μ ∈ aux_sym_9784.aux_sym_251 δ, (X - C ((N : ℂ) * μ))) = 0 := by
  rw [eval_prod]; exact Finset.prod_eq_zero hl (by simp)

theorem aux_sym_9784.aux_ne_zero_lem_975 (hN : 0 < N) {l : ℂ} (hl : l ∈ aux_sym_9784.aux_sym_251 δ) :
    eval ((N : ℂ) * l) (derivative (∏ μ ∈ aux_sym_9784.aux_sym_251 δ, (X - C ((N : ℂ) * μ)))) ≠ 0 := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [aux_sym_9784.complex_eval_mem_lem hN hl, Finset.prod_ne_zero_iff]
  intro μ hμ
  rw [sub_ne_zero]
  exact fun e => Finset.ne_of_mem_erase hμ (mul_left_cancel₀ hN' e).symm

theorem aux_sym_9784.aux_sym_10098 (hu : ∀ l ∈ aux_sym_9784.aux_sym_251 δ, ‖l‖ = 1) (hN : 0 < N) {l : ℂ} (hl : l ∈ aux_sym_9784.aux_sym_251 δ) :
    ‖eval ((N : ℂ) * l) (derivative (∏ μ ∈ aux_sym_9784.aux_sym_251 δ, (X - C ((N : ℂ) * μ))))‖ ≤ (2 * N : ℝ) ^ (aux_sym_9784.aux_sym_251 δ).card := by
  rw [aux_sym_9784.complex_eval_mem_lem hN hl, norm_prod]
  have h1 : (1 : ℝ) ≤ 2 * N := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  calc ∏ μ ∈ (aux_sym_9784.aux_sym_251 δ).erase l, ‖(N : ℂ) * l - N * μ‖ ≤ ∏ _μ ∈ (aux_sym_9784.aux_sym_251 δ).erase l, (2 * N : ℝ) := by
        refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun μ hμ => ?_
        calc ‖(N : ℂ) * l - N * μ‖ ≤ ‖(N : ℂ) * l‖ + ‖(N : ℂ) * μ‖ := norm_sub_le _ _
          _ = 2 * N := by
            rw [norm_mul, norm_mul, hu l hl, hu μ (Finset.mem_of_mem_erase hμ), Complex.norm_natCast]; ring
    _ = (2 * N : ℝ) ^ ((aux_sym_9784.aux_sym_251 δ).erase l).card := Finset.prod_const _
    _ ≤ (2 * N : ℝ) ^ (aux_sym_9784.aux_sym_251 δ).card := pow_le_pow_right₀ h1 (Finset.card_erase_le)

theorem aux_sym_9784.complex_aeval_eq_lem_4 (hA : A.map (Int.cast : ℤ → ℚ) = (N : ℚ) • δ) (hN : 0 < N) {l : ℂ} (hl : l ∈ aux_sym_9784.aux_sym_251 δ) :
    aux_sym_9784.aux_decl_188 (aux_sym_9784.aux_sym_7769 δ) (aux_sym_9784.aux_sym_251 δ) l = (eval ((N : ℂ) * l) (derivative (∏ μ ∈ aux_sym_9784.aux_sym_251 δ, (X - C ((N : ℂ) * μ)))))⁻¹ •
      aeval (A.map (Int.cast : ℤ → ℂ)) (∏ μ ∈ (aux_sym_9784.aux_sym_251 δ).erase l, (X - C ((N : ℂ) * μ))) := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  set S := (aux_sym_9784.aux_sym_251 δ).erase l
  have hb : Lagrange.basis (aux_sym_9784.aux_sym_251 δ) id l = C (∏ μ ∈ S, (l - μ))⁻¹ * ∏ μ ∈ S, (X - C μ) := by
    unfold Lagrange.basis Lagrange.basisDivisor
    rw [Finset.prod_mul_distrib, ← map_prod C, Finset.prod_inv_distrib]; rfl
  have hc : (∏ μ ∈ S, (X - C ((N : ℂ) * μ))).comp (C (N : ℂ) * X) = C ((N : ℂ) ^ S.card) * ∏ μ ∈ S, (X - C μ) := by
    rw [prod_comp]; simp only [sub_comp, X_comp, C_comp]
    rw [C_pow, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun μ _ => ?_
    rw [mul_sub, ← C_mul]
  have hd : eval ((N : ℂ) * l) (derivative (∏ μ ∈ aux_sym_9784.aux_sym_251 δ, (X - C ((N : ℂ) * μ)))) = (N : ℂ) ^ S.card * ∏ μ ∈ S, (l - μ) := by
    rw [aux_sym_9784.complex_eval_mem_lem hN hl, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun μ _ => by ring
  have hP : ∏ μ ∈ S, (l - μ) ≠ 0 := Finset.prod_ne_zero_iff.2 fun μ hμ => sub_ne_zero.2 (Finset.ne_of_mem_erase hμ).symm
  have hq : aeval (aux_sym_9784.aux_sym_7769 δ) (C (N : ℂ) * X) = A.map (Int.cast : ℤ → ℂ) := by
    rw [map_mul, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, aux_sym_9784.aux_sym_8442 hA]
  have hbasis : Lagrange.basis (aux_sym_9784.aux_sym_251 δ) id l = C ((N : ℂ) ^ S.card * ∏ μ ∈ S, (l - μ))⁻¹ *
      (∏ μ ∈ S, (X - C ((N : ℂ) * μ))).comp (C (N : ℂ) * X) := by
    rw [hb, hc, ← mul_assoc, ← C_mul]
    congr 2
    rw [mul_inv, mul_comm ((N : ℂ) ^ S.card)⁻¹, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hN'), mul_one]
  rw [aux_sym_9784.aux_decl_188, hbasis, map_mul, aeval_C, aeval_comp, hq, hd, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]

theorem aux_sym_9784.complex_aeval_mem_lem (hA : A.map (Int.cast : ℤ → ℚ) = (N : ℚ) • δ) {l : ℂ} (i j : Fin n) :
    IsIntegral ℤ (aeval (A.map (Int.cast : ℤ → ℂ)) (∏ μ ∈ (aux_sym_9784.aux_sym_251 δ).erase l, (X - C ((N : ℂ) * μ))) i j) :=
  aux_sym_9784.aux_sym_8037 (integralClosure ℤ ℂ).toSubring _
    (fun k i j => by
      rw [show A.map (Int.cast : ℤ → ℂ) = (Int.castRingHom ℂ).mapMatrix A from rfl, ← map_pow]
      exact isIntegral_algebraMap)
    _ (aux_sym_9784.coeff_prod_mem_of_complex_lem (r := fun μ => (N : ℂ) * μ) fun μ hμ => aux_sym_9784.aux_lem_24421 hA (Finset.mem_of_mem_erase hμ)) i j

end Res

section h_step_55933
open aux_sym_6671 Polynomial
variable {n : ℕ} {δ : aux_sym_5046 n ℚ} {N : ℕ} {A : aux_sym_5046 n ℤ}

theorem aux_sym_9784.aux_sym_81 (hA : A.map (Int.cast : ℤ → ℚ) = (N : ℚ) • δ) (hN : 0 < N) (hsep : (minpoly ℚ δ).Separable)
    (hn : 0 < n) (hu : ∀ l ∈ aux_sym_9784.aux_sym_251 δ, ‖l‖ = 1) :
    ∃ r : ℕ, 0 < r ∧ (r : ℝ) ≤ (2 * N : ℝ) ^ ((aux_sym_9784.aux_sym_251 δ).card * (aux_sym_9784.aux_sym_251 δ).card) ∧
      ∀ l ∈ aux_sym_9784.aux_sym_251 δ, ∀ i j, IsIntegral ℤ ((r : ℂ) * aux_sym_9784.aux_decl_188 (aux_sym_9784.aux_sym_7769 δ) (aux_sym_9784.aux_sym_251 δ) l i j) := by
  obtain ⟨G, hG, h_step_43943⟩ := aux_sym_9784.poly_complex_eq_lem_15 hA hN hsep
  have aux_sym_6653 : (aux_sym_9784.aux_sym_251 δ).card ≠ 0 := (Finset.card_pos.2 (aux_sym_9784.aux_lem_22048 δ hsep hn)).ne'
  have hG' : (derivative G).natDegree ≤ (aux_sym_9784.aux_sym_251 δ).card - 1 := by rw [← h_step_43943]; exact natDegree_derivative_le G
  obtain ⟨p, q, -, -, hpq⟩ := exists_mul_add_mul_eq_C_resultant G (derivative G) h_step_43943.le hG' (Or.inl aux_sym_6653)
  have aux_sym_5060 := congrArg (Polynomial.map (Int.castRingHom ℂ)) hpq
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, map_C, ← derivative_map, hG] at aux_sym_5060
  have h_step_2030 : ∀ l ∈ aux_sym_9784.aux_sym_251 δ, ((G.resultant (derivative G) (aux_sym_9784.aux_sym_251 δ).card ((aux_sym_9784.aux_sym_251 δ).card - 1) : ℤ) : ℂ) =
      eval ((N : ℂ) * l) (derivative (∏ μ ∈ aux_sym_9784.aux_sym_251 δ, (X - C ((N : ℂ) * μ)))) *
        eval ((N : ℂ) * l) (q.map (Int.castRingHom ℂ)) := by
    intro l hl
    have := congrArg (eval ((N : ℂ) * l)) aux_sym_5060
    rw [eval_add, eval_mul, eval_mul, aux_sym_9784.complex_eval_eq_zero_lem hl, zero_mul, zero_add, eval_C] at this
    rw [this, eq_intCast]
  have h_step_16576 : (∏ μ ∈ aux_sym_9784.aux_sym_251 δ, (X - C ((N : ℂ) * μ))).Monic := monic_prod_of_monic _ _ fun l _ => monic_X_sub_C _
  have hgd : (∏ μ ∈ aux_sym_9784.aux_sym_251 δ, (X - C ((N : ℂ) * μ))).natDegree = (aux_sym_9784.aux_sym_251 δ).card := by
    rw [natDegree_prod_of_monic _ _ (fun l _ => monic_X_sub_C _)]
    simp only [natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one]
  have aux_sym_8200 : ((G.resultant (derivative G) (aux_sym_9784.aux_sym_251 δ).card ((aux_sym_9784.aux_sym_251 δ).card - 1) : ℤ) : ℂ) =
      ∏ l ∈ aux_sym_9784.aux_sym_251 δ, eval ((N : ℂ) * l) (derivative (∏ μ ∈ aux_sym_9784.aux_sym_251 δ, (X - C ((N : ℂ) * μ)))) := by
    have e1 := resultant_map_map G (derivative G) (aux_sym_9784.aux_sym_251 δ).card ((aux_sym_9784.aux_sym_251 δ).card - 1) (Int.castRingHom ℂ)
    rw [← derivative_map, hG, eq_intCast] at e1
    have e2 := resultant_eq_prod_eval (∏ μ ∈ aux_sym_9784.aux_sym_251 δ, (X - C ((N : ℂ) * μ)))
      (derivative (∏ μ ∈ aux_sym_9784.aux_sym_251 δ, (X - C ((N : ℂ) * μ)))) ((aux_sym_9784.aux_sym_251 δ).card - 1)
      (by have := natDegree_derivative_le (∏ μ ∈ aux_sym_9784.aux_sym_251 δ, (X - C ((N : ℂ) * μ))); rwa [hgd] at this)
      (IsAlgClosed.splits _)
    rw [hgd, h_step_16576.leadingCoeff, one_pow, one_mul] at e2
    rw [← e1, e2]
    have hroots : (∏ μ ∈ aux_sym_9784.aux_sym_251 δ, (X - C ((N : ℂ) * μ))).roots = (aux_sym_9784.aux_sym_251 δ).val.map (fun μ => (N : ℂ) * μ) := by
      rw [aux_sym_9784.aux_lem_10755, roots_multiset_prod_X_sub_C]
    rw [hroots, Multiset.map_map]
    exact Finset.prod_map_val _ _
  set Res := G.resultant (derivative G) (aux_sym_9784.aux_sym_251 δ).card ((aux_sym_9784.aux_sym_251 δ).card - 1)
  have h_step_12408 : (Res : ℂ) ≠ 0 := by
    rw [aux_sym_8200, Finset.prod_ne_zero_iff]; exact fun l hl => aux_sym_9784.aux_ne_zero_lem_975 hN hl
  refine ⟨Res.natAbs, Int.natAbs_pos.2 (by exact_mod_cast h_step_12408), ?_, ?_⟩
  · have e : (Res.natAbs : ℝ) = ‖(Res : ℂ)‖ := by rw [Complex.norm_intCast]; push_cast [Nat.cast_natAbs]; rfl
    rw [e, aux_sym_8200, norm_prod, pow_mul]
    calc ∏ l ∈ aux_sym_9784.aux_sym_251 δ, ‖eval ((N : ℂ) * l) (derivative (∏ μ ∈ aux_sym_9784.aux_sym_251 δ, (X - C ((N : ℂ) * μ))))‖
        ≤ ∏ _l ∈ aux_sym_9784.aux_sym_251 δ, (2 * N : ℝ) ^ (aux_sym_9784.aux_sym_251 δ).card :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun l hl => aux_sym_9784.aux_sym_10098 hu hN hl
      _ = _ := Finset.prod_const _
  · intro l hl i j
    have hQ : IsIntegral ℤ (eval ((N : ℂ) * l) (q.map (Int.castRingHom ℂ))) := by
      have h : IsIntegral ℤ ((integralClosure ℤ ℂ).val (aeval (⟨_, aux_sym_9784.aux_lem_24421 hA hl⟩ : integralClosure ℤ ℂ) q)) :=
        (aeval (⟨_, aux_sym_9784.aux_lem_24421 hA hl⟩ : integralClosure ℤ ℂ) q).2
      rw [← algebraMap_int_eq, eval_map_algebraMap]
      have e := Polynomial.aeval_algHom_apply (integralClosure ℤ ℂ).val (⟨_, aux_sym_9784.aux_lem_24421 hA hl⟩ : integralClosure ℤ ℂ) q
      rw [← e] at h
      exact h
    have h_step_7688 : IsIntegral ℤ ((Res : ℂ) * aux_sym_9784.aux_decl_188 (aux_sym_9784.aux_sym_7769 δ) (aux_sym_9784.aux_sym_251 δ) l i j) := by
      have key : ∀ a b c : ℂ, a ≠ 0 → a * b * (a⁻¹ * c) = b * c := fun a b c ha => by field_simp
      rw [aux_sym_9784.complex_aeval_eq_lem_4 hA hN hl, Matrix.smul_apply, smul_eq_mul, h_step_2030 l hl, key _ _ _ (aux_sym_9784.aux_ne_zero_lem_975 hN hl)]
      exact hQ.mul (aux_sym_9784.complex_aeval_mem_lem hA i j)
    have e : ((Res.natAbs : ℕ) : ℂ) = ((|Res| : ℤ) : ℂ) := by rw [← Int.natCast_natAbs, Int.cast_natCast]
    rcases abs_choice Res with h | h
    · rw [e, h]; exact h_step_7688
    · rw [e, h, Int.cast_neg, neg_mul]; exact h_step_7688.neg

end h_step_55933

section AuxStruct114
open aux_sym_6671
variable {n : ℕ} {L : MatrixSumStruct n} {𝔱 : Submodule ℚ (Fin n → ℚ)}

theorem aux_sym_9784.aux_sym_5176 (R : AuxNs2394 L (K := ℂ) (aux_sym_9784.T 𝔱)) {c : ℕ} {a : Fin n → ℂ} (ha : a ∈ aux_sym_9784.T 𝔱) (hz : aux_sym_9732 L c a)
    (i : Fin R.m) : ∃ k : ℤ, R.α i a = k := by
  by_contra h
  push_neg at h
  have aux_sym_6589 : R.z i ∈ Module.End.eigenspace (ad L ℂ a).mulVecLin (R.α i a) := by
    rw [Module.End.mem_eigenspace_iff, Matrix.mulVecLin_apply]; exact ((R.aux_sym_7358 a ha).2 i).1
  have htop : R.z i ∈ ⨆ k ∈ Set.Icc (-c : ℤ) c, wt L a k := by rw [hz]; exact Submodule.mem_top
  have hle : (⨆ k ∈ Set.Icc (-c : ℤ) c, wt L a k) ≤
      ⨆ μ, ⨆ (_ : μ ≠ R.α i a), Module.End.eigenspace (ad L ℂ a).mulVecLin μ :=
    iSup₂_le fun k _ => le_iSup₂_of_le (k : ℂ) (fun e => h k e.symm) le_rfl
  have hdis := Module.End.eigenspaces_iSupIndep (ad L ℂ a).mulVecLin (R.α i a)
  exact (R.aux_sym_3763 i).1 (Submodule.disjoint_def.1 hdis _ aux_sym_6589 (hle htop))

theorem aux_sym_9784.aux_eq_lem_13733 (R : AuxNs2394 L (K := ℂ) (aux_sym_9784.T 𝔱)) {a : Fin n → ℂ} (ha : a ∈ aux_sym_9784.T 𝔱) :
    ad L ℂ a = ∑ i, R.α i a • R.π i := by
  have key : ∀ y, ad L ℂ a *ᵥ y = (∑ i, R.α i a • R.π i) *ᵥ y := by
    intro y
    obtain ⟨ht, hs⟩ := R.dec y
    have e : y = (y - ∑ i, R.π i *ᵥ y) + ∑ i, R.π i *ᵥ y := by abel
    rw [sum_mulVec]
    conv_lhs => rw [e]
    rw [mulVec_add, (R.aux_sym_7358 a ha).1 _ ht, zero_add, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 (hs i)
    rw [smul_mulVec, ← hb, mulVec_smul, ((R.aux_sym_7358 a ha).2 i).1, smul_comm]
  ext i j
  have := congrFun (key (Pi.single j 1)) i
  simpa [mulVec_single] using this

theorem aux_sym_9784.complex_eq_lem_192 (a : Fin n → ℂ) : ad L ℂ (star a) = (ad L ℂ a).map star := by
  ext i j
  simp [ad, Matrix.sum_apply]

theorem aux_sym_9784.aux_sym_8819 (hp : (aux_sym_9261 L ℚ).det ≠ 0) : (aux_sym_9261 L ℂ)⁻¹ = ((aux_sym_9261 L ℚ)⁻¹).map (Rat.cast : ℚ → ℂ) := by
  apply Matrix.inv_eq_right_inv
  have hk : aux_sym_9261 L ℂ = (Rat.castHom ℂ).mapMatrix (aux_sym_9261 L ℚ) := by ext i j; simp [aux_sym_9261]
  rw [hk, show ((aux_sym_9261 L ℚ)⁻¹).map (Rat.cast : ℚ → ℂ) = (Rat.castHom ℂ).mapMatrix (aux_sym_9261 L ℚ)⁻¹ from rfl, ← map_mul,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hp), map_one]

theorem aux_sym_9784.aux_sym_8744 (R : AuxNs2394 L (K := ℂ) (aux_sym_9784.T 𝔱)) {J : Fin n → ℝ} (hp : J ∈ aux_sym_8060 L) (hinv : Function.Involutive R.aux_sym_6568)
    (hst : ∀ i, (R.π i).map star = R.π (R.aux_sym_6568 i)) (K : Subfield ℂ) (hK : ∀ i j k, R.π i j k ∈ K)
    (c : ℕ) (a : Fin n → ℂ) (ha : a ∈ aux_sym_9784.T 𝔱) (hz : aux_sym_9732 L c a) : star a = -a ∧ ∀ j, a j ∈ K := by
  choose k hk using aux_sym_9784.aux_sym_5176 R ha hz
  have h_step_50464 : ∀ p r, ad L ℂ a p r ∈ K := by
    intro p r
    rw [aux_sym_9784.aux_eq_lem_13733 R ha, Matrix.sum_apply]
    exact K.sum_mem fun i _ => by rw [Matrix.smul_apply, smul_eq_mul, hk]; exact K.mul_mem (intCast_mem K _) (hK i p r)
  refine ⟨?_, ?_⟩
  · apply aux_injective_lem_139 hp
    rw [aux_sym_9784.complex_eq_lem_192, aux_eq_lem_14178, aux_sym_9784.aux_eq_lem_13733 R ha]
    have e2 : ∀ i, ((k (R.aux_sym_6568 i) : ℤ) : ℂ) = -(k i : ℂ) := fun i => by
      rw [← hk, ← hk, ((R.aux_sym_7358 a ha).2 i).2]
    have term : ∀ i, (starRingEnd ℂ).mapMatrix (R.α i a • R.π i) = ((k i : ℤ) : ℂ) • R.π (R.aux_sym_6568 i) := by
      intro i; rw [← hst i, hk i]; ext p r
      rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
        smul_eq_mul, map_mul, map_intCast]; rfl
    have rhs : -(∑ i, R.α i a • R.π i) = ∑ i, ((k i : ℤ) : ℂ) • R.π (R.aux_sym_6568 i) := by
      simp_rw [hk]
      rw [← Finset.sum_neg_distrib, ← Equiv.sum_comp hinv.toPerm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Function.Involutive.coe_toPerm, e2, neg_smul, neg_neg]
    rw [rhs, show (∑ i, R.α i a • R.π i).map star = (starRingEnd ℂ).mapMatrix (∑ i, R.α i a • R.π i) from rfl, map_sum]
    exact Finset.sum_congr rfl fun i _ => term i
  · have aux_sym_6395 : (aux_sym_9261 L ℚ).det ≠ 0 := det_ne_zero_lem_7 hp
    have hC : (aux_sym_9261 L ℂ).det ≠ 0 := det_ne_zero_lem_7 hp
    have e : a = (aux_sym_9261 L ℂ)⁻¹ *ᵥ (aux_sym_9261 L ℂ *ᵥ a) := by
      rw [mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hC), one_mulVec]
    have aux_sym_6589 : ∀ q, (aux_sym_9261 L ℂ *ᵥ a) q ∈ K := by
      intro q
      have h1 : (aux_sym_9261 L ℂ *ᵥ a) q = Pi.single q 1 ⬝ᵥ aux_sym_9261 L ℂ *ᵥ a := by rw [single_dotProduct, one_mul]
      rw [h1, trace_eq_lem_82, Matrix.trace]
      refine K.sum_mem fun j _ => ?_
      rw [Matrix.diag_apply, Matrix.mul_apply]
      refine K.sum_mem fun k _ => K.mul_mem (aux_sym_9784.complex_mem_of_subfield_lem_2 K (fun m => ?_) j k) (h_step_50464 k j)
      rw [Pi.single_apply]; split_ifs; exacts [K.one_mem, K.zero_mem]
    intro j
    rw [e]
    refine aux_sym_9784.mem_of_subfield_complex_lem_14 K (fun p r => ?_) aux_sym_6589 j
    rw [aux_sym_9784.aux_sym_8819 aux_sym_6395, Matrix.map_apply]; exact SubfieldClass.ratCast_mem K _

end AuxStruct114

section aux_sym_3590
open aux_sym_6671 Polynomial
variable {n : ℕ} {L : MatrixSumStruct n} {δ : aux_sym_5046 n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)}

theorem aux_sym_9784.complex_eq_lem_582 (δ : aux_sym_5046 n ℚ) : (minpoly ℚ δ).rootSet ℂ = ↑(aux_sym_9784.aux_sym_251 δ) := by
  ext l; rw [Finset.mem_coe, aux_sym_9784.aux_sym_1381, mem_rootSet]
  exact ⟨fun h => h.2, fun h => ⟨minpoly.ne_zero (aux_sym_9784.int δ), h⟩⟩

theorem aux_sym_9784.aux_lt_lem_22 (hy : aux_sym_9784.aux_sym_10496 L δ 𝔱) {J : Fin n → ℝ} (hp : J ∈ aux_sym_8060 L) : 0 < (aux_sym_9784.AuxNs238 δ).card := by
  by_contra h0
  have hm : (aux_sym_9784.AuxNs238 δ).card = 0 := by omega
  have hd := aux_sym_9784.aux_decl_456 hy.hs
  have aux_sym_3246 : ∀ y, y ∈ aux_sym_9784.T 𝔱 := by
    intro y
    obtain ⟨c, hc⟩ := hd.aux_sym_4680 y
    have : ∑ i, c i • aux_sym_9784.aux_sym_5578 δ (aux_sym_9784.lam δ i) = 0 := by
      apply Finset.sum_eq_zero; intro i _; exact absurd i.2 (by omega)
    rwa [this, sub_zero] at hc
  have hn := hy.hs.hn
  have h1 : ad L ℂ (Pi.single ⟨0, hn⟩ 1) = 0 := by
    ext i j
    have := congrFun (aux_sym_9784.aux_sym_1303 hy.hs (aux_sym_3246 (Pi.single ⟨0, hn⟩ 1)) (aux_sym_3246 (Pi.single j 1))) i
    simpa [mulVec_single] using this
  have := congrFun (aux_eq_zero_lem_300 hp h1) ⟨0, hn⟩
  simp at this

theorem aux_sym_9784.ne_of_card_lem_3 (hy : aux_sym_9784.aux_sym_10496 L δ 𝔱) (i : Fin (aux_sym_9784.AuxNs238 δ).card) : aux_sym_9784.lam δ i ≠ -1 := by
  intro h
  apply aux_sym_9784.ne_of_card_lem_6 hy i
  apply aux_sym_9784.aux_injective_lem_35
  rw [aux_sym_9784.eq_of_card_lem_2 hy, h, star_neg, star_one]

theorem aux_sym_9784.aux_ne_zero_lem_259 (hy : aux_sym_9784.aux_sym_10496 L δ 𝔱) (i : Fin (aux_sym_9784.AuxNs238 δ).card) : (aux_sym_9784.lam δ i).im ≠ 0 := by
  intro h0
  have hn := hy.hu _ (aux_sym_9784.mem_of_card_lem i)
  have h2 := Complex.normSq_eq_norm_sq (aux_sym_9784.lam δ i)
  rw [hn, Complex.normSq_apply, h0, mul_zero, add_zero, one_pow] at h2
  have : (aux_sym_9784.lam δ i).re = 1 ∨ (aux_sym_9784.lam δ i).re = -1 := by
    have : ((aux_sym_9784.lam δ i).re - 1) * ((aux_sym_9784.lam δ i).re + 1) = 0 := by linear_combination h2
    rcases mul_eq_zero.1 this with h | h
    · left; linarith
    · right; linarith
  rcases this with h | h
  · exact aux_sym_9784.ne_of_card_lem_7 i (Complex.ext (by simpa using h) (by simpa using h0))
  · exact aux_sym_9784.ne_of_card_lem_3 hy i (Complex.ext (by simpa using h) (by simpa using h0))

theorem aux_sym_9784.aux_decl_411 (hy : aux_sym_9784.aux_sym_10496 L δ 𝔱) {J : Fin n → ℝ} (hp : J ∈ aux_sym_8060 L) :
    Lie.aux_sym_3590 (IntermediateField.adjoin ℚ ((minpoly ℚ δ).rootSet ℂ)) := by
  refine ⟨?_, ?_, ?_⟩
  · refine IntermediateField.finiteDimensional_adjoin fun x hx => ?_
    rw [mem_rootSet] at hx
    exact ⟨minpoly ℚ δ, minpoly.monic (aux_sym_9784.int δ), by rw [← aeval_def]; exact hx.2⟩
  · obtain i : Fin (aux_sym_9784.AuxNs238 δ).card := ⟨0, aux_sym_9784.aux_lt_lem_22 hy hp⟩
    exact ⟨aux_sym_9784.lam δ i, aux_sym_9784.intermediate_field_complex_mem_lem_5 _ (aux_sym_9784.mem_of_card_lem i), aux_sym_9784.aux_ne_zero_lem_259 hy i⟩
  · intro σ a ha
    refine ⟨?_, ?_⟩
    · have hle : IntermediateField.map σ.toRingHom.toRatAlgHom (IntermediateField.adjoin ℚ ((minpoly ℚ δ).rootSet ℂ)) ≤
          IntermediateField.adjoin ℚ ((minpoly ℚ δ).rootSet ℂ) := by
        rw [IntermediateField.adjoin_map, IntermediateField.adjoin_le_iff]
        rintro _ ⟨l, hl, rfl⟩
        apply IntermediateField.subset_adjoin
        rw [aux_sym_9784.complex_eq_lem_582] at hl ⊢
        exact aux_sym_9784.mem_of_ring_hom_lem_34 σ.toRingHom hl
      exact hle ((IntermediateField.mem_map _).2 ⟨a, ha, rfl⟩)
    · let E : Subfield ℂ := (σ.toRingHom.comp (starRingEnd ℂ)).eqLocusField ((starRingEnd ℂ).comp σ.toRingHom)
      have hE : IntermediateField.adjoin ℚ ((minpoly ℚ δ).rootSet ℂ) ≤ E.toIntermediateField (fun q => by
          show σ (star (q : ℂ)) = star (σ (q : ℂ)); simp) := by
        rw [IntermediateField.adjoin_le_iff]
        intro l hl
        rw [aux_sym_9784.complex_eq_lem_582] at hl
        have h1 := hy.hu l hl
        have h2 := hy.hu _ (aux_sym_9784.mem_of_ring_hom_lem_34 σ.toRingHom hl)
        show σ (star l) = star (σ l)
        rw [aux_sym_9784.eq_of_complex_norm_lem_9 h1, map_inv₀]
        exact (aux_sym_9784.eq_of_complex_norm_lem_9 h2).symm
      exact hE ha

end aux_sym_3590

section Main
open aux_sym_6671 Polynomial

theorem aux_sym_9784.aux_eq_lem_9622 {n : ℕ} (u v : Fin n → ℝ) : aux_sym_135 (u + v) = aux_sym_135 u + aux_sym_135 v := by funext i; simp [aux_sym_135]
theorem aux_sym_9784.complex_eq_lem_524 {n : ℕ} (a : ℝ) (v : Fin n → ℝ) : aux_sym_135 (a • v) = (a : ℂ) • aux_sym_135 v := by funext i; simp [aux_sym_135]

theorem aux_sym_9784.aux_sym_35 {n : ℕ} {δ : aux_sym_5046 n ℚ} {𝔱 : Submodule ℚ (Fin n → ℚ)} (ht : ∀ a, a ∈ 𝔱 ↔ δ *ᵥ a = a)
    {x : Fin n → ℝ} (hx : x ∈ aux_sym_4713 𝔱) : aux_sym_9784.aux_sym_7769 δ *ᵥ aux_sym_135 x = aux_sym_135 x := by
  induction hx using Submodule.span_induction with
  | mem v aux_sym_6589 =>
    obtain ⟨a, ha, rfl⟩ := aux_sym_6589
    have e : aux_sym_135 (aux_sym_8218 a) = aux_sym_9784.aux_decl_38 a := rfl
    rw [e, aux_sym_9784.aux_eq_lem_11105, (ht a).1 ha]
  | zero =>
    have e : aux_sym_135 (0 : Fin n → ℝ) = 0 := by funext i; simp [aux_sym_135]
    rw [e, mulVec_zero]
  | add u v _ _ hu aux_sym_6589 => rw [aux_sym_9784.aux_eq_lem_9622, mulVec_add, hu, aux_sym_6589]
  | smul a v _ aux_sym_6589 => rw [aux_sym_9784.complex_eq_lem_524, mulVec_smul, aux_sym_6589]

theorem aux_lem_15653 : polyComplexDef_4 := by
  intro D hS
  refine ⟨2 * D.n ^ 2 + 1, ?_⟩
  intro y U t E x 𝔱 δ hT
  obtain ⟨⟨hadm, aux_sym_4296, h_step_48150⟩, ⟨hhom, ⟨N, h_step_55487, h_step_30864⟩, hsep, hreg⟩, -⟩ := hT
  have hn : 0 < D.n := Nat.pos_of_ne_zero fun h => hS.1 (funext fun i => absurd i.2 (by omega))
  have hk : (aux_sym_9261 D.L ℚ).det ≠ 0 := det_ne_zero_lem_7 D.mem
  have aux_sym_7198 : (aux_sym_9261 D.L ℂ).det ≠ 0 := det_ne_zero_lem_7 D.mem
  obtain ⟨aux_sym_6804, aux_sym_6395, A, -, hA, -⟩ := h_step_30864
  have hs : aux_sym_9784.AuxStruct23 D.L δ 𝔱 := ⟨hk, hhom.1, aux_sym_6395, h_step_48150, aux_sym_4296, hsep, hreg, hn⟩
  have hxp : x ∈ aux_sym_8060 D.L := connectedComponentIn_subset _ _ hadm.1
  have hfix := aux_sym_9784.aux_sym_35 h_step_48150 hadm.2.2
  have hu : ∀ l ∈ aux_sym_9784.aux_sym_251 δ, ‖l‖ = 1 := fun l hl => by
    obtain ⟨v, aux_sym_10642, aux_sym_6589⟩ := aux_sym_9784.aux_ne_zero_lem_742 δ hl
    exact aux_sym_9784.aux_lem_548 hs x hxp hfix aux_sym_10642 aux_sym_6589
  have hy : aux_sym_9784.aux_sym_10496 D.L δ 𝔱 := ⟨hs, aux_sym_7198, hu⟩
  obtain ⟨r, hr0, h_step_48368, h_step_1802⟩ := aux_sym_9784.aux_sym_81 hA aux_sym_6804 hsep hn hu
  have aux_sym_8921 : (minpoly ℚ δ).natDegree ≤ D.n := by
    have hd := minpoly.dvd ℚ δ (Matrix.aeval_self_charpoly δ)
    have := natDegree_le_of_dvd hd (Matrix.charpoly_monic δ).ne_zero
    rwa [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at this
  have hK : ∀ μ ∈ aux_sym_9784.aux_sym_251 δ, μ ∈ (IntermediateField.adjoin ℚ ((minpoly ℚ δ).rootSet ℂ)).toSubfield :=
    fun μ h => aux_sym_9784.intermediate_field_complex_mem_lem_5 μ h
  have hst : ∀ i, (aux_sym_9784.aux_decl_188 (aux_sym_9784.aux_sym_7769 δ) (aux_sym_9784.aux_sym_251 δ) (aux_sym_9784.lam δ i)).map star =
      aux_sym_9784.aux_decl_188 (aux_sym_9784.aux_sym_7769 δ) (aux_sym_9784.aux_sym_251 δ) (aux_sym_9784.lam δ (aux_sym_9784.aux_sym_6568 δ i)) := by
    intro i
    rw [show (aux_sym_9784.aux_decl_188 (aux_sym_9784.aux_sym_7769 δ) (aux_sym_9784.aux_sym_251 δ) (aux_sym_9784.lam δ i)).map star =
      (aux_sym_9784.aux_decl_188 (aux_sym_9784.aux_sym_7769 δ) (aux_sym_9784.aux_sym_251 δ) (aux_sym_9784.lam δ i)).map (starRingAut : ℂ ≃+* ℂ) from rfl, aux_sym_9784.eq_of_ring_hom_complex_lem_3 hs _ (aux_sym_9784.mem_of_card_lem i),
      aux_sym_9784.eq_of_card_lem_2 hy]
    rfl
  refine ⟨aux_sym_9784.R hy, N * r, ?_, ⟨⟨hadm, Nat.mul_pos aux_sym_6804 hr0, aux_sym_9784.aux_decl_411 hy D.mem⟩, fun i => ?_, ?_⟩, aux_sym_8921, ?_⟩
  · have hr' : r ≤ (2 * N) ^ ((aux_sym_9784.aux_sym_251 δ).card * (aux_sym_9784.aux_sym_251 δ).card) := by exact_mod_cast h_step_48368
    have hd : (aux_sym_9784.aux_sym_251 δ).card ≤ D.n := by rw [aux_sym_9784.poly_card_eq_lem_6 δ hsep]; exact     aux_sym_8921
    have h2 : 2 * N ≤ (E + 2) ^ 2 := by nlinarith
    have h3 : (2 * N) ^ ((aux_sym_9784.aux_sym_251 δ).card * (aux_sym_9784.aux_sym_251 δ).card) ≤ ((E + 2) ^ 2) ^ (D.n * D.n) :=
      le_trans (Nat.pow_le_pow_left h2 _) (Nat.pow_le_pow_right (by positivity)           (Nat.mul_le_mul hd hd))
    calc N * r ≤ (E + 2) * ((E + 2) ^ 2) ^ (D.n * D.n) := Nat.mul_le_mul                  (by omega) (hr'.trans h3)
      _ = (E + 2) ^ (2 * D.n ^ 2 + 1) := by rw [← pow_mul, pow_succ'];                    ring_nf
  · refine ⟨aux_sym_9784.complex_mem_lem_12 _, fun p j => ?_, fun p j => aux_sym_9784.mem_of_subfield_complex_lem_13 _ hK (aux_sym_9784.mem_of_card_lem i) p j, fun j => aux_sym_9784.mem_of_subfield_complex_lem_6 _ hK i j, hst i,
      fun σ => ?_⟩
    · show IsIntegral ℤ ((((N * r : ℕ) : ℂ) • aux_sym_9784.aux_decl_188 (aux_sym_9784.aux_sym_7769 δ) (aux_sym_9784.aux_sym_251 δ) (aux_sym_9784.lam δ i)) p j)
      rw [Matrix.smul_apply, smul_eq_mul, Nat.cast_mul, mul_assoc]
      have h_step_25440 : IsIntegral ℤ (N : ℂ) := by simpa using (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := (N : ℤ)))
      exact h_step_25440.mul (h_step_1802 _ (aux_sym_9784.mem_of_card_lem i) p j)
    · have hσ : σ (aux_sym_9784.lam δ i) ∈ aux_sym_9784.AuxNs238 δ := by
        refine Finset.mem_erase.2 ⟨fun h => aux_sym_9784.ne_of_card_lem_7 i (σ.injective (h.trans (map_one σ).symm)), ?_⟩
        exact aux_sym_9784.mem_of_ring_hom_lem_34 σ.toRingHom (aux_sym_9784.mem_of_card_lem i)
      obtain ⟨j, hj⟩ := aux_sym_9784.eq_of_complex_lem_783 hσ
      refine ⟨j, ?_⟩
      show (aux_sym_9784.aux_decl_188 (aux_sym_9784.aux_sym_7769 δ) (aux_sym_9784.aux_sym_251 δ) (aux_sym_9784.lam δ i)).map σ = aux_sym_9784.aux_decl_188 (aux_sym_9784.aux_sym_7769 δ) (aux_sym_9784.aux_sym_251 δ) (aux_sym_9784.lam δ j)
      rw [aux_sym_9784.eq_of_ring_hom_complex_lem_3 hs σ (aux_sym_9784.mem_of_card_lem i), ← hj]
  · intro c a ha hz
    exact aux_sym_9784.aux_sym_8744 (aux_sym_9784.R hy) D.mem (fun i => aux_sym_9784.eq_of_card_lem_28 hy i) hst _ (fun i p j => aux_sym_9784.mem_of_subfield_complex_lem_13 _ hK (aux_sym_9784.mem_of_card_lem i) p j) c a ha hz
  · intro χ hχ
    rw [aux_sym_9784.complex_eq_lem_582, Finset.mem_coe] at hχ
    refine ⟨?_, hu χ hχ⟩
    rw [Nat.cast_mul, mul_comm (N : ℂ), mul_assoc]
    have hri : IsIntegral ℤ (r : ℂ) := by simpa using (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := (r : ℤ)))
    exact hri.mul (aux_sym_9784.aux_lem_24421 hA hχ)

end Main

end aux_sym_6671.aux_sym_6929
