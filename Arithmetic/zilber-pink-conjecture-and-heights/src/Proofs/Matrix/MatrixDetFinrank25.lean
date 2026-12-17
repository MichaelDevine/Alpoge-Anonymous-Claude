import Mathlib
import Proofs.Galois.GaloisIntermediateFieldNumberField56

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.aux_sym_3065
open Matrix LieModule LieAlgebra aux_sym_6671.L
open aux_sym_6929 (aux_sym_10453 AuxNs2394)
open aux_sym_2639 (aux_sym_6650 aux_sym_9307)
open LieAlgebra.IsKilling

section h_step_11207
variable {n : ℕ} (L : MatrixSumStruct n)

def AuxNs613 (_L : MatrixSumStruct n) : Type := Fin n → ℂ
instance AuxNs613.h_step_29180 : AddCommGroup (AuxNs613 L) := inferInstanceAs (AddCommGroup (Fin n → ℂ))
instance AuxNs613.aux_lem_87 : Module ℂ (AuxNs613 L) := inferInstanceAs (Module ℂ (Fin n → ℂ))
instance AuxNs613.aux_decl_204 : FiniteDimensional ℂ (AuxNs613 L) := inferInstanceAs (FiniteDimensional ℂ (Fin n → ℂ))
def AuxNs613.v : AuxNs613 L ≃ₗ[ℂ] (Fin n → ℂ) := LinearEquiv.refl ℂ (Fin n → ℂ)
instance AuxNs613.aux_sym_8942 : LieRing (AuxNs613 L) :=
  { AuxNs613.h_step_29180 L with
    bracket := fun x y => (AuxNs613.v L).symm (ad L ℂ (AuxNs613.v L x) *ᵥ AuxNs613.v L y)
    add_lie := fun x y z => by
      apply (AuxNs613.v L).injective
      simp only [map_add, LinearEquiv.apply_symm_apply, aux_sym_5935, add_mulVec]
    lie_add := fun x y z => by
      apply (AuxNs613.v L).injective
      simp only [map_add, LinearEquiv.apply_symm_apply, mulVec_add]
    lie_self := fun x => by
      apply (AuxNs613.v L).injective
      simp only [map_zero, aux_sym_6513]
    leibniz_lie := fun x y z => by
      apply (AuxNs613.v L).injective
      simp only [map_add, LinearEquiv.apply_symm_apply]
      exact aux_sym_211 (L := L) _ _ _ }
instance AuxNs613.la : LieAlgebra ℂ (AuxNs613 L) :=
  { AuxNs613.aux_lem_87 L with
    lie_smul := fun c x y => by
      apply (AuxNs613.v L).injective
      show AuxNs613.v L ((AuxNs613.v L).symm (ad L ℂ (AuxNs613.v L x) *ᵥ AuxNs613.v L (c • y))) =
        AuxNs613.v L (c • (AuxNs613.v L).symm (ad L ℂ (AuxNs613.v L x) *ᵥ AuxNs613.v L y))
      simp only [map_smul, LinearEquiv.apply_symm_apply, mulVec_smul] }

theorem AuxNs613.aux_sym_1028 (x y : AuxNs613 L) : AuxNs613.v L ⁅x, y⁆ = ad L ℂ (AuxNs613.v L x) *ᵥ AuxNs613.v L y :=
  LinearEquiv.apply_symm_apply _ _

variable {L}
def AuxNs4894 (e : aux_sym_5046 n ℂ) (he : ∀ a, e *ᵥ a = a → ad L ℂ a * e = e * ad L ℂ a) : LieSubalgebra ℂ (AuxNs613 L) where
  carrier := {x | e *ᵥ AuxNs613.v L x = AuxNs613.v L x}
  add_mem' := fun {a b} ha hb => by
    show e *ᵥ AuxNs613.v L (a + b) = AuxNs613.v L (a + b)
    rw [map_add, mulVec_add, ha, hb]
  zero_mem' := by
    show e *ᵥ AuxNs613.v L 0 = AuxNs613.v L 0
    rw [map_zero, mulVec_zero]
  smul_mem' := fun c x hx => by
    show e *ᵥ AuxNs613.v L (c • x) = AuxNs613.v L (c • x)
    rw [map_smul, mulVec_smul, hx]
  lie_mem' := fun {a b} ha hb => by
    show e *ᵥ AuxNs613.v L ⁅a, b⁆ = AuxNs613.v L ⁅a, b⁆
    rw [AuxNs613.aux_sym_1028, mulVec_mulVec, ← he _ ha, ← mulVec_mulVec, hb]

theorem AuxNs4894.aux_sym_208 {e : aux_sym_5046 n ℂ} (he : ∀ a, e *ᵥ a = a → ad L ℂ a * e = e * ad L ℂ a) (x : AuxNs613 L) :
    x ∈ AuxNs4894 e he ↔ e *ᵥ AuxNs613.v L x = AuxNs613.v L x := Iff.rfl

theorem AuxNs406.eq_of_linear_map_complex_lem_11 {e : aux_sym_5046 n ℂ} (h2 : e * e = e) {x : Fin n → ℂ} (hx : x ∈ LinearMap.range e.mulVecLin) :
    e *ᵥ x = x := by
  obtain ⟨y, rfl⟩ := hx
  simp only [Matrix.mulVecLin_apply, mulVec_mulVec, h2]

theorem AuxNs406.linear_map_mem_of_complex_lem_2 {e : aux_sym_5046 n ℂ} {x : Fin n → ℂ} (hx : e *ᵥ x = x) : x ∈ LinearMap.range e.mulVecLin :=
  ⟨x, hx⟩

theorem AuxNs4894.aux_decl_326 {e : aux_sym_5046 n ℂ} (hs : aux_sym_10453 L e) : LieAlgebra.IsSimple ℂ (AuxNs4894 e hs.2.2.1) := by
  obtain ⟨h1, -, h3, ⟨a, ha⟩, h5⟩ := hs
  refine ⟨fun I => ?_, ?_⟩
  · let V : Submodule ℂ (Fin n → ℂ) := (I : Submodule ℂ (AuxNs4894 e h3)).map ((AuxNs613.v L).toLinearMap ∘ₗ (AuxNs4894 e h3).toSubmodule.subtype)
    have hV : V ≤ LinearMap.range e.mulVecLin := by
      rintro _ ⟨x, -, rfl⟩
      exact AuxNs406.linear_map_mem_of_complex_lem_2 x.2
    have hinv : ∀ b, ∀ y ∈ V, ad L ℂ (e *ᵥ b) *ᵥ y ∈ V := by
      rintro b _ ⟨x, hx, rfl⟩
      have hb : (AuxNs613.v L).symm (e *ᵥ b) ∈ AuxNs4894 e h3 := by
        show e *ᵥ AuxNs613.v L ((AuxNs613.v L).symm (e *ᵥ b)) = AuxNs613.v L ((AuxNs613.v L).symm (e *ᵥ b))
        rw [LinearEquiv.apply_symm_apply, mulVec_mulVec, h1]
      refine ⟨⁅(⟨_, hb⟩ : AuxNs4894 e h3), x⁆, I.lie_mem hx, ?_⟩
      show AuxNs613.v L ⁅(AuxNs613.v L).symm (e *ᵥ b), (x : AuxNs613 L)⁆ = _
      rw [AuxNs613.aux_sym_1028, LinearEquiv.apply_symm_apply]
      rfl
    rcases h5 V hV hinv with h | h
    · left
      rw [eq_bot_iff]
      intro x hx
      have : AuxNs613.v L x.1 ∈ V := ⟨x, hx, rfl⟩
      rw [h, Submodule.mem_bot] at this
      rw [LieSubmodule.mem_bot]
      exact Subtype.ext ((AuxNs613.v L).injective (by simpa using this))
    · right
      rw [eq_top_iff]
      intro x _
      have : AuxNs613.v L x.1 ∈ V := by rw [h]; exact AuxNs406.linear_map_mem_of_complex_lem_2 x.2
      obtain ⟨y, hy, hxy⟩ := this
      have : y = x := Subtype.ext ((AuxNs613.v L).injective hxy)
      exact this ▸ hy
  · intro hab
    apply ha
    have key : ∀ u : Fin n → ℂ, ad L ℂ (e *ᵥ a) *ᵥ (e *ᵥ u) = 0 := by
      intro u
      have hx : (AuxNs613.v L).symm (e *ᵥ a) ∈ AuxNs4894 e h3 := by
        show e *ᵥ AuxNs613.v L ((AuxNs613.v L).symm (e *ᵥ a)) = _
        rw [LinearEquiv.apply_symm_apply, mulVec_mulVec, h1]
      have hy : (AuxNs613.v L).symm (e *ᵥ u) ∈ AuxNs4894 e h3 := by
        show e *ᵥ AuxNs613.v L ((AuxNs613.v L).symm (e *ᵥ u)) = _
        rw [LinearEquiv.apply_symm_apply, mulVec_mulVec, h1]
      have := congrArg (fun z : AuxNs4894 e h3 => AuxNs613.v L z.1) (hab.trivial ⟨_, hx⟩ ⟨_, hy⟩)
      simp only [LieSubalgebra.coe_bracket, AuxNs613.aux_sym_1028, LinearEquiv.apply_symm_apply] at this
      simpa using this
    refine Matrix.toLin'.injective (LinearMap.ext fun u => ?_)
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, ← mulVec_mulVec, key u, zero_mulVec]

theorem AuxNs406.aux_sym_9323 {A : aux_sym_5046 n ℂ} (hA : (minpoly ℂ A).Separable) {x : Fin n → ℂ} (h : A *ᵥ (A *ᵥ x) = 0) :
    A *ᵥ x = 0 := by
  have hf : Module.End.IsSemisimple (Matrix.toLin' A) := by
    apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero hA.squarefree
    have := minpoly.aeval ℂ (Matrix.toLin' A)
    rwa [Matrix.minpoly_toLin'] at this
  have hx : x ∈ Module.End.genEigenspace (Matrix.toLin' A) 0 ((2 : ℕ) : ℕ∞) := by
    rw [Module.End.mem_genEigenspace_nat]
    simpa [pow_two, Matrix.toLin'_apply] using h
  rw [hf.isFinitelySemisimple.genEigenspace_eq_eigenspace 0 (by exact_mod_cast (two_pos : 0 < 2)), Module.End.mem_eigenspace_iff] at hx
  simpa [Matrix.toLin'_apply] using hx

end h_step_11207

section h_step_30349
variable {n : ℕ} {L : MatrixSumStruct n} {e : aux_sym_5046 n ℂ} {𝔰 : aux_sym_6650 n ℂ}

abbrev complexDef_394 (hs : aux_sym_10453 L e) : LieSubalgebra ℂ (AuxNs613 L) := AuxNs4894 e hs.2.2.1

theorem AuxNs406.eq_of_complex_lem_243 (hc : aux_sym_7490 L e 𝔰) {b : Fin n → ℂ} (hb : b ∈ 𝔰) : e *ᵥ b = b := ((hc.1 b).1 hb).1

def AuxNs2349 (hs : aux_sym_10453 L e) (hc : aux_sym_7490 L e 𝔰) : LieSubalgebra ℂ (complexDef_394 hs) where
  carrier := {x | AuxNs613.v L x.1 ∈ 𝔰}
  add_mem' := fun {a b} ha hb => by
    change AuxNs613.v L (a.1 + b.1) ∈ 𝔰
    rw [map_add]; exact 𝔰.add_mem ha hb
  zero_mem' := by
    change AuxNs613.v L (0 : AuxNs613 L) ∈ 𝔰
    rw [map_zero]; exact 𝔰.zero_mem
  smul_mem' := fun c x hx => by
    change AuxNs613.v L (c • x.1) ∈ 𝔰
    rw [map_smul]; exact 𝔰.smul_mem c hx
  lie_mem' := fun {a b} ha hb => by
    change AuxNs613.v L ⁅a.1, b.1⁆ ∈ 𝔰
    rw [AuxNs613.aux_sym_1028, ((hc.1 _).1 hb).2 _ ha]; exact 𝔰.zero_mem

theorem AuxNs2349.aux_sym_208 (hs : aux_sym_10453 L e) (hc : aux_sym_7490 L e 𝔰) (x : complexDef_394 hs) : x ∈ AuxNs2349 hs hc ↔ AuxNs613.v L x.1 ∈ 𝔰 := Iff.rfl

instance AuxNs2349.aux_sym_1303 (hs : aux_sym_10453 L e) (hc : aux_sym_7490 L e 𝔰) : IsLieAbelian (AuxNs2349 hs hc) :=
  ⟨fun a b => by
    apply Subtype.ext; apply Subtype.ext
    change ⁅a.1.1, b.1.1⁆ = (0 : AuxNs613 L)
    apply (AuxNs613.v L).injective
    rw [AuxNs613.aux_sym_1028, ((hc.1 _).1 (show AuxNs613.v L b.1.1 ∈ 𝔰 from b.2)).2 _ (show AuxNs613.v L a.1.1 ∈ 𝔰 from a.2), map_zero]⟩

theorem AuxNs2349.aux_sym_5874 (hs : aux_sym_10453 L e) (hc : aux_sym_7490 L e 𝔰) : (AuxNs2349 hs hc).IsCartanSubalgebra := by
  refine ⟨inferInstance, le_antisymm ?_ (LieSubalgebra.le_normalizer _)⟩
  intro x hx
  rw [LieSubalgebra.mem_normalizer_iff] at hx
  change AuxNs613.v L x.1 ∈ 𝔰
  have hxf : e *ᵥ AuxNs613.v L x.1 = AuxNs613.v L x.1 := x.2
  refine (hc.1 _).2 ⟨hxf, fun s hs' => ?_⟩
  have aux_sym_9274 : e *ᵥ s = s := AuxNs406.eq_of_complex_lem_243 hc hs'
  let y : complexDef_394 hs := ⟨(AuxNs613.v L).symm s, by
    change e *ᵥ AuxNs613.v L ((AuxNs613.v L).symm s) = AuxNs613.v L ((AuxNs613.v L).symm s)
    rw [LinearEquiv.apply_symm_apply]; exact aux_sym_9274⟩
  have hy : y ∈ AuxNs2349 hs hc := by
    change AuxNs613.v L ((AuxNs613.v L).symm s) ∈ 𝔰
    rw [LinearEquiv.apply_symm_apply]; exact hs'
  have h1 : ad L ℂ s *ᵥ AuxNs613.v L x.1 ∈ 𝔰 := by
    have := hx y hy
    change AuxNs613.v L ⁅x.1, (AuxNs613.v L).symm s⁆ ∈ 𝔰 at this
    rw [AuxNs613.aux_sym_1028, LinearEquiv.apply_symm_apply, aux_eq_lem_10312] at this
    simpa using 𝔰.neg_mem this
  have hA : ∀ v, (ad L ℂ s * e) *ᵥ v = ad L ℂ s *ᵥ (e *ᵥ v) := fun v => (mulVec_mulVec _ _ _).symm
  have h2 : (ad L ℂ s * e) *ᵥ ((ad L ℂ s * e) *ᵥ AuxNs613.v L x.1) = 0 := by
    rw [hA, hA, hxf, AuxNs406.eq_of_complex_lem_243 hc h1, ((hc.1 _).1 h1).2 s hs']
  have h3 := AuxNs406.aux_sym_9323 (hc.2 s hs') h2
  rwa [hA, hxf] at h3

theorem AuxNs406.aux_sym_7358 (hs : aux_sym_10453 L e) (hc : aux_sym_7490 L e 𝔰) (h : AuxNs2349 hs hc) (z : ℂ) (W : complexDef_394 hs) (hW : W ≠ 0)
    (hz : ⁅(h : complexDef_394 hs), W⁆ = z • W) : ∃ χ : Weight ℂ (AuxNs2349 hs hc) (complexDef_394 hs), χ h = z := by
  haveI := AuxNs4894.aux_decl_326 hs
  haveI := AuxNs2349.aux_sym_5874 hs hc
  by_contra aux_sym_8036
  push Not at aux_sym_8036
  have hmem : W ∈ genWeightSpaceOf (complexDef_394 hs) z h := by
    rw [mem_genWeightSpaceOf]
    refine ⟨1, ?_⟩
    rw [pow_one, LinearMap.sub_apply, LieModule.toEnd_apply_apply, LinearMap.smul_apply, Module.End.one_apply,
      LieSubalgebra.coe_bracket_of_module, hz, sub_self]
  have htop : (⊤ : LieSubmodule ℂ (AuxNs2349 hs hc) (complexDef_394 hs)) ≤
      ⨆ μ, ⨆ (_ : μ ≠ z), genWeightSpaceOf (complexDef_394 hs) μ h := by
    rw [← iSup_genWeightSpace_eq_top']
    exact iSup_le fun χ => le_trans (genWeightSpace_le_genWeightSpaceOf (complexDef_394 hs) h χ)
      (le_iSup₂_of_le (χ h) (aux_sym_8036 χ) le_rfl)
  have hd := iSupIndep_genWeightSpaceOf (R := ℂ) (L := AuxNs2349 hs hc) (M := complexDef_394 hs) h z
  have h0 : W ∈ (⊥ : LieSubmodule ℂ (AuxNs2349 hs hc) (complexDef_394 hs)) :=
    hd.le_bot ((LieSubmodule.mem_inf _ _ _).2 ⟨hmem, htop (LieSubmodule.mem_top W)⟩)
  exact hW ((LieSubmodule.mem_bot W).1 h0)

theorem AuxNs406.mem_of_complex_lem_111 (hs : aux_sym_10453 L e) (hc : aux_sym_7490 L e 𝔰) [LieAlgebra.IsSimple ℂ (complexDef_394 hs)] [(AuxNs2349 hs hc).IsCartanSubalgebra]
    (α : Weight ℂ (AuxNs2349 hs hc) (complexDef_394 hs)) :
    AuxNs613.v L ((coroot α : AuxNs2349 hs hc) : complexDef_394 hs).1 ∈ aux_sym_273 L e 𝔰 := by
  refine ⟨(coroot α).2, fun z hz => ?_⟩
  have hcf : e *ᵥ AuxNs613.v L ((coroot α : AuxNs2349 hs hc) : complexDef_394 hs).1 = AuxNs613.v L ((coroot α : AuxNs2349 hs hc) : complexDef_394 hs).1 :=
    ((coroot α : AuxNs2349 hs hc) : complexDef_394 hs).2
  set c := AuxNs613.v L ((coroot α : AuxNs2349 hs hc) : complexDef_394 hs).1 with h_step_47321
  rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hz
  obtain ⟨w, hw⟩ := hz.exists_hasEigenvector
  have hw1 : (ad L ℂ c * e) *ᵥ w = z • w := by simpa [Matrix.toLin'_apply] using hw.apply_eq_smul
  by_cases h_step_18726 : z = 0
  · exact ⟨0, by simp [h_step_18726]⟩
  have hwe : e *ᵥ w = w := by
    have hww : w = z⁻¹ • ((ad L ℂ c * e) *ᵥ w) := by rw [hw1, smul_smul, inv_mul_cancel₀ h_step_18726, one_smul]
    rw [hww, mulVec_smul, mulVec_mulVec, ← mul_assoc, ← hs.2.2.1 c hcf, mul_assoc, hs.1]
  let W : complexDef_394 hs := ⟨(AuxNs613.v L).symm w, by
    change e *ᵥ AuxNs613.v L ((AuxNs613.v L).symm w) = AuxNs613.v L ((AuxNs613.v L).symm w)
    rw [LinearEquiv.apply_symm_apply]; exact hwe⟩
  have hW : W ≠ 0 := by
    intro h0
    apply hw.2
    have := congrArg (fun x : complexDef_394 hs => AuxNs613.v L x.1) h0
    simpa [W] using this
  have hb : ⁅((coroot α : AuxNs2349 hs hc) : complexDef_394 hs), W⁆ = z • W := by
    apply Subtype.ext
    apply (AuxNs613.v L).injective
    change AuxNs613.v L ⁅((coroot α : AuxNs2349 hs hc) : complexDef_394 hs).1, (AuxNs613.v L).symm w⁆ = AuxNs613.v L (z • (AuxNs613.v L).symm w)
    rw [AuxNs613.aux_sym_1028, map_smul, LinearEquiv.apply_symm_apply, ← h_step_47321, ← hw1, ← mulVec_mulVec, hwe]
  obtain ⟨χ, hχ⟩ := AuxNs406.aux_sym_7358 hs hc (coroot α) z W hW hb
  refine ⟨(chainLength α χ - 2 * chainTopCoeff α χ : ℤ), ?_⟩
  rw [← hχ, apply_coroot_eq_cast']
  push_cast; rfl

theorem AuxNs406.aux_decl_369 (hs : aux_sym_10453 L e) (hc : aux_sym_7490 L e 𝔰) : 𝔰 ≤ Submodule.span ℂ (aux_sym_273 L e 𝔰) := by
  haveI := AuxNs4894.aux_decl_326 hs
  haveI := AuxNs2349.aux_sym_5874 hs hc
  intro t ht
  have htf : e *ᵥ t = t := AuxNs406.eq_of_complex_lem_243 hc ht
  let t' : AuxNs2349 hs hc := ⟨⟨(AuxNs613.v L).symm t, by
    change e *ᵥ AuxNs613.v L ((AuxNs613.v L).symm t) = AuxNs613.v L ((AuxNs613.v L).symm t)
    rw [LinearEquiv.apply_symm_apply]; exact htf⟩, by
    change AuxNs613.v L ((AuxNs613.v L).symm t) ∈ 𝔰
    rw [LinearEquiv.apply_symm_apply]; exact ht⟩
  have h1 : t' ∈ Submodule.span ℂ (Set.range (rootSystem (AuxNs2349 hs hc)).coroot) := by
    rw [RootPairing.IsRootSystem.span_coroot_eq_top]; exact Submodule.mem_top
  let f : AuxNs2349 hs hc →ₗ[ℂ] Fin n → ℂ :=
    (AuxNs613.v L).toLinearMap ∘ₗ (complexDef_394 hs).toSubmodule.subtype ∘ₗ (AuxNs2349 hs hc).toSubmodule.subtype
  have h2 := Submodule.apply_mem_span_image_of_mem_span f h1
  refine Submodule.span_mono ?_ h2
  rintro _ ⟨_, ⟨α, rfl⟩, rfl⟩
  exact AuxNs406.mem_of_complex_lem_111 hs hc α.1

end h_step_30349

section h_step_14880
variable {n : ℕ} {L : MatrixSumStruct n} {e : aux_sym_5046 n ℂ} {𝔰 : aux_sym_6650 n ℂ}

def AuxNs4674 (L : MatrixSumStruct n) (e g : aux_sym_5046 n ℂ) : Prop := IsUnit g ∧ g * e = e * g ∧
  ∀ a b : Fin n → ℂ, e *ᵥ a = a → e *ᵥ b = b → g *ᵥ (ad L ℂ a *ᵥ b) = ad L ℂ (g *ᵥ a) *ᵥ (g *ᵥ b)

theorem AuxNs4674.of_complex_lem_110 {g : aux_sym_5046 n ℂ} (hg : aux_sym_10419 L e g) : AuxNs4674 L e g := by
  refine ⟨hg.1, hg.2.1, fun a b ha hb => ?_⟩
  have := congrArg (· *ᵥ b) (hg.2.2 a)
  simp only [← mulVec_mulVec] at this
  rwa [ha, hb] at this

theorem AuxNs4674.aux_sym_62 : AuxNs4674 L e 1 := ⟨isUnit_one, by rw [one_mul, mul_one], fun a b _ _ => by simp only [one_mulVec]⟩

theorem AuxNs4674.mul {g g' : aux_sym_5046 n ℂ} (h : AuxNs4674 L e g) (h' : AuxNs4674 L e g') : AuxNs4674 L e (g * g') := by
  refine ⟨h.1.mul h'.1, by rw [mul_assoc, h'.2.1, ← mul_assoc, h.2.1, mul_assoc], fun a b ha hb => ?_⟩
  have ha' : e *ᵥ (g' *ᵥ a) = g' *ᵥ a := by rw [mulVec_mulVec, ← h'.2.1, ← mulVec_mulVec, ha]
  have hb' : e *ᵥ (g' *ᵥ b) = g' *ᵥ b := by rw [mulVec_mulVec, ← h'.2.1, ← mulVec_mulVec, hb]
  calc (g * g') *ᵥ (ad L ℂ a *ᵥ b) = g *ᵥ (g' *ᵥ (ad L ℂ a *ᵥ b)) := (mulVec_mulVec _ _ _).symm
    _ = g *ᵥ (ad L ℂ (g' *ᵥ a) *ᵥ (g' *ᵥ b)) := by rw [h'.2.2 a b ha hb]
    _ = ad L ℂ (g *ᵥ (g' *ᵥ a)) *ᵥ (g *ᵥ (g' *ᵥ b)) := h.2.2 _ _ ha' hb'
    _ = ad L ℂ ((g * g') *ᵥ a) *ᵥ ((g * g') *ᵥ b) := by
      rw [← mulVec_mulVec (M := g) (N := g') a, ← mulVec_mulVec (M := g) (N := g') b]

theorem AuxNs4674.of_complex_lem_77 {g : aux_sym_5046 n ℂ} (hg : g ∈ AuxNs2478 L e) : AuxNs4674 L e g := by
  induction hg using Submonoid.closure_induction with
  | mem x hx => exact AuxNs4674.of_complex_lem_110 hx.1
  | one => exact AuxNs4674.aux_sym_62
  | mul x y _ _ hx hy => exact hx.mul hy

theorem AuxNs4674.aux_decl_130 {g : aux_sym_5046 n ℂ} (h : AuxNs4674 L e g) : g * g⁻¹ = 1 ∧ g⁻¹ * g = 1 ∧ g⁻¹ * e = e * g⁻¹ := by
  have hd := (Matrix.isUnit_iff_isUnit_det g).1 h.1
  have h1 : g * g⁻¹ = 1 := Matrix.mul_nonsing_inv g hd
  have h2 : g⁻¹ * g = 1 := Matrix.nonsing_inv_mul g hd
  refine ⟨h1, h2, ?_⟩
  calc g⁻¹ * e = g⁻¹ * e * (g * g⁻¹) := by rw [h1, mul_one]
    _ = g⁻¹ * (g * e) * g⁻¹ := by rw [h.2.1]; simp only [mul_assoc]
    _ = e * g⁻¹ := by rw [← mul_assoc g⁻¹ g e, h2, one_mul]

theorem AuxNs406.aux_sym_110 {g : aux_sym_5046 n ℂ} (hp : AuxNs4674 L e g) {a b : Fin n → ℂ} (ha : e *ᵥ a = a) (hb : e *ᵥ b = b) :
    ad L ℂ a *ᵥ (g⁻¹ *ᵥ b) = g⁻¹ *ᵥ (ad L ℂ (g *ᵥ a) *ᵥ b) := by
  obtain ⟨h1, h2, h3⟩ := hp.aux_decl_130
  have hb' : e *ᵥ (g⁻¹ *ᵥ b) = g⁻¹ *ᵥ b := by rw [mulVec_mulVec, ← h3, ← mulVec_mulVec, hb]
  have := hp.2.2 a _ ha hb'
  rw [mulVec_mulVec (M := g) (N := g⁻¹), h1, one_mulVec] at this
  rw [← this, mulVec_mulVec (M := g⁻¹) (N := g), h2, one_mulVec]

def AuxNs406.aux_sym_41 (hs : aux_sym_10453 L e) (hc : aux_sym_7490 L e 𝔰) (ω : aux_sym_5046 n ℂ) (hω : ∀ t ∈ 𝔰, ω *ᵥ t ∈ 𝔰) (h : AuxNs2349 hs hc) : AuxNs2349 hs hc :=
  ⟨⟨(AuxNs613.v L).symm (ω *ᵥ AuxNs613.v L h.1.1), by
    change e *ᵥ AuxNs613.v L ((AuxNs613.v L).symm (ω *ᵥ AuxNs613.v L h.1.1)) = AuxNs613.v L ((AuxNs613.v L).symm (ω *ᵥ AuxNs613.v L h.1.1))
    rw [LinearEquiv.apply_symm_apply]; exact AuxNs406.eq_of_complex_lem_243 hc (hω _ h.2)⟩, by
    change AuxNs613.v L ((AuxNs613.v L).symm (ω *ᵥ AuxNs613.v L h.1.1)) ∈ 𝔰
    rw [LinearEquiv.apply_symm_apply]; exact hω _ h.2⟩

theorem AuxNs406.eq_of_complex_lem_1072 (hs : aux_sym_10453 L e) (hc : aux_sym_7490 L e 𝔰) (ω : aux_sym_5046 n ℂ) (hω : ∀ t ∈ 𝔰, ω *ᵥ t ∈ 𝔰) (h : AuxNs2349 hs hc) :
    AuxNs613.v L (AuxNs406.aux_sym_41 hs hc ω hω h).1.1 = ω *ᵥ AuxNs613.v L h.1.1 := LinearEquiv.apply_symm_apply _ _

def AuxNs406.aux_decl_389 (hs : aux_sym_10453 L e) (g : aux_sym_5046 n ℂ) (hg : g * e = e * g) : complexDef_394 hs →ₗ[ℂ] complexDef_394 hs where
  toFun x := ⟨(AuxNs613.v L).symm (g *ᵥ AuxNs613.v L x.1), by
    change e *ᵥ AuxNs613.v L ((AuxNs613.v L).symm (g *ᵥ AuxNs613.v L x.1)) = AuxNs613.v L ((AuxNs613.v L).symm (g *ᵥ AuxNs613.v L x.1))
    rw [LinearEquiv.apply_symm_apply, mulVec_mulVec, ← hg, ← mulVec_mulVec,
      (show e *ᵥ AuxNs613.v L x.1 = AuxNs613.v L x.1 from x.2)]⟩
  map_add' x y := by
    apply Subtype.ext
    change (AuxNs613.v L).symm (g *ᵥ AuxNs613.v L (x.1 + y.1)) =
      (AuxNs613.v L).symm (g *ᵥ AuxNs613.v L x.1) + (AuxNs613.v L).symm (g *ᵥ AuxNs613.v L y.1)
    rw [map_add, mulVec_add, map_add]
  map_smul' c x := by
    apply Subtype.ext
    change (AuxNs613.v L).symm (g *ᵥ AuxNs613.v L (c • x.1)) = c • (AuxNs613.v L).symm (g *ᵥ AuxNs613.v L x.1)
    rw [map_smul, mulVec_smul, map_smul]

theorem AuxNs406.eq_of_complex_lem_244 (hs : aux_sym_10453 L e) (g : aux_sym_5046 n ℂ) (hg : g * e = e * g) (x : complexDef_394 hs) :
    AuxNs613.v L (AuxNs406.aux_decl_389 hs g hg x).1 = g *ᵥ AuxNs613.v L x.1 := LinearEquiv.apply_symm_apply _ _

def AuxNs406.aux_sym_10673 (hs : aux_sym_10453 L e) (hc : aux_sym_7490 L e 𝔰) [(AuxNs2349 hs hc).IsCartanSubalgebra] (g : aux_sym_5046 n ℂ) (hp : AuxNs4674 L e g)
    (hω : ∀ t ∈ 𝔰, g *ᵥ t ∈ 𝔰) (χ : Weight ℂ (AuxNs2349 hs hc) (complexDef_394 hs)) : Weight ℂ (AuxNs2349 hs hc) (complexDef_394 hs) where
  toFun h := χ (AuxNs406.aux_sym_41 hs hc g hω h)
  genWeightSpace_ne_bot' := by
    obtain ⟨v, aux_sym_6589, aux_sym_10642⟩ := χ.exists_ne_zero
    obtain ⟨h1, h2, h3⟩ := hp.aux_decl_130
    intro hbot
    have hmem : AuxNs406.aux_decl_389 hs g⁻¹ h3 v ∈ genWeightSpace (complexDef_394 hs) (fun h => χ (AuxNs406.aux_sym_41 hs hc g hω h)) := by
      rw [mem_genWeightSpace]
      intro h
      obtain ⟨k, hk⟩ := (mem_genWeightSpace _ _ _).1 aux_sym_6589 (AuxNs406.aux_sym_41 hs hc g hω h)
      refine ⟨k, ?_⟩
      have hcomm : (toEnd ℂ (AuxNs2349 hs hc) (complexDef_394 hs) h - χ (AuxNs406.aux_sym_41 hs hc g hω h) • 1) ∘ₗ AuxNs406.aux_decl_389 hs g⁻¹ h3 =
          AuxNs406.aux_decl_389 hs g⁻¹ h3 ∘ₗ (toEnd ℂ (AuxNs2349 hs hc) (complexDef_394 hs) (AuxNs406.aux_sym_41 hs hc g hω h) - χ (AuxNs406.aux_sym_41 hs hc g hω h) • 1) := by
        refine LinearMap.ext fun x => Subtype.ext ?_
        change ad L ℂ (AuxNs613.v L h.1.1) *ᵥ (g⁻¹ *ᵥ AuxNs613.v L x.1) - χ (AuxNs406.aux_sym_41 hs hc g hω h) • (g⁻¹ *ᵥ AuxNs613.v L x.1) =
          g⁻¹ *ᵥ (ad L ℂ (g *ᵥ AuxNs613.v L h.1.1) *ᵥ AuxNs613.v L x.1 - χ (AuxNs406.aux_sym_41 hs hc g hω h) • AuxNs613.v L x.1)
        rw [mulVec_sub, mulVec_smul, AuxNs406.aux_sym_110 hp (show e *ᵥ AuxNs613.v L h.1.1 = AuxNs613.v L h.1.1 from h.1.2)
          (show e *ᵥ AuxNs613.v L x.1 = AuxNs613.v L x.1 from x.2)]
      have := LinearMap.congr_fun (Module.End.commute_pow_left_of_commute hcomm k) v
      rw [LinearMap.comp_apply, LinearMap.comp_apply, hk, map_zero] at this
      exact this
    rw [hbot, LieSubmodule.mem_bot] at hmem
    apply aux_sym_10642
    have hh : g *ᵥ AuxNs613.v L (AuxNs406.aux_decl_389 hs g⁻¹ h3 v).1 = g *ᵥ AuxNs613.v L (0 : complexDef_394 hs).1 := by rw [hmem]
    rw [AuxNs406.eq_of_complex_lem_244, mulVec_mulVec, h1, one_mulVec] at hh
    apply Subtype.ext
    apply (AuxNs613.v L).injective
    rw [hh]
    change g *ᵥ AuxNs613.v L (0 : AuxNs613 L) = AuxNs613.v L (0 : AuxNs613 L)
    rw [map_zero, mulVec_zero]

theorem AuxNs406.det (hs : aux_sym_10453 L e) (hc : aux_sym_7490 L e 𝔰) [LieAlgebra.IsSimple ℂ (complexDef_394 hs)] [(AuxNs2349 hs hc).IsCartanSubalgebra]
    (ω₁ ω₂ : aux_sym_5046 n ℂ) (h₁ : ∀ t ∈ 𝔰, ω₁ *ᵥ t ∈ 𝔰) (h₂ : ∀ t ∈ 𝔰, ω₂ *ᵥ t ∈ 𝔰)
    (h : ∀ (χ : Weight ℂ (AuxNs2349 hs hc) (complexDef_394 hs)) (t : AuxNs2349 hs hc), χ (AuxNs406.aux_sym_41 hs hc ω₁ h₁ t) = χ (AuxNs406.aux_sym_41 hs hc ω₂ h₂ t)) :
    ∀ b ∈ 𝔰, ω₁ *ᵥ b = ω₂ *ᵥ b := by
  intro b hb
  have hbf : e *ᵥ b = b := AuxNs406.eq_of_complex_lem_243 hc hb
  let t : AuxNs2349 hs hc := ⟨⟨(AuxNs613.v L).symm b, by
    change e *ᵥ AuxNs613.v L ((AuxNs613.v L).symm b) = AuxNs613.v L ((AuxNs613.v L).symm b)
    rw [LinearEquiv.apply_symm_apply]; exact hbf⟩, by
    change AuxNs613.v L ((AuxNs613.v L).symm b) ∈ 𝔰
    rw [LinearEquiv.apply_symm_apply]; exact hb⟩
  have aux_sym_3246 : ∀ f : Module.Dual ℂ (AuxNs2349 hs hc), f (AuxNs406.aux_sym_41 hs hc ω₁ h₁ t - AuxNs406.aux_sym_41 hs hc ω₂ h₂ t) = 0 := by
    intro f
    have hf : f ∈ Submodule.span ℂ (Set.range (Weight.toLinear ℂ (AuxNs2349 hs hc) (complexDef_394 hs))) := by
      rw [span_weight_eq_top]; exact Submodule.mem_top
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨χ, rfl⟩ := hx
      rw [map_sub, Weight.toLinear_apply, Weight.toLinear_apply, h χ t, sub_self]
    | zero => exact LinearMap.zero_apply _
    | add x y _ _ hx hy => rw [LinearMap.add_apply, hx, hy, add_zero]
    | smul a x _ hx => rw [LinearMap.smul_apply, hx, smul_zero]
  have hd := (Module.forall_dual_apply_eq_zero_iff ℂ _).1 aux_sym_3246
  have := congrArg (fun x : AuxNs2349 hs hc => AuxNs613.v L x.1.1) (sub_eq_zero.1 hd)
  simp only [AuxNs406.eq_of_complex_lem_1072] at this
  rwa [show AuxNs613.v L t.1.1 = b from LinearEquiv.apply_symm_apply _ _] at this

theorem AuxNs406.aux_le_lem_8183 {k m : ℕ} (h : k ≤ m) : k ^ k ≤ m ^ m := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [Nat.le_zero.1 h]
  · exact (Nat.pow_le_pow_left h k).trans (Nat.pow_le_pow_right hm h)

theorem AuxNs406.card (hs : aux_sym_10453 L e) (hc : aux_sym_7490 L e 𝔰) [LieAlgebra.IsSimple ℂ (complexDef_394 hs)] [(AuxNs2349 hs hc).IsCartanSubalgebra] :
    Fintype.card (Weight ℂ (AuxNs2349 hs hc) (complexDef_394 hs)) ≤ n := by
  classical
  have hind : iSupIndep fun χ : Weight ℂ (AuxNs2349 hs hc) (complexDef_394 hs) =>
      (genWeightSpace (complexDef_394 hs) χ : Submodule ℂ (complexDef_394 hs)) :=
    LieSubmodule.iSupIndep_toSubmodule.2 (iSupIndep_genWeightSpace' ℂ (AuxNs2349 hs hc) (complexDef_394 hs))
  have h1 := hind.subtype_ne_bot_le_finrank
  have h2 : Fintype.card (Weight ℂ (AuxNs2349 hs hc) (complexDef_394 hs)) ≤
      Fintype.card {χ : Weight ℂ (AuxNs2349 hs hc) (complexDef_394 hs) // (genWeightSpace (complexDef_394 hs) χ : Submodule ℂ (complexDef_394 hs)) ≠ ⊥} :=
    Fintype.card_le_of_injective (fun χ => ⟨χ, by simpa using χ.genWeightSpace_ne_bot⟩)
      (fun a b hab => by simpa using congrArg Subtype.val hab)
  have h3 : Module.finrank ℂ (complexDef_394 hs) ≤ n :=
    calc Module.finrank ℂ (complexDef_394 hs) ≤ Module.finrank ℂ (AuxNs613 L) := Submodule.finrank_le (complexDef_394 hs).toSubmodule
      _ = n := Module.finrank_fin_fun ℂ
  omega

theorem AuxNs406.fin (hs : aux_sym_10453 L e) (hc : aux_sym_7490 L e 𝔰) : ∃ s : Finset (aux_sym_5046 n ℂ), s.card ≤ n ^ n ∧ ↑s ⊆ aux_sym_3053 L e 𝔰 ∧
    ∀ ω ∈ aux_sym_3053 L e 𝔰, ∃ ω' ∈ s, ∀ b ∈ 𝔰, ω *ᵥ b = ω' *ᵥ b := by
  classical
  haveI := AuxNs4894.aux_decl_326 hs
  haveI := AuxNs2349.aux_sym_5874 hs hc
  have hmaps : ∀ ω ∈ aux_sym_3053 L e 𝔰, ∀ t ∈ 𝔰, ω *ᵥ t ∈ 𝔰 := fun ω hω t ht => by
    rw [← hω.2]; exact Submodule.mem_map_of_mem ht
  let R : {ω // ω ∈ aux_sym_3053 L e 𝔰} → (Weight ℂ (AuxNs2349 hs hc) (complexDef_394 hs) → Weight ℂ (AuxNs2349 hs hc) (complexDef_394 hs)) := fun ω =>
    AuxNs406.aux_sym_10673 hs hc ω.1 (AuxNs4674.of_complex_lem_77 ω.2.1) (hmaps ω.1 ω.2)
  let pick : (Weight ℂ (AuxNs2349 hs hc) (complexDef_394 hs) → Weight ℂ (AuxNs2349 hs hc) (complexDef_394 hs)) → aux_sym_5046 n ℂ := fun τ =>
    if hτ : ∃ ω, R ω = τ then hτ.choose.1 else 1
  have h1 : (1 : aux_sym_5046 n ℂ) ∈ aux_sym_3053 L e 𝔰 := ⟨(AuxNs2478 L e).one_mem, by rw [Matrix.mulVecLin_one, Submodule.map_id]⟩
  have h_step_46044 : ∀ τ, pick τ ∈ aux_sym_3053 L e 𝔰 := fun τ => by
    simp only [pick]
    split_ifs with hτ
    exacts [hτ.choose.2, h1]
  refine ⟨Finset.univ.image pick, ?_, ?_, ?_⟩
  · calc (Finset.univ.image pick).card
        ≤ (Finset.univ : Finset (Weight ℂ (AuxNs2349 hs hc) (complexDef_394 hs) → Weight ℂ (AuxNs2349 hs hc) (complexDef_394 hs))).card :=
          Finset.card_image_le
      _ = Fintype.card (Weight ℂ (AuxNs2349 hs hc) (complexDef_394 hs)) ^ Fintype.card (Weight ℂ (AuxNs2349 hs hc) (complexDef_394 hs)) := by
          rw [Finset.card_univ, Fintype.card_fun]
      _ ≤ n ^ n := AuxNs406.aux_le_lem_8183 (AuxNs406.card hs hc)
  · intro ω hω
    obtain ⟨τ, -, rfl⟩ := Finset.mem_image.1 hω
    exact h_step_46044 τ
  · intro ω hω
    refine ⟨pick (R ⟨ω, hω⟩), Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    have hex : ∃ ω', R ω' = R ⟨ω, hω⟩ := ⟨⟨ω, hω⟩, rfl⟩
    have hp : pick (R ⟨ω, hω⟩) = hex.choose.1 := by
      simp only [pick]
      rw [dif_pos hex]
    have hR : R hex.choose = R ⟨ω, hω⟩ := hex.choose_spec
    rw [hp]
    exact AuxNs406.det hs hc ω hex.choose.1 (hmaps ω hω) (hmaps _ hex.choose.2)
      (fun χ t => (congrArg (fun f => (f χ : Weight ℂ (AuxNs2349 hs hc) (complexDef_394 hs)) t) hR).symm)

end h_step_14880

section h_step_4918
variable {n : ℕ} {L : MatrixSumStruct n} {e : aux_sym_5046 n ℂ}

instance AuxNs613.mem_of_derivation_mvpoly_lem (L : MatrixSumStruct n) : Module ℚ (AuxNs613 L) := inferInstanceAs (Module ℚ (Fin n → ℂ))
instance AuxNs613.tow (L : MatrixSumStruct n) : IsScalarTower ℚ ℂ (AuxNs613 L) := inferInstanceAs (IsScalarTower ℚ ℂ (Fin n → ℂ))

theorem AuxNs406.exp_finset_eq_of_complex_lem {N : aux_sym_5046 n ℂ} {k j : ℕ} (hN : N ^ k = 0) {v : Fin n → ℂ} (aux_sym_6589 : (N ^ j) *ᵥ v = 0) :
    IsNilpotent.exp N *ᵥ v = ∑ i ∈ Finset.range j, ((i.factorial : ℚ)⁻¹ • (N ^ i *ᵥ v)) := by
  have hK : N ^ (k + j) = 0 := by rw [pow_add, hN, zero_mul]
  rw [IsNilpotent.exp_eq_sum hK, Matrix.sum_mulVec]
  simp only [Matrix.smul_mulVec]
  symm
  refine Finset.sum_subset (Finset.range_mono (Nat.le_add_left j k)) fun i _ hi => ?_
  rw [Finset.mem_range, not_lt] at hi
  rw [← Nat.sub_add_cancel hi, pow_add, ← mulVec_mulVec, aux_sym_6589, mulVec_zero, smul_zero]

theorem AuxNs406.aux_lem_10849 {N : aux_sym_5046 n ℂ} {k : ℕ} (hN : N ^ k = 0) {v : Fin n → ℂ} (aux_sym_6589 : N *ᵥ (N *ᵥ v) = 0) :
    IsNilpotent.exp N *ᵥ v = v + N *ᵥ v := by
  rw [AuxNs406.exp_finset_eq_of_complex_lem hN (j := 2) (by rw [pow_two, ← mulVec_mulVec, aux_sym_6589])]
  simp [Finset.sum_range_succ]

theorem AuxNs406.aux_sym_8482 (x : Fin n → ℂ) : ((2 : ℚ)⁻¹) • x = (1 / 2 : ℂ) • x := by
  rw [← Rat.cast_smul_eq_qsmul ℂ]; norm_num

theorem AuxNs406.exp_eq_lem_111 {N : aux_sym_5046 n ℂ} {k : ℕ} (hN : N ^ k = 0) {v : Fin n → ℂ} (aux_sym_6589 : N *ᵥ (N *ᵥ (N *ᵥ v)) = 0) :
    IsNilpotent.exp N *ᵥ v = v + N *ᵥ v + (1 / 2 : ℂ) • (N *ᵥ (N *ᵥ v)) := by
  rw [AuxNs406.exp_finset_eq_of_complex_lem hN (j := 3) (by rw [pow_succ, pow_two, ← mulVec_mulVec, ← mulVec_mulVec, aux_sym_6589])]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, pow_one, one_mulVec, pow_two,
    ← mulVec_mulVec]
  rw [← AuxNs406.aux_sym_8482]
  norm_num [Nat.factorial]

theorem AuxNs406.exp_lem_35 {N : aux_sym_5046 n ℂ} (h : N * e = e * N) : IsNilpotent.exp N * e = e * IsNilpotent.exp N := by
  unfold IsNilpotent.exp
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mul_assoc, mul_smul_comm, (Commute.pow_left h i).eq]

theorem AuxNs406.exp_of_complex_lem_2 {N : aux_sym_5046 n ℂ} (hN : IsNilpotent N) : auxDef_6585 (IsNilpotent.exp N) := by
  have aux_sym_2720 : ∀ z ∈ spectrum ℂ (IsNilpotent.exp N), z = 1 := by
    intro z hz
    by_contra h1
    rw [spectrum.mem_iff] at hz
    apply hz
    have hn : IsNilpotent (-(IsNilpotent.exp N - 1)) := (IsNilpotent.isNilpotent_exp_sub_one hN).neg
    have heq : algebraMap ℂ (aux_sym_5046 n ℂ) z - IsNilpotent.exp N =
        algebraMap ℂ (aux_sym_5046 n ℂ) (z - 1) + -(IsNilpotent.exp N - 1) := by
      rw [map_sub, map_one]; abel
    rw [heq]
    exact hn.isUnit_add_left_of_commute ((isUnit_iff_ne_zero.2 (sub_ne_zero.2 h1)).map _)
      (Algebra.commutes (z - 1) _).symm
  intro z hz _
  have hle : Subgroup.closure {u : ℂˣ | u.1 ∈ spectrum ℂ (IsNilpotent.exp N)} ≤ ⊥ := by
    rw [Subgroup.closure_le]
    intro u hu
    rw [SetLike.mem_coe, Subgroup.mem_bot]
    exact Units.ext (by simpa using aux_sym_2720 _ hu)
  exact Subgroup.mem_bot.1 (hle hz)

theorem AuxNs406.of_complex_lem_803 {g : aux_sym_5046 n ℂ} (he : e * e = e) (hp : AuxNs4674 L e g) : aux_sym_10419 L e g := by
  refine ⟨hp.1, hp.2.1, fun x => ?_⟩
  refine Matrix.toLin'.injective (LinearMap.ext fun u => ?_)
  simp only [Matrix.toLin'_apply, ← mulVec_mulVec]
  have h1 : e *ᵥ (e *ᵥ x) = e *ᵥ x := by rw [mulVec_mulVec, he]
  have h2 : e *ᵥ (e *ᵥ u) = e *ᵥ u := by rw [mulVec_mulVec, he]
  exact hp.2.2 _ _ h1 h2

end h_step_4918

section h_step_55050
variable {n : ℕ} {L : MatrixSumStruct n} {e : aux_sym_5046 n ℂ}

def AuxNs406.aux_sym_1508 (hs : aux_sym_10453 L e) (x : complexDef_394 hs) : LieDerivation ℂ (complexDef_394 hs) (complexDef_394 hs) :=
  { toLinearMap := LieAlgebra.ad ℂ (complexDef_394 hs) x
    leibniz' := fun a b => by
      simp only [LieAlgebra.ad_apply]
      rw [leibniz_lie, ← lie_skew ⁅x, a⁆ b]
      abel }

theorem AuxNs406.aux_sym_9569 (hs : aux_sym_10453 L e) (x w : complexDef_394 hs) (i : ℕ) :
    (ad L ℂ (AuxNs613.v L x.1) * e) ^ i *ᵥ AuxNs613.v L w.1 = AuxNs613.v L (((LieAlgebra.ad ℂ (complexDef_394 hs) x) ^ i) w).1 := by
  induction i generalizing w with
  | zero => simp
  | succ i ih =>
    have h1 : (ad L ℂ (AuxNs613.v L x.1) * e) *ᵥ AuxNs613.v L w.1 = AuxNs613.v L ((LieAlgebra.ad ℂ (complexDef_394 hs) x) w).1 := by
      rw [← mulVec_mulVec, (show e *ᵥ AuxNs613.v L w.1 = AuxNs613.v L w.1 from w.2), LieAlgebra.ad_apply]
      exact (AuxNs613.aux_sym_1028 L x.1 w.1).symm
    rw [pow_succ, ← mulVec_mulVec, h1, ih, pow_succ, Module.End.mul_apply]

theorem AuxNs406.complex_lem_179 (hs : aux_sym_10453 L e) (x : complexDef_394 hs) (hx : IsNilpotent (LieAlgebra.ad ℂ (complexDef_394 hs) x)) :
    IsNilpotent (ad L ℂ (AuxNs613.v L x.1) * e) := by
  obtain ⟨k, hk⟩ := hx
  refine ⟨k + 1, Matrix.toLin'.injective (LinearMap.ext fun u => ?_)⟩
  rw [Matrix.toLin'_apply, Matrix.toLin'_apply, zero_mulVec, pow_succ, ← mulVec_mulVec]
  have hmem : e *ᵥ ((ad L ℂ (AuxNs613.v L x.1) * e) *ᵥ u) = (ad L ℂ (AuxNs613.v L x.1) * e) *ᵥ u := by
    rw [mulVec_mulVec, ← mul_assoc, ← hs.2.2.1 _ x.2, mul_assoc, hs.1]
  let w : complexDef_394 hs := ⟨(AuxNs613.v L).symm ((ad L ℂ (AuxNs613.v L x.1) * e) *ᵥ u), by
    change e *ᵥ AuxNs613.v L ((AuxNs613.v L).symm _) = AuxNs613.v L ((AuxNs613.v L).symm _)
    rw [LinearEquiv.apply_symm_apply]; exact hmem⟩
  have := AuxNs406.aux_sym_9569 hs x w k
  rw [hk, LinearMap.zero_apply,
    show AuxNs613.v L w.1 = (ad L ℂ (AuxNs613.v L x.1) * e) *ᵥ u from LinearEquiv.apply_symm_apply _ _] at this
  rw [this]
  change AuxNs613.v L (0 : AuxNs613 L) = 0
  exact map_zero _

theorem AuxNs406.aux_lem_21744 (hs : aux_sym_10453 L e) (x w : complexDef_394 hs) (hx : IsNilpotent (LieAlgebra.ad ℂ (complexDef_394 hs) x)) :
    IsNilpotent.exp (ad L ℂ (AuxNs613.v L x.1) * e) *ᵥ AuxNs613.v L w.1 =
      AuxNs613.v L ((IsNilpotent.exp (LieAlgebra.ad ℂ (complexDef_394 hs) x)) w).1 := by
  obtain ⟨k, hk⟩ := hx
  obtain ⟨m, hm⟩ := AuxNs406.complex_lem_179 hs x ⟨k, hk⟩
  rw [IsNilpotent.exp_eq_sum (pow_eq_zero_of_le (le_max_left m k) hm),
    IsNilpotent.exp_eq_sum (pow_eq_zero_of_le (le_max_right m k) hk), Matrix.sum_mulVec, LinearMap.sum_apply]
  let ι : complexDef_394 hs →ₗ[ℂ] Fin n → ℂ := (AuxNs613.v L).toLinearMap ∘ₗ (complexDef_394 hs).toSubmodule.subtype
  change _ = ι _
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.smul_mulVec, AuxNs406.aux_sym_9569, LinearMap.smul_apply, map_rat_smul]
  rfl

theorem AuxNs406.complex_exp_lem_29 (hs : aux_sym_10453 L e) (x : complexDef_394 hs) (hx : IsNilpotent (LieAlgebra.ad ℂ (complexDef_394 hs) x)) :
    AuxNs4674 L e (IsNilpotent.exp (ad L ℂ (AuxNs613.v L x.1) * e)) := by
  have hN := AuxNs406.complex_lem_179 hs x hx
  have hc : (ad L ℂ (AuxNs613.v L x.1) * e) * e = e * (ad L ℂ (AuxNs613.v L x.1) * e) := by
    rw [mul_assoc, hs.1, ← mul_assoc, ← hs.2.2.1 _ x.2, mul_assoc, hs.1]
  refine ⟨IsNilpotent.isUnit_exp hN, AuxNs406.exp_lem_35 hc, fun a b ha hb => ?_⟩
  let a' : complexDef_394 hs := ⟨(AuxNs613.v L).symm a, by
    change e *ᵥ AuxNs613.v L ((AuxNs613.v L).symm a) = AuxNs613.v L ((AuxNs613.v L).symm a)
    rw [LinearEquiv.apply_symm_apply]; exact ha⟩
  let b' : complexDef_394 hs := ⟨(AuxNs613.v L).symm b, by
    change e *ᵥ AuxNs613.v L ((AuxNs613.v L).symm b) = AuxNs613.v L ((AuxNs613.v L).symm b)
    rw [LinearEquiv.apply_symm_apply]; exact hb⟩
  have aux_sym_10896 : AuxNs613.v L a'.1 = a := LinearEquiv.apply_symm_apply _ _
  have aux_sym_8738 : AuxNs613.v L b'.1 = b := LinearEquiv.apply_symm_apply _ _
  have e1 : ad L ℂ a *ᵥ b = AuxNs613.v L ⁅a', b'⁆.1 := by
    rw [← aux_sym_10896, ← aux_sym_8738]; exact (AuxNs613.aux_sym_1028 L a'.1 b'.1).symm
  have key : IsNilpotent.exp (LieAlgebra.ad ℂ (complexDef_394 hs) x) ⁅a', b'⁆ =
      ⁅IsNilpotent.exp (LieAlgebra.ad ℂ (complexDef_394 hs) x) a', IsNilpotent.exp (LieAlgebra.ad ℂ (complexDef_394 hs) x) b'⁆ := by
    have := (LieDerivation.exp (AuxNs406.aux_sym_1508 hs x) hx).map_lie a' b'
    exact this
  rw [e1, AuxNs406.aux_lem_21744 hs x _ hx, key]
  conv_rhs => rw [← aux_sym_10896, ← aux_sym_8738, AuxNs406.aux_lem_21744 hs x _ hx, AuxNs406.aux_lem_21744 hs x _ hx]
  exact AuxNs613.aux_sym_1028 L _ _

end h_step_55050

section h_step_52422
variable {n : ℕ} {L : MatrixSumStruct n} {e : aux_sym_5046 n ℂ} {𝔰 : aux_sym_6650 n ℂ}

theorem AuxNs406.exp_eq_of_complex_lem_2 {N₁ N₂ : aux_sym_5046 n ℂ} {k₁ k₂ : ℕ} (h₁ : N₁ ^ k₁ = 0) (h₂ : N₂ ^ k₂ = 0) {t E F h : Fin n → ℂ} (a : ℂ)
    (p₁ : N₁ *ᵥ t = -(a • E)) (p₂ : N₁ *ᵥ E = 0) (p₃ : N₁ *ᵥ h = -(2 • E))
    (q₁ : N₂ *ᵥ t = -(a • F)) (q₂ : N₂ *ᵥ F = 0) (q₃ : N₂ *ᵥ E = h) (h_step_55068 : N₂ *ᵥ h = -(2 • F)) :
    (IsNilpotent.exp N₁ * IsNilpotent.exp N₂ * IsNilpotent.exp N₁) *ᵥ t = t - a • h := by
  rw [two_nsmul] at p₃ h_step_55068
  have h_step_10705 : IsNilpotent.exp N₁ *ᵥ t = t - a • E := by
    rw [AuxNs406.aux_lem_10849 h₁ (by rw [p₁, mulVec_neg, mulVec_smul, p₂, smul_zero, neg_zero]), p₁]; module
  have h_step_19686 : IsNilpotent.exp N₁ *ᵥ E = E := by
    rw [AuxNs406.aux_lem_10849 h₁ (by rw [p₂, mulVec_zero]), p₂, add_zero]
  have h_step_24460 : IsNilpotent.exp N₁ *ᵥ h = h - 2 • E := by
    rw [AuxNs406.aux_lem_10849 h₁ (by rw [p₃, mulVec_neg, mulVec_add, p₂, add_zero, neg_zero]), p₃]; module
  have h_step_54428 : IsNilpotent.exp N₂ *ᵥ t = t - a • F := by
    rw [AuxNs406.aux_lem_10849 h₂ (by rw [q₁, mulVec_neg, mulVec_smul, q₂, smul_zero, neg_zero]), q₁]; module
  have h_step_53856 : IsNilpotent.exp N₂ *ᵥ E = E + h - F := by
    rw [AuxNs406.exp_eq_lem_111 h₂ (by rw [q₃, h_step_55068, mulVec_neg, mulVec_add, q₂, add_zero, neg_zero]), q₃, h_step_55068]; module
  rw [← mulVec_mulVec, ← mulVec_mulVec, h_step_10705, mulVec_sub, mulVec_smul, h_step_54428, h_step_53856]
  have : t - a • F - a • (E + h - F) = t - a • E - a • h := by module
  rw [this, mulVec_sub, mulVec_sub, mulVec_smul, mulVec_smul, h_step_10705, h_step_19686, h_step_24460]
  module

theorem AuxNs406.aux_sym_169 (hs : aux_sym_10453 L e) (hc : aux_sym_7490 L e 𝔰) [LieAlgebra.IsSimple ℂ (complexDef_394 hs)] [(AuxNs2349 hs hc).IsCartanSubalgebra]
    (α : Weight ℂ (AuxNs2349 hs hc) (complexDef_394 hs)) (hα : α.IsNonZero) :
    ∃ g ∈ aux_sym_3053 L e 𝔰, ∀ t' : AuxNs2349 hs hc, g *ᵥ AuxNs613.v L t'.1.1 =
      AuxNs613.v L (t' - α t' • coroot α : AuxNs2349 hs hc).1.1 := by
  obtain ⟨h, E, F, ht, hE, hF⟩ := exists_isSl2Triple_of_weight_isNonZero hα
  have h_step_15177 : h = ((coroot α : AuxNs2349 hs hc) : complexDef_394 hs) := ht.h_eq_coroot hα hE hF
  have hα0 : (α : AuxNs2349 hs hc → ℂ) ≠ 0 := hα
  have hα1 : ((-α : Weight ℂ (AuxNs2349 hs hc) (complexDef_394 hs)) : AuxNs2349 hs hc → ℂ) ≠ 0 := by
    intro h0; apply hα0; funext x; have := congrFun h0 x; simpa using this
  have h_step_23960 : IsNilpotent (LieAlgebra.ad ℂ (complexDef_394 hs) E) := isNilpotent_ad_of_mem_rootSpace (AuxNs2349 hs hc) hα0 hE
  have hF' : -F ∈ rootSpace (AuxNs2349 hs hc) (-α : Weight ℂ (AuxNs2349 hs hc) (complexDef_394 hs)) := neg_mem hF
  have h_step_27243 : IsNilpotent (LieAlgebra.ad ℂ (complexDef_394 hs) (-F)) := isNilpotent_ad_of_mem_rootSpace (AuxNs2349 hs hc) hα1 hF'
  let ι : complexDef_394 hs →ₗ[ℂ] Fin n → ℂ := (AuxNs613.v L).toLinearMap ∘ₗ (complexDef_394 hs).toSubmodule.subtype
  have hN : ∀ x y : complexDef_394 hs, (ad L ℂ (AuxNs613.v L x.1) * e) *ᵥ ι y = ι ⁅x, y⁆ := fun x y => by
    have := AuxNs406.aux_sym_9569 hs x y 1
    rw [pow_one, pow_one, LieAlgebra.ad_apply] at this
    exact this
  have hg₁ : IsNilpotent.exp (ad L ℂ (AuxNs613.v L E.1) * e) ∈ AuxNs2478 L e :=
    Submonoid.subset_closure ⟨AuxNs406.of_complex_lem_803 hs.1 (AuxNs406.complex_exp_lem_29 hs E h_step_23960), AuxNs406.exp_of_complex_lem_2 (AuxNs406.complex_lem_179 hs E h_step_23960)⟩
  have hg₂ : IsNilpotent.exp (ad L ℂ (AuxNs613.v L (-F).1) * e) ∈ AuxNs2478 L e :=
    Submonoid.subset_closure ⟨AuxNs406.of_complex_lem_803 hs.1 (AuxNs406.complex_exp_lem_29 hs (-F) h_step_27243), AuxNs406.exp_of_complex_lem_2 (AuxNs406.complex_lem_179 hs (-F) h_step_27243)⟩
  obtain ⟨k₁, hk₁⟩ := AuxNs406.complex_lem_179 hs E h_step_23960
  obtain ⟨k₂, hk₂⟩ := AuxNs406.complex_lem_179 hs (-F) h_step_27243
  have hact : ∀ t' : AuxNs2349 hs hc, (IsNilpotent.exp (ad L ℂ (AuxNs613.v L E.1) * e) *
      IsNilpotent.exp (ad L ℂ (AuxNs613.v L (-F).1) * e) * IsNilpotent.exp (ad L ℂ (AuxNs613.v L E.1) * e)) *ᵥ
        AuxNs613.v L t'.1.1 = AuxNs613.v L (t' - α t' • coroot α : AuxNs2349 hs hc).1.1 := by
    intro t'
    have hres := AuxNs406.exp_eq_of_complex_lem_2 hk₁ hk₂ (t := ι (t' : complexDef_394 hs)) (E := ι E) (F := ι F) (h := ι h) (α t')
      (by rw [hN, ← lie_skew, ← LieSubalgebra.coe_bracket_of_module, lie_eq_smul_of_mem_rootSpace hE t',
        map_neg, map_smul])
      (by rw [hN, lie_self, map_zero])
      (by rw [hN, ← lie_skew, ht.lie_h_e_nsmul, map_neg, map_nsmul])
      (by
        rw [hN]
        have : ⁅-F, (t' : complexDef_394 hs)⁆ = -(α t' • F) := by
          rw [neg_lie, ← lie_skew, ← LieSubalgebra.coe_bracket_of_module, lie_eq_smul_of_mem_rootSpace hF t']
          simp
        rw [this, map_neg, map_smul])
      (by rw [hN, neg_lie, lie_self, neg_zero, map_zero])
      (by rw [hN, neg_lie, lie_skew, ht.lie_e_f])
      (by rw [hN, neg_lie, lie_skew, ht.lie_h_f_nsmul, map_neg, map_nsmul])
    refine hres.trans ?_
    rw [h_step_15177]
    rfl
  refine ⟨_, ⟨mul_mem (mul_mem hg₁ hg₂) hg₁, ?_⟩, hact⟩
  have aux_sym_4352 : (α : AuxNs2349 hs hc → ℂ) (coroot α) = 2 := root_apply_coroot hα
  have hmem : ∀ t' : AuxNs2349 hs hc, AuxNs613.v L t'.1.1 ∈ 𝔰 := fun t' => t'.2
  apply le_antisymm
  · rintro _ ⟨t, ht, rfl⟩
    have htf : e *ᵥ t = t := AuxNs406.eq_of_complex_lem_243 hc ht
    let t' : AuxNs2349 hs hc := ⟨⟨(AuxNs613.v L).symm t, by
      change e *ᵥ AuxNs613.v L ((AuxNs613.v L).symm t) = AuxNs613.v L ((AuxNs613.v L).symm t)
      rw [LinearEquiv.apply_symm_apply]; exact htf⟩, by
      change AuxNs613.v L ((AuxNs613.v L).symm t) ∈ 𝔰
      rw [LinearEquiv.apply_symm_apply]; exact ht⟩
    have := hact t'
    rw [show AuxNs613.v L t'.1.1 = t from LinearEquiv.apply_symm_apply _ _] at this
    change _ *ᵥ t ∈ 𝔰
    rw [this]
    exact hmem _
  · intro t ht
    have htf : e *ᵥ t = t := AuxNs406.eq_of_complex_lem_243 hc ht
    let t' : AuxNs2349 hs hc := ⟨⟨(AuxNs613.v L).symm t, by
      change e *ᵥ AuxNs613.v L ((AuxNs613.v L).symm t) = AuxNs613.v L ((AuxNs613.v L).symm t)
      rw [LinearEquiv.apply_symm_apply]; exact htf⟩, by
      change AuxNs613.v L ((AuxNs613.v L).symm t) ∈ 𝔰
      rw [LinearEquiv.apply_symm_apply]; exact ht⟩
    let t₂ : AuxNs2349 hs hc := t' - α t' • coroot α
    refine ⟨AuxNs613.v L t₂.1.1, hmem t₂, ?_⟩
    change _ *ᵥ AuxNs613.v L t₂.1.1 = t
    rw [hact t₂]
    have h2 : t₂ - α t₂ • coroot α = t' := by
      have : α t₂ = -(α t') := by
        simp only [t₂, map_sub, map_smul, aux_sym_4352, smul_eq_mul]
        ring
      rw [this]
      simp only [t₂]
      module
    rw [h2]
    exact LinearEquiv.apply_symm_apply _ _

theorem AuxNs406.aux_sym_4779 (hs : aux_sym_10453 L e) (hc : aux_sym_7490 L e 𝔰) : ∀ ν ∈ 𝔰, ν ≠ 0 →
    𝔰 ≤ Submodule.span ℂ ((· *ᵥ ν) '' aux_sym_3053 L e 𝔰) := by
  haveI := AuxNs4894.aux_decl_326 hs
  haveI := AuxNs2349.aux_sym_5874 hs hc
  intro ν hν h_step_12390
  set Q := Submodule.span ℂ ((· *ᵥ ν) '' aux_sym_3053 L e 𝔰) with h_step_49587
  let h_step_18215 : AuxNs2349 hs hc →ₗ[ℂ] Fin n → ℂ :=
    (AuxNs613.v L).toLinearMap ∘ₗ (complexDef_394 hs).toSubmodule.subtype ∘ₗ (AuxNs2349 hs hc).toSubmodule.subtype
  let q : Submodule ℂ (AuxNs2349 hs hc) := Q.comap h_step_18215
  have h1 : (1 : aux_sym_5046 n ℂ) ∈ aux_sym_3053 L e 𝔰 := ⟨(AuxNs2478 L e).one_mem, by rw [Matrix.mulVecLin_one, Submodule.map_id]⟩
  have hmul : ∀ g ∈ aux_sym_3053 L e 𝔰, ∀ ω ∈ aux_sym_3053 L e 𝔰, g * ω ∈ aux_sym_3053 L e 𝔰 := fun g hg ω hω =>
    ⟨mul_mem hg.1 hω.1, by rw [Matrix.mulVecLin_mul, Submodule.map_comp, hω.2, hg.2]⟩
  have hQ : ∀ g ∈ aux_sym_3053 L e 𝔰, ∀ y ∈ Q, g *ᵥ y ∈ Q := by
    intro g hg y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨ω, hω, rfl⟩ := hx
      exact Submodule.subset_span ⟨g * ω, hmul g hg ω hω, (mulVec_mulVec _ _ _).symm⟩
    | zero => rw [mulVec_zero]; exact Q.zero_mem
    | add x y _ _ hx hy => rw [mulVec_add]; exact Q.add_mem hx hy
    | smul a x _ hx => rw [mulVec_smul]; exact Q.smul_mem a hx
  have hνf : e *ᵥ ν = ν := AuxNs406.eq_of_complex_lem_243 hc hν
  let ν' : AuxNs2349 hs hc := ⟨⟨(AuxNs613.v L).symm ν, by
    change e *ᵥ AuxNs613.v L ((AuxNs613.v L).symm ν) = AuxNs613.v L ((AuxNs613.v L).symm ν)
    rw [LinearEquiv.apply_symm_apply]; exact hνf⟩, by
    change AuxNs613.v L ((AuxNs613.v L).symm ν) ∈ 𝔰
    rw [LinearEquiv.apply_symm_apply]; exact hν⟩
  have hq : q = ⊤ := by
    refine RootPairing.IsIrreducible.eq_top_of_invtSubmodule_coreflection (P := rootSystem (AuxNs2349 hs hc)) q
      (fun i => ?_) ?_
    · rw [Module.End.mem_invtSubmodule]
      intro t' ht'
      obtain ⟨g, hg, hact⟩ := AuxNs406.aux_sym_169 hs hc i.1 (LieSubalgebra.isNonZero_coe_root i)
      change h_step_18215 (t' - i.1 t' • coroot i.1) ∈ Q
      have := hact t'
      change g *ᵥ h_step_18215 t' = h_step_18215 (t' - i.1 t' • coroot i.1) at this
      rw [← this]
      exact hQ g hg _ ht'
    · intro hbot
      have h_step_31800 : ν' ∈ q := by
        change h_step_18215 ν' ∈ Q
        rw [show h_step_18215 ν' = ν from LinearEquiv.apply_symm_apply (AuxNs613.v L) ν]
        exact Submodule.subset_span ⟨1, h1, one_mulVec ν⟩
      rw [hbot, Submodule.mem_bot] at h_step_31800
      apply h_step_12390
      have := congrArg h_step_18215 h_step_31800
      rwa [map_zero, show h_step_18215 ν' = ν from LinearEquiv.apply_symm_apply (AuxNs613.v L) ν] at this
  intro t ht
  have htf : e *ᵥ t = t := AuxNs406.eq_of_complex_lem_243 hc ht
  let t' : AuxNs2349 hs hc := ⟨⟨(AuxNs613.v L).symm t, by
    change e *ᵥ AuxNs613.v L ((AuxNs613.v L).symm t) = AuxNs613.v L ((AuxNs613.v L).symm t)
    rw [LinearEquiv.apply_symm_apply]; exact htf⟩, by
    change AuxNs613.v L ((AuxNs613.v L).symm t) ∈ 𝔰
    rw [LinearEquiv.apply_symm_apply]; exact ht⟩
  have : t' ∈ q := hq ▸ Submodule.mem_top
  have h2 : h_step_18215 t' ∈ Q := this
  rwa [show h_step_18215 t' = t from LinearEquiv.apply_symm_apply (AuxNs613.v L) t] at h2

end h_step_52422

theorem aux_lem_31156 : AuxNs406 := by
  intro n
  exact ⟨n ^ n, fun L e 𝔰 _ hs hc => ⟨AuxNs406.fin hs hc, AuxNs406.aux_sym_4779 hs hc, AuxNs406.aux_decl_369 hs hc⟩⟩

end aux_sym_6671.aux_sym_3065
