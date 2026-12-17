module
public import Proofs.Galois.GaloisIntermediateFieldNumberField10
import Mathlib.RingTheory.Algebraic.Cardinality
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs108
open AuxNs4104 _root_.aux_sym_5167.aux_sym_6953.Dual

namespace IntermediateFieldMvpolyNs36

theorem eq_of_ring_hom_complex_lem_86 {W ι : Type} {p : W → ι → ℂ} {σ : ℂ ≃+* ℂ} {b : W} (hp : p b ≠ 0)
    (h : auxDef_8468 p σ b b) (i j : ι) : σ (p b i / p b j) = p b i / p b j := by
  obtain ⟨κ, hκ⟩ := h
  have hκ' : ∀ i, σ (p b i) = κ * p b i := fun i => by simpa using congrFun hκ i
  have h_step_18868 : κ ≠ 0 := by
    rintro rfl
    exact hp (funext fun i => by simpa using hκ' i)
  rw [map_div₀, hκ', hκ', mul_div_mul_left _ _ h_step_18868]

theorem aux_lem_14947 {W ι : Type} {p : W → ι → ℂ} {B : Subfield ℂ} {σ : ℂ ≃+* ℂ} (hσ : ∀ y ∈ B, σ y = y) {b : W}
    (hp : p b ≠ 0) (hb : aux_sym_309 p B b) : auxDef_8468 p σ b b := by
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hp
  have h_step_6372 : σ (p b j) ≠ 0 := by simpa using hj
  refine ⟨σ (p b j) / p b j, funext fun i => ?_⟩
  have h := hσ _ (hb i j)
  rw [map_div₀, div_eq_div_iff h_step_6372 hj] at h
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [div_mul_eq_mul_div, eq_div_iff hj]
  linear_combination h

theorem of_ring_hom_subfield_lem_5 (hA : auxDef_3283) {W ι : Type} {p : W → ι → ℂ} {B : Subfield ℂ} (hB : Countable B)
    {b : W} (hp : p b ≠ 0) (h : ∀ σ : ℂ ≃+* ℂ, (∀ y ∈ B, σ y = y) → auxDef_8468 p σ b b) : aux_sym_309 p B b :=
  fun i j => (hA B hB).2 _ fun σ hσ => eq_of_ring_hom_complex_lem_86 hp (h σ hσ) i j

theorem aux_lem_21750 : Countable aux_sym_7787 := by
  rw [← Cardinal.mk_le_aleph0_iff]
  refine (Algebra.IsAlgebraic.cardinalMk_le_max ℚ aux_sym_7787).trans ?_
  simp

theorem of_complex_lem_677 [Algebra aux_sym_7787 ℂ] {J : Type} [Finite J] (t : J → ℂ) :
    Countable (IntermediateField.adjoin aux_sym_7787 (Set.range t)) := by
  have := aux_lem_21750
  rw [← Cardinal.mk_le_aleph0_iff]
  refine (IntermediateField.cardinalMk_adjoin_le aux_sym_7787 (Set.range t)).trans (max_le (max_le ?_ ?_) le_rfl)
  · exact Cardinal.mk_le_aleph0
  · exact (Set.finite_range t).countable.le_aleph0

theorem ring_hom_alg_hom_eq_lem_48 [Algebra aux_sym_7787 ℂ] (hA : auxDef_3283) {J : Type} [Finite J] {t u : J → ℂ} (ht : AlgebraicIndependent aux_sym_7787 t)
    (hu : AlgebraicIndependent aux_sym_7787 u) :
    ∃ σ : ℂ ≃+* ℂ, (∀ c, σ (algebraMap aux_sym_7787 ℂ c) = algebraMap aux_sym_7787 ℂ c) ∧ ∀ i, σ (t i) = u i := by
  set E := IntermediateField.adjoin aux_sym_7787 (Set.range t)
  let φ := ht.aevalEquivField.symm.trans hu.aevalEquivField
  let j : E.toSubfield →+* ℂ := (IntermediateField.val _).toRingHom.comp φ.toRingHom
  have hE : Countable E.toSubfield := of_complex_lem_677 t
  obtain ⟨σ, hσ⟩ := (hA E.toSubfield hE).1 j
  refine ⟨σ, fun c => ?_, fun i => ?_⟩
  · have := hσ ⟨_, E.algebraMap_mem c⟩
    rw [this]
    exact congrArg Subtype.val (φ.commutes c)
  · have hX : (⟨t i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩ : E) =
        ht.aevalEquivField (algebraMap _ _ (MvPolynomial.X i)) :=
      Subtype.ext (by rw [ht.aevalEquivField_algebraMap_apply_coe, MvPolynomial.aeval_X])
    have := hσ ⟨t i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
    rw [this]
    change (φ ⟨t i, _⟩ : ℂ) = u i
    rw [hX]
    simp [φ, hu.aevalEquivField_algebraMap_apply_coe]

end IntermediateFieldMvpolyNs36

open IntermediateFieldMvpolyNs36

theorem aux_lem_16555 : AuxStruct341 → auxDef_3283 → subfieldComplexDef_6 := by
  intro k hA _ K _ A L _ W ι _ _ G δ n 𝒞
  obtain ⟨hex, aux_sym_2202, -, aux_sym_5060⟩ := k.aux_sym_2087 K ℂ A (aux_sym_363 K)
  have fixed : ∀ (σ : ℂ ≃+* ℂ) (P : A.aux_decl_252 (aux_sym_363 K)) (χ : A.auxDef_212 →+* ℂ), auxDef_197 σ P P → auxDef_6025 P χ → (σ : ℂ →+* ℂ).comp χ = χ := by
    rintro σ P χ ⟨h, hP⟩ hχ
    have := (aux_sym_5060 ℂ (σ : ℂ →+* ℂ) (aux_sym_363 K) h).2 P χ hχ
    rw [hP] at this
    exact (aux_sym_2202 P χ hχ).2 _ this
  refine ⟨fun B hB hL => ⟨?_, ?_, ?_⟩, fun u hu => ?_⟩
  · intro b χ hχ hb y
    refine (hA B hB).2 _ fun σ hσ => ?_
    have hs := 𝒞.fld_118 σ (fun c => hσ _ (hL c)) b b (aux_lem_14947 hσ (𝒞.aux_sym_6535 b) hb)
    exact congrArg (fun ψ : A.auxDef_212 →+* ℂ => ψ y) (fixed σ _ χ hs hχ)
  · intro a χ hχ hB'
    refine of_ring_hom_subfield_lem_5 hA hB (𝒞.aux_sym_6535 _) fun σ hσ => 𝒞.fld_2371 σ (fun c => hσ _ (hL c)) a a ?_
    have h_step_37573 : (σ : ℂ →+* ℂ).comp χ = χ := RingHom.ext fun y => hσ _ (hB' y)
    have hK : (σ : ℂ →+* ℂ).comp (aux_sym_363 K) = aux_sym_363 K := by
      rw [← (aux_sym_2202 a χ hχ).1, ← RingHom.comp_assoc, h_step_37573]
    refine ⟨hK, (hex χ (aux_sym_2202 a χ hχ).1).unique ?_ hχ⟩
    simpa [h_step_37573] using (aux_sym_5060 ℂ (σ : ℂ →+* ℂ) (aux_sym_363 K) hK).2 a χ hχ
  · intro b c hb hc
    refine of_ring_hom_subfield_lem_5 hA hB (𝒞.aux_sym_6535 _) fun σ hσ => ?_
    have hF : AuxNs5938 σ L := fun c => hσ _ (hL c)
    exact 𝒞.fld_2228 σ hF b b c c (aux_lem_14947 hσ (𝒞.aux_sym_6535 b) hb) (aux_lem_14947 hσ (𝒞.aux_sym_6535 c) hc)
  · obtain ⟨b₀, χ₀, aux_sym_8036, hind, hχ₀⟩ := 𝒞.aux_sym_7162
    obtain ⟨σ, h_step_50796, hσ⟩ := ring_hom_alg_hom_eq_lem_48 hA hind hu
    have hF : AuxNs5938 σ L := fun c => h_step_50796 _
    obtain ⟨b, κ, hκ⟩ := 𝒞.aux_sym_9975 σ hF b₀
    have hκ' : ∀ i, σ (𝒞.p b₀ i) = κ * 𝒞.p b i := fun i => by simpa using congrFun hκ i
    have h_step_20038 : σ (𝒞.p b₀ (𝒞.f none)) ≠ 0 := by simpa using aux_sym_8036
    have h_step_18868 : κ ≠ 0 := fun h => h_step_20038 (by rw [hκ', h, zero_mul])
    have h_step_8747 : 𝒞.p b (𝒞.f none) ≠ 0 := fun h => h_step_20038 (by rw [hκ', h, mul_zero])
    obtain ⟨h, hP⟩ := 𝒞.fld_118 σ hF b₀ b ⟨κ, hκ⟩
    refine ⟨b, (σ : ℂ →+* ℂ).comp χ₀, h_step_8747, funext fun i => ?_, ?_⟩
    · rw [← hσ i]
      simp only [aux_decl_202, aux_sym_177, map_div₀, hκ', mul_div_mul_left _ _ h_step_18868]
    · rw [← hP]
      exact (aux_sym_5060 ℂ (σ : ℂ →+* ℂ) (aux_sym_363 K) h).2 _ χ₀ hχ₀

end aux_sym_5167.aux_sym_6953.AuxNs108
