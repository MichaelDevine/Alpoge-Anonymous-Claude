import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly79
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

namespace aux_sym_5167.AuxNs6291.AuxNs4657.AuxNs5362

open aux_sym_5167.AuxNs6291

def derivationSubmoduleComplexDef (Ω : Type) [Field Ω] [Algebra ℂ Ω] : Submodule Ω (Derivation ℤ Ω Ω) where
  carrier := {d | aux_sym_9993 d}
  add_mem' := by
    intro a b ha hb c
    rw [Derivation.add_apply, ha c, hb c, add_zero]
  zero_mem' := by
    intro c
    rfl
  smul_mem' := by
    intro r d hd c
    rw [Derivation.smul_apply, hd c, smul_zero]

private theorem eq_zero_of_derivation_complex_lem_7 (hD : auxDef_10453) {Ω : Type} [Field Ω] [Algebra ℂ Ω] {ι : Type}
    {y : ι → Ω} (hy : IsTranscendenceBasis ℂ y) {d : Derivation ℤ Ω Ω} (hd : aux_sym_9993 d)
    (h0 : ∀ i, d (y i) = 0) : d = 0 := by
  obtain ⟨e, -, he⟩ := (hD ℂ Ω).1 ι y hy 0 0
  have h1 := he d ⟨fun c => by rw [hd c]; rfl, fun i => by rw [h0 i]; rfl⟩
  have h2 := he 0 ⟨fun c => rfl, fun i => rfl⟩
  rw [h1, h2]

theorem finrank_eq_of_complex_lem (hD : auxDef_10453) (Ω : Type) [Field Ω] [Algebra ℂ Ω] {s : ℕ}
    (hs : Algebra.trdeg ℂ Ω = s) :
    Module.Finite Ω (derivationSubmoduleComplexDef Ω) ∧ Module.finrank Ω (derivationSubmoduleComplexDef Ω) = s := by
  have : FaithfulSMul ℂ Ω :=
    (faithfulSMul_iff_algebraMap_injective ℂ Ω).mpr (algebraMap ℂ Ω).injective
  obtain ⟨ι, y, hy⟩ := exists_isTranscendenceBasis' ℂ Ω
  have hcard : Cardinal.mk ι = s := hy.cardinalMk_eq_trdeg.trans hs
  have : Finite ι := Cardinal.lt_aleph0_iff_finite.mp (hcard ▸ Cardinal.natCast_lt_aleph0 (n := s))
  have := Fintype.ofFinite ι
  have hc : Fintype.card ι = s := by
    rw [Cardinal.mk_fintype] at hcard
    exact_mod_cast hcard
  let f : derivationSubmoduleComplexDef Ω →ₗ[Ω] (ι → Ω) :=
    { toFun := fun d i => (d : Derivation ℤ Ω Ω) (y i)
      map_add' := fun a b => by ext i; simp
      map_smul' := fun r a => by ext i; simp }
  have hbij : Function.Bijective f := by
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro d hd
      apply Subtype.ext
      exact eq_zero_of_derivation_complex_lem_7 hD hy d.2 (fun i => congrFun hd i)
    · intro v
      obtain ⟨e, ⟨he1, aux_sym_5187⟩, -⟩ := (hD ℂ Ω).1 ι y hy 0 v
      exact ⟨⟨e, fun c => by rw [he1 c]; rfl⟩, funext fun i => aux_sym_5187 i⟩
  let eqv := LinearEquiv.ofBijective f hbij
  refine ⟨Module.Finite.equiv eqv.symm, ?_⟩
  rw [eqv.finrank_eq, Module.finrank_fintype_fun_eq_card, hc]

private def intermediateFieldDef_47 {Ω : Type} [Field Ω] [Algebra ℂ Ω] (d : Derivation ℤ Ω Ω) (hd : aux_sym_9993 d) :
    IntermediateField ℂ Ω where
  carrier := {z | d z = 0}
  mul_mem' := by
    intro a b ha hb
    change d a = 0 at ha
    change d b = 0 at hb
    change d (a * b) = 0
    rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
  add_mem' := by
    intro a b ha hb
    change d a = 0 at ha
    change d b = 0 at hb
    change d (a + b) = 0
    rw [map_add, ha, hb, add_zero]
  algebraMap_mem' := fun c => hd c
  inv_mem' := by
    intro a ha
    change d a = 0 at ha
    change d a⁻¹ = 0
    rw [Derivation.leibniz_inv, ha, smul_zero]

theorem aux_eq_zero_lem_3 (hD : auxDef_10453) {Ω : Type} [Field Ω] [Algebra ℂ Ω] (S : Set Ω)
    (halg : Algebra.IsAlgebraic (IntermediateField.adjoin ℂ S) Ω) (d : Derivation ℤ Ω Ω)
    (hd : aux_sym_9993 d) (hS : ∀ z ∈ S, d z = 0) : d = 0 := by
  set K := IntermediateField.adjoin ℂ S
  have hK : K ≤ intermediateFieldDef_47 d hd := IntermediateField.adjoin_le_iff.mpr hS
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  ext z
  have hz : IsAlgebraic K z := Algebra.IsAlgebraic.isAlgebraic z
  exact ((hD K Ω).2 z).mp hz d (fun c => hK c.2)

variable {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F]

omit [AuxNs699 k F] in
private theorem aux_eq_zero_lem_580 : (0 : AuxNs84 k F).aux_sym_377 = 0 := by
  simp [AuxNs84.aux_sym_377]

omit [AuxNs699 k F] in
private theorem finsupp_eq_lem_38 (P : aux_sym_9762 k F) (n : ℤ) :
    AuxNs84.aux_sym_377 (Finsupp.single P n) = n := by
  unfold AuxNs84.aux_sym_377
  exact Finsupp.sum_single_index rfl

theorem finrank_eq_lem_74 (hL : AuxNs2638) (X : Frame k F) :
    (Module.finrank k (X.R 2 0) : ℤ) = 3 * aux_sym_2928 k F - 3 + Module.finrank k (X.R (-1) 0) := by
  have h := hL.aux_sym_3234 k F X ((2 : ℤ) • X.K + 0)
  have hK := hL.fld_1093 k F X
  have hE : X.K - ((2 : ℤ) • X.K + 0) = (-1 : ℤ) • X.K + 0 := by abel
  rw [hE, AuxNs84.aux_lem_25787, AuxNs84.aux_lem_9692, aux_eq_zero_lem_580, hK] at h
  unfold Frame.R
  linarith

theorem finrank_finsupp_eq_lem (hL : AuxNs2638) (P : aux_sym_9762 k F) {N : ℕ}
    (hN : 2 * (aux_sym_2928 k F : ℤ) - 2 < N) :
    (Module.finrank k (aux_sym_2217 k (Finsupp.single P (N : ℤ))) : ℤ) = N + 1 - aux_sym_2928 k F := by
  have h := hL.fld_1690 k F (Finsupp.single P (N : ℤ)) (by rw [finsupp_eq_lem_38]; exact hN)
  rw [finsupp_eq_lem_38] at h
  exact h

theorem aux_lem_24872 (hL : AuxNs2638) (P : aux_sym_9762 k F) {N : ℕ} (hN : 2 * aux_sym_2928 k F ≤ N + 1) :
    ∃ u ∈ aux_sym_2217 k (Finsupp.single P ((N + 1 : ℕ) : ℤ)), ¬ P.aux_decl_218 (-N) u := by
  have hE : Finsupp.single P ((N + 1 : ℕ) : ℤ) - Finsupp.single P 1 = Finsupp.single P (N : ℤ) := by
    rw [← Finsupp.single_sub]
    congr 1
    push_cast
    ring
  have h := hL.fld_2718 k F (Finsupp.single P ((N + 1 : ℕ) : ℤ)) P (by rw [finsupp_eq_lem_38]; exact_mod_cast hN)
  rw [hE] at h
  by_contra hno
  push Not at hno
  have hle : aux_sym_2217 k (Finsupp.single P ((N + 1 : ℕ) : ℤ)) ≤ aux_sym_2217 k (Finsupp.single P (N : ℤ)) := by
    intro u hu
    have hu' := (hL.aux_sym_3971 k F _ u).mp hu
    rw [hL.aux_sym_3971 k F]
    intro Q
    by_cases hQ : Q = P
    · subst hQ
      simpa using hno u hu
    · simpa [Finsupp.single_apply, Ne.symm hQ] using hu' Q
  have : FiniteDimensional k (aux_sym_2217 k (Finsupp.single P (N : ℤ))) := hL.fld_1753 k F _
  have := Submodule.finrank_mono hle
  omega

end aux_sym_5167.AuxNs6291.AuxNs4657.AuxNs5362
