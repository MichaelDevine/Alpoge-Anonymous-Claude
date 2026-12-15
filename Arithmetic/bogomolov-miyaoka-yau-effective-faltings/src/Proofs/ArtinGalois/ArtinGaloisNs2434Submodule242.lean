import Proofs.PolynomialRings.ArtinGaloisNs2148Flat
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148.ArtinGaloisNs2434

open Arithmetic2.CoreArithmeticNs3662

def submoduleDef_242 (Ω : Type) [Field Ω] [Algebra ℂ Ω] : Submodule Ω (Derivation ℤ Ω Ω) where
  carrier := {d | PolynomialRingsChainNs4 d}
  add_mem' := by
    intro a b ha hb c
    rw [Derivation.add_apply, ha c, hb c, add_zero]
  zero_mem' := by
    intro c
    rfl
  smul_mem' := by
    intro r d hd c
    rw [Derivation.smul_apply, hd c, smul_zero]

private theorem artin_galois_eq_zero_lem_848 (hD : IsDerivSumExistsPred4) {Ω : Type} [Field Ω] [Algebra ℂ Ω] {ι : Type}
    {y : ι → Ω} (hy : IsTranscendenceBasis ℂ y) {d : Derivation ℤ Ω Ω} (hd : PolynomialRingsChainNs4 d)
    (h0 : ∀ i, d (y i) = 0) : d = 0 := by
  obtain ⟨e, -, he⟩ := (hD ℂ Ω).1 ι y hy 0 0
  have h1 := he d ⟨fun c => by rw [hd c]; rfl, fun i => by rw [h0 i]; rfl⟩
  have h2 := he 0 ⟨fun c => rfl, fun i => rfl⟩
  rw [h1, h2]

theorem finrank_eq_lem_44 (hD : IsDerivSumExistsPred4) (Ω : Type) [Field Ω] [Algebra ℂ Ω] {s : ℕ}
    (hs : Algebra.trdeg ℂ Ω = s) :
    Module.Finite Ω (submoduleDef_242 Ω) ∧ Module.finrank Ω (submoduleDef_242 Ω) = s := by
  have : FaithfulSMul ℂ Ω :=
    (faithfulSMul_iff_algebraMap_injective ℂ Ω).mpr (algebraMap ℂ Ω).injective
  obtain ⟨ι, y, hy⟩ := exists_isTranscendenceBasis' ℂ Ω
  have hcard : Cardinal.mk ι = s := hy.cardinalMk_eq_trdeg.trans hs
  have : Finite ι := Cardinal.lt_aleph0_iff_finite.mp (hcard ▸ Cardinal.natCast_lt_aleph0 (n := s))
  have := Fintype.ofFinite ι
  have hc : Fintype.card ι = s := by
    rw [Cardinal.mk_fintype] at hcard
    exact_mod_cast hcard
  let f : submoduleDef_242 Ω →ₗ[Ω] (ι → Ω) :=
    { toFun := fun d i => (d : Derivation ℤ Ω Ω) (y i)
      map_add' := fun a b => by ext i; simp
      map_smul' := fun r a => by ext i; simp }
  have hbij : Function.Bijective f := by
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro d hd
      apply Subtype.ext
      exact artin_galois_eq_zero_lem_848 hD hy d.2 (fun i => congrFun hd i)
    · intro v
      obtain ⟨e, ⟨he1, matrix_linear_eq_lem_6442⟩, -⟩ := (hD ℂ Ω).1 ι y hy 0 v
      exact ⟨⟨e, fun c => by rw [he1 c]; rfl⟩, funext fun i => matrix_linear_eq_lem_6442 i⟩
  let eqv := LinearEquiv.ofBijective f hbij
  refine ⟨Module.Finite.equiv eqv.symm, ?_⟩
  rw [eqv.finrank_eq, Module.finrank_fintype_fun_eq_card, hc]

private def artinGaloisDef_1020 {Ω : Type} [Field Ω] [Algebra ℂ Ω] (d : Derivation ℤ Ω Ω) (hd : PolynomialRingsChainNs4 d) :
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

theorem artin_galois_eq_zero_lem_2 (hD : IsDerivSumExistsPred4) {Ω : Type} [Field Ω] [Algebra ℂ Ω] (S : Set Ω)
    (halg : Algebra.IsAlgebraic (IntermediateField.adjoin ℂ S) Ω) (d : Derivation ℤ Ω Ω)
    (hd : PolynomialRingsChainNs4 d) (hS : ∀ z ∈ S, d z = 0) : d = 0 := by
  set K := IntermediateField.adjoin ℂ S
  have hK : K ≤ artinGaloisDef_1020 d hd := IntermediateField.adjoin_le_iff.mpr hS
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap ℂ K).injective
  ext z
  have hz : IsAlgebraic K z := Algebra.IsAlgebraic.isAlgebraic z
  exact ((hD K Ω).2 z).mp hz d (fun c => hK c.2)

variable {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]

omit [MatrixLinearNs232 k F] in
private theorem artin_galois_eq_zero_lem_228 : (0 : SchemesCurvesNs8 k F).deg_ne_lem = 0 := by
  simp [SchemesCurvesNs8.deg_ne_lem]

omit [MatrixLinearNs232 k F] in
private theorem polynomial_rings_eq_lem_1690 (P : Place k F) (n : ℤ) :
    SchemesCurvesNs8.deg_ne_lem (Finsupp.single P n) = n := by
  unfold SchemesCurvesNs8.deg_ne_lem
  exact Finsupp.sum_single_index rfl

theorem finrank_eq_lem_290 (hL : LinearRecurrenceNs64) (X : Frame k F) :
    (Module.finrank k (X.R 2 0) : ℤ) = 3 * genus k F - 3 + Module.finrank k (X.R (-1) 0) := by
  have h := hL.val_fld_1850 k F X ((2 : ℤ) • X.K + 0)
  have hK := hL.val_fld_2456 k F X
  have hE : X.K - ((2 : ℤ) • X.K + 0) = (-1 : ℤ) • X.K + 0 := by abel
  rw [hE, SchemesCurvesNs8.witt_subspace_le_lem_1044, SchemesCurvesNs8.matrix_linear_le_lem_708, artin_galois_eq_zero_lem_228, hK] at h
  unfold Frame.R
  linarith

theorem finrank_eq_lem_72 (hL : LinearRecurrenceNs64) (P : Place k F) {N : ℕ}
    (hN : 2 * (genus k F : ℤ) - 2 < N) :
    (Module.finrank k (matrixDef_200 k (Finsupp.single P (N : ℤ))) : ℤ) = N + 1 - genus k F := by
  have h := hL.val_fld_3828 k F (Finsupp.single P (N : ℤ)) (by rw [polynomial_rings_eq_lem_1690]; exact hN)
  rw [polynomial_rings_eq_lem_1690] at h
  exact h

theorem matrix_linear_exists_lem_1142 (hL : LinearRecurrenceNs64) (P : Place k F) {N : ℕ} (hN : 2 * genus k F ≤ N + 1) :
    ∃ u ∈ matrixDef_200 k (Finsupp.single P ((N + 1 : ℕ) : ℤ)), ¬ P.suppSumProdDef (-N) u := by
  have hE : Finsupp.single P ((N + 1 : ℕ) : ℤ) - Finsupp.single P 1 = Finsupp.single P (N : ℤ) := by
    rw [← Finsupp.single_sub]
    congr 1
    push_cast
    ring
  have h := hL.val_fld_6142 k F (Finsupp.single P ((N + 1 : ℕ) : ℤ)) P (by rw [polynomial_rings_eq_lem_1690]; exact_mod_cast hN)
  rw [hE] at h
  by_contra hno
  push Not at hno
  have hle : matrixDef_200 k (Finsupp.single P ((N + 1 : ℕ) : ℤ)) ≤ matrixDef_200 k (Finsupp.single P (N : ℤ)) := by
    intro u hu
    have hu' := (hL.val_fld_2362 k F _ u).mp hu
    rw [hL.val_fld_2362 k F]
    intro Q
    by_cases hQ : Q = P
    · subst hQ
      simpa using hno u hu
    · simpa [Finsupp.single_apply, Ne.symm hQ] using hu' Q
  have : FiniteDimensional k (matrixDef_200 k (Finsupp.single P (N : ℤ))) := hL.val_fld_3990 k F _
  have := Submodule.finrank_mono hle
  omega

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148.ArtinGaloisNs2434
