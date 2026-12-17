module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly55
public import Proofs.NumberField.NumberFieldPlaceValuation9
public import Proofs.Galois.GaloisIntermediateFieldPolyDefs

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_3096

open NumberField IsDedekindDomain Module aux_sym_6463.V AuxNs4718

structure AuxNs4701 {F : Type} [Field F] [NumberField F] (K k L : Type) [Field K] [Field k] [Field L] [Algebra F L]
    [Algebra K L] [Algebra k L] (l : HeightOneSpectrum (𝓞 F)) : Type 1 where
  aux_sym_1599 : Type
  fld_1608 : Type
  [auxDef_4765 : Field aux_sym_1599]
  [h_step_33951 : Field fld_1608]
  [algebra : Algebra aux_sym_1599 fld_1608]
  [isAlgClosed : IsAlgClosed aux_sym_1599]
  [fn : aux_sym_6047 aux_sym_1599 fld_1608]
  reduction : AuxNs353 k L aux_sym_1599 fld_1608
  liesOver : reduction.auxDef_100 l
  good : reduction.AuxNs6404 K
  coord : K
  isPrimitive : reduction.AuxNs456 (algebraMap K L coord)

attribute [instance] AuxNs4701.auxDef_4765 AuxNs4701.h_step_33951 AuxNs4701.algebra AuxNs4701.isAlgClosed AuxNs4701.fn

def AuxNs4701.aux_decl_422 {F K k L : Type} [Field F] [NumberField F] [Field K] [Field k] [Field L] [Algebra F K]
    [Algebra F k] [Algebra F L] [Algebra K L] [Algebra k L] [IsScalarTower F K L] [IsScalarTower F k L]
    {l : HeightOneSpectrum (𝓞 F)} (r : AuxNs4701 K k L l) (x : K) (n : ℕ) : Submodule (𝓞 F) K where
  carrier := {h | r.reduction.AuxNs6697 F x r.coord n h}
  zero_mem' := ⟨zero_mem _, by simp⟩
  add_mem' := fun h h' => ⟨add_mem h.1 h'.1, by rw [add_div, map_add]; exact add_mem h.2 h'.2⟩
  smul_mem' := fun a h hh => by
    rw [← algebraMap_smul F a]
    refine ⟨Submodule.smul_mem _ _ hh.1, ?_⟩
    rw [smul_div_assoc, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply]
    exact mul_mem ((r.liesOver _).2 (l.valuation_le_one a)) hh.2

structure aux_sym_2482 (g d : ℕ) : Type 1 where
  F : Type
  K : Type
  L : Type
  [h_step_13555 : Field F]
  [numberField : NumberField F]
  [aux_sym_1329 : Field K]
  [h_step_42172 : Field L]
  [h_step_761 : Algebra F K]
  [h_step_35254 : Algebra F L]
  [h_step_2973 : Algebra K L]
  [h_step_52408 : Algebra (AlgebraicClosure F) L]
  [h_step_51678 : IsScalarTower F K L]
  [h_step_44738 : IsScalarTower F (AlgebraicClosure F) L]
  [isPushout : Algebra.IsPushout F K (AlgebraicClosure F) L]
  [fn : aux_sym_6047 (AlgebraicClosure F) L]
  finrank_eq : finrank ℚ F = d
  aux_sym_9579 : aux_sym_2928 (AlgebraicClosure F) L = g
  x : K
  transcendental : Transcendental F x
  S : Finset (HeightOneSpectrum (𝓞 F))
  place : ∀ l ∉ S, AuxNs4701 K (AlgebraicClosure F) L l

attribute [instance] aux_sym_2482.h_step_13555 aux_sym_2482.numberField aux_sym_2482.aux_sym_1329 aux_sym_2482.h_step_42172 aux_sym_2482.h_step_761 aux_sym_2482.h_step_35254
  aux_sym_2482.h_step_2973 aux_sym_2482.h_step_52408 aux_sym_2482.h_step_51678 aux_sym_2482.h_step_44738 aux_sym_2482.isPushout aux_sym_2482.fn

abbrev aux_sym_8316 (g d : ℕ) : ℕ := (d + 1) * (7 * (g - 1))

namespace aux_sym_2482

variable {g d : ℕ} (X : aux_sym_2482 g d)

abbrev aux_sym_354 : Type := AlgebraicClosure X.F

abbrev aux_sym_4787 (n : ℕ) : Submodule X.F X.K := aux_decl_58 X.F X.aux_sym_354 X.L X.x n

abbrev aux_decl_422 (l : HeightOneSpectrum (𝓞 X.F)) (hl : l ∉ X.S) (n : ℕ) : Submodule (𝓞 X.F) X.K :=
  (X.place l hl).aux_decl_422 X.x n

abbrev size : ℝ := conductorSize_2 X.F X.S

def auxDef_12194 (c : ℕ) : Prop := ∀ l ∉ X.S, ∀ i : ℕ, 0 < i → i ≤ c → (i : 𝓞 X.F) ∉ l.asIdeal

structure AuxStruct (J : ℝ) (e : Fin (aux_sym_8316 g d) → X.K) : Prop where
  span_eq : Submodule.span X.F (Set.range e) = X.aux_sym_4787 4
  fld_1590 : AuxNs5886 X.F (8 * g - 8) e J

structure AuxNs63 (J : ℝ) (e : Fin (aux_sym_8316 g d) → X.K) : Prop extends X.AuxStruct J e where
  fld_2602 : ∀ l (hl : l ∉ X.S), valuationSubmoduleFinsetDef l e = X.aux_decl_422 l hl 4

def AuxNs154 (B : ℝ) : Prop :=
  ∃ (Λ Λ' : Submodule (𝓞 X.F) X.K) (N N' : InfinitePlace X.F → X.K → ℝ) (n' : ℕ)
    (f : Fin (7 * (g - 1)) → X.K) (lam : Fin (7 * (g - 1)) → ℝ) (f' : Fin n' → X.K) (h_step_53604 : Fin n' → ℝ),
    AuxStruct253 (X.aux_sym_4787 4) Λ N (Real.exp B) f lam ∧
    AuxStruct253 (X.aux_sym_4787 (4 * (8 * g - 8))) Λ' N' (Real.exp B) f' h_step_53604 ∧
    (∀ l (hl : l ∉ X.S), Λ ≤ X.aux_decl_422 l hl 4 ∧
      ∀ s ∈ X.aux_decl_422 l hl 4, ∃ a : 𝓞 X.F, a ∉ l.asIdeal ∧ a • s ∈ Λ) ∧
    (∀ s : Fin (8 * g - 8) → X.K, (∀ i, s i ∈ Λ) → ∏ i, s i ∈ Λ') ∧
    (∀ v, ∀ s ∈ X.aux_sym_4787 4, 0 ≤ N v s) ∧
    (∀ v (s : Fin (8 * g - 8) → X.K), (∀ i, s i ∈ X.aux_sym_4787 4) → N' v (∏ i, s i) ≤ Real.exp B * ∏ i, N v (s i)) ∧
    (∀ a, lam a ≤ Real.exp B) ∧ ∀ a, Real.exp (-B) ≤ h_step_53604 a

end aux_sym_2482

def AuxNs42 : Prop :=
  ∀ g d : ℕ, 2 ≤ g → ∀ δ > (0 : ℝ), ∃ c : ℕ, ∃ ρ > (0 : ℝ), ∀ X : aux_sym_2482 g d, X.auxDef_12194 c →
    ∀ (J : ℝ) (e : Fin (aux_sym_8316 g d) → X.K), X.AuxNs63 J e → X.size ≤ ρ * J → X.AuxNs154 (δ * J)

end aux_sym_5167.aux_sym_3096
