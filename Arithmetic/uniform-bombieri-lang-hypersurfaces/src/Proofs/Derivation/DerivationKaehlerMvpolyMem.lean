module
public import Proofs.Measure.MeasureDerivationMvpolyEq
public import Proofs.MvPolynomial.MvpolyIdealLocalizationMem
public import Mathlib.RingTheory.Smooth.Basic
import Proofs.Derivation.DerivationLinearMapLocalizationEq

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs256

open MvPolynomial

variable {B K ι ν : Type} [CommRing B] [Field K] [Algebra B K] {g : ℕ} {B' : Type} [CommRing B'] [Algebra B B'] [Algebra B' K] [IsScalarTower B B' K]

theorem aux_mem_lem_56 (y : ι → K) (c : ι) {t : K} (ht : t ∈ aux_sym_7565 B y c) : t ∈ aux_sym_7565 B' y c := by
  unfold aux_sym_7565 at ht ⊢
  have h : Algebra.adjoin B (Set.range fun a => y a / y c) ≤
      (Algebra.adjoin B' (Set.range fun a => y a / y c)).restrictScalars B :=
    Algebra.adjoin_le (by rw [Subalgebra.coe_restrictScalars]; exact Algebra.subset_adjoin)
  exact h ht

theorem aux_mem_lem_1703 (y : ι → K) (m : ℕ) {t : K} (ht : t ∈ aux_sym_2433 B y m) : t ∈ aux_sym_2433 B' y m := by
  unfold aux_sym_2433 at ht ⊢
  rw [Submodule.span_pow] at ht ⊢
  exact Submodule.span_le_restrictScalars B B' _ ht

theorem mem_of_localization_submonoid_lem (S : Submonoid B) [IsLocalization S B'] (y : ι → K) (c : ι) {t : K}
    (ht : t ∈ aux_sym_7565 B' y c) : ∃ s ∈ S, s • t ∈ aux_sym_7565 B y c := by
  induction ht using Algebra.adjoin_induction with
  | mem x hx => exact ⟨1, S.one_mem, by rw [one_smul]; exact Algebra.subset_adjoin hx⟩
  | algebraMap r =>
    obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.surj S r
    refine ⟨s, s.2, ?_⟩
    have e : (s : B) • algebraMap B' K r = algebraMap B K a := by
      rw [Algebra.smul_def, IsScalarTower.algebraMap_apply B B' K, IsScalarTower.algebraMap_apply B B' K a,
        ← map_mul, ← h, mul_comm]
    rw [e]
    exact Subalgebra.algebraMap_mem _ a
  | add x y _ _ hx hy =>
    obtain ⟨s, hs, hx⟩ := hx
    obtain ⟨s', hs', hy⟩ := hy
    refine ⟨s * s', S.mul_mem hs hs', ?_⟩
    have e1 : (s * s') • x = s' • (s • x) := by rw [mul_comm, mul_smul]
    have e2 : (s * s') • y = s • (s' • y) := by rw [mul_smul]
    rw [smul_add, e1, e2]
    exact add_mem (Subalgebra.smul_mem _ hx _) (Subalgebra.smul_mem _ hy _)
  | mul x y _ _ hx hy =>
    obtain ⟨s, hs, hx⟩ := hx
    obtain ⟨s', hs', hy⟩ := hy
    refine ⟨s * s', S.mul_mem hs hs', ?_⟩
    have e : (s * s') • (x * y) = (s • x) * (s' • y) := by
      simp only [Algebra.smul_def, map_mul]
      ring
    rw [e]
    exact mul_mem hx hy

theorem aux_mem_lem_2159 (S : Submonoid B) [IsLocalization S B'] (y : ι → K) (m : ℕ) {t : K}
    (ht : t ∈ aux_sym_2433 B' y m) : ∃ s ∈ S, s • t ∈ aux_sym_2433 B y m := by
  unfold aux_sym_2433 at ht ⊢
  rw [Submodule.span_pow] at ht ⊢
  induction ht using Submodule.span_induction with
  | mem x hx => exact ⟨1, S.one_mem, by rw [one_smul]; exact Submodule.subset_span hx⟩
  | zero => exact ⟨1, S.one_mem, by rw [smul_zero]; exact zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨s, hs, hx⟩ := hx
    obtain ⟨s', hs', hy⟩ := hy
    refine ⟨s * s', S.mul_mem hs hs', ?_⟩
    have e1 : (s * s') • x = s' • (s • x) := by rw [mul_comm, mul_smul]
    have e2 : (s * s') • y = s • (s' • y) := by rw [mul_smul]
    rw [smul_add, e1, e2]
    exact add_mem (Submodule.smul_mem _ _ hx) (Submodule.smul_mem _ _ hy)
  | smul r x _ hx =>
    obtain ⟨s, hs, hx⟩ := hx
    obtain ⟨⟨a, u⟩, h⟩ := IsLocalization.surj S r
    refine ⟨u * s, S.mul_mem u.2 hs, ?_⟩
    have e : ((u : B) * s) • (r • x) = a • (s • x) := by
      simp only [Algebra.smul_def, map_mul, IsScalarTower.algebraMap_apply B B' K]
      rw [← h, map_mul]
      ring
    rw [e]
    exact Submodule.smul_mem _ _ hx

def algHomSubalgebraDef_8 (A : Subalgebra B K) (A' : Subalgebra B' K) (h : ∀ t ∈ A, t ∈ A') : A →ₐ[B] A' where
  toFun t := ⟨t, h t t.2⟩
  map_one' := Subtype.ext rfl
  map_mul' _ _ := Subtype.ext rfl
  map_zero' := Subtype.ext rfl
  map_add' _ _ := Subtype.ext rfl
  commutes' r := Subtype.ext (by simp [IsScalarTower.algebraMap_apply B B' K])

@[simp]
theorem eq_of_subalgebra_lem_3 (A : Subalgebra B K) (A' : Subalgebra B' K) (h : ∀ t ∈ A, t ∈ A') (t : A) :
    (algHomSubalgebraDef_8 A A' h t : K) = t :=
  rfl

variable (B B') in
def algHomDef_263 (y : ι → K) (c : ι) : aux_sym_7565 B y c →ₐ[B] aux_sym_7565 B' y c :=
  algHomSubalgebraDef_8 _ _ fun _ => aux_mem_lem_56 y c

@[simp]
theorem aux_eq_lem_7255 (y : ι → K) (c : ι) (t : aux_sym_7565 B y c) : (algHomDef_263 B B' y c t : K) = t :=
  eq_of_subalgebra_lem_3 _ _ _ t

theorem localization_lem_9 (S : Submonoid B) [IsLocalization S B'] (y : ι → K) (c : ι)
    [Algebra (aux_sym_7565 B y c) (aux_sym_7565 B' y c)] (aux_sym_5060 : ∀ t, (algebraMap (aux_sym_7565 B y c) (aux_sym_7565 B' y c) t : K) = t) :
    IsLocalization (Algebra.algebraMapSubmonoid (aux_sym_7565 B y c) S) (aux_sym_7565 B' y c) := by
  refine (isLocalization_iff _ _).2 ⟨?_, fun t => ?_, fun {a b} h => ⟨1, ?_⟩⟩
  · rintro ⟨_, s, hs, rfl⟩
    have e : algebraMap (aux_sym_7565 B y c) (aux_sym_7565 B' y c) (algebraMap B (aux_sym_7565 B y c) s) =
        algebraMap B' (aux_sym_7565 B' y c) (algebraMap B B' s) := by
      apply Subtype.ext
      rw [aux_sym_5060]
      exact IsScalarTower.algebraMap_apply B B' K s
    rw [e]
    exact (IsLocalization.map_units B' (⟨s, hs⟩ : S)).map _
  · obtain ⟨s, hs, hst⟩ := mem_of_localization_submonoid_lem S y c t.2
    refine ⟨(⟨s • (t : K), hst⟩, ⟨algebraMap B _ s, s, hs, rfl⟩), Subtype.ext ?_⟩
    simp only [Subalgebra.coe_mul, aux_sym_5060, Algebra.smul_def]
    rw [mul_comm]
    rfl
  · have e : (a : K) = b := by rw [← aux_sym_5060 a, ← aux_sym_5060 b, h]
    rw [Subtype.ext e]

theorem alg_hom_eq_of_localization_submonoid_lem (S : Submonoid B) [IsLocalization S B'] (y : ι → K) (c : ι) :
    ∃ e : TensorProduct B B' (aux_sym_7565 B y c) ≃ₐ[B'] aux_sym_7565 B' y c,
      ∀ t : aux_sym_7565 B y c, (e ((1 : B') ⊗ₜ[B] t) : K) = t := by
  let f := AlgHom.liftEquiv B B' (aux_sym_7565 B y c) (aux_sym_7565 B' y c) (algHomDef_263 B B' y c)
  have hf : ∀ (b : B') (t : aux_sym_7565 B y c), (f (b ⊗ₜ[B] t) : K) = algebraMap B' K b * t := fun b t => by
    rw [AlgHom.liftEquiv_tmul, Subalgebra.coe_smul, aux_eq_lem_7255, Algebra.smul_def]
  have key : ∀ x : TensorProduct B B' (aux_sym_7565 B y c), ∃ s ∈ S, ∃ a, s • x = (1 : B') ⊗ₜ[B] a := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul b a =>
      obtain ⟨⟨r, s⟩, h⟩ := IsLocalization.surj S b
      refine ⟨s, s.2, r • a, ?_⟩
      rw [TensorProduct.smul_tmul', Algebra.smul_def, mul_comm, h, Algebra.algebraMap_eq_smul_one,
        TensorProduct.smul_tmul]
    | add x x' hx hx' =>
      obtain ⟨s, hs, a, hx⟩ := hx
      obtain ⟨s', hs', a', hx'⟩ := hx'
      refine ⟨s * s', S.mul_mem hs hs', s' • a + s • a', ?_⟩
      rw [smul_add, mul_comm s s', mul_smul, hx, mul_comm s' s, mul_smul, hx', TensorProduct.tmul_add,
        TensorProduct.tmul_smul, TensorProduct.tmul_smul]
  have inj : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).2 fun x hx => ?_
    obtain ⟨s, hs, a, hsx⟩ := key x
    have ha : a = 0 := by
      have h1 : f (s • x) = 0 := by rw [← algebraMap_smul B', map_smul, hx, smul_zero]
      rw [hsx] at h1
      apply Subtype.ext
      have h2 := congrArg (fun z : aux_sym_7565 B' y c => (z : K)) h1
      simpa [hf] using h2
    have h3 : algebraMap B B' s • x = 0 := by rw [algebraMap_smul, hsx, ha, TensorProduct.tmul_zero]
    have hu : IsUnit (algebraMap B B' s) := IsLocalization.map_units B' (⟨s, hs⟩ : S)
    exact hu.smul_eq_zero.1 h3
  have surj : Function.Surjective f := by
    intro t
    obtain ⟨s, hs, hst⟩ := mem_of_localization_submonoid_lem S y c t.2
    refine ⟨IsLocalization.mk' B' (1 : B) (⟨s, hs⟩ : S) ⊗ₜ[B] ⟨s • (t : K), hst⟩, Subtype.ext ?_⟩
    rw [hf]
    change algebraMap B' K _ * (s • (t : K)) = t
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply B B' K, ← mul_assoc, ← map_mul,
      IsLocalization.mk'_spec, map_one, map_one, one_mul]
  have bij : Function.Bijective f := ⟨inj, surj⟩
  refine ⟨AlgEquiv.ofBijective f bij, fun t => ?_⟩
  rw [AlgEquiv.ofBijective_apply, hf, map_one, one_mul]

theorem of_localization_submonoid_lem_2 (S : Submonoid B) [IsLocalization S B'] (y : ι → K) (c : ι)
    (h : Algebra.Smooth B (aux_sym_7565 B y c)) : Algebra.Smooth B' (aux_sym_7565 B' y c) := by
  obtain ⟨e, -⟩ := alg_hom_eq_of_localization_submonoid_lem (B' := B') S y c
  exact Algebra.Smooth.of_equiv e

theorem localization_alg_hom_mem_lem [IsNoetherianRing B] [Finite ι] (S : Submonoid B) [IsLocalization S B']
    (y : ι → K) (c : ι) (h : Algebra.Smooth B' (aux_sym_7565 B' y c)) :
    ∃ a ∈ S, ∀ (S'' : Submonoid B) (B'' : Type) [CommRing B''] [Algebra B B''] [Algebra B'' K]
      [IsScalarTower B B'' K] [IsLocalization S'' B''], IsUnit (algebraMap B B'' a) →
        Algebra.Smooth B'' (aux_sym_7565 B'' y c) := by
  let _ : Algebra (aux_sym_7565 B y c) (aux_sym_7565 B' y c) := (algHomDef_263 B B' y c).toRingHom.toAlgebra
  have := localization_lem_9 (B' := B') S y c fun t => aux_eq_lem_7255 y c t
  have : IsScalarTower B (aux_sym_7565 B y c) (aux_sym_7565 B' y c) :=
    IsScalarTower.of_algebraMap_eq fun r => ((algHomDef_263 B B' y c).commutes r).symm
  have : Algebra.FinitePresentation B (aux_sym_7565 B y c) :=
    Algebra.FinitePresentation.of_finiteType.1 (Algebra.FiniteType.adjoin_of_finite (Set.finite_range _))
  obtain ⟨a, ha, H⟩ := AuxNs5190.alg_hom_mem_of_localization_submonoid_lem (P := B) (C := aux_sym_7565 B y c) S B'
    (aux_sym_7565 B' y c)
  refine ⟨a, ha, fun S'' B'' _ _ _ _ _ hu => ?_⟩
  have := H B'' hu
  obtain ⟨e, -⟩ := alg_hom_eq_of_localization_submonoid_lem (B' := B'') S'' y c
  exact Algebra.Smooth.of_equiv e

theorem AuxNs1344.of_localization_submonoid_lem_3 (S : Submonoid B) [IsLocalization S B'] {y : ι → K}
    (P : AuxNs1344 B ν g y) (P' : AuxNs1344 B' ν g y) (hd : ∀ j f, P'.deriv j f = P.deriv j f) (c : ι)
    (hs : Algebra.Smooth B (aux_sym_7565 B y c)) (h : P'.kaehlerDerivSumDef c) : P.kaehlerDerivSumDef c := by
  intro m u v hz
  let _ : Algebra (aux_sym_7565 B y c) (aux_sym_7565 B' y c) := (algHomDef_263 B B' y c).toRingHom.toAlgebra
  have aux_sym_5060 : ∀ t, (algebraMap (aux_sym_7565 B y c) (aux_sym_7565 B' y c) t : K) = t := fun t => aux_eq_lem_7255 y c t
  have := localization_lem_9 (B' := B') S y c aux_sym_5060
  have : IsScalarTower B (aux_sym_7565 B y c) (aux_sym_7565 B' y c) :=
    IsScalarTower.of_algebraMap_eq fun r => ((algHomDef_263 B B' y c).commutes r).symm
  have hinj : Function.Injective (algebraMap (aux_sym_7565 B y c) (aux_sym_7565 B' y c)) := fun a b hab =>
    Subtype.ext (by rw [← aux_sym_5060 a, ← aux_sym_5060 b, hab])
  obtain ⟨σ, hσ⟩ := Module.projective_def'.1
    (inferInstance : Module.Projective (aux_sym_7565 B y c) Ω[aux_sym_7565 B y c⁄B])
  suffices h_step_7297 : σ (∑ i, u i • KaehlerDifferential.D B (aux_sym_7565 B y c) (v i)) = 0 by
    have h1 := LinearMap.congr_fun hσ (∑ i, u i • KaehlerDifferential.D B (aux_sym_7565 B y c) (v i))
    rw [LinearMap.comp_apply, h_step_7297, map_zero, LinearMap.id_apply] at h1
    exact h1.symm
  refine Finsupp.ext fun x => ?_
  let φ : Ω[aux_sym_7565 B y c⁄B] →ₗ[aux_sym_7565 B y c] aux_sym_7565 B y c := Finsupp.lapply x ∘ₗ σ
  obtain ⟨E, hE⟩ := aux_sym_5167.AuxStruct51.derivation_alg_hom_eq_of_localization_lem_2 (L := aux_sym_7565 B' y c)
    (Algebra.algebraMapSubmonoid (aux_sym_7565 B y c) S) (φ.compDer (KaehlerDifferential.D B (aux_sym_7565 B y c)))
  have h_step_4308 : ∀ b : B', E (algebraMap B' (aux_sym_7565 B' y c) b) = 0 := by
    intro b
    obtain ⟨⟨r, s⟩, hb⟩ := IsLocalization.surj S b
    have h1 := congrArg (fun z => E (algebraMap B' (aux_sym_7565 B' y c) z)) hb
    simp only [map_mul, Derivation.leibniz, ← IsScalarTower.algebraMap_apply, Derivation.map_algebraMap,
      smul_zero, zero_add] at h1
    have hu : IsUnit (algebraMap B (aux_sym_7565 B' y c) s) := by
      rw [IsScalarTower.algebraMap_apply B B' (aux_sym_7565 B' y c)]
      exact (IsLocalization.map_units B' s).map _
    exact hu.smul_eq_zero.1 h1
  let E' : Derivation B' (aux_sym_7565 B' y c) (aux_sym_7565 B' y c) :=
    { toFun := E
      map_add' := E.map_add
      map_smul' := fun b t => by
        show E (b • t) = b • E t
        rw [Algebra.smul_def b t, Derivation.leibniz, h_step_4308, smul_zero, add_zero, smul_eq_mul, ← Algebra.smul_def]
      map_one_eq_zero' := E.map_one_eq_zero
      leibniz' := E.leibniz }
  have h1 := h m (fun i => algHomDef_263 B B' y c (u i)) (fun i => algHomDef_263 B B' y c (v i)) fun j => by
    simp only [aux_eq_lem_7255, hd]
    exact hz j
  have h2 := congrArg E'.liftKaehlerDifferential h1
  simp only [map_sum, map_smul, Derivation.liftKaehlerDifferential_comp_D, map_zero] at h2
  rw [Finsupp.coe_zero, Pi.zero_apply]
  apply hinj
  rw [map_zero, ← h2]
  change algebraMap _ _ (φ _) = _
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, map_mul, smul_eq_mul]
  change _ = algebraMap _ _ (u i) * E (algebraMap _ _ (v i))
  rw [hE]
  rfl

end aux_sym_5167.AuxNs256
