import Proofs.Scheme.SchemeSheafNumberFieldEq4

noncomputable section
namespace aux_sym_5167.AuxNs6225.aux_sym_956
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential AuxNs2369 TopologicalSpace
open scoped TensorProduct

namespace AuxNs6343
open IsLocalRing

theorem irreducible {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {π : O}
    (h1 : π ∈ maximalIdeal O) (h2 : π ∉ maximalIdeal O ^ 2) : Irreducible π := by
  refine ⟨h1, fun a b hab => ?_⟩
  by_contra h
  push Not at h
  exact h2 (by rw [hab, pow_two]; exact Ideal.mul_mem_mul h.1 h.2)

theorem iff_of_scheme_lem_2 {𝒳 : Scheme.{0}} {U : 𝒳.Opens} (hU : IsAffineOpen U) {y : 𝒳} (hy : y ∈ U) (s : Γ(𝒳, U)) :
    y ∈ 𝒳.basicOpen s ↔ s ∉ (hU.primeIdealOf ⟨y, hy⟩).asIdeal := by
  rw [← PrimeSpectrum.mem_basicOpen, ← hU.fromSpec_preimage_basicOpen]
  change _ ↔ hU.fromSpec (hU.primeIdealOf ⟨y, hy⟩) ∈ 𝒳.basicOpen s
  rw [hU.fromSpec_primeIdealOf]

end AuxNs6343

open AuxNs6343 AuxNs4878 IsLocalRing in
theorem AuxNs6343 : auxDef_2390 := by
  rintro aux_sym_6199 hI hR F _ O _ 𝒳 _ f U θ y m k hθ ⟨V, h, g, hU, hV, δ, -, hN, hδ⟩ hy ⟨π, h_step_13317, h_step_44567, hn⟩
  have hπ := irreducible h_step_13317 h_step_44567
  let := (f.appLE V U h).hom.toAlgebra
  let a1 : Algebra O Γ(𝒳, U) := (aux_decl_26 f U).toAlgebra
  let a2 : Algebra O Γ(Spec (.of O), V) := (aux_decl_26 (𝟙 _) V).toAlgebra
  have aux_sym_8248 : @IsScalarTower O Γ(Spec (.of O), V) Γ(𝒳, U) a2.toSMul _ a1.toSMul :=
    IsScalarTower.of_algebraMap_eq fun a => by
      have e1 : V ≤ (𝟙 (Spec (.of O)) : _ ⟶ _) ⁻¹ᵁ ⊤ := le_top
      have e2 : U ≤ f ⁻¹ᵁ ⊤ := le_top
      change ((Scheme.ΓSpecIso (.of O)).inv ≫ f.appLE ⊤ U e2).hom a =
        ((Scheme.ΓSpecIso (.of O)).inv ≫ Scheme.Hom.appLE (𝟙 _) ⊤ V e1 ≫ f.appLE V U h).hom a
      rw [Scheme.Hom.appLE_comp_appLE]
      rfl
  have aux_sym_4369 : @Algebra.Etale O Γ(Spec (.of O), V) _ _ a2 := by
    have : Etale (Spec.map (CommRingCat.ofHom (aux_decl_26 (𝟙 (Spec (.of O))) V))) := by
      rw [scheme_eq_lem_97 _ _ hV]
      infer_instance
    exact (HasRingHomProperty.Spec_iff (P := @Etale)).mp this
  let q := hU.primeIdealOf ⟨y, hy⟩
  obtain ⟨hq, aux_sym_5952⟩ := @hI O Γ(Spec (.of O), V) Γ(𝒳, U) _ _ _ _ a2 a1 _ aux_sym_8248 aux_sym_4369 δ q.asIdeal q.isPrime hN (π ^ m)
    (pow_ne_zero m hπ.ne_zero) ((hR O 𝒳 f U hU ⟨y, hy⟩ _ (scheme_eq_lem_97 f U hU).symm).mp hn)
  have h_step_53014 : Ideal.span (Set.range δ) ≤ q.asIdeal := Ideal.span_le.mpr (by rintro _ ⟨x, rfl⟩; exact hq x)
  have hm : algebraMap O Γ(𝒳, U) (π ^ m) ∈ q.asIdeal := by
    by_contra hc
    obtain ⟨s, hs, hs'⟩ := (aux_sym_5952 1).mpr ⟨π ^ m, hc, by simp⟩
    exact hs (by simpa using h_step_53014 hs')
  have hm0 : 0 < m := by
    refine Nat.pos_of_ne_zero ?_
    rintro rfl
    exact q.isPrime.one_notMem (by simpa using hm)
  have h_step_14037 : algebraMap O Γ(𝒳, U) π ∈ q.asIdeal := q.isPrime.mem_of_pow_mem m (by rwa [map_pow] at hm)
  let γ : Γ(𝒳, U) →+* 𝒳.functionField := (𝒳.presheaf.germ U _ g).hom
  have h_step_36745 : Function.Injective γ := germ_injective_of_isIntegral 𝒳 _ g
  have h_step_47652 := fun s => (aux_sym_6199.aux_sym_6782 𝒳).2.2 U g s y hy
  have hS := ((aux_sym_6199.sections O 𝒳 f U g).2.2 hU).1 y hy
  have key : ∀ z, z ∈ Submodule.span (aux_sym_5398 y) {c | ∃ u ∈ aux_decl_58 U, D (Base f) _ u = c • θ} ↔
      ∃ s ∉ q.asIdeal, ∃ j ∈ Ideal.span (Set.range δ), γ s * z = γ j := by
    intro z
    constructor
    · intro hz
      induction hz using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨_, ⟨_, u, rfl⟩, hu⟩ := hx
        refine ⟨1, q.isPrime.one_notMem, δ u, Ideal.subset_span ⟨u, rfl⟩, ?_⟩
        rw [map_one, one_mul]
        exact smul_left_injective _ hθ (hu.symm.trans (hδ u))
      | zero => exact ⟨1, q.isPrime.one_notMem, 0, zero_mem _, by simp⟩
      | add x x' _ _ hx hx' =>
        obtain ⟨s, hs, j, hj, e⟩ := hx
        obtain ⟨s', hs', j', hj', e'⟩ := hx'
        refine ⟨s * s', q.isPrime.mul_notMem hs hs', s' * j + s * j',
          add_mem (Ideal.mul_mem_left _ _ hj) (Ideal.mul_mem_left _ _ hj'), ?_⟩
        rw [map_add, map_mul, map_mul, map_mul, ← e, ← e']
        ring
      | smul r x _ hx =>
        obtain ⟨s, hs, j, hj, e⟩ := hx
        obtain ⟨_, ⟨_, s', rfl⟩, h0, h1, _, b, hb⟩ := hS r.1 r.2
        have hb' : γ b = γ s' * r.1 := hb
        refine ⟨s * s', q.isPrime.mul_notMem hs ((iff_of_scheme_lem_2 hU hy s').mp ((h_step_47652 s').2.mp ⟨h0, (h_step_47652 s').1, h1⟩)),
          b * j, Ideal.mul_mem_left _ _ hj, ?_⟩
        change _ * (r.1 * x) = _
        rw [map_mul, map_mul, ← e, hb']
        ring
    · rintro ⟨s, hs, j, hj, e⟩
      obtain ⟨h0, -, h1⟩ : AuxNs5534 y (γ s) := (h_step_47652 s).2.mpr ((iff_of_scheme_lem_2 hU hy s).mpr hs)
      have : z = (⟨_, h1⟩ : aux_sym_5398 y) • γ j := by
        change z = (γ s)⁻¹ * γ j
        rw [← e, inv_mul_cancel_left₀ h0]
      rw [this]
      refine Submodule.smul_mem _ _ ?_
      clear e this
      induction hj using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨u, rfl⟩ := hx
        exact Submodule.subset_span ⟨_, ⟨g, u, rfl⟩, hδ u⟩
      | zero => simp
      | add x x' _ _ hx hx' => rw [map_add]; exact add_mem hx hx'
      | smul r x _ hx =>
        rw [smul_eq_mul, map_mul]
        exact Submodule.smul_mem _ (⟨γ r, (h_step_47652 r).1⟩ : aux_sym_5398 y) hx
  have aux_sym_4295 : ∀ a : O, aux_sym_391 f a ∈ Submodule.span (aux_sym_5398 y)
      {c | ∃ u ∈ aux_decl_58 U, D (Base f) _ u = c • θ} ↔ π ^ m ∣ a := by
    intro a
    have hc : aux_sym_391 f a = γ (algebraMap O Γ(𝒳, U) a) := (aux_eq_lem_3064 f U g a).symm
    rw [key, hc]
    constructor
    · rintro ⟨s, hs, j, hj, e⟩
      rw [← map_mul] at e
      obtain ⟨c, hc, hd⟩ := (aux_sym_5952 a).mp ⟨s, hs, h_step_36745 e ▸ hj⟩
      refine (IsUnit.dvd_mul_left ?_).mp hd
      by_contra hu
      have hu' : c ∈ maximalIdeal O := hu
      rw [hπ.maximalIdeal_eq, Ideal.mem_span_singleton] at hu'
      obtain ⟨c', rfl⟩ := hu'
      exact hc (by rw [map_mul]; exact Ideal.mul_mem_right _ _ h_step_14037)
    · intro hd
      obtain ⟨s, hs, hj⟩ := (aux_sym_5952 a).mpr ⟨1, by rw [map_one]; exact q.isPrime.one_notMem, by rwa [one_mul]⟩
      exact ⟨s, hs, _, hj, (map_mul _ _ _).symm⟩
  unfold AuxNs3422
  simp only [aux_sym_4295, hπ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  constructor
  · rintro (rfl | H)
    · exact hm0
    · exact (pow_dvd_pow_iff hπ.ne_zero hπ.not_isUnit).mp (H _ dvd_rfl)
  · exact fun hk => Or.inr fun a ha => (pow_dvd_pow π hk).trans ha

end aux_sym_5167.AuxNs6225.aux_sym_956
