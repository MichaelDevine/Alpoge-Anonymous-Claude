module
public import Proofs.MatrixLinear.CurvesDefsCombinatoricsGraphNs10

@[expose] public section

noncomputable section
namespace Corollaries.Curves

namespace ArtinGaloisInjectiveNs2

open IntermediateField

section Injective

variable {k K M : Type} [Field k] [Field K] [Algebra k K] [Field M] [Algebra k M]

private lemma mvpoly_poly_lin_indep_eq_lem_4 {β : Type} (b : Module.Basis β k K) (y : K →ₐ[k] M)
    (F : IntermediateField k M)
    (hy : ∀ (n : ℕ) (f : Fin n → K), LinearIndependent k f → LinearIndependent F (y ∘ f)) :
    LinearIndependent F (y ∘ b) := by
  rw [linearIndependent_iff_finset_linearIndependent]
  intro s
  let φ := (Fintype.equivFin s).symm
  have h := hy _ (b ∘ Subtype.val ∘ φ)
    (b.linearIndependent.comp _ (Subtype.val_injective.comp φ.injective))
  exact (linearIndependent_equiv φ).mp h

theorem inj_prop_of_lin_indep_lem_8 {R : Type} [CommRing R] [Algebra k R] (θ : R →ₐ[k] M)
    (hθ : Function.Injective θ) (y : K →ₐ[k] M) (F : IntermediateField k M) (hF : ∀ r, θ r ∈ F)
    (hy : ∀ (n : ℕ) (f : Fin n → K), LinearIndependent k f → LinearIndependent F (y ∘ f)) :
    Function.Injective (Algebra.TensorProduct.productMap θ y) := by
  let b := Module.Free.chooseBasis k K
  let B := Algebra.TensorProduct.basis R b
  have hb := mvpoly_poly_lin_indep_eq_lem_4 b y F hy
  rw [injective_iff_map_eq_zero]
  intro t ht
  have hsum : t = ∑ β ∈ (B.repr t).support, B.repr t β • B β := by
    conv_lhs => rw [← B.linearCombination_repr t]
    rfl
  have himage : Algebra.TensorProduct.productMap θ y t =
      ∑ β ∈ (B.repr t).support, (⟨θ (B.repr t β), hF _⟩ : F) • (y ∘ b) β := by
    conv_lhs => rw [hsum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Algebra.TensorProduct.basis_apply, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
      Algebra.TensorProduct.productMap_apply_tmul, Algebra.smul_def]
    rfl
  have witt_subspace_eq_zero_lem_174 := linearIndependent_iff'.mp hb _ (fun β => (⟨θ (B.repr t β), hF _⟩ : F))
    (himage ▸ ht)
  have h_step_hyp_27416 : B.repr t = 0 := by
    ext β
    by_cases hβ : β ∈ (B.repr t).support
    · have := congrArg Subtype.val (witt_subspace_eq_zero_lem_174 β hβ)
      exact hθ (by simpa using this)
    · simpa using hβ
  simpa using h_step_hyp_27416

end Injective

section Derivation

variable {k L L' : Type} [Field k] [Field L] [Field L'] [Algebra k L] [Algebra k L']

theorem artin_galois_eq_lem_2274 {s : Set L} (hs : adjoin k s = ⊤) (ψ : L →ₐ[k] L') (δ : Derivation k L L)
    (δ' : Derivation k L' L') (h : ∀ a ∈ s, δ' (ψ a) = ψ (δ a)) (g : L) : δ' (ψ g) = ψ (δ g) := by
  have hg : g ∈ adjoin k s := hs ▸ IntermediateField.mem_top
  induction hg using IntermediateField.adjoin_induction with
  | mem a ha => exact h a ha
  | algebraMap c => simp
  | add a c _ _ ha hc => simp [ha, hc]
  | inv a _ ha => simp [Derivation.leibniz_inv, ha, map_inv₀]
  | mul a c _ _ ha hc => simp [Derivation.leibniz, ha, hc]

end Derivation

section WittSubspaceNs378

variable {k K : Type} [Field k] [Field K] [Algebra k K] {D : Derivation k K K} {ι ι' : Type} [DecidableEq ι]
  [DecidableEq ι'] (P : MatrixLinearDefsNs2 D ι) (P' : MatrixLinearDefsNs2 D ι') (e : ι ↪ ι')

def ring {ι : Type} [DecidableEq ι] (P : MatrixLinearDefsNs2 D ι) (S : Set ι) : Subalgebra k P.L :=
  Algebra.adjoin k (⋃ j ∈ S, Set.range (P.x j))

omit [DecidableEq ι'] in
theorem artin_galois_le_lem_862 {S : Set ι} {j : ι} (hj : j ∈ S) (f : K) : P.x j f ∈ ring P S :=
  Algebra.subset_adjoin (Set.mem_biUnion hj ⟨f, rfl⟩)

omit [DecidableEq ι'] in
theorem artin_galois_le_lem_338 {S T : Set ι} (h : S ⊆ T) : ring P S ≤ ring P T :=
  Algebra.adjoin_mono (Set.biUnion_subset_biUnion_left h)

omit [DecidableEq ι'] in
theorem inj_exists_lem_22 {S T : Set ι} (h : S ⊆ T) : ring P S ≤ (P.core_arithmetic_prop_lem_12 T).toSubalgebra :=
  (Algebra.adjoin_mono (Set.biUnion_subset_biUnion_left h)).trans (algebra_adjoin_le_adjoin k _)

theorem inj_eq_of_abs_lem (S : Finset ι) : ∃ θ : ring P (S : Set ι) →ₐ[k] P'.L, Function.Injective θ ∧
    (∀ r, θ r ∈ ring P' (e '' (S : Set ι))) ∧
    ∀ j (hj : j ∈ (S : Set ι)) f, θ ⟨P.x j f, artin_galois_le_lem_862 P hj f⟩ = P'.x (e j) f := by
  induction S using Finset.induction_on with
  | empty =>
    have h : ring P ((∅ : Finset ι) : Set ι) = ⊥ := by simp [ring]
    refine ⟨(Algebra.ofId k P'.L).comp ((Algebra.botEquiv k P.L).toAlgHom.comp
      (Subalgebra.equivOfEq _ _ h).toAlgHom), ?_, fun r => Subalgebra.algebraMap_mem _ _, by simp⟩
    exact (algebraMap k P'.L).injective.comp ((Algebra.botEquiv k P.L).injective.comp
      (Subalgebra.equivOfEq _ _ h).injective)
  | insert i S hi ih =>
    obtain ⟨θ, hθ, hmem, hx⟩ := ih
    have hS : (S : Set ι) ⊆ {i}ᶜ := fun j hj h => hi (by rw [Set.mem_singleton_iff.mp h] at hj; exact hj)
    have artin_galois_eq_lem_10008 : e '' (S : Set ι) ⊆ {e i}ᶜ := by
      rintro _ ⟨j, hj, rfl⟩ h
      exact hS hj (e.injective (Set.mem_singleton_iff.mp h))
    let μ := Algebra.TensorProduct.productMap (ring P (S : Set ι)).val (P.x i)
    have hμ : Function.Injective μ := inj_prop_of_lin_indep_lem_8 _ Subtype.val_injective (P.x i) (P.core_arithmetic_prop_lem_12 {i}ᶜ)
      (fun r => inj_exists_lem_22 P hS r.2) (P.independent i)
    let μ' := Algebra.TensorProduct.productMap θ (P'.x (e i))
    have hμ' : Function.Injective μ' := inj_prop_of_lin_indep_lem_8 θ hθ (P'.x (e i)) (P'.core_arithmetic_prop_lem_12 {e i}ᶜ)
      (fun r => inj_exists_lem_22 P' artin_galois_eq_lem_10008 (hmem r)) (P'.independent (e i))
    have hrange : μ.range = ring P (insert i S : Finset ι) := by
      rw [Algebra.TensorProduct.productMap_range, Subalgebra.range_val]
      unfold ring
      rw [Finset.coe_insert, Set.biUnion_insert, Algebra.adjoin_union, ← AlgHom.coe_range, Algebra.adjoin_eq, sup_comm]
    let E := (Subalgebra.equivOfEq _ _ hrange.symm).trans (AlgEquiv.ofInjective μ hμ).symm
    have hE : ∀ (r : ring P ((insert i S : Finset ι) : Set ι)) t, μ t = r → E r = t := fun r t h => hμ (by
      rw [h]
      change ((AlgEquiv.ofInjective μ hμ) ((AlgEquiv.ofInjective μ hμ).symm _) : P.L) = _
      rw [AlgEquiv.apply_symm_apply]
      rfl)
    refine ⟨μ'.comp E.toAlgHom, hμ'.comp E.injective, fun r => ?_, fun j hj f => ?_⟩
    · change μ' (E r) ∈ _
      induction E r using TensorProduct.inductionOn with
      | tmul a b =>
        rw [Algebra.TensorProduct.productMap_apply_tmul]
        exact mul_mem (artin_galois_le_lem_338 P' (Set.image_mono (by simp)) (hmem a))
          (artin_galois_le_lem_862 P' (Set.mem_image_of_mem e (by simp)) b)
      | add a b ha hb => rw [map_add]; exact add_mem ha hb
    · change μ' (E _) = _
      rw [Finset.coe_insert, Set.mem_insert_iff] at hj
      rcases hj with rfl | hj
      · rw [hE _ (1 ⊗ₜ f) (by simp [μ])]
        simp [μ']
      · rw [hE _ (⟨P.x j f, artin_galois_le_lem_862 P hj f⟩ ⊗ₜ 1) (by simp [μ])]
        simp [μ', hx j hj f]

end WittSubspaceNs378

end ArtinGaloisInjectiveNs2

open ArtinGaloisInjectiveNs2 IntermediateField in
theorem artin_galois_eq_lem_7122 : ArtinGaloisInjectiveNs2 := by
  intro k K _ _ _ D ι ι' _ _ _ P P' e
  obtain ⟨θ, hθ, -, hx⟩ := inj_eq_of_abs_lem P P' e Finset.univ
  have hR : ring P ((Finset.univ : Finset ι) : Set ι) = Algebra.adjoin k (⋃ j, Set.range (P.x j)) := by
    simp [ring]
  have : IsFractionRing (ring P ((Finset.univ : Finset ι) : Set ι)) P.L :=
    .of_field _ _ fun z => by
      have hz : z ∈ adjoin k (⋃ j, Set.range (P.x j)) := P.adjoin_eq ▸ mem_top
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_adjoin_iff_div.mp hz
      exact ⟨⟨a, hR ▸ ha⟩, ⟨b, hR ▸ hb⟩, rfl⟩
  let ψ : P.L →ₐ[k] P'.L := IsFractionRing.liftAlgHom hθ
  have hψ : ∀ j f, ψ (P.x j f) = P'.x (e j) f := fun j f => by
    have hm : P.x j f ∈ ring P ((Finset.univ : Finset ι) : Set ι) := artin_galois_le_lem_862 P (by simp) f
    rw [← hx j (by simp) f, IsFractionRing.liftAlgHom_apply]
    exact IsFractionRing.lift_algebraMap hθ ⟨P.x j f, hm⟩
  have hgen : ∀ (δ : Derivation k P.L P.L) (δ' : Derivation k P'.L P'.L),
      (∀ j f, δ' (P'.x (e j) f) = ψ (δ (P.x j f))) → ∀ g, δ' (ψ g) = ψ (δ g) := by
    intro δ δ' h g
    refine artin_galois_eq_lem_2274 P.adjoin_eq ψ δ δ' (fun a ha => ?_) g
    obtain ⟨j, f, rfl⟩ : ∃ j f, P.x j f = a := by simpa using ha
    rw [hψ, h]
  refine ⟨ψ, hψ, fun i g => hgen _ _ (fun j f => ?_) g, fun j hj g => ?_⟩
  · rw [P.prop_fld_2364, P'.prop_fld_2364]
    by_cases h : i = j
    · subst h; simp [hψ]
    · simp [h, e.injective.ne h]
  · have := hgen 0 (P'.pd j) (fun l f => by
      have hl : j ≠ e l := fun h => hj ⟨l, h.symm⟩
      simp [P'.prop_fld_2364, hl]) g
    simpa using this

end Corollaries.Curves
