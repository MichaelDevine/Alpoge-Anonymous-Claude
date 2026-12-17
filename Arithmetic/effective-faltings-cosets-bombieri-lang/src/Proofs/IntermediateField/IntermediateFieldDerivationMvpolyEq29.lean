module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceDefs8
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationIff2
public import Proofs.Galois.GaloisIntermediateFieldMvpolyEqZero
public import Proofs.Galois.GaloisIntermediateFieldMvpolyEq
public import Proofs.IntermediateField.IntermediateFieldMvpolyPolyEqZero7
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyEq44
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly84

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open MvPolynomial

namespace AuxNs5671

theorem aeval_eq_of_mvpoly_lem_4 {σ R A B : Type} [CommSemiring R] [CommSemiring A] [CommSemiring B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B) (x : σ → A) (p : MvPolynomial σ R) :
    aeval (fun l => f (x l)) p = f (aeval x p) := by
  rw [← AlgHom.comp_apply, comp_aeval]

theorem aeval_eq_of_mvpoly_lem_114 {R T σ : Type} [CommSemiring R] [CommSemiring T] [Algebra R T]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : T) (x : σ → T) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have aux_sym_8921 : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, aux_sym_8921]
  ring

variable (S : AuxNs1802)

theorem aux_nonempty_lem_89 (hC : AuxNs2887) (h_step_7740 : AuxNs4208) {K : Type} [Field K] [Algebra S.k K]
    {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → K} (hgen : S.ω.intermediateFieldMvpolyAevalDef o ξ) :
    Nonempty (S.ω.AuxNs1344 o ξ) := by
  classical
  obtain ⟨aux_sym_7472, hadj, aux_sym_3246⟩ := hgen
  let Ω := AlgebraicClosure K
  let j : S.E →ₐ[S.k] Ω := IsAlgClosed.lift
  letI : Algebra S.E Ω := j.toRingHom.toAlgebra
  haveI : IsScalarTower S.k S.E Ω := IsScalarTower.of_algebraMap_eq fun c => (j.commutes c).symm
  let K₁ : IntermediateField S.E Ω := IntermediateField.adjoin S.E (Set.range fun l => algebraMap K Ω (ξ l))
  have hmem : ∀ t : K, algebraMap K Ω t ∈ K₁ := by
    intro t
    have ht : t ∈ IntermediateField.adjoin S.k (Set.range ξ) := hadj ▸ IntermediateField.mem_top
    have h1 : algebraMap K Ω t ∈ (IntermediateField.adjoin S.k (Set.range ξ)).map
        (IsScalarTower.toAlgHom S.k K Ω) := ⟨t, ht, rfl⟩
    rw [IntermediateField.adjoin_map] at h1
    have hle : IntermediateField.adjoin S.k (⇑(IsScalarTower.toAlgHom S.k K Ω) '' Set.range ξ) ≤
        K₁.restrictScalars S.k := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨_, ⟨l, rfl⟩, rfl⟩
      exact IntermediateField.subset_adjoin S.E _ ⟨l, rfl⟩
    exact hle h1
  let ι : K →ₐ[S.k] K₁ :=
    { toFun := fun t => ⟨algebraMap K Ω t, hmem t⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun a b => Subtype.ext (map_mul _ a b)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun a b => Subtype.ext (map_add _ a b)
      commutes' := fun c => Subtype.ext (by
        change algebraMap K Ω (algebraMap S.k K c) = algebraMap S.k Ω c
        rw [← IsScalarTower.algebraMap_apply]) }
  have h_step_28908 : S.ω.auxDef_5983 o fun l => ι (ξ l) :=
    ⟨aux_sym_7472.1, show ι (ξ o) = 1 by rw [aux_sym_7472.2.1, map_one], fun i => by rw [aeval_eq_of_mvpoly_lem_4, aux_sym_7472.2.2 i, map_zero]⟩
  obtain ⟨P, hP⟩ : ∃ P : S.G.AuxStruct13 K₁, P.AuxNs346 fun l => ι (ξ l) :=
    AuxNs3590.AuxStruct13.aux_sym_4080 S.homogeneous h_step_28908.2.2 ⟨o, aux_sym_7472.1, by rw [h_step_28908.2.1]; exact one_ne_zero⟩
  have h_step_34291 : S.AuxNs48 P := by
    refine ⟨o, _, h_step_28908, hP, ?_⟩
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl
  have hk : ∀ (q : MvPolynomial (Fin (S.r + 1)) S.k) (m : ℕ), q.IsHomogeneous m → aeval P.1.rep q = 0 →
      ∀ p : S.G.AuxStruct13 S.E, aeval p.1.rep q = 0 := by
    intro q m hq h0 p
    obtain ⟨u, hu, hx⟩ := AuxNs3590.AuxStruct13.AuxNs346.aux_lem_11091 hP (AuxNs3590.AuxStruct13.aux_lem_21389 P)
    rw [hx, aeval_eq_of_mvpoly_lem_114 hq, mul_eq_zero, or_iff_right (pow_ne_zero _ hu), aeval_eq_of_mvpoly_lem_4,
      map_eq_zero_iff ι ι.toRingHom.injective] at h0
    exact aux_sym_3246 S.E p q m hq h0
  obtain ⟨H, hH, h_step_50758⟩ := alg_hom_eq_of_mvpoly_aeval_lem_2 S hC hk
  have hstab : ∀ τ : S.E ≃ₐ[S.k] S.E, ∀ p ∈ S.aux_sym_2671 P, S.aux_sym_47 τ p ∈ S.aux_sym_2671 P := by
    rw [hH]
    exact h_step_50758
  have halg : ∀ c : K, IsAlgebraic S.k c → c ∈ Set.range (algebraMap S.k K) :=
    fun c hc => aux_lem_1235 S hstab ι aux_sym_7472 hadj hP hc
  have h_step_38211 : S.AuxNs5559 P P := by
    refine h_step_7740 S K₁ K₁ P P h_step_34291 fun q e hq h0 => ?_
    refine (S.aux_iff_lem_537 P P).2 (fun _ _ _ h => h) q e hq fun p hp => h0 p ?_
    rw [SetLike.mem_coe, S.aux_iff_lem_1318]
    intro p' hp'
    rw [hH] at hp hp' ⊢
    exact H.add_mem hp' hp
  obtain ⟨n, D, e, he, aux_sym_1515, aux_sym_9549⟩ := derivation_lin_indep_eq_of_intermediate_field_lem S h_step_38211 ι aux_sym_7472 hadj hP halg
  refine ⟨⟨aux_sym_7472, hadj, n, D, e, he, aux_sym_1515, ?_⟩⟩
  intro b hb i l
  by_cases h_step_29888 : ξ b = 0
  · rw [h_step_29888, div_zero, map_zero]
    exact Subalgebra.zero_mem _
  obtain ⟨D', hD'⟩ := aux_sym_9549 i
  have h_step_48668 : S.derivationDef_128 D' P = fun a => algebraMap S.E K₁ (algebraMap S.k S.E (e i a)) := by
    funext a
    have h1 := congrArg ι (aux_sym_1515 i a)
    rw [AlgHom.commutes, IsScalarTower.algebraMap_apply S.k S.E K₁] at h1
    rw [← h1]
    change S.G.aux_sym_198 S.homogeneous a (D'.restrictScalars S.k) P = _
    rw [AuxNs3590.AuxNs4382.aux_lem_11449 S.G S.homogeneous a _ hP h_step_28908]
    simp only [AuxNs3590.aux_sym_42, map_sum, map_mul, aeval_eq_of_mvpoly_lem_4, Derivation.coe_restrictScalars, hD']
  have h_step_25460 : ι (ξ b) ≠ 0 := (map_ne_zero ι).2 h_step_29888
  have hreg := mem_of_derivation_alg_hom_lem_6 S h_step_34291 H hH D' _ h_step_48668 hP hb h_step_25460 l
  simp only [← map_div₀, hD'] at hreg
  exact mem_of_alg_hom_lem_20 ι halg (fun j => ξ j / ξ b) hreg

end AuxNs5671

theorem aux_lem_26323 : AuxNs5671 := by
  intro hC h_step_7740 k _ _ r ι ρ hρ ω G aux_sym_2720 aux_sym_446 K _ _ o ξ hgen
  exact AuxNs5671.aux_nonempty_lem_89
    { k := k, r := r, ι := ι, ρ := ρ, homogeneous := hρ, ω := ω, G := G, spanning := aux_sym_2720, closed := aux_sym_446,
      E := AlgebraicClosure k } hC h_step_7740 hgen

end AuxNs3019.AuxNs3294
