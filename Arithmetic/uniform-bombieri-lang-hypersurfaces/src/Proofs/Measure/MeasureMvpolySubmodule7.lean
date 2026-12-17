import Proofs.Measure.MeasurableMeasureIntegral43

noncomputable section

namespace aux_sym_5167.aux_sym_7962.AuxNs20

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal
open AuxNs5459 (AuxStruct22 aux_sym_1914)

namespace AuxNs737

open MvPolynomial
open Classical

def aux_sym_378 (ι : Type) [Fintype ι] : (ι → ℂ) →ₗ[ℂ] MvPolynomial ι ℂ :=
  ∑ i, (LinearMap.proj i : (ι → ℂ) →ₗ[ℂ] ℂ).smulRight (X i)

lemma sum_eq_of_complex_lem_78 {ι : Type} [Fintype ι] (w : ι → ℂ) : aux_sym_378 ι w = ∑ i, w i • X i := by
  simp [aux_sym_378]

def aux_sym_198 {ι : Type} [Fintype ι] (f : (ι → ℂ) →ₗ[ℂ] ℂ) : MvPolynomial ι ℂ :=
  ∑ i, C (f fun j => if i = j then 1 else 0) * X i

lemma eval_lem_4 {ι : Type} [Fintype ι] (f : (ι → ℂ) →ₗ[ℂ] ℂ) (w : ι → ℂ) :
    eval w (aux_sym_198 f) = f w := by
  rw [LinearMap.pi_apply_eq_sum_univ f w]
  simp [aux_sym_198, mul_comm]

lemma aux_lem_18641 {ι : Type} [Fintype ι] (f : (ι → ℂ) →ₗ[ℂ] ℂ) :
    (aux_sym_198 f).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ i

lemma aux_ne_zero_lem_216 {ι : Type} [Fintype ι] (f : (ι → ℂ) →ₗ[ℂ] ℂ) (hf : f ≠ 0) : aux_sym_198 f ≠ 0 := by
  intro h
  apply hf
  refine LinearMap.ext fun w => ?_
  simpa [h] using (eval_lem_4 f w).symm

lemma aux_decl_21 {M ι : Type} [AddCommGroup M] [Module ℂ M] [Fintype ι]
    (φ : MvPolynomial ι ℂ →ₐ[ℂ] Module.End ℂ M) (hk : ∀ q, (∀ i, φ (X i) q = 0) → q = 0)
    (s : Finset M) :
    ∃ (P : MvPolynomial ι ℂ) (e : ℕ), P ≠ 0 ∧ P.IsHomogeneous e ∧ ∀ w, eval w P ≠ 0 →
      ∀ q ∈ Submodule.span ℂ (s : Set M), φ (aux_sym_378 ι w) q = 0 → q = 0 := by
  let R := MvPolynomial ι ℂ
  let _ : Module R M := Module.compHom M φ.toRingHom
  have aux_sym_4595 : ∀ (r : R) (m : M), r • m = φ r m := fun _ _ => rfl
  have : IsScalarTower ℂ R M := ⟨fun c r m => by simp [aux_sym_4595, map_smul]⟩
  let N := Submodule.span R (s : Set M)
  have hfin := associatedPrimes.finite R N
  let V : Ideal R → Submodule ℂ (ι → ℂ) := fun p => (p.restrictScalars ℂ).comap (aux_sym_378 ι)
  have hex : ∀ p : Ideal R, ∃ f : (ι → ℂ) →ₗ[ℂ] ℂ, V p < ⊤ → f ≠ 0 ∧ V p ≤ LinearMap.ker f := by
    intro p
    by_cases h : V p < ⊤
    · obtain ⟨f, hf, hle⟩ := (V p).exists_le_ker_of_lt_top h
      exact ⟨f, fun _ => ⟨hf, hle⟩⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose f hf using hex
  have hlt : ∀ p ∈ associatedPrimes R N, V p < ⊤ := by
    intro p hp
    rw [AssociatedPrimes.mem_iff, isAssociatedPrime_iff] at hp
    obtain ⟨hpr, x, rfl⟩ := hp
    rw [lt_top_iff_ne_top]
    intro htop
    apply hpr.ne_top
    rw [Ideal.eq_top_iff_one, Submodule.mem_colon_singleton, one_smul]
    have hx : x = 0 := by
      apply Subtype.ext
      apply hk
      intro i
      have hi : (fun j => if i = j then (1 : ℂ) else 0) ∈ V (Submodule.colon ⊥ {x}) := by
        rw [htop]; trivial
      have hi' : aux_sym_378 ι (fun j => if i = j then (1 : ℂ) else 0) = X i := by
        simp [sum_eq_of_complex_lem_78]
      simp only [V, Submodule.mem_comap, Submodule.restrictScalars_mem, hi',
        Submodule.mem_colon_singleton, Submodule.mem_bot] at hi
      exact congrArg Subtype.val hi
    simp [hx]
  refine ⟨∏ p ∈ hfin.toFinset, aux_sym_198 (f p), ∑ p ∈ hfin.toFinset, 1, ?_, ?_, ?_⟩
  · rw [Finset.prod_ne_zero_iff]
    intro p hp
    rw [Set.Finite.mem_toFinset] at hp
    exact aux_ne_zero_lem_216 _ (hf p (hlt p hp)).1
  · exact IsHomogeneous.prod _ _ _ fun p _ => aux_lem_18641 _
  · intro w hw q hq aux_sym_2439
    by_contra aux_sym_8036
    have h_step_23624 : q ∈ N := Submodule.span_le_restrictScalars ℂ R (s : Set M) hq
    have hreg : ¬ IsSMulRegular N (aux_sym_378 ι w) := by
      intro hr
      apply aux_sym_8036
      have : (⟨q, h_step_23624⟩ : N) = 0 := by
        apply hr
        apply Subtype.ext
        simp [aux_sym_4595, aux_sym_2439]
      exact congrArg Subtype.val this
    have hmem : aux_sym_378 ι w ∈ ⋃ p ∈ associatedPrimes R N, (p : Set R) := by
      rw [biUnion_associatedPrimes_eq_compl_regular R N]
      exact hreg
    simp only [Set.mem_iUnion] at hmem
    obtain ⟨p, hp, hwp⟩ := hmem
    apply hw
    rw [map_prod, Finset.prod_eq_zero_iff]
    refine ⟨p, hfin.mem_toFinset.2 hp, ?_⟩
    rw [eval_lem_4]
    exact (hf p (hlt p hp)).2 (show w ∈ V p from hwp)

end AuxNs737

theorem AuxNs737 : mvpolySubmoduleComplexDef := by
  intro M ι _ _ _ T A hc hk hA
  classical
  obtain ⟨s, rfl⟩ := hA
  let S : Set (Module.End ℂ M) := Set.range T
  have hS : S.Pairwise Commute := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ -
    exact hc i j
  have := Algebra.isMulCommutative_adjoin ℂ hS
  let _ : CommRing (Algebra.adjoin ℂ S) :=
    { (inferInstance : Ring (Algebra.adjoin ℂ S)) with
      mul_comm := fun a b => this.is_comm.comm a b }
  let ψ : MvPolynomial ι ℂ →ₐ[ℂ] Algebra.adjoin ℂ S :=
    MvPolynomial.aeval fun i => ⟨T i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  let φ : MvPolynomial ι ℂ →ₐ[ℂ] Module.End ℂ M := (Algebra.adjoin ℂ S).val.comp ψ
  have h_step_13949 : ∀ i, φ (MvPolynomial.X i) = T i := by
    intro i
    simp [φ, ψ]
  obtain ⟨P, e, hP, h_step_35345, h_step_5868⟩ := AuxNs737.aux_decl_21 φ
    (fun q hq => hk q fun i => by simpa [h_step_13949] using hq i) s
  refine ⟨P, e, hP, h_step_35345, fun w hw q hq aux_sym_2439 => h_step_5868 w hw q hq ?_⟩
  simpa [AuxNs737.sum_eq_of_complex_lem_78, map_sum, map_smul, h_step_13949] using aux_sym_2439

end aux_sym_5167.aux_sym_7962.AuxNs20
