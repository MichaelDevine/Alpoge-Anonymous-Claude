module
public import Proofs.SchemesCurves.CompleteVarietiesSchemesCurves680
public import Proofs.SchemesCurves.CompleteVarietiesSchemeLocalRing

@[expose] public section

noncomputable section
namespace Arithmetic2.CompleteVarieties
open AlgebraicGeometry CategoryTheory KaehlerDifferential IsLocalRing Arithmetic2.V.SchemeSetting

namespace SchemesCurvesNs150

private theorem sum_eq_of_matrix_lem_252 {O K E : Type} [CommRing O] [Field K] [AddCommGroup E] [Module K E]
    (φ : O →+* K) {m l r : ℕ} (P : Matrix (Fin m) (Fin l) O) (Q : Matrix (Fin l) (Fin r) O)
    (u : Fin r → E) (i : Fin m) :
    ∑ j, φ (P i j) • ∑ q, φ (Q j q) • u q = ∑ q, φ ((P * Q) i q) • u q := by
  simp_rw [Finset.smul_sum, smul_smul, ← map_mul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, ← map_sum, Matrix.mul_apply]

private theorem matrix_sum_eq_lem_148 {O K E : Type} [CommRing O] [Field K] [AddCommGroup E] [Module K E]
    (φ : O →+* K) {r : ℕ} (u : Fin r → E) (i : Fin r) :
    ∑ q, φ ((1 : Matrix (Fin r) (Fin r) O) i q) • u q = u i := by
  simp [Matrix.one_apply]

private theorem det_prop_of_matrix_lem_12 {O : Type} [CommRing O] [IsLocalRing O] {n s : ℕ}
    (M : Matrix (Fin s) (Fin n) O) (N : Matrix (Fin n) (Fin s) O) (h : N * M = 1) :
    ∃ I : Fin n → Fin s, IsUnit (M.submatrix I id).det := by
  let f := residue O
  have h' : N.map f * M.map f = 1 := by
    rw [← Matrix.map_mul, h, Matrix.map_one f (map_zero f) (map_one f)]
  have h_mem_hyp_2074 : Submodule.span (ResidueField O) (Set.range (M.map f)) = ⊤ := by
    have hr := range_vecMulLinear (M.map f)
    rw [LinearMap.range_eq_top.mpr fun y => ⟨Matrix.vecMul y (N.map f), by
      simp [Matrix.vecMul_vecMul, h']⟩] at hr
    exact hr.symm
  obtain ⟨ι, a, ha, mvpoly_poly_submodule_exists_lem_6, hli⟩ := exists_linearIndependent' (ResidueField O) (M.map f)
  have : Finite ι := Finite.of_injective a ha
  have : Fintype ι := Fintype.ofFinite ι
  let β := Module.Basis.mk hli (by rw [mvpoly_poly_submodule_exists_lem_6, h_mem_hyp_2074])
  have hcard : Fintype.card ι = n := by
    rw [← Module.finrank_eq_card_basis β, Module.finrank_fin_fun]
  let e := Fintype.equivFinOfCardEq hcard
  refine ⟨a ∘ e.symm, ?_⟩
  have h_lin_indep_hyp_58 : LinearIndependent (ResidueField O) fun l => (M.submatrix (a ∘ e.symm) id).map f l :=
    hli.comp e.symm e.symm.injective
  have hu : IsUnit ((M.submatrix (a ∘ e.symm) id).map f).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp h_lin_indep_hyp_58)
  have diff_det_eq_of_matrix_lem_6 : f (M.submatrix (a ∘ e.symm) id).det = ((M.submatrix (a ∘ e.symm) id).map f).det :=
    f.map_det _
  rw [← diff_det_eq_of_matrix_lem_6] at hu
  exact (residue_ne_zero_iff_isUnit _).mp hu.ne_zero

private theorem zmod_eq_of_lin_indep_lem_2 {O K E : Type} [CommRing O] [IsLocalRing O] [Field K]
    [AddCommGroup E] [Module K E] (φ : O →+* K) (hφ : Function.Injective φ) {n s : ℕ}
    {v : Fin n → E} {w : Fin s → E} (core_arithmetic_eq_lem_15176 : LinearIndependent K v) (M : Matrix (Fin s) (Fin n) O)
    (N : Matrix (Fin n) (Fin s) O) (hM : ∀ j, w j = ∑ i, φ (M j i) • v i)
    (hN : ∀ i, v i = ∑ j, φ (N i j) • w j) :
    ∃ (I : Fin n → Fin s) (B : Matrix (Fin n) (Fin n) O),
      LinearIndependent K (fun l => w (I l)) ∧ ∀ i, v i = ∑ l, φ (B i l) • w (I l) := by
  have hNM : N * M = 1 := by
    ext i q
    have hsum :
        ∑ p, (φ ((N * M) i p) - φ ((1 : Matrix (Fin n) (Fin n) O) i p)) • v p = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, matrix_sum_eq_lem_148, ← sum_eq_of_matrix_lem_252 φ N M v i]
      simp_rw [← hM, ← hN, sub_self]
    exact hφ (sub_eq_zero.mp (Fintype.linearIndependent_iff.mp core_arithmetic_eq_lem_15176 _ hsum q))
  obtain ⟨I, hI⟩ := det_prop_of_matrix_lem_12 M N hNM
  set A := M.submatrix I id with hA
  refine ⟨I, A⁻¹, ?_, fun i => ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have hw : ∀ l, w (I l) = ∑ p, φ (A l p) • v p := fun l => hM (I l)
    simp_rw [hw, Finset.smul_sum, smul_smul] at hg
    rw [Finset.sum_comm] at hg
    simp_rw [← Finset.sum_smul] at hg
    have h0 := Fintype.linearIndependent_iff.mp core_arithmetic_eq_lem_15176 _ hg
    have hvm : Matrix.vecMul g (A.map φ) = 0 := by
      ext p; simpa [Matrix.vecMul, dotProduct] using h0 p
    have hAB : A.map φ * (A⁻¹).map φ = 1 := by
      rw [← Matrix.map_mul, Matrix.mul_nonsing_inv A hI,
        Matrix.map_one φ (map_zero φ) (map_one φ)]
    intro l
    have := congrFun (congrArg (fun y => Matrix.vecMul y ((A⁻¹).map φ)) hvm) l
    simpa [Matrix.vecMul_vecMul, hAB] using this
  · have hw : ∀ l, w (I l) = ∑ p, φ (A l p) • v p := fun l => hM (I l)
    simp_rw [hw, sum_eq_of_matrix_lem_252 φ A⁻¹ A v i, Matrix.nonsing_inv_mul A hI, matrix_sum_eq_lem_148]

private theorem sum_mem_lem_916 {k K : Type} [Field k] [Field K] [Algebra k K] {s : ℕ}
    (t : Fin s → K) {f : K} (hf : f ∈ Algebra.adjoin k (Set.range t)) :
    ∃ g : Fin s → K, (∀ j, g j ∈ Algebra.adjoin k (Set.range t)) ∧
      D k K f = ∑ j, g j • D k K (t j) := by
  induction hf using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨j, rfl⟩ := hy
    refine ⟨Pi.single j 1, fun i => ?_, ?_⟩
    · rcases eq_or_ne i j with rfl | hij
      · simp
      · simp [hij]
    · simp [Pi.single_apply]
  | algebraMap c =>
    exact ⟨0, fun _ => Subalgebra.zero_mem _, by simp⟩
  | add a b _ _ ha hb =>
    obtain ⟨ga, hga, h_eq_hyp_8248⟩ := ha
    obtain ⟨gb, hgb, h_step_hyp_52604⟩ := hb
    refine ⟨ga + gb, fun j => Subalgebra.add_mem _ (hga j) (hgb j), ?_⟩
    simp [h_eq_hyp_8248, h_step_hyp_52604, add_smul, Finset.sum_add_distrib]
  | mul a b ha' hb' ha hb =>
    obtain ⟨ga, hga, h_eq_hyp_8248⟩ := ha
    obtain ⟨gb, hgb, h_step_hyp_52604⟩ := hb
    refine ⟨fun j => a * gb j + b * ga j, fun j => Subalgebra.add_mem _
      (Subalgebra.mul_mem _ ha' (hgb j)) (Subalgebra.mul_mem _ hb' (hga j)), ?_⟩
    rw [Derivation.leibniz, h_eq_hyp_8248, h_step_hyp_52604]
    simp [add_smul, Finset.sum_add_distrib, Finset.smul_sum, smul_smul]

private theorem sum_eq_lem_2642 {k A K : Type} [Field k] [CommRing A] [Field K]
    [Algebra k A] [Algebra k K] [Algebra A K] [IsScalarTower k A K] {n : ℕ}
    (β : Module.Basis (Fin n) A Ω[A⁄k]) (a : Fin n → A) (hβ : ∀ i, β i = D k A (a i)) (g : A) :
    D k K (algebraMap A K g) =
      ∑ i, algebraMap A K (β.repr (D k A g) i) • D k K (algebraMap A K (a i)) := by
  rw [← map_D k k A K]
  conv_lhs => rw [← β.sum_repr (D k A g)]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.map_smul, hβ, map_D, algebraMap_smul]

private theorem sum_exists_of_ideal_prime_lem {k A O K : Type} [Field k] [CommRing A]
    [CommRing O] [Field K] [Algebra k A] [Algebra k K] [Algebra A K]
    [IsScalarTower k A K] [Algebra A O] [Algebra O K] [IsScalarTower A O K] [IsFractionRing A K]
    (p : Ideal A) [p.IsPrime] [IsLocalization.AtPrime O p] {n : ℕ}
    (β : Module.Basis (Fin n) A Ω[A⁄k]) (a : Fin n → A) (hβ : ∀ i, β i = D k A (a i)) :
    (∀ o : O, ∃ c : Fin n → O, D k K (algebraMap O K o) =
        ∑ i, algebraMap O K (c i) • D k K (algebraMap O K (algebraMap A O (a i)))) ∧
      LinearIndependent K fun i => D k K (algebraMap O K (algebraMap A O (a i))) := by
  simp_rw [← IsScalarTower.algebraMap_apply]
  refine ⟨fun o => ?_, ?_⟩
  · obtain ⟨⟨f, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl o
    have hs : algebraMap A K s ≠ 0 := by
      refine (map_ne_zero_iff _ (IsFractionRing.injective A K)).mpr fun h => s.2 ?_
      rw [h]; exact p.zero_mem
    set o := IsLocalization.mk' O f s with ho
    have primeSpectrumIdealDef_6 : algebraMap O K o * algebraMap A K s = algebraMap A K f := by
      rw [IsScalarTower.algebraMap_apply A O K s, IsScalarTower.algebraMap_apply A O K f,
        ← map_mul, ho, IsLocalization.mk'_spec]
    refine ⟨fun i => (algebraMap A O (β.repr (D k A f) i) - o * algebraMap A O
      (β.repr (D k A s) i)) * IsLocalization.mk' O 1 s, ?_⟩
    have hinv : algebraMap O K (IsLocalization.mk' O (1 : A) s) = (algebraMap A K s)⁻¹ := by
      refine eq_inv_of_mul_eq_one_left ?_
      rw [IsScalarTower.algebraMap_apply A O K s, ← map_mul, IsLocalization.mk'_spec, map_one,
        map_one]
    have hf := sum_eq_lem_2642 (K := K) β a hβ f
    have h_eq_hyp_5872 := sum_eq_lem_2642 (K := K) β a hβ s
    rw [← primeSpectrumIdealDef_6, Derivation.leibniz] at hf
    have key : algebraMap A K s • D k K (algebraMap O K o) =
        ∑ i, (algebraMap A K (β.repr (D k A f) i) - algebraMap O K o *
          algebraMap A K (β.repr (D k A s) i)) • D k K (algebraMap A K (a i)) := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, ← h_eq_hyp_5872]
      rw [← hf]; abel
    have hc : ∀ i, algebraMap O K ((algebraMap A O (β.repr (D k A f) i) - o * algebraMap A O
        (β.repr (D k A s) i)) * IsLocalization.mk' O 1 s) = (algebraMap A K s)⁻¹ *
        (algebraMap A K (β.repr (D k A f) i) - algebraMap O K o *
          algebraMap A K (β.repr (D k A s) i)) := fun i => by
      rw [map_mul, hinv, map_sub, map_mul, ← IsScalarTower.algebraMap_apply,
        ← IsScalarTower.algebraMap_apply, mul_comm]
    simp_rw [hc, mul_smul, ← Finset.smul_sum, ← key, smul_smul, inv_mul_cancel₀ hs, one_smul]
    rfl
  · have := (β.linearIndependent.of_isLocalizedModule K (nonZeroDivisors A) (map k k A K))
    convert this using 1
    ext i
    simp [hβ, map_D]

private theorem schemes_curves_eq_lem_384 {k : Type} [Field k] {U : (Spec (CommRingCat.of k)).Opens}
    {y : Spec (CommRingCat.of k)} (hy : y ∈ U) : U = ⊤ := by
  refine top_unique fun z _ => ?_
  rwa [Subsingleton.elim z y]

private theorem lin_indep_sum_exists_lem {k : Type} [Field k] (V : SchemesCurvesPointsNs k) (x : V.X) :
    ∃ b : Fin V.dim → V.X.presheaf.stalk x,
      (∀ a : V.X.presheaf.stalk x, ∃ c : Fin V.dim → V.X.presheaf.stalk x,
        D k V.K (algebraMap _ V.K a) =
          ∑ i, algebraMap _ V.K (c i) • D k V.K (algebraMap _ V.K (b i))) ∧
      LinearIndependent V.K fun i => D k V.K (algebraMap _ V.K (b i)) := by
  obtain ⟨U, -, W, hW, hx, e, polynomial_rings_eq_of_mvpoly_poly_lem_560⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := V.dim)
      (f := V.toBase) x
  obtain rfl := schemes_curves_eq_lem_384 (e hx)
  let φ : k →+* Γ(V.X, W) :=
    (V.toBase.appLE ⊤ W e).hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
  have hφ : φ.IsStandardSmoothOfRelativeDimension V.dim :=
    (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := V.dim)).right _
      (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv polynomial_rings_eq_of_mvpoly_poly_lem_560
  let := φ.toAlgebra
  have h_step_hyp_30618 : Algebra.IsStandardSmoothOfRelativeDimension V.dim k Γ(V.X, W) := hφ
  have : Nonempty W := ⟨⟨x, hx⟩⟩
  have : IsScalarTower k Γ(V.X, W) V.K := by
    refine IsScalarTower.of_algebraMap_eq' ?_
    rw [V.algebraMap_eq, RingHom.algebraMap_toAlgebra, RingHom.algebraMap_toAlgebra]
    simp only [φ, Scheme.Hom.appLE, Scheme.germToFunctionField]
    rw [← CommRingCat.hom_comp, ← CommRingCat.hom_comp]
    congr 1
    simp only [Scheme.Hom.appTop, Category.assoc, TopCat.Presheaf.germ_res]
    rfl
  have := functionField_isFractionRing_of_isAffineOpen V.X W hW
  let := TopCat.Presheaf.algebra_section_stalk V.X.presheaf (⟨x, hx⟩ : W)
  have := functionField_isScalarTower V.X W ⟨x, hx⟩
  have := hW.isLocalization_stalk ⟨x, hx⟩
  obtain ⟨ι, σ, _, _, P, hP⟩ := h_step_hyp_30618.out
  have hcard : Cardinal.mk ((Set.range P.map)ᶜ : Set ι) = Cardinal.mk (Fin V.dim) := by
    rw [Cardinal.mk_fin, P.basisKaehler.mk_eq_rank'', P.rank_kaehlerDifferential, hP]
  obtain ⟨eqv⟩ := Cardinal.eq.mp hcard
  have hβ : ∀ i, P.basisKaehler.reindex eqv i = D k _ (P.val (eqv.symm i)) := fun i => by simp
  obtain ⟨h₁, h₂⟩ := sum_exists_of_ideal_prime_lem (O := V.X.presheaf.stalk x)
    (K := V.K) (hW.primeIdealOf ⟨x, hx⟩).asIdeal _ _ hβ
  exact ⟨fun i => algebraMap Γ(V.X, W) _ (P.val (eqv.symm i)), h₁, h₂⟩

end SchemesCurvesNs150

open SchemesCurvesNs150

theorem schemes_curves_eq_lem_2096 : SchemesCurvesNs150 := by
  intro h_mem_hyp_232 k _ V U s t x ht hx
  obtain ⟨b, hb₁, hb₂⟩ := lin_indep_sum_exists_lem V x
  have hreg : ∀ f ∈ Algebra.adjoin k (Set.range t), PolynomialRingsNs314 x f :=
    fun f hf => (ht f).2 hf x hx
  have h_step_hyp_33672 : ∀ j, PolynomialRingsNs314 x (t j) := fun j => hreg _ (Algebra.subset_adjoin ⟨j, rfl⟩)
  choose τ hτ using h_step_hyp_33672
  choose M hM using fun j => hb₁ (τ j)
  have hN : ∀ i, ∃ c : Fin s → V.X.presheaf.stalk x,
      D k V.K (algebraMap _ V.K (b i)) = ∑ j, algebraMap _ V.K (c j) • D k V.K (t j) := by
    intro i
    set g := algebraMap (V.X.presheaf.stalk x) V.K (b i) with hg
    obtain ⟨α, β, hαβ, hβ, hb⟩ := h_mem_hyp_232 k V U x g hx ⟨b i, rfl⟩
    obtain ⟨h_step_hyp_57498, h_step_hyp_10508, h_step_hyp_12852⟩ := sum_mem_lem_916 t ((ht α).1 fun y hy => (hαβ y hy).1)
    obtain ⟨prop_fld_1720, h_lt_hyp_672, h_step_hyp_32568⟩ := sum_mem_lem_916 t ((ht β).1 fun y hy => (hαβ y hy).2)
    have hc : ∀ j, PolynomialRingsNs314 x (β⁻¹ * (h_step_hyp_57498 j - g * prop_fld_1720 j)) := fun j =>
      (localRing x).mul_mem hβ.2.2 ((localRing x).sub_mem (hreg _ (h_step_hyp_10508 j))
        ((localRing x).mul_mem ⟨b i, rfl⟩ (hreg _ (h_lt_hyp_672 j))))
    choose c hc using hc
    refine ⟨c, ?_⟩
    have hL : β • D k V.K g = D k V.K α - g • D k V.K β := by
      rw [← hb, Derivation.leibniz]; abel
    have hD : D k V.K g = β⁻¹ • (D k V.K α - g • D k V.K β) := by
      rw [← hL, smul_smul, inv_mul_cancel₀ hβ.1, one_smul]
    simp_rw [hD, hc, h_step_hyp_12852, h_step_hyp_32568, Finset.smul_sum, smul_smul, ← Finset.sum_sub_distrib, ← sub_smul,
      Finset.smul_sum, smul_smul]
  choose N hN using hN
  obtain ⟨I, B, hli, hB⟩ := zmod_eq_of_lin_indep_lem_2 (algebraMap (V.X.presheaf.stalk x) V.K)
    (inj_eq_lem_484 x) hb₂ M N (fun j => by simpa only [hτ] using hM j) hN
  refine ⟨I, hli, fun f ⟨o, ho⟩ => ?_⟩
  obtain ⟨c, hc⟩ := hb₁ o
  refine ⟨fun l => algebraMap _ V.K (∑ i, c i * B i l), fun l => ⟨_, rfl⟩, ?_⟩
  rw [← ho, hc]
  simp_rw [hB, Finset.smul_sum, smul_smul, ← map_mul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, ← map_sum]

end Arithmetic2.CompleteVarieties
