import Proofs.MatrixLinear.MatrixLinearNs1748Iff74
import Proofs.PolynomialRings.CoreArithmeticNs3646MvpolyPolyExists
import Proofs.MatrixLinear.ArtinGaloisNs1562MatrixLinearMvpoly

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSectionVars false
noncomputable section
namespace UniformBounds.MatrixLinearNs1748
open IntermediateField GT ArtinGaloisNs3042 MatrixLinearNs2160.MatrixLinearNs718.J Submodule Set Module
open DynamicalSetting (ArtinGaloisStruct462)
variable {k F K L M I ι σ τ : Type} [Field k] [Field F] [Field K] [Field L] [Field M]
section
variable [Algebra k L] [Algebra F L] {δ : τ → Derivation k L L} {W E : IntermediateField F L} (hW : ∀ i, ∀ a ∈ W, δ i a ∈ W) {v : ι → L} (core_arithmetic_eq_lem_15176 : ∀ i a, δ i (v a) = 0)
include hW core_arithmetic_eq_lem_15176
theorem sum_exists_lem_198 (s : Finset ι) : ∀ w : ι → L, (∀ a ∈ s, w a ∈ W) → ∑ a ∈ s, w a * v a = 0 → (∃ a ∈ s, w a ≠ 0) →
    ∃ c : ι → L, (∀ a ∈ s, c a ∈ W ∧ ∀ i, δ i (c a) = 0) ∧ ∑ a ∈ s, c a * v a = 0 ∧ ∃ a ∈ s, c a ≠ 0 := by
  classical
  induction s using Finset.strongInduction with | _ s ih => ?_
  rintro w m z ⟨a₀, s0, polynomial_rings_lt_lem_158⟩
  have z' : ∑ a ∈ s, w a / w a₀ * v a = 0 := by simp only [div_mul_eq_mul_div, ← Finset.sum_div, z, zero_div]
  by_cases h : ∀ a ∈ s, ∀ i, δ i (w a / w a₀) = 0
  · exact ⟨_, fun a p => ⟨div_mem (m a p) (m _ s0), h a p⟩, z', a₀, s0, div_ne_zero polynomial_rings_lt_lem_158 polynomial_rings_lt_lem_158⟩
  push Not at h
  obtain ⟨a₁, s1, i, n⟩ := h
  have o : δ i (w a₀ / w a₀) = 0 := by rw [div_self polynomial_rings_lt_lem_158, Derivation.map_one_eq_zero]
  obtain ⟨c, p, q, a, r, r'⟩ := ih _ (Finset.erase_ssubset s0) (fun a => δ i (w a / w a₀)) (fun a p => hW i _ (div_mem (m a (Finset.mem_of_mem_erase p)) (m _ s0))) (by
    have := congrArg (δ i) z'
    rw [map_sum, map_zero] at this
    rw [Finset.sum_erase _ (by rw [o, zero_mul]), ← this]
    exact Finset.sum_congr rfl fun a _ => by rw [Derivation.leibniz, core_arithmetic_eq_lem_15176, smul_zero, zero_add, smul_eq_mul, mul_comm]) ⟨a₁, Finset.mem_erase.2 ⟨fun e => n (e ▸ o), s1⟩, n⟩
  refine ⟨Function.update c a₀ 0, fun a t => ?_, ?_, a, Finset.mem_of_mem_erase r, by rwa [Function.update_of_ne (Finset.ne_of_mem_erase r)]⟩
  · rw [Function.update_apply]
    split_ifs with e
    exacts [⟨zero_mem _, fun _ => map_zero _⟩, p a (Finset.mem_erase.2 ⟨e, t⟩)]
  · rw [← Finset.sum_erase _ (a := a₀) (by simp)]
    exact (Finset.sum_congr rfl fun a t => by rw [Function.update_of_ne (Finset.ne_of_mem_erase t)]).trans q
theorem sum_ne_zero_lem_70 (hE : E ≤ W) (hF : ∀ a ∈ W, (∀ i, δ i a = 0) → a ∈ E) {w : L} (hw : w ∈ W) (s : Finset ι) : ∀ p q : ι → L, (∀ a ∈ s, p a ∈ E ∧ q a ∈ E) →
    ∑ a ∈ s, p a * v a = w * ∑ a ∈ s, q a * v a → ∑ a ∈ s, q a * v a ≠ 0 → w ∈ E := by
  classical
  induction s using Finset.strongInduction with | _ s ih => ?_
  intro p q m e n
  by_cases h : ∃ a ∈ s, p a - w * q a ≠ 0
  · obtain ⟨c, hc, z, a₀, s0, c0⟩ := sum_exists_lem_198 hW core_arithmetic_eq_lem_15176 s _ (fun a t => sub_mem (hE (m a t).1) (mul_mem hw (hE (m a t).2))) (by rw [ArtinGaloisNs1562.matrix_linear_prop_of_mvpoly_poly_lem_16, e, sub_self]) h
    have IsSumEqPred54 : ∀ a ∈ s, c a ∈ E := fun a t => hF _ (hc a t).1 (hc a t).2
    have r : ∀ p : ι → L, ∑ a ∈ s.erase a₀, (p a - p a₀ / c a₀ * c a) * v a = ∑ a ∈ s, p a * v a := fun p => by
      rw [Finset.sum_erase _ (by rw [div_mul_cancel₀ _ c0, sub_self, zero_mul]), ArtinGaloisNs1562.matrix_linear_prop_of_mvpoly_poly_lem_16, z, mul_zero, sub_zero]
    refine ih _ (Finset.erase_ssubset s0) _ _ (fun a t => ?_) ((r p).trans (e.trans (by rw [r q]))) ((r q).trans_ne n)
    have t := Finset.mem_of_mem_erase t
    exact ⟨sub_mem (m a t).1 (mul_mem (div_mem (m _ s0).1 (IsSumEqPred54 _ s0)) (IsSumEqPred54 a t)), sub_mem (m a t).2 (mul_mem (div_mem (m _ s0).2 (IsSumEqPred54 _ s0)) (IsSumEqPred54 a t))⟩
  · push Not at h
    obtain ⟨a, t, z⟩ := Finset.exists_ne_zero_of_sum_ne_zero n
    rw [eq_div_of_mul_eq (left_ne_zero_of_mul z) (sub_eq_zero.1 (h a t)).symm]
    exact div_mem (m a t).1 (m a t).2
end
theorem core_arithmetic_prop_of_tendsto_lem_2 [Algebra k L] [Algebra F L] (δ : Derivation k L L) {W : IntermediateField F L} (b : ∀ c, δ (algebraMap F L c) ∈ W) {ψ : ι → W} {J : L} (ConvexMeasureNs1902 : J ≠ 0)
    (top : adjoin F {a | ∃ i i', a = ψ i / ψ i'} = ⊤) (h : ∀ i, δ (J * ψ i) ∈ span F (range fun i => J * ψ i)) : ∀ a ∈ W, δ a ∈ W := by
  have h' : ∀ i, ∃ w ∈ W, J * w = δ (J * ψ i) := fun i => (span_le (p := W.toSubmodule.map (LinearMap.mulLeft F J))).2 (range_subset_iff.2 fun i => ⟨_, (ψ i).2, rfl⟩) (h i)
  refine fun a m => adjoin_induction F (p := fun (a : W) _ => δ a ∈ W) ?_ b (fun x y _ _ p q => ?_) (fun x _ p => ?_) (fun x y _ _ p q => ?_) (top.ge trivial : (⟨a, m⟩ : W) ∈ _)
  · rintro _ ⟨i, i', rfl⟩
    obtain ⟨w, p, e⟩ := h' i
    obtain ⟨w', p', e'⟩ := h' i'
    rw [IntermediateField.coe_div, ← mul_div_mul_left _ _ ConvexMeasureNs1902, δ.leibniz_div, ← e, ← e']
    convert mul_mem (pow_mem (inv_mem (ψ i').2) 2) (sub_mem (mul_mem (ψ i').2 p) (mul_mem (ψ i).2 p')) using 1
    simp only [smul_eq_mul, mul_inv]
    generalize (ψ i' : L)⁻¹ = y
    field_simp
  · exact (map_add δ x.1 y.1).symm ▸ add_mem p q
  · exact (δ.leibniz_inv x.1).symm ▸ mul_mem (neg_mem (pow_mem (inv_mem x.2) 2)) p
  · exact (δ.leibniz x.1 y.1).symm ▸ add_mem (mul_mem x.2 q) (mul_mem y.2 p)
theorem abs_sum_prod_mem_lem_8 [Algebra k L] [DecidableEq ι] (θ : Derivation k L L) (s : Finset ι) (f : ι → L) : θ (∏ i ∈ s, f i) = ∑ i ∈ s, (∏ j ∈ s.erase i, f j) * θ (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s n ih =>
    rw [Finset.prod_insert n, θ.leibniz, ih, Finset.sum_insert n, Finset.erase_insert n, smul_eq_mul, smul_eq_mul, add_comm, Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun i m => ?_)
    rw [Finset.erase_insert_of_ne (ne_of_mem_of_not_mem m n).symm, Finset.prod_insert fun h => n (Finset.mem_of_mem_erase h), mul_assoc]
theorem abs_sum_le_of_matrix_det_lem [Algebra k F] {U : Submodule k F} (u : U.FG) {h x : F} (h0 : h ≠ 0) (m : ∀ i ≤ finrank k U, h * x ^ i ∈ U) : IsAlgebraic k x := by
  by_contra t
  have := Module.Finite.iff_fg.2 u
  have a := (((Polynomial.basisMonomials k).linearIndependent.map' (Polynomial.aeval x).toLinearMap (LinearMap.ker_eq_bot.2 (transcendental_iff_injective.1 t))).map'
    (LinearMap.mulLeft k h) (LinearMap.ker_eq_bot.2 (mul_right_injective₀ h0))).comp _ (Fin.val_injective (n := finrank k U + 1))
  have := (LinearIndependent.of_comp (v := fun i : Fin (finrank k U + 1) => (⟨_, m i i.is_le⟩ : U)) U.subtype (by
    convert a using 1
    ext i
    simp [Polynomial.aeval_monomial])).fintype_card_le_finrank
  simp at this
theorem det_sum_exists_lem {V : Type} [AddCommGroup V] [Module F V] {v : ι → V} (h : LinearIndependent F v) (c : ι → F) : ∃ Φ : Dual F V, ∀ i, Φ (v i) = c i := by
  obtain ⟨g, hg⟩ := (Finsupp.linearCombination F v).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h)
  refine ⟨Finsupp.linearCombination F c ∘ₗ g, fun i => ?_⟩
  have : g (v i) = .single i 1 := by simpa using LinearMap.congr_fun hg (.single i 1)
  simp [this]
section
variable [Algebra F L] [Algebra F M] [Fintype I]
theorem matrix_linear_prop_lem_732 {j : I → L →ₐ[F] M} (h : ∀ (κ : Type) (ψ : κ → L), LinearIndependent F ψ → LinearIndependent F fun J : I → κ => ∏ i, j i (ψ (J i))) (f : I → Dual F L) :
    ∃ Φ : Dual F M, ∀ x : I → L, Φ (∏ i, j i (x i)) = ∏ i, f i (x i) := by
  let e := Basis.ofVectorSpace F L
  obtain ⟨Φ, p⟩ := det_sum_exists_lem (h _ e e.linearIndependent) fun J => ∏ i, f i (e (J i))
  exact ⟨Φ, MultilinearMap.congr_fun (Basis.ext_multilinear (f := Φ.compMultilinearMap ((MultilinearMap.mkPiAlgebra F I M).compLinearMap fun i => (j i).toLinearMap))
    (g := (MultilinearMap.mkPiAlgebra F I F).compLinearMap f) (fun _ => e) p)⟩
theorem artin_galois_exists_of_submodule_lem [DecidableEq I] [Algebra k M] {j : I → L → M} (fn : ∀ f : I → Dual F L, ∃ Φ : Dual F M, ∀ x : I → L, Φ (∏ i, j i (x i)) = ∏ i, f i (x i))
    {δ : L → L} {θ : Derivation k M M} (c : ∀ i x, θ (j i x) = j i (δ x)) {ψ : I → L} (li : LinearIndependent F ψ) {μ : F}
    (h : θ (Matrix.of fun a b => j a (ψ b)).det = μ • (Matrix.of fun a b => j a (ψ b)).det) (b : I) : δ (ψ b) ∈ span F (range ψ) := by
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun φ m => ?_
  have z : ∀ i, φ (ψ i) = 0 := fun i => (mem_dualAnnihilator φ).1 m _ (subset_span ⟨i, rfl⟩)
  choose d hd using fun a => det_sum_exists_lem li (Pi.single a 1)
  obtain ⟨Φ, p⟩ := fn (Function.update d b φ)
  have e : ∀ x : I → L, Φ (θ (∏ i, j i (x i))) = ∑ a, ∏ i, Function.update d b φ i (Function.update x a (δ (x a)) i) := fun x => by
    rw [abs_sum_prod_mem_lem_8, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← p, ← Finset.prod_erase_mul _ _ (Finset.mem_univ a), Function.update_self, c]
    exact congrArg (fun t => Φ (t * _)) (Finset.prod_congr rfl fun i t => by rw [Function.update_of_ne (Finset.ne_of_mem_erase t)])
  have e' : ∀ π : Equiv.Perm I, Φ (θ (∏ i, j i (ψ (π i)))) = (∏ i ∈ Finset.univ.erase b, d i (ψ (π i))) * φ (δ (ψ (π b))) := fun π => by
    rw [e, Finset.sum_eq_single b (fun a _ n => Finset.prod_eq_zero (Finset.mem_univ b) (by rw [Function.update_self, Function.update_of_ne n.symm, z])) (by simp),
      ← Finset.prod_erase_mul _ _ (Finset.mem_univ b), Function.update_self, Function.update_self]
    exact congrArg (· * _) (Finset.prod_congr rfl fun i t => by rw [Function.update_of_ne (Finset.ne_of_mem_erase t), Function.update_of_ne (Finset.ne_of_mem_erase t)])
  have q := congrArg Φ h
  rw [← Matrix.det_transpose, Matrix.det_apply] at q
  simp only [Units.smul_def, map_sum, map_smul, map_zsmul, Matrix.transpose_apply, Matrix.of_apply, e', p] at q
  rw [Finset.sum_eq_single 1 (fun π _ n => ?_) (by simp), Finset.sum_eq_zero fun π _ => ?_] at q
  · simpa [hd] using q
  · rw [Finset.prod_eq_zero (Finset.mem_univ b) (by rw [Function.update_self, z]), smul_zero]
  · obtain ⟨a, s, t⟩ : ∃ a ≠ b, π a ≠ a := by
      by_contra! o
      refine n (Equiv.ext fun a => ?_)
      by_contra t
      obtain rfl : a = b := by_contra fun s => t (o a s)
      exact t (π.injective (o _ t))
    rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨s, Finset.mem_univ a⟩) (by rw [hd, Pi.single_eq_of_ne t]), zero_mul, smul_zero]
end
theorem matrix_linear_eq_lem_3762 [Algebra k K] [Algebra k M] [Fintype I] [Finite σ] (j : I → K →ₐ[k] M) {z : σ → K} (hz : IsTranscendenceBasis k z)
    (polynomial_rings_eq_lem_3548 : AlgebraicIndependent k fun p : I × σ => j p.1 (z p.2)) : ∃ j' : I → K →ₐ[k] (⨆ i, (j i).fieldRange :), (∀ i a, (j' i a : M) = j i a) ∧ MatrixLinearDefsNs2 j' := by
  let j' : I → K →ₐ[k] (⨆ i, (j i).fieldRange :) := fun i => (j i).codRestrict (⨆ i, (j i).fieldRange).toSubalgebra fun a => le_iSup (fun i => (j i).fieldRange) i ⟨a, rfl⟩
  have top : ⨆ i, (j' i).fieldRange = ⊤ := map_injective (val _) (by
    rw [IntermediateField.map_iSup, ← AlgHom.fieldRange_eq_map, fieldRange_val]
    exact iSup_congr fun i => AlgHom.map_fieldRange _ _)
  refine ⟨j', fun _ _ => rfl, top, ?_⟩
  have tb := (AlgebraicIndependent.of_comp (x := fun p : I × σ => j' p.1 (z p.2)) (val _) polynomial_rings_eq_lem_3548).isTranscendenceBasis_iff_isAlgebraic.2
    (CoreArithmeticNs3646.polynomial_rings_mem_lem_68 _ (S := ⋃ i, range (j' i)) (top_unique (top.ge.trans (iSup_le fun i a h => subset_adjoin _ _ (mem_iUnion.2 ⟨i, h⟩)))) (by
      intro x m
      obtain ⟨i, a, rfl⟩ := mem_iUnion.1 m
      obtain ⟨f, artin_galois_mem_lem_526, hf⟩ := CoreArithmeticNs3646.tensor_liouville_le_lem_2 (F := k) (j' i) z (Algebra.adjoin k (range fun p : I × σ => j' p.1 (z p.2))) fun b => Algebra.subset_adjoin ⟨(i, b), rfl⟩
      exact IsAlgebraic.ringHom_of_comp_eq f (j' i).toRingHom (hz.isAlgebraic.isAlgebraic a) artin_galois_mem_lem_526 (RingHom.ext hf)))
  rw [← tb.cardinalMk_eq_trdeg, ← hz.cardinalMk_eq_trdeg]
  simp
theorem val_le_lem_230 (f : K →+* L) {O : ValuationSubring K} {O' : ValuationSubring L} (e : O'.comap f = O) {a b : K} (n : b ≠ 0)
    (h : O'.valuation (f a) ≤ O'.valuation (f b)) : O.valuation a ≤ O.valuation b :=
  e ▸ (val_iff_lem_74 _ n).1 (show f (a / b) ∈ O' from (map_div₀ f a b).symm ▸ (val_iff_lem_74 _ ((map_ne_zero f).2 n)).2 h)
theorem LinIndepSumStruct2 [Algebra k K] [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L] (j : K →ₐ[k] L) {g : L} (h : g ∈ span F (range j)) :
    ∃ (ι : Type) (_ : Fintype ι) (p : ι → F) (κ : ι → K), LinearIndependent k κ ∧ (∀ l, p l ≠ 0) ∧ ∑ l, p l • j (κ l) = g := by
  let e := Basis.ofVectorSpace k K
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 ((span_le (p := span F (range (j ∘ e)))).2 (range_subset_iff.2 fun a =>
    span_subset_span k F _ (range_comp j e ▸ apply_mem_span_image_of_mem_span j.toLinearMap (e.mem_span a))) h)
  exact ⟨c.support, inferInstance, fun l => c l, fun l => e l, e.linearIndependent.comp _ Subtype.val_injective, fun l => Finsupp.mem_support_iff.1 l.2,
    Finset.sum_coe_sort c.support fun l => c l • j (e l)⟩
section
variable [Algebra F L] [Algebra F M] {r : ℕ} {Λ : Type} [Fintype Λ] (j : Λ × Fin r → L →ₐ[F] M)
theorem matrix_det_prod_eq_lem_48 (J : L) (x : Fin r → L) : matrix_linear_le_of_matrix_lem_2 (fun i => J * x i) j = (∏ p, j p J) * matrix_linear_le_of_matrix_lem_2 x j := by
  rw [matrix_linear_le_of_matrix_lem_2, matrix_linear_le_of_matrix_lem_2, Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => ?_
  simp only [map_mul]
  exact Matrix.det_mul_column _ _
theorem matrix_linear_eq_lem_8840 {M' : Type} [Field M'] [Algebra F K] [Algebra F M'] (φ : M' →+* M) (j' : Λ × Fin r → K →ₐ[F] M') {ψ : Fin r → K} {x : Fin r → L}
    (h : ∀ p i, φ (j' p (ψ i)) = j p (x i)) : φ (matrix_linear_le_of_matrix_lem_2 ψ j') = matrix_linear_le_of_matrix_lem_2 x j := by
  rw [matrix_linear_le_of_matrix_lem_2, matrix_linear_le_of_matrix_lem_2, map_prod]
  exact Finset.prod_congr rfl fun l _ => (φ.map_det _).trans (congrArg _ (Matrix.ext fun a b => h _ _))
end
theorem matrix_linear_exists_lem_284 (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (rel : UniformBounds.MvpolyPolyStruct108) (wp : UniformBounds.IsMvpolyPolyExistsPred142) [Algebra ArtinGaloisStruct462 F] (IsArtinGaloisExistsPred252 : ArtinGaloisNs ArtinGaloisStruct462 F) : IsPolynomialRingsEqPred1150 F fun Ω R _ _ _ _ _ _ _ _ _ _ _ _ t y _ => ∃ m > 0, ∃ (c l r : ℕ) (b : Fin l → Ω) (ψ : Fin r → R),
    IsArtinGaloisExistsPred242 Ω ψ ∧ ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ], ∃ g ≠ (0 : Ω), IsMatrixLinearPropPred30 F Ω R (Λ × Fin r) fun _ _ _ _ _ ι => CoreArithmeticNs3170 F t y ι m c b (g • matrix_linear_le_of_matrix_lem_2 ψ ι) := by
  intro Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D h_step_hyp_28236 tb polynomial_rings_iff_lem_218 polynomial_rings_eq_lem_2166 gt
  obtain ⟨σ, _, s, hs⟩ := UniformBounds.CoreArithmeticNs3646.PolynomialRingsStruct100 IsArtinGaloisExistsPred252
  letI := Fintype.ofFinite σ
  letI := Classical.decEq σ
  letI : Algebra ArtinGaloisStruct462 Ω := ((algebraMap F Ω).comp (algebraMap ArtinGaloisStruct462 F)).toAlgebra
  letI : Algebra ArtinGaloisStruct462 R := ((algebraMap F R).comp (algebraMap ArtinGaloisStruct462 F)).toAlgebra
  haveI : IsScalarTower ArtinGaloisStruct462 F Ω := .of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower ArtinGaloisStruct462 Ω R := .of_algebraMap_eq fun c => IsScalarTower.algebraMap_apply F Ω R _
  obtain ⟨m, m0, c, l, r, b, ψ, h1, h2⟩ := wp Ω R (σ ⊕ τ) κ (Sum.elim (algebraMap F Ω ∘ s) t) y D (ArtinGaloisNs.trans IsArtinGaloisExistsPred252 h_step_hyp_28236) (artin_galois_prop_lem_1352 hs tb) polynomial_rings_iff_lem_218 polynomial_rings_eq_lem_2166 gt
  refine ⟨m, m0, c, l, r, b, ψ, h1, fun Λ _ _ => (h2 Λ).imp fun a g => ⟨g.1, fun L _ _ _ _ ι tensorPower D' f' O o => ?_⟩⟩
  letI : Algebra ArtinGaloisStruct462 L := ((algebraMap F L).comp (algebraMap ArtinGaloisStruct462 F)).toAlgebra
  haveI : IsScalarTower ArtinGaloisStruct462 F L := .of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower ArtinGaloisStruct462 Ω L := .of_algebraMap_eq fun c => IsScalarTower.algebraMap_apply F Ω L _
  have MatrixLinearSizeNs : IsTranscendenceBasis ArtinGaloisStruct462 (Z (Sum.elim (algebraMap F Ω ∘ s) t) y ι) := by
    have := (artin_galois_prop_lem_1352 hs f'.tb).comp_equiv (Equiv.sumAssoc σ τ ((Λ × Fin r) × κ))
    convert this using 1
    ext ((i | i) | i)
    exacts [(IsScalarTower.algebraMap_apply F Ω L _).symm, rfl, rfl]
  obtain ⟨D₁, f₁⟩ := matrix_linear_exists_lem matrixLinearDef_1116 (ArtinGaloisNs.trans IsArtinGaloisExistsPred252 f'.fg) MatrixLinearSizeNs
  let e : τ ⊕ (Λ × Fin r) × κ ↪ (σ ⊕ τ) ⊕ (Λ × Fin r) × κ := Function.Embedding.inr.sumMap (Function.Embedding.refl _)
  have complexAnalyticDef_58 : Z (Sum.elim (algebraMap F Ω ∘ s) t) y ι ∘ e = Z t y ι := by ext (i | i) <;> rfl
  refine ((rel ArtinGaloisStruct462 F L _ _ _ D₁ D' e f₁ (by rw [complexAnalyticDef_58]; exact f') ?_).2 O o _ _ _).1 (g.2 L ι tensorPower D₁ f₁ O o.ideal_prime_eq_zero_lem)
  rintro ((i | i) | i) hi
  exacts [⟨s i, IsScalarTower.algebraMap_apply F Ω L _⟩, (hi ⟨.inl i, rfl⟩).elim, (hi ⟨.inr i, rfl⟩).elim]
variable [CharZero k] [Algebra k L] [Fintype σ] [DecidableEq σ]
theorem matrix_det_eq_lem_54 {z : σ → L} {D : σ → Derivation k L L} (h : ∀ a b, D a (z b) = if a = b then 1 else 0) : IsDerivExistsPred14 D z = 1 :=
  (congrArg _ (Matrix.ext fun a b => (h a b).trans Matrix.one_apply.symm)).trans Matrix.det_one
theorem polynomial_rings_prop_of_matrix_det_lem_6 (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) {z z' : σ → L} {D D' : σ → Derivation k L L} (a : ArtinGaloisNs1316 z' D) (b : ArtinGaloisNs1316 z D') {O : ValuationSubring L} {m : ℕ} {g : L} {γ : O.ValueGroup}
    (h : ArtinGaloisNs1958 D' O m g γ) : ArtinGaloisNs1958 D O m (IsDerivExistsPred14 D z ^ m * g) γ := h.imp fun u h => ⟨h.1, by
  rw [(matrix_linear_ne_zero_lem_760 matrixLinearDef_1116 a b).2 u, map_mul, map_mul, map_pow, mul_pow, mul_left_comm]
  exact mul_le_mul' le_rfl h.2⟩
variable [Algebra k F] [Algebra F L] [IsScalarTower k F L] [Fintype τ] [DecidableEq τ] {t : τ → F} {D₀ : τ → Derivation k F F} (f₀ : ArtinGaloisNs1316 t D₀)
section
variable {s : σ → L} {E : τ ⊕ σ → Derivation k L L} (artinGaloisDef_1418 : ArtinGaloisNs1316 (Sum.elim (algebraMap F L ∘ t) s) E)
include artinGaloisDef_1418
theorem matrixDef_2 (a b : σ) : E (.inr a) (s b) = if a = b then 1 else 0 := (artinGaloisDef_1418.dual (.inr a) (.inr b)).trans (by simp)
include f₀
theorem matrix_det_abs_eq_lem_8 (u : τ → F) (w : σ → L) : IsDerivExistsPred14 E (Sum.elim (algebraMap F L ∘ u) w) = algebraMap F L (IsDerivExistsPred14 D₀ u) * IsDerivExistsPred14 (E ∘ .inr) w := by
  rw [IsDerivExistsPred14, IsDerivExistsPred14, IsDerivExistsPred14, RingHom.map_det, ← Matrix.det_fromBlocks_zero₂₁ _ (Matrix.of fun a b => E (.inl a) (w b))]
  refine congrArg _ (Matrix.ext ?_)
  rintro (i | i) (j | j)
  exacts [(f₀.ArtinGaloisStruct12 artinGaloisDef_1418 _).1 i, rfl, (f₀.ArtinGaloisStruct12 artinGaloisDef_1418 _).2 i, rfl]
theorem up [Fintype ι] {b : ι → F} {m c : ℕ} {g : F} (h : ArtinGaloisNs636 D₀ m (fun O => ht b O ^ c) g) {O : ValuationSubring L} (IsConvexMeasureLePred102 : MatrixLinearRingNs4 k O)
    (supp_coeff_eq_lem_16 : (∀ a, algebraMap F L a ∈ O) ∨ IsDiscreteValuationRing (O.comap (algebraMap F L))) :
    ArtinGaloisNs1958 E O m (algebraMap F L g) (ht (algebraMap F L ∘ b) O ^ c * (ht s O ^ (2 * Fintype.card σ)) ^ m) := by
  obtain ⟨u, hu, q⟩ : ∃ u : τ → F, (∀ i, algebraMap F L (u i) ∈ O) ∧
      O.valuation (algebraMap F L g) ≤ ht (algebraMap F L ∘ b) O ^ c * O.valuation (algebraMap F L (IsDerivExistsPred14 D₀ u)) ^ m := by
    rcases supp_coeff_eq_lem_16 with o | o
    · refine ⟨t, fun _ => o _, ?_⟩
      rw [matrix_det_eq_lem_54 f₀.dual, map_one, map_one, one_pow, mul_one]
      exact ((O.valuation_le_one_iff _).2 (o _)).trans (one_le_pow₀ (artin_galois_le_lem_100 _ _))
    obtain ⟨u, p, q⟩ := h _ ⟨o, fun c => show algebraMap F L _ ∈ O from IsScalarTower.algebraMap_apply k F L c ▸ IsConvexMeasureLePred102.2 c⟩
    obtain ⟨β, n, -, e⟩ := val_exists_lem_122 b (O.comap (algebraMap F L))
    beta_reduce at q
    rw [← e, ← map_pow, ← map_pow, ← map_mul] at q
    refine ⟨u, p, (sum_iff_lem _ rfl q).trans ?_⟩
    simp only [map_mul, map_pow]
    refine mul_le_mul' (pow_le_pow_left' ?_ c) le_rfl
    rcases n with rfl | ⟨i, rfl⟩
    exacts [by simpa using artin_galois_le_lem_100 _ _, val_le_lem_190 (algebraMap F L ∘ b) O i]
  have : ∀ i, ∃ w d, w ∈ O ∧ (∀ a, E (.inr a) w = if a = i then d else 0) ∧ 1 ≤ ht s O ^ 2 * O.valuation d := fun i => by
    rcases O.mem_or_inv_mem (s i) with o | o
    · exact ⟨_, 1, o, fun a => matrixDef_2 artinGaloisDef_1418 a i, by simpa using one_le_pow₀ (artin_galois_le_lem_100 s O)⟩
    refine ⟨_, -(s i)⁻¹ ^ 2, o, fun a => by simp [Derivation.leibniz_inv, matrixDef_2 artinGaloisDef_1418], le_trans ?_ (mul_le_mul' (pow_le_pow_left' (val_le_lem_190 s O i) 2) le_rfl)⟩
    rw [Valuation.map_neg, ← map_pow, ← map_mul, ← mul_pow, mul_inv_cancel₀ (show s i ≠ 0 from artinGaloisDef_1418.tb.1.ne_zero (.inr i)), one_pow, map_one]
  choose w d hw hd h1 using this
  have e : IsDerivExistsPred14 (E ∘ .inr) w = ∏ i, d i := (congrArg _ (Matrix.ext fun a b => (hd b a).trans (by
    rw [Matrix.diagonal_apply]
    exact ite_congr rfl (fun h => h ▸ rfl) fun _ => rfl))).trans Matrix.det_diagonal
  have o : 1 ≤ ht s O ^ (2 * Fintype.card σ) * O.valuation (∏ i, d i) := by
    rw [map_prod, pow_mul, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.one_le_prod' fun i _ => h1 i
  refine ⟨Sum.elim (algebraMap F L ∘ u) w, fun i => i.rec hu hw, q.trans ?_⟩
  rw [matrix_det_abs_eq_lem_8 f₀ artinGaloisDef_1418, e, map_mul, mul_assoc, ← mul_pow, mul_left_comm (_ ^ (2 * _))]
  exact mul_le_mul' le_rfl (pow_le_pow_left' (le_mul_of_one_le_right' o) m)
end
variable [Algebra F M] [Algebra k M] [IsScalarTower k F M]
include f₀ in
theorem size (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (rel : UniformBounds.MvpolyPolyStruct108) (pow : UniformBounds.ArtinGaloisStruct596) {W κ Λ : Type} [Field W] [Algebra F W] [Algebra W L] [IsScalarTower F W L] [Fintype κ] [DecidableEq κ] [Fintype Λ] [DecidableEq Λ]
    {y : κ → W} {s : σ → L} {z : κ ⊕ σ → L} {D : κ ⊕ σ → Derivation F L L} (h_eq_hyp_2088 : ArtinGaloisNs F W) (IsConvexMeasureExistsPred54 : CoreArithmeticNs184 F W) (polynomial_rings_eq_lem_2166 : CoreArithmeticNs184 F L) (ty : IsTranscendenceBasis F y)
    (core_arithmetic_eq_lem_17954 : IsTranscendenceBasis W s) (abelianHeightsDef_16 : ArtinGaloisNs1316 z D) (sub : range s ⊆ range z) {m c l r : ℕ} {b : Fin l → F} {ψ : Fin r → W} {g : F}
    (H : IsMatrixLinearPropPred30 k F W (Λ × Fin r) fun _ _ _ _ _ ι => CoreArithmeticNs3170 k t y ι m c b (g • matrix_linear_le_of_matrix_lem_2 ψ ι)) {j : Λ × Fin r → L →ₐ[F] M} (P : MatrixLinearDefsNs2 j) {polyDef_4 : _} (mvpolyPolyDerivDef_68 : ArtinGaloisNs1316 (k := k) (Z t z j) polyDef_4)
    {O : ValuationSubring M} (IsConvexMeasureLePred102 : MatrixLinearRingNs4 k O) (supp_coeff_eq_lem_16 : ∀ (K : Type) [Field K] (f : K →+* M), (∀ a, f a ∈ O) ∨ IsDiscreteValuationRing (O.comap f)) :
    ArtinGaloisNs1958 polyDef_4 O m (g • matrix_linear_le_of_matrix_lem_2 (fun i => IsDerivExistsPred14 D (Sum.elim (algebraMap W L ∘ y) s) ^ m * algebraMap W L (ψ i)) j)
      (ht (algebraMap F M ∘ b) O ^ c * ht (fun p : (Λ × Fin r) × (κ ⊕ σ) => j p.1 (z p.2)) O ^ (2 * Fintype.card ((Λ × Fin r) × σ) * m)) := by
  have := submoduleDef_248 k F
  obtain ⟨combinatoricsGraphDef_404, -, -, tb, -⟩ := pow.2 F L abelianHeightsDef_16.fg polynomial_rings_eq_lem_2166 M _ j P
  have t1 := tb _ _ (artin_galois_prop_lem_1352 ty core_arithmetic_eq_lem_17954)
  obtain ⟨j', e', P'⟩ := matrix_linear_eq_lem_3762 (fun i => (j i).comp (IsScalarTower.toAlgHom F W L)) ty (t1.1.comp (Prod.map id .inl) (Function.injective_id.prodMap Sum.inl_injective))
  obtain ⟨fN, -, -, h_step_hyp_63204, -⟩ := pow.2 F W h_eq_hyp_2088 IsConvexMeasureExistsPred54 _ _ j' P'
  obtain ⟨D₁, f₁⟩ := matrix_linear_exists_lem matrixLinearDef_1116 (ArtinGaloisNs.trans f₀.fg fN) (artin_galois_prop_lem_1352 f₀.tb (h_step_hyp_63204 _ _ ty))
  obtain ⟨D₂, f₂⟩ := matrix_linear_exists_lem matrixLinearDef_1116 mvpolyPolyDerivDef_68.fg (artin_galois_prop_lem_1352 f₀.tb t1)
  obtain ⟨E, artinGaloisDef_1418⟩ := matrix_linear_exists_lem matrixLinearDef_1116 combinatoricsGraphDef_404 (tb _ _ abelianHeightsDef_16.tb)
  let ε := (Equiv.sumAssoc _ _ _).trans ((Equiv.refl τ).sumCongr (Equiv.prodSumDistrib (Λ × Fin r) κ σ).symm)
  have f₃ : ArtinGaloisNs1316 (k := k) (Sum.elim (algebraMap _ M ∘ Z t y j') fun p : (Λ × Fin r) × σ => j p.1 (s p.2)) (D₂ ∘ ε) := by
    convert matrix_linear_eq_lem_12098 f₂ ε using 1
    ext ((i | i) | i)
    exacts [rfl, e' _ _, rfl]
  have : IsScalarTower k (⨆ i, ((j i).comp (IsScalarTower.toAlgHom F W L)).fieldRange :) M := .of_algebraMap_eq fun _ => rfl
  have h := polynomial_rings_prop_of_matrix_det_lem_6 matrixLinearDef_1116 mvpolyPolyDerivDef_68 f₂ (matrix_linear_eq_lem_12846 ε (up f₁ f₃ (H _ j' P' D₁ f₁) IsConvexMeasureLePred102 (supp_coeff_eq_lem_16 _ _)))
  rw [core_arithmetic_eq_lem_17920 rel f₀ artinGaloisDef_1418 mvpolyPolyDerivDef_68, tensorPower abelianHeightsDef_16 j artinGaloisDef_1418, matrix_det_eq_lem_54 f₀.dual, map_one, one_mul, Algebra.smul_def, map_mul, matrix_linear_eq_lem_8840 j _ j' (x := fun i => algebraMap W L (ψ i)) fun _ _ => e' _ _] at h
  rw [matrix_det_prod_eq_lem_48, Algebra.smul_def, mul_left_comm, pow_mul _ _ m]
  simp only [map_pow, Finset.prod_pow]
  refine h.mono (mul_le_mul' le_rfl (pow_le_pow_left' (pow_le_pow_left' (artin_galois_le_lem_3564 ?_) _) m))
  rintro _ ⟨⟨i, a⟩, rfl⟩
  obtain ⟨a', e⟩ := sub ⟨a, rfl⟩
  exact ⟨(i, a'), congrArg (j i) e⟩
variable [Algebra k K] [Fintype I] (φ : K →ₐ[k] L) (j : I → L →ₐ[F] M)
abbrev MatrixLinearNs770 : IntermediateField k M := ⨆ i, (((j i).restrictScalars k).comp φ).fieldRange
theorem matrix_linear_mem_lem_824 (i : I) (a : K) : j i (φ a) ∈ MatrixLinearNs770 φ j := le_iSup (fun i => (((j i).restrictScalars k).comp φ).fieldRange) i ⟨a, rfl⟩
variable {φ j}
theorem IsCoreArithmeticLePred110 [DecidableEq I] (pow : UniformBounds.ArtinGaloisStruct596) (artinGaloisDef_710 : ArtinGaloisNs k K) (convexMeasureDef_680 : CoreArithmeticNs184 k K) (matrix_det_deriv_eq_lem_18 : WittSubspaceNs64 F φ) (P : MatrixLinearDefsNs2 j) {z : σ → K} (MatrixLinearSizeNs : IsTranscendenceBasis k z)
    (polynomial_rings_eq_lem_3548 : AlgebraicIndependent F fun p : I × σ => j p.1 (φ (z p.2))) : ArtinGaloisNs k (MatrixLinearNs770 φ j) ∧ CoreArithmeticNs184 k (MatrixLinearNs770 φ j) ∧ WittSubspaceNs64 F (MatrixLinearNs770 φ j).val ∧
      IsTranscendenceBasis k fun p : I × σ => (⟨_, matrix_linear_mem_lem_824 φ j p.1 (z p.2)⟩ : MatrixLinearNs770 φ j) := by
  obtain ⟨j', e, P'⟩ := matrix_linear_eq_lem_3762 (fun i => ((j i).restrictScalars k).comp φ) MatrixLinearSizeNs (polynomial_rings_eq_lem_3548.restrictScalars (algebraMap k F).injective)
  obtain ⟨a, b, -, c, -⟩ := pow.2 k K artinGaloisDef_710 convexMeasureDef_680 _ _ j' P'
  refine ⟨a, b, ⟨top_unique (P.1.ge.trans (iSup_le fun i => ?_)), by rw [P.2, matrix_det_deriv_eq_lem_18.2, P'.2]⟩, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact (matrix_det_deriv_eq_lem_18.1.ge.trans ((adjoin_le_iff (T := (adjoin F (range (MatrixLinearNs770 φ j).val)).comap (j i))).2 (range_subset_iff.2 fun a => subset_adjoin F _ ⟨⟨_, matrix_linear_mem_lem_824 φ j i a⟩, rfl⟩))) trivial
  · convert c _ _ MatrixLinearSizeNs using 2
    exact Subtype.ext (e _ _).symm
end UniformBounds.MatrixLinearNs1748
