module
public import Proofs.MatrixLinear.MatrixLinearNs2264AbsSumExists

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs2264.PolynomialRingsNs72
open Cardinal Algebra Arithmetic2.V.MatrixLinearNs1664.WittSubspaceNs58

variable {K : Type} [Field K] [CharZero K]

def constants_2 (κ : IntermediateField ℚ K) {r : ℕ} (v : Fin r → Derivation ℚ K K) (core_arithmetic_eq_lem_15176 : ∀ a, ∀ x ∈ κ, v a x = 0) :
    IntermediateField κ K where
  carrier := {x | ∀ a, v a x = 0}
  mul_mem' := by
    intro x y hx hy a
    simp [Derivation.leibniz, hx a, hy a]
  add_mem' := by
    intro x y hx hy a
    simp [hx a, hy a]
  algebraMap_mem' := fun c a => core_arithmetic_eq_lem_15176 a _ c.2
  inv_mem' := by
    intro x hx a
    simp [Derivation.leibniz_inv, hx a]

theorem polynomial_rings_prop_lem_1512 {κ : IntermediateField ℚ K} {r n : ℕ} (v : Fin r → Derivation ℚ K K)
    (core_arithmetic_eq_lem_15176 : ∀ a, ∀ x ∈ κ, v a x = 0) {t : Fin n → K} (ht : AlgebraicIndependent (constants_2 κ v core_arithmetic_eq_lem_15176) t) (k : ℕ) :
    IsSumEqZeroPred26 v (power_2 (k := k) t) := by
  classical
  intro c hc hsum
  let c' : (Fin n → Fin k) → constants_2 κ v core_arithmetic_eq_lem_15176 := fun l => ⟨c l, fun a => hc l a⟩
  let f : (Fin n → Fin k) → (Fin n →₀ ℕ) := fun l => Finsupp.equivFunOnFinite.symm fun j => (l j : ℕ)
  have hf : Function.Injective f := by
    intro l l' h
    funext j
    exact Fin.ext (by simpa [f] using DFunLike.congr_fun h j)
  let P : MvPolynomial (Fin n) (constants_2 κ v core_arithmetic_eq_lem_15176) := ∑ l, MvPolynomial.monomial (f l) (c' l)
  have hP : MvPolynomial.aeval t P = 0 := by
    rw [← hsum]
    simp only [P, map_sum, MvPolynomial.aeval_monomial]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    simp [f, c', power_2]
  have hP0 : P = 0 := algebraicIndependent_iff_injective_aeval.1 ht (hP.trans (map_zero _).symm)
  funext l
  have h := congrArg (fun p : MvPolynomial (Fin n) (constants_2 κ v core_arithmetic_eq_lem_15176) => p.coeff (f l)) hP0
  simp only [P, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, hf.eq_iff, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, AddMonoidAlgebra.coeff_zero] at h
  exact congrArg Subtype.val h

theorem polynomial_rings_le_lem_1600 (expansion : SumStruct56) {𝒮 : MatrixLinearNs708} (X : MatrixLinearNs598 𝒮) {r : ℕ}
    {v : Fin r → Derivation ℚ X.K X.K} (core_arithmetic_eq_lem_15176 : X.MatrixLinearNs220 v) : r ≤ X.s := by
  classical
  have h_mem_hyp_2074 : Set.range v ≤ Submodule.span X.K
      ((Finset.univ.image X.D : Finset (Derivation ℚ X.K X.K)) : Set (Derivation ℚ X.K X.K)) := by
    rintro _ ⟨a, rfl⟩
    rw [expansion X.K X.κ X.s X.T X.D X.basis ⟨fun i => X.vertical i, X.dual⟩ (v a) (core_arithmetic_eq_lem_15176.1 a)]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  have h := linearIndependent_le_span' v core_arithmetic_eq_lem_15176.2 _ h_mem_hyp_2074
  rw [Cardinal.mk_fin] at h
  have h' : (Finset.univ.image X.D).card ≤ X.s := by
    simpa using Finset.card_image_le (s := (Finset.univ : Finset (Fin X.s))) (f := X.D)
  have h2 : (r : Cardinal) ≤ (X.s : Cardinal) := h.trans (Nat.cast_le.2 (le_trans (Fintype.card_coe _).le h'))
  exact_mod_cast h2

end PolynomialRingsNs72

open PolynomialRingsNs72 Cardinal Algebra

theorem polynomial_rings_eq_lem_7144 : IsMatrixLinearEqPred916 := by
  intro expansion 𝒮 X r v core_arithmetic_eq_lem_15176 hno
  have hrs := polynomial_rings_le_lem_1600 expansion X core_arithmetic_eq_lem_15176
  let C := constants_2 X.κ v core_arithmetic_eq_lem_15176.1
  have : FaithfulSMul X.κ C := (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap X.κ C).injective
  have : FaithfulSMul C X.K := (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap C X.K).injective
  have : FaithfulSMul X.κ X.K := (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap X.κ X.K).injective
  have h_finrank_hyp_4 : trdeg X.κ C + trdeg C X.K = X.s := by
    rw [trdeg_add_eq, ← X.basis.cardinalMk_eq_trdeg, Cardinal.mk_fin]
  by_cases h : ((X.s - r : ℕ) : Cardinal) ≤ trdeg X.κ C
  · exfalso
    obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' X.κ C
    rw [← hx.cardinalMk_eq_trdeg, ← Cardinal.mk_fin, Cardinal.le_def] at h
    obtain ⟨e⟩ := h
    refine hno ⟨X.s - r, fun k => (x (e k) : X.K), Nat.sub_add_cancel hrs, ?_, fun a k => (x (e k)).2 a⟩
    exact (hx.1.comp e e.injective).map' (f := C.val) fun a b hab => Subtype.ext hab
  · rw [not_le] at h
    obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1 (h.trans Cardinal.natCast_lt_aleph0)
    have hle : trdeg C X.K ≤ X.s := h_finrank_hyp_4 ▸ le_add_self
    obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.1 (hle.trans_lt Cardinal.natCast_lt_aleph0)
    rw [hm, hn] at h_finrank_hyp_4
    rw [hm] at h
    norm_cast at h_finrank_hyp_4 h
    obtain ⟨ι, y, hy⟩ := exists_isTranscendenceBasis' C X.K
    have hrn : #(Fin (r + 1)) ≤ #ι := by
      rw [hy.cardinalMk_eq_trdeg, hn, Cardinal.mk_fin]
      exact_mod_cast (by omega : r + 1 ≤ n)
    obtain ⟨e⟩ := (Cardinal.le_def _ _).1 hrn
    have ht := hy.1.comp e e.injective
    exact ⟨y ∘ e, fun j => ht.ne_zero j, polynomial_rings_prop_lem_1512 v core_arithmetic_eq_lem_15176.1 ht⟩

end Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs2264
