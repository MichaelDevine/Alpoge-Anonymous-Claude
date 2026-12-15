module
public import Proofs.ArtinGalois.OrderElementsWittSubspaceMvpoly

@[expose] public section

noncomputable section
namespace Arithmetic2.ArtinGaloisNs1256.Order
open MvPolynomial Arithmetic2.V.EffectiveForm

section Ring
variable {K ι : Type} [Field K] [CharZero K] {y : ι → K}

theorem polynomial_rings_mem_of_mvpoly_poly_lem_128 (a : MvPolynomial ι ℚ) : aeval y a ∈ matrixLinearDef_1596 y := by
  rw [matrixLinearDef_1596, Algebra.adjoin_range_eq_range_aeval]; exact ⟨a, rfl⟩

theorem mvpoly_poly_eq_of_matrix_lem_10 {r : K} (hr : r ∈ matrixLinearDef_1596 y) : ∃ a : MvPolynomial ι ℚ, aeval y a = r := by
  rw [matrixLinearDef_1596, Algebra.adjoin_range_eq_range_aeval] at hr; exact hr

theorem artin_galois_mem_of_mvpoly_poly_lem_2 (a : MvPolynomial ι ℤ) : aeval y a ∈ matrixLinearDef_1596 y := by
  have h := aeval_map_algebraMap (R := ℤ) (A := ℚ) y a
  rw [← h]; exact polynomial_rings_mem_of_mvpoly_poly_lem_128 _

theorem submodule_mem_lem_128 {r : K} (hr : r ∈ matrixLinearDef_1596 y) : r ∈ gen y :=
  IntermediateField.algebra_adjoin_le_adjoin ℚ _ hr

variable {g : ℕ} {z : Fin g → K} {O : Subring K}

theorem artin_galois_mem_of_submodule_lem (hO : (O : Set K) = Submodule.span (matrixLinearDef_1596 y) (Set.range z)) {r : K}
    (hr : r ∈ matrixLinearDef_1596 y) : r ∈ O := by
  have h1 : (1 : K) ∈ Submodule.span (matrixLinearDef_1596 y) (Set.range z) := by
    rw [← SetLike.mem_coe, ← hO]; exact O.one_mem
  have h2 := Submodule.smul_mem _ (⟨r, hr⟩ : matrixLinearDef_1596 y) h1
  rw [← SetLike.mem_coe, hO]
  simpa [Subalgebra.smul_def] using h2

theorem sum_mem_of_submodule_lem_12 (hO : (O : Set K) = Submodule.span (matrixLinearDef_1596 y) (Set.range z)) {x : K} :
    x ∈ O ↔ ∃ a : Fin g → K, (∀ k, a k ∈ matrixLinearDef_1596 y) ∧ x = ∑ k, a k * z k := by
  rw [← SetLike.mem_coe, hO, SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨fun k => c k, fun k => (c k).2, by rw [← hc]; simp [Subalgebra.smul_def]⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨fun k => ⟨a k, ha k⟩, by simp [Subalgebra.smul_def]⟩

end Ring

section Trace
variable (E : ArtinGaloisNs758) (θ : E.K)

open Classical in
def artinGaloisDef_1578 (x : E.K) : E.K :=
  if h : x ∈ IntermediateField.adjoin (gen E.y) {θ} then
    ((Algebra.trace (gen E.y) (IntermediateField.adjoin (gen E.y) {θ}) ⟨x, h⟩ : gen E.y) : E.K)
  else 0

theorem artin_galois_eq_lem_4898 (v : IntermediateField.adjoin (gen E.y) {θ}) :
    artinGaloisDef_1578 E θ v = ((Algebra.trace (gen E.y) (IntermediateField.adjoin (gen E.y) {θ}) v : gen E.y) : E.K) := by
  simp [artinGaloisDef_1578, v.2]

theorem sum_eq_lem_1320 {g : ℕ} (a w : Fin g → E.K) (ha : ∀ k, a k ∈ gen E.y)
    (hw : ∀ k, w k ∈ IntermediateField.adjoin (gen E.y) {θ}) :
    artinGaloisDef_1578 E θ (∑ k, a k * w k) = ∑ k, a k * artinGaloisDef_1578 E θ (w k) := by
  have hmem : ∑ k, a k * w k = ((∑ k, (⟨a k, ha k⟩ : gen E.y) •
      (⟨w k, hw k⟩ : IntermediateField.adjoin (gen E.y) {θ}) : IntermediateField.adjoin (gen E.y) {θ}) : E.K) := by
    push_cast; rfl
  rw [hmem, artin_galois_eq_lem_4898, map_sum]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, smul_eq_mul]
  push_cast
  exact congrArg _ (artin_galois_eq_lem_4898 E θ ⟨w k, hw k⟩).symm

end Trace


section h_step_hyp_56768
variable (E : ArtinGaloisNs758) {G : ℕ → ℕ}

theorem sum_eq_lem_658 {θ : E.K} (hθ : IsIntegral (gen E.y) θ) (v : IntermediateField.adjoin (gen E.y) {θ}) :
    artinGaloisDef_1578 E θ v = ∑ j, (((IntermediateField.adjoin.powerBasis hθ).basis.repr
      (v * (IntermediateField.adjoin.powerBasis hθ).basis j) j : gen E.y) : E.K) := by
  classical
  rw [artin_galois_eq_lem_4898, Algebra.trace_eq_matrix_trace (IntermediateField.adjoin.powerBasis hθ).basis, Matrix.trace]
  push_cast
  simp only [Matrix.diag, Algebra.leftMulMatrix_eq_repr_mul]

theorem artin_galois_eq_lem_94 {θ : E.K} (hθ : IsIntegral (gen E.y) θ) (i : Fin (IntermediateField.adjoin.powerBasis hθ).dim) :
    (((IntermediateField.adjoin.powerBasis hθ).basis i : IntermediateField.adjoin (gen E.y) {θ}) : E.K) =
      θ ^ (i : ℕ) := by
  rw [(IntermediateField.adjoin.powerBasis hθ).basis_eq_pow]
  push_cast
  rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.AdjoinSimple.coe_gen]

theorem submodule_nat_deg_mem_of_mvpoly_poly_lem {θ : E.K} (hθ : IsIntegral (gen E.y) θ) (v : IntermediateField.adjoin (gen E.y) {θ}) :
    (v : E.K) ∈ Submodule.span (gen E.y)
      (Set.range fun i : Fin (IntermediateField.adjoin.powerBasis hθ).dim => θ ^ (i : ℕ)) := by
  rw [← (IntermediateField.adjoin.powerBasis hθ).basis.sum_repr v]
  push_cast
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [artin_galois_eq_lem_94]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem artin_galois_eq_of_sum_lem_38 {θ : E.K} (hθ : IsIntegral (gen E.y) θ) (v : IntermediateField.adjoin (gen E.y) {θ})
    (a : Fin (IntermediateField.adjoin.powerBasis hθ).dim → E.K) (ha : ∀ i, a i ∈ gen E.y)
    (core_arithmetic_eq_lem_15176 : (v : E.K) = ∑ i, a i * θ ^ (i : ℕ)) (j : Fin (IntermediateField.adjoin.powerBasis hθ).dim) :
    (((IntermediateField.adjoin.powerBasis hθ).basis.repr v j : gen E.y) : E.K) = a j := by
  have hv' : v = (IntermediateField.adjoin.powerBasis hθ).basis.equivFun.symm fun i => ⟨a i, ha i⟩ := by
    apply Subtype.ext
    rw [Module.Basis.equivFun_symm_apply, core_arithmetic_eq_lem_15176]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [artin_galois_eq_lem_94, Algebra.smul_def]
    rfl
  rw [← Module.Basis.equivFun_apply, hv', LinearEquiv.apply_symm_apply]

theorem artin_galois_prop_of_card_nat_deg_lem (hG : CoreArithmeticNs3170 G) (hS : ConvexMeasureNs2232 G) {θ : E.K} (hθ : IsIntegral (gen E.y) θ) {s : ℕ}
    (hs1 : 1 ≤ s) (hτ : Fintype.card E.τ ≤ s) (hθs : AlgOfSize s E.y θ)
    (IsPolyCoeffNatDegLePred6 : (minpoly (gen E.y) θ).natDegree ≤ s) {x : E.K} (hx : x ∈ IntermediateField.adjoin (gen E.y) {θ})
    (hxs : AlgOfSize s E.y x) : AlgOfSize (G^[5] s) E.y (artinGaloisDef_1578 E θ x) := by
  classical
  obtain ⟨⟨h_mem_hyp_2498, hR, -, -, -, hSp, -⟩, -⟩ := hS
  have hn : (IntermediateField.adjoin.powerBasis hθ).dim ≤ s := by
    rw [IntermediateField.adjoin.powerBasis_dim]; exact IsPolyCoeffNatDegLePred6
  have hsG : ∀ i j, i ≤ j → G^[i] s ≤ G^[j] s := fun i j hij => hG.core_arithmetic_le_lem_2330 hij le_rfl
  have deriv_coeff_nat_deg_le_lem_6 : ∀ j : ℕ, j ≤ s → AlgOfSize (G s) E.y (θ ^ j) := fun j hj => by
    have h := artin_galois_prop_of_mvpoly_poly_lem_342 hR E (w := fun _ : Unit => θ) (fun _ => hθs)
      (witt_subspace_prop_of_mvpoly_poly_lem_190 (mvpoly_poly_prop_lem_302 () j) hj)
    simpa using h
  have h_mem_hyp_4320 : ∀ i, AlgOfSize (G s) E.y (E.y i) := (h_mem_hyp_2498 E s θ θ hθs hθs).2.2.2.2.1
  have val_fld_2938 : s ≤ G s := (hG.core_arithmetic_le_lem_36 s).le
  have h_step_hyp_40776 : ∀ j : Fin (IntermediateField.adjoin.powerBasis hθ).dim, ∃ a : Fin (IntermediateField.adjoin.powerBasis hθ).dim → E.K, (∀ i, a i ∈ gen E.y ∧ AlgOfSize (G^[3] s) E.y (a i)) ∧
      x * θ ^ (j : ℕ) = ∑ i, a i * θ ^ (i : ℕ) := fun j => by
    have hxj : AlgOfSize (G^[2] s) E.y (x * θ ^ (j : ℕ)) :=
      (h_mem_hyp_2498 E (G s) x _ (artin_galois_prop_lem_3028 hxs val_fld_2938) (deriv_coeff_nat_deg_le_lem_6 j (j.2.le.trans hn))).2.1
    have hfy : E.ConvexMeasureNs1988 (G^[2] s) E.y := ⟨hτ.trans (hsG 0 2 (by norm_num)), hτ.trans (hsG 0 2 (by norm_num)),
      fun i => artin_galois_prop_lem_3028 (h_mem_hyp_4320 i) (hsG 1 2 (by norm_num))⟩
    have hfp : E.ConvexMeasureNs1988 (G^[2] s) (fun i : Fin (IntermediateField.adjoin.powerBasis hθ).dim => θ ^ (i : ℕ)) :=
      ⟨hτ.trans (hsG 0 2 (by norm_num)), by simpa using hn.trans (hsG 0 2 (by norm_num)),
        fun i => artin_galois_prop_lem_3028 (deriv_coeff_nat_deg_le_lem_6 i (i.2.le.trans hn)) (hsG 1 2 (by norm_num))⟩
    have hmem : x * θ ^ (j : ℕ) ∈ Submodule.span (gen E.y) (Set.range fun i : Fin (IntermediateField.adjoin.powerBasis hθ).dim => θ ^ (i : ℕ)) := by
      have := submodule_nat_deg_mem_of_mvpoly_poly_lem E hθ (⟨x, hx⟩ * (IntermediateField.adjoin.powerBasis hθ).basis j)
      rwa [MulMemClass.coe_mul, artin_galois_eq_lem_94] at this
    obtain ⟨a, ha, hxa⟩ := hSp E (G^[2] s) E.τ (Fin (IntermediateField.adjoin.powerBasis hθ).dim) E.y _ _ hfy hfp hxj hmem
    exact ⟨a, fun i => ⟨(ha i).1, by simpa [Function.iterate_succ_apply'] using (ha i).2⟩, hxa⟩
  choose a ha hxa using h_step_hyp_40776
  have matrix_linear_mem_lem_1702 : artinGaloisDef_1578 E θ x = ∑ j, a j j := by
    have h := sum_eq_lem_658 E hθ ⟨x, hx⟩
    simp only at h
    rw [h]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine artin_galois_eq_of_sum_lem_38 E hθ _ (a j) (fun i => (ha j i).1) ?_ j
    push_cast
    rw [artin_galois_eq_lem_94]
    exact hxa j
  rw [matrix_linear_mem_lem_1702]
  have h := card_sum_mem_lem_58 hR E (fun j : Fin (IntermediateField.adjoin.powerBasis hθ).dim => (ha j j).2) (hs1.trans (hG.core_arithmetic_le_lem_262 3 s))
  refine artin_galois_prop_lem_3028 h ?_
  rw [show G^[5] s = G (G^[4] s) from Function.iterate_succ_apply' G 4 s]
  refine hG.1 ?_
  rw [Fintype.card_fin]
  exact hG.log_le_lem_14 le_rfl (hn.trans (hG.core_arithmetic_le_lem_262 3 s))

end h_step_hyp_56768

end Arithmetic2.ArtinGaloisNs1256.Order
