module
public import Proofs.IntermediateField.IntermediateFieldMvpolyAlgHom10

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs2876.Order
open MvPolynomial aux_sym_5167.V.aux_sym_7037

section Ring
variable {K ι : Type} [Field K] [CharZero K] {y : ι → K}

theorem aeval_mem_of_mvpoly_lem_33 (a : MvPolynomial ι ℚ) : aeval y a ∈ subalgebraDef_35 y := by
  rw [subalgebraDef_35, Algebra.adjoin_range_eq_range_aeval]; exact ⟨a, rfl⟩

theorem aeval_lem_21 {r : K} (hr : r ∈ subalgebraDef_35 y) : ∃ a : MvPolynomial ι ℚ, aeval y a = r := by
  rw [subalgebraDef_35, Algebra.adjoin_range_eq_range_aeval] at hr; exact hr

theorem aeval_mem_of_mvpoly_lem_3 (a : MvPolynomial ι ℤ) : aeval y a ∈ subalgebraDef_35 y := by
  have h := aeval_map_algebraMap (R := ℤ) (A := ℚ) y a
  rw [← h]; exact aeval_mem_of_mvpoly_lem_33 _

theorem aux_mem_lem_795 {r : K} (hr : r ∈ subalgebraDef_35 y) : r ∈ gen y :=
  IntermediateField.algebra_adjoin_le_adjoin ℚ _ hr

variable {g : ℕ} {z : Fin g → K} {O : Subring K}

theorem mem_of_submodule_lem_18 (hO : (O : Set K) = Submodule.span (subalgebraDef_35 y) (Set.range z)) {r : K}
    (hr : r ∈ subalgebraDef_35 y) : r ∈ O := by
  have h1 : (1 : K) ∈ Submodule.span (subalgebraDef_35 y) (Set.range z) := by
    rw [← SetLike.mem_coe, ← hO]; exact O.one_mem
  have h2 := Submodule.smul_mem _ (⟨r, hr⟩ : subalgebraDef_35 y) h1
  rw [← SetLike.mem_coe, hO]
  simpa [Subalgebra.smul_def] using h2

theorem sum_iff_of_submodule_lem (hO : (O : Set K) = Submodule.span (subalgebraDef_35 y) (Set.range z)) {x : K} :
    x ∈ O ↔ ∃ a : Fin g → K, (∀ k, a k ∈ subalgebraDef_35 y) ∧ x = ∑ k, a k * z k := by
  rw [← SetLike.mem_coe, hO, SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨fun k => c k, fun k => (c k).2, by rw [← hc]; simp [Subalgebra.smul_def]⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨fun k => ⟨a k, ha k⟩, by simp [Subalgebra.smul_def]⟩

end Ring

section Trace
variable (E : AuxNs1828) (θ : E.K)

open Classical in
def intermediateFieldTraceDef (x : E.K) : E.K :=
  if h : x ∈ IntermediateField.adjoin (gen E.y) {θ} then
    ((Algebra.trace (gen E.y) (IntermediateField.adjoin (gen E.y) {θ}) ⟨x, h⟩ : gen E.y) : E.K)
  else 0

theorem intermediate_field_trace_eq_lem (v : IntermediateField.adjoin (gen E.y) {θ}) :
    intermediateFieldTraceDef E θ v = ((Algebra.trace (gen E.y) (IntermediateField.adjoin (gen E.y) {θ}) v : gen E.y) : E.K) := by
  simp [intermediateFieldTraceDef, v.2]

theorem sum_eq_of_intermediate_field_lem {g : ℕ} (a w : Fin g → E.K) (ha : ∀ k, a k ∈ gen E.y)
    (hw : ∀ k, w k ∈ IntermediateField.adjoin (gen E.y) {θ}) :
    intermediateFieldTraceDef E θ (∑ k, a k * w k) = ∑ k, a k * intermediateFieldTraceDef E θ (w k) := by
  have hmem : ∑ k, a k * w k = ((∑ k, (⟨a k, ha k⟩ : gen E.y) •
      (⟨w k, hw k⟩ : IntermediateField.adjoin (gen E.y) {θ}) : IntermediateField.adjoin (gen E.y) {θ}) : E.K) := by
    push_cast; rfl
  rw [hmem, intermediate_field_trace_eq_lem, map_sum]
  push_cast
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, smul_eq_mul]
  push_cast
  exact congrArg _ (intermediate_field_trace_eq_lem E θ ⟨w k, hw k⟩).symm

end Trace


section h_step_50257
variable (E : AuxNs1828) {G : ℕ → ℕ}

theorem intermediate_field_sum_eq_lem {θ : E.K} (hθ : IsIntegral (gen E.y) θ) (v : IntermediateField.adjoin (gen E.y) {θ}) :
    intermediateFieldTraceDef E θ v = ∑ j, (((IntermediateField.adjoin.powerBasis hθ).basis.repr
      (v * (IntermediateField.adjoin.powerBasis hθ).basis j) j : gen E.y) : E.K) := by
  classical
  rw [intermediate_field_trace_eq_lem, Algebra.trace_eq_matrix_trace (IntermediateField.adjoin.powerBasis hθ).basis, Matrix.trace]
  push_cast
  simp only [Matrix.diag, Algebra.leftMulMatrix_eq_repr_mul]

theorem intermediate_field_lem_2 {θ : E.K} (hθ : IsIntegral (gen E.y) θ) (i : Fin (IntermediateField.adjoin.powerBasis hθ).dim) :
    (((IntermediateField.adjoin.powerBasis hθ).basis i : IntermediateField.adjoin (gen E.y) {θ}) : E.K) =
      θ ^ (i : ℕ) := by
  rw [(IntermediateField.adjoin.powerBasis hθ).basis_eq_pow]
  push_cast
  rw [IntermediateField.adjoin.powerBasis_gen, IntermediateField.AdjoinSimple.coe_gen]

theorem submodule_mem_of_intermediate_field_lem {θ : E.K} (hθ : IsIntegral (gen E.y) θ) (v : IntermediateField.adjoin (gen E.y) {θ}) :
    (v : E.K) ∈ Submodule.span (gen E.y)
      (Set.range fun i : Fin (IntermediateField.adjoin.powerBasis hθ).dim => θ ^ (i : ℕ)) := by
  rw [← (IntermediateField.adjoin.powerBasis hθ).basis.sum_repr v]
  push_cast
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [intermediate_field_lem_2]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem intermediate_field_eq_of_sum_lem {θ : E.K} (hθ : IsIntegral (gen E.y) θ) (v : IntermediateField.adjoin (gen E.y) {θ})
    (a : Fin (IntermediateField.adjoin.powerBasis hθ).dim → E.K) (ha : ∀ i, a i ∈ gen E.y)
    (aux_sym_6589 : (v : E.K) = ∑ i, a i * θ ^ (i : ℕ)) (j : Fin (IntermediateField.adjoin.powerBasis hθ).dim) :
    (((IntermediateField.adjoin.powerBasis hθ).basis.repr v j : gen E.y) : E.K) = a j := by
  have hv' : v = (IntermediateField.adjoin.powerBasis hθ).basis.equivFun.symm fun i => ⟨a i, ha i⟩ := by
    apply Subtype.ext
    rw [Module.Basis.equivFun_symm_apply, aux_sym_6589]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intermediate_field_lem_2, Algebra.smul_def]
    rfl
  rw [← Module.Basis.equivFun_apply, hv', LinearEquiv.apply_symm_apply]

theorem of_intermediate_field_poly_lem_2 (hG : aux_sym_8606 G) (hS : AuxNs6858 G) {θ : E.K} (hθ : IsIntegral (gen E.y) θ) {s : ℕ}
    (hs1 : 1 ≤ s) (hτ : Fintype.card E.τ ≤ s) (hθs : aux_sym_9536 s E.y θ)
    (aux_sym_8921 : (minpoly (gen E.y) θ).natDegree ≤ s) {x : E.K} (hx : x ∈ IntermediateField.adjoin (gen E.y) {θ})
    (hxs : aux_sym_9536 s E.y x) : aux_sym_9536 (G^[5] s) E.y (intermediateFieldTraceDef E θ x) := by
  classical
  obtain ⟨⟨h_step_32240, hR, -, -, -, hSp, -⟩, -⟩ := hS
  have hn : (IntermediateField.adjoin.powerBasis hθ).dim ≤ s := by
    rw [IntermediateField.adjoin.powerBasis_dim]; exact aux_sym_8921
  have hsG : ∀ i j, i ≤ j → G^[i] s ≤ G^[j] s := fun i j hij => hG.aux_sym_3857 hij le_rfl
  have aux_sym_5406 : ∀ j : ℕ, j ≤ s → aux_sym_9536 (G s) E.y (θ ^ j) := fun j hj => by
    have h := aeval_of_mvpoly_lem_77 hR E (w := fun _ : Unit => θ) (fun _ => hθs)
      (aux_sym_6714 (mvpoly_lem_247 () j) hj)
    simpa using h
  have h_step_55440 : ∀ i, aux_sym_9536 (G s) E.y (E.y i) := (h_step_32240 E s θ θ hθs hθs).2.2.2.2.1
  have aux_sym_4939 : s ≤ G s := (hG.aux_sym_117 s).le
  have h_step_36023 : ∀ j : Fin (IntermediateField.adjoin.powerBasis hθ).dim, ∃ a : Fin (IntermediateField.adjoin.powerBasis hθ).dim → E.K, (∀ i, a i ∈ gen E.y ∧ aux_sym_9536 (G^[3] s) E.y (a i)) ∧
      x * θ ^ (j : ℕ) = ∑ i, a i * θ ^ (i : ℕ) := fun j => by
    have hxj : aux_sym_9536 (G^[2] s) E.y (x * θ ^ (j : ℕ)) :=
      (h_step_32240 E (G s) x _ (aux_sym_10705 hxs aux_sym_4939) (aux_sym_5406 j (j.2.le.trans hn))).2.1
    have hfy : E.AuxStruct302 (G^[2] s) E.y := ⟨hτ.trans (hsG 0 2 (by norm_num)), hτ.trans (hsG 0 2 (by norm_num)),
      fun i => aux_sym_10705 (h_step_55440 i) (hsG 1 2 (by norm_num))⟩
    have hfp : E.AuxStruct302 (G^[2] s) (fun i : Fin (IntermediateField.adjoin.powerBasis hθ).dim => θ ^ (i : ℕ)) :=
      ⟨hτ.trans (hsG 0 2 (by norm_num)), by simpa using hn.trans (hsG 0 2 (by norm_num)),
        fun i => aux_sym_10705 (aux_sym_5406 i (i.2.le.trans hn)) (hsG 1 2 (by norm_num))⟩
    have hmem : x * θ ^ (j : ℕ) ∈ Submodule.span (gen E.y) (Set.range fun i : Fin (IntermediateField.adjoin.powerBasis hθ).dim => θ ^ (i : ℕ)) := by
      have := submodule_mem_of_intermediate_field_lem E hθ (⟨x, hx⟩ * (IntermediateField.adjoin.powerBasis hθ).basis j)
      rwa [MulMemClass.coe_mul, intermediate_field_lem_2] at this
    obtain ⟨a, ha, hxa⟩ := hSp E (G^[2] s) E.τ (Fin (IntermediateField.adjoin.powerBasis hθ).dim) E.y _ _ hfy hfp hxj hmem
    exact ⟨a, fun i => ⟨(ha i).1, by simpa [Function.iterate_succ_apply'] using (ha i).2⟩, hxa⟩
  choose a ha hxa using h_step_36023
  have aux_sym_6778 : intermediateFieldTraceDef E θ x = ∑ j, a j j := by
    have h := intermediate_field_sum_eq_lem E hθ ⟨x, hx⟩
    simp only at h
    rw [h]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine intermediate_field_eq_of_sum_lem E hθ _ (a j) (fun i => (ha j i).1) ?_ j
    push_cast
    rw [intermediate_field_lem_2]
    exact hxa j
  rw [aux_sym_6778]
  have h := sum_lem_166 hR E (fun j : Fin (IntermediateField.adjoin.powerBasis hθ).dim => (ha j j).2) (hs1.trans (hG.aux_sym_582 3 s))
  refine aux_sym_10705 h ?_
  rw [show G^[5] s = G (G^[4] s) from Function.iterate_succ_apply' G 4 s]
  refine hG.1 ?_
  rw [Fintype.card_fin]
  exact hG.aux_sym_266 le_rfl (hn.trans (hG.aux_sym_582 3 s))

end h_step_50257

end aux_sym_5167.AuxNs2876.Order
