import Proofs.MvPolynomial.MvpolyRingHomAlgHomEq36

noncomputable section

namespace aux_sym_5167.AuxNs5782.AuxNs2384

open MvPolynomial V.aux_sym_956 V.aux_sym_7037 Module aux_sym_4157

theorem poly_ne_zero_lem_22 (hL : mvpolyCoeffMultisetDef) {K : Type} [CommRing K] (Q : AuxNs44) (a : K) (y : ℕ → K)
    (h1 : (Q.aux_decl_81 0).val (aux_decl_83 a y) ≠ 0) : Q.val (aux_decl_83 Polynomial.X fun i => Polynomial.C (y i)) ≠ 0 := by
  intro hq
  let w : ℕ → Polynomial K := aux_decl_83 Polynomial.X fun i => Polynomial.C (y i)
  change Q.val w = 0 at hq
  have hw : ((Polynomial.aeval a : Polynomial K →ₐ[K] K) : Polynomial K →+* K) ∘ w = aux_decl_83 a y := by
    funext i
    cases i <;> simp [w]
  have hd := sum_eq_of_derivation_finset_lem_14 hL (Polynomial.derivative' (R := K)) w {0} ?_ Q
  · rw [hq, map_zero, Finset.sum_singleton] at hd
    have h2 : (Q.aux_decl_81 0).val w = 0 := by simpa [w] using hd.symm
    have h3 := aux_eq_lem_13763 ((Polynomial.aeval a : Polynomial K →ₐ[K] K) : Polynomial K →+* K) w (Q.aux_decl_81 0)
    rw [h2, hw, map_zero] at h3
    exact h1 h3.symm
  · intro i hi
    cases i with
    | zero => simp at hi
    | succ i => simp [w]

theorem aux_lem_13811 (P : Pair) (b : Fin (P.M + 1)) (q : PrimeSpectrum (P.aux_sym_7565 b)) {y : P.K}
    (h : y ∈ P.aux_sym_7565 b) : P.AuxNs2595 b q y :=
  ⟨1, (Ideal.ne_top_iff_one _).1 q.isPrime.ne_top, by simpa using h⟩

variable {c : AuxNs5881} {N : ℕ} {T : List ℕ} {η : ℕ → ℂ} (aux_sym_6589 : c.AuxNs91 N T η) (hT : ∀ i ∈ T, i < N)

include aux_sym_6589 in
theorem aux_sym_8592 : c.2.1.length - 1 + 1 = c.2.1.length := by
  have := aux_sym_8964 aux_sym_6589
  omega

abbrev aux_sym_352 (δ : Basis (Fin T.length) (aux_sym_4696 c N T η) (Derivation ℚ (aux_sym_4696 c N T η) (aux_sym_4696 c N T η))) : Pair where
  K := aux_sym_4696 c N T η
  M := c.2.1.length - 1
  x j := aux_sym_1184 c N T η j
  x_zero := by
    show aux_sym_1184 c N T η ((0 : Fin _) : ℕ) = 1
    rw [Fin.val_zero]
    exact Subtype.ext aux_sym_6589.2.1
  x_ne b h := (aux_sym_6589.2.2.2.1 b (by have := b.2; have := aux_sym_8964 aux_sym_6589; omega)).1 (congrArg Subtype.val h)
  intermediate_field_fld_3 := intermediate_field_eq_lem_26 c N T η (aux_sym_8592 aux_sym_6589)
  n := T.length
  aux_sym_1508 := δ
  r := 1
  g _ := 1
  deg _ := 0
  homogeneous _ := isHomogeneous_one _ _
  proper := ⟨0, by simp⟩

variable (δ : Basis (Fin T.length) (aux_sym_4696 c N T η) (Derivation ℚ (aux_sym_4696 c N T η) (aux_sym_4696 c N T η)))
  (hδ : ∀ l a, δ l (aux_sym_10772 aux_sym_6589 hT a) = if l = a then 1 else 0)

theorem aux_mem_lem_2214 (b : Fin ((aux_sym_352 aux_sym_6589 δ).M + 1)) (j : ℕ) :
    aux_sym_1184 c N T η j / aux_sym_1184 c N T η b ∈ (aux_sym_352 aux_sym_6589 δ).aux_sym_7565 b := by
  by_cases h : j < (aux_sym_352 aux_sym_6589 δ).M + 1
  · exact Algebra.subset_adjoin ⟨⟨j, h⟩, rfl⟩
  · rw [aux_eq_zero_lem_1085 c N T η (by have := aux_sym_8964 aux_sym_6589; have h2 : ¬ j < c.2.1.length - 1 + 1 := h; omega), zero_div]
    exact zero_mem _

include hδ in
theorem aux_lem_30508 (hL : mvpolyCoeffMultisetDef) (h_step_51169 : matrixDetSumDef_7) {i : ℕ} (hi : i < T.length + 1) :
    (aux_sym_352 aux_sym_6589 δ).prodDef_20 c.2.2.2.1 0 (auxDef_11454 c N T η i) := by
  apply h_step_51169
  intro b q
  have hb : (b : ℕ) < c.2.1.length := by
    have h2 : (b : ℕ) < c.2.1.length - 1 + 1 := b.2
    have := aux_sym_8964 aux_sym_6589
    omega
  refine ⟨_, fun a => ((((c.2.2.2.2.2.2.getD i []).getD b (0, [])).1 : ℕ) + 1 : aux_sym_4696 c N T η)⁻¹ *
      (((c.2.2.2.2.2.2.getD i []).getD b (0, [])).2[a]).1.val (fun j => aux_sym_1184 c N T η j / aux_sym_1184 c N T η b),
    fun a k l => aux_sym_1184 c N T η (((((c.2.2.2.2.2.2.getD i []).getD b (0, [])).2[a]).2.getD k []).getD l 0) /
      aux_sym_1184 c N T η b, fun a => aux_lem_13811 _ _ _ ?_, fun a k l => aux_lem_13811 _ _ _ ?_,
    matrix_det_eq_lem_58 aux_sym_6589 hT δ hδ hL hi hb⟩
  · refine mul_mem ?_ (aux_mem_lem_1421 _ _ (fun j => aux_mem_lem_2214 aux_sym_6589 δ b j) _)
    have e : ((((c.2.2.2.2.2.2.getD i []).getD b (0, [])).1 : ℕ) + 1 : aux_sym_4696 c N T η)⁻¹ =
        algebraMap ℚ (aux_sym_4696 c N T η) ((((c.2.2.2.2.2.2.getD i []).getD b (0, [])).1 : ℚ) + 1)⁻¹ := by
      simp
    rw [e]
    exact Subalgebra.algebraMap_mem _ _
  · exact aux_mem_lem_2214 aux_sym_6589 δ b _

end aux_sym_5167.AuxNs5782.AuxNs2384

