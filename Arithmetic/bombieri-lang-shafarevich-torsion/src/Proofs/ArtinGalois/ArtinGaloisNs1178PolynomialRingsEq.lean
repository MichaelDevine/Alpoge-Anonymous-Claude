module
public import Proofs.WittSubspace.ArtinGaloisNs1178MvpolyPolyWeighted
public import Proofs.WittSubspace.AbelianHeightsCardSuppLe
public import Proofs.WittSubspace.PolynomialRingsNs1904WittSubspace504
public import Proofs.AbelianHeights.LogHeightDiscr
public import Proofs.WittSubspace.PolynomialRingsNs260WittSubspaceInf
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836.ArtinGaloisNs1178
open MvPolynomial Arithmetic2.V.EffectiveForm NumberField Height Module Matrix

theorem polynomial_rings_eq_of_mvpoly_poly_lem_142 {σ A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (z : σ → A)
    (P : MvPolynomial σ ℤ) : φ (aeval z P) = aeval (φ ∘ z) P := by
  change φ (eval₂ (algebraMap ℤ A) z P) = eval₂ (algebraMap ℤ B) (φ ∘ z) P
  rw [eval₂_comp_left, Subsingleton.elim (φ.comp (algebraMap ℤ A)) (algebraMap ℤ B)]

theorem finrank_prod_le_of_poly_nat_deg_lem {K E ι : Type*} [Field K] [Field E] [Algebra K E] (v : ι → E) (d : ι → ℕ)
    (h : ∀ j, ∃ p : Polynomial K, p.Monic ∧ p.natDegree ≤ d j ∧ Polynomial.aeval (v j) p = 0)
    (s : Finset ι) : finrank K (IntermediateField.adjoin K (v '' s)) ≤ ∏ j ∈ s, d j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty, Set.image_empty, IntermediateField.adjoin_empty,
      IntermediateField.finrank_bot, Finset.prod_empty]
  | insert j s hj ih =>
    rw [Finset.coe_insert, Set.image_insert_eq, Set.insert_eq, IntermediateField.adjoin_union,
      Finset.prod_insert hj]
    refine (IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul ?_ ih)
    obtain ⟨p, hp, hpd, hpx⟩ := h j
    rw [IntermediateField.adjoin.finrank ⟨p, hp, by rwa [Polynomial.aeval_def] at hpx⟩]
    exact (Polynomial.natDegree_le_natDegree (minpoly.min K (v j) hp hpx)).trans hpd

theorem matrix_eq_lem_1128 {g M : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (E₀ : Fin g → CoreArithmeticNs3768 g M)
    (h : matrixDetMatrixDef_14 M τ E₀ ≠ 0) (t : ℂ) (ht : t ≠ 0) : ∃ Λ : Matrix (Fin g) (Fin g) ℂ, ∀ e,
      (fun j => matrixDef_900 {j} M τ 0 e) =
        (fun j => t * matrixDetMatrixDef_14 M τ (Function.update E₀ j e)) ᵥ* Λ := by
  classical
  set A : Matrix (Fin g) (Fin g) ℂ := Matrix.of fun i j => matrixDef_900 {j} M τ 0 (E₀ i) with hA
  have diff_det_eq_of_matrix_lem_6 : A.det ≠ 0 := h
  refine ⟨(t * A.det)⁻¹ • A, fun e => ?_⟩
  set u : Fin g → ℂ := fun j => matrixDef_900 {j} M τ 0 e with hu
  have artin_galois_le_lem_3434 : ∀ j, matrixDetMatrixDef_14 M τ (Function.update E₀ j e) = (A.updateRow j u).det := by
    intro j
    unfold matrixDetMatrixDef_14
    congr 1
    ext a b
    by_cases hab : a = j
    · subst hab; simp [A, u]
    · simp [A, u, Function.update_of_ne hab, Matrix.updateRow_ne hab]
  have hc : (fun j => t * matrixDetMatrixDef_14 M τ (Function.update E₀ j e)) = t • Aᵀ.cramer u := by
    funext j
    rw [artin_galois_le_lem_3434, Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply, Matrix.updateCol_transpose,
      Matrix.det_transpose]
  rw [hc, Matrix.vecMul_smul, Matrix.smul_vecMul, ← Matrix.mulVec_transpose, Matrix.mulVec_cramer,
    Matrix.det_transpose, smul_smul, smul_smul]
  have : (t * A.det)⁻¹ * (t * A.det) = 1 := inv_mul_cancel₀ (mul_ne_zero ht diff_det_eq_of_matrix_lem_6)
  rw [mul_assoc, this, one_smul]

theorem artin_galois_prop_lem_1798 {E F : Type} [Fintype E] [Field F] [NumberField F] {g : ℕ} {H : E → Fin g → F} {D : ℕ}
    {A A' : ℝ} (h : IsMvpolyPolySumNeZeroPred H D A') (hA : A ≤ A') : IsMvpolyPolySumNeZeroPred H D A :=
  fun Ψ hΨ hD => hA.trans (h Ψ hΨ hD)

theorem linear_recurrence_prop_lem_166 {𝒞 : Cone} {N N' : ℕ} (h : 𝒞.AbelianHeightsNs38 N) (hN : N ≤ N') : 𝒞.AbelianHeightsNs38 N' := by
  obtain ⟨complex_analytic_eq_lem_98, q, h_mem_hyp_2074, hcard, h_ideal_mem_hyp_38, hq, hθ, hη, hΦ, hA, hwt, hk, hW, hΔ, h_mem_hyp_2504⟩ := h
  have hN' : ((N : ℤ)) ≤ N' := by exact_mod_cast hN
  exact ⟨complex_analytic_eq_lem_98, q, h_mem_hyp_2074, hcard.trans hN, fun G hG => ⟨(h_ideal_mem_hyp_38 G hG).1.trans hN, fun a => ((h_ideal_mem_hyp_38 G hG).2 a).trans hN'⟩,
    fun y => ⟨(hq y).1, (hq y).2.1, (hq y).2.2.1.trans hN, fun k => ⟨((hq y).2.2.2 k).1.trans hN,
      fun a => (((hq y).2.2.2 k).2 a).trans hN'⟩⟩, hθ.trans hN, hη.trans hN, hΦ.trans hN, hA.trans hN,
    fun y => (hwt y).trans hN, hk.trans hN, fun f => ⟨(hW f).1.trans hN, fun a => ((hW f).2 a).trans hN'⟩,
    fun α => ⟨(hΔ α).1.trans hN, fun a => ((hΔ α).2 a).trans hN'⟩,
    fun α i => ⟨(h_mem_hyp_2504 α i).1.trans hN, fun a => ((h_mem_hyp_2504 α i).2 a).trans hN'⟩⟩

theorem artin_galois_le_lem_2796 {G G' : ℕ → ℕ} (hG : Lift G G') (s n d : ℕ) (hd : 1 ≤ d) :
    G (s + n) ≤ G' (s + n + d) ∧ (s + 1) ^ s * d ≤ G' (s + n + d) ∧
      coreArithmeticDef_1812 (2 ^ (s + (s + 2) ^ 2) + (s + 1) ^ s * d) * d ≤ G' (s + n + d) := by
  set b := s + n + d
  have h := hG.1
  have U : ∀ {x i j : ℕ}, x ≤ G^[i] b → i ≤ j → x ≤ G^[j] b := fun hx hij => h.up hx hij
  have hb : ∀ i, b ≤ G^[i] b := fun i => h.core_arithmetic_le_lem_262 i b
  have h1 : ∀ i, 1 ≤ G^[i] b := fun i => (by omega : 1 ≤ b).trans (hb i)
  have h2 : ∀ i, 2 ≤ G^[i + 1] b := fun i => (by omega : 2 ≤ b + (i + 1)).trans (h.artin_galois_le_lem_3310 (i + 1) b)
  have hs : ∀ i, s ≤ G^[i] b := fun i => (by omega : s ≤ b).trans (hb i)
  have hs1 : ∀ i, s + 1 ≤ G^[i] b := fun i => (by omega : s + 1 ≤ b).trans (hb i)
  have hd' : ∀ i, d ≤ G^[i] b := fun i => (by omega : d ≤ b).trans (hb i)
  have det_eq_lem_132 : s + 2 ≤ G^[1] b := (by omega : s + 2 ≤ b + 1).trans (h.artin_galois_le_lem_3310 1 b)
  refine ⟨?_, ?_, ?_⟩
  · exact hG.le (i := 1) (by simpa using h.1 (by omega : s + n ≤ b)) (by norm_num)
  · exact hG.le (i := 2) (h.tensor_liouville_le_lem_8 (h.artin_galois_le_of_nat_deg_lem (hs1 0) (hs 0)) (U (hd' 0) (by norm_num))) (by norm_num)
  · set X := 2 ^ (s + (s + 2) ^ 2) + (s + 1) ^ s * d
    have hsq : (s + 2) ^ 2 ≤ G^[2] b := h.artin_galois_le_of_nat_deg_lem det_eq_lem_132 (h2 0)
    have hX : X ≤ G^[5] b := h.log_le_lem_14 (h.core_arithmetic_le_lem_770 (h.log_le_lem_14 (hs 2) hsq))
      (U (h.tensor_liouville_le_lem_8 (h.artin_galois_le_of_nat_deg_lem (hs1 0) (hs 0)) (U (hd' 0) (by norm_num))) (by norm_num))
    have hX1 : X + 1 ≤ G^[6] b := h.log_le_lem_14 hX (h1 5)
    have h_le_hyp_15196 : (X + 1) ^ X ≤ G^[7] b := h.artin_galois_le_of_nat_deg_lem hX1 (U hX (by norm_num))
    have hX2 : X ^ 2 ≤ G^[6] b := h.artin_galois_le_of_nat_deg_lem hX (U (h2 3) (by norm_num))
    have hgen : coreArithmeticDef_1246 X ≤ G^[9] b :=
      h.log_le_lem_14 (h1 8) (h.tensor_liouville_le_lem_8 (U hX2 (by norm_num)) h_le_hyp_15196 |>.trans (h.core_arithmetic_le_lem_2330 (by norm_num) le_rfl))
    have h_le_hyp_8760 : X ^ 3 ≤ G^[6] b := h.artin_galois_le_of_nat_deg_lem hX (U (h.log_le_lem_14 (h1 2) (h2 1)) (by norm_num))
    have hprim : coreArithmeticDef_1024 X ≤ G^[11] b :=
      h.log_le_lem_14 (h1 10) (h.tensor_liouville_le_lem_8 (U h_le_hyp_8760 (by norm_num)) (U hgen (by norm_num)))
    have h_le_hyp_12764 : X ^ 2 + 1 ≤ G^[7] b := h.log_le_lem_14 hX2 (h1 6)
    have h_step_hyp_30444 : X * (X ^ 2 + 1) ≤ G^[8] b := h.tensor_liouville_le_lem_8 (U hX (by norm_num)) h_le_hyp_12764
    have core_arithmetic_prop_lem_2620 : 1 + coreArithmeticDef_1024 X + X * (X ^ 2 + 1) ≤ G^[13] b :=
      h.log_le_lem_14 (h.log_le_lem_14 (h1 11) hprim) (U h_step_hyp_30444 (by norm_num))
    have h_le_hyp_910 : 2 * X ^ 2 ≤ G^[7] b := h.tensor_liouville_le_lem_8 (U (h2 0) (by norm_num)) hX2
    have hcd : coreArithmeticDef_1812 X ≤ G^[14] b := h.tensor_liouville_le_lem_8 (U h_le_hyp_910 (by norm_num)) core_arithmetic_prop_lem_2620
    exact hG.le (i := 15) (h.tensor_liouville_le_lem_8 hcd (hd' 14)) (by norm_num)

theorem core_arithmetic_le_lem_908 {g s : ℕ} (h : g ≤ s) : abelianHeightsDef_282 g ≤ (s + 2) ^ 2 := by
  unfold abelianHeightsDef_282
  have h1 : g * (g + 1) / 2 ≤ g * (g + 1) := Nat.div_le_self _ _
  have h2 : g * (g + 1) ≤ s * (s + 1) := Nat.mul_le_mul h (by omega)
  nlinarith

theorem artin_galois_eq_of_mvpoly_poly_lem_160 {σ τ A : Type*} [CommRing A] (x : τ → A) (F : σ → MvPolynomial τ ℤ)
    (P : MvPolynomial σ ℤ) : aeval x (aeval F P) = aeval (fun o => aeval x (F o)) P :=
  MvPolynomial.aeval_bind₁ x F P

theorem matrix_linear_ne_zero_lem_440 {M : ℕ} (hM : 0 < M) : matrixLinearDef_1310 M ^ (8 * M ^ 2) = 1 := by
  unfold matrixLinearDef_1310
  rw [← Complex.exp_nat_mul]
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have h : ((8 * M ^ 2 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / (8 * M ^ 2)) = 2 * Real.pi * Complex.I := by
    push_cast
    field_simp
  rw [h, Complex.exp_two_pi_mul_I]

end Arithmetic2.AbelianHeights.MatrixLinearNs2836.ArtinGaloisNs1178
