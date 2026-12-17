module
public import Proofs.NumberField.NumberFieldMvpolyMatrix12
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceLe4
public import Proofs.MvPolynomial.MvpolyPolyMatrix17
public import Proofs.NumberField.NumberFieldMatrixFinrank16
public import Proofs.NumberField.NumberFieldPlaceFinrankEq3
public import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs2675
open MvPolynomial aux_sym_5167.V.aux_sym_7037 NumberField Height Module Matrix

theorem aeval_of_mvpoly_lem_11 {σ A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (z : σ → A)
    (P : MvPolynomial σ ℤ) : φ (aeval z P) = aeval (φ ∘ z) P := by
  change φ (eval₂ (algebraMap ℤ A) z P) = eval₂ (algebraMap ℤ B) (φ ∘ z) P
  rw [eval₂_comp_left, Subsingleton.elim (φ.comp (algebraMap ℤ A)) (algebraMap ℤ B)]

theorem intermediate_field_finrank_le_of_poly_lem_4 {K E ι : Type*} [Field K] [Field E] [Algebra K E] (v : ι → E) (d : ι → ℕ)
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

theorem matrix_complex_exists_lem_3 {g M : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (E₀ : Fin g → aux_sym_10374 g M)
    (h : matrixDetComplexDef_47 M τ E₀ ≠ 0) (t : ℂ) (ht : t ≠ 0) : ∃ Λ : Matrix (Fin g) (Fin g) ℂ, ∀ e,
      (fun j => matrixComplexMultisetDef_6 {j} M τ 0 e) =
        (fun j => t * matrixDetComplexDef_47 M τ (Function.update E₀ j e)) ᵥ* Λ := by
  classical
  set A : Matrix (Fin g) (Fin g) ℂ := Matrix.of fun i j => matrixComplexMultisetDef_6 {j} M τ 0 (E₀ i) with hA
  have aux_sym_6395 : A.det ≠ 0 := h
  refine ⟨(t * A.det)⁻¹ • A, fun e => ?_⟩
  set u : Fin g → ℂ := fun j => matrixComplexMultisetDef_6 {j} M τ 0 e with hu
  have aux_sym_10077 : ∀ j, matrixDetComplexDef_47 M τ (Function.update E₀ j e) = (A.updateRow j u).det := by
    intro j
    unfold matrixDetComplexDef_47
    congr 1
    ext a b
    by_cases hab : a = j
    · subst hab; simp [A, u]
    · simp [A, u, Function.update_of_ne hab, Matrix.updateRow_ne hab]
  have hc : (fun j => t * matrixDetComplexDef_47 M τ (Function.update E₀ j e)) = t • Aᵀ.cramer u := by
    funext j
    rw [aux_sym_10077, Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply, Matrix.updateCol_transpose,
      Matrix.det_transpose]
  rw [hc, Matrix.vecMul_smul, Matrix.smul_vecMul, ← Matrix.mulVec_transpose, Matrix.mulVec_cramer,
    Matrix.det_transpose, smul_smul, smul_smul]
  have : (t * A.det)⁻¹ * (t * A.det) = 1 := inv_mul_cancel₀ (mul_ne_zero ht aux_sym_6395)
  rw [mul_assoc, this, one_smul]

theorem of_number_field_lem_51 {E F : Type} [Fintype E] [Field F] [NumberField F] {g : ℕ} {H : E → Fin g → F} {D : ℕ}
    {A A' : ℝ} (h : aux_sym_368 H D A') (hA : A ≤ A') : aux_sym_368 H D A :=
  fun Ψ hΨ hD => hA.trans (h Ψ hΨ hD)

theorem aux_lem_29778 {𝒞 : Cone} {N N' : ℕ} (h : 𝒞.AuxNs597 N) (hN : N ≤ N') : 𝒞.AuxNs597 N' := by
  obtain ⟨aux_sym_1281, q, h_step_26873, hcard, h_step_27057, hq, hθ, hη, hΦ, hA, hwt, hk, hW, hΔ, h_step_32307⟩ := h
  have hN' : ((N : ℤ)) ≤ N' := by exact_mod_cast hN
  exact ⟨aux_sym_1281, q, h_step_26873, hcard.trans hN, fun G hG => ⟨(h_step_27057 G hG).1.trans hN, fun a => ((h_step_27057 G hG).2 a).trans hN'⟩,
    fun y => ⟨(hq y).1, (hq y).2.1, (hq y).2.2.1.trans hN, fun k => ⟨((hq y).2.2.2 k).1.trans hN,
      fun a => (((hq y).2.2.2 k).2 a).trans hN'⟩⟩, hθ.trans hN, hη.trans hN, hΦ.trans hN, hA.trans hN,
    fun y => (hwt y).trans hN, hk.trans hN, fun f => ⟨(hW f).1.trans hN, fun a => ((hW f).2 a).trans hN'⟩,
    fun α => ⟨(hΔ α).1.trans hN, fun a => ((hΔ α).2 a).trans hN'⟩,
    fun α i => ⟨(h_step_32307 α i).1.trans hN, fun a => ((h_step_32307 α i).2 a).trans hN'⟩⟩

theorem aux_le_lem_7862 {G G' : ℕ → ℕ} (hG : Lift G G') (s n d : ℕ) (hd : 1 ≤ d) :
    G (s + n) ≤ G' (s + n + d) ∧ (s + 1) ^ s * d ≤ G' (s + n + d) ∧
      auxDef_8642 (2 ^ (s + (s + 2) ^ 2) + (s + 1) ^ s * d) * d ≤ G' (s + n + d) := by
  set b := s + n + d
  have h := hG.1
  have U : ∀ {x i j : ℕ}, x ≤ G^[i] b → i ≤ j → x ≤ G^[j] b := fun hx hij => h.up hx hij
  have hb : ∀ i, b ≤ G^[i] b := fun i => h.aux_sym_582 i b
  have h1 : ∀ i, 1 ≤ G^[i] b := fun i => (by omega : 1 ≤ b).trans (hb i)
  have h2 : ∀ i, 2 ≤ G^[i + 1] b := fun i => (by omega : 2 ≤ b + (i + 1)).trans (h.aux_le_lem_9459 (i + 1) b)
  have hs : ∀ i, s ≤ G^[i] b := fun i => (by omega : s ≤ b).trans (hb i)
  have hs1 : ∀ i, s + 1 ≤ G^[i] b := fun i => (by omega : s + 1 ≤ b).trans (hb i)
  have hd' : ∀ i, d ≤ G^[i] b := fun i => (by omega : d ≤ b).trans (hb i)
  have aux_sym_4074 : s + 2 ≤ G^[1] b := (by omega : s + 2 ≤ b + 1).trans (h.aux_le_lem_9459 1 b)
  refine ⟨?_, ?_, ?_⟩
  · exact hG.le (i := 1) (by simpa using h.1 (by omega : s + n ≤ b)) (by norm_num)
  · exact hG.le (i := 2) (h.aux_sym_351 (h.aux_sym_32 (hs1 0) (hs 0)) (U (hd' 0) (by norm_num))) (by norm_num)
  · set X := 2 ^ (s + (s + 2) ^ 2) + (s + 1) ^ s * d
    have hsq : (s + 2) ^ 2 ≤ G^[2] b := h.aux_sym_32 aux_sym_4074 (h2 0)
    have hX : X ≤ G^[5] b := h.aux_sym_266 (h.aux_sym_1341 (h.aux_sym_266 (hs 2) hsq))
      (U (h.aux_sym_351 (h.aux_sym_32 (hs1 0) (hs 0)) (U (hd' 0) (by norm_num))) (by norm_num))
    have hX1 : X + 1 ≤ G^[6] b := h.aux_sym_266 hX (h1 5)
    have h_step_55233 : (X + 1) ^ X ≤ G^[7] b := h.aux_sym_32 hX1 (U hX (by norm_num))
    have hX2 : X ^ 2 ≤ G^[6] b := h.aux_sym_32 hX (U (h2 3) (by norm_num))
    have hgen : auxDef_5976 X ≤ G^[9] b :=
      h.aux_sym_266 (h1 8) (h.aux_sym_351 (U hX2 (by norm_num)) h_step_55233 |>.trans (h.aux_sym_3857 (by norm_num) le_rfl))
    have h_step_31342 : X ^ 3 ≤ G^[6] b := h.aux_sym_32 hX (U (h.aux_sym_266 (h1 2) (h2 1)) (by norm_num))
    have hprim : auxDef_4793 X ≤ G^[11] b :=
      h.aux_sym_266 (h1 10) (h.aux_sym_351 (U h_step_31342 (by norm_num)) (U hgen (by norm_num)))
    have h_step_45862 : X ^ 2 + 1 ≤ G^[7] b := h.aux_sym_266 hX2 (h1 6)
    have h_step_26865 : X * (X ^ 2 + 1) ≤ G^[8] b := h.aux_sym_351 (U hX (by norm_num)) h_step_45862
    have aux_sym_7472 : 1 + auxDef_4793 X + X * (X ^ 2 + 1) ≤ G^[13] b :=
      h.aux_sym_266 (h.aux_sym_266 (h1 11) hprim) (U h_step_26865 (by norm_num))
    have h_step_3210 : 2 * X ^ 2 ≤ G^[7] b := h.aux_sym_351 (U (h2 0) (by norm_num)) hX2
    have hcd : auxDef_8642 X ≤ G^[14] b := h.aux_sym_351 (U h_step_3210 (by norm_num)) aux_sym_7472
    exact hG.le (i := 15) (h.aux_sym_351 hcd (hd' 14)) (by norm_num)

theorem aux_le_lem_1271 {g s : ℕ} (h : g ≤ s) : auxDef_4242 g ≤ (s + 2) ^ 2 := by
  unfold auxDef_4242
  have h1 : g * (g + 1) / 2 ≤ g * (g + 1) := Nat.div_le_self _ _
  have h2 : g * (g + 1) ≤ s * (s + 1) := Nat.mul_le_mul h (by omega)
  nlinarith

theorem aeval_eq_of_mvpoly_lem_95 {σ τ A : Type*} [CommRing A] (x : τ → A) (F : σ → MvPolynomial τ ℤ)
    (P : MvPolynomial σ ℤ) : aeval x (aeval F P) = aeval (fun o => aeval x (F o)) P :=
  MvPolynomial.aeval_bind₁ x F P

theorem aux_eq_lem_8380 {M : ℕ} (hM : 0 < M) : auxDef_11426 M ^ (8 * M ^ 2) = 1 := by
  unfold auxDef_11426
  rw [← Complex.exp_nat_mul]
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have h : ((8 * M ^ 2 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / (8 * M ^ 2)) = 2 * Real.pi * Complex.I := by
    push_cast
    field_simp
  rw [h, Complex.exp_two_pi_mul_I]

end aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs2675
