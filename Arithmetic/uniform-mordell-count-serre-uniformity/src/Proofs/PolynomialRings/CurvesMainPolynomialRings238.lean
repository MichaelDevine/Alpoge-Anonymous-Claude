module
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs538CombinatoricsGraphNs1102

@[expose] public section

noncomputable section
namespace Corollaries.Curves
open NumberField Module Polynomial Arithmetic2.V Arithmetic2.V.EffectiveForm AbcStatement Finset Corollaries.Curves.CombinatoricsGraphNs538

section ConvexMeasureNs2232
variable {G : ℕ → ℕ}

private def polynomialRingsDef_238 (g : ℕ) : ℕ := 3 * (g.factorial * (g * (g + 3) + 3) + 1)

private def polynomialRingsDef_516 (g : ℕ) : ℕ := g * (g + 5) + 4

private def matrixLinearDef_94 (g : ℕ) : ℕ := (g + 1) ^ 2 * (polynomialRingsDef_238 g + 6)

private def polynomialRingsDef_1080 (g D : ℕ) : ℕ :=
  2 * ((2 * D).factorial + 1) + (matrixLinearDef_94 g * polynomialRingsDef_516 g) ^ (4 ^ (2 * D))

private def IsPolynomialRingsLePred134 (g D : ℕ) : ℕ :=
  D.factorial * (2 * (((g + 1) ^ (2 * D) + 1) * (polynomialRingsDef_1080 g D + 3)) ^ D + 1) + 1

private lemma submodule_le_of_witt_mvpoly_lem (g X : ℕ) (hX : matrixLinearDef_94 g ≤ X) (h1 : 1 ≤ X) :
    (g + 1) * ((g + 1) * (polynomialRingsDef_238 g + 2 * X ^ 3 + 1) + 1 + 1) + 1 ≤ X ^ 4 := by
  have hY : 1 ≤ X ^ 3 := Nat.one_le_pow _ _ h1
  unfold matrixLinearDef_94 at hX
  generalize hS : polynomialRingsDef_238 g = S at hX ⊢
  have ha : 1 ≤ g + 1 := by omega
  generalize g + 1 = a at ha hX ⊢
  generalize hY' : X ^ 3 = Y at hY
  have h_eq_hyp_2772 : X ^ 4 = X * Y := by rw [← hY']; ring
  rw [h_eq_hyp_2772]
  have e1 : S + 2 * Y + 4 ≤ (S + 6) * Y := by nlinarith
  have e2 : a * (a * (S + 2 * Y + 1) + 1 + 1) + 1 ≤ a ^ 2 * (S + 2 * Y + 4) := by nlinarith
  have matrix_linear_eq_lem_9940 : a ^ 2 * (S + 2 * Y + 4) ≤ a ^ 2 * ((S + 6) * Y) := Nat.mul_le_mul_left _ e1
  have matrix_linear_eq_lem_662 : a ^ 2 * ((S + 6) * Y) ≤ X * Y := by
    rw [← mul_assoc]; exact Nat.mul_le_mul_right _ hX
  omega

private lemma polynomial_rings_le_lem_1512 (hG : CoreArithmeticNs3170 G) (b : ℕ) : b ≤ G b := by
  have h1 : b + 2 ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
  have := hG.2 b
  omega

private lemma mono_le_lem_50 (hG : CoreArithmeticNs3170 G) (b : ℕ) : Monotone fun i => G^[i] b :=
  monotone_nat_of_le_succ fun i => by
    simp only [Function.iterate_succ_apply']
    exact polynomial_rings_le_lem_1512 hG _

private lemma polynomial_rings_le_lem_720 (hG : CoreArithmeticNs3170 G) {x i j b : ℕ} (hx : x ≤ G^[i] b) (hij : i ≤ j) :
    x ≤ G^[j] b :=
  hx.trans (mono_le_lem_50 hG b hij)

private lemma polynomial_rings_le_lem_1752 (hG : CoreArithmeticNs3170 G) {x y B : ℕ} (hx : x ≤ B) (hy : y ≤ B) :
    x ^ y ≤ G B :=
  calc x ^ y ≤ (B + 2) ^ y := Nat.pow_le_pow_left (by omega) _
    _ ≤ (B + 2) ^ (B + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G B := hG.2 B

private lemma polynomial_rings_le_lem_508 (hG : CoreArithmeticNs3170 G) {x y B : ℕ} (hx : x ≤ B) (hy : y ≤ B) :
    x * y ≤ G B :=
  calc x * y ≤ (B + 2) ^ 2 := by nlinarith
    _ ≤ (B + 2) ^ (B + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G B := hG.2 B

private lemma polynomial_rings_le_lem_276 (hG : CoreArithmeticNs3170 G) {x y B : ℕ} (hx : x ≤ B) (hy : y ≤ B) :
    x + y ≤ G B :=
  calc x + y ≤ (B + 2) ^ 2 := by nlinarith
    _ ≤ (B + 2) ^ (B + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G B := hG.2 B

private lemma polynomial_rings_le_lem_1878 (hG : CoreArithmeticNs3170 G) {x y i b : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']; exact polynomial_rings_le_lem_276 hG hx hy

private lemma polynomial_rings_le_lem_820 (hG : CoreArithmeticNs3170 G) {x y i b : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x * y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']; exact polynomial_rings_le_lem_508 hG hx hy

private lemma polynomial_rings_le_lem_1788 (hG : CoreArithmeticNs3170 G) {x y i b : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x ^ y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']; exact polynomial_rings_le_lem_1752 hG hx hy

private lemma polynomial_rings_le_lem_1290 (hG : CoreArithmeticNs3170 G) {x i b : ℕ} (hx : x ≤ G^[i] b) :
    x.factorial ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact (Nat.factorial_le_pow x).trans (polynomial_rings_le_lem_1752 hG hx hx)

private lemma polynomial_rings_le_lem_1672 (hG : CoreArithmeticNs3170 G) {c : ℕ} (hc : c ≤ 4) (i b : ℕ) :
    c ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  have h : 2 ^ 2 ≤ (G^[i] b + 2) ^ (G^[i] b + 2) :=
    (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have := hG.2 (G^[i] b)
  omega

private lemma polynomial_rings_le_lem_1058 (hG : CoreArithmeticNs3170 G) (g D : ℕ) :
    IsPolynomialRingsLePred134 g D * (G (g + 2 * D) + (2 * D).factorial + 1) ≤ G^[99] (g + D) := by
  set b := g + D
  have hg : g ≤ G^[0] b := by simp only [Function.iterate_zero, id]; omega
  have hD : D ≤ G^[0] b := by simp only [Function.iterate_zero, id]; omega
  have h1 : 1 ≤ G^[1] b := polynomial_rings_le_lem_1672 hG (by norm_num) 0 b
  have h2 : 2 ≤ G^[1] b := polynomial_rings_le_lem_1672 hG (by norm_num) 0 b
  have h3 : 3 ≤ G^[1] b := polynomial_rings_le_lem_1672 hG (by norm_num) 0 b
  have h4 : 4 ≤ G^[1] b := polynomial_rings_le_lem_1672 hG (by norm_num) 0 b
  have h5 : 5 ≤ G^[2] b := by simpa using polynomial_rings_le_lem_1878 hG h4 h1
  have core_arithmetic_eq_lem_23628 : 6 ≤ G^[2] b := by simpa using polynomial_rings_le_lem_1878 hG h3 h3
  have hg1 : g + 1 ≤ G^[2] b := polynomial_rings_le_lem_1878 hG (polynomial_rings_le_lem_720 hG hg (by norm_num)) h1
  have hg3 : g + 3 ≤ G^[2] b := polynomial_rings_le_lem_1878 hG (polynomial_rings_le_lem_720 hG hg (by norm_num)) h3
  have h_step_hyp_20398 : g * (g + 3) ≤ G^[3] b := polynomial_rings_le_lem_820 hG (polynomial_rings_le_lem_720 hG hg (by norm_num)) hg3
  have hA : g * (g + 3) + 3 ≤ G^[4] b := polynomial_rings_le_lem_1878 hG h_step_hyp_20398 (polynomial_rings_le_lem_720 hG h3 (by norm_num))
  have hf : g.factorial ≤ G^[1] b := polynomial_rings_le_lem_1290 hG hg
  have hB : g.factorial * (g * (g + 3) + 3) ≤ G^[5] b :=
      polynomial_rings_le_lem_820 hG (polynomial_rings_le_lem_720 hG hf (by norm_num)) hA
  have hC : g.factorial * (g * (g + 3) + 3) + 1 ≤ G^[6] b :=
    polynomial_rings_le_lem_1878 hG hB (polynomial_rings_le_lem_720 hG h1 (by norm_num))
  have hInv : polynomialRingsDef_238 g ≤ G^[7] b := polynomial_rings_le_lem_820 hG (polynomial_rings_le_lem_720 hG h3 (by norm_num)) hC
  have h_le_hyp_6200 : polynomialRingsDef_238 g + 6 ≤ G^[8] b := polynomial_rings_le_lem_1878 hG hInv (polynomial_rings_le_lem_720 hG core_arithmetic_eq_lem_23628 (by norm_num))
  have hsq : (g + 1) ^ 2 ≤ G^[3] b := polynomial_rings_le_lem_1788 hG hg1 (polynomial_rings_le_lem_720 hG h2 (by norm_num))
  have h_mem_hyp_232 : matrixLinearDef_94 g ≤ G^[9] b := polynomial_rings_le_lem_820 hG (polynomial_rings_le_lem_720 hG hsq (by norm_num)) h_le_hyp_6200
  have h_eq_hyp_1984 : g + 5 ≤ G^[3] b := polynomial_rings_le_lem_1878 hG (polynomial_rings_le_lem_720 hG hg (by norm_num)) h5
  have h_step_hyp_41650 : g * (g + 5) ≤ G^[4] b := polynomial_rings_le_lem_820 hG (polynomial_rings_le_lem_720 hG hg (by norm_num)) h_eq_hyp_1984
  have h_ne_zero_hyp_828 : polynomialRingsDef_516 g ≤ G^[5] b := polynomial_rings_le_lem_1878 hG h_step_hyp_41650 (polynomial_rings_le_lem_720 hG h4 (by norm_num))
  have h_step_hyp_38192 : matrixLinearDef_94 g * polynomialRingsDef_516 g ≤ G^[10] b :=
      polynomial_rings_le_lem_820 hG h_mem_hyp_232 (polynomial_rings_le_lem_720 hG h_ne_zero_hyp_828 (by norm_num))
  have h2D : 2 * D ≤ G^[1] b := by rw [two_mul]; exact polynomial_rings_le_lem_1878 hG hD hD
  have h_step_hyp_49764 : 4 ^ (2 * D) ≤ G^[2] b := polynomial_rings_le_lem_1788 hG h4 h2D
  have hX : (matrixLinearDef_94 g * polynomialRingsDef_516 g) ^ (4 ^ (2 * D)) ≤ G^[11] b :=
    polynomial_rings_le_lem_1788 hG h_step_hyp_38192 (polynomial_rings_le_lem_720 hG h_step_hyp_49764 (by norm_num))
  have h_nat_deg_hyp_6 : (2 * D).factorial ≤ G^[2] b := polynomial_rings_le_lem_1290 hG h2D
  have h_le_hyp_13880 : (2 * D).factorial + 1 ≤ G^[3] b := polynomial_rings_le_lem_1878 hG h_nat_deg_hyp_6 (polynomial_rings_le_lem_720 hG h1 (by norm_num))
  have h2f : 2 * ((2 * D).factorial + 1) ≤ G^[4] b :=
      polynomial_rings_le_lem_820 hG (polynomial_rings_le_lem_720 hG h2 (by norm_num)) h_le_hyp_13880
  have hE : polynomialRingsDef_1080 g D ≤ G^[12] b := polynomial_rings_le_lem_1878 hG (polynomial_rings_le_lem_720 hG h2f (by norm_num)) hX
  have hS : (g + 1) ^ (2 * D) ≤ G^[3] b := polynomial_rings_le_lem_1788 hG hg1 (polynomial_rings_le_lem_720 hG h2D (by norm_num))
  have hS1 : (g + 1) ^ (2 * D) + 1 ≤ G^[4] b := polynomial_rings_le_lem_1878 hG hS (polynomial_rings_le_lem_720 hG h1 (by norm_num))
  have val_fld_2138 : polynomialRingsDef_1080 g D + 3 ≤ G^[13] b := polynomial_rings_le_lem_1878 hG hE (polynomial_rings_le_lem_720 hG h3 (by norm_num))
  have hM : ((g + 1) ^ (2 * D) + 1) * (polynomialRingsDef_1080 g D + 3) ≤ G^[14] b :=
    polynomial_rings_le_lem_820 hG (polynomial_rings_le_lem_720 hG hS1 (by norm_num)) val_fld_2138
  have h_step_hyp_43588 : (((g + 1) ^ (2 * D) + 1) * (polynomialRingsDef_1080 g D + 3)) ^ D ≤ G^[15] b :=
    polynomial_rings_le_lem_1788 hG hM (polynomial_rings_le_lem_720 hG hD (by norm_num))
  have h_ne_hyp_404 : 2 * (((g + 1) ^ (2 * D) + 1) * (polynomialRingsDef_1080 g D + 3)) ^ D ≤ G^[16] b :=
    polynomial_rings_le_lem_820 hG (polynomial_rings_le_lem_720 hG h2 (by norm_num)) h_step_hyp_43588
  have h_step_hyp_43932 : 2 * (((g + 1) ^ (2 * D) + 1) * (polynomialRingsDef_1080 g D + 3)) ^ D + 1 ≤ G^[17] b :=
    polynomial_rings_le_lem_1878 hG h_ne_hyp_404 (polynomial_rings_le_lem_720 hG h1 (by norm_num))
  have hDf : D.factorial ≤ G^[1] b := polynomial_rings_le_lem_1290 hG hD
  have hH : D.factorial * (2 * (((g + 1) ^ (2 * D) + 1) * (polynomialRingsDef_1080 g D + 3)) ^ D + 1) ≤
      G^[18] b := polynomial_rings_le_lem_820 hG (polynomial_rings_le_lem_720 hG hDf (by norm_num)) h_step_hyp_43932
  have h_step_hyp_59074 : IsPolynomialRingsLePred134 g D ≤ G^[19] b := polynomial_rings_le_lem_1878 hG hH (polynomial_rings_le_lem_720 hG h1 (by norm_num))
  have h_mem_hyp_16 : g + 2 * D ≤ G^[2] b := polynomial_rings_le_lem_1878 hG (polynomial_rings_le_lem_720 hG hg (by norm_num)) h2D
  have h_le_hyp_724 : G (g + 2 * D) ≤ G^[3] b := by
    rw [Function.iterate_succ_apply']; exact hG.1 h_mem_hyp_16
  have val_fld_5822 : G (g + 2 * D) + (2 * D).factorial ≤ G^[4] b :=
    polynomial_rings_le_lem_1878 hG h_le_hyp_724 (polynomial_rings_le_lem_720 hG h_nat_deg_hyp_6 (by norm_num))
  have hT : G (g + 2 * D) + (2 * D).factorial + 1 ≤ G^[5] b :=
    polynomial_rings_le_lem_1878 hG val_fld_5822 (polynomial_rings_le_lem_720 hG h1 (by norm_num))
  exact polynomial_rings_le_lem_720 hG (polynomial_rings_le_lem_820 hG h_step_hyp_59074 (polynomial_rings_le_lem_720 hG hT (by norm_num))) (by norm_num)

end ConvexMeasureNs2232

section Main
variable {F L : Type} [Field F] [Field L]

private lemma det_mem_of_matrix_lem_30 (z : CoreArithmeticNs62 L F) {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι L)
    (h : ∀ i j, A i j ∈ z.A) : z.val A.det = (A.map z.val).det := by
  let A' : Matrix ι ι z.A := fun i j => ⟨A i j, h i j⟩
  have hA : A = A'.map z.A.subtype := by ext i j; rfl
  have diff_det_eq_of_matrix_lem_6 : A.det = z.A.subtype A'.det := by rw [hA, RingHom.map_det]; rfl
  rw [diff_det_eq_of_matrix_lem_6]
  change z.val ((A'.det : z.A) : L) = _
  rw [polynomial_rings_eq_lem_4206 (A'.det).2, Subtype.coe_eta, RingHom.map_det]
  congr 1
  ext i j
  change z.φ (A' i j) = z.val (A i j)
  rw [polynomial_rings_eq_lem_4206 (h i j)]



end Main

public theorem polynomial_rings_eq_lem_2230 : IsCoreArithmeticEqPred2120 := by
  intro _ G G' hL _ hT F K _ _ _ _ 𝓑 P₀ y g H q P z hS hq hN hE e he D β
  classical
  have hG : CoreArithmeticNs3170 G := hL.1
  have hcard : Fintype.card 𝓑.WittSubspaceNs16 ≤ g := hS.card_le
  have hH : 0 ≤ H := (log_height_le_lem_50 _).trans (hS.table 0 0 0 0)
  have h_step_hyp_22704 : ∀ j l r, 𝓑.D^[r] (𝓑.dual l) ∈ (q j).1 := by
    intro j l r
    induction r with
    | zero => exact ((hq j).2.2 _ (Or.inr (Or.inr (Or.inr ⟨l, rfl⟩)))).1
    | succ r ih =>
      rw [Function.iterate_succ_apply']
      exact (hq j).1 _ ih
  have h_mem_hyp_2992 : ∀ j, 𝓑.t ∈ (q j).1 := fun j => ((hq j).2.2 _ (Or.inl rfl)).1
  have h_eq_hyp_2826 : ∀ j b, 𝓑.s b ∈ (q j).1 := fun j b => by
    unfold CombinatoricsGraphNs10.s
    exact mul_mem (pow_mem (h_mem_hyp_2992 j) _) (h_step_hyp_22704 j b.1 0)
  have hmem : ∀ j f, f ∈ (q j).1 →
      P.x (.inl j) f ∈ z.A ∧ z.val (P.x (.inl j) f) = value_2 (q j) f :=
    fun j f hf => hE.mem (.inl j) f hf
  let gen : ℕ → Set P.L := fun k => {a | ∃ j, a = P.x (.inl j) 𝓑.t} ∪
    {a | ∃ j l r, r ≤ k ∧ a = P.x (.inl j) (𝓑.D^[r] (𝓑.dual l))}
  let c : ℝ := G (g + 2 * D) * (1 + H) + (2 * D).factorial + 1
  have val_fld_2938 : ∀ b, 1 ≤ G b := fun b => le_trans (Nat.one_le_pow _ _ (by omega)) (hG.2 b)
  have hc : 1 ≤ c := by
    have : 0 ≤ (G (g + 2 * D) : ℝ) * (1 + H) := by positivity
    simp only [c]; linarith [(Nat.cast_nonneg (2 * D).factorial : (0 : ℝ) ≤ _)]
  have h_eq_hyp_9062 : ∀ k ≤ 2 * D, ∀ a ∈ gen k, a ∈ z.A ∧ ht (z.val a) ≤ c := by
    intro k hk a ha
    rcases ha with ⟨j, rfl⟩ | ⟨j, l, r, hr, rfl⟩
    · obtain ⟨h1, h2⟩ := hmem j _ (h_mem_hyp_2992 j)
      refine ⟨h1, ?_⟩
      rw [h2]
      have core_arithmetic_eq_lem_15176 := ((hq j).2.2 _ (Or.inl rfl)).2
      have : H ≤ G (g + 2 * D) * (1 + H) := by
        have : (1 : ℝ) ≤ G (g + 2 * D) := by exact_mod_cast val_fld_2938 _
        nlinarith
      simp only [c]; linarith [(Nat.cast_nonneg (2 * D).factorial : (0 : ℝ) ≤ _)]
    · obtain ⟨h1, h2⟩ := hmem j _ (h_step_hyp_22704 j l r)
      refine ⟨h1, ?_⟩
      rw [h2]
      set v := value_2 (q j) (𝓑.D^[r] (𝓑.dual l))
      have hT' := hT F K 𝓑 P₀ y g H (q j) hS (hq j) l r
      have hfac : (r.factorial : F) ≠ 0 := by exact_mod_cast r.factorial_ne_zero
      have core_arithmetic_eq_lem_15176 : v = v / r.factorial * r.factorial := by field_simp
      have h3 : ht v ≤ G (g + r) * (1 + H) + r.factorial := by
        rw [core_arithmetic_eq_lem_15176]
        exact (log_height_eq_zero_lem_2 _ _).trans (add_le_add hT' (log_le_lem_392 _))
      have h_measurable_hyp_90 : (G (g + r) : ℝ) ≤ G (g + 2 * D) := by
        exact_mod_cast hG.1 (by omega)
      have hfm : (r.factorial : ℝ) ≤ (2 * D).factorial := by
        exact_mod_cast Nat.factorial_le (by omega)
      have : (G (g + r) : ℝ) * (1 + H) ≤ G (g + 2 * D) * (1 + H) :=
        mul_le_mul_of_nonneg_right h_measurable_hyp_90 (by linarith)
      simp only [c]; linarith
  have hd : ∀ j' k, ∀ a ∈ gen k, CombinatoricsGraphNs1102 z gen (k + 1) 2 (P.pd (.inl j') a) := by
    intro j' k a ha
    rcases ha with ⟨j, rfl⟩ | ⟨j, l, r, hr, rfl⟩
    · rw [P.prop_fld_2364]
      split_ifs
      · rw [𝓑.prop_fld_716, map_one]; exact combinatorics_graph_eq_lem_624 le_rfl
      · exact combinatorics_graph_eq_lem_1512 (by omega)
    · rw [P.prop_fld_2364]
      split_ifs with hj
      · have : P.x (.inl j') (𝓑.D (𝓑.D^[r] (𝓑.dual l))) ∈ gen (k + 1) := by
          refine Or.inr ⟨j', l, r + 1, by omega, ?_⟩
          rw [Function.iterate_succ_apply']
        exact (CombinatoricsGraphNs1102.gen this).mono le_rfl (by omega)
      · exact combinatorics_graph_eq_lem_1512 (by omega)
  let M : Matrix 𝓑.WittSubspaceNs16 𝓑.WittSubspaceNs16 P.L := Matrix.of fun j b => suppCoeffDef P (.inl j) b
  have h_exp_hyp_50 : ∀ j b, M j b = P.x (.inl j) 𝓑.t ^ (b.2 : ℕ) * P.x (.inl j) (𝓑.dual b.1) := by
    intro j b
    simp [M, suppCoeffDef, CombinatoricsGraphNs10.s, map_mul, map_pow]
  have h_step_hyp_13704 : ∀ j, CombinatoricsGraphNs1102 z gen 0 1 (P.x (.inl j) 𝓑.t) :=
    fun j => CombinatoricsGraphNs1102.gen (Or.inl ⟨j, rfl⟩)
  have h_step_hyp_41512 : ∀ j l, CombinatoricsGraphNs1102 z gen 0 1 (P.x (.inl j) (𝓑.dual l)) :=
    fun j l => CombinatoricsGraphNs1102.gen (Or.inr ⟨j, l, 0, le_rfl, rfl⟩)
  have hb2 : ∀ b : 𝓑.WittSubspaceNs16, (b.2 : ℕ) ≤ g := fun b => by
    have := b.2.2
    have := hS.card_le_lem_162 b.1
    omega
  have val_fld_5832 : ∀ j b, CombinatoricsGraphNs1102 z gen 0 (g + 3) (M j b) := by
    intro j b
    rw [h_exp_hyp_50]
    exact (CombinatoricsGraphNs1102.mul (combinatorics_graph_prop_lem_1398 (h_step_hyp_13704 j) (hb2 b)) (h_step_hyp_41512 j b.1)).mono le_rfl (by omega)
  have h_step_hyp_15946 : CombinatoricsGraphNs1102 z gen 0 (g.factorial * (g * (g + 3) + 3) + 1) M.det := det_prop_of_matrix_card_lem_8 M val_fld_5832 hcard
  have h_mem_hyp_444 : ∀ j b, M j b ∈ z.A := fun j b => (hmem j _ (h_eq_hyp_2826 j b)).1
  have h_det_ne_zero_hyp_36 : z.val M.det ≠ 0 := by
    rw [det_mem_of_matrix_lem_30 z M h_mem_hyp_444]
    have : M.map z.val = Matrix.of fun j b => value_2 (q j) (𝓑.s b) := by
      ext j b
      exact (hmem j _ (h_eq_hyp_2826 j b)).2
    rw [this]
    exact hN.2.2
  have h_step_hyp_46524 : ∀ a j, CombinatoricsGraphNs1102 z gen 0 (g.factorial * (g * (g + 3) + 3) + 1) (M.adjugate a j) := by
    intro a j
    rw [Matrix.adjugate_apply]
    refine det_prop_of_matrix_card_lem_8 _ (fun i b => ?_) hcard
    rw [Matrix.updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs
      · exact combinatorics_graph_eq_lem_624 (by omega)
      · exact combinatorics_graph_eq_lem_1512 (by omega)
    · exact val_fld_5832 i b
  have h_step_hyp_58870 : ∀ a j, CombinatoricsGraphNs1102 z gen 0 (polynomialRingsDef_238 g) (M⁻¹ a j) := by
    intro a j
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
    exact (CombinatoricsGraphNs1102.mul (CombinatoricsGraphNs1102.inv h_step_hyp_15946 h_det_ne_zero_hyp_36) (h_step_hyp_46524 a j)).mono le_rfl
      (le_of_eq (by unfold polynomialRingsDef_238; ring))
  have h_step_hyp_1202 : 1 ≤ polynomialRingsDef_238 g := by unfold polynomialRingsDef_238; omega
  have h_mem_hyp_1350 : ∀ a k n x, CombinatoricsGraphNs1102 z gen k n x →
      CombinatoricsGraphNs1102 z gen (k + 1) ((g + 1) * (polynomialRingsDef_238 g + 2 * n ^ 3 + 1) + 1) (cont_has_deriv_mem_of_compact_lem P a x) := by
    intro a k n x hx
    have happ : cont_has_deriv_mem_of_compact_lem P a x = ∑ j, M⁻¹ a j * P.pd (.inl j) x := by
      simp [cont_has_deriv_mem_of_compact_lem, M]
    rw [happ]
    refine sum_mem_lem_306 _ _ (fun j _ => ?_) (by rw [Finset.card_univ]; omega)
    exact CombinatoricsGraphNs1102.mul ((h_step_hyp_58870 a j).mono (by omega) le_rfl) (CombinatoricsGraphNs1102.tendsto_exists_lem (P.pd (.inl j)) (hd j) hx)
  have core_arithmetic_exists_lem_630 : ∀ k n s (p : MvPolynomial 𝓑.WittSubspaceNs16 P.L), CombinatoricsGraphNs774 z gen k n s p →
      CombinatoricsGraphNs774 z gen (k + 1) ((g + 1) * ((g + 1) * (polynomialRingsDef_238 g + 2 * n ^ 3 + 1) + 1 + 1) + 1)
        ((g + 1) * s) (mvpolyPolySuppDef_22 P p) := by
    intro k n s p hp
    unfold mvpolyPolySuppDef_22
    refine sum_mem_of_mvpoly_poly_lem_118 _ _ (fun a _ => ?_) (by rw [Finset.card_univ]; omega)
    exact (hp.mvpolyPolyMvpolyDef_2 (cont_has_deriv_mem_of_compact_lem P a) (map_zero _) (fun x hx => h_mem_hyp_1350 a k n x hx)).polynomial_rings_prop_of_mvpoly_poly_lem_10 a
  let f := deriv_eq_lem_12 P e / deriv_eq_lem_12 P 0
  have hxv : ∀ j, z.val (P.x (.inl j) 𝓑.t) ≠ 0 := fun j => by
    rw [(hmem j _ (h_mem_hyp_2992 j)).2]
    have := hN.2.1 j 0 (Nat.zero_le _)
    simpa using this
  have hfB : CombinatoricsGraphNs1102 z gen 0 (polynomialRingsDef_516 g) f := by
    have h1 : deriv_eq_lem_12 P e = ∏ j, ((e : P.L) + -P.x (.inl j) 𝓑.t) := by
      simp [deriv_eq_lem_12, sub_eq_add_neg]
    have h2 : (deriv_eq_lem_12 P 0)⁻¹ = ∏ j, -(P.x (.inl j) 𝓑.t)⁻¹ := by
      rw [deriv_eq_lem_12]
      simp only [Nat.cast_zero, zero_sub, ← Finset.prod_inv_distrib, inv_neg]
    have hA := prod_mem_lem_4 (N := g) Finset.univ _ (fun j _ =>
      (CombinatoricsGraphNs1102.add (CombinatoricsGraphNs1102.nat 0 e) (CombinatoricsGraphNs1102.neg (h_step_hyp_13704 j))).mono le_rfl
        (show e + 1 + 1 + 1 ≤ g + 3 by omega)) (by rw [Finset.card_univ]; exact hcard)
    have hB := prod_mem_lem_4 (N := g) Finset.univ _ (fun j _ =>
      CombinatoricsGraphNs1102.neg (CombinatoricsGraphNs1102.inv (h_step_hyp_13704 j) (hxv j))) (by rw [Finset.card_univ]; exact hcard)
    have := CombinatoricsGraphNs1102.mul hA hB
    change CombinatoricsGraphNs1102 z gen 0 (polynomialRingsDef_516 g) (deriv_eq_lem_12 P e / deriv_eq_lem_12 P 0)
    rw [div_eq_mul_inv, h1, h2]
    exact this.mono le_rfl (le_of_eq (by unfold polynomialRingsDef_516; ring))
  have hΛ : 0 < matrixLinearDef_94 g * polynomialRingsDef_516 g := by unfold matrixLinearDef_94 polynomialRingsDef_516; positivity
  have h_le_hyp_7142 : matrixLinearDef_94 g ≤ matrixLinearDef_94 g * polynomialRingsDef_516 g :=
    Nat.le_mul_of_pos_right _ (by unfold polynomialRingsDef_516; omega)
  have hTm : ∀ m, CombinatoricsGraphNs774 z gen m ((matrixLinearDef_94 g * polynomialRingsDef_516 g) ^ (4 ^ m)) ((g + 1) ^ m)
      ((mvpolyPolySuppDef_22 P)^[m] (MvPolynomial.C f)) := by
    intro m
    induction m with
    | zero =>
      change CombinatoricsGraphNs774 z gen 0 ((matrixLinearDef_94 g * polynomialRingsDef_516 g) ^ (4 ^ 0)) ((g + 1) ^ 0)
        (MvPolynomial.C f)
      rw [pow_zero, pow_one, pow_zero]
      exact (mvpoly_poly_prop_lem_214 hfB).mono le_rfl
        (Nat.le_mul_of_pos_left _ (by unfold matrixLinearDef_94; positivity)) le_rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      have hX : matrixLinearDef_94 g ≤ (matrixLinearDef_94 g * polynomialRingsDef_516 g) ^ (4 ^ m) :=
        h_le_hyp_7142.trans (Nat.le_self_pow (by positivity) _)
      have hX1 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero (4 ^ m) hΛ.ne')
      refine (core_arithmetic_exists_lem_630 _ _ _ _ ih).mono le_rfl ((submodule_le_of_witt_mvpoly_lem g _ hX hX1).trans
        (le_of_eq (by rw [← pow_mul, ← pow_succ]))) (le_of_eq (by ring))
  have h_step_hyp_8408 : ∀ m : ℕ, z.val ((m.factorial : ℕ) : P.L) ≠ 0 := by
    intro m
    have h := hE.const (m.factorial : F)
    rw [map_natCast] at h
    rw [h.2]
    exact_mod_cast m.factorial_ne_zero
  have h_step_hyp_1538 : ∀ m ≤ 2 * D, CombinatoricsGraphNs774 z gen (2 * D) (polynomialRingsDef_1080 g D) ((g + 1) ^ (2 * D))
      (absDef_358 P f m) := by
    intro m hm
    unfold absDef_358
    have := CombinatoricsGraphNs774.smul (CombinatoricsGraphNs1102.inv (CombinatoricsGraphNs1102.nat m m.factorial) (h_step_hyp_8408 m)) (hTm m)
    refine this.mono hm ?_ (Nat.pow_le_pow_right (by omega) hm)
    unfold polynomialRingsDef_1080
    have h1 : m.factorial ≤ (2 * D).factorial := Nat.factorial_le hm
    have h2 : (matrixLinearDef_94 g * polynomialRingsDef_516 g) ^ (4 ^ m) ≤
        (matrixLinearDef_94 g * polynomialRingsDef_516 g) ^ (4 ^ (2 * D)) :=
      Nat.pow_le_pow_right hΛ (Nat.pow_le_pow_right (by omega) hm)
    omega
  have h_le_hyp_3870 : CombinatoricsGraphNs774 z gen (2 * D) (IsPolynomialRingsLePred134 g D)
      (D.factorial * ((g + 1) ^ (2 * D) + 1) ^ D) (mvpolyPolyDef_744 P e D) := by
    unfold mvpolyPolyDef_744 matrixDetDef_28
    refine det_prop_of_mvpoly_poly_lem_12 _ (fun i j => h_step_hyp_1538 _ ?_) (by unfold polynomialRingsDef_1080; omega) (by simp)
    have := i.isLt
    have := j.isLt
    omega
  rw [coeff_eq_of_mvpoly_poly_lem_174]
  have hc0 := (h_le_hyp_3870.2 β).height_2 h_eq_hyp_9062 hE.inv hc le_rfl
  refine hc0.2.trans ?_
  have hcast : ((IsPolynomialRingsLePred134 g D : ℕ) : ℝ) * (G (g + 2 * D) + (2 * D).factorial + 1) ≤
      G' (g + D) := by
    exact_mod_cast (polynomial_rings_le_lem_1058 hG g D).trans (hL.2 _)
  have core_arithmetic_eq_zero_lem_46 : (0 : ℝ) ≤ (2 * D).factorial := Nat.cast_nonneg _
  calc (IsPolynomialRingsLePred134 g D : ℝ) * c
      ≤ (IsPolynomialRingsLePred134 g D : ℝ) * ((G (g + 2 * D) + (2 * D).factorial + 1) * (1 + H)) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        simp only [c]
        nlinarith
    _ ≤ G' (g + D) * (1 + H) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hcast (by linarith)

end Corollaries.Curves
