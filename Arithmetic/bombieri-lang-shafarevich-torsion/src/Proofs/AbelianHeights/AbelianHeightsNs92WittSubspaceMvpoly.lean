import Proofs.WittSubspace.PointBoundsMatrixLinearQuotients
import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2

noncomputable section
namespace Arithmetic2.PointBounds.AbelianHeightsNs92
open AbcStatement NumberField Height MvPolynomial Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310
open Arithmetic2.V.WittSubspaceNs1084
open Fintype (card)

private lemma witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded2 g P) : Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private lemma mvpoly_poly_eq_lem_34 {σ : Type} (g : ℕ) : Bounded2 g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [support_one]
  simpa using Nat.one_le_two_pow

private lemma mvpoly_poly_inj_le_lem_8 {σ : Type} (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) :=
  (combinatorics_graph_eq_lem_6106 σ σ 0 0 0 0).2.2.1 i

private lemma polynomial_rings_prop_of_mvpoly_poly_lem_1020 {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (f : σ → τ)
    (hP : Bounded2 g P) : Bounded2 g (rename f P) :=
  (combinatorics_graph_eq_lem_6106 σ τ g g P 0).2.2.2.2.2.2.2.2.2.1 hP f

private lemma deriv_prop_of_mvpoly_poly_lem_30 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (i : σ)
    (hP : Bounded2 g P) : Bounded2 (2 * g) (pderiv i P) :=
  (combinatorics_graph_eq_lem_6106 σ σ g g P 0).2.2.2.2.2.2.2.2.1 hP i

private lemma artin_galois_prop_lem_1126 {τ K : Type} [CommRing K] {w : τ → K} {x : K} {e e' : ℕ}
    (h : e ≤ e') (hx : QuotOfSize e w x) : QuotOfSize e' w x := by
  obtain ⟨p, q, hp, hq, h0, he⟩ := hx
  exact ⟨p, q, witt_subspace_prop_of_mvpoly_poly_lem_190 h hp, witt_subspace_prop_of_mvpoly_poly_lem_190 h hq, h0, he⟩

private lemma witt_subspace_eq_lem_1704 {τ K : Type} [Field K] {w : τ → K} {x : K} {e : ℕ}
    (hx : QuotOfSize e w x) (h0 : x ≠ 0) : QuotOfSize e w x⁻¹ := by
  obtain ⟨p, q, hp, hq, polynomial_rings_eq_lem_1442, he⟩ := hx
  refine ⟨q, p, hq, hp, ?_, ?_⟩
  · rw [← he]
    exact mul_ne_zero polynomial_rings_eq_lem_1442 h0
  · rw [← he, mul_assoc, mul_inv_cancel₀ h0, mul_one]

private lemma abelian_heights_prop_of_mvpoly_poly_lem_70 {τ K : Type} [Field K] (w : τ → K) {e : ℕ}
    {c : MvPolynomial τ ℤ} (hc : Bounded2 e c) (h0 : aeval w c ≠ 0) :
    QuotOfSize e w (aeval w c)⁻¹ :=
  ⟨1, c, mvpoly_poly_eq_lem_34 e, hc, h0, by rw [mul_inv_cancel₀ h0, map_one]⟩

private lemma abelian_heights_mem_lem_128 (P : Pair) (b : Fin (P.M + 1)) : QuotOfSize 1 P.x (P.x b) :=
  ⟨X b, 1, mvpoly_poly_inj_le_lem_8 b, mvpoly_poly_eq_lem_34 1, by simp, by simp⟩

private lemma polynomial_rings_eq_lem_4206 {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) {y : K}
    (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by
  simp [CoreArithmeticNs62.val, h]

private lemma tensor_liouville_eq_zero_lem_2 {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) : z.val 1 = 1 := by
  rw [polynomial_rings_eq_lem_4206 z (one_mem z.A)]
  exact map_one z.φ

private lemma artin_galois_eq_zero_lem_6 {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) : z.val 0 = 0 := by
  rw [polynomial_rings_eq_lem_4206 z (zero_mem z.A)]
  exact map_zero z.φ

private lemma artin_galois_mem_lem_24 {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) {x y : K} (hx : x ∈ z.A)
    (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  rw [polynomial_rings_eq_lem_4206 z (mul_mem hx hy), polynomial_rings_eq_lem_4206 z hx, polynomial_rings_eq_lem_4206 z hy]
  exact map_mul z.φ ⟨x, hx⟩ ⟨y, hy⟩

private lemma artin_galois_mem_lem_14 {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) {x y : K} (hx : x ∈ z.A)
    (hy : y ∈ z.A) : z.val (x - y) = z.val x - z.val y := by
  rw [polynomial_rings_eq_lem_4206 z (sub_mem hx hy), polynomial_rings_eq_lem_4206 z hx, polynomial_rings_eq_lem_4206 z hy]
  exact map_sub z.φ ⟨x, hx⟩ ⟨y, hy⟩

private lemma abs_ne_zero_lem {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) {y : K} (hy : y ∈ z.A)
    (hi : y⁻¹ ∈ z.A) (h0 : y ≠ 0) : z.val y ≠ 0 ∧ z.val y⁻¹ = (z.val y)⁻¹ := by
  have h := artin_galois_mem_lem_24 z hy hi
  rw [mul_inv_cancel₀ h0, tensor_liouville_eq_zero_lem_2] at h
  exact ⟨left_ne_zero_of_mul_eq_one h.symm, eq_inv_of_mul_eq_one_right h.symm⟩

private lemma sum_mem_lem_4 {K F ι : Type} [Field K] [Field F] [Fintype ι] (z : CoreArithmeticNs62 K F) (f : ι → K)
    (hf : ∀ i, f i ∈ z.A) : z.val (∑ i, f i) = ∑ i, z.val (f i) := by
  rw [polynomial_rings_eq_lem_4206 z (sum_mem fun i _ ↦ hf i)]
  have h : (⟨∑ i, f i, sum_mem fun i _ ↦ hf i⟩ : z.A) = ∑ i, ⟨f i, hf i⟩ := Subtype.ext (by simp)
  rw [h, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ (polynomial_rings_eq_lem_4206 z (hf i)).symm

private lemma mvpoly_poly_mem_lem_304 {ι K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) (w : ι → K)
    (hw : ∀ l, w l ∈ z.A) (P : MvPolynomial ι ℤ) :
    aeval w P ∈ z.A ∧ z.val (aeval w P) = aeval (fun l ↦ z.val (w l)) P := by
  set h_step_hyp_23128 : ι → z.A := fun l ↦ ⟨w l, hw l⟩
  have h1 : (aeval h_step_hyp_23128 P : K) = aeval w P := comp_aeval_apply h_step_hyp_23128 z.A.subtype.toIntAlgHom P
  have h2 : z.φ (aeval h_step_hyp_23128 P) = aeval (fun l ↦ z.φ (h_step_hyp_23128 l)) P :=
    comp_aeval_apply h_step_hyp_23128 z.φ.toIntAlgHom P
  refine ⟨h1 ▸ (aeval h_step_hyp_23128 P).2, ?_⟩
  rw [← h1, polynomial_rings_eq_lem_4206 z (aeval h_step_hyp_23128 P).2]
  exact h2.trans (congrArg (aeval · P) (funext fun l ↦ (polynomial_rings_eq_lem_4206 z (hw l)).symm))

private lemma det_mem_of_matrix_lem_30 {K F ι : Type} [Field K] [Field F] [Fintype ι] [DecidableEq ι]
    (z : CoreArithmeticNs62 K F) (M : Matrix ι ι K) (hM : ∀ i j, M i j ∈ z.A) :
    z.val M.det = (M.map z.val).det := by
  set IsMatrixLinearSubsetPred4 : Matrix ι ι z.A := Matrix.of fun i j ↦ ⟨M i j, hM i j⟩
  have h1 : (IsMatrixLinearSubsetPred4.det : K) = M.det :=
    (RingHom.map_det z.A.subtype IsMatrixLinearSubsetPred4).trans (congrArg Matrix.det (Matrix.ext fun i j ↦ rfl))
  rw [← h1, polynomial_rings_eq_lem_4206 z IsMatrixLinearSubsetPred4.det.2]
  refine (RingHom.map_det z.φ IsMatrixLinearSubsetPred4).trans ?_
  exact congrArg Matrix.det (Matrix.ext fun i j ↦ (polynomial_rings_eq_lem_4206 z (hM i j)).symm)

private lemma polynomial_rings_ne_zero_lem_4 {P : Pair} {e : ℕ} {F : Type} [Field F] {z : CoreArithmeticNs62 P.K F}
    (hz : IsWittSubspaceMemPred16 e P z) {y : P.K} (hy : y ∈ z.A) (h0 : y ≠ 0)
    (hi : QuotOfSize e P.x y⁻¹) : z.val y ≠ 0 :=
  (abs_ne_zero_lem z hy (hz _ hi) h0).1

private lemma deriv_eq_of_mvpoly_poly_lem_214 {K ι : Type} [Field K] [CharZero K] [Fintype ι]
    (D : Derivation ℚ K K) (Y : ι → K) (p : MvPolynomial ι ℤ) :
    D (aeval Y p) = ∑ l, aeval Y (pderiv l p) * D (Y l) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p n hp =>
    have hs : ∀ l, aeval Y (pderiv l (p * X n)) =
        aeval Y (pderiv l p) * Y n + if l = n then aeval Y p else 0 := by
      intro l
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, aeval_X]
      by_cases h : l = n
      · subst h
        simp only [pderiv_X_self, map_one, mul_one, ↓reduceIte]
        ring
      · simp [pderiv_X_of_ne (Ne.symm h), h, mul_comm]
    have hsum : ∑ l, aeval Y (pderiv l p) * Y n * D (Y l) =
        Y n * ∑ l, aeval Y (pderiv l p) * D (Y l) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    rw [Finset.sum_congr rfl fun l _ ↦ by rw [hs l, add_mul], Finset.sum_add_distrib]
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp, hsum]
    ring

private lemma deriv_sum_eq_of_mvpoly_poly_lem_90 {K ι : Type} [Field K] [CharZero K] [Fintype ι]
    (D : Derivation ℚ K K) (Y : ι → K) (p q : MvPolynomial ι ℤ) (u : K)
    (h : aeval Y q * u = aeval Y p) :
    aeval Y q * D u = ∑ l, D (Y l) * (aeval Y (pderiv l p) - aeval Y (pderiv l q) * u) := by
  have e := congrArg D h
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, deriv_eq_of_mvpoly_poly_lem_214, deriv_eq_of_mvpoly_poly_lem_214] at e
  have hR : ∑ l, D (Y l) * (aeval Y (pderiv l p) - aeval Y (pderiv l q) * u) =
      ∑ l, aeval Y (pderiv l p) * D (Y l) - u * ∑ l, aeval Y (pderiv l q) * D (Y l) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  linear_combination e - hR

private lemma log_height_finrank_le_lem_36 {P : Pair} {F : Type} [Field F] [NumberField F] (z : CoreArithmeticNs62 P.K F)
    (b : Fin (P.M + 1)) :
    logHeight₁ (z.val (P.x b)) ≤ logHeight fun i ↦ z.val (P.x i) := by
  have h : ![z.val (P.x b), 1] = (fun i ↦ z.val (P.x i)) ∘ ![b, 0] := by
    ext k
    fin_cases k
    · rfl
    · simp [P.x_zero, tensor_liouville_eq_zero_lem_2]
  rw [logHeight₁_eq_logHeight, h]
  exact logHeight_comp_le _ _

private lemma abelian_heights_le_lem_740 {a : ℕ} {G G' : ℕ → ℕ} (h : CoreArithmeticNs24 a G G') (b : ℕ) :
    (b + 2) ^ 4 ≤ G b ∧ G b ≤ G' b := by
  obtain ⟨⟨-, hf⟩, h_eq_hyp_32⟩ := h
  have hfb : ∀ c, (c + 2) ^ 4 ≤ G c := fun c ↦ by
    refine le_trans ?_ (hf c)
    unfold coreArithmeticDef_1626
    have h4 : 4 ≤ (a + 10) ^ 2 :=
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ (a + 10) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    calc (c + 2) ^ 4 ≤ (a + c + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
      _ ≤ (a + c + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h4
  have coreArithmeticDef_2274 : id ≤ G := fun c ↦ by
    have h1 : c + 2 ≤ (c + 2) ^ 4 := Nat.le_self_pow (by norm_num) _
    have h2 := hfb c
    change c ≤ G c
    omega
  refine ⟨hfb b, le_trans ?_ (h_eq_hyp_32 b)⟩
  exact Function.monotone_iterate_of_id_le coreArithmeticDef_2274 (show 1 ≤ 9 by norm_num) b

end Arithmetic2.PointBounds.AbelianHeightsNs92

namespace Arithmetic2.PointBounds
open AbcStatement NumberField Height MvPolynomial Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310
open Arithmetic2.V.WittSubspaceNs1084
open Arithmetic2.PointBounds.AbelianHeightsNs92
open Fintype (card)

theorem abelian_heights_eq_lem_2456 : IsWittSubspaceEqPred402 := by
  classical
  intro E a G G' hS hC hQ g P T B _ u hP hD hB hu matrix_eq_zero_lem_168 F _ _ z hz
  obtain ⟨hR, h_eq_hyp_5490⟩ := hC g P T hP
  obtain ⟨diff_deriv_eq_lem_12, h_step_hyp_5298⟩ := h_eq_hyp_5490 hD
  have h_le_hyp_724 := abelian_heights_le_lem_740 hS g
  have h2g : 2 * (g + 1) ^ 2 ≤ G' g := by
    have h1 : 2 ^ 2 ≤ (g + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h2 : (g + 1) ^ 2 ≤ (g + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have h3 : (g + 2) ^ 4 = (g + 2) ^ 2 * (g + 2) ^ 2 := by ring
    nlinarith [h_le_hyp_724.1, h_le_hyp_724.2]
  have h_le_hyp_13138 : g ≤ G' g := by nlinarith
  have h_le_hyp_9454 : 1 ≤ G' g := by nlinarith
  have h_step_hyp_40434 : G g ≤ G' g := h_le_hyp_724.2
  have hM : P.M ≤ g := by have := hP.1; omega
  have hn : P.n ≤ P.M + 1 := by
    simpa using Fintype.card_le_of_injective T hP.2.1.injective.of_comp
  have h_step_hyp_50860 : ∀ {f : P.K} {e : ℕ}, e ≤ G' g → QuotOfSize e P.x f → f ∈ z.A :=
    fun he hf ↦ hz _ (artin_galois_prop_lem_1126 he hf)
  have hxA : ∀ b, P.x b ∈ z.A := fun b ↦ h_step_hyp_50860 h_le_hyp_9454 (abelian_heights_mem_lem_128 P b)
  have hxg : ∀ l, QuotOfSize g P.x (P.x l) := fun l ↦ by
    rcases Nat.eq_zero_or_pos g with h0 | h0
    · have hl : l = 0 := Fin.ext (by rw [Fin.val_zero]; have := l.2; omega)
      subst hl
      rw [P.x_zero]
      exact ⟨1, 1, mvpoly_poly_eq_lem_34 g, mvpoly_poly_eq_lem_34 g, by simp, by simp⟩
    · exact artin_galois_prop_lem_1126 h0 (abelian_heights_mem_lem_128 P l)
  have h_step_hyp_14090 : ∀ s l, P.deriv_sum_eq_of_coeff_lem s (P.x l) ∈ z.A := fun s l ↦ h_step_hyp_50860 h_step_hyp_40434 (diff_deriv_eq_lem_12 (P.x l) s (hxg l))
  have h_abs_le_hyp_170 : ∀ β i, u β i ∈ z.A := fun β i ↦ h_step_hyp_50860 h_le_hyp_13138 (hu β i)
  have h_step_hyp_3954 : ∀ s β i, P.deriv_sum_eq_of_coeff_lem s (u β i) ∈ z.A := fun s β i ↦ h_step_hyp_50860 h_step_hyp_40434 (diff_deriv_eq_lem_12 _ s (hu β i))
  have hu0 : ∀ β i, u β i ≠ 0 := fun β i h ↦ matrix_eq_zero_lem_168 β (by
    rw [Pair.matrixDetDef_90]
    exact Matrix.det_eq_zero_of_row_eq_zero i fun j ↦ by simp [h])
  have h_step_hyp_10604 : ∀ β i, (u β i)⁻¹ ∈ z.A := fun β i ↦ h_step_hyp_50860 h_le_hyp_13138 (witt_subspace_eq_lem_1704 (hu β i) (hu0 β i))
  have h_lt_hyp_794 : ∀ β, z.val (P.matrixDetDef_90 (u β)) ≠ 0 := fun β ↦
    polynomial_rings_ne_zero_lem_4 hz (h_step_hyp_50860 h_step_hyp_40434 (h_step_hyp_5298 (u β) (hu β))) (matrix_eq_zero_lem_168 β)
      (artin_galois_prop_lem_1126 h_step_hyp_40434 (witt_subspace_eq_lem_1704 (h_step_hyp_5298 (u β) (hu β)) (matrix_eq_zero_lem_168 β)))
  have h_step_hyp_15192 : ∀ F : MvPolynomial (Fin (P.M + 1)) ℤ, aeval P.x F ∈ z.A := fun F ↦
    (mvpoly_poly_mem_lem_304 z P.x hxA F).1
  let Y : Fin P.n ⊕ Fin (P.M + 1) → P.K := Sum.elim (P.x ∘ T) P.x
  have h_mem_hyp_1628 : ∀ l, Y l ∈ z.A := fun l ↦ by
    cases l with
    | inl t => exact hxA _
    | inr b => exact hxA _
  have h_step_hyp_16258 : ∀ s l, P.deriv_sum_eq_of_coeff_lem s (Y l) ∈ z.A := fun s l ↦ by
    cases l with
    | inl t => exact h_step_hyp_14090 _ _
    | inr b => exact h_step_hyp_14090 _ _
  have h_step_hyp_27842 : ∀ F : MvPolynomial (Fin P.n ⊕ Fin (P.M + 1)) ℤ,
      aeval (fun l ↦ z.val (Y l)) F = z.val (aeval Y F) := fun F ↦
    (mvpoly_poly_mem_lem_304 z Y h_mem_hyp_1628 F).2.symm
  have h_mem_hyp_1052 : ∀ F : MvPolynomial (Fin P.n ⊕ Fin (P.M + 1)) ℤ, aeval Y F ∈ z.A := fun F ↦
    (mvpoly_poly_mem_lem_304 z Y h_mem_hyp_1628 F).1
  let ψ : Fin (P.M + 1) → Option (Fin P.n) → Fin P.n ⊕ Fin (P.M + 1) := fun b o ↦
    o.elim (.inr b) .inl
  have hψ : ∀ b, Function.Injective (ψ b) := by
    intro b o o' h
    cases o <;> cases o' <;> simp_all [ψ]
  have h_step_hyp_22274 : ∀ b, Y ∘ ψ b = fun o ↦ o.elim (P.x b) (P.x ∘ T) := fun b ↦
    funext fun o ↦ by cases o <;> rfl
  choose R hRb h_step_hyp_14068 h_step_hyp_33862 using hR
  let ρ : Fin (P.M + 1) → MvPolynomial (Fin P.n ⊕ Fin (P.M + 1)) ℤ := fun b ↦ rename (ψ b) (R b)
  have h_lt_hyp_894 : ∀ b, aeval Y (ρ b) = 0 := fun b ↦ by
    change aeval Y (rename (ψ b) (R b)) = 0
    rw [aeval_rename, h_step_hyp_22274]
    exact h_step_hyp_14068 b
  have hdR : ∀ b, z.val (aeval (fun o : Option (Fin P.n) ↦ o.elim (P.x b) (P.x ∘ T))
      (pderiv none (R b))) ≠ 0 := by
    intro b
    have hw : (fun o : Option (Fin P.n) ↦ o.elim (P.x b) (P.x ∘ T)) =
        P.x ∘ fun o ↦ o.elim b T := funext fun o ↦ by cases o <;> rfl
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : aeval (fun o : Option (Fin P.n) ↦ o.elim (P.x b) (P.x ∘ T)) (pderiv none (R b)) =
        aeval P.x (rename (fun o : Option (Fin P.n) ↦ o.elim b T) (pderiv none (R b))) := by
      rw [aeval_rename, hw]
    have coeff_ne_zero_of_val_lem : aeval P.x (rename (fun o : Option (Fin P.n) ↦ o.elim b T) (pderiv none (R b))) ≠ 0 :=
      by rw [← matrix_linear_eq_of_mvpoly_poly_lem_12]; exact h_step_hyp_33862 b
    rw [matrix_linear_eq_of_mvpoly_poly_lem_12]
    refine polynomial_rings_ne_zero_lem_4 hz (h_step_hyp_15192 _) coeff_ne_zero_of_val_lem (artin_galois_prop_lem_1126 h2g (abelian_heights_prop_of_mvpoly_poly_lem_70 P.x ?_ coeff_ne_zero_of_val_lem))
    exact polynomial_rings_prop_of_mvpoly_poly_lem_1020 _ (deriv_prop_of_mvpoly_poly_lem_30 none (hRb b))
  choose num den hnum hden h_ne_zero_hyp_1164 hnd using fun β i ↦ hu β i
  let p : B × Fin P.n → MvPolynomial (Fin P.n ⊕ Fin (P.M + 1)) ℤ := fun k ↦
    rename (Sum.inr : Fin (P.M + 1) → Fin P.n ⊕ Fin (P.M + 1)) (num k.1 k.2)
  let q : B × Fin P.n → MvPolynomial (Fin P.n ⊕ Fin (P.M + 1)) ℤ := fun k ↦
    rename (Sum.inr : Fin (P.M + 1) → Fin P.n ⊕ Fin (P.M + 1)) (den k.1 k.2)
  have prop_fld_1074 : ∀ k, aeval Y (p k) = aeval P.x (num k.1 k.2) := fun k ↦ by
    change aeval Y (rename _ _) = _
    rw [aeval_rename]
    rfl
  have h_step_hyp_10548 : ∀ k, aeval Y (q k) = aeval P.x (den k.1 k.2) := fun k ↦ by
    change aeval Y (rename _ _) = _
    rw [aeval_rename]
    rfl
  have hcard : card (Fin P.n ⊕ Fin (P.M + 1)) + card (B × Fin P.n) ≤ 2 * (g + 1) ^ 4 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have h1 : card B * P.n ≤ g ^ 3 * (g + 1) := Nat.mul_le_mul hB (by omega)
    have h2 : g ^ 3 ≤ (g + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h3 : (g + 1) ^ 4 = (g + 1) ^ 3 * (g + 1) := by ring
    have h4 : 1 ≤ (g + 1) ^ 3 := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have hgg : g ≤ 2 * (g + 1) ^ 4 := by nlinarith [Nat.one_le_pow 4 (g + 1) (by omega)]
  have h_step_hyp_53074 : ∀ b, Bounded2 (2 ^ 2 ^ (2 * (g + 1) ^ 4)) (ρ b) := fun b ↦ by
    refine witt_subspace_prop_of_mvpoly_poly_lem_190 ?_ (polynomial_rings_prop_of_mvpoly_poly_lem_1020 _ (hRb b))
    have h1 : (g + 1) ^ 2 ≤ 2 * (g + 1) ^ 4 := by nlinarith [Nat.one_le_pow 2 (g + 1) (by omega)]
    have h2 : 2 * (g + 1) ^ 4 ≤ 2 ^ 2 * (g + 1) ^ 4 := by nlinarith
    have h3 : 2 * (g + 1) ^ 4 < 2 ^ (2 * (g + 1) ^ 4) := Nat.lt_two_pow_self
    have h4 : 2 ^ (2 * (g + 1) ^ 4) < 2 ^ 2 ^ (2 * (g + 1) ^ 4) :=
      Nat.pow_lt_pow_right (by norm_num) Nat.lt_two_pow_self
    omega
  have hpq : ∀ k, Bounded2 (2 * (g + 1) ^ 4) (p k) ∧ Bounded2 (2 * (g + 1) ^ 4) (q k) := fun k ↦
    ⟨witt_subspace_prop_of_mvpoly_poly_lem_190 hgg (polynomial_rings_prop_of_mvpoly_poly_lem_1020 _ (hnum k.1 k.2)),
      witt_subspace_prop_of_mvpoly_poly_lem_190 hgg (polynomial_rings_prop_of_mvpoly_poly_lem_1020 _ (hden k.1 k.2))⟩
  have polynomial_rings_eq_lem_1442 : ∀ k : B × Fin P.n, z.val (aeval P.x (den k.1 k.2)) ≠ 0 := fun k ↦
    polynomial_rings_ne_zero_lem_4 hz (h_step_hyp_15192 _) (h_ne_zero_hyp_1164 k.1 k.2)
      (artin_galois_prop_lem_1126 h_le_hyp_13138 (abelian_heights_prop_of_mvpoly_poly_lem_70 P.x (hden k.1 k.2) (h_ne_zero_hyp_1164 k.1 k.2)))
  have htan : Tangent2 ρ (fun l ↦ z.val (Y l)) (fun s l ↦ z.val (P.deriv_sum_eq_of_coeff_lem s (Y l))) := by
    refine ⟨fun i ↦ ?_, ?_, fun s t ↦ ?_, fun s i ↦ ?_⟩
    · rw [h_step_hyp_27842, h_lt_hyp_894, artin_galois_eq_zero_lem_6]
    · have hdiag : (Matrix.of fun i j ↦ aeval (fun l ↦ z.val (Y l)) (pderiv (Sum.inr j) (ρ i))) =
          Matrix.diagonal fun i ↦ z.val (aeval (fun o : Option (Fin P.n) ↦
            o.elim (P.x i) (P.x ∘ T)) (pderiv none (R i))) := by
        ext i j
        rw [Matrix.of_apply, Matrix.diagonal_apply]
        split_ifs with h
        · subst h
          change aeval (fun l ↦ z.val (Y l)) (pderiv (ψ i none) (rename (ψ i) (R i))) = _
          rw [pderiv_rename (hψ i), h_step_hyp_27842, aeval_rename, h_step_hyp_22274]
        · have h' : Sum.inr j ∉ (rename (ψ i) (R i)).vars := fun core_arithmetic_eq_lem_15176 ↦ by
            obtain ⟨o, -, ho⟩ := Finset.mem_image.1 (vars_rename _ _ core_arithmetic_eq_lem_15176)
            cases o with
            | none => exact h (Sum.inr_injective ho)
            | some t => exact Sum.inl_ne_inr ho
          change aeval (fun l ↦ z.val (Y l)) (pderiv (Sum.inr j) (rename (ψ i) (R i))) = 0
          rw [pderiv_eq_zero_of_notMem_vars h', map_zero]
      rw [hdiag, Matrix.det_diagonal]
      exact Finset.prod_ne_zero_iff.2 fun i _ ↦ hdR i
    · change z.val (P.deriv_sum_eq_of_coeff_lem s (P.x (T t))) = _
      rw [hD t s]
      by_cases h : s = t
      · subst h
        simp [tensor_liouville_eq_zero_lem_2]
      · simp [h, Ne.symm h, artin_galois_eq_zero_lem_6]
    · have hch := deriv_eq_of_mvpoly_poly_lem_214 (P.deriv_sum_eq_of_coeff_lem s) Y (ρ i)
      rw [h_lt_hyp_894, map_zero] at hch
      rw [← artin_galois_eq_zero_lem_6 z, hch, sum_mem_lem_4 z _ fun l ↦ mul_mem (h_mem_hyp_1052 _) (h_step_hyp_16258 s l)]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [artin_galois_mem_lem_24 z (h_mem_hyp_1052 _) (h_step_hyp_16258 s l), h_step_hyp_27842]
      exact mul_comm _ _
  have hquot : ∀ k, aeval (fun l ↦ z.val (Y l)) (q k) ≠ 0 ∧
      aeval (fun l ↦ z.val (Y l)) (q k) * z.val (u k.1 k.2) =
        aeval (fun l ↦ z.val (Y l)) (p k) := fun k ↦ by
    rw [h_step_hyp_27842, h_step_hyp_27842, h_step_hyp_10548, prop_fld_1074]
    refine ⟨polynomial_rings_eq_lem_1442 k, ?_⟩
    rw [← artin_galois_mem_lem_24 z (h_step_hyp_15192 _) (h_abs_le_hyp_170 _ _), hnd]
  have h_eq_hyp_7538 : ∀ s k, aeval (fun l ↦ z.val (Y l)) (q k) * z.val (P.deriv_sum_eq_of_coeff_lem s (u k.1 k.2)) =
      ∑ l, z.val (P.deriv_sum_eq_of_coeff_lem s (Y l)) * (aeval (fun l ↦ z.val (Y l)) (pderiv l (p k)) -
        aeval (fun l ↦ z.val (Y l)) (pderiv l (q k)) * z.val (u k.1 k.2)) := fun s k ↦ by
    have key := deriv_sum_eq_of_mvpoly_poly_lem_90 (P.deriv_sum_eq_of_coeff_lem s) Y (p k) (q k) (u k.1 k.2)
      (by rw [h_step_hyp_10548, prop_fld_1074]; exact hnd k.1 k.2)
    simp only [h_step_hyp_27842]
    rw [← artin_galois_mem_lem_24 z (h_mem_hyp_1052 _) (h_step_hyp_3954 _ _ _), key,
      sum_mem_lem_4 z _ fun l ↦ mul_mem (h_step_hyp_16258 s l) (sub_mem (h_mem_hyp_1052 _) (mul_mem (h_mem_hyp_1052 _) (h_abs_le_hyp_170 _ _)))]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [artin_galois_mem_lem_24 z (h_step_hyp_16258 s l) (sub_mem (h_mem_hyp_1052 _) (mul_mem (h_mem_hyp_1052 _) (h_abs_le_hyp_170 _ _))),
      artin_galois_mem_lem_14 z (h_mem_hyp_1052 _) (mul_mem (h_mem_hyp_1052 _) (h_abs_le_hyp_170 _ _)), artin_galois_mem_lem_24 z (h_mem_hyp_1052 _) (h_abs_le_hyp_170 _ _)]
  have h_step_hyp_18224 : ∀ β, matrixDetDef_4 (fun k : B × Fin P.n ↦ z.val (u k.1 k.2))
      (fun s k ↦ z.val (P.deriv_sum_eq_of_coeff_lem s (u k.1 k.2))) (fun s ↦ (β, s)) = z.val (P.matrixDetDef_90 (u β)) := by
    intro β
    change (Matrix.of fun s t ↦ z.val (P.deriv_sum_eq_of_coeff_lem s (u β t)) / z.val (u β t)).det = _
    rw [Pair.matrixDetDef_90, det_mem_of_matrix_lem_30 z _ fun i j ↦ ?_]
    · conv_rhs => rw [← Matrix.det_transpose]
      congr 1
      ext s t
      simp only [Matrix.transpose_apply, Matrix.map_apply, Matrix.of_apply]
      rw [div_eq_mul_inv, div_eq_mul_inv, artin_galois_mem_lem_24 z (h_step_hyp_3954 s β t) (h_step_hyp_10604 β t),
        (abs_ne_zero_lem z (h_abs_le_hyp_170 β t) (h_step_hyp_10604 β t) (hu0 β t)).2]
    · rw [Matrix.of_apply, div_eq_mul_inv]
      exact mul_mem (h_step_hyp_3954 j β i) (h_step_hyp_10604 β i)
  rcases hQ (2 * (g + 1) ^ 4) (Fin P.n) (Fin (P.M + 1)) (B × Fin P.n) ρ p q hcard h_step_hyp_53074 hpq F
    (fun l ↦ z.val (Y l)) (fun s l ↦ z.val (P.deriv_sum_eq_of_coeff_lem s (Y l)))
    (fun k : B × Fin P.n ↦ z.val (u k.1 k.2))
    (fun s (k : B × Fin P.n) ↦ z.val (P.deriv_sum_eq_of_coeff_lem s (u k.1 k.2))) htan hquot h_eq_hyp_7538 with hex | core_arithmetic_prop_lem_2620
  · exact Or.inl hex
  · refine Or.inr fun a b ↦ ?_
    have h := core_arithmetic_prop_lem_2620 (fun w s ↦ (a w, s)) (fun w s ↦ (b w, s)) (fun w ↦ by rw [h_step_hyp_18224]; exact h_lt_hyp_794 _)
      (fun w ↦ by rw [h_step_hyp_18224]; exact h_lt_hyp_794 _)
    have matrix_eq_lem_1888 : infPlaceFinPlaceDef_4 (matrixDetDef_4 (fun k : B × Fin P.n ↦ z.val (u k.1 k.2))
        (fun s k ↦ z.val (P.deriv_sum_eq_of_coeff_lem s (u k.1 k.2)))) (fun I s ↦ z.val (u (I s).1 (I s).2))
        (fun w s ↦ (a w, s)) (fun w s ↦ (b w, s)) =
        infPlaceFinPlaceDef_4 (fun β ↦ z.val (P.matrixDetDef_90 (u β))) (fun β i ↦ z.val (u β i)) a b := by
      simp only [infPlaceFinPlaceDef_4, h_step_hyp_18224]
    rw [← matrix_eq_lem_1888]
    refine h.trans (add_le_add ?_ le_rfl)
    set H := logHeight fun i ↦ z.val (P.x i) with h_step_hyp_47006
    have h_ne_zero_hyp_280 : 0 ≤ H := logHeight_nonneg _
    have h_log_height_hyp_42 : ∀ l, logHeight₁ (z.val (Y l)) ≤ H := fun l ↦ by
      cases l with
      | inl t => exact log_height_finrank_le_lem_36 z _
      | inr b => exact log_height_finrank_le_lem_36 z _
    have hsum : ∑ l, logHeight₁ (z.val (Y l)) ≤ ((P.n + (P.M + 1) : ℕ) : ℝ) * H := by
      calc ∑ l, logHeight₁ (z.val (Y l)) ≤ ∑ _l : Fin P.n ⊕ Fin (P.M + 1), H :=
            Finset.sum_le_sum fun l _ ↦ h_log_height_hyp_42 l
        _ = _ := by simp [Fintype.card_sum]
    have log_height_abs_le_lem : (P.n + (P.M + 1)) * (g + 1) ^ 2 ≤ 2 * (g + 1) ^ 4 + 1 := by
      have h1 : P.n + (P.M + 1) ≤ 2 * (g + 1) := by omega
      have h2 : (g + 1) ≤ (g + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
      have h3 : (g + 1) ^ 4 = (g + 1) ^ 2 * (g + 1) ^ 2 := by ring
      nlinarith [Nat.mul_le_mul_right ((g + 1) ^ 2) h1]
    have h_eq_hyp_6764 : ((P.n + (P.M + 1) : ℕ) : ℝ) * ((g : ℝ) + 1) ^ 2 ≤
        ((2 * (g + 1) ^ 4 : ℕ) : ℝ) + 1 := by exact_mod_cast log_height_abs_le_lem
    have hg : (0 : ℝ) < ((g : ℝ) + 1) ^ 2 := by positivity
    have hgs : (0 : ℝ) < ((2 * (g + 1) ^ 4 : ℕ) : ℝ) + 1 := by positivity
    calc (1 / (((2 * (g + 1) ^ 4 : ℕ) : ℝ) + 1)) * ∑ l, logHeight₁ (z.val (Y l))
        ≤ (1 / (((2 * (g + 1) ^ 4 : ℕ) : ℝ) + 1)) * (((P.n + (P.M + 1) : ℕ) : ℝ) * H) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ ≤ (1 / ((g : ℝ) + 1) ^ 2) * H := by
          rw [one_div_mul_eq_div, one_div_mul_eq_div, div_le_div_iff₀ hgs hg]
          nlinarith [mul_le_mul_of_nonneg_left h_eq_hyp_6764 h_ne_zero_hyp_280]

end Arithmetic2.PointBounds
