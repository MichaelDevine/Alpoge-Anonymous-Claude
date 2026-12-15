module
public import Proofs.ArtinGalois.ArtinGaloisNs1996ArtinGaloisEq
public import Proofs.PolynomialRings.ArtinGaloisNs1996ProdEq542

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.Dual
open MvPolynomial Filter Topology

namespace ArtinGaloisNs1996

variable [Algebra ArtinGaloisStruct462 ℂ] {g M : ℕ} {hM : 0 < M} {τ : Matrix (Fin g) (Fin g) ℂ} {E : Type} [Field E]
  [Algebra ArtinGaloisStruct462 E] {x : CoreArithmeticNs3768 g M → E} {J : Type} {z : J → Fin g → ℂ}

def mvpolyPolySuppDef_58 (hM : 0 < M) (D : ℕ) (P : MvPolynomial (CoreArithmeticNs3768 g M) ArtinGaloisStruct462) :
    MvPolynomial (CoreArithmeticNs3768 g M) ArtinGaloisStruct462 :=
  mvpolyPolyMvpolyDef_380 (fun _ => ()) (fun _ : Unit => IsMatrixLinearLtPred38 hM) (fun _ => D) P

theorem artin_galois_ne_zero_of_mvpoly_poly_lem_34 {K : Type} [Field K] [Algebra ArtinGaloisStruct462 K] (D : ℕ) (P : MvPolynomial (CoreArithmeticNs3768 g M) ArtinGaloisStruct462)
    (hD : P.totalDegree ≤ D) :
    (∀ y : CoreArithmeticNs3768 g M → K, y (IsMatrixLinearLtPred38 hM) ≠ 0 → aeval y (mvpolyPolySuppDef_58 hM D P) =
      y (IsMatrixLinearLtPred38 hM) ^ D * aeval (fun c => y c / y (IsMatrixLinearLtPred38 hM)) P) ∧
    (mvpolyPolySuppDef_58 hM D P).IsHomogeneous D := by
  obtain ⟨h1, -, h3⟩ := polynomial_rings_eq_lem_1266 (CoreArithmeticNs3768 g M) Unit ArtinGaloisStruct462 K (fun _ => ())
    (fun _ => IsMatrixLinearLtPred38 hM) (fun _ => D) P (fun _ => rfl)
    (fun m hm _ => (tot_deg_le_of_mvpoly_poly_lem_58 _ _ hm).trans hD)
  refine ⟨fun y hy => ?_, ?_⟩
  · have := h1 y fun _ => hy
    simp only [Finset.univ_unique, Finset.prod_singleton] at this
    exact this
  · have := h3
    simp only [Finset.univ_unique, Finset.sum_singleton] at this
    exact this

theorem polynomial_rings_iff_lem_186 (hx : IsMvpolyPolyMatrixIffPred τ hM x) (hz : ArtinGaloisNs2004 M τ z)
    (h0 : ∀ j, matrixDef_362 M τ (z j) (IsMatrixLinearLtPred38 hM) ≠ 0) (j : J)
    (P : MvPolynomial (CoreArithmeticNs3768 g M) ArtinGaloisStruct462) :
    aeval x P = 0 ↔ aeval (IsDiffMatrixMatrixEventuallyPred hM τ (z j)) P = 0 := by
  obtain ⟨hE, -⟩ := artin_galois_ne_zero_of_mvpoly_poly_lem_34 (hM := hM) (K := E) _ P le_rfl
  obtain ⟨hC, hhom⟩ := artin_galois_ne_zero_of_mvpoly_poly_lem_34 (hM := hM) (K := ℂ) _ P le_rfl
  have hx1 : aeval x (mvpolyPolySuppDef_58 hM P.totalDegree P) = aeval x P := by
    rw [hE x (by rw [hx.2.1]; exact one_ne_zero)]
    simp [hx.2.1]
  have hrel := hx.2.2 _ _ hhom
  rw [artin_galois_iff_of_mvpoly_poly_lem_50, hx1] at hrel
  have h_step_hyp_364 := hC (fun c => matrixDef_362 M τ (z j) c) (h0 j)
  constructor
  · intro h
    have := hrel.1 h (z j)
    rw [h_step_hyp_364] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (h0 j))
  · intro h
    refine hrel.2 fun w => ?_
    rcases hz (rename (fun c => (j, c)) (mvpolyPolySuppDef_58 hM P.totalDegree P)) with h' | h'
    · simpa [aeval_rename, Function.comp_def, matrixDef_36] using h' fun _ => w
    · exfalso
      apply h'
      simp only [aeval_rename, Function.comp_def, matrixDef_36]
      rw [h_step_hyp_364]
      exact mul_eq_zero_of_right _ h

theorem mvpoly_poly_eq_lem_198 (hx : IsMvpolyPolyMatrixIffPred τ hM x) (hz : ArtinGaloisNs2004 M τ z)
    (h0 : ∀ j, matrixDef_362 M τ (z j) (IsMatrixLinearLtPred38 hM) ≠ 0) (j : J) :
    ∃ ev : E →ₐ[ArtinGaloisStruct462] ℂ, ∀ P : MvPolynomial (CoreArithmeticNs3768 g M) ArtinGaloisStruct462, ev (aeval x P) = aeval (IsDiffMatrixMatrixEventuallyPred hM τ (z j)) P :=
  artin_galois_eq_of_mvpoly_poly_lem_56 x hx.1 _ (polynomial_rings_iff_lem_186 hx hz h0 j)

theorem artin_galois_prop_of_mvpoly_poly_lem_404 (hx : IsMvpolyPolyMatrixIffPred τ hM x) {w : Fin g → ℂ}
    (hw : matrixDef_362 M τ w (IsMatrixLinearLtPred38 hM) ≠ 0) {ev : E →ₐ[ArtinGaloisStruct462] ℂ}
    (matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ P : MvPolynomial (CoreArithmeticNs3768 g M) ArtinGaloisStruct462, ev (aeval x P) = aeval (IsDiffMatrixMatrixEventuallyPred hM τ w) P) : CombinatoricsGraphAnalyticNs τ x w ev := by
  unfold CombinatoricsGraphAnalyticNs IsAbelianHeightsExistsPred10
  refine ⟨matrixDef_362 M τ w (IsMatrixLinearLtPred38 hM), funext fun c => ?_⟩
  have := matrix_linear_eq_of_mvpoly_poly_lem_12 (X c)
  rw [aeval_X, aeval_X] at this
  show _ = matrixDef_362 M τ w (IsMatrixLinearLtPred38 hM) * ev (x c)
  rw [this, IsDiffMatrixMatrixEventuallyPred]
  field_simp

theorem artin_galois_prop_of_mvpoly_poly_lem_156 (hx : IsMvpolyPolyMatrixIffPred τ hM x) (hτ : SchemesCurvesNs270 τ)
    (coeff_ne_zero_of_val_lem : ∀ w, matrixDef_362 M τ w ≠ 0) (h_cont_eq_hyp : DenseRange (convex_measure_exists_lem_240 τ))
    (hd : ∀ c : CoreArithmeticNs3768 g M, Differentiable ℂ fun w => matrixDef_362 M τ w c)
    [Fintype J] [DecidableEq J] (hz : ArtinGaloisNs2004 M τ z)
    (h0 : ∀ j, matrixDef_362 M τ (z j) (IsMatrixLinearLtPred38 hM) ≠ 0) (j : J) {n : ℕ}
    (A : Fin n → MvPolynomial {p : J × CoreArithmeticNs3768 g M // p.1 ≠ j} ArtinGaloisStruct462)
    (P : Fin n → MvPolynomial (CoreArithmeticNs3768 g M) ArtinGaloisStruct462) (hP : LinearIndependent ArtinGaloisStruct462 fun i => aeval x (P i))
    (hsum : ∑ i, aeval (fun p : {p : J × CoreArithmeticNs3768 g M // p.1 ≠ j} => IsDiffMatrixMatrixEventuallyPred hM τ (z p.1.1) p.1.2) (A i) *
      aeval (IsDiffMatrixMatrixEventuallyPred hM τ (z j)) (P i) = 0) (i : Fin n) :
    aeval (fun p : {p : J × CoreArithmeticNs3768 g M // p.1 ≠ j} => IsDiffMatrixMatrixEventuallyPred hM τ (z p.1.1) p.1.2) (A i) = 0 := by
  set c0 := IsMatrixLinearLtPred38 (g := g) hM with hc0
  set D := ∑ k, (P k).totalDegree
  set D' := ∑ k, (A k).totalDegree
  let h_ne_hyp_348 : {p : J × CoreArithmeticNs3768 g M // p.1 ≠ j} → {b : J // b ≠ j} := fun p => ⟨p.1.1, p.2⟩
  let h_step_hyp_42044 : {b : J // b ≠ j} → {p : J × CoreArithmeticNs3768 g M // p.1 ≠ j} := fun b => ⟨(b.1, c0), b.2⟩
  let ConvexMeasureNs736 : Fin n → MvPolynomial (CoreArithmeticNs3768 g M) ArtinGaloisStruct462 := fun k => mvpolyPolySuppDef_58 hM D (P k)
  let h_eq_hyp_9084 : Fin n → MvPolynomial {p : J × CoreArithmeticNs3768 g M // p.1 ≠ j} ArtinGaloisStruct462 :=
    fun k => mvpolyPolyMvpolyDef_380 h_ne_hyp_348 h_step_hyp_42044 (fun _ => D') (A k)
  have h_eq_hyp_7458 : ∀ k, (P k).totalDegree ≤ D := fun k =>
    Finset.single_le_sum (f := fun k => (P k).totalDegree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
  have hDA : ∀ k, ∀ m ∈ (A k).support, ∀ b, mvpolyPolySumDef_10 h_ne_hyp_348 b m ≤ D' := fun k m hm b =>
    (tot_deg_le_of_mvpoly_poly_lem_58 h_ne_hyp_348 b hm).trans
      (Finset.single_le_sum (f := fun k => (A k).totalDegree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k))
  have hA := fun k => polynomial_rings_eq_lem_1266 _ _ ArtinGaloisStruct462 ℂ h_ne_hyp_348 h_step_hyp_42044 (fun _ => D') (A k) (fun _ => rfl) (hDA k)
  have h_step_hyp_17798 : ∀ k, aeval (fun p : {p : J × CoreArithmeticNs3768 g M // p.1 ≠ j} => matrixDef_362 M τ (z p.1.1) p.1.2) (h_eq_hyp_9084 k) =
      (∏ b : {b : J // b ≠ j}, matrixDef_362 M τ (z b.1) c0 ^ D') *
        aeval (fun p : {p : J × CoreArithmeticNs3768 g M // p.1 ≠ j} => IsDiffMatrixMatrixEventuallyPred hM τ (z p.1.1) p.1.2) (A k) :=
    fun k => (hA k).1 _ fun b => h0 b.1
  have h_step_hyp_25710 : ∀ k (w : Fin g → ℂ), matrixDef_362 M τ w c0 ≠ 0 →
      aeval (fun c => matrixDef_362 M τ w c) (ConvexMeasureNs736 k) = matrixDef_362 M τ w c0 ^ D * aeval (IsDiffMatrixMatrixEventuallyPred hM τ w) (P k) :=
    fun k w hw => (artin_galois_ne_zero_of_mvpoly_poly_lem_34 (K := ℂ) D (P k) (h_eq_hyp_7458 k)).1 _ hw
  have hPx : ∀ k, aeval x (ConvexMeasureNs736 k) = aeval x (P k) := fun k => by
    rw [(artin_galois_ne_zero_of_mvpoly_poly_lem_34 (K := E) D (P k) (h_eq_hyp_7458 k)).1 x (by rw [hx.2.1]; exact one_ne_zero)]
    simp [hx.2.1]
  have h_step_hyp_59982 : ∀ k, (ConvexMeasureNs736 k).IsHomogeneous D := fun k => (artin_galois_ne_zero_of_mvpoly_poly_lem_34 (K := ℂ) D (P k) (h_eq_hyp_7458 k)).2
  let G : MvPolynomial (J × CoreArithmeticNs3768 g M) ArtinGaloisStruct462 :=
    ∑ k, rename Subtype.val (h_eq_hyp_9084 k) * rename (fun c => (j, c)) (ConvexMeasureNs736 k)
  have h_eq_hyp_838 : ∀ w : J → Fin g → ℂ, aeval (matrixDef_36 M τ w) G = ∑ k,
      aeval (fun p : {p : J × CoreArithmeticNs3768 g M // p.1 ≠ j} => matrixDef_362 M τ (w p.1.1) p.1.2) (h_eq_hyp_9084 k) *
        aeval (fun c => matrixDef_362 M τ (w j) c) (ConvexMeasureNs736 k) := fun w => by
    simp only [G, map_sum, map_mul, aeval_rename]
    rfl
  have hG : ∀ w, aeval (matrixDef_36 M τ w) G = 0 := by
    refine (hz G).resolve_right (not_not.2 ?_)
    rw [h_eq_hyp_838]
    have : ∀ k, aeval (fun p : {p : J × CoreArithmeticNs3768 g M // p.1 ≠ j} => matrixDef_362 M τ (z p.1.1) p.1.2) (h_eq_hyp_9084 k) *
        aeval (fun c => matrixDef_362 M τ (z j) c) (ConvexMeasureNs736 k) =
        ((∏ b : {b : J // b ≠ j}, matrixDef_362 M τ (z b.1) c0 ^ D') * matrixDef_362 M τ (z j) c0 ^ D) *
          (aeval (fun p : {p : J × CoreArithmeticNs3768 g M // p.1 ≠ j} => IsDiffMatrixMatrixEventuallyPred hM τ (z p.1.1) p.1.2) (A k) *
            aeval (IsDiffMatrixMatrixEventuallyPred hM τ (z j)) (P k)) := fun k => by
      rw [h_step_hyp_17798 k, h_step_hyp_25710 k (z j) (h0 j)]
      ring
    rw [Finset.sum_congr rfl fun k _ => this k, ← Finset.mul_sum, hsum, mul_zero]
  have h_step_hyp_50694 : ∀ q : {b : J // b ≠ j} → (Fin g ⊕ Fin g → ℚ), ∀ k,
      aeval (fun p : {p : J × CoreArithmeticNs3768 g M // p.1 ≠ j} => matrixDef_362 M τ (convex_measure_exists_lem_240 τ (q (h_ne_hyp_348 p))) p.1.2) (h_eq_hyp_9084 k) =
        0 := by
    intro q
    have hq := fun b => hτ.2 M (q b) hM
    simp only [IsAbelianHeightsExistsPred10] at hq
    choose y κ h_step_hyp_2652 using hq
    have hκ : ∀ b, κ b ≠ 0 := fun b hb => coeff_ne_zero_of_val_lem (convex_measure_exists_lem_240 τ (q b)) (by rw [h_step_hyp_2652 b, hb, zero_smul])
    let α : Fin n → ArtinGaloisStruct462 := fun k => aeval (fun p : {p : J × CoreArithmeticNs3768 g M // p.1 ≠ j} => y (h_ne_hyp_348 p) p.1.2) (h_eq_hyp_9084 k)
    have nat_deg_eq_of_mvpoly_poly_lem_12 : ∀ k, aeval (fun p : {p : J × CoreArithmeticNs3768 g M // p.1 ≠ j} =>
        matrixDef_362 M τ (convex_measure_exists_lem_240 τ (q (h_ne_hyp_348 p))) p.1.2) (h_eq_hyp_9084 k) = (∏ b, κ b ^ D') * algebraMap ArtinGaloisStruct462 ℂ (α k) := fun k => by
      have e : (fun p : {p : J × CoreArithmeticNs3768 g M // p.1 ≠ j} => matrixDef_362 M τ (convex_measure_exists_lem_240 τ (q (h_ne_hyp_348 p))) p.1.2) =
          fun p => κ (h_ne_hyp_348 p) * (algebraMap ArtinGaloisStruct462 ℂ ∘ fun p => y (h_ne_hyp_348 p) p.1.2) p := by
        funext p
        rw [h_step_hyp_2652]
        rfl
      rw [e, (hA k).2.1 κ (algebraMap ArtinGaloisStruct462 ℂ ∘ fun p => y (h_ne_hyp_348 p) p.1.2), aeval_algebraMap_apply]
    have h_step_hyp_1454 : ∀ polynomial_rings_lt_lem_158 : Fin g → ℂ,
        ∑ k, algebraMap ArtinGaloisStruct462 ℂ (α k) * aeval (fun c => matrixDef_362 M τ polynomial_rings_lt_lem_158 c) (ConvexMeasureNs736 k) = 0 := by
      intro polynomial_rings_lt_lem_158
      let w : J → Fin g → ℂ := fun b' => if h : b' = j then polynomial_rings_lt_lem_158 else convex_measure_exists_lem_240 τ (q ⟨b', h⟩)
      have := hG w
      rw [h_eq_hyp_838] at this
      have primeSpectrumIdealPrimeSpectrumDef_10 : (fun p : {p : J × CoreArithmeticNs3768 g M // p.1 ≠ j} => matrixDef_362 M τ (w p.1.1) p.1.2) =
          fun p => matrixDef_362 M τ (convex_measure_exists_lem_240 τ (q (h_ne_hyp_348 p))) p.1.2 := funext fun p => by
        show matrixDef_362 M τ (w p.1.1) p.1.2 = matrixDef_362 M τ (convex_measure_exists_lem_240 τ (q ⟨p.1.1, p.2⟩)) p.1.2
        rw [show w p.1.1 = convex_measure_exists_lem_240 τ (q ⟨p.1.1, p.2⟩) from dif_neg p.2]
      have e2 : w j = polynomial_rings_lt_lem_158 := by simp [w]
      simp only [primeSpectrumIdealPrimeSpectrumDef_10, nat_deg_eq_of_mvpoly_poly_lem_12, e2, mul_assoc] at this
      rw [← Finset.mul_sum] at this
      exact (mul_eq_zero.1 this).resolve_left (Finset.prod_ne_zero_iff.2 fun b _ => pow_ne_zero _ (hκ b))
    let Q : MvPolynomial (CoreArithmeticNs3768 g M) ArtinGaloisStruct462 := ∑ k, α k • ConvexMeasureNs736 k
    have h_step_hyp_27498 : Q ∈ mvpolyPolyIdealDef_176 ArtinGaloisStruct462 (algebraMap ArtinGaloisStruct462 ℂ) τ M := (artin_galois_iff_of_mvpoly_poly_lem_50 Q).2 fun polynomial_rings_lt_lem_158 => by
      simp only [Q, map_sum, map_smul]
      simp only [Algebra.smul_def]
      exact h_step_hyp_1454 polynomial_rings_lt_lem_158
    have h_eq_hyp_6266 : Q.IsHomogeneous D :=
      IsHomogeneous.sum _ _ _ fun k _ => by rw [smul_eq_C_mul]; exact (h_step_hyp_59982 k).C_mul _
    have hQx : aeval x Q = 0 := (hx.2.2 Q D h_eq_hyp_6266).2 h_step_hyp_27498
    have hα : ∀ k, α k = 0 := by
      refine Fintype.linearIndependent_iff.1 hP α ?_
      simpa [Q, map_sum, map_smul, hPx] using hQx
    intro k
    rw [nat_deg_eq_of_mvpoly_poly_lem_12 k, hα k, map_zero, mul_zero]
  have core_arithmetic_eq_lem_7230 : ∀ k (v : {b : J // b ≠ j} → Fin g → ℂ),
      aeval (fun p : {p : J × CoreArithmeticNs3768 g M // p.1 ≠ j} => matrixDef_362 M τ (v (h_ne_hyp_348 p)) p.1.2) (h_eq_hyp_9084 k) = 0 := by
    intro k
    have hp : ∀ p : {p : J × CoreArithmeticNs3768 g M // p.1 ≠ j},
        Differentiable ℂ fun v : {b : J // b ≠ j} → Fin g → ℂ => matrixDef_362 M τ (v (h_ne_hyp_348 p)) p.1.2 := fun p => by
      have h1 : Differentiable ℂ fun v : {b : J // b ≠ j} → Fin g → ℂ => v (h_ne_hyp_348 p) := differentiable_apply _
      exact (hd p.1.2).comp h1
    have hcont : Continuous fun v : {b : J // b ≠ j} → Fin g → ℂ =>
        aeval (fun p : {p : J × CoreArithmeticNs3768 g M // p.1 ≠ j} => matrixDef_362 M τ (v (h_ne_hyp_348 p)) p.1.2) (h_eq_hyp_9084 k) :=
      (diff_eq_of_mvpoly_poly_lem (X := {b : J // b ≠ j} → Fin g → ℂ)
        (fun p v => matrixDef_362 M τ (v (h_ne_hyp_348 p)) p.1.2) hp (h_eq_hyp_9084 k)).continuous
    have hD : DenseRange fun q : {b : J // b ≠ j} → (Fin g ⊕ Fin g → ℚ) => fun b => convex_measure_exists_lem_240 τ (q b) :=
      DenseRange.piMap fun _ => h_cont_eq_hyp
    intro v
    exact congrFun (hD.equalizer hcont continuous_const (funext fun q => h_step_hyp_50694 q k)) v
  have := (core_arithmetic_eq_lem_7230 i fun b => z b.1 :
    aeval (fun p : {p : J × CoreArithmeticNs3768 g M // p.1 ≠ j} => matrixDef_362 M τ (z p.1.1) p.1.2) (h_eq_hyp_9084 i) = 0)
  rw [h_step_hyp_17798 i] at this
  exact (mul_eq_zero.1 this).resolve_left (Finset.prod_ne_zero_iff.2 fun b _ => pow_ne_zero _ (h0 b.1))

theorem artin_galois_prop_lem_8 (hx : IsMvpolyPolyMatrixIffPred τ hM x) (hτ : SchemesCurvesNs270 τ)
    (coeff_ne_zero_of_val_lem : ∀ w, matrixDef_362 M τ w ≠ 0) (h_cont_eq_hyp : DenseRange (convex_measure_exists_lem_240 τ))
    (hd : ∀ c : CoreArithmeticNs3768 g M, Differentiable ℂ fun w => matrixDef_362 M τ w c)
    [Fintype J] [DecidableEq J] (hz : ArtinGaloisNs2004 M τ z)
    (h0 : ∀ j, matrixDef_362 M τ (z j) (IsMatrixLinearLtPred38 hM) ≠ 0) (ev : J → E →ₐ[ArtinGaloisStruct462] ℂ)
    (matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ j (P : MvPolynomial (CoreArithmeticNs3768 g M) ArtinGaloisStruct462), ev j (aeval x P) = aeval (IsDiffMatrixMatrixEventuallyPred hM τ (z j)) P) :
    PolynomialRingsNs88 (E := fun _ : J => E) ev := by
  intro j n a ha
  set Φ : MvPolynomial {p : J × CoreArithmeticNs3768 g M // p.1 ≠ j} ArtinGaloisStruct462 →ₐ[ArtinGaloisStruct462] ℂ :=
    aeval fun p => IsDiffMatrixMatrixEventuallyPred hM τ (z p.1.1) p.1.2 with hΦ
  have hK : IntermediateField.adjoin ArtinGaloisStruct462 (⋃ (j' : J) (_ : j' ≠ j), Set.range (ev j')) ≤
      IntermediateField.adjoin ArtinGaloisStruct462 (Set.range Φ) := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ hu
    simp only [Set.mem_iUnion, Set.mem_range] at hu
    obtain ⟨j', hj', y, rfl⟩ := hu
    obtain ⟨P, Q, rfl⟩ := mvpoly_poly_eq_lem_2038 x hx.1 y
    rw [map_div₀, matrix_linear_eq_of_mvpoly_poly_lem_12, matrix_linear_eq_of_mvpoly_poly_lem_12]
    refine div_mem (IntermediateField.subset_adjoin _ _
      ⟨rename (fun c => (⟨(j', c), hj'⟩ : {p : J × CoreArithmeticNs3768 g M // p.1 ≠ j})) P, ?_⟩)
      (IntermediateField.subset_adjoin _ _
        ⟨rename (fun c => (⟨(j', c), hj'⟩ : {p : J × CoreArithmeticNs3768 g M // p.1 ≠ j})) Q, ?_⟩) <;>
      rw [hΦ, aeval_rename] <;> rfl
  rw [Fintype.linearIndependent_iff]
  intro cf hcf
  have hrep : ∀ k, ∃ A B, (cf k : ℂ) = Φ A / Φ B ∧ Φ B ≠ 0 := fun k => by
    obtain ⟨A, B, h⟩ := artin_galois_exists_of_mvpoly_poly_lem_28 Φ (hK (cf k).2)
    by_cases hB : Φ B = 0
    · exact ⟨0, 1, by rw [h, hB, div_zero, map_zero, zero_div], by rw [map_one]; exact one_ne_zero⟩
    · exact ⟨A, B, h, hB⟩
  choose A B hAB hB0 using hrep
  have h_exists_hyp : ∀ k, ∃ P Q : MvPolynomial (CoreArithmeticNs3768 g M) ArtinGaloisStruct462,
      a k = aeval x P / aeval x Q ∧ aeval x Q ≠ 0 := fun k => by
    obtain ⟨P, Q, h⟩ := mvpoly_poly_eq_lem_2038 x hx.1 (a k)
    refine ⟨P, Q, h, fun hQ => ha.ne_zero k ?_⟩
    rw [h, hQ, div_zero]
  choose P Q hPQ h_ne_zero_hyp_604 using h_exists_hyp
  set d : E := ∏ l, aeval x (Q l) with h_abs_hyp_130
  set h_le_hyp_2858 : ℂ := ∏ l, Φ (B l) with h_step_hyp_27202
  have core_arithmetic_exists_lem_828 : d ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => h_ne_zero_hyp_604 l
  have h_ne_zero_hyp_488 : h_le_hyp_2858 ≠ 0 := Finset.prod_ne_zero_iff.2 fun l _ => hB0 l
  let P' : Fin n → MvPolynomial (CoreArithmeticNs3768 g M) ArtinGaloisStruct462 := fun k => P k * ∏ l ∈ Finset.univ.erase k, Q l
  let A' : Fin n → MvPolynomial {p : J × CoreArithmeticNs3768 g M // p.1 ≠ j} ArtinGaloisStruct462 :=
    fun k => A k * ∏ l ∈ Finset.univ.erase k, B l
  have hP' : ∀ k, aeval x (P' k) = a k * d := fun k => by
    simp only [P', map_mul, map_prod, hPQ k, h_abs_hyp_130]
    rw [← Finset.mul_prod_erase Finset.univ (fun l => aeval x (Q l)) (Finset.mem_univ k)]
    field_simp [h_ne_zero_hyp_604 k]
  have hA' : ∀ k, Φ (A' k) = cf k * h_le_hyp_2858 := fun k => by
    simp only [A', map_mul, map_prod, hAB k, h_step_hyp_27202]
    rw [← Finset.mul_prod_erase Finset.univ (fun l => Φ (B l)) (Finset.mem_univ k)]
    field_simp [hB0 k]
  have matrixLinearDef_1242 : LinearIndependent ArtinGaloisStruct462 fun k => aeval x (P' k) := by
    rw [Fintype.linearIndependent_iff] at ha ⊢
    intro c hc
    apply ha c
    simp only [hP', ← smul_mul_assoc, ← Finset.sum_mul] at hc
    exact (mul_eq_zero.1 hc).resolve_right core_arithmetic_exists_lem_828
  have h2 : ∑ k, (cf k : ℂ) * ev j (a k) = 0 := by
    simpa only [Function.comp_apply, IntermediateField.smul_def, smul_eq_mul] using hcf
  have hsum : ∑ k, Φ (A' k) * aeval (IsDiffMatrixMatrixEventuallyPred hM τ (z j)) (P' k) = 0 := by
    have h1 : ∀ k, aeval (IsDiffMatrixMatrixEventuallyPred hM τ (z j)) (P' k) = ev j (a k) * ev j d := fun k => by
      rw [← matrix_linear_eq_of_mvpoly_poly_lem_12, hP', map_mul]
    simp only [hA', h1]
    calc ∑ k, (cf k : ℂ) * h_le_hyp_2858 * (ev j (a k) * ev j d)
        = (h_le_hyp_2858 * ev j d) * ∑ k, (cf k : ℂ) * ev j (a k) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ = 0 := by rw [h2, mul_zero]
  intro k
  have := artin_galois_prop_of_mvpoly_poly_lem_156 hx hτ coeff_ne_zero_of_val_lem h_cont_eq_hyp hd hz h0 j A' P' matrixLinearDef_1242 hsum k
  rw [← hΦ, hA' k] at this
  exact Subtype.ext ((mul_eq_zero.1 this).resolve_right h_ne_zero_hyp_488)

end ArtinGaloisNs1996

open ArtinGaloisNs1996 in
public theorem artin_galois_eq_lem_9820 : IsCoreArithmeticEqPred184 := by
  intro h_step_hyp_15638 _ g M hM τ hEven hτ E _ _ x hx
  obtain ⟨coeff_ne_zero_of_val_lem, -, -, h_cont_eq_hyp, -, hdc⟩ := h_step_hyp_15638 g M hM τ hEven hτ
  refine ⟨artin_galois_prop_lem_1762 x hx.1, fun J _ => ?_⟩
  classical
  filter_upwards [artin_galois_eventually_of_diff_matrix_lem (J := J) τ fun c => (hdc c).1] with z hz
  have h0 : ∀ j, matrixDef_362 M τ (z j) (IsMatrixLinearLtPred38 hM) ≠ 0 := fun j => hz.artin_galois_ne_zero_of_matrix_lem (hdc _).2 j
  choose ev matrix_linear_eq_of_mvpoly_poly_lem_12 using fun j => mvpoly_poly_eq_lem_198 hx hz h0 j
  exact ⟨ev, fun j => artin_galois_prop_of_mvpoly_poly_lem_404 hx (h0 j) (matrix_linear_eq_of_mvpoly_poly_lem_12 j),
    artin_galois_prop_lem_8 hx hτ coeff_ne_zero_of_val_lem h_cont_eq_hyp (fun c => (hdc c).1) hz h0 ev matrix_linear_eq_of_mvpoly_poly_lem_12⟩

end Arithmetic2.AbelianHeights.Dual
