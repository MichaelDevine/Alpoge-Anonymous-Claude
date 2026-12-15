module

public import Proofs.ConvexMeasure.ConeConvexMeasureEq
public import Proofs.CoreArithmetic.CoreArithmeticNs1302WittSubspaceMatrix
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
public import Mathlib.NumberTheory.Padics.RingHoms

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666

def matrixDef_646 {R κ Δ τ : Type} [CommRing R] [Fintype Δ] (e : κ × Δ → τ) (g : Matrix Δ Δ R) (X : τ → R) :
    τ → R := by
  classical
  exact fun t => if h : ∃ x, e x = t then ∑ d, g h.choose.2 d * X (e (h.choose.1, d)) else X t

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W}

namespace CoreArithmeticNs1302

theorem sum_eq_of_matrix_inj_lem {R κ Δ τ : Type} [CommRing R] [Fintype Δ] {e : κ × Δ → τ} (he : Function.Injective e)
    (g : Matrix Δ Δ R) (X : τ → R) (k : κ) (d : Δ) :
    matrixDef_646 e g X (e (k, d)) = ∑ d', g d d' * X (e (k, d')) := by
  have h : ∃ x, e x = e (k, d) := ⟨(k, d), rfl⟩
  have hc : h.choose = (k, d) := he h.choose_spec
  simp only [matrixDef_646]
  rw [dif_pos h, hc]

theorem core_arithmetic_eq_of_matrix_lem_110 {R κ Δ τ : Type} [CommRing R] [Fintype Δ] (e : κ × Δ → τ) (g : Matrix Δ Δ R)
    (X : τ → R) {t : τ} (ht : ¬∃ x, e x = t) : matrixDef_646 e g X t = X t := by
  simp only [matrixDef_646]
  rw [dif_neg ht]

theorem core_arithmetic_eq_of_matrix_inj_lem_4 {R κ Δ τ : Type} [CommRing R] [Fintype Δ] {e : κ × Δ → τ} (he : Function.Injective e)
    (g h : Matrix Δ Δ R) (X : τ → R) : matrixDef_646 e (g * h) X = matrixDef_646 e g (matrixDef_646 e h X) := by
  funext t
  by_cases ht : ∃ x, e x = t
  · obtain ⟨⟨k, d⟩, rfl⟩ := ht
    simp only [sum_eq_of_matrix_inj_lem he, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  · rw [core_arithmetic_eq_of_matrix_lem_110 e _ _ ht, core_arithmetic_eq_of_matrix_lem_110 e _ _ ht, core_arithmetic_eq_of_matrix_lem_110 e _ _ ht]

theorem matrix_eq_of_inj_lem_6 {R κ Δ τ : Type} [CommRing R] [Fintype Δ] [DecidableEq Δ] {e : κ × Δ → τ}
    (he : Function.Injective e) (X : τ → R) : matrixDef_646 e (1 : Matrix Δ Δ R) X = X := by
  funext t
  by_cases ht : ∃ x, e x = t
  · obtain ⟨⟨k, d⟩, rfl⟩ := ht
    rw [sum_eq_of_matrix_inj_lem he]
    simp [Matrix.one_apply]
  · exact core_arithmetic_eq_of_matrix_lem_110 e _ _ ht

theorem matrix_eq_of_inj_lem_10 {R κ Δ τ : Type} [CommRing R] [Fintype Δ] [DecidableEq Δ] {e : κ × Δ → τ}
    (he : Function.Injective e) (α γ : Δ) (c : R) (X : τ → R) (k : κ) (d : Δ) :
    matrixDef_646 e (Matrix.transvection α γ c) X (e (k, d)) =
      if d = α then X (e (k, α)) + c * X (e (k, γ)) else X (e (k, d)) := by
  rw [sum_eq_of_matrix_inj_lem he]
  split_ifs with hd
  · rw [hd]
    have h := Matrix.transvection_mul_apply_same (i := α) (j := γ) () c (Matrix.of fun d' (_ : Unit) => X (e (k, d')))
    simpa only [Matrix.mul_apply, Matrix.of_apply] using h
  · have h := Matrix.transvection_mul_apply_of_ne (i := α) (j := γ) d () hd c (Matrix.of fun d' (_ : Unit) => X (e (k, d')))
    simpa only [Matrix.mul_apply, Matrix.of_apply] using h

def matrixInjDef_2 {R κ Δ τ : Type} [CommRing R] [Fintype Δ] [DecidableEq Δ] {e : κ × Δ → τ}
    (he : Function.Injective e) (g h : Matrix Δ Δ R) (hgh : g * h = 1) (h_eq_hyp_9086 : h * g = 1) :
    (τ → R) ≃ (τ → R) where
  toFun := matrixDef_646 e g
  invFun := matrixDef_646 e h
  left_inv X := by
    show matrixDef_646 e h (matrixDef_646 e g X) = X
    rw [← core_arithmetic_eq_of_matrix_inj_lem_4 he, h_eq_hyp_9086, matrix_eq_of_inj_lem_6 he]
  right_inv X := by
    show matrixDef_646 e g (matrixDef_646 e h X) = X
    rw [← core_arithmetic_eq_of_matrix_inj_lem_4 he, hgh, matrix_eq_of_inj_lem_6 he]

def mvpolyPolyDef_60 {R τ : Type} [CommRing R] [DecidableEq τ] {a b : τ} (hab : a ≠ b) (c : R) :
    (τ → R) ≃ (τ → R) where
  toFun x := Function.update x a (x a + c * x b)
  invFun x := Function.update x a (x a - c * x b)
  left_inv x := by
    funext j
    rcases eq_or_ne j a with rfl | hj
    · simp [Function.update_of_ne hab.symm]
    · simp [Function.update_of_ne hj]
  right_inv x := by
    funext j
    rcases eq_or_ne j a with rfl | hj
    · simp [Function.update_of_ne hab.symm]
    · simp [Function.update_of_ne hj]

theorem core_arithmetic_eq_of_matrix_inj_lem_2 {n : ℕ} {κ Δ τ : Type} [Fintype Δ] [DecidableEq Δ] [Fintype τ] [DecidableEq τ]
    {e : κ × Δ → τ} (he : Function.Injective e) {g h : Matrix Δ Δ (ZMod (p ^ n))} (hgh : g * h = 1)
    (h_eq_hyp_9086 : h * g = 1) {G : towerBound → τ → ZMod (p ^ n)} (hG : MatrixLinearNs1134 G) : MatrixLinearNs1134 fun ω => matrixDef_646 e g (G ω) := by
  have h' : MatrixLinearNs1134 fun ω => matrixInjDef_2 he g h hgh h_eq_hyp_9086 (G ω) := hG.comp (convex_measure_eq_lem_4216 _)
  exact h'

theorem matrix_zmod_eq_of_inj_lem_4 (S : WittSubspaceNs1120 D) {n : ℕ} {κ Δ τ : Type} [Fintype Δ] [DecidableEq Δ] [Fintype τ]
    [DecidableEq τ] {e : κ × Δ → τ} (he : Function.Injective e) {A : τ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ t, AnalyticZeroFree.ConvexMeasureNs1910 n (A t)) (d : Δ → (ZMod (p ^ n))ˣ) {F : towerBound → τ → ZMod (p ^ n)} (hF : MatrixLinearNs1134 F) :
    AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n A (fun ω => matrixDef_646 e (Matrix.diagonal fun i => (d i : ZMod (p ^ n))) (F ω)) =
      AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n A F := by
  have hu : ∀ t, ∃ u : (ZMod (p ^ n))ˣ, ∀ X : τ → ZMod (p ^ n),
      matrixDef_646 e (Matrix.diagonal fun i => (d i : ZMod (p ^ n))) X t = u * X t := by
    intro t
    by_cases ht : ∃ x, e x = t
    · obtain ⟨⟨k, j⟩, rfl⟩ := ht
      refine ⟨d j, fun X => ?_⟩
      rw [sum_eq_of_matrix_inj_lem he]
      simp [Matrix.diagonal_apply]
    · exact ⟨1, fun X => by rw [core_arithmetic_eq_of_matrix_lem_110 e _ _ ht]; simp⟩
  choose u hu using hu
  simp only [AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem, hu]
  exact convex_measure_eq_lem_5068 fun t _ =>
    AnalyticZeroFree.Cone.convex_measure_eq_of_zmod_lem_574 S (hA t) (u t) (((convex_measure_iff_lem_316 (E := fun α ω => F ω α)).1 hF).1 t)

theorem matrix_eq_of_inj_zmod_lem (S : WittSubspaceNs1120 D) {n : ℕ} {κ Δ τ : Type} [Fintype Δ] [DecidableEq Δ] [Fintype τ]
    [DecidableEq τ] {e : κ × Δ → τ} (he : Function.Injective e) {A : τ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ t, AnalyticZeroFree.ConvexMeasureNs1910 n (A t)) (h_step_hyp_12108 : ∀ k d d', A (e (k, d)) = A (e (k, d'))) {α γ : Δ} (hαγ : α ≠ γ)
    (c : ZMod (p ^ n)) {F : towerBound → τ → ZMod (p ^ n)} (hF : MatrixLinearNs1134 F) :
    MatrixLinearNs1134 (fun ω => matrixDef_646 e (Matrix.transvection α γ c) (F ω)) ∧
      AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n A (fun ω => matrixDef_646 e (Matrix.transvection α γ c) (F ω)) = AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n A F := by
  set T := Matrix.transvection α γ c with hT
  suffices key : ∀ s : Finset τ, MatrixLinearNs1134 (fun ω t => if t ∈ s then matrixDef_646 e T (F ω) t else F ω t) ∧
      AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n A (fun ω t => if t ∈ s then matrixDef_646 e T (F ω) t else F ω t) = AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n A F by
    simpa using key Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using hF, by simp⟩
  | @insert t0 s matrix_linear_exists_lem_1318 ih =>
    obtain ⟨hU, hM⟩ := ih
    set PolynomialRingsNs988 : towerBound → τ → ZMod (p ^ n) := fun ω t => if t ∈ s then matrixDef_646 e T (F ω) t else F ω t with h_le_hyp_12500
    by_cases hk : ∃ k, e (k, α) = t0
    · obtain ⟨k, rfl⟩ := hk
      have hα : ∀ ω, matrixDef_646 e T (F ω) (e (k, α)) = F ω (e (k, α)) + c * F ω (e (k, γ)) := fun ω => by
        rw [hT, matrix_eq_of_inj_lem_10 he, if_pos rfl]
      have hγ : ∀ ω, matrixDef_646 e T (F ω) (e (k, γ)) = F ω (e (k, γ)) := fun ω => by
        rw [hT, matrix_eq_of_inj_lem_10 he, if_neg hαγ.symm]
      have coeff_ne_zero_of_val_lem : e (k, α) ≠ e (k, γ) := fun h => hαγ (congrArg Prod.snd (he h))
      have IsConvexMeasureExistsPred82 : (fun ω t => if t ∈ insert (e (k, α)) s then matrixDef_646 e T (F ω) t else F ω t) =
          fun ω => Function.update (PolynomialRingsNs988 ω) (e (k, α)) (PolynomialRingsNs988 ω (e (k, α)) + c * PolynomialRingsNs988 ω (e (k, γ))) := by
        funext ω t
        by_cases h_ne_hyp_304 : t = e (k, α)
        · subst h_ne_hyp_304
          simp [h_le_hyp_12500, matrix_linear_exists_lem_1318, hα, hγ]
        · simp [h_le_hyp_12500, Function.update_of_ne h_ne_hyp_304, Finset.mem_insert, h_ne_hyp_304]
      have hst : ∀ m, ∀ μ ∈ matrix_linear_eq_lem_80 p, A (e (k, α)) (m + ((0 : Fin 2) : ℕ)) μ ≤ A (e (k, γ)) m μ := by
        intro m μ _
        rw [h_step_hyp_12108 k α γ]
        simp
      have h_coeff_eq_hyp_48 := AnalyticZeroFree.Cone.zmod_eq_lem_790 S hA coeff_ne_zero_of_val_lem 0 hst 1 c hU
      simp only [Fin.val_zero, pow_zero, one_mul, Units.val_one] at h_coeff_eq_hyp_48
      have hU' : MatrixLinearNs1134 fun ω => mvpolyPolyDef_60 coeff_ne_zero_of_val_lem c (PolynomialRingsNs988 ω) := hU.comp (convex_measure_eq_lem_4216 _)
      rw [IsConvexMeasureExistsPred82]
      exact ⟨hU', h_coeff_eq_hyp_48.trans hM⟩
    · have IsConvexMeasureExistsPred82 : (fun ω t => if t ∈ insert t0 s then matrixDef_646 e T (F ω) t else F ω t) = PolynomialRingsNs988 := by
        funext ω t
        by_cases h_ne_hyp_304 : t = t0
        · subst h_ne_hyp_304
          have hfix : matrixDef_646 e T (F ω) t = F ω t := by
            by_cases hx : ∃ x, e x = t
            · obtain ⟨⟨k, d⟩, rfl⟩ := hx
              have hd : d ≠ α := fun hd => hk ⟨k, by rw [hd]⟩
              rw [hT, matrix_eq_of_inj_lem_10 he, if_neg hd]
            · exact core_arithmetic_eq_of_matrix_lem_110 e _ _ hx
          simp [h_le_hyp_12500, matrix_linear_exists_lem_1318, hfix]
        · simp [h_le_hyp_12500, Finset.mem_insert, h_ne_hyp_304]
      rw [IsConvexMeasureExistsPred82]
      exact ⟨hU, hM⟩

end CoreArithmeticNs1302

theorem matrix_zmod_eq_of_inj_lem_2 (S : WittSubspaceNs1120 D) {n : ℕ} {κ Δ τ : Type} [Fintype Δ] [DecidableEq Δ] [Fintype τ] [DecidableEq τ]
    {e : κ × Δ → τ} (he : Function.Injective e) {A : τ → ℕ → ℝ → ℝ≥0} (hA : ∀ t, AnalyticZeroFree.ConvexMeasureNs1910 n (A t))
    (h_step_hyp_12108 : ∀ k d d', A (e (k, d)) = A (e (k, d'))) (g : (Matrix Δ Δ (ZMod (p ^ n)))ˣ)
    {F : towerBound → τ → ZMod (p ^ n)} (hF : MatrixLinearNs1134 F) :
    AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n A (fun ω => matrixDef_646 e (g : Matrix Δ Δ (ZMod (p ^ n))) (F ω)) = AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n A F := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · haveI : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.2 (pow_zero p)
    congr 1
    funext ω
    exact Subsingleton.elim _ _
  haveI : Fact (1 < p ^ n) := ⟨Nat.one_lt_pow hn.ne' (Fact.out : p.Prime).one_lt⟩
  haveI : IsLocalRing (ZMod (p ^ n)) :=
    IsLocalRing.of_surjective (PadicInt.toZModPow (p := p) n) (ZMod.ringHom_surjective _)
  have key := CoreArithmeticNs1302.core_arithmetic_prop_of_matrix_lem_152 (R := ZMod (p ^ n)) (Δ := Δ)
    (fun g => ∀ G : towerBound → τ → ZMod (p ^ n), MatrixLinearNs1134 G →
      MatrixLinearNs1134 (fun ω => matrixDef_646 e g (G ω)) ∧ AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n A (fun ω => matrixDef_646 e g (G ω)) = AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n A G)
    (fun d G hG => ⟨CoreArithmeticNs1302.core_arithmetic_eq_of_matrix_inj_lem_2 he (h := Matrix.diagonal fun i => ((d i)⁻¹ : (ZMod (p ^ n))ˣ))
        (by simp [Matrix.diagonal_mul_diagonal]) (by simp [Matrix.diagonal_mul_diagonal]) hG,
      CoreArithmeticNs1302.matrix_zmod_eq_of_inj_lem_4 S he hA d hG⟩)
    (fun g α γ c hαγ ih G hG => by
      obtain ⟨h1, h2⟩ := ih G hG
      obtain ⟨h3, h4⟩ := CoreArithmeticNs1302.matrix_eq_of_inj_zmod_lem S he hA h_step_hyp_12108 hαγ c h1
      simp only [CoreArithmeticNs1302.core_arithmetic_eq_of_matrix_inj_lem_4 he]
      exact ⟨h3, h4.trans h2⟩) g
  exact (key F hF).2

theorem matrix_sum_zmod_eq_lem (S : WittSubspaceNs1120 D) {n : ℕ} {κ Δ : Type} [Fintype κ] [DecidableEq κ] [Fintype Δ] [DecidableEq Δ]
    {b : κ → ℕ → ℝ → ℝ≥0} (hb : ∀ k, AnalyticZeroFree.ConvexMeasureNs1910 n (b k)) (g : (Matrix Δ Δ (ZMod (p ^ n)))ˣ)
    {F : towerBound → κ × Δ → ZMod (p ^ n)} (hF : MatrixLinearNs1134 F) :
    AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (fun x : κ × Δ => b x.1) (fun ω (x : κ × Δ) => ∑ d, (g : Matrix Δ Δ (ZMod (p ^ n))) x.2 d * F ω (x.1, d)) =
      AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S n (fun x : κ × Δ => b x.1) F := by
  have h := matrix_zmod_eq_of_inj_lem_2 S (e := (id : κ × Δ → κ × Δ)) Function.injective_id (A := fun x : κ × Δ => b x.1)
    (fun x => hb x.1) (fun _ _ _ => rfl) g hF
  have hg : ∀ X : κ × Δ → ZMod (p ^ n), matrixDef_646 (id : κ × Δ → κ × Δ) (g : Matrix Δ Δ (ZMod (p ^ n))) X =
      fun x => ∑ d, (g : Matrix Δ Δ (ZMod (p ^ n))) x.2 d * X (x.1, d) := by
    intro X
    funext x
    simpa using CoreArithmeticNs1302.sum_eq_of_matrix_inj_lem (e := (id : κ × Δ → κ × Δ)) Function.injective_id
      (g : Matrix Δ Δ (ZMod (p ^ n))) X x.1 x.2
  simpa only [hg] using h

end ArtinDedekindLSeries.ArtinGaloisNs38
