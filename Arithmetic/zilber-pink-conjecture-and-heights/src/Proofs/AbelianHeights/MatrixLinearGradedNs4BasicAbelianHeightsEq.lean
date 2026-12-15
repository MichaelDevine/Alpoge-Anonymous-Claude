import Mathlib
import Proofs.MatrixLinear.ZDerivMemPred4
import Proofs.CombinatoricsGraph.CoreArithmeticNs554CombinatoricsGraphNe

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.MatrixLinearNs1640.MatrixLinearGradedNs4

open AbelianHeightsNs446.MatrixLinearNs1640 AbelianHeightsNs446.MatrixLinearNs1640.Z MvPolynomial

noncomputable section

section Basic

variable {l : ℂ} (Λ : AbelianHeightsNs22 l)

theorem abelian_heights_eq_lem_2150 (v w : Fin 4 → ℂ) (b : MatrixLinearNs2040) : Λ.val_iff_lem_160 v (Λ.val_iff_lem_160 w b) = Λ.val_iff_lem_160 w (Λ.val_iff_lem_160 v b) := by
  have h := congrArg (fun D : Derivation ℂ MatrixLinearNs2040 MatrixLinearNs2040 => D b) (CoreArithmeticNs554.mvpoly_poly_abs_eq_lem_8 Λ v w)
  simp only [Derivation.commutator_apply] at h
  exact sub_eq_zero.mp h

theorem abelian_heights_eq_lem_1484 (v w : Fin 4 → ℂ) : Λ.val_iff_lem_160 (v - w) = Λ.val_iff_lem_160 v - Λ.val_iff_lem_160 w := by
  have : v - w = v + (-1 : ℂ) • w := by rw [neg_one_smul, sub_eq_add_neg]
  rw [this, Z.matrix_eq_lem_1552, Z.matrix_linear_eq_zero_lem_1484, neg_one_smul, sub_eq_add_neg]

theorem abelian_heights_eq_lem_1226 (i : Fin 4) : Λ.mvpolyPolyDerivDef_18 i (convexMeasureDef_152 i) = 2 * artinGaloisDef_864 i := by
  have h := CoreArithmeticNs554.mvpoly_poly_deriv_eq_lem_94 Λ i (Fin.castAdd 4 i)
  rw [Pi.single_eq_same, Pi.single_apply, if_neg (CoreArithmeticNs554.combinatorics_graph_ne_lem_74 i i)] at h
  simpa [convexMeasureDef_152] using h

theorem poly_deriv_eq_lem_118 (i : Fin 4) :
    Λ.mvpolyPolyDerivDef_18 i (artinGaloisDef_864 i) = Polynomial.aeval (convexMeasureDef_152 i) (Polynomial.derivative (Λ.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 i)) := by
  have h := CoreArithmeticNs554.mvpoly_poly_deriv_eq_lem_94 Λ i (Fin.natAdd 4 i)
  rw [Pi.single_eq_same, Pi.single_apply,
    if_neg (fun e => CoreArithmeticNs554.combinatorics_graph_ne_lem_74 i i e.symm)] at h
  simpa [artinGaloisDef_864] using h

theorem poly_eq_zero_lem_18 (k i : Fin 4) :
    Λ.mvpolyPolyDerivDef_18 k (artinGaloisDef_864 i ^ 2 - Polynomial.aeval (convexMeasureDef_152 i) (Λ.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 i)) = 0 := by
  rw [map_sub, Derivation.leibniz_pow, Derivation.map_aeval]
  by_cases h : k = i
  · subst h
    rw [abelian_heights_eq_lem_1226, poly_deriv_eq_lem_118]
    simp only [smul_eq_mul, nsmul_eq_mul]
    push_cast
    ring
  · rw [CoreArithmeticNs554.combinatorics_graph_eq_zero_lem_206 Λ h, CoreArithmeticNs554.mvpoly_poly_eq_zero_lem_138 Λ h]
    simp

theorem poly_eq_zero_lem_32 (v : Fin 4 → ℂ) (i : Fin 4) :
    Λ.val_iff_lem_160 v (artinGaloisDef_864 i ^ 2 - Polynomial.aeval (convexMeasureDef_152 i) (Λ.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 i)) = 0 := by
  have key : ∀ t : Finset (Fin 4),
      (∑ k ∈ t, v k • Λ.mvpolyPolyDerivDef_18 k) (artinGaloisDef_864 i ^ 2 - Polynomial.aeval (convexMeasureDef_152 i) (Λ.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 i)) = 0 := by
    intro t
    classical
    induction t using Finset.induction_on with
    | empty => simp
    | insert j t hj ih =>
      rw [Finset.sum_insert hj, Derivation.add_apply, Derivation.smul_apply, ih, poly_eq_zero_lem_18]
      simp
  exact key Finset.univ

theorem abelian_heights_mem_of_submodule_lem {J : Finset (Fin 4)} {V : Submodule ℂ (Fin 4 → ℂ)} (h : IsCompl (absDef_26 J) V)
    (x : Fin 4 → ℂ) : proj h x ∈ absDef_26 J ∧ x - proj h x ∈ V := by
  refine ⟨by simp [proj], ?_⟩
  have := Submodule.projection_add_projection_eq_self h x
  have h2 : x - proj h x = V.projection (absDef_26 J) h.symm x := by
    rw [sub_eq_iff_eq_add, add_comm]
    exact this.symm
  rw [h2]
  simp

theorem abelian_heights_mem_lem_142 (x la : Fin 4 → ℂ) (hla : la ∈ Λ.MatrixLinearNs596) : Λ.IsSuppAbsLePred (x + la) = Λ.IsSuppAbsLePred x := by
  have hl : ∀ i, la i ∈ (Λ.core_arithmetic_eq_lem_17920 i).lattice := fun i =>
    hla i (Set.mem_univ i)
  unfold AbelianHeightsNs22.IsSuppAbsLePred
  funext k
  refine Fin.addCases (fun i => ?_) (fun i => ?_) k
  · simp only [Fin.addCases_left, AbelianHeightsNs22.abelianHeightsDef_14, Pi.add_apply]
    rw [PeriodPair.weierstrassP_add_coe (Λ.core_arithmetic_eq_lem_17920 i) (x i) ⟨la i, hl i⟩]
  · simp only [Fin.addCases_right, AbelianHeightsNs22.derivDef_4, Pi.add_apply]
    rw [PeriodPair.derivWeierstrassP_add_coe (Λ.core_arithmetic_eq_lem_17920 i) (x i) ⟨la i, hl i⟩]

theorem mvpoly_poly_eq_zero_of_ideal_lem (h_step_hyp_36080 : IsIdealMemPred18) (p : Ideal MatrixLinearNs2040) {J : Finset (Fin 4)}
    (h : IsCompl (absDef_26 J) (Stab Λ p)) (z la : Fin 4 → ℂ) (hla : la ∈ Λ.MatrixLinearNs596) (hz : z ∈ PolynomialRingsNs988 Λ p)
    (hf : IsIdealEqPred24 Λ (z + proj h la)) : ∀ b ∈ p, MvPolynomial.aeval (Λ.IsSuppAbsLePred (z + proj h la)) b = 0 := by
  obtain ⟨_, core_arithmetic_eq_lem_15176⟩ := abelian_heights_mem_of_submodule_lem h la
  set v := la - proj h la with h_step_hyp_52626
  have hl : ∀ i, la i ∈ (Λ.core_arithmetic_eq_lem_17920 i).lattice := fun i =>
    hla i (Set.mem_univ i)
  have e : z + proj h la = (z + -v) + la := by
    rw [h_step_hyp_52626]
    abel
  have hfin : IsIdealEqPred24 Λ (z + -v) := by
    intro i hi
    apply hf i
    rw [e]
    exact (Λ.core_arithmetic_eq_lem_17920 i).lattice.add_mem hi (hl i)
  have hmem := h_step_hyp_36080 l Λ p z (-v) hz (Submodule.neg_mem _ core_arithmetic_eq_lem_15176) hfin
  intro b hb
  rw [e, abelian_heights_mem_lem_142 Λ _ _ hla]
  exact hmem.2 b hb

end Basic

section CMFieldProperties

variable {l : ℂ} (Λ : AbelianHeightsNs22 l)

def matrix_linear_exists_lem_20 (ws : List (Bool × (Fin 4 → ℂ))) (b : MatrixLinearNs2040) : MatrixLinearNs2040 :=
  ws.foldl (fun acc x => Λ.val_iff_lem_160 x.2 acc) b

def card_le_of_mvpoly_poly_lem_20 (ws : List (Bool × (Fin 4 → ℂ))) : ℕ := ws.countP (fun x => x.1)

def CoreArithmeticModelNs (V W : Submodule ℂ (Fin 4 → ℂ)) (ws : List (Bool × (Fin 4 → ℂ))) : Prop :=
  ∀ x ∈ ws, (x.1 = true → x.2 ∈ W) ∧ (x.1 = false → x.2 ∈ V)

theorem abelian_heights_eq_lem_2944 (x : Bool × (Fin 4 → ℂ)) (ws : List (Bool × (Fin 4 → ℂ))) (b : MatrixLinearNs2040) :
    matrix_linear_exists_lem_20 Λ (x :: ws) b = matrix_linear_exists_lem_20 Λ ws (Λ.val_iff_lem_160 x.2 b) := rfl

theorem abelian_heights_eq_lem_232 (b : MatrixLinearNs2040) : matrix_linear_exists_lem_20 Λ [] b = b := rfl

theorem abelian_heights_eq_lem_1032 (x : Bool × (Fin 4 → ℂ)) (ws : List (Bool × (Fin 4 → ℂ))) :
    card_le_of_mvpoly_poly_lem_20 (x :: ws) = card_le_of_mvpoly_poly_lem_20 ws + if x.1 then 1 else 0 := by
  unfold card_le_of_mvpoly_poly_lem_20
  rw [List.countP_cons]

theorem abelian_heights_eq_lem_1074 (ws : List (Bool × (Fin 4 → ℂ))) (a b : MatrixLinearNs2040) :
    matrix_linear_exists_lem_20 Λ ws (a + b) = matrix_linear_exists_lem_20 Λ ws a + matrix_linear_exists_lem_20 Λ ws b := by
  induction ws generalizing a b with
  | nil => rfl
  | cons x ws ih => rw [abelian_heights_eq_lem_2944, abelian_heights_eq_lem_2944, abelian_heights_eq_lem_2944, map_add, ih]

theorem artin_galois_eq_lem_66 (ws : List (Bool × (Fin 4 → ℂ))) (c : ℂ) (b : MatrixLinearNs2040) :
    matrix_linear_exists_lem_20 Λ ws (c • b) = c • matrix_linear_exists_lem_20 Λ ws b := by
  induction ws generalizing b with
  | nil => rfl
  | cons x ws ih => rw [abelian_heights_eq_lem_2944, abelian_heights_eq_lem_2944, Derivation.map_smul, ih]

theorem abelian_heights_eq_zero_lem_122 (ws : List (Bool × (Fin 4 → ℂ))) : matrix_linear_exists_lem_20 Λ ws 0 = 0 := by
  simpa using artin_galois_eq_lem_66 Λ ws 0 0

theorem abelian_heights_eq_lem_2362 (ws : List (Bool × (Fin 4 → ℂ))) (v : Fin 4 → ℂ) (b : MatrixLinearNs2040) :
    matrix_linear_exists_lem_20 Λ ws (Λ.val_iff_lem_160 v b) = Λ.val_iff_lem_160 v (matrix_linear_exists_lem_20 Λ ws b) := by
  induction ws generalizing b with
  | nil => rfl
  | cons x ws ih => rw [abelian_heights_eq_lem_2944, abelian_heights_eq_lem_2944, abelian_heights_eq_lem_2150, ih]

variable (p : Ideal MatrixLinearNs2040) (V W : Submodule ℂ (Fin 4 → ℂ))

theorem matrix_linear_eq_lem_12602 (ws : List (Bool × (Fin 4 → ℂ))) (hws : CoreArithmeticModelNs V W ws) :
    ∀ (t : ℕ) (c b : MatrixLinearNs2040), (∀ ws', CoreArithmeticModelNs V W ws' → card_le_of_mvpoly_poly_lem_20 ws' ≤ t → matrix_linear_exists_lem_20 Λ ws' b ∈ p) →
      card_le_of_mvpoly_poly_lem_20 ws ≤ t → matrix_linear_exists_lem_20 Λ ws (c * b) ∈ p := by
  induction ws with
  | nil =>
    intro t c b hb _
    exact p.mul_mem_left c (hb [] (fun x hx => absurd hx List.not_mem_nil) (Nat.zero_le _))
  | cons x ws ih =>
    intro t c b hb hc
    have h_step_hyp_1536 : CoreArithmeticModelNs V W ws := fun y hy => hws y (List.mem_cons_of_mem _ hy)
    have hx := hws x List.mem_cons_self
    rw [abelian_heights_eq_lem_1032] at hc
    rw [abelian_heights_eq_lem_2944, Derivation.leibniz, smul_eq_mul, smul_eq_mul, abelian_heights_eq_lem_1074]
    refine p.add_mem ?_ ?_
    · refine ih h_step_hyp_1536 (t - if x.1 then 1 else 0) c (Λ.val_iff_lem_160 x.2 b) (fun ws' core_arithmetic_eq_lem_15176 core_arithmetic_mem_lem_832 => ?_) (by omega)
      rw [← abelian_heights_eq_lem_2944]
      refine hb (x :: ws') (fun y hy => ?_) ?_
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact hx
        · exact core_arithmetic_eq_lem_15176 y hy
      · rw [abelian_heights_eq_lem_1032]
        omega
    · rw [mul_comm]
      exact ih h_step_hyp_1536 t (Λ.val_iff_lem_160 x.2 c) b hb (by omega)

def idealDef_250 (t : ℕ) : Ideal MatrixLinearNs2040 where
  carrier := {b | ∀ ws, CoreArithmeticModelNs V W ws → card_le_of_mvpoly_poly_lem_20 ws ≤ t → matrix_linear_exists_lem_20 Λ ws b ∈ p}
  add_mem' := by
    intro a b ha hb ws core_arithmetic_eq_lem_15176 hc
    rw [abelian_heights_eq_lem_1074]
    exact p.add_mem (ha ws core_arithmetic_eq_lem_15176 hc) (hb ws core_arithmetic_eq_lem_15176 hc)
  zero_mem' := by
    intro ws _ _
    rw [abelian_heights_eq_zero_lem_122]
    exact p.zero_mem
  smul_mem' := by
    intro c b hb ws core_arithmetic_eq_lem_15176 hc
    exact matrix_linear_eq_lem_12602 Λ p V W ws core_arithmetic_eq_lem_15176 _ c b hb hc

theorem abelian_heights_iff_lem_152 {t : ℕ} {b : MatrixLinearNs2040} :
    b ∈ idealDef_250 Λ p V W t ↔ ∀ ws, CoreArithmeticModelNs V W ws → card_le_of_mvpoly_poly_lem_20 ws ≤ t → matrix_linear_exists_lem_20 Λ ws b ∈ p := Iff.rfl

theorem abelian_heights_le_lem_1106 {t : ℕ} {b : MatrixLinearNs2040} (hb : b ∈ idealDef_250 Λ p V W t) : b ∈ p :=
  hb [] (fun x hx => absurd hx List.not_mem_nil) (Nat.zero_le _)

theorem abelian_heights_mem_lem_124 {t t' : ℕ} (h_ne_hyp_304 : t' ≤ t) {b : MatrixLinearNs2040} (hb : b ∈ idealDef_250 Λ p V W t) :
    b ∈ idealDef_250 Λ p V W t' :=
  fun ws core_arithmetic_eq_lem_15176 hc => hb ws core_arithmetic_eq_lem_15176 (hc.trans h_ne_hyp_304)

theorem abelian_heights_mem_lem_88 {t : ℕ} {v : Fin 4 → ℂ} (core_arithmetic_eq_lem_15176 : v ∈ V) {b : MatrixLinearNs2040} (hb : b ∈ idealDef_250 Λ p V W t) :
    Λ.val_iff_lem_160 v b ∈ idealDef_250 Λ p V W t := by
  intro ws hws hc
  rw [← abelian_heights_eq_lem_2944 Λ (false, v)]
  refine hb _ (fun y hy => ?_) (by rw [abelian_heights_eq_lem_1032]; simpa using hc)
  rcases List.mem_cons.mp hy with rfl | hy
  · exact ⟨fun h => absurd h (by simp), fun _ => core_arithmetic_eq_lem_15176⟩
  · exact hws y hy

theorem abelian_heights_mem_lem_70 {t : ℕ} {w : Fin 4 → ℂ} (hw : w ∈ W) {b : MatrixLinearNs2040} (hb : b ∈ idealDef_250 Λ p V W (t + 1)) :
    Λ.val_iff_lem_160 w b ∈ idealDef_250 Λ p V W t := by
  intro ws hws hc
  rw [← abelian_heights_eq_lem_2944 Λ (true, w)]
  refine hb _ (fun y hy => ?_) (by rw [abelian_heights_eq_lem_1032]; simpa using hc)
  rcases List.mem_cons.mp hy with rfl | hy
  · exact ⟨fun _ => hw, fun h => absurd h (by simp)⟩
  · exact hws y hy

end CMFieldProperties

section h_step_hyp_11372

variable {l : ℂ} (Λ : AbelianHeightsNs22 l)

theorem abelian_heights_mem_of_ideal_lem (p : Ideal MatrixLinearNs2040) {J : Finset (Fin 4)} (h : IsCompl (absDef_26 J) (Stab Λ p)) {t : ℕ}
    {x : Fin 4 → ℂ} (hx : x ∈ Λ.submoduleMatrixDef_18.map (proj h)) {b : MatrixLinearNs2040}
    (hb : b ∈ idealDef_250 Λ p (Stab Λ p) Λ.submoduleMatrixDef_18 (t + 1)) : Λ.val_iff_lem_160 x b ∈ idealDef_250 Λ p (Stab Λ p) Λ.submoduleMatrixDef_18 t := by
  obtain ⟨w, hw, rfl⟩ := Submodule.mem_map.mp hx
  have e : proj h w = w - (w - proj h w) := by abel
  rw [e, abelian_heights_eq_lem_1484, Derivation.sub_apply]
  exact Submodule.sub_mem _ (abelian_heights_mem_lem_70 Λ p _ _ hw hb)
    (abelian_heights_mem_lem_124 Λ p _ _ (Nat.le_succ t) (abelian_heights_mem_lem_88 Λ p _ _ (abelian_heights_mem_of_submodule_lem h w).2 hb))

def IsMultiplicativeSpectrumPoint (F : MvPolynomial (Fin 4) ℂ) (s : ℕ) : Submodule ℂ MatrixLinearNs2040 :=
  Submodule.span ℂ {b | ∃ κ : Fin 2 → ℕ, κ 0 + κ 1 ≤ s ∧ b = Λ.abelianHeightsDef_568 κ (mvpolyPolyDef_1246 F)}

theorem abelian_heights_eq_lem_2350 {w : Fin 4 → ℂ} (hw : w ∈ Λ.submoduleMatrixDef_18) :
    ∃ c0 c1 : ℂ, w = c0 • Λ.abelianHeightsDef_260 + c1 • Λ.complexAnalyticDef_38 := by
  obtain ⟨c, rfl⟩ := hw
  refine ⟨c 0, c 1, ?_⟩
  funext k
  simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, AbelianHeightsNs22.abelianHeightsDef_260, AbelianHeightsNs22.complexAnalyticDef_38,
    mul_comm]

theorem abelian_heights_eq_lem_1168 (κ : Fin 2 → ℕ) (b : MatrixLinearNs2040) :
    Λ.val_iff_lem_160 Λ.abelianHeightsDef_260 (Λ.abelianHeightsDef_568 κ b) = Λ.abelianHeightsDef_568 ![κ 0 + 1, κ 1] b := by
  simp only [AbelianHeightsNs22.abelianHeightsDef_568, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [Function.iterate_succ_apply']

theorem abelian_heights_eq_lem_2292 (κ : Fin 2 → ℕ) (b : MatrixLinearNs2040) :
    Λ.val_iff_lem_160 Λ.complexAnalyticDef_38 (Λ.abelianHeightsDef_568 κ b) = Λ.abelianHeightsDef_568 ![κ 0, κ 1 + 1] b := by
  have hc : Function.Commute (Λ.val_iff_lem_160 Λ.complexAnalyticDef_38) (Λ.val_iff_lem_160 Λ.abelianHeightsDef_260) := fun x => abelian_heights_eq_lem_2150 Λ _ _ x
  simp only [AbelianHeightsNs22.abelianHeightsDef_568, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [(hc.iterate_right (κ 0)) _, Function.iterate_succ_apply']

theorem abelian_heights_mem_of_mvpoly_poly_lem_10 (F : MvPolynomial (Fin 4) ℂ) (s : ℕ) {w : Fin 4 → ℂ} (hw : w ∈ Λ.submoduleMatrixDef_18) {b : MatrixLinearNs2040}
    (hb : b ∈ IsMultiplicativeSpectrumPoint Λ F s) : Λ.val_iff_lem_160 w b ∈ IsMultiplicativeSpectrumPoint Λ F (s + 1) := by
  obtain ⟨c0, c1, rfl⟩ := abelian_heights_eq_lem_2350 Λ hw
  have hle : IsMultiplicativeSpectrumPoint Λ F s ≤ (IsMultiplicativeSpectrumPoint Λ F (s + 1)).comap (Λ.val_iff_lem_160 (c0 • Λ.abelianHeightsDef_260 + c1 • Λ.complexAnalyticDef_38)).toLinearMap := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨κ, hκ, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    show Λ.val_iff_lem_160 (c0 • Λ.abelianHeightsDef_260 + c1 • Λ.complexAnalyticDef_38) (Λ.abelianHeightsDef_568 κ (mvpolyPolyDef_1246 F)) ∈ IsMultiplicativeSpectrumPoint Λ F (s + 1)
    rw [Z.matrix_eq_lem_1552, Z.matrix_linear_eq_zero_lem_1484, Z.matrix_linear_eq_zero_lem_1484, Derivation.add_apply, Derivation.smul_apply,
      Derivation.smul_apply, abelian_heights_eq_lem_1168, abelian_heights_eq_lem_2292]
    refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ?_))
      (Submodule.smul_mem _ _ (Submodule.subset_span ?_))
    · exact ⟨_, by simp; omega, rfl⟩
    · exact ⟨_, by simp; omega, rfl⟩
  exact hle hb

theorem abelian_heights_mem_of_mvpoly_poly_lem (F : MvPolynomial (Fin 4) ℂ) (p : Ideal MatrixLinearNs2040) {s N : ℕ} (hsN : s ≤ N)
    (hp : CoreArithmeticNs2696 Λ F N ≤ p) {b : MatrixLinearNs2040} (hb : b ∈ IsMultiplicativeSpectrumPoint Λ F s) : b ∈ p := by
  have : IsMultiplicativeSpectrumPoint Λ F s ≤ p.restrictScalars ℂ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨κ, hκ, rfl⟩
    exact hp (Ideal.mem_sup_right (Ideal.subset_span ⟨κ, hκ.trans hsN, rfl⟩))
  exact this hb

theorem abelian_heights_le_of_mvpoly_poly_lem_28 (F : MvPolynomial (Fin 4) ℂ) (p : Ideal MatrixLinearNs2040) (N : ℕ) (hp : CoreArithmeticNs2696 Λ F N ≤ p)
    (ws : List (Bool × (Fin 4 → ℂ))) (hws : CoreArithmeticModelNs (Stab Λ p) Λ.submoduleMatrixDef_18 ws) :
    ∀ (t s : ℕ) (b : MatrixLinearNs2040), card_le_of_mvpoly_poly_lem_20 ws ≤ t → b ∈ IsMultiplicativeSpectrumPoint Λ F s → s + t + 1 ≤ N → matrix_linear_exists_lem_20 Λ ws b ∈ p := by
  induction ws with
  | nil => intro t s b _ hb hst; exact abelian_heights_mem_of_mvpoly_poly_lem Λ F p (by omega) hp hb
  | cons x ws ih =>
    intro t s b hc hb hst
    have h_step_hyp_1536 : CoreArithmeticModelNs (Stab Λ p) Λ.submoduleMatrixDef_18 ws := fun y hy => hws y (List.mem_cons_of_mem _ hy)
    have hx := hws x List.mem_cons_self
    rw [abelian_heights_eq_lem_1032] at hc
    rw [abelian_heights_eq_lem_2944]
    cases hx1 : x.1 with
    | true =>
      rw [hx1] at hc
      simp only [if_true] at hc
      exact ih h_step_hyp_1536 (t - 1) (s + 1) _ (by omega) (abelian_heights_mem_of_mvpoly_poly_lem_10 Λ F s (hx.1 hx1) hb) (by omega)
    | false =>
      rw [hx1] at hc
      rw [abelian_heights_eq_lem_2362]
      exact (hx.2 hx1) _ (ih h_step_hyp_1536 t s b (by simpa using hc) hb hst)

theorem abelian_heights_le_of_mvpoly_poly_lem_8 (F : MvPolynomial (Fin 4) ℂ) (p : Ideal MatrixLinearNs2040) (T' r : ℕ) (hT : 1 ≤ T')
    (hp : CoreArithmeticNs2696 Λ F ((r + 1) * T') ≤ p) : CoreArithmeticNs2696 Λ F (r * T') ≤ idealDef_250 Λ p (Stab Λ p) Λ.submoduleMatrixDef_18 (T' - 1) := by
  refine sup_le ?_ ?_
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩ ws _ _
    cases ws with
    | nil => exact hp (Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩))
    | cons x ws => rw [abelian_heights_eq_lem_2944, poly_eq_zero_lem_32, abelian_heights_eq_zero_lem_122]; exact p.zero_mem
  · refine Ideal.span_le.mpr ?_
    rintro _ ⟨κ, hκ, rfl⟩ ws hws hc
    refine abelian_heights_le_of_mvpoly_poly_lem_28 Λ F p _ hp ws hws (T' - 1) (r * T') _ hc
      (Submodule.subset_span ⟨κ, hκ, rfl⟩) ?_
    rw [add_mul, one_mul]
    omega

theorem abelian_heights_le_of_ideal_lem (p : Ideal MatrixLinearNs2040) {J : Finset (Fin 4)} (h : IsCompl (absDef_26 J) (Stab Λ p))
    {x : Fin 4 → ℂ} (k : ℕ) (hx : 0 < k → x ∈ Λ.submoduleMatrixDef_18.map (proj h)) :
    ∀ (t : ℕ) (b : MatrixLinearNs2040), k ≤ t → b ∈ idealDef_250 Λ p (Stab Λ p) Λ.submoduleMatrixDef_18 t →
      (⇑(Λ.val_iff_lem_160 x))^[k] b ∈ idealDef_250 Λ p (Stab Λ p) Λ.submoduleMatrixDef_18 (t - k) := by
  induction k with
  | zero => intro t b _ hb; simpa using hb
  | succ k ih =>
    intro t b hk hb
    rw [Function.iterate_succ_apply']
    have h1 := ih (fun core_arithmetic_exists_lem_758 => hx (Nat.succ_pos k)) t b (by omega) hb
    have e : t - k = (t - (k + 1)) + 1 := by omega
    rw [e] at h1
    exact abelian_heights_mem_of_ideal_lem Λ p h (hx (Nat.succ_pos k)) h1

theorem abelian_heights_le_of_ideal_lem_4 (p : Ideal MatrixLinearNs2040) {J : Finset (Fin 4)} (h : IsCompl (absDef_26 J) (Stab Λ p)) {m : ℕ}
    (u : Fin m → Fin 4 → ℂ) (μ : Fin m →₀ ℕ)
    (hu : ∀ j, 0 < μ j → u j ∈ Λ.submoduleMatrixDef_18.map (proj h)) (L : List (Fin m)) :
    ∀ (t : ℕ) (b : MatrixLinearNs2040), (L.map μ).sum ≤ t → b ∈ idealDef_250 Λ p (Stab Λ p) Λ.submoduleMatrixDef_18 t →
      (L.foldr (fun j g => (⇑(Λ.val_iff_lem_160 (u j)))^[μ j] ∘ g) id) b ∈
        idealDef_250 Λ p (Stab Λ p) Λ.submoduleMatrixDef_18 (t - (L.map μ).sum) := by
  induction L with
  | nil => intro t b _ hb; simpa using hb
  | cons j L ih =>
    intro t b hs hb
    simp only [List.map_cons, List.sum_cons] at hs ⊢
    simp only [List.foldr_cons, Function.comp_apply]
    have h1 := ih t b (by omega) hb
    have h2 := abelian_heights_le_of_ideal_lem Λ p h (μ j) (hu j) _ _ (by omega) h1
    have e : t - (L.map μ).sum - μ j = t - (μ j + (L.map μ).sum) := by omega
    rwa [e] at h2

def idealDef_278 {m : ℕ} (w : Fin m → ℕ) (N : ℕ) : Ideal (MvPowerSeries (Fin m) ℂ) where
  carrier := {f | ∀ d, Finsupp.weight w d < N → MvPowerSeries.coeff d f = 0}
  add_mem' := by
    intro a b ha hb d hd
    rw [map_add, ha d hd, hb d hd, add_zero]
  zero_mem' := by
    intro d _
    simp
  smul_mem' := by
    intro c f hf d hd
    classical
    rw [smul_eq_mul, MvPowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have : Finsupp.weight w x.2 < N := by
      refine lt_of_le_of_lt ?_ hd
      rw [← hx, map_add]
      exact Nat.le_add_left _ _
    rw [hf _ this, mul_zero]

end h_step_hyp_11372

end

end AbelianHeightsNs446.MatrixLinearNs1640.MatrixLinearGradedNs4

namespace AbelianHeightsNs446.MatrixLinearNs1640

open AbelianHeightsNs446.MatrixLinearNs1640.Z AbelianHeightsNs446.MatrixLinearNs1640.MatrixLinearGradedNs4

theorem abs_le_lem_422 (h_step_hyp_36080 : IsIdealMemPred18) : IsMvpolyPolyIdealExistsPred120 := by
  intro l Λ F T' r p J h Γ p1 m u hp hu hΓ γ hγ f hf
  rcases Nat.eq_zero_or_pos T' with hT | hT
  · subst hT
    simp
  have hle : idealMvpolyPolyDef Λ F (r * T') p J Γ p1 u γ ≤ idealDef_278 (wt (sig Λ h) T') T' := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨z, b, hz, hb, rfl⟩ d hd
    obtain ⟨la, hla, h_step_hyp_44510⟩ := hΓ γ hγ
    have hw : Finsupp.weight (wt (sig Λ h) T') d = ∑ j, d j * wt (sig Λ h) T' j := by
      rw [Finsupp.weight_apply, Finsupp.sum_fintype]
      · simp [smul_eq_mul]
      · intro i; simp
    have hsupp : ∀ j, 0 < d j → (j : ℕ) < sig Λ h := by
      intro j hj
      by_contra hn
      have h1 : d j * wt (sig Λ h) T' j ≤ ∑ j, d j * wt (sig Λ h) T' j :=
        Finset.single_le_sum (f := fun j => d j * wt (sig Λ h) T' j) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ j)
      have h2 : wt (sig Λ h) T' j = T' := by simp [wt, hn]
      rw [h2] at h1
      have : T' ≤ d j * T' := Nat.le_mul_of_pos_left T' hj
      omega
    have hsum : ((List.finRange m).map d).sum ≤ T' - 1 := by
      rw [← Fin.sum_univ_def]
      have : ∑ j, d j = ∑ j, d j * wt (sig Λ h) T' j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rcases Nat.eq_zero_or_pos (d j) with h0 | h0
        · simp [h0]
        · simp [wt, hsupp j h0]
      omega
    have h_eq_hyp_9456 := abelian_heights_le_of_mvpoly_poly_lem_8 Λ F p T' r hT hp hb
    have h_step_hyp_38392 := abelian_heights_le_of_ideal_lem_4 Λ p h u d (fun j hj => hu j (hsupp j hj)) (List.finRange m) (T' - 1)
      b hsum h_eq_hyp_9456
    have witt_subspace_eq_zero_lem_174 := mvpoly_poly_eq_zero_of_ideal_lem Λ h_step_hyp_36080 p h z la hla hz.1 (by rw [h_step_hyp_44510]; exact (hz.2.2 γ hγ).1)
      _ (abelian_heights_le_lem_1106 Λ p _ _ h_step_hyp_38392)
    rw [h_step_hyp_44510] at witt_subspace_eq_zero_lem_174
    show (∏ j, ((d j).factorial : ℂ))⁻¹ *
      (MvPolynomial.aeval (Λ.IsSuppAbsLePred (z + γ))).toRingHom (matrixLinearDef_680 (fun j => Λ.val_iff_lem_160 (u j)) d b) = 0
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, matrixLinearDef_680]
    rw [witt_subspace_eq_zero_lem_174, mul_zero]
  exact MvPowerSeries.nat_le_weightedOrder _ (hle hf)

end AbelianHeightsNs446.MatrixLinearNs1640

