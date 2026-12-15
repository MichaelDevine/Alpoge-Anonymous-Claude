import Proofs.WittSubspace.PointBoundsMatrixLinearQuotients
import Proofs.MatrixLinear.MatrixLinearNs2492SuppCoeffLe

noncomputable section
namespace Arithmetic2.PointBounds
open NumberField Height MvPolynomial Module Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.CoreArithmeticNs3310
open Arithmetic2.V.PolynomialRingsNs106 WittSubspaceNs424
open Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.WittSubspaceNs612
open System
open Arithmetic2.V.WittSubspaceNs66.MatrixLinearNs2492
open Fintype (card)

private def artin_galois_eq_lem_7100 {n : ℕ} : Option (Fin n) → Fin n ⊕ Unit := fun o => o.elim (Sum.inr ()) Sum.inl

private theorem inj_abs_lt_lem_14 {n : ℕ} : Function.Injective (artin_galois_eq_lem_7100 (n := n)) := by
  rintro (_ | a) (_ | b) h <;> simp_all [artin_galois_eq_lem_7100]

private def wittSubspaceDef_616 {n : ℕ} {F : Type} (y : Option (Fin n) → F) : Fin n ⊕ Unit → F :=
  Sum.elim (y ∘ some) fun _ => y none

private theorem witt_subspace_eq_lem_154 {n : ℕ} {F : Type} (y : Option (Fin n) → F) :
    wittSubspaceDef_616 y ∘ artin_galois_eq_lem_7100 = y := by
  funext o
  cases o <;> rfl

private theorem log_height_eq_lem_66 {n : ℕ} {F : Type} [Field F] [NumberField F]
    (y : Option (Fin n) → F) :
    logHeight (wittSubspaceDef_616 y) = logHeight y := by
  refine le_antisymm ?_ ?_
  · have : wittSubspaceDef_616 y = y ∘ Sum.elim some fun _ => none := by
      funext l
      cases l <;> rfl
    rw [this]
    exact logHeight_comp_le _ _
  · conv_lhs => rw [← witt_subspace_eq_lem_154 y]
    exact logHeight_comp_le _ _

private theorem weighted_homog_iff_of_mvpoly_poly_lem {ι : Type} (P : MvPolynomial ι ℤ) (k : Unit → ℕ) :
    P.IsWeightedHomogeneous (fun _ => Pi.single () 1) k ↔ P.IsHomogeneous (k ()) := by
  have hw : ∀ d : ι →₀ ℕ,
      Finsupp.weight (fun _ => (Pi.single () 1 : Unit → ℕ)) d = fun _ => Finsupp.weight 1 d := by
    intro d; ext u; simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_apply]
  refine ⟨fun h d hd => ?_, fun h d hd => ?_⟩
  · have := congrFun ((hw d).symm.trans (h hd)) ()
    simpa using this
  · rw [hw d, h hd]

private def mvpolyPolyDef_1334 {n N : ℕ} (Φ : MvPolynomial (Option (Fin n)) ℤ)
    (hΦ : Φ.IsHomogeneous N) : System where
  σ := Fin n
  ν := Unit
  B := Unit
  β := fun _ => ()
  ρ := fun _ => rename artin_galois_eq_lem_7100 Φ
  homogeneous := fun _ =>
    ⟨fun _ => N, (weighted_homog_iff_of_mvpoly_poly_lem _ _).mpr hΦ.rename_isHomogeneous⟩

private def wittSubspaceDef_132 {n : ℕ} {F : Type} [Field F] (w : Fin n → F) (s : Fin n) :
    Fin n ⊕ Unit → F :=
  Sum.elim (fun t => if s = t then 1 else 0) fun _ => w s

private def matrixDetDef_48 {n : ℕ} : Option (Fin n) → Fin n → Fin n ⊕ Unit :=
  fun o => o.elim Sum.inl fun s => Function.update Sum.inl s (Sum.inr ())

private theorem matrix_det_eq_lem_90 {n : ℕ} {F : Type} [Field F] (w : Fin n → F)
    (o : Option (Fin n)) :
    (Matrix.of fun s t => wittSubspaceDef_132 w s (matrixDetDef_48 o t)).det = o.elim 1 w := by
  classical
  cases o with
  | none =>
    have : (Matrix.of fun s t => wittSubspaceDef_132 w s (matrixDetDef_48 none t)) = 1 := by
      ext s t; simp [wittSubspaceDef_132, matrixDetDef_48, Matrix.one_apply]
    simp [this]
  | some s =>
    have : (Matrix.of fun s' t => wittSubspaceDef_132 w s' (matrixDetDef_48 (some s) t)) =
        1 + Matrix.replicateCol Unit (w - Pi.single s (1 : F)) *
          Matrix.replicateRow Unit (Pi.single s (1 : F)) := by
      ext s' t
      by_cases ht : t = s
      · subst ht
        simp [wittSubspaceDef_132, matrixDetDef_48, Matrix.one_apply, Matrix.mul_apply, Pi.single_apply]
      · simp [wittSubspaceDef_132, matrixDetDef_48, Matrix.one_apply, Matrix.mul_apply, Pi.single_apply,
          Function.update_apply, ht]
    rw [this, Matrix.det_one_add_replicateCol_mul_replicateRow]
    simp

private theorem deriv_eq_of_mvpoly_poly_lem_222 {n N : ℕ} {F : Type} [Field F]
    {Φ : MvPolynomial (Option (Fin n)) ℤ}
    (hΦ : Φ.IsHomogeneous N) (y : Option (Fin n) → F) (hy : aeval y Φ = 0)
    (h0 : aeval y (pderiv none Φ) ≠ 0) :
    (mvpolyPolyDef_1334 Φ hΦ).MatrixLinearNs104 (wittSubspaceDef_616 y)
      (wittSubspaceDef_132 fun s => -aeval y (pderiv (some s) Φ) / aeval y (pderiv none Φ)) := by
  have diff_deriv_eq_lem_12 : ∀ o, aeval (wittSubspaceDef_616 y) (pderiv (artin_galois_eq_lem_7100 o) (rename artin_galois_eq_lem_7100 Φ)) =
      aeval y (pderiv o Φ) := by
    intro o
    rw [pderiv_rename inj_abs_lt_lem_14, aeval_rename, witt_subspace_eq_lem_154]
  refine ⟨fun _ => ?_, ?_, fun _ _ => rfl, fun (s : Fin n) _ => ?_⟩
  · change aeval (wittSubspaceDef_616 y) (rename artin_galois_eq_lem_7100 Φ) = 0
    rw [aeval_rename, witt_subspace_eq_lem_154, hy]
  · change (Matrix.of fun (_ _ : Unit) =>
      aeval (wittSubspaceDef_616 y) (pderiv (Sum.inr ()) (rename artin_galois_eq_lem_7100 Φ))).det ≠ 0
    rw [Matrix.det_unique, Matrix.of_apply]
    exact (diff_deriv_eq_lem_12 none).trans_ne h0
  · change ∑ l : Fin n ⊕ Unit, wittSubspaceDef_132 _ s l *
      aeval (wittSubspaceDef_616 y) (pderiv l (rename artin_galois_eq_lem_7100 Φ)) = 0
    rw [Fintype.sum_sum_type]
    simp only [wittSubspaceDef_132, Sum.elim_inl, Sum.elim_inr, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.univ_unique, Finset.sum_singleton]
    rw [show (Sum.inl s : Fin n ⊕ Unit) = artin_galois_eq_lem_7100 (some s) from rfl, diff_deriv_eq_lem_12,
      show (Sum.inr default : Fin n ⊕ Unit) = artin_galois_eq_lem_7100 none from rfl, diff_deriv_eq_lem_12]
    field_simp
    ring

private theorem log_height_eq_zero_lem_20 {n : ℕ} {F : Type} [Field F] [NumberField F] :
    logHeight (fun o : Option (Fin n) => o.elim (1 : F) fun _ => -1) = 0 := by
  have h := logHeight_pow (fun o : Option (Fin n) => o.elim (1 : F) fun _ => -1) 2
  have hsq : (fun o : Option (Fin n) => o.elim (1 : F) fun _ => -1) ^ 2 = 1 := by
    funext o
    cases o <;> simp
  rw [hsq, logHeight_one] at h
  push_cast at h
  linarith

private theorem witt_subspace_eq_of_mvpoly_poly_lem_364 {ι F : Type} [Field F] {φ : MvPolynomial ι ℤ}
    {D : ℕ} (hφ : φ.IsHomogeneous D) (t : F) (z : ι → F) : aeval (t • z) φ = t ^ D * aeval z φ := by
  conv_lhs => rw [φ.as_sum]
  conv_rhs => rw [φ.as_sum]
  simp only [map_sum, aeval_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  rw [hφ.degree_eq_sum_deg_support hα, ← Finset.prod_pow_eq_pow_sum]
  simp only [Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib]
  ring

private theorem witt_subspace_le_lem_496 (witt_subspace_eq_of_mvpoly_poly_lem_350 : WittSubspaceStruct50) (B : ℕ) (F : Type) [Field F]
    [NumberField F] : 0 ≤ artinGaloisDef_10 B F := by
  obtain ⟨h1, h2, -⟩ := (witt_subspace_eq_of_mvpoly_poly_lem_350 F).2 B
  rw [h2]
  exact mul_nonneg (Nat.cast_nonneg _) (by linarith)

private theorem witt_subspace_le_lem_1338 (witt_subspace_eq_of_mvpoly_poly_lem_350 : WittSubspaceStruct50) (A B : ℕ) (F : Type) [Field F]
    [NumberField F] : artinGaloisDef_10 A F + B ≤ artinGaloisDef_10 (A + B + 1) F := by
  obtain ⟨hA1, hA, h_measurable_hyp_14⟩ := (witt_subspace_eq_of_mvpoly_poly_lem_350 F).2 A
  obtain ⟨val_fld_5610, hC, -⟩ := (witt_subspace_eq_of_mvpoly_poly_lem_350 F).2 (A + B + 1)
  have hmono := h_measurable_hyp_14 (A + B + 1) (by omega)
  rw [hA, hC]
  push_cast
  have h1 : (A : ℝ) * mvpolyPolyIdealDef_30 A F ≤ A * mvpolyPolyIdealDef_30 (A + B + 1) F :=
    mul_le_mul_of_nonneg_left hmono (Nat.cast_nonneg _)
  have h2 : ((B : ℝ) + 1) * 1 ≤ (B + 1) * mvpolyPolyIdealDef_30 (A + B + 1) F :=
    mul_le_mul_of_nonneg_left val_fld_5610 (by positivity)
  nlinarith

theorem mvpoly_poly_log_height_exists_lem_12 : IsMonoEqPred := by
  intro witt_subspace_eq_of_mvpoly_poly_lem_350 E G hG card_le_lem_860 quot g n N Φ hn hΦ hb F _ _ x hx h0
  classical
  change (∃ (H : MvPolynomial (Fin n) ℤ) (k : ℕ), H ≠ 0 ∧ H.IsHomogeneous k ∧
      Bounded2 (E (4 * (g + 1) ^ 2) + G (g + 1) + 1) H ∧ aeval (x ∘ some) H = 0) ∨
    logHeight (fun i => aeval x (pderiv i Φ)) ≤
      (n + 1 / 2) * logHeight x + finrank ℚ F * artinGaloisDef_10 (E (4 * (g + 1) ^ 2) + G (g + 1) + 1) F
  set g' := 4 * (g + 1) ^ 2 with hg'
  have infPlaceFinPlaceDiscrDef := logHeight_nonneg x
  have val_fld_5594 : (0 : ℝ) ≤ finrank ℚ F * artinGaloisDef_10 (E g' + G (g + 1) + 1) F :=
    mul_nonneg (Nat.cast_nonneg _) (witt_subspace_le_lem_496 witt_subspace_eq_of_mvpoly_poly_lem_350 _ F)
  rcases Nat.eq_zero_or_pos n with rfl | hnpos
  · right
    have : Subsingleton (Option (Fin 0)) :=
      ⟨by rintro (_ | ⟨⟨_, h⟩⟩) (_ | ⟨⟨_, h'⟩⟩) <;> first | rfl | omega⟩
    rw [logHeight_eq_zero_of_subsingleton]
    push_cast at val_fld_5594 ⊢
    nlinarith
  by_cases hz : ∃ s, x (some s) = 0
  · obtain ⟨s, hs⟩ := hz
    left
    exact ⟨X s, 1, X_ne_zero s, isHomogeneous_X ℤ s, mvpoly_poly_inj_le_lem_8 (by omega) s, by simp [hs]⟩
  push Not at hz
  set s₀ : Fin n := ⟨0, hnpos⟩ with hs₀
  set t : F := (x (some s₀))⁻¹ with ht
  have matrix_linear_exists_lem_1318 : t ≠ 0 := inv_ne_zero (hz s₀)
  set y : Option (Fin n) → F := t • x with hy
  have hyΦ : aeval y Φ = 0 := by rw [hy, witt_subspace_eq_of_mvpoly_poly_lem_364 hΦ, hx, mul_zero]
  have h_step_hyp_53026 : ∀ i, aeval y (pderiv i Φ) = t ^ (N - 1) * aeval x (pderiv i Φ) := fun i =>
    witt_subspace_eq_of_mvpoly_poly_lem_364 hΦ.pderiv t x
  have h_step_hyp_18096 : aeval y (pderiv none Φ) ≠ 0 := by
    rw [h_step_hyp_53026]
    exact mul_ne_zero (pow_ne_zero _ matrix_linear_exists_lem_1318) h0
  have hy1 : y (some s₀) = 1 := by
    simp only [hy, Pi.smul_apply, smul_eq_mul, ht]
    exact inv_mul_cancel₀ (hz s₀)
  have hyz : ∀ s, y (some s) ≠ 0 := fun s => by
    simp only [hy, Pi.smul_apply, smul_eq_mul]
    exact mul_ne_zero matrix_linear_exists_lem_1318 (hz s)
  have h_log_height_hyp_54 : logHeight (fun i => aeval x (pderiv i Φ)) =
      logHeight (fun i => aeval y (pderiv i Φ)) := by
    have : (fun i => aeval y (pderiv i Φ)) = t ^ (N - 1) • fun i => aeval x (pderiv i Φ) := by
      funext i
      rw [h_step_hyp_53026, Pi.smul_apply, smul_eq_mul]
    rw [this, logHeight_smul_eq_logHeight _ (pow_ne_zero _ matrix_linear_exists_lem_1318)]
  have h_log_height_hyp_32 : logHeight y = logHeight x := logHeight_smul_eq_logHeight x matrix_linear_exists_lem_1318
  set c := aeval y (pderiv none Φ) with hc
  set w : Fin n → F := fun s => -aeval y (pderiv (some s) Φ) / c with hw
  set S := mvpolyPolyDef_1334 Φ hΦ with hS
  set x' := wittSubspaceDef_616 y with hx'
  let lead : S.B → S.σ := fun _ => s₀
  have hl : S.IsWittSubspaceEqPred1426 lead := fun _ => rfl
  have hyp : S.MatrixLinearNs104 x' (wittSubspaceDef_132 w) := deriv_eq_of_mvpoly_poly_lem_222 hΦ y hyΦ h_step_hyp_18096
  have hN : S.IsWittSubspaceNeZeroPred14 lead x' := ⟨fun s => hyz s, fun _ => hy1⟩
  have h_step_hyp_35856 : card (S.σ ⊕ S.ν) = n + 1 := by
    change card (Fin n ⊕ Unit) = n + 1
    simp
  obtain ⟨a, b, ha, hb', matrix_linear_eq_lem_8968⟩ := card_le_lem_860 S lead hl F x' (wittSubspaceDef_132 w) hyp hN
  have mvpoly_poly_ideal_exists_lem_42 : logHeight (fun i => aeval y (pderiv i Φ)) ≤
      logHeight (S.wittSubspaceDef_430 (wittSubspaceDef_132 w)) := by
    have hgy : (fun i => aeval y (pderiv i Φ)) = c • ((fun o : Option (Fin n) =>
        o.elim (1 : F) fun _ => -1) * fun o =>
          (Matrix.of fun s t => wittSubspaceDef_132 w s (matrixDetDef_48 o t)).det) := by
      funext o
      cases o with
      | none => simp [matrix_det_eq_lem_90, hc]
      | some s =>
        simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul, matrix_det_eq_lem_90, Option.elim_some,
          hw]
        field_simp
    rw [hgy, logHeight_smul_eq_logHeight _ h_step_hyp_18096]
    refine (logHeight_mul_le _ _).trans ?_
    rw [log_height_eq_zero_lem_20, zero_add]
    exact logHeight_comp_le (fun o => (⟨matrixDetDef_48 o, rfl⟩ :
      {I : S.σ → S.σ ⊕ S.ν // S.β ∘ I = S.β ∘ Sum.inl})) (S.wittSubspaceDef_430 (wittSubspaceDef_132 w))
  have h_step_hyp_9594 : ∀ β', logHeightDef S.β x' β' = logHeight x' := fun β' =>
    logHeight_comp_equiv (Equiv.subtypeUnivEquiv fun _ => Subsingleton.elim (α := Unit) _ _) x'
  have matrix_linear_le_lem_796 : ∀ l, logHeight₁ (x' l) ≤ logHeight x' := fun l => by
    rw [logHeight₁_eq_logHeight]
    have : (![x' l, 1] : Fin 2 → F) = x' ∘ ![l, Sum.inl s₀] := by
      funext i
      fin_cases i
      · rfl
      · exact hy1.symm
    rw [this]
    exact logHeight_comp_le _ _
  have h_log_height_hyp_70 : logHeight x' = logHeight x := (log_height_eq_lem_66 y).trans h_log_height_hyp_32
  set e := matrixLinearDef_892 S lead with he
  have hg2 : 2 ≤ g' := by nlinarith
  have hcard : card (S.WittSubspaceNs64 lead ⊕ (MatrixLinearStruct296 S lead ⊕ S.ν)) +
      card ((S.σ ⊕ S.ν) × (S.σ ⊕ S.ν) × Fin 3) ≤ g' := by
    rw [← Fintype.card_congr e, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, h_step_hyp_35856]
    nlinarith
  have hgg : g ≤ 2 ^ 2 ^ g' :=
    (show g ≤ g' by nlinarith).trans (Nat.lt_two_pow_self.le.trans
      (Nat.pow_le_pow_right (by norm_num) Nat.lt_two_pow_self.le))
  have hρ : ∀ i, Bounded2 (2 ^ 2 ^ g') (mvpolyPolyDef_468 S lead i) := by
    rintro (s | i)
    · exact mvpoly_poly_prop_lem_314 Nat.one_le_two_pow _
    · exact polynomial_rings_prop_of_mvpoly_poly_lem_1020 e.injective (polynomial_rings_prop_of_mvpoly_poly_lem_1020 inj_abs_lt_lem_14 (witt_subspace_prop_of_mvpoly_poly_lem_190 hb hgg))
  rcases quot g' (S.WittSubspaceNs64 lead) (MatrixLinearStruct296 S lead ⊕ S.ν) ((S.σ ⊕ S.ν) × (S.σ ⊕ S.ν) × Fin 3)
    (mvpolyPolyDef_468 S lead) (mvpolyPolyDef_1336 e x') (mvpolyPolyDef_1326 e x') hcard hρ (polynomial_rings_prop_lem_190 hg2 e x') F
    (x' ∘ e.symm) (fun s => wittSubspaceDef_132 w s.1 ∘ e.symm) (matrixLinearDef_1616 x')
    (matrixLinearDef_88 x' fun s => wittSubspaceDef_132 w s.1)
    (abelian_heights_eq_lem_1610 S lead x' (wittSubspaceDef_132 w) hyp hN) (matrix_linear_ne_zero_lem_314 e x')
    (fun s => deriv_sum_eq_lem_28 e x' _ s) with hex | hfr
  ·
    left
    obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, h_step_hyp_45232⟩ := hex
    have hE : E g' ≤ E g' + G (g + 1) + 1 := by omega
    let H' : MvPolynomial {s : Fin n // s₀ ≠ s} ℤ := H
    set P : MvPolynomial (Fin n) ℤ := rename Subtype.val H' with hP
    have h_step_hyp_40060 := matrix_linear_prop_of_mvpoly_poly_lem_218 s₀ P
    refine ⟨mvpolyPolySumDef_48 s₀ P, P.totalDegree,
      matrix_linear_ne_zero_of_mvpoly_poly_lem_10 s₀ (fun s hs h => hs h.symm) h_ne_zero_hyp_280, h_step_hyp_40060, ?_, ?_⟩
    · refine ⟨h_step_hyp_40060.totalDegree_le.trans ((totalDegree_rename_le _ _).trans (h_step_hyp_60686.1.trans hE)), ?_⟩
      exact (supp_coeff_le_of_mvpoly_poly_lem_34 s₀ P).trans
        ((supp_coeff_mem_of_mvpoly_poly_lem_74 Subtype.val_injective H').le.trans
          (h_step_hyp_60686.2.trans (Nat.pow_le_pow_right (by norm_num) hE)))
    · have hyv : aeval (y ∘ some) (mvpolyPolySumDef_48 s₀ P) = 0 := by
        rw [artin_galois_eq_of_mvpoly_poly_lem_86 s₀ P _ hy1, hP, aeval_rename]
        have h_supp_mem_hyp_54 : (y ∘ some) ∘ (Subtype.val : {s : Fin n // s₀ ≠ s} → Fin n) =
            (x' ∘ e.symm) ∘ Sum.inl := by
          funext s
          exact (congrArg x' (matrix_linear_eq_lem_8582 S lead s)).symm
        rw [h_supp_mem_hyp_54]
        exact h_step_hyp_45232
      have mvpoly_poly_supp_mem_lem_114 := witt_subspace_eq_of_mvpoly_poly_lem_364 h_step_hyp_40060 t (x ∘ some)
      rw [show t • (x ∘ some) = y ∘ some from rfl, hyv] at mvpoly_poly_supp_mem_lem_114
      exact (mul_eq_zero.mp mvpoly_poly_supp_mem_lem_114.symm).resolve_left (pow_ne_zero _ matrix_linear_exists_lem_1318)
  · right
    let idx : S.Frame → S.WittSubspaceNs64 lead → (S.σ ⊕ S.ν) × (S.σ ⊕ S.ν) × Fin 3 :=
      fun k t => (k.2.1 t, k.1 (S.β (.inl t.1)), k.2.2 t)
    have matrix_eq_lem_1888 : infPlaceFinPlaceDef_4 (S.wittSubspaceDef_178 lead x' (wittSubspaceDef_132 w)) (S.wittSubspaceDef_840 lead x') a b ≤
        (1 / (g' + 1) : ℝ) * ∑ l, logHeight₁ ((x' ∘ e.symm) l) + finrank ℚ F * artinGaloisDef_10 (E g') F :=
      hfr (fun v => idx (a v)) (fun v => idx (b v)) ha hb'
    have hsum : ∑ l, logHeight₁ ((x' ∘ e.symm) l) ≤ (n + 1 : ℝ) * logHeight x' := by
      calc ∑ l, logHeight₁ ((x' ∘ e.symm) l) = ∑ l, logHeight₁ (x' l) :=
            Equiv.sum_comp e.symm fun l => logHeight₁ (x' l)
        _ ≤ ∑ _l : S.σ ⊕ S.ν, logHeight x' := Finset.sum_le_sum fun l _ => matrix_linear_le_lem_796 l
        _ = (n + 1 : ℝ) * logHeight x' := by
            rw [Finset.sum_const, Finset.card_univ, h_step_hyp_35856, nsmul_eq_mul]
            push_cast
            ring
    have h_log_height_le_hyp_4 : 0 ≤ logHeight x' := logHeight_nonneg _
    have hε : (1 / (g' + 1) : ℝ) * ∑ l, logHeight₁ ((x' ∘ e.symm) l) ≤ 1 / 2 * logHeight x' := by
      have hgn : (2 * (n + 1) : ℝ) ≤ g' + 1 := by
        exact_mod_cast (by nlinarith : 2 * (n + 1) ≤ g' + 1)
      calc (1 / (g' + 1) : ℝ) * ∑ l, logHeight₁ ((x' ∘ e.symm) l)
          ≤ 1 / (g' + 1) * ((n + 1 : ℝ) * logHeight x') :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = (n + 1) / (g' + 1) * logHeight x' := by ring
        _ ≤ 1 / 2 * logHeight x' := by
            refine mul_le_mul_of_nonneg_right ?_ h_log_height_le_hyp_4
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            linarith
    have h_sum_hyp_6 : ∑ s, logHeightDef S.β x' (S.β (.inl s)) = n * logHeight x' := by
      simp only [h_step_hyp_9594, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      congr 1
      exact_mod_cast Fintype.card_fin n
    have val_fld_2938 : (G (card (S.σ ⊕ S.ν)) : ℝ) * finrank ℚ F ≤ G (g + 1) * finrank ℚ F := by
      rw [h_step_hyp_35856]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hG (by omega)) (Nat.cast_nonneg _)
    have h_finrank_le_hyp_52 : (finrank ℚ F : ℝ) * artinGaloisDef_10 (E g') F + G (g + 1) * finrank ℚ F ≤
        finrank ℚ F * artinGaloisDef_10 (E g' + G (g + 1) + 1) F := by
      have := mul_le_mul_of_nonneg_left (witt_subspace_le_lem_1338 witt_subspace_eq_of_mvpoly_poly_lem_350 (E g') (G (g + 1)) F)
        (Nat.cast_nonneg (finrank ℚ F) : (0 : ℝ) ≤ finrank ℚ F)
      nlinarith
    rw [h_log_height_hyp_54]
    rw [h_sum_hyp_6, h_log_height_hyp_70] at matrix_linear_eq_lem_8968
    rw [h_log_height_hyp_70] at hε
    linarith

end Arithmetic2.PointBounds
