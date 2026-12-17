module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyLt
public import Proofs.MvPolynomial.MvpolyAevalNeZero
public import Proofs.NumberField.NumberFieldMvpolyFinrankEq11
public import Proofs.MvPolynomial.MvpolyLocalizationRingHomEq
public import Proofs.NumberField.NumberFieldMvpolyMatrix78
public import Proofs.MvPolynomial.MvpolyLocalizationAlgHom2
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationDefs7
import Proofs.Norm.NormMod3

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs4389.AuxNs5524
open NumberField Height Module MvPolynomial aux_sym_5167.V.aux_sym_7037

private theorem aux_le_lem_4312 {G : ℕ → ℕ} (h_step_48755 : aux_sym_8606 G) (b : ℕ) : b ≤ G b :=
  ((Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)).trans (h_step_48755.2 b)

private theorem aux_le_lem_8292 {G : ℕ → ℕ} (h_step_48755 : aux_sym_8606 G) (m : ℕ) : G m ≤ aux_sym_7037.auxDef_10692 G m := by
  have h : m ≤ aux_sym_7037.auxDef_9762 m :=
    (Nat.le_add_right m 2).trans (Nat.le_self_pow (by positivity) _)
  exact h_step_48755.1 (h.trans ((aux_le_lem_4312 h_step_48755 _).trans (aux_le_lem_4312 h_step_48755 _)))

private theorem aeval_eq_of_mvpoly_finset_lem_2 {ι F : Type} [Field F] {T : Finset ι} (x : ι → F)
    (w : ι → MvPowerSeries T F) (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (p : MvPolynomial ι ℤ) :
    MvPowerSeries.constantCoeff (aeval w p) = aeval x p := by
  induction p using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, hw0]

private theorem alg_hom_aeval_eq_of_mvpoly_lem_20 {ι R K : Type} [CommRing R] [Algebra ℤ R] [CommRing K]
    [Algebra R K] (w : ι → R) (p : MvPolynomial ι ℤ) :
    aeval (fun i => algebraMap R K (w i)) p = algebraMap R K (aeval w p) := by
  induction p using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem finrank_aeval_le_of_intermediate_field_lem {G : ℕ → ℕ} (h_step_48755 : aux_sym_8606 G) (h_step_4500 : AuxNs32.AuxNs263 G) {k : Type}
    [Field k] [NumberField k] {r : ℕ} {h_step_17734 : Type} {ρ : h_step_17734 → MvPolynomial (Fin (r + 1)) k}
    (ω : AuxNs2798 ρ) {F : Type} [Field F] [NumberField F] [Algebra k F] (z : Fin (r + 1) → F)
    {ι : Type} [Fintype ι] (T : Finset ι) (aux_sym_6104 : ι → MvPolynomial ι ℤ) (x : ι → F)
    (hx : mvpolyFinsetAevalDef_14 T aux_sym_6104 x) (m : ℕ) (hm : ∀ i ∉ T, aux_sym_388 m (aux_sym_6104 i)) (hcard : Fintype.card ι ≤ m)
    (aux_sym_10735 : Fin (r + 1) → ι) (hxc : ∀ l, x (aux_sym_10735 l) = z l) (w : ι → MvPowerSeries T F)
    (hw0 : ∀ l, MvPowerSeries.constantCoeff (w l) = x l)
    (h_step_41654 : ∀ t : T, w t = algebraMap F (MvPowerSeries T F) (x t) + MvPowerSeries.X t)
    (hw : ∀ i ∉ T, aeval w (aux_sym_6104 i) = 0) (Z : AuxNs455 k r)
    (e : Z.K →ₐ[k] FractionRing (MvPowerSeries T F))
    (h_step_36913 : ∀ l, e (Z.ξ l) = algebraMap _ _ (w (aux_sym_10735 l))) (I₀ : Fin Z.n → Fin ω.g)
    (h_step_19653 : Fintype.card (Fin Z.n → Fin ω.g) ≤ aux_sym_7037.auxDef_9762 m) (aux_sym_4818 : MvPolynomial ι ℤ)
    (h_step_44293 : aeval x aux_sym_4818 ≠ 0) (P : (Fin Z.n → Fin ω.g) → MvPolynomial ι ℤ)
    (hP : ∀ I, aux_sym_388 (aux_sym_7037.auxDef_9762 m) (P I))
    (hPe : ∀ I, e (Z.aux_sym_14 (fun a i => Z.aux_sym_198 ω a (Z.D i)) I) *
      algebraMap _ (FractionRing (MvPowerSeries T F)) (aeval w aux_sym_4818) ^ Z.n =
        algebraMap _ _ (aeval w (P I)))
    (hI₀ : Z.aux_sym_14 (fun a i => Z.aux_sym_198 ω a (Z.D i)) I₀ ≠ 0) (hP₀ : aeval x (P I₀) ≠ 0)
    (halg : ∀ l, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun I =>
      Z.aux_sym_14 (fun a i => Z.aux_sym_198 ω a (Z.D i)) I / Z.aux_sym_14 (fun a i => Z.aux_sym_198 ω a (Z.D i)) I₀))
        (Z.ξ l))
    (aux_sym_2099 : ¬ aux_sym_6190 (G (aux_sym_7037.aux_sym_3567 G m)) fun t : T => x t) (l : Fin (r + 1)) :
    logHeight₁ (z l) ≤
      (aux_sym_7037.auxDef_10692 G m + 1) * (logHeight (fun I => aeval x (P I)) + 2 * finrank ℚ F) := by
  classical
  have : CharZero (FractionRing (MvPowerSeries T F)) :=
    charZero_of_injective_algebraMap (R := F) (RingHom.injective _)
  have h_step_50180 := h_step_4500.aux_sym_1762
  have h_step_29959 := h_step_4500.dependent
  have h_step_51424 := h_step_4500.norm
  have h_step_31211 := h_step_4500.aux_lem_316
  set M := Z.aux_sym_14 (fun a i => Z.aux_sym_198 ω a (Z.D i)) with hM
  set W : ι → FractionRing (MvPowerSeries T F) := fun i => algebraMap _ _ (w i) with h_step_33335
  have hWp := fun p : MvPolynomial ι ℤ =>
    alg_hom_aeval_eq_of_mvpoly_lem_20 (K := FractionRing (MvPowerSeries T F)) w p
  have hinj := IsFractionRing.injective (MvPowerSeries T F) (FractionRing (MvPowerSeries T F))
  have hD : algebraMap _ (FractionRing (MvPowerSeries T F)) (aeval w aux_sym_4818) ≠ 0 := by
    refine (map_ne_zero_iff _ hinj).2 fun h => h_step_44293 ?_
    rw [← aeval_eq_of_mvpoly_finset_lem_2 x w hw0, h, map_zero]
  have he : Function.Injective e := e.toRingHom.injective
  set a : (Fin Z.n → Fin ω.g) → FractionRing (MvPowerSeries T F) := fun I =>
    algebraMap _ _ (aeval w (P I)) / algebraMap _ _ (aeval w (P I₀)) with h_step_39045
  have h_step_11362 : algebraMap _ (FractionRing (MvPowerSeries T F)) (aeval w (P I₀)) ≠ 0 := by
    rw [← hPe I₀]
    exact mul_ne_zero ((map_ne_zero_iff _ he).2 hI₀) (pow_ne_zero _ hD)
  have haM : ∀ I, a I = e (M I / M I₀) := fun I => by
    simp only [h_step_39045, ← hPe, map_div₀]
    exact mul_div_mul_right _ _ (pow_ne_zero _ hD)
  have ha : ∀ I, AuxNs6360 (aux_sym_7037.auxDef_9762 m) W (a I) := fun I =>
    ⟨P I, P I₀, hP I, hP I₀, fun h => h_step_11362 ((hWp _).symm.trans h),
      ((congrArg (· * a I) (hWp (P I₀))).trans (mul_div_cancel₀ _ h_step_11362)).trans (hWp (P I)).symm⟩
  let E : AuxNs1828 :=
    { K := FractionRing (MvPowerSeries T F), τ := T, y := fun t => W t,
      indep := by
        convert localization_alg_hom_lem (T := T) (F := F) (fun t => x t) using 1
        all_goals first
          | exact Subsingleton.elim _ _
          | (funext t; simp only [h_step_33335, h_step_41654]) }
  have h_step_30533 : ∀ l, aux_sym_9536 (G m) E.y (W l) :=
    h_step_31211 m ι (FractionRing (MvPowerSeries T F)) T aux_sym_6104 W hcard hm (by
      convert localization_alg_hom_of_mvpoly_lem T aux_sym_6104 x hx w hw0 hw using 1
      exact Subsingleton.elim _ _)
  have h_step_42039 : IsAlgebraic (IntermediateField.adjoin ℚ (Set.range a)) (W (aux_sym_10735 l)) := by
    let φ := e.toRingHom.toRatAlgHom
    have aux_sym_5060 : (IntermediateField.adjoin ℚ (Set.range fun I => M I / M I₀)).map φ =
        IntermediateField.adjoin ℚ (Set.range a) := by
      rw [IntermediateField.adjoin_map, ← Set.range_comp]
      congr 2
      funext I
      exact (haM I).symm
    have h := (halg l).ringHom_of_comp_eq
      ((IntermediateField.adjoin ℚ (Set.range fun I => M I / M I₀)).equivMap φ) e
      (AlgEquiv.injective _) (RingHom.ext fun _ => rfl)
    rw [aux_sym_5060, h_step_36913 l] at h
    exact h
  have hτ : Fintype.card E.τ ≤ m :=
    (Fintype.card_le_of_injective (Subtype.val : T → ι) Subtype.val_injective).trans hcard
  obtain ⟨L, A, hL, hA, hlead, hrel⟩ :=
    mvpoly_aeval_ne_zero_of_intermediate_field_lem_10 h_step_48755 h_step_50180 h_step_29959 E W m hτ h_step_30533 h_step_19653 a ha (W (aux_sym_10735 l)) (h_step_30533 (aux_sym_10735 l)) h_step_42039
  have hspec := localization_alg_hom_of_mvpoly_lem_3 w x hw0 P (P I₀) hP₀
  have h_step_24227 : aeval (fun I => aeval x (P I) / aeval x (P I₀)) (A (Fin.last L)) ≠ 0 :=
    aeval_ne_zero_of_mvpoly_lem_12 h_step_48755 h_step_51424 E W Subtype.val rfl a m
      (fun j => aux_sym_9536.mono (aux_le_lem_8292 h_step_48755 m) (h_step_30533 j))
      (fun j => aux_lem_755 h_step_48755 h_step_50180 E W m h_step_30533 a ha j)
      (A (Fin.last L)) (hA _) hlead x _ hspec aux_sym_2099
  have h_step_32783 : ∑ j, aeval (fun I => aeval x (P I) / aeval x (P I₀)) (A j) * z l ^ (j : ℕ) = 0 := by
    let R : MvPolynomial (ι ⊕ (Fin Z.n → Fin ω.g)) ℤ :=
      ∑ j, rename Sum.inr (A j) * X (Sum.inl (aux_sym_10735 l)) ^ (j : ℕ)
    have h2 := hspec R (by
      simp only [R, map_sum, map_mul, map_pow, aeval_rename, aeval_X, Sum.elim_inl,
        Sum.elim_comp_inr]
      exact hrel)
    simp only [R, map_sum, map_mul, map_pow, aeval_rename, aeval_X, Sum.elim_inl,
      Sum.elim_comp_inr] at h2
    rw [← hxc]
    exact h2
  have aux_sym_5102 := finrank_log_le_of_number_field_lem_21 A hA (fun I => aeval x (P I)) I₀ hP₀ (z l) h_step_24227 h_step_32783
  have hh := logHeight_nonneg (fun I => aeval x (P I))
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have aux_sym_5417 : Real.log ((L : ℝ) + 1) ≤ aux_sym_7037.auxDef_10692 G m := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < L + 1 by positivity)
    have hL' : (L : ℝ) ≤ aux_sym_7037.auxDef_10692 G m := by exact_mod_cast hL
    linarith
  have h_step_11388 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have hS : (0 : ℝ) ≤ aux_sym_7037.auxDef_10692 G m := Nat.cast_nonneg _
  have h1 : (finrank ℚ F : ℝ) * Real.log (L + 1) ≤ finrank ℚ F * aux_sym_7037.auxDef_10692 G m :=
    mul_le_mul_of_nonneg_left aux_sym_5417 hd
  have h2 : (aux_sym_7037.auxDef_10692 G m : ℝ) * finrank ℚ F * Real.log 2 ≤ aux_sym_7037.auxDef_10692 G m * finrank ℚ F :=
    mul_le_of_le_one_right (mul_nonneg hS hd) h_step_11388
  nlinarith

end AuxNs3019.AuxNs4389.AuxNs5524
