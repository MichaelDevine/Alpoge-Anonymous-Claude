module

public import Proofs.CoreArithmetic.CoreArithmeticNs762TotSumEq1594

@[expose] public section

open Finset
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs762.CoreArithmeticNs3798
open Flat (PolynomialRingsNs1990)
variable {H : CoreArithmeticNs2198} {K K' K'' : Type} [Fintype K] [Fintype K'] [Fintype K''] (F : Flat) {h s G R : ℝ}

def combinatorics_graph_le_lem_538 (R G : ℝ) : ℝ := Real.exp (Real.pi * R * Real.log 2 / G)

theorem log_exp_card_le_lem_34 (R G : ℝ) : 0 < combinatorics_graph_le_lem_538 R G := Real.exp_pos _

theorem log_exp_le_of_norm_lem_8 {Q : Type} [Fintype Q] (q : Q → EuclideanPlaneR2) (hG : 0 < G) (hh : 0 ≤ h) (hR : 0 ≤ R)
    (hq : ∀ p, ‖q p‖ ≤ R ∨ q p = !₂[0, h]) :
    Real.exp ((PolynomialRingsNs1990 (Sum.elim (fun v : coreArithmeticDef_1360 H.L => H.norm_iff_lem h s v) q) - PolynomialRingsNs1990 fun v : coreArithmeticDef_1360 H.L => H.norm_iff_lem h s v) *
      Real.log (Fintype.card Bool) / G) ≤ combinatorics_graph_le_lem_538 R G := by
  have h1 : PolynomialRingsNs1990 (Sum.elim (fun v : coreArithmeticDef_1360 H.L => H.norm_iff_lem h s v) q) ≤ h + Real.pi * R := by
    refine tensor_liouville_le_of_norm_lem_2 _ hh hR ?_
    rintro (⟨v, core_arithmetic_eq_lem_15176⟩ | p)
    · simp only [coreArithmeticDef_1360, mem_insert, mem_singleton] at core_arithmetic_eq_lem_15176
      rcases core_arithmetic_eq_lem_15176 with rfl | rfl
      exacts [.inl (norm_zero.trans_le hR), .inr ⟨h, ⟨hh, le_rfl⟩, rfl⟩]
    · exact (hq p).imp_right fun e => ⟨h, ⟨hh, le_rfl⟩, e⟩
  have h2 := H.norm_le_lem_1098 hh s
  have h3 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  rw [combinatorics_graph_le_lem_538, Fintype.card_bool, Nat.cast_ofNat]
  gcongr
  linarith

def IsCoreArithmeticNeZeroPred12 (P : CoreArithmeticNs3798 H K') (Z : CoreArithmeticNs3798 H K) (h s : ℝ) : CoreArithmeticNs3752 :=
  ((core_arithmetic_eq_lem_10314 H K ⊞ Z).coreArithmeticDef_2640 h s).coreArithmeticDef_2944 .o fun x => (computable_abs_exists_lem P h (convexMeasureDef_462 (core_arithmetic_eq_lem_10314 H K) Z h s .o x)).IsMatrixDetNeZeroPred8 F

theorem norm_abs_ne_zero_lem_2 {P : CoreArithmeticNs3798 H K'} (hP : (P.coreArithmeticDef_2640 h h).T ≠ 0) : ∀ m, (computable_abs_exists_lem P h m).T ≠ 0 := by
  rintro (_ | _)
  exacts [core_arithmetic_ne_zero_lem_394, hP]

theorem core_arithmetic_le_of_norm_lem_18 {P : CoreArithmeticNs3798 H K'} (hP : (P.coreArithmeticDef_2640 h h).T ≠ 0) (Z : CoreArithmeticNs3798 H K) (hG : 0 < G) (hh : 0 ≤ h) (hR : 0 ≤ R)
    (hd : ∀ l, ‖H.d l‖ ≤ R) : (P.matrixDef_316 K ⊞ Z).ex F h s G ≤ (IsCoreArithmeticNeZeroPred12 F P Z h s).ex F G * combinatorics_graph_le_lem_538 R G := by
  have h1 := ((CoreArithmeticNs3752.combinatorics_graph_prop_lem_1560 ((P.matrixDef_316 K ⊞ Z).coreArithmeticDef_2640 h s) .o (convexMeasureDef_462 (P.matrixDef_316 K) Z h s .o) H.d).trans
    (abs_lt_lem_414 P Z h s).1).combinatorics_graph_le_lem_722 F hG
  have h2 := CoreArithmeticNs3752.log_exp_card_le_lem_6 F ((core_arithmetic_eq_lem_10314 H K ⊞ Z).coreArithmeticDef_2640 h s) (coreArithmeticDef_1360 H.L) (convexMeasureDef_462 (core_arithmetic_eq_lem_10314 H K) Z h s) (core_arithmetic_eq_lem_11514 _ _ h s) core_arithmetic_le_lem_850
    (computable_abs_exists_lem P h) (norm_abs_ne_zero_lem_2 hP) hG
  refine h1.trans (h2.trans (mul_le_mul_of_nonneg_left (log_exp_le_of_norm_lem_8 _ hG hh hR ?_) (CoreArithmeticNs3752.exp_ne_zero_lem_4 F _ _)))
  rintro ⟨_ | _, v⟩
  · exact v.elim
  · rcases v with _ | _ | _ | l
    exacts [.inl (norm_zero.trans_le hR), .inr rfl, .inr rfl, .inl (hd l)]

theorem core_arithmetic_le_of_norm_lem_14 {P : CoreArithmeticNs3798 H K'} (hP : (P.coreArithmeticDef_2640 h h).T ≠ 0) (Z : CoreArithmeticNs3798 H K) (hG : 0 < G) (hh : 0 ≤ h) (hR : 0 ≤ R)
    (hd : ∀ l, ‖H.d l‖ ≤ R) : (IsCoreArithmeticNeZeroPred12 F P Z h s).ex F G ≤ (P.matrixDef_316 K ⊞ Z).ex F h s G * combinatorics_graph_le_lem_538 R G := by
  have h1 := CoreArithmeticNs3752.combinatorics_graph_le_lem_842 F ((core_arithmetic_eq_lem_10314 H K ⊞ Z).coreArithmeticDef_2640 h s) .o (convexMeasureDef_462 (core_arithmetic_eq_lem_10314 H K) Z h s .o) (computable_abs_exists_lem P h) (norm_abs_ne_zero_lem_2 hP) hG
  have h2 := CoreArithmeticNs3752.log_exp_card_le_lem_8 F ((P.matrixDef_316 K ⊞ Z).coreArithmeticDef_2640 h s) (coreArithmeticDef_1360 H.L) (convexMeasureDef_462 (P.matrixDef_316 K) Z h s) (core_arithmetic_eq_lem_11514 _ _ h s) core_arithmetic_le_lem_850 H.d hG
  exact h1.trans (((abs_lt_lem_414 P Z h s).2.combinatorics_graph_le_lem_722 F hG).trans (h2.trans
    (mul_le_mul_of_nonneg_left (log_exp_le_of_norm_lem_8 _ hG hh hR fun l => .inl (hd l)) (CoreArithmeticNs3752.exp_ne_zero_lem_4 F _ _))))

theorem core_arithmetic_prop_lem_1884 {P : CoreArithmeticNs3798 H K'} {P' : CoreArithmeticNs3798 H K''} (core_arithmetic_eq_lem_15176 : (P.coreArithmeticDef_2640 h h).IsMatrixDetNeZeroPred8 F ≤ (P'.coreArithmeticDef_2640 h h).IsMatrixDetNeZeroPred8 F) (Z : CoreArithmeticNs3798 H K) :
    (IsCoreArithmeticNeZeroPred12 F P Z h s).TensorLiouvilleNs146 (IsCoreArithmeticNeZeroPred12 F P' Z h s) := by
  refine tensor_liouville_prop_lem_224 id (fun v _ _ e => e v rfl) (fun _ => rfl) fun x _ => ?_
  have e := fun g => sum_eq_lem_1388 ((core_arithmetic_eq_lem_10314 H K ⊞ Z).coreArithmeticDef_2640 h s) .o g x
  refine (e _).trans_le (le_of_le_of_eq (add_le_add le_rfl ?_) (e _).symm)
  obtain ⟨a, b, k, x, rfl⟩ := CoreArithmeticNs2748.ArtinGaloisStruct498 x
  rcases a with a | a
  exacts [core_arithmetic_eq_lem_15176, le_rfl]

theorem core_arithmetic_prop_of_norm_lem {P : CoreArithmeticNs3798 H K'} {P' : CoreArithmeticNs3798 H K''} (hP : (P.coreArithmeticDef_2640 h h).T ≠ 0) (core_arithmetic_eq_lem_15176 : P.ex F h h h ≤ P'.ex F h h h)
    (hG : 0 < G) (hh : 0 < h) (hR : 0 ≤ R) (hd : ∀ l, ‖H.d l‖ ≤ R) :
    Le F h s G (combinatorics_graph_le_lem_538 R G ^ 2) (P.matrixDef_316 K) (P'.matrixDef_316 K) := by
  intro Z
  have hP' : (P'.coreArithmeticDef_2640 h h).T ≠ 0 := fun h0 => (CoreArithmeticNs3752.exp_lt_lem_30 F h hP).not_ge (core_arithmetic_eq_lem_15176.trans_eq (ite_eq_left h0))
  have hv' : (P.coreArithmeticDef_2640 h h).IsMatrixDetNeZeroPred8 F ≤ (P'.coreArithmeticDef_2640 h h).IsMatrixDetNeZeroPred8 F := by
    rwa [ex, ex, CoreArithmeticNs3752.ex, CoreArithmeticNs3752.ex, ite_eq_right hP, ite_eq_right hP', Real.exp_le_exp,
      div_le_div_iff_of_pos_right hh] at core_arithmetic_eq_lem_15176
  have h1 := core_arithmetic_le_of_norm_lem_18 F (s := s) hP Z hG hh.le hR hd
  have h2 := ((core_arithmetic_prop_lem_1884 F (s := s) hv' Z).combinatorics_graph_le_lem_722 F hG).trans (core_arithmetic_le_of_norm_lem_14 F hP' Z hG hh.le hR hd)
  refine h1.trans ((mul_le_mul_of_nonneg_right h2 (log_exp_card_le_lem_34 R G).le).trans_eq ?_)
  ring

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs762.CoreArithmeticNs3798
