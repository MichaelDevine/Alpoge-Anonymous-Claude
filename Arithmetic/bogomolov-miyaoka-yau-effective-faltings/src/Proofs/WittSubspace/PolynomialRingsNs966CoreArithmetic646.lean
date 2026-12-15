import Proofs.ArtinGalois.ConvexMeasureNs2086ArtinGaloisNe
import Proofs.ArtinGalois.ArtinGaloisNs2334Le56
import Proofs.MatrixLinear.ArtinGaloisNs2334CombinatoricsGraphLe
import Proofs.AbelianHeights.AbelianHeightsNs390BoundsWittSubspaceMvpoly
import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2

noncomputable section

namespace Arithmetic2.MilnorWood.PolynomialRingsNs966
open AbcStatement MvPolynomial NumberField Height Module Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.PolynomialRingsNs264.AbelianHeightsNs390
open Arithmetic2.CompleteVarieties.CoreArithmeticNs2554.ArtinGaloisNs2334 (prod_eq_lem_342 abs_le_lem_20)

variable {d : ℕ}

private def coreArithmeticDef_646 (a : Fin (d + 2)) : MvPolynomial (Fin (d + 1)) ℤ := Fin.cases 0 X a

variable (d) in
private def boundary_2 : MvPolynomial (Fin (d + 1)) ℤ := ∏ p ∈ Finset.univ.offDiag, (coreArithmeticDef_646 p.1 - coreArithmeticDef_646 p.2)

private theorem sum_mem_lem_1996 :
    (boundary_2 d).IsHomogeneous (∑ _ ∈ (Finset.univ : Finset (Fin (d + 2))).offDiag, 1) :=
  have h : ∀ a : Fin (d + 2), (coreArithmeticDef_646 a).IsHomogeneous 1 :=
    Fin.cases (isHomogeneous_zero _ _ _) fun b => isHomogeneous_X _ b
  IsHomogeneous.prod _ _ _ fun p _ => (h p.1).sub (h p.2)

private theorem mvpoly_poly_eq_lem_662 {F : Type} [CommRing F] {y : Fin (d + 2) → F} (h₀ : y 0 = 0) :
    aeval (y ∘ Fin.succ) (boundary_2 d) = ∏ p ∈ Finset.univ.offDiag, (y p.1 - y p.2) := by
  have h : ∀ a, aeval (y ∘ Fin.succ) (coreArithmeticDef_646 a) = y a := Fin.cases (by simp [coreArithmeticDef_646, h₀]) fun b => by simp [coreArithmeticDef_646]
  simp [boundary_2, h]

private theorem witt_subspace_eq_lem_3284 : Bounded2 ((d + 2) * (d + 2) * 2) (boundary_2 d) := by
  have h : ∀ a : Fin (d + 2), Bounded2 1 (coreArithmeticDef_646 a) :=
    Fin.cases (combinatorics_graph_eq_lem_6106 _ Unit 1 1 0 0).2.1 (combinatorics_graph_eq_lem_6106 _ Unit 1 1 0 0).2.2.1
  refine witt_subspace_prop_of_mvpoly_poly_lem_190 ?_ ((combinatorics_graph_eq_lem_6106 _ _ 2 2 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ fun p _ => ?_).2
  · simp [Finset.offDiag_card]
  · rw [sub_eq_add_neg]
    exact (combinatorics_graph_eq_lem_6106 _ Unit 1 1 _ _).2.2.2.2.2.1 (h _) ((combinatorics_graph_eq_lem_6106 _ Unit 1 1 _ 0).2.2.2.2.1 (h _))

private theorem val_ne_zero_lem_86 (X : ConvexMeasureNs2086 d) : aeval (X.y ∘ Fin.succ) (boundary_2 d) ≠ 0 := by
  rw [mvpoly_poly_eq_lem_662 X.zero]
  exact Finset.prod_ne_zero_iff.2 fun p hp => sub_ne_zero.2 (X.injective.ne (Finset.mem_offDiag.1 hp).2.2)

private theorem witt_subspace_prop_of_val_lem_2 (X : ConvexMeasureNs2086 d) (O : ValuationSubring X.K) (hO : ∀ q : ℚ, (q : X.K) ∈ O) (c : X.K)
    (hx : ∀ i : Fin (d + 1), X.y i.succ / c ∈ O)
    (h : O.valuation (aeval (fun i : Fin (d + 1) => X.y i.succ / c) (boundary_2 d)) = 1) : X.CoreArithmeticNs3170 O := by
  have mem : ∀ a, X.y a / c ∈ O := Fin.cases (by simp [X.zero]) hx
  rw [show (fun i : Fin (d + 1) => X.y i.succ / c) = (fun a => X.y a / c) ∘ Fin.succ from rfl,
    mvpoly_poly_eq_lem_662 (by simp [X.zero]), map_prod, Finset.prod_eq_one_iff_of_le_one' fun p _ =>
      (O.valuation_le_one_iff _).2 (O.toSubring.sub_mem (mem _) (mem _))] at h
  have hc : O.valuation c = 1 := by simpa [X.zero, X.one] using h (1, 0) (by simp)
  refine ⟨⟨hO, fun a => ?_⟩, fun a b hab => ?_⟩
  · have := (O.valuation_le_one_iff _).2 (mem a)
    rwa [map_div₀, hc, div_one, O.valuation_le_one_iff] at this
  · simpa [← sub_div, hc] using h (a, b) (by simpa using hab)

private theorem witt_subspace_mem_of_fin_place_lem_4 {F : Type} [Field F] [NumberField F] {y : Fin (d + 2) → F} (h₀ : y 0 = 0) (h₁ : y 1 = 1)
    (w : FinitePlace F) (b : Fin (d + 1)) (e : ℕ) (h : w (aeval (y ∘ Fin.succ) (boundary_2 d)) < w (y b.succ) ^ e) :
    w ∈ IsFinPlaceAbsExistsPred y := by
  by_contra hw
  simp only [IsFinPlaceAbsExistsPred, Set.mem_setOf_eq, not_exists, not_and, not_lt] at hw
  have one : ∀ i j, i ≠ j → w (y i - y j) = 1 := fun i j hij => le_antisymm
    (by simpa [h₀, h₁] using hw 1 0 i j one_ne_zero) (by simpa [h₀, h₁] using hw i j 1 0 hij)
  have hb : w (y b.succ) = 1 := by simpa [h₀] using one b.succ 0 (Fin.succ_ne_zero b)
  rw [mvpoly_poly_eq_lem_662 h₀, map_prod, Finset.prod_eq_one fun p hp => one _ _ (Finset.mem_offDiag.1 hp).2.2, hb] at h
  simp at h

private theorem matrix_linear_prop_of_matrix_lem (count : WittSubspaceNs1084.IsFinrankAbsSumExistsPred2) (sums : MatrixLinearNs110.FinPlaceInjStruct4) {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G)
    (witt_subspace_eq_of_mvpoly_poly_lem_350 : PolynomialRingsNs10.CoreArithmeticNs134 G) (small : IsPolynomialRingsExistsPred382 G) {e : ℕ → ℕ → ℕ} {err : ℕ → ℕ → ℕ → ℝ → ℝ} (core_arithmetic_eq_of_log_lem_2 : DivisorialModels.WittSubspaceNs612 e err)
    {g : ℕ} (X : ConvexMeasureNs2086 d) (hy : X.ConvexMeasureNs1988 g X.y) : ∃ m : ℕ, 0 < m ∧ ∀ (F : Type) [Field F] [NumberField F]
      (y : Fin (d + 2) → F), Function.Injective y → Specialises X.y y →
      Exceptional (e (G^[5] g) (finrank ℚ F)) (y ∘ X.T) ∨ (1 - 2 / (g + 1)) * (logHeight y / finrank ℚ F) ≤
        primeSum (IsFinPlaceAbsExistsPred y) / finrank ℚ F + err (G^[5] g) m (finrank ℚ F) (Real.log |(discr F : ℝ)|) / m := by
  classical
  obtain ⟨m, j, f, hm, h_le_hyp_3750, hgm, hf, hsize, sumDef_264⟩ := small g d X hy
  refine ⟨m, hm, fun F _ _ y hinj hspec => ?_⟩
  set P := X.idealDef_2 sum_mem_lem_1996 (val_ne_zero_lem_86 X) with h_step_hyp_50862
  have hd : d + 2 ≤ G^[0] g := hy.1
  have hP : ∀ i, 2 ≤ i → IsWittSubspaceLePred70 (G^[i] g) P X.index := fun i hi => X.artin_galois_eq_lem_8160 _ _
    ⟨hG.up hd (Nat.zero_le i), fun a => artin_galois_prop_lem_3028 (hG.core_arithmetic_le_lem_262 i g) (hy.2 a)⟩ (witt_subspace_prop_of_mvpoly_poly_lem_190
      (hG.up (hG.tensor_liouville_le_lem_8 (hG.tensor_liouville_le_lem_8 hd hd) (hG.up (le_trans (by omega) hd) (Nat.zero_le 1))) hi) witt_subspace_eq_lem_3284)
  have hm₁ : m + j ≤ G^[1] g := h_le_hyp_3750
  have mvpoly_poly_eq_lem_126 := fun {σ : Type} (i : σ) => (combinatorics_graph_eq_lem_6106 σ Unit 1 1 0 0).2.2.1 i
  have combinatorics_graph_prop_of_mvpoly_poly_lem_68 := fun {σ : Type} {s : ℕ} {p : MvPolynomial σ ℤ} => (combinatorics_graph_eq_lem_6106 σ Unit s s p 0).2.2.2.2.2.2.2.1
  have deriv_eq_lem_116 := fun {σ : Type} {s t : ℕ} {p q : MvPolynomial σ ℤ} => (combinatorics_graph_eq_lem_6106 σ Unit s t p q).2.2.2.2.2.2.1
  let E : ArtinGaloisNs758 := ⟨X.K, Fin X.n, P.x ∘ X.index, (hP 2 le_rfl).2.1⟩
  have hquot : ∀ i, QuotOfSize (G^[5] g) P.x (P.x i ^ j * f / P.matrixDetDef_90 (P.x ∘ X.index) ^ m) := fun i => by
    have hn : X.n ≤ d + 2 := by simpa using Fintype.card_le_of_injective _ X.basis.1.injective.of_comp
    have h₄ : AlgOfSize (G (G^[3] g)) E.y (P.x i ^ j * f / P.matrixDetDef_90 (P.x ∘ X.index) ^ m) := by
      refine (witt_subspace_eq_of_mvpoly_poly_lem_350.2.1 E _ (Option (Fin (d + 1)))).1 (fun o => o.elim f P.x) _ ?_
        ⟨MvPolynomial.X (some i) ^ j * MvPolynomial.X none * (∏ c, MvPolynomial.X (some (X.index c))) ^ m, 1,
          ?_, ?_, by simp, ?_⟩
      · rintro (_ | b)
        · change AlgOfSize _ ((X.y ∘ Fin.succ) ∘ X.index) f
          rw [X.mvpoly_poly_ne_zero_lem_28]
          exact artin_galois_prop_lem_3028 (hG.up (i := 1) le_rfl (by norm_num)) hsize
        · exact (hP 3 (by norm_num)).2.2.1 b
      · refine witt_subspace_prop_of_mvpoly_poly_lem_190 ?_ (deriv_eq_lem_116 (deriv_eq_lem_116 (combinatorics_graph_prop_of_mvpoly_poly_lem_68 (mvpoly_poly_eq_lem_126 _) j) (mvpoly_poly_eq_lem_126 _)) (combinatorics_graph_prop_of_mvpoly_poly_lem_68
          ((combinatorics_graph_eq_lem_6106 _ _ 1 1 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ fun c _ => mvpoly_poly_eq_lem_126 _).2 m))
        refine hG.log_le_lem_14 (hG.up (le_trans (by omega) hm₁) (by norm_num)) (hG.tensor_liouville_le_lem_8 (le_trans (by omega) hm₁) ?_)
        simpa using hG.up (hn.trans hd) (Nat.zero_le 1)
      · exact witt_subspace_prop_of_mvpoly_poly_lem_190 (Nat.zero_le _) (by simpa using combinatorics_graph_prop_of_mvpoly_poly_lem_68 (mvpoly_poly_eq_lem_126 none) 0)
      · simp [prod_eq_lem_342 (X.matrixSumDef_8 _ (val_ne_zero_lem_86 X)), P]
    rw [Function.iterate_succ_apply' G 4]
    rw [← Function.iterate_succ_apply' G 3] at h₄
    exact witt_subspace_eq_of_mvpoly_poly_lem_350.2.2.2.2.1 E _ _ P.x _ ⟨by simpa [E] using (abs_le_lem_20 (hP 4 (by norm_num))).1,
      by simpa using (abs_le_lem_20 (hP 4 (by norm_num))).2, (hP 4 (by norm_num)).2.2.1⟩ h₄ (P.adjoin_x.ge trivial)
  have log_height_le_lem_26 : ∀ i, DivisorialModels.IsValExistsPred36 P m 0 (P.x i ^ j * f) := fun i O b hO hx => by
    obtain ⟨u, hu, hle⟩ := sumDef_264 i.succ O hO
    have coeff_ne_zero_of_val_lem : matrixLinearDef_1496 X.D u ≠ 0 := fun h => by
      simp [ConvexMeasureNs2086.Le, h, hm.ne', hf, X.mvpoly_poly_ne_zero_lem_6] at hle
    refine ⟨u, by rwa [X.abelian_heights_eq_lem_1862], ?_, fun ⟨_, h⟩ => hu (witt_subspace_prop_of_val_lem_2 X O hO.1 _ hx h)⟩
    rw [X.abelian_heights_eq_lem_1862, pow_zero, one_mul, ← O.valuation_le_one_iff, map_div₀, map_pow]
    exact div_le_one_of_le₀ hle zero_le
  have h₀ : y 0 = 0 := by simpa using hspec (MvPolynomial.X 0) (by simp [X.zero])
  have h₁ : y 1 = 1 := by
    have h := hspec (MvPolynomial.X 1 - 1) (by simp [X.one])
    rwa [map_sub, aeval_X, map_one, sub_eq_zero] at h
  refine (core_arithmetic_eq_of_log_lem_2 (G^[5] g) P X.index m 0 (d + 1) _ (fun i => MvPolynomial.X i ^ j) f⁻¹
    ⟨hP 5 (by norm_num), hG.up (hG.log_le_lem_14 (i := 1) (by omega) (hG.up (le_trans (by omega) hd) (by norm_num)))
      (by norm_num), hquot⟩ log_height_le_lem_26
    (fun i => witt_subspace_prop_of_mvpoly_poly_lem_190 (hG.up (le_trans (by omega) hm₁) (by norm_num)) (combinatorics_graph_prop_of_mvpoly_poly_lem_68 (mvpoly_poly_eq_lem_126 i) j))
    (fun i => by simp [mul_comm, hf]) F (y ∘ Fin.succ)
    (fun p hp => by simpa [aeval_rename] using hspec (rename Fin.succ p) (by rwa [aeval_rename]))).imp
    (by rw [X.mvpoly_poly_ne_zero_lem_28]; exact id) fun h => ?_
  have htail : logHeight (y ∘ Fin.succ) = logHeight y := by
    rw [← logHeight_cons_zero]
    congr 1
    exact funext (Fin.cases h₀.symm fun _ => rfl)
  have deriv_coeff_nat_deg_le_lem_6 : logHeight (fun i => aeval (y ∘ Fin.succ) (MvPolynomial.X i ^ j : MvPolynomial (Fin (d + 1)) ℤ)) =
      j * logHeight y := by
    rw [← htail, ← logHeight_pow]
    congr 1
    ext i
    simp
  have hr : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
  have h_card_hyp_132 : P.IsPrimeSpectrumIdealNormIdealLtPred4 (y ∘ Fin.succ) ≤ primeSum (IsFinPlaceAbsExistsPred y) / finrank ℚ F := by
    rw [(count P F _).1]
    refine div_le_div_of_nonneg_right ((sums.1 F {w | WittSubspaceNs1084.IsInfPlaceFinPlaceFinPlaceExistsPred P (y ∘ Fin.succ) w} _).2
      (sums.2.1 F _ y hinj) fun w hw => ?_) hr.le
    obtain ⟨b, hb⟩ := hw 0
    exact witt_subspace_mem_of_fin_place_lem_4 h₀ h₁ w b _ hb
  rw [deriv_coeff_nat_deg_le_lem_6, htail, mul_div_assoc] at h
  have ht : 0 ≤ logHeight y / finrank ℚ F := div_nonneg (logHeight_nonneg y) hr.le
  generalize logHeight y / finrank ℚ F = t at h ht
  have hm' : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
  have hg : (0 : ℝ) < g + 1 := by positivity
  have hj : m * (1 - 1 / (g + 1) : ℝ) ≤ j := by
    have : (g : ℝ) * m ≤ (g + 1) * j := by exact_mod_cast hgm
    rw [one_sub_div hg.ne', ← mul_div_assoc, div_le_iff₀ hg]
    linarith
  have hε : (1 / ((G^[5] g : ℕ) + 1) : ℝ) ≤ m * (1 / (g + 1)) :=
    (one_div_le_one_div_of_le hg (by exact_mod_cast Nat.succ_le_succ (hG.core_arithmetic_le_lem_262 5 g))).trans
      (le_mul_of_one_le_left (by positivity) hm')
  rw [← sub_le_iff_le_add', le_div_iff₀ (by positivity), show (2 / (g + 1) : ℝ) = 2 * (1 / (g + 1)) by ring]
  have a₁ := mul_le_mul_of_nonneg_right hj ht
  have a₂ := mul_le_mul_of_nonneg_right hε ht
  have a₃ := mul_le_mul_of_nonneg_left h_card_hyp_132 (zero_le_one.trans hm')
  push_cast at h
  nlinarith

theorem witt_subspace_eq_lem_1822 : IsCoreArithmeticLePred178 := by
  intro count sums G₀ G G' le hL witt_subspace_eq_of_mvpoly_poly_lem_350 small
  have hG := hL.1
  refine ⟨fun v g d X hy F _ _ y hinj hspec => ?_, fun v g d X hy F _ _ y hinj hspec => ?_⟩ <;>
    obtain ⟨m, hm, h⟩ := matrix_linear_prop_of_matrix_lem count sums hG witt_subspace_eq_of_mvpoly_poly_lem_350 small v X hy <;>
    have hm' : (1 : ℝ) ≤ m := Nat.one_le_cast.2 hm
  · have hb : G₀ (G^[5] g + finrank ℚ F) ≤ G' (g + finrank ℚ F) := (le _).trans (hL.le (hG.abelian_heights_le_lem_2 (hG.log_le_lem_14
      (hG.core_arithmetic_le_lem_2330 le_rfl (Nat.le_add_right _ _)) ((Nat.le_add_left _ _).trans (hG.core_arithmetic_le_lem_262 5 _)))) (by norm_num))
    refine (h F y hinj hspec).imp (abelian_heights_prop_lem_178 hb) fun h => h.trans (add_le_add le_rfl ?_)
    rw [add_div, mul_div_cancel_left₀ _ (by positivity)]
    exact add_le_add le_rfl ((div_le_self (by positivity) hm').trans (Nat.cast_le.2 hb))
  · have hb : G₀ (G^[5] g) ≤ G' g := (le _).trans (hL.le (hG.abelian_heights_le_lem_2 le_rfl) (by norm_num))
    refine (h F y hinj hspec).imp (abelian_heights_prop_lem_178 hb) fun h => h.trans (add_le_add le_rfl ?_)
    have h_lt_hyp_1648 := discr_abs_le_lem_22 F
    have hr : (1 : ℝ) ≤ 1 + Real.log (finrank ℚ F) := le_add_of_nonneg_right (Real.log_natCast_nonneg _)
    refine (div_le_self (by positivity) hm').trans ?_
    exact mul_le_mul (Nat.cast_le.2 hb) (add_le_add le_rfl (pow_le_pow_right₀ hr hb)) (by positivity) (by positivity)

end Arithmetic2.MilnorWood.PolynomialRingsNs966
