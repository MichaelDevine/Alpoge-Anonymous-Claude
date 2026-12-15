import Proofs.WittSubspace.WittSubspaceNs2FinPlaceFinrank
import Proofs.WittSubspace.WittSubspaceNs2ArtinGaloisNs1314

noncomputable section

namespace Arithmetic2.Parshin.WittSubspaceNs2

open Module CoreArithmeticNs3662 NumberField DynamicalSetting
open scoped Classical

def IsFinPlaceFinrankLogExistsPred : Prop := FinPlaceStruct2 fun F _ _ _ => FinPlaceStruct2 fun E _ _ _ => ∀ (P : WittSubspaceNs14 F) (T : Ext E) (D : Below F T)
  (R : FinitePlace F →₀ ℝ) (n : ℕ) (χ a : ℝ), n ≠ 0 → 0 ≤ χ → ∃ y : AbsoluteValue ArtinGaloisStruct462 ℝ → ℝ,
    (Function.support fun v => y (T.fin v)).Finite ∧ (∀ v, y (T.inf v) = a) ∧
    (∀ v, y (T.fin v) = D.t v * (R (D.fin v) * val_iff_lem_8 (D.fin v) + χ * (P.matrix_linear_ne_zero_lem_412 (D.fin v) - Real.log (D.fin v n)))) ∧
    T.matrix_linear_eq_lem_60 y ≤ finrank ℚ E * ((R.sum (fun l k => k * val_iff_lem_8 l) + χ * IsSumLtPred F) / finrank ℚ F + χ * Real.log n + a)

def IsInfPlaceFinPlaceFinrankExistsPred6 : Prop := ∀ g d N₀ J : ℕ, 2 ≤ g → ∃ A : ℝ, 0 ≤ A ∧ ∀ m ≥ 2, ∃ A' : ℝ, IsMatrixLinearPropPred22 fun F K _ _ _ _ _ _ C =>
  FinPlaceStruct2 fun E _ _ _ => ∀ (Y : Frame ArtinGaloisStruct462 K) (n₀ n₁ s r : ℕ) (b : Fin s → ArtinGaloisStruct462) (u : Fin r → Fin s → ArtinGaloisStruct462)
  (e : ∀ w, Fin (dim g w) → K) (R : FinitePlace F →₀ ℝ) (f : Fin (dim g m) → K)
  (γ : InfinitePlace E → Matrix (Fin (dim g m)) (Fin (dim g m)) E)
  (γ' : FinitePlace E → Matrix (Fin (dim g m)) (Fin (dim g m)) E) (A₀ η ε B : ℝ), ArtinGaloisNs846 F ≤ ArtinGaloisNs846 E → finrank ℚ F ≤ d →
  genus ArtinGaloisStruct462 K = g → 2 ≤ n₀ → 2 ≤ n₁ → Odd n₁ → r ≤ s → 0 ≤ η → ConvexMeasurePermNs C g n₀ n₁ N₀ Y b e A₀ →
  MatrixLinearNs2602 F b u η → IsWittSubspacePropPred58 g n₀ n₁ N₀ J m Y b e u ε B → (∀ l, CoreArithmeticNs928 C Y g l J (R l)) →
  Submodule.span ArtinGaloisStruct462 (.range f) = Y.R m 0 → FinPlaceDetStruct C Y m f γ γ' → convex_measure_eq_lem_7024 γ γ' / finrank ℚ E ≤
    m * (m - 1) / 2 * ((R.sum (fun l k => k * val_iff_lem_8 l) + (2 * g - 2) * IsSumLtPred F) / finrank ℚ F + A * η) + A' + B +
      ε * (η + A * (A₀ * (C.H + 1) + IsSumLtPred F + 1))

theorem witt_subspace_eq_lem_1258 (pl : WittSubspaceNs188) (mvpolyPolyIdealDef_138 : IsFinPlaceFinrankLogExistsPred2) : IsFinPlaceFinrankLogExistsPred := by
  intro F _ _ _ E _ _ _ P T D R n χ a hn hχ
  obtain ⟨y, core_arithmetic_le_lem_1694, y2, h_val_hyp_172, IsWittSubspaceLtPred50⟩ := mvpolyPolyIdealDef_138 F E P T D 0 n χ a hn hχ
  obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := (pl.plain E).1 T 0 fun v => D.t v * (R (D.fin v) * val_iff_lem_8 (D.fin v))
  have s0 : (Function.support fun l => R l * val_iff_lem_8 l) ⊆ R.support := fun l hl =>
    Finsupp.mem_support_iff.2 (left_ne_zero_of_mul hl)
  have linear_recurrence_eq_lem_96 := R.support.finite_toSet.subset s0
  have f1 : (Function.support fun v => z (T.fin v)).Finite :=
    (linear_recurrence_eq_lem_96.preimage' fun w _ => D.fibre w).subset fun v core_arithmetic_eq_lem_15176 => right_ne_zero_of_mul ((matrix_linear_ne_zero_lem_38 v).symm.trans_ne core_arithmetic_eq_lem_15176)
  have s1 := D.finrank_sum_eq_of_fin_place_lem _ linear_recurrence_eq_lem_96
  have d0 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  rw [finsum_eq_sum_of_support_subset _ s0, mul_comm, ← eq_div_iff d0.ne'] at s1
  refine ⟨y + z, (core_arithmetic_le_lem_1694.union f1).subset (Function.support_add _ _), fun v => by simp [y2, matrix_linear_mem_lem_1776],
    fun v => by simp [h_val_hyp_172, matrix_linear_ne_zero_lem_38, mul_add, add_comm], ?_⟩
  simp only [Ext.matrix_linear_eq_lem_60, Pi.add_apply, matrix_linear_mem_lem_1776, Pi.zero_apply, add_zero, Finsupp.sum_zero_index, zero_add] at IsWittSubspaceLtPred50 ⊢
  rw [finsum_add_distrib core_arithmetic_le_lem_1694 f1, ← add_assoc]
  simp only [matrix_linear_ne_zero_lem_38, s1]
  refine (add_le_add_left IsWittSubspaceLtPred50 _).trans_eq ?_
  rw [Finsupp.sum]
  ring

private theorem abelian_heights_le_of_abs_lem {V m e PolynomialRingsNs410 IsMatrixLinearExistsPred212 ty Y c h_step_hyp_58368 η A B t : ℝ} (he : 0 < e) (hm : 2 ≤ m)
    (hη : 0 ≤ η) (hA : h_step_hyp_58368 ≤ A) (h1 : e * (V - PolynomialRingsNs410) ≤ IsMatrixLinearExistsPred212) (h2 : IsMatrixLinearExistsPred212 ≤ m * (m - 1) / 2 * ty + e * (B + t))
    (h3 : ty ≤ e * (Y + c + h_step_hyp_58368 * η)) : 
    V ≤ m * (m - 1) / 2 * (Y + A * η) + (PolynomialRingsNs410 + m * (m - 1) / 2 * c) + B + t := by
  have mvpoly_poly_eq_lem_1986 : m * (m - 1) / 2 * ty ≤ m * (m - 1) / 2 * (e * (Y + c + h_step_hyp_58368 * η)) :=
    mul_le_mul_of_nonneg_left h3 (by nlinarith)
  have polynomial_rings_eq_lem_4406 : m * (m - 1) / 2 * (Y + c + h_step_hyp_58368 * η) ≤ m * (m - 1) / 2 * (Y + c + A * η) :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by nlinarith)
  have polynomial_rings_eq_lem_3516 := mul_le_mul_of_nonneg_left polynomial_rings_eq_lem_4406 he.le
  refine le_of_mul_le_mul_left ?_ he
  nlinarith

theorem witt_subspace_prop_lem_484 (pl : WittSubspaceNs188) (mvpolyPolyDef_182 : WittSubspaceStruct314) (ch : IsContMatrixAbsExistsPred2) (st : IsFinrankEqPred10) (left : IsInfPlaceFinPlaceMatrixExistsPred) (coreArithmeticDef_1004 : IsFinPlaceFinrankExistsPred6)
    (psum : IsFinPlaceFinrankLogExistsPred) : IsInfPlaceFinPlaceFinrankExistsPred6 := by
  intro g d N₀ J hg
  obtain ⟨PolynomialRingsNs402, h_eq_hyp_6110, h_eq_hyp_8302⟩ := coreArithmeticDef_1004 d N₀ J
  choose CoreArithmeticNs812 h_card_hyp_78 h_eq_hyp_7622 using fun s => mvpolyPolyDef_182.height d s
  have hχ : (0 : ℝ) ≤ 2 * g - 2 := by
    have : (2 : ℝ) ≤ g := by exact_mod_cast hg
    linarith
  have hS : 0 ≤ ∑ s ∈ Finset.range (N₀ + 1), CoreArithmeticNs812 s := Finset.sum_nonneg fun s _ => h_card_hyp_78 s
  refine ⟨PolynomialRingsNs402 * (d * d + 1) + ∑ s ∈ Finset.range (N₀ + 1), CoreArithmeticNs812 s + (2 * g - 2) * N₀, by positivity, fun m hm => ?_⟩
  obtain ⟨PolynomialRingsNs410, hleft⟩ := left N₀ m (dim g m) (by omega)
  refine ⟨PolynomialRingsNs410 + m * (m - 1) / 2 * ((2 * g - 2) * Real.log N₀.factorial + (2 * g - 2) * (N₀ * N₀)), ?_⟩
  intro F K _ _ _ _ _ _ n C E _ _ _ Y n₀ n₁ s r b u e R f γ γ' A₀ η ε B hFE hd hgen h₀ h₁ hodd hrs hη polynomial_rings_eq_of_mvpoly_poly_lem_560 hmo h_cont_hyp_126
    hR mvpoly_poly_submodule_exists_lem_6 hno
  obtain ⟨h_step_hyp_59480, h_step_hyp_62602⟩ := st F K n C g n₀ n₁ N₀ s Y b e A₀ polynomial_rings_eq_of_mvpoly_poly_lem_560
  obtain ⟨P⟩ := pl.IsDisjointAbsPrimeEventuallyPred F
  obtain ⟨c, q, ⟨hq, hq', hc⟩, h_eq_hyp_8388⟩ := h_eq_hyp_8302 F K n C hd P Y s r g n₀ n₁ b u η _ e R h_step_hyp_59480 hmo hgen hg h₀ h₁ hodd
    polynomial_rings_eq_of_mvpoly_poly_lem_560.rat.2 h_step_hyp_62602 hR
  obtain ⟨Z, IsConvexMeasureExistsPred82⟩ := h_cont_hyp_126 _ ((((ch K Y).2.2 Y).2.2 m).2.2 _ f mvpoly_poly_submodule_exists_lem_6)
  obtain ⟨E', _, _, _, h_step_hyp_336, h_step_hyp_29334⟩ := (pl.plain E).2.1 Z
  obtain ⟨T, hT⟩ := pl.ext E'
  obtain ⟨D⟩ := pl.below F E' T (hFE.trans h_step_hyp_336)
  choose ι hι using fun a : F => (hFE.trans h_step_hyp_336) (up a) ⟨a, rfl⟩
  obtain ⟨y, hy, hyi, hyf, polynomial_rings_le_lem_1006⟩ := psum F E' P T D R N₀.factorial (2 * g - 2) ((2 * g - 2) * (N₀ * (N₀ + η)))
    N₀.factorial_ne_zero hχ
  obtain ⟨l, hl, hlv, hlt⟩ := hleft F K n C E E' T Y Y s b f γ γ' hT h_step_hyp_336 h_step_hyp_59480
    (fun j => mvpoly_poly_submodule_exists_lem_6 ▸ Submodule.subset_span ⟨j, rfl⟩) hno
  have polynomial_rings_eq_lem_496 : 0 ≤ ht b := (pl.part.1 _ _ b b fun j => .inr (.inr ⟨j, rfl⟩)).1
  have hW := polynomial_rings_eq_of_mvpoly_poly_lem_560.height
  have hL := (pl.plain F).2.2.2.1
  have hsN : s ≤ N₀ := by have := polynomial_rings_eq_of_mvpoly_poly_lem_560.card; omega
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have hE : (0 : ℝ) < finrank ℚ E' := by exact_mod_cast finrank_pos
  have hd' : (finrank ℚ F : ℝ) ≤ d := by exact_mod_cast hd
  generalize A₀ * (C.H + 1) = W at *
  have h_prod_ne_zero_hyp_6 : 0 ≤ W := polynomial_rings_eq_lem_496.trans hW
  have x0 : 0 ≤ W + IsSumLtPred F + 1 := by positivity
  have x1 : 0 ≤ PolynomialRingsNs402 * (d * d + 1) * (W + IsSumLtPred F + 1) := by positivity
  have core_arithmetic_le_lem_5742 := mul_nonneg hS x0
  have core_arithmetic_le_lem_5916 : 0 ≤ (2 * g - 2) * N₀ * (W + IsSumLtPred F + 1) := by positivity
  have hh : PolynomialRingsNs402 * (finrank ℚ F * (finrank ℚ F * W) + ht b + IsSumLtPred F + 1) ≤ η + (PolynomialRingsNs402 * (d * d + 1) +
      ∑ s ∈ Finset.range (N₀ + 1), CoreArithmeticNs812 s + (2 * g - 2) * N₀) * (W + IsSumLtPred F + 1) := by
    have core_arithmetic_le_lem_1694 : (finrank ℚ F : ℝ) * (finrank ℚ F * W) ≤ d * (d * W) := by gcongr
    have y2 : 0 ≤ (d : ℝ) * d * (IsSumLtPred F + 1) := by positivity
    have h_val_hyp_172 : PolynomialRingsNs402 * (finrank ℚ F * (finrank ℚ F * W) + ht b + IsSumLtPred F + 1) ≤ PolynomialRingsNs402 * ((d * d + 1) * (W + IsSumLtPred F + 1)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) h_eq_hyp_6110
    nlinarith
  have key := IsConvexMeasureExistsPred82 E' T (fun ν w => (c ν w).map ι) (fun _ => ι q) _ y l h_step_hyp_29334
    (fun ν => ⟨fun h => hq (by have := hι q; rw [h] at this; simpa [up] using this.symm), fun w hw =>
      ⟨fun h => (hc ν w hw).1 ?_, fun i => by simpa only [Matrix.map_apply, hι] using ((hc ν w hw).2 i).trans hh⟩⟩)
    (by simpa only [hι] using hq'.trans hh) (fun a => (h_eq_hyp_7622 s F hd b r u η hη h_step_hyp_59480.points hmo a).trans ?_) hy hl hlv
    (fun v => ?_) (fun v => ?_)
  · refine abelian_heights_le_of_abs_lem hE (by exact_mod_cast hm) (h_step_hyp_58368 := (2 * g - 2) * N₀) hη ?_ hlt key (polynomial_rings_le_lem_1006.trans (le_of_eq (by ring)))
    have : 0 ≤ PolynomialRingsNs402 * (d * d + 1) := by positivity
    linarith
  · have e1 : (algebraMap E' ArtinGaloisStruct462).mapMatrix ((c ν w).map ι) = (algebraMap F ArtinGaloisStruct462).mapMatrix (c ν w) := by
      ext i j; exact hι _
    have e2 := (algebraMap E' ArtinGaloisStruct462).map_det ((c ν w).map ι)
    rw [h, e1, ← RingHom.map_det, map_zero] at e2
    exact (map_eq_zero _).1 e2.symm
  · have core_arithmetic_le_lem_1694 : CoreArithmeticNs812 s ≤ ∑ s ∈ Finset.range (N₀ + 1), CoreArithmeticNs812 s :=
      Finset.single_le_sum (fun s _ => h_card_hyp_78 s) (Finset.mem_range.2 (by omega))
    have y2 : CoreArithmeticNs812 s * (ht b + IsSumLtPred F + 1) ≤ (∑ s ∈ Finset.range (N₀ + 1), CoreArithmeticNs812 s) * (W + IsSumLtPred F + 1) :=
      mul_le_mul core_arithmetic_le_lem_1694 (by linarith) (by positivity) hS
    nlinarith
  · obtain ⟨σ, hσ⟩ := hT.inf v
    have e1 : ⇑(T.inf v) = fun a => ‖σ a‖ := funext hσ
    have e2 := (mvpolyPolyDef_182.pole (T.inf v) s r b u).1 η hη (e1 ▸ hmo.inf σ)
    have matrix_linear_eq_lem_9940 : (r : ℝ) ≤ N₀ := by exact_mod_cast hrs.trans hsN
    rw [hyi]
    exact mul_le_mul_of_nonneg_left (e2.trans (by gcongr)) hχ
  · have := h_eq_hyp_8388 (T.fin v) (D.fin v) (D.t v) (hT.fin v) (one_pos.trans_le (D.pos v)) (D.mvpoly_poly_exists_lem_152 v)
    rw [hyf]
    simpa only [matrix_linear_eq_lem_120, Matrix.map_apply, hι] using this


private theorem core_arithmetic_prop_lem_2904 {V M submoduleAbsDef_18 χ L f d MatrixLinearNs2194 η A' W V₀ PolynomialRingsNs402 MatrixLinearNs298 ε ε₁ ε₂ a H hb : ℝ} (hM : 1 ≤ M) (hf : 0 < f) (hfd : f ≤ d)
    (hL : 0 ≤ L) (h_step_hyp_34548 : 0 ≤ MatrixLinearNs2194) (hH : 0 ≤ H) (hε : 0 < ε) (h1 : 0 < ε₁) (h2 : 0 < ε₂)
    (hη : η = ε₁ * (hb + 1)) (hW : hb ≤ W) (h_analytic_hyp_30 : W ≤ a * (H + 1)) (h_eq_hyp_6110 : PolynomialRingsNs402 ≤ MatrixLinearNs298)
    (e1 : MatrixLinearNs2194 * ε₁ * a ≤ ε / 3) (e2 : ε₂ ≤ ε / 3) (matrix_linear_eq_lem_9940 : ε₂ * (ε₁ + MatrixLinearNs2194) * a ≤ ε / 3) (matrix_linear_eq_lem_662 : ε₂ * MatrixLinearNs2194 * d ≤ ε)
    (h : V ≤ M * ((submoduleAbsDef_18 + χ * L) / f + MatrixLinearNs2194 * η) + A' + (V₀ + ε₂ * (H + 1) + PolynomialRingsNs402) + ε₂ * (η + MatrixLinearNs2194 * (W + L + 1))) :
    V ≤ V₀ + M * ((submoduleAbsDef_18 + (χ + ε) * L) / f + ε * H) +
      (M * (MatrixLinearNs2194 * ε₁ * (a + 1)) + A' + ε₂ + MatrixLinearNs298 + ε₂ * (ε₁ + MatrixLinearNs2194) * (a + 1)) := by
  have prop_fld_1538 : 0 ≤ M := by linarith
  have mvpoly_poly_eq_lem_1986 : η ≤ ε₁ * (a * (H + 1) + 1) := by
    rw [hη]; exact mul_le_mul_of_nonneg_left (by linarith) h1.le
  have polynomial_rings_eq_lem_4406 : MatrixLinearNs2194 * η ≤ ε / 3 * H + MatrixLinearNs2194 * ε₁ * (a + 1) := by
    have := mul_le_mul_of_nonneg_left mvpoly_poly_eq_lem_1986 h_step_hyp_34548
    have := mul_le_mul_of_nonneg_right e1 hH
    nlinarith
  have polynomial_rings_eq_lem_3516 : M * (MatrixLinearNs2194 * η) ≤ M * (ε / 3 * H + MatrixLinearNs2194 * ε₁ * (a + 1)) := mul_le_mul_of_nonneg_left polynomial_rings_eq_lem_4406 prop_fld_1538
  have polynomial_rings_exists_lem_690 : ε₂ * (H + 1) ≤ M * (ε / 3) * H + ε₂ := by
    have := mul_le_mul_of_nonneg_right e2 hH
    have : 0 ≤ (M - 1) * (ε / 3 * H) := mul_nonneg (by linarith) (by positivity)
    linarith
  have core_arithmetic_le_lem_4402 : ε₂ * (η + MatrixLinearNs2194 * (W + 1)) ≤ M * (ε / 3) * H + ε₂ * (ε₁ + MatrixLinearNs2194) * (a + 1) := by
    have c1 : MatrixLinearNs2194 * (W + 1) ≤ MatrixLinearNs2194 * (a * (H + 1) + 1) := mul_le_mul_of_nonneg_left (by linarith) h_step_hyp_34548
    have c2 : ε₂ * (η + MatrixLinearNs2194 * (W + 1)) ≤ ε₂ * ((ε₁ + MatrixLinearNs2194) * (a * (H + 1) + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) h2.le
    have matrix_linear_eq_lem_12938 := mul_le_mul_of_nonneg_right matrix_linear_eq_lem_9940 hH
    have combinatoricsGraphDef_634 : ε / 3 * H ≤ M * (ε / 3) * H := by
      have : 0 ≤ (M - 1) * (ε / 3 * H) := mul_nonneg (by linarith) (by positivity)
      linarith
    nlinarith
  have val_fld_2500 : ε₂ * MatrixLinearNs2194 * L ≤ M * (ε * L / f) := by
    have c1 : ε₂ * MatrixLinearNs2194 ≤ ε / f := by
      rw [le_div_iff₀ hf]
      exact (mul_le_mul_of_nonneg_left hfd (by positivity)).trans matrix_linear_eq_lem_662
    have c2 : ε₂ * MatrixLinearNs2194 * L ≤ ε * L / f := by
      have := mul_le_mul_of_nonneg_right c1 hL
      rwa [div_mul_eq_mul_div] at this
    have : 0 ≤ (M - 1) * (ε * L / f) := mul_nonneg (by linarith) (by positivity)
    linarith
  have val_fld_2352 : (submoduleAbsDef_18 + (χ + ε) * L) / f = (submoduleAbsDef_18 + χ * L) / f + ε * L / f := by ring
  rw [val_fld_2352]
  nlinarith

private theorem small {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) : ∃ e > 0, e * x ≤ y :=
  ⟨y / (x + 1), by positivity, by rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith⟩

theorem witt_subspace_prop_lem_574 (pl : WittSubspaceNs188) (mvpolyPolyDef_182 : IsMvpolyPolyFinrankExistsPred10) (ch : IsContMatrixAbsExistsPred2) (core : IsInfPlaceFinPlaceFinrankExistsPred6) (ar : IsMvpolyPolyExistsPred52) :
    IsFinPlaceFinrankExistsPred10 := by
  intro g n hg
  obtain ⟨n₀, n₁, N₀, A₀, h₀, h₁, hodd, A, matrix_linear_eq_zero_lem_1486⟩ := ar g n hg
  refine ⟨N₀, A₀, fun J d m ε hm hε => ?_⟩
  obtain ⟨MatrixLinearNs2194, h_step_hyp_34548, h_norm_lt_hyp_26⟩ := core g d N₀ J hg
  obtain ⟨ε₁, p1, e1⟩ := small (x := MatrixLinearNs2194 * |A₀|) (y := ε / 3) (by positivity) (by positivity)
  obtain ⟨ε₂, p2, e2⟩ := small (x := (ε₁ + MatrixLinearNs2194) * |A₀| + MatrixLinearNs2194 * d + 1) (y := ε / 3) (by positivity) (by positivity)
  choose P hP using fun s => mvpolyPolyDef_182 d s ε₁ p1
  obtain ⟨A', hc⟩ := h_norm_lt_hyp_26 m hm
  refine ⟨m * (m - 1) / 2 * (MatrixLinearNs2194 * ε₁ * (|A₀| + 1)) + A' + ε₂ +
    (∑ s ∈ Finset.range (N₀ + 1), ∑ p ∈ P s, |A J m s p.1 p.2 ε₂|) + ε₂ * (ε₁ + MatrixLinearNs2194) * (|A₀| + 1), ?_⟩
  intro F K _ _ _ _ _ _ C hd hgen
  obtain ⟨Y, s, b, e, V, polynomial_rings_eq_of_mvpoly_poly_lem_560, hV, h_cont_hyp_126⟩ := matrix_linear_eq_zero_lem_1486 F K C hgen
  refine ⟨Y, s, b, V, ⟨polynomial_rings_eq_of_mvpoly_poly_lem_560.branch, ⟨polynomial_rings_eq_of_mvpoly_poly_lem_560.branch.inj, polynomial_rings_eq_of_mvpoly_poly_lem_560.ne, polynomial_rings_eq_of_mvpoly_poly_lem_560.schemes_curves_eq_lem_248⟩, polynomial_rings_eq_of_mvpoly_poly_lem_560.rat.1, polynomial_rings_eq_of_mvpoly_poly_lem_560.card⟩, polynomial_rings_eq_of_mvpoly_poly_lem_560.height, hV, ?_⟩
  intro E _ _ _ R N f γ γ' hFE hR hli mvpoly_poly_submodule_exists_lem_6 hno
  have hN : N = dim g m := by
    have := finrank_span_eq_card hli
    rw [mvpoly_poly_submodule_exists_lem_6, ((ch K Y).1 g m hgen hg hm).1] at this
    simpa using this.symm
  subst hN
  obtain ⟨p, hp, r, u, h_mem_hyp_2074, hmo⟩ := hP s F hd b ⟨polynomial_rings_eq_of_mvpoly_poly_lem_560.branch.inj, polynomial_rings_eq_of_mvpoly_poly_lem_560.ne, polynomial_rings_eq_of_mvpoly_poly_lem_560.schemes_curves_eq_lem_248⟩
  have polynomial_rings_eq_lem_496 : 0 ≤ ht b := (pl.part.1 _ _ b b fun j => .inr (.inr ⟨j, rfl⟩)).1
  have hH : 0 ≤ C.H := (pl.part.1 _ _ _ _ fun j => .inr (.inr ⟨j, rfl⟩)).1
  have key := hc F K n C E Y n₀ n₁ s r b u e R f γ γ' A₀ _ ε₂ _ hFE hd hgen h₀ h₁ hodd (by have := h_mem_hyp_2074.1; omega)
    (by positivity) polynomial_rings_eq_of_mvpoly_poly_lem_560 hmo (h_cont_hyp_126 J m hm r p.1 p.2 u h_mem_hyp_2074 ε₂ p2) hR mvpoly_poly_submodule_exists_lem_6 hno
  have hE : (0 : ℝ) < finrank ℚ E := by exact_mod_cast finrank_pos
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have matrix_linear_eq_zero_lem_508 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have h_eq_hyp_6110 : A J m s p.1 p.2 ε₂ ≤ ∑ s ∈ Finset.range (N₀ + 1), ∑ p ∈ P s, |A J m s p.1 p.2 ε₂| := by
    refine (le_abs_self _).trans ((Finset.single_le_sum (f := fun p => |A J m s p.1 p.2 ε₂|)
      (fun _ _ => abs_nonneg _) hp).trans ?_)
    exact Finset.single_le_sum (f := fun s => ∑ p ∈ P s, |A J m s p.1 p.2 ε₂|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (by have := polynomial_rings_eq_of_mvpoly_poly_lem_560.card; omega))
  have x1 : 0 ≤ ε₂ * (MatrixLinearNs2194 * d) := by positivity
  have core_arithmetic_le_lem_5742 : 0 ≤ ε₂ * ((ε₁ + MatrixLinearNs2194) * |A₀|) := by positivity
  have fin := core_arithmetic_prop_lem_2904 (M := m * (m - 1) / 2) (d := d) (a := |A₀|) (H := C.H) (ε := ε) (by nlinarith) hF
    (by exact_mod_cast hd) (pl.plain F).2.2.2.1 h_step_hyp_34548 hH hε p1 p2 rfl polynomial_rings_eq_of_mvpoly_poly_lem_560.height
    (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)) h_eq_hyp_6110 (by linarith) (by linarith)
    (by linarith) (by linarith) key
  rw [div_le_iff₀' hE] at fin
  exact fin


end Arithmetic2.Parshin.WittSubspaceNs2
