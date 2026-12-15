module

public import Proofs.CombinatoricsGraph.TensorLiouvilleNs74ArtinGaloisPart2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.TensorLiouvilleNs74
open Flat (PolynomialRingsNs1990)

theorem sqrt_lt_lem_10 (j : ℕ) : 0 < absDef_16 j := Real.sqrt_pos.2 (by positivity)

theorem tendsto_eq_lem_562 (j : ℕ) : absDef_16 j ^ 2 = 2 / 2 ^ j := Real.sq_sqrt (by positivity)

theorem tendsto_eq_lem_606 : Tendsto absDef_16 atTop (𝓝 0) := by
  have h : Tendsto (fun j : ℕ => (2 : ℝ) / 2 ^ j) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  exact Real.sqrt_zero ▸ h.sqrt

def IsTensorLiouvilleLtPred (j : ℕ) : ℝ := √(absDef_16 j)

theorem tendsto_sqrt_lt_lem (j : ℕ) : 0 < IsTensorLiouvilleLtPred j := Real.sqrt_pos.2 (sqrt_lt_lem_10 j)

theorem tendsto_sqrt_eventually_lem : Tendsto IsTensorLiouvilleLtPred atTop (𝓝 0) := Real.sqrt_zero ▸ tendsto_eq_lem_606.sqrt

theorem tendsto_eventually_lem_34 (x : ℝ) : ∀ᶠ j in atTop, -IsTensorLiouvilleLtPred j ≤ x * absDef_16 j := by
  have h : Tendsto (fun j => x * IsTensorLiouvilleLtPred j) atTop (𝓝 0) := by simpa using tendsto_sqrt_eventually_lem.const_mul x
  filter_upwards [h.eventually_const_le (by norm_num : (-1 : ℝ) < 0)] with j hj
  have hsq : IsTensorLiouvilleLtPred j * IsTensorLiouvilleLtPred j = absDef_16 j := Real.mul_self_sqrt (sqrt_lt_lem_10 j).le
  rw [← hsq, ← mul_assoc, ← neg_one_mul (IsTensorLiouvilleLtPred j)]
  exact mul_le_mul_of_nonneg_right hj (tendsto_sqrt_lt_lem j).le

variable (F : Flat) {q : ℕ} (n : ℕ → Fin q → ℕ) (e : Fin q → ℝ)

def euclidEuclidDef (j : ℕ) (ξ : EuclideanSpace ℝ (Fin q)) (r : Fin q) : ℝ := ξ r / √(e r) * absDef_16 j

def matrix_linear_prop_of_mvpoly_poly_lem_16 (j : ℕ) (ξ : EuclideanSpace ℝ (Fin q)) : ℝ := absDef_16 j / 2 * ∑ r, ξ r / √(e r) * Real.log (n j r)

def euclidLogCardDef (ξ : EuclideanSpace ℝ (Fin q)) (j : ℕ) : TensorLiouvilleTellNs (ConvexMeasureGlueNs2 (n j)) :=
  coreArithmeticDef_1374 (n j) (artinGaloisDef (IsTensorLiouvilleLtPred j)) (matrixDef_332 (euclidEuclidDef e j ξ)) (-matrix_linear_prop_of_mvpoly_poly_lem_16 n e j ξ - IsTensorLiouvilleLtPred j / 2 * Real.log (Fintype.card (ConvexMeasureGlueNs2 (n j))))

theorem log_card_eq_of_euclid_lem (ξ : EuclideanSpace ℝ (Fin q)) (j : ℕ) (h : ℝ) : (euclidLogCardDef n e ξ j).up h =
    coreArithmeticDef_1374 (n j) (artinGaloisDef (IsTensorLiouvilleLtPred j)) (matrixDef_332 (euclidEuclidDef e j ξ))
      (-matrix_linear_prop_of_mvpoly_poly_lem_16 n e j ξ + h - IsTensorLiouvilleLtPred j / 2 * Real.log (Fintype.card (ConvexMeasureGlueNs2 (n j)))) :=
  congrArg (coreArithmeticDef_1374 (n j) (artinGaloisDef (IsTensorLiouvilleLtPred j)) (matrixDef_332 (euclidEuclidDef e j ξ))) (sub_add_eq_add_sub _ _ _)

theorem norm_abs_eq_lem_12 : CombinatoricsGraphNs74 atTop (euclidLogCardDef n e) := fun ξ => by
  have hnorm : ∀ x : ℝ, ‖(!₂[x, 0] : EuclideanPlaneR2)‖ = |x| := fun x => by
    simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]
  have hlim : Tendsto (fun j => IsTensorLiouvilleLtPred j + (∑ r, |ξ r / √(e r)|) * absDef_16 j) atTop (𝓝 0) := by
    simpa using tendsto_sqrt_eventually_lem.add (tendsto_eq_lem_606.const_mul (∑ r, |ξ r / √(e r)|))
  refine squeeze_zero (fun j => TensorLiouvilleTellNs.norm_le_lem_1004 _) (fun j => ?_) hlim
  have : Nonempty (euclidLogCardDef n e ξ j).L := ⟨none⟩
  have hsum : 0 ≤ (∑ r, |ξ r / √(e r)|) * absDef_16 j := mul_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (sqrt_lt_lem_10 j).le
  refine ciSup_le ?_
  rintro (_ | r)
  · refine (hnorm _).trans_le ?_
    rw [abs_neg, abs_of_pos (tendsto_sqrt_lt_lem j)]
    linarith
  · refine (hnorm _).trans_le ?_
    have := mul_le_mul_of_nonneg_right
      (single_le_sum (f := fun r => |ξ r / √(e r)|) (fun _ _ => abs_nonneg _) (mem_univ r)) (sqrt_lt_lem_10 j).le
    rw [euclidEuclidDef, abs_mul, abs_of_pos (sqrt_lt_lem_10 j)]
    linarith [tendsto_sqrt_lt_lem j]

theorem tensor_liouville_eq_of_euclid_lem_2 (j : ℕ) (ξ val_fld_48 : EuclideanSpace ℝ (Fin q)) (θ : ℝ) :
    matrixDef_332 (euclidEuclidDef e j ((1 - θ) • ξ + θ • val_fld_48)) = (1 - θ) • matrixDef_332 (euclidEuclidDef e j ξ) + θ • matrixDef_332 (euclidEuclidDef e j val_fld_48) := by
  funext r
  ext i
  fin_cases i
  · simp [matrixDef_332, euclidEuclidDef]
    ring
  · simp [matrixDef_332]

theorem tensor_liouville_eq_of_euclid_lem (j : ℕ) (ξ val_fld_48 : EuclideanSpace ℝ (Fin q)) (θ : ℝ) :
    matrix_linear_prop_of_mvpoly_poly_lem_16 n e j ((1 - θ) • ξ + θ • val_fld_48) = (1 - θ) * matrix_linear_prop_of_mvpoly_poly_lem_16 n e j ξ + θ * matrix_linear_prop_of_mvpoly_poly_lem_16 n e j val_fld_48 := by
  simp only [matrix_linear_prop_of_mvpoly_poly_lem_16, mul_sum, ← sum_add_distrib, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact sum_congr rfl fun r _ => by ring

theorem tensor_liouville_eq_of_euclid_lem_4 (j : ℕ) (ξ val_fld_48 : EuclideanSpace ℝ (Fin q)) (h h' θ : ℝ) :
    (euclidLogCardDef n e ((1 - θ) • ξ + θ • val_fld_48) j).up ((1 - θ) * h + θ * h') =
      coreArithmeticDef_1374 (n j) (artinGaloisDef (IsTensorLiouvilleLtPred j)) ((1 - θ) • matrixDef_332 (euclidEuclidDef e j ξ) + θ • matrixDef_332 (euclidEuclidDef e j val_fld_48))
        ((1 - θ) * ((euclidLogCardDef n e ξ j).up h).polynomial_rings_lt_lem_158 + θ * ((euclidLogCardDef n e val_fld_48 j).up h').polynomial_rings_lt_lem_158) := by
  rw [log_card_eq_of_euclid_lem, log_card_eq_of_euclid_lem, log_card_eq_of_euclid_lem, tensor_liouville_eq_of_euclid_lem_2, tensor_liouville_eq_of_euclid_lem]
  congr 1
  simp only [coreArithmeticDef_1374]
  ring

def ArtinGaloisNs76 (θ : ℝ) (a a' c : Tag (EuclideanSpace ℝ (Fin q))) : Prop :=
  c = ⟨(1 - θ) • a.c + θ • a'.c, (1 - θ) * a.h + θ * a'.h⟩

theorem matrix_mem_of_euclid_lem (θ : ℝ) (a : Tag (EuclideanSpace ℝ (Fin q))) : ArtinGaloisNs76 θ a a a :=
  Tag.ext (by module) (by ring)

theorem tensor_liouville_le_of_matrix_lem_4 {𝒰 : Filter ℕ} [𝒰.NeBot] {r : PolynomialRingsNs2058 _ _} (hr : TensorLiouvilleNs54 F 𝒰 1 (euclidLogCardDef n e) (euclidLogCardDef n e) r)
    {ι κ : Type} [Fintype ι] [Fintype κ] (m : Matrix κ ι ℚ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    {b b' h_step_hyp_1236 : κ → Tag _} {a a' h_step_hyp_30770 : ι → Tag _} (hb : ∀ k, ArtinGaloisNs76 θ (b k) (b' k) (h_step_hyp_1236 k))
    (ha : ∀ i, ArtinGaloisNs76 θ (a i) (a' i) (h_step_hyp_30770 i)) :
    (r.N h_step_hyp_1236 h_step_hyp_30770 m : ℝ) ≤ (r.N b a m : ℝ) ^ (1 - θ) * (r.N b' a' m : ℝ) ^ θ := by
  refine le_of_tendsto_of_tendsto' (hr h_step_hyp_1236 h_step_hyp_30770 m) (((hr b a m).rpow_const (.inr (sub_nonneg.2 hθ.2))).mul
    ((hr b' a' m).rpow_const (.inr hθ.1))) fun j => ?_
  have artin_galois_le_lem_3434 := funext fun k => (congrArg₂ (fun ζ h => (euclidLogCardDef n e ζ j).up h) (congrArg Tag.c (hb k))
    (show -(1 * (h_step_hyp_1236 k).h) = (1 - θ) * -(1 * (b k).h) + θ * -(1 * (b' k).h) by rw [hb k]; ring)).trans
    (tensor_liouville_eq_of_euclid_lem_4 n e j _ _ _ _ θ)
  have hcol := funext fun i => (congrArg₂ (fun ξ h => (euclidLogCardDef n e ξ j).up h) (congrArg Tag.c (ha i))
    (show 1 * (h_step_hyp_30770 i).h = (1 - θ) * (1 * (a i).h) + θ * (1 * (a' i).h) by rw [ha i]; ring)).trans
    (tensor_liouville_eq_of_euclid_lem_4 n e j _ _ _ _ θ)
  rw [artin_galois_le_lem_3434, hcol]
  exact core_arithmetic_le_of_matrix_lem_46 F 1 m _ _ _ _ _ _ _ _ _ hθ one_pos

variable {n e} (he : ∀ i, 0 < e i) (hn : ∀ i, Tendsto (fun j => Real.log (n j i) / 2 ^ j) atTop (𝓝 (e i)))
include he hn

theorem tendsto_log_eventually_lem_2 : ∀ᶠ j in atTop, ∀ r, 0 < n j r := by
  refine eventually_all.2 fun r => ((hn r).eventually_const_lt (he r)).mono fun j hj => ?_
  refine Nat.pos_of_ne_zero fun h0 => ?_
  simp [h0] at hj

omit he in
theorem tendsto_log_eq_lem_20 (r : Fin q) (d : ℝ) :
    Tendsto (fun j => (√(1 ^ 2 + (d * absDef_16 j) ^ 2) - 1) / 2 * Real.log (n j r)) atTop (𝓝 (d ^ 2 * e r / 2)) := by
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : Tendsto (fun j => √(1 ^ 2 + (d * absDef_16 j) ^ 2) + 1) atTop (𝓝 2) := by
    have h := ((((tendsto_eq_lem_606.const_mul d).pow 2).const_add (1 ^ 2)).sqrt).add_const 1
    norm_num at h ⊢
    exact h
  refine (((hn r).const_mul (d ^ 2)).div witt_subspace_prop_of_mvpoly_poly_lem_138 two_ne_zero).congr fun j => ?_
  have hsq := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 ^ 2 + (d * absDef_16 j) ^ 2)
  have hpos : 0 < √(1 ^ 2 + (d * absDef_16 j) ^ 2) + 1 := by positivity
  rw [Pi.div_apply, div_eq_iff hpos.ne']
  generalize √(1 ^ 2 + (d * absDef_16 j) ^ 2) = s at hsq
  rw [mul_pow, tendsto_eq_lem_562] at hsq
  linear_combination (-Real.log (n j r) / 2) * hsq

theorem tendsto_exp_eq_of_euclid_lem (ξ ζ : EuclideanSpace ℝ (Fin q)) :
    Tendsto (fun j => (mvpoly_poly_eq_lem_28 1 (euclidLogCardDef n e ζ j) (euclidLogCardDef n e ξ j)).ex F 1) atTop (𝓝 (Real.exp (‖ξ - ζ‖ ^ 2 / 2))) := by
  have hlim := tendsto_finsetSum univ fun r _ => tendsto_log_eq_lem_20 hn r (ξ r / √(e r) - ζ r / √(e r))
  have zmodDef_48 : ∑ r, (ξ r / √(e r) - ζ r / √(e r)) ^ 2 * e r / 2 = ‖ξ - ζ‖ ^ 2 / 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, sum_div]
    refine sum_congr rfl fun r _ => ?_
    rw [← sub_div, div_pow, Real.sq_sqrt (he r).le, div_mul_cancel₀ _ (he r).ne', PiLp.sub_apply]
  rw [zmodDef_48] at hlim
  refine (Real.continuous_exp.tendsto _ |>.comp hlim).congr' ?_
  filter_upwards [tendsto_log_eventually_lem_2 he hn, eventually_all.2 fun r => tendsto_eventually_lem_34 (ξ r / √(e r)),
    eventually_all.2 fun r => tendsto_eventually_lem_34 (ζ r / √(e r))] with j hpos hξ hζ
  have mvpoly_poly_ideal_exists_lem_42 : ∀ x : ℝ, (!₂[x, 0] : EuclideanPlaneR2) + !₂[0, 1] = !₂[x, 1] := fun x => by
    ext i
    fin_cases i <;> simp
  have h_step_hyp_21716 : ∀ r, PolynomialRingsNs1990 ![artinGaloisDef (IsTensorLiouvilleLtPred j), matrixDef_332 (euclidEuclidDef e j ξ) r, artinGaloisDef (IsTensorLiouvilleLtPred j) + !₂[0, 1], matrixDef_332 (euclidEuclidDef e j ζ) r + !₂[0, 1]] =
      (euclidEuclidDef e j ξ r + euclidEuclidDef e j ζ r + 2 * IsTensorLiouvilleLtPred j + 1 +
        √(1 ^ 2 + ((ξ r / √(e r) - ζ r / √(e r)) * absDef_16 j) ^ 2)) / 2 := fun r => by
    rw [artinGaloisDef, matrixDef_332, matrixDef_332, mvpoly_poly_ideal_exists_lem_42, mvpoly_poly_ideal_exists_lem_42, euclidEuclidDef, euclidEuclidDef, convex_measure_eq_lem_4750 (hξ r) (hζ r) zero_le_one, sub_mul]
    norm_num
    ring
  rw [euclidLogCardDef, euclidLogCardDef, log_exp_sum_eq_lem F hpos _ _ _ _ _ _ _ one_pos, Function.comp_apply, div_one, log_card_sum_eq_lem_4 hpos]
  simp only [h_step_hyp_21716, matrix_linear_prop_of_mvpoly_poly_lem_16, euclidEuclidDef, mul_sum, ← sum_neg_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  exact congrArg _ (sum_congr rfl fun r _ => by ring)

theorem tendsto_eq_of_matrix_lem_16 {𝒰 : Filter ℕ} (h𝒰 : 𝒰 ≤ atTop) {r : PolynomialRingsNs2058 _ _} (hr : TensorLiouvilleNs54 F 𝒰 1 (euclidLogCardDef n e) (euclidLogCardDef n e) r)
    {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (Fin q → ℝ)) (a : ι → Tag (Fin q → ℝ)) (m : Matrix κ ι ℚ)
    (hb : ∀ k i, 0 ≤ (b k).c i) (ha : ∀ k i, 0 ≤ (a k).c i) :
    Tendsto (fun j => (poly_exists_lem_16 1 (fun k => (IsTensorLiouvillePropPred10 (n j) j (b k).c).up (-(b k).h))
      (fun i => (IsTensorLiouvillePropPred10 (n j) j (a i).c).up (a i).h) m).ex F 1) 𝒰
      (𝓝 (r.N (Tag.map (fun ξ => WithLp.toLp 2 fun i => ξ i * √(e i)) ∘ b)
        (Tag.map (fun ξ => WithLp.toLp 2 fun i => ξ i * √(e i)) ∘ a) m)) := by
  have hL := hr (Tag.map (fun ξ => WithLp.toLp 2 fun i => ξ i * √(e i)) ∘ b)
    (Tag.map (fun ξ => WithLp.toLp 2 fun i => ξ i * √(e i)) ∘ a) m
  have IsTensorLiouvillePropPred10 : ∀ (ξ : Fin q → ℝ) j h, (euclidLogCardDef n e (WithLp.toLp 2 fun i => ξ i * √(e i)) j).up h =
      coreArithmeticDef_1374 (n j) (artinGaloisDef (IsTensorLiouvilleLtPred j)) (matrixDef_332 fun i => ξ i * absDef_16 j) (-(absDef_16 j / 2 * ∑ i, ξ i * Real.log (n j i)) + h -
        IsTensorLiouvilleLtPred j / 2 * Real.log (Fintype.card (ConvexMeasureGlueNs2 (n j)))) := fun ξ j h => by
    have h_step_hyp_41612 : ∀ i, ξ i * √(e i) / √(e i) = ξ i := fun i => mul_div_cancel_right₀ _ (Real.sqrt_pos.2 (he i)).ne'
    rw [log_card_eq_of_euclid_lem]
    unfold euclidEuclidDef matrix_linear_prop_of_mvpoly_poly_lem_16
    simp only [h_step_hyp_41612]
  simp only [one_mul, Function.comp_apply, Tag.map, IsTensorLiouvillePropPred10] at hL
  have h_tendsto_hyp_12 : Tendsto (fun j => Real.exp (-(IsTensorLiouvilleLtPred j * (Real.log (Fintype.card (Option ι)) +
      Real.log (Fintype.card (Option κ)))))) 𝒰 (𝓝 1) := by
    have h := ((tendsto_sqrt_eventually_lem.mul_const (Real.log (Fintype.card (Option ι)) +
      Real.log (Fintype.card (Option κ)))).neg).rexp
    rw [zero_mul, neg_zero, Real.exp_zero] at h
    exact h.mono_left h𝒰
  have hleft := ((tendsto_log_eventually_lem_2 he hn).filter_mono h𝒰).mono fun j hj =>
    haveI : Nonempty (ConvexMeasureGlueNs2 (n j)) := ⟨fun i => ⟨0, hj i⟩⟩
    combinatorics_graph_prop_lem_436 F (n := n j) m (fun k i => (b k).c i * absDef_16 j)
      (fun k => -(absDef_16 j / 2 * ∑ i, (b k).c i * Real.log (n j i)) + -(b k).h) (fun k i => (a k).c i * absDef_16 j)
      (fun k => -(absDef_16 j / 2 * ∑ i, (a k).c i * Real.log (n j i)) + (a k).h) (tendsto_sqrt_lt_lem j)
      (fun k i => mul_nonneg (hb k i) (sqrt_lt_lem_10 j).le) fun k i => mul_nonneg (ha k i) (sqrt_lt_lem_10 j).le
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa only [mul_one] using hL.mul h_tendsto_hyp_12) hL
    (hleft.mono fun _ h => h.2) (hleft.mono fun _ h => h.1)

end PlacedTensorLiouville.LiouvilleMeasureExtraction.TensorLiouvilleNs74
