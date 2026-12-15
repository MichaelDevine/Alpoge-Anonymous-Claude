import Proofs.LinearRecurrence.BAbsLe1792
import Proofs.MatrixLinear.MatrixLinearNs1606LogHeightFinrank

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.PolynomialRingsNs606.MatrixLinearNs1606
open Matrix PureShimura.L Filter Topology
open MvPolynomial hiding funext
open PolynomialRingsNs1684 (CoreArithmeticNs3878)
open W (coreArithmeticDef_224 CombinatoricsGraphNs186 CoreArithmeticNs86)
open MatrixLinearNs826.ArtinGaloisNs2478 (det_card_iff_lem)
theorem artin_galois_le_lem_46 {submoduleAbsDef_18 : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18) (hz : W.FinrankSubmoduleAbsStruct2) (e r w w' : ℕ) (IsMatrixLinearExistsPred212 : PureShimuraBounds.PolynomialRingsNs78.coreArithmeticDef_662 e (e.factorial + 3 * e + 4)) (_ : r ≤ PureShimuraBounds.A 1 submoduleAbsDef_18)
    (_ : w ≤ PureShimuraBounds.A 1 submoduleAbsDef_18) (_ : w' ≤ submoduleAbsDef_18) : ∃ c : ℕ, (e ≤ submoduleAbsDef_18 → c ≤ PureShimuraBounds.A 30 submoduleAbsDef_18) ∧ ∀ (A κ : Type) [Fintype κ] (𝓕 : ℕ → Set (A → ℂ)) (Z Ξ : Set A)
    (π : A → Fin (e + 1) → ℂ) (s : A → ℂ) (z u : A → κ → ℂ) (q : Fin (e + 1) → MvPolynomial κ ℤ) (T b : ℕ), Fintype.card κ = r → PolynomialRingsNs712 𝓕 →
    MatrixLinearNs1920 𝓕 Z → PolynomialRingsNs64 𝓕 Z e T → 0 < w' → (∀ i, (π · i) ∈ 𝓕 w') → s ∈ 𝓕 w → (∀ i, (z · i) ∈ 𝓕 w) → (∀ y, s y ≠ 0 → ∀ i, z y i = s y * u y i) →
    (∀ i, (q i).totalDegree ≤ T ∧ ∀ m, |(q i).coeff m| ≤ T) → IsMvpolyPolyEqZeroPred10 Z π → Ξ ⊆ Z → (∀ j ≤ (T + 2) ^ c, ∀ Φ : MvPolynomial _ ℂ,
      Φ.IsHomogeneous j → (∀ y ∈ Ξ, eval (π y) Φ = 0) → Φ = 0) →
    (∀ y ∈ Ξ, s y ≠ 0 → ∃ t : ℂ, t ≠ 0 ∧ CombinatoricsGraphNs186 b t ∧ ∀ i, CombinatoricsGraphNs186 b (t * u y i)) → ∃ P : MvPolynomial (Fin (e + 1)) ℂ, P ≠ 0 ∧
      P.totalDegree ≤ (T + 2) ^ c ∧ (∀ m, CombinatoricsGraphNs186 ((T + b + 2) ^ c : ℕ) (P.coeff m)) ∧ ∀ y ∈ Z, s y ≠ 0 → eval (fun i => aeval (u y) (q i)) P = 0 := by
  obtain ⟨c1, l1, IsMatrixLinearExistsPred212⟩ : ∃ c, (e ≤ submoduleAbsDef_18 → c ≤ PureShimuraBounds.A 3 submoduleAbsDef_18) ∧ PureShimuraBounds.PolynomialRingsNs78.coreArithmeticDef_662 e c := ⟨_, fun _ => by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418, IsMatrixLinearExistsPred212⟩
  obtain ⟨K, hK, cardDef_58⟩ : ∃ K : ℕ → ℕ, (∀ T, K T = T * (w + (e + 1) * (w * T) + 1) ^ e) ∧ ArtinGaloisNs42 K := ⟨_, fun _ => rfl, by
    repeat' first | exact .polynomial_rings_eq_lem_6 | exact .IsAbelianHeightsLePred24 _ | apply ArtinGaloisNs42.add | apply ArtinGaloisNs42.mul | apply ArtinGaloisNs42.pow⟩
  obtain ⟨c, cl, hc⟩ := PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_exists_lem_324 (f := fun T => (w' + (w + (e + 1) * (w * T * K T)) + T + 2) ^ c1 + (e + 1) * K T +
    (K T + 1) ^ (e + 1) * ((e + 1) * (K T * ((T + 1) ^ r * T + T * T)) + (K T + 1) ^ (e + 1)))
    (by repeat' first | exact cardDef_58 | exact .polynomial_rings_eq_lem_6 | exact .IsAbelianHeightsLePred24 _ | apply ArtinGaloisNs42.add | apply ArtinGaloisNs42.mul | apply ArtinGaloisNs42.pow)
  replace hc := fun T : ℕ => Nat.cast_le.1 ((hc T T T.cast_nonneg (le_add_of_nonneg_right zero_le_one)).trans_eq
    (by norm_cast : _ = (((T + 2) ^ c : ℕ) : ℝ)))
  refine ⟨c, fun l => cl.trans (by
    have := l1 l
    have : K 2 ≤ PureShimuraBounds.A 9 submoduleAbsDef_18 := by rw [hK]; exact by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418
    beta_reduce; exact by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418), fun A κ _ 𝓕 Z Ξ π s z u q T b cr G ir dg MatrixLinearNs2180 p1 p2 core_arithmetic_ne_zero_lem_70 matrix_linear_le_lem_512 core_arithmetic_iff_lem_736 ind sub core_arithmetic_eq_lem_23790 matrix_linear_le_lem_2338 => ?_⟩
  clear cl l1
  subst cr
  have hk := hK T
  have km : K T ≤ K (T + b) := by rw [hK, hK]; have := Nat.le_add_right T b; gcongr
  have h1 := hc T
  have h2 := le_add_self.trans (hc (T + b))
  generalize K T = k at hk km h1
  let R := fun (μ : Fin (e + 1) → Fin (k + 1)) (s : ℂ) (z : κ → ℂ) => ∏ i, log_height_finrank_le_lem T (q i) s z ^ (μ i : ℕ) * (s ^ T) ^ (k - μ i)
  have r1 : ∀ (v : _ → ℂ) s (z u : κ → ℂ), s ≠ 0 → (∀ i, z i = s * u i) →
      (∑ μ, v μ * R μ s z = 0 ↔ ∑ μ, v μ * ∏ i, aeval u (q i) ^ (μ i : ℕ) = 0) := fun v s z u s0 a => by
    have : ∀ μ, R μ s z = (∏ _ : Fin (e + 1), (s ^ T) ^ k) * ∏ i, aeval u (q i) ^ (μ i : ℕ) := fun μ => by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by
        rw [matrix_linear_mem_lem_262 (core_arithmetic_iff_lem_736 i).1 s a, mul_pow, mul_right_comm, ← pow_add, Nat.add_sub_cancel' (μ i).is_le]
    simp only [this, mul_left_comm (v _), ← Finset.mul_sum]
    exact mul_eq_zero_iff_left (Finset.prod_ne_zero_iff.2 fun _ _ => pow_ne_zero _ (pow_ne_zero _ s0))
  have r2 : ∀ μ, (fun y => s y * R μ (s y) (z y)) ∈ 𝓕 (w + (e + 1) * (w * T * k)) := fun μ =>
    PolynomialRingsNs1828.mul G p2 (PolynomialRingsNs1828.sum_prod_mem_of_mvpoly_poly_lem G Finset.univ (w := fun _ => w * T * k) fun i _ => PolynomialRingsNs1828.mul G (PolynomialRingsNs1828.tensorPower G (matrix_linear_mem_lem_1992 (core_arithmetic_iff_lem_736 i).1 G p2 core_arithmetic_ne_zero_lem_70) _)
      (PolynomialRingsNs1828.tensorPower G (PolynomialRingsNs1828.tensorPower G p2 T) _) (by rw [← mul_add, Nat.add_sub_cancel' (μ i).is_le])) (by simp)
  have matrix_linear_le_lem_238 : ∀ (v : _ → ℂ) y, ∑ μ, v μ * (s y * R μ (s y) (z y)) = 0 ↔ (s y ≠ 0 → ∑ μ, v μ * ∏ i, aeval (u y) (q i) ^ (μ i : ℕ) = 0) :=
    fun v y => by
      simp only [mul_left_comm (v _), ← Finset.mul_sum, mul_eq_zero, or_iff_not_imp_left]
      exact forall_congr' fun n => r1 v _ _ _ n (matrix_linear_le_lem_512 y n)
  obtain ⟨a, a0, a1⟩ := PolynomialRingsNs1828.sum_ne_zero_of_card_lem_2 (dg _) (fun (_ : Unit) μ => _) (fun _ => r2) (by
    rw [Fintype.card_unit, one_mul, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_succ']
    refine ((Nat.mul_le_mul_left T (Nat.pow_le_pow_left (m := (w + (e + 1) * (w * T) + 1) * (k + 1)) (by
      nlinarith [Nat.zero_le (w * k), Nat.zero_le ((e + 1) * (w * T))]) e)).trans_eq (by rw [mul_pow, ← mul_assoc, ← hk])).trans_lt
        (Nat.mul_lt_mul_of_pos_right k.lt_succ_self (by positivity)))
  choose t t0 t1 t2 using fun y : {y ∈ Ξ | s y ≠ 0} => matrix_linear_le_lem_2338 y y.2.1 y.2.2
  obtain ⟨μ, n⟩ := Function.ne_iff.1 a0
  obtain ⟨v, ⟨v1, v2⟩, v0⟩ := W.MatrixLinearNs852.IsCoreArithmeticExistsPred22 (hz _ _ (fun y μ => R μ (t y) fun i => t y * u y i) ((e + 1) * (k * ((T + 1) ^ Fintype.card κ *
    T + T * b)) : ℕ) ((k + 1) ^ (e + 1)) (Nat.cast_nonneg _) (fun y μ => W.MatrixLinearNs852.mono (W.MatrixLinearNs852.sum_prod_mem_of_mvpoly_poly_lem _ _ _ fun i _ => W.MatrixLinearNs852.mul
      (W.MatrixLinearNs852.pow (card_prop_of_coeff_abs_lem (core_arithmetic_iff_lem_736 i).1 (core_arithmetic_iff_lem_736 i).2 (t1 y) (t2 y)) _) (W.MatrixLinearNs852.pow (W.MatrixLinearNs852.mono (W.MatrixLinearNs852.pow (t1 y) T) (le_add_of_nonneg_left
        (Nat.cast_nonneg ((T + 1) ^ Fintype.card κ * T)))) _)) (by
      simp only [← add_mul, ← Nat.cast_add, Nat.add_sub_cancel' (μ _).is_le]
      simp)) ((Submodule.finrank_le _).trans_eq (by simp)) a fun y => (dotProduct_comm _ _).trans
        ((r1 a _ _ _ (t0 y) fun _ => rfl).2 ((matrix_linear_le_lem_238 a y).1 (a1 () y (sub y.2.1)) y.2.2))) n
  obtain ⟨P, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := mk (Function.ne_iff.2 ⟨μ, v0⟩)
  refine ⟨P, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406.trans (le_trans (by omega) h1), fun m => (polynomial_rings_eq_lem_3516 m).elim (fun e => e ▸ W.MatrixLinearNs852.mvpoly_poly_eq_lem_20) fun ⟨ν, e⟩ => e ▸ W.MatrixLinearNs852.mono (v2 ν)
    (by
      refine le_trans ?_ (Nat.cast_le.2 h2)
      have := Nat.le_add_right T b
      have := Nat.le_add_left b T
      norm_cast
      gcongr), fun y m => (polynomial_rings_exists_lem_690 _).symm ▸ (matrix_linear_le_lem_238 v y).1 (by_contra fun n => ?_)⟩
  obtain ⟨j, Φ, c1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634⟩ := IsMatrixLinearExistsPred212 A 𝓕 Z π _ w' _ T G ir dg MatrixLinearNs2180 p1 ind (PolynomialRingsNs1828.polynomial_rings_mem_lem_2 G Finset.univ v fun μ _ => r2 μ) ⟨y, m, n⟩
  exact c2 (core_arithmetic_eq_lem_23790 j (c1.trans (le_trans (by omega) h1)) Φ matrix_linear_eq_lem_12938 fun x o => combinatoricsGraphDef_634 x (sub o) ((matrix_linear_le_lem_238 v x).2 fun n =>
    (r1 v _ _ _ (t0 ⟨x, o, n⟩) fun _ => rfl).1 ((dotProduct_comm _ _).trans (v1 ⟨x, o, n⟩))))
theorem exp_le_lem_80 (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (lv : F.CanonicalHeights) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (hz : W.FinrankSubmoduleAbsStruct2) (polynomial_rings_iff_lem_218 : IsPolynomialRingsExistsPred204) (S : WittSubspaceNs1120) : PureShimuraBounds.PolynomialRingsNs78.IsCardExistsPred134 S := by
  rintro fr D submoduleAbsDef_18 abs_lt_lem_418 matrixLinearDef_216 ⟨_, w, wl, wt⟩ ⟨c2, _, mvpoly_poly_eq_lem_1152⟩ ⟨matrix_linear_eq_lem_12938, _, hk⟩
  have b := ((S.C D).base 3 three_pos dvd_rfl).1
  obtain ⟨G, -, linear_recurrence_eq_lem_228⟩ := polynomial_rings_iff_lem_218 D
  have polynomial_rings_lt_lem_158 : 0 < w := wt.1
  have val_fld_632 : ∀ i, ((S.C D).θ 3 · i) ∈ norm_ne_zero_of_deriv_inj_lem D (D.core_arithmetic_eq_of_matrix_lem_476 3) w := fun i => by
    have := (wt.2 1 ((S.C D).θ 3 · i)).2 ⟨X i, isHomogeneous_X _ i, fun _ _ => (eval_X i).symm⟩
    rwa [mul_one] at this
  choose cc cl hc using fun e => artin_galois_le_lem_46 abs_lt_lem_418 hz e (Fintype.card (Fin ((S.C D).r 3) ⊕ Fin ((S.C D).r 3))) (w + w) w (fr e).1
    (by rw [Fintype.card_sum, Fintype.card_fin]; exact by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418) (by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418) wl
  obtain ⟨C, _, hC⟩ := PureShimuraBounds.PolynomialRingsNs78.B.abs_eq_lem_14 fun e l => cl e (le_trans l matrixLinearDef_216)
  obtain ⟨c, convexMeasureDef_642, he⟩ := PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_exists_lem_324 (f := fun T => (T + 2 * (T + (T + (T + (T + 2) ^ C + 2) ^ c2) + 2) ^ matrix_linear_eq_lem_12938 + 2) ^ C)
    (by repeat' first | exact .polynomial_rings_eq_lem_6 | exact .IsAbelianHeightsLePred24 _ | apply ArtinGaloisNs42.add | apply ArtinGaloisNs42.mul | apply ArtinGaloisNs42.pow)
  refine ⟨c, convexMeasureDef_642.trans (by beta_reduce; exact by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418), fun y k η V δ B B' N d i₀ i₁ q integrable_deriv_eq_of_cont_lem ho o de hm deriv_norm_integral_le_lem_2 dl le hq => ?_⟩
  obtain ⟨I, mvpoly_poly_eq_lem_1152⟩ := mvpoly_poly_eq_lem_1152 y k η V B' integrable_deriv_eq_of_cont_lem ho o de
  replace hk := fun α N => hk y o.1 η α N ho.1 ⟨b.model.ne y o.1, ho.2.imp fun s a => ⟨a.1, fun i => (a.2 i).2⟩⟩
  have val_fld_3528 := ho.1
  obtain ⟨T, t1, t2, matrix_linear_le_lem_2088⟩ := polynomial_rings_eq_of_mvpoly_poly_lem_4 (Module.finrank ℚ k) B val_fld_3528
  replace he := he T _ (by positivity) t2
  replace hC := hC _ (finrank_submodule_le_lem_26 (U := V) (x := y))
  have iso := ideal_prop_lem_46 hm deriv_norm_integral_le_lem_2
  have mvpoly_poly_tot_deg_exists_lem_18 := det_card_iff_lem.1 iso
  have g1 : ∀ i, ((S.C D).θ 3 · i) ∈ norm_ne_zero_of_deriv_inj_lem D (D.core_arithmetic_eq_of_matrix_lem_476 (3 * N ^ 2)) w := fun i =>
    ⟨(val_fld_632 i).1, fun γ a => (val_fld_632 i).2 γ (lo (dvd_mul_right _ _) a)⟩
  have g2 := fun i => linear_recurrence_eq_lem_228 δ _ _ w _ iso (lo (one_dvd _)) (lo (one_dvd _)) (fun γ => val_exists_lem_92 cn lv iso deriv_norm_integral_le_lem_2) (val_fld_632 i)
  generalize (S.C D).θ 3 = θ at mvpoly_poly_eq_lem_1152 hk g1 g2 ⊢
  obtain ⟨P, p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512⟩ := hc _ _ _ (norm_ne_zero_of_deriv_inj_lem D (D.core_arithmetic_eq_of_matrix_lem_476 (3 * N ^ 2))) (D.submoduleAbsDef V y) {x ∈ D.submoduleAbsDef V y | ∃ α N', D.Hom D α ∧ CoreArithmeticNs3878 N' α ∧
      Real.log N' ≤ ((T + (T + 2) ^ C + 2) ^ c2 : ℕ) ∧ x = coreArithmeticDef_224 α y} (fun x => θ x ∘ I) _
    (fun x => Sum.elim (fun i => θ x i * (θ (coreArithmeticDef_224 δ x) i₁ / D.detDef_26 (CoreArithmeticNs3740.polynomial_rings_eq_of_matrix_lem_166 δ) x ^ w)) fun i => θ x i₀ * (θ (coreArithmeticDef_224 δ x) i / D.detDef_26 (CoreArithmeticNs3740.polynomial_rings_eq_of_matrix_lem_166 δ) x ^ w))
    (fun x => Sum.elim (MatrixLinearNs2372.F.linear_recurrence_le_lem θ i₀ x) (MatrixLinearNs2372.F.linear_recurrence_le_lem θ i₁ (coreArithmeticDef_224 δ x))) q T (2 * (T + (T + (T + (T + 2) ^ C + 2) ^ c2) + 2) ^ matrix_linear_eq_lem_12938) rfl (G _)
    ⟨⟨y, o.1, (sub_self y).symm ▸ zero_mem _⟩, fun _ _ f a g a' => (core_arithmetic_le_lem_6338 D V y o).2.2.2.2.2.2.2.1 f g a.1.1 a'.1.1⟩
    (core_arithmetic_le_lem_2044 dl dvd_rfl (by omega)) polynomial_rings_lt_lem_158 (fun i => g1 _) (PolynomialRingsNs1828.mul (G _) (g1 i₀) (g2 i₁) rfl)
    (Sum.forall.2 ⟨fun i => PolynomialRingsNs1828.mul (G _) (g1 i) (g2 i₁) rfl, fun i => PolynomialRingsNs1828.mul (G _) (g1 i₀) (g2 i) rfl⟩) (fun x n => by
      have n1 := left_ne_zero_of_mul n
      have polynomial_rings_not_lem_24 := (div_ne_zero_iff.1 (right_ne_zero_of_mul n)).1
      rintro (i | i) <;> simp only [Sum.elim_inl, Sum.elim_inr, MatrixLinearNs2372.F.linear_recurrence_le_lem] <;> field_simp)
    (fun i => ⟨(hq i).1.trans (by omega), fun m => ((hq i).2 m).trans (by omega)⟩)
    (fun j Φ a z => mvpoly_poly_eq_lem_1152 j Φ a fun α _ _ _ _ m => z _ m) (Set.sep_subset _ _) (fun j l Φ a z => mvpoly_poly_eq_lem_1152 j Φ a fun α N' u v s m =>
      z _ ⟨m, α, N', u, v, s.trans (by
        have : (B' : ℝ) ≤ B := Nat.cast_le.2 (by omega)
        have : (j : ℝ) ≤ _ := Nat.cast_le.2 (l.trans (hC T))
        rw [Nat.cast_pow, Nat.cast_add, Nat.cast_add, Nat.cast_ofNat]
        exact pow_le_pow_left₀ (by positivity) (by linarith) _), rfl⟩) (by
      rintro _ ⟨m, α, N', u, v, s, rfl⟩ n
      have n1 := left_ne_zero_of_mul n
      have polynomial_rings_not_lem_24 := (div_ne_zero_iff.1 (right_ne_zero_of_mul n)).1
      obtain ⟨-, s1, a0, a1⟩ := hk α N' u v
      obtain ⟨-, s2, matrix_linear_eq_lem_4104, mvpoly_poly_eq_lem_1986⟩ := hk (δ * α) (N * N') (det_card_iff_lem.2 (matrix_eq_lem_2850 δ α ▸ CombinatoricsGraphNs1064.G.CoreArithmeticNs1730.mul mvpoly_poly_tot_deg_exists_lem_18 (det_card_iff_lem.1 (ideal_prop_lem_46 u v)))).2.2 (by
        obtain ⟨x0, x1, A, B, a, b⟩ := deriv_norm_integral_le_lem_2
        obtain ⟨sumDef_200, core_arithmetic_le_lem_1694, A', B', a', b'⟩ := v
        have z : ∀ A B : CoreArithmeticNs1920 D.n ℤ, PolynomialRingsNs1684.matrixMatrixDef_106 (A * B) = PolynomialRingsNs1684.matrixMatrixDef_106 A * PolynomialRingsNs1684.matrixMatrixDef_106 B := fun _ _ => Matrix.map_mul (f := Int.castRingHom ℚ)
        exact ⟨Nat.mul_pos x0 sumDef_200, det_mul δ α ▸ mul_ne_zero x1 core_arithmetic_le_lem_1694, A * A', B' * B,
          by rw [z, a, a', smul_mul_smul_comm, Nat.cast_mul],
          by rw [z, b, b', smul_mul_smul_comm, Matrix.mul_inv_rev, Nat.cast_mul, mul_comm]⟩)
      rw [show coreArithmeticDef_224 (δ * α) y = coreArithmeticDef_224 δ (coreArithmeticDef_224 α y) from (congrArg (· *ᵥ y) (matrix_eq_lem_2850 δ α)).trans (mulVec_mulVec _ _ _).symm, Nat.cast_mul,
        Real.log_mul (Nat.cast_ne_zero.2 deriv_norm_integral_le_lem_2.1.ne') (Nat.cast_ne_zero.2 v.1.ne')] at mvpoly_poly_eq_lem_1986
      have k := fun i j => W.MatrixLinearNs852.mono (B' := (2 * (T + (T + (T + (T + 2) ^ C + 2) ^ c2) + 2) ^ matrix_linear_eq_lem_12938 : ℕ)) (W.MatrixLinearNs852.mul (a1 i) (mvpoly_poly_eq_lem_1986 j)) (by
        have := Real.log_natCast_nonneg N
        have := Real.log_natCast_nonneg N'
        have := (Real.log_le_self N.cast_nonneg).trans (Nat.cast_le.2 (by omega : N ≤ T))
        have : η ≤ T := le_trans (by linarith [(Module.finrank ℚ k).cast_nonneg (α := ℝ), B.cast_nonneg (α := ℝ)]) t1
        generalize (T + (T + 2) ^ C + 2) ^ c2 = Λ at s
        push_cast
        rw [two_mul]
        exact add_le_add (pow_le_pow_left₀ (by positivity) (by linarith) _) (pow_le_pow_left₀ (by positivity) (by linarith) _))
      refine ⟨_, mul_ne_zero (mul_ne_zero a0 n1) (mul_ne_zero matrix_linear_eq_lem_4104 polynomial_rings_not_lem_24), k i₀ i₁, Sum.forall.2 ⟨fun i => ?_, fun i => ?_⟩⟩
      · convert k i i₁ using 1
        simp only [Sum.elim_inl, MatrixLinearNs2372.F.linear_recurrence_le_lem]; field_simp
      · convert k i₀ i using 1
        simp only [Sum.elim_inr, MatrixLinearNs2372.F.linear_recurrence_le_lem]; field_simp)
  exact ⟨P, p1, (Nat.cast_le.2 (p2.trans ((hC T).trans (Nat.pow_le_pow_left (by omega) C)))).trans he,
    fun m => W.MatrixLinearNs852.mono (core_arithmetic_ne_zero_lem_70 m) ((Nat.cast_le.2 (hC _)).trans he), fun x m n n' => matrix_linear_le_lem_512 x m (mul_ne_zero n (div_ne_zero n'
      (pow_ne_zero _ (matrix_exists_lem_20 δ ▸ (MatrixLinearNs826.K.IsAbsPropPred42 cn mvpoly_poly_tot_deg_exists_lem_18 m.1).1))))⟩
theorem matrix_linear_exists_lem_42 {submoduleAbsDef_18 : ℕ} (lv : F.CanonicalHeights) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (complex_analytic_eq_lem_634 : F.PolynomialRingsNs2336) {D : PolynomialRingsNs280} (mvpoly_poly_tot_deg_le_lem_236 : PureShimuraBounds.PolynomialRingsNs78.CombinatoricsGraphNs140 D submoduleAbsDef_18) : ∃ f, ArtinGaloisNs42 f ∧ f 2 ≤ PureShimuraBounds.A 9 submoduleAbsDef_18 ∧
    ∀ U y (B T : ℕ), D.ArtinGaloisNs1668 U y → D.SchemesCurvesNs30 U B → B ≤ T → ∃ N ≤ f T, D.SchemesCurvesNs30 (D.cen U) N := by
  have abs_lt_lem_418 := mvpoly_poly_tot_deg_le_lem_236.matrix_linear_mem_of_mvpoly_poly_lem_134
  have : submoduleAbsDef_18 ≤ submoduleAbsDef_18 := le_rfl
  obtain ⟨c, PP, re, -, artin_galois_le_lem_820, -⟩ := PureShimuraBounds.PolynomialRingsNs78.B.zmodZmodDef mvpoly_poly_tot_deg_le_lem_236.red
  obtain ⟨a, _, ha⟩ := mvpoly_poly_tot_deg_le_lem_236.matrix_linear_le_lem_2338
  refine ⟨fun T => ((submoduleAbsDef_18 * T ^ 2 + 2) ^ a + 2) ^ a, by
    repeat' first | exact .polynomial_rings_eq_lem_6 | exact .IsAbelianHeightsLePred24 _ | apply ArtinGaloisNs42.add | apply ArtinGaloisNs42.mul | apply ArtinGaloisNs42.pow, by beta_reduce; exact by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418, fun U y B T o de le => ?_⟩
  obtain ⟨γ, hγ, P, hP, hr⟩ := re y o.1
  have g := ComplexAnalyticNs6.WittSubspaceNs1056.combinatorics_graph_le_lem_676 hγ
  have o' := (WittSubspaceNs26.mvpoly_poly_eq_lem_4 lv complex_analytic_eq_lem_634 g o).1
  refine ((ha (D.cen _) _ ((ha _ _ (MatrixLinearNs806.MatrixLinearNs1450.mono (artin_galois_le_lem_820 P hP _ _ B hr o' (WittSubspaceNs26.matrix_linear_eq_lem_7278 g de)).1 (Nat.mul_le_mul le_rfl
    (Nat.pow_le_pow_left le 2)))).2 ⊥ (show (⊥ : MatrixLinearNs1520 D.n) ≤ _ from bot_le)).2).1 _ (core_arithmetic_le_lem_6338 D _ _ o').2.2.2.1).imp fun N h => ⟨h.1, ?_⟩
  have := WittSubspaceNs26.matrix_linear_eq_lem_7278 (ComplexAnalyticNs6.WittSubspaceNs1056.combinatorics_graph_le_lem_676 (inv_mem hγ)) h.2
  rwa [← polynomial_rings_eq_of_mvpoly_poly_lem_762 g, ← Submodule.map_comp, ← mulVecLin_mul, show submoduleDef_162 γ⁻¹ * submoduleDef_162 γ = 1 from (matrix_linear_eq_lem_8980 γ).2, mulVecLin_one,
    Submodule.map_id] at this
theorem matrix_linear_eq_lem_6686 (lv : F.CanonicalHeights) (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (val_fld_3436 : F.MatrixLinearNs2856) (complex_analytic_eq_lem_634 : F.PolynomialRingsNs2336) (ho : AbelianHeightsNs16.IsAnalyticContNormExistsPred) (measurableDef_2 : IsCoprimeEqPred) (S : WittSubspaceNs1120) : PureShimuraBounds.PolynomialRingsNs78.IsAbsExistsPred96 S := by
  classical
  rintro fr D submoduleAbsDef_18 mvpoly_poly_tot_deg_le_lem_236 ⟨_, -⟩ ⟨c1, _, dg⟩ ⟨combinatoricsGraphDef_634, _, sl⟩ ⟨polynomial_rings_prop_lem_1164, _, mvpolyPolyIdealDef_142⟩
  have abs_lt_lem_418 := mvpoly_poly_tot_deg_le_lem_236.matrix_linear_mem_of_mvpoly_poly_lem_134
  have b := ((S.C D).base 3 three_pos dvd_rfl).1
  obtain ⟨f, pf, _, supp_coeff_eq_lem_16⟩ := matrix_linear_exists_lem_42 lv core_arithmetic_le_lem_6338 complex_analytic_eq_lem_634 mvpoly_poly_tot_deg_le_lem_236
  obtain ⟨c2, _, el⟩ := mvpoly_poly_tot_deg_le_lem_236.linear_recurrence_eq_lem_798
  obtain ⟨cc, cl, lo⟩ : ∃ cc : ℕ → ℕ, (∀ e ≤ submoduleAbsDef_18, cc e ≤ PureShimuraBounds.A 1 submoduleAbsDef_18) ∧ ∀ e, PureShimuraBounds.PolynomialRingsNs78.coreArithmeticDef_834 e (cc e) :=
    ⟨fun e => e + 4, fun e _ => by beta_reduce; exact by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418, fun e => (fr e).2.2.1⟩
  obtain ⟨combinatoricsGraphDef_290, _, hC⟩ := PureShimuraBounds.PolynomialRingsNs78.B.abs_eq_lem_14 fun e l => cl e (le_trans l mvpoly_poly_tot_deg_le_lem_236.sz.1)
  obtain ⟨matrix_linear_prop_lem_1382, _, hs⟩ : ∃ c ≤ PureShimuraBounds.A 1 submoduleAbsDef_18, PureShimuraBounds.PolynomialRingsNs78.coreArithmeticDef_1156 ((S.C D).r 3) c := ⟨_, by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418, (fr _).2.2.2.1⟩
  obtain ⟨β, hβ, pβ⟩ : ∃ β : ℕ → ℕ, (∀ T, β T = f T + (T + 2) ^ c2 + (T + 3 * ((T + 2) ^ c2) ^ 2 + 2) ^ c1 + 2) ∧ ArtinGaloisNs42 β :=
    ⟨_, fun _ => rfl, by repeat' first | exact pf | exact .polynomial_rings_eq_lem_6 | exact .IsAbelianHeightsLePred24 _ | apply ArtinGaloisNs42.add | apply ArtinGaloisNs42.mul | apply ArtinGaloisNs42.pow⟩
  have : β 2 ≤ PureShimuraBounds.A 15 submoduleAbsDef_18 := by rw [hβ]; exact by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418
  obtain ⟨c, convexMeasureDef_642, he⟩ := PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_exists_lem_324 (f := fun T => (T + 2) ^ polynomial_rings_prop_lem_1164 + 2 * ((T + 2) ^ polynomial_rings_prop_lem_1164 + ((T + β T + 2) ^ combinatoricsGraphDef_634 + ((T + β T + 2) ^ combinatoricsGraphDef_634 + 2) ^ combinatoricsGraphDef_290) + 2) ^ matrix_linear_prop_lem_1382)
    (by repeat' first | exact pβ | exact .polynomial_rings_eq_lem_6 | exact .IsAbelianHeightsLePred24 _ | apply ArtinGaloisNs42.add | apply ArtinGaloisNs42.mul | apply ArtinGaloisNs42.pow)
  refine ⟨c, convexMeasureDef_642.trans (by beta_reduce; exact by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418), fun y k η U t x B integrable_deriv_eq_of_cont_lem hh convexMeasureDef_126 de artin_galois_iff_lem_86 m p hB => ?_⟩
  have val_fld_3528 := hh.1
  obtain ⟨T, t1, t2, matrix_linear_le_lem_2088⟩ := polynomial_rings_eq_of_mvpoly_poly_lem_4 (Module.finrank ℚ k) B val_fld_3528
  replace he := he T _ (by positivity) t2
  have mvpolyPolyDef_504 : B ≤ T := by omega
  obtain ⟨k', linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844⟩ := mvpolyPolyIdealDef_142 y k U t x B integrable_deriv_eq_of_cont_lem convexMeasureDef_126 de m p hB
  replace linear_recurrence_eq_lem_500 := linear_recurrence_eq_lem_500.trans (Nat.pow_le_pow_left (Nat.add_le_add_right matrix_linear_le_lem_2088 2) polynomial_rings_prop_lem_1164)
  obtain ⟨B', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := supp_coeff_eq_lem_16 U y B T convexMeasureDef_126.1 de mvpolyPolyDef_504
  obtain ⟨δ, N, n1, polynomial_rings_not_lem_24, convexMeasureDef_106, polynomial_rings_le_lem_1608, polynomial_rings_le_lem_1756⟩ := (el x m.1 t B (MatrixLinearNs806.MatrixLinearNs160.mvpoly_poly_coeff_ne_zero_lem_2 p)).2 hB
  replace n1 := n1.trans (Nat.pow_le_pow_left (Nat.add_le_add_right mvpolyPolyDef_504 2) c2)
  have core_arithmetic_eq_lem_3926 := (core_arithmetic_le_lem_6338 D U y convexMeasureDef_126.1).2.2.2.1
  obtain ⟨h_step_hyp_9448, e⟩ := (val_fld_3436 D _ y core_arithmetic_eq_lem_3926).1 x m
  have iso := ideal_prop_lem_46 polynomial_rings_not_lem_24 convexMeasureDef_106
  have fx := artin_galois_eq_lem_1444 (fun b => (polynomial_rings_le_lem_1756 b).2) (MatrixLinearNs806.MatrixLinearNs160.mvpoly_poly_coeff_ne_zero_lem_2 p)
  obtain ⟨i₀, n : _ ≠ (0 : ℂ)⟩ := Function.ne_iff.1 (b.model.ne x m.1)
  have := measurableDef_2 D 3 _ _ _ three_pos dvd_rfl b _ x δ i₀ h_step_hyp_9448 iso fx (Submodule.eq_of_le_of_finrank_le (Submodule.map_le_iff_le_comap.2 (by
      refine Algebra.adjoin_induction (p := fun a _ => ∀ v ∈ D.cen U, a *ᵥ v ∈ D.cen U) (by rintro _ rfl; exact core_arithmetic_eq_lem_3926.2.1 _ p.1)
        (fun r v a => ?_) (fun _ _ _ _ a a' v s => by rw [add_mulVec]; exact add_mem (a v s) (a' v s))
        (fun _ _ _ _ a a' v s => by rw [← mulVec_mulVec]; exact a _ (a' v s)) polynomial_rings_le_lem_1608
      rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]
      exact Submodule.smul_mem _ _ a)) (Submodule.equivMapOfInjective _ (mulVec_injective_iff_isUnit.2
        ((isUnit_iff_isUnit_det _).2 convexMeasureDef_106.2.1.isUnit)) _).finrank_eq.le)
    (fun a s z => p.2 a s (by rw [matrix_eq_lem_1910, (polynomial_rings_le_lem_1756 a).1 z, neg_zero])) n
  rw [e, closed_eq_lem_28 m] at this
  obtain ⟨I, hI⟩ := this
  have matrix_linear_le_lem_368 : ∀ i, Tendsto ((S.C D).θ 3 · i) (𝓝[D.X] x) _ := fun i => ((ho D).2.1 _ (b.artin_galois_prop_lem_1672 i).1).1 x m.1
  have le : 𝓝[D.submoduleAbsDef (D.cen U) y] x ≤ 𝓝[D.X] x := nhdsWithin_mono _ (Set.sep_subset _ _)
  have h_tendsto_hyp_100 : Tendsto (coreArithmeticDef_224 δ) (𝓝[D.X] x) (𝓝[D.X] (coreArithmeticDef_224 δ x)) :=
    (continuous_const.matrix_mulVec continuous_id).continuousWithinAt.tendsto_nhdsWithin polynomial_rings_not_lem_24.2
  rw [fx] at h_tendsto_hyp_100
  have x1 : ∀ i μ, |(X i : MvPolynomial (Fin ((S.C D).r 3) ⊕ Fin ((S.C D).r 3)) ℤ).coeff μ| ≤ 1 := fun i μ => by
    rw [X, coeff_monomial]; split_ifs <;> simp
  have h_le_hyp_1686 : 2 ≤ β T := hβ T ▸ le_add_self
  obtain ⟨s, s0, s1, s2⟩ := hs k' (MatrixLinearNs2372.F.linear_recurrence_le_lem ((S.C D).θ 3) i₀ x) ((T + β T + 2) ^ combinatoricsGraphDef_634 + ((T + β T + 2) ^ combinatoricsGraphDef_634 + 2) ^ combinatoricsGraphDef_290 : ℕ) linear_recurrence_eq_lem_320.2.1
    (Nat.cast_nonneg _) fun j => ⟨linear_recurrence_eq_lem_320.2.2.2 j i₀, by
      obtain ⟨P, p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512⟩ := sl y k η _ δ (β T) B' N _ i₀ i₀ (fun i => (_root_.finSuccEquiv _ i).elim (X (.inl j)) fun l =>
        X (.inl (I l)) - X (.inr (I l))) integrable_deriv_eq_of_cont_lem hh core_arithmetic_eq_lem_3926 polynomial_rings_eq_lem_4406 polynomial_rings_not_lem_24 convexMeasureDef_106 (dg y U B _ convexMeasureDef_126.1 de artin_galois_iff_lem_86 (by have := convexMeasureDef_106.1; positivity) (dvd_mul_right _ _))
        (by rw [hβ]; refine le_add_right ?_; gcongr) fun i => by
          cases _root_.finSuccEquiv _ i with
          | none => exact ⟨(totalDegree_X _).trans_le (by omega), fun μ => (x1 _ μ).trans (by omega)⟩
          | some l => exact ⟨(totalDegree_sub _ _).trans (by simp only [totalDegree_X]; omega), fun μ => by
              rw [Option.elim, coeff_sub]; exact (abs_sub _ _).trans ((add_le_add (x1 _ μ) (x1 _ μ)).trans (by omega))⟩
      have ξ : (Module.finrank ℚ k + η + β T + 2) ^ combinatoricsGraphDef_634 ≤ ((T + β T + 2) ^ combinatoricsGraphDef_634 : ℕ) := by
        push_cast
        exact pow_le_pow_left₀ (by positivity) (by linarith [B.cast_nonneg (α := ℝ)]) _
      refine (lo _ _ _ (fun z => MatrixLinearNs2372.F.linear_recurrence_le_lem ((S.C D).θ 3) i₀ z j) _ _ _ _ (rename (_root_.finSuccEquiv _) P) (((matrix_linear_le_lem_368 j).div (matrix_linear_le_lem_368 i₀) n).mono_left le)
        hI ((map_ne_zero_iff _ (rename_injective _ (_root_.finSuccEquiv _).injective)).2 p1) ((totalDegree_rename_le _ _).trans
          (Nat.cast_le.1 (p2.trans ξ))) (Nat.cast_nonneg _) (fun μ => ?_) ?_).imp fun d a => ⟨a.1, fun v u => W.MatrixLinearNs852.mono (a.2 v u) (by
            exact_mod_cast Nat.add_le_add_left (hC _ finrank_submodule_le_lem_26 _) _)⟩
      · obtain ⟨μ, rfl⟩ := Finsupp.mapDomain_surjective (_root_.finSuccEquiv _).surjective μ
        exact (coeff_rename_mapDomain _ (_root_.finSuccEquiv _).injective P μ).symm ▸ W.MatrixLinearNs852.mono (core_arithmetic_ne_zero_lem_70 μ) ξ
      · filter_upwards [self_mem_nhdsWithin, le ((matrix_linear_le_lem_368 i₀).eventually_ne n), le (((matrix_linear_le_lem_368 i₀).comp h_tendsto_hyp_100).eventually_ne n)] with z u v w
        rw [eval_rename, ← matrix_linear_le_lem_512 z u v w]
        exact congrArg (eval · P) (funext fun i => by rw [Function.comp_apply]; cases _root_.finSuccEquiv _ i <;> simp)⟩
  refine ⟨k', linear_recurrence_eq_lem_486, (Nat.cast_le.2 (linear_recurrence_eq_lem_500.trans le_self_add)).trans he, linear_recurrence_eq_lem_320, ⟨by positivity, s / (S.C D).θ 3 x i₀,
    div_ne_zero (Nat.cast_ne_zero.2 s0.ne') n, fun i => ?_⟩, linear_recurrence_eq_lem_844⟩
  rw [div_mul_comm, mul_comm]
  refine ⟨mul_mem (natCast_mem _ s) (linear_recurrence_eq_lem_320.2.2.2 i i₀), (s2 i).1, fun σ => ?_⟩
  rw [map_mul, map_natCast, norm_mul, Complex.norm_natCast]
  refine (mul_le_mul ((Real.log_le_iff_le_exp (Nat.cast_pos.2 s0)).1 s1) ((s2 i).2 σ) (norm_nonneg _) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, ← two_mul]
  refine Real.exp_le_exp.2 (le_trans ?_ ((Nat.cast_le.2 le_add_self).trans he))
  norm_cast
  gcongr
end PureShimura.PolynomialRingsNs606.MatrixLinearNs1606
