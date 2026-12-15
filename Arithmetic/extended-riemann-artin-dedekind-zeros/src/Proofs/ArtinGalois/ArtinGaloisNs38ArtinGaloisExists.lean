module

public import Proofs.ArtinGalois.ArtinGaloisNs38DataZmodZmod186
public import Proofs.ConvexMeasure.FieldAbs132
public import Proofs.CoreArithmetic.FieldEuclidMatrixSum

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38

open AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_exists_lem_94 {σ : Type} [Fintype σ] [DecidableEq σ] {D : Type} [Fintype D] [DecidableEq D]
    {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {m : ℕ} [NeZero m]
    {Z : towerBound → (α : σ) → convexMeasureDef_696 D (q α)} {X' : towerBound → (α : σ) → convexMeasureDef_696 D (q' α)} (hU : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 Z X'))
    (hm : ∀ α, m ≤ q α) (hm' : ∀ α, m ≤ q' α) :
    ∃ (Θ witt_fld : σ → Type) (_ : ∀ α, Fintype (Θ α)) (_ : ∀ α, DecidableEq (Θ α)) (_ : ∀ α, Nonempty (Θ α))
      (_ : ∀ α, Fintype (witt_fld α)) (_ : ∀ α, DecidableEq (witt_fld α)) (_ : ∀ α, Nonempty (witt_fld α))
      (dec : (α : σ) → convexMeasureDef_696 D m × Θ α → convexMeasureDef_696 D (q α)) (matrix_linear_eq_zero_lem_1628 : (α : σ) → convexMeasureDef_696 D m × witt_fld α → convexMeasureDef_696 D (q' α))
      (F F' : towerBound → σ → convexMeasureDef_696 D m) (Q : towerBound → (α : σ) → Θ α) (Q' : towerBound → (α : σ) → witt_fld α),
      (∀ α, Function.Injective (dec α)) ∧ (∀ α, Function.Injective (matrix_linear_eq_zero_lem_1628 α)) ∧
        (∀ α e θ j, (((dec α (e, θ) j).val : ℕ) : ZMod m) = e j) ∧
        (∀ α e θ j, (((matrix_linear_eq_zero_lem_1628 α (e, θ) j).val : ℕ) : ZMod m) = e j) ∧
        MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 F Q) (mvpoly_poly_eq_lem_28 F' Q')) ∧
        (∀ α, card_abs_prod_le_lem (fun o => Z o α ≠ dec α (F o α, Q o α)) ≤ Fintype.card D * (m : ℝ) / q α) ∧
        (∀ α, card_abs_prod_le_lem (fun o => X' o α ≠ matrix_linear_eq_zero_lem_1628 α (F' o α, Q' o α)) ≤ Fintype.card D * (m : ℝ) / q' α) := by
  classical
  let core_arithmetic_eq_lem_20068 : σ × D → ℕ := fun k => q k.1
  let h_step_hyp_10752 : σ × D → ℕ := fun k => q' k.1
  have : ∀ k, NeZero (core_arithmetic_eq_lem_20068 k) := fun k => inferInstanceAs (NeZero (q k.1))
  have : ∀ k, NeZero (h_step_hyp_10752 k) := fun k => inferInstanceAs (NeZero (q' k.1))
  let coreArithmeticDef_378 : towerBound → (k : σ × D) → ZMod (core_arithmetic_eq_lem_20068 k) := fun o k => Z o k.1 k.2
  let absDef_552 : towerBound → (k : σ × D) → ZMod (h_step_hyp_10752 k) := fun o k => X' o k.1 k.2
  let e : (((α : σ) → convexMeasureDef_696 D (q α)) × ((α : σ) → convexMeasureDef_696 D (q' α))) ≃
      (((k : σ × D) → ZMod (core_arithmetic_eq_lem_20068 k)) × ((k : σ × D) → ZMod (h_step_hyp_10752 k))) :=
    { toFun := fun x => (fun k => x.1 k.1 k.2, fun k => x.2 k.1 k.2)
      invFun := fun y => (fun α j => y.1 (α, j), fun α j => y.2 (α, j))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hUf : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 coreArithmeticDef_378 absDef_552) := by
    convert CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hU e using 1
  obtain ⟨ArtinGaloisNs530, h_step_hyp_7908, CoreArithmeticNs2378, h_step_hyp_2336, h_eq_hyp_1298, h_step_hyp_11460, h_fin_place_prod_eq_hyp_2⟩ :=
    MatrixLinearNs30.zmod_exists_lem_58 (σ := σ × D) (q := core_arithmetic_eq_lem_20068) (q' := h_step_hyp_10752) hUf (m := m) (fun k => hm k.1) (fun k => hm' k.1)
  have hlt : ∀ {N : ℕ} (a : ZMod m) (t : Fin (N / m)), a.val + m * (t : ℕ) < N := by
    intro N a t
    have ha : a.val < m := ZMod.val_lt a
    have ht : (t : ℕ) + 1 ≤ N / m := t.isLt
    have h1 : m * ((t : ℕ) + 1) ≤ m * (N / m) := Nat.mul_le_mul_left m ht
    have h2 : m * (N / m) ≤ N := Nat.mul_div_le N m
    nlinarith
  let supp_coeff_eq_lem_16 : ∀ {N : ℕ}, convexMeasureDef_696 D m × (D → Fin (N / m)) → convexMeasureDef_696 D N :=
    fun p j => (((p.1 j).val + m * (p.2 j : ℕ) : ℕ) : ZMod _)
  have zmodDef_48 : ∀ {N : ℕ} (p : convexMeasureDef_696 D m × (D → Fin (N / m))) (j : D),
      (supp_coeff_eq_lem_16 p j).val = (p.1 j).val + m * (p.2 j : ℕ) := by
    intro N p j
    exact ZMod.val_cast_of_lt (hlt (p.1 j) (p.2 j))
  have h_step_hyp_26672 : ∀ {N : ℕ} (p : convexMeasureDef_696 D m × (D → Fin (N / m))) (j : D),
      (((supp_coeff_eq_lem_16 p j).val : ℕ) : ZMod m) = p.1 j := by
    intro N p j
    rw [zmodDef_48]
    push_cast
    rw [ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
  have hinj : ∀ {N : ℕ}, Function.Injective (supp_coeff_eq_lem_16 (N := N)) := by
    intro N p p' h
    have hj : ∀ j, (p.1 j).val + m * (p.2 j : ℕ) = (p'.1 j).val + m * (p'.2 j : ℕ) := by
      intro j
      rw [← zmodDef_48 p j, ← zmodDef_48 p' j, h]
    have hm0 : 0 < m := NeZero.pos m
    have absDef_164 : ∀ j, (p.1 j).val = (p'.1 j).val := by
      intro j
      have h1 := congrArg (· % m) (hj j)
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)] at h1
      exact h1
    have log_height_le_lem_26 : ∀ j, (p.2 j : ℕ) = (p'.2 j : ℕ) := by
      intro j
      have h1 := hj j
      rw [absDef_164 j] at h1
      exact Nat.eq_of_mul_eq_mul_left hm0 (by omega)
    exact Prod.ext (funext fun j => ZMod.val_injective _ (absDef_164 j)) (funext fun j => Fin.ext (log_height_le_lem_26 j))
  have hpos : ∀ {N : ℕ}, m ≤ N → Nonempty (Fin (N / m)) := fun {N} h =>
    ⟨⟨0, Nat.div_pos h (NeZero.pos m)⟩⟩
  have hex : ∀ (A : D → towerBound → Prop), card_abs_prod_le_lem (fun o => ∃ j, A j o) ≤ ∑ j, card_abs_prod_le_lem (A j) := by
    intro A
    have hs : {o | ∃ j, A j o} = ⋃ j ∈ (Finset.univ : Finset D), {o | A j o} := by ext; simp
    show CoreArithmeticInjNs2.real {o | ∃ j, A j o} ≤ ∑ j, CoreArithmeticInjNs2.real {o | A j o}
    rw [hs]
    exact measureReal_biUnion_finset_le _ _
  have h_step_hyp_46074 : ∀ {N : ℕ} [NeZero N] (z : convexMeasureDef_696 D N) (p : convexMeasureDef_696 D m × (D → Fin (N / m))),
      z ≠ supp_coeff_eq_lem_16 p → ∃ j, ((z j).val : ℤ) ≠ ((p.1 j).val : ℤ) + (m : ℤ) * ((p.2 j : ℕ) : ℤ) := by
    intro N _ z p coeff_ne_zero_of_val_lem
    by_contra hc
    push Not at hc
    apply coeff_ne_zero_of_val_lem
    funext j
    have h1 : (z j).val = (supp_coeff_eq_lem_16 p j).val := by
      rw [zmodDef_48]
      exact_mod_cast hc j
    exact ZMod.val_injective _ h1
  have hsum : ∀ (N : ℕ) (r : D → ℝ), (∀ j, r j ≤ (m : ℝ) / N) →
      ∑ j, r j ≤ Fintype.card D * (m : ℝ) / N := by
    intro N r hr
    calc ∑ j, r j ≤ ∑ _j : D, (m : ℝ) / N := Finset.sum_le_sum fun j _ => hr j
      _ = Fintype.card D * (m : ℝ) / N := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]
  let e2 : (((σ × D → ZMod m) × ((k : σ × D) → Fin (core_arithmetic_eq_lem_20068 k / m))) ×
        ((σ × D → ZMod m) × ((k : σ × D) → Fin (h_step_hyp_10752 k / m)))) ≃
      (((σ → convexMeasureDef_696 D m) × ((α : σ) → D → Fin (q α / m))) ×
        ((σ → convexMeasureDef_696 D m) × ((α : σ) → D → Fin (q' α / m)))) :=
    { toFun := fun x => ((fun α j => x.1.1 (α, j), fun α j => x.1.2 (α, j)),
        (fun α j => x.2.1 (α, j), fun α j => x.2.2 (α, j)))
      invFun := fun y => ((fun k => y.1.1 k.1 k.2, fun k => y.1.2 k.1 k.2),
        (fun k => y.2.1 k.1 k.2, fun k => y.2.2 k.1 k.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨fun α => D → Fin (q α / m), fun α => D → Fin (q' α / m), fun α => inferInstance,
    fun α => inferInstance, fun α => ⟨fun _ => (hpos (hm α)).some⟩, fun α => inferInstance,
    fun α => inferInstance, fun α => ⟨fun _ => (hpos (hm' α)).some⟩, fun α => supp_coeff_eq_lem_16, fun α => supp_coeff_eq_lem_16,
    fun o α j => ArtinGaloisNs530 o (α, j), fun o α j => h_step_hyp_7908 o (α, j), fun o α j => CoreArithmeticNs2378 o (α, j),
    fun o α j => h_step_hyp_2336 o (α, j), fun α => hinj, fun α => hinj, fun α e θ j => h_step_hyp_26672 (e, θ) j,
    fun α e θ j => h_step_hyp_26672 (e, θ) j, ?_, fun α => ?_, fun α => ?_⟩
  · convert CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_eq_hyp_1298 e2 using 1
  · refine (measureReal_mono fun o ho => h_step_hyp_46074 _ _ ho).trans ((hex _).trans (hsum _ _ fun j => ?_))
    exact h_step_hyp_11460 (α, j)
  · refine (measureReal_mono fun o ho => h_step_hyp_46074 _ _ ho).trans ((hex _).trans (hsum _ _ fun j => ?_))
    exact h_fin_place_prod_eq_hyp_2 (α, j)

theorem artin_galois_eq_of_prime_zmod_lem_46 (w : CombinatoricsGraphNs232 L) {P : Nat.Primes} (hP : P ∈ w.IsMultiplicativeSpectrumPoint) (n : ℕ) {q : ℕ} (x : convexMeasureDef_696 w.D q)
    (e : convexMeasureDef_696 w.D ((P : ℕ) ^ n)) (hx : ∀ j, (((x j).val : ℕ) : ZMod ((P : ℕ) ^ n)) = e j)
    (τ' : L ≃ₐ[ℚ] L) :
    w.matrix_linear_exists_lem_470 P n (τ' • AnalyticZeroFree.Field.core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) x) =
      euclidMatrixSumDef (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (fun τ'' => (w.prime_zmod_mem_fld P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ''))
        e τ' := by
  have hrd : ∀ a, w.matrix_linear_exists_lem_470 P n a = w.prime_zmod_mem_fld P hP n a := fun a => by rw [CombinatoricsGraphNs232.matrix_linear_exists_lem_470, dite_cond_eq_true (eq_true hP)]; rfl
  rw [hrd]
  simp only [euclidMatrixSumDef, AnalyticZeroFree.Field.core_arithmetic_iff_lem_206, RingHom.comp_apply, MulSemiringAction.toRingHom_apply,
    Finset.smul_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_comm τ' (((x j).val : ℤ)), map_zsmul, zsmul_eq_mul, Int.cast_natCast, hx j]

end ArtinDedekindLSeries.ArtinGaloisNs38
