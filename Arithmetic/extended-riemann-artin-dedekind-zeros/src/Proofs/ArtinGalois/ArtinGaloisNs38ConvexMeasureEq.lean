module

public import Proofs.ArtinGalois.ArtinGaloisNs38DataZmodZmod186
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureShapes
public import Proofs.ArtinGalois.QuantitativeArtinGaloisEqPart15
public import Proofs.ArtinGalois.QuantitativeDrop
public import Proofs.ArtinGalois.QuantitativeArtinGalois706
public import Proofs.ConvexMeasure.AnalyticZeroFreeSplitZmodZmodLt
public import Proofs.ConvexMeasure.AnalyticZeroFreeCoreConvexMeasureEq
public import Proofs.ArtinGalois.ArtinGaloisNs382PrimePrime16

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38

open AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs332

theorem convex_measure_eq_lem_4042 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {E : towerBound → Γ} (hE : MatrixLinearNs1134 E) (e : Γ ≃ Δ) :
    MatrixLinearNs1134 fun o => e (E o) := by
  obtain ⟨⟨I, hI⟩, hp⟩ := hE
  refine ⟨⟨I, fun x y hxy => by simp only [hI hxy]⟩, fun c => ?_⟩
  have h1 : (fun o => e (E o) = c) = fun o => E o = e.symm c := by
    funext o; exact propext (e.eq_symm_apply).symm
  rw [h1, hp, Fintype.card_congr e]

theorem zmod_ne_lem_80 {ι : Type} [Fintype ι] [DecidableEq ι] {q : ι → ℕ} [∀ k, NeZero (q k)]
    {X : (k : ι) → towerBound → ZMod (q k)} (hX : MatrixLinearNs1134 fun o k => X k o) {Δ : Type} {Z : towerBound → Δ} (IsConvexMeasureExistsPred82 : Loc Z)
    (hXZ : Indep (fun o k => X k o) Z) {m : ℕ} [NeZero m] (hm : ∀ k, m ≤ q k) :
    ∃ E : ι → towerBound → ZMod m, MatrixLinearNs1134 (fun o k => E k o) ∧
      Indep (fun o => ((fun k => X k o), (fun k => E k o))) Z ∧
      ∀ k, card_abs_prod_le_lem (fun o => E k o ≠ matrixLinearDef_666 m (core_arithmetic_iff_lem_206 (X k)) o) ≤ (m : ℝ) / q k := by
  obtain ⟨E, Q, h_le_hyp_1350, hind, hpr⟩ := AnalyticZeroFree.zmod_exists_lem_30 hX IsConvexMeasureExistsPred82 hXZ hm
  refine ⟨E, convex_measure_eq_lem_4390 h_le_hyp_1350, hind.mono (fun o o' h => ?_) (fun _ _ h => h),
    fun k => convex_measure_ne_of_zmod_lem_18 (Q := fun o => ((Q k o : ℕ))) (hpr k)⟩
  simp only [Prod.mk.injEq] at h ⊢
  exact ⟨h.1, h.2.1⟩

open Classical in
theorem card_zmod_eq_of_prime_lem_4 (w : CombinatoricsGraphNs232 L) {ν : Type} [Fintype ν] [DecidableEq ν] {P : Nat.Primes} (hP : P ∈ w.IsMultiplicativeSpectrumPoint)
    (n : ℕ) {q : ν → ℕ} [∀ α, NeZero (q α)] (Q : ℕ) (hPQ : (P : ℕ) ^ n ≤ Q) (hQ : ∀ α, Q ≤ q α)
    (X : ∀ α, towerBound → convexMeasureDef_696 w.D (q α)) (hX : MatrixLinearNs1134 fun o α => X α o) {Δ : Type} {Z : towerBound → Δ} (IsConvexMeasureExistsPred82 : Loc Z)
    (hXZ : Indep (fun o α => X α o) Z) :
    ∃ E : ν × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ n),
      w.IsPrimeZmodPropPred2 P n ((Fintype.card w.D : ℝ) * ((P : ℕ) ^ n : ℕ) / Q) E (fun α => w.artinGaloisDef_1058 1 (X α)) ∧
      Indep (fun o => ((fun α => X α o), (fun i => E i o))) Z := by
  haveI hm0 : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero n P.prop.ne_zero⟩
  set m := (P : ℕ) ^ n
  let core_arithmetic_eq_lem_20068 : ν × w.D → ℕ := fun k => q k.1
  haveI : ∀ k, NeZero (core_arithmetic_eq_lem_20068 k) := fun k => inferInstanceAs (NeZero (q k.1))
  let h_cont_hyp_182 : (k : ν × w.D) → towerBound → ZMod (core_arithmetic_eq_lem_20068 k) := fun k o => X k.1 o k.2
  let e : ((α : ν) → convexMeasureDef_696 w.D (q α)) ≃ ((k : ν × w.D) → ZMod (core_arithmetic_eq_lem_20068 k)) :=
    { toFun := fun x k => x k.1 k.2
      invFun := fun y α j => y (α, j)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h_card_eq_hyp_30 : MatrixLinearNs1134 fun o k => h_cont_hyp_182 k o := PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hX e
  have h_step_hyp_22560 : Indep (fun o k => h_cont_hyp_182 k o) Z :=
    hXZ.mono (fun o o' h => by funext k; exact congrFun (congrFun h k.1) k.2) fun _ _ h => h
  obtain ⟨sumDef_212, h_step_hyp_57612, h_lt_hyp_2190, h_eq_hyp_6414⟩ := zmod_ne_lem_80 (q := core_arithmetic_eq_lem_20068) (X := h_cont_hyp_182) h_card_eq_hyp_30 IsConvexMeasureExistsPred82 h_step_hyp_22560 (m := m)
    (fun k => hPQ.trans (hQ k.1))
  let e' : ((k : ν × w.D) → ZMod m) ≃ (ν → convexMeasureDef_696 w.D m) :=
    { toFun := fun y α j => y (α, j)
      invFun := fun x k => x k.1 k.2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let Y : towerBound → ν → convexMeasureDef_696 w.D m := fun o => e' fun k => sumDef_212 k o
  have hY : MatrixLinearNs1134 Y := PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_step_hyp_57612 e'
  let mvpoly_poly_fld_6 : (L ≃ₐ[ℚ] L) → 𝓞 L →+* ZMod m := fun τ' =>
    (w.prime_zmod_mem_fld P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')
  have hb : Function.Bijective (euclidMatrixSumDef (w.matrix_linear_eq_of_mvpoly_poly_lem 1) mvpoly_poly_fld_6) := w.bij_eq_of_prime_lem hP n
  refine ⟨fun i o => euclidMatrixSumDef (w.matrix_linear_eq_of_mvpoly_poly_lem 1) mvpoly_poly_fld_6 (Y o i.1) i.2, ⟨?_, fun α τ' => ?_⟩, ?_⟩
  · convert artin_galois_eq_of_bij_zmod_lem (w.matrix_linear_eq_of_mvpoly_poly_lem 1) mvpoly_poly_fld_6 hb hY
  · have hrd : ∀ a, w.matrix_linear_exists_lem_470 P n a = w.prime_zmod_mem_fld P hP n a := fun a => by rw [CombinatoricsGraphNs232.matrix_linear_exists_lem_470, dif_pos hP]; rfl
    have hsub : ∀ o, euclidMatrixSumDef (w.matrix_linear_eq_of_mvpoly_poly_lem 1) mvpoly_poly_fld_6 (Y o α) τ' ≠ w.matrix_linear_exists_lem_470 P n (τ' • w.artinGaloisDef_1058 1 (X α) o) →
        ∃ j : w.D, sumDef_212 (α, j) o ≠ matrixLinearDef_666 m (PlacedTensorLiouville.MatrixLinearNs370.core_arithmetic_iff_lem_206 (h_cont_hyp_182 (α, j))) o := by
      intro o ho
      by_contra hc
      push_neg at hc
      apply ho
      have h_step_hyp_23804 : Y o α = fun j => ((((X α o j).val : ℕ) : ℤ) : ZMod m) := by
        funext j
        exact hc j
      rw [h_step_hyp_23804, hrd]
      simp only [euclidMatrixSumDef, mvpoly_poly_fld_6, CombinatoricsGraphNs232.artinGaloisDef_1058, AnalyticZeroFree.Field.core_arithmetic_iff_lem_206, RingHom.comp_apply, MulSemiringAction.toRingHom_apply,
        Finset.smul_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_comm τ' (((X α o j).val : ℤ)), map_zsmul, zsmul_eq_mul]
    calc card_abs_prod_le_lem (fun o => euclidMatrixSumDef (w.matrix_linear_eq_of_mvpoly_poly_lem 1) mvpoly_poly_fld_6 (Y o α) τ' ≠ w.matrix_linear_exists_lem_470 P n (τ' • w.artinGaloisDef_1058 1 (X α) o))
        ≤ card_abs_prod_le_lem (fun o => ∃ j : w.D, sumDef_212 (α, j) o ≠ matrixLinearDef_666 m (PlacedTensorLiouville.MatrixLinearNs370.core_arithmetic_iff_lem_206 (h_cont_hyp_182 (α, j))) o) :=
          measureReal_mono (fun o ho => hsub o ho)
      _ ≤ ∑ j : w.D, card_abs_prod_le_lem (fun o => sumDef_212 (α, j) o ≠ matrixLinearDef_666 m (PlacedTensorLiouville.MatrixLinearNs370.core_arithmetic_iff_lem_206 (h_cont_hyp_182 (α, j))) o) :=
          ArtinGaloisNs1030.sum_exists_lem_184 _
      _ ≤ ∑ _j : w.D, ((m : ℕ) : ℝ) / Q := by
          refine Finset.sum_le_sum fun j _ => (h_eq_hyp_6414 (α, j)).trans ?_
          have h_ne_zero_hyp_604 : (0 : ℝ) < Q := by
            have : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
            exact_mod_cast this.trans_le hPQ
          exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) h_ne_zero_hyp_604 (by exact_mod_cast hQ α)
      _ = (Fintype.card w.D : ℝ) * ((P : ℕ) ^ n : ℕ) / Q := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc]
  · refine h_lt_hyp_2190.mono (fun o o' h => ?_) fun _ _ h => h
    simp only [Prod.mk.injEq] at h ⊢
    refine ⟨funext fun α => funext fun j => congrFun h.1 (α, j), funext fun i => ?_⟩
    show euclidMatrixSumDef (w.matrix_linear_eq_of_mvpoly_poly_lem 1) mvpoly_poly_fld_6 (e' (fun k => sumDef_212 k o) i.1) i.2 = euclidMatrixSumDef (w.matrix_linear_eq_of_mvpoly_poly_lem 1) mvpoly_poly_fld_6 (e' (fun k => sumDef_212 k o') i.1) i.2
    rw [h.2]

theorem artin_galois_eq_of_prime_lem_56 {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {S : ℝ} {n : ℕ} {ι κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {a : Nat.Primes → ι → ℕ → ℝ → ℝ≥0} {V : ι → towerBound → 𝓞 L}
    (h : w.ArtinGaloisNs2378 ω S n a V) (eq : ι ≃ κ) : w.ArtinGaloisNs2378 ω S n (fun P => a P ∘ eq.symm) (V ∘ eq.symm) := by
  obtain ⟨hl, hc, hP⟩ := h
  refine ⟨fun k => hl _, ?_, fun P hP' => ?_⟩
  · rw [← Fintype.card_congr eq]; exact hc
  · obtain ⟨h1, h2, h3, E, hE⟩ := hP P hP'
    exact ⟨fun k => h1 _, fun k m μ => h2 _ m μ, h3, fun k => E (eq.symm k),
      MatrixLinearNs1134.tensor_liouville_eq_of_matrix_lem hE.1 eq.symm.injective, fun k => hE.2 _⟩

theorem artin_galois_le_lem_3664 {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {S : ℝ} (hS : 1 ≤ S) {n : ℕ} {ι : Type} [Fintype ι]
    [DecidableEq ι] {q : ι → ℕ} (hq : w.ArtinGaloisNs1154 ω S n q) : ∀ γ, ∀ P ∈ ω.S, (P : ℕ) ^ n ≤ q γ := fun γ P hP => by
  have hf := (hq γ).2 P hP
  have hP0 : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.2 P.2.pos
  have h_mem_hyp_3346 := pow_pos hP0 n
  have h_le_hyp_11598 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ hS
  have h4 : ((P : ℕ) : ℝ) ^ n ≤ 4 * ((P : ℕ) : ℝ) ^ n * S ^ 20 := by nlinarith
  have h5 : (((P : ℕ) ^ n : ℕ) : ℝ) ≤ ((q γ : ℕ) : ℝ) := by push_cast; exact h4.trans hf
  exact_mod_cast h5

end ArtinGaloisNs332

open Classical in
theorem ArtinGaloisNs3200.swap {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {S : ℝ} {n : ℕ} {σ σ' : Type} [Fintype σ] [DecidableEq σ]
    [Fintype σ'] [DecidableEq σ'] {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    {a' : Nat.Primes → σ' × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {q : σ → ℕ} {q' : σ' → ℕ} [∀ α, NeZero (q α)]
    [∀ α, NeZero (q' α)] {B e : ℝ}
    (hs : ConvexMeasureShapesNs ω S n fun P (i : (σ ⊕ σ') × (L ≃ₐ[ℚ] L)) =>
      Sum.elim (fun α => a P (α, i.2)) (fun α => a' P (α, i.2)) i.1)
    (h : ArtinGaloisNs3200 w ω S n (fun P i => Sum.elim (fun α => a P (α, i.2)) (fun α => a' P (α, i.2)) i.1)
      (Sum.elim q q') B e) :
    ArtinGaloisNs3200 w ω S n (fun P i => Sum.elim (fun α => a' P (α, i.2)) (fun α => a P (α, i.2)) i.1)
      (Sum.elim q' q) B e := by
  intro X hX
  let _ : DecidableEq (σ ⊕ σ') := fun a b => Classical.propDecidable (a = b)
  let _ : DecidableEq (σ' ⊕ σ) := fun a b => Classical.propDecidable (a = b)
  let matrix_linear_eq_lem_2540 : ((γ : σ' ⊕ σ) → convexMeasureDef_696 w.D (Sum.elim q' q γ)) ≃ ((γ : σ ⊕ σ') → convexMeasureDef_696 w.D (Sum.elim q q' γ)) :=
    { toFun := fun c γ => match γ with
        | .inl α => c (.inr α)
        | .inr α => c (.inl α)
      invFun := fun c γ => match γ with
        | .inl α => c (.inr α)
        | .inr α => c (.inl α)
      left_inv := fun c => by funext γ; cases γ <;> rfl
      right_inv := fun c => by funext γ; cases γ <;> rfl }
  let Y : (γ : σ ⊕ σ') → towerBound → convexMeasureDef_696 w.D (Sum.elim q q' γ) := fun γ o => matrix_linear_eq_lem_2540 (fun δ => X δ o) γ
  have hY : MatrixLinearNs1134 fun o γ => Y γ o := ArtinGaloisNs332.convex_measure_eq_lem_4042 hX matrix_linear_eq_lem_2540
  let eq : (σ ⊕ σ') × (L ≃ₐ[ℚ] L) ≃ (σ' ⊕ σ) × (L ≃ₐ[ℚ] L) :=
    Equiv.prodCongr (Equiv.sumComm σ σ') (Equiv.refl _)
  have h1 := CombinatoricsGraphNs232.ConvexMeasureNs1088.tensor_liouville_eq_of_matrix_lem hs (h Y hY) eq
  have e1 : (fun P (i : (σ' ⊕ σ) × (L ≃ₐ[ℚ] L)) =>
      Sum.elim (fun α => a' P (α, i.2)) (fun α => a P (α, i.2)) i.1) =
      fun P => (fun (i : (σ ⊕ σ') × (L ≃ₐ[ℚ] L)) =>
        Sum.elim (fun α => a P (α, i.2)) (fun α => a' P (α, i.2)) i.1) ∘ eq.symm := by
    funext P i; rcases i with ⟨γ | γ, τ⟩ <;> rfl
  have e2 : zmodZmodDef_186 w X = zmodZmodDef_186 w Y ∘ eq.symm := by
    funext i; rcases i with ⟨γ | γ, τ⟩ <;> rfl
  rw [e1, e2]; exact h1

open Classical in
theorem ArtinGaloisNs3200.drop {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {S G : ℝ} (hreg : w.ConvexMeasureNs2052 ω S G) {n : ℕ} {σ σ' : Type}
    [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    {a' : Nat.Primes → σ' × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (hs : ConvexMeasureShapesNs ω S n fun P (i : (σ ⊕ σ') × (L ≃ₐ[ℚ] L)) =>
      Sum.elim (fun α => a P (α, i.2)) (fun α => a' P (α, i.2)) i.1)
    {q : σ → ℕ} {q' : σ' → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] (hq : w.ArtinGaloisNs1154 ω S n (Sum.elim q q'))
    (h_eq_hyp_6070 : ∀ γ, ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ Sum.elim q q' γ)
    {B e : ℝ} (hB : B ≤ 4 * G) (he : e ≤ 3)
    (h : ArtinGaloisNs3200 w ω S n (fun P i => Sum.elim (fun α => a P (α, i.2)) (fun α => a' P (α, i.2)) i.1)
      (Sum.elim q q') B e) :
    ArtinGaloisNs3200 w ω S n a q (B + S ^ 30) (e + 1 / S) := by
  intro X hX
  let _ : DecidableEq σ := fun a b => Classical.propDecidable (a = b)
  let _ : DecidableEq σ' := fun a b => Classical.propDecidable (a = b)
  let _ : DecidableEq (σ ⊕ σ') := fun a b => Classical.propDecidable (a = b)
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS1 : (1 : ℝ) ≤ S := by linarith
  obtain ⟨Y, hY, hYX⟩ := sum_eq_zero_of_submodule_card_lem ((α : σ') → convexMeasureDef_696 w.D (q' α)) hX.1
  let Y' : (α : σ') → towerBound → convexMeasureDef_696 w.D (q' α) := fun α o => Y o α
  let h_witt_hyp : (γ : σ ⊕ σ') → towerBound → convexMeasureDef_696 w.D (Sum.elim q q' γ) := fun γ =>
    Sum.rec (motive := fun γ => towerBound → convexMeasureDef_696 w.D (Sum.elim q q' γ)) (fun α => X α) (fun α => Y' α) γ
  have hX2 : MatrixLinearNs1134 fun o α => X α o := by convert hX
  have hU : MatrixLinearNs1134 fun o γ => h_witt_hyp γ o := by
    have := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 (convex_measure_iff_lem_102.2 ⟨hX2, hY, hYX.symm⟩)
      (Equiv.sumPiEquivProdPi fun γ => convexMeasureDef_696 w.D (Sum.elim q q' γ)).symm
    convert this using 1
    funext o γ
    cases γ <;> rfl
  have h_eq_hyp_1520 : ∀ γ, ∀ P ∈ ω.S, (P : ℕ) ^ n ≤ Sum.elim q q' γ := ArtinGaloisNs332.artin_galois_le_lem_3664 hS1 hq
  have h_card_lt_hyp_8 : (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) ≤ S := by
    have h0 := hs.2.1
    rw [Fintype.card_prod, Fintype.card_sum] at h0
    rw [Fintype.card_prod]
    push_cast at h0 ⊢
    nlinarith [(Nat.cast_nonneg (Fintype.card σ') : (0 : ℝ) ≤ _),
      (Nat.cast_nonneg (Fintype.card (L ≃ₐ[ℚ] L)) : (0 : ℝ) ≤ _)]
  have h_step_hyp_20624 : ConvexMeasureShapesNs ω S n a :=
    ⟨fun P hP => ⟨fun i => (hs.1 P hP).1 (Sum.inl i.1, i.2), fun i m μ => (hs.1 P hP).2 (Sum.inl i.1, i.2) m μ⟩,
      h_card_lt_hyp_8, hs.2.2⟩
  let eq : (σ ⊕ σ') × (L ≃ₐ[ℚ] L) ≃ (σ × (L ≃ₐ[ℚ] L)) ⊕ (σ' × (L ≃ₐ[ℚ] L)) :=
    Equiv.sumProdDistrib σ σ' (L ≃ₐ[ℚ] L)
  have e1 : (fun P => Sum.elim (a P) (a' P)) = fun P => (fun (i : (σ ⊕ σ') × (L ≃ₐ[ℚ] L)) =>
      Sum.elim (fun α => a P (α, i.2)) (fun α => a' P (α, i.2)) i.1) ∘ eq.symm := by
    funext P i; rcases i with ⟨α, τ⟩ | ⟨α, τ⟩ <;> rfl
  have e2 : Sum.elim (zmodZmodDef_186 w X) (zmodZmodDef_186 w Y') = zmodZmodDef_186 w h_witt_hyp ∘ eq.symm := by
    funext i; rcases i with ⟨α, τ⟩ | ⟨α, τ⟩ <;> rfl
  have matrix_eq_zero_lem_168 : w.ConvexMeasureNs1088 ω S n (fun P => Sum.elim (a P) (a' P)) (Sum.elim (zmodZmodDef_186 w X) (zmodZmodDef_186 w Y')) B e := by
    rw [e1, e2]; exact CombinatoricsGraphNs232.ConvexMeasureNs1088.tensor_liouville_eq_of_matrix_lem hs (h h_witt_hyp (by convert hU)) eq
  have htJ : w.ArtinGaloisNs2378 ω S n (fun P => Sum.elim (a P) (a' P)) (Sum.elim (zmodZmodDef_186 w X) (zmodZmodDef_186 w Y')) := by
    rw [e1, e2]
    exact ArtinGaloisNs332.artin_galois_eq_of_prime_lem_56 (ArtinGaloisNs382.artin_galois_prop_of_prime_card_lem_12 hS1 hreg.2.1 hs h_eq_hyp_1520 h_eq_hyp_6070 (by convert hU)) eq
  have htA : w.ArtinGaloisNs2378 ω S n a (zmodZmodDef_186 w X) :=
    ArtinGaloisNs382.artin_galois_prop_of_prime_card_lem_12 hS1 hreg.2.1 h_step_hyp_20624 (fun α => h_eq_hyp_1520 (Sum.inl α)) (fun α => h_eq_hyp_6070 (Sum.inl α)) hX
  refine CombinatoricsGraphNs232.ConvexMeasureNs1088.drop hreg htJ htA ?_ hB he matrix_eq_zero_lem_168
  intro P hP
  have hSp : P ∈ w.IsMultiplicativeSpectrumPoint := hreg.2.1 (Finset.mem_coe.2 hP)
  set Q : ℕ := max ((P : ℕ) ^ n) ⌈(Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20⌉₊ with h_step_hyp_55996
  have hPQ : (P : ℕ) ^ n ≤ Q := le_max_left _ _
  have hQ : ∀ γ, Q ≤ Sum.elim q q' γ := fun γ => max_le (h_eq_hyp_1520 γ P hP) (Nat.ceil_le.2 (h_eq_hyp_6070 γ P hP))
  have h_ne_zero_hyp_604 : (0 : ℝ) < Q := by
    have : 0 < (P : ℕ) ^ n := pow_pos P.2.pos n
    exact_mod_cast lt_of_lt_of_le this hPQ
  have hceil : ⌈(Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20⌉₊ ≤ Q := le_max_right _ _
  have h_le_hyp_2238 : (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ Q :=
    (Nat.le_ceil _).trans (by exact_mod_cast hceil)
  have h_sum_hyp_8 : (Fintype.card w.D : ℝ) * (((P : ℕ) ^ n : ℕ) : ℝ) / Q ≤ tau_2 S := by
    rw [div_le_iff₀ h_ne_zero_hyp_604, AnalyticZeroFree.tau_2, inv_pow]
    have h_le_hyp_4048 : (0 : ℝ) < S ^ 20 := by positivity
    push_cast
    calc (Fintype.card w.D : ℝ) * ((P : ℝ) ^ n)
        = (S ^ 20)⁻¹ * ((Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20) := by field_simp
      _ ≤ (S ^ 20)⁻¹ * Q := mul_le_mul_of_nonneg_left h_le_hyp_2238 (inv_nonneg.2 h_le_hyp_4048.le)
  obtain ⟨E, hE, hiX⟩ := ArtinGaloisNs332.card_zmod_eq_of_prime_lem_4 w hSp n Q hPQ (fun α => hQ (Sum.inl α)) X hX2 hY.1
    hYX.symm
  obtain ⟨E', h_exp_le_hyp_114, h_eq_hyp_6170⟩ := ArtinGaloisNs332.card_zmod_eq_of_prime_lem_4 w hSp n Q hPQ (fun α => hQ (Sum.inr α)) Y' hY hiX.1
    (hiX.symm.mono (fun o o' h => by funext α; exact congrFun h α) fun _ _ h => h)
  have h_step_hyp_45422 : Indep (fun o i => E i o) (fun o i => E' i o) :=
    h_eq_hyp_6170.symm.mono (fun o o' h => congrArg Prod.snd h) fun o o' h => congrArg Prod.snd h
  refine ⟨E, E', ⟨convex_measure_eq_of_zmod_lem_472 hE.1 h_exp_le_hyp_114.1 h_step_hyp_45422, ?_⟩, ?_⟩
  · rintro (⟨α, τ⟩ | ⟨α, τ⟩)
    · exact (hE.2 α τ).trans h_sum_hyp_8
    · exact (h_exp_le_hyp_114.2 α τ).trans h_sum_hyp_8
  · refine h_eq_hyp_6170.mono (fun o o' h => congrArg Prod.snd h) fun o o' h => ?_
    replace h := Prod.ext_iff.1 h
    show (fun i => zmodZmodDef_186 w X i o, fun i => E i o) = (fun i => zmodZmodDef_186 w X i o', fun i => E i o')
    rw [Prod.mk.injEq]
    refine ⟨funext fun i => ?_, h.2⟩
    have hx : X i.1 o = X i.1 o' := congrFun h.1 i.1
    show i.2 • core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (X i.1 o) = i.2 • core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (X i.1 o')
    rw [hx]

end ArtinDedekindLSeries.ArtinGaloisNs38
