module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesDepth
public import Proofs.ArtinGalois.ArtinGaloisNs36AbsLe100
public import Proofs.CoreArithmetic.FieldZmodEq952
public import Proofs.ArtinGalois.ArtinGaloisNs1880CardZmodEq
public import Proofs.ArtinGalois.QuantitativeLogSumLePart2
public import Proofs.ArtinGalois.QuantitativeArtinGaloisEqPart13
public import Proofs.ConvexMeasure.ConvexMeasureNs506ConvexMeasureLePart3
public import Proofs.ConvexMeasure.AnalyticZeroFreeFieldConvexMeasureEq

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ArtinGaloisNs36.WittSubspaceNs810
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section h_step_hyp_12024
open PlacedTensorLiouville.MatrixLinearNs1650
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1120 D) {n : ℕ}

theorem zmod_eq_lem_1140 {σ : Type} [Fintype σ] [DecidableEq σ] {a : σ → ℕ → ℝ → ℝ≥0}
    (ha : ∀ α, ConvexMeasureNs1910 n (a α)) {ϱ : ℝ≥0} (h1 : ∀ α, ∀ μ ∈ matrix_linear_eq_lem_80 p, a α 0 μ ≤ ϱ) (u : σ → (ZMod (p ^ n))ˣ)
    {Δ : Type} {Z : towerBound → Δ} (κ : σ → Δ → ZMod (p ^ n)) {E : towerBound → σ → ZMod (p ^ n)} (hE : MatrixLinearNs1134 E)
    (hi : Indep E Z) :
    Cone.ideal_mem_of_mvpoly_poly_lem S n a (fun ω α => (u α : ZMod (p ^ n)) * E ω α + κ α (Z ω)) ⊞₂ ϱ • IsMvpolyPolyIdealEqZeroPred12 W Z =
      Cone.ideal_mem_of_mvpoly_poly_lem S n a E ⊞₂ ϱ • IsMvpolyPolyIdealEqZeroPred12 W Z := by
  classical
  obtain ⟨h_exp_le_hyp_114, hi'⟩ := hi.wittSubspaceDef_454 hE fun _ => Equiv.piCongrRight fun α => Units.mulLeft (u α)
  have key := convex_measure_eq_lem_4232 (Cone.convex_measure_eq_lem_2708 S ha).eqv (Cone.convex_measure_eq_lem_5502 S ha h1) h_exp_le_hyp_114 hi' fun d α => κ α d
  have h_step_hyp_46074 : ∀ α, MatrixLinearNs1134 fun ω => E ω α := fun α =>
    hE.comp (convex_measure_prop_of_surj_lem_8 (Pi.evalAddMonoidHom (fun _ : σ => ZMod (p ^ n)) α) fun y => ⟨fun _ => y, rfl⟩)
  have h_ncard_lt_hyp : Cone.ideal_mem_of_mvpoly_poly_lem S n a (fun ω => (Equiv.piCongrRight fun α => Units.mulLeft (u α)) (E ω)) =
      Cone.ideal_mem_of_mvpoly_poly_lem S n a E :=
    convex_measure_eq_lem_5068 fun α _ => Cone.convex_measure_eq_of_zmod_lem_574 S (ha α) (u α) (h_step_hyp_46074 α)
  rw [h_ncard_lt_hyp] at key
  exact key

end h_step_hyp_12024

theorem zmod_prop_of_prime_card_lem (w : CombinatoricsGraphNs232 L) {P : Nat.Primes} (hP : P ∈ w.IsMultiplicativeSpectrumPoint) (n : ℕ) {ν : Type} [Fintype ν]
    [DecidableEq ν] {q : ν → ℕ} [∀ α, NeZero (q α)] (h_eq_hyp_1520 : ∀ α, (P : ℕ) ^ n ≤ q α)
    {X : ∀ α, towerBound → convexMeasureDef_696 w.D (q α)} (hX : MatrixLinearNs1134 fun o α => X α o) {Δ : Type} [Fintype Δ] {Z : towerBound → Δ}
    (IsConvexMeasureExistsPred82 : Loc Z) (hXZ : Indep (fun o α => X α o) Z) {ε₀ : ℝ}
    (hε₀ : ∀ α, (Fintype.card w.D : ℝ) * ((P : ℕ) ^ n : ℕ) / q α ≤ ε₀) :
    ∃ E : ν × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ n),
      w.IsPrimeZmodPropPred2 P n ε₀ E (fun α => w.artinGaloisDef_1058 1 (X α)) ∧ Indep (fun t i => E i t) Z := by
  classical
  haveI hm0 : NeZero ((P : ℕ) ^ n) := ⟨pow_ne_zero n P.prop.ne_zero⟩
  set m := (P : ℕ) ^ n with hm
  obtain ⟨F, polyPrimeDef_2, h_eq_hyp_1298, h_step_hyp_26658, hpr⟩ := core_arithmetic_exists_lem_980 (σ := ν) (m := m) (fun _ => w.matrix_linear_eq_of_mvpoly_poly_lem 1)
    (q := q) (X := X) hX IsConvexMeasureExistsPred82 hXZ h_eq_hyp_1520
  let e2 : ((α : ν) → convexMeasureDef_696 w.D m × (w.D → Fin (q α / m))) ≃
      (ν → convexMeasureDef_696 w.D m) × ((α : ν) → (w.D → Fin (q α / m))) :=
    { toFun := fun g => (fun u => (g u).1, fun u => (g u).2)
      invFun := fun p u => (p.1 u, p.2 u)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have val_fld_2760 := PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_eq_hyp_1298 e2
  have hF : MatrixLinearNs1134 fun o (u : ν) => F u o :=
    PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (E' := fun o (u : ν) => polyPrimeDef_2 u o) val_fld_2760
  let mvpoly_poly_fld_6 : (L ≃ₐ[ℚ] L) → 𝓞 L →+* ZMod m := fun τ' =>
    (w.prime_zmod_mem_fld P hP n).comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')
  have hb : Function.Bijective (euclidMatrixSumDef (w.matrix_linear_eq_of_mvpoly_poly_lem 1) mvpoly_poly_fld_6) := w.bij_eq_of_prime_lem hP n
  refine ⟨fun i o => euclidMatrixSumDef (w.matrix_linear_eq_of_mvpoly_poly_lem 1) mvpoly_poly_fld_6 (F i.1 o) i.2, ⟨?_, fun α τ' => ?_⟩, ?_⟩
  · convert artin_galois_eq_of_bij_zmod_lem (w.matrix_linear_eq_of_mvpoly_poly_lem 1) mvpoly_poly_fld_6 hb hF
  · have hrd : ∀ a, w.matrix_linear_exists_lem_470 P n a = w.prime_zmod_mem_fld P hP n a := fun a => by rw [CombinatoricsGraphNs232.matrix_linear_exists_lem_470, dif_pos hP]; rfl
    have hg : ∀ a : 𝓞 L, w.matrix_linear_exists_lem_470 P n (τ' • a) = mvpoly_poly_fld_6 τ' a := fun a => by rw [hrd]; rfl
    have key : ∀ o, core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (X α o) =
        core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (F α o) + (m : ℤ) • ∑ j, ((polyPrimeDef_2 α o j : ℕ) : ℤ) • w.matrix_linear_eq_of_mvpoly_poly_lem 1 j →
        euclidMatrixSumDef (w.matrix_linear_eq_of_mvpoly_poly_lem 1) mvpoly_poly_fld_6 (F α o) τ' = w.matrix_linear_exists_lem_470 P n (τ' • w.artinGaloisDef_1058 1 (X α) o) := by
      intro o ho
      rw [hg, CombinatoricsGraphNs232.artinGaloisDef_1058, ho, map_add, map_zsmul, sum_zmod_eq_lem_6]
      simp only [euclidMatrixSumDef, ZMod.natCast_zmod_val, zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
        add_zero]
    calc card_abs_prod_le_lem (fun o => euclidMatrixSumDef (w.matrix_linear_eq_of_mvpoly_poly_lem 1) mvpoly_poly_fld_6 (F α o) τ' ≠ w.matrix_linear_exists_lem_470 P n (τ' • w.artinGaloisDef_1058 1 (X α) o))
        ≤ card_abs_prod_le_lem (fun o => core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (X α o) ≠
            core_arithmetic_iff_lem_206 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (F α o) + (m : ℤ) • ∑ j, ((polyPrimeDef_2 α o j : ℕ) : ℤ) • w.matrix_linear_eq_of_mvpoly_poly_lem 1 j) :=
          measureReal_mono (fun o ho h => ho (key o h))
      _ ≤ (Fintype.card w.D : ℝ) * (m : ℝ) / q α := hpr α
      _ ≤ ε₀ := hε₀ α
  · refine Indep.mono h_step_hyp_26658 (fun ω ω' h => ?_) (PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 Z)
    have hF' : (fun α => F α ω) = fun α => F α ω' := congrArg (fun p => p.2.1) h
    funext i
    simp only [congrFun hF' i.1]

theorem artin_galois_prop_of_prime_zmod_lem_6 (w : CombinatoricsGraphNs232 L) {P : Nat.Primes} (hSp : P ∈ w.IsMultiplicativeSpectrumPoint) (h7 : 7 ≤ (P : ℕ)) (n : ℕ)
    [NeZero ((P : ℕ) ^ n)] {ν : Type} [Fintype ν] [DecidableEq ν] {A : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0}
    (hs : ∀ i, ConvexMeasureNs1910 n (A i)) {ϱ : ℝ≥0} (h1 : ∀ i μ, A i 0 μ ≤ ϱ) {V V' : ν → towerBound → 𝓞 L} {Δ : Type}
    [Fintype Δ] {Z : towerBound → Δ} (IsConvexMeasureExistsPred82 : Loc Z) (ε : ν → 𝓞 L) (hfix : ∀ α (σ : L ≃ₐ[ℚ] L), σ • ε α = ε α)
    (u : ν → (ZMod ((P : ℕ) ^ n))ˣ) (hu : ∀ α, (u α : ZMod ((P : ℕ) ^ n)) = w.matrix_linear_exists_lem_470 P n (ε α))
    (inf_place_fld_8 : ν → Δ → 𝓞 L) {τ₀ τ₁ : ℝ} (E₀ : ν × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ n))
    (h_step_hyp_40588 : w.IsPrimeZmodPropPred2 P n τ₀ E₀ V) (h_step_hyp_30520 : Indep (fun t i => E₀ i t) Z)
    (hV : ∀ α, card_abs_prod_le_lem (fun o => V' α o ≠ ε α * V α o + inf_place_fld_8 α (Z o)) ≤ τ₁) :
    ∃ E : ν × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ n), w.IsPrimeZmodPropPred2 P n (τ₀ + τ₁) E V' ∧
      (core_arithmetic_prop_lem_1546 Finset.univ fun i => w.combinatoricsGraphDef_32.cone_2 P n (A i) (E i)) ⊞₂ ϱ • IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z =
        (core_arithmetic_prop_lem_1546 Finset.univ fun i => w.combinatoricsGraphDef_32.cone_2 P n (A i) (E₀ i)) ⊞₂ ϱ • IsMvpolyPolyIdealEqZeroPred12 (w.A.res P) Z := by
  letI : DecidableEq ν := fun a b => Classical.propDecidable (a = b)
  letI : DecidableEq (L ≃ₐ[ℚ] L) := fun a b => Classical.propDecidable (a = b)
  obtain ⟨h_step_hyp_57612, h_le_hyp_11556⟩ := h_step_hyp_40588
  set κ' : ν × (L ≃ₐ[ℚ] L) → Δ → ZMod ((P : ℕ) ^ n) := fun i c => w.matrix_linear_exists_lem_470 P n (i.2 • inf_place_fld_8 i.1 c) with hκ'
  set U : ν × (L ≃ₐ[ℚ] L) → (ZMod ((P : ℕ) ^ n))ˣ := fun i => u i.1 with hU
  set E : ν × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ n) :=
    fun i o => (U i : ZMod ((P : ℕ) ^ n)) * E₀ i o + κ' i (Z o) with hE
  have hs₁ := Indep.wittSubspaceDef_454 h_step_hyp_57612 h_step_hyp_30520 fun _ => Equiv.piCongrRight fun i => Units.mulLeft (U i)
  have hs₂ := Indep.wittSubspaceDef_454 hs₁.1 hs₁.2 fun c => Equiv.addRight fun i => κ' i c
  have h_step_hyp_32250 : MatrixLinearNs1134 (fun o i => E i o) := hs₂.1
  refine ⟨E, ⟨h_step_hyp_32250, fun α σ => ?_⟩, ?_⟩
  · have hb := PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs506.convex_measure_le_lem_1206 (h_le_hyp_11556 α σ) (hV α) (A := fun o =>
      E (α, σ) o ≠ w.matrix_linear_exists_lem_470 P n (σ • V' α o)) (fun o h₁ h₂ => by
        simp only [not_not, ne_eq] at h₁ h₂ ⊢
        rw [h₂, smul_add, smul_mul', hfix, map_add, w.matrix_eq_lem_990 hSp, ← hu, ← h₁]
        try rfl)
    linarith
  · have key := zmod_eq_lem_1140 (w.sys P h7) hs (fun i μ _ => h1 i μ) U κ' h_step_hyp_57612 h_step_hyp_30520
    have artin_galois_eq_lem_4406 := congrArg (w.core P).convexMeasureDef_4 key
    erw [(w.core P).convex_measure_eq_lem_510, (w.core P).convex_measure_eq_lem_510, (w.core P).convex_measure_eq_zero_lem_566,
      (w.core P).convex_measure_iff_lem_276 IsConvexMeasureExistsPred82] at artin_galois_eq_lem_4406
    simp only [Cone.ideal_mem_of_mvpoly_poly_lem, AnalyticZeroFree.convex_measure_eq_lem_4208] at artin_galois_eq_lem_4406
    simp only [AnalyticZeroFree.CombinatoricsGraphNs232.cone_2, dif_pos h7]
    exact artin_galois_eq_lem_4406

theorem card_le_of_prime_lem_30 (w : CombinatoricsGraphNs232 L) {sc : CoreArithmeticNs3364} {c : ℕ} {B : ℝ} (hc : 1 ≤ c) {m q : ℕ} {a : ConvexMeasureNs884 L}
    (ha : ArtinGaloisNs2378 w sc c B m a) (hq : ConvexMeasureNs1540 w sc m q) {P : Nat.Primes} (hP : P ∈ sc.ω.S) :
    (Fintype.card w.D : ℝ) * ((P : ℕ) ^ m : ℕ) / q ≤ 7 / 8 * sc.τ ∧ (P : ℕ) ^ m ≤ q := by
  obtain ⟨-, -, g, ⟨⟨⟨-, h_mem_hyp_2884⟩, hW⟩, -, -, prop_fld_2202⟩, -, -⟩ := ha
  obtain ⟨-, -, h_step_hyp_55652, h_le_hyp_10894, -⟩ := hW
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_8
  have hdc : (Fintype.card w.D : ℝ) ≤ w.artinGaloisDef_1328 := w.finrank_card_le_lem_22
  have hT := sc.artin_galois_le_lem_1846
  have hτ := sc.core_arithmetic_lt_lem_244
  have hc1 : 1 ≤ w.artinGaloisDef_1328 := core_arithmetic_eq_lem_3242.trans hdc
  have h_closed_hyp_28 : w.artinGaloisDef_1328 ^ 2 ≤ w.artinGaloisDef_1328 ^ 10 := pow_le_pow_right₀ hc1 (by norm_num)
  have h_step_hyp_60864 : 2 * w.artinGaloisDef_1328 ≤ sc.T + 1 := by nlinarith [sq_nonneg (w.artinGaloisDef_1328 - 1)]
  have h_mem_hyp_1064 : sc.T ≤ sc.T ^ c := le_self_pow₀ (by linarith) (by omega)
  have hβ : sc.T ≤ g.β := h_mem_hyp_1064.trans h_step_hyp_55652
  have h_lt_hyp_2036 : 0 < g.β := by linarith
  have h_le_hyp_5008 : 1 ≤ g.β * sc.T := by nlinarith
  have hlo : g.β * sc.T ≤ sc.lo := (le_self_pow₀ h_le_hyp_5008 (by omega)).trans h_le_hyp_10894
  have h_le_hyp_32 : 1 ≤ g.β * sc.τ := by
    have := mul_le_mul_of_nonneg_left h_mem_hyp_2884 h_lt_hyp_2036.le
    rwa [mul_inv_cancel₀ h_lt_hyp_2036.ne'] at this
  obtain ⟨-, h_step_hyp_49020⟩ := sc.computable_exists_lem_38 P hP
  have hP0 : (0 : ℝ) ≤ (P : ℕ) := Nat.cast_nonneg _
  have h_step_hyp_1450 : ((P : ℕ) : ℝ) ^ m ≤ sc.Y ^ m := pow_le_pow_left₀ hP0 h_step_hyp_49020 m
  have h_le_hyp_13416 : 0 ≤ sc.Y ^ m := (pow_nonneg hP0 m).trans h_step_hyp_1450
  have h_le_hyp_11268 : sc.Y ^ m * sc.lo ≤ q := hq.1
  have hP1 : (1 : ℝ) ≤ ((P : ℕ) : ℝ) ^ m := one_le_pow₀ (by exact_mod_cast P.2.one_lt.le)
  have h_eq_hyp_9586 : sc.Y ^ m ≤ sc.Y ^ m * sc.lo := le_mul_of_one_le_right h_le_hyp_13416 (by linarith)
  refine ⟨?_, ?_⟩
  · rw [div_le_iff₀ (by linarith)]
    push_cast
    have s1 : (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ m ≤ (7 / 8 * sc.T) * sc.Y ^ m :=
      calc (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ m ≤ (Fintype.card w.D : ℝ) * sc.Y ^ m :=
            mul_le_mul_of_nonneg_left h_step_hyp_1450 (by linarith)
        _ ≤ (7 / 8 * sc.T) * sc.Y ^ m := mul_le_mul_of_nonneg_right (by linarith) h_le_hyp_13416
    have s2 : (7 / 8 * sc.T) * sc.Y ^ m ≤ (7 / 8 * sc.T) * sc.Y ^ m * (g.β * sc.τ) :=
      le_mul_of_one_le_right (mul_nonneg (by linarith) h_le_hyp_13416) h_le_hyp_32
    have witt_subspace_eq_lem_2272 : 7 / 8 * sc.τ * (sc.Y ^ m * (g.β * sc.T)) ≤ 7 / 8 * sc.τ * (sc.Y ^ m * sc.lo) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlo h_le_hyp_13416) (by linarith)
    have witt_subspace_eq_lem_3180 : 7 / 8 * sc.τ * (sc.Y ^ m * sc.lo) ≤ 7 / 8 * sc.τ * q :=
      mul_le_mul_of_nonneg_left h_le_hyp_11268 (by linarith)
    have e1 : (7 / 8 * sc.T) * sc.Y ^ m * (g.β * sc.τ) = 7 / 8 * sc.τ * (sc.Y ^ m * (g.β * sc.T)) := by ring
    linarith
  · have : (((P : ℕ) ^ m : ℕ) : ℝ) ≤ q := by push_cast; linarith
    exact_mod_cast this

theorem artin_galois_prop_lem_2214 (w : CombinatoricsGraphNs232 L) {sd : CoreArithmeticNs3364} (hc : w.artinGaloisDef_1328 ≤ sd.T) (core_arithmetic_prop_lem_2620 : w.ArtinGaloisNs846 sd.ω) {ν : Type} [Fintype ν]
    [DecidableEq ν] {A : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hs : ∀ i, ConvexMeasureNs1910 sd.n (A i)) {ϱ : ℝ≥0}
    (h_lt_hyp_82 : ϱ ≤ 1) (h1 : ∀ i μ, A i 0 μ ≤ ϱ) {V V' : ν → towerBound → 𝓞 L} {x x' : w.W.M.F}
    (hx' : w.ArtinGaloisNs2986 sd A V' x') (hx : w.ArtinGaloisNs2986 sd A V x) {Δ : Type} [Fintype Δ] {Z : towerBound → Δ}
    (IsConvexMeasureExistsPred82 : Loc Z) (hH : H Z ≤ sd.T ^ 2) (ε : ν → 𝓞 L)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1 ∨ ∃ k : ℕ, 0 < k ∧ (k : ℝ) < sd.lo ∧ ε i = k) (inf_place_fld_8 : ν → Δ → 𝓞 L)
    (hV : ∀ i, card_abs_prod_le_lem (fun o => V' i o ≠ ε i * V i o + inf_place_fld_8 i (Z o)) ≤ sd.τ / 8)
    (hE : ∀ P ∈ sd.ω.S, ∃ E₀ : ν × (L ≃ₐ[ℚ] L) → towerBound → ZMod ((P : ℕ) ^ sd.n),
      w.IsPrimeZmodPropPred2 P sd.n (7 / 8 * sd.τ) E₀ V ∧ Indep (fun t i => E₀ i t) Z) :
    dist (x' ⊞₂ ϱ • IsMvpolyPolyIdealEqZeroPred12 w.W Z) (x ⊞₂ ϱ • IsMvpolyPolyIdealEqZeroPred12 w.W Z) ≤ sd.e * sd.T ^ 2 := by
  letI : DecidableEq ν := fun a b => Classical.propDecidable (a = b)
  letI : DecidableEq (L ≃ₐ[ℚ] L) := fun a b => Classical.propDecidable (a = b)
  have hτ := sd.core_arithmetic_lt_lem_244
  have key := artin_galois_prop_lem_1084 hc core_arithmetic_prop_lem_2620 hx' hx IsConvexMeasureExistsPred82 IsConvexMeasureExistsPred82 hH hH h_lt_hyp_82 h_lt_hyp_82 (η := 0) fun P hP => by
    have hSp : P ∈ w.IsMultiplicativeSpectrumPoint := core_arithmetic_prop_lem_2620 hP
    have h7 : 7 ≤ (P : ℕ) := sd.ω.prop_fld_2172 P hP
    have h_le_hyp_84 : sd.lo ≤ (P : ℝ) := (sd.computable_exists_lem_38 P hP).1
    obtain ⟨E₀, h_step_hyp_40588, h_step_hyp_32182⟩ := hE P hP
    have hunit : ∀ i, ∃ u : (ZMod ((P : ℕ) ^ sd.n))ˣ, (u : ZMod ((P : ℕ) ^ sd.n)) = w.matrix_linear_exists_lem_470 P sd.n (ε i) ∧
        ∀ σ : L ≃ₐ[ℚ] L, σ • ε i = ε i := by
      intro i
      rcases hε i with h | h | ⟨k, core_arithmetic_exists_lem_758, h_step_hyp_47082, h⟩ <;> rw [h]
      · exact ⟨1, (w.matrix_eq_lem_774 hSp _).symm, fun σ => by
          first | simp | exact map_one (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) σ)⟩
      · refine ⟨-1, ?_, fun σ => by simp⟩
        rw [map_neg, w.matrix_eq_lem_774 hSp]
        simp
      · have primeZmodDef_58 : k < (P : ℕ) := by exact_mod_cast h_step_hyp_47082.trans_le h_le_hyp_84
        have hcop : Nat.Coprime k ((P     : ℕ) ^ sd.n) :=
          Nat.Coprime.pow_right _ ((Nat.coprime_comm).1
            ((Nat.Prime.coprime_iff_not_dvd P.2).2 (Nat.not_dvd_of_pos_of_lt core_arithmetic_exists_lem_758 primeZmodDef_58)))
        refine ⟨ZMod.unitOfCoprime k hcop, by rw [ZMod.coe_unitOfCoprime, w.zmod_le_lem_70 hSp], fun σ => ?_⟩
        first
          | (rw [← nsmul_one, smul_comm,  smul_one])
          | exact map_natCast (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) σ) k
    choose u hu hfix using hunit
    obtain ⟨E, h_ideal_hyp_78, hcone⟩ := artin_galois_prop_of_prime_zmod_lem_6 w hSp h7 sd.n hs h1 IsConvexMeasureExistsPred82 ε hfix u hu inf_place_fld_8 E₀ h_step_hyp_40588 h_step_hyp_32182 hV
    refine ⟨E, E₀, ⟨h_ideal_hyp_78.1, fun α σ => (h_ideal_hyp_78.2 α σ).trans (by linarith)⟩,
      ⟨h_step_hyp_40588.1, fun α σ => (h_step_hyp_40588.2 α σ).trans (by linarith)⟩, ?_⟩
    rw [w.artin_galois_eq_lem_9932 hSp IsConvexMeasureExistsPred82]
    exact ((congrArg (fun y => dist y _) hcone).trans (dist_self _)).le
  linarith

end ArtinDedekindLSeries.ArtinGaloisNs36.WittSubspaceNs810
