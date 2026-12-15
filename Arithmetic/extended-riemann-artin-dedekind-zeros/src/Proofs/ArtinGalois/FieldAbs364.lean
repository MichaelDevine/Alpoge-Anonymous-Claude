module

public import Proofs.ArtinGalois.ArtinGaloisNs66ArtinGaloisNs3010
public import Proofs.CombinatoricsGraph.FieldSumExists184

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

namespace CoreArithmeticNs3528
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : CoreArithmeticNs3528 b c)

private def absDef_364 (t : 𝓞 L) (y : ∀ k : ℕ, convexMeasureDef_696 D (G.CoreArithmeticNs3984 k)) : ℕ → 𝓞 L
  | 0 => t
  | j + 1 => core_arithmetic_iff_lem_206 b (zmodDef_370 b (G.CoreArithmeticNs3984 (G.n - (j + 1)))
      (core_arithmetic_iff_lem_206 b (y (G.n - (j + 1))) + G.π (G.n - (j + 1)) * absDef_364 t y j))

private theorem convex_measure_eq_lem_3422 (top : towerBound → 𝓞 L) (ω : towerBound) (j : ℕ) :
    G.absDef_412 top j ω = G.absDef_364 (top ω) (fun k => G.X k ω) j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [absDef_412, absDef_364, ih]

private theorem convex_measure_eq_lem_816 (t : 𝓞 L) {y y' : ∀ k : ℕ, convexMeasureDef_696 D (G.CoreArithmeticNs3984 k)} {j : ℕ} (hj : j ≤ G.n)
    (h : ∀ m, G.n - j ≤ m → m < G.n → y m = y' m) : G.absDef_364 t y j = G.absDef_364 t y' j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h' : ∀ m, G.n - j ≤ m → m < G.n → y m = y' m := fun m h1 h2 => h m (by omega) h2
    simp only [absDef_364, ih (by omega) h', h (G.n - (j + 1)) le_rfl (by omega)]

private theorem convex_measure_eq_lem_1540 (t : 𝓞 L) (y : ∀ k : ℕ, convexMeasureDef_696 D (G.CoreArithmeticNs3984 k)) {k : ℕ} (hk : k < G.n) :
    G.absDef_364 t y (G.n - k) =
      core_arithmetic_iff_lem_206 b (zmodDef_370 b (G.CoreArithmeticNs3984 k) (core_arithmetic_iff_lem_206 b (y k) + G.π k * G.absDef_364 t y (G.n - (k + 1)))) := by
  obtain ⟨j, hj⟩ : ∃ j, G.n - k = j + 1 := ⟨G.n - k - 1, by omega⟩
  have hk' : k = G.n - (j + 1) := by omega
  have hj' : G.n - (k + 1) = j := by omega
  rw [hj, hj']
  subst hk'
  rfl

private theorem convex_measure_eq_lem_7634 (t : 𝓞 L) (y : ∀ k : ℕ, convexMeasureDef_696 D (G.CoreArithmeticNs3984 k)) {k : ℕ} (hk : k < G.n) :
    zmodDef_370 b (G.CoreArithmeticNs3984 k) (G.absDef_364 t y (G.n - k)) =
      y k + zmodDef_370 b (G.CoreArithmeticNs3984 k) (G.π k * G.absDef_364 t y (G.n - (k + 1))) := by
  rw [G.convex_measure_eq_lem_1540 t y hk, zmod_eq_lem_198, combinatorics_graph_eq_lem_3650, zmod_eq_lem_198]

private abbrev ConvexMeasureStruct128 : Type :=
  ((k : Fin G.n) → convexMeasureDef_696 D ((G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - k - 1)) * G.B₀)) × convexMeasureDef_696 D G.B₀ ×
    convexMeasureDef_696 D ((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R') ×
      (Fin G.N → convexMeasureDef_696 D ((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R') × convexMeasureDef_696 D G.B₀)

private def IsConvexMeasureEqPred78 (ω : towerBound) : G.ConvexMeasureStruct128 :=
  ((fun k : Fin G.n => G.X k ω), G.Z ω, G.R ω, fun j : Fin G.N => (G.CoreArithmeticNs286 j ω, G.MatrixLinearNs332 j ω))

private def convexMeasureDef_284 (x : (k : Fin G.n) → convexMeasureDef_696 D ((G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - k - 1)) * G.B₀)) :
    ∀ k : ℕ, convexMeasureDef_696 D (G.CoreArithmeticNs3984 k) :=
  fun k => if h : k < G.n then x ⟨k, h⟩ else 0

private def injDef_58 (t : G.ConvexMeasureStruct128) : G.ConvexMeasureStruct128 :=
  ((fun k : Fin G.n => zmodDef_370 b (G.CoreArithmeticNs3984 k) (G.absDef_364 0 (G.convexMeasureDef_284 t.1) (G.n - k))), t.2.1, t.2.2.1, t.2.2.2)

private theorem inj_eq_lem_548 : Function.Injective G.injDef_58 := by
  rintro ⟨x, z, r, w⟩ ⟨x', z', r', w'⟩ h
  simp only [injDef_58, Prod.mk.injEq] at h
  obtain ⟨hx, rfl, rfl, rfl⟩ := h
  have key : ∀ k : Fin G.n,
      G.absDef_364 0 (G.convexMeasureDef_284 x) (G.n - k) = G.absDef_364 0 (G.convexMeasureDef_284 x') (G.n - k) := by
    intro k
    have e := congrFun hx k
    simp only [G.convex_measure_eq_lem_1540 0 _ k.2, zmod_eq_lem_198] at e ⊢
    rw [e]
  have artin_galois_eq_lem_4406 : ∀ k : Fin G.n,
      G.absDef_364 0 (G.convexMeasureDef_284 x) (G.n - (k + 1)) = G.absDef_364 0 (G.convexMeasureDef_284 x') (G.n - (k + 1)) := by
    intro k
    by_cases hk : (k : ℕ) + 1 < G.n
    · exact key ⟨k + 1, hk⟩
    · have h0 : G.n - (k + 1) = 0 := by omega
      rw [h0]
      rfl
  refine Prod.ext ?_ rfl
  funext k
  have e := congrFun hx k
  rw [G.convex_measure_eq_lem_7634 0 (G.convexMeasureDef_284 x) k.2, G.convex_measure_eq_lem_7634 0 (G.convexMeasureDef_284 x') k.2, artin_galois_eq_lem_4406 k] at e
  have e' := add_right_cancel e
  simpa [convexMeasureDef_284, k.2] using e'

private theorem convex_measure_eq_lem_6862 (T : towerBound → 𝓞 L) {i : ℕ} (hi : i < G.n) (ω : towerBound) :
    G.small T i ω = core_arithmetic_iff_lem_206 b (zmodDef_370 b (G.CoreArithmeticNs3984 i) (core_arithmetic_iff_lem_206 b (G.X i ω) + G.π i * G.small T (i + 1) ω)) := by
  simp only [small, G.convex_measure_eq_lem_3422]
  exact G.convex_measure_eq_lem_1540 (T ω) (fun k => G.X k ω) hi

private theorem convex_measure_le_lem_3108 (T : towerBound → 𝓞 L) (ω : towerBound) : G.small T G.n ω = T ω := by
  show G.absDef_412 T (G.n - G.n) ω = T ω
  rw [Nat.sub_self]
  rfl

private theorem convex_measure_le_lem_718 (T : towerBound → 𝓞 L) (ω : towerBound) : ∀ d k, G.n - k = d → k ≤ G.n →
    (∀ i, k ≤ i → i < G.n →
      G.small (fun _ => 0) i ω = core_arithmetic_iff_lem_206 b (G.X i ω) + G.π i * G.small (fun _ => 0) (i + 1) ω ∧
      G.small T i ω =
        core_arithmetic_iff_lem_206 b (G.X i ω) + G.π i * G.small T (i + 1) ω) →
    G.small (fun _ => 0) k ω + G.prodDef_2 k * T ω = G.small T k ω := by
  intro d
  induction d with
  | zero =>
    intro k hd hk _
    have matrix_linear_eq_lem_14132 : k = G.n := by omega
    subst matrix_linear_eq_lem_14132
    rw [G.convex_measure_le_lem_3108, G.convex_measure_le_lem_3108]
    simp [prodDef_2]
  | succ d ih =>
    intro k hd hk hno
    have matrix_linear_eq_lem_14132 : k < G.n := by omega
    have h1 := ih (k + 1) (by omega) (by omega) (fun i hi1 norm_le_lem_352 => hno i (by omega) norm_le_lem_352)
    obtain ⟨hw0, h_step_hyp_28538⟩ := hno k le_rfl matrix_linear_eq_lem_14132
    have hPi : G.prodDef_2 k = G.π k * G.prodDef_2 (k + 1) := Finset.prod_eq_prod_Ico_succ_bot matrix_linear_eq_lem_14132 _
    rw [hw0, h_step_hyp_28538, ← h1, hPi]
    ring

private theorem sum_exists_lem_302 {A B : towerBound → Prop} (h : ∀ ω, A ω → B ω) : card_abs_prod_le_lem A ≤ card_abs_prod_le_lem B := by
  unfold card_abs_prod_le_lem
  exact MeasureTheory.measureReal_mono (fun ω hω => h ω hω)

private theorem sum_exists_lem_168 (s : Finset ℕ) (A : ℕ → towerBound → Prop) :
    card_abs_prod_le_lem (fun ω => ∃ i ∈ s, A i ω) ≤ ∑ i ∈ s, card_abs_prod_le_lem (A i) := by
  unfold card_abs_prod_le_lem
  have e : {ω | ∃ i ∈ s, A i ω} = ⋃ i ∈ s, {ω | A i ω} := by
    ext ω
    simp
  rw [e]
  exact MeasureTheory.measureReal_biUnion_finset_le s _

private theorem abs_le_lem_1336 (A B : towerBound → Prop) : card_abs_prod_le_lem (fun ω => A ω ∨ B ω) ≤ card_abs_prod_le_lem A + card_abs_prod_le_lem B := by
  unfold card_abs_prod_le_lem
  have e : {ω | A ω ∨ B ω} = {ω | A ω} ∪ {ω | B ω} := by
    ext ω
    simp
  rw [e]
  exact MeasureTheory.measureReal_union_le _ _

private theorem convex_measure_ne_lem_52 (T : towerBound → 𝓞 L)
    (hT : ∀ ω ω', G.R ω = G.R ω' → (∀ j < G.N, G.CoreArithmeticNs286 j ω = G.CoreArithmeticNs286 j ω') → T ω = T ω')
    (h_le_hyp_12414 : ∀ ω, coreArithmeticDef_548 b (T ω) < G.PolynomialRingsNs134) {i : ℕ} (hi : i < G.n) :
    card_abs_prod_le_lem (fun ω => G.small T i ω ≠ core_arithmetic_iff_lem_206 b (G.X i ω) + G.π i * G.small T (i + 1) ω) ≤ 1 / (G.u : ℝ) := by
  classical
  let e := ((Equiv.piSplitAt (⟨i, hi⟩ : Fin G.n)
      (fun k : Fin G.n => convexMeasureDef_696 D ((G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - k - 1)) * G.B₀))).prodCongr
      (Equiv.refl (convexMeasureDef_696 D G.B₀ × convexMeasureDef_696 D ((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R') ×
        (Fin G.N → convexMeasureDef_696 D ((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R') × convexMeasureDef_696 D G.B₀)))).trans
      (Equiv.prodAssoc _ _ _)
  have h_mem_hyp_2146 : MatrixLinearNs1134 fun ω => e (G.IsConvexMeasureEqPred78 ω) := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 G.deriv_norm_eventually_lem e
  obtain ⟨h_step_hyp_38152, -, hind⟩ :=
    (convex_measure_iff_lem_102 (E := fun ω => (e (G.IsConvexMeasureEqPred78 ω)).1) (E' := fun ω => (e (G.IsConvexMeasureEqPred78 ω)).2)).mp h_mem_hyp_2146
  have hF : IsConvexMeasureEqPred184 (fun ω => G.π i * G.small T (i + 1) ω) (fun ω => (e (G.IsConvexMeasureEqPred78 ω)).2) := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun p => p.2.2.1) h
    have hR : G.R ω = G.R ω' := h2
    have h3 := congrArg (fun p => p.2.2.2) h
    have hC : ∀ j < G.N, G.CoreArithmeticNs286 j ω = G.CoreArithmeticNs286 j ω' := fun j hj => congrArg Prod.fst (congrFun h3 ⟨j, hj⟩)
    show G.π i * G.small T (i + 1) ω = G.π i * G.small T (i + 1) ω'
    congr 1
    simp only [small, G.convex_measure_eq_lem_3422]
    rw [hT ω ω' hR hC]
    apply G.convex_measure_eq_lem_816 _ (by omega)
    intro m hm1 matrix_linear_eq_zero_lem_508
    exact congrFun h1 ⟨⟨m, matrix_linear_eq_zero_lem_508⟩, by
      intro hc
      have := congrArg Fin.val hc
      simp at this
      omega⟩
  have h_step_hyp_51984 : MatrixLinearNs1134 (G.X i) := h_step_hyp_38152
  have h_step_hyp_26658 : Indep (G.X i) (fun ω => G.π i * G.small T (i + 1) ω) := hind.mono (fun _ _ h => h) hF
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : (fun ω => G.small T i ω ≠ core_arithmetic_iff_lem_206 b (G.X i ω) + G.π i * G.small T (i + 1) ω) =
      fun ω => core_arithmetic_iff_lem_206 b (coreArithmeticDef_818 b (G.X i ω) (G.π i * G.small T (i + 1) ω)) ≠
        core_arithmetic_iff_lem_206 b (G.X i ω) + G.π i * G.small T (i + 1) ω := by
    funext ω
    rw [G.convex_measure_eq_lem_6862 T hi ω, combinatorics_graph_eq_lem_3650, zmod_eq_lem_198]
    try rfl
  rw [matrix_linear_eq_of_mvpoly_poly_lem_12]
  have hu : (0 : ℝ) < (G.u : ℝ) := Nat.cast_pos.mpr (pow_pos G.q₀.2.pos _)
  have hN : (0 : ℝ) < (G.CoreArithmeticNs3984 i : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
  have hc1 : 1 ≤ c := G.law.one_le
  have h_step_hyp_41072 : (Fintype.card D : ℝ) ≤ c := G.law.card_le
  have hc3 : 0 ≤ c ^ 3 := pow_nonneg (by linarith) 3
  have h_le_hyp_9688 : 0 ≤ G.val_fld_1494 := by linarith [G.prop_fld_2388]
  obtain ⟨K, hK0, hK, hKu⟩ : ∃ K : ℝ, 0 ≤ K ∧ (∀ ω, (coreArithmeticDef_548 b (G.small T (i + 1) ω) : ℝ) ≤ K) ∧
      c ^ 4 * G.val_fld_1494 * K * (G.u : ℝ) ≤ (G.CoreArithmeticNs3984 i : ℝ) := by
    rcases Nat.lt_or_ge (i + 1) G.n with hlt | IsSumExistsPred28
    · refine ⟨(G.CoreArithmeticNs3984 (i + 1) : ℝ), by positivity, fun ω => ?_, ?_⟩
      · rw [G.convex_measure_eq_lem_6862 T hlt ω]
        exact_mod_cast (core_arithmetic_lt_lem_790 b _).le
      · have h_le_hyp_9864 : (G.u : ℝ) * (G.u : ℝ) * (G.CoreArithmeticNs3984 (i + 1) : ℝ) = (G.CoreArithmeticNs3984 i : ℝ) := by
          obtain ⟨t, ht⟩ : ∃ t, G.n - i - 1 = t + 1 := ⟨G.n - i - 2, by omega⟩
          have ht' : G.n - (i + 1) - 1 = t := by omega
          simp only [CoreArithmeticNs3984, u]
          rw [ht, ht']
          push_cast
          ring
        have hle : c ^ 4 * G.val_fld_1494 ≤ (G.u : ℝ) := G.le_u
        calc c ^ 4 * G.val_fld_1494 * (G.CoreArithmeticNs3984 (i + 1) : ℝ) * (G.u : ℝ)
            = (c ^ 4 * G.val_fld_1494) * ((G.u : ℝ) * (G.CoreArithmeticNs3984 (i + 1) : ℝ)) := by ring
          _ ≤ (G.u : ℝ) * ((G.u : ℝ) * (G.CoreArithmeticNs3984 (i + 1) : ℝ)) :=
            mul_le_mul_of_nonneg_right hle (by positivity)
          _ = (G.CoreArithmeticNs3984 i : ℝ) := by rw [← h_le_hyp_9864]; ring
    · have core_arithmetic_prop_lem_2620 : i + 1 = G.n := by omega
      refine ⟨(G.PolynomialRingsNs134 : ℝ), by positivity, fun ω => ?_, ?_⟩
      · rw [core_arithmetic_prop_lem_2620, G.convex_measure_le_lem_3108]
        exact_mod_cast (h_le_hyp_12414 ω).le
      · have h_le_hyp_9864 : (G.CoreArithmeticNs3984 i : ℝ) = (G.u : ℝ) * (G.B₀ : ℝ) := by
          have h0 : G.n - i - 1 = 0     := by omega
          simp only [CoreArithmeticNs3984, u]
          rw [h0]
          push_cast
          ring
        have hle : c ^ 4 * G.val_fld_1494 * (G.PolynomialRingsNs134 : ℝ) ≤ (G.B₀ : ℝ) := G.prop_fld_1816
        rw [h_le_hyp_9864]
        calc c ^ 4 * G.val_fld_1494 * (G.PolynomialRingsNs134 : ℝ) * (G.u : ℝ) = (G.u : ℝ) * (c ^ 4 * G.val_fld_1494 * (G.PolynomialRingsNs134 : ℝ)) := by ring
          _ ≤ (G.u : ℝ) * (G.B₀ : ℝ)    := mul_le_mul_of_nonneg_left hle hu.le
  have hB : ∀ ω, coreArithmeticDef_548 b (G.π i * G.small T (i + 1) ω) ≤ ⌊c ^ 3 * G.val_fld_1494 * K⌋₊ := by
    intro ω
    apply Nat.le_floor
    calc (coreArithmeticDef_548 b (G.π i * G.small T (i + 1) ω) : ℝ)
        ≤ c ^ 3 * NumberField.house ((G.π i : 𝓞 L) : L) * coreArithmeticDef_548 b (G.small T (i + 1) ω) :=
          G.law.core_arithmetic_le_lem_2758 _ _
      _ ≤ c ^ 3 * G.val_fld_1494 * K :=
          mul_le_mul (mul_le_mul_of_nonneg_left (G.inf_place_exp_le_lem_6 i) hc3) (hK ω) (Nat.cast_nonneg _)
            (mul_nonneg hc3 h_le_hyp_9688)
  refine (card_ne_lem_10 b h_step_hyp_51984 h_step_hyp_26658 hB).trans ?_
  apply (div_le_div_iff₀ hN hu).mpr
  have hfl : (⌊c ^ 3 * G.val_fld_1494 * K⌋₊ : ℝ) ≤ c ^ 3 * G.val_fld_1494 * K := Nat.floor_le (mul_nonneg (mul_nonneg hc3 h_le_hyp_9688) hK0)
  calc (Fintype.card D : ℝ) * (⌊c ^ 3 * G.val_fld_1494 * K⌋₊ : ℝ) * (G.u : ℝ)
      ≤ c * (c ^ 3 * G.val_fld_1494 * K) * (G.u : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul h_step_hyp_41072 hfl (Nat.cast_nonneg _) (by linarith)) hu.le
    _ = c ^ 4 * G.val_fld_1494 * K * (G.u : ℝ) := by ring
    _ ≤ (G.CoreArithmeticNs3984 i : ℝ) := hKu
    _ = 1 * (G.CoreArithmeticNs3984 i : ℝ) := by ring
private theorem artin_galois_ne_lem_132 (ComplexAnalyticNs166 : towerBound → convexMeasureDef_696 D ((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R'))
    (h_supp_mem_hyp_58 : ComplexAnalyticNs166 = G.R ∨ ∃ j < G.N, ComplexAnalyticNs166 = G.CoreArithmeticNs286 j) : ∃ γ : convexMeasureDef_312,
    (∀ k < G.n, convex_measure_eq_lem_1760 γ (G.X k) = fun ω => zmodDef_370 b (G.CoreArithmeticNs3984 k) (G.small (fun _ => 0) k ω)) ∧
      ∀ k < G.n, card_abs_prod_le_lem (fun ω => core_arithmetic_iff_lem_206 b (convex_measure_eq_lem_1760 γ (fun ω => coreArithmeticDef_818 b (G.X k ω) (G.prodDef_2 k * core_arithmetic_iff_lem_206 b (ComplexAnalyticNs166 ω))) ω) ≠
        G.small (fun ω => core_arithmetic_iff_lem_206 b (ComplexAnalyticNs166 ω)) k ω) ≤ 2 * G.n / (G.u : ℝ) := by
  classical
  let e : G.ConvexMeasureStruct128 ≃ G.ConvexMeasureStruct128 := Equiv.ofBijective G.injDef_58 G.inj_eq_lem_548.bijective_of_finite
  have hU : MatrixLinearNs1134 fun ω => e (G.IsConvexMeasureEqPred78 ω) := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 G.deriv_norm_eventually_lem e
  obtain ⟨γ, hγ⟩ := conj' G.deriv_norm_eventually_lem.1 hU.1 (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17486 G.deriv_norm_eventually_lem hU)
  have hc : ∀ ω, G.IsConvexMeasureEqPred78 (γ.1.symm ω) = G.injDef_58 (G.IsConvexMeasureEqPred78 ω) := fun ω => congrFun hγ ω
  have hX : ∀ k < G.n, convex_measure_eq_lem_1760 γ (G.X k) = fun ω => zmodDef_370 b (G.CoreArithmeticNs3984 k) (G.small (fun _ => 0) k ω) := by
    intro k hk
    funext ω
    have h1 := congrArg (fun t : G.ConvexMeasureStruct128 => t.1 ⟨k, hk⟩) (hc ω)
    change G.X k (γ.1.symm ω) = zmodDef_370 b (G.CoreArithmeticNs3984 k) (G.small (fun _ => 0) k ω)
    refine h1.trans ?_
    change zmodDef_370 b (G.CoreArithmeticNs3984 k) (G.absDef_364 0 (G.convexMeasureDef_284 (fun k : Fin G.n => G.X k ω)) (G.n - k)) = _
    congr 1
    simp only [small, G.convex_measure_eq_lem_3422]
    exact G.convex_measure_eq_lem_816 0 (by omega) (fun m _ matrix_linear_eq_zero_lem_508 => by simp [convexMeasureDef_284, matrix_linear_eq_zero_lem_508])
  have hR : convex_measure_eq_lem_1760 γ G.R = G.R := funext fun ω => congrArg (fun t : G.ConvexMeasureStruct128 => t.2.2.1) (hc ω)
  have hcop : ∀ j < G.N, convex_measure_eq_lem_1760 γ (G.CoreArithmeticNs286 j) = G.CoreArithmeticNs286 j ∧ convex_measure_eq_lem_1760 γ (G.MatrixLinearNs332 j) = G.MatrixLinearNs332 j := fun j hj =>
    ⟨funext fun ω => congrArg (fun t : G.ConvexMeasureStruct128 => (t.2.2.2 ⟨j, hj⟩).1) (hc ω),
      funext fun ω => congrArg (fun t : G.ConvexMeasureStruct128 => (t.2.2.2 ⟨j, hj⟩).2) (hc ω)⟩
  have h_step_hyp_24504 : convex_measure_eq_lem_1760 γ ComplexAnalyticNs166 = ComplexAnalyticNs166 := by
    rcases h_supp_mem_hyp_58 with rfl | ⟨j, hj, rfl⟩
    · exact hR
    · exact (hcop j hj).1
  refine ⟨γ, hX, ?_⟩
  intro k hk
  have h_step_hyp_58940 : ∀ ω, (∀ i, k ≤ i → i < G.n →
      G.small (fun _ => 0) i ω = core_arithmetic_iff_lem_206 b (G.X i ω) + G.π i * G.small (fun _ => 0) (i + 1) ω ∧
      G.small (fun ω => core_arithmetic_iff_lem_206 b (ComplexAnalyticNs166 ω)) i ω =
        core_arithmetic_iff_lem_206 b (G.X i ω) + G.π i * G.small (fun ω => core_arithmetic_iff_lem_206 b (ComplexAnalyticNs166 ω)) (i + 1) ω) →
      core_arithmetic_iff_lem_206 b (convex_measure_eq_lem_1760 γ (fun ω => coreArithmeticDef_818 b (G.X k ω) (G.prodDef_2 k * core_arithmetic_iff_lem_206 b (ComplexAnalyticNs166 ω))) ω) =
        G.small (fun ω => core_arithmetic_iff_lem_206 b (ComplexAnalyticNs166 ω)) k ω := by
    intro ω hno
    have h1 := G.convex_measure_le_lem_718 (fun ω => core_arithmetic_iff_lem_206 b (ComplexAnalyticNs166 ω)) ω (G.n - k) k rfl hk.le hno
    have h_step_hyp_7792 : G.X k (γ.1.symm ω) = zmodDef_370 b (G.CoreArithmeticNs3984 k) (G.small (fun _ => 0) k ω) := congrFun (hX k hk) ω
    have h_mem_hyp_4262 : ComplexAnalyticNs166 (γ.1.symm ω) = ComplexAnalyticNs166 ω := congrFun h_step_hyp_24504 ω
    change core_arithmetic_iff_lem_206 b (coreArithmeticDef_818 b (G.X k (γ.1.symm ω)) (G.prodDef_2 k * core_arithmetic_iff_lem_206 b (ComplexAnalyticNs166 (γ.1.symm ω)))) = _
    rw [h_step_hyp_7792, h_mem_hyp_4262, coreArithmeticDef_818, ← combinatorics_graph_eq_lem_3650, h1, G.convex_measure_eq_lem_6862 _ hk ω, zmod_eq_lem_198]
  have hw0 : ∀ i < G.n, card_abs_prod_le_lem (fun ω => G.small (fun _ => 0) i ω ≠
      core_arithmetic_iff_lem_206 b (G.X i ω) + G.π i * G.small (fun _ => 0) (i + 1) ω) ≤ 1 / (G.u : ℝ) := fun i hi =>
    G.convex_measure_ne_lem_52 (fun _ => 0) (fun _ _ _ _ => rfl)
      (fun ω => by
        show coreArithmeticDef_548 b 0 < G.PolynomialRingsNs134
        rw [show coreArithmeticDef_548 b (0 : 𝓞 L) = 0 by simp [coreArithmeticDef_548]]
        exact Nat.pos_of_ne_zero (NeZero.ne _)) hi
  have h_step_hyp_34562 : ∀ ω ω', G.R ω = G.R ω' → (∀ j < G.N, G.CoreArithmeticNs286 j ω = G.CoreArithmeticNs286 j ω') →
      core_arithmetic_iff_lem_206 b (ComplexAnalyticNs166 ω) = core_arithmetic_iff_lem_206 b (ComplexAnalyticNs166 ω') := by
    intro ω ω' h hC
    rcases h_supp_mem_hyp_58 with rfl | ⟨j, hj, rfl⟩
    · rw [h]
    · rw [hC j hj]
  have h_step_hyp_28538 : ∀ i < G.n, card_abs_prod_le_lem (fun ω => G.small (fun ω => core_arithmetic_iff_lem_206 b (ComplexAnalyticNs166 ω)) i ω ≠
      core_arithmetic_iff_lem_206 b (G.X i ω) + G.π i * G.small (fun ω => core_arithmetic_iff_lem_206 b (ComplexAnalyticNs166 ω)) (i + 1) ω) ≤ 1 / (G.u : ℝ) :=
    fun i hi => G.convex_measure_ne_lem_52 (fun ω => core_arithmetic_iff_lem_206 b (ComplexAnalyticNs166 ω))
      h_step_hyp_34562
      (fun ω => core_arithmetic_lt_lem_790 b (ComplexAnalyticNs166 ω)) hi
  have hu : (0 : ℝ) < (G.u : ℝ) := Nat.cast_pos.mpr (pow_pos G.q₀.2.pos _)
  calc card_abs_prod_le_lem (fun ω => core_arithmetic_iff_lem_206 b (convex_measure_eq_lem_1760 γ (fun ω => coreArithmeticDef_818 b (G.X k ω) (G.prodDef_2 k * core_arithmetic_iff_lem_206 b (ComplexAnalyticNs166 ω))) ω) ≠
        G.small (fun ω => core_arithmetic_iff_lem_206 b (ComplexAnalyticNs166 ω)) k ω)
      ≤ card_abs_prod_le_lem (fun ω => ∃ i ∈ Finset.Ico k G.n,
          (G.small (fun _ => 0) i ω ≠ core_arithmetic_iff_lem_206 b (G.X i ω) + G.π i * G.small (fun _ => 0) (i + 1) ω ∨
          G.small (fun ω => core_arithmetic_iff_lem_206 b (ComplexAnalyticNs166 ω)) i ω ≠
            core_arithmetic_iff_lem_206 b (G.X i ω) + G.π i * G.small (fun ω => core_arithmetic_iff_lem_206 b (ComplexAnalyticNs166 ω)) (i + 1) ω)) := by
        apply sum_exists_lem_302
        intro ω hω
        by_contra hno
        push Not at hno
        exact hω (h_step_hyp_58940 ω fun i h1 h2 => hno i (Finset.mem_Ico.mpr ⟨h1, h2⟩))
    _ ≤ ∑ i ∈ Finset.Ico k G.n, card_abs_prod_le_lem (fun ω =>
          G.small (fun _ => 0) i ω ≠ core_arithmetic_iff_lem_206 b (G.X i ω) + G.π i * G.small (fun _ => 0) (i + 1) ω ∨
          G.small (fun ω => core_arithmetic_iff_lem_206 b (ComplexAnalyticNs166 ω)) i ω ≠
            core_arithmetic_iff_lem_206 b (G.X i ω) + G.π i * G.small (fun ω => core_arithmetic_iff_lem_206 b (ComplexAnalyticNs166 ω)) (i + 1) ω) :=
        sum_exists_lem_168 _ _
    _ ≤ ∑ i ∈ Finset.Ico k G.n, 2 / (G.u : ℝ) := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' := (Finset.mem_Ico.mp hi).2
        have h2 : 2 / (G.u : ℝ) = 1 / (G.u : ℝ) + 1 / (G.u : ℝ) := by ring
        rw [h2]
        exact (abs_le_lem_1336 _ _).trans (add_le_add (hw0 i hi') (h_step_hyp_28538 i hi'))
    _ ≤ 2 * G.n / (G.u : ℝ) := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_div_assoc']
        apply div_le_div_of_nonneg_right _ hu.le
        have : ((G.n - k : ℕ) : ℝ) ≤ (G.n : ℝ) := by exact_mod_cast Nat.sub_le _ _
        linarith

end CoreArithmeticNs3528
end AnalyticZeroFree.Field

open scoped NNReal BigOperators NumberField
namespace ArtinDedekindLSeries.ArtinGaloisNs66.ArtinGaloisNs1824
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative ArtinDedekindLSeries.ArtinGaloisNs66

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_prop_of_card_lem_98 (w : CombinatoricsGraphNs232 L) (G : CoreArithmeticNs3528 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) w.artinGaloisDef_1328) (ComplexAnalyticNs166 : towerBound → convexMeasureDef_696 w.D (((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R' : ℕ)))
    (h_supp_mem_hyp_58 : ComplexAnalyticNs166 = G.R ∨ ∃ j < G.N, ComplexAnalyticNs166 = G.CoreArithmeticNs286 j) : ∃ γ₀ : convexMeasureDef_312,
    (∀ k < G.n, convex_measure_eq_lem_1760 γ₀ (G.X k) = fun o => zmodDef_370 (w.matrix_linear_eq_of_mvpoly_poly_lem 1) (G.CoreArithmeticNs3984 k) (G.small (fun _ => 0) k o)) ∧
    ∀ k < G.n, card_abs_prod_le_lem (fun o => w.artinGaloisDef_1058 1 (convex_measure_eq_lem_1760 γ₀ (w.zmodDef_188 1 (G.X k) fun o => G.prodDef_2 k * w.artinGaloisDef_1058 1 ComplexAnalyticNs166 o)) o ≠
      G.small (w.artinGaloisDef_1058 1 ComplexAnalyticNs166) k o) ≤ 2 * (G.n : ℝ) * (Fintype.card w.D : ℝ) / (G.u : ℝ) := by
  obtain ⟨γ, hX, hpr⟩ := G.artin_galois_ne_lem_132 ComplexAnalyticNs166 h_supp_mem_hyp_58
  haveI : Nonempty w.D := (w.matrix_linear_eq_of_mvpoly_poly_lem 1).index_nonempty
  have hD : (1 : ℝ) ≤ (Fintype.card w.D : ℝ) := by exact_mod_cast Fintype.card_pos
  have hu : (0 : ℝ) < (G.u : ℝ) := Nat.cast_pos.mpr (pow_pos G.q₀.2.pos _)
  refine ⟨γ, hX, fun k hk => (hpr k hk).trans ?_⟩
  apply div_le_div_of_nonneg_right _ hu.le
  have h2n : (0 : ℝ) ≤ 2 * (G.n : ℝ) := by positivity
  exact le_mul_of_one_le_right h2n hD

end ArtinDedekindLSeries.ArtinGaloisNs66.ArtinGaloisNs1824
