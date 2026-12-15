module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmetic1680
public import Proofs.CoreArithmetic.CoreArithmeticNs700ProdEqPred2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs700
variable {V : Type} {MatrixLinearNs2716 Wo : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (MatrixLinearNs2716 v)] [∀ v, Fintype (Wo v)]

abbrev CoreArithmeticStruct304 (MatrixLinearNs2716 Wo : V → Type) (m ν : ℕ) : Type := (∀ s : WittSubspaceNs64 V m, Fin ν → MatrixLinearNs2716 s.1.2 × Wo s.1.2) → ℚ

abbrev IsCoreArithmeticEqPred2018 (y : V → EuclideanPlaneR2) (m : ℕ) (s : WittSubspaceNs64 V m) : EuclideanPlaneR2 := IsSumEqPred34 y s.1

def CoreArithmeticNs2492 (T : (∀ v, MatrixLinearNs2716 v × Wo v) → ℚ) (m R ν : ℕ) (a : CoreArithmeticStruct304 MatrixLinearNs2716 Wo m ν) : Prop :=
  ∃ u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) ∧ a = ((IsCoreArithmeticEqPred1196 T m R).tensorPower ν).abelian_heights_le_lem u θ

variable {T : (∀ v, MatrixLinearNs2716 v × Wo v) → ℚ} {m R ν n : ℕ} {ι : Type}

def disjointDef (A : Type) (n ν : ℕ) : (Fin (n * ν) → A) ≃ (Fin n → Fin ν → A) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl A)).trans (Equiv.curry _ _ _)

omit [∀ v, Fintype (Wo v)] in
theorem core_arithmetic_eq_lem_19768 {a : ι → CoreArithmeticStruct304 MatrixLinearNs2716 Wo m ν} (h : ∀ i, CoreArithmeticNs2492 T m R ν (a i)) (w : Fin n → ι) :
    CoreArithmeticNs2492 T m R (n * ν) fun x => IsProdEqPred2 a w fun s => disjointDef _ n ν (x s) := by
  choose u θ hθ ha using h
  obtain ⟨u', θ', h_step_hyp_27092, h'⟩ := (IsCoreArithmeticEqPred1196 T m R).prod_eq_lem_446 n ν (fun k => u (w k)) (fun k => θ (w k)) fun k => hθ _
  refine ⟨u', θ', h_step_hyp_27092, funext fun x => ?_⟩
  rw [h', IsProdEqPred2]
  exact prod_congr rfl fun k _ => by rw [ha]; rfl

theorem CoreArithmeticNs2492.fin_place_eq_of_prime_spectrum_lem {a : CoreArithmeticStruct304 MatrixLinearNs2716 Wo m ν} (h : CoreArithmeticNs2492 T m R ν a) (h0 : a ≠ 0) (n : ℕ) :
    ∃ a' : CoreArithmeticStruct304 MatrixLinearNs2716 Wo m (n * ν), CoreArithmeticNs2492 T m R _ a' ∧ a' ≠ 0 ∧
      ∀ (G : Flat) (p : WittSubspaceNs64 V m → EuclideanPlaneR2), G.val (core_arithmetic_eq_lem_4396 a' p) = n * G.val (core_arithmetic_eq_lem_4396 a p) := by
  have e : CoreArithmeticNs1324 (fun x => IsProdEqPred2 (fun _ : Unit => a) (fun _ : Fin n => ()) fun s => disjointDef _ n ν (x s))
      (tensorPower n a) := CoreArithmeticNs1324.core_arithmetic_prop_lem_14 (fun _ => disjointDef _ n ν) fun _ => rfl
  exact ⟨_, core_arithmetic_eq_lem_19768 (fun _ => h) _, e.2.tensor_liouville_le_lem_2.matrix_linear_ne_zero_lem_18 (core_arithmetic_ne_zero_lem_650 h0 n),
    fun G p => by rw [G.congr e, G.pow]⟩

theorem core_arithmetic_prop_lem_2340 [Nonempty V] (h0 : T ≠ 0) (y : V → EuclideanPlaneR2) {c s : ℝ} (hR : 0 < R)
    (hc : ∑ v, Real.log (Fintype.card (Wo v)) ≤ c + Real.log R) {K : Set Flat} (hK : IsCompact K)
    (h_step_hyp_7972 : ∀ G ∈ K, CombinatoricsGraphChainNs G T y c) (hs : ∀ G ∈ K, s < G.val (core_arithmetic_eq_lem_4396 T y)) (m : ℕ) :
    ∃ (r h_step_hyp_23374 : ℕ), 0 < h_step_hyp_23374 ∧ ∀ ν, h_step_hyp_23374 ∣ ν → ∃ a : Fin r → CoreArithmeticStruct304 MatrixLinearNs2716 Wo m ν, (∀ i, CoreArithmeticNs2492 T m R ν (a i) ∧ a i ≠ 0) ∧
      ∀ G ∈ K, ∃ i, ν * (m + 1) ^ Fintype.card V * s ≤ G.val (core_arithmetic_eq_lem_4396 (a i) (IsCoreArithmeticEqPred2018 y m)) := by
  have one (G : K) : ∃ ν > 0, ∃ a : CoreArithmeticStruct304 MatrixLinearNs2716 Wo m ν, CoreArithmeticNs2492 T m R ν a ∧ a ≠ 0 ∧
      ν * (m + 1) ^ Fintype.card V * s < G.1.val (core_arithmetic_eq_lem_4396 a (IsCoreArithmeticEqPred2018 y m)) := by
    have hε := sub_pos.2 (hs G G.2)
    obtain ⟨ν, hν, u, θ, hθ, ha, core_arithmetic_eq_lem_15176⟩ := card_exists_of_log_lem G h0 y (h_step_hyp_7972 G G.2) hR hc m (half_pos hε)
    refine ⟨ν, hν, _, ⟨u, θ, hθ, rfl⟩, ha, lt_of_lt_of_le ?_ core_arithmetic_eq_lem_15176⟩
    have hB : (1 : ℝ) ≤ (m + 1) ^ Fintype.card V := one_le_pow₀ (by simp)
    rw [mul_assoc]
    exact mul_lt_mul_of_pos_left (by nlinarith) (by exact_mod_cast hν)
  choose ν hν a polynomial_rings_eq_lem_148 ha core_arithmetic_eq_lem_15176 using one
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover
    (fun G : K => {G' : Flat | ν G * (m + 1) ^ Fintype.card V * s < G'.val (core_arithmetic_eq_lem_4396 (a G) (IsCoreArithmeticEqPred2018 y m))})
    (fun G => isOpen_lt continuous_const (Flat.convex_measure_eq_of_cont_lem_2 _)) fun G hG => Set.mem_iUnion.2 ⟨⟨G, hG⟩, core_arithmetic_eq_lem_15176 _⟩
  refine ⟨#t, ∏ G ∈ t, ν G, prod_pos fun G _ => hν G, fun ν' hν' => ?_⟩
  have pow (G : t) : ∃ a' : CoreArithmeticStruct304 MatrixLinearNs2716 Wo m ν', (CoreArithmeticNs2492 T m R ν' a' ∧ a' ≠ 0) ∧ ∀ G' : Flat,
      ν G * (m + 1) ^ Fintype.card V * s < G'.val (core_arithmetic_eq_lem_4396 (a G) (IsCoreArithmeticEqPred2018 y m)) →
      ν' * (m + 1) ^ Fintype.card V * s ≤ G'.val (core_arithmetic_eq_lem_4396 a' (IsCoreArithmeticEqPred2018 y m)) := by
    obtain ⟨n, rfl⟩ := exists_eq_mul_left_of_dvd ((dvd_prod_of_mem ν G.2).trans hν')
    obtain ⟨a', h1, h2, h3⟩ := (polynomial_rings_eq_lem_148 G).fin_place_eq_of_prime_spectrum_lem (ha G) n
    refine ⟨a', ⟨h1, h2⟩, fun G' hG' => ?_⟩
    rw [h3, Nat.cast_mul, mul_assoc, mul_assoc, ← mul_assoc (ν G : ℝ)]
    exact mul_le_mul_of_nonneg_left hG'.le n.cast_nonneg
  choose a' h1 h2 using pow
  refine ⟨fun i => a' (t.equivFin.symm i), fun i => h1 _, fun G hG => ?_⟩
  obtain ⟨G₀, hG₀, h⟩ := Set.mem_iUnion₂.1 (ht hG)
  exact ⟨t.equivFin ⟨G₀, hG₀⟩, by simpa only [Equiv.symm_apply_apply] using h2 ⟨G₀, hG₀⟩ G h⟩

theorem log_exp_card_le_lem_38 {a : ι → CoreArithmeticStruct304 MatrixLinearNs2716 Wo m ν} (ha : ∀ i, CoreArithmeticNs2492 T m R ν (a i)) {ord : V → ℕ} {h : ℝ}
    (hT : CoreArithmeticNs1902 T ord h) (hR : 0 < R) (w : Fin n → ι) (z) :
    |(IsProdEqPred2 a w z : ℝ)| ≤ Real.exp (n * ν * (m + 1) ^ Fintype.card V * (h + Real.log R)) := by
  obtain ⟨u, θ, hθ, he⟩ := core_arithmetic_eq_lem_19768 ha w
  have := log_exp_card_le_lem_22 (u := u) hT hR hθ fun s => (disjointDef _ n ν).symm (z s)
  rw [← he, Nat.cast_mul] at this
  simpa only [Equiv.apply_symm_apply] using this

theorem core_arithmetic_exists_of_log_lem (F : Flat) (y : V → EuclideanPlaneR2) (hT : Integral T) (h0 : T ≠ 0) {Y : (∀ v, MatrixLinearNs2716 v × Wo v) → ℚ}
    (hY : Integral Y) {N : ℕ} (hN : ∀ x, ∃ n : ℤ, T x - Y x = N * n) {η κ : ℝ} (hη : 0 ≤ η) (hκ : κ ∈ Set.Icc 0 1)
    (hF : Y ≠ 0 → F.val (core_arithmetic_eq_lem_4396 Y y) ≤ F.val (core_arithmetic_eq_lem_4396 T y) - η) (m R : ℕ) :
    ∃ H : ℝ, ∀ (ν n : ℕ) (ε : ℝ), Flat.PolynomialRingsNs1990 (IsCoreArithmeticEqPred2018 y m) * Real.log ((n * ν : ℕ) + 1) ≤ ε * (n * ν : ℕ) →
      ∀ {ι : Type} (a : ι → CoreArithmeticStruct304 MatrixLinearNs2716 Wo m ν), (∀ i, CoreArithmeticNs2492 T m R ν (a i)) → ∀ w : Fin n → ι,
      ∃ B, MatrixLinearExpansionNs F (IsCoreArithmeticEqPred2018 y m) (IsProdEqPred2 a w) B (N ^ ⌊(1 - κ) * ((n * ν : ℕ) * (m + 1) ^ Fintype.card V)⌋₊)
        (H * ν * n) (ν * (m + 1) ^ Fintype.card V * (F.val (core_arithmetic_eq_lem_4396 T y) + Flat.PolynomialRingsNs1990 y * Real.log 4 - κ * η + ε) * n) := by
  obtain ⟨H, hH⟩ := exp_abs_exists_lem_8 F y hT h0 hY hN hη hκ hF m R
  refine ⟨H, fun ν n ε hε ι a ha w => ?_⟩
  obtain ⟨u, θ, hθ, he⟩ := core_arithmetic_eq_lem_19768 ha w
  obtain ⟨A, h1, h2, h3, h4⟩ := hH (n * ν) u θ hθ
  have res : TensorRestricts (fun z => A fun s => (disjointDef _ n ν).symm (z s)) A :=
    TensorRestricts.sub' (fun _ => (disjointDef _ n ν).symm) fun _ => rfl
  refine ⟨fun z => A fun s => (disjointDef _ n ν).symm (z s), fun z => h1 _, fun z => ?_, fun z => ?_, fun coeff_ne_zero_of_val_lem => ?_⟩
  · exact (h2 _).trans_eq (by push_cast; ring_nf)
  · simpa only [← he, Equiv.apply_symm_apply] using h3 fun s => (disjointDef _ n ν).symm (z s)
  · refine (F.tensor_liouville_le_lem_2 res _).trans ((h4 (res.matrix_linear_ne_zero_lem_18 coeff_ne_zero_of_val_lem)).trans ?_)
    have := mul_le_mul_of_nonneg_left hε (by positivity : (0 : ℝ) ≤ (m + 1) ^ Fintype.card V)
    push_cast at this ⊢
    linarith

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs700
