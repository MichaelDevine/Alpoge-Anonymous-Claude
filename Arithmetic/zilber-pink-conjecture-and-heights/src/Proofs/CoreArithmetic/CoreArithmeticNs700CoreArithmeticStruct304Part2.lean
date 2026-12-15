module

public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmetic1680Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs700ProdEqPred2Part2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs700
variable {V : Type} {MatrixLinearNs2716 Wo : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (MatrixLinearNs2716 v)]
  [∀ v, Fintype (Wo v)]

abbrev CoreArithmeticStruct304 (MatrixLinearNs2716 Wo : V → Type) (m ν : ℕ) : Type :=
  (∀ s : WittSubspaceNs64 V m, Fin ν → MatrixLinearNs2716 s.1.2 × Wo s.1.2) → ℚ

abbrev IsCoreArithmeticEqPred2018 (y : V → EuclideanPlaneR2) (m : ℕ) (s : WittSubspaceNs64 V m) : EuclideanPlaneR2 := IsSumEqPred34 y s.1

def CoreArithmeticNs2492 (T : (∀ v, MatrixLinearNs2716 v × Wo v) → ℚ) (m R ν : ℕ) (a : CoreArithmeticStruct304 MatrixLinearNs2716 Wo m ν) : Prop :=
  ∃ u θ, (∀ b z, θ b z = 0 ∨ θ b z = 1) ∧ a = ((IsCoreArithmeticEqPred1196 T m R).tensorPower ν).abelian_heights_le_lem u θ

variable {T : (∀ v, MatrixLinearNs2716 v × Wo v) → ℚ} {m R ν n : ℕ} {ι : Type}

def disjointDef (A : Type) (n ν : ℕ) : (Fin (n * ν) → A) ≃ (Fin n → Fin ν → A) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl A)).trans (Equiv.curry _ _ _)

omit [∀ v, Fintype (Wo v)] in
theorem core_arithmetic_eq_lem_19768 {a : ι → CoreArithmeticStruct304 MatrixLinearNs2716 Wo m ν} (h : ∀ i, CoreArithmeticNs2492 T m R ν (a i))
    (w : Fin n → ι) :
    CoreArithmeticNs2492 T m R (n * ν) fun x => IsProdEqPred2 a w fun s => disjointDef _ n ν (x s) := by
  choose u θ hθ ha using h
  obtain ⟨u', θ', h_step_hyp_27092, he⟩ := ConvexMeasureNs1988.prod_eq_lem_446 (IsCoreArithmeticEqPred1196 T m R) n ν (u ∘ w) (θ ∘ w) fun _ ↦ hθ _
  refine ⟨u', θ', h_step_hyp_27092, funext fun x ↦ ?_⟩
  rw [he]
  simp only [IsProdEqPred2, ha]
  rfl

theorem CoreArithmeticNs2492.fin_place_eq_of_prime_spectrum_lem {a : CoreArithmeticStruct304 MatrixLinearNs2716 Wo m ν} (h : CoreArithmeticNs2492 T m R ν a) (h0 : a ≠ 0)
    (n : ℕ) :
    ∃ a' : CoreArithmeticStruct304 MatrixLinearNs2716 Wo m (n * ν), CoreArithmeticNs2492 T m R _ a' ∧ a' ≠ 0 ∧
      ∀ (G : Flat) (p : WittSubspaceNs64 V m → EuclideanPlaneR2), G.val (core_arithmetic_eq_lem_4396 a' p) = n * G.val (core_arithmetic_eq_lem_4396 a p) := by
  let a' : CoreArithmeticStruct304 MatrixLinearNs2716 Wo m (n * ν) := fun x ↦
    IsProdEqPred2 (fun _ : Unit ↦ a) (fun _ : Fin n ↦ ()) fun s ↦ disjointDef _ n ν (x s)
  have e : CoreArithmeticNs1324 a' (tensorPower n a) := CoreArithmeticNs1324.core_arithmetic_prop_lem_14 (fun s ↦ disjointDef _ n ν) fun _ ↦ rfl
  exact ⟨a', core_arithmetic_eq_lem_19768 (fun _ ↦ h) _, e.2.tensor_liouville_le_lem_2.matrix_linear_ne_zero_lem_18 (core_arithmetic_ne_zero_lem_650 h0 n),
    fun G p ↦ (G.congr e p).trans (G.pow a p n)⟩

theorem core_arithmetic_prop_lem_2340 [Nonempty V] (h0 : T ≠ 0) (y : V → EuclideanPlaneR2) {c s : ℝ} (hR : 0 < R)
    (hc : ∑ v, Real.log (Fintype.card (Wo v)) ≤ c + Real.log R) {K : Set Flat}
    (hK : IsCompact K) (h_step_hyp_7972 : ∀ G ∈ K, CombinatoricsGraphChainNs G T y c) (hs : ∀ G ∈ K, s < G.val (core_arithmetic_eq_lem_4396 T y))
    (m : ℕ) :
    ∃ (r h_step_hyp_23374 : ℕ), 0 < h_step_hyp_23374 ∧ ∀ ν, h_step_hyp_23374 ∣ ν → ∃ a : Fin r → CoreArithmeticStruct304 MatrixLinearNs2716 Wo m ν,
      (∀ i, CoreArithmeticNs2492 T m R ν (a i) ∧ a i ≠ 0) ∧
      ∀ G ∈ K, ∃ i, ν * (m + 1) ^ Fintype.card V * s ≤ G.val (core_arithmetic_eq_lem_4396 (a i) (IsCoreArithmeticEqPred2018 y m)) := by
  classical
  have hM := pow_pos (Nat.cast_add_one_pos (α := ℝ) m) (Fintype.card V)
  have low : ∀ G ∈ K, ∃ ν > 0, ∃ b, (CoreArithmeticNs2492 T m R ν b ∧ b ≠ 0) ∧
      ν * (m + 1) ^ Fintype.card V * s < G.val (core_arithmetic_eq_lem_4396 b (IsCoreArithmeticEqPred2018 y m)) := fun G hG ↦ by
    have hε := half_pos (mul_pos hM (sub_pos.2 (hs G hG)))
    obtain ⟨ν, hν, u, θ, hθ, coeff_ne_zero_of_val_lem, polynomial_rings_le_of_mvpoly_poly_lem_152⟩ := card_exists_of_log_lem G h0 y (h_step_hyp_7972 G hG) hR hc m hε
    exact ⟨ν, hν, _, ⟨⟨u, θ, hθ, rfl⟩, coeff_ne_zero_of_val_lem⟩, by nlinarith [mul_pos (Nat.cast_pos.2 hν) hε]⟩
  choose! nu h_eq_hyp_2426 b hb hlt using low
  let U : K → Set Flat := fun G ↦
    {G' | nu G.1 * (m + 1) ^ Fintype.card V * s < G'.val (core_arithmetic_eq_lem_4396 (b G.1) (IsCoreArithmeticEqPred2018 y m))}
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U
    (fun _ ↦ isOpen_lt continuous_const (Flat.convex_measure_eq_of_cont_lem_2 _))
    fun G hG ↦ Set.mem_iUnion.2 ⟨⟨G, hG⟩, hlt G hG⟩
  have key : ∀ (i : K) (ν : ℕ), nu i.1 ∣ ν → ∃ c, (CoreArithmeticNs2492 T m R ν c ∧ c ≠ 0) ∧
      ∀ G ∈ U i, ν * (m + 1) ^ Fintype.card V * s ≤ G.val (core_arithmetic_eq_lem_4396 c (IsCoreArithmeticEqPred2018 y m)) := by
    rintro ⟨G, hG⟩ ν ⟨k, rfl⟩
    rw [mul_comm]
    obtain ⟨a', ha', hne', zmodDef_48⟩ := (hb G hG).1.fin_place_eq_of_prime_spectrum_lem (hb G hG).2 k
    refine ⟨a', ⟨ha', hne'⟩, fun G' hG' ↦ ?_⟩
    have := mul_le_mul_of_nonneg_left (le_of_lt hG') (Nat.cast_nonneg (α := ℝ) k)
    rw [zmodDef_48]; push_cast; linarith
  refine ⟨t.card, ∏ i ∈ t, nu i.1, prod_pos fun i _ ↦ h_eq_hyp_2426 i.1 i.2, fun ν hν ↦ ?_⟩
  choose c hc using fun i : t ↦ key i.1 ν ((dvd_prod_of_mem _ i.2).trans hν)
  refine ⟨c ∘ t.equivFin.symm, fun _ ↦ (hc _).1, fun G hG ↦ ?_⟩
  obtain ⟨i, hi, h_step_hyp_31806⟩ := Set.mem_iUnion₂.1 (ht hG)
  exact ⟨t.equivFin ⟨i, hi⟩, by simpa using (hc ⟨i, hi⟩).2 G h_step_hyp_31806⟩

theorem log_exp_card_le_lem_38 {a : ι → CoreArithmeticStruct304 MatrixLinearNs2716 Wo m ν} (ha : ∀ i, CoreArithmeticNs2492 T m R ν (a i))
    {ord : V → ℕ} {h : ℝ} (hT : CoreArithmeticNs1902 T ord h) (hR : 0 < R) (w : Fin n → ι) (z) :
    |(IsProdEqPred2 a w z : ℝ)| ≤ Real.exp (n * ν * (m + 1) ^ Fintype.card V * (h + Real.log R)) := by
  choose u θ hθ e using ha
  simp only [IsProdEqPred2, Rat.cast_prod, abs_prod]
  calc _ ≤ ∏ _k : Fin n, Real.exp (ν * (m + 1) ^ Fintype.card V * (h + Real.log R)) :=
        prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun k _ ↦ by
          rw [e]; exact log_exp_card_le_lem_22 hT hR (hθ _) _
    _ = _ := by rw [Fin.prod_const, ← Real.exp_nat_mul]; ring_nf

theorem core_arithmetic_exists_of_log_lem (F : Flat) (y : V → EuclideanPlaneR2) (hT : Integral T) (h0 : T ≠ 0)
    {Y : (∀ v, MatrixLinearNs2716 v × Wo v) → ℚ} (hY : Integral Y) {N : ℕ}
    (hN : ∀ x, ∃ n : ℤ, T x - Y x = N * n) {η κ : ℝ} (hη : 0 ≤ η) (hκ : κ ∈ Set.Icc 0 1)
    (hF : Y ≠ 0 → F.val (core_arithmetic_eq_lem_4396 Y y) ≤ F.val (core_arithmetic_eq_lem_4396 T y) - η) (m R : ℕ) :
    ∃ H : ℝ, ∀ (ν n : ℕ) (ε : ℝ),
      Flat.PolynomialRingsNs1990 (IsCoreArithmeticEqPred2018 y m) * Real.log ((n * ν : ℕ) + 1) ≤ ε * (n * ν : ℕ) →
      ∀ {ι : Type} (a : ι → CoreArithmeticStruct304 MatrixLinearNs2716 Wo m ν), (∀ i, CoreArithmeticNs2492 T m R ν (a i)) → ∀ w : Fin n → ι,
      ∃ B, MatrixLinearExpansionNs F (IsCoreArithmeticEqPred2018 y m) (IsProdEqPred2 a w) B
        (N ^ ⌊(1 - κ) * ((n * ν : ℕ) * (m + 1) ^ Fintype.card V)⌋₊) (H * ν * n)
        (ν * (m + 1) ^ Fintype.card V *
          (F.val (core_arithmetic_eq_lem_4396 T y) + Flat.PolynomialRingsNs1990 y * Real.log 4 - κ * η + ε) * n) := by
  obtain ⟨H, hH⟩ := exp_abs_exists_lem_8 F y hT h0 hY hN hη hκ hF m R
  refine ⟨H, fun ν n ε hε ι a ha w ↦ ?_⟩
  obtain ⟨u, θ, hθ, he⟩ := core_arithmetic_eq_lem_19768 ha w
  obtain ⟨b, h_eq_hyp_5670, h_le_hyp_3448, h_mem_hyp_2310, h_step_hyp_40382⟩ := hH (n * ν) u θ hθ
  refine ⟨fun z ↦ b fun s ↦ (disjointDef _ n ν).symm (z s), fun z ↦ h_eq_hyp_5670 _,
    fun z ↦ (h_le_hyp_3448 _).trans_eq (by push_cast; ring_nf), fun z ↦ ?_, fun hB ↦ ?_⟩
  · obtain ⟨k, hk⟩ := h_mem_hyp_2310 fun s ↦ (disjointDef _ n ν).symm (z s)
    exact ⟨k, by rw [← hk, ← congrFun he]; simp⟩
  have hres : TensorRestricts _ b := TensorRestricts.sub' (fun s ↦ (disjointDef _ n ν).symm) fun _ ↦ rfl
  have := h_step_hyp_40382 (hres.matrix_linear_ne_zero_lem_18 hB)
  have := mul_le_mul_of_nonneg_left hε (pow_nonneg (Nat.cast_add_one_pos (α := ℝ) m).le
    (Fintype.card V))
  refine (F.tensor_liouville_le_lem_2 hres _).trans ?_
  push_cast at *
  nlinarith

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs700
