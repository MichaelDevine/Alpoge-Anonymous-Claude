module

public import Proofs.CoreArithmetic.CoreArithmeticNs1810Tor
import Proofs.CombinatoricsGraph.PlacedTensorLiouvilleMatrixLogCardPart2

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs1810

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs110 PlacedTensorLiouville.ConvexMeasureNs2026 Matrix

variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) {κ : Type} [Fintype κ] [DecidableEq κ]

namespace MatrixLinearNs2512

def matrixDef_734 (κ : Type) (a b : ℕ) : Matrix (Fin a × κ) (Fin (a + b) × κ) ℚ :=
  PlacedTensorLiouville.IsCoreArithmeticExistsPred526 ℚ fun p : Fin a × κ => (Fin.castAdd b p.1, p.2)

def matrixDef_372 (κ : Type) (a b : ℕ) : Matrix (Fin b × κ) (Fin (a + b) × κ) ℚ :=
  PlacedTensorLiouville.IsCoreArithmeticExistsPred526 ℚ fun p : Fin b × κ => (Fin.natAdd a p.1, p.2)

omit [Fintype κ] in
theorem matrix_iff_lem_12 {m : ℕ} (j : Fin m) : matrixDef_716 (κ := κ) j = PlacedTensorLiouville.IsCoreArithmeticExistsPred526 ℚ fun k : κ => (j, k) := by
  ext k q
  simp only [matrixDef_716, PlacedTensorLiouville.IsCoreArithmeticExistsPred526, Matrix.of_apply]
  by_cases h : q = (j, k) <;> simp [h]

theorem matrix_linear_eq_zero_lem_1036 {m : ℕ} {G : A.M.Sub (Fin m × κ)} {j : ℕ} {x : Fin m × κ → A.M.W} :
    x ∈ (IsMatrixLtPred10 G j).1 ↔ x ∈ G.1 ∧ ∀ p : Fin m × κ, (p.1 : ℕ) < j → x p = 0 := by
  have key : ∀ p : Fin m × κ, PlacedTensorLiouville.arithmeticAction A.M.W (Matrix.of fun p q : Fin m × κ =>
      if p = q ∧ (p.1 : ℕ) < j then (1 : ℚ) else 0) x p = if (p.1 : ℕ) < j then x p else 0 := by
    intro p
    rw [PlacedTensorLiouville.matrix_sum_iff_lem_12, Finset.sum_eq_single p]
    · by_cases hp : (p.1 : ℕ) < j <;> simp [hp]
    · intro q _ hq
      simp [Ne.symm hq]
    · simp
  unfold IsMatrixLtPred10
  rw [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_22, Submodule.mem_inf, CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, CoreArithmeticNs170.Sub.matrix_eq_lem_10, Submodule.mem_bot, funext_iff]
  refine and_congr Iff.rfl (forall_congr' fun p => ?_)
  rw [key, Pi.zero_apply]
  by_cases hp : (p.1 : ℕ) < j <;> simp [hp]

theorem matrix_linear_eq_lem_11388 {m : ℕ} {G : A.M.Sub (Fin m × κ)} (hG : A.ConvexMeasureNs104 G) (j : ℕ) : A.ConvexMeasureNs104 (IsMatrixLtPred10 G j) :=
  MatrixLinearNs110.convex_measure_eq_lem_690 hG (MatrixLinearNs110.matrix_eq_lem_860 _ MatrixLinearNs110.convex_measure_eq_lem_6724)

theorem matrix_linear_eq_lem_10990 {m : ℕ} (G : A.M.Sub (Fin m × κ)) : IsMatrixLtPred10 G 0 = G := by
  refine CoreArithmeticNs170.Sub.ext fun x => ?_
  rw [matrix_linear_eq_zero_lem_1036]
  exact ⟨fun h => h.1, fun h => ⟨h, fun _ hp => absurd hp (Nat.not_lt_zero _)⟩⟩

theorem submodule_eq_lem_220 {m : ℕ} (G : A.M.Sub (Fin m × κ)) : IsMatrixLtPred10 G m = ⊥ := by
  refine CoreArithmeticNs170.Sub.ext fun x => ?_
  rw [matrix_linear_eq_zero_lem_1036, CoreArithmeticNs170.Sub.matrix_eq_lem_10, Submodule.mem_bot]
  constructor
  · rintro ⟨-, h⟩
    funext p
    exact h p p.1.isLt
  · rintro rfl
    exact ⟨zero_mem _, fun _ _ => rfl⟩

theorem matrix_linear_prop_lem_1192 {m : ℕ} (G : A.M.Sub (Fin m × κ)) (j : Fin m) :
    IsMatrixLtPred10 G j ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixDef_716 (κ := κ) j) ⊥ = IsMatrixLtPred10 G ((j : ℕ) + 1) := by
  refine CoreArithmeticNs170.Sub.ext fun x => ?_
  rw [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_22, Submodule.mem_inf, matrix_linear_eq_zero_lem_1036, matrix_linear_eq_zero_lem_1036, matrix_iff_lem_12,
    CoreArithmeticNs170.Sub.matrix_linear_iff_lem_450, CoreArithmeticNs170.Sub.matrix_eq_lem_10, Submodule.mem_bot]
  constructor
  · rintro ⟨⟨hx, h0⟩, h1⟩
    refine ⟨hx, fun p hp => ?_⟩
    rcases Nat.lt_or_ge (p.1 : ℕ) j with h | h
    · exact h0 p h
    · have e : p = (j, p.2) := Prod.ext (Fin.ext (show (p.1 : ℕ) = j by omega)) rfl
      rw [e]
      exact congrFun h1 p.2
  · rintro ⟨hx, h0⟩
    exact ⟨⟨hx, fun p hp => h0 p (by omega)⟩,
      funext fun k => h0 (j, k) (show (j : ℕ) < j + 1 by omega)⟩

theorem matrix_linear_eq_lem_7596 {a b : ℕ} (G : A.M.Sub (Fin (a + b) × κ)) {j : ℕ} (hj : j ≤ a) :
    (IsMatrixLtPred10 G j).map (matrixDef_734 κ a b) = IsMatrixLtPred10 (G.map (matrixDef_734 κ a b)) j := by
  refine CoreArithmeticNs170.Sub.ext fun y => ?_
  rw [matrixDef_734, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_948, matrix_linear_eq_zero_lem_1036, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_948]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [matrix_linear_eq_zero_lem_1036] at hx
    exact ⟨⟨x, hx.1, rfl⟩, fun p hp => hx.2 (Fin.castAdd b p.1, p.2) hp⟩
  · rintro ⟨⟨x, hx, rfl⟩, h0⟩
    refine ⟨x, matrix_linear_eq_zero_lem_1036.2 ⟨hx, fun p hp => ?_⟩, rfl⟩
    have hpa : (p.1 : ℕ) < a := lt_of_lt_of_le hp hj
    have e : (Fin.castAdd b (⟨p.1, hpa⟩ : Fin a), p.2) = p := Prod.ext (Fin.ext rfl) rfl
    rw [← e]
    exact h0 (⟨p.1, hpa⟩, p.2) hp

theorem matrix_linear_eq_lem_11266 {a b : ℕ} (G : A.M.Sub (Fin (a + b) × κ)) (i : ℕ) :
    (IsMatrixLtPred10 G (a + i)).map (matrixDef_372 κ a b) = IsMatrixLtPred10 ((IsMatrixLtPred10 G a).map (matrixDef_372 κ a b)) i := by
  refine CoreArithmeticNs170.Sub.ext fun y => ?_
  rw [matrixDef_372, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_948, matrix_linear_eq_zero_lem_1036, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_948]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [matrix_linear_eq_zero_lem_1036] at hx
    refine ⟨⟨x, matrix_linear_eq_zero_lem_1036.2 ⟨hx.1, fun p hp => hx.2 p (by omega)⟩, rfl⟩, fun p hp => ?_⟩
    exact hx.2 (Fin.natAdd a p.1, p.2) (show a + (p.1 : ℕ) < a + i by omega)
  · rintro ⟨⟨x, hx, rfl⟩, h0⟩
    rw [matrix_linear_eq_zero_lem_1036] at hx
    refine ⟨x, matrix_linear_eq_zero_lem_1036.2 ⟨hx.1, fun p hp => ?_⟩, rfl⟩
    by_cases ha : (p.1 : ℕ) < a
    · exact hx.2 p ha
    · have hlt := p.1.isLt
      have hpb : (p.1 : ℕ) - a < b := by omega
      have e : (Fin.natAdd a (⟨(p.1 : ℕ) - a, hpb⟩ : Fin b), p.2) = p :=
        Prod.ext (Fin.ext (show a + ((p.1 : ℕ) - a) = p.1 by omega)) rfl
      rw [← e]
      exact h0 (⟨(p.1 : ℕ) - a, hpb⟩, p.2) (show (p.1 : ℕ) - a < i by omega)

theorem log_card_le_of_inj_lem_4 {ι κ' : Type} [Fintype ι] [Fintype κ'] {S : A.M.Sub ι} (hS : A.ConvexMeasureNs104 S)
    {f : κ' → ι} (hf : Function.Injective f) : d.matrixDef_868 S (PlacedTensorLiouville.IsCoreArithmeticExistsPred526 ℚ f) ≤ Fintype.card ι * Real.log 2 := by
  classical
  let e : κ' ⊕ {i // i ∉ Set.range f} ≃ ι :=
    (Equiv.sumCongr (Equiv.ofInjective f hf) (Equiv.refl _)).trans (Equiv.sumCompl (· ∈ Set.range f))
  have he : ∀ s k, e s = f k ↔ s = Sum.inl k := by
    intro s k
    rcases s with k' | ⟨c, hc⟩
    · have h : e (Sum.inl k') = f k' := rfl
      rw [h, hf.eq_iff]
      constructor
      · rintro rfl
        rfl
      · intro h'
        exact Sum.inl_injective h'
    · have h : e (Sum.inr ⟨c, hc⟩) = c := rfl
      rw [h]
      exact ⟨fun h' => (hc ⟨k, h'.symm⟩).elim, fun h' => nomatch h'⟩
  have h_eq_hyp_8270 : (PlacedTensorLiouville.IsCoreArithmeticExistsPred526 ℚ f).submatrix (Equiv.refl κ').symm e.symm.symm =
      matrixMatrixDef_262 ℚ (matrixDef_212 κ' {i // i ∉ Set.range f}) := by
    ext k s
    simp only [Matrix.submatrix_apply, Equiv.symm_symm, Equiv.refl_symm, Equiv.refl_apply, PlacedTensorLiouville.IsCoreArithmeticExistsPred526,
      matrixMatrixDef_262, Matrix.map_apply, matrixDef_212]
    by_cases h : s = Sum.inl k
    · have h' : e s = f k := (he s k).2 h
      subst h
      simp [h']
    · have h' : ¬ e s = f k := fun h' => h ((he s k).1 h')
      simp [h, h']
  have h1 := d.matrix_linear_eq_of_matrix_lem_244 e.symm (Equiv.refl κ') hS (PlacedTensorLiouville.IsCoreArithmeticExistsPred526 ℚ f)
  rw [h_eq_hyp_8270, d.matrix_linear_eq_of_matrix_lem_1194 (MatrixLinearNs110.matrix_eq_lem_2464 (matrixDef_274 ℚ e.symm) hS)] at h1
  rw [← h1]
  have h2 := CombinatoricsGraphNs838.log_card_le_lem_298 d (MatrixLinearNs110.matrix_eq_lem_2464 (matrixDef_274 ℚ e.symm) hS)
  rwa [Fintype.card_congr e] at h2

theorem matrix_linear_eq_lem_13966 {a b : ℕ} {G : A.M.Sub (Fin (a + b) × κ)} (hG : A.ConvexMeasureNs104 G) :
    sumDef_388 d G = d.matrixDef_868 G (matrixDef_734 κ a b) + sumDef_388 d (G.map (matrixDef_734 κ a b)) +
      d.matrixDef_868 (IsMatrixLtPred10 G a) (matrixDef_372 κ a b) + sumDef_388 d ((IsMatrixLtPred10 G a).map (matrixDef_372 κ a b)) := by
  have hw := matrix_linear_eq_lem_11388 hG
  have h1 : ∀ j : Fin a, d.matrixDef_868 (IsMatrixLtPred10 G (Fin.castAdd b j : ℕ)) (matrixDef_716 (κ := κ) (Fin.castAdd b j)) =
      d.matrixDef_868 (IsMatrixLtPred10 G j) (matrixDef_734 κ a b) - d.matrixDef_868 (IsMatrixLtPred10 G ((j : ℕ) + 1)) (matrixDef_734 κ a b) +
        d.matrixDef_868 (IsMatrixLtPred10 (G.map (matrixDef_734 κ a b)) j) (matrixDef_716 (κ := κ) j) := by
    intro j
    have hm : matrixDef_716 (κ := κ) (Fin.castAdd b j) = matrixDef_716 (κ := κ) j * matrixDef_734 κ a b := by
      rw [matrix_iff_lem_12, matrix_iff_lem_12, matrixDef_734, PlacedTensorLiouville.matrix_eq_lem_2946]
      rfl
    have hk := matrix_linear_prop_lem_1192 G (Fin.castAdd b j)
    simp only [Fin.val_castAdd] at hk ⊢
    have := d.matrix_linear_eq_of_matrix_lem_1330 (hw j) (matrixDef_716 (κ := κ) j) (matrixDef_734 κ a b)
    rw [← hm, hk, matrix_linear_eq_lem_7596 G j.isLt.le] at this
    linarith
  have h2 : ∀ i : Fin b, d.matrixDef_868 (IsMatrixLtPred10 G (Fin.natAdd a i : ℕ)) (matrixDef_716 (κ := κ) (Fin.natAdd a i)) =
      d.matrixDef_868 (IsMatrixLtPred10 G (a + i)) (matrixDef_372 κ a b) - d.matrixDef_868 (IsMatrixLtPred10 G (a + i + 1)) (matrixDef_372 κ a b) +
        d.matrixDef_868 (IsMatrixLtPred10 ((IsMatrixLtPred10 G a).map (matrixDef_372 κ a b)) i) (matrixDef_716 (κ := κ) i) := by
    intro i
    have hm : matrixDef_716 (κ := κ) (Fin.natAdd a i) = matrixDef_716 (κ := κ) i * matrixDef_372 κ a b := by
      rw [matrix_iff_lem_12, matrix_iff_lem_12, matrixDef_372, PlacedTensorLiouville.matrix_eq_lem_2946]
      rfl
    have hk := matrix_linear_prop_lem_1192 G (Fin.natAdd a i)
    simp only [Fin.val_natAdd] at hk ⊢
    have := d.matrix_linear_eq_of_matrix_lem_1330 (hw (a + i)) (matrixDef_716 (κ := κ) i) (matrixDef_372 κ a b)
    rw [← hm, hk, matrix_linear_eq_lem_11266 G (i : ℕ)] at this
    linarith
  have t1 : ∑ j : Fin a, (d.matrixDef_868 (IsMatrixLtPred10 G j) (matrixDef_734 κ a b) -
      d.matrixDef_868 (IsMatrixLtPred10 G ((j : ℕ) + 1)) (matrixDef_734 κ a b)) = d.matrixDef_868 G (matrixDef_734 κ a b) := by
    have hu : ∑ j : Fin a, (d.matrixDef_868 (IsMatrixLtPred10 G j) (matrixDef_734 κ a b) -
        d.matrixDef_868 (IsMatrixLtPred10 G ((j : ℕ) + 1)) (matrixDef_734 κ a b)) = ∑ j ∈ Finset.range a,
          (d.matrixDef_868 (IsMatrixLtPred10 G j) (matrixDef_734 κ a b) - d.matrixDef_868 (IsMatrixLtPred10 G (j + 1)) (matrixDef_734 κ a b)) :=
      Fin.sum_univ_eq_sum_range (fun j => d.matrixDef_868 (IsMatrixLtPred10 G j) (matrixDef_734 κ a b) -
        d.matrixDef_868 (IsMatrixLtPred10 G (j + 1)) (matrixDef_734 κ a b)) a
    have h0 : d.matrixDef_868 (IsMatrixLtPred10 G a) (matrixDef_734 κ a b) = 0 :=
      d.matrix_linear_eq_zero_of_matrix_lem_46 (hw a) (by rw [matrix_linear_eq_lem_7596 G le_rfl, submodule_eq_lem_220])
    rw [hu, Finset.sum_range_sub', matrix_linear_eq_lem_10990, h0, sub_zero]
  have t2 : ∑ i : Fin b, (d.matrixDef_868 (IsMatrixLtPred10 G (a + i)) (matrixDef_372 κ a b) -
      d.matrixDef_868 (IsMatrixLtPred10 G (a + i + 1)) (matrixDef_372 κ a b)) = d.matrixDef_868 (IsMatrixLtPred10 G a) (matrixDef_372 κ a b) := by
    have hu : ∑ i : Fin b, (d.matrixDef_868 (IsMatrixLtPred10 G (a + i)) (matrixDef_372 κ a b) -
        d.matrixDef_868 (IsMatrixLtPred10 G (a + i + 1)) (matrixDef_372 κ a b)) = ∑ i ∈ Finset.range b,
          (d.matrixDef_868 (IsMatrixLtPred10 G (a + i)) (matrixDef_372 κ a b) - d.matrixDef_868 (IsMatrixLtPred10 G (a + i + 1)) (matrixDef_372 κ a b)) :=
      Fin.sum_univ_eq_sum_range (fun i => d.matrixDef_868 (IsMatrixLtPred10 G (a + i)) (matrixDef_372 κ a b) -
        d.matrixDef_868 (IsMatrixLtPred10 G (a + i + 1)) (matrixDef_372 κ a b)) b
    have hs : ∑ i ∈ Finset.range b, (d.matrixDef_868 (IsMatrixLtPred10 G (a + i)) (matrixDef_372 κ a b) -
        d.matrixDef_868 (IsMatrixLtPred10 G (a + i + 1)) (matrixDef_372 κ a b)) =
          d.matrixDef_868 (IsMatrixLtPred10 G a) (matrixDef_372 κ a b) - d.matrixDef_868 (IsMatrixLtPred10 G (a + b)) (matrixDef_372 κ a b) :=
      Finset.sum_range_sub' (fun i => d.matrixDef_868 (IsMatrixLtPred10 G (a + i)) (matrixDef_372 κ a b)) b
    have h0 : d.matrixDef_868 (IsMatrixLtPred10 G (a + b)) (matrixDef_372 κ a b) = 0 := by
      rw [submodule_eq_lem_220]
      exact d.matrix_linear_eq_zero_of_matrix_lem_46 MatrixLinearNs110.convex_measure_eq_lem_6724 (CoreArithmeticNs170.Sub.matrix_eq_lem_58 _)
    rw [hu, hs, h0, sub_zero]
  unfold sumDef_388
  rw [Fin.sum_univ_add]
  simp only [h1, h2, Finset.sum_add_distrib]
  linarith

theorem log_card_le_lem_210 : ∀ (m : ℕ) (G : A.M.Sub (Fin m × κ)), A.ConvexMeasureNs104 G →
    sumDef_388 d G ≤ 2 * Real.log 2 * m * Fintype.card κ * (Nat.clog 2 m + 1) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro G hG
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
  rcases Nat.lt_or_ge m 2 with hm | hm
  · obtain rfl | rfl : m = 0 ∨ m = 1 := by omega
    · simp [sumDef_388]
    · have h := log_card_le_of_inj_lem_4 d (matrix_linear_eq_lem_11388          hG ((0 : Fin 1) : ℕ)) (f := fun k : κ => ((0 : Fin 1), k))
        (fun k k' h => (Prod.ext_iff.1 h).2)
      have hc : (Fintype.card (Fin 1 × κ) : ℝ) = Fintype.card κ := by simp
      rw [hc, ← matrix_iff_lem_12] at h
      simp only [sumDef_388, Fin.sum_univ_one, Nat.cast_one, Nat.clog_one_right, Nat.cast_zero, zero_add,
        mul_one]
      nlinarith
  · obtain ⟨a, b, rfl, hba, ha, hb, polynomial_rings_eq_lem_148⟩ : ∃ a b, m = a + b ∧ b ≤ a ∧ a < m ∧ b < m ∧
        Nat.clog 2 m = Nat.clog 2 a + 1 :=
      ⟨(m + 1) / 2, m - (m + 1) / 2, by omega, by omega, by omega, by omega,
        by rw [Nat.clog_of_one_lt (by norm_num) (by omega)]; congr 2⟩
    have h_le_hyp_15204 : ∀ n : ℕ, (Fintype.card (Fin n × κ) : ℝ) = n * Fintype.card κ := fun n => by
      simp [Fintype.card_prod]
    have hP : d.matrixDef_868 G (matrixDef_734 κ a b) ≤ ((a + b : ℕ) : ℝ) * Fintype.card κ * Real.log 2 := by
      have := log_card_le_of_inj_lem_4 d hG (f := fun p : Fin a × κ => (Fin.castAdd b p.1, p.2))
        (fun p q h => Prod.ext (Fin.ext (by simpa using congrArg Fin.val (Prod.ext_iff.1 h).1))
          (Prod.ext_iff.1 h).2)
      rwa [h_le_hyp_15204] at this
    have hQ : d.matrixDef_868 (IsMatrixLtPred10 G a) (matrixDef_372 κ a b) ≤ ((a + b : ℕ) : ℝ) * Fintype.card κ * Real.log 2 := by
      have := log_card_le_of_inj_lem_4 d (matrix_linear_eq_lem_11388 hG a) (f := fun p : Fin b × κ => (Fin.natAdd a p.1, p.2))
        (fun p q h => Prod.ext (Fin.ext (by simpa using congrArg Fin.val (Prod.ext_iff.1 h).1))
          (Prod.ext_iff.1 h).2)
      rwa [h_le_hyp_15204] at this
    have h1 := ih a ha (G.map (matrixDef_734 κ a b)) (MatrixLinearNs110.matrix_eq_lem_2464 _ hG)
    have h2 := ih b hb ((IsMatrixLtPred10 G a).map (matrixDef_372 κ a b)) (MatrixLinearNs110.matrix_eq_lem_2464 _ (matrix_linear_eq_lem_11388 hG a))
    have h_step_hyp_28014 : (Nat.clog 2 b : ℝ) ≤ Nat.clog 2 a := by exact_mod_cast Nat.clog_mono_right _ hba
    have hmono : 2 * Real.log 2 * (b : ℝ) * Fintype.card κ * ((Nat.clog 2 b : ℝ) + 1) ≤
        2 * Real.log 2 * (b : ℝ) * Fintype.card κ * ((Nat.clog 2 a : ℝ) + 1) :=
      mul_le_mul_of_nonneg_left (by linarith)
        (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hL.le) (Nat.cast_nonneg _)) hK)
    rw [matrix_linear_eq_lem_13966 d hG, polynomial_rings_eq_lem_148]
    push_cast at hP hQ ⊢
    linarith

end MatrixLinearNs2512

theorem matrix_linear_prop_of_sum_lem_24 {m : ℕ} {G : A.M.Sub (Fin m × κ)} (hG : A.ConvexMeasureNs104 G) :
    sumDef_388 d G = d.deg G - ∑ j : Fin m, d.deg ((IsMatrixLtPred10 G j).map (matrixDef_716 (κ := κ) j) : A.M.Sub κ) +
      ∑ j : Fin m, tor d (IsMatrixLtPred10 G j) (matrixDef_716 (κ := κ) j) := by
  have hk : ∀ j : Fin m, tor d (IsMatrixLtPred10 G j) (matrixDef_716 (κ := κ) j) =
      d.matrixDef_868 (IsMatrixLtPred10 G j) (matrixDef_716 (κ := κ) j) - d.deg (IsMatrixLtPred10 G j) +
        d.deg (IsMatrixLtPred10 G ((j : ℕ) + 1)) + d.deg ((IsMatrixLtPred10 G j).map (matrixDef_716 (κ := κ) j) : A.M.Sub κ) := by
    intro j
    unfold tor
    rw [MatrixLinearNs2512.matrix_linear_prop_lem_1192]
  have matrix_linear_mem_lem_122 : ∑ j : Fin m, (d.deg (IsMatrixLtPred10 G j) - d.deg (IsMatrixLtPred10 G ((j : ℕ) + 1))) = d.deg G := by
    have hu : ∑ j : Fin m, (d.deg (IsMatrixLtPred10 G j) - d.deg (IsMatrixLtPred10 G ((j : ℕ) + 1))) =
        ∑ j ∈ Finset.range m, (d.deg (IsMatrixLtPred10 G j) - d.deg (IsMatrixLtPred10 G (j + 1))) :=
      Fin.sum_univ_eq_sum_range (fun j => d.deg (IsMatrixLtPred10 G j) - d.deg (IsMatrixLtPred10 G (j + 1))) m
    rw [hu, Finset.sum_range_sub', MatrixLinearNs2512.matrix_linear_eq_lem_10990, MatrixLinearNs2512.submodule_eq_lem_220, d.matrix_linear_eq_zero_lem_1686, sub_zero]
  simp only [hk, Finset.sum_add_distrib, Finset.sum_sub_distrib] at matrix_linear_mem_lem_122 ⊢
  unfold sumDef_388
  linarith

theorem card_le_lem_838 : ∃ C : ℝ, ∀ (A : MatrixLinearNs110) (d : ConvexMeasureNs62 A) (κ : Type) [Fintype κ] [DecidableEq κ]
    (m : ℕ) (G : A.M.Sub (Fin m × κ)), A.ConvexMeasureNs104 G →
      sumDef_388 d G ≤ C * m * Fintype.card κ * (Nat.clog 2 m + 1) :=
  ⟨2 * Real.log 2, fun _ d _ _ _ m G hG => MatrixLinearNs2512.log_card_le_lem_210 d m G hG⟩

end ArtinDedekindLSeries.CoreArithmeticNs1810
