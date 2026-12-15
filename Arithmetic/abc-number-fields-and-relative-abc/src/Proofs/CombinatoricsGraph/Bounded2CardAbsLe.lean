import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart36

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open NumberField WittSubspaceNs70

private theorem card_abs_le_lem_68 (r : ℕ) : ∀ j : ℕ,
    (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ j).card ≤ (r + 1) ^ j
  | 0 => by
    calc _ ≤ ({∅} : Finset (Finset (Fin r))).card := by
          apply Finset.card_le_card
          intro I hI
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, nonpos_iff_eq_zero,
            Finset.card_eq_zero] at hI
          simp [hI]
      _ = (r + 1) ^ 0 := by simp
  | j + 1 => by
    have hsub : (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ j + 1) ⊆
        (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ j) ∪
          Finset.powersetCard (j + 1) Finset.univ := by
      intro I hI
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI
      rcases Nat.lt_or_ge I.card (j + 1) with h | h
      · apply Finset.mem_union_left
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · apply Finset.mem_union_right
        exact Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by omega⟩
    calc _ ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ (r + 1) ^ j + r ^ (j + 1) := by
          gcongr
          · exact card_abs_le_lem_68 r j
          · rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
            exact Nat.choose_le_pow _ _
      _ ≤ (r + 1) ^ (j + 1) := by
          calc (r + 1) ^ j + r ^ (j + 1) = (r + 1) ^ j + r * r ^ j := by ring
            _ ≤ (r + 1) ^ j + r * (r + 1) ^ j := by gcongr; omega
            _ = (r + 1) ^ (j + 1) := by ring

private theorem card_le_lem_376 (m r : ℕ) : Fintype.card (CardStruct74 m r) ≤ (r + 1) ^ m := by
  calc Fintype.card (CardStruct74 m r)
        ≤ (Finset.univ.filter fun I : Finset (Fin r) => I.card ≤ m).card := by
        rw [Fintype.card_subtype]
        apply Finset.card_le_card
        intro I
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        omega
    _ ≤ _ := card_abs_le_lem_68 r m

private theorem sum_eq_lem_56 {ι M : Type} [Fintype ι] [DecidableEq ι] [AddCommMonoid M]
    (f : ι → ℕ) (i : ι) (k : ℕ) (φ : ℕ → ι → M) :
    ∑ x, φ (Function.update f i k x) x + φ (f i) i = ∑ x, φ (f x) x + φ k i := by
  have h : ∑ x ∈ Finset.univ.erase i, φ (Function.update f i k x) x =
      ∑ x ∈ Finset.univ.erase i, φ (f x) x :=
    Finset.sum_congr rfl fun x hx => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hx)]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i), h, Function.update_self]
  abel

private theorem sum_le_lem_156 {ι : Type} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    (f : ι → ℕ) : ∑ x : {x // p x}, f x.1 ≤ ∑ x, f x := by
  rw [← Finset.sum_subtype (Finset.univ.filter p) (fun x => by simp) f]
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

set_option maxHeartbeats 1000000 in
theorem combinatorics_graph_le_lem_382 : IsCoreArithmeticEqPred2420 := by
  intro h_step_hyp_22584 h_step_hyp_23044 h_step_hyp_52974 A n L hL H T G c₀ hF j hj
  have h_le_hyp_166 : 100 ≤ L.U := hL.combinatorics_graph_le_lem_2790.1
  have hn : 0 < n := hL.combinatorics_graph_le_lem_2790.2.1
  have hxU : (L.U : ℝ) ≤ L.x := hL.size.2.2.2
  have h_step_hyp_14410 : (1 : ℝ) ≤ L.H := hL.size.2.2.1
  have h_ideal_le_hyp_2 : (L.U : ℝ) ^ 36 * (L.H + L.x) ≤ L.J := hL.size.1
  have h_le_hyp_15222 : 4 * H ≤ L.J := hF.size.1
  have h_step_hyp_7750 : 0 ≤ G.ℓ := G.weight.1
  have h_step_hyp_19148 : G.ℓ * G.r ≤ H := G.weight.2
  have h_step_hyp_51620 : 100 * n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n ≤ L.U := hF.count.2
  have hN : 2 * 2 ^ G.r + 2 ≤ L.N := hF.count.1
  have hU : (100 : ℝ) ≤ L.U := by exact_mod_cast h_le_hyp_166
  have val_fld_4958 : (1 : ℝ) ≤ L.U := by linarith
  have hx0 : 0 ≤ L.x := by linarith
  have h_ne_zero_hyp_280 : 0 ≤ H := le_trans (mul_nonneg h_step_hyp_7750 (Nat.cast_nonneg _)) h_step_hyp_19148
  have hP1 : 1 ≤ (G.r + 1) ^ n := Nat.one_le_pow _ _ (by omega)
  have h_poly_hyp_56 : G.r + 1 ≤ (G.r + 1) ^ n := Nat.le_self_pow hn.ne' _
  have h_step_hyp_2880 : (G.r + 1) ^ j ≤ (G.r + 1) ^ n := Nat.pow_le_pow_right (by omega) hj
  have hK : Fintype.card (CardStruct74 j G.r) ≤ (G.r + 1) ^ n :=
    (card_le_lem_376 j G.r).trans h_step_hyp_2880
  have h_le_hyp_8202 : G.r + 1 ≤ L.U :=
    calc G.r + 1 ≤ (G.r + 1) ^ n := h_poly_hyp_56
      _ ≤ 100 * n ^ 2 * (c₀ + 1) * (G.r + 1) ^ n := Nat.le_mul_of_pos_left _ (by positivity)
      _ ≤ L.U := h_step_hyp_51620
  have h_poly_hyp_18 : (G.r : ℝ) + 1 ≤ L.U := by exact_mod_cast h_le_hyp_8202
  have h_le_hyp_10786 : 24 * n * (G.r + 1) ^ n ≤ L.U := by
    refine le_trans ?_ h_step_hyp_51620
    have h1 : n ≤ n ^ 2 * (c₀ + 1) := by nlinarith
    nlinarith
  have h_step_hyp_18952 : 100 * (L.U : ℝ) ≤ (L.U : ℝ) ^ 15 := by
    calc 100 * (L.U : ℝ) ≤ L.U * L.U := by nlinarith
      _ = (L.U : ℝ) ^ 2 := by ring
      _ ≤ (L.U : ℝ) ^ 15 := pow_le_pow_right₀ val_fld_4958 (by norm_num)
  have h_step_hyp_23920 : 100 * (L.U : ℝ) ^ 15 ≤ (L.U : ℝ) ^ 30 := by
    calc 100 * (L.U : ℝ) ^ 15 ≤ L.U * (L.U : ℝ) ^ 15 := by gcongr
      _ = (L.U : ℝ) ^ 16 := by ring
      _ ≤ (L.U : ℝ) ^ 30 := pow_le_pow_right₀ val_fld_4958 (by norm_num)
  have h_step_hyp_1332 : 100 * (L.U : ℝ) ^ 30 ≤ (L.U : ℝ) ^ 36 := by
    calc 100 * (L.U : ℝ) ^ 30 ≤ L.U * (L.U : ℝ) ^ 30 := by gcongr
      _ = (L.U : ℝ) ^ 31 := by ring
      _ ≤ (L.U : ℝ) ^ 36 := pow_le_pow_right₀ val_fld_4958 (by norm_num)
  have hJx : (L.U : ℝ) ^ 36 * L.x ≤ L.J := by
    have h1 : 0 ≤ (L.U : ℝ) ^ 36 * L.H := by positivity
    have h2 : (L.U : ℝ) ^ 36 * (L.H + L.x) = (L.U : ℝ) ^ 36 * L.H + (L.U : ℝ) ^ 36 * L.x := by
      ring
    linarith
  have h_le_hyp_4668 : 100 * (L.U * L.x) ≤ (L.U : ℝ) ^ 15 * L.x := by
    have := mul_le_mul_of_nonneg_right h_step_hyp_18952 hx0; linarith
  have h_step_hyp_21594 : 100 * ((L.U : ℝ) ^ 15 * L.x) ≤ (L.U : ℝ) ^ 30 * L.x := by
    have := mul_le_mul_of_nonneg_right h_step_hyp_23920 hx0; linarith
  have h_step_hyp_8496 : 100 * ((L.U : ℝ) ^ 30 * L.x) ≤ (L.U : ℝ) ^ 36 * L.x := by
    have := mul_le_mul_of_nonneg_right h_step_hyp_1332 hx0; linarith
  have hrx : (4 * (G.r : ℝ) + 6) * L.x ≤ 5 * (L.U * L.x) := by
    have := mul_le_mul_of_nonneg_right (by linarith : 4 * (G.r : ℝ) + 6 ≤ 5 * L.U) hx0
    linarith
  have h_mem_hyp_1064 : (Finset.univ : Finset (Fin G.r)).card = G.r := by simp
  have tree := h_step_hyp_22584 L hL G c₀ hF Finset.univ 0 j (by rw [h_mem_hyp_1064]; omega) hj
  rw [h_mem_hyp_1064] at tree
  simp only [Nat.cast_zero, mul_zero, sub_zero] at tree

  let polynomial_rings_eq_lem_4394 : Unit ⊕ CardStruct74 j G.r → {I : Finset (Fin G.r) // I ⊆ Finset.univ} :=
    Sum.elim (fun _ => ⟨∅, Finset.empty_subset _⟩) fun B => ⟨B.1, Finset.subset_univ _⟩
  have hrows : Function.Injective polynomial_rings_eq_lem_4394 := by
    rintro (⟨⟩ | B) (⟨⟩ | B') h
    · rfl
    · have h' := congrArg (fun I => I.1.card) h
      have := B'.2.1
      simp only [polynomial_rings_eq_lem_4394, Sum.elim_inl, Sum.elim_inr, Finset.card_empty] at h'
      omega
    · have h' := congrArg (fun I => I.1.card) h
      have := B.2.1
      simp only [polynomial_rings_eq_lem_4394, Sum.elim_inl, Sum.elim_inr, Finset.card_empty] at h'
      omega
    · have h' : B.1 = B'.1 :=
        congrArg (fun I : {I : Finset (Fin G.r) // I ⊆ Finset.univ} => I.1) h
      exact congrArg Sum.inr (Subtype.ext h')
  have witt_subspace_eq_zero_lem_174 : ∀ I : {I : Finset (Fin G.r) // I ⊆ Finset.univ}, I ∉ Set.range polynomial_rings_eq_lem_4394 →
      j - I.1.card = 0 := by
    intro I hI
    by_contra h
    apply hI
    by_cases h0 : I.1.card = 0
    · refine ⟨Sum.inl (), Subtype.ext ?_⟩
      simp [polynomial_rings_eq_lem_4394, Finset.card_eq_zero.1 h0]
    · exact ⟨Sum.inr ⟨I.1, by omega, by omega⟩, rfl⟩
  have artin_galois_le_lem_3434 := ((h_step_hyp_52974 L hL _ _ _ _ _).2 tree).2.2.2.1 polynomial_rings_eq_lem_4394 hrows witt_subspace_eq_zero_lem_174
  let vars : Finset (Fin G.r) → {I : Finset (Fin G.r) // I ⊆ Finset.univ} :=
    fun I => ⟨I, Finset.subset_univ I⟩
  let complexAnalyticDef_38 : Unit ⊕ CardStruct74 j G.r → Finset (Fin G.r) → A.CoreArithmeticNs16 := fun β J => absProdMatrixDef G.s (polynomial_rings_eq_lem_4394 β).1 J
  let S₀ : ℕ := ∑ I : CardStruct74 j G.r, (j - I.1.card)
  have h_eq_hyp_2056 : S₀ ≤ n * (G.r + 1) ^ n := by
    calc S₀ ≤ ∑ _I : CardStruct74 j G.r, j := Finset.sum_le_sum fun I _ => Nat.sub_le _ _
      _ = Fintype.card (CardStruct74 j G.r) * j := by simp
      _ ≤ (G.r + 1) ^ n * n := Nat.mul_le_mul hK hj
      _ = n * (G.r + 1) ^ n := Nat.mul_comm _ _
  have h_eq_hyp_1790 : ∑ β, ((fun I : {I : Finset (Fin G.r) // I ⊆ Finset.univ} => j - I.1.card) ∘ polynomial_rings_eq_lem_4394) β
      = j + S₀ := by
    simp [Fintype.sum_sum_type, polynomial_rings_eq_lem_4394, S₀]
  have hcard : Fintype.card {I : Finset (Fin G.r) // I ⊆ Finset.univ} ≤ L.N := by
    refine (Fintype.card_subtype_le _).trans ?_
    rw [Fintype.card_finset, Fintype.card_fin]
    omega
  have h_eq_hyp_6070 : ∀ I : Finset (Fin G.r), L.x ≤ IsMatrixLinearIffPred80 L.J (G.ℓ + 4 * L.x) I := by
    intro I
    have hI : (I.card : ℝ) ≤ G.r := by
      have := Finset.card_le_univ I
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    have h1 : G.ℓ * I.card ≤ H := le_trans (mul_le_mul_of_nonneg_left hI h_step_hyp_7750) h_step_hyp_19148
    have h2 : L.x * I.card ≤ L.U * L.x := by nlinarith
    unfold IsMatrixLinearIffPred80
    nlinarith
  have h_step_hyp_20834 := ((h_step_hyp_52974 L hL _ _ _ _ _).2 artin_galois_le_lem_3434).2.2.2.2.1 vars complexAnalyticDef_38
    (fun I I' h => congrArg Subtype.val h)
    (fun β v => by
      unfold sum_eq_lem_32
      exact Fintype.sum_equiv (Equiv.subtypeUnivEquiv fun I => Finset.subset_univ I) _ _
        fun _ => rfl)
    (fun I => h_eq_hyp_6070 I.1) hcard (fun β => (Nat.sub_le _ _).trans hj)
    (by rw [h_eq_hyp_1790]; nlinarith)

  let fl := G.flag j hj
  let MatrixLinearNs556 : Matrix (Unit ⊕ CardStruct74 j G.r) (Unit ⊕ CardStruct74 j G.r) A.CoreArithmeticNs16 :=
    Matrix.fromBlocks 1 0 0 fl.g
  have diff_det_eq_of_matrix_lem_6 : MatrixLinearNs556.det = fl.g.det := by
    simp [MatrixLinearNs556, Matrix.det_fromBlocks_zero₂₁]
  have h_matrix_det_eq_zero_hyp : MatrixLinearNs556.det ≠ 0 := by rw [diff_det_eq_of_matrix_lem_6]; exact fl.unit.ne_zero
  have h_lt_hyp_1466 : 0 ≤ L.J := by linarith
  have h_det_le_hyp_6 : logNorm MatrixLinearNs556.det ≤ L.J := by
    rw [diff_det_eq_of_matrix_lem_6]
    have hu : IsUnit (Algebra.norm ℤ fl.g.det) := fl.unit.map _
    have h1 : artinGaloisDef (Algebra.norm ℤ fl.g.det) = 0 := by
      rcases Int.isUnit_iff.1 hu with h | h <;> simp [artinGaloisDef, h]
    simp only [logNorm, h1, zero_div]
    exact h_lt_hyp_1466
  have h_ne_zero_hyp_1282 : ∀ β β', MatrixLinearNs556 β β' ≠ 0 →
      ((fun I : {I : Finset (Fin G.r) // I ⊆ Finset.univ} => j - I.1.card) ∘ polynomial_rings_eq_lem_4394) β ≤
        ((fun I : {I : Finset (Fin G.r) // I ⊆ Finset.univ} => j - I.1.card) ∘ polynomial_rings_eq_lem_4394) β' := by
    rintro (⟨⟩ | I) (⟨⟩ | I') h
    · exact le_rfl
    · simp [MatrixLinearNs556] at h
    · simp [MatrixLinearNs556] at h
    · have := fl.adapted I I' (by simpa [MatrixLinearNs556] using h)
      simp only [Function.comp, polynomial_rings_eq_lem_4394, Sum.elim_inr]
      omega
  have h_eq_hyp_8672 := ((h_step_hyp_52974 L hL _ _ _ _ _).2 h_step_hyp_20834).2.2.1 MatrixLinearNs556 (fun β => (Nat.sub_le _ _).trans hj)
    h_matrix_det_eq_zero_hyp h_det_le_hyp_6 h_ne_zero_hyp_1282 h_eq_hyp_6070 (by rw [Fintype.card_finset, Fintype.card_fin]; omega)

  let W := MatrixLinearNs556 * Matrix.of complexAnalyticDef_38
  let submoduleDef_176 : Finset (Fin G.r) → ℝ := IsMatrixLinearIffPred80 L.J (G.ℓ + 4 * L.x)
  have h_prod_ne_zero_hyp_6 : ∀ J, W (Sum.inl ()) J = absProdMatrixDef G.s ∅ J := by
    intro J
    simp [W, MatrixLinearNs556, complexAnalyticDef_38, polynomial_rings_eq_lem_4394, Matrix.mul_apply, Fintype.sum_sum_type]
  have hWl : ∀ v, sum_eq_lem_32 W (Sum.inl ()) v = value_2 G.s v := by
    intro v
    simp only [sum_eq_lem_32, value_2, h_prod_ne_zero_hyp_6]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have hWr : ∀ I v, sum_eq_lem_32 W (Sum.inr I) v = matrixDef_302 G.s fl.g I v := by
    intro I v
    simp only [sum_eq_lem_32, matrixDef_302, W, MatrixLinearNs556, complexAnalyticDef_38, polynomial_rings_eq_lem_4394, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
      Finset.sum_const_zero, zero_add, Matrix.of_apply, Sum.elim_inr, Finset.sum_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

  let M : ℕ := Finset.univ.sup fl.rank + 1
  have hM : ∀ I, fl.rank I < M := fun I =>
    Nat.lt_succ_of_le (Finset.le_sup (f := fl.rank) (Finset.mem_univ I))
  let rk : Unit ⊕ CardStruct74 j G.r → ℕ := Sum.elim (fun _ => M) fl.rank
  let ord : (CardStruct74 j G.r → ℕ) → Unit ⊕ CardStruct74 j G.r → ℕ := fun o => Sum.elim (fun _ => j) o
  let E₀ : ℝ := ∑ I : CardStruct74 j G.r, ((j : ℝ) - I.1.card) * (fl.wt I - G.ℓ * I.1.card)
  let h_eq_hyp_4040 : (CardStruct74 j G.r → ℕ) → ℝ :=
    fun o => j * L.J + E₀ + ∑ I, (o I : ℝ) * (L.J - fl.wt I)
  let c₁ : ℕ := (c₀ + 3) * (G.r + 1) ^ j - 3 + 1 + 1
  let IsPrimeAbsPrimeEqPred : (CardStruct74 j G.r → ℕ) → ℕ := fun o => c₁ + 8 * (S₀ - ∑ I, o I)
  have hcard0 : ∀ I : CardStruct74 j G.r, (I.1.card : ℝ) ≤ G.r := by
    intro I
    have := Finset.card_le_univ I.1
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have h_step_hyp_26160 : 24 * ((n * (G.r + 1) ^ n : ℕ) : ℝ) ≤ L.U := by
    exact_mod_cast (by nlinarith : 24 * (n * (G.r + 1) ^ n) ≤ L.U)
  have h_le_hyp_1068 : (n : ℝ) ≤ ((n * (G.r + 1) ^ n : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_mul_of_pos_right _ (by omega)
  have hjn : (j : ℝ) ≤ n := by exact_mod_cast hj
  have h_step_hyp_40588 : |E₀| ≤ ((n * (G.r + 1) ^ n : ℕ) : ℝ) * (2 * H) := by
    calc |E₀| ≤ ∑ I : CardStruct74 j G.r, |((j : ℝ) - I.1.card) * (fl.wt I - G.ℓ * I.1.card)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _I : CardStruct74 j G.r, (n : ℝ) * (2 * H) := by
          refine Finset.sum_le_sum fun I _ => ?_
          have hI : (I.1.card : ℝ) < j := by exact_mod_cast I.2.2
          have h1 : |(j : ℝ) - I.1.card| ≤ n := abs_le.2 ⟨by linarith, by linarith⟩
          have hw := abs_le.1 (fl.core_arithmetic_le_lem_4040 I)
          have h3 : G.ℓ * I.1.card ≤ H := le_trans (mul_le_mul_of_nonneg_left (hcard0 I) h_step_hyp_7750) h_step_hyp_19148
          have h4 : 0 ≤ G.ℓ * I.1.card := mul_nonneg h_step_hyp_7750 (Nat.cast_nonneg _)
          have h2 : |fl.wt I - G.ℓ * I.1.card| ≤ 2 * H := abs_le.2 ⟨by linarith, by linarith⟩
          rw [abs_mul]
          exact mul_le_mul h1 h2 (abs_nonneg _) (Nat.cast_nonneg _)
      _ = (Fintype.card (CardStruct74 j G.r) : ℝ) * ((n : ℝ) * (2 * H)) := by simp
      _ ≤ ((G.r + 1) ^ n : ℕ) * ((n : ℝ) * (2 * H)) := by gcongr
      _ = ((n * (G.r + 1) ^ n : ℕ) : ℝ) * (2 * H) := by push_cast; ring
  have h_step_hyp_30756 : ∀ o : CardStruct74 j G.r → ℕ, ∑ I, o I ≤ S₀ → 4 * |h_eq_hyp_4040 o| ≤ L.U * L.J := by
    intro o ho
    have h_ne_zero_hyp_604 : 0 ≤ ∑ I, (o I : ℝ) * (L.J - fl.wt I) := Finset.sum_nonneg fun I _ =>
      mul_nonneg (Nat.cast_nonneg _) (by linarith [(abs_le.1 (fl.core_arithmetic_le_lem_4040 I)).2])
    have h_step_hyp_9322 : ∑ I, (o I : ℝ) * (L.J - fl.wt I) ≤ ((n * (G.r + 1) ^ n : ℕ) : ℝ) * (L.J + H) := by
      calc ∑ I, (o I : ℝ) * (L.J - fl.wt I) ≤ ∑ I, (o I : ℝ) * (L.J + H) :=
            Finset.sum_le_sum fun I _ => mul_le_mul_of_nonneg_left
              (by linarith [(abs_le.1 (fl.core_arithmetic_le_lem_4040 I)).1]) (Nat.cast_nonneg _)
        _ = ((∑ I, o I : ℕ) : ℝ) * (L.J + H) := by push_cast; rw [Finset.sum_mul]
        _ ≤ ((n * (G.r + 1) ^ n : ℕ) : ℝ) * (L.J + H) := by
            gcongr
            exact_mod_cast ho.trans h_eq_hyp_2056
    have hE := abs_le.1 h_step_hyp_40588
    have hJ1 : (j : ℝ) * L.J ≤ n * L.J := mul_le_mul_of_nonneg_right hjn h_lt_hyp_1466
    have hj0 : 0 ≤ (j : ℝ) * L.J := mul_nonneg (Nat.cast_nonneg _) h_lt_hyp_1466
    have hk : ((n * (G.r + 1) ^ n : ℕ) : ℝ) * H ≤ ((n * (G.r + 1) ^ n : ℕ) : ℝ) * (L.J / 4) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    have core_arithmetic_eq_lem_1694 : (n : ℝ) * L.J ≤ ((n * (G.r + 1) ^ n : ℕ) : ℝ) * L.J :=
      mul_le_mul_of_nonneg_right h_le_hyp_1068 h_lt_hyp_1466
    have prop_fld_1940 : 24 * ((n * (G.r + 1) ^ n : ℕ) : ℝ) * L.J ≤ L.U * L.J :=
      mul_le_mul_of_nonneg_right h_step_hyp_26160 h_lt_hyp_1466
    have mvpoly_poly_ideal_exists_lem_42 : h_eq_hyp_4040 o ≤ L.U * L.J / 4 := by simp only [h_eq_hyp_4040]; linarith
    have hlo : -(L.U * L.J / 4) ≤ h_eq_hyp_4040 o := by simp only [h_eq_hyp_4040]; linarith
    have := abs_le.2 ⟨hlo, mvpoly_poly_ideal_exists_lem_42⟩
    linarith

  have h_step_hyp_1956 : ∀ (a : ℕ) (o : CardStruct74 j G.r → ℕ), ∑ I, o I ≤ S₀ →
      ∑ β : {β // a ≤ rk β}, ord o β.1 ≤ j + S₀ := by
    intro a o ho
    refine (sum_le_lem_156 (fun β => a ≤ rk β) (ord o)).trans ?_
    simp only [Fintype.sum_sum_type, ord, Sum.elim_inl, Sum.elim_inr, Finset.univ_unique,
      Finset.sum_singleton]
    omega
  have polynomial_rings_eq_lem_774 : (c₀ + 3) * (G.r + 1) ^ j ≤ 3 * ((c₀ + 1) * (G.r + 1) ^ n) := by nlinarith
  have norm_le_lem_540 : 3 ≤ (c₀ + 3) * (G.r + 1) ^ j := by
    have : 1 ≤ (G.r + 1) ^ j := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have hq3 : n * (G.r + 1) ^ n ≤ n * ((c₀ + 1) * (G.r + 1) ^ n) :=
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
  have hq4 : (c₀ + 1) * (G.r + 1) ^ n ≤ n * ((c₀ + 1) * (G.r + 1) ^ n) :=
    Nat.le_mul_of_pos_left _ hn
  have h_le_hyp_10880 : c₁ + 8 * S₀ + 10 ≤ L.U := by
    have h2 : 1 ≤ (c₀ + 1) * (G.r + 1) ^ n := Nat.one_le_iff_ne_zero.2 (by positivity)
    have h5 : 100 * (n * (n * ((c₀ + 1) * (G.r + 1) ^ n))) ≤ L.U := by
      refine le_trans (le_of_eq ?_) h_step_hyp_51620; ring
    have core_arithmetic_eq_lem_23628 : n * ((c₀ + 1) * (G.r + 1) ^ n) ≤ n * (n * ((c₀ + 1) * (G.r + 1) ^ n)) :=
      Nat.le_mul_of_pos_left _ hn
    simp only [c₁]
    omega
  have h_card_lt_hyp : ∀ (a : ℕ) (o : CardStruct74 j G.r → ℕ), (∀ I, o I ≤ j) → ∑ I, o I ≤ S₀ →
      L.ConvexMeasureNs326 submoduleDef_176 (fun β : {β // a ≤ rk β} => ord o β.1) (h_eq_hyp_4040 o) (IsPrimeAbsPrimeEqPred o) := by
    intro a o hle ho
    refine ⟨?_, h_eq_hyp_6070, ?_, ?_, h_step_hyp_30756 o ho, ?_⟩
    · rw [Fintype.card_finset, Fintype.card_fin]; omega
    · rintro ⟨⟨⟩ | I, _⟩
      · exact hj
      · exact (hle I).trans hj
    · have := h_step_hyp_1956 a o ho
      nlinarith
    · have : IsPrimeAbsPrimeEqPred o ≤ c₁ + 8 * S₀ := by simp only [IsPrimeAbsPrimeEqPred]; omega
      omega

  have core_arithmetic_exists_lem_630 : ∀ (a : ℕ) (I : CardStruct74 j G.r) (o : CardStruct74 j G.r → ℕ), fl.rank I = a → o I ≠ 0 →
      (∀ I', fl.rank I' < a → o I' = 0) → (∀ I', o I' ≤ j) → ∑ I', o I' ≤ S₀ →
      L.MatrixLinearNs1664 submoduleDef_176 (fun β : {β // a ≤ rk β} => W β.1) (fun β => ord o β.1) (h_eq_hyp_4040 o) (IsPrimeAbsPrimeEqPred o) →
      L.MatrixLinearNs1664 submoduleDef_176 (fun β : {β // a ≤ rk β} => W β.1)
        (fun β => ord (Function.update o I (o I - 1)) β.1)
        (h_eq_hyp_4040 (Function.update o I (o I - 1))) (IsPrimeAbsPrimeEqPred (Function.update o I (o I - 1))) := by
    intro a I o h_integrable_hyp_130 hI0 polynomial_rings_le_of_mvpoly_poly_lem_152 hle hsum hS
    let α : {β // a ≤ rk β} := ⟨Sum.inr I, show a ≤ fl.rank I by omega⟩
    have hw := abs_le.1 (fl.core_arithmetic_le_lem_4040 I)
    have h_le_hyp_11368 : (L.U : ℝ) ^ 15 * L.x ≤ L.J - fl.wt I - (4 * G.r + 6) * L.x := by linarith
    have h_le_hyp_9630 : 0 ≤ (4 * (G.r : ℝ) + 6) * L.x := by positivity
    have h_mem_hyp_2592 : L.J - fl.wt I - (4 * G.r + 6) * L.x ≤ 2 * L.J := by linarith
    have hlh : logHeightFinrankDef_2 (fl.step I) ≤ L.J := by
      have h1 : logHeightFinrankDef_2 (fl.step I) ≤ H := by
        unfold WittSubspaceNs70.logHeightFinrankDef_2
        rw [Real.log_le_iff_le_exp (by positivity)]
        exact max_le (Real.one_le_exp h_ne_zero_hyp_280) (fl.core_arithmetic_ne_lem_160 I).2
      linarith
    have h_step_hyp_9872 : ∀ N : ℤ, |(N : ℝ)| ≤ Real.exp (L.J - fl.wt I - (4 * G.r + 6) * L.x) →
        ∃ F : Finset (Fin G.r) → ℤ, (∀ l, |(F l : ℝ)| * Real.exp (5 * L.x) ≤ Real.exp (submoduleDef_176 l)) ∧
          ∀ β : {β // a ≤ rk β}, sum_eq_lem_32 (fun β : {β // a ≤ rk β} => W β.1) β F =
            if α = β then N * fl.step I else 0 := by
      intro N hN
      obtain ⟨c, zmodDef_48, sumDef_264, h_step_hyp_34514, h_step_hyp_63314⟩ := fl.shift I N
      refine ⟨c, fun l => ?_, fun β => ?_⟩
      · have hB : |(N : ℝ)| * Real.exp (fl.wt I) + Real.exp H ≤
            Real.exp (L.J - (4 * G.r + 5) * L.x) := by
          have h1 : |(N : ℝ)| * Real.exp (fl.wt I) ≤ Real.exp (L.J - (4 * G.r + 6) * L.x) := by
            calc |(N : ℝ)| * Real.exp (fl.wt I)
                ≤ Real.exp (L.J - fl.wt I - (4 * G.r + 6) * L.x) * Real.exp (fl.wt I) := by
                  gcongr
              _ = Real.exp (L.J - (4 * G.r + 6) * L.x) := by rw [← Real.exp_add]; ring_nf
          have h2 : Real.exp H ≤ Real.exp (L.J - (4 * G.r + 6) * L.x) :=
            Real.exp_le_exp.2 (by linarith)
          have h3 : (2 : ℝ) ≤ Real.exp L.x := by linarith [Real.add_one_le_exp L.x]
          calc |(N : ℝ)| * Real.exp (fl.wt I) + Real.exp H
              ≤ 2 * Real.exp (L.J - (4 * G.r + 6) * L.x) := by linarith
            _ ≤ Real.exp L.x * Real.exp (L.J - (4 * G.r + 6) * L.x) := by gcongr
            _ = Real.exp (L.J - (4 * G.r + 5) * L.x) := by rw [← Real.exp_add]; ring_nf
        have hl : (l.card : ℝ) ≤ G.r := by
          have := Finset.card_le_univ l
          rw [Fintype.card_fin] at this
          exact_mod_cast this
        have h_step_hyp_15620 : L.x * l.card ≤ L.x * G.r := mul_le_mul_of_nonneg_left hl hx0
        calc |(c l : ℝ)| * Real.exp (5 * L.x)
            = |(c l : ℝ)| * Real.exp (G.ℓ * l.card) * Real.exp (5 * L.x - G.ℓ * l.card) := by
              rw [mul_assoc, ← Real.exp_add]; ring_nf
          _ ≤ Real.exp (L.J - (4 * G.r + 5) * L.x) * Real.exp (5 * L.x - G.ℓ * l.card) := by
              gcongr
              exact (h_step_hyp_63314 l).trans hB
          _ = Real.exp (L.J - (4 * G.r + 5) * L.x + (5 * L.x - G.ℓ * l.card)) :=
              (Real.exp_add _ _).symm
          _ ≤ Real.exp (submoduleDef_176 l) := by
              refine Real.exp_le_exp.2 ?_
              simp only [submoduleDef_176, IsMatrixLinearIffPred80]
              nlinarith
      · rcases β with ⟨⟨⟩ | I', hβ⟩
        · have coeff_ne_zero_of_val_lem : α ≠ ⟨Sum.inl (), hβ⟩ := fun h => by
            have := congrArg Subtype.val h
            simp [α] at this
          simp only [coeff_ne_zero_of_val_lem, ↓reduceIte]
          change sum_eq_lem_32 W (Sum.inl ()) c = 0
          rw [hWl, zmodDef_48]
        · change sum_eq_lem_32 W (Sum.inr I') c = _
          rw [hWr]
          by_cases h_step_hyp_47430 : I' = I
          · subst h_step_hyp_47430
            simp [α, sumDef_264]
          · have coeff_ne_zero_of_val_lem : α ≠ ⟨Sum.inr I', hβ⟩ := fun h => by
              have := congrArg Subtype.val h
              simp only [α, Sum.inr.injEq] at this
              exact h_step_hyp_47430 this.symm
            simp only [coeff_ne_zero_of_val_lem, ↓reduceIte]
            refine h_step_hyp_34514 I' (lt_of_le_of_ne ?_ fun h => h_step_hyp_47430 (fl.rank_inj h).symm)
            have : a ≤ fl.rank I' := hβ
            omega
    have h_step_hyp_52434 := h_step_hyp_23044 L hL hF.base.1 submoduleDef_176 (fun β : {β // a ≤ rk β} => W β.1)
      (fun β => ord o β.1) α (fl.step I) (L.J - fl.wt I - (4 * G.r + 6) * L.x) (h_eq_hyp_4040 o) (IsPrimeAbsPrimeEqPred o)
      (h_card_lt_hyp a o hle hsum) (by rw [Fintype.card_finset, Fintype.card_fin]; omega)
      (by have := h_step_hyp_1956 a o hsum; nlinarith) hI0 (fl.core_arithmetic_ne_lem_160 I).1 hlh h_le_hyp_11368 h_mem_hyp_2592 h_step_hyp_9872 hS
    have h_coeff_eq_hyp_48 := ((h_step_hyp_52974 L hL _ _ _ _ _).2 h_step_hyp_52434).2.1
    have h_step_hyp_30152 : Function.update (fun β : {β // a ≤ rk β} => ord o β.1) α
        ((fun β : {β // a ≤ rk β} => ord o β.1) α - 1) =
        fun β => ord (Function.update o I (o I - 1)) β.1 := by
      funext ⟨β, hβ⟩
      rcases β with ⟨⟩ | I'
      · have coeff_ne_zero_of_val_lem : (⟨Sum.inl (), hβ⟩ : {β // a ≤ rk β}) ≠ α := fun h => by
          have := congrArg Subtype.val h
          simp [α] at this
        rw [Function.update_of_ne coeff_ne_zero_of_val_lem]
        rfl
      · by_cases h_step_hyp_47430 : I' = I
        · subst h_step_hyp_47430
          simp [α, ord]
        · have coeff_ne_zero_of_val_lem : (⟨Sum.inr I', hβ⟩ : {β // a ≤ rk β}) ≠ α := fun h => by
            have := congrArg Subtype.val h
            simp only [α, Sum.inr.injEq] at this
            exact h_step_hyp_47430 this
          rw [Function.update_of_ne coeff_ne_zero_of_val_lem]
          simp [ord, Function.update_of_ne h_step_hyp_47430]
    rw [h_step_hyp_30152] at h_coeff_eq_hyp_48
    have hs1 := sum_eq_lem_56 o I (o I - 1) (fun k _ => k)
    have det_eq_lem_132 := sum_eq_lem_56 o I (o I - 1) (fun k I' => (k : ℝ) * (L.J - fl.wt I'))
    have hcast : ((o I - 1 : ℕ) : ℝ) = (o I : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      simp
    rw [hcast] at det_eq_lem_132
    refine ((h_step_hyp_52974 L hL _ _ _ _ _).2 h_coeff_eq_hyp_48).1 _ _ ?_ ?_
    · simp only [h_eq_hyp_4040]
      linarith
    · simp only [IsPrimeAbsPrimeEqPred]
      omega
  let Inv : ℕ → (CardStruct74 j G.r → ℕ) → Prop := fun a o =>
    (∀ I', fl.rank I' < a → o I' = 0) ∧ (∀ I', o I' ≤ j) ∧ ∑ I', o I' ≤ S₀ ∧
      L.MatrixLinearNs1664 submoduleDef_176 (fun β : {β // a ≤ rk β} => W β.1) (fun β => ord o β.1) (h_eq_hyp_4040 o) (IsPrimeAbsPrimeEqPred o)
  have h_step_hyp_30010 : ∀ a I o, fl.rank I = a → o I ≠ 0 → Inv a o →
      Inv a (Function.update o I (o I - 1)) := by
    rintro a I o h_integrable_hyp_130 hI0 ⟨polynomial_rings_le_of_mvpoly_poly_lem_152, hle, hsum, hS⟩
    refine ⟨fun I' hI' => ?_, fun I' => ?_, ?_, core_arithmetic_exists_lem_630 a I o h_integrable_hyp_130 hI0 polynomial_rings_le_of_mvpoly_poly_lem_152 hle hsum hS⟩
    · by_cases h : I' = I
      · subst h
        omega
      · rw [Function.update_of_ne h]
        exact polynomial_rings_le_of_mvpoly_poly_lem_152 I' hI'
    · by_cases h : I' = I
      · subst h
        rw [Function.update_self]
        exact (Nat.sub_le _ _).trans (hle _)
      · rw [Function.update_of_ne h]
        exact hle I'
    · have := sum_eq_lem_56 o I (o I - 1) (fun k _ => k)
      omega
  have h_step_hyp_28920 : ∀ a I (k : ℕ) o, fl.rank I = a → o I = k → Inv a o →
      Inv a (Function.update o I 0) := by
    intro a I k
    induction k with
    | zero =>
      intro o _ hk h
      rwa [Function.update_eq_self_iff.2 hk.symm]
    | succ k ih =>
      intro o h_integrable_hyp_130 hk h
      have h1 := h_step_hyp_30010 a I o h_integrable_hyp_130 (by omega) h
      have h2 := ih _ h_integrable_hyp_130 (by simp [hk]) h1
      rwa [Function.update_idem] at h2

  let h_step_hyp_24424 : CardStruct74 j G.r → ℕ := fun I => j - I.1.card
  have hD0 : ∑ x : {I : Finset (Fin G.r) // I ⊆ Finset.univ},
      ((j - x.1.card : ℕ) : ℝ) * IsMatrixLinearIffPred80 L.J (G.ℓ + 4 * L.x) x.1 ≤ h_eq_hyp_4040 h_step_hyp_24424 := by
    rw [← Fintype.sum_of_injective polynomial_rings_eq_lem_4394 hrows
      (fun β => ((j - (polynomial_rings_eq_lem_4394 β).1.card : ℕ) : ℝ) * IsMatrixLinearIffPred80 L.J (G.ℓ + 4 * L.x) (polynomial_rings_eq_lem_4394 β).1) _
      (fun x hx => by simp [witt_subspace_eq_zero_lem_174 x hx]) (fun _ => rfl)]
    have hinl : ∑ u : Unit, ((j - (polynomial_rings_eq_lem_4394 (Sum.inl u)).1.card : ℕ) : ℝ) *
        IsMatrixLinearIffPred80 L.J (G.ℓ + 4 * L.x) (polynomial_rings_eq_lem_4394 (Sum.inl u)).1 = j * L.J := by
      simp [polynomial_rings_eq_lem_4394, IsMatrixLinearIffPred80]
    rw [Fintype.sum_sum_type, hinl]
    simp only [h_eq_hyp_4040, E₀, h_step_hyp_24424]
    rw [add_assoc, ← Finset.sum_add_distrib]
    refine add_le_add le_rfl (Finset.sum_le_sum fun I _ => ?_)
    have hI : I.1.card ≤ j := I.2.2.le
    have hI' : (I.1.card : ℝ) ≤ j := by exact_mod_cast hI
    have h0 : 0 ≤ ((j : ℝ) - I.1.card) * (L.x * I.1.card) :=
      mul_nonneg (by linarith) (mul_nonneg hx0 (Nat.cast_nonneg _))
    simp only [polynomial_rings_eq_lem_4394, Sum.elim_inr, IsMatrixLinearIffPred80]
    rw [Nat.cast_sub hI]
    nlinarith
  have init : Inv 0 h_step_hyp_24424 := by
    refine ⟨fun I h => absurd h (Nat.not_lt_zero _), fun I => Nat.sub_le _ _, le_rfl, ?_⟩
    have h0 := ((h_step_hyp_52974 L hL _ _ _ _ _).2 h_eq_hyp_8672).2.2.2.1 (Subtype.val : {β // 0 ≤ rk β} → _)
      Subtype.val_injective (fun β hβ => absurd ⟨⟨β, Nat.zero_le _⟩, rfl⟩ hβ)
    have h_step_hyp_30152 : ((fun I : {I : Finset (Fin G.r) // I ⊆ Finset.univ} => j - I.1.card) ∘ polynomial_rings_eq_lem_4394) ∘
        (Subtype.val : {β // 0 ≤ rk β} → _) = fun β => ord h_step_hyp_24424 β.1 := by
      funext ⟨β, _⟩
      rcases β with ⟨⟩ | I <;> simp [polynomial_rings_eq_lem_4394, ord, h_step_hyp_24424]
    rw [h_step_hyp_30152] at h0
    refine ((h_step_hyp_52974 L hL _ _ _ _ _).2 h0).1 _ _ hD0 ?_
    change _ ≤ c₁ + 8 * (S₀ - S₀)
    rw [Nat.sub_self, Nat.mul_zero, Nat.add_zero]
  have hout : ∀ a, a ≤ M → ∃ o, Inv a o := by
    intro a
    induction a with
    | zero => exact fun _ => ⟨h_step_hyp_24424, init⟩
    | succ a ih =>
      intro ha
      obtain ⟨o, ho⟩ := ih (by omega)
      obtain ⟨o', ho', hzero'⟩ : ∃ o', Inv a o' ∧ ∀ I, fl.rank I = a → o' I = 0 := by
        by_cases hex : ∃ I, fl.rank I = a
        · obtain ⟨I, hI⟩ := hex
          refine ⟨_, h_step_hyp_28920 a I _ o hI rfl ho, fun I' hI' => ?_⟩
          have : I' = I := fl.rank_inj (hI'.trans hI.symm)
          subst this
          simp
        · exact ⟨o, ho, fun I hI => absurd ⟨I, hI⟩ hex⟩
      obtain ⟨polynomial_rings_le_of_mvpoly_poly_lem_152, hle, hsum, hS⟩ := ho'
      refine ⟨o', fun I hI => ?_, hle, hsum, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hI with h | h
        · exact polynomial_rings_le_of_mvpoly_poly_lem_152 I h
        · exact hzero' I h
      · let f : {β // a + 1 ≤ rk β} → {β // a ≤ rk β} := fun β => ⟨β.1, by have := β.2; omega⟩
        have hf : Function.Injective f := fun β β' h => Subtype.ext (congrArg Subtype.val h :)
        refine ((h_step_hyp_52974 L hL _ _ _ _ _).2 hS).2.2.2.1 f hf ?_
        rintro ⟨⟨⟩ | I, hβ⟩ hn
        · exact absurd ⟨⟨Sum.inl (), show a + 1 ≤ M by omega⟩, rfl⟩ hn
        · by_cases h : a + 1 ≤ fl.rank I
          · exact absurd ⟨⟨Sum.inr I, h⟩, rfl⟩ hn
          · have : a ≤ fl.rank I := hβ
            exact hzero' I (by omega)
  obtain ⟨o, polynomial_rings_le_of_mvpoly_poly_lem_152, hle, hsum, hS⟩ := hout M le_rfl
  have h_le_hyp_1724 : ∀ I, o I = 0 := fun I => polynomial_rings_le_of_mvpoly_poly_lem_152 I (hM I)
  let f : Unit → {β // M ≤ rk β} := fun _ => ⟨Sum.inl (), le_rfl⟩
  have hfin := ((h_step_hyp_52974 L hL _ _ _ _ _).2 hS).2.2.2.1 f (fun _ _ _ => rfl) (by
    rintro ⟨⟨⟩ | I, hβ⟩ hn
    · exact absurd ⟨(), rfl⟩ hn
    · exact h_le_hyp_1724 I)
  have h_le_hyp_11578 : (fun β : {β // M ≤ rk β} => W β.1) ∘ f = fun _ : Unit => absProdMatrixDef G.s ∅ := by
    funext _ J
    exact h_prod_ne_zero_hyp_6 J
  rw [h_le_hyp_11578] at hfin
  refine ((h_step_hyp_52974 L hL _ _ _ _ _).2 hfin).1 _ _ ?_ ?_
  · simp only [h_eq_hyp_4040, h_le_hyp_1724, Nat.cast_zero, zero_mul, Finset.sum_const_zero, add_zero]
    linarith [fl.total]
  · have h1 : IsPrimeAbsPrimeEqPred o ≤ c₁ + 8 * S₀ := by simp only [IsPrimeAbsPrimeEqPred]; omega
    have h2 : 12 * n * (c₀ + 1) * (G.r +     1) ^ n = 12 * (n * ((c₀ + 1) * (G.r + 1) ^ n)) := by
      ring
    simp only [c₁] at h1
    omega

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
