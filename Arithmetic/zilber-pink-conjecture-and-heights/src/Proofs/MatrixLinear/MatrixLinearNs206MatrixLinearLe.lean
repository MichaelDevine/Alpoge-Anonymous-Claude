import Proofs.AbelianHeights.MatrixLinearNs206DerivEqMvpoly

set_option autoImplicit false
noncomputable section
namespace ArtinGaloisNs298.MatrixLinearNs206
open MatrixLinearNs2372 OptimalSubvarieties MatrixLinearNs2372.CurveReduction
open CoreArithmeticNs1418 (ContainsSpecialLinear absDef_436 E Le)
open OptimalSubvarieties.MatrixLinearNs1842 (AlgClosureLoc10 ht discrFinrankLogDef_6 ConvexMeasureNs1494)
open OptimalSubvarieties.MatrixLinearNs1842.MatrixLinearNs796

section
variable {γ γ' ν Φ F : Type} [Fintype γ] [Fintype γ'] [Fintype ν] [Fintype Φ] [Field F] {X Y Y' : ℕ} {κ : γ → F} {x : ν → F}
theorem matrix_linear_le_lem_1718 {κ' : γ' → F} (l : Y ≤ Y') (hκ : Set.range κ ⊆ Set.range κ') : artinGaloisDef_1596 Y' κ' x ≤ artinGaloisDef_1596 Y κ x :=
  fun _ h => matrix_linear_mem_lem_230 h l hκ id
omit [Fintype γ] [Fintype γ'] [Field F] in
theorem matrix_linear_iff_lem_120 (κ : γ → F) (η : γ' → F) : Set.range κ ⊆ Set.range (Sum.elim κ η) := fun _ ⟨i, e⟩ => ⟨.inl i, e⟩
omit [Fintype γ] [Fintype γ'] [Field F] in
theorem core_arithmetic_le_lem_14 (κ : γ → F) (η : γ' → F) : Set.range η ⊆ Set.range (Sum.elim κ η) := fun _ ⟨i, e⟩ => ⟨.inr i, e⟩
theorem finrank_eq_lem_170 [CharZero F] {y : Φ → F} (h : AbelianHeightsNs16 X Y (Sum.elim κ (Sum.elim x y)))
    (inj : ∀ φ, Sum.elim (0 : ν → F) φ ∈ artinGaloisDef_1596 (absDef_436 4 X) κ (Sum.elim x y) → φ = 0) :
    Module.finrank F (artinGaloisDef_1596 (absDef_436 4 X) κ (Sum.elim x y)) = Module.finrank F (artinGaloisDef_1596 (absDef_436 4 X) κ x) := by
  have r : ∀ v ∈ artinGaloisDef_1596 (absDef_436 4 X) κ (Sum.elim x y), v ∘ .inl ∈ artinGaloisDef_1596 (absDef_436 4 X) κ x := fun v h => by
    have := matrix_linear_mem_lem_230 h le_rfl subset_rfl Sum.inl
    rwa [Sum.elim_comp_inl] at this
  let f : artinGaloisDef_1596 (absDef_436 4 X) κ (Sum.elim x y) →ₗ[F] artinGaloisDef_1596 (absDef_436 4 X) κ x :=
    ⟨⟨fun v => ⟨v.1 ∘ .inl, r _ v.2⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  refine (LinearEquiv.ofBijective f ⟨(injective_iff_map_eq_zero f).2 fun v e => ?_, fun w => ?_⟩).finrank_eq
  · have e' : v.1 = Sum.elim (0 : ν → F) (v.1 ∘ .inr) := funext (Sum.rec (congrFun (congrArg Subtype.val e)) fun _ => rfl)
    exact Subtype.ext (e'.trans (by rw [inj (v.1 ∘ .inr) (by rw [← e']; exact v.2)]; exact Sum.elim_zero_zero))
  · obtain ⟨φ, a⟩ := h.abelian_heights_exists_lem_168 w.2
    exact ⟨⟨_, matrix_linear_le_lem_1718 h.le subset_rfl a⟩, rfl⟩
end

theorem witt_subspace_le_lem_306 {X K j K' : ℕ} {h S B : ℝ} (hX : ContainsSpecialLinear X) (a : h ≤ absDef_436 K (absDef_436 j X) * S) (b : S ≤ absDef_436 3 X * B) (constantZero : 0 ≤ B)
    (l : K + j + 4 ≤ K') : h ≤ absDef_436 K' X * B := by
  have : absDef_436 K (absDef_436 j X) * absDef_436 3 X ≤ absDef_436 K' X := ((Le.mul (j := K + j + 3) (fun _ => (CoreArithmeticNs1418.abs_le_lem_1250 _ _ _).trans_le
    (CoreArithmeticNs1418.core_arithmetic_le_lem_1846 (by omega) X)) fun _ => CoreArithmeticNs1418.core_arithmetic_le_lem_1846 (by omega) X) hX).trans (CoreArithmeticNs1418.core_arithmetic_le_lem_1846 l X)
  refine (a.trans (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg _))).trans ?_
  rw [← mul_assoc, ← Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 this) constantZero

theorem matrix_linear_eq_zero_of_finrank_submodule_lem_2 {g r M n : ℕ} {k : AlgClosureLoc10} {X α : Type} [Fintype X] {D : CoreArithmeticNs2664 g r M k X α} {W : Submodule k (D.matrixLinearDef_1086 → k)}
    {d : Fin n → D.matrixLinearDef_1086 → k} (hn : n = Module.finrank k W) (hd : ∀ i, d i ∈ W) (b : D.PolynomialRingsNs852 d) {u} (hu : u ∈ W)
    (h0 : ∀ p, u (D.c₀, .inl p) = 0) : u = 0 := by
  obtain ⟨I, hI⟩ := b
  let f : W →ₗ[k] Fin n → k := ⟨⟨fun v j => D.towerBound v (I j), fun _ _ => funext fun j => by
    simp [CoreArithmeticNs2664.towerBound, mul_add, Finset.sum_add_distrib]⟩, fun _ _ => funext fun j => by
      simp [CoreArithmeticNs2664.towerBound, Finset.mul_sum, mul_left_comm]⟩
  have := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := f) (by rw [← hn, Module.finrank_fin_fun])).2
    fun w => ⟨∑ i, w i • ⟨d i, hd i⟩, funext fun j => by
      have : ∀ i, f ⟨d i, hd i⟩ j = (1 : Matrix _ _ k) j i := congrFun (congrFun hI j)
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, this]
      simp [Matrix.one_apply]⟩
  exact congrArg Subtype.val ((injective_iff_map_eq_zero f).1 this ⟨u, hu⟩ (funext fun j => by simp [f, CoreArithmeticNs2664.towerBound, h0]))

attribute [local irreducible] CoreArithmeticNs1418.E CoreArithmeticNs1418.absDef_436 in
theorem matrix_linear_prop_of_matrix_lem (matrixMatrixDef_250 : H.MvpolyPolyInfPlaceStruct4 (absDef_436 20)) (t0 : IsMatrixLinearExistsPred460) (core_arithmetic_le_lem_2850 : IsCardLePred50) (t2 : IsSumExistsPred26) (en : IsPolynomialRingsEqPred1350) (polynomialRingsDef_692 : ArtinDedekindLSeries) (artin_galois_le_lem_2234 : MatrixLinearStruct122) : IsPolynomialRingsLePred174 := by
  intro g r M k _ X α _ _ _ _ D N _ ok _ t hW
  obtain ⟨p1, p2, -⟩ := det_lt_of_coprime_lem k hW
  have core_arithmetic_ne_zero_lem_70 : (1 : ℝ) ≤ Module.finrank ℚ k := Nat.one_le_cast.2 Module.finrank_pos
  have hN := ok.matrix_linear_mem_of_mvpoly_poly_lem_134
  have c0 := ok.card
  have c1 : Fintype.card D.Φ ≤ Fintype.card D.matrixLinearDef_1086 :=
    Fintype.card_le_of_injective (Prod.map id .inr) (Function.injective_id.prodMap Sum.inr_injective)
  have c2 : Fintype.card (tensorLiouvilleDef_74 g r M) + Fintype.card X ≤ Fintype.card D.matrixLinearDef_1086 :=
    Fintype.card_sum.ge.trans (Fintype.card_le_of_injective _ (Prod.mk_right_injective D.c₀))
  have matrix_linear_eq_lem_12938 : Fintype.card (α ⊕ Option (Fin 4 × MatrixLinearNs1568 g M)) ≤ Fintype.card (α ⊕ MatrixLinearNs1620 g r M X) := Fintype.card_le_of_injective
    (Sum.map id fun j => .inl (none, true, j)) (Function.injective_id.sumMap fun _ _ e => by simpa using e)
  obtain ⟨n, hn⟩ : ∃ n, n = absDef_436 9 N := ⟨_, rfl⟩
  have CoreArithmeticNs3504 : N ≤ n := hn ▸ CoreArithmeticNs1418.core_arithmetic_le_lem_5336 9 N
  have matrixLinearDef_1292 : ∀ {X : ℕ} {a b B : ℝ}, n ≤ X → a + (discrFinrankLogDef_6 k + t + Module.finrank ℚ k) ≤ B → 0 ≤ B → b ≤ absDef_436 9 N * B →
      a + b + (discrFinrankLogDef_6 k + t + Module.finrank ℚ k) ≤ absDef_436 3 X * B := fun {X a b B} l h1 h2 h3 => by
    have : ((1 + n : ℕ) : ℝ) ≤ absDef_436 3 X := Nat.cast_le.2 ((show Le 3 X (1 + n) by with_reducible_and_instances repeat' first | exact .coreArithmeticDef_56 le_rfl | exact .coreArithmeticDef_56 ‹_› | apply Le.add | apply Le.mul | apply Le.pow | exact .core_arithmetic_eq_lem_126 (by omega)) ((hN.mono CoreArithmeticNs3504).mono l))
    rw [← hn] at h3
    push_cast at this
    nlinarith
  have key : ∀ ρ (γ : Type) [Fintype γ] (κ : γ → k) P, Set.range D.PolynomialRingsStruct14 ⊆ Set.range κ → Fintype.card γ + ρ * (2 * N) ≤ n →
      n ≤ P → Module.finrank k (artinGaloisDef_1596 P κ D.x) < ρ →
      ht D.x ≤ absDef_436 (absDef_436 (99 * ρ) n) P * (ht κ + (discrFinrankLogDef_6 k + t + Module.finrank ℚ k)) := by
    intro ρ
    induction ρ with
    | zero => exact fun _ _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)
    | succ ρ ih =>
    intro γ _ κ P hκ h_step_hyp_18350 IsPrimeCardLePred rk
    rw [Nat.succ_mul] at h_step_hyp_18350
    have sum_le_lem_288 := CoreArithmeticNs1418.core_arithmetic_le_lem_5336 (99 * ρ) n
    rw [mul_add 99, mul_one, add_comm _ 99, ← CoreArithmeticNs1418.abs_le_lem_1250]
    generalize absDef_436 (99 * ρ) n = a at ih sum_le_lem_288 ⊢
    generalize ρ * (2 * N) = m at ih h_step_hyp_18350
    have fin : ∀ (γ : Type) [Fintype γ] (κ : γ → k) P (W : Submodule k _) δ Δ φ₀, Set.range D.PolynomialRingsStruct14 ⊆ Set.range κ →
        Set.range (D.towerBound δ) ∪ Set.range (D.absDef_14 δ φ₀ D.c₀) ⊆ Set.range κ → Fintype.card γ + m + N ≤ n → n ≤ P →
        Module.finrank k W < ρ + 1 → artinGaloisDef_1596 P κ D.x ≤ W → δ ∈ W → δ ≠ 0 → D.MatrixLinearNs1736 δ Δ →
        (∀ φ, Sum.elim δ φ ∈ artinGaloisDef_1596 P κ (Sum.elim D.x (D.artin_galois_prop_of_ideal_lem_22 δ)) → φ = φ₀) →
        ht D.x ≤ absDef_436 (a + 4 + 44 * 2 ^ n) P * (ht κ + (discrFinrankLogDef_6 k + t + Module.finrank ℚ k)) := by
      intro γ _ κ P W δ Δ φ₀ h1 h2 h3 h4 h5 core_arithmetic_eq_lem_23628 h7 h_dvd_hyp_98 h_eq_hyp_32 un
      have cc : Fintype.card (γ ⊕ D.matrixLinearDef_1086 ⊕ D.Φ) ≤ n := by rw [Fintype.card_sum, Fintype.card_sum]; omega
      obtain ⟨X, x1, core_arithmetic_le_lem_5742, s⟩ := matrix_linear_le_lem_32 (Sum.elim κ (Sum.elim D.x (D.artin_galois_prop_of_ideal_lem_22 δ))) 0 ((hN.mono CoreArithmeticNs3504).mono h4) (cc.trans h4)
      have l := x1.trans (CoreArithmeticNs1418.core_arithmetic_le_lem_5336 4 X)
      rcases ((matrix_linear_le_lem_1718 l subset_rfl).trans core_arithmetic_eq_lem_23628).eq_or_lt with e | e
      · obtain ⟨φ, b⟩ := s.abelian_heights_exists_lem_168 (e.ge h7)
        obtain rfl := un φ (matrix_linear_le_lem_1718 l subset_rfl b)
        exact absurd (en _ _ _ k _ _ _ D N κ ok h1 X _ δ Δ φ (hn ▸ h4.trans x1) s h_eq_hyp_32 h2 b) h_dvd_hyp_98
      · have := Submodule.finrank_lt_finrank_of_lt e
        refine (ih γ κ _ h1 (by omega) (h4.trans l) (by omega)).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_)
          (by linarith [matrix_linear_exists_lem_1318 κ]))
        rw [CoreArithmeticNs1418.abs_le_lem_1250, ← CoreArithmeticNs1418.abs_le_lem_1250 (a + 4)]
        exact CoreArithmeticNs1418.abs_le_lem_1406 _ (core_arithmetic_le_lem_5742.trans (CoreArithmeticNs1418.core_arithmetic_le_lem_1846 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right two_pos cc)) P))
    obtain ⟨b, hb⟩ : ∃ b, b = (a + 4 + 44 * 2 ^ n + 8 + 99) * (2 ^ n + 1) := ⟨_, rfl⟩
    have matrixLinearDef_184 : a + 4 + 44 * 2 ^ n + 8 + 99 ≤ b := hb ▸ Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have combinatoricsGraphDef_634 : Fintype.card (γ ⊕ D.matrixLinearDef_1086) ≤ n := by rw [Fintype.card_sum]; omega
    refine (coreArithmeticDef_1732 matrixMatrixDef_250 hW (κ := κ) (x := D.x) id (K := b + 17) ((hN.mono CoreArithmeticNs3504).mono IsPrimeCardLePred) combinatoricsGraphDef_634 IsPrimeCardLePred
      (fun v _ e => by simpa using e) fun X Y B x1 s fr hB => ?_).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2
        (CoreArithmeticNs1418.core_arithmetic_le_lem_1846 ((show Le 99 a _ by rw [hb]; with_reducible_and_instances repeat' first | exact .coreArithmeticDef_56 le_rfl | exact .coreArithmeticDef_56 ‹_› | apply Le.add | apply Le.mul | apply Le.pow | exact .core_arithmetic_eq_lem_126 (by omega)) ((hN.mono CoreArithmeticNs3504).mono sum_le_lem_288)) P)) (by linarith [matrix_linear_exists_lem_1318 κ]))
    have prop_fld_2348 := IsPrimeCardLePred.trans x1
    have l := CoreArithmeticNs1418.core_arithmetic_le_lem_5336 4 X
    have WittSubspaceNs1172 : ht κ + 1 ≤ B := by linarith
    have constantZero : 0 ≤ B := by linarith [matrix_linear_exists_lem_1318 κ]
    replace rk := (Submodule.finrank_mono (matrix_linear_le_lem_1718 (x := D.x) (x1.trans l) (subset_refl (Set.range κ)))).trans_lt rk
    have mkPlacedTensor := t0 _ _ _ k _ _ _ D N κ ok hκ X Y (CoreArithmeticNs3504.trans prop_fld_2348) s
    by_cases z : artinGaloisDef_1596 (absDef_436 4 X) κ D.x = ⊥
    · refine ((abelian_heights_le_of_inj_lem (Sum.elim κ D.x) Sum.inr_injective).trans (s.ht .inl fun v core_arithmetic_eq_lem_15176 e => ?_)).trans (mul_le_mul
        (Nat.cast_le.2 (CoreArithmeticNs1418.core_arithmetic_le_lem_1846 (by omega) X)) WittSubspaceNs1172 (by linarith [matrix_linear_exists_lem_1318 (Sum.elim κ D.x ∘ .inl)]) (Nat.cast_nonneg _))
      have e' : v = Sum.elim (0 : γ → k) (v ∘ .inr) := funext (Sum.rec (congrFun e) fun _ => rfl)
      rw [e', show v ∘ .inr = 0 from z.le (matrix_linear_iff_lem_1184.2 (by rw [← e']; exact matrix_linear_le_lem_2098 s.le core_arithmetic_eq_lem_15176))]
      exact Sum.elim_zero_zero
    rcases polynomialRingsDef_692 _ _ _ k _ _ _ D N κ ok hκ _ B z mkPlacedTensor fr WittSubspaceNs1172 with ⟨δ, d1, d2, d3, core_arithmetic_le_lem_3474, combinatorics_graph_eq_lem_3330⟩ | ⟨q, d, d1, d2, d3, core_arithmetic_le_lem_3474⟩
    · obtain ⟨Δ, hΔ⟩ := mkPlacedTensor δ d1
      have z0 : (0 : k) ∈ Set.range (Sum.elim κ (D.artin_galois_prop_of_ideal_lem_22 δ)) := matrix_linear_iff_lem_120 _ _ (hκ ⟨.inr (some (2, D.c₀.1 none)), rfl⟩)
      refine witt_subspace_le_lem_306 s.matrix_linear_mem_of_mvpoly_poly_lem_134 (fin _ (Sum.elim κ (D.artin_galois_prop_of_ideal_lem_22 δ)) _ _ δ Δ 0 (hκ.trans (matrix_linear_iff_lem_120 _ _)) (by
        rw [d3, core_arithmetic_le_lem_3474]; rintro _ (⟨_, rfl⟩ | ⟨_, rfl⟩) <;> exact z0) (by rw [Fintype.card_sum]; omega) (prop_fld_2348.trans l) rk
        (matrix_linear_le_lem_1718 le_rfl (matrix_linear_iff_lem_120 _ _)) d1 d2 hΔ fun φ h => funext fun j => ?_) (by rw [card_sum_le_lem_150]; exact matrixLinearDef_1292 prop_fld_2348 hB constantZero combinatorics_graph_eq_lem_3330) constantZero (by omega)
      have := h _ ((val_iff_lem_398 (.inr (.inr j)) (.inl (.inr j))).mono (le_trans (by norm_num) (s.matrix_linear_mem_of_mvpoly_poly_lem_134.absDef_436 4))) (by simp)
      rw [abelian_heights_eq_lem_1484, deriv_eq_lem_666, deriv_eq_lem_666] at this
      exact (sub_zero _).symm.trans this
    choose Δ hΔ using fun i => mkPlacedTensor _ (d2 i)
    have linear_recurrence_eq_lem_500 := hκ.trans (matrix_linear_iff_lem_120 κ (D.towerBound (d 0)))
    have inj : ∀ φ, Sum.elim (0 : D.matrixLinearDef_1086 → k) φ ∈ artinGaloisDef_1596 (absDef_436 9 (absDef_436 4 X)) (Sum.elim κ (D.towerBound (d 0))) (Sum.elim D.x (D.artin_galois_prop_of_ideal_lem_22 (d 0))) →
        φ = 0 := fun φ h => funext fun j => (mul_eq_zero.1 (congrFun (matrix_linear_eq_zero_of_finrank_submodule_lem_2 d1 d2 d3 (core_arithmetic_le_lem_2850 _ _ _ k _ _ _ D N κ ok hκ _ _ _ _ _ φ
          ((CoreArithmeticNs3504.trans prop_fld_2348).trans l) (by omega) (d2 0) (hΔ 0) (Set.union_subset (matrix_linear_iff_lem_120 _ _) (core_arithmetic_le_lem_14 _ _)) h) fun _ => rfl)
          (j.1, .inr j.2))).resolve_left fun e => Finset.prod_ne_zero_iff.2 (fun o _ => zpow_ne_zero _ (j.1.2 o))
            ((ok.x j.1 (.inr j.2)).symm.trans (congrArg Subtype.val e))
    rw [CoreArithmeticNs1418.abs_le_lem_1250] at inj
    have sqrtNormIntegralDef := prop_fld_2348.trans (CoreArithmeticNs1418.core_arithmetic_le_lem_5336 (9 + 4) X)
    have cc : Fintype.card ((γ ⊕ tensorLiouvilleDef_74 g r M) ⊕ D.matrixLinearDef_1086 ⊕ D.Φ) ≤ n := by
      rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum]; omega
    refine witt_subspace_le_lem_306 s.matrix_linear_mem_of_mvpoly_poly_lem_134 (coreArithmeticDef_1732 matrixMatrixDef_250 hW (κ := Sum.elim κ (D.towerBound (d 0))) (x := Sum.elim D.x (D.artin_galois_prop_of_ideal_lem_22 (d 0))) .inl
      (K := a + 4 + 44 * 2 ^ n + 8) (s.matrix_linear_mem_of_mvpoly_poly_lem_134.absDef_436 (9 + 4)) cc sqrtNormIntegralDef
      (fun v core_arithmetic_eq_lem_15176 e => ?_) fun X' Y' B' core_arithmetic_le_lem_1694 s' fr' hB' => ?_)
      (by rw [card_sum_le_lem_150]; exact matrixLinearDef_1292 prop_fld_2348 hB constantZero core_arithmetic_le_lem_3474) constantZero (by omega)
    · have e' : v = Sum.elim (0 : γ ⊕ tensorLiouvilleDef_74 g r M → k) (Sum.elim (0 : D.matrixLinearDef_1086 → k) (v ∘ .inr ∘ .inr)) :=
        funext (Sum.rec (fun i => congrFun e (.inl i)) (Sum.rec (fun i => congrFun e (.inr i)) fun _ => rfl))
      rw [e', inj (v ∘ .inr ∘ .inr) (matrix_linear_iff_lem_1184.2 (by rw [← e']; exact core_arithmetic_eq_lem_15176)), Sum.elim_zero_zero, Sum.elim_zero_zero]
    have core_arithmetic_le_lem_1308 := core_arithmetic_le_lem_1694.trans (CoreArithmeticNs1418.core_arithmetic_le_lem_5336 4 X')
    have le := matrix_linear_le_lem_1718 (x := D.x) ((CoreArithmeticNs1418.core_arithmetic_le_lem_1846 (by norm_num : 4 ≤ 9 + 4) X).trans core_arithmetic_le_lem_1308) (matrix_linear_iff_lem_120 κ (D.towerBound (d 0)))
    have h_le_hyp_9050 : 0 ≤ B' := by linarith [matrix_linear_exists_lem_1318 (Sum.elim κ (D.towerBound (d 0)))]
    rcases le.eq_or_lt with e | e
    · choose φ hφ using fun i => s'.abelian_heights_exists_lem_168 (e.ge (d2 i))
      replace hφ := fun i => matrix_linear_le_lem_1718 s'.le subset_rfl (hφ i)
      obtain ⟨S, -, hS⟩ := t2 _ _ _ k _ _ _ D N _ ok linear_recurrence_eq_lem_500 _ _ _ (hΔ 0) (core_arithmetic_le_lem_14 _ _) (matrix_linear_le_lem_1718 (hn ▸ sqrtNormIntegralDef.trans core_arithmetic_le_lem_1308) subset_rfl (hφ 0))
      have hγ := artin_galois_le_lem_2234 _ _ _ k _ _ _ D N _ ok linear_recurrence_eq_lem_500 _ B' q d φ (by
        rw [finrank_eq_lem_170 s' fun φ h => inj φ (matrix_linear_le_lem_1718 core_arithmetic_le_lem_1308 subset_rfl h), e, d1]) (fun i => ⟨hφ i, _, hΔ i⟩) d3 (core_arithmetic_le_lem_14 _ _)
        (fun c => funext fun χ => Subtype.ext ((hS c χ).trans (hS _ χ).symm)) fr' (by linarith)
      refine witt_subspace_le_lem_306 s'.matrix_linear_mem_of_mvpoly_poly_lem_134 (fin _ (Sum.elim (Sum.elim κ (D.towerBound (d 0))) (D.absDef_14 (d 0) (φ 0) D.c₀)) _ _ _ _ (φ 0)
        (linear_recurrence_eq_lem_500.trans (matrix_linear_iff_lem_120 _ _)) (Set.union_subset ((core_arithmetic_le_lem_14 _ _).trans (matrix_linear_iff_lem_120 _ _)) (core_arithmetic_le_lem_14 _ _))
        (by rw [Fintype.card_sum, Fintype.card_sum]; omega) (sqrtNormIntegralDef.trans core_arithmetic_le_lem_1308) rk ((matrix_linear_le_lem_1718 le_rfl (matrix_linear_iff_lem_120 _ _)).trans le) (d2 0)
        (fun e => by obtain ⟨I, hI⟩ := d3; simpa [e, CoreArithmeticNs2664.towerBound] using congrFun (congrFun hI 0) 0) (hΔ 0)
        fun ψ h => sub_eq_zero.1 (inj _ ?_)) (by rw [card_sum_le_lem_150]; exact matrixLinearDef_1292 (sqrtNormIntegralDef.trans core_arithmetic_le_lem_1694) hB' h_le_hyp_9050 hγ) h_le_hyp_9050 le_rfl
      convert matrix_linear_le_lem_1718 core_arithmetic_le_lem_1308 subset_rfl (sub_mem (matrix_linear_le_lem_1718 le_rfl (matrix_linear_iff_lem_120 _ _) h) (hφ 0)) using 1
      exact funext (Sum.rec (fun _ => (sub_self _).symm) fun _ => rfl)
    · have := Submodule.finrank_lt_finrank_of_lt e
      exact witt_subspace_le_lem_306 s'.matrix_linear_mem_of_mvpoly_poly_lem_134 (ih _ _ _ linear_recurrence_eq_lem_500 (by rw [Fintype.card_sum]; omega) (sqrtNormIntegralDef.trans core_arithmetic_le_lem_1308) (by omega))
        (hB'.trans (le_mul_of_one_le_left h_le_hyp_9050 (Nat.one_le_cast.2 (le_trans (by norm_num) (s'.matrix_linear_mem_of_mvpoly_poly_lem_134.absDef_436 3))))) h_le_hyp_9050 (by omega)
  have b : 65536 ≤ N := hN
  have mvpoly_poly_eq_lem_1986 : Fintype.card (α ⊕ Option (Fin 4 × MatrixLinearNs1568 g M)) ≤ N := by omega
  have polynomial_rings_eq_lem_4406 : Fintype.card D.matrixLinearDef_1086 + 1 ≤ N := by omega
  have polynomial_rings_eq_lem_3516 : absDef_436 (99 * (Fintype.card D.matrixLinearDef_1086 + 1)) n ≤ E 2 N := by
    rw [hn, CoreArithmeticNs1418.abs_le_lem_1250]
    exact (CoreArithmeticNs1418.core_arithmetic_le_lem_1846 (by omega) N).trans (CoreArithmeticNs1418.abs_le_lem_10 hN (show Fintype.card D.matrixLinearDef_1086 + 2 ≤ N by omega))
  refine (key (Fintype.card D.matrixLinearDef_1086 + 1) _ D.PolynomialRingsStruct14 n subset_rfl (((show Le 9 N _ from .add (.coreArithmeticDef_56 mvpoly_poly_eq_lem_1986) (.mul (.coreArithmeticDef_56 polynomial_rings_eq_lem_4406)
    (.mul .abelian_heights_le_lem_14 (.coreArithmeticDef_56 le_rfl)))) hN).trans hn.ge) le_rfl (Nat.lt_succ_of_le ((Submodule.finrank_le _).trans_eq
    (Module.finrank_fintype_fun_eq_card k)))).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ?_) (by linarith [matrix_linear_exists_lem_1318 D.PolynomialRingsStruct14]))
  exact ((CoreArithmeticNs1418.core_arithmetic_le_lem_1846 polynomial_rings_eq_lem_3516 n).trans (CoreArithmeticNs1418.abs_le_lem_1406 _ ((CoreArithmeticNs1418.core_arithmetic_le_lem_5336 _ n).trans polynomial_rings_eq_lem_3516))).trans_eq (CoreArithmeticNs1418.core_arithmetic_eq_lem_20330 2 N).symm

end ArtinGaloisNs298.MatrixLinearNs206
