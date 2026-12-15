import Proofs.MatrixLinear.MatrixLinearNs1698CoreArithmeticNs3878
import Proofs.CombinatoricsGraph.BCoreArithmeticNs104
import Proofs.CombinatoricsGraph.ICoreArithmeticEq

set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.AbelianHeightsNs384
open Matrix Complex MatrixLinearNs2372 OptimalSubvarieties.MatrixLinearNs1698
open OptimalSubvarieties.MatrixLinearNs1842 (AlgClosureLoc10 absDef_560 WittSubspaceNs1056 IsMvpolyPolyCoeffNeZeroPred CardStruct)
open OptimalSubvarieties.MatrixLinearNs748 (ArtinGaloisNs2632 AbelianHeightsNs24 Le matrixMatrixDef_222 idealDef_4)
open OptimalSubvarieties.B (core_arithmetic_eq_lem_23704 mvpolyPolyDef_182 coeffDef_70 sumDef card_iff_lem_18)

variable {g r M : ℕ}

theorem finrank_le_lem_286 (k : AlgClosureLoc10) [FiniteDimensional ℚ k] {n : ℕ} (n0 : 0 < n) {x : ℂ} (h : x ^ n ∈ k) : ∃ K : AlgClosureLoc10,
    FiniteDimensional ℚ K ∧ k ≤ K ∧ Module.finrank ℚ K ≤ Module.finrank ℚ k * n ∧ x ∈ K := by
  have hp := Polynomial.monic_X_pow_sub_C (⟨_, h⟩ : k) n0.ne'
  have hr : Polynomial.aeval x (Polynomial.X ^ n - Polynomial.C (⟨_, h⟩ : k)) = 0 := by simp
  have hi : IsIntegral k x := ⟨_, hp, hr⟩
  haveI := IntermediateField.adjoin.finiteDimensional hi
  refine ⟨(IntermediateField.adjoin k {x}).restrictScalars ℚ,
    Module.Finite.trans (R := ℚ) k (IntermediateField.adjoin k {x}),
    fun y hy => (IntermediateField.adjoin k {x}).algebraMap_mem ⟨y, hy⟩,
    (Module.finrank_mul_finrank ℚ k (IntermediateField.adjoin k {x})).ge.trans (Nat.mul_le_mul_left _ ?_),
    IntermediateField.mem_adjoin_simple_self k x⟩
  rw [IntermediateField.adjoin.finrank hi]
  exact (Polynomial.natDegree_le_natDegree (minpoly.min k x hp hr)).trans Polynomial.natDegree_X_pow_sub_C.le

theorem log_card_sum_le_lem {ι : Type} (k : AlgClosureLoc10) [FiniteDimensional ℚ k] (γ : ι → ℂ) (N : ℕ)
    (h : ∀ i (K : AlgClosureLoc10), FiniteDimensional ℚ K → k ≤ K → ∃ K' : AlgClosureLoc10, FiniteDimensional ℚ K' ∧ K ≤ K' ∧
      Module.finrank ℚ K' ≤ Module.finrank ℚ K * N ∧ γ i ∈ K') (s : Finset ι) : ∃ K : AlgClosureLoc10, FiniteDimensional ℚ K ∧
      k ≤ K ∧ Module.finrank ℚ K ≤ Module.finrank ℚ k * N ^ s.card ∧ ∀ i ∈ s, γ i ∈ K := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨k, inferInstance, le_rfl, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨K, f, l, d, m⟩ := ih
    obtain ⟨K', f', l', d', m'⟩ := h a K f l
    refine ⟨K', f', l.trans l', ?_, fun i hi => (Finset.mem_insert.1 hi).elim (fun e => e ▸ m') fun h => l' (m i h)⟩
    rw [Finset.card_insert_of_notMem ha, pow_succ, ← mul_assoc]
    exact d'.trans (Nat.mul_le_mul_right _ d)

section
variable {κ κ' : Type} [Fintype κ] [Fintype κ']

theorem combinatorics_graph_le_lem_32 (h1 : AbelianHeightsNs24) {x : κ → ℂ} {y : κ' → ℂ} (hy : WittSubspaceNs1056 y) (x0 : x ≠ 0) {s : ℂ} (s0 : s ≠ 0)
    (h : ∀ i, ∃ j, s * x i = y j) : WittSubspaceNs1056 x ∧ absDef_560 x ≤ absDef_560 y := by
  have l : Le 0 (s • x) y := fun Γ _ ν t _ => by
    rw [pow_zero, one_mul]
    exact Finset.sup_le fun i _ => by
      obtain ⟨j, e⟩ := h i
      rw [Pi.smul_apply, smul_eq_mul, e]
      exact Finset.le_sup (f := fun j => ν (y j)) (Finset.mem_univ j)
  obtain ⟨a, b⟩ := (h1.1 _ _ _ _ _ l).2 hy (smul_ne_zero s0 x0)
  have c := (h1.2.1 _ _ a).1 _ (inv_ne_zero s0)
  rw [inv_smul_smul₀ s0] at c
  exact ⟨c.1, by rw [c.2]; simpa using b⟩

theorem artin_galois_mem_lem_454 (h0 : CardStruct) {k : AlgClosureLoc10} [FiniteDimensional ℚ k] {x : κ → ℂ} (h : ArtinGaloisNs2632 k x) (x0 : x ≠ 0) : WittSubspaceNs1056 x :=
  (h0.1 κ x).2.1.2 ⟨x0, fun i j => (IsAlgebraic.of_finite ℚ (⟨_, h i j⟩ : k)).algHom k.val⟩

theorem artin_galois_le_lem_532 (h0 : CardStruct) {x : κ → ℂ} (h : WittSubspaceNs1056 x) : 0 ≤ absDef_560 x :=
  let ⟨t, ht⟩ := h; ((h0.1 κ x).1 t ht).1 ▸ ((h0.1 κ x).1 t ht).2

theorem mvpolyPolyDef_18 (h1 : AbelianHeightsNs24) {ι : Type} {x : κ → ℂ} (hx : WittSubspaceNs1056 x) (x0 : x ≠ 0) {γ : ι → ℂ} {H : ℝ}
    (hγ : ∀ p, WittSubspaceNs1056 ![1, γ p] ∧ absDef_560 ![1, γ p] ≤ H) {e : ι → κ → ℂ} (e0 : ∀ p i, e p i ≠ 0)
    (he : ∀ p i, ∃ b, e p i = ![1, γ p] b) (s : Finset ι) :
    WittSubspaceNs1056 (fun i => x i * ∏ p ∈ s, e p i) ∧ absDef_560 (fun i => x i * ∏ p ∈ s, e p i) ≤ absDef_560 x + s.card * H := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hx
  | insert a s ha ih =>
    obtain ⟨i₀, h0⟩ := Function.ne_iff.1 x0
    obtain ⟨p1, p2⟩ := h1.2.2 _ _ _ _ ih.1 (hγ a).1
    obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := combinatorics_graph_le_lem_32 h1 (x := fun i => x i * ∏ p ∈ insert a s, e p i) p1 (Function.ne_iff.2
      ⟨i₀, mul_ne_zero h0 (Finset.prod_ne_zero_iff.2 fun p _ => e0 p i₀)⟩) one_ne_zero fun i => by
        obtain ⟨b, hb⟩ := he a i
        exact ⟨(i, b), by rw [one_mul, Finset.prod_insert ha, hb, mul_comm (![1, γ a] b), mul_assoc]⟩
    refine ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182.trans ?_⟩
    rw [p2, Finset.card_insert_of_notMem ha]
    push_cast
    linarith [ih.2, (hγ a).2]

end

theorem shift (abelian_heights_eq_lem_2914 : IsMatrixLinearIffPred138) {T : ArtinGaloisNs1088 (g + r)} (hT : T ∈ absDef_574 g r) {S : ArtinGaloisNs1088 r} (hS : S.IsSymm) :
    T + IsMatrixCoeffMatrixEqZeroPred g S ∈ absDef_574 g r ∧ tau_2 (T + IsMatrixCoeffMatrixEqZeroPred g S) = tau_2 T ∧ polynomial_rings_eq_lem_2610 (T + IsMatrixCoeffMatrixEqZeroPred g S) = polynomial_rings_eq_lem_2610 T ∧
      matrixLinearDef_1370 (T + IsMatrixCoeffMatrixEqZeroPred g S) = matrixLinearDef_1370 T + S ∧ ∀ k : tensorLiouvilleDef_74 g r M, co M (T + IsMatrixCoeffMatrixEqZeroPred g S) k = co M T k * ex (core_arithmetic_eq_lem_23704 S k.1 / 2) := by
  obtain ⟨-, a2, -, polynomial_rings_le_lem_1128⟩ := (abelian_heights_eq_lem_2914 g r).1 T hT
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, -⟩ := (abelian_heights_eq_lem_2914 g r).2.1 (tau_2 T) hT.2 (polynomial_rings_eq_lem_2610 T) _ (a2.add hS)
  rw [polynomial_rings_le_lem_1128]
  refine ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, fun ⟨o, c⟩ => ?_⟩
  rw [B.combinatorics_graph_eq_lem_4734 mvpoly_poly_eq_lem_1986, B.combinatorics_graph_eq_lem_4734 hT, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, B.combinatorics_graph_eq_lem_4224, add_div, B.artin_galois_eq_lem_10166, mul_assoc]

theorem artin_galois_exists_lem_200 (t : complexAnalyticDef_96 r → ℂ) (h : t none = 0) : ∃ S : ArtinGaloisNs1088 r, S.IsSymm ∧ ∀ o, core_arithmetic_eq_lem_23704 S o = t o := by
  obtain ⟨S, s1, s2, witt_subspace_eq_lem_2272⟩ : ∃ S : ArtinGaloisNs1088 r, S.IsSymm ∧ (∀ i, S i i = t (B.matrix_linear_le_lem_12 i)) ∧ ∀ i j (h : i < j),
      S i j = (t (some ⟨(i, j), h.le⟩) - (t (B.matrix_linear_le_lem_12 i) + t (B.matrix_linear_le_lem_12 j))) / 2 := by
    refine ⟨Matrix.of fun i j => if i = j then t (B.matrix_linear_le_lem_12 i) else
      (t (some ⟨(min i j, max i j), min_le_max⟩) - (t (B.matrix_linear_le_lem_12 i) + t (B.matrix_linear_le_lem_12 j))) / 2, IsSymm.ext fun i j => ?_,
      fun i => if_pos rfl, fun i j h => ?_⟩
    · by_cases e : i = j
      · rw [e]
      · simp only [Matrix.of_apply, if_neg e, if_neg (Ne.symm e), min_comm j i, max_comm j i, add_comm (t (B.matrix_linear_le_lem_12 j))]
    · simp only [Matrix.of_apply, if_neg h.ne, min_eq_left h.le, max_eq_right h.le]
  refine ⟨S, s1, ?_⟩
  rintro (_ | ⟨⟨i, j⟩, h'⟩)
  · simp [core_arithmetic_eq_lem_23704, h, dotProduct, sumDef, mvpolyPolyDef_182, card_iff_lem_18, coeffDef_70]
  rcases h'.eq_or_lt with e | e
  · obtain rfl : i = j := e
    exact Eq.trans (by simp [core_arithmetic_eq_lem_23704, show sumDef (mvpolyPolyDef_182 (some ⟨(i, i), h'⟩)) = _ from B.combinatorics_graph_eq_lem_4616 i]) (s2 i)
  · have e' : i < j := e
    have : sumDef (mvpolyPolyDef_182 (some ⟨(i, j), h'⟩)) = Pi.single i 1 + Pi.single j 1 := by
      funext k
      by_cases a : k = i
      · simp [sumDef, mvpolyPolyDef_182, card_iff_lem_18, coeffDef_70, a, e'.ne]
      · by_cases b : k = j
        · simp [sumDef, mvpolyPolyDef_182, card_iff_lem_18, coeffDef_70, b, e'.ne']
        · simp [sumDef, mvpolyPolyDef_182, card_iff_lem_18, coeffDef_70, a, b]
    have h2 : core_arithmetic_eq_lem_23704 S (some ⟨(i, j), h'⟩) = S i i + S j i + (S i j + S j j) := by simp [core_arithmetic_eq_lem_23704, this, mulVec_add, add_dotProduct]
    rw [h2, s1.apply i j, s2, s2, witt_subspace_eq_lem_2272 i j e']
    ring

theorem artin_galois_eq_lem_6812 : IsMatrixLinearEqPred2000 := by
  intro X h0 h1 matrix_linear_eq_lem_5210 hds beta g₁
  obtain ⟨M₀, p0, hb⟩ := beta g₁
  refine ⟨2 * M₀, by omega, fun M hM hd g₀ r => ?_⟩
  obtain ⟨c₂, hb⟩ := hb M hM ((dvd_mul_left _ _).trans hd) r
  obtain ⟨c₁, ho⟩ := matrix_linear_eq_lem_5210 r
  have abelian_heights_eq_lem_2914 := X.artin_galois_le_lem_818.2.2.1
  have coeff_ne_zero_of_val_lem : ∀ {g : ℕ}, ∀ T ∈ absDef_574 g r, ∀ o, ∃ c, co M T (o, c) ≠ 0 := fun {g} T hT o => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 ((X.b.1 g M hM ((dvd_mul_right _ _).trans hd) (tau_2 T) hT.2).1 (polynomial_rings_eq_lem_2610 T *ᵥ mvpolyPolyDef_182 o))
    exact ⟨i, by rw [B.combinatorics_graph_eq_lem_4734 hT]; exact mul_ne_zero hi (B.torus_fourier_ne_zero_lem_4 _)⟩
  have core_arithmetic_le_lem_1142 : ∀ {g : ℕ}, ∀ T ∈ absDef_574 g r, co M T ≠ 0 := fun T hT =>
    let ⟨c, h⟩ := coeff_ne_zero_of_val_lem T hT none; Function.ne_iff.2 ⟨_, h⟩
  obtain ⟨a, matrix_linear_eq_lem_13958⟩ : ∃ a, a = (c₁ + 2) * c₂ := ⟨_, rfl⟩
  obtain ⟨A, eA⟩ : ∃ A, A = 1 + r * r * (Fintype.card (tensorLiouvilleDef_74 g₁ r M) * Fintype.card (tensorLiouvilleDef_74 (g₀ + g₁) r M) + 1) := ⟨_, rfl⟩
  refine ⟨(a + (1 + c₁ + a)) * (r * r) + (A + a),
    fun T₀ t₀ T₁ t₁ k Y 𝔨 U L ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844⟩ ⟨⟨_, h_step_hyp_60490, h_mem_hyp_1832, tb⟩, _, sU, polynomialRingsDef_94⟩ ad core_arithmetic_eq_lem_15176 => ?_⟩
  choose c hc using coeff_ne_zero_of_val_lem T₁ t₁
  obtain ⟨S₁, h_step_hyp_55838, q₁⟩ := artin_galois_exists_lem_200 (fun o => log (co M T₁ (none, c none) / co M T₁ (o, c o)) / (Real.pi * I))
    (by rw [div_self (hc none), log_one, zero_div])
  obtain ⟨u₀, -, -, -, -⟩ := shift (M := M) abelian_heights_eq_lem_2914 t₀ h_step_hyp_55838.neg
  obtain ⟨u₁, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, u4, h_lt_hyp_1872⟩ := shift (M := M) abelian_heights_eq_lem_2914 t₁ h_step_hyp_55838
  have complexAnalyticDef_58 := ((hds g₀ g₁ r).1 T₀ t₀ T₁ t₁).2.2.2.2.2.1 _ h_step_hyp_55838.neg
  rw [neg_neg] at complexAnalyticDef_58
  have hz := ((hds g₀ g₁ r).1 _ u₀ _ u₁).2.2.2.2.2.2.1 M
  rw [complexAnalyticDef_58] at hz
  have hη : ∀ o, co M (T₁ + IsMatrixCoeffMatrixEqZeroPred g₁ S₁) (o, c o) = co M T₁ (none, c none) := fun o => by
    have e : ∀ w : ℂ, 2 * Real.pi * I * (w / (Real.pi * I) / 2) = w := fun w => by
      have : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
      field_simp
    rw [h_lt_hyp_1872, q₁, ex, e, exp_log (div_ne_zero (hc none) (hc o)), mul_div_cancel₀ _ (hc o)]
  rw [← core_arithmetic_eq_lem_20322] at ad
  rw [← wittMvpolyPolyDef_84] at core_arithmetic_eq_lem_15176
  have val_fld_3528 := hc none
  clear core_arithmetic_eq_lem_20322 wittMvpolyPolyDef_84 h_lt_hyp_1872 q₁ complexAnalyticDef_58 hc
  generalize co M T₁ (none, c none) = η at hη val_fld_3528
  generalize T₁ + IsMatrixCoeffMatrixEqZeroPred g₁ S₁ = T at u₁ u4 hz hη ad core_arithmetic_eq_lem_15176
  have hj : ∀ o x y, ∃ j, co M (T₀ + IsMatrixCoeffMatrixEqZeroPred g₀ (-S₁)) (o, x) * co M T (o, y) = co M (core_arithmetic_eq_lem_10620 T₀ T₁) j := fun o x y => by
    refine ⟨(o, Sum.elim (Fin.append (x ∘ .inl) (y ∘ .inl)) (Fin.append (x ∘ .inr) (y ∘ .inr))), ?_⟩
    rw [hz]
    congr 3 <;> funext i <;> rcases i with i | i <;> simp
  have hx : ∀ i, ∃ j, η * co M (T₀ + IsMatrixCoeffMatrixEqZeroPred g₀ (-S₁)) i = co M (core_arithmetic_eq_lem_10620 T₀ T₁) j := fun i => by
    rw [mul_comm, ← hη i.1]; exact hj _ _ _
  have hy : ∀ i, ∃ j, η⁻¹ * co M T i = IsMvpolyPolyCoeffNeZeroPred (co M (core_arithmetic_eq_lem_10620 T₀ T₁)) j := fun i => by
    obtain ⟨x, x0⟩ := coeff_ne_zero_of_val_lem _ u₀ i.1
    obtain ⟨j, e⟩ := hj i.1 x i.2
    obtain ⟨j', e'⟩ := hj i.1 x (c i.1)
    exact ⟨(j, j'), by rw [IsMvpolyPolyCoeffNeZeroPred, ← e, ← e', mul_div_mul_left _ _ x0, hη, div_eq_inv_mul]⟩
  have az := artin_galois_mem_lem_454 h0 linear_recurrence_eq_lem_844 (core_arithmetic_le_lem_1142 _ linear_recurrence_eq_lem_486)
  have z0 := artin_galois_le_lem_532 h0 az
  obtain ⟨matrixDef_332, polynomialRingsDef_452⟩ := combinatorics_graph_le_lem_32 h1 az (core_arithmetic_le_lem_1142 _ u₀) val_fld_3528 hx
  obtain ⟨ar, pr⟩ := OptimalSubvarieties.MatrixLinearNs748.I.convex_measure_le_lem_1734 h1 az z0
  obtain ⟨ay, polynomial_rings_eq_of_mvpoly_poly_lem_1356⟩ := combinatorics_graph_le_lem_32 h1 ar (core_arithmetic_le_lem_1142 _ u₁) (inv_ne_zero val_fld_3528) hy
  obtain ⟨h_eq_hyp_3750, val_fld_4360⟩ := OptimalSubvarieties.MatrixLinearNs748.I.convex_measure_le_lem_1734 h1 ay (artin_galois_le_lem_532 h0 ay)
  have convexMeasureDef_866 : ArtinGaloisNs2632 k (co M (T₀ + IsMatrixCoeffMatrixEqZeroPred g₀ (-S₁))) := fun i i' => by
    obtain ⟨j, e⟩ := hx i
    obtain ⟨j', e'⟩ := hx i'
    rw [← mul_div_mul_left _ _ val_fld_3528, e, e']; exact linear_recurrence_eq_lem_844 j j'
  have ry : ArtinGaloisNs2632 k (co M T) := fun i i' => by
    obtain ⟨j, e⟩ := hy i
    obtain ⟨j', e'⟩ := hy i'
    rw [← mul_div_mul_left _ _ (inv_ne_zero val_fld_3528), e, e']; exact div_mem (linear_recurrence_eq_lem_844 _ _) (linear_recurrence_eq_lem_844 _ _)
  obtain ⟨D, χ, CoreArithmeticNs646, D1, hχ, hL⟩ := ho L Y h_step_hyp_60490 polynomialRingsDef_94
  have D' : (D : ℂ) ≠ 0 := Nat.cast_ne_zero.2 CoreArithmeticNs646.ne'
  obtain ⟨S₂, e₂⟩ : ∃ S₂ : ArtinGaloisNs1088 r, S₂ = (D : ℂ)⁻¹ • of fun i j => ((χ i j).map (Int.cast : ℤ → ℂ) * matrixLinearDef_1370 T).trace := ⟨_, rfl⟩
  have h_step_hyp_54250 : S₂.IsSymm := e₂ ▸ IsSymm.smul (IsSymm.ext fun i j => by simp only [of_apply, (hχ i j).2.1]) _
  have CoreArithmeticNs1616 : 0 < Y + 2 := by omega
  have hW : (Y + (Y + 2) ^ c₁ + 2) ^ c₂ ≤ (Y + 2) ^ a := by
    rw [matrix_linear_eq_lem_13958, pow_mul]
    refine Nat.pow_le_pow_left ?_ _
    have := Nat.pow_pos (n := c₁) CoreArithmeticNs1616
    rw [pow_add]
    generalize (Y + 2) ^ c₁ = w at this ⊢
    nlinarith [Nat.mul_le_mul_left Y this, Nat.zero_le (w * Y * Y)]
  have linear_recurrence_eq_lem_96 : submoduleMatrixMatrixDef_2 (matrixMatrixDef_222 1 (0 : OptimalSubvarieties.MatrixLinearNs2262 g₁ r ℤ)) = 0 := by ext i j; simp [submoduleMatrixMatrixDef_2, matrixMatrixDef_222]
  have step : ∀ (p : Fin r × Fin r) (K : AlgClosureLoc10), FiniteDimensional ℚ K → k ≤ K → ∃ K' : AlgClosureLoc10, (FiniteDimensional ℚ K' ∧
      K ≤ K' ∧ Module.finrank ℚ K' ≤ Module.finrank ℚ K * (Y + 2) ^ (a + (1 + c₁ + a)) ∧ ex (S₂ p.1 p.2 / 2) ∈ K') ∧
      WittSubspaceNs1056 ![1, ex (S₂ p.1 p.2 / 2)] ∧ absDef_560 ![1, ex (S₂ p.1 p.2 / 2)] ≤ (Y + 2) ^ a * (absDef_560 (IsMvpolyPolyCoeffNeZeroPred (co M T)) + 1) := by
    intro p K artinGaloisDef_710 h_step_hyp_62784
    obtain ⟨n, n0, n1, hβ⟩ := hb T K _ (Y + (Y + 2) ^ c₁) 1 0 U
      ⟨u₁, artinGaloisDef_710, h_step_hyp_62784 linear_recurrence_eq_lem_320, fun i j => h_step_hyp_62784 (ry i j), le_max_left _ _, le_max_right _ _⟩ one_pos
      (le_add_left (Nat.pow_pos CoreArithmeticNs1616))
      (sU.trans (Submodule.span_mono fun w ⟨abelianHeightsDef_260, Z, complexAnalyticDef_38, complexAnalyticDef_128⟩ => ⟨abelianHeightsDef_260, Z, fun i j => (complexAnalyticDef_38 i j).trans
        (by exact_mod_cast Nat.le_add_right _ _), complexAnalyticDef_128⟩))
      (fun w hw => by
        have := ad.2.2
        generalize artinGaloisDef_132 (tau_2 T) = MatrixLinearNs1444 at this
        induction this using Submodule.span_induction with
        | mem _ h =>
          obtain ⟨b, hb, rfl⟩ := h
          exact Submodule.subset_span ⟨_, h_mem_hyp_1832 b hb w hw, Matrix.map_mul (f := Rat.castHom ℝ)⟩
        | zero => rw [Matrix.zero_mul]; exact zero_mem _
        | add _ _ _ _ h h' => rw [Matrix.add_mul]; exact add_mem h h'
        | smul s _ _ h => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ _ h)
      (by rwa [linear_recurrence_eq_lem_96, add_zero])
    obtain ⟨K₁, f₁, l₁, d₁, m₁, pβ⟩ := hβ (χ p.1 p.2)
      ⟨(hχ _ _).1, fun w hw w' hw' => (hχ _ _).2.2.2 _ (tb w hw w' hw')⟩
      fun i j => ((hχ _ _).2.2.1 i j).trans (by push_cast; omega)
    have sum_eq_lem_1098 : idealDef_4 T (matrixMatrixDef_222 1 0) = matrixLinearDef_1370 T := by
      rw [idealDef_4, linear_recurrence_eq_lem_96]; ext i j; simp [matrixLinearDef_962, matrixMatrixDef_14]
    have eβ : ex (n * ((χ p.1 p.2).map Int.cast * idealDef_4 T (matrixMatrixDef_222 1 0)).trace) = ex (S₂ p.1 p.2 / 2) ^ (2 * D * n) := by
      rw [B.matrix_linear_ne_zero_lem_140, sum_eq_lem_1098, e₂, Matrix.smul_apply, of_apply, smul_eq_mul]
      congr 1
      push_cast; field_simp
    rw [eβ] at m₁ pβ
    have MatrixLinearNs996 : 0 < 2 * D * n := by positivity
    obtain ⟨K', f', l', d', m'⟩ := finrank_le_lem_286 K₁ MatrixLinearNs996 m₁
    have h_step_hyp_40670 : WittSubspaceNs1056 ![1, ex (S₂ p.1 p.2 / 2)] := artin_galois_mem_lem_454 h0 (k := K') (fun i j => div_mem
      (by fin_cases i; exacts [one_mem _, m']) (by fin_cases j; exacts [one_mem _, m']))
      (Function.ne_iff.2 ⟨0, one_ne_zero⟩)
    refine ⟨K', ⟨f', l₁.trans l', d'.trans ?_, m'⟩, h_step_hyp_40670, ?_⟩
    · rw [pow_add, pow_add, pow_add, ← mul_assoc (Module.finrank ℚ K), pow_one]
      exact Nat.mul_le_mul (d₁.trans (Nat.mul_le_mul_left _ hW))
        (Nat.mul_le_mul (Nat.mul_le_mul (by omega) D1) (n1.trans hW))
    · have e := ((h1.2.1 _ _ h_step_hyp_40670).2 (2 * D * n)).2
      rw [show ![1, ex (S₂ p.1 p.2 / 2)] ^ (2 * D * n) = ![1, ex (S₂ p.1 p.2 / 2) ^ (2 * D * n)] from
        funext fun i => by fin_cases i; exacts [one_pow _, rfl]] at e
      refine (le_mul_of_one_le_left (artin_galois_le_lem_532 h0 h_step_hyp_40670) (Nat.one_le_cast.2 MatrixLinearNs996)).trans (e.ge.trans (pβ.trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hW) (by linarith [artin_galois_le_lem_532 h0 h_eq_hyp_3750]))))
  obtain ⟨K, artinGaloisDef_710, h_step_hyp_62784, abelianHeightsDef_568, injDef_44⟩ := log_card_sum_le_lem k _ _ (fun p K f l => (step p K f l).imp fun _ h => h.1) Finset.univ
  let e : Fin r × Fin r → tensorLiouvilleDef_74 g₀ r M → ℂ := fun p i => ex (sumDef (mvpolyPolyDef_182 i.1) p.1 * (S₂ p.1 p.2 * sumDef (mvpolyPolyDef_182 i.1) p.2) / 2)
  have he : ∀ p i, ∃ b, e p i = ![1, ex (S₂ p.1 p.2 / 2)] b := fun p i => by
    have v : ∀ j, sumDef (mvpolyPolyDef_182 i.1) j = 0 ∨ sumDef (mvpolyPolyDef_182 i.1) j = 1 := fun j => by
      rcases i with ⟨_ | q, _⟩
      · simp [sumDef, mvpolyPolyDef_182, card_iff_lem_18, coeffDef_70]
      · simp only [sumDef, mvpolyPolyDef_182, card_iff_lem_18, coeffDef_70, Option.elim]; split_ifs <;> simp
    rcases v p.1 with a | a
    · exact ⟨0, by simp [e, a, B.torus_fourier_ne_zero_lem]⟩
    rcases v p.2 with b | b
    · exact ⟨0, by simp [e, b, B.torus_fourier_ne_zero_lem]⟩
    · exact ⟨1, by simp [e, a, b]⟩
  obtain ⟨v₀, -, -, -, primeSpectrumIdealPrimeDef_4⟩ := shift (M := M) abelian_heights_eq_lem_2914 t₀ (h_step_hyp_55838.neg.add h_step_hyp_54250)
  have primeSpectrumIdealPrimeSpectrumDef_10 : co M (T₀ + IsMatrixCoeffMatrixEqZeroPred g₀ (-S₁ + S₂)) = fun i => co M (T₀ + IsMatrixCoeffMatrixEqZeroPred g₀ (-S₁)) i * ∏ p, e p i := funext fun i => by
    rw [primeSpectrumIdealPrimeDef_4, (shift abelian_heights_eq_lem_2914 t₀ h_step_hyp_55838.neg).2.2.2.2, B.combinatorics_graph_eq_lem_4224, add_div, B.artin_galois_eq_lem_10166, mul_assoc]
    congr 2
    simp only [e, ex, ← exp_sum, Fintype.sum_prod_type, core_arithmetic_eq_lem_23704, dotProduct, mulVec, Finset.mul_sum, Finset.sum_div]
  have h_card_eq_hyp_74 : (Finset.univ : Finset (Fin r × Fin r)).card = r * r := by simp
  refine ⟨-S₁ + S₂, K, h_step_hyp_55838.neg.add h_step_hyp_54250, ?_, h_step_hyp_62784, abelianHeightsDef_568.trans ?_, ⟨v₀, artinGaloisDef_710, h_step_hyp_62784 linear_recurrence_eq_lem_320, fun i j => ?_⟩, ?_⟩
  · have := (submoduleMatrixSubmoduleDef ℂ L).smul_mem (D : ℂ)⁻¹ (hL ℂ (matrixLinearDef_1370 T) ((abelian_heights_eq_lem_2914 g₁ r).1 T u₁).2.1)
    rw [smul_sub, inv_smul_smul₀ D', ← e₂, u4] at this
    convert this using 1
    abel
  · rw [h_card_eq_hyp_74, ← pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right CoreArithmeticNs1616 (Nat.le_add_right _ _))
  · have m : ∀ i, ∏ p, e p i ∈ K := fun i => prod_mem fun p hp => by
      obtain ⟨b, hb⟩ := he p i
      rw [hb]
      fin_cases b
      exacts [one_mem _, injDef_44 p hp]
    rw [primeSpectrumIdealPrimeSpectrumDef_10, mul_div_mul_comm]
    exact mul_mem (h_step_hyp_62784 (convexMeasureDef_866 i j)) (div_mem (m i) (m j))
  · rw [primeSpectrumIdealPrimeSpectrumDef_10]
    refine (mvpolyPolyDef_18 h1 matrixDef_332 (core_arithmetic_le_lem_1142 _ u₀) (fun p => (step p k linear_recurrence_eq_lem_500 le_rfl).elim fun _ h => h.2) (fun _ _ => B.torus_fourier_ne_zero_lem_4 _) he
      Finset.univ).2.trans ?_
    have abelianHeightsDef_260 : (1 : ℝ) ≤ (Y : ℝ) + 2 := by linarith [Y.cast_nonneg (α := ℝ)]
    have complexAnalyticDef_38 : (A : ℝ) ≤ ((Y : ℝ) + 2) ^ A := by
      exact_mod_cast A.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega : 2 ≤ Y + 2) A)
    have complexAnalyticDef_128 := one_le_pow₀ (n := a) abelianHeightsDef_260
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right complexAnalyticDef_38 (by positivity)).trans
      ((pow_add _ A a).ge.trans (pow_le_pow_right₀ abelianHeightsDef_260 (Nat.le_add_left _ _)))) (by linarith))
    have complexAnalyticDef_66 := val_fld_4360.trans (mul_le_mul_of_nonneg_left (polynomial_rings_eq_of_mvpoly_poly_lem_1356.trans pr) (Nat.cast_nonneg _))
    rw [h_card_eq_hyp_74, eA]
    rw [← mul_assoc, ← Nat.cast_mul] at complexAnalyticDef_66
    generalize Fintype.card (tensorLiouvilleDef_74 g₁ r M) * Fintype.card (tensorLiouvilleDef_74 (g₀ + g₁) r M) = q at complexAnalyticDef_66 ⊢
    generalize r * r = ρ
    push_cast
    generalize ((Y : ℝ) + 2) ^ a = w at complexAnalyticDef_128 ⊢
    have h_le_hyp_11112 : absDef_560 (IsMvpolyPolyCoeffNeZeroPred (co M T)) + 1 ≤ ((q : ℝ) + 1) * (absDef_560 (co M (core_arithmetic_eq_lem_10620 T₀ T₁)) + 1) := by
      nlinarith [q.cast_nonneg (α := ℝ)]
    nlinarith [mul_le_mul_of_nonneg_left h_le_hyp_11112 (mul_nonneg (ρ.cast_nonneg (α := ℝ)) (zero_le_one.trans complexAnalyticDef_128)),
      mul_le_mul_of_nonneg_right complexAnalyticDef_128 z0]

end OptimalSubvarieties.AbelianHeightsNs384
