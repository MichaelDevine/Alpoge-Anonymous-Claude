import Proofs.PolynomialRings.CSubmoduleAbs18
import Proofs.PolynomialRings.WPolynomialRings504
import Proofs.ArtinGalois.WMatrixLinearEq
import Proofs.ArtinGalois.CAbsExists4
set_option autoImplicit false

namespace UniformPoints2.ArtinGaloisNs1920.C
open UniformBounds Set IntermediateField Filter
open UniformPoints2.CoreArithmeticNs3826.W (idealDef_4 polynomial_rings_ne_zero_lem_414)
open UniformPoints2.P (MatrixLinearNs298 IsPolynomialRingsNeZeroPred2)
open MatrixLinearNs2160.MatrixLinearNs718.J (IsDerivExistsPred14)
variable {k K σ : Type} [Field k] [CharZero k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {z : σ → K} {D : σ → Derivation k K K}

theorem core_arithmetic_eq_lem_4136 (core_arithmetic_eq_lem_4396 : UniformPoints2.W.IsPolynomialRingsEqPred160) (core_arithmetic_eq_of_matrix_lem_476 : UniformBounds.CoreArithmeticNs2850) (polynomial_rings_iff_lem_218 : ArtinGaloisNs1316 z D) (T : Finset K) (t0 : 0 ∉ T) : ∃ Ξ : Finset K, UniformPoints2.W.ConvexMeasureNs1758 k σ (T : Set K) Ξ := by
  classical
  obtain ⟨c, -, al⟩ := core_arithmetic_eq_lem_4396
  obtain ⟨e⟩ : Nonempty (σ ≃ Fin (Fintype.card σ)) := ⟨Fintype.equivFin σ⟩
  have f := artin_galois_eq_lem_3716 polynomial_rings_iff_lem_218 e.symm
  obtain ⟨θ, top⟩ := deriv_val_exists_of_mvpoly_poly_lem f
  have matrixLinearDef_510 : ∀ τ, ∀ᶠ s in atTop, UniformPoints2.W.AbelianHeightsNs490 k (z ∘ e.symm) s ![τ] := fun τ => by
    obtain ⟨d, d0, l, h⟩ := core_arithmetic_eq_of_matrix_lem_476 k K _ _ (z ∘ e.symm) ![τ] fun i => f.tb.isAlgebraic_field.1 _
    exact (eventually_ge_atTop l).mono fun s le => ⟨d, d0, fun O o => (h O o).trans (pow_le_pow_right' (artin_galois_le_lem_100 _ O) le)⟩
  obtain ⟨s, ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩, matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_1208, polynomial_rings_eq_lem_2634⟩ := (((eventually_ge_atTop (Fintype.card σ)).and (eventually_ge_atTop (Module.finrank (adjoin k (range (z ∘ e.symm))) K))).and
    ((eventually_ge_atTop T.card).and ((matrixLinearDef_510 θ).and ((eventually_all_finset T).2 fun τ _ => matrixLinearDef_510 τ)))).exists
  obtain ⟨Ξ, -, -, IsNormLePred22⟩ := al s _ k K (z ∘ e.symm) θ T ⟨witt_subspace_eq_lem_336, f.tb, top, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, t0, fun τ m => by
    rcases (by simpa using m : τ = θ ∨ τ ∈ T) with rfl | q
    exacts [core_arithmetic_exists_lem_1208, polynomial_rings_eq_lem_2634 τ q]⟩
  refine ⟨Ξ, fun O o => ?_⟩
  obtain ⟨A, β, h, a, b, ⟨c1, c2, matrix_linear_eq_lem_12938⟩, u, contDerivSumDef, sum_exists_lem_330, d⟩ := IsNormLePred22 O o
  exact ⟨A, β, h ∘ e, a, b, ⟨c1, c2, fun i => matrix_linear_eq_lem_12938 _⟩, fun O o m q τ w => u O o m q τ (Or.imp_right (fun ⟨i, y⟩ => ⟨e i, y⟩) w), contDerivSumDef ∘ e, artin_galois_eq_lem_3716 sum_exists_lem_330 e, fun i => d _⟩

theorem sum_eq_lem_20 (artin_galois_eq_lem_4852 : UniformPoints2.W.MatrixLinearStruct122) (polynomial_rings_eq_lem_5734 : UniformPoints2.W.IsValLePred8) (val_abs_ne_zero_lem_4 : UniformBounds.IsMatrixLinearExistsPred558) (val_exists_lem_172 : UniformBounds.IsCardValIffPred) (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (polynomial_rings_iff_lem_218 : ArtinGaloisNs1316 z D) {T : Set K} {A A' : Finset K} {β : K} {h : σ → K} (matrix_linear_le_lem_368 : UniformPoints2.W.CoreArithmeticNs3552 k T A β h)
    (s1' : A ⊆ A') (s2' : ∀ c ∈ A', c ∈ A ∨ c ∈ T ∨ c = 0) {O : ValuationSubring K} (pa : UniformPoints2.W.ArtinGaloisNs1868 k σ A' O) {π g : K} (un : MatrixLinearNs1134 O π) {m : ℕ} :
    (O.valuation β = 1 → ArtinGaloisNs1958 D O m g 1 → g * ((∏ j, h j) / IsDerivExistsPred14 D h) ^ m ∈ O) ∧
      (O.valuation β < 1 → ∀ r ≤ m, ArtinGaloisNs1958 D O m (g * π ^ (m - r)) 1 → O.valuation (g * ((∏ j, h j) / IsDerivExistsPred14 D h) ^ m) ≤ O.valuation π ^ r) := by
  obtain ⟨contDerivSumDef, sum_exists_lem_330, mvpoly_poly_det_exists_lem_2⟩ := matrix_linear_le_lem_368.deriv_sum_eq_of_coeff_lem
  obtain ⟨ConvexMeasureNs1902, matrix_eq_zero_lem_168⟩ := (matrixLinearDef_1116 k K polynomial_rings_iff_lem_218.fg σ h sum_exists_lem_330.tb).2 z D polynomial_rings_iff_lem_218
  have st := fun i => artin_galois_eq_lem_4852 k K polynomial_rings_iff_lem_218.fg σ A' O (h i • contDerivSumDef i) pa
  obtain ⟨a1, u, i, du, -⟩ := pa
  obtain ⟨IsConvexMeasureLePred102, -, -, core_arithmetic_le_lem_3474, -⟩ := val_abs_ne_zero_lem_4 k K polynomial_rings_iff_lem_218.fg σ O u i du
  obtain ⟨R, r1, r2, matrix_linear_le_lem_238⟩ : ∃ R : Subalgebra k K, (∀ b ∈ A', b ∈ R) ∧ adjoin k (R : Set K) = ⊤ ∧ ∀ i, ∀ a ∈ R, a ∈ O ∧ (h i • contDerivSumDef i) a ∈ R := by
    have l : ∀ a, UniformPoints2.W.ArtinGaloisNs846 k A a → a ∈ Algebra.adjoin k ({a | UniformPoints2.W.ArtinGaloisNs846 k A a} ∪ (A' : Set K)) := fun a m => Algebra.subset_adjoin (.inl m)
    refine ⟨Algebra.adjoin k ({a | UniformPoints2.W.ArtinGaloisNs846 k A a} ∪ (A' : Set K)), fun b m => Algebra.subset_adjoin (.inr m),
      top_unique ((ArtinGaloisNs1172.W.polynomial_rings_eq_lem_6790 sum_exists_lem_330.tb matrix_linear_le_lem_368.mem.2.2).ge.trans (adjoin.mono k _ _ l)), fun i a m => ?_⟩
    induction m using Algebra.adjoin_induction with
    | mem a m =>
      rcases m with m | m
      · exact ⟨m O IsConvexMeasureLePred102.2 fun b q => a1 b (s1' q), l _ ((mvpoly_poly_det_exists_lem_2 i).2 a m)⟩
      refine ⟨a1 a m, ?_⟩
      rcases eq_or_ne a 0 with rfl | a0
      · rw [map_zero]
        exact zero_mem _
      refine (s2' a m).elim (fun q => l _ ((mvpoly_poly_det_exists_lem_2 i).2 a fun O _ w => w a q)) fun q => ?_
      rw [← div_mul_cancel₀ ((h i • contDerivSumDef i) a) a0]
      exact mul_mem (l _ ((polynomial_rings_eq_lem_5734 k K polynomial_rings_iff_lem_218.fg σ h contDerivSumDef sum_exists_lem_330 T A β matrix_linear_le_lem_368).1 i a (q.resolve_right a0))) (Algebra.subset_adjoin (.inr m))
    | algebraMap c =>
      rw [Derivation.map_algebraMap]
      exact ⟨IsConvexMeasureLePred102.2 c, zero_mem _⟩
    | add a b _ _ p q =>
      rw [map_add]
      exact ⟨add_mem p.1 q.1, add_mem p.2 q.2⟩
    | mul a b matrix_eq_lem_2602 coreArithmeticDef_2492 p q =>
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact ⟨mul_mem p.1 q.1, add_mem (mul_mem matrix_eq_lem_2602 q.2) (mul_mem coreArithmeticDef_2492 p.2)⟩
  refine ⟨fun _ ⟨w, h_mem_hyp_434, hw⟩ => ?_, fun e r l a => ?_⟩
  · rw [matrix_eq_zero_lem_168 contDerivSumDef sum_exists_lem_330 w] at hw
    have := idealDef_4 (N := 1) ConvexMeasureNs1902 one_ne_zero hw (polynomial_rings_ne_zero_lem_414 O _ h (fun _ => 1) i (fun _ => one_mem _) fun a b =>
      ((O.valuation_le_one_iff _).2 ((st a).1 R r1 r2 (matrix_linear_le_lem_238 a) _ trivial (h_mem_hyp_434 b))).trans_eq (map_one _).symm) (pow_one _).le
    rwa [pow_one, one_pow, div_one] at this
  · have hw := ((val_exists_lem_172 k K polynomial_rings_iff_lem_218.fg σ z D polynomial_rings_iff_lem_218 O IsConvexMeasureLePred102).2.1 _ i m _ 1 (core_arithmetic_le_lem_3474 π un) (by rwa [Function.update_self])).1 a
    rw [matrix_eq_zero_lem_168 contDerivSumDef sum_exists_lem_330] at hw
    exact matrix_linear_eq_of_ideal_lem l un.1 (idealDef_4 ConvexMeasureNs1902 un.1 hw ((polynomial_rings_ne_zero_lem_414 O _ h _ i (val_abs_ne_zero_lem_4 k K polynomial_rings_iff_lem_218.fg σ O _ i (core_arithmetic_le_lem_3474 π un)).2.1 fun a b => (st a).2 β matrix_linear_le_lem_368.mem.2.1 e
      (fun c q => (matrix_linear_le_lem_238 a _ (matrix_linear_le_lem_238 a c (r1 c q)).2).1) ((mvpoly_poly_det_exists_lem_2 a).1 O IsConvexMeasureLePred102.2 fun b q => a1 b (s1' q)) _).trans_eq (by rw [Function.update_self])) (pow_one _).le)

theorem artin_galois_prop_lem_2082 (core_arithmetic_eq_lem_4396 : UniformPoints2.W.IsPolynomialRingsEqPred160) (polynomial_rings_eq_lem_2624 : UniformPoints2.W.IsPolynomialRingsMemPred22) (artin_galois_eq_lem_4852 : UniformPoints2.W.MatrixLinearStruct122) (polynomial_rings_eq_lem_5734 : UniformPoints2.W.IsValLePred8) (core_arithmetic_eq_lem_18910 : UniformPoints2.P.IsValProdIffPred) (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (val_abs_ne_zero_lem_4 : UniformBounds.IsMatrixLinearExistsPred558) (polynomial_rings_eq_zero_of_inj_lem_4 : UniformBounds.IsPolyValExistsPred2) (val_exists_lem_172 : UniformBounds.IsCardValIffPred) (core_arithmetic_eq_of_matrix_lem_476 : UniformBounds.CoreArithmeticNs2850) :
    UniformPoints2.C.IsAbsExistsPred184 := by
  intro k K _ _ _ _ fg σ _ _ z D polynomial_rings_iff_lem_218 ι _ b μ w ⟨T₀, h₀⟩ hμ
  classical
  have m1 : ∀ O : ValuationSubring K, (∀ i, b i ∈ O) → 0 < μ O ∧ μ O ≤ w := fun O o => by
    have := hμ O
    rwa [ite_eq_left o] at this
  have log_sum_prod_exists_lem : ∀ O : ValuationSubring K, (¬ ∀ i, b i ∈ O) → μ O = 0 := fun O o => by
    have := hμ O
    rwa [ite_eq_right o] at this
  obtain ⟨B, hB⟩ : ∃ B : Finset K, ∀ c, c ∈ B ↔ c ∈ range b := ⟨_, fun c => (finite_range b).mem_toFinset⟩
  obtain ⟨Ξ, IsNormLePred22⟩ := core_arithmetic_eq_lem_4136 core_arithmetic_eq_lem_4396 core_arithmetic_eq_of_matrix_lem_476 polynomial_rings_iff_lem_218 ((T₀ ∪ B).erase 0) (Finset.notMem_erase _ _)
  obtain ⟨N, MatrixLinearNs996, hN⟩ := core_arithmetic_lt_lem_330 (σ := σ) matrixLinearDef_1116 val_abs_ne_zero_lem_4 polynomial_rings_eq_zero_of_inj_lem_4 fg (Ξ ∪ B).finite_toSet
  obtain ⟨W, h_eq_hyp_2088, abelianHeightsDef_260, complexAnalyticDef_38⟩ : ∃ W : Set K, W.Finite ∧ (∀ c ∈ Ξ ∪ B, c ∈ W) ∧ ∀ a ∈ Ξ, ∀ c ∈ Ξ, ∀ p ≤ N * w * N, ∀ q ≤ N * w * N, a ^ p / c ^ q ∈ W :=
    have f := Ξ.finite_toSet.image2 (fun (a : K) (p : ℕ) => a ^ p) (finite_Iic (N * w * N))
    ⟨_, (Ξ ∪ B).finite_toSet.union (f.image2 (· / ·) f), fun c m => .inl m, fun a u c v p l q l' => .inr ⟨_, ⟨a, u, p, l, rfl⟩, _, ⟨c, v, q, l', rfl⟩, rfl⟩⟩
  obtain ⟨x, -, -, ch⟩ := MatrixLinearNs1022.W.prods_2 (Subtype.val : h_eq_hyp_2088.toFinset → K)
  refine ⟨_, x, {O | ∃ (u : σ → K) (i : σ), IsMvpolyPolyValNeZeroPred k O u i ∧ ∀ j ≠ i, u j ∈ W}, fun O ⟨u, i, d, q⟩ => (ch O).imp fun c e => ⟨e.1, e.2.1, u, i, d, fun j n =>
    e.2.2 _ ⟨⟨_, h_eq_hyp_2088.mem_toFinset.2 (q j n)⟩, rfl⟩ ((val_abs_ne_zero_lem_4 k K fg σ O u i d).2.1 j)⟩, (finite_iUnion fun i : {i // b i ≠ 0} => schemesCurvesDef_654 (σ := σ) matrixLinearDef_1116 val_abs_ne_zero_lem_4 polynomial_rings_eq_zero_of_inj_lem_4 fg h_eq_hyp_2088 (inv_ne_zero i.2)).subset
      fun O o => ?_, fun m g H => Submodule.subset_span fun O IsConvexMeasureLePred102 π un => ?_⟩
  · obtain ⟨i, n⟩ := not_forall.1 fun q : ∀ i, b i ∈ O => (m1 O q).1.ne' o.2
    refine mem_iUnion.2 ⟨⟨i, fun q => n (by rw [q]; exact zero_mem _)⟩, ?_, o.1⟩
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ (not_le.1 (mt (O.valuation_le_one_iff _).1 n))
  obtain ⟨A, β, h, h_eq_hyp_8390, coreArithmeticDef_1982, matrix_linear_le_lem_368⟩ := IsNormLePred22 O IsConvexMeasureLePred102.2
  replace h_eq_hyp_8390 := Finset.coe_subset.1 h_eq_hyp_8390
  obtain ⟨h_ne_hyp_348, h_ne_zero_hyp_1158, hA⟩ := matrix_linear_le_lem_368.mem
  obtain ⟨contDerivSumDef, sum_exists_lem_330, -⟩ := matrix_linear_le_lem_368.deriv_sum_eq_of_coeff_lem
  have h0 : ∀ j, h j ≠ 0 := sum_exists_lem_330.tb.1.ne_zero
  have loc : ∀ A' : Finset K, A ⊆ A' → A' ⊆ A ∪ B → ∀ O', UniformPoints2.W.ArtinGaloisNs1868 k σ A' O' → ∃ π', MatrixLinearNs1134 O' π' ∧ (∀ a ∈ A, a ≠ 0 → O'.valuation π' ^ N ≤ O'.valuation a) ∧
      ((O'.valuation β = 1 ∧ (∀ j, O'.valuation (h j) = 1) ∧ g * ((∏ j, h j) / IsDerivExistsPred14 D h) ^ m ∈ O') ∨
        O'.valuation β < 1 ∧ O'.valuation (g * ((∏ j, h j) / IsDerivExistsPred14 D h) ^ m) ≤ O'.valuation π' ^ (m ⌈/⌉ μ O')) := fun A' s1' s2' O' pa => by
    have IsCoreArithmeticLePred110 := fun π' u => sum_eq_lem_20 artin_galois_eq_lem_4852 polynomial_rings_eq_lem_5734 val_abs_ne_zero_lem_4 val_exists_lem_172 matrixLinearDef_1116 polynomial_rings_iff_lem_218 matrix_linear_le_lem_368 s1' (fun c q => (Finset.mem_union.1 (s2' q)).imp_right fun q => or_iff_not_imp_right.2 fun n =>
      Finset.mem_coe.2 (Finset.mem_erase.2 ⟨n, Finset.mem_union_right _ q⟩)) pa (π := π') (g := g) u (m := m)
    obtain ⟨a1, u, i, du, core_arithmetic_mem_lem_1174⟩ := pa
    have h_eq_hyp_9042 := fun j n => Finset.union_subset_union h_eq_hyp_8390 (Finset.Subset.refl B) (s2' (core_arithmetic_mem_lem_1174 j n))
    obtain ⟨h_step_hyp_3556, -, ⟨π', matrix_linear_exists_of_matrix_lem_28⟩, -⟩ := val_abs_ne_zero_lem_4 k K fg σ O' u i du
    have am := H O' ⟨u, i, du, fun j n => abelianHeightsDef_260 _ (h_eq_hyp_9042 j n)⟩ π' matrix_linear_exists_of_matrix_lem_28
    refine ⟨π', matrix_linear_exists_of_matrix_lem_28, fun a q a0 => hN a (Finset.mem_coe.2 (Finset.mem_union_left _ (h_eq_hyp_8390 q))) a0 O' u i π' du h_eq_hyp_9042 matrix_linear_exists_of_matrix_lem_28,
      ((O'.valuation_le_one_iff β).2 (a1 β (s1' h_ne_hyp_348))).eq_or_lt.imp (fun e => ?_) fun e => ⟨e, (IsCoreArithmeticLePred110 π' matrix_linear_exists_of_matrix_lem_28).2 e _ (MatrixLinearNs142.P.abs_le_lem_468 _ _) am⟩⟩
    have complexAnalyticDef_140 := matrix_linear_le_lem_368.unit O' h_step_hyp_3556.2 (fun c q => a1 c (s1' q)) e
    rw [h₀ O' h_step_hyp_3556 fun t q => (eq_or_ne t 0).elim (fun n => by rw [n]; exact zero_mem _) fun n => (O'.valuation_le_one_iff t).1
      (complexAnalyticDef_140 t (.inl (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨n, Finset.mem_union_left _ q⟩)))).le, ceilDiv_one, Nat.sub_self, pow_zero, mul_one] at am
    exact ⟨e, fun j => complexAnalyticDef_140 _ (.inr ⟨j, rfl⟩), (IsCoreArithmeticLePred110 π' matrix_linear_exists_of_matrix_lem_28).1 e am⟩
  obtain ⟨l1, sqrtNormIntegralDef⟩ := core_arithmetic_eq_lem_18910 k K fg σ z D polynomial_rings_iff_lem_218 μ O h contDerivSumDef m g 1 IsConvexMeasureLePred102 sum_exists_lem_330 (fun j => coreArithmeticDef_1982 _ (hA j)) one_ne_zero
  rw [div_one, map_one] at l1 sqrtNormIntegralDef
  generalize g * ((∏ j, h j) / IsDerivExistsPred14 D h) ^ m = G at loc l1 sqrtNormIntegralDef
  have h_eq_hyp_1610 : G ∈ O := polynomial_rings_eq_lem_2624 k K fg σ z D polynomial_rings_iff_lem_218 A (CoreArithmeticNs3826.W.mvpoly_poly_exists_of_ideal_prime_lem sum_exists_lem_330.tb hA) G (fun O' pa => (loc A subset_rfl Finset.subset_union_left O' pa).elim fun π' q => q.2.2.elim (fun e => e.2.2)
    fun e => (O'.valuation_le_one_iff G).1 (e.2.trans (pow_le_one₀ zero_le q.1.2.1.le))) O IsConvexMeasureLePred102.2 coreArithmeticDef_1982
  refine (Classical.em (IsPolynomialRingsNeZeroPred2 k O h)).elim (fun lp => ?_) fun n => l1 n h_eq_hyp_1610 π un
  refine (Classical.em (∀ i, b i ∈ O)).elim (fun IsCoreArithmeticLePred324 => ?_) fun n => (sqrtNormIntegralDef lp).2.2 ⟨h_eq_hyp_1610, fun _ => by rw [log_sum_prod_exists_lem O n, ceilDiv_zero]; exact Nat.zero_le _⟩ π un
  have matrix_linear_eventually_of_submodule_lem_4 : ∀ O', UniformPoints2.W.ArtinGaloisNs1868 k σ (A ∪ B) O' → G ^ (N * w) / β ^ m ∈ O' ∧ ∀ j, β ^ N / h j ∈ O' := fun O' pa => by
    obtain ⟨π', matrix_linear_exists_of_matrix_lem_28, IsNormAbsLtPred, q⟩ := loc _ Finset.subset_union_left subset_rfl O' pa
    have mm := m1 O' fun i => pa.1 _ (Finset.mem_union_right _ ((hB _).2 ⟨i, rfl⟩))
    simp only [CoreArithmeticNs3826.W.val_iff_lem_160 (pow_ne_zero m h_ne_zero_hyp_1158), CoreArithmeticNs3826.W.val_iff_lem_160 (h0 _), map_pow]
    rcases q with ⟨e, e', e''⟩ | ⟨e, e'⟩
    · exact ⟨(pow_le_one₀ zero_le ((O'.valuation_le_one_iff G).2 e'')).trans_eq (by rw [e, one_pow]), fun j => le_of_eq (by rw [e, e', one_pow])⟩
    · exact ⟨((pow_le_pow_left₀ zero_le e' _).trans_eq (pow_mul _ _ _).symm).trans ((pow_le_pow_of_le_one zero_le matrix_linear_exists_of_matrix_lem_28.2.1.le (mvpolyPolyDef_574 mm.1 mm.2 N)).trans
        ((pow_mul _ _ _).trans_le (pow_le_pow_left₀ zero_le (IsNormAbsLtPred β h_ne_hyp_348 h_ne_zero_hyp_1158) m))), fun j => (pow_le_pow_left₀ zero_le (matrix_linear_exists_of_matrix_lem_28.2.2 β e) N).trans (IsNormAbsLtPred _ (hA j) (h0 j))⟩
  have I := fun a q => polynomial_rings_eq_lem_2624 k K fg σ z D polynomial_rings_iff_lem_218 (A ∪ B) (CoreArithmeticNs3826.W.mvpoly_poly_exists_of_ideal_prime_lem sum_exists_lem_330.tb fun j => Finset.mem_coe.2 (Finset.mem_union_left _ (hA j))) a q O IsConvexMeasureLePred102.2 fun c q =>
    (Finset.mem_union.1 q).elim (coreArithmeticDef_1982 c) fun q => ((hB c).1 q).elim fun i e => e ▸ IsCoreArithmeticLePred324 i
  have core_arithmetic_le_lem_4728 := (CoreArithmeticNs3826.W.val_iff_lem_160 (pow_ne_zero m h_ne_zero_hyp_1158)).1 (I _ fun O' pa => (matrix_linear_eventually_of_submodule_lem_4 O' pa).1)
  have core_arithmetic_le_lem_2850 := fun j => (CoreArithmeticNs3826.W.val_iff_lem_160 (h0 j)).1 (I _ fun O' pa => (matrix_linear_eventually_of_submodule_lem_4 O' pa).2 j)
  simp only [map_pow] at core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850
  rcases le_total (O.valuation β) (O.valuation π ^ (N * w)) with q | q
  · refine (sqrtNormIntegralDef lp).2.2 ⟨h_eq_hyp_1610, fun MatrixLinearNs1222 => (MatrixLinearNs142.P.abs_le_lem_468 _ _).trans ((val_abs_le_lem_2 IsConvexMeasureLePred102.1 un h_eq_hyp_1610 MatrixLinearNs1222 m).1 (le_of_pow_le_pow_left₀
      (mul_ne_zero MatrixLinearNs996 ((m1 O IsCoreArithmeticLePred324).1.trans_le (m1 O IsCoreArithmeticLePred324).2).ne') zero_le ?_))⟩ π un
    exact core_arithmetic_le_lem_4728.trans ((pow_le_pow_left₀ zero_le q m).trans_eq (pow_right_comm _ _ _))
  obtain ⟨i, y, matrix_exists_lem_224, -, r⟩ := lp
  have ol := fun j => (val_abs_le_lem_2 IsConvexMeasureLePred102.1 un (coreArithmeticDef_1982 _ (hA j)) (h0 j) (N * w * N)).2 ((pow_mul _ _ _).trans_le ((pow_le_pow_left₀ zero_le q N).trans (core_arithmetic_le_lem_2850 j)))
  exact H O ⟨y, i, matrix_exists_lem_224, fun j n => Set.mem_of_eq_of_mem (r j n) (complexAnalyticDef_38 _ (h_eq_hyp_8390 (hA j)) _ (h_eq_hyp_8390 (hA i)) _ (ol i) _ (ol j))⟩ π un

end UniformPoints2.ArtinGaloisNs1920.C
