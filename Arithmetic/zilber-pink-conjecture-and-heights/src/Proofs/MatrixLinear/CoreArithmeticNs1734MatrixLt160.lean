import Proofs.CoreArithmetic.CoreArithmeticNs1734MatrixLinearNs1248
import Proofs.MatrixLinear.CoreArithmeticNs1450CoreArithmeticTendsto
import Proofs.MatrixLinear.CoreArithmeticNs1734ArtinGalois34

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734
open Matrix PolynomialRingsNs280 PureShimura.L
section
variable {n l : ℕ} [hl : Fact l.Prime] {γ : CoreArithmeticNs1920 n ℚ_[l]}
theorem matrix_lt_lem_160 : MatrixLinearNs1248 1 (1 : CoreArithmeticNs1920 n ℚ_[l]) := fun i j => by rw [Matrix.one_apply]; split_ifs <;> simp
theorem MatrixLinearNs1248.add {r : ℝ} {A B : CoreArithmeticNs1920 n ℚ_[l]} (h : MatrixLinearNs1248 r A) (h' : MatrixLinearNs1248 r B) : MatrixLinearNs1248 r (A + B) := fun i j =>
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (h i j) (h' i j))
theorem MatrixLinearNs1248.int {r : ℝ} (h : MatrixLinearNs1248 r (γ - 1)) (r1 : r ≤ 1) : MatrixLinearNs1248 1 γ := sub_add_cancel γ 1 ▸ MatrixLinearNs1248.add (fun i j => (h i j).trans r1) matrix_lt_lem_160
theorem MatrixLinearNs1248.polynomial_rings_eq_lem_4912 {r : ℝ} (h : MatrixLinearNs1248 r (γ - 1)) (abelianHeightsDef_526 : 0 ≤ r) (r1 : r ≤ 1) (k : ℕ) : MatrixLinearNs1248 r (γ ^ k - 1) := by
  induction k with
  | zero => exact fun i j => by simpa using abelianHeightsDef_526
  | succ k ih =>
    rw [show γ ^ (k + 1) - 1 = γ * (γ ^ k - 1) + (γ - 1) by rw [pow_succ']; noncomm_ring]
    exact (one_mul r ▸ (h.int r1).mul ih one_pos.le abelianHeightsDef_526).add h
theorem polynomial_rings_eq_lem_2166 {r : ℝ} (h : MatrixLinearNs1248 r (γ - 1)) (abelianHeightsDef_526 : 0 ≤ r) (r1 : r ≤ 1) (m : ℕ) : MatrixLinearNs1248 (r * r) (γ ^ m - 1 - (m : ℚ_[l]) • (γ - 1)) ∧
    MatrixLinearNs1248 (r * r) (∑ i ∈ Finset.range m, γ ^ i - (m : ℚ_[l]) • 1 - (m.choose 2 : ℚ_[l]) • (γ - 1)) := by
  induction m with
  | zero => exact ⟨fun i j => by simpa using mul_nonneg abelianHeightsDef_526 abelianHeightsDef_526, fun i j => by simpa using mul_nonneg abelianHeightsDef_526 abelianHeightsDef_526⟩
  | succ m ih =>
    constructor
    · rw [show γ ^ (m + 1) - 1 - ((m + 1 : ℕ) : ℚ_[l]) • (γ - 1) = (γ ^ m - 1 - (m : ℚ_[l]) • (γ - 1)) + (γ ^ m - 1) * (γ - 1) by
        rw [pow_succ, Nat.cast_succ, add_smul, one_smul, sub_mul, mul_sub, mul_one, one_mul]; abel]
      exact ih.1.add ((h.polynomial_rings_eq_lem_4912 abelianHeightsDef_526 r1 m).mul h abelianHeightsDef_526 abelianHeightsDef_526)
    · convert ih.2.add ih.1 using 1
      rw [Finset.sum_range_succ, Nat.choose_succ_succ' m 1, Nat.choose_one_right, Nat.cast_succ, Nat.cast_add, add_smul, add_smul,
        one_smul]
      abel
theorem matrix_linear_eq_zero_of_prime_norm_lem (h2 : 2 < l) (h : MatrixLinearNs1248 ‖(l : ℚ_[l])‖ (γ - 1)) {m : ℕ} (hm : m.Prime) {v : IsPolynomialRingsEqPred490 n ℚ_[l]}
    (e : (∑ i ∈ Finset.range m, γ ^ i) *ᵥ v = 0) : v = 0 := by
  have r1 : ‖(l : ℚ_[l])‖ < 1 := Padic.norm_p_lt_one
  have m0 : 0 < ‖(m : ℚ_[l])‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 hm.ne_zero)
  obtain ⟨a, b⟩ : ‖(l : ℚ_[l])‖ ≤ ‖(m : ℚ_[l])‖ ∧ ‖(m.choose 2 : ℚ_[l])‖ ≤ ‖(m : ℚ_[l])‖ := by
    by_cases c : m = l
    · subst c
      obtain ⟨k, hk⟩ := hm.dvd_choose_self two_ne_zero h2
      rw [hk, Nat.cast_mul, norm_mul]
      exact ⟨le_rfl, mul_le_of_le_one_right m0.le (IsUltrametricDist.norm_natCast_le_one _ k)⟩
    · rw [Padic.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes hl.out hm).2 (Ne.symm c))]
      exact ⟨r1.le, IsUltrametricDist.norm_natCast_le_one _ _⟩
  have := (MatrixLinearNs1248.add (r := ‖(m : ℚ_[l])‖ * ‖(l : ℚ_[l])‖) (fun i j => ((polynomial_rings_eq_lem_2166 h (norm_nonneg _) r1.le m).2 i j).trans
    (mul_le_mul_of_nonneg_right a (norm_nonneg _))) fun i j => (h.smul (m.choose 2 : ℚ_[l]) i j).trans
      (mul_le_mul_of_nonneg_right b (norm_nonneg _))).suppCoeffDef (by positivity) v
  rw [sub_add_cancel, sub_mulVec, e, zero_sub, norm_neg, smul_mulVec, one_mulVec, norm_smul, mul_assoc,
    mul_le_mul_iff_right₀ m0] at this
  exact norm_le_zero_iff.1 (by nlinarith [norm_nonneg v])
theorem card_abs_le_lem_32 (h2 : 2 < l) {m : ℕ} (h0 : 0 < m) : ∀ {γ : CoreArithmeticNs1920 n ℚ_[l]}, MatrixLinearNs1248 ‖(l : ℚ_[l])‖ (γ - 1) → ∀ {v}, γ ^ m *ᵥ v = v → γ *ᵥ v = v := by
  induction m using induction_on_primes with
  | zero => omega
  | one => exact fun _ _ e => by rwa [pow_one] at e
  | prime_mul q m hq ih =>
    refine fun {γ} h v e => ih (Nat.pos_of_mul_pos_left h0) h (sub_eq_zero.1 (matrix_linear_eq_zero_of_prime_norm_lem h2
      (h.polynomial_rings_eq_lem_4912 (norm_nonneg _) Padic.norm_p_lt_one.le m) hq ?_))
    rw [show γ ^ m *ᵥ v - v = (γ ^ m - 1) *ᵥ v by rw [sub_mulVec, one_mulVec], mulVec_mulVec, geom_sum_mul, ← pow_mul, mul_comm m,
      sub_mulVec, e, one_mulVec, sub_self]
theorem artin_galois_exists_lem_670 (U : MatrixLinearNs1520 n) {a : IsPolynomialRingsEqPred490 n ℚ_[l]} (h : a ∈ convexMeasureDef_686 ℚ_[l] U) : ∃ N : ℕ, 0 < N ∧ ∀ ε > 0, ∃ b : IsPolynomialRingsEqPred490 n ℤ, submoduleDef_248 b ∈ U ∧
    ‖(N : ℚ_[l]) • a - artinGaloisDef_34 ℚ_[l] (submoduleDef_248 b)‖ ≤ ε := by
  have IsSchemesCurvesNeZeroPred10 : ∀ (k : ℤ) (b : IsPolynomialRingsEqPred490 n ℤ), submoduleDef_248 (k • b) = (k : ℚ) • submoduleDef_248 b ∧ artinGaloisDef_34 ℚ_[l] (submoduleDef_248 (k • b)) = (k : ℚ_[l]) • artinGaloisDef_34 ℚ_[l] (submoduleDef_248 b) := fun k b =>
    ⟨funext fun i => by simp [submoduleDef_248], funext fun i => by simp [submoduleDef_248, artinGaloisDef_34]⟩
  have n1 : ∀ (c : ℚ_[l]) (v : IsPolynomialRingsEqPred490 n ℚ_[l]) ε, ‖c‖ ≤ 1 → ‖v‖ ≤ ε → ‖c • v‖ ≤ ε := fun c v ε a b =>
    (norm_smul c v).trans_le ((mul_le_of_le_one_left (norm_nonneg _) a).trans b)
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨x, hx, rfl⟩ := hx
    obtain ⟨d, A, -, d0, e, -⟩ := MatrixLinearNs806.core_arithmetic_exists_lem_586 x x
    refine ⟨d, d0, fun ε h => ⟨A, e ▸ U.smul_mem _ hx, (norm_eq_zero.2 (sub_eq_zero.2 (funext fun i => ?_))).trans_le h.le⟩⟩
    simp [e, artinGaloisDef_34]
  | zero => exact ⟨1, one_pos, fun ε h => ⟨0, MatrixLinearNs806.mvpoly_poly_iff_lem_62 ▸ U.zero_mem, (norm_eq_zero.2 (funext fun i => by simp [artinGaloisDef_34, submoduleDef_248])).trans_le h.le⟩⟩
  | add x y _ _ hx hy =>
    obtain ⟨N, a, b⟩ := hx
    obtain ⟨N', a', b'⟩ := hy
    refine ⟨N * N', Nat.mul_pos a a', fun ε h => ?_⟩
    obtain ⟨z, c, d⟩ := b ε h
    obtain ⟨z', c', d'⟩ := b' ε h
    refine ⟨(N' : ℤ) • z + (N : ℤ) • z', ?_, le_of_eq_of_le (congrArg norm (funext fun i => ?_))
      ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le (n1 N' _ ε (IsUltrametricDist.norm_natCast_le_one _ _) d)
        (n1 N _ ε (IsUltrametricDist.norm_natCast_le_one _ _) d')))⟩
    · convert U.add_mem (U.smul_mem N' c) (U.smul_mem N c') using 1
      exact funext fun i => by simp [submoduleDef_248]
    · simp [submoduleDef_248, artinGaloisDef_34]
      ring
  | smul c x _ hx =>
    obtain ⟨N, a, b⟩ := hx
    obtain ⟨m, hm⟩ := small l ‖c‖
    rw [← norm_mul] at hm
    refine ⟨l ^ m * N, Nat.mul_pos (pow_pos hl.out.pos m) a, fun ε h => ?_⟩
    obtain ⟨z, c', d⟩ := b ε h
    obtain ⟨k, hk⟩ := PadicInt.denseRange_intCast.exists_dist_lt (⟨_, hm⟩ : ℤ_[l]) h
    refine ⟨k • z, (IsSchemesCurvesNeZeroPred10 k z).1 ▸ U.smul_mem _ c', le_of_eq_of_le (congrArg norm ?_) ((IsUltrametricDist.norm_add_le_max _
      ((((l ^ m : ℕ) : ℚ_[l]) * c - k) • artinGaloisDef_34 ℚ_[l] (submoduleDef_248 z))).trans (max_le (n1 _ _ ε hm d) ((norm_smul _ _).trans_le
        ((mul_le_of_le_one_right (norm_nonneg _) ((pi_norm_le_iff_of_nonneg one_pos.le).2 fun i => ?_)).trans
          ((dist_eq_norm _ _).symm.trans_le hk.le)))))⟩
    · rw [(IsSchemesCurvesNeZeroPred10 k z).2, Nat.cast_mul]
      module
    · simpa [artinGaloisDef_34, submoduleDef_248] using IsUltrametricDist.norm_intCast_le_one ℚ_[l] (z i)
theorem polynomial_rings_iff_of_mvpoly_poly_lem_2 {b : IsPolynomialRingsEqPred490 n ℤ} {j : ℕ} : (∀ i, (l : ℤ) ^ j ∣ b i) ↔ ‖artinGaloisDef_34 ℚ_[l] (submoduleDef_248 b)‖ ≤ ‖(l : ℚ_[l])‖ ^ j := by
  rw [pi_norm_le_iff_of_nonneg (by positivity), Padic.norm_p, inv_pow, ← _root_.zpow_natCast, ← _root_.zpow_neg]
  exact forall_congr' fun i => by simpa [artinGaloisDef_34, submoduleDef_248] using (Padic.norm_int_le_pow_iff_dvd (b i) j).symm
theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem {v : IsPolynomialRingsEqPred490 n ℚ_[l]} {r : ℝ} (h : ∀ j : ℕ, ‖v‖ ≤ r * ‖(l : ℚ_[l])‖ ^ j) : v = 0 := norm_le_zero_iff.1
  (ge_of_tendsto' (mul_zero r ▸ (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) Padic.norm_p_lt_one).const_mul r) h)
theorem matrix_norm_eq_lem_4 (Lt : MatrixMatrixSumStruct n) (x : IsPolynomialRingsEqPred490 n ℚ_[l]) : MatrixLinearNs1248 ‖x‖ (ad Lt _ x) := fun i j => by
  rw [ad, Matrix.sum_apply]
  exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun k _ => (norm_mul _ _).trans_le
    ((mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one _ _)).trans (norm_le_pi_norm x k))
end
section
variable {n : ℕ} {F : Type} [Field F] [CharZero F] {Lt : MatrixMatrixSumStruct n}
theorem matrix_linear_eq_lem_10184 {R S : Type} [Ring R] [Ring S] (f : R →+* S) (x : R) : f x - 1 = f (x - 1) := by rw [map_sub, map_one]
theorem matrix_linear_eq_lem_9230 (α : CoreArithmeticNs1920 n ℚ) (x : IsPolynomialRingsEqPred490 n ℚ) : α.map Rat.cast *ᵥ artinGaloisDef_34 F x = artinGaloisDef_34 F (α *ᵥ x) :=
  funext fun i => (RingHom.map_mulVec (Rat.castHom F) α x i).symm
theorem matrix_eq_lem_1722 (t : IsPolynomialRingsEqPred490 n ℚ) : ad Lt F (artinGaloisDef_34 F t) = (ad Lt ℚ t).map Rat.cast := Matrix.ext fun i j => by
  simp [ad, artinGaloisDef_34, Matrix.sum_apply]
theorem matrix_linear_eq_zero_lem_578 {x y : IsPolynomialRingsEqPred490 n ℚ} (h : artinGaloisDef_34 F x = artinGaloisDef_34 F y) : x = y := funext fun i => Rat.cast_injective (congrFun h i)
theorem matrix_linear_eq_zero_lem_1692 : artinGaloisDef_34 F (0 : IsPolynomialRingsEqPred490 n ℚ) = 0 := funext fun _ => Rat.cast_zero
theorem submodule_mem_lem_30 {U : MatrixLinearNs1520 n} {x : IsPolynomialRingsEqPred490 n ℚ} (h : x ∈ U) : artinGaloisDef_34 F x ∈ convexMeasureDef_686 F U := Submodule.subset_span ⟨x, h, rfl⟩
theorem artin_galois_eq_lem_4490 (φ : F →ₗ[ℚ] ℚ) (α : CoreArithmeticNs1920 n ℚ) (y : IsPolynomialRingsEqPred490 n F) : α *ᵥ (φ ∘ y) = φ ∘ (α.map Rat.cast *ᵥ y) := funext fun i => by
  simp [mulVec, dotProduct, ← Rat.smul_def]
theorem submodule_mem_lem_36 {U : MatrixLinearNs1520 n} {W : Submodule F (IsPolynomialRingsEqPred490 n F)} (A : CoreArithmeticNs1920 n F) (h : ∀ x ∈ U, A *ᵥ artinGaloisDef_34 F x ∈ W) : ∀ x ∈ convexMeasureDef_686 F U, A *ᵥ x ∈ W :=
  (Submodule.span_le (p := W.comap A.mulVecLin)).2 (by rintro _ ⟨x, a, rfl⟩; exact h x a)
theorem matrix_linear_eq_zero_lem_980 {α β : CoreArithmeticNs1920 n ℚ} (h : ∀ x, α *ᵥ x = 0 → β *ᵥ x = 0) {y : IsPolynomialRingsEqPred490 n F} (e : α.map Rat.cast *ᵥ y = 0) :
    β.map Rat.cast *ᵥ y = 0 := submodule_mem_lem_36 (W := ⊥) (U := LinearMap.ker α.mulVecLin) _
  (fun x a => show _ = 0 by rw [matrix_linear_eq_lem_9230, h x a, matrix_linear_eq_zero_lem_1692]) y (matrix_linear_mem_of_submodule_lem_112.2 fun φ => show α *ᵥ _ = 0 by
    rw [artin_galois_eq_lem_4490, e]; exact funext fun _ => map_zero φ)
omit [CharZero F] in
theorem abs_mem_lem_300 {A B : CoreArithmeticNs1920 n F} {W : Submodule F (IsPolynomialRingsEqPred490 n F)} (h : ∀ x ∈ W, A *ᵥ x ∈ W) (b : B ∈ Algebra.adjoin F {A}) :
    ∀ x ∈ W, B *ᵥ x ∈ W := by
  induction b using Algebra.adjoin_induction with
  | mem z hz => exact Set.mem_singleton_iff.1 hz ▸ h
  | algebraMap r => exact fun x a => by rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]; exact W.smul_mem r a
  | add x y _ _ hx hy => exact fun z a => add_mulVec x y z ▸ W.add_mem (hx z a) (hy z a)
  | mul x y _ _ hx hy => exact fun z a => mulVec_mulVec z x y ▸ hx _ (hy z a)
omit [CharZero F] in
theorem artin_galois_eq_lem_246 {A : CoreArithmeticNs1920 n F} {v : IsPolynomialRingsEqPred490 n F} (h : A *ᵥ v = v) (k : ℕ) : A ^ k *ᵥ v = v := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← mulVec_mulVec, h, ih]
omit [CharZero F] in
theorem matrix_linear_exists_lem_700 {A B : CoreArithmeticNs1920 n F} (c : Commute A B) (h1 : ∀ k, 0 < k → ∀ v, B ^ k *ᵥ v = v → (B - 1) *ᵥ v = 0)
    (h2 : ∀ v, (B - 1) *ᵥ (B - 1) *ᵥ v = 0 → (B - 1) *ᵥ v = 0) :
    ∃ i ≤ n, ∀ k, 0 < k → ∀ v, (A * B ^ i) ^ k *ᵥ v = v → B *ᵥ v = v := by
  by_contra! h
  choose! k linear_recurrence_eq_lem_476 v v1 v2 using h
  obtain ⟨K, K0, hK⟩ : ∃ K, 0 < K ∧ ∀ i ≤ n, k i ∣ K := ⟨∏ i ∈ Finset.range (n + 1), k i,
    Finset.prod_pos fun i a => linear_recurrence_eq_lem_476 i (Finset.mem_range_succ_iff.1 a), fun i a => Finset.dvd_prod_of_mem _ (Finset.mem_range_succ_iff.2 a)⟩
  let T := fun i => (A * B ^ i) ^ K
  have c1 : ∀ i, Commute B (T i) := fun i => (c.symm.mul_right ((Commute.refl B).pow_right i)).pow_right K
  have c2 : ∀ i j, Commute (T i) (T j) := fun i j => ((((Commute.refl A).mul_right (c.pow_right j)).pow_right K).mul_left
    ((c1 j).pow_left i)).pow_left K
  have matrix_linear_eq_lem_2540 : ∀ {X Y : CoreArithmeticNs1920 n F}, Commute X Y → ∀ v, X *ᵥ Y *ᵥ v = Y *ᵥ X *ᵥ v := fun c v => by rw [mulVec_mulVec, c.eq, mulVec_mulVec]
  have matrix_linear_eq_lem_12938 : ∀ i, Commute (B - 1) (T i) := fun i => (c1 i).sub_left (.one_left _)
  have key : ∀ (s : Finset (Fin (n + 1))) (w : Fin (n + 1) → IsPolynomialRingsEqPred490 n F), (∀ i : Fin (n + 1), T i *ᵥ w i = w i ∨ i.1 ∉ s.image Fin.val) →
      ∑ i ∈ s, (B - 1) *ᵥ w i = 0 → ∀ i ∈ s, (B - 1) *ᵥ w i = 0 := fun s => by
    induction s using Finset.induction_on_max with
    | empty => simp
    | insert j s lt ih =>
      intro w f z
      have f' : ∀ i ∈ insert j s, T i *ᵥ w i = w i := fun i a => (f i).resolve_right (not_not.2 (Finset.mem_image_of_mem _ a))
      have IsAbsExistsPred342 : j ∉ s := fun a => (lt j a).false
      rw [Finset.sum_insert IsAbsExistsPred342] at z
      have t : ∀ i ∈ s, (B - 1) *ᵥ w i = 0 := fun i a => by
        have := ih (fun i => T j *ᵥ w i - w i) (fun i => or_iff_not_imp_right.2 fun b => by
          obtain ⟨i', b, e⟩ := Finset.mem_image.1 (not_not.1 b)
          rw [mulVec_sub, matrix_linear_eq_lem_2540 (c2 i j), f' i (Finset.mem_insert_of_mem (Fin.ext e ▸ b))]) (by
          simp only [mulVec_sub, matrix_linear_eq_lem_2540 (matrix_linear_eq_lem_12938 j), Finset.sum_sub_distrib, ← mulVec_sum, eq_neg_of_add_eq_zero_right z]
          rw [mulVec_neg, ← matrix_linear_eq_lem_2540 (matrix_linear_eq_lem_12938 j), f' j (Finset.mem_insert_self _ _), sub_self]) i a
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_lt (show i.1 < j.1 from lt i a)
        refine h2 _ (h1 ((d + 1) * K) (by positivity) _ ?_)
        rw [mulVec_sub, sub_eq_zero, show T j = B ^ ((d + 1) * K) * T i by
          rw [← (c1 i).pow_left _ |>.symm.eq, pow_mul, ← ((c.pow_right _).mul_left ((Commute.refl B).pow_pow _ _)).mul_pow,
            Matrix.mul_assoc, ← pow_add, ← add_assoc, ← hd], ← mulVec_mulVec, f' i (Finset.mem_insert_of_mem a)] at this
        rw [matrix_linear_eq_lem_2540 (((Commute.refl B).sub_right (.one_right B)).pow_left _), this]
      rw [Finset.sum_eq_zero t, add_zero] at z
      exact Finset.forall_mem_insert _ _ _ |>.2 ⟨z, t⟩
  have li : LinearIndependent F fun i : Fin (n + 1) => (B - 1) *ᵥ v i := linearIndependent_iff'.2 fun s g z i a => by
    have := key s (fun i => g i • v i) (fun i => .inl (by
      obtain ⟨r, hr⟩ := hK i i.is_le
      simp only [T]
      rw [mulVec_smul, hr, pow_mul, artin_galois_eq_lem_246 (v1 i i.is_le)])) (by simpa only [mulVec_smul] using z) i a
    rw [mulVec_smul, sub_mulVec, one_mulVec] at this
    exact (smul_eq_zero.1 this).resolve_right (sub_ne_zero.2 (v2 i i.is_le))
  simpa using li.fintype_card_le_finrank
end
section
variable {p n : ℕ} [hp : Fact p.Prime] {u : ℕ → CoreArithmeticNs1920 n ℤ} {γ : CoreArithmeticNs1920 n (PolynomialRingsNs402 p)}
omit hp in
theorem matrix_linear_iff_lem_1164 (q : primeDef_186 p) (a : CoreArithmeticNs1920 n (PolynomialRingsNs402 p)) (v : IsPolynomialRingsEqPred490 n (PolynomialRingsNs402 p)) : (fun i => (a *ᵥ v) i q) = polynomial_rings_prop_lem_284 q a *ᵥ fun i => v i q :=
  funext (RingHom.map_mulVec (Pi.evalRingHom (fun q : primeDef_186 p => ℚ_[q.1.1]) q) a v)
omit hp in
theorem combinatorics_graph_iff_lem_428 {a : CoreArithmeticNs1920 n (PolynomialRingsNs402 p)} {x y : IsPolynomialRingsEqPred490 n ℚ} : a *ᵥ coreArithmeticDef_2748 p x = coreArithmeticDef_2748 p y ↔ ∀ q, polynomial_rings_prop_lem_284 q a *ᵥ artinGaloisDef_34 _ x = artinGaloisDef_34 _ y :=
  ⟨fun h q => (matrix_linear_iff_lem_1164 q a _).symm.trans (by rw [h]), fun h => funext fun i => funext fun q =>
    (congrFun (matrix_linear_iff_lem_1164 q a (coreArithmeticDef_2748 p x)) i).trans (congrFun (h q) i)⟩
theorem norm_le_lem_306 (IsSubmoduleAbsExistsPred58 : MatrixLinearNs2860 u γ) (q : primeDef_186 p) (j : ℕ) (a : IsPolynomialRingsEqPred490 n ℤ) :
    ‖artinGaloisDef_34 ℚ_[q.1.1] (submoduleDef_248 (u (q.1.1 ^ j) *ᵥ a)) - polynomial_rings_prop_lem_284 q γ *ᵥ artinGaloisDef_34 _ (submoduleDef_248 a)‖ ≤ ‖(q.1.1 : ℚ_[q.1.1])‖ ^ j := by
  have := (core_arithmetic_iff_lem_1024.1 (norm_le_lem_270.1 (IsSubmoduleAbsExistsPred58 _ (pow_pos q.1.2.pos j) (K.core_arithmetic_eq_of_prime_lem_4 hp.out q j)) q)).suppCoeffDef (norm_nonneg _) (artinGaloisDef_34 _ (submoduleDef_248 a))
  rw [map_sub, sub_mulVec, Nat.cast_pow, norm_pow] at this
  rw [MatrixLinearNs806.matrix_linear_eq_of_matrix_lem_974, ← matrix_linear_eq_lem_9230]
  exact this.trans (mul_le_of_le_one_right (by positivity) (by simpa using (polynomial_rings_iff_of_mvpoly_poly_lem_2 (l := q.1.1) (b := a) (j := 0)).1 (by simp)))
omit hp in
theorem matrix_linear_mem_lem_1430 {F : Type} [Field F] [CharZero F] (a b : IsPolynomialRingsEqPred490 n ℤ) : artinGaloisDef_34 F (submoduleDef_248 (a - b)) = artinGaloisDef_34 F (submoduleDef_248 a) - artinGaloisDef_34 F (submoduleDef_248 b) :=
  funext fun i => by simp [artinGaloisDef_34, submoduleDef_248]
theorem matrix_linear_mem_lem_1958 {U : MatrixLinearNs1520 n} (c : CombinatoricsGraphNs26 u U U) (IsSubmoduleAbsExistsPred58 : MatrixLinearNs2860 u γ) (q : primeDef_186 p) : ∀ x ∈ convexMeasureDef_686 _ U, polynomial_rings_prop_lem_284 q γ *ᵥ x ∈ convexMeasureDef_686 _ U :=
  submodule_mem_lem_36 _ fun x hx => by
    obtain ⟨d, A, -, d0, e, -⟩ := MatrixLinearNs806.core_arithmetic_exists_lem_586 x x
    rw [← Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 d0.ne' : (d : ℚ_[q.1.1]) ≠ 0), ← mulVec_smul,
      show (d : ℚ_[q.1.1]) • artinGaloisDef_34 _ x = artinGaloisDef_34 _ (submoduleDef_248 A) from funext fun i => by simp [e, artinGaloisDef_34]]
    refine (convexMeasureDef_686 ℚ_[q.1.1] U).closed_of_finiteDimensional.closure_subset (Metric.mem_closure_iff.2 fun ε h => ?_)
    obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one h (Padic.norm_p_lt_one (p := q.1.1))
    obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := c _ (pow_pos q.1.2.pos j) A (e ▸ U.smul_mem _ hx)
    have := polynomial_rings_iff_of_mvpoly_poly_lem_2.1 fun i => Nat.cast_pow (α := ℤ) q.1.1 j ▸ polynomial_rings_eq_lem_4406 i
    rw [matrix_linear_mem_lem_1430, ← dist_eq_norm] at this
    exact ⟨_, submodule_mem_lem_30 mvpoly_poly_eq_lem_1986, ((IsUltrametricDist.dist_triangle_max _ _ _).trans (max_le
      ((dist_eq_norm' _ _).trans_le (norm_le_lem_306 IsSubmoduleAbsExistsPred58 q j A)) this)).trans_lt hj⟩
theorem core_arithmetic_iff_lem_728 (IsSubmoduleAbsExistsPred58 : MatrixLinearNs2860 u γ) (q : primeDef_186 p) (h : MatrixLinearNs774 q.1.1 (u q.1.1) 1) : MatrixLinearNs1248 ‖(q.1.1 : ℚ_[q.1.1])‖ (polynomial_rings_prop_lem_284 q γ - 1) := by
  choose k hk using h
  have := (norm_le_lem_270.1 (IsSubmoduleAbsExistsPred58 _ q.1.2.pos (pow_one q.1.1 ▸ K.core_arithmetic_eq_of_prime_lem_4 hp.out q 1)) q).symm.trans (norm_le_lem_270.1 (core_arithmetic_eq_of_prime_lem_62 hp.out (β := 1)
    ⟨0, .of k, Matrix.ext fun i j => by
      simpa [PolynomialRingsNs1684.matrixMatrixDef_106, Matrix.one_apply] using congrArg (Int.cast : ℤ → ℚ) (hk i j)⟩) q)
  rwa [core_arithmetic_iff_lem_1024, convex_measure_eq_lem_3208, map_sub, map_one] at this
end
theorem matrix_linear_eq_zero_of_prime_lem_6 {D : PolynomialRingsNs280} {p : ℕ} [Fact p.Prime] {u γ t} (q : primeDef_186 p) (IsSubmoduleAbsExistsPred58 : MatrixLinearNs2860 u γ) (polynomial_rings_eq_lem_3886 : CoreArithmeticNs1450.MatrixLinearNs2330 (D := D) q.1.1 u t) {a b}
    (a1 : ad D.L _ (artinGaloisDef_34 _ (submoduleDef_248 t)) *ᵥ a = 0) (mvpoly_poly_eq_lem_1986 : ad D.L _ (artinGaloisDef_34 _ (submoduleDef_248 t)) *ᵥ b = 0) (a2 : polynomial_rings_prop_lem_284 q γ *ᵥ a = a) (polynomial_rings_eq_lem_4406 : polynomial_rings_prop_lem_284 q γ *ᵥ b = b) :
    ad D.L _ a *ᵥ b = 0 := by
  obtain ⟨m, polynomial_rings_eq_lem_3886⟩ := polynomial_rings_eq_lem_3886
  have az : ∀ x : IsPolynomialRingsEqPred490 D.n ℤ, MatrixLinearNs806.matrixMatrixDef_106 (ad D.L ℤ x) = ad D.L ℚ (submoduleDef_248 x) := fun x => Matrix.ext fun i j => by
    simp [ad, submoduleDef_248, Matrix.sum_apply, -zsmul_eq_mul]
  have abelianHeightsDef_526 : 0 < ‖(q.1.1 : ℚ_[q.1.1])‖ := K.core_arithmetic_lt_lem_222 q q.1.2.pos
  have k : ∀ {a}, ad D.L _ (artinGaloisDef_34 _ (submoduleDef_248 t)) *ᵥ a = 0 → polynomial_rings_prop_lem_284 q γ *ᵥ a = a → ∃ N : ℚ_[q.1.1], N ≠ 0 ∧ ∀ j : ℕ, ∃ x, ad D.L ℤ t *ᵥ x = 0 ∧
      (∀ i, (q.1.1 : ℤ) ^ j ∣ (u (q.1.1 ^ j) *ᵥ x - x) i) ∧ ‖N • a - artinGaloisDef_34 _ (submoduleDef_248 x)‖ ≤ ‖(q.1.1 : ℚ_[q.1.1])‖ ^ j := fun {a} a1 a2 => by
    obtain ⟨N, MatrixLinearNs996, h⟩ := artin_galois_exists_lem_670 (LinearMap.ker (ad D.L ℚ (submoduleDef_248 t)).mulVecLin) (a := a) (matrix_linear_mem_of_submodule_lem_112.2 fun φ => by
      rw [LinearMap.mem_ker, mulVecLin_apply, artin_galois_eq_lem_4490, ← matrix_eq_lem_1722, a1]; exact funext fun _ => map_zero φ)
    refine ⟨N, Nat.cast_ne_zero.2 MatrixLinearNs996.ne', fun j => (h _ (pow_pos abelianHeightsDef_526 j)).imp fun x h => ⟨MatrixLinearNs806.matrix_inj_eq_lem_4 (by
      rw [MatrixLinearNs806.matrix_linear_eq_of_matrix_lem_974, az, MatrixLinearNs806.mvpoly_poly_iff_lem_62]; exact h.1), polynomial_rings_iff_of_mvpoly_poly_lem_2.2 ?_, h.2⟩⟩
    have := ((core_arithmetic_iff_lem_1024.1 (IsSubmoduleAbsExistsPred58.int (q := q))).suppCoeffDef one_pos.le _).trans ((one_mul _).trans_le h.2)
    rw [mulVec_sub, mulVec_smul, a2] at this
    rw [matrix_linear_mem_lem_1430, ← dist_eq_norm]
    exact (IsUltrametricDist.dist_triangle_max _ _ _).trans (max_le ((dist_eq_norm _ _).trans_le (norm_le_lem_306 IsSubmoduleAbsExistsPred58 q j x))
      ((IsUltrametricDist.dist_triangle_max _ _ _).trans (max_le ((dist_eq_norm' _ _).trans_le this) ((dist_eq_norm _ _).trans_le h.2))))
  obtain ⟨N, MatrixLinearNs996, ha⟩ := k a1 a2
  obtain ⟨N', WittSubspaceWeightNs10, hb⟩ := k mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406
  refine (smul_eq_zero_iff_right (mul_ne_zero MatrixLinearNs996 WittSubspaceWeightNs10)).1 (polynomial_rings_eq_zero_of_mvpoly_poly_lem (r := ‖N' • b‖ + 2) fun j => ?_)
  obtain ⟨x, x1, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916⟩ := ha (j + m)
  obtain ⟨y, core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩ := hb (j + m)
  have le := pow_le_pow_of_le_one abelianHeightsDef_526.le (norm_le_lem_1184 q _) (Nat.le_add_right j m)
  have h1 := polynomial_rings_iff_of_mvpoly_poly_lem_2.1 (polynomial_rings_eq_lem_3886 x y j x1 core_arithmetic_le_lem_1694 fun i => ⟨core_arithmetic_le_lem_5742 i, y2 i⟩)
  rw [MatrixLinearNs806.matrix_linear_eq_of_matrix_lem_974, az, ← matrix_linear_eq_lem_9230, ← matrix_eq_lem_1722] at h1
  have h2 := ((matrix_norm_eq_lem_4 D.L _).suppCoeffDef (norm_nonneg _) (N' • b)).trans (mul_le_mul_of_nonneg_right (core_arithmetic_le_lem_5916.trans le) (norm_nonneg _))
  have h3 := ((matrix_norm_eq_lem_4 D.L (artinGaloisDef_34 _ (submoduleDef_248 x))).suppCoeffDef (norm_nonneg _) _).trans ((mul_le_of_le_one_left (norm_nonneg _)
    (by simpa using (polynomial_rings_iff_of_mvpoly_poly_lem_2 (l := q.1.1) (b := x) (j := 0)).1 (by simp))).trans (h_val_hyp_172.trans le))
  refine (le_of_eq_of_le (congrArg norm ?_) norm_add₃_le).trans ((add_le_add_three h2 h3 h1).trans_eq (by ring))
  rw [matrix_linear_eq_lem_7996, matrix_linear_eq_zero_lem_1314, sub_mulVec, mulVec_sub, smul_mulVec, mulVec_smul _ N', smul_smul]
  abel
theorem matrix_linear_eq_lem_2638 (val_fld_3436 : F.MatrixLinearNs2856) (val_fld_3346 : F.PolynomialRingsNs1912) (core_arithmetic_eq_lem_19620 : MatrixLinearNs806.IsMatrixLinearEqPred1416) (mkPlacedTensor : IsMatrixLinearEqPred1402) : IsMatrixLinearEqPred856 := by
  intro D C σ y u U m a
  obtain ⟨u', w, -⟩ := (MatrixLinearNs806.matrix_abs_lt_lem_2 D (MatrixLinearNs806.matrixLinearDef_1564 C) σ y y u m).1
  have o := abelian_heights_eq_lem_404 a
  obtain ⟨V, l, t, e⟩ := (val_fld_3346 D U y).1 o
  have q : matrixLinearDef_666 V ⊓ D.pp y = matrixLinearDef_666 U ⊓ D.pp y := Submodule.eq_of_le_of_finrank_le (inf_le_inf_right _ (matrix_linear_iff_lem_238.2 l)) (by
    rw [finrank_eq_lem_152 o, finrank_eq_lem_152 t.1]; exact Nat.mul_le_mul_left 2 ((val_fld_3436 D U y o).2.1 V t.1 e.ge).1)
  obtain ⟨H, h⟩ : ∃ H : MatrixLinearNs1520 D.n, ∀ z, z ∈ H ↔ ad D.L ℝ y *ᵥ matrix_linear_prop_of_prime_lem_26 z = 0 :=
    ⟨LinearMap.ker ((ad D.L ℝ y).mulVecLin.restrictScalars ℚ ∘ₗ (Algebra.linearMap ℚ ℝ).compLeft _), fun _ => Iff.rfl⟩
  have s : U = V ⊔ U ⊓ H := le_antisymm (fun z k => by
    obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := complex_analytic_exists_of_submodule_lem V (fun _ a k => funext fun j => Rat.cast_eq_zero.1
      (congrFun (complex_analytic_eq_zero_lem_56 t.1 _ (submodule_iff_lem_144 a) (complex_analytic_eq_zero_lem_58 k)) j)) z
    have c := sub_mem k (l mvpoly_poly_eq_lem_1986)
    exact Submodule.mem_sup.2 ⟨b, mvpoly_poly_eq_lem_1986, z - b, ⟨c, (h _).2 (complex_analytic_eq_zero_lem_56 t.1 _ (q.ge ⟨o.2.2 _ c, _, rfl⟩).1 fun x r => by
      rw [matrix_eq_lem_1636, complex_analytic_eq_zero_lem_58 polynomial_rings_eq_lem_4406 _ (matrix_linear_mem_of_submodule_lem_232 t.1.2.2 x r), neg_zero])⟩, add_sub_cancel _ _⟩) (sup_le l inf_le_left)
  exact (congrArg₂ (CombinatoricsGraphNs26 u) s s).mpr ((MatrixLinearNs806.k D u u' w _ _ (core_arithmetic_eq_lem_19620 D _ σ y u V m t)).2.1 (U ⊓ H) (U ⊓ H)
    fun N p a k => ⟨a, k, fun i => mkPlacedTensor D _ σ y u m a ((h _).1 k.2) N i p⟩).2


end PureShimura.CoreArithmeticNs1734
