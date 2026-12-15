import Proofs.ArtinGalois.PolynomialRingsNs24CoreArithmetic3952
import Proofs.MatrixLinear.AbelianHeightsNs2MatrixLinearMem
import Proofs.ComplexAnalytic.TorusFourierNs22MvpolyPolyNorm

namespace ExplicitBounds.TorusFourierNs22

open Matrix MvPolynomial
variable {n : Type} [Fintype n] [DecidableEq n]
section

def IsArtinGaloisLePred10 (n : Type) (m : ℕ) : AddSubgroup (WittSubspaceStruct296 n) :=
  (submoduleMatrixPrimeDef n).comap (nsmulAddMonoidHom m)

omit [Fintype n] [DecidableEq n] in
theorem artin_galois_le_lem_1736 {m m' : ℕ} (h : m ∣ m') :
    IsArtinGaloisLePred10 n m ≤ IsArtinGaloisLePred10 n m' := fun a ha => by
  obtain ⟨c, rfl⟩ := h
  change (m * c) • a ∈ submoduleMatrixPrimeDef n
  rw [mul_comm, mul_smul]
  exact (submoduleMatrixPrimeDef n).nsmul_mem ha c

omit [Fintype n] [DecidableEq n] in
theorem artin_galois_mem_lem_1140 {m r : ℕ} (hr : r ≠ 0) {a : WittSubspaceStruct296 n}
    (h : a ∈ IsArtinGaloisLePred10 n m) : (r : ℚ)⁻¹ • a ∈ IsArtinGaloisLePred10 n (m * r) := by
  change (m * r) • _ ∈ submoduleMatrixPrimeDef n
  rwa [mul_smul, ← Nat.cast_smul_eq_nsmul ℚ r, smul_inv_smul₀ (Nat.cast_ne_zero.2 hr)]

omit [DecidableEq n] in
theorem artin_galois_exists_lem_588 {m : ℕ} (hm : m ≠ 0) :
    ∃ F : Set (WittSubspaceStruct296 n), F.Finite ∧ ∀ a ∈ IsArtinGaloisLePred10 n m, ∃ t ∈ F,
      a - t ∈ submoduleMatrixPrimeDef n := by
  let A : Set ℚ := (fun k : ℤ => (k : ℚ) / m) '' Set.Ico 0 m
  have hA : A.Finite := (Set.finite_Ico _ _).image _
  have m0 : (m : ℤ) ≠ 0 := Nat.cast_ne_zero.2 hm
  have k : ∀ x : ℚ, m • x ∈ AddSubgroup.zmultiples (1 : ℚ) →
      ∃ t ∈ A, x - t ∈ AddSubgroup.zmultiples (1 : ℚ) := by
    rintro x ⟨z, hz⟩
    refine ⟨_, ⟨z % m, ⟨Int.emod_nonneg _ m0, Int.emod_lt_of_pos _ (by omega)⟩, rfl⟩, z / m, ?_⟩
    have := congrArg (Int.cast : ℤ → ℚ) (Int.emod_add_mul_ediv z m)
    simp only [zsmul_eq_mul, mul_one, nsmul_eq_mul] at hz ⊢
    have m1 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm
    rw [Int.cast_add, Int.cast_mul, Int.cast_natCast] at this
    field_simp
    linear_combination this + hz
  refine ⟨_, (Set.Finite.pi' fun _ : n => hA).prod (Set.Finite.pi' fun _ : n => hA), fun a ha => ?_⟩
  choose t t1 t2 using fun i => k _ (ha.1 i trivial)
  choose s s1 s2 using fun i => k _ (ha.2 i trivial)
  exact ⟨(t, s), ⟨t1, s1⟩, fun i _ => t2 i, fun i _ => s2 i⟩

omit [DecidableEq n] in
theorem artin_galois_exists_lem_504 {m : ℕ} (hm : m ≠ 0) {g : WittSubspaceStruct296 n →
    ℝ} (hg : ∀ a, ∀ l ∈ submoduleMatrixPrimeDef n, g (a + l) = g a) :
    ∃ a ∈ IsArtinGaloisLePred10 n m, ∀ a' ∈ IsArtinGaloisLePred10 n m, g a' ≤ g a := by
  obtain ⟨F, f1, f2⟩ := artin_galois_exists_lem_588 (n := n) hm
  have : (g '' IsArtinGaloisLePred10 n m).Finite := (f1.image g).subset (by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨t, t1, t2⟩ := f2 a ha
    exact ⟨t, t1, by rw [← hg t _ t2, add_sub_cancel]⟩)
  obtain ⟨_, ⟨a, ha, rfl⟩, k⟩ := Set.exists_max_image _ id this ⟨_, 0, zero_mem _, rfl⟩
  exact ⟨a, ha, fun a' h => k _ ⟨a', h, rfl⟩⟩

theorem artin_galois_exists_lem_350 {A : Type} {ρ m M : ℝ} (hρ : 1 < ρ) (hm : 0 < m)
    {S : Set A} (hS : S.Nonempty)
    {g : A → ℝ} (h : ∀ a ∈ S, m ≤ g a ∧ g a ≤ M ∧ (g a = 0 ∨ ∃ z : ℤ, g a = ρ ^ z)) :
    (∃ a ∈ S, ∀ a' ∈ S, g a' ≤ g a) ∧ ∃ a ∈ S, ∀ a' ∈ S, g a ≤ g a' := by
  obtain ⟨z₁, h₁, -⟩ := exists_mem_Ico_zpow hm hρ
  obtain ⟨z₂, -, h₂⟩ := exists_mem_Ico_zpow (hm.trans_le (le_max_left m M)) hρ
  have : (g '' S).Finite := ((Set.finite_Icc z₁ (z₂ + 1)).image (ρ ^ ·)).subset (by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320 | ⟨z, linear_recurrence_eq_lem_320⟩⟩ := h a ha
    · linarith
    · rw [linear_recurrence_eq_lem_320] at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500
      exact ⟨z, ⟨(zpow_le_zpow_iff_right₀ hρ).1 (h₁.trans linear_recurrence_eq_lem_486), (zpow_le_zpow_iff_right₀ hρ).1
        (linear_recurrence_eq_lem_500.trans ((le_max_right m M).trans h₂.le))⟩, linear_recurrence_eq_lem_320.symm⟩)
  obtain ⟨_, ⟨a, ha, rfl⟩, k⟩ := Set.exists_max_image _ id this (hS.image g)
  obtain ⟨_, ⟨b, hb, rfl⟩, k'⟩ := Set.exists_min_image _ id this (hS.image g)
  exact ⟨⟨a, ha, fun a' h => k _ ⟨a', h, rfl⟩⟩, b, hb, fun a' h => k' _ ⟨a', h, rfl⟩⟩

omit [DecidableEq n] in
theorem artin_galois_prop_lem_3018 {q : ℕ} {f : WittSubspaceStruct296 n → ℝ} (linear_recurrence_eq_lem_96 : ∀ a,
    0 ≤ f a) (f1 : ∀ a, f (-a) = f a)
    (f2 : ∀ a, ∀ l ∈ submoduleMatrixPrimeDef n, f (a + l) = f a)
    (ArtinGaloisNs1956 : ∀ z c s, s = ((q + 2 : ℕ) : ℚ)⁻¹ • (z + (2 * q + 3) • c) →
      ∃ β ∈ IsArtinGaloisLePred10 n (q + 2),
      f z * f c ^ (2 * q + 3) ≤ f (z - s + β) * f (c - s + β) ^ (2 * q + 3))
    (ArtinGaloisNs2232 : ∀ a b c s, s = b + ((q + 2 : ℕ) : ℚ)⁻¹ • q • c → ∃ β ∈ IsArtinGaloisLePred10 n (q + 2),
      f a * (f a * (f b ^ (q + 2) * f c ^ q)) ≤
        f (a - s + β) * (f (-a - s + β) * (f (b - s + β) ^ (q + 2) * f (c - s + β) ^ q)))
    {j : ℕ} {C : ℝ} (hl : ∀ a, ∀ b ∈ IsArtinGaloisLePred10 n ((q + 2) ^ (j + 1)),
      ∃ b' ∈ IsArtinGaloisLePred10 n ((q + 2) ^ j), 0 < f (a + b') ∧ f (a + b) ≤ C * f (a + b'))
    {N : ℕ} (hN : N ≠ 0) {ρ : ℝ} (hρ : 1 < ρ)
    (core_arithmetic_eq_lem_15176 : ∀ i, ∀ a ∈ IsArtinGaloisLePred10 n (N * (q + 2) ^ i), f a = 0 ∨ ∃ z : ℤ, f a = ρ ^ z) :
    ∃ M, 0 < M ∧ ∀ a ∈ IsArtinGaloisLePred10 n N, (∀ b ∈ IsArtinGaloisLePred10 n (q + 2), f (a + b) ≤ M) ∧
      ∃ b ∈ IsArtinGaloisLePred10 n (q + 2), f (a + b) = M := by
  set r := q + 2 with hr
  have abelianHeightsDef_526 : r ≠ 0 := by omega
  have coreArithmeticDef_224 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 abelianHeightsDef_526
  have p0 : ∀ i, r ^ i ≠ 0 := fun i => pow_ne_zero i abelianHeightsDef_526
  let W : ℕ → AddSubgroup (WittSubspaceStruct296 n) := fun i => IsArtinGaloisLePred10 n (N * r ^ i)
  have ArtinGaloisNs1126 : Monotone W :=
    fun i i' h => artin_galois_le_lem_1736 (mul_dvd_mul_left N (pow_dvd_pow r h))
  have CoreArithmeticNs1734 : ∀ {i i'}, i ≤ i' → IsArtinGaloisLePred10 n (r ^ i) ≤ W i' := fun h =>
    artin_galois_le_lem_1736 ((pow_dvd_pow r h).mul_left N)
  have L1 : ∀ i, IsArtinGaloisLePred10 n r ≤ IsArtinGaloisLePred10 n (r ^ (i + 1)) :=
    fun i => artin_galois_le_lem_1736 (dvd_pow_self r i.succ_ne_zero)
  have ArtinGaloisNs1516 : ∀ {i a}, a ∈ IsArtinGaloisLePred10 n (r ^ i) →
    (r : ℚ)⁻¹ • a ∈ IsArtinGaloisLePred10 n (r ^ (i + 1)) := fun h => artin_galois_mem_lem_1140 abelianHeightsDef_526 h
  let V := ⨆ i, W i
  have LinearRecurrenceNs162 : ∀ {a}, a ∈ V ↔ ∃ i, a ∈ W i := AddSubgroup.mem_iSup_of_directed ArtinGaloisNs1126.directed_le
  have CanonicalHeights : ∀ {i}, IsArtinGaloisLePred10 n (r ^ i) ≤ V := fun {i} => (CoreArithmeticNs1734 le_rfl).trans (le_iSup W i)
  have h_le_hyp_8356 : IsArtinGaloisLePred10 n r ≤ V := (L1 0).trans CanonicalHeights
  have convexMeasureDef_100 : ∀ {a}, a ∈ V → (r : ℚ)⁻¹ • a ∈ V := fun h => by
    obtain ⟨i, hi⟩ := LinearRecurrenceNs162.1 h
    exact LinearRecurrenceNs162.2 ⟨i + 1, by
      simpa only [W, pow_succ, mul_assoc] using artin_galois_mem_lem_1140 abelianHeightsDef_526 hi⟩
  have h_mem_hyp_464 : ∀ a ∈ V, f a = 0 ∨ ∃ z : ℤ, f a = ρ ^ z := fun a h => (LinearRecurrenceNs162.1 h).elim fun i => core_arithmetic_eq_lem_15176 i a
  choose B WittSubspaceNs1172 SchemesCurvesNs650 using fun i a => artin_galois_exists_lem_504 (p0 i) (g := fun b =>
    f (a + b))
    fun b l hl => by rw [← add_assoc, f2 _ l hl]
  let φ : ℕ → WittSubspaceStruct296 n → ℝ := fun i a => f (a + B i a)
  have matrix_linear_eq_lem_2540 : ∀ a b, ∀ l ∈ submoduleMatrixPrimeDef n, f (a + l + b) = f (a + b) := fun a b l hl => by
    rw [add_right_comm, f2 _ l hl]
  have h_mem_hyp_3796 : ∀ i a, ∀ l ∈ submoduleMatrixPrimeDef n, φ i (a + l) = φ i a := fun i a l hl => le_antisymm
    ((matrix_linear_eq_lem_2540 a _ l hl).trans_le (SchemesCurvesNs650 i a _ (WittSubspaceNs1172 i _)))
    ((matrix_linear_eq_lem_2540 a _ l hl).symm.trans_le (SchemesCurvesNs650 i (a + l) _ (WittSubspaceNs1172 i a)))
  obtain ⟨c₀, c1, c2, -⟩ := hl 0 0 (zero_mem _)
  rw [zero_add] at c2
  have up : ∃ K, ∀ a ∈ V, f a ≤ K := by
    refine ⟨max 1 (φ (j + 1) 0 ^ (q + 3) / f c₀ ^ q), fun a' h => ?_⟩
    obtain ⟨i, hi⟩ := LinearRecurrenceNs162.1 h
    obtain ⟨a, a1, a2⟩ :=
      artin_galois_exists_lem_504 (mul_ne_zero hN (p0 (i + j + 1))) f2
    refine (a2 a' (ArtinGaloisNs1126 (by omega) hi)).trans (le_max_iff.2 (or_iff_not_imp_left.2 fun h1 => ?_))
    replace h1 := (not_le.1 h1).le
    obtain ⟨β, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := ArtinGaloisNs2232 a a c₀ _ rfl
    have t1 := ArtinGaloisNs1516 (nsmul_mem c1 q)
    generalize (r : ℚ)⁻¹ • q • c₀ = t at t1 polynomial_rings_eq_lem_4406
    have t2 : t ∈ W (i + j + 1) := CoreArithmeticNs1734 (by omega) t1
    have polynomial_rings_eq_lem_3516 : β ∈ W (i + j + 1) := CoreArithmeticNs1734 (by omega) (L1 j mvpoly_poly_eq_lem_1986)
    have e1 : f (a - (a + t) + β) ≤ φ (j + 1) 0 := by
      convert SchemesCurvesNs650 (j + 1) 0 _ (sub_mem (L1 j mvpoly_poly_eq_lem_1986) t1) using 2
      abel
    have e2 := a2 _ (add_mem (sub_mem (neg_mem a1) (add_mem a1 t2)) polynomial_rings_eq_lem_3516)
    have matrix_linear_eq_lem_9940 := a2 _ (add_mem (sub_mem (CoreArithmeticNs1734 (by omega) c1) (add_mem a1 t2)) polynomial_rings_eq_lem_3516)
    have matrix_linear_eq_lem_662 : f a ^ (q + 1) * (f a ^ 3 * f c₀ ^ q) ≤ f a ^ (q + 1) * φ (j + 1) 0 ^ (q + 3) := by
      calc _ = f a * (f a * (f a ^ r * f c₀ ^ q)) := by rw [hr]; ring
        _ ≤ φ (j + 1) 0 * (f a * (φ (j + 1) 0 ^ r * f a ^ q)) := polynomial_rings_eq_lem_4406.trans (mul_le_mul e1
          (mul_le_mul e2 (mul_le_mul (pow_le_pow_left₀ (linear_recurrence_eq_lem_96 _) e1 _) (pow_le_pow_left₀ (linear_recurrence_eq_lem_96 _) matrix_linear_eq_lem_9940 _)
            (pow_nonneg (linear_recurrence_eq_lem_96 _) _) (pow_nonneg (linear_recurrence_eq_lem_96 _) _)) (mul_nonneg (pow_nonneg (linear_recurrence_eq_lem_96 _) _)
              (pow_nonneg (linear_recurrence_eq_lem_96 _) _)) (linear_recurrence_eq_lem_96 _)) (mul_nonneg (linear_recurrence_eq_lem_96 _) (mul_nonneg (pow_nonneg (linear_recurrence_eq_lem_96 _) _)
                (pow_nonneg (linear_recurrence_eq_lem_96 _) _))) (linear_recurrence_eq_lem_96 _))
        _ = _ := by rw [hr]; ring
    rw [le_div_iff₀ (pow_pos c2 q)]
    refine le_trans ?_ (le_of_mul_le_mul_left matrix_linear_eq_lem_662 (pow_pos (by linarith) _))
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ h1 three_ne_zero) (pow_pos c2 q).le
  obtain ⟨K, hK⟩ := up
  obtain ⟨⟨c, ⟨coreArithmeticDef_800, matrix_linear_eq_lem_12938⟩, combinatoricsGraphDef_634⟩, -⟩ :=
    artin_galois_exists_lem_350 hρ c2 (S := {a | a ∈ V ∧ f c₀ ≤ f a})
    ⟨c₀, CanonicalHeights c1, le_rfl⟩ fun a h => ⟨h.2, hK a h.1, h_mem_hyp_464 a h.1⟩
  have M0 : 0 < f c := c2.trans_le matrix_linear_eq_lem_12938
  have hM : ∀ a ∈ V, f a ≤ f c := fun a h =>
    (le_total (f c₀) (f a)).elim (fun k => combinatoricsGraphDef_634 a ⟨h, k⟩) fun k => k.trans matrix_linear_eq_lem_12938
  have I : ∀ i, ∀ a ∈ V, ∀ y ∈ V, φ i (r • (y - a) - (2 * q + 3) • y) * f y ^ (2 * q + 3) ≤
      f c * φ (i + 1) a ^ (2 * q + 3) := fun i a ha y hy => by
    have h_step_hyp_10892 : r • (y - a) - (2 * q + 3) • y ∈ V :=
      sub_mem (nsmul_mem (sub_mem hy ha) _) (nsmul_mem hy _)
    have x1 := WittSubspaceNs1172 i (r • (y - a) - (2 * q + 3) • y)
    obtain ⟨β, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := ArtinGaloisNs1956 (r • (y - a) - (2 * q + 3) • y + B i (r • (y - a) - (2 * q + 3) • y)) y
      (y - a + (r : ℚ)⁻¹ • B i (r • (y - a) - (2 * q + 3) • y)) (by
        rw [add_right_comm, sub_add_cancel, smul_add, ← Nat.cast_smul_eq_nsmul ℚ r,
          inv_smul_smul₀ coreArithmeticDef_224])
    refine polynomial_rings_eq_lem_4406.trans (mul_le_mul (hM _ (add_mem (sub_mem (add_mem h_step_hyp_10892 (CanonicalHeights x1))
      (add_mem (sub_mem hy ha) (CanonicalHeights (ArtinGaloisNs1516 x1)))) (h_le_hyp_8356 mvpoly_poly_eq_lem_1986))) (pow_le_pow_left₀ (linear_recurrence_eq_lem_96 _) ?_ _)
      (pow_nonneg (linear_recurrence_eq_lem_96 _) _) M0.le)
    exact (congrArg f (by abel)).trans_le (SchemesCurvesNs650 (i + 1) a _ (sub_mem (L1 i mvpoly_poly_eq_lem_1986) (ArtinGaloisNs1516 x1)))
  have schemesCurvesDef_408 : ∀ a, 0 < φ j a := fun a => by
    obtain ⟨b, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, -⟩ := hl a 0 (zero_mem _)
    exact linear_recurrence_eq_lem_500.trans_le (SchemesCurvesNs650 j a b linear_recurrence_eq_lem_486)
  have h_step_hyp_18318 : ∀ a, φ (j + 1) a ≤ max C 1 * φ j a := fun a => by
    obtain ⟨b, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := hl a _ (WittSubspaceNs1172 (j + 1) a)
    exact linear_recurrence_eq_lem_320.trans (mul_le_mul (le_max_left _ _) (SchemesCurvesNs650 j a b linear_recurrence_eq_lem_486) linear_recurrence_eq_lem_500.le (by positivity))
  have lo : ∃ m, 0 < m ∧ ∀ a ∈ V, m ≤ φ j a := by
    refine ⟨min 1 (f c₀ ^ (2 * q + 3) / (f c * max C 1 ^ (2 * q + 3))), by positivity,
      fun a' h => ?_⟩
    obtain ⟨i, hi⟩ := LinearRecurrenceNs162.1 h
    obtain ⟨a, a1, a2⟩ :=
      artin_galois_exists_lem_504 (mul_ne_zero hN (p0 (i + j))) (g := fun a =>
      -φ j a)
      fun a l hl => by rw [h_mem_hyp_3796 j a l hl]
    simp only [neg_le_neg_iff] at a2
    refine le_trans (min_le_iff.2 (or_iff_not_imp_left.2 fun h1 => ?_)) (a2 a' (ArtinGaloisNs1126 (by omega) hi))
    replace h1 := (not_le.1 h1).le
    have combinatoricsGraphDef_290 : c₀ ∈ W (i + j) := CoreArithmeticNs1734 (by omega) c1
    have e1 := a2 _ (sub_mem (nsmul_mem (sub_mem combinatoricsGraphDef_290 a1) r) (nsmul_mem combinatoricsGraphDef_290 (2 * q + 3)))
    have e2 := I j a (le_iSup W _ a1) c₀ (CanonicalHeights c1)
    have matrix_linear_eq_lem_9940 := schemesCurvesDef_408 a
    have matrix_linear_eq_lem_662 : φ j a * f c₀ ^ (2 * q + 3) ≤
        φ j a * (φ j a ^ (2 * q + 2) * (f c * max C 1 ^ (2 * q + 3))) :=
      calc _ ≤ _ := mul_le_mul_of_nonneg_right e1 (pow_pos c2 _).le
        _ ≤ _ := e2
        _ ≤ f c * (max C 1 * φ j a) ^ (2 * q + 3) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (linear_recurrence_eq_lem_96 _) (h_step_hyp_18318 a) _) M0.le
        _ = _ := by ring
    rw [div_le_iff₀ (by positivity)]
    exact (le_of_mul_le_mul_left matrix_linear_eq_lem_662 matrix_linear_eq_lem_9940).trans (mul_le_mul_of_nonneg_right
      (pow_le_of_le_one matrix_linear_eq_lem_9940.le h1 (by omega)) (by positivity))
  obtain ⟨m, m0, hm⟩ := lo
  have val : ∀ i, ∀ a ∈ V, m ≤ φ (j + i) a ∧ φ (j + i) a ≤ f c ∧
      (φ (j + i) a = 0 ∨ ∃ z : ℤ, φ (j + i) a = ρ ^ z) := fun i a h =>
    ⟨(hm a h).trans (SchemesCurvesNs650 _ a _ (artin_galois_le_lem_1736 (pow_dvd_pow r (by omega)) (WittSubspaceNs1172 j a))),
      hM _ (add_mem h (CanonicalHeights (WittSubspaceNs1172 _ _))), h_mem_hyp_464 _ (add_mem h (CanonicalHeights (WittSubspaceNs1172 _ _)))⟩
  choose u u1 core_arithmetic_eq_lem_20322 using fun i =>
    (artin_galois_exists_lem_350 hρ m0 (S := (V : Set (WittSubspaceStruct296 n))) ⟨0,
      V.zero_mem⟩ (val i)).2
  obtain ⟨⟨i, -, hi⟩, -⟩ := artin_galois_exists_lem_350 hρ m0 (S := Set.univ) ⟨0, trivial⟩
    (g := fun i => φ (j + i) (u i)) fun i _ => val i _ (u1 i)
  have top : ∀ a ∈ V, ∃ x ∈ IsArtinGaloisLePred10 n (r ^ (j + (i + 1))), f (a + x) = f c := fun a h => by
    refine ⟨_, WittSubspaceNs1172 _ a, le_antisymm (val (i + 1) a h).2.1 (le_trans ?_ (core_arithmetic_eq_lem_20322 (i + 1) a h))⟩
    have e1 := I (j + i) _ (u1 (i + 1)) c coreArithmeticDef_800
    have e2 := (hi (i + 1) trivial).trans (core_arithmetic_eq_lem_20322 i _ (sub_mem (nsmul_mem (sub_mem coreArithmeticDef_800 (u1 (i + 1))) r)
      (nsmul_mem coreArithmeticDef_800 (2 * q + 3))))
    have matrix_linear_eq_lem_9940 := m0.trans_le (val (i + 1) _ (u1 (i + 1))).1
    have matrix_linear_eq_lem_662 := (mul_le_mul_of_nonneg_right e2 (pow_pos M0 (2 * q + 3)).le).trans e1
    change _ ≤ f c * φ (j + (i + 1)) _ ^ _ at matrix_linear_eq_lem_662
    generalize φ (j + (i + 1)) (u (i + 1)) = μ at matrix_linear_eq_lem_9940 matrix_linear_eq_lem_662
    refine le_of_pow_le_pow_left₀ (n := 2 * q + 2) (by omega) matrix_linear_eq_lem_9940.le
      (le_of_mul_le_mul_left ?_ (mul_pos matrix_linear_eq_lem_9940 M0))
    exact (by ring : _ = _).trans_le (matrix_linear_eq_lem_662.trans_eq (by ring))
  have tV := convexMeasureDef_100 (nsmul_mem coreArithmeticDef_800 q)
  have step : ∀ a ∈ V, ∀ b ∈ V, f a = f c → f b = f c →
      ∃ β ∈ IsArtinGaloisLePred10 n r, f (a - (b + (r : ℚ)⁻¹ • q • c) + β) = f c :=
        fun a ha b hb e e' => by
    obtain ⟨β, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := ArtinGaloisNs2232 a b c _ rfl
    have k : ∀ x ∈ V, f (x - (b + (r : ℚ)⁻¹ • q • c) + β) ≤ f c := fun x hx =>
      hM _ (add_mem (sub_mem hx (add_mem hb tV)) (h_le_hyp_8356 mvpoly_poly_eq_lem_1986))
    refine ⟨β, mvpoly_poly_eq_lem_1986, le_antisymm (k a ha) (le_of_mul_le_mul_right (a := f c * (f c ^ r * f c ^ q))
      ?_ (by positivity))⟩
    rw [e, e'] at polynomial_rings_eq_lem_4406
    refine polynomial_rings_eq_lem_4406.trans (mul_le_mul_of_nonneg_left (mul_le_mul (k _ (neg_mem ha)) (mul_le_mul
      (pow_le_pow_left₀ (linear_recurrence_eq_lem_96 _) (k b hb) _) (pow_le_pow_left₀ (linear_recurrence_eq_lem_96 _) (k c coreArithmeticDef_800) _)
      (pow_nonneg (linear_recurrence_eq_lem_96 _) _) (by positivity)) (mul_nonneg (pow_nonneg (linear_recurrence_eq_lem_96 _) _)
        (pow_nonneg (linear_recurrence_eq_lem_96 _) _)) M0.le) (linear_recurrence_eq_lem_96 _))
  generalize (r : ℚ)⁻¹ • q • c = t at tV step
  let H : WittSubspaceStruct296 n → Prop := fun a => a ∈ V ∧ ∃ β ∈ IsArtinGaloisLePred10 n r, f (a + t + β) = f c
  have Ha : ∀ a b, H a → H b → H (a + b) := by
    rintro a b ⟨a1, α, a2, a3⟩ ⟨mvpoly_poly_eq_lem_1986, β, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩
    obtain ⟨γ, g1, g2⟩ := step _ (add_mem (add_mem a1 tV) (h_le_hyp_8356 a2)) _
      (neg_mem (add_mem (add_mem mvpoly_poly_eq_lem_1986 tV) (h_le_hyp_8356 polynomial_rings_eq_lem_4406))) a3 ((f1 _).trans polynomial_rings_eq_lem_3516)
    refine ⟨add_mem a1 mvpoly_poly_eq_lem_1986, α + β + γ, add_mem (add_mem a2 polynomial_rings_eq_lem_4406) g1, ?_⟩
    convert g2 using 2
    abel
  have Hn : ∀ a k, H a → H ((k + 1) • a) := fun a k h => by
    induction k with
    | zero => simpa using h
    | succ k ih => rw [succ_nsmul]; exact Ha _ _ ih h
  have all : ∀ a ∈ V, H a := fun a h => by
    have : ∀ k, ∃ a' ∈ V, r ^ k • a' = a := fun k => by
      induction k with
      | zero => exact ⟨a, h, by simp⟩
      | succ k ih =>
        obtain ⟨a', linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := ih
        exact ⟨_, convexMeasureDef_100 linear_recurrence_eq_lem_486, by
          rw [pow_succ, mul_smul, ← Nat.cast_smul_eq_nsmul ℚ r, smul_inv_smul₀ coreArithmeticDef_224, linear_recurrence_eq_lem_500]⟩
    obtain ⟨a', linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := this (j + (i + 1))
    obtain ⟨x, x1, core_arithmetic_le_lem_5742⟩ := top _ (add_mem linear_recurrence_eq_lem_486 tV)
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (p0 (j + (i + 1)))
    obtain ⟨-, β, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := Hn (a' + x) k ⟨add_mem linear_recurrence_eq_lem_486 (CanonicalHeights x1), 0, zero_mem _, by
      rw [add_zero, add_right_comm, core_arithmetic_le_lem_5742]⟩
    rw [← Nat.succ_eq_add_one, ← hk, smul_add, linear_recurrence_eq_lem_500, add_right_comm a, add_right_comm _ _ β,
      f2 _ (_ • x) x1] at polynomial_rings_eq_lem_4406
    exact ⟨h, β, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩
  refine ⟨f c, M0, fun a ha => ?_⟩
  have sumZmodDef_22 : a ∈ V := LinearRecurrenceNs162.2 ⟨0, by simpa [W] using ha⟩
  obtain ⟨-, β, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := all _ (sub_mem sumZmodDef_22 tV)
  exact ⟨fun b hb => hM _ (add_mem sumZmodDef_22 (h_le_hyp_8356 hb)), β, mvpoly_poly_eq_lem_1986, by rwa [sub_add_cancel] at polynomial_rings_eq_lem_4406⟩

variable {k : Type} [NormedField k] {r : ℕ} {e : ℚ → k} {θ : WittSubspaceStruct296 n → k}

theorem norm_eq_lem_168 (h : ArtinGaloisNs1016 r e θ) (s : ℚ) : ‖e s‖ = 1 := by
  have e1 : ‖e 1‖ = 1 := by simp [h.one]
  have e0 : ‖e 0‖ = 1 := by
    have := congrArg norm (h.add 1 0)
    rwa [add_zero, norm_mul, e1, one_mul, eq_comm] at this
  have p : ∀ (m : ℕ) t, ‖e (m * t)‖ = ‖e t‖ ^ m := fun m t => by
    induction m with
    | zero => simpa using e0
    | succ m ih => rw [Nat.cast_succ, add_one_mul, h.add, norm_mul, ih, pow_succ]
  have z : ∀ m : ℕ, ‖e m‖ = 1 := fun m => by simpa [e1] using p m 1
  rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) s.den_ne_zero, ← p, mul_comm, Rat.mul_den_eq_num]
  obtain ⟨m, k | k⟩ := s.num.eq_nat_or_neg <;> rw [k]
  · exact z m
  · have := congrArg norm (h.add (-m) m)
    rw [neg_add_cancel, norm_mul, z, e0, mul_one] at this
    simpa using this.symm

theorem norm_sum_exists_of_card_lem_2 [IsUltrametricDist k] (h : ArtinGaloisNs1016 r e θ)
    (hr : r ≠ 0) (h₁ : ‖(r : k)‖ = 1) {ι : Type}
    [Fintype ι] (hι : Fintype.card ι = 2 * r) (v : ι → WittSubspaceStruct296 n) :
    ∃ β ∈ IsArtinGaloisLePred10 n r, ∏ i, ‖θ (v i)‖ ≤ ∏ i, ‖θ (v i - (r : ℚ)⁻¹ • ∑ j, v j + β)‖ := by
  have coreArithmeticDef_224 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hr
  have : NeZero r := ⟨hr⟩
  let σ := (Fintype.equivFinOfCardEq hι).symm
  obtain ⟨c, hc⟩ := h.norm_sum_exists_of_card_lem
  have e1 := congrArg norm (hc fun i => v (σ i) - (r : ℚ)⁻¹ • ∑ j, v j)
  have e2 : ∑ i, (v (σ i) - (r : ℚ)⁻¹ • ∑ j, v j) = -∑ j, v j := by
    rw [Finset.sum_sub_distrib, σ.sum_comp, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      mul_smul, ← Nat.cast_smul_eq_nsmul ℚ r, smul_inv_smul₀ coreArithmeticDef_224, two_smul]
    abel
  obtain ⟨b, hb⟩ := Finite.exists_max fun b : CoreArithmeticStruct10 n r =>
    ∏ i, ‖θ (v i - (r : ℚ)⁻¹ • ∑ j, v j + wittSubspaceDef_624 b)‖
  refine ⟨wittSubspaceDef_624 b, ⟨fun i _ => ⟨(b.1 i : ℕ), ?_⟩, fun i _ => ⟨(b.2 i : ℕ), ?_⟩⟩, ?_⟩
  · simp [wittSubspaceDef_624, mul_div_cancel₀ _ coreArithmeticDef_224]
  · simp [wittSubspaceDef_624, mul_div_cancel₀ _ coreArithmeticDef_224]
  simp only [e2, smul_neg, sub_neg_eq_add, sub_add_cancel, norm_mul, norm_pow, h₁, one_pow, one_mul,
    norm_prod] at e1
  rw [← σ.prod_comp, e1]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun b' _ => ?_
  rw [norm_mul, norm_eq_lem_168 h, one_mul, norm_prod]
  exact (σ.prod_comp fun i => ‖θ (v i - (r : ℚ)⁻¹ • ∑ j, v j + wittSubspaceDef_624 b')‖).trans_le
    (hb b')

end

theorem ArtinGaloisNs1016.norm_exists_lem_208 {k : Type} [NormedField k]
    [IsUltrametricDist k] {r : ℕ} {e : ℚ → k}
    {θ : WittSubspaceStruct296 n → k} (h : ArtinGaloisNs1016 r e θ) (hr : 2 ≤ r) (h₁ : ‖(r : k)‖ = 1)
      (h₂ : IsMvpolyPolyNormExistsPred2 r θ)
    (h₃ : ∀ N : ℕ, N ≠ 0 → ∃ ρ : ℝ, 1 < ρ ∧ ∀ a j, (N * r ^ j) • a ∈ submoduleMatrixPrimeDef n →
      θ a = 0 ∨ ∃ z : ℤ, ‖θ a‖ = ρ ^ z) :
    ∃ a₀, θ a₀ ≠ 0 ∧ ∀ a, ‖θ a‖ ≤ ‖θ a₀‖ ∧ ∃ b, r • b ∈ submoduleMatrixPrimeDef n ∧
      ‖θ (a + b)‖ = ‖θ a₀‖ := by
  obtain ⟨q, rfl⟩ : ∃ q, r = q + 2 := ⟨r - 2, by omega⟩
  obtain ⟨j, C, hl⟩ := h₂
  have coreArithmeticDef_224 : ((q + 2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have f2 : ∀ a, ∀ l ∈ submoduleMatrixPrimeDef n, ‖θ (a + l)‖ = ‖θ a‖ := fun a l hl => by
    rw [h.convex_measure_exists_lem_240 a l hl, norm_mul, norm_eq_lem_168 h, one_mul]
  have key : ∀ N : ℕ, N ≠ 0 → ∃ M, 0 < M ∧ ∀ a ∈ IsArtinGaloisLePred10 n N,
    (∀ b ∈ IsArtinGaloisLePred10 n (q + 2), ‖θ (a + b)‖ ≤ M) ∧
      ∃ b ∈ IsArtinGaloisLePred10 n (q + 2), ‖θ (a + b)‖ = M := fun N hN => by
    obtain ⟨ρ, hρ, core_arithmetic_eq_lem_15176⟩ := h₃ N hN
    refine artin_galois_prop_lem_3018 (f := fun a => ‖θ a‖) (fun _ =>
      norm_nonneg _) (fun a => by rw [h.even]) f2 ?_ ?_
      (j := j) (C := C) (fun a b hb => (hl a b hb).imp fun _ k =>
        ⟨k.1, norm_pos_iff.2 k.2.1, k.2.2⟩) hN hρ
      fun i a ha => (core_arithmetic_eq_lem_15176 a i ha).imp_left norm_eq_zero.2
    · rintro z c _ rfl
      simpa only [Fintype.prod_option, Fintype.sum_option, Option.elim, Finset.prod_const,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin] using
        norm_sum_exists_of_card_lem_2 h (by omega) h₁ (ι := Option (Fin (2 * q + 3))) (by
          simp; ring) fun o => o.elim z fun _ => c
    · rintro a b c _ rfl
      have := norm_sum_exists_of_card_lem_2 h (by
        omega) h₁ (ι := Option (Option (Fin (q + 2) ⊕ Fin q))) (by simp; ring)
        fun o => o.elim a fun o => o.elim (-a) (Sum.elim (fun _ => b) fun _ => c)
      simp only [Fintype.prod_option, Fintype.sum_option, Option.elim, Finset.prod_const,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, Fintype.prod_sum_type,
        Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, h.even, add_neg_cancel_left] at this
      rwa [smul_add, ← Nat.cast_smul_eq_nsmul ℚ (q + 2), inv_smul_smul₀ coreArithmeticDef_224] at this
  obtain ⟨M, M0, hM⟩ := key 1 one_ne_zero
  obtain ⟨linear_recurrence_eq_lem_486, a₀, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320⟩ := hM 0 (zero_mem _)
  simp only [zero_add] at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_320
  refine ⟨a₀, norm_pos_iff.1 (linear_recurrence_eq_lem_320 ▸ M0), fun a => ?_⟩
  obtain ⟨N, hN, ha⟩ : ∃ N : ℕ, N ≠ 0 ∧ a ∈ IsArtinGaloisLePred10 n N := by
    have : ∀ (x : ℚ) (N : ℕ), x.den ∣ N → N • x ∈ AddSubgroup.zmultiples (1 : ℚ) := by
      rintro x _ ⟨c, rfl⟩
      exact ⟨c * x.num, by simp [← Rat.mul_den_eq_num]; ring⟩
    exact ⟨(∏ i, (a.1 i).den) * ∏ i, (a.2 i).den, by positivity, fun i _ => this _ _
      ((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_right _), fun i _ => this _ _
      ((Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _)⟩
  obtain ⟨M', -, hM'⟩ := key N hN
  obtain ⟨linear_recurrence_eq_lem_844, b, linear_recurrence_eq_lem_372, core_arithmetic_le_of_matrix_zmod_lem⟩ := hM' 0 (zero_mem _)
  simp only [zero_add] at linear_recurrence_eq_lem_844 core_arithmetic_le_of_matrix_zmod_lem
  obtain rfl : M' = ‖θ a₀‖ := le_antisymm (core_arithmetic_le_of_matrix_zmod_lem ▸ linear_recurrence_eq_lem_320 ▸ linear_recurrence_eq_lem_486 b linear_recurrence_eq_lem_372) (linear_recurrence_eq_lem_844 _ linear_recurrence_eq_lem_500)
  exact ⟨by simpa using (hM' a ha).1 0 (zero_mem _), (hM' a ha).2⟩

end ExplicitBounds.TorusFourierNs22

section

open ExplicitBounds.PolynomialRingsNs24
namespace ExplicitBounds.TorusFourierNs22

open Matrix
variable {n : Type} [Fintype n] [DecidableEq n] {M : artinGaloisDef_1604} [NumberField M] {E : ℚ →
    artinGaloisDef_782} {θ : WittSubspaceStruct296 n → artinGaloisDef_782}
  {Φ : primeDef_158 M →* AddMonoid.End (WittSubspaceStruct296 n ⧸ submoduleMatrixPrimeDef n)} {e : artinGaloisDef_782 →+* ℂ}
    {Ω : Matrix n n ℂ} {c : ℂ} {l : ℕ}
  {L : AddSubgroup (WittSubspaceStruct296 n)} {R : Finset (WittSubspaceStruct296 n)} {F : MatrixStruct42 n → ℂ}

def IsArtinGaloisPropPred146 (Φ : primeDef_158 M →* AddMonoid.End (WittSubspaceStruct296 n ⧸ submoduleMatrixPrimeDef n))
    (g : primeDef_158 M) (A : ℕ) : Prop :=
  ∀ y, A • y = 0 → Φ g y = y

theorem artin_galois_exists_lem_656 (h : CoreArithmeticStruct440 E θ Φ) (g : primeDef_158 M) {N : ℕ}
    (hN : N ≠ 0) : ∃ U, IsWittSubspacePropPred48 E θ g.1 N U ∧
    (∀ a : WittSubspaceStruct296 n, N • a ∈ submoduleMatrixPrimeDef n → Φ g a = U a) ∧
      ∀ A, A ∣ N → IsArtinGaloisPropPred146 Φ g A → ∀ a, A • a ∈ submoduleMatrixPrimeDef n →
        U a - a ∈ submoduleMatrixPrimeDef n := by
  obtain ⟨U, u1, core_arithmetic_eq_lem_20322⟩ := h.law g N hN
  refine ⟨U, u1, core_arithmetic_eq_lem_20322, ?_⟩
  rintro A ⟨c, rfl⟩ f a ha
  rw [← QuotientAddGroup.eq_iff_sub_mem, ← core_arithmetic_eq_lem_20322 a (by
    rw [mul_comm, mul_smul]; exact nsmul_mem ha c)]
  exact f _ ((QuotientAddGroup.eq_zero_iff (A • a)).2 ha)

theorem artin_galois_mem_lem_204 {A B : ℕ} (h : A ∣ B) {a : WittSubspaceStruct296 n}
    (ha : A • a ∈ submoduleMatrixPrimeDef n) : B • a ∈ submoduleMatrixPrimeDef n :=
  artin_galois_le_lem_1736 h ha

theorem artin_galois_eq_lem_6464 (h : CoreArithmeticStruct440 E θ Φ) {g : primeDef_158 M} {m : ℕ}
    (hm : m ≠ 0) (f : IsArtinGaloisPropPred146 Φ g (2 * m ^ 2))
    {a : WittSubspaceStruct296 n} (ha : m • a ∈ submoduleMatrixPrimeDef n) : g.1 (θ a) = θ a := by
  obtain ⟨U, u1, -, wittMvpolyPolyDef_84⟩ := artin_galois_exists_lem_656 h g (N := 2 * m ^ 2) (by positivity)
  obtain ⟨y, core_arithmetic_le_lem_1694, y2, h_val_hyp_172⟩ := matrix_linear_exists_lem_262 (h.matrixDef_210 2 le_rfl) hm (wittMvpolyPolyDef_84 _ dvd_rfl f) ha
  rw [(u1.2 a (artin_galois_mem_lem_204 ⟨2 * m, by ring⟩ ha)).1, y2,
    (h.matrixDef_210 2 le_rfl).convex_measure_exists_lem_240 _ _ core_arithmetic_le_lem_1694, h_val_hyp_172, one_mul]

theorem artin_galois_prop_lem_424 {g : primeDef_158 M} {A : ℕ} (hA : A ≠ 0) (h₁ : IsArtinGaloisPropPred146 Φ g A)
    (h₂ : ∀ j, IsArtinGaloisPropPred146 Φ g (2 ^ j)) (j : ℕ) : IsArtinGaloisPropPred146 Φ g (A * 2 ^ j) := by
  intro D h
  obtain ⟨k, c, hc, e, he⟩ := coprime_exists_lem_8 (r := 2) A hA
  obtain ⟨x, y, u⟩ := Nat.isCoprime_iff_coprime.2 (hc.pow_right (k + j))
  have e1 : D = x • c • D + y • 2 ^ (k + j) • D := by
    rw [← natCast_zsmul, ← natCast_zsmul, smul_smul, smul_smul, ← add_smul, u, one_smul]
  rw [e1, map_add, map_zsmul, map_zsmul, h₂ (k + j) (c • D) (by
    rw [smul_smul, show 2 ^ (k + j) * c = e * (A * 2 ^ j) by
      rw [pow_add]; linear_combination 2 ^ j * he, mul_smul, h, smul_zero]), h₁ _ (by
    rw [smul_smul, show A * 2 ^ (k + j) = 2 ^ k * (A * 2 ^ j) by ring, mul_smul, h, smul_zero])]

theorem artin_galois_prop_lem_1110 (h : CoreArithmeticStruct440 E θ Φ) {A : ℕ} (hA : A ≠ 0) :
    ∃ (K : artinGaloisDef_1604) (_ : NumberField K) (le : M ≤ K),
    ∀ g : primeDef_158 K, IsArtinGaloisPropPred146 Φ (core_arithmetic_prop_of_inj_lem le g) A := by
  obtain ⟨S, hS⟩ := h.cont A hA
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (S : Set artinGaloisDef_782)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ =>
      ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x).isIntegral
  exact ⟨M ⊔ IntermediateField.adjoin ℚ (S : Set artinGaloisDef_782), ⟨⟩, le_sup_left, fun g =>
    hS _ fun t ht =>
    g.2 t (le_sup_right (a := M) (IntermediateField.subset_adjoin _ _ ht))⟩

theorem norm_exists_of_prime_lem_4 (h : CoreArithmeticStruct440 E θ Φ)
    (k : MatrixStruct30 e Ω c E θ) [Fact l.Prime] (h2 : ¬ l ∣ 2)
    (ι : artinGaloisDef_782 →+* PadicAlgCl l) (u : ∀ g : primeDef_158 M, IsPrimePropPred8 ι 1 g.1 → ∀ j,
      IsArtinGaloisPropPred146 Φ g (2 ^ j)) :
    ∃ a₀, 2 • a₀ ∈ submoduleMatrixPrimeDef n ∧ θ a₀ ≠ 0 ∧ ∀ a, ‖ι (θ a)‖ ≤ ‖ι (θ a₀)‖ ∧
      ∃ b, 2 • b ∈ submoduleMatrixPrimeDef n ∧ ‖ι (θ (a + b))‖ = ‖ι (θ a₀)‖ := by
  obtain ⟨a₀, z0, IsMatrixLinearLePred76⟩ :=
    (matrix_linear_eq_lem_11216 (h.matrixDef_210 2 le_rfl) ι).norm_exists_lem_208 le_rfl
    (norm_eq_of_prime_lem_4 h2)
    (complex_analytic_eq_lem_466 k.sg le_rfl e k.mvpolyPolyDef_720 ι) fun N MatrixLinearNs996 => by
      obtain ⟨K, _, le, hK⟩ := artin_galois_prop_lem_1110 h (A := 2 * N ^ 2) (by positivity)
      obtain ⟨ρ, h_step_hyp_18308, hρ⟩ := norm_eq_of_prime_lem_6 ι K
      refine ⟨ρ, h_step_hyp_18308, fun a j ha => ?_⟩
      obtain ⟨w, hw⟩ := Place.artin_galois_eq_lem_10572 K l ι (θ a) fun g hg =>
        artin_galois_eq_lem_6464 h (g := core_arithmetic_prop_of_inj_lem le g) (m := N * 2 ^ j) (by positivity) (by
          rw [show 2 * (N * 2 ^ j) ^ 2 = 2 * N ^ 2 * 2 ^ (2 * j) by ring]
          exact artin_galois_prop_lem_424 (by positivity) (hK g) (u _ hg) _) ha
      by_cases polynomial_rings_lt_lem_158 : w = 0
      · left
        simpa [polynomial_rings_lt_lem_158] using hw
      · exact Or.inr (hw ▸ hρ w polynomial_rings_lt_lem_158)
  obtain ⟨b, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := (IsMatrixLinearLePred76 0).2
  rw [zero_add] at polynomial_rings_eq_lem_4406
  refine ⟨b, mvpoly_poly_eq_lem_1986, fun d => z0 (norm_eq_zero.1 (by rw [← polynomial_rings_eq_lem_4406, d, map_zero, norm_zero])), ?_⟩
  rwa [polynomial_rings_eq_lem_4406]

end ExplicitBounds.TorusFourierNs22

end
