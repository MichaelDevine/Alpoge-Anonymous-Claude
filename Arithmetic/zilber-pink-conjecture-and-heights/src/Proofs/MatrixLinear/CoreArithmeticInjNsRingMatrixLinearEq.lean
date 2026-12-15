import Proofs.CoreArithmetic.ComplexAnalyticNs108ArtinGaloisFrames

set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs2372.CoreArithmeticInjNs
open Matrix MatrixLinearNs2372.ComplexAnalyticNs108
variable {g : ℕ}

lemma matrix_linear_eq_lem_6746 (a b : ArtinGaloisFramesNs g) : coreArithmeticDef_62 a b = ∑ j, (a (.inr j) * b (.inl j) - a (.inl j) * b (.inr j)) := by
  have : J (Fin g) ℤ *ᵥ b = Sum.elim (fun j => - b (.inr j)) (fun j => b (.inl j)) := by
    rw [J, fromBlocks_mulVec]; ext (j | j) <;> simp [neg_mulVec]
  rw [coreArithmeticDef_62, this, dotProduct, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Sum.elim_inl, Sum.elim_inr]; ring
lemma matrix_linear_eq_zero_lem_1124 (a b : ArtinGaloisFramesNs g) : coreArithmeticDef_62 b a = -coreArithmeticDef_62 a b := by
  rw [matrix_linear_eq_lem_6746, matrix_linear_eq_lem_6746, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring
@[simp] lemma matrix_linear_eq_zero_lem_1598 (a : ArtinGaloisFramesNs g) : coreArithmeticDef_62 a a = 0 := by have := matrix_linear_eq_zero_lem_1124 a a; omega
@[simp] lemma matrix_linear_eq_lem_7984 (a b c : ArtinGaloisFramesNs g) : coreArithmeticDef_62 (a + b) c = coreArithmeticDef_62 a c + coreArithmeticDef_62 b c := by simp [coreArithmeticDef_62, add_dotProduct]
@[simp] lemma matrix_linear_eq_lem_2212 (a b c : ArtinGaloisFramesNs g) : coreArithmeticDef_62 a (b + c) = coreArithmeticDef_62 a b + coreArithmeticDef_62 a c := by
  simp [coreArithmeticDef_62, mulVec_add, dotProduct_add]
@[simp] lemma matrix_linear_eq_lem_5892 (k : ℤ) (a b : ArtinGaloisFramesNs g) : coreArithmeticDef_62 (k • a) b = k * coreArithmeticDef_62 a b := by
  rw [coreArithmeticDef_62, coreArithmeticDef_62, smul_dotProduct, smul_eq_mul]
@[simp] lemma matrix_linear_eq_lem_10496 (k : ℤ) (a b : ArtinGaloisFramesNs g) : coreArithmeticDef_62 a (k • b) = k * coreArithmeticDef_62 a b := by
  rw [coreArithmeticDef_62, coreArithmeticDef_62, mulVec_smul, dotProduct_smul, smul_eq_mul]
@[simp] lemma matrix_linear_eq_lem_7912 (a b : ArtinGaloisFramesNs g) : coreArithmeticDef_62 (-a) b = -coreArithmeticDef_62 a b := by simp [coreArithmeticDef_62]
@[simp] lemma matrix_linear_eq_lem_13932 (a b : ArtinGaloisFramesNs g) : coreArithmeticDef_62 a (-b) = -coreArithmeticDef_62 a b := by simp [coreArithmeticDef_62, mulVec_neg]
@[simp] lemma matrix_linear_eq_lem_2928 (a b c : ArtinGaloisFramesNs g) : coreArithmeticDef_62 (a - b) c = coreArithmeticDef_62 a c - coreArithmeticDef_62 b c := by
  rw [sub_eq_add_neg, matrix_linear_eq_lem_7984, matrix_linear_eq_lem_7912]; ring
@[simp] lemma matrix_linear_eq_zero_lem_1376 (a b c : ArtinGaloisFramesNs g) : coreArithmeticDef_62 a (b - c) = coreArithmeticDef_62 a b - coreArithmeticDef_62 a c := by
  rw [sub_eq_add_neg, matrix_linear_eq_lem_2212, matrix_linear_eq_lem_13932]; ring
@[simp] lemma matrix_linear_eq_zero_lem_992 (a : ArtinGaloisFramesNs g) : coreArithmeticDef_62 0 a = 0 := by simp [coreArithmeticDef_62]
@[simp] lemma matrix_linear_eq_zero_lem_186 (a : ArtinGaloisFramesNs g) : coreArithmeticDef_62 a 0 = 0 := by simp [coreArithmeticDef_62]
lemma matrix_linear_eq_lem_13994 (k : ℤ) (n : ArtinGaloisFramesNs g) : sumDef_8 (k • n) = k ^ 2 * sumDef_8 n := by
  rw [sumDef_8, sumDef_8, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring

section ring
variable {F : Type} [CommRing F] {h : ℤ} {ζ : ℤ → F} {u : ArtinGaloisFramesNs g → F}

lemma matrix_linear_eq_lem_6748 (S : WittSubspaceNs1120 h ζ u) (a : ℤ) : ζ a * ζ (-a) = 1 := by rw [← S.core_arithmetic_le_lem_4540, add_neg_cancel, S.z0]
lemma matrix_linear_eq_lem_2342 (S : WittSubspaceNs1120 h ζ u) (a : ℤ) : IsUnit (ζ a) := IsUnit.of_mul_eq_one _ (matrix_linear_eq_lem_6748 S a)
lemma abs_eq_lem_578 (S : WittSubspaceNs1120 h ζ u) (a : ℤ) (n : ℕ) : ζ (n * a) = ζ a ^ n := by
  induction n with
  | zero => simp [S.z0]
  | succ n ih => rw [pow_succ, ← ih, ← S.core_arithmetic_le_lem_4540]; congr 1; push_cast; ring
lemma abs_eq_lem_82 (S : WittSubspaceNs1120 h ζ u) {t : ℤ} (ht : ζ t = 1) (n : ℤ) : ζ (t * n) = 1 := by
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · rw [mul_comm, abs_eq_lem_578 S, ht, one_pow]
  · have := matrix_linear_eq_lem_6748 S (k * t)
    rw [abs_eq_lem_578 S, ht, one_pow, one_mul] at this
    rw [← this]; congr 1; ring
lemma matrix_linear_eq_lem_7680 (S : WittSubspaceNs1120 h ζ u) (n : ℤ) : ζ (8 * h ^ 2 * n) = 1 := by
  refine abs_eq_lem_82 S ?_ n
  have : 8 * h ^ 2 = 4 * h ^ 2 + 4 * h ^ 2 := by ring
  rw [this, S.core_arithmetic_le_lem_4540, S.prop_fld_1124]; ring
lemma matrix_linear_eq_lem_12598 (S : WittSubspaceNs1120 h ζ u) {a b : ℤ} (n : ℤ) (e : a = b + 8 * h ^ 2 * n) : ζ a = ζ b := by
  rw [e, S.core_arithmetic_le_lem_4540, matrix_linear_eq_lem_7680 S, mul_one]
lemma core_arithmetic_eq_lem_23608 (S : WittSubspaceNs1120 h ζ u) (a n : ArtinGaloisFramesNs g) : u (a + (4 * h) • n) = ζ (4 * h * coreArithmeticDef_62 n a) * u a := by
  have : (4 * h) • n = (2 * h) • ((2 : ℤ) • n) := by module
  rw [this, S.convex_measure_exists_lem_240, matrix_linear_eq_lem_13994, matrix_linear_eq_lem_5892]
  congr 1
  exact matrix_linear_eq_lem_12598 S (2 * sumDef_8 n) (by ring)

lemma matrix_linear_eq_lem_11118 {F' : Type} [CommRing F'] (S : WittSubspaceNs1120 h ζ u) (f : F →+* F') :
    WittSubspaceNs1120 h (fun n => f (ζ n)) (fun a => f (u a)) where
  z0 := by simp [S.z0]
  core_arithmetic_le_lem_4540 a b := by simp [S.core_arithmetic_le_lem_4540]
  prop_fld_1124 := by simp [S.prop_fld_1124]
  even a := by simp [S.even]
  convex_measure_exists_lem_240 a n := by simp only [S.convex_measure_exists_lem_240, map_mul]
  core_arithmetic_prop_of_sum_lem_62 := S.core_arithmetic_prop_of_sum_lem_62.imp fun s R a b c d y e => by
    have := congrArg f (R a b c d y e)
    simpa only [map_mul, map_pow, map_sum, map_ofNat] using this
lemma matrix_linear_prop_of_inj_lem_34 {F' : Type} [CommRing F'] (f : F →+* F') (hf : Function.Injective f)
    (S : WittSubspaceNs1120 h (fun n => f (ζ n)) (fun a => f (u a))) : WittSubspaceNs1120 h ζ u where
  z0 := hf (by simpa using S.z0)
  core_arithmetic_le_lem_4540 a b := hf (by simpa using S.core_arithmetic_le_lem_4540 a b)
  prop_fld_1124 := hf (by simpa using S.prop_fld_1124)
  even a := hf (S.even a)
  convex_measure_exists_lem_240 a n := hf (by simpa only [map_mul] using S.convex_measure_exists_lem_240 a n)
  core_arithmetic_prop_of_sum_lem_62 := S.core_arithmetic_prop_of_sum_lem_62.imp fun s R a b c d y e => hf (by
    simpa only [map_mul, map_pow, map_sum, map_ofNat] using R a b c d y e)
lemma matrix_linear_eq_lem_6698 (S : WittSubspaceNs1120 h ζ u) (κ : F) : WittSubspaceNs1120 h ζ (fun a => κ * u a) where
  z0 := S.z0
  core_arithmetic_le_lem_4540 := S.core_arithmetic_le_lem_4540
  prop_fld_1124 := S.prop_fld_1124
  even a := by simp [S.even]
  convex_measure_exists_lem_240 a n := by simp only [S.convex_measure_exists_lem_240]; ring
  core_arithmetic_prop_of_sum_lem_62 := S.core_arithmetic_prop_of_sum_lem_62.imp fun s R a b c d y e => by
    have := congrArg (fun t => κ ^ 4 * t) (R a b c d y e)
    simp only [Finset.mul_sum] at this
    refine Eq.trans (by ring) (this.trans (Finset.sum_congr rfl fun m _ => by ring))
lemma matrix_linear_eq_lem_10962 (k : ℤ) (S : WittSubspaceNs1120 (k * h) ζ u) :
    WittSubspaceNs1120 h (fun n => ζ (k ^ 2 * n)) (fun a => u (k • a)) where
  z0 := by simp [S.z0]
  core_arithmetic_le_lem_4540 a b := by rw [mul_add, S.core_arithmetic_le_lem_4540]
  prop_fld_1124 := by rw [← S.prop_fld_1124]; congr 1; ring
  even a := by rw [smul_neg, S.even]
  convex_measure_exists_lem_240 a n := by
    have : k • (a + (2 * h) • n) = k • a + (2 * (k * h)) • n := by module
    rw [this, S.convex_measure_exists_lem_240, matrix_linear_eq_lem_10496]; congr 2; ring
  core_arithmetic_prop_of_sum_lem_62 := S.core_arithmetic_prop_of_sum_lem_62.imp fun s R a b c d y e => by
    have e' : k • a + k • b + k • c + k • d + (2 : ℤ) • (k • y) = 0 := by
      have := congrArg (fun t => k • t) e
      simp only [smul_zero] at this
      rw [← this]; module
    rw [R _ _ _ _ _ e']
    refine Finset.sum_congr rfl fun m _ => ?_
    have q : ∀ x : ArtinGaloisFramesNs g, k • x + k • y + (k * h) • coreArithmeticDef_20 m = k • (x + y + h • coreArithmeticDef_20 m) := fun x => by module
    rw [q, q, q, q, matrix_linear_eq_lem_5892]; congr 2; ring
lemma matrix_linear_eq_lem_6398 (k : ℤ) (H : PolynomialRingsNs300 (k * h) u) : PolynomialRingsNs300 h (fun a => u (k • a)) := fun a => by
  obtain ⟨m, hm⟩ := H (k • a)
  refine ⟨m, ?_⟩
  have : k • (a + h • m) = k • a + (k * h) • m := by module
  simpa only [this] using hm
end ring

lemma matrix_linear_finite_lem_12 {α : Type} (f : ArtinGaloisFramesNs g → α) {N : ℤ} (hN : N ≠ 0) (hf : ∀ a n, f (a + N • n) = f a) :
    (Set.range f).Finite := by
  refine ((Set.finite_Icc (0 : ArtinGaloisFramesNs g) fun _ => |N|).image f).subset ?_
  rintro _ ⟨a, rfl⟩
  refine ⟨fun i => a i % N, ⟨fun i => Int.emod_nonneg _ hN, fun i => (Int.emod_lt_abs _ hN).le⟩, ?_⟩
  rw [← hf _ fun i => a i / N]
  congr 1; ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact Int.emod_add_mul_ediv _ _
lemma combinatorics_graph_exists_lem_178 {α : Type} [LinearOrder α] (f : ArtinGaloisFramesNs g → α) {N : ℤ} (hN : N ≠ 0)
    (hf : ∀ a n, f (a + N • n) = f a) : ∃ a, ∀ b, f b ≤ f a := by
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := Set.exists_max_image _ id (matrix_linear_finite_lem_12 f hN hf) (Set.range_nonempty f)
  exact ⟨a, fun b => ha _ ⟨b, rfl⟩⟩
lemma matrix_linear_exists_lem_642 {α : Type} [LinearOrder α] (f : ArtinGaloisFramesNs g → α) {N : ℤ} (hN : N ≠ 0)
    (hf : ∀ a n, f (a + N • n) = f a) : ∃ a, ∀ b, f a ≤ f b := by
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := Set.exists_min_image _ id (matrix_linear_finite_lem_12 f hN hf) (Set.range_nonempty f)
  exact ⟨a, fun b => ha _ ⟨b, rfl⟩⟩

lemma matrix_linear_mem_of_ideal_submodule_lem_2 {Q ι : Type} [AddCommGroup Q] (p : ι → Q) (hf : (Set.range p).Finite)
    (h : ∀ a, ∃ b c, p a = (2 : ℤ) • (p b + p c)) : ∃ D : ℕ, Odd D ∧ ∀ a, D • p a = 0 := by
  obtain ⟨r, hr, h0⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    (Ideal.span {(2 : ℤ)}) (Submodule.span ℤ (Set.range p)) (Submodule.fg_span hf) (by
      rw [Submodule.span_le]
      rintro _ ⟨a, rfl⟩
      obtain ⟨b, c, e⟩ := h a
      rw [e]
      exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _)
        (add_mem (Submodule.subset_span ⟨b, rfl⟩) (Submodule.subset_span ⟨c, rfl⟩)))
  rw [Ideal.mem_span_singleton] at hr
  refine ⟨r.natAbs, ?_, fun a => ?_⟩
  · rw [Int.natAbs_odd]; obtain ⟨k, hk⟩ := hr; exact ⟨k, by omega⟩
  · have := h0 _ (Submodule.subset_span ⟨a, rfl⟩)
    rw [← natCast_zsmul]
    rcases Int.natAbs_eq r with e | e
    · rw [← e]; exact this
    · rw [← neg_eq_zero, ← neg_smul, ← e]; exact this

section trop
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ]

structure MatrixLinearRingNs2 (h : ℤ) (φ ψ : ArtinGaloisFramesNs g → Γ) : Prop where
  even : ∀ a, φ (-a) = φ a
  core_arithmetic_prop_of_sum_lem_62 : ∀ a b c d y : ArtinGaloisFramesNs g, a + b + c + d + (2 : ℤ) • y = 0 → ∃ m : ArtinGaloisFramesNs g, φ a * φ b * φ c * φ d ≤
    φ (a + y + h • m) * φ (b + y + h • m) * φ (c + y + h • m) * φ (d + y + h • m)
  le : ∀ a m, φ (a + h • m) ≤ ψ a
  ex : ∀ a, ∃ m, φ (a + h • m) = ψ a
variable {h l : ℤ} {φ ψ : ArtinGaloisFramesNs g → Γ}

lemma MatrixLinearRingNs2.witt_subspace_le_of_fin_place_ideal_lem_2 (T : MatrixLinearRingNs2 h φ ψ) (a b m : ArtinGaloisFramesNs g) (e : b = a + h • m) : φ b ≤ ψ a := e ▸ T.le a m
lemma MatrixLinearRingNs2.matrix_linear_le_lem_2210 (T : MatrixLinearRingNs2 h φ ψ) (a b m : ArtinGaloisFramesNs g) (e : b = -(a + h • m)) : φ b ≤ ψ a := by
  rw [e, T.even]; exact T.le a m
lemma MatrixLinearRingNs2.convex_measure_exists_lem_240 (T : MatrixLinearRingNs2 h φ ψ) (a n : ArtinGaloisFramesNs g) : ψ (a + h • n) = ψ a := by
  apply le_antisymm
  · obtain ⟨m, hm⟩ := T.ex (a + h • n)
    rw [← hm]; exact T.witt_subspace_le_of_fin_place_ideal_lem_2 _ _ (n + m) (by module)
  · obtain ⟨m, hm⟩ := T.ex a
    rw [← hm]; exact T.witt_subspace_le_of_fin_place_ideal_lem_2 _ _ (m - n) (by module)

lemma MatrixLinearRingNs2.matrix_linear_le_lem_1194 (T : MatrixLinearRingNs2 (2 * l) φ ψ) (X Y : ArtinGaloisFramesNs g) :
    ∃ s : ArtinGaloisFramesNs g, ψ (X + Y) * ψ (X - Y) * ψ 0 * ψ 0 ≤ (ψ (X + l • s) * ψ (Y + l • s)) ^ 2 := by
  obtain ⟨m1, h1⟩ := T.ex (X + Y)
  obtain ⟨log_sum_prod_exists_lem, h2⟩ := T.ex (X - Y)
  obtain ⟨abelian_heights_eq_lem_2914, h3⟩ := T.ex 0
  obtain ⟨s, hs⟩ : ∃ s, s = m1 + log_sum_prod_exists_lem + (2 : ℤ) • abelian_heights_eq_lem_2914 := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ := T.core_arithmetic_prop_of_sum_lem_62 (X + Y + (2 * l) • m1) (X - Y + (2 * l) • log_sum_prod_exists_lem) (0 + (2 * l) • abelian_heights_eq_lem_2914)
    (0 + (2 * l) • abelian_heights_eq_lem_2914) (-X - l • s) (by rw [hs]; module)
  rw [h1, h2, h3] at hm
  refine ⟨s, hm.trans ?_⟩
  have e1 := T.witt_subspace_le_of_fin_place_ideal_lem_2 (Y + l • s) (X + Y + (2 * l) • m1 + (-X - l • s) + (2 * l) • m) (m1 + m - s) (by module)
  have e2 := T.matrix_linear_le_lem_2210 (Y + l • s) (X - Y + (2 * l) • log_sum_prod_exists_lem + (-X - l • s) + (2 * l) • m) (-log_sum_prod_exists_lem - m) (by module)
  have matrix_linear_eq_lem_9940 := T.matrix_linear_le_lem_2210 (X + l • s) (0 + (2 * l) • abelian_heights_eq_lem_2914 + (-X - l • s) + (2 * l) • m) (-abelian_heights_eq_lem_2914 - m) (by module)
  calc _ ≤ ψ (Y + l • s) * ψ (Y + l • s) * ψ (X + l • s) * ψ (X + l • s) :=
        mul_le_mul' (mul_le_mul' (mul_le_mul' e1 e2) matrix_linear_eq_lem_9940) matrix_linear_eq_lem_9940
    _ = _ := by rw [sq]; ac_rfl
lemma MatrixLinearRingNs2.matrix_linear_le_lem_1846 (T : MatrixLinearRingNs2 (2 * l) φ ψ) (X Y s : ArtinGaloisFramesNs g) :
    (ψ (X + l • s) * ψ (Y + l • s)) ^ 2 ≤ ψ (X + Y) * ψ (X - Y) * ψ 0 * ψ 0 := by
  obtain ⟨n1, h1⟩ := T.ex (X + l • s)
  obtain ⟨polynomial_rings_not_lem_24, h2⟩ := T.ex (Y + l • s)
  obtain ⟨p, hp⟩ : ∃ p, p = X + l • s + (2 * l) • n1 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = Y + l • s + (2 * l) • polynomial_rings_not_lem_24 := ⟨_, rfl⟩
  rw [← hp] at h1; rw [← hq] at h2
  obtain ⟨m, hm⟩ := T.core_arithmetic_prop_of_sum_lem_62 p p q (-q) (-p) (by module)
  rw [T.even, h1, h2] at hm
  have e1 := T.witt_subspace_le_of_fin_place_ideal_lem_2 0 (p + -p + (2 * l) • m) m (by module)
  have e2 := T.matrix_linear_le_lem_2210 (X - Y) (q + -p + (2 * l) • m) (n1 - polynomial_rings_not_lem_24 - m) (by rw [hp, hq]; module)
  have matrix_linear_eq_lem_9940 := T.matrix_linear_le_lem_2210 (X + Y) (-q + -p + (2 * l) • m) (s + n1 + polynomial_rings_not_lem_24 - m) (by rw [hp, hq]; module)
  calc _ = ψ (X + l • s) * ψ (X + l • s) * ψ (Y + l • s) * ψ (Y + l • s) := by rw [sq]; ac_rfl
    _ ≤ _ := hm
    _ ≤ ψ 0 * ψ 0 * ψ (X - Y) * ψ (X + Y) := mul_le_mul' (mul_le_mul' (mul_le_mul' e1 e1) e2) matrix_linear_eq_lem_9940
    _ = _ := by ac_rfl
lemma MatrixLinearRingNs2.artin_galois_eq_lem_1714 (T : MatrixLinearRingNs2 (2 * l) φ ψ) (X Y : ArtinGaloisFramesNs g) :
    ∃ s : ArtinGaloisFramesNs g, ψ (X + Y) * ψ (X - Y) * ψ 0 * ψ 0 = (ψ (X + l • s) * ψ (Y + l • s)) ^ 2 := by
  obtain ⟨s, hs⟩ := T.matrix_linear_le_lem_1194 X Y
  exact ⟨s, le_antisymm hs (T.matrix_linear_le_lem_1846 X Y s)⟩

lemma MatrixLinearRingNs2.matrix_linear_mem_lem_8 (T : MatrixLinearRingNs2 (2 * l) φ ψ) (hl : Odd l) (h0 : ∀ a, ψ a ≠ 0) (H : Subgroup Γˣ)
    (hc : ∀ c, Units.mk0 _ (h0 (l • c)) ∈ H) : ∃ D : ℕ, Odd D ∧ ∀ a, Units.mk0 _ (h0 a) ^ D ∈ H := by
  obtain ⟨k, hk⟩ := hl
  let p : ArtinGaloisFramesNs g → Γˣ ⧸ H := fun a => QuotientGroup.mk (Units.mk0 _ (h0 a))
  have p1 : ∀ c, p (l • c) = 1 := fun c => (QuotientGroup.eq_one_iff _).2 (hc c)
  have p0 : p 0 = 1 := by simpa using p1 0
  obtain ⟨D, hD, hp⟩ := matrix_linear_mem_of_ideal_submodule_lem_2 (fun a => Additive.ofMul (p a))
    (matrix_linear_finite_lem_12 _ (N := 2 * l) (by omega) fun a n => by simp only [p, T.convex_measure_exists_lem_240]) fun a => by
      obtain ⟨s, hs⟩ := T.artin_galois_eq_lem_1714 ((-k) • a + l • a) ((-k) • a)
      have e1 : (-k) • a + l • a + (-k) • a = a := by rw [hk]; module
      have e2 : (-k) • a + l • a - (-k) • a = l • a := by module
      rw [e1, e2] at hs
      refine ⟨(-k) • a + l • a + l • s, (-k) • a + l • s, ?_⟩
      have : p a * p (l • a) * p 0 * p 0 = (p ((-k) • a + l • a + l • s) * p ((-k) • a + l • s)) ^ 2 := by
        simp only [p, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_pow]
        congr 1; ext; simpa using hs
      rw [p1, p0, mul_one, mul_one, mul_one] at this
      rw [this, ofMul_pow, ofMul_mul, two_smul, two_smul]
  refine ⟨D, hD, fun a => ?_⟩
  have := hp a
  rw [← ofMul_pow, ofMul_eq_zero] at this
  exact (QuotientGroup.eq_one_iff _).1 (by rw [QuotientGroup.mk_pow]; exact this)

lemma MatrixLinearRingNs2.submodule_abs_le_of_matrix_lem (T : MatrixLinearRingNs2 (2 * l) φ ψ) (hl : Odd l) (h0 : ∀ a, ψ a ≠ 0) {t : Γ} (ht : t ≠ 0) (e : ℕ)
    (hc : ∀ c, ∃ n : ℤ, ψ (l • c) ^ e = t ^ n) :
    ∃ D : ℕ, Odd D ∧ ∀ a, ∃ k : ℤ, ψ a ^ (D * e) = t ^ k := by
  obtain ⟨D, hD, hp⟩ := T.matrix_linear_mem_lem_8 hl h0 ((Subgroup.zpowers (Units.mk0 t ht)).comap (powMonoidHom e)) fun c => by
    obtain ⟨n, hn⟩ := hc c
    exact ⟨n, by ext; simpa using hn.symm⟩
  refine ⟨D, hD, fun a => ?_⟩
  obtain ⟨k, hk⟩ := hp a
  refine ⟨k, ?_⟩
  have := congrArg Units.val hk
  rw [pow_mul]; simpa using this.symm

lemma MatrixLinearRingNs2.IsMatrixLinearPropPred (T : MatrixLinearRingNs2 (2 * l) φ ψ) (hl : l ≠ 0) (h0 : ∀ a, ψ a ≠ 0) (hc : ∀ c, ψ (l • c) = 1)
    (a : ArtinGaloisFramesNs g) : ψ a = 1 := by
  have z : ψ 0 = 1 := by simpa using hc 0
  have up : ∀ a, ψ a ≤ 1 := by
    obtain ⟨b, hb⟩ := combinatorics_graph_exists_lem_178 ψ (N := 2 * l) (by omega) T.convex_measure_exists_lem_240
    have := T.matrix_linear_le_lem_1846 b b 0
    rw [smul_zero, add_zero, sub_self, z, mul_one, mul_one, mul_one] at this
    have h3 : ψ b ^ 3 * ψ b ≤ 1 * ψ b := by
      rw [one_mul]; refine le_trans (le_of_eq ?_) (this.trans (hb _)); rw [← sq, ← pow_mul, ← pow_succ]
    have h4 := le_of_mul_le_mul_right h3 (zero_lt_iff.2 (h0 b))
    exact fun a => (hb a).trans ((pow_le_one_iff_of_nonneg zero_le' (by norm_num)).1 h4)
  have key : ∀ a, ∃ s, ∀ s', ψ (a + l • s') ≤ ψ (a + l • s) := fun a =>
    combinatorics_graph_exists_lem_178 (fun s => ψ (a + l • s)) (N := 2) (by norm_num) fun s n => by
      have : a + l • (s + (2 : ℤ) • n) = a + l • s + (2 * l) • n := by module
      rw [this, T.convex_measure_exists_lem_240]
  choose s hs using key
  obtain ⟨b, hb⟩ := matrix_linear_exists_lem_642 (fun a => ψ (a + l • s a)) hl fun a n => by
    apply le_antisymm
    · refine le_trans (le_of_eq ?_) (hs a (n + s (a + l • n))); congr 1; module
    · refine le_trans (le_of_eq ?_) (hs (a + l • n) (s a - n)); congr 1; module
  have hb1 : 1 ≤ ψ (b + l • s b) := by
    obtain ⟨r, hr⟩ := T.matrix_linear_le_lem_1194 (b + l • s (b + b)) b
    have e1 : b + l • s (b + b) + b = b + b + l • s (b + b) := by module
    have e2 : b + l • s (b + b) - b = l • s (b + b) := by module
    have matrix_linear_eq_lem_9940 : b + l • s (b + b) + l • r = b + l • (s (b + b) + r) := by module
    rw [e1, e2, matrix_linear_eq_lem_9940, hc, z, mul_one, mul_one, mul_one] at hr
    have h3 : 1 * ψ (b + l • s b) ≤ ψ (b + l • s b) ^ 3 * ψ (b + l • s b) := by
      rw [one_mul]
      refine ((hb _).trans hr).trans (le_trans (pow_le_pow_left₀ zero_le' (mul_le_mul' (hs _ _) (hs _ _)) 2)
        (le_of_eq ?_))
      rw [← sq, ← pow_mul, ← pow_succ]
    have h4 := le_of_mul_le_mul_right h3 (zero_lt_iff.2 (h0 _))
    exact (one_le_pow_iff_of_nonneg zero_le' (by norm_num)).1 h4
  have h1 : ψ (a + l • s a) = 1 := le_antisymm (up _) (hb1.trans (hb a))
  have := T.matrix_linear_le_lem_1846 (a + l • s a) (l • s a) 0
  rw [smul_zero, add_zero, add_zero, h1, hc, z, add_sub_cancel_right] at this
  refine le_antisymm (up a) ?_
  simp only [mul_one, one_pow] at this
  exact this.trans (mul_le_of_le_one_left' (up _))
end trop

end MatrixLinearNs2372.CoreArithmeticInjNs
