import Proofs.MatrixLinear.CoreArithmeticInjNsRingMatrixLinearEq

set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs2372.CoreArithmeticInjNs
open Matrix MatrixLinearNs2372.ComplexAnalyticNs108
variable {g : ℕ}

lemma abs_dvd_lem_10 {l : ℤ} {d : ArtinGaloisFramesNs g} (H : ∀ n, l ∣ coreArithmeticDef_62 n d) (i : artinGaloisDef_1040 g) : l ∣ d i := by
  rcases i with j | j
  · have := H (Pi.single (.inr j) 1)
    simpa [coreArithmeticDef_62, J, fromBlocks_mulVec] using this
  · have := H (Pi.single (.inl j) 1)
    simpa [coreArithmeticDef_62, J, fromBlocks_mulVec, neg_mulVec] using this
lemma matrix_eq_lem_1104 {N : ℕ} {A B : AbelianHeightsNs14 g ℤ} : TensorLiouvilleNs68 N A B ↔ ∃ C : AbelianHeightsNs14 g ℤ, A = B + (N : ℤ) • C := by
  constructor
  · intro H
    choose C hC using H
    refine ⟨Matrix.of C, ?_⟩
    ext i j
    have := hC i j
    simp only [Matrix.sub_apply] at this
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    omega
  · rintro ⟨C, rfl⟩ i j
    exact ⟨C i j, by rw [add_sub_cancel_left, Matrix.smul_apply, smul_eq_mul]⟩

section inj
variable {F : Type} [Field F] {l : ℤ} {ζ : ℤ → F} {u : ArtinGaloisFramesNs g → F}

def W (ζ : ℤ → F) (u : ArtinGaloisFramesNs g → F) (x c : ArtinGaloisFramesNs g) : F := ζ (coreArithmeticDef_62 x c) * u (c + x)
def CoreArithmeticInjNs2 (l : ℤ) (ζ : ℤ → F) (u : ArtinGaloisFramesNs g → F) (x x' : ArtinGaloisFramesNs g) (κ : F) : Prop :=
  ∀ c, W ζ u x (l • c) = κ * W ζ u x' (l • c)

lemma core_arithmetic_exists_lem_1242 (S : WittSubspaceNs1120 (2 * l) ζ u) (H : PolynomialRingsNs300 (2 * l) u) (x : ArtinGaloisFramesNs g) : ∃ c, W ζ u x (l • c) ≠ 0 := by
  obtain ⟨m, hm⟩ := H x
  refine ⟨(2 : ℤ) • m, mul_ne_zero (matrix_linear_eq_lem_2342 S _).ne_zero ?_⟩
  have : l • (2 : ℤ) • m + x = x + (2 * l) • m := by module
  rwa [this]
lemma CoreArithmeticInjNs2.core_arithmetic_eq_lem_114 (x : ArtinGaloisFramesNs g) : CoreArithmeticInjNs2 l ζ u x x 1 := fun _ => (one_mul _).symm
lemma CoreArithmeticInjNs2.trans {x y z : ArtinGaloisFramesNs g} {α β : F} (h1 : CoreArithmeticInjNs2 l ζ u x y α) (h2 : CoreArithmeticInjNs2 l ζ u y z β) :
    CoreArithmeticInjNs2 l ζ u x z (α * β) := fun c => by rw [h1, h2, mul_assoc]
lemma CoreArithmeticInjNs2.matrix_linear_eq_of_mvpoly_poly_lem_8 (S : WittSubspaceNs1120 (2 * l) ζ u) (H : PolynomialRingsNs300 (2 * l) u) {x y : ArtinGaloisFramesNs g} {α β : F} (h1 : CoreArithmeticInjNs2 l ζ u x y α)
    (h2 : CoreArithmeticInjNs2 l ζ u x y β) : α = β := by
  obtain ⟨c, hc⟩ := core_arithmetic_exists_lem_1242 S H y
  exact mul_right_cancel₀ hc ((h1 c).symm.trans (h2 c))
lemma CoreArithmeticInjNs2.matrix_linear_ne_zero_of_matrix_lem_2 (S : WittSubspaceNs1120 (2 * l) ζ u) (H : PolynomialRingsNs300 (2 * l) u) {x y : ArtinGaloisFramesNs g} {α : F} (h1 : CoreArithmeticInjNs2 l ζ u x y α) : α ≠ 0 := by
  obtain ⟨c, hc⟩ := core_arithmetic_exists_lem_1242 S H x
  rintro rfl
  exact hc (by rw [h1, zero_mul])

lemma core_arithmetic_prop_of_sum_lem_64 (S : WittSubspaceNs1120 (2 * l) ζ u) (x y a b c s : ArtinGaloisFramesNs g) :
    2 ^ g * (W ζ u (x + y) (l • a) * W ζ u (x - y) (l • b) * u (l • c) * u (l • ((2 : ℤ) • s - a - b - c))) =
      ∑ m : artinGaloisDef_1040 g → Fin 2, ζ (16 * l ^ 2 * S.core_arithmetic_prop_of_sum_lem_62.choose m - 4 * l ^ 2 * coreArithmeticDef_62 s (coreArithmeticDef_20 m)) *
        (W ζ u y (l • (a - s + (2 : ℤ) • coreArithmeticDef_20 m)) * W ζ u y (l • (s - b - (2 : ℤ) • coreArithmeticDef_20 m)) *
          W ζ u x (l • (s - c - (2 : ℤ) • coreArithmeticDef_20 m)) * W ζ u x (l • (a + b + c - s - (2 : ℤ) • coreArithmeticDef_20 m))) := by
  have R := S.core_arithmetic_prop_of_sum_lem_62.choose_spec (l • a + (x + y)) (l • b + (x - y)) (l • c) (l • ((2 : ℤ) • s - a - b - c))
    (-(l • s) - x) (by module)
  have R' := congrArg (fun t => ζ (coreArithmeticDef_62 (x + y) (l • a)) * ζ (coreArithmeticDef_62 (x - y) (l • b)) * t) R
  simp only [Finset.mul_sum] at R'
  refine Eq.trans (by simp only [W]; ring) (R'.trans (Finset.sum_congr rfl fun m _ => ?_))
  have e1 : l • a + (x + y) + (-(l • s) - x) + (2 * l) • coreArithmeticDef_20 m = l • (a - s + (2 : ℤ) • coreArithmeticDef_20 m) + y := by module
  have e2 : l • b + (x - y) + (-(l • s) - x) + (2 * l) • coreArithmeticDef_20 m = -(l • (s - b - (2 : ℤ) • coreArithmeticDef_20 m) + y) := by module
  have matrix_linear_eq_lem_9940 : l • c + (-(l • s) - x) + (2 * l) • coreArithmeticDef_20 m = -(l • (s - c - (2 : ℤ) • coreArithmeticDef_20 m) + x) := by module
  have matrix_linear_eq_lem_662 : l • ((2 : ℤ) • s - a - b - c) + (-(l • s) - x) + (2 * l) • coreArithmeticDef_20 m =
    -(l • (a + b + c - s - (2 : ℤ) • coreArithmeticDef_20 m) + x) := by module
  rw [e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, S.even, S.even, S.even]
  have z : ζ (coreArithmeticDef_62 (x + y) (l • a)) * ζ (coreArithmeticDef_62 (x - y) (l • b)) * 
      ζ (4 * (2 * l) ^ 2 * S.core_arithmetic_prop_of_sum_lem_62.choose m + 2 * (2 * l) * coreArithmeticDef_62 (-(l • s) - x) (coreArithmeticDef_20 m)) =
      ζ (16 * l ^ 2 * S.core_arithmetic_prop_of_sum_lem_62.choose m - 4 * l ^ 2 * coreArithmeticDef_62 s (coreArithmeticDef_20 m)) * ζ (coreArithmeticDef_62 y (l • (a - s + (2 : ℤ) • coreArithmeticDef_20 m))) *
        ζ (coreArithmeticDef_62 y (l • (s - b - (2 : ℤ) • coreArithmeticDef_20 m))) * ζ (coreArithmeticDef_62 x (l • (s - c - (2 : ℤ) • coreArithmeticDef_20 m))) *
          ζ (coreArithmeticDef_62 x (l • (a + b + c - s - (2 : ℤ) • coreArithmeticDef_20 m))) := by
    simp only [← S.core_arithmetic_le_lem_4540]; congr 1
    simp only [matrix_linear_eq_lem_7984, matrix_linear_eq_lem_2212, matrix_linear_eq_lem_2928, matrix_linear_eq_zero_lem_1376, matrix_linear_eq_lem_7912, matrix_linear_eq_lem_5892, matrix_linear_eq_lem_10496]; ring
  simp only [W]
  linear_combination (u (l • (a - s + (2 : ℤ) • coreArithmeticDef_20 m) + y) * u (l • (s - b - (2 : ℤ) • coreArithmeticDef_20 m) + y) *
    u (l • (s - c - (2 : ℤ) • coreArithmeticDef_20 m) + x) * u (l • (a + b + c - s - (2 : ℤ) • coreArithmeticDef_20 m) + x)) * z

lemma CoreArithmeticInjNs2.add (S : WittSubspaceNs1120 (2 * l) ζ u) (H : PolynomialRingsNs300 (2 * l) u) (h2 : (2 : F) ≠ 0) {x x' y y' : ArtinGaloisFramesNs g} {α β : F}
    (hx : CoreArithmeticInjNs2 l ζ u x x' α) (hy : CoreArithmeticInjNs2 l ζ u y y' β) (a b : ArtinGaloisFramesNs g) :
    W ζ u (x + y) (l • a) * W ζ u (x - y) (l • b) =
      α ^ 2 * β ^ 2 * (W ζ u (x' + y') (l • a) * W ζ u (x' - y') (l • b)) := by
  obtain ⟨m, hm⟩ := H (l • (a + b))
  obtain ⟨m', hm'⟩ := H 0
  have e1 : l • (a + b) + (2 * l) • m = l • (a + b + (2 : ℤ) • m) := by module
  have e2 : (0 : ArtinGaloisFramesNs g) + (2 * l) • m' = l • ((2 : ℤ) • (a + b + m + m') - a - b - (a + b + (2 : ℤ) • m)) := by
    module
  rw [e1] at hm; rw [e2] at hm'
  have R := core_arithmetic_prop_of_sum_lem_64 S x y a b (a + b + (2 : ℤ) • m) (a + b + m + m')
  have R' := congrArg (fun t => α ^ 2 * β ^ 2 * t)
    (core_arithmetic_prop_of_sum_lem_64 S x' y' a b (a + b + (2 : ℤ) • m) (a + b + m + m'))
  simp only [Finset.mul_sum] at R'
  have E := R.trans ((Finset.sum_congr rfl fun m _ => by rw [hx, hx, hy, hy]; ring).trans R'.symm)
  refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero g h2) (mul_ne_zero hm hm')) ?_
  linear_combination E

lemma core_arithmetic_eq_lem_1134 (S : WittSubspaceNs1120 (2 * l) ζ u) (x n : ArtinGaloisFramesNs g) : CoreArithmeticInjNs2 l ζ u (x + (16 * l) • n) x (ζ (16 * l * coreArithmeticDef_62 n x)) := fun c => by
  have : l • c + (x + (16 * l) • n) = l • c + x + (4 * (2 * l)) • ((2 : ℤ) • n) := by module
  rw [W, W, this, core_arithmetic_eq_lem_23608 S, ← mul_assoc (ζ _) (ζ _) (u _), ← mul_assoc (ζ _) (ζ _) (u _), ← S.core_arithmetic_le_lem_4540, ← S.core_arithmetic_le_lem_4540]
  congr 1
  refine matrix_linear_eq_lem_12598 S (coreArithmeticDef_62 n c) ?_
  simp only [matrix_linear_eq_lem_7984, matrix_linear_eq_lem_2212, matrix_linear_eq_lem_5892, matrix_linear_eq_lem_10496]; ring

lemma inj (L : ℕ) (hL : Odd L) (S : WittSubspaceNs1120 (2 * L) ζ u) (H : PolynomialRingsNs300 (2 * L) u) (h2 : (2 : F) ≠ 0) (hP : MatrixLinearNs120 L ζ)
    {x x' : ArtinGaloisFramesNs g} {κ : F} (hx : CoreArithmeticInjNs2 L ζ u x x' κ) (i : artinGaloisDef_1040 g) : (L : ℤ) ∣ (x - x') i := by
  obtain ⟨d, hd⟩ : ∃ d, d = x - x' := ⟨_, rfl⟩
  rw [← hd]
  obtain ⟨h_mem_hyp_2270, h1⟩ : ∃ h_mem_hyp_2270, CoreArithmeticInjNs2 L ζ u d 0 h_mem_hyp_2270 := by
    obtain ⟨a, ha⟩ := core_arithmetic_exists_lem_1242 S H (x + x')
    refine ⟨κ ^ 2 * W ζ u (x' + x') ((L : ℤ) • a) / W ζ u (x + x') ((L : ℤ) • a), fun b => ?_⟩
    have := hx.add S H h2 (CoreArithmeticInjNs2.core_arithmetic_eq_lem_114 x') a b
    rw [← hd, sub_self] at this
    field_simp
    linear_combination this
  have : ∀ y, ∃ μ, CoreArithmeticInjNs2 L ζ u (y + d) y μ := fun y => by
    obtain ⟨b, hb⟩ := core_arithmetic_exists_lem_1242 S H (y - d)
    refine ⟨h_mem_hyp_2270 ^ 2 * W ζ u y ((L : ℤ) • b) / W ζ u (y - d) ((L : ℤ) • b), fun a => ?_⟩
    have := (CoreArithmeticInjNs2.core_arithmetic_eq_lem_114 y).add S H h2 h1 a b
    rw [add_zero, sub_zero] at this
    field_simp
    linear_combination this
  choose μ hμ using this
  have core_arithmetic_ne_zero_lem_264 : μ 0 ≠ 0 := (hμ 0).matrix_linear_ne_zero_of_matrix_lem_2 S H
  have q : ∀ y z, μ (y + z) * μ (y - z) = μ y ^ 2 := fun y z => by
    obtain ⟨a, ha⟩ := core_arithmetic_exists_lem_1242 S H (y + z)
    obtain ⟨b, hb⟩ := core_arithmetic_exists_lem_1242 S H (y - z)
    have := (hμ y).add S H h2 (CoreArithmeticInjNs2.core_arithmetic_eq_lem_114 z) a b
    have e1 : y + d + z = y + z + d := by module
    have e2 : y + d - z = y - z + d := by module
    rw [e1, e2, hμ, hμ] at this
    refine mul_right_cancel₀ (mul_ne_zero ha hb) ?_
    linear_combination this
  obtain ⟨χ, hχ⟩ : ∃ χ : ArtinGaloisFramesNs g → F, ∀ a, μ a ^ 2 = μ 0 ^ 2 * χ a :=
    ⟨fun a => μ a ^ 2 / μ 0 ^ 2, fun a => by field_simp⟩
  have log_sum_prod_exists_lem := pow_ne_zero 2 core_arithmetic_ne_zero_lem_264
  have h_step_hyp_2184 : ∀ a b, χ (a + b) = χ a * χ b := fun a b => by
    have witt_subspace_eq_lem_336 := q a a
    have core_arithmetic_exists_lem_182 := q b b
    have matrix_linear_ne_zero_lem_334 := q (a + b) (a - b)
    have e1 : a + b + (a - b) = a + a := by module
    have e2 : a + b - (a - b) = b + b := by module
    rw [sub_self, hχ] at witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182
    rw [e1, e2, hχ] at matrix_linear_ne_zero_lem_334
    refine mul_left_cancel₀ (mul_ne_zero log_sum_prod_exists_lem log_sum_prod_exists_lem) ?_
    linear_combination (-(μ 0 ^ 2)) * matrix_linear_ne_zero_lem_334 + (μ (b + b) * μ 0) * witt_subspace_eq_lem_336 + (μ 0 ^ 2 * χ a) * core_arithmetic_exists_lem_182
  have prop_fld_28 : χ 0 = 1 := mul_left_cancel₀ log_sum_prod_exists_lem (by rw [mul_one]; exact (hχ 0).symm)
  have h_step_hyp_44828 : ∀ (j : ℕ) a, χ ((j : ℤ) • a) = χ a ^ j := fun j a => by
    induction j with
    | zero => simp [prop_fld_28]
    | succ j ih => rw [pow_succ, ← ih, ← h_step_hyp_2184]; congr 1; push_cast; module
  have st : ∀ j : ℕ, ∃ ν : ArtinGaloisFramesNs g → F, ∀ y, CoreArithmeticInjNs2 L ζ u (y + (j : ℤ) • d) y (ν y) ∧ ν y ^ 2 = ν 0 ^ 2 * χ y ^ j := by
    intro j
    induction j with
    | zero => exact ⟨fun _ => 1, fun y => ⟨by simpa using CoreArithmeticInjNs2.core_arithmetic_eq_lem_114 y, by simp⟩⟩
    | succ j ih =>
      obtain ⟨ν, hν⟩ := ih
      refine ⟨fun y => μ (y + (j : ℤ) • d) * ν y, fun y => ⟨?_, ?_⟩⟩
      · have e : y + ((j + 1 : ℕ) : ℤ) • d = y + (j : ℤ) • d + d := by push_cast; module
        rw [e]; exact (hμ _).trans (hν y).1
      · rw [mul_pow, mul_pow, hχ, hχ (0 + _), (hν y).2, h_step_hyp_2184, h_step_hyp_2184, prop_fld_28]; ring
  obtain ⟨ν, hν⟩ := st (16 * L)
  have cast : ((16 * L : ℕ) : ℤ) = 16 * L := by push_cast; rfl
  have h_step_hyp_53882 : ∀ y, ν y = ζ (16 * L * coreArithmeticDef_62 d y) := fun y => by
    have := (hν y).1
    rw [cast] at this
    exact this.matrix_linear_eq_of_mvpoly_poly_lem_8 S H (core_arithmetic_eq_lem_1134 S y d)
  refine abs_dvd_lem_10 (fun n => ?_) i
  have a1 := (hν n).2
  rw [h_step_hyp_53882, h_step_hyp_53882, ← h_step_hyp_44828, cast, matrix_linear_eq_zero_lem_186, mul_zero, S.z0, one_pow, one_mul] at a1
  have a2 : μ ((16 * L : ℤ) • n) * 1 = ζ (16 * L * coreArithmeticDef_62 n d) * μ 0 := by
    have p1 := core_arithmetic_eq_lem_1134 S 0 n
    rw [zero_add, matrix_linear_eq_zero_lem_186, mul_zero, S.z0] at p1
    have p2 := core_arithmetic_eq_lem_1134 S d n
    have core_arithmetic_ne_zero_lem_70 := hμ 0
    rw [zero_add] at core_arithmetic_ne_zero_lem_70
    rw [add_comm] at p2
    exact ((hμ _).trans p1).matrix_linear_eq_of_mvpoly_poly_lem_8 S H (p2.trans core_arithmetic_ne_zero_lem_70)
  have a3 : ζ (16 * L * coreArithmeticDef_62 n d) ^ 2 = ζ (16 * L * coreArithmeticDef_62 d n) ^ 2 := by
    refine mul_left_cancel₀ log_sum_prod_exists_lem ?_
    rw [a1, ← hχ, ← mul_one (μ (_ • n)), a2]; ring
  have polynomial_rings_le_lem_1128 : ζ (32 * L * (2 * coreArithmeticDef_62 n d)) = 1 := by
    have e : (32 * L * (2 * coreArithmeticDef_62 n d) : ℤ) = (4 : ℕ) * (16 * L * coreArithmeticDef_62 n d) := by push_cast; ring
    have z := matrix_linear_eq_lem_6748 S (16 * L * coreArithmeticDef_62 n d)
    rw [← mul_neg, ← matrix_linear_eq_zero_lem_1124] at z
    rw [e, abs_eq_lem_578 S]
    calc _ = ζ (16 * L * coreArithmeticDef_62 n d) ^ 2 * ζ (16 * L * coreArithmeticDef_62 n d) ^ 2 := by ring
      _ = (ζ (16 * L * coreArithmeticDef_62 n d) * ζ (16 * L * coreArithmeticDef_62 d n)) ^ 2 := by rw [mul_pow, ← a3]
      _ = 1 := by rw [z, one_pow]
  obtain ⟨k, hk⟩ := hL
  exact IsCoprime.dvd_of_dvd_mul_left (x := (L : ℤ)) (y := 2) ⟨1, -k, by rw [hk]; push_cast; ring⟩ (hP _ polynomial_rings_le_lem_1128)

lemma core_arithmetic_prop_lem_2996 (L : ℕ) (hL : Odd L) (S : WittSubspaceNs1120 (2 * L) ζ u) (H : PolynomialRingsNs300 (2 * L) u) (h2 : (2 : F) ≠ 0) (hP : MatrixLinearNs120 L ζ)
    {A B : AbelianHeightsNs14 g ℤ} (hA : TensorLiouvilleNs68 32 A 1) (hB : TensorLiouvilleNs68 32 B 1) {κ : F} (e : ∀ a, u (A *ᵥ a) = κ * u (B *ᵥ a)) :
    TensorLiouvilleNs68 L A B := by
  obtain ⟨t, ht⟩ : ∃ t : ℤ, (L : ℤ) ^ 2 = 1 + 8 * t := by
    obtain ⟨k, hk⟩ := hL
    obtain ⟨r, hr⟩ := Int.even_mul_succ_self k
    exact ⟨r, by rw [hk]; push_cast; linear_combination 4 * hr⟩
  have key : ∀ {A : AbelianHeightsNs14 g ℤ}, TensorLiouvilleNs68 32 A 1 → ∀ b c, W ζ u ((32 : ℤ) • A *ᵥ b) ((L : ℤ) • c) =
      u (A *ᵥ (((L : ℤ) ^ 3) • c + (32 : ℤ) • b)) := by
    intro A hA b c
    obtain ⟨C, hC⟩ := matrix_eq_lem_1104.1 hA
    obtain ⟨x, hx⟩ : ∃ x, x = A *ᵥ b := ⟨_, rfl⟩
    have e1 : A *ᵥ (((L : ℤ) ^ 3) • c + (32 : ℤ) • b) =
        (L : ℤ) • c + (32 : ℤ) • x + (4 * (2 * L) : ℤ) • (t • c + (4 * L ^ 2 : ℤ) • C *ᵥ c) := by
      have : (L : ℤ) ^ 3 = L + 8 * L * t := by linear_combination L * ht
      rw [mulVec_add, mulVec_smul, mulVec_smul, ← hx, hC, add_mulVec, one_mulVec, smul_mulVec]
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      linear_combination (c i) * this
    rw [e1, ← hx, core_arithmetic_eq_lem_23608 S, W]
    congr 1
    refine matrix_linear_eq_lem_12598 S (L * coreArithmeticDef_62 x c - L * coreArithmeticDef_62 (C *ᵥ c) ((L : ℤ) • c + (32 : ℤ) • x)) ?_
    simp only [matrix_linear_eq_lem_7984, matrix_linear_eq_lem_2212, matrix_linear_eq_lem_5892, matrix_linear_eq_lem_10496, matrix_linear_eq_zero_lem_1598, matrix_linear_eq_zero_lem_1124 x c]
    linear_combination (-(32 * L * coreArithmeticDef_62 x c)) * ht
  intro i j
  have := inj L hL S H h2 hP (x := (32 : ℤ) • A *ᵥ Pi.single j 1) (x' := (32 : ℤ) • B *ᵥ Pi.single j 1) (κ := κ)
    (fun c => by rw [key hA, key hB, e]) i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mulVec_single_one, col_apply, ← mul_sub] at this
  obtain ⟨k, hk⟩ := hL
  have c2 : IsCoprime (L : ℤ) 2 := ⟨1, -k, by rw [hk]; push_cast; ring⟩
  have h_coprime_hyp_6 : IsCoprime (L : ℤ) 32 := by simpa using c2.pow_right (n := 5)
  exact h_coprime_hyp_6.dvd_of_dvd_mul_left this
end inj

end MatrixLinearNs2372.CoreArithmeticInjNs
