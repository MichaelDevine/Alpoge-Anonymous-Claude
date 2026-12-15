import Mathlib
import Proofs.ArtinGalois.ArtinGaloisNs896LinearRecurrenceNs94
import Proofs.MatrixLinear.RMatrixLinearLePart2

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs896
open Matrix

section h_step_hyp_17446
variable {V : Type} [AddCommGroup V] [Module ℚ V] (Λ : AddSubgroup V) (f : V →ₗ[ℚ] V)

theorem abs_mem_lem_278 (hf : ∀ x ∈ Λ, f x ∈ Λ) (j : ℕ) : ∀ x ∈ Λ, (f ^ j) x ∈ Λ := by
  induction j with
  | zero => intro x hx; simpa using hx
  | succ j ih => intro x hx; rw [pow_succ', Module.End.mul_apply]; exact hf _ (ih x hx)

theorem artin_galois_mem_lem_1130 (hf : ∀ x ∈ Λ, f x ∈ Λ) (h1 : ∀ x ∈ Λ, (3 : ℚ)⁻¹ • (f x - x) ∈ Λ) (j : ℕ) :
    ∀ x ∈ Λ, (3 : ℚ)⁻¹ • ((f ^ j) x - x) ∈ Λ := by
  induction j with
  | zero => intro x _; simpa using Λ.zero_mem
  | succ j ih =>
    intro x hx
    have e : (f ^ (j + 1)) x - x = f ((f ^ j) x - x) + (f x - x) := by
      rw [pow_succ', Module.End.mul_apply, map_sub]; abel
    rw [e, smul_add, ← map_smul]
    exact add_mem (hf _ (ih x hx)) (h1 x hx)

theorem artin_galois_mem_lem_412 (c : ℚ) (y : V) : f (c • y) - c • y = c • (f y - y) := by rw [map_smul, smul_sub]

theorem artin_galois_eq_zero_lem_994 (a : ℤ) {w : V} (h : w ∈ Λ) : (a : ℚ) • w ∈ Λ := by
  rw [Int.cast_smul_eq_zsmul]; exact Λ.zsmul_mem h a

theorem artin_galois_mem_lem_238 (sep : ∀ x, (∀ r : ℕ, ((3 : ℚ) ^ r)⁻¹ • x ∈ Λ) → x = 0)
    (hf : ∀ x ∈ Λ, f x ∈ Λ) (h1 : ∀ x ∈ Λ, (3 : ℚ)⁻¹ • (f x - x) ∈ Λ)
    (k : ℕ) (hk : ¬ 3 ∣ k) (h_inj_hyp_240 : ∀ x ∈ Λ, (f ^ k) x = x) : ∀ x ∈ Λ, f x = x := by
  obtain ⟨a, b, hab⟩ : IsCoprime (k : ℤ) 3 :=
    Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 hk).symm
  have hab' : (a : ℚ) * k + b * 3 = 1 := by exact_mod_cast hab
  have key : ∀ r : ℕ, ∀ x ∈ Λ, ((3 : ℚ) ^ r)⁻¹ • (f x - x) ∈ Λ := by
    intro r
    induction r with
    | zero => intro x hx; simpa using sub_mem (hf x hx) hx
    | succ r ih =>
      intro x hx
      have matrix_linear_exists_of_deriv_nat_deg_lem : ∑ j ∈ Finset.range k, (f ((f ^ j) x) - (f ^ j) x) = 0 := by
        have := Finset.sum_range_sub (fun j => (f ^ j) x) k
        simp only [pow_succ', Module.End.mul_apply, pow_zero, Module.End.one_apply] at this
        rw [this, h_inj_hyp_240 x hx, sub_self]
      have prod_mem_of_submodule_lem_12 : ∀ j, f ((f ^ j) x) - (f ^ j) x = (f x - x) + (f ((f ^ j) x - x) - ((f ^ j) x - x)) := by
        intro j; rw [map_sub]; abel
      have h_val_hyp_172 : ∀ j, ((f ^ j) x - x) = (3 : ℚ) • ((3 : ℚ)⁻¹ • ((f ^ j) x - x)) := by
        intro j; rw [smul_smul, mul_inv_cancel₀ (by norm_num : (3 : ℚ) ≠ 0), one_smul]
      have norm_abs_exists_lem_4 : ∀ j, ((3 : ℚ) ^ (r + 1))⁻¹ • (f ((f ^ j) x - x) - ((f ^ j) x - x)) ∈ Λ := by
        intro j
        rw [h_val_hyp_172 j, artin_galois_mem_lem_412, smul_smul, pow_succ, mul_inv, mul_assoc, inv_mul_cancel₀ (by norm_num : (3 : ℚ) ≠ 0), mul_one]
        exact ih _ (artin_galois_mem_lem_1130 Λ f hf h1 j x hx)
      have h_step_hyp_33562 : (k : ℚ) • (f x - x) = -∑ j ∈ Finset.range k, (f ((f ^ j) x - x) - ((f ^ j) x - x)) := by
        rw [Finset.sum_congr rfl (fun j _ => prod_mem_of_submodule_lem_12 j), Finset.sum_add_distrib, Finset.sum_const, Finset.card_range] at matrix_linear_exists_of_deriv_nat_deg_lem
        rw [Nat.cast_smul_eq_nsmul]
        exact eq_neg_of_add_eq_zero_left matrix_linear_exists_of_deriv_nat_deg_lem
      have m1 : ((3 : ℚ) ^ (r + 1))⁻¹ • ((k : ℚ) • (f x - x)) ∈ Λ := by
        rw [h_step_hyp_33562, smul_neg, Finset.smul_sum]
        exact neg_mem (sum_mem fun j _ => norm_abs_exists_lem_4 j)
      have log_sum_prod_exists_lem : ((3 : ℚ) ^ r)⁻¹ • (f x - x) ∈ Λ := ih x hx
      have e : ((3 : ℚ) ^ (r + 1))⁻¹ • (f x - x) =
          (a : ℚ) • (((3 : ℚ) ^ (r + 1))⁻¹ • ((k : ℚ) • (f x - x))) + (b : ℚ) • (((3 : ℚ) ^ r)⁻¹ • (f x - x)) := by
        rw [smul_smul, smul_smul, smul_smul, ← add_smul]
        congr 1
        rw [pow_succ]
        have q : ((3 : ℚ) ^ r)⁻¹ = ((3 : ℚ) ^ r * 3)⁻¹ * 3 := by field_simp
        rw [q]
        linear_combination (-((3 : ℚ) ^ r * 3)⁻¹) * hab'
      rw [e]
      exact add_mem (artin_galois_eq_zero_lem_994 Λ a m1) (artin_galois_eq_zero_lem_994 Λ b log_sum_prod_exists_lem)
  intro x hx
  exact sub_eq_zero.1 (sep _ fun r => key r x hx)

theorem artin_galois_mem_lem_834 (sep : ∀ x, (∀ r : ℕ, ((3 : ℚ) ^ r)⁻¹ • x ∈ Λ) → x = 0)
    (hf : ∀ x ∈ Λ, f x ∈ Λ) (h1 : ∀ x ∈ Λ, (3 : ℚ)⁻¹ • (f x - x) ∈ Λ)
    (h3 : ∀ x ∈ Λ, (f ^ 3) x = x) : ∀ x ∈ Λ, f x = x := by
  have h_step_hyp_51308 : ∀ x, (f ^ 3) x - x = 3 • (f x - x) + 3 • (f (f x - x) - (f x - x)) +
      (f (f (f x - x) - (f x - x)) - (f (f x - x) - (f x - x))) := by
    intro x; simp only [pow_succ, pow_zero, one_mul, Module.End.mul_apply, map_sub]; abel
  have matrix_linear_le_lem_2088 : ∀ y : V, y = (3 : ℚ) • ((3 : ℚ)⁻¹ • y) := by
    intro y; rw [smul_smul, mul_inv_cancel₀ (by norm_num : (3 : ℚ) ≠ 0), one_smul]
  have key : ∀ r : ℕ, ∀ x ∈ Λ, ((3 : ℚ) ^ (r + 1))⁻¹ • (f x - x) ∈ Λ := by
    intro r
    induction r with
    | zero => intro x hx; simpa using h1 x hx
    | succ r ih =>
      intro x hx
      have matrix_linear_mem_lem_2754 : (3 : ℚ)⁻¹ • (f x - x) ∈ Λ := h1 x hx
      have h_mem_hyp_1932 : (3 : ℚ)⁻¹ • (f ((3 : ℚ)⁻¹ • (f x - x)) - (3 : ℚ)⁻¹ • (f x - x)) ∈ Λ := h1 _ matrix_linear_mem_lem_2754
      generalize hw : (3 : ℚ)⁻¹ • (f x - x) = w at matrix_linear_mem_lem_2754 h_mem_hyp_1932
      generalize hw' : (3 : ℚ)⁻¹ • (f w - w) = w' at h_mem_hyp_1932
      have a1 : f x - x = (3 : ℚ) • w := by rw [← hw]; exact matrix_linear_le_lem_2088 _
      have a2 : f w - w = (3 : ℚ) • w' := by rw [← hw']; exact matrix_linear_le_lem_2088 _
      have E2 : f (f x - x) - (f x - x) = (3 : ℚ) • (f w - w) := by rw [a1, artin_galois_mem_lem_412]
      have PolynomialRingsNs606 : f (f (f x - x) - (f x - x)) - (f (f x - x) - (f x - x)) = (3 : ℚ) • (3 : ℚ) • (f w' - w') := by
        rw [E2, artin_galois_mem_lem_412, a2, artin_galois_mem_lem_412]
      have z := h_step_hyp_51308 x
      rw [PolynomialRingsNs606, E2, a1, h3 x hx, sub_self] at z
      have primeSpectrumIdealPrimeSpectrumDef_10 : w = -(f w - w) - (f w' - w') := by
        simp only [← Nat.cast_smul_eq_nsmul ℚ, smul_smul] at z
        norm_num at z
        linear_combination (norm := module) (-(1 / 9 : ℚ)) • z
      have c : ((3 : ℚ) ^ (r + 1 + 1))⁻¹ • (f x - x) = ((3 : ℚ) ^ (r + 1))⁻¹ • w := by
        rw [a1, smul_smul]
        congr 1
        rw [pow_succ _ (r + 1), mul_inv, mul_assoc, inv_mul_cancel₀ (by norm_num : (3 : ℚ) ≠ 0), mul_one]
      rw [c, primeSpectrumIdealPrimeSpectrumDef_10, smul_sub, smul_neg]
      exact sub_mem (neg_mem (ih w matrix_linear_mem_lem_2754)) (ih w' h_mem_hyp_1932)
  intro x hx
  exact sub_eq_zero.1 (sep _ fun r => by
    cases r with
    | zero => simpa using sub_mem (hf x hx) hx
    | succ r => exact key r x hx)

theorem artin_galois_mem_lem_136 (sep : ∀ x, (∀ r : ℕ, ((3 : ℚ) ^ r)⁻¹ • x ∈ Λ) → x = 0) (m : ℕ) (hm : m ≠ 0) :
    ∀ f : V →ₗ[ℚ] V, (∀ x ∈ Λ, f x ∈ Λ) → (∀ x ∈ Λ, (3 : ℚ)⁻¹ • (f x - x) ∈ Λ) →
      (∀ x ∈ Λ, (f ^ m) x = x) → ∀ x ∈ Λ, f x = x := by
  obtain ⟨a, k, hk, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm 3 (by norm_num)
  induction a with
  | zero => intro f hf h1 hfm; exact artin_galois_mem_lem_238 Λ f sep hf h1 k hk (by simpa using hfm)
  | succ a ih =>
    intro f hf h1 hfm
    have coreArithmeticDef_2204 := ih (mul_ne_zero (pow_ne_zero _ (by norm_num)) (by rintro rfl; exact hk (dvd_zero 3))) (f ^ 3) (abs_mem_lem_278 Λ f hf 3) (artin_galois_mem_lem_1130 Λ f hf h1 3)
      (by intro x hx; rw [← pow_mul, ← mul_assoc, ← pow_succ']; exact hfm x hx)
    exact artin_galois_mem_lem_834 Λ f sep hf h1 coreArithmeticDef_2204
end h_step_hyp_17446

section Mat
variable {n : ℕ}

def artinGaloisDef_354 (A A' : CoreArithmeticNs1920 n ℚ) : CoreArithmeticNs1920 n ℚ →ₗ[ℚ] CoreArithmeticNs1920 n ℚ := (LinearMap.mulLeft ℚ A).comp (LinearMap.mulRight ℚ A')

theorem artin_galois_eq_lem_9564 (A A' Y : CoreArithmeticNs1920 n ℚ) : artinGaloisDef_354 A A' Y = A * (Y * A') := rfl

theorem matrix_abs_eq_lem_56 (A A' Y : CoreArithmeticNs1920 n ℚ) (j : ℕ) : (artinGaloisDef_354 A A' ^ j) Y = A ^ j * (Y * A' ^ j) := by
  induction j generalizing Y with
  | zero => simp
  | succ j ih =>
    rw [pow_succ (artinGaloisDef_354 A A') j, Module.End.mul_apply, ih, artin_galois_eq_lem_9564, pow_succ A j, pow_succ' A' j]
    simp only [Matrix.mul_assoc]

def artinGaloisDef_698 (H : CoreArithmeticNs1920 n ℚ) : AddSubgroup (CoreArithmeticNs1920 n ℚ) where
  carrier := {Y | (∃ Z : CoreArithmeticNs1920 n ℤ, Y = (Int.castRingHom ℚ).mapMatrix Z) ∧ Y * H = H * Y}
  add_mem' := by
    rintro Y Y' ⟨⟨Z, rfl⟩, h⟩ ⟨⟨Z', rfl⟩, h'⟩
    exact ⟨⟨Z + Z', (map_add _ _ _).symm⟩, by rw [add_mul, mul_add, h, h']⟩
  zero_mem' := ⟨⟨0, (map_zero _).symm⟩, by rw [zero_mul, mul_zero]⟩
  neg_mem' := by
    rintro Y ⟨⟨Z, rfl⟩, h⟩
    exact ⟨⟨-Z, (map_neg _ _).symm⟩, by rw [neg_mul, mul_neg, h]⟩

theorem artin_galois_eq_zero_lem_548 (H Y : CoreArithmeticNs1920 n ℚ) (h : ∀ r : ℕ, ((3 : ℚ) ^ r)⁻¹ • Y ∈ artinGaloisDef_698 H) : Y = 0 := by
  ext i j
  obtain ⟨⟨CoreArithmeticNs3124, h_diff_hyp⟩, -⟩ := h 0
  have e0 : Y i j = (CoreArithmeticNs3124 i j : ℚ) := by simpa using congrFun₂ h_diff_hyp i j
  obtain ⟨⟨Z, IsConvexMeasureExistsPred82⟩, -⟩ := h (CoreArithmeticNs3124 i j).natAbs
  have e1 : ((3 : ℚ) ^ (CoreArithmeticNs3124 i j).natAbs)⁻¹ * Y i j = (Z i j : ℚ) := by simpa using congrFun₂ IsConvexMeasureExistsPred82 i j
  have h3 : ((3 : ℚ) ^ (CoreArithmeticNs3124 i j).natAbs) ≠ 0 := by positivity
  have e2 : ((CoreArithmeticNs3124 i j : ℤ) : ℚ) = (3 : ℚ) ^ (CoreArithmeticNs3124 i j).natAbs * (Z i j : ℚ) := by
    rw [← e1, ← mul_assoc, mul_inv_cancel₀ h3, one_mul, e0]
  have d : ((3 : ℤ) ^ (CoreArithmeticNs3124 i j).natAbs) ∣ CoreArithmeticNs3124 i j := ⟨Z i j, by exact_mod_cast e2⟩
  have z := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs d (by
    rw [Int.natAbs_pow]; exact Nat.lt_pow_self (by norm_num))
  rw [e0, z, Matrix.zero_apply]; simp

theorem artin_galois_eq_lem_1074 (g g' b : CoreArithmeticNs1920 n ℤ) (h1 : g * g' = 1) (h2 : g' * g = 1) (hb : ∀ i j, (g - 1) i j = 3 * b i j)
    (m : ℕ) (hm : m ≠ 0) (X : CoreArithmeticNs1920 n ℚ)
    (hX : X * (g.map (Int.cast : ℤ → ℚ)) ^ m = (g.map (Int.cast : ℤ → ℚ)) ^ m * X) :
    X * g.map (Int.cast : ℤ → ℚ) = g.map (Int.cast : ℤ → ℚ) * X := by
  let ρ : CoreArithmeticNs1920 n ℤ →+* CoreArithmeticNs1920 n ℚ := (Int.castRingHom ℚ).mapMatrix
  change X * (ρ g) ^ m = (ρ g) ^ m * X at hX
  change X * ρ g = ρ g * X
  have h_le_hyp_2876 : ρ g * ρ g' = 1 := by rw [← map_mul, h1, map_one]
  have h_le_hyp_4516 : ρ g' * ρ g = 1 := by rw [← map_mul, h2, map_one]
  have val_fld_2980 : ρ g = 1 + (3 : ℚ) • ρ b := by
    have : g = 1 + (3 : ℤ) • b := by
      ext i j; have := hb i j; rw [Matrix.sub_apply] at this
      rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; linarith
    rw [this, map_add, map_one, map_zsmul]
    congr 1
  have h_step_hyp_57348 : Commute (ρ g) (ρ g') := h_le_hyp_2876.trans h_le_hyp_4516.symm
  have h_le_hyp_2816 : Commute (ρ g) (ρ g ^ m) := Commute.self_pow _ m
  have h_step_hyp_14830 : Commute (ρ g') (ρ g ^ m) := h_step_hyp_57348.symm.pow_right m
  have hf : ∀ Y ∈ artinGaloisDef_698 (ρ g ^ m), artinGaloisDef_354 (ρ g) (ρ g') Y ∈ artinGaloisDef_698 (ρ g ^ m) := by
    rintro Y ⟨⟨Z, rfl⟩, hY⟩
    exact ⟨⟨g * (Z * g'), by rw [artin_galois_eq_lem_9564, map_mul, map_mul]⟩, h_le_hyp_2816.mul_left ((show Commute (ρ Z) _ from hY).mul_left h_step_hyp_14830)⟩
  have hrel : ∀ Y ∈ artinGaloisDef_698 (ρ g ^ m), (3 : ℚ)⁻¹ • (artinGaloisDef_354 (ρ g) (ρ g') Y - Y) ∈ artinGaloisDef_698 (ρ g ^ m) := by
    intro Y h_mem_hyp_2608
    obtain ⟨⟨Z, rfl⟩, hY⟩ := h_mem_hyp_2608
    have e1 : ρ g * (ρ Z * ρ g') - ρ Z = (ρ g * ρ Z - ρ Z * ρ g) * ρ g' := by
      rw [sub_mul, Matrix.mul_assoc (ρ Z) (ρ g) (ρ g'), h_le_hyp_2876, Matrix.mul_one, Matrix.mul_assoc]
    have e2 : ρ g * ρ Z - ρ Z * ρ g = (3 : ℚ) • (ρ b * ρ Z - ρ Z * ρ b) := by
      rw [val_fld_2980]; simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_sub]; abel
    have matrix_linear_eq_lem_9940 : (3 : ℚ)⁻¹ • (artinGaloisDef_354 (ρ g) (ρ g') (ρ Z) - ρ Z) = ρ ((b * Z - Z * b) * g') := by
      rw [artin_galois_eq_lem_9564, e1, e2, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ (by norm_num : (3 : ℚ) ≠ 0), one_smul,
        map_mul, map_sub, map_mul, map_mul]
    refine ⟨⟨_, matrix_linear_eq_lem_9940⟩, ?_⟩
    have c1 : Commute (artinGaloisDef_354 (ρ g) (ρ g') (ρ Z)) (ρ g ^ m) := (hf _ ⟨⟨Z, rfl⟩, hY⟩).2
    exact (c1.sub_left hY).smul_left _
  have hfm : ∀ Y ∈ artinGaloisDef_698 (ρ g ^ m), (artinGaloisDef_354 (ρ g) (ρ g') ^ m) Y = Y := by
    rintro Y ⟨-, hY⟩
    have c2 : ρ g ^ m * ρ g' ^ m = 1 := by rw [← h_step_hyp_57348.mul_pow, h_le_hyp_2876, one_pow]
    rw [matrix_abs_eq_lem_56, ← Matrix.mul_assoc, ← hY, Matrix.mul_assoc, c2, Matrix.mul_one]
  have fix := artin_galois_mem_lem_136 (artinGaloisDef_698 (ρ g ^ m)) (artin_galois_eq_zero_lem_548 _) m hm (artinGaloisDef_354 (ρ g) (ρ g')) hf hrel hfm
  set d : ℕ := ∏ p : Fin n × Fin n, (X p.1 p.2).den with hd
  have core_arithmetic_exists_lem_828 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun p _ => (X p.1 p.2).den_nz)
  have hW : (d : ℚ) • X ∈ artinGaloisDef_698 (ρ g ^ m) := by
    refine ⟨⟨Matrix.of fun i j => ((d / (X i j).den : ℕ) : ℤ) * (X i j).num, ?_⟩, (show Commute X _ from hX).smul_left _⟩
    ext i j
    have h_step_hyp_42908 : (X i j).den ∣ d := Finset.dvd_prod_of_mem (fun p : Fin n × Fin n => (X p.1 p.2).den) (Finset.mem_univ (i, j))
    simp only [ρ, Matrix.smul_apply, smul_eq_mul, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, eq_intCast,
      Int.cast_mul, Int.cast_natCast]
    rw [← Rat.mul_den_eq_num (X i j), mul_comm (X i j), ← mul_assoc, ← Nat.cast_mul, Nat.div_mul_cancel h_step_hyp_42908]
  have fx := fix _ hW
  rw [artin_galois_eq_lem_9564] at fx
  have matrix_linear_eq_lem_12938 : ρ g * ((d : ℚ) • X) = ((d : ℚ) • X) * ρ g := by
    calc ρ g * ((d : ℚ) • X) = ρ g * (((d : ℚ) • X) * ρ g') * ρ g := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, h_le_hyp_4516, Matrix.mul_one]
      _ = ((d : ℚ) • X) * ρ g := by rw [fx]
  rw [Matrix.mul_smul, Matrix.smul_mul] at matrix_linear_eq_lem_12938
  exact (smul_right_injective _ core_arithmetic_exists_lem_828 matrix_linear_eq_lem_12938).symm

theorem artin_galois_eq_lem_1604 (φ : Module.Dual ℚ ℂ) (q : ℚ) (z : ℂ) : φ ((q : ℂ) * z) = q * φ z := by
  rw [← Rat.smul_def, map_smul, smul_eq_mul]

theorem matrix_eq_lem_1562 (φ : Module.Dual ℚ ℂ) (P : CoreArithmeticNs1920 n ℚ) (e : CoreArithmeticNs1920 n ℂ) : (CoreArithmeticNs3740.polynomial_rings_eq_of_matrix_lem_166 P * e).map φ = P * e.map φ := by
  ext i j; simp only [Matrix.map_apply, Matrix.mul_apply, CoreArithmeticNs3740.polynomial_rings_eq_of_matrix_lem_166, map_sum, artin_galois_eq_lem_1604]

theorem matrix_eq_zero_lem_234 (φ : Module.Dual ℚ ℂ) (P : CoreArithmeticNs1920 n ℚ) (e : CoreArithmeticNs1920 n ℂ) : (e * CoreArithmeticNs3740.polynomial_rings_eq_of_matrix_lem_166 P).map φ = e.map φ * P := by
  ext i j; simp only [Matrix.map_apply, Matrix.mul_apply, CoreArithmeticNs3740.polynomial_rings_eq_of_matrix_lem_166, map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [mul_comm, artin_galois_eq_lem_1604, mul_comm]

theorem artin_galois_eq_zero_lem_604 (M : CoreArithmeticNs1920 n ℂ) (h : ∀ φ : Module.Dual ℚ ℂ, M.map φ = 0) : M = 0 := by
  ext i j; exact (Module.forall_dual_apply_eq_zero_iff ℚ (M i j)).1 fun φ => congrFun₂ (h φ) i j

theorem artin_galois_eq_lem_3894 (A : CoreArithmeticNs1920 n ℚ) (m : ℕ) (hA : ∀ X : CoreArithmeticNs1920 n ℚ, X * A ^ m = A ^ m * X → X * A = A * X)
    (e : CoreArithmeticNs1920 n ℂ) (he : e * CoreArithmeticNs3740.polynomial_rings_eq_of_matrix_lem_166 (A ^ m) = CoreArithmeticNs3740.polynomial_rings_eq_of_matrix_lem_166 (A ^ m) * e) : e * CoreArithmeticNs3740.polynomial_rings_eq_of_matrix_lem_166 A = CoreArithmeticNs3740.polynomial_rings_eq_of_matrix_lem_166 A * e := by
  refine sub_eq_zero.1 (artin_galois_eq_zero_lem_604 _ fun φ => ?_)
  have h := congrArg (fun M : CoreArithmeticNs1920 n ℂ => M.map φ) he
  simp only [matrix_eq_lem_1562, matrix_eq_zero_lem_234] at h
  have : (e * CoreArithmeticNs3740.polynomial_rings_eq_of_matrix_lem_166 A - CoreArithmeticNs3740.polynomial_rings_eq_of_matrix_lem_166 A * e).map φ = (e * CoreArithmeticNs3740.polynomial_rings_eq_of_matrix_lem_166 A).map φ - (CoreArithmeticNs3740.polynomial_rings_eq_of_matrix_lem_166 A * e).map φ := by
    ext i j; simp [Matrix.map_apply]
  rw [this, matrix_eq_lem_1562, matrix_eq_zero_lem_234, hA _ h, sub_self]
end Mat

section Conj
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {S : Submodule ℂ (IsPolynomialRingsEqPred490 n ℂ)} {e G G' : CoreArithmeticNs1920 n ℂ}

theorem artin_galois_eq_lem_7268 (hH : PureShimura.L.MatrixLinearNs2814 L G) (h : G * G' = 1) (x y : IsPolynomialRingsEqPred490 n ℂ) :
    PureShimura.PolynomialRingsNs606.R.matrixLinearDef_2 L (G *ᵥ x) (G *ᵥ y) = PureShimura.PolynomialRingsNs606.R.matrixLinearDef_2 L x y := by
  have k := hH.matrix_linear_mem_lem_2370 h
  calc PureShimura.PolynomialRingsNs606.R.matrixLinearDef_2 L (G *ᵥ x) (G *ᵥ y) = x ⬝ᵥ (Gᵀ * matrix_linear_mem_lem_2370 L ℂ * G) *ᵥ y := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec x, Matrix.vecMul_transpose]
    _ = PureShimura.PolynomialRingsNs606.R.matrixLinearDef_2 L x y := by rw [k]

theorem artin_galois_mem_lem_208 (hS : ∀ a ∈ S, G *ᵥ a ∈ S) (h' : G' * G = 1) : ∀ a ∈ S, G' *ᵥ a ∈ S := by
  let φ : S →ₗ[ℂ] S := G.mulVecLin.restrict fun x hx => hS x hx
  have inj : Function.Injective φ := fun x y hxy => Subtype.ext (by
    have h1 : G *ᵥ (x : IsPolynomialRingsEqPred490 n ℂ) = G *ᵥ (y : IsPolynomialRingsEqPred490 n ℂ) := congrArg Subtype.val hxy
    have := congrArg (G' *ᵥ ·) h1
    simpa [Matrix.mulVec_mulVec, h'] using this)
  intro a ha
  obtain ⟨b, hb⟩ := (LinearMap.injective_iff_surjective.1 inj) ⟨a, ha⟩
  have : G *ᵥ (b : IsPolynomialRingsEqPred490 n ℂ) = a := congrArg Subtype.val hb
  rw [← this, Matrix.mulVec_mulVec, h', Matrix.one_mulVec]; exact b.2

theorem artin_galois_prop_lem_636 (hf : PureShimura.PolynomialRingsNs606.R.MatrixLinearNs1762 L S e) (hH : PureShimura.L.MatrixLinearNs2814 L G) (h : G * G' = 1) (h' : G' * G = 1)
    (hS : ∀ a ∈ S, G *ᵥ a ∈ S) (hS' : ∀ a ∈ S, G' *ᵥ a ∈ S) : PureShimura.PolynomialRingsNs606.R.MatrixLinearNs1762 L S (G * e * G') := by
  have h_lt_hyp_1960 : PureShimura.L.MatrixLinearNs2814 L G' := hH.core_arithmetic_eq_lem_90 h
  have gg : ∀ v, G *ᵥ G' *ᵥ v = v := fun v => by rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
  have h_step_hyp_19418 : ∀ v, G' *ᵥ G *ᵥ v = v := fun v => by rw [Matrix.mulVec_mulVec, h', Matrix.one_mulVec]
  have ev : ∀ v, (G * e * G') *ᵥ v = G *ᵥ e *ᵥ G' *ᵥ v := fun v => by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hb : ∀ a b, G *ᵥ PureShimura.PolynomialRingsNs606.R.matrix_linear_le_of_matrix_lem_2 L a b = PureShimura.PolynomialRingsNs606.R.matrix_linear_le_of_matrix_lem_2 L (G *ᵥ a) (G *ᵥ b) := fun a b => hH.matrix_linear_le_of_matrix_lem_2 a b
  have hb' : ∀ a b, G' *ᵥ PureShimura.PolynomialRingsNs606.R.matrix_linear_le_of_matrix_lem_2 L a b = PureShimura.PolynomialRingsNs606.R.matrix_linear_le_of_matrix_lem_2 L (G' *ᵥ a) (G' *ᵥ b) := fun a b => h_lt_hyp_1960.matrix_linear_le_of_matrix_lem_2 a b
  have fix : ∀ v, (G * e * G') *ᵥ v = v → e *ᵥ G' *ᵥ v = G' *ᵥ v := fun v core_arithmetic_eq_lem_15176 => by
    have := congrArg (G' *ᵥ ·) core_arithmetic_eq_lem_15176; simp only [ev, h_step_hyp_19418] at this; exact this
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : G * e * G' * (G * e * G') = G * (e * (G' * G) * e) * G' := by simp only [Matrix.mul_assoc]
    rw [this, h', Matrix.mul_one, hf.id]
  · intro a b
    calc PureShimura.PolynomialRingsNs606.R.matrixLinearDef_2 L ((G * e * G') *ᵥ a) b = PureShimura.PolynomialRingsNs606.R.matrixLinearDef_2 L (G *ᵥ (e *ᵥ G' *ᵥ a)) (G *ᵥ (G' *ᵥ b)) := by rw [ev, gg]
      _ = PureShimura.PolynomialRingsNs606.R.matrixLinearDef_2 L (e *ᵥ G' *ᵥ a) (G' *ᵥ b) := artin_galois_eq_lem_7268 hH h _ _
      _ = PureShimura.PolynomialRingsNs606.R.matrixLinearDef_2 L (G' *ᵥ a) (e *ᵥ G' *ᵥ b) := hf.polynomialRingsDef_692 _ _
      _ = PureShimura.PolynomialRingsNs606.R.matrixLinearDef_2 L (G *ᵥ G' *ᵥ a) (G *ᵥ (e *ᵥ G' *ᵥ b)) := (artin_galois_eq_lem_7268 hH h _ _).symm
      _ = PureShimura.PolynomialRingsNs606.R.matrixLinearDef_2 L a ((G * e * G') *ᵥ b) := by rw [gg, ev]
  · intro z
    apply hf.ne
    calc e = (G' * G) * e * (G' * G) := by rw [h', Matrix.one_mul, Matrix.mul_one]
      _ = G' * (G * e * G') * G := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [z, Matrix.mul_zero, Matrix.zero_mul]
  · intro a; rw [ev]; exact hS _ (hf.le _)
  · intro a ha b polynomial_rings_eq_lem_496
    have fb := fix b polynomial_rings_eq_lem_496
    rw [ev, hb', hf.polyIdealPrimeDef _ (hS' a ha) _ fb, hb, gg, gg]
  · intro W hW x hx hex hx0 b
    have := hf.min (W.comap G.mulVecLin) (fun a ha c hc artin_galois_eq_lem_7246 => by
        show G *ᵥ PureShimura.PolynomialRingsNs606.R.matrix_linear_le_of_matrix_lem_2 L a c ∈ W
        rw [hb]
        exact hW _ (hS a ha) _ hc (by rw [ev, h_step_hyp_19418, artin_galois_eq_lem_7246]))
      (G' *ᵥ x) (by show G *ᵥ G' *ᵥ x ∈ W; rw [gg]; exact hx) (fix x hex)
      (fun z => hx0 (by rw [← gg x, z, Matrix.mulVec_zero])) (G' *ᵥ b)
    rw [ev]; exact this
end Conj

def artinGaloisDef_638 (D : PolynomialRingsNs280) : Subgroup (matrixLinearDef_768 D.n) where
  carrier := {γ | PureShimura.L.MatrixLinearNs2814 D.L (PureShimura.L.artinGaloisDef_1108 ℂ γ) ∧ MatrixLinearNs774 3 γ.1 1}
  mul_mem' := by
    rintro γ δ ⟨h1, c1⟩ ⟨h2, c2⟩
    refine ⟨by rw [PureShimura.L.matrix_eq_lem_940]; exact h1.mul h2, fun i j => ?_⟩
    have : (γ * δ).1 - 1 = γ.1 * (δ.1 - 1) + (γ.1 - 1) := by rw [Units.val_mul, mul_sub, mul_one]; abel
    rw [this, Matrix.add_apply, Matrix.mul_apply]
    exact dvd_add (Finset.dvd_sum fun k _ => dvd_mul_of_dvd_right (c2 k j) _) (c1 i j)
  one_mem' := ⟨by rw [PureShimura.L.matrix_eq_lem_1670]; intro x; simp, fun i j => by simp⟩
  inv_mem' := by
    rintro γ ⟨h1, c1⟩
    refine ⟨h1.core_arithmetic_eq_lem_90 (PureShimura.L.matrix_linear_eq_lem_8980 γ).1, fun i j => ?_⟩
    have : γ⁻¹.1 - 1 = -(γ⁻¹.1 * (γ.1 - 1)) := by
      rw [mul_sub, mul_one, ← Units.val_mul, inv_mul_cancel, Units.val_one]; abel
    rw [this, Matrix.neg_apply, Matrix.mul_apply]
    exact (Finset.dvd_sum fun k _ => dvd_mul_of_dvd_right (c1 k j) _).neg_right

theorem artin_galois_le_lem_1106 (D : PolynomialRingsNs280) : D.core_arithmetic_eq_of_matrix_lem_476 3 ≤ artinGaloisDef_638 D := by
  unfold PolynomialRingsNs280.core_arithmetic_eq_of_matrix_lem_476
  exact (Subgroup.closure_le _).2 fun γ hγ => ⟨fun x => PureShimura.L.matrix_linear_eq_lem_11240 hγ.1 x, hγ.2⟩

section Main
open PureShimura.L PureShimura.LT PureShimura.E.MatrixLinearNs1048

theorem IsMatrixLinearEqPred868 (val_fld_3346 : F.PolynomialRingsNs1912) : IsAbsMemPred40 := by
  intro D U y h
  have s := PureShimura.PolynomialRingsNs606.R.matrix_linear_mem_lem_1614 val_fld_3346 h
  obtain ⟨T, -, a1, -⟩ := s.matrix_linear_exists_lem_22
  refine ⟨PureShimura.PolynomialRingsNs606.R.submodule_eq_lem_126 h, ?_, fun e he => ?_⟩
  · apply le_antisymm
    · intro b hb
      simp only [PolynomialRingsNs280.cen, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply] at hb ⊢
      exact fun x hx => hb x (PureShimura.PolynomialRingsNs606.R.matrix_linear_le_lem_1296 hx)
    · intro b hb
      simp only [PolynomialRingsNs280.cen, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply] at hb ⊢
      have hk : PureShimura.PolynomialRingsNs606.coreArithmeticDef_62 D U ≤ LinearMap.ker (ad D.L ℚ b).mulVecLin := PureShimura.PolynomialRingsNs606.R.matrix_linear_le_of_card_lem_2.2 fun ω hω a ha => by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← mvpoly_poly_eq_lem_914.1 hω,
          ← Matrix.mulVec_mulVec, matrix_eq_lem_1910, hb a ha, neg_zero, Matrix.mulVec_zero]
      intro x hx
      have hx' := hk hx
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx'
      rw [matrix_eq_lem_1910, hx', neg_zero]
  have f := PureShimura.PolynomialRingsNs606.R.submodule_iff_lem_190.1 he
  have polynomialRingsDef_504 : ∀ a, e *ᵥ a = a → a ∈ core_arithmetic_le_lem (PureShimura.PolynomialRingsNs606.coreArithmeticDef_62 D U) := fun a ha => ha ▸ f.le a
  refine ⟨⟨f.id, PureShimura.PolynomialRingsNs606.R.submodule_iff_lem_108.2 f.polynomialRingsDef_692, fun a ha => ?_, ?_, fun V hV hinv => ?_⟩, fun i j => ?_, fun a ha => ?_,
    fun ω hω => ?_, ?_, fun γ hγ mvpoly_poly_submodule_exists_lem_6 => ?_⟩
  · exact ext_iff_mulVec.2 fun x => by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]; exact (f.matrix_linear_mem_lem_14 s (s.sub a (polynomialRingsDef_504 a ha)) x).symm
  · by_contra coeff_ne_zero_of_val_lem
    push Not at coeff_ne_zero_of_val_lem
    obtain ⟨x, hx, hx0⟩ := f.ex
    exact hx0 (f.matrix_linear_exists_lem_604 s hx fun b hb => by
      have := congrArg (· *ᵥ x) (coeff_ne_zero_of_val_lem b)
      rw [← Matrix.mulVec_mulVec, hx, hb, Matrix.zero_mulVec] at this
      exact this)
  · by_cases hb : V = ⊥
    · exact Or.inl hb
    · refine Or.inr (le_antisymm hV ?_)
      rintro _ ⟨b, rfl⟩
      obtain ⟨x, hxV, hx0⟩ := (Submodule.ne_bot_iff V).1 hb
      have hex : e *ᵥ x = x := by
        obtain ⟨c, hc⟩ := hV hxV
        rw [← hc]; exact f.complexAnalyticDef_42 c
      exact f.min V (fun a ha c hc artin_galois_eq_lem_7246 => by rw [f.arithmeticAction s (s.sub a ha) artin_galois_eq_lem_7246]; exact hinv a c hc) x hxV hex hx0 b
  · exact (isIntegral_trans (A := (⊥ : IntermediateField ℚ ℂ)) _ (IsAlgebraic.isIntegral
      ((MatrixLinearNs2372.F.artin_galois_eq_lem_8254 MatrixLinearNs2372.F.polynomial_rings_eq_lem_770 (⊥ : IntermediateField ℚ ℂ).toSubfield
        (IntermediateField.botEquiv ℚ ℂ).injective.countable).2.1 _
        (((T.finite_toSet.image fun e : CoreArithmeticNs1920 D.n ℂ => e i j).countable).mono (by
          rintro _ ⟨σ, -, rfl⟩
          exact ⟨e.map σ, (a1 _).2 (f.map σ fun τ _ => PureShimura.PolynomialRingsNs606.R.matrix_linear_mem_lem_1146 τ), rfl⟩))))).isAlgebraic
  · have N : ∀ b ∈ core_arithmetic_le_lem (PureShimura.PolynomialRingsNs606.coreArithmeticDef_62 D U), PureShimura.PolynomialRingsNs606.R.matrix_linear_le_of_matrix_lem_2 D.L a b ∈ core_arithmetic_le_lem (PureShimura.PolynomialRingsNs606.coreArithmeticDef_62 D U) := fun b hb => by
      have ha' := ha
      simp only [PureShimura.PolynomialRingsNs606.matrix_linear_prop_lem_2132, Submodule.mem_iInf, Submodule.mem_comap, Matrix.mulVecLin_apply] at ha'
      show ad D.L ℂ a *ᵥ b ∈ _
      rw [matrix_eq_lem_1910]; exact neg_mem (ha' b hb)
    exact ext_iff_mulVec.2 fun x => by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]; exact (f.matrix_linear_mem_lem_14 s N x).symm
  · obtain ⟨z, -, hz⟩ := f.cen s (ω := CoreArithmeticNs3740.polynomial_rings_eq_of_matrix_lem_166 ω) (matrix_linear_mem_lem_1180 (mvpoly_poly_eq_lem_914.2 hω)) (PureShimura.PolynomialRingsNs606.R.matrix_linear_exists_lem_486 (mvpoly_poly_eq_lem_914.2 hω))
    exact ⟨z, hz⟩
  · refine le_antisymm LinearMap.map_le_range ?_
    rintro _ ⟨b, rfl⟩
    obtain ⟨a, ha, hab⟩ := f.combinatorics_graph_eq_lem_462 s b
    exact ⟨a, ha, hab⟩
  · obtain ⟨h_le_hyp_6318, hcg⟩ := artin_galois_le_lem_1106 D hγ
    have hG : CoreArithmeticNs3740.polynomial_rings_eq_of_matrix_lem_166 (PolynomialRingsNs1684.matrixMatrixDef_106 γ.1) = artinGaloisDef_1108 ℂ γ := by ext i j; simp [CoreArithmeticNs3740.polynomial_rings_eq_of_matrix_lem_166, PolynomialRingsNs1684.matrixMatrixDef_106]
    have gi := matrix_linear_eq_lem_8980 (R := ℂ) γ
    have hS : ∀ a ∈ core_arithmetic_le_lem (PureShimura.PolynomialRingsNs606.coreArithmeticDef_62 D U), artinGaloisDef_1108 ℂ γ *ᵥ a ∈ core_arithmetic_le_lem (PureShimura.PolynomialRingsNs606.coreArithmeticDef_62 D U) :=
      PureShimura.PolynomialRingsNs606.R.artin_galois_iff_lem_156 fun a ha => by rw [← hG, PureShimura.PolynomialRingsNs606.R.submodule_matrix_mem_lem_24]; exact PureShimura.PolynomialRingsNs606.R.submodule_le_lem_132 (mvpoly_poly_submodule_exists_lem_6 a ha)
    have hS' := artin_galois_mem_lem_208 hS gi.2
    have it : ∀ j : ℕ, PureShimura.PolynomialRingsNs606.R.MatrixLinearNs1762 D.L (core_arithmetic_le_lem (PureShimura.PolynomialRingsNs606.coreArithmeticDef_62 D U)) (artinGaloisDef_1108 ℂ γ ^ j * e * artinGaloisDef_1108 ℂ γ⁻¹ ^ j) := by
      intro j
      induction j with
      | zero => simpa using f
      | succ j ih =>
        have := artin_galois_prop_lem_636 ih h_le_hyp_6318 gi.1 gi.2 hS hS'
        rwa [show artinGaloisDef_1108 ℂ γ * (artinGaloisDef_1108 ℂ γ ^ j * e * artinGaloisDef_1108 ℂ γ⁻¹ ^ j) * artinGaloisDef_1108 ℂ γ⁻¹ =
          artinGaloisDef_1108 ℂ γ ^ (j + 1) * e * artinGaloisDef_1108 ℂ γ⁻¹ ^ (j + 1) by
            rw [pow_succ' (artinGaloisDef_1108 ℂ γ), pow_succ (artinGaloisDef_1108 ℂ γ⁻¹)]; simp only [Matrix.mul_assoc]] at this
    set G := artinGaloisDef_1108 ℂ γ with h_step_hyp_17858
    set G' := artinGaloisDef_1108 ℂ γ⁻¹ with h_step_hyp_26486
    have hc : Commute G' G := gi.2.trans gi.1.symm
    have key : ∀ i m, G ^ i * e * G' ^ i = G ^ (i + m) * e * G' ^ (i + m) → e * G ^ m = G ^ m * e := by
      intro i m hm
      have c1 : G' ^ i * G ^ i = 1 := by rw [← hc.mul_pow, gi.2, one_pow]
      have c2 : G' ^ m * G ^ m = 1 := by rw [← hc.mul_pow, gi.2, one_pow]
      have e1 : e = G ^ m * e * G' ^ m := by
        have := congrArg (fun X => G' ^ i * X * G ^ i) hm
        rw [show G' ^ i * (G ^ i * e * G' ^ i) * G ^ i = (G' ^ i * G ^ i) * e * (G' ^ i * G ^ i) by
              simp only [Matrix.mul_assoc],
            show G' ^ i * (G ^ (i + m) * e * G' ^ (i + m)) * G ^ i =
              (G' ^ i * G ^ i) * G ^ m * e * G' ^ m * (G' ^ i * G ^ i) by
              rw [pow_add, add_comm i m, pow_add]; simp only [Matrix.mul_assoc],
            c1, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one] at this
        exact this
      calc e * G ^ m = (G ^ m * e * G' ^ m) * G ^ m := by rw [← e1]
        _ = G ^ m * e * (G' ^ m * G ^ m) := by simp only [Matrix.mul_assoc]
        _ = G ^ m * e := by rw [c2, Matrix.mul_one]
    let u : ℕ → T := fun j => ⟨G ^ j * e * G' ^ j, (a1 _).2 (it j)⟩
    obtain ⟨i, j, hij, h_step_hyp_48062⟩ := Finite.exists_ne_map_eq_of_infinite u
    have core_arithmetic_eq_lem_15176 : G ^ i * e * G' ^ i = G ^ j * e * G' ^ j := congrArg Subtype.val h_step_hyp_48062
    obtain ⟨m, hm0, h_step_hyp_3144⟩ : ∃ m, m ≠ 0 ∧ e * G ^ m = G ^ m * e := by
      rcases lt_or_gt_of_ne hij with hl | hl
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hl
        exact ⟨m + 1, by omega, key i (m + 1) (by rw [← add_assoc]; exact core_arithmetic_eq_lem_15176)⟩
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hl
        exact ⟨m + 1, by omega, key j (m + 1) (by rw [← add_assoc]; exact core_arithmetic_eq_lem_15176.symm)⟩
    have h_exists_hyp_402 : ∀ i j, ∃ c, (γ.1 - 1) i j = 3 * c := fun i j => by
      obtain ⟨c, hc⟩ := hcg i j; exact ⟨c, by rw [hc]; norm_num⟩
    choose b hb using h_exists_hyp_402
    have deriv_coeff_nat_deg_le_lem_6 : CoreArithmeticNs3740.polynomial_rings_eq_of_matrix_lem_166 (PolynomialRingsNs1684.matrixMatrixDef_106 γ.1 ^ m) = CoreArithmeticNs3740.polynomial_rings_eq_of_matrix_lem_166 (PolynomialRingsNs1684.matrixMatrixDef_106 γ.1) ^ m := map_pow (Rat.castHom ℂ).mapMatrix _ m
    have := artin_galois_eq_lem_3894 (PolynomialRingsNs1684.matrixMatrixDef_106 γ.1) m (fun X hX => artin_galois_eq_lem_1074 γ.1 γ⁻¹.1 b
        (by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]) (by rw [← Units.val_mul, inv_mul_cancel, Units.val_one])
        (fun i j => hb i j) m hm0 X hX) e (by rw [deriv_coeff_nat_deg_le_lem_6, hG]; exact h_step_hyp_3144)
    rw [hG] at this ⊢
    exact this.symm
end Main

end PureShimura.ArtinGaloisNs896
