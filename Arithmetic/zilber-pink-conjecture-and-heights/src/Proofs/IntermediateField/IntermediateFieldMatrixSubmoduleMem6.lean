import Mathlib
import Proofs.Galois.GaloisIntermediateFieldNumberField56
import Proofs.IntermediateField.IntermediateFieldMatrixSubmodule20

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_3065
open Matrix

section h_step_15389
variable {V : Type} [AddCommGroup V] [Module ℚ V] (Λ : AddSubgroup V) (f : V →ₗ[ℚ] V)

theorem aux_sym_7236 (hf : ∀ x ∈ Λ, f x ∈ Λ) (j : ℕ) : ∀ x ∈ Λ, (f ^ j) x ∈ Λ := by
  induction j with
  | zero => intro x hx; simpa using hx
  | succ j ih => intro x hx; rw [pow_succ', Module.End.mul_apply]; exact hf _ (ih x hx)

theorem aux_sym_8885 (hf : ∀ x ∈ Λ, f x ∈ Λ) (h1 : ∀ x ∈ Λ, (3 : ℚ)⁻¹ • (f x - x) ∈ Λ) (j : ℕ) :
    ∀ x ∈ Λ, (3 : ℚ)⁻¹ • ((f ^ j) x - x) ∈ Λ := by
  induction j with
  | zero => intro x _; simpa using Λ.zero_mem
  | succ j ih =>
    intro x hx
    have e : (f ^ (j + 1)) x - x = f ((f ^ j) x - x) + (f x - x) := by
      rw [pow_succ', Module.End.mul_apply, map_sub]; abel
    rw [e, smul_add, ← map_smul]
    exact add_mem (hf _ (ih x hx)) (h1 x hx)

theorem aux_eq_lem_5185 (c : ℚ) (y : V) : f (c • y) - c • y = c • (f y - y) := by rw [map_smul, smul_sub]

theorem aux_mem_lem_2747 (a : ℤ) {w : V} (h : w ∈ Λ) : (a : ℚ) • w ∈ Λ := by
  rw [Int.cast_smul_eq_zsmul]; exact Λ.zsmul_mem h a

theorem aux_sym_2019 (sep : ∀ x, (∀ r : ℕ, ((3 : ℚ) ^ r)⁻¹ • x ∈ Λ) → x = 0)
    (hf : ∀ x ∈ Λ, f x ∈ Λ) (h1 : ∀ x ∈ Λ, (3 : ℚ)⁻¹ • (f x - x) ∈ Λ)
    (k : ℕ) (hk : ¬ 3 ∣ k) (h_step_40333 : ∀ x ∈ Λ, (f ^ k) x = x) : ∀ x ∈ Λ, f x = x := by
  obtain ⟨a, b, hab⟩ : IsCoprime (k : ℤ) 3 :=
    Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).2 hk).symm
  have hab' : (a : ℚ) * k + b * 3 = 1 := by exact_mod_cast hab
  have key : ∀ r : ℕ, ∀ x ∈ Λ, ((3 : ℚ) ^ r)⁻¹ • (f x - x) ∈ Λ := by
    intro r
    induction r with
    | zero => intro x hx; simpa using sub_mem (hf x hx) hx
    | succ r ih =>
      intro x hx
      have aux_sym_3364 : ∑ j ∈ Finset.range k, (f ((f ^ j) x) - (f ^ j) x) = 0 := by
        have := Finset.sum_range_sub (fun j => (f ^ j) x) k
        simp only [pow_succ', Module.End.mul_apply, pow_zero, Module.End.one_apply] at this
        rw [this, h_step_40333 x hx, sub_self]
      have aux_sym_9828 : ∀ j, f ((f ^ j) x) - (f ^ j) x = (f x - x) + (f ((f ^ j) x - x) - ((f ^ j) x - x)) := by
        intro j; rw [map_sub]; abel
      have h_step_28263 : ∀ j, ((f ^ j) x - x) = (3 : ℚ) • ((3 : ℚ)⁻¹ • ((f ^ j) x - x)) := by
        intro j; rw [smul_smul, mul_inv_cancel₀ (by norm_num : (3 : ℚ) ≠ 0), one_smul]
      have aux_sym_2646 : ∀ j, ((3 : ℚ) ^ (r + 1))⁻¹ • (f ((f ^ j) x - x) - ((f ^ j) x - x)) ∈ Λ := by
        intro j
        rw [h_step_28263 j, aux_eq_lem_5185, smul_smul, pow_succ, mul_inv, mul_assoc, inv_mul_cancel₀ (by norm_num : (3 : ℚ) ≠ 0), mul_one]
        exact ih _ (aux_sym_8885 Λ f hf h1 j x hx)
      have h_step_29549 : (k : ℚ) • (f x - x) = -∑ j ∈ Finset.range k, (f ((f ^ j) x - x) - ((f ^ j) x - x)) := by
        rw [Finset.sum_congr rfl (fun j _ => aux_sym_9828 j), Finset.sum_add_distrib, Finset.sum_const, Finset.card_range] at aux_sym_3364
        rw [Nat.cast_smul_eq_nsmul]
        exact eq_neg_of_add_eq_zero_left aux_sym_3364
      have m1 : ((3 : ℚ) ^ (r + 1))⁻¹ • ((k : ℚ) • (f x - x)) ∈ Λ := by
        rw [h_step_29549, smul_neg, Finset.smul_sum]
        exact neg_mem (sum_mem fun j _ => aux_sym_2646 j)
      have aux_sym_1112 : ((3 : ℚ) ^ r)⁻¹ • (f x - x) ∈ Λ := ih x hx
      have e : ((3 : ℚ) ^ (r + 1))⁻¹ • (f x - x) =
          (a : ℚ) • (((3 : ℚ) ^ (r + 1))⁻¹ • ((k : ℚ) • (f x - x))) + (b : ℚ) • (((3 : ℚ) ^ r)⁻¹ • (f x - x)) := by
        rw [smul_smul, smul_smul, smul_smul, ← add_smul]
        congr 1
        rw [pow_succ]
        have q : ((3 : ℚ) ^ r)⁻¹ = ((3 : ℚ) ^ r * 3)⁻¹ * 3 := by field_simp
        rw [q]
        linear_combination (-((3 : ℚ) ^ r * 3)⁻¹) * hab'
      rw [e]
      exact add_mem (aux_mem_lem_2747 Λ a m1) (aux_mem_lem_2747 Λ b aux_sym_1112)
  intro x hx
  exact sub_eq_zero.1 (sep _ fun r => key r x hx)

theorem aux_eq_lem_10043 (sep : ∀ x, (∀ r : ℕ, ((3 : ℚ) ^ r)⁻¹ • x ∈ Λ) → x = 0)
    (hf : ∀ x ∈ Λ, f x ∈ Λ) (h1 : ∀ x ∈ Λ, (3 : ℚ)⁻¹ • (f x - x) ∈ Λ)
    (h3 : ∀ x ∈ Λ, (f ^ 3) x = x) : ∀ x ∈ Λ, f x = x := by
  have h_step_45431 : ∀ x, (f ^ 3) x - x = 3 • (f x - x) + 3 • (f (f x - x) - (f x - x)) +
      (f (f (f x - x) - (f x - x)) - (f (f x - x) - (f x - x))) := by
    intro x; simp only [pow_succ, pow_zero, one_mul, Module.End.mul_apply, map_sub]; abel
  have aux_sym_9222 : ∀ y : V, y = (3 : ℚ) • ((3 : ℚ)⁻¹ • y) := by
    intro y; rw [smul_smul, mul_inv_cancel₀ (by norm_num : (3 : ℚ) ≠ 0), one_smul]
  have key : ∀ r : ℕ, ∀ x ∈ Λ, ((3 : ℚ) ^ (r + 1))⁻¹ • (f x - x) ∈ Λ := by
    intro r
    induction r with
    | zero => intro x hx; simpa using h1 x hx
    | succ r ih =>
      intro x hx
      have aux_sym_10673 : (3 : ℚ)⁻¹ • (f x - x) ∈ Λ := h1 x hx
      have h_step_24614 : (3 : ℚ)⁻¹ • (f ((3 : ℚ)⁻¹ • (f x - x)) - (3 : ℚ)⁻¹ • (f x - x)) ∈ Λ := h1 _ aux_sym_10673
      generalize hw : (3 : ℚ)⁻¹ • (f x - x) = w at aux_sym_10673 h_step_24614
      generalize hw' : (3 : ℚ)⁻¹ • (f w - w) = w' at h_step_24614
      have a1 : f x - x = (3 : ℚ) • w := by rw [← hw]; exact aux_sym_9222 _
      have a2 : f w - w = (3 : ℚ) • w' := by rw [← hw']; exact aux_sym_9222 _
      have E2 : f (f x - x) - (f x - x) = (3 : ℚ) • (f w - w) := by rw [a1, aux_eq_lem_5185]
      have aux_sym_2639 : f (f (f x - x) - (f x - x)) - (f (f x - x) - (f x - x)) = (3 : ℚ) • (3 : ℚ) • (f w' - w') := by
        rw [E2, aux_eq_lem_5185, a2, aux_eq_lem_5185]
      have z := h_step_45431 x
      rw [aux_sym_2639, E2, a1, h3 x hx, sub_self] at z
      have aux_sym_8790 : w = -(f w - w) - (f w' - w') := by
        simp only [← Nat.cast_smul_eq_nsmul ℚ, smul_smul] at z
        norm_num at z
        linear_combination (norm := module) (-(1 / 9 : ℚ)) • z
      have c : ((3 : ℚ) ^ (r + 1 + 1))⁻¹ • (f x - x) = ((3 : ℚ) ^ (r + 1))⁻¹ • w := by
        rw [a1, smul_smul]
        congr 1
        rw [pow_succ _ (r + 1), mul_inv, mul_assoc, inv_mul_cancel₀ (by norm_num : (3 : ℚ) ≠ 0), mul_one]
      rw [c, aux_sym_8790, smul_sub, smul_neg]
      exact sub_mem (neg_mem (ih w aux_sym_10673)) (ih w' h_step_24614)
  intro x hx
  exact sub_eq_zero.1 (sep _ fun r => by
    cases r with
    | zero => simpa using sub_mem (hf x hx) hx
    | succ r => exact key r x hx)

theorem linear_map_eq_lem_8 (sep : ∀ x, (∀ r : ℕ, ((3 : ℚ) ^ r)⁻¹ • x ∈ Λ) → x = 0) (m : ℕ) (hm : m ≠ 0) :
    ∀ f : V →ₗ[ℚ] V, (∀ x ∈ Λ, f x ∈ Λ) → (∀ x ∈ Λ, (3 : ℚ)⁻¹ • (f x - x) ∈ Λ) →
      (∀ x ∈ Λ, (f ^ m) x = x) → ∀ x ∈ Λ, f x = x := by
  obtain ⟨a, k, hk, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm 3 (by norm_num)
  induction a with
  | zero => intro f hf h1 hfm; exact aux_sym_2019 Λ f sep hf h1 k hk (by simpa using hfm)
  | succ a ih =>
    intro f hf h1 hfm
    have aux_sym_8244 := ih (mul_ne_zero (pow_ne_zero _ (by norm_num)) (by rintro rfl; exact hk (dvd_zero 3))) (f ^ 3) (aux_sym_7236 Λ f hf 3) (aux_sym_8885 Λ f hf h1 3)
      (by intro x hx; rw [← pow_mul, ← mul_assoc, ← pow_succ']; exact hfm x hx)
    exact aux_eq_lem_10043 Λ f sep hf h1 aux_sym_8244
end h_step_15389

section Mat
variable {n : ℕ}

def linearMapDef_29 (A A' : aux_sym_5046 n ℚ) : aux_sym_5046 n ℚ →ₗ[ℚ] aux_sym_5046 n ℚ := (LinearMap.mulLeft ℚ A).comp (LinearMap.mulRight ℚ A')

theorem aux_eq_lem_15073 (A A' Y : aux_sym_5046 n ℚ) : linearMapDef_29 A A' Y = A * (Y * A') := rfl

theorem aux_eq_lem_16097 (A A' Y : aux_sym_5046 n ℚ) (j : ℕ) : (linearMapDef_29 A A' ^ j) Y = A ^ j * (Y * A' ^ j) := by
  induction j generalizing Y with
  | zero => simp
  | succ j ih =>
    rw [pow_succ (linearMapDef_29 A A') j, Module.End.mul_apply, ih, aux_eq_lem_15073, pow_succ A j, pow_succ' A' j]
    simp only [Matrix.mul_assoc]

def auxDef_5978 (H : aux_sym_5046 n ℚ) : AddSubgroup (aux_sym_5046 n ℚ) where
  carrier := {Y | (∃ Z : aux_sym_5046 n ℤ, Y = (Int.castRingHom ℚ).mapMatrix Z) ∧ Y * H = H * Y}
  add_mem' := by
    rintro Y Y' ⟨⟨Z, rfl⟩, h⟩ ⟨⟨Z', rfl⟩, h'⟩
    exact ⟨⟨Z + Z', (map_add _ _ _).symm⟩, by rw [add_mul, mul_add, h, h']⟩
  zero_mem' := ⟨⟨0, (map_zero _).symm⟩, by rw [zero_mul, mul_zero]⟩
  neg_mem' := by
    rintro Y ⟨⟨Z, rfl⟩, h⟩
    exact ⟨⟨-Z, (map_neg _ _).symm⟩, by rw [neg_mul, mul_neg, h]⟩

theorem aux_eq_zero_lem_1276 (H Y : aux_sym_5046 n ℚ) (h : ∀ r : ℕ, ((3 : ℚ) ^ r)⁻¹ • Y ∈ auxDef_5978 H) : Y = 0 := by
  ext i j
  obtain ⟨⟨aux_sym_8455, h_step_1054⟩, -⟩ := h 0
  have e0 : Y i j = (aux_sym_8455 i j : ℚ) := by simpa using congrFun₂ h_step_1054 i j
  obtain ⟨⟨Z, aux_sym_5944⟩, -⟩ := h (aux_sym_8455 i j).natAbs
  have e1 : ((3 : ℚ) ^ (aux_sym_8455 i j).natAbs)⁻¹ * Y i j = (Z i j : ℚ) := by simpa using congrFun₂ aux_sym_5944 i j
  have h3 : ((3 : ℚ) ^ (aux_sym_8455 i j).natAbs) ≠ 0 := by positivity
  have e2 : ((aux_sym_8455 i j : ℤ) : ℚ) = (3 : ℚ) ^ (aux_sym_8455 i j).natAbs * (Z i j : ℚ) := by
    rw [← e1, ← mul_assoc, mul_inv_cancel₀ h3, one_mul, e0]
  have d : ((3 : ℤ) ^ (aux_sym_8455 i j).natAbs) ∣ aux_sym_8455 i j := ⟨Z i j, by exact_mod_cast e2⟩
  have z := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs d (by
    rw [Int.natAbs_pow]; exact Nat.lt_pow_self (by norm_num))
  rw [e0, z, Matrix.zero_apply]; simp

theorem aux_eq_lem_1845 (g g' b : aux_sym_5046 n ℤ) (h1 : g * g' = 1) (h2 : g' * g = 1) (hb : ∀ i j, (g - 1) i j = 3 * b i j)
    (m : ℕ) (hm : m ≠ 0) (X : aux_sym_5046 n ℚ)
    (hX : X * (g.map (Int.cast : ℤ → ℚ)) ^ m = (g.map (Int.cast : ℤ → ℚ)) ^ m * X) :
    X * g.map (Int.cast : ℤ → ℚ) = g.map (Int.cast : ℤ → ℚ) * X := by
  let ρ : aux_sym_5046 n ℤ →+* aux_sym_5046 n ℚ := (Int.castRingHom ℚ).mapMatrix
  change X * (ρ g) ^ m = (ρ g) ^ m * X at hX
  change X * ρ g = ρ g * X
  have h_step_10589 : ρ g * ρ g' = 1 := by rw [← map_mul, h1, map_one]
  have h_step_16422 : ρ g' * ρ g = 1 := by rw [← map_mul, h2, map_one]
  have aux_sym_5044 : ρ g = 1 + (3 : ℚ) • ρ b := by
    have : g = 1 + (3 : ℤ) • b := by
      ext i j; have := hb i j; rw [Matrix.sub_apply] at this
      rw [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; linarith
    rw [this, map_add, map_one, map_zsmul]
    congr 1
  have h_step_50760 : Commute (ρ g) (ρ g') := h_step_10589.trans h_step_16422.symm
  have h_step_10372 : Commute (ρ g) (ρ g ^ m) := Commute.self_pow _ m
  have h_step_13082 : Commute (ρ g') (ρ g ^ m) := h_step_50760.symm.pow_right m
  have hf : ∀ Y ∈ auxDef_5978 (ρ g ^ m), linearMapDef_29 (ρ g) (ρ g') Y ∈ auxDef_5978 (ρ g ^ m) := by
    rintro Y ⟨⟨Z, rfl⟩, hY⟩
    exact ⟨⟨g * (Z * g'), by rw [aux_eq_lem_15073, map_mul, map_mul]⟩, h_step_10372.mul_left ((show Commute (ρ Z) _ from hY).mul_left h_step_13082)⟩
  have hrel : ∀ Y ∈ auxDef_5978 (ρ g ^ m), (3 : ℚ)⁻¹ • (linearMapDef_29 (ρ g) (ρ g') Y - Y) ∈ auxDef_5978 (ρ g ^ m) := by
    intro Y h_step_33655
    obtain ⟨⟨Z, rfl⟩, hY⟩ := h_step_33655
    have e1 : ρ g * (ρ Z * ρ g') - ρ Z = (ρ g * ρ Z - ρ Z * ρ g) * ρ g' := by
      rw [sub_mul, Matrix.mul_assoc (ρ Z) (ρ g) (ρ g'), h_step_10589, Matrix.mul_one, Matrix.mul_assoc]
    have e2 : ρ g * ρ Z - ρ Z * ρ g = (3 : ℚ) • (ρ b * ρ Z - ρ Z * ρ b) := by
      rw [aux_sym_5044]; simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_sub]; abel
    have aux_sym_7858 : (3 : ℚ)⁻¹ • (linearMapDef_29 (ρ g) (ρ g') (ρ Z) - ρ Z) = ρ ((b * Z - Z * b) * g') := by
      rw [aux_eq_lem_15073, e1, e2, Matrix.smul_mul, smul_smul, inv_mul_cancel₀ (by norm_num : (3 : ℚ) ≠ 0), one_smul,
        map_mul, map_sub, map_mul, map_mul]
    refine ⟨⟨_, aux_sym_7858⟩, ?_⟩
    have c1 : Commute (linearMapDef_29 (ρ g) (ρ g') (ρ Z)) (ρ g ^ m) := (hf _ ⟨⟨Z, rfl⟩, hY⟩).2
    exact (c1.sub_left hY).smul_left _
  have hfm : ∀ Y ∈ auxDef_5978 (ρ g ^ m), (linearMapDef_29 (ρ g) (ρ g') ^ m) Y = Y := by
    rintro Y ⟨-, hY⟩
    have c2 : ρ g ^ m * ρ g' ^ m = 1 := by rw [← h_step_50760.mul_pow, h_step_10589, one_pow]
    rw [aux_eq_lem_16097, ← Matrix.mul_assoc, ← hY, Matrix.mul_assoc, c2, Matrix.mul_one]
  have fix := linear_map_eq_lem_8 (auxDef_5978 (ρ g ^ m)) (aux_eq_zero_lem_1276 _) m hm (linearMapDef_29 (ρ g) (ρ g')) hf hrel hfm
  set d : ℕ := ∏ p : Fin n × Fin n, (X p.1 p.2).den with hd
  have aux_sym_6653 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun p _ => (X p.1 p.2).den_nz)
  have hW : (d : ℚ) • X ∈ auxDef_5978 (ρ g ^ m) := by
    refine ⟨⟨Matrix.of fun i j => ((d / (X i j).den : ℕ) : ℤ) * (X i j).num, ?_⟩, (show Commute X _ from hX).smul_left _⟩
    ext i j
    have h_step_37899 : (X i j).den ∣ d := Finset.dvd_prod_of_mem (fun p : Fin n × Fin n => (X p.1 p.2).den) (Finset.mem_univ (i, j))
    simp only [ρ, Matrix.smul_apply, smul_eq_mul, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, eq_intCast,
      Int.cast_mul, Int.cast_natCast]
    rw [← Rat.mul_den_eq_num (X i j), mul_comm (X i j), ← mul_assoc, ← Nat.cast_mul, Nat.div_mul_cancel h_step_37899]
  have fx := fix _ hW
  rw [aux_eq_lem_15073] at fx
  have aux_sym_10146 : ρ g * ((d : ℚ) • X) = ((d : ℚ) • X) * ρ g := by
    calc ρ g * ((d : ℚ) • X) = ρ g * (((d : ℚ) • X) * ρ g') * ρ g := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, h_step_16422, Matrix.mul_one]
      _ = ((d : ℚ) • X) * ρ g := by rw [fx]
  rw [Matrix.mul_smul, Matrix.smul_mul] at aux_sym_10146
  exact (smul_right_injective _ aux_sym_6653 aux_sym_10146).symm

theorem complex_eq_lem_130 (φ : Module.Dual ℚ ℂ) (q : ℚ) (z : ℂ) : φ ((q : ℂ) * z) = q * φ z := by
  rw [← Rat.smul_def, map_smul, smul_eq_mul]

theorem eq_of_complex_lem_547 (φ : Module.Dual ℚ ℂ) (P : aux_sym_5046 n ℚ) (e : aux_sym_5046 n ℂ) : (aux_sym_10278.aux_sym_9701 P * e).map φ = P * e.map φ := by
  ext i j; simp only [Matrix.map_apply, Matrix.mul_apply, aux_sym_10278.aux_sym_9701, map_sum, complex_eq_lem_130]

theorem eq_of_complex_lem_870 (φ : Module.Dual ℚ ℂ) (P : aux_sym_5046 n ℚ) (e : aux_sym_5046 n ℂ) : (e * aux_sym_10278.aux_sym_9701 P).map φ = e.map φ * P := by
  ext i j; simp only [Matrix.map_apply, Matrix.mul_apply, aux_sym_10278.aux_sym_9701, map_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [mul_comm, complex_eq_lem_130, mul_comm]

theorem eq_zero_of_complex_lem_112 (M : aux_sym_5046 n ℂ) (h : ∀ φ : Module.Dual ℚ ℂ, M.map φ = 0) : M = 0 := by
  ext i j; exact (Module.forall_dual_apply_eq_zero_iff ℚ (M i j)).1 fun φ => congrFun₂ (h φ) i j

theorem eq_of_complex_lem_408 (A : aux_sym_5046 n ℚ) (m : ℕ) (hA : ∀ X : aux_sym_5046 n ℚ, X * A ^ m = A ^ m * X → X * A = A * X)
    (e : aux_sym_5046 n ℂ) (he : e * aux_sym_10278.aux_sym_9701 (A ^ m) = aux_sym_10278.aux_sym_9701 (A ^ m) * e) : e * aux_sym_10278.aux_sym_9701 A = aux_sym_10278.aux_sym_9701 A * e := by
  refine sub_eq_zero.1 (eq_zero_of_complex_lem_112 _ fun φ => ?_)
  have h := congrArg (fun M : aux_sym_5046 n ℂ => M.map φ) he
  simp only [eq_of_complex_lem_547, eq_of_complex_lem_870] at h
  have : (e * aux_sym_10278.aux_sym_9701 A - aux_sym_10278.aux_sym_9701 A * e).map φ = (e * aux_sym_10278.aux_sym_9701 A).map φ - (aux_sym_10278.aux_sym_9701 A * e).map φ := by
    ext i j; simp [Matrix.map_apply]
  rw [this, eq_of_complex_lem_547, eq_of_complex_lem_870, hA _ h, sub_self]
end Mat

section Conj
variable {n : ℕ} {L : MatrixSumStruct n} {S : Submodule ℂ (aux_sym_3583 n ℂ)} {e G G' : aux_sym_5046 n ℂ}

theorem eq_of_complex_lem_763 (hH : aux_sym_6671.L.aux_sym_10576 L G) (h : G * G' = 1) (x y : aux_sym_3583 n ℂ) :
    aux_sym_6671.aux_sym_2639.R.aux_decl_12 L (G *ᵥ x) (G *ᵥ y) = aux_sym_6671.aux_sym_2639.R.aux_decl_12 L x y := by
  have k := hH.aux_sym_9261 h
  calc aux_sym_6671.aux_sym_2639.R.aux_decl_12 L (G *ᵥ x) (G *ᵥ y) = x ⬝ᵥ (Gᵀ * aux_sym_9261 L ℂ * G) *ᵥ y := by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec x, Matrix.vecMul_transpose]
    _ = aux_sym_6671.aux_sym_2639.R.aux_decl_12 L x y := by rw [k]

theorem aux_mem_lem_375 (hS : ∀ a ∈ S, G *ᵥ a ∈ S) (h' : G' * G = 1) : ∀ a ∈ S, G' *ᵥ a ∈ S := by
  let φ : S →ₗ[ℂ] S := G.mulVecLin.restrict fun x hx => hS x hx
  have inj : Function.Injective φ := fun x y hxy => Subtype.ext (by
    have h1 : G *ᵥ (x : aux_sym_3583 n ℂ) = G *ᵥ (y : aux_sym_3583 n ℂ) := congrArg Subtype.val hxy
    have := congrArg (G' *ᵥ ·) h1
    simpa [Matrix.mulVec_mulVec, h'] using this)
  intro a ha
  obtain ⟨b, hb⟩ := (LinearMap.injective_iff_surjective.1 inj) ⟨a, ha⟩
  have : G *ᵥ (b : aux_sym_3583 n ℂ) = a := congrArg Subtype.val hb
  rw [← this, Matrix.mulVec_mulVec, h', Matrix.one_mulVec]; exact b.2

theorem aux_lem_6422 (hf : aux_sym_6671.aux_sym_2639.R.aux_sym_6941 L S e) (hH : aux_sym_6671.L.aux_sym_10576 L G) (h : G * G' = 1) (h' : G' * G = 1)
    (hS : ∀ a ∈ S, G *ᵥ a ∈ S) (hS' : ∀ a ∈ S, G' *ᵥ a ∈ S) : aux_sym_6671.aux_sym_2639.R.aux_sym_6941 L S (G * e * G') := by
  have h_step_47210 : aux_sym_6671.L.aux_sym_10576 L G' := hH.aux_decl_130 h
  have gg : ∀ v, G *ᵥ G' *ᵥ v = v := fun v => by rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
  have h_step_17185 : ∀ v, G' *ᵥ G *ᵥ v = v := fun v => by rw [Matrix.mulVec_mulVec, h', Matrix.one_mulVec]
  have ev : ∀ v, (G * e * G') *ᵥ v = G *ᵥ e *ᵥ G' *ᵥ v := fun v => by simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hb : ∀ a b, G *ᵥ aux_sym_6671.aux_sym_2639.R.aux_sym_1028 L a b = aux_sym_6671.aux_sym_2639.R.aux_sym_1028 L (G *ᵥ a) (G *ᵥ b) := fun a b => hH.aux_sym_1028 a b
  have hb' : ∀ a b, G' *ᵥ aux_sym_6671.aux_sym_2639.R.aux_sym_1028 L a b = aux_sym_6671.aux_sym_2639.R.aux_sym_1028 L (G' *ᵥ a) (G' *ᵥ b) := fun a b => h_step_47210.aux_sym_1028 a b
  have fix : ∀ v, (G * e * G') *ᵥ v = v → e *ᵥ G' *ᵥ v = G' *ᵥ v := fun v aux_sym_6589 => by
    have := congrArg (G' *ᵥ ·) aux_sym_6589; simp only [ev, h_step_17185] at this; exact this
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : G * e * G' * (G * e * G') = G * (e * (G' * G) * e) * G' := by simp only [Matrix.mul_assoc]
    rw [this, h', Matrix.mul_one, hf.id]
  · intro a b
    calc aux_sym_6671.aux_sym_2639.R.aux_decl_12 L ((G * e * G') *ᵥ a) b = aux_sym_6671.aux_sym_2639.R.aux_decl_12 L (G *ᵥ (e *ᵥ G' *ᵥ a)) (G *ᵥ (G' *ᵥ b)) := by rw [ev, gg]
      _ = aux_sym_6671.aux_sym_2639.R.aux_decl_12 L (e *ᵥ G' *ᵥ a) (G' *ᵥ b) := eq_of_complex_lem_763 hH h _ _
      _ = aux_sym_6671.aux_sym_2639.R.aux_decl_12 L (G' *ᵥ a) (e *ᵥ G' *ᵥ b) := hf.aux_sym_6198 _ _
      _ = aux_sym_6671.aux_sym_2639.R.aux_decl_12 L (G *ᵥ G' *ᵥ a) (G *ᵥ (e *ᵥ G' *ᵥ b)) := (eq_of_complex_lem_763 hH h _ _).symm
      _ = aux_sym_6671.aux_sym_2639.R.aux_decl_12 L a ((G * e * G') *ᵥ b) := by rw [gg, ev]
  · intro z
    apply hf.ne
    calc e = (G' * G) * e * (G' * G) := by rw [h', Matrix.one_mul, Matrix.mul_one]
      _ = G' * (G * e * G') * G := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [z, Matrix.mul_zero, Matrix.zero_mul]
  · intro a; rw [ev]; exact hS _ (hf.le _)
  · intro a ha b aux_sym_989
    have fb := fix b aux_sym_989
    rw [ev, hb', hf.aux_sym_407 _ (hS' a ha) _ fb, hb, gg, gg]
  · intro W hW x hx hex hx0 b
    have := hf.min (W.comap G.mulVecLin) (fun a ha c hc aux_sym_7728 => by
        show G *ᵥ aux_sym_6671.aux_sym_2639.R.aux_sym_1028 L a c ∈ W
        rw [hb]
        exact hW _ (hS a ha) _ hc (by rw [ev, h_step_17185, aux_sym_7728]))
      (G' *ᵥ x) (by show G *ᵥ G' *ᵥ x ∈ W; rw [gg]; exact hx) (fix x hex)
      (fun z => hx0 (by rw [← gg x, z, Matrix.mulVec_zero])) (G' *ᵥ b)
    rw [ev]; exact this
end Conj

def matrixSubgroupComplexDef (D : AuxStruct54) : Subgroup (aux_sym_5527 D.n) where
  carrier := {γ | aux_sym_6671.L.aux_sym_10576 D.L (aux_sym_6671.L.aux_sym_7426 ℂ γ) ∧ aux_sym_2711 3 γ.1 1}
  mul_mem' := by
    rintro γ δ ⟨h1, c1⟩ ⟨h2, c2⟩
    refine ⟨by rw [aux_sym_6671.L.aux_eq_lem_4990]; exact h1.mul h2, fun i j => ?_⟩
    have : (γ * δ).1 - 1 = γ.1 * (δ.1 - 1) + (γ.1 - 1) := by rw [Units.val_mul, mul_sub, mul_one]; abel
    rw [this, Matrix.add_apply, Matrix.mul_apply]
    exact dvd_add (Finset.dvd_sum fun k _ => dvd_mul_of_dvd_right (c2 k j) _) (c1 i j)
  one_mem' := ⟨by rw [aux_sym_6671.L.aux_eq_lem_9070]; intro x; simp, fun i j => by simp⟩
  inv_mem' := by
    rintro γ ⟨h1, c1⟩
    refine ⟨h1.aux_decl_130 (aux_sym_6671.L.aux_eq_lem_10532 γ).1, fun i j => ?_⟩
    have : γ⁻¹.1 - 1 = -(γ⁻¹.1 * (γ.1 - 1)) := by
      rw [mul_sub, mul_one, ← Units.val_mul, inv_mul_cancel, Units.val_one]; abel
    rw [this, Matrix.neg_apply, Matrix.mul_apply]
    exact (Finset.dvd_sum fun k _ => dvd_mul_of_dvd_right (c1 k j) _).neg_right

theorem aux_le_lem_3204 (D : AuxStruct54) : D.aux_sym_5807 3 ≤ matrixSubgroupComplexDef D := by
  unfold AuxStruct54.aux_sym_5807
  exact (Subgroup.closure_le _).2 fun γ hγ => ⟨fun x => aux_sym_6671.L.aux_eq_lem_13218 hγ.1 x, hγ.2⟩

section Main
open aux_sym_6671.L aux_sym_6671.LT aux_sym_6671.E.AuxNs2752

theorem aux_decl_692 (aux_sym_5655 : F.AuxNs5713) : auxDef_11148 := by
  intro D U y h
  have s := aux_sym_6671.aux_sym_2639.R.aux_lem_19479 aux_sym_5655 h
  obtain ⟨T, -, a1, -⟩ := s.aux_decl_456
  refine ⟨aux_sym_6671.aux_sym_2639.R.aux_lem_8251 h, ?_, fun e he => ?_⟩
  · apply le_antisymm
    · intro b hb
      simp only [AuxStruct54.aux_sym_5619, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply] at hb ⊢
      exact fun x hx => hb x (aux_sym_6671.aux_sym_2639.R.aux_le_lem_5559 hx)
    · intro b hb
      simp only [AuxStruct54.aux_sym_5619, Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply] at hb ⊢
      have hk : aux_sym_6671.aux_sym_2639.aux_sym_251 D U ≤ LinearMap.ker (ad D.L ℚ b).mulVecLin := aux_sym_6671.aux_sym_2639.R.aux_sym_2810.2 fun ω hω a ha => by
        rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← aux_sym_3892.1 hω,
          ← Matrix.mulVec_mulVec, aux_eq_lem_10312, hb a ha, neg_zero, Matrix.mulVec_zero]
      intro x hx
      have hx' := hk hx
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hx'
      rw [aux_eq_lem_10312, hx', neg_zero]
  have f := aux_sym_6671.aux_sym_2639.R.iff_of_complex_lem_116.1 he
  have aux_sym_4527 : ∀ a, e *ᵥ a = a → a ∈ aux_sym_13 (aux_sym_6671.aux_sym_2639.aux_sym_251 D U) := fun a ha => ha ▸ f.le a
  refine ⟨⟨f.id, aux_sym_6671.aux_sym_2639.R.complex_iff_lem_41.2 f.aux_sym_6198, fun a ha => ?_, ?_, fun V hV hinv => ?_⟩, fun i j => ?_, fun a ha => ?_,
    fun ω hω => ?_, ?_, fun γ hγ aux_sym_2720 => ?_⟩
  · exact ext_iff_mulVec.2 fun x => by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]; exact (f.aux_lem_290 s (s.sub a (aux_sym_4527 a ha)) x).symm
  · by_contra aux_sym_8036
    push Not at aux_sym_8036
    obtain ⟨x, hx, hx0⟩ := f.ex
    exact hx0 (f.aux_eq_zero_lem_871 s hx fun b hb => by
      have := congrArg (· *ᵥ x) (aux_sym_8036 b)
      rw [← Matrix.mulVec_mulVec, hx, hb, Matrix.zero_mulVec] at this
      exact this)
  · by_cases hb : V = ⊥
    · exact Or.inl hb
    · refine Or.inr (le_antisymm hV ?_)
      rintro _ ⟨b, rfl⟩
      obtain ⟨x, hxV, hx0⟩ := (Submodule.ne_bot_iff V).1 hb
      have hex : e *ᵥ x = x := by
        obtain ⟨c, hc⟩ := hV hxV
        rw [← hc]; exact f.aux_sym_2758 c
      exact f.min V (fun a ha c hc aux_sym_7728 => by rw [f.aux_sym_47 s (s.sub a ha) aux_sym_7728]; exact hinv a c hc) x hxV hex hx0 b
  · exact (isIntegral_trans (A := (⊥ : IntermediateField ℚ ℂ)) _ (IsAlgebraic.isIntegral
      ((aux_sym_9078.F.aux_lem_26161 aux_sym_9078.F.aux_lem_3728 (⊥ : IntermediateField ℚ ℂ).toSubfield
        (IntermediateField.botEquiv ℚ ℂ).injective.countable).2.1 _
        (((T.finite_toSet.image fun e : aux_sym_5046 D.n ℂ => e i j).countable).mono (by
          rintro _ ⟨σ, -, rfl⟩
          exact ⟨e.map σ, (a1 _).2 (f.map σ fun τ _ => aux_sym_6671.aux_sym_2639.R.aux_mem_lem_1145 τ), rfl⟩))))).isAlgebraic
  · have N : ∀ b ∈ aux_sym_13 (aux_sym_6671.aux_sym_2639.aux_sym_251 D U), aux_sym_6671.aux_sym_2639.R.aux_sym_1028 D.L a b ∈ aux_sym_13 (aux_sym_6671.aux_sym_2639.aux_sym_251 D U) := fun b hb => by
      have ha' := ha
      simp only [aux_sym_6671.aux_sym_2639.aux_sym_9307, Submodule.mem_iInf, Submodule.mem_comap, Matrix.mulVecLin_apply] at ha'
      show ad D.L ℂ a *ᵥ b ∈ _
      rw [aux_eq_lem_10312]; exact neg_mem (ha' b hb)
    exact ext_iff_mulVec.2 fun x => by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]; exact (f.aux_lem_290 s N x).symm
  · obtain ⟨z, -, hz⟩ := f.aux_sym_5619 s (ω := aux_sym_10278.aux_sym_9701 ω) (aux_mem_lem_1184 (aux_sym_3892.2 hω)) (aux_sym_6671.aux_sym_2639.R.aux_mem_lem_880 (aux_sym_3892.2 hω))
    exact ⟨z, hz⟩
  · refine le_antisymm LinearMap.map_le_range ?_
    rintro _ ⟨b, rfl⟩
    obtain ⟨a, ha, hab⟩ := f.aux_sym_1139 s b
    exact ⟨a, ha, hab⟩
  · obtain ⟨h_step_22721, hcg⟩ := aux_le_lem_3204 D hγ
    have hG : aux_sym_10278.aux_sym_9701 (aux_sym_7836.aux_sym_3395 γ.1) = aux_sym_7426 ℂ γ := by ext i j; simp [aux_sym_10278.aux_sym_9701, aux_sym_7836.aux_sym_3395]
    have gi := aux_eq_lem_10532 (R := ℂ) γ
    have hS : ∀ a ∈ aux_sym_13 (aux_sym_6671.aux_sym_2639.aux_sym_251 D U), aux_sym_7426 ℂ γ *ᵥ a ∈ aux_sym_13 (aux_sym_6671.aux_sym_2639.aux_sym_251 D U) :=
      aux_sym_6671.aux_sym_2639.R.aux_lem_7480 fun a ha => by rw [← hG, aux_sym_6671.aux_sym_2639.R.eq_of_matrix_lem_336]; exact aux_sym_6671.aux_sym_2639.R.aux_lem_15541 (aux_sym_2720 a ha)
    have hS' := aux_mem_lem_375 hS gi.2
    have it : ∀ j : ℕ, aux_sym_6671.aux_sym_2639.R.aux_sym_6941 D.L (aux_sym_13 (aux_sym_6671.aux_sym_2639.aux_sym_251 D U)) (aux_sym_7426 ℂ γ ^ j * e * aux_sym_7426 ℂ γ⁻¹ ^ j) := by
      intro j
      induction j with
      | zero => simpa using f
      | succ j ih =>
        have := aux_lem_6422 ih h_step_22721 gi.1 gi.2 hS hS'
        rwa [show aux_sym_7426 ℂ γ * (aux_sym_7426 ℂ γ ^ j * e * aux_sym_7426 ℂ γ⁻¹ ^ j) * aux_sym_7426 ℂ γ⁻¹ =
          aux_sym_7426 ℂ γ ^ (j + 1) * e * aux_sym_7426 ℂ γ⁻¹ ^ (j + 1) by
            rw [pow_succ' (aux_sym_7426 ℂ γ), pow_succ (aux_sym_7426 ℂ γ⁻¹)]; simp only [Matrix.mul_assoc]] at this
    set G := aux_sym_7426 ℂ γ with h_step_15761
    set G' := aux_sym_7426 ℂ γ⁻¹ with h_step_23421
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
    obtain ⟨i, j, hij, h_step_42520⟩ := Finite.exists_ne_map_eq_of_infinite u
    have aux_sym_6589 : G ^ i * e * G' ^ i = G ^ j * e * G' ^ j := congrArg Subtype.val h_step_42520
    obtain ⟨m, hm0, h_step_2717⟩ : ∃ m, m ≠ 0 ∧ e * G ^ m = G ^ m * e := by
      rcases lt_or_gt_of_ne hij with hl | hl
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hl
        exact ⟨m + 1, by omega, key i (m + 1) (by rw [← add_assoc]; exact aux_sym_6589)⟩
      · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt hl
        exact ⟨m + 1, by omega, key j (m + 1) (by rw [← add_assoc]; exact aux_sym_6589.symm)⟩
    have h_step_51585 : ∀ i j, ∃ c, (γ.1 - 1) i j = 3 * c := fun i j => by
      obtain ⟨c, hc⟩ := hcg i j; exact ⟨c, by rw [hc]; norm_num⟩
    choose b hb using h_step_51585
    have aux_sym_5406 : aux_sym_10278.aux_sym_9701 (aux_sym_7836.aux_sym_3395 γ.1 ^ m) = aux_sym_10278.aux_sym_9701 (aux_sym_7836.aux_sym_3395 γ.1) ^ m := map_pow (Rat.castHom ℂ).mapMatrix _ m
    have := eq_of_complex_lem_408 (aux_sym_7836.aux_sym_3395 γ.1) m (fun X hX => aux_eq_lem_1845 γ.1 γ⁻¹.1 b
        (by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]) (by rw [← Units.val_mul, inv_mul_cancel, Units.val_one])
        (fun i j => hb i j) m hm0 X hX) e (by rw [aux_sym_5406, hG]; exact h_step_2717)
    rw [hG] at this ⊢
    exact this.symm
end Main

end aux_sym_6671.aux_sym_3065
