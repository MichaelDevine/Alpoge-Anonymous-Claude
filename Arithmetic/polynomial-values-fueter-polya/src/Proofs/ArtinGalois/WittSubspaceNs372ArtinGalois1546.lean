module
public import Proofs.WittSubspace.WittSubspaceNs372RingMatrixLinearExpansion

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs372
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ} (v : Fin 3) (e : ℕ)

variable (m) in
def artinGaloisDef_1546 : ConvexMeasureNs106 (wittSubspaceDef_1006 (m + 1)) := ⟨(4, 0), Nat.succ_pos m⟩

variable (p K m) in
def rho : CoreArithmeticNs16 K (wittSubspaceDef_1006 (m + 1)) := X (artinGaloisDef_1546 m) ^ p ^ m - X (wittSubspaceDef_448 (m + 1))

theorem artin_galois_ne_zero_lem_524 : ((p ^ m : ℕ) : ℝ) * val_iff_lem_160 p (artinGaloisDef_1546 m) = 1 := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have : val_iff_lem_160 p (artinGaloisDef_1546 m) = (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ (m + 1) := rfl
  rw [this]
  push_cast
  field_simp
  ring

theorem artin_galois_ne_zero_lem_288 : val_iff_lem_160 p (wittSubspaceDef_448 (m + 1)) = 1 := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have : val_iff_lem_160 p (wittSubspaceDef_448 (m + 1)) = (p : ℝ) ^ (0 + 1) / (p : ℝ) ^ 1 := rfl
  rw [this, div_self (pow_ne_zero _ hp)]

theorem artin_galois_mem_lem_352 {ω : Fin 7 → ℝ} (h4 : ω 4 = 1) (core_arithmetic_eq_lem_23628 : ω 6 = 1) : rho p K m ∈ submoduleAbsDef_16 p _ K ω 1 := by
  refine sub_mem ?_ ?_
  · have := supp_mem_lem_30 (p := p) (K := K) (ω := ω) (artinGaloisDef_1546 m) (p ^ m)
    rwa [show ω (artinGaloisDef_1546 m).1.1 = 1 from h4, one_mul, artin_galois_ne_zero_lem_524] at this
  · have := supp_mem_lem_30 (p := p) (K := K) (ω := ω) (wittSubspaceDef_448 (m + 1)) 1
    rwa [show ω (wittSubspaceDef_448 (m + 1)).1.1 = 1 from core_arithmetic_eq_lem_23628, artin_galois_ne_zero_lem_288, pow_one, Nat.cast_one, mul_one, mul_one] at this

theorem artin_galois_mem_lem_862 {ω : Fin 7 → ℝ} (core_arithmetic_eq_lem_23628 : ω 6 = 1) (k : ℕ) :
    (X (wittSubspaceDef_448 (m + 1)) ^ k : CoreArithmeticNs16 K (wittSubspaceDef_1006 (m + 1))) ∈ submoduleAbsDef_16 p _ K ω k := by
  have := supp_mem_lem_30 (p := p) (K := K) (ω := ω) (wittSubspaceDef_448 (m + 1)) k
  rwa [show ω (wittSubspaceDef_448 (m + 1)).1.1 = 1 from core_arithmetic_eq_lem_23628, artin_galois_ne_zero_lem_288, mul_one, mul_one] at this

theorem artin_galois_eq_lem_1462 {ι : Type} {dep : ι → ℕ} (y : ι → ℤ) (w : ConvexMeasureNs106 dep) (h : w.1.2 = 0) :
    mvpoly_poly_eq_lem_4 dep K (wittDef_82 p K y) (X w) = C (y w.1.1 : K) + X w := by
  have hX : (threeSiteGhzOrWittVar p dep K w.1.1).coeff w.1.2 = X w := by rw [← ideal_eq_lem_354 (K := K), witt_subspace_eq_lem_1172]
  rw [mvpoly_poly_eq_lem_4, ideal_eq_lem_354, ← hX, h, Pi.add_apply, WittVector.add_coeff_zero, ArtinGaloisNs1088.map, WittVector.map_coeff, witt_coeff_eq_lem_84]

theorem artin_galois_eq_lem_2068 [CharP K p] (z : Fin 3 → ℤ) : mvpoly_poly_eq_lem_4 _ K (wittDef_82 p K (sig v e z)) (rho p K m) = rho p K m := by
  have hz : ((z 1 : ℤ) : K) ^ p ^ m = z 1 := map_intCast (iterateFrobenius K p m) (z 1)
  have h4 : mvpoly_poly_eq_lem_4 _ K (wittDef_82 p K (sig v e z)) (X (artinGaloisDef_1546 m)) = C (z 1 : K) + X (artinGaloisDef_1546 m) := artin_galois_eq_lem_1462 (sig v e z) _ rfl
  have core_arithmetic_eq_lem_23628 : mvpoly_poly_eq_lem_4 _ K (wittDef_82 p K (sig v e z)) (X (wittSubspaceDef_448 (m + 1))) = C (z 1 : K) + X (wittSubspaceDef_448 (m + 1)) :=
    artin_galois_eq_lem_1462 (sig v e z) _ rfl
  rw [rho, map_sub, map_pow, h4, core_arithmetic_eq_lem_23628, add_pow_char_pow, ← map_pow, hz]
  ring

theorem artin_galois_mem_lem_296 [CharP K p] (z : Fin 3 → ℤ) {θ : ℝ} {i : ℕ} (hi : θ < i) :
    rho p K m ^ i ∈ submoduleDef_36 _ K (wittDef_82 p K (sig v e z)) (wittSubspaceDef_564 mvpoly_poly_eq_lem) θ := by
  show mvpoly_poly_eq_lem_4 _ K (wittDef_82 p K (sig v e z)) (rho p K m ^ i) ∈ IsSubmoduleAbsLtPred6 p _ K (wittSubspaceDef_564 mvpoly_poly_eq_lem) θ
  rw [map_pow, artin_galois_eq_lem_2068]
  have h := artin_galois_mem_lem_352 (p := p) (K := K) (m := m) (ω := wittSubspaceDef_564 mvpoly_poly_eq_lem) (by simp [wittSubspaceDef_564, mvpoly_poly_eq_lem]) (by simp [wittSubspaceDef_564, mvpoly_poly_eq_lem])
  exact matrix_linear_le_lem_1962 (matrix_linear_lt_lem_114 (supp_abs_exists_lem_4 h i)) (by simpa using hi)

theorem split [CharP K p] {g θ N : ℝ} {k : ℕ} (hk : g + θ < k) {B : CoreArithmeticNs16 K (wittSubspaceDef_1006 (m + 1))}
    (hB : X (artinGaloisDef_1546 m) ^ (p ^ m * k) * B ∈ submoduleDef_258 p _ K N) :
    X (artinGaloisDef_1546 m) ^ (p ^ m * k) * B ∈ ((⨅ z : Fin 3 → ℤ, submoduleDef_36 _ K (wittDef_82 p K (sig v e z)) (wittSubspaceDef_564 mvpoly_poly_eq_lem) θ) ⊓ submoduleDef_258 p _ K N) ⊔
      (IsSubmoduleAbsLtPred6 p _ K (wittSubspaceDef_564 {6}) g ⊓ submoduleDef_258 p _ K N) := by
  have hB' : B ∈ IsSubmoduleAbsLtPred2 p _ K 1 (N - k) := by
    have := witt_subspace_mem_lem_204 hB
    rwa [Pi.one_apply, one_mul, Nat.cast_mul, mul_right_comm, artin_galois_ne_zero_lem_524, one_mul] at this
  have hx : (X (artinGaloisDef_1546 m) ^ p ^ m : CoreArithmeticNs16 K (wittSubspaceDef_1006 (m + 1))) = rho p K m + X (wittSubspaceDef_448 (m + 1)) := by rw [rho, sub_add_cancel]
  rw [pow_mul, hx, add_pow, Finset.sum_mul]
  refine sum_mem fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [mul_right_comm, ← nsmul_eq_mul']
  refine nsmul_mem ?_ _
  have hN : rho p K m ^ i * X (wittSubspaceDef_448 (m + 1)) ^ (k - i) * B ∈ submoduleDef_258 p _ K N := by
    have h := witt_subspace_mem_lem_150 (supp_abs_exists_lem_4 (artin_galois_mem_lem_352 (p := p) (K := K) (m := m) (ω := 1) rfl rfl) i) (artin_galois_mem_lem_862 rfl (k - i))
    convert witt_subspace_mem_lem_596 (matrix_linear_mem_lem_370 h) hB' using 2
    rw [Nat.cast_sub hik]; ring
  by_cases hθ : θ < i
  · refine Submodule.mem_sup_left ⟨(Submodule.mem_iInf _).2 fun z => ?_, hN⟩
    rw [mul_assoc]
    exact witt_subspace_mem_lem_166 (core_arithmetic_ne_zero_lem_34 _) (artin_galois_mem_lem_296 v e z hθ) _
  · refine Submodule.mem_sup_right ⟨?_, hN⟩
    rw [mul_comm (rho p K m ^ i), mul_assoc]
    refine witt_subspace_mem_lem_300 (core_arithmetic_ne_zero_lem_34 _) (matrix_linear_le_lem_1962 (matrix_linear_lt_lem_114 (artin_galois_mem_lem_862 (by simp [wittSubspaceDef_564]) (k - i))) ?_) _
    rw [Nat.cast_sub hik]
    linarith [not_lt.1 hθ]

omit [Fact p.Prime] in
theorem artin_galois_mem_lem_694 : artinGaloisDef_1574 K m v (X (submoduleDef_8 m)) = X (artinGaloisDef_1546 m) := rename_X _ _

theorem artin_galois_dvd_lem_4 {A : CoreArithmeticNs16 K (primeDef_54 3 (m + 1))} {s : ℝ} (hA : A ∈ IsSubmoduleAbsLePred14 p K m s) :
    X (artinGaloisDef_1546 m) ^ (p ^ m * ⌊s⌋₊) ∣ artinGaloisDef_1574 K m v A := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  rw [← artin_galois_mem_lem_694 v, ← map_pow]
  refine map_dvd _ (witt_subspace_dvd_of_mvpoly_poly_lem_2 fun a ha => ?_)
  have h1 : s ≤ (a (submoduleDef_8 m) : ℝ) / (p : ℝ) ^ m := hA ha
  have h2 : (⌊s⌋₊ : ℝ) ≤ (a (submoduleDef_8 m) : ℝ) / (p : ℝ) ^ m :=
    (Nat.cast_le.2 (Nat.floor_mono h1)).trans (Nat.floor_le (by positivity))
  rw [le_div_iff₀ (by positivity), mul_comm] at h2
  exact_mod_cast h2

end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs372
