module
public import Proofs.WittSubspace.WittSubspaceNs372RingMatrixLinearExpansionPart2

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
  have h4 : wittSubspaceDef_1006 (m + 1) 4 = m + 1 := by simp [wittSubspaceDef_1006]
  rw [val_iff_lem_160, show (artinGaloisDef_1546 m).1 = (4, 0) from rfl, h4]
  push_cast
  field_simp
  ring

theorem artin_galois_ne_zero_lem_288 : val_iff_lem_160 p (wittSubspaceDef_448 (m + 1)) = 1 := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [val_iff_lem_160, show (wittSubspaceDef_448 (m + 1)).1 = (6, 0) from rfl, show wittSubspaceDef_1006 (m + 1) 6 = 1 by simp [wittSubspaceDef_1006]]
  simp [hp]

theorem artin_galois_mem_lem_352 {ω : Fin 7 → ℝ} (h4 : ω 4 = 1) (core_arithmetic_eq_lem_23628 : ω 6 = 1) : rho p K m ∈ submoduleAbsDef_16 p _ K ω 1 := by
  have hu := supp_mem_lem_30 (p := p) (K := K) (ω := ω) (artinGaloisDef_1546 m) (p ^ m)
  have ho := supp_mem_lem_30 (p := p) (K := K) (ω := ω) (wittSubspaceDef_448 (m + 1)) 1
  rw [show (artinGaloisDef_1546 m).1.1 = 4 from rfl, h4, one_mul, artin_galois_ne_zero_lem_524] at hu
  rw [show (wittSubspaceDef_448 (m + 1)).1.1 = 6 from rfl, core_arithmetic_eq_lem_23628, artin_galois_ne_zero_lem_288, pow_one] at ho
  norm_num at ho
  exact sub_mem hu ho

theorem artin_galois_mem_lem_862 {ω : Fin 7 → ℝ} (core_arithmetic_eq_lem_23628 : ω 6 = 1) (k : ℕ) :
    (X (wittSubspaceDef_448 (m + 1)) ^ k : CoreArithmeticNs16 K (wittSubspaceDef_1006 (m + 1))) ∈ submoduleAbsDef_16 p _ K ω k := by
  have h := supp_mem_lem_30 (p := p) (K := K) (ω := ω) (wittSubspaceDef_448 (m + 1)) k
  rwa [show (wittSubspaceDef_448 (m + 1)).1.1 = 6 from rfl, core_arithmetic_eq_lem_23628, artin_galois_ne_zero_lem_288, mul_one, mul_one] at h

theorem artin_galois_eq_lem_1462 {ι : Type} {dep : ι → ℕ} (y : ι → ℤ) (w : ConvexMeasureNs106 dep) (h : w.1.2 = 0) :
    mvpoly_poly_eq_lem_4 dep K (wittDef_82 p K y) (X w) = C (y w.1.1 : K) + X w := by
  have hd : 0 < dep w.1.1 := h ▸ w.2
  have hw : w = ⟨(w.1.1, 0), hd⟩ := Subtype.ext (Prod.ext rfl h)
  rw [mvpoly_poly_eq_lem_4, ev, aeval_X, Pi.add_apply, h, WittVector.add_coeff_zero, ArtinGaloisNs1088.map, WittVector.map_coeff, wittDef_82,
    ← WittVector.constantCoeff_apply, map_intCast, threeSiteGhzOrWittVar, WittVector.coeff_mk]
  simp only [hd, ↓reduceDIte, ← hw]

theorem artin_galois_eq_lem_2068 [CharP K p] (z : Fin 3 → ℤ) : mvpoly_poly_eq_lem_4 _ K (wittDef_82 p K (sig v e z)) (rho p K m) = rho p K m := by
  have hc : ((z 1 : K)) ^ p ^ m = z 1 := by
    rw [← iterateFrobenius_def (p := p), map_intCast]
  have witt_subspace_eq_lem_3180 : sig v e z (artinGaloisDef_1546 m).1.1 = z 1 := rfl
  have core_arithmetic_eq_lem_5898 : sig v e z (wittSubspaceDef_448 (m + 1)).1.1 = z 1 := rfl
  rw [rho, map_sub, map_pow, artin_galois_eq_lem_1462 _ _ rfl, artin_galois_eq_lem_1462 _ _ rfl, add_pow_char_pow, witt_subspace_eq_lem_3180, core_arithmetic_eq_lem_5898,
    ← map_pow, hc]
  ring

theorem artin_galois_mem_lem_296 [CharP K p] (z : Fin 3 → ℤ) {θ : ℝ} {i : ℕ} (hi : θ < i) :
    rho p K m ^ i ∈ submoduleDef_36 _ K (wittDef_82 p K (sig v e z)) (wittSubspaceDef_564 mvpoly_poly_eq_lem) θ := by
  have h : rho p K m ∈ submoduleAbsDef_16 p _ K (wittSubspaceDef_564 mvpoly_poly_eq_lem) 1 := artin_galois_mem_lem_352 (by simp [wittSubspaceDef_564, mvpoly_poly_eq_lem]) (by simp [wittSubspaceDef_564, mvpoly_poly_eq_lem])
  rw [submoduleDef_36, Submodule.mem_comap, AlgHom.toLinearMap_apply, map_pow, artin_galois_eq_lem_2068]
  exact matrix_linear_le_lem_1962 (matrix_linear_lt_lem_114 (supp_abs_exists_lem_4 h i)) (by simpa using hi)

theorem split [CharP K p] {g θ N : ℝ} {k : ℕ} (hk : g + θ < k) {B : CoreArithmeticNs16 K (wittSubspaceDef_1006 (m + 1))}
    (hB : X (artinGaloisDef_1546 m) ^ (p ^ m * k) * B ∈ submoduleDef_258 p _ K N) :
    X (artinGaloisDef_1546 m) ^ (p ^ m * k) * B ∈ ((⨅ z : Fin 3 → ℤ, submoduleDef_36 _ K (wittDef_82 p K (sig v e z)) (wittSubspaceDef_564 mvpoly_poly_eq_lem) θ) ⊓ submoduleDef_258 p _ K N) ⊔
      (IsSubmoduleAbsLtPred6 p _ K (wittSubspaceDef_564 {6}) g ⊓ submoduleDef_258 p _ K N) := by
  have h1 : (1 : Fin 7 → ℝ) 4 = 1 := rfl
  have hB' : B ∈ submoduleDef_258 p _ K (N - k) := by
    have h := witt_subspace_mem_lem_204 hB
    have hu := artin_galois_ne_zero_lem_524 (p := p) (m := m)
    convert h using 2
    rw [show (artinGaloisDef_1546 m).1.1 = 4 from rfl, h1]
    push_cast at hu ⊢
    linear_combination (k : ℝ) * hu
  have hX : X (artinGaloisDef_1546 m) ^ (p ^ m) = rho p K m + X (wittSubspaceDef_448 (m + 1)) := by rw [rho, sub_add_cancel]
  rw [pow_mul, hX, add_pow, Finset.sum_mul]
  refine Submodule.sum_mem _ fun i hi => ?_
  have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [show rho p K m ^ i * X (wittSubspaceDef_448 (m + 1)) ^ (k - i) * (k.choose i : CoreArithmeticNs16 K (wittSubspaceDef_1006 (m + 1))) * B =
    k.choose i • (rho p K m ^ i * X (wittSubspaceDef_448 (m + 1)) ^ (k - i) * B) by rw [nsmul_eq_mul]; ring]
  refine nsmul_mem ?_ _
  have hT : rho p K m ^ i * X (wittSubspaceDef_448 (m + 1)) ^ (k - i) * B ∈ submoduleDef_258 p _ K N := by
    have h := witt_subspace_mem_lem_596 (matrix_linear_mem_lem_370 (witt_subspace_mem_lem_150 (supp_abs_exists_lem_4 (artin_galois_mem_lem_352 (ω := 1) h1 rfl) i)
      (artin_galois_mem_lem_862 (p := p) (K := K) (m := m) rfl (k - i)))) hB'
    convert h using 2
    rw [Nat.cast_sub hik]
    ring
  rcases lt_or_ge θ i with hθ | hθ
  · refine Submodule.mem_sup_left ⟨Submodule.mem_iInf _ |>.2 fun z => ?_, hT⟩
    rw [mul_assoc]
    exact witt_subspace_mem_lem_166 (core_arithmetic_ne_zero_lem_34 mvpoly_poly_eq_lem) (artin_galois_mem_lem_296 v e z hθ) _
  · refine Submodule.mem_sup_right ⟨?_, hT⟩
    have hg : g < ((k - i : ℕ) : ℝ) := by
      rw [Nat.cast_sub hik]
      linarith
    have h := witt_subspace_mem_lem_300 (core_arithmetic_ne_zero_lem_34 {6})
      (matrix_linear_le_lem_1962 (matrix_linear_lt_lem_114 (artin_galois_mem_lem_862 (p := p) (K := K) (m := m) (by simp [wittSubspaceDef_564]) (k - i))) hg)
      (rho p K m ^ i * B)
    rwa [show X (wittSubspaceDef_448 (m + 1)) ^ (k - i) * (rho p K m ^ i * B) =
      rho p K m ^ i * X (wittSubspaceDef_448 (m + 1)) ^ (k - i) * B by ring] at h

omit [Fact p.Prime] in
theorem artin_galois_mem_lem_694 : artinGaloisDef_1574 K m v (X (submoduleDef_8 m)) = X (artinGaloisDef_1546 m) := by
  rw [artinGaloisDef_1574, rename_X]
  rfl

theorem artin_galois_dvd_lem_4 {A : CoreArithmeticNs16 K (primeDef_54 3 (m + 1))} {s : ℝ} (hA : A ∈ IsSubmoduleAbsLePred14 p K m s) :
    X (artinGaloisDef_1546 m) ^ (p ^ m * ⌊s⌋₊) ∣ artinGaloisDef_1574 K m v A := by
  have hp : (0 : ℝ) < (p : ℝ) ^ m := by have := (Fact.out : p.Prime).pos; positivity
  have hA' : X (submoduleDef_8 m) ^ (p ^ m * ⌊s⌋₊) ∣ A := by
    refine witt_subspace_dvd_of_mvpoly_poly_lem_2 fun a ha => ?_
    have h1 : s * (p : ℝ) ^ m ≤ a (submoduleDef_8 m) := (le_div_iff₀ hp).1 (hA ha)
    have h2 : ((p ^ m * ⌊s⌋₊ : ℕ) : ℝ) ≤ a (submoduleDef_8 m) := by
      rcases le_or_gt 0 s with hs | hs
      · push_cast
        nlinarith [Nat.floor_le hs]
      · simp [Nat.floor_of_nonpos hs.le]
    exact_mod_cast h2
  simpa [artin_galois_mem_lem_694] using map_dvd (artinGaloisDef_1574 K m v) hA'

end PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.WittSubspaceNs372
