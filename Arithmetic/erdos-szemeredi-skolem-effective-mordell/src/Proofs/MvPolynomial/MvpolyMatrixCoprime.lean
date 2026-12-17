import Proofs.NumberField.NumberFieldMvpolyMatrix29
import Proofs.Matrix.MatrixComplexFinset6
import Proofs.MvPolynomial.MvpolyRingHomCoprimeEq

namespace AuxNs4304

open AuxNs2092.K Matrix aux_sym_5167.aux_sym_6953 MvPolynomial

variable {g M n k : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}

private noncomputable def aux_sym_10313 (Ω : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (a : V (Fin g)) : ℂ :=
  ∑' l, ex (aux_sym_4232 a l ⬝ᵥ Ω *ᵥ aux_sym_4232 a l + 2 * (aux_sym_4232 a l ⬝ᵥ (z + aux_sym_822 a.2)))

private theorem eq_of_complex_lem_579 (z : Fin g → ℂ) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    matrixComplexDef_56 M Ω z l = aux_sym_10313 Ω z (aux_decl_185 M l) := by
  rw [matrixComplexDef_56, matrixComplexSumDef_10, aux_sym_10313, ← tsum_mul_left]
  refine tsum_congr fun v => ?_
  generalize aux_decl_185 M l = a
  have e : 2 * (aux_sym_4232 a v ⬝ᵥ aux_sym_822 a.2) = aux_sym_822 a.1 ⬝ᵥ aux_sym_822 a.2 + (fun i => 2 * (v i : ℂ) + a.1 i) ⬝ᵥ aux_sym_822 a.2 := by
    simp only [dotProduct, aux_sym_4232, aux_sym_822, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [aux_sym_5662, ite_true, one_mul, term, ← eq_of_complex_lem_376, dotProduct_add]
  congr 1
  linear_combination -e

private theorem eq_of_complex_lem_135 (z : Fin g → ℂ) (a : V (Fin g)) (m : (Fin g → ℤ) × (Fin g → ℤ)) :
    aux_sym_10313 Ω z (a + aux_sym_5846 m) = ex (2 * (aux_sym_822 a.1 ⬝ᵥ aux_sym_822 (aux_sym_5846 m).2)) * aux_sym_10313 Ω z a := by
  rw [aux_sym_10313, aux_sym_10313, ← tsum_mul_left]
  refine .trans ?_ ((Equiv.addRight m.1).tsum_eq _)
  refine tsum_congr fun v => ?_
  have e₁ : aux_sym_4232 (a + aux_sym_5846 m) v = aux_sym_4232 a (v + m.1) := funext fun i => by simp [aux_sym_4232, aux_sym_5846]; ring
  have e₂ : aux_sym_4232 a (v + m.1) ⬝ᵥ aux_sym_822 (aux_sym_5846 m).2 = aux_sym_822 a.1 ⬝ᵥ aux_sym_822 (aux_sym_5846 m).2 + ((v + m.1) ⬝ᵥ m.2 : ℤ) := by
    simp only [dotProduct, aux_sym_4232, aux_sym_822, aux_sym_5846, Int.cast_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  rw [e₁, Equiv.coe_addRight, ← mul_one (ex _ * _), ← aux_eq_lem_6007 ((v + m.1) ⬝ᵥ m.2), ← eq_of_complex_lem_376,
    ← eq_of_complex_lem_376, Prod.snd_add, aux_eq_lem_8917]
  simp only [dotProduct_add, e₂]
  congr 1
  ring

private theorem of_complex_lem_628 (h : Ω.IsSymm) (z : Fin g → ℂ) (a b : V (Fin g)) : aux_sym_10313 Ω (z + aux_sym_5201 Ω a) b =
    ex (-(aux_sym_822 a.1 ⬝ᵥ (Ω *ᵥ aux_sym_822 a.1 + 2 • (z + aux_sym_822 a.2)))) * ex (-(2 * (aux_sym_822 a.1 ⬝ᵥ aux_sym_822 b.2))) * aux_sym_10313 Ω z (b + a) := by
  rw [aux_sym_10313, aux_sym_10313, ← tsum_mul_left]
  refine tsum_congr fun v => ?_
  have e₁ : aux_sym_4232 (b + a) v = aux_sym_4232 b v + aux_sym_822 a.1 := funext fun i => by simp [aux_sym_4232, aux_sym_822]; ring
  rw [e₁, ← eq_of_complex_lem_376, ← eq_of_complex_lem_376, Prod.snd_add, aux_eq_lem_8917]
  simp only [aux_sym_5201, two_smul, mulVec_add, dotProduct_add, add_dotProduct, eq_of_complex_lem_972 h (aux_sym_822 a.1) (aux_sym_4232 b v)]
  congr 1
  ring

private theorem eq_of_complex_lem_256 (t : ℂ) (n : ℤ) : ex t ^ n = ex (n * t) := by
  rw [ex, ex, ← Complex.exp_int_mul, mul_left_comm]

private theorem aux_eq_lem_7707 (l m : (Fin g → ℤ) × (Fin g → ℤ)) : aux_decl_185 M (l + m) = aux_decl_185 M l + aux_decl_185 M m := by
  ext i <;> simp [aux_decl_185, aux_sym_5846, mul_add]

theorem eq_of_complex_lem_622 (hM : M ≠ 0) (z : Fin g → ℂ) (l m : (Fin g → ℤ) × (Fin g → ℤ)) :
    matrixComplexDef_56 M Ω z (l + (M : ℤ) • m) = ex (2 / M ^ 2) ^ (M * (l.1 ⬝ᵥ m.2)) * matrixComplexDef_56 M Ω z l := by
  have h : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM
  have h' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  have e : aux_decl_185 M (l + (M : ℤ) • m) = aux_decl_185 M l + aux_sym_5846 m := by
    ext i <;> simp [aux_decl_185, aux_sym_5846, mul_add, inv_mul_cancel_left₀ h]
  rw [eq_of_complex_lem_579, eq_of_complex_lem_579, e, eq_of_complex_lem_135, eq_of_complex_lem_256]
  congr 2
  simp only [dotProduct, aux_sym_822, aux_decl_185, aux_sym_5846, Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by field_simp

theorem eq_of_complex_lem_832 (hk : k ≠ 0) (z : Fin g → ℂ) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    matrixComplexDef_56 (M * k) Ω z ((k : ℤ) • l) = matrixComplexDef_56 M Ω z l := by
  have h : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk
  have e : aux_decl_185 (M * k) ((k : ℤ) • l) = aux_decl_185 M l := by
    ext i <;> simp [aux_decl_185, aux_sym_5846, mul_comm _ (M : ℝ)⁻¹, mul_assoc, inv_mul_cancel_left₀ h]
  rw [eq_of_complex_lem_579, eq_of_complex_lem_579, e]

theorem of_complex_lem_581 (h : aux_sym_4990 Ω) (z : Fin g → ℂ) (a l : (Fin g → ℤ) × (Fin g → ℤ)) :
    matrixComplexDef_56 M Ω (z + aux_sym_5201 Ω (aux_decl_185 M a)) l =
      ex (-(aux_sym_822 (aux_decl_185 M a).1 ⬝ᵥ (Ω *ᵥ aux_sym_822 (aux_decl_185 M a).1 + 2 • (z + aux_sym_822 (aux_decl_185 M a).2)))) *
        ex (2 / M ^ 2) ^ (-(a.1 ⬝ᵥ l.2)) * matrixComplexDef_56 M Ω z (l + a) := by
  rw [eq_of_complex_lem_579, eq_of_complex_lem_579, aux_eq_lem_7707, of_complex_lem_628 h.1, eq_of_complex_lem_256]
  congr 3
  simp only [dotProduct, aux_sym_822, aux_decl_185, aux_sym_5846, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul, neg_mul, neg_inj]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem eq_of_complex_lem_443 (h : aux_sym_4990 Ω) (z : Fin g → ℂ) : matrixComplexDef_127 M 1 Ω z = aux_sym_3667 M Ω z := by
  funext c
  have e : aux_decl_185 M (fun j => ((c.1 j : ℕ) : ℤ), fun j => ((1 * c.2 j : ℕ) : ℤ)) = aux_sym_283 c := by
    ext i <;> simp [aux_decl_185, aux_sym_5846, aux_sym_283, div_eq_inv_mul]
  rw [matrixComplexDef_127, matrixComplexDef_56, e]
  exact (congrFun (aux_eq_lem_3299 (P := (Ω, z)) h c) (.inl (.inl true))).symm

theorem aux_eq_lem_7477 (hM : M ≠ 0) {n' : ℕ} (h : n ≡ n' [MOD M ^ 2]) :
    matrixComplexDef_127 (g := g) M n = matrixComplexDef_127 M n' := by
  obtain ⟨t, ht⟩ := h.symm.dvd
  funext Ω z c
  have e : ((fun j => ((c.1 j : ℕ) : ℤ), fun j => ((n * c.2 j : ℕ) : ℤ)) : (Fin g → ℤ) × (Fin g → ℤ)) =
      (fun j => ((c.1 j : ℕ) : ℤ), fun j => ((n' * c.2 j : ℕ) : ℤ)) +
        (M : ℤ) • (0, (M : ℤ) • fun j => t * (c.2 j : ℕ)) := by
    ext i
    · simp
    · push_cast at ht
      simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_mul]
      linear_combination ((c.2 i : ℕ) : ℤ) * ht
  rw [matrixComplexDef_127, matrixComplexDef_127, e, eq_of_complex_lem_622 hM, dotProduct_smul, smul_eq_mul, ← mul_assoc, ← sq,
    _root_.zpow_mul, ← Nat.cast_pow (α := ℤ), (aux_lem_15304 hM).zpow_eq_one, _root_.one_zpow, one_mul]

private theorem eq_of_complex_lem_65 {ζ : ℂ} {N : ℕ} (hN : N ≠ 0) (hζ : IsPrimitiveRoot ζ N) (n : ℤ) :
    ζ ^ (n % N).toNat = ζ ^ n := by
  have h0 : (N : ℤ) ≠ 0 := Int.natCast_ne_zero.2 hN
  rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ h0)]
  conv_rhs => rw [← Int.emod_add_mul_ediv n N, zpow_add₀ (hζ.ne_zero hN),
    _root_.zpow_mul, hζ.zpow_eq_one, _root_.one_zpow, mul_one]

private def aux_decl_96 (hM : M ≠ 0) (k : ℕ) (c : aux_sym_10374 g M) : aux_sym_10374 g M :=
  (c.1, fun i => ⟨k * c.2 i % M, Nat.mod_lt _ (Nat.pos_of_ne_zero hM)⟩)

private theorem injective_of_coprime_lem_3 (hM : M ≠ 0) {k : ℕ} (hk : k.Coprime M) : Function.Injective (aux_decl_96 (g := g) hM k) := by
  intro c c' h
  refine Prod.ext (congrArg Prod.fst h :) (funext fun i => Fin.ext ?_)
  have h1 : k * c.2 i ≡ k * c'.2 i [MOD M] := congrArg Fin.val (congrFun (congrArg Prod.snd h) i)
  exact Nat.ModEq.eq_of_lt_of_lt (h1.cancel_left_of_coprime hk.symm) (c.2 i).2 (c'.2 i).2

private theorem aux_eq_lem_7115 (hM : M ≠ 0) (k : ℕ) (c : aux_sym_10374 g M) (i : Fin g) :
    (((aux_decl_96 hM k c).2 i : ℕ) : ℤ) = k * (c.2 i : ℕ) - M * (k * c.2 i / M : ℕ) := by
  rw [eq_sub_iff_add_eq]
  exact_mod_cast Nat.mod_add_div (k * c.2 i) M

private theorem aux_lem_25561 (hM : M ≠ 0) {k : ℕ} (hk : Odd k) {χ : aux_sym_6119 (Fin g) 2 → aux_sym_6119 (Fin g) M}
    (h : AuxNs1392 χ) : AuxNs1392 (aux_decl_96 hM k ∘ χ) := by
  intro q hq
  obtain ⟨c, l, hl⟩ := h q hq
  obtain ⟨n, rfl⟩ := aux_iff_lem_286.1 hq
  obtain ⟨j, rfl⟩ := hk
  refine ⟨c, (l.1, fun i => j * n.2 i + (2 * j + 1) * l.2 i - 2 * ((2 * j + 1) * (χ c).2 i / M : ℕ)),
    Prod.ext (congrArg Prod.fst hl :) (funext fun i => ?_)⟩
  have h1 := congrFun (congrArg Prod.snd hl) i
  have h2 := congrArg (Int.cast : ℤ → ℝ) (aux_eq_lem_7115 hM (2 * j + 1) (χ c) i)
  have h3 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM
  simp only [aux_sym_283, aux_decl_185, aux_sym_5846, Prod.snd_sub, Pi.sub_apply, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
    Function.comp] at h1 ⊢
  generalize (2 * j + 1) * (χ c).2 i / M = m at h2 ⊢
  push_cast at h1 h2 ⊢
  rw [h2, sub_div, mul_div_assoc, mul_div_cancel_left₀ _ h3]
  linear_combination (2 * j + 1) * h1

theorem aux_lem_25526 (hM : M ≠ 0) (h₄ : 4 ∣ M) (hn : n.Coprime M) :
    ∃ (σ : aux_sym_10374 g M ≃ aux_sym_10374 g M) (ε : aux_sym_10374 g M → ℂ), (∀ c, ε c ^ M = 1) ∧
      (∀ χ, AuxNs1392 χ → AuxNs1392 (σ ∘ χ)) ∧ (∀ c, finsetSumDef_41 M (ex (2 / M ^ 2) ^ n) c =
        MvPowerSeries.C (ε c) * finsetSumDef_41 M (ex (2 / M ^ 2)) (σ c)) ∧
      ∀ Ω z c, aux_sym_4990 Ω → matrixComplexDef_127 M n Ω z c = ε c * aux_sym_3667 M Ω z (σ c) := by
  have hN : M ^ 2 ≠ 0 := pow_ne_zero 2 hM
  have hζ := aux_lem_15304 hM
  have hη := hζ.pow_of_coprime n (hn.pow_right 2)
  have hodd : Odd n := Nat.coprime_two_right.1 (hn.coprime_dvd_right (dvd_trans ⟨2, rfl⟩ h₄))
  have h0 := hζ.ne_zero hN
  refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (injective_of_coprime_lem_3 hM hn)),
    fun c => ex (2 / M ^ 2) ^ (M * ∑ i, c.1 i * (n * c.2 i / M)), fun c => ?_,
    fun χ h => aux_lem_25561 hM hodd h, fun c => ?_, fun Ω z c h => ?_⟩
  · rw [← pow_mul, mul_right_comm, ← sq, pow_mul, hζ.pow_eq_one, one_pow]
  · ext d
    rw [MvPowerSeries.coeff_C_mul]
    simp only [MvPowerSeries.coeff_apply, finsetSumDef_41, Equiv.ofBijective_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v aux_sym_6589 => ?_
    choose w hw using (show ∀ i, (M : ℤ) ∣ v i - (c.1 i : ℕ) from (Finset.mem_filter.1 aux_sym_6589).2.1)
    generalize ex (2 / M ^ 2) = ζ at *
    rw [← Nat.cast_pow, eq_of_complex_lem_65 hN hη, eq_of_complex_lem_65 hN hζ, ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul,
      ← zpow_add₀ h0]
    have e : (n : ℤ) * ∑ i, v i * (c.2 i : ℕ) = (M * ∑ i, c.1 i * (n * c.2 i / M) : ℕ) +
        ∑ i, v i * ((aux_decl_96 hM n c).2 i : ℕ) + (M ^ 2 : ℕ) * ∑ i, w i * (n * c.2 i / M : ℕ) := by
      simp only [aux_eq_lem_7115, Nat.cast_mul, Nat.cast_sum, Nat.cast_pow, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by linear_combination (M * (n * c.2 i / M : ℕ)) * hw i
    rw [e, zpow_add₀ h0, _root_.zpow_mul, hζ.zpow_eq_one, _root_.one_zpow, mul_one]
  · have e : ((fun j => ((c.1 j : ℕ) : ℤ), fun j => ((n * c.2 j : ℕ) : ℤ)) : (Fin g → ℤ) × (Fin g → ℤ)) =
        (fun j => (((aux_decl_96 hM n c).1 j : ℕ) : ℤ), fun j => ((1 * (aux_decl_96 hM n c).2 j : ℕ) : ℤ)) +
          (M : ℤ) • (0, fun j => ((n * c.2 j / M : ℕ) : ℤ)) := by
      ext i
      · simp [aux_decl_96]
      · simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, aux_eq_lem_7115,
          Nat.cast_mul, sub_add_cancel]
    rw [← eq_of_complex_lem_443 h, matrixComplexDef_127, matrixComplexDef_127, e, eq_of_complex_lem_622 hM]
    refine congrArg₂ _ (.trans ?_ (zpow_natCast _ _)) rfl
    simp only [Nat.cast_mul, Nat.cast_sum]
    rfl

end AuxNs4304
