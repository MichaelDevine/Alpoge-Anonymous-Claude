import Proofs.AbelianHeights.AbelianHeightsNs4AbelianHeightsEqPart2
import Proofs.CoreArithmetic.PolynomialRingsNs1366MatrixIff8
import Proofs.PolynomialRings.CoreArithmeticNs2522PolynomialRingsEqPart2
import Proofs.AbelianHeights.CoreArithmeticNs2522PolynomialRingsMvpoly
import Proofs.MatrixLinear.CoreArithmeticNs2522Submodule188
import Proofs.PolynomialRings.CoreArithmeticNs2522DerivEqMvpoly

namespace CoreArithmeticNs2522.AbelianHeightsNs4

open CoreArithmeticNs1168.K PolynomialRingsNs410 MvPolynomial

namespace PolynomialRingsNs516

variable {g k q : ℕ} {Γ : Subgroup (RingAut ℂ)} {X : PolynomialRingsNs1366 g k Γ} {ι : Type} {ψ : ι → V (Fin g) → ℂ}

theorem polynomial_rings_prop_lem_1656 {F : V (Fin g) → ℂ} (h : MatrixLinearNs1424 X.Ω X.lattice q F) :
    AbelianHeightsNs520 (2 * k) X.Ω q F := by
  refine ⟨h.1, fun l => ?_⟩
  let m : PolynomialRingsStruct384 (Fin g) := (fun i => l.1 i, fun i => l.2 i)
  have hm : m ∈ MatrixLinearNs2444 (Fin g) := ⟨fun i _ => ⟨l.1 i, by simp [m]⟩, fun i _ => ⟨l.2 i, by simp [m]⟩⟩
  have e : ((2 * k : ℕ) : ℝ) • polynomial_rings_ne_zero_of_matrix_abs_lem l = linear_recurrence_eq_of_computable_lem (2 • k • m) := by
    ext <;> simp [linear_recurrence_eq_of_computable_lem, polynomial_rings_ne_zero_of_matrix_abs_lem, m, mul_assoc]
  rw [e]
  exact h.2 _ (X.lattice.nsmul_mem (X.exponent m hm) 2)

theorem polynomial_rings_eq_of_mvpoly_poly_lem_532 (h : ∀ l, MatrixLinearNs1424 X.Ω X.lattice q (ψ l)) {Q : MvPolynomial ι ℂ} {n : ℕ}
    (hQ : Q.IsHomogeneous n) : MatrixLinearNs1424 X.Ω X.lattice (n * q) fun a => eval (ψ · a) Q := by
  refine ⟨(AbelianHeightsNs520.eval (w := fun _ => q) (x := fun a l => ψ l a) (fun l => polynomial_rings_prop_lem_1656 (h l))
    fun d hd => ?_).artin_galois_prop_lem_1672, fun l hl => funext fun a => ?_⟩
  · rw [← hQ hd]
    simp [Finsupp.weight_apply, Finsupp.sum, Finset.sum_mul]
  · have e : (ψ · a) = ex ((q : ℝ) * sym (linear_recurrence_eq_of_computable_lem l) a) • (ψ · (a + linear_recurrence_eq_of_computable_lem l)) :=
      funext fun b => (congrFun ((h b).2 l hl) a).symm
    rw [e, mvpoly_poly_eq_lem_864 hQ, mvpoly_poly_eq_lem_4, ← zpow_natCast, ← matrix_exists_lem_124]
    push_cast
    rw [mul_assoc]

theorem abs_eq_lem_510 {F : V (Fin g) → ℂ} (h : MatrixLinearNs1424 X.Ω X.lattice q F) :
    ∀ n : ℕ, MatrixLinearNs1424 X.Ω X.lattice ((n + 1) * q) (F ^ (n + 1))
  | 0 => by simpa using h
  | n + 1 => by
    have := (abs_eq_lem_510 h n).mul h
    rwa [← pow_succ, show (n + 1) * q + q = (n + 1 + 1) * q by ring] at this

theorem polynomial_rings_eq_zero_lem_116 {r : ℕ} {a : V (Fin g)} (core_arithmetic_eq_lem_17194 : X.IsAbelianHeightsEqZeroPred4 r a) (r₀ : r ≠ 0) {F : V (Fin g) → ℂ}
    (h : MatrixLinearNs1424 X.Ω X.lattice q F) (hq : q ∣ r) (z : ∀ j : ℕ, F (j • a) = 0) : F = 0 := by
  obtain ⟨t, ht⟩ := hq.trans (dvd_pow_self r two_ne_zero)
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (right_ne_zero_of_mul (ht ▸ pow_ne_zero 2 r₀) : t ≠ 0)
  have form := abs_eq_lem_510 h s
  rw [mul_comm, ← ht] at form
  funext x
  have := congrFun (core_arithmetic_eq_lem_17194 _ form fun j => by rw [Pi.pow_apply, z j, zero_pow (Nat.succ_ne_zero s)]) x
  simpa using this

theorem polynomial_rings_eq_lem_3136 {r N n : ℕ} {a : V (Fin g)} (hX : ∀ l, MatrixLinearNs1424 X.Ω X.lattice (N ^ 2) (matrixDef_834 N X.Ω l))
    (N₀ : N ≠ 0) (r₀ : r ≠ 0) (hr : ((n + 2) * N ^ 2).factorial ∣ r) (core_arithmetic_eq_lem_17194 : X.IsAbelianHeightsEqZeroPred4 r a) :
    WittSubspaceNs412 N n X.Ω (fun j : ℕ => j • (N : ℝ) • a) := by
  intro Q m hm hQ zero x
  rcases eq_or_ne m 0 with rfl | m₀
  · have e (z : MatrixLinearNs1568 (Fin g) N → ℂ) : eval z Q = eval 0 Q := by
      simpa using (mvpoly_poly_eq_lem_864 hQ 0 z).symm
    rw [e, ← e (core_arithmetic_nonempty_lem N X.Ω ((0 : ℕ) • (N : ℝ) • a))]
    exact zero 0
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have mvpolyPolyMvpolyDef_106 : m * N ^ 2 ∣ r := (Nat.dvd_factorial (by positivity) (by nlinarith)).trans hr
  have G := polynomial_rings_eq_zero_lem_116 core_arithmetic_eq_lem_17194 r₀ (polynomial_rings_eq_of_mvpoly_poly_lem_532 hX hQ) mvpolyPolyMvpolyDef_106 fun j => by
    have e : (matrixDef_834 N X.Ω · (j • a)) = core_arithmetic_nonempty_lem N X.Ω (j • (N : ℝ) • a) := by
      funext b
      simp only [matrixDef_834, smul_comm (N : ℝ) j a]
    simp only [e]
    exact zero j
  have e : (matrixDef_834 N X.Ω · ((N : ℝ)⁻¹ • x)) = core_arithmetic_nonempty_lem N X.Ω x := by
    funext b
    simp only [matrixDef_834, smul_inv_smul₀ N₁]
  simpa [e] using congrFun G ((N : ℝ)⁻¹ • x)

theorem polynomial_rings_prop_lem_1832 (un : MatrixLinearNs1326) (finrank_exists_lem_34 : AbelianHeightsNs248) {a : V (Fin g)} (fa : X.ConvexMeasureFixedNs a) (j : ℕ) :
    X.ConvexMeasureFixedNs (j • a) := by
  rcases eq_or_ne j 0 with rfl | j₀
  · intro τ
    simpa [matrix_linear_eq_zero_lem_852] using (un _ _ _ X τ).2.1 0 0 (by simp)
  · exact ((finrank_exists_lem_34 _ _ _ X a 0 fa).2 j (j • a) j₀ (by simp)).1

theorem polynomial_rings_prop_lem_2038 (un : MatrixLinearNs1326) (finrank_exists_lem_34 : AbelianHeightsNs248) {r N : ℕ} {a : V (Fin g)}
    (hX : ∀ l, MatrixLinearNs1424 X.Ω X.lattice (N ^ 2) (matrixDef_834 N X.Ω l)) (ne : ∀ x, ∃ b, matrixDef_834 N X.Ω b x ≠ 0)
    (N₀ : N ≠ 0) (hN : Even N) (r₀ : r ≠ 0) (hr : N ^ 2 + N ^ 2 ∣ r) (core_arithmetic_eq_lem_17194 : X.IsAbelianHeightsEqZeroPred4 r a) (σ : Γ) (fa : X.ConvexMeasureFixedNs a)
    (hσ : ∀ j < (16 * (N * k) ^ 2) ^ g, ∃ κ : ℂ,
      σ.1 ∘ (matrixDef_834 N X.Ω · (j • a)) = κ • (matrixDef_834 N X.Ω · (j • a))) :
    X.WittSubspacePointsNs4 σ (matrixDef_834 N X.Ω) := by
  have k₀ := X.ne_zero
  choose F' hF' c using fun b => PolynomialRingsNs1366.matrix_linear_exists_lem_1342 σ N₀ hN (hX b)
  have first (b b') : ∀ j < (16 * (N * k) ^ 2) ^ g,
      (F' b * matrixDef_834 N X.Ω b' - F' b' * matrixDef_834 N X.Ω b) (j • a) = 0 := by
    intro j hj
    obtain ⟨κ', hκ'⟩ := hσ j hj
    obtain ⟨κ, inf_place_fld_8, hκ⟩ := polynomial_rings_prop_lem_1832 un finrank_exists_lem_34 fa j σ N N₀ hN
    have e (b) : κ * F' b (j • a) = κ' * matrixDef_834 N X.Ω b (j • a) := by
      rw [← hκ _ _ (hX b) (hF' b) (c b)]
      simpa using congrFun hκ' b
    refine mul_left_cancel₀ inf_place_fld_8 ?_
    simp only [Pi.sub_apply, Pi.mul_apply, mul_zero, mul_sub, ← mul_assoc, e]
    ring
  have cross (x) (b b') : F' b x * matrixDef_834 N X.Ω b' x = F' b' x * matrixDef_834 N X.Ω b x := by
    have form : MatrixLinearNs1424 X.Ω X.lattice (N ^ 2 + N ^ 2) (F' b * matrixDef_834 N X.Ω b' - F' b' * matrixDef_834 N X.Ω b) :=
      (submoduleMatrixDef_4 X.Ω X.lattice _).sub_mem ((hF' b).mul (hX b')) ((hF' b').mul (hX b))
    have all := (polynomial_rings_prop_lem_1656 form).polynomial_rings_eq_zero_lem_510 X.absDef_314 (even_two_mul k) (by positivity)
      (by positivity) fun j hj => first b b' j (by
        rwa [show (N ^ 2 + N ^ 2 + (N ^ 2 + N ^ 2)) * (2 * k) ^ 2 = 16 * (N * k) ^ 2 by ring] at hj)
    exact sub_eq_zero.1 (congrFun (polynomial_rings_eq_zero_lem_116 core_arithmetic_eq_lem_17194 r₀ form hr all) x)
  obtain ⟨t, ht⟩ := AbelianHeightsNs520.complex_analytic_eq_of_mvpoly_poly_lem X.absDef_314 (by positivity) (fun b => polynomial_rings_prop_lem_1656 (hX b))
    (fun b => polynomial_rings_prop_lem_1656 (hF' b)) ne fun x _ b b' => cross x b b'
  refine ⟨t, fun t₀ => ?_, fun l => by simpa [ht] using c l⟩
  obtain ⟨b, hb⟩ := ne a
  obtain ⟨κ, -, hκ⟩ := fa σ N N₀ hN
  have := hκ _ _ (hX b) (hF' b) (c b)
  rw [ht, t₀, zero_smul, Pi.zero_apply, Pi.zero_apply, mul_zero, map_eq_zero_iff _ σ.1.injective] at this
  exact hb this

end PolynomialRingsNs516

open PolynomialRingsNs516 in
theorem polynomial_rings_eq_lem_7342 : MatrixLinearNs1326 → CoreArithmeticNs3852 → AbelianHeightsNs248 → PolynomialRingsNs516 := by
  intro un mvpoly_poly_le_of_submodule_lem finrank_exists_lem_34 g k Γ X r N n a N₀ hN r₀ hr core_arithmetic_eq_lem_17194
  have lv := mvpoly_poly_le_of_submodule_lem g k Γ X N N₀ hN
  have N₁ : 0 < N ^ 2 := by positivity
  refine ⟨polynomial_rings_eq_lem_3136 lv.1.form N₀ r₀ hr core_arithmetic_eq_lem_17194, fun σ fa hσ => polynomial_rings_prop_lem_2038 un finrank_exists_lem_34 lv.1.form lv.2.1 N₀ hN r₀ ?_ core_arithmetic_eq_lem_17194 σ fa hσ⟩
  exact (Nat.dvd_factorial (by omega) (by nlinarith)).trans hr

end CoreArithmeticNs2522.AbelianHeightsNs4
