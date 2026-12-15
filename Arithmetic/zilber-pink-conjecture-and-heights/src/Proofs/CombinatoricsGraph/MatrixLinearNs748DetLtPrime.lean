import Proofs.ArtinGalois.MatrixLinearNs748ExpNormEq

set_option autoImplicit false
set_option pp.maxSteps 22
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs748
open Matrix Complex NumberField OptimalSubvarieties.MatrixLinearNs1842
open MatrixLinearNs790 (artinGaloisDef_26 matrixNormSumDef artinGaloisDef_98 matrix_linear_exists_lem SchemesCurvesNs116 CoreArithmeticNs1748 zmodZmodDef)

theorem det_lt_of_prime_lem (f1 : MatrixLinearNs790.PolynomialRingsNs1186) : IsFinrankExistsPred132 := by
  intro ι _ _
  refine ⟨3 * (Fintype.card ι * Fintype.card ι + Fintype.card ι + 1), fun E J θ k _ w N T h hσ => ?_⟩
  classical
  haveI : NeZero (2 * N ^ 2) := ⟨by positivity⟩
  let G : (ι → ℤ) → (ι → ℤ) → ℂ := fun y b => MatrixLinearNs790.complexAnalyticDef_42 (artinGaloisDef_26 E (matrix_linear_exists_lem N y) (matrix_linear_exists_lem N b) / 2) * SchemesCurvesNs116 E (matrix_linear_exists_lem N (b + y)) θ w
  let F : (ι → ι → ZMod (2 * N ^ 2)) × (ι → ZMod (2 * N ^ 2)) → (ι → Fin N) → ℂ := fun p a =>
    G ((of fun i j => ((p.1 i j).cast : ℤ)) *ᵥ fun i => ((a i : ℕ) : ℤ)) fun i => (p.2 i).cast
  obtain ⟨k', h1, h2, h3, h4⟩ := f1 k _ (fun p : (ι → Fin N) × (ι → Fin N) => core_arithmetic_eq_lem_154 E θ N w p.1 / core_arithmetic_eq_lem_154 E θ N w p.2)
    (insert 0 (Finset.univ.image fun p q => F p q.1 / F p q.2)) fun σ hk => by
      obtain ⟨u, b, H, -⟩ := hσ σ hk
      obtain ⟨s, hs⟩ := H N
      rw [Int.cast_natCast, div_self (Nat.cast_ne_zero.2 h.ne'), one_smul, one_smul] at hs
      have e : ∀ a, σ (core_arithmetic_eq_lem_154 E θ N w a) = s / MatrixLinearNs790.complexAnalyticDef_42 (artinGaloisDef_26 E (artinGaloisDef_98 b) w / 2) * F (fun i j => u i j, zmodZmodDef N (N • b)) a := fun a => by
        have e1 := congrFun (core_arithmetic_eq_of_matrix_lem_796 (E := E) (matrix_linear_exists_lem N (N • b)) (matrix_linear_exists_lem N (u *ᵥ fun i => ((a i : ℕ) : ℤ))) θ) w
        have r1 : zmodZmodDef N (u *ᵥ fun i => ((a i : ℕ) : ℤ)) =
            zmodZmodDef N ((of fun i j => ((u i j : ZMod (2 * N ^ 2)).cast : ℤ)) *ᵥ fun i => ((a i : ℕ) : ℤ)) := funext fun i => by
          simp only [zmodZmodDef, mulVec, dotProduct, Int.cast_sum, Int.cast_mul, of_apply, ZMod.intCast_zmod_cast]
        have r2 : zmodZmodDef N (N • b) = zmodZmodDef N fun i => (zmodZmodDef N (N • b) i).cast := funext fun i => (ZMod.intCast_zmod_cast _).symm
        rw [← artin_galois_lt_lem_932, artin_galois_eq_lem_6888 h r1 r2, artin_galois_eq_lem_6438 T h (a := N • b + u *ᵥ fun i => ((a i : ℕ) : ℤ)) (a' := (fun i => (zmodZmodDef N (N • b) i).cast) +
          (of fun i j => ((u i j : ZMod (2 * N ^ 2)).cast : ℤ)) *ᵥ fun i => ((a i : ℕ) : ℤ)) (funext fun i =>
            (Int.cast_add _ _).trans ((congrArg₂ (· + ·) (congrFun r2 i) (congrFun r1 i)).trans (Int.cast_add _ _).symm)),
          artin_galois_eq_lem_4228 h] at e1
        rw [core_arithmetic_eq_lem_154, hs, div_mul_eq_mul_div, mul_div_assoc]
        exact congrArg _ (eq_div_of_mul_eq (tensor_liouville_ne_zero_lem_10 _) ((mul_comm _ _).trans e1))
      simp only [map_div₀, e]
      by_cases h0 : s / MatrixLinearNs790.complexAnalyticDef_42 (artinGaloisDef_26 E (artinGaloisDef_98 b) w / 2) = 0
      · exact Finset.mem_insert.2 (.inl (funext fun q => by simp [h0]))
      · exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨_, Finset.mem_univ _, funext fun q => (mul_div_mul_left _ _ h0).symm⟩)
  refine ⟨k', h1, h2, h3.trans (Nat.mul_le_mul_left _ ((Finset.card_insert_le _ _).trans
    ((Nat.succ_le_succ Finset.card_image_le).trans ?_))), fun i j => h4 (i, j)⟩
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fun, ZMod.card, ← pow_mul, ← pow_add]
  rw [pow_mul, pow_succ ((N + 2) ^ 3)]
  have h5 : 2 * N ^ 2 ≤ (N + 2) ^ 3 := by nlinarith [Nat.zero_le (N ^ 3)]
  have core_arithmetic_eq_lem_23628 := Nat.pow_le_pow_left h5 (Fintype.card ι * Fintype.card ι + Fintype.card ι)
  have h7 : 0 < ((N + 2) ^ 3) ^ (Fintype.card ι * Fintype.card ι + Fintype.card ι) := by positivity
  have h_dvd_hyp_98 : 2 ≤ (N + 2) ^ 3 := by nlinarith [Nat.zero_le (N ^ 3), Nat.zero_le (N ^ 2)]
  exact (Nat.add_le_add core_arithmetic_eq_lem_23628 h7).trans ((mul_two _).ge.trans (Nat.mul_le_mul_left _ h_dvd_hyp_98))

end OptimalSubvarieties.MatrixLinearNs748
