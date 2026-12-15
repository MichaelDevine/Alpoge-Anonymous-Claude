import Proofs.CombinatoricsGraph.PolynomialRingsNs6MatrixLinearNs98
import Proofs.ArtinGalois.MatrixLinearNs70MatrixLinearNs98
import Proofs.WittSubspace.PolynomialRingsNsPrimeNormIntegralEq
set_option autoImplicit false

namespace AbelianHeightsNs384.PolynomialRingsNs6
open MatrixLinearNs2160.PolynomialRingsNs6 MvPolynomial Filter ArtinGaloisNs3042 PolynomialRingsNs
variable {ι K : Type} [Fintype ι] [Field K] [NumberField K]
theorem witt_subspace_le_lem_482 {ι' : Type} [Fintype ι'] (x : ι → ArtinGaloisStruct462) (y : ι' → ArtinGaloisStruct462) : affineHeight (fun p : ι × ι' => x p.1 * y p.2) ≤ affineHeight x + affineHeight y := by
  by_cases h : x = 0 ∨ y = 0
  · rw [show (fun p : ι × ι' => x p.1 * y p.2) = fun _ => 0 from funext fun p => by rcases h with rfl | rfl <;> simp, log_height_abs_eq_zero_lem_2]
    exact add_nonneg (witt_subspace_le_lem_930 _) (witt_subspace_le_lem_930 _)
  · exact (witt_subspace_eq_lem_3026 (not_or.1 h).1 (not_or.1 h).2).le
theorem abs_sum_le_lem_146 (d : ℕ) (v : Fin d → ι → ArtinGaloisStruct462) : affineHeight (sum_iff_lem_44 v) ≤ ∑ s, affineHeight (v s) := by
  induction d with
  | zero => exact ((congrArg affineHeight (funext fun J => Fin.prod_univ_zero _)).trans (log_height_abs_eq_zero_lem_2 1)).trans_le (Fin.sum_univ_zero _).ge
  | succ d ih =>
    rw [show sum_iff_lem_44 v = (fun p : ι × (Fin d → ι) => v 0 p.1 * sum_iff_lem_44 (fun s => v s.succ) p.2) ∘ fun J => (J 0, fun s => J s.succ) from
      funext fun J => Fin.prod_univ_succ _, Fin.sum_univ_succ]
    exact (MatrixLinearNs2160.MatrixLinearNs70.log_height_abs_exists_lem_2 _ _).trans ((witt_subspace_le_lem_482 _ _).trans (add_le_add le_rfl (ih _)))
theorem log_height_finrank_exists_lem_2 (e : K →ₐ[ℚ] ArtinGaloisStruct462) (x : ι → K) : affineHeight (fun j => e (x j)) = Height.logHeight x / Module.finrank ℚ K := by
  obtain ⟨K', ε, h⟩ : ∃ (K' : WittSubspaceNs70) (ε : K ≃ₐ[ℚ] K'.F), ∀ a, e a = ε a := ⟨⟨e.fieldRange,
    (AlgEquiv.ofInjectiveField e).toLinearEquiv.finiteDimensional⟩, AlgEquiv.ofInjectiveField e, fun _ => rfl⟩
  letI := ε.toRingEquiv.toRingHom.toAlgebra
  have q : Height.logHeight (fun j => ε (x j)) = _ := log_height_finrank_eq_lem_46 (L := K'.F) x
  have : 0 < Module.finrank K K'.F := Nat.pos_of_ne_zero fun z => (Module.finrank_pos (R := ℚ) (M := K'.F)).ne' (by
    rw [← Module.finrank_mul_finrank ℚ K K'.F, z, mul_zero])
  rw [funext fun j => h (x j), matrix_linear_exists_lem_724 K' fun j => ε (x j), q, ← Module.finrank_mul_finrank ℚ K K'.F, Nat.cast_mul, mul_comm,
    mul_div_mul_right _ _ (Nat.cast_ne_zero.2 this.ne')]
theorem matrix_linear_eq_of_ideal_lem {N e : ℕ} (e2 : 2 ≤ e) (f : PolynomialRingsNs2312.PolynomialRingsNs582 K N e) (x : Fin (N + 1) → K) :
    ∃ C, ∀ n, Height.logHeight (f.arithmeticAction^[n] x) ≤ f.abelianHeightsDef_12 x * e ^ n + C := by
  obtain ⟨C, h⟩ := PolynomialRingsNs.log_height_abs_le_of_mvpoly_poly_lem f.F e f.hom f.matrix_linear_eq_zero_lem_812
  have C0 := (abs_nonneg _).trans (h 0)
  have e1 : (2 : ℝ) ≤ e := by exact_mod_cast e2
  have p : ∀ n, (0 : ℝ) < e ^ n := fun n => by positivity
  obtain ⟨H, hH⟩ : ∃ H : ℕ → ℝ, H = fun n => Height.logHeight (f.arithmeticAction^[n] x) := ⟨_, rfl⟩
  replace h : ∀ n, -C ≤ H (n + 1) - e * H n ∧ H (n + 1) - e * H n ≤ C := fun n => by
    simp only [hH, Function.iterate_succ_apply']; exact abs_le.1 (h _)
  have m : Monotone fun n => (H n - C) / e ^ n := monotone_nat_of_le_succ fun n => by
    rw [pow_succ', ← div_div]
    exact div_le_div_of_nonneg_right ((le_div_iff₀ (by linarith)).2
      (by linarith [(h n).1, mul_le_mul_of_nonneg_right e1 C0])) (p n).le
  have a : Antitone fun n => (H n + C) / e ^ n := antitone_nat_of_succ_le fun n => by
    rw [pow_succ', ← div_div]
    exact div_le_div_of_nonneg_right ((div_le_iff₀ (by linarith)).2
      (by linarith [(h n).2, mul_le_mul_of_nonneg_right e1 C0])) (p n).le
  have b : BddAbove (Set.range fun n => (H n - C) / e ^ n) := ⟨_, Set.forall_mem_range.2 fun n =>
    (div_le_div_of_nonneg_right (by linarith) (p n).le).trans (a n.zero_le)⟩
  have t := (tendsto_atTop_ciSup m b).add ((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two.trans_le e1)).const_div_atTop C)
  simp only [← add_div, sub_add_cancel, add_zero] at t
  have := fun n => (div_le_iff₀ (p n)).1 ((le_ciSup b n).trans_eq t.limUnder_eq.symm)
  subst hH
  exact ⟨C, fun n => sub_le_iff_le_add.1 (this n)⟩
end AbelianHeightsNs384.PolynomialRingsNs6
