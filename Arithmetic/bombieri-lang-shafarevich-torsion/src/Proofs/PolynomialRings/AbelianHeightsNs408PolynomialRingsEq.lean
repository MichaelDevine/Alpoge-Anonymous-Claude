import Proofs.PolynomialRings.UniformPoints2PolynomialRingsNs2010
import Proofs.AbelianHeights.AbelianHeightsNs408MatrixLinearEq

set_option autoImplicit false
namespace UniformPoints2.AbelianHeightsNs408
open MvPolynomial SmoothHypersurfaces.EffectiveForm

theorem polynomial_rings_eq_lem_38 (coreArithmeticDef_926 : SmoothHypersurfaces.EffectiveForm.IsComputableEqPred14) (wd : SmoothHypersurfaces.EffectiveForm.MvpolyPolyCardStruct76) (ch : SmoothHypersurfaces.EffectiveForm.IsLogHeightDiscrFinrankExistsPred8) (grw : UniformPoints2.IsPolynomialRingsEventuallyPred18) : UniformPoints2.IsComputableExistsPred186 := by
  obtain ⟨E₀, p0, k, core_arithmetic_ne_zero_lem_632, H⟩ := ch
  refine ⟨fun b => E₀ b + 3 ^ 2 ^ k b, ((coreArithmeticDef_926 _ _).2 p0.to_comp ((coreArithmeticDef_926 _ _).2 (Computable.const 3) ((coreArithmeticDef_926 _ _).2 (Computable.const 2) core_arithmetic_ne_zero_lem_632).2.2.1).2.2.1).1, ?_⟩
  rintro b m p c τ u f ⟨p1, pb, IsCoreArithmeticLtPred24, coreArithmeticDef_2492, fr, linear_recurrence_eq_lem_96, t0, v, core_arithmetic_eq_lem_15176, IsNormLePred22⟩
  have mvpoly_poly_eq_lem_1986 : 1 ≤ b := le_trans p1 pb
  obtain ⟨q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_1208⟩ : ∃ q : Bool ⊕ Fin p ⊕ Fin c × Fin p → ℚ, q (.inl true) = f ∧ q (.inl false) = 1 ∧ (∀ a, q (.inr (.inl a)) = τ a) ∧
      ∀ j i, q (.inr (.inr (j, i))) = u j i := ⟨Sum.elim (cond · f 1) (Sum.elim τ fun x => u x.1 x.2), rfl, rfl, fun _ => rfl, fun _ _ => rfl⟩
  obtain ⟨y, core_arithmetic_le_lem_1694, y2⟩ : ∃ y : (Bool ⊕ Fin p ⊕ Fin c × Fin p) × Bool → ℤ, (∀ t, y (t, true) = (q t).num) ∧ ∀ t, y (t, false) = (q t).den :=
    ⟨fun x => cond x.2 (q x.1).num (q x.1).den, fun _ => rfl, fun _ => rfl⟩
  have valDef_38 : ∀ x, Val b (fun x => (y x : ℚ)) (y x) := fun x => ⟨X x, (wd _ _ b).1 (matrixLinearDef_1608 x mvpoly_poly_eq_lem_1986).1 (matrixLinearDef_1608 x mvpoly_poly_eq_lem_1986).2, aeval_X _ x⟩
  have artin_galois_le_lem_2710 : ∀ t, IsArtinGaloisExistsPred460 b (fun x => (y x : ℚ)) (q t) := fun t => by
    refine ⟨_, ?_, valDef_38 (t, false), ?_⟩
    · rw [y2]
      exact Int.cast_ne_zero.2 (Int.natCast_ne_zero.2 (q t).den_nz)
    · rw [y2, Int.cast_natCast, Rat.den_mul_eq_num, ← core_arithmetic_le_lem_1694]
      exact valDef_38 _
  have linear_recurrence_eq_zero_of_submodule_matrix_lem_4 : IsArtinGaloisExistsPred86 (E₀ b) b (fun x => (y x : ℚ)) τ := by
    refine ⟨c, IsCoreArithmeticLtPred24, m, coreArithmeticDef_2492, u, v, fun _ => 1, f, fun P w => fr P (((wd _ P _).2.2 w).1 _ (Nat.le_add_right _ _)), linear_recurrence_eq_lem_96, witt_subspace_eq_lem_336 ▸ artin_galois_le_lem_2710 _,
      fun a => ⟨t0 a, matrix_linear_ne_zero_lem_334 a ▸ artin_galois_le_lem_2710 _⟩, fun j => ⟨one_ne_zero, (core_arithmetic_eq_lem_15176 j).1, core_arithmetic_exists_lem_182 ▸ artin_galois_le_lem_2710 _, fun i => ⟨core_arithmetic_exists_lem_1208 j i ▸ artin_galois_le_lem_2710 _, (core_arithmetic_eq_lem_15176 j).2 i⟩⟩,
      fun k => IsNormLePred22 fun j => .inl (k j), fun k => ?_⟩
    obtain ⟨N, n1, polynomial_rings_not_lem_24, Q, h1, h2⟩ := IsNormLePred22 k
    simp only [mul_one]
    refine ⟨N, n1, polynomial_rings_not_lem_24, Q, fun j => ?_, h2⟩
    obtain ⟨_, ⟨a, a1, rfl⟩, e⟩ := h1 j
    refine ((grw ℚ (Fin c) (fun j => matrix_linear_mem_of_mvpoly_poly_lem_134 (matrix_linear_eq_lem_128 (u j) (v j) ^ m / f) τ (u j) 1 (k j)) (Q j)).1 _ _
      (Function.Embedding.inl.trans Function.Embedding.inr) b b le_rfl rfl).1 ⟨_, ⟨fun w => a (Option.map
        (Function.Embedding.inl.trans Function.Embedding.inr : Fin c ↪ Unit ⊕ Fin c ⊕ Fin c) ∘ w), fun _ => a1 _, rfl⟩, Eq.trans ?_ e⟩
    refine matrix_linear_eq_zero_of_det_lem (Function.Embedding.inl.trans Function.Embedding.inr : Fin c ↪ Unit ⊕ Fin c ⊕ Fin c)
      (Sum.elim (fun _ => 0) (Sum.elim (fun j => matrix_linear_mem_of_mvpoly_poly_lem_134 (matrix_linear_eq_lem_128 (u j) (v j) ^ m / f) τ (u j) 1 (k j)) fun _ => 0)) ?_ a
    rintro (_ | i | _) n
    exacts [rfl, absurd ⟨i, rfl⟩ n, rfl]
  obtain ⟨P, d1, d2, z, n⟩ := rel τ ⟨0, p1⟩ (H b b p 1 _ ℚ _ τ le_rfl pb one_pos linear_recurrence_eq_zero_of_submodule_matrix_lem_4 (fun O _ i => intCast_mem O _) ⟨0, p1⟩)
    (Nat.le_add_left _ (E₀ b))
  exact n (fr P ((wd _ P _).1 d1 d2) z)

end UniformPoints2.AbelianHeightsNs408
