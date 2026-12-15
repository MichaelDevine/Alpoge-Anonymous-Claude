import Proofs.PolynomialRings.EMatrixLinearNs466
import Proofs.PolynomialRings.PolynomialRingsNs128ThreeSiteGhz

set_option autoImplicit false
namespace ProjectiveVarieties.E
theorem core_arithmetic_eq_lem_12734 : CoreArithmeticNs14 → PolynomialRingsStruct458 → IsMatrixExistsPred6 → IsDetExistsPred38 := by
  intro o e hj
  have c := fun {f g : ℕ → ℕ} => (e.val_fld_2690 f g).2
  have i : Computable fun σ : ℕ => σ := Computable.id
  have q := (c i i).2.1
  refine ⟨_, (c (c (c i (c i q).2.1).1 (c (c i i).2.2.2 (c q i).2.2.1).2.1).1 i).2.2.2, fun σ => ⟨Nat.factorial_pos _, fun s N n d a b k _ F l h ha hd =>
    PolynomialRingsNs128.matrix_linear_prop_of_matrix_lem o.toCoreArithmeticStruct302 o.val_fld_288 o.val_fld_2512 hj F (fun m p u z => h ?_) ha hd⟩⟩
  obtain ⟨t, ht⟩ := Nat.dvd_factorial p (u.trans (PolynomialRingsNs128.abelian_heights_le_lem_14 l hd))
  exact (congrArg Nat.cast ht).trans (by rw [Nat.cast_mul, z, zero_mul])
end ProjectiveVarieties.E
