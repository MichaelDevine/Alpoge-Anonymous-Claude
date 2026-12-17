module
public import Proofs.MvPolynomial.MvpolySubmoduleIdeal30

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs191
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

private theorem coeff_eq_of_prime_lem_9 (p : ℕ) [Fact p.Prime] {ι : Type} (n : ℕ) (hn : 1 ≤ n) (z : ι → ℤ) (l : ι) :
    ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n) (wittDef_21 p (aux_sym_1256.aux_sym_7932 p) z)
      ((aux_sym_3790 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p) l).coeff 0) = (z l : aux_sym_1256.aux_sym_7932 p) := by
  have hu : (aux_sym_3790 p (fun _ : ι => n) (aux_sym_1256.aux_sym_7932 p) l).coeff 0 =
      X (⟨(l, 0), hn⟩ : aux_sym_384 (fun _ : ι => n)) := by
    simp only [aux_sym_3790, WittVector.coeff_mk, dif_pos (show 0 < n from hn)]
    rfl
  rw [hu]
  exact (aeval_X _ _).trans (map_intCast (WittVector.constantCoeff (p := p) (R := aux_sym_1256.aux_sym_7932 p)) (z l))

theorem aux_lem_24579 : mvpolyPrimeDef_18 := by
  intro p _ n r H F x y hn hxy
  haveI : CharP (aux_sym_1256.aux_sym_7932 p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (aux_sym_1256.aux_sym_7932 p)).injective p
  rw [map_pow, map_mul, aux_sym_2528, aeval_X, aeval_X, map_mul, map_pow, map_pow,
    coeff_eq_of_prime_lem_9 p n hn, coeff_eq_of_prime_lem_9 p n hn, ← mul_pow]
  refine pow_ne_zero _ (pow_ne_zero _ ?_)
  have hx : (mvpolyDef_198 r F x y (Sum.inl 0) : aux_sym_1256.aux_sym_7932 p) * (mvpolyDef_198 r F x y (Sum.inl 1) : aux_sym_1256.aux_sym_7932 p) =
      ((x * y : ℤ) : aux_sym_1256.aux_sym_7932 p) := by
    simp [mvpolyDef_198]
  rw [hx]
  intro h0
  exact hxy ((CharP.intCast_eq_zero_iff (aux_sym_1256.aux_sym_7932 p) p (x * y)).1 h0)

end aux_sym_5167.AuxNs191
