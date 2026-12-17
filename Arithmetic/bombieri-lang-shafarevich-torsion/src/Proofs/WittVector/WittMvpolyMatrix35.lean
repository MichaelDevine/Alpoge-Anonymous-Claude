import Proofs.WittVector.WittMvpolyPrime6

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs781.aux_sym_9507
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_349 aux_sym_5167.aux_sym_10058

namespace AuxNs5554

theorem witt_prod_lem (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m q : ℕ) (g₀ : WittVector p K)
    (θ : Fin q → WittVector p K) (v : Fin q) :
    wittMvpolyRingHomDef_2 p K r m (C g₀ * ∏ u, (X 1 - C (θ u) * X 0)) =
      (aux_sym_3790 p (auxDef_994 r m) K AuxNs4792.aux_decl_84 - WittVector.map C (θ v) * aux_sym_3790 p (auxDef_994 r m) K AuxNs4792.aux_sym_1845) *
        wittFinsetProdDef p K r m g₀ θ v := by
  simp only [wittMvpolyRingHomDef_2, wittFinsetProdDef, eval₂_mul, eval₂_C, eval₂_prod, eval₂_sub, eval₂_X, auxDef_6697,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v)]
  ring

end AuxNs5554

theorem aux_lem_4869 : AuxNs5554 := by
  intro p _ K _ r m q g₀ θ v w h
  rw [AuxNs5554.witt_prod_lem, mul_assoc, map_add, map_mul _ (_ - _), h, ← map_mul, ← map_add]
  generalize (WittVector.teichmuller p ((wittFinsetProdDef p K r m g₀ θ v).coeff 0 ^ (m + 1)) :
    WittVector p (AuxStruct4 K (auxDef_994 r m))) = t
  generalize aux_sym_3790 p (auxDef_994 r m) K AuxNs4792.aux_decl_84 = b
  generalize aux_sym_3790 p (auxDef_994 r m) K AuxNs4792.aux_sym_1845 = a
  generalize WittVector.map C (θ v) = s
  exact congrArg _ (by ring)

end aux_sym_5167.aux_sym_10058.AuxNs781.aux_sym_9507
