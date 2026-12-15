import Proofs.PolynomialRings.UCoeffAbsEq
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinGaloisNs2890.PolynomialRingsNs1370.U
open MvPolynomial Matrix
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open PolynomialRingsNs (ArtinGaloisStruct462 MatrixLinearNs2040 PolynomialRingsNs232)
open ArtinGaloisNs2890.ArtinGaloisNs2840 (ArtinGaloisNs846 ArtinGaloisNs1262 PolynomialRingsNs1702)
open scoped Classical
open PolynomialRingsNs (deg_ne_lem Place)
def ExpStruct28 (m : ℕ → ℕ) : Subfield (Germ convexMeasureDef_686 Φ) where
  carrier := {u | ∀ c, ∀ᶠ n in convexMeasureDef_686, c * deg_ne_lem ArtinGaloisStruct462 (IsMvpolyPolyCoeffEventuallyPred u n) ≤ m n}
  mul_mem' {a b} h h' c := by
    filter_upwards [h (2 * c), h' (2 * c), polynomial_rings_eventually_lem_20 a b] with n x y z
    rw [z]; nlinarith [Nat.mul_le_mul_left c (matrix_linear_eq_of_lin_indep_matrix_lem_8 (IsMvpolyPolyCoeffEventuallyPred a n) (IsMvpolyPolyCoeffEventuallyPred b n))]
  add_mem' {a b} h h' c := by
    filter_upwards [h (2 * c), h' (2 * c), polynomial_rings_eventually_lem_44 a b] with n x y z
    rw [z]; nlinarith [Nat.mul_le_mul_left c (witt_subspace_le_lem_1044 (IsMvpolyPolyCoeffEventuallyPred a n) (IsMvpolyPolyCoeffEventuallyPred b n))]
  one_mem' c := (polynomial_rings_eventually_lem_12 (K := Φ)).mono fun n z => by rw [z, polynomial_rings_eq_zero_lem_230]; exact Nat.zero_le _
  zero_mem' c := core_arithmetic_eq_zero_lem_248.mono fun n z => by rw [z, ← map_zero (algebraMap ArtinGaloisStruct462 Φ), polynomial_rings_eq_zero_lem_356]; simp
  neg_mem' {a} h c := by
    filter_upwards [h c, polynomial_rings_eventually_lem a] with n x z
    have := matrix_linear_eq_of_lin_indep_matrix_lem_8 (algebraMap ArtinGaloisStruct462 Φ (-1)) (IsMvpolyPolyCoeffEventuallyPred a n)
    rw [polynomial_rings_eq_zero_lem_356, map_neg, map_one, neg_one_mul, zero_add] at this
    rw [z]; exact (Nat.mul_le_mul_left c this).trans x
  inv_mem' a h c := by filter_upwards [h c, polynomial_rings_eventually_lem_62 a] with n x z using by rwa [z, polynomial_rings_eq_lem_598]
theorem sum_iff_lem_30 {m : ℕ → ℕ} {u : ℕ → Φ} : artinGaloisDef_1108 Φ u ∈ ExpStruct28 m ↔ ∀ c, ∀ᶠ n in convexMeasureDef_686, c * deg_ne_lem ArtinGaloisStruct462 (u n) ≤ m n :=
  show (∀ c, ∀ᶠ n in convexMeasureDef_686, c * deg_ne_lem ArtinGaloisStruct462 (IsMvpolyPolyCoeffEventuallyPred (u : Germ convexMeasureDef_686 Φ) n) ≤ m n) ↔ _ from
    forall_congr' fun _ => eventually_congr ((polynomial_rings_iff_lem_82 u).mono fun _ h => by rw [h])
theorem polynomial_rings_mem_of_sum_lem_2 {m : ℕ → ℕ} {N : ℕ} {w : Fin (N + 1) → Germ convexMeasureDef_686 Φ} (h : ∀ i, w i ∈ ExpStruct28 m) (l : w (Fin.last N) = 1) {u}
    (e : ∑ i, w i * u ^ (i : ℕ) = 0) : u ∈ ExpStruct28 m := fun c => by
  have : artinGaloisDef_1108 Φ (∑ i, IsMvpolyPolyCoeffEventuallyPred (w i) * IsMvpolyPolyCoeffEventuallyPred u ^ (i : ℕ)) = artinGaloisDef_1108 Φ 0 := by
    simp only [map_sum, map_mul, map_pow, map_zero, show ∀ a, artinGaloisDef_1108 Φ (IsMvpolyPolyCoeffEventuallyPred a) = a from polynomial_rings_eventually_lem_26, e]
  filter_upwards [Germ.coe_eq.1 this, eventually_all.2 fun i => h i ((N + 1) * c), polynomial_rings_eventually_lem_12 (K := Φ)] with n x y z
  rw [← l] at z
  have n0 : IsMvpolyPolyCoeffEventuallyPred (w (Fin.last N)) n ≠ 0 := z.trans_ne one_ne_zero
  have := (PolynomialRingsNs.artin_galois_le_of_sum_lem_2 (k := ArtinGaloisStruct462) (fun i => IsMvpolyPolyCoeffEventuallyPred (w i) n) (fun q => n0 (congrFun q _)) _ (by simpa using x)).trans
    (PolynomialRingsNs.sum_le_lem_412 _ n0)
  simp only [z, div_one] at this
  have s := Finset.sum_le_card_nsmul _ _ _ fun i (_ : i ∈ Finset.univ) => y i
  rw [← Finset.mul_sum, Finset.card_fin, smul_eq_mul, mul_assoc] at s
  exact (Nat.mul_le_mul_left c (by exact_mod_cast this)).trans (Nat.le_of_mul_le_mul_left s N.succ_pos)

end ArtinGaloisNs2890.PolynomialRingsNs1370.U
