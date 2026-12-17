import Proofs.MvPolynomial.MvpolyPolyMatrix47
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_10004.AuxNs3998.U
open MvPolynomial Matrix
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open AuxNs (aux_sym_7787 aux_sym_7951 AuxNs781)
open aux_sym_10004.AuxNs6173 (AuxStruct101 AuxNs2883 aux_sym_7939)
open scoped Classical
open AuxNs (aux_sym_377 aux_sym_9762)
def aux_sym_8430 (m : ℕ → ℕ) : Subfield (Germ auxDef_11078 Φ) where
  carrier := {u | ∀ c, ∀ᶠ n in auxDef_11078, c * aux_sym_377 aux_sym_7787 (aux_sym_5381 u n) ≤ m n}
  mul_mem' {a b} h h' c := by
    filter_upwards [h (2 * c), h' (2 * c), eventually_eq_lem_26 a b] with n x y z
    rw [z]; nlinarith [Nat.mul_le_mul_left c (aux_lem_20898 (aux_sym_5381 a n) (aux_sym_5381 b n))]
  add_mem' {a b} h h' c := by
    filter_upwards [h (2 * c), h' (2 * c), eventually_eq_lem_37 a b] with n x y z
    rw [z]; nlinarith [Nat.mul_le_mul_left c (aux_lem_25787 (aux_sym_5381 a n) (aux_sym_5381 b n))]
  one_mem' c := (eventually_eq_lem_14 (K := Φ)).mono fun n z => by rw [z, aux_eq_zero_lem_847]; exact Nat.zero_le _
  zero_mem' c := aux_eq_zero_lem_498.mono fun n z => by rw [z, ← map_zero (algebraMap aux_sym_7787 Φ), alg_hom_eq_zero_lem_25]; simp
  neg_mem' {a} h c := by
    filter_upwards [h c, eventually_eq_lem a] with n x z
    have := aux_lem_20898 (algebraMap aux_sym_7787 Φ (-1)) (aux_sym_5381 a n)
    rw [alg_hom_eq_zero_lem_25, map_neg, map_one, neg_one_mul, zero_add] at this
    rw [z]; exact (Nat.mul_le_mul_left c this).trans x
  inv_mem' a h c := by filter_upwards [h c, eventually_eq_lem_44 a] with n x z using by rwa [z, aux_eq_lem_1496]
theorem eventually_iff_lem_11 {m : ℕ → ℕ} {u : ℕ → Φ} : aux_sym_7426 Φ u ∈ aux_sym_8430 m ↔ ∀ c, ∀ᶠ n in auxDef_11078, c * aux_sym_377 aux_sym_7787 (u n) ≤ m n :=
  show (∀ c, ∀ᶠ n in auxDef_11078, c * aux_sym_377 aux_sym_7787 (aux_sym_5381 (u : Germ auxDef_11078 Φ) n) ≤ m n) ↔ _ from
    forall_congr' fun _ => eventually_congr ((eventually_eq_lem_13 u).mono fun _ h => by rw [h])
theorem mem_of_sum_lem_9 {m : ℕ → ℕ} {N : ℕ} {w : Fin (N + 1) → Germ auxDef_11078 Φ} (h : ∀ i, w i ∈ aux_sym_8430 m) (l : w (Fin.last N) = 1) {u}
    (e : ∑ i, w i * u ^ (i : ℕ) = 0) : u ∈ aux_sym_8430 m := fun c => by
  have : aux_sym_7426 Φ (∑ i, aux_sym_5381 (w i) * aux_sym_5381 u ^ (i : ℕ)) = aux_sym_7426 Φ 0 := by
    simp only [map_sum, map_mul, map_pow, map_zero, show ∀ a, aux_sym_7426 Φ (aux_sym_5381 a) = a from aux_eq_lem_6385, e]
  filter_upwards [Germ.coe_eq.1 this, eventually_all.2 fun i => h i ((N + 1) * c), eventually_eq_lem_14 (K := Φ)] with n x y z
  rw [← l] at z
  have n0 : aux_sym_5381 (w (Fin.last N)) n ≠ 0 := z.trans_ne one_ne_zero
  have := (AuxNs.le_of_sum_lem_3 (k := aux_sym_7787) (fun i => aux_sym_5381 (w i) n) (fun q => n0 (congrFun q _)) _ (by simpa using x)).trans
    (AuxNs.sum_le_lem_119 _ n0)
  simp only [z, div_one] at this
  have s := Finset.sum_le_card_nsmul _ _ _ fun i (_ : i ∈ Finset.univ) => y i
  rw [← Finset.mul_sum, Finset.card_fin, smul_eq_mul, mul_assoc] at s
  exact (Nat.mul_le_mul_left c (by exact_mod_cast this)).trans (Nat.le_of_mul_le_mul_left s N.succ_pos)

end aux_sym_10004.AuxNs3998.U
