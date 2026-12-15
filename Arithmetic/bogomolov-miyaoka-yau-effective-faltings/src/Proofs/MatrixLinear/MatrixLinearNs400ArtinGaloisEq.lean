import Proofs.ArtinGalois.PairBirational
import Proofs.MatrixLinear.CoreArithmeticNs3662MatrixLinearLe
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

namespace Arithmetic2.CoreArithmeticNs3662.Pair.MatrixLinearNs400

variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F'] [MatrixLinearNs232 k F]
  [MatrixLinearNs232 k F']

theorem artin_galois_eq_zero_lem_6 (hL : LinearRecurrenceNs64) (P : Place k F) : P.val (0 : F) = 0 := by
  have h := P.val_iff_lem_102 hL.val_eq_lem_308 hL.artinGaloisDef_482 hL.val_fld_270 hL.val_fld_4816 (0 : k)
  rwa [map_zero] at h

theorem matrix_linear_eq_zero_lem_1140 (hL : LinearRecurrenceNs64) (P : Place k F) {a : F} (h : P.suppSumProdDef 1 a) :
    P.val a = 0 :=
  P.matrix_linear_eq_lem_226 hL.val_eq_lem_308 hL.artinGaloisDef_482 hL.val_fld_270 hL.val_fld_4816 (by simpa using h)

theorem matrix_linear_ne_zero_lem_826 (hL : LinearRecurrenceNs64) (P : Place k F) {a : F} (ha : a ≠ 0)
    (h : P.nat_deg_exists_lem a = 0) : P.val a ≠ 0 := by
  intro core_arithmetic_eq_lem_15176
  have h1 := P.matrix_linear_prop_lem_254 hL.val_fld_4816 (Or.inr h.ge : P.suppSumProdDef 0 a)
  rw [core_arithmetic_eq_lem_15176, map_zero, sub_zero] at h1
  rcases h1 with h1 | h1
  · exact ha h1
  · omega

theorem matrix_linear_prop_lem_2376 (hL : LinearRecurrenceNs64) (P : Place k F) {a : F} (ha : P.suppSumProdDef 0 a)
    (h : P.val a = 0) : P.suppSumProdDef 1 a := by
  simpa [h] using P.matrix_linear_prop_lem_254 hL.val_fld_4816 ha

theorem val_eq_of_prime_spectrum_ideal_lem (hL : LinearRecurrenceNs64) (P : Place k F) {a : F} (ha : P.suppSumProdDef 0 a) (c : k) :
    P.val (c • a) = c * P.val a := by
  rw [Algebra.smul_def, P.artin_galois_mem_lem_24 hL.val_eq_lem_308 hL.artinGaloisDef_482 hL.val_fld_270 hL.val_fld_4816
    (P.artin_galois_eq_lem_1500 hL.val_fld_270 c) ha, P.val_iff_lem_102 hL.val_eq_lem_308 hL.artinGaloisDef_482 hL.val_fld_270 hL.val_fld_4816]

theorem matrix_linear_mem_of_submodule_lem_218 (hL : LinearRecurrenceNs64) (U : Submodule k (F × F')) (x : Place k F) (y : Place k F')
    (w : F') (a b : k) (hU : ∀ u ∈ U, x.suppSumProdDef 0 u.1 ∧ y.suppSumProdDef 0 (u.2 * w))
    (hab : ∀ u ∈ U, a * y.val (u.2 * w) = b * x.val u.1) (n : ℕ) :
    ∀ q ∈ U ^ n, x.suppSumProdDef 0 q.1 ∧ y.suppSumProdDef 0 (q.2 * w ^ n) ∧
      a ^ n * y.val (q.2 * w ^ n) = b ^ n * x.val q.1 := by
  have hM := hL.val_eq_lem_308
  have hA := hL.artinGaloisDef_482
  have hC := hL.val_fld_270
  have hV := hL.val_fld_4816
  induction n with
  | zero =>
    intro q hq
    rw [pow_zero] at hq
    obtain ⟨c, rfl⟩ := Submodule.mem_one.mp hq
    simp only [Prod.algebraMap_apply, pow_zero, mul_one, one_mul]
    refine ⟨x.artin_galois_eq_lem_1500 hC c, y.artin_galois_eq_lem_1500 hC c, ?_⟩
    rw [x.val_iff_lem_102 hM hA hC hV, y.val_iff_lem_102 hM hA hC hV]
  | succ n ih =>
    intro q hq
    rw [pow_succ] at hq
    refine Submodule.mul_induction_on hq (fun q hq u hu => ?_) (fun q r hq hr => ?_)
    · obtain ⟨polynomial_rings_eq_lem_774, norm_le_lem_540, hq3⟩ := ih q hq
      obtain ⟨hu1, hu2⟩ := hU u hu
      have e2 : (q * u).2 * w ^ (n + 1) = q.2 * w ^ n * (u.2 * w) := by
        rw [Prod.snd_mul, pow_succ]; ring
      rw [e2, Prod.fst_mul]
      refine ⟨by simpa using x.matrix_linear_le_lem_176 hM polynomial_rings_eq_lem_774 hu1, by simpa using y.matrix_linear_le_lem_176 hM norm_le_lem_540 hu2, ?_⟩
      rw [y.artin_galois_mem_lem_24 hM hA hC hV norm_le_lem_540 hu2, x.artin_galois_mem_lem_24 hM hA hC hV polynomial_rings_eq_lem_774 hu1]
      calc a ^ (n + 1) * (y.val (q.2 * w ^ n) * y.val (u.2 * w))
          = (a ^ n * y.val (q.2 * w ^ n)) * (a * y.val (u.2 * w)) := by ring
        _ = (b ^ n * x.val q.1) * (b * x.val u.1) := by rw [hq3, hab u hu]
        _ = b ^ (n + 1) * (x.val q.1 * x.val u.1) := by ring
    · obtain ⟨polynomial_rings_eq_lem_774, norm_le_lem_540, hq3⟩ := hq
      obtain ⟨hr1, norm_le_lem_480, h_le_hyp_5428⟩ := hr
      have e2 : (q + r).2 * w ^ (n + 1) = q.2 * w ^ (n + 1) + r.2 * w ^ (n + 1) := by
        rw [Prod.snd_add, add_mul]
      rw [e2, Prod.fst_add]
      refine ⟨hA k F x 0 _ _ polynomial_rings_eq_lem_774 hr1, hA k F' y 0 _ _ norm_le_lem_540 norm_le_lem_480, ?_⟩
      rw [y.artin_galois_mem_lem_22 hM hA hC hV norm_le_lem_540 norm_le_lem_480, x.artin_galois_mem_lem_22 hM hA hC hV polynomial_rings_eq_lem_774 hr1, mul_add, mul_add, hq3, h_le_hyp_5428]

end Arithmetic2.CoreArithmeticNs3662.Pair.MatrixLinearNs400
