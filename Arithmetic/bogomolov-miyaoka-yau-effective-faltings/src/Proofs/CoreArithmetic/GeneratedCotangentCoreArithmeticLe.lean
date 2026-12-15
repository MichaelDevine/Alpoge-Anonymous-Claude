module
public import Proofs.CoreArithmetic.GeneratedCotangentCoreArithmeticLePart2
public import Proofs.CoreArithmetic.EffectiveFormCoreArithmetic1554
public import Proofs.WittSubspace.EffectiveFormCardLePred42
import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section
namespace Corollaries.GeneratedCotangent

section WittSubspaceNs138
variable {G : ℕ → ℕ}

private theorem core_arithmetic_le_lem_5800 {x b : ℕ} (h : x ≤ b) : x ≤ G^[0] b := h

private theorem core_arithmetic_le_lem_4400 (hG : Arithmetic2.V.EffectiveForm.CoreArithmeticNs3170 G) {c : ℕ} (hc : c ≤ 10 ^ 9) (b : ℕ) :
    c ≤ G^[3] b :=
  hc.trans (hG.core_arithmetic_le_lem_134 b)

private theorem core_arithmetic_le_lem_6422 (hG : Arithmetic2.V.EffectiveForm.CoreArithmeticNs3170 G) {x y b i j : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) : x + y ≤ G^[max i j + 1] b :=
  hG.log_le_lem_14 (hG.up hx (le_max_left _ _)) (hG.up hy (le_max_right _ _))

private theorem core_arithmetic_le_lem_6652 (hG : Arithmetic2.V.EffectiveForm.CoreArithmeticNs3170 G) {x y b i j : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) : x * y ≤ G^[max i j + 1] b :=
  hG.tensor_liouville_le_lem_8 (hG.up hx (le_max_left _ _)) (hG.up hy (le_max_right _ _))

private theorem core_arithmetic_le_lem_2478 (hG : Arithmetic2.V.EffectiveForm.CoreArithmeticNs3170 G) {x y b i j : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) : x ^ y ≤ G^[max i j + 1] b :=
  hG.artin_galois_le_of_nat_deg_lem (hG.up hx (le_max_left _ _)) (hG.up hy (le_max_right _ _))

private theorem core_arithmetic_le_lem_4894 (hG : Arithmetic2.V.EffectiveForm.CoreArithmeticNs3170 G) {x y b i j : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) : max x y ≤ G^[max i j] b :=
  max_le (hG.up hx (le_max_left _ _)) (hG.up hy (le_max_right _ _))

variable (hG : Arithmetic2.V.EffectiveForm.CoreArithmeticNs3170 G) {m S : ℕ} (hm : m ≤ S)
include hG hm

private theorem witt_subspace_le_lem_236 : m + 2 ≤ G^[4] S :=
  hG.up (core_arithmetic_le_lem_6422 hG (core_arithmetic_le_lem_5800 hm)
    (core_arithmetic_le_lem_4400 hG (by norm_num) S)) (by norm_num)

private theorem core_arithmetic_le_lem_1912 : EffectiveForm.IsCoreArithmeticLePred352 m ≤ G^[6] S :=
  have h := witt_subspace_le_lem_236 hG hm
  hG.up (core_arithmetic_le_lem_2478 hG h (core_arithmetic_le_lem_2478 hG h h)) (by norm_num)

private theorem core_arithmetic_le_lem_5302 : EffectiveForm.coreArithmeticDef_2228 G m ≤ G^[9] S :=
  hG.abelian_heights_le_lem_2 (hG.abelian_heights_le_lem_2 (hG.abelian_heights_le_lem_2 (core_arithmetic_le_lem_1912 hG hm)))

private theorem core_arithmetic_le_lem_5432 : EffectiveForm.coreArithmeticDef_2228 G m + 1 ≤ G^[10] S :=
  hG.up (core_arithmetic_le_lem_6422 hG (core_arithmetic_le_lem_5302 hG hm) (core_arithmetic_le_lem_4400 hG (by norm_num) S))
    (by norm_num)

private theorem core_arithmetic_le_lem_2718 {c : ℕ} (hc : c ≤ 10 ^ 9) :
    c * (m + 1) ^ 3 * (EffectiveForm.coreArithmeticDef_2228 G m + 1) ≤ G^[11] S :=
  hG.up (core_arithmetic_le_lem_6652 hG (core_arithmetic_le_lem_6652 hG (core_arithmetic_le_lem_4400 hG hc S)
    (core_arithmetic_le_lem_2478 hG ((witt_subspace_le_lem_236 hG hm).trans' (by omega))
      (core_arithmetic_le_lem_4400 hG (by norm_num) S))) (core_arithmetic_le_lem_5432 hG hm)) (by norm_num)

private theorem core_arithmetic_le_lem_6794 : EffectiveForm.coreArithmeticDef_938 G m ≤ G^[11] S :=
  core_arithmetic_le_lem_2718 hG hm (by norm_num)

private theorem core_arithmetic_le_lem_5232 : EffectiveForm.coreArithmeticDef_1224 G m ≤ G^[13] S :=
  hG.up (core_arithmetic_le_lem_6422 hG (hG.abelian_heights_le_lem_2 (core_arithmetic_le_lem_6794 hG hm))
    (hG.abelian_heights_le_lem_2 (core_arithmetic_le_lem_4894 hG (core_arithmetic_le_lem_1912 hG hm) (hG.abelian_heights_le_lem_2 (core_arithmetic_le_lem_1912 hG hm)))))
    (by norm_num)

private theorem core_arithmetic_le_lem_2390 : EffectiveForm.coreArithmeticDef_2284 (EffectiveForm.coreArithmeticDef_1224 G) m ≤ G^[15] S := by
  have h : EffectiveForm.coreArithmeticDef_1224 G m + 1 ≤ G^[14] S :=
    hG.up (core_arithmetic_le_lem_6422 hG (core_arithmetic_le_lem_5232 hG hm) (core_arithmetic_le_lem_4400 hG (by norm_num) S))
      (by norm_num)
  exact hG.up (core_arithmetic_le_lem_4894 hG (core_arithmetic_le_lem_5800 hm) (core_arithmetic_le_lem_2478 hG h h))
    (by norm_num)

private theorem core_arithmetic_le_lem_6380 {d : ℕ} (hd : d ≤ S) :
    EffectiveForm.coreArithmeticDef_1032 G (Arithmetic2.V.EffectiveForm.wittSubspaceDef_390 G) m d ≤ G^[99] S := by
  have hc : Arithmetic2.V.EffectiveForm.wittSubspaceDef_390 G (EffectiveForm.coreArithmeticDef_938 G m) d ≤ G^[13] S :=
    hG.up (hG.abelian_heights_le_lem_2 (core_arithmetic_le_lem_6422 hG (core_arithmetic_le_lem_6794 hG hm) (core_arithmetic_le_lem_5800 hd)))
      (by norm_num)
  have hq : (EffectiveForm.coreArithmeticDef_2228 G m + m + 2) ^ 2 ≤ G^[12] S :=
    hG.up (core_arithmetic_le_lem_2478 hG (core_arithmetic_le_lem_6422 hG
      (core_arithmetic_le_lem_6422 hG (core_arithmetic_le_lem_5302 hG hm) (core_arithmetic_le_lem_5800 hm))
      (core_arithmetic_le_lem_4400 hG (by norm_num) S)) (core_arithmetic_le_lem_4400 hG (by norm_num) S))
      (by norm_num)
  have he : (EffectiveForm.coreArithmeticDef_2228 G m + m + 2) ^ 2 * (d + 1) ≤ G^[13] S :=
    hG.up (core_arithmetic_le_lem_6652 hG hq (core_arithmetic_le_lem_6422 hG (core_arithmetic_le_lem_5800 hd)
      (core_arithmetic_le_lem_4400 hG (by norm_num) S))) (by norm_num)
  exact hG.up (core_arithmetic_le_lem_6652 hG (core_arithmetic_le_lem_2718 hG hm (by norm_num))
    (core_arithmetic_le_lem_6422 hG hc he)) (by norm_num)

private theorem core_arithmetic_le_lem_3790 {g d : ℕ} (hg : g ≤ S) (hd : d ≤ S) :
    (g + 2) * G m * d ≤ G^[99] S :=
  hG.up (core_arithmetic_le_lem_6652 hG (core_arithmetic_le_lem_6652 hG (core_arithmetic_le_lem_6422 hG
    (core_arithmetic_le_lem_5800 hg) (core_arithmetic_le_lem_4400 hG (by norm_num) S))
    (hG.abelian_heights_le_lem_2 (core_arithmetic_le_lem_5800 hm))) (core_arithmetic_le_lem_5800 hd)) (by norm_num)

end WittSubspaceNs138

private theorem core_arithmetic_le_lem_4698 {G : ℕ → ℕ} (hG : Arithmetic2.V.EffectiveForm.CoreArithmeticNs3170 G) (m B : ℕ) :
    EffectiveForm.coreArithmeticDef_2284 (EffectiveForm.coreArithmeticDef_1224 G) m + B ≤ G^[99] (m + B) :=
  hG.up (core_arithmetic_le_lem_6422 hG (core_arithmetic_le_lem_2390 hG (Nat.le_add_right m B))
    (core_arithmetic_le_lem_5800 (Nat.le_add_left B m))) (by norm_num)

theorem core_arithmetic_le_lem_3046 {G G' : ℕ → ℕ} (matrix_eq_zero_lem_168 : Arithmetic2.V.EffectiveForm.CoreArithmeticNs78 4 G G') (g d j : ℕ) (hj : j ≤ g + 1) :
    EffectiveForm.coreArithmeticDef_1032 G (Arithmetic2.V.EffectiveForm.wittSubspaceDef_390 G) ((EffectiveForm.coreArithmeticDef_2284 (EffectiveForm.coreArithmeticDef_1224 G))^[j] (EffectiveForm.polynomialRingsDef_1238 g))
        d ≤ Arithmetic2.V.EffectiveForm.wittSubspaceDef_390 G' g d ∧
      (g + 2) * G ((EffectiveForm.coreArithmeticDef_2284 (EffectiveForm.coreArithmeticDef_1224 G))^[j] (EffectiveForm.polynomialRingsDef_1238 g)) * d ≤
        Arithmetic2.V.EffectiveForm.wittSubspaceDef_390 G' g d := by
  have hG := matrix_eq_zero_lem_168.1
  set m := (EffectiveForm.coreArithmeticDef_2284 (EffectiveForm.coreArithmeticDef_1224 G))^[j] (EffectiveForm.polynomialRingsDef_1238 g)
  have key : G^[99] (m + (g + d)) ≤ Arithmetic2.V.EffectiveForm.wittSubspaceDef_390 G' g d := by
    refine (hG.core_arithmetic_le_lem_1724 (n := j)
      (x := fun i => (EffectiveForm.coreArithmeticDef_2284 (EffectiveForm.coreArithmeticDef_1224 G))^[i] (EffectiveForm.polynomialRingsDef_1238 g) + (g + d)) ?_ ?_ ?_
      ).trans ((hG.core_arithmetic_le_lem_2706 1 3 (g + d)).trans (matrix_eq_zero_lem_168.2 (g + d)))
    · exact (by omega : j ≤ g + d + 97).trans (hG.artin_galois_le_lem_3310 97 (g + d))
    · change (g + 2) ^ 2 + (g + d) ≤ G^[99] (g + d)
      exact hG.up (core_arithmetic_le_lem_6422 hG (core_arithmetic_le_lem_2478 hG (core_arithmetic_le_lem_6422 hG
        (core_arithmetic_le_lem_5800 (Nat.le_add_right g d)) (core_arithmetic_le_lem_4400 hG (by norm_num) _))
        (core_arithmetic_le_lem_4400 hG (by norm_num) _)) (core_arithmetic_le_lem_5800 le_rfl)) (by norm_num)
    · intro i _
      simp only [Function.iterate_succ_apply']
      exact core_arithmetic_le_lem_4698 hG _ _
  have hS : ∀ x ≤ g + d, x ≤ m + (g + d) := fun x hx => by omega
  exact ⟨(core_arithmetic_le_lem_6380 hG (Nat.le_add_right _ _) (hS d (Nat.le_add_left d g))).trans key,
    (core_arithmetic_le_lem_3790 hG (Nat.le_add_right _ _) (hS g (Nat.le_add_right g d))
      (hS d (Nat.le_add_left d g))).trans key⟩

end Corollaries.GeneratedCotangent
