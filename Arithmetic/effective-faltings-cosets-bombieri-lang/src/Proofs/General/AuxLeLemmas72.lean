module
public import Proofs.General.AuxLemmas951
public import Proofs.General.AuxLemmas939
public import Proofs.NumberField.NumberFieldPlaceMvpoly28
import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs4389

section AuxNs896
variable {G : ℕ → ℕ}

private theorem aux_le_lem_9145 {x b : ℕ} (h : x ≤ b) : x ≤ G^[0] b := h

private theorem aux_le_lem_6793 (hG : aux_sym_5167.V.aux_sym_7037.aux_sym_8606 G) {c : ℕ} (hc : c ≤ 10 ^ 9) (b : ℕ) :
    c ≤ G^[3] b :=
  hc.trans (hG.aux_le_lem_152 b)

private theorem aux_le_lem_10081 (hG : aux_sym_5167.V.aux_sym_7037.aux_sym_8606 G) {x y b i j : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) : x + y ≤ G^[max i j + 1] b :=
  hG.aux_sym_266 (hG.up hx (le_max_left _ _)) (hG.up hy (le_max_right _ _))

private theorem aux_le_lem_10418 (hG : aux_sym_5167.V.aux_sym_7037.aux_sym_8606 G) {x y b i j : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) : x * y ≤ G^[max i j + 1] b :=
  hG.aux_sym_351 (hG.up hx (le_max_left _ _)) (hG.up hy (le_max_right _ _))

private theorem aux_le_lem_3741 (hG : aux_sym_5167.V.aux_sym_7037.aux_sym_8606 G) {x y b i j : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) : x ^ y ≤ G^[max i j + 1] b :=
  hG.aux_sym_32 (hG.up hx (le_max_left _ _)) (hG.up hy (le_max_right _ _))

private theorem aux_le_lem_7580 (hG : aux_sym_5167.V.aux_sym_7037.aux_sym_8606 G) {x y b i j : ℕ} (hx : x ≤ G^[i] b)
    (hy : y ≤ G^[j] b) : max x y ≤ G^[max i j] b :=
  max_le (hG.up hx (le_max_left _ _)) (hG.up hy (le_max_right _ _))

variable (hG : aux_sym_5167.V.aux_sym_7037.aux_sym_8606 G) {m S : ℕ} (hm : m ≤ S)
include hG hm

private theorem aux_le_lem_2123 : m + 2 ≤ G^[4] S :=
  hG.up (aux_le_lem_10081 hG (aux_le_lem_9145 hm)
    (aux_le_lem_6793 hG (by norm_num) S)) (by norm_num)

private theorem aux_le_lem_2867 : aux_sym_7037.auxDef_9762 m ≤ G^[6] S :=
  have h := aux_le_lem_2123 hG hm
  hG.up (aux_le_lem_3741 hG h (aux_le_lem_3741 hG h h)) (by norm_num)

private theorem aux_le_lem_8237 : aux_sym_7037.auxDef_10692 G m ≤ G^[9] S :=
  hG.aux_le_lem_6 (hG.aux_le_lem_6 (hG.aux_le_lem_6 (aux_le_lem_2867 hG hm)))

private theorem aux_le_lem_8517 : aux_sym_7037.auxDef_10692 G m + 1 ≤ G^[10] S :=
  hG.up (aux_le_lem_10081 hG (aux_le_lem_8237 hG hm) (aux_le_lem_6793 hG (by norm_num) S))
    (by norm_num)

private theorem aux_le_lem_4104 {c : ℕ} (hc : c ≤ 10 ^ 9) :
    c * (m + 1) ^ 3 * (aux_sym_7037.auxDef_10692 G m + 1) ≤ G^[11] S :=
  hG.up (aux_le_lem_10418 hG (aux_le_lem_10418 hG (aux_le_lem_6793 hG hc S)
    (aux_le_lem_3741 hG ((aux_le_lem_2123 hG hm).trans' (by omega))
      (aux_le_lem_6793 hG (by norm_num) S))) (aux_le_lem_8517 hG hm)) (by norm_num)

private theorem aux_le_lem_10626 : aux_sym_7037.aux_sym_3567 G m ≤ G^[11] S :=
  aux_le_lem_4104 hG hm (by norm_num)

private theorem aux_le_lem_8125 : aux_sym_7037.auxDef_5892 G m ≤ G^[13] S :=
  hG.up (aux_le_lem_10081 hG (hG.aux_le_lem_6 (aux_le_lem_10626 hG hm))
    (hG.aux_le_lem_6 (aux_le_lem_7580 hG (aux_le_lem_2867 hG hm) (hG.aux_le_lem_6 (aux_le_lem_2867 hG hm)))))
    (by norm_num)

private theorem aux_le_lem_3609 : aux_sym_7037.auxDef_10971 (aux_sym_7037.auxDef_5892 G) m ≤ G^[15] S := by
  have h : aux_sym_7037.auxDef_5892 G m + 1 ≤ G^[14] S :=
    hG.up (aux_le_lem_10081 hG (aux_le_lem_8125 hG hm) (aux_le_lem_6793 hG (by norm_num) S))
      (by norm_num)
  exact hG.up (aux_le_lem_7580 hG (aux_le_lem_9145 hm) (aux_le_lem_3741 hG h h))
    (by norm_num)

private theorem aux_le_lem_10011 {d : ℕ} (hd : d ≤ S) :
    aux_sym_7037.auxDef_4850 G (aux_sym_5167.V.aux_sym_7037.auxDef_4561 G) m d ≤ G^[99] S := by
  have hc : aux_sym_5167.V.aux_sym_7037.auxDef_4561 G (aux_sym_7037.aux_sym_3567 G m) d ≤ G^[13] S :=
    hG.up (hG.aux_le_lem_6 (aux_le_lem_10081 hG (aux_le_lem_10626 hG hm) (aux_le_lem_9145 hd)))
      (by norm_num)
  have hq : (aux_sym_7037.auxDef_10692 G m + m + 2) ^ 2 ≤ G^[12] S :=
    hG.up (aux_le_lem_3741 hG (aux_le_lem_10081 hG
      (aux_le_lem_10081 hG (aux_le_lem_8237 hG hm) (aux_le_lem_9145 hm))
      (aux_le_lem_6793 hG (by norm_num) S)) (aux_le_lem_6793 hG (by norm_num) S))
      (by norm_num)
  have he : (aux_sym_7037.auxDef_10692 G m + m + 2) ^ 2 * (d + 1) ≤ G^[13] S :=
    hG.up (aux_le_lem_10418 hG hq (aux_le_lem_10081 hG (aux_le_lem_9145 hd)
      (aux_le_lem_6793 hG (by norm_num) S))) (by norm_num)
  exact hG.up (aux_le_lem_10418 hG (aux_le_lem_4104 hG hm (by norm_num))
    (aux_le_lem_10081 hG hc he)) (by norm_num)

private theorem aux_le_lem_5771 {g d : ℕ} (hg : g ≤ S) (hd : d ≤ S) :
    (g + 2) * G m * d ≤ G^[99] S :=
  hG.up (aux_le_lem_10418 hG (aux_le_lem_10418 hG (aux_le_lem_10081 hG
    (aux_le_lem_9145 hg) (aux_le_lem_6793 hG (by norm_num) S))
    (hG.aux_le_lem_6 (aux_le_lem_9145 hm))) (aux_le_lem_9145 hd)) (by norm_num)

end AuxNs896

private theorem aux_le_lem_7270 {G : ℕ → ℕ} (hG : aux_sym_5167.V.aux_sym_7037.aux_sym_8606 G) (m B : ℕ) :
    aux_sym_7037.auxDef_10971 (aux_sym_7037.auxDef_5892 G) m + B ≤ G^[99] (m + B) :=
  hG.up (aux_le_lem_10081 hG (aux_le_lem_3609 hG (Nat.le_add_right m B))
    (aux_le_lem_9145 (Nat.le_add_left B m))) (by norm_num)

theorem aux_le_lem_4656 {G G' : ℕ → ℕ} (aux_sym_5952 : aux_sym_5167.V.aux_sym_7037.AuxNs156 4 G G') (g d j : ℕ) (hj : j ≤ g + 1) :
    aux_sym_7037.auxDef_4850 G (aux_sym_5167.V.aux_sym_7037.auxDef_4561 G) ((aux_sym_7037.auxDef_10971 (aux_sym_7037.auxDef_5892 G))^[j] (aux_sym_7037.auxDef_14122 g))
        d ≤ aux_sym_5167.V.aux_sym_7037.auxDef_4561 G' g d ∧
      (g + 2) * G ((aux_sym_7037.auxDef_10971 (aux_sym_7037.auxDef_5892 G))^[j] (aux_sym_7037.auxDef_14122 g)) * d ≤
        aux_sym_5167.V.aux_sym_7037.auxDef_4561 G' g d := by
  have hG := aux_sym_5952.1
  set m := (aux_sym_7037.auxDef_10971 (aux_sym_7037.auxDef_5892 G))^[j] (aux_sym_7037.auxDef_14122 g)
  have key : G^[99] (m + (g + d)) ≤ aux_sym_5167.V.aux_sym_7037.auxDef_4561 G' g d := by
    refine (hG.aux_sym_2861 (n := j)
      (x := fun i => (aux_sym_7037.auxDef_10971 (aux_sym_7037.auxDef_5892 G))^[i] (aux_sym_7037.auxDef_14122 g) + (g + d)) ?_ ?_ ?_
      ).trans ((hG.aux_sym_4452 1 3 (g + d)).trans (aux_sym_5952.2 (g + d)))
    · exact (by omega : j ≤ g + d + 97).trans (hG.aux_le_lem_9459 97 (g + d))
    · change (g + 2) ^ 2 + (g + d) ≤ G^[99] (g + d)
      exact hG.up (aux_le_lem_10081 hG (aux_le_lem_3741 hG (aux_le_lem_10081 hG
        (aux_le_lem_9145 (Nat.le_add_right g d)) (aux_le_lem_6793 hG (by norm_num) _))
        (aux_le_lem_6793 hG (by norm_num) _)) (aux_le_lem_9145 le_rfl)) (by norm_num)
    · intro i _
      simp only [Function.iterate_succ_apply']
      exact aux_le_lem_7270 hG _ _
  have hS : ∀ x ≤ g + d, x ≤ m + (g + d) := fun x hx => by omega
  exact ⟨(aux_le_lem_10011 hG (Nat.le_add_right _ _) (hS d (Nat.le_add_left d g))).trans key,
    (aux_le_lem_5771 hG (Nat.le_add_right _ _) (hS g (Nat.le_add_right g d))
      (hS d (Nat.le_add_left d g))).trans key⟩

end AuxNs3019.AuxNs4389
