import Proofs.NumberField.NumberFieldMvpolyPoly116
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal

section

namespace aux_sym_4781.AuxNs3654.AuxNs1028

open Height

variable {K : Type*} [Field K]

theorem prod_eq_lem_57 {n : ℕ} (y : Fin n → K) (i : Fin n) :
    ∏ a, (![y a, 1] : Fin 2 → K) (if a = i then 0 else 1) = y i := by
  rw [Finset.prod_eq_single i (fun a _ ha => by simp [ha]) (by simp)]
  simp

theorem sum_le_lem_110 [AdmissibleAbsValues K] {n : ℕ} (y : Fin n → K) :
    logHeight y ≤ ∑ i, logHeight₁ (y i) := by
  have hx : ∀ a : Fin n, (![y a, 1] : Fin 2 → K) ≠ 0 := fun a h => by
    simpa using congrFun h 1
  have hy : y = (fun I : Fin n → Fin 2 => ∏ a, (![y a, 1] : Fin 2 → K) (I a)) ∘
      fun i a => if a = i then 0 else 1 := by
    funext i
    exact (prod_eq_lem_57 y i).symm
  calc logHeight y
      = logHeight ((fun I : Fin n → Fin 2 => ∏ a, (![y a, 1] : Fin 2 → K) (I a)) ∘
          fun i a => if a = i then 0 else 1) := by rw [← hy]
    _ ≤ logHeight (fun I : Fin n → Fin 2 => ∏ a, (![y a, 1] : Fin 2 → K) (I a)) :=
        logHeight_comp_le _ _
    _ = ∑ a, logHeight (![y a, 1] : Fin 2 → K) := logHeight_fun_prod_eq hx
    _ = ∑ i, logHeight₁ (y i) := by simp [logHeight₁_eq_logHeight]

theorem aux_lem_31569 : numberFieldSumDef_8 := fun _ _ _ _ y _ => sum_le_lem_110 y

end aux_sym_4781.AuxNs3654.AuxNs1028
