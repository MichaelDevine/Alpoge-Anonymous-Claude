import Proofs.NumberField.NumberFieldPlaceFinrank67
import Proofs.NumberField.NumberFieldMatrixFinrankEq39
import Proofs.Measure.MeasureFilterDistLe2
import Proofs.Matrix.MatrixAlgHomZmodLe

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 AuxNs355

namespace AuxNs4321
variable {A : AuxStruct6} {n : ℕ} {L : aux_sym_1884 A n}
structure AuxNs220 (L : aux_sym_1884 A n) (K : ℕ) : Prop where
  range : (K + 2) * L.ρ ≤ L.S.aux_sym_4644 ∧ 2 * (K + 2) < L.S.pmin ∧ ((K + 2 : ℕ) : ℝ) ≤
      Real.exp L.x ∧ 4 ≤ L.ρ
  aux_sym_10912 : 2 * L.N * Real.exp (n * L.S.aux_sym_8911 - L.x) ≤ L.π ∧ 2 * L.N * Real.exp (-L.x) ≤ L.π
  height : 0 ≤ L.h ∧ L.U * L.h ≤ L.top / 2 ∧
      (((K + 2 : ℕ) : ℝ) + 1) * logDef_7 L.S.c₀ (K + 2) L.ρ (K + 2) ≤ L.h ∧
    (2 + K / 2) * L.top + aux_sym_10964 L.S.c₀ (K + 2) L.ρ (K + 2) ≤ (L.U : ℝ) ^ 14 * L.top
  aux_sym_5341 : 4 * ((K + 2 : ℕ) * L.ρ) * ((L.U : ℝ) ^ 14 * L.top) / L.S.η + 2 * (K + 2 : ℕ) *
      (2 * L.J) ≤ L.μ₁ ∧
    ((K + 2 : ℕ) : ℝ) + 1 ≤ L.J ∧ (L.U + 1) * L.μ₁ < L.S.card ∧ 0 ≤ L.μ₁
  aux_sym_3494 : 0 < L.ε ∧ √(4 * ((K + 2 : ℕ) * L.ρ) * L.S.η) ≤ 1 ∧ 1 + 2 * (K + 2) + √(2 * L.S.κ) ≤
      (2 + K / 2) * (L.ε / 2)
  aux_sym_5421 : ∀ r e : ℝ, 0 ≤ r → 0 ≤ e → e ≤ L.U * L.ε → L.S.κ ≤ r ^ 2 → r ^ 2 ≤
      n * L.S.κ * (L.U : ℝ) ^ 2 →
    (0 : ℝ) < L.S.lam ∧ L.S.lam / 2 ≤ r ∧ 2 * e ≤ r ∧
    L.S.κ + K * e ^ 2 + r * (4 * e + 4 * (K + 2) + 1) ≤ (L.S.lam : ℝ) ^ 2 / 2 ∧
    L.S.κ + K * e ^ 2 + r * (4 * e + 4 * (K + 2) + 1) + (e + L.ε / 2) * L.S.lam ≤ L.κ₁

end AuxNs4321

end aux_sym_5167.aux_sym_10058.AuxNs4887

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 AuxNs355
open aux_sym_5167.E (auxDef_263 AuxNs6477 aux_sym_10349 auxDef_1178 zmodDef_125)
open aux_sym_5167.E.AuxStruct286 (aux_sym_387)

namespace AuxNs4321
variable {A : AuxStruct6} {n : ℕ} {S : AuxNs218 A n} {P : A.aux_sym_7730} {𝒜 : Type} [Fintype 𝒜] [DecidableEq 𝒜]
  {w : 𝒜 → A.AuxStruct4} {j : Fin n}
  {K : ℕ} {N : Fin (K + 2) → ℤ} {s : A.AuxStruct4} {E : aux_sym_7357 A n P (𝒜 ⊕ 𝒜)}
  {u y : Fin (K + 2) → (A.aux_sym_81 P).M.F} {x : (A.aux_sym_81 P).M.F}
  {e : ℝ} (hP : P ∈ S.W) (aux_sym_4795 : AuxNs2909 fun ω α => E α ω) (frame : AuxNs6901 P (aux_sym_3472 w 0))
  (inj : Function.Injective fun v => (N v : ZMod P.1))
  (unit : ∀ v, IsUnit (P.2 s - (N v : AuxNs265 P.1)))
  (hd : ∀ v, dist (y v) (S.aux_sym_283 (aux_sym_3472 w (N v)) (nnrealDef_161 j) P E) ≤ e)
  (hu : ∀ v, dist (u v) (aux_sym_182 v • y v) ≤ 2)
  (hx : dist x (aux_decl_254 P.1 (fun v => algHomZmodDef_7 (N v : ZMod P.1)) u (auxDef_5373 (P.2 s))) ≤ 1)
include hP aux_sym_4795 frame inj unit hd hu hx

theorem dist_sum_le_lem_21 : dist x ((∑ v : Fin (K + 2), aux_sym_182 v) • S.aux_sym_283 (aux_sym_3472 w s)
    (nnrealDef_161 j) P E) ≤
    (2 + K / 2) * e + (1 + 2 * (K + 2) + √(2 * S.κ)) := by
  have exact := (S.cont P hP).fibre E _ j K N aux_sym_182 (P.2 s) aux_sym_4795 frame inj unit (if_pos (by simp))
      (if_pos (by simp))
    fun v => by unfold aux_sym_182; split_ifs <;> norm_num
  simp only [← map_intCast P.2, ← matrix_lem_27] at exact
  have aux_sym_10973 := (dist_sum_le_lem_23 (A.aux_sym_81 P).mass P.1 (N := fun v => algHomZmodDef_7 (N v : ZMod P.1))
      (AuxNs2799.aux_injective_lem_13.comp inj) u
    (fun v => aux_sym_182 v • S.aux_sym_283 (aux_sym_3472 w (N v)) (nnrealDef_161 j) P E) (auxDef_5373 (P.2 s))).1
  have sum : ∑ v, dist (u v) (aux_sym_182 v • S.aux_sym_283 (aux_sym_3472 w (N v)) (nnrealDef_161 j) P E) ≤
      (2 + K / 2) * e + 2 * (K + 2) := by
    refine (Finset.sum_le_sum (g := fun v : Fin (K + 2) => (aux_sym_182 v : ℝ) * e + 2) fun v _ =>
        ?_).trans_eq ?_
    · have aux_sym_9805 := dist_triangle (u v) (aux_sym_182 v • y v)
          (aux_sym_182 v • S.aux_sym_283 (aux_sym_3472 w (N v)) (nnrealDef_161 j) P E)
      rw [aux_sym_10020.dist_eq_of_nnreal_lem] at aux_sym_9805
      linarith [hu v, mul_le_mul_of_nonneg_left (hd v) (aux_sym_182 v).coe_nonneg]
    · rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_eq_lem_825]
      simp
      ring
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add hx (aux_sym_10973.trans sum)) exact).trans_eq
      (by ring))

theorem aux_le_lem_9781 (aux_sym_8482 : distNnrealDef_2) {r ρ : ℝ} (aux_sym_6612 : 0 < r) (he : 2 * e ≤ r)
    (hy : ∀ v, aux_sym_2804 (y v) = ρ)
    (hr : ∀ t, aux_sym_2804 (S.aux_sym_283 (aux_sym_3472 w t) (nnrealDef_161 j) P E) = r ∧
        (S.aux_sym_283 (aux_sym_3472 w t) (nnrealDef_161 j) P E).aux_sym_181 = 0) :
    r * ((2 + K / 2) * ρ - 2 * (K + 2) - 4 * e - 1) - K * e ^ 2 - S.κ ≤ aux_sym_2804 x.aux_sym_2728 * r := by
  have hm : aux_sym_4249.aux_sym_127 ((A.aux_sym_81 P).M.Sub Unit) = 1 := (A.aux_sym_81 P).mass
  have aux_sym_5632 := (S.cont P hP).aux_sym_5632 E _ (nnrealDef_161 j) (fun _ : Unit => false) (fun _ => true)
      (K + 2) N u (P.2 s) aux_sym_4795 frame
    (by rintro (_ | _) (_ | _) h <;> simp_all) (fun _ => aux_sym_10025 j) inj unit
  simp only [← map_intCast P.2, ← matrix_lem_27, aux_eq_lem_7075, Finset.univ_unique,
      Finset.sum_singleton] at aux_sym_5632
  have h_step_47267 : ∑ v, r * (r - dist (u v) (S.aux_sym_283 (aux_sym_3472 w (N v)) (nnrealDef_161 j) P E)) - S.κ ≤
      aux_sym_6129 (aux_decl_254 P.1 (fun v => algHomZmodDef_7 (N v : ZMod P.1)) u (auxDef_5373 (P.2 s)))
               (S.aux_sym_283 (aux_sym_3472 w s) (nnrealDef_161 j) P E) :=
    (hr 0).1 ▸ aux_sym_5632
  have aux_sym_4169 := dist_sum_le_lem_9 aux_sym_8482 aux_sym_6612 he (fun v => (hr (N v)).1) hy hd hu
  have aux_sym_3679 := dist_le_lem_5 (S.aux_sym_283 (aux_sym_3472 w s) (nnrealDef_161 j) P E)
    (aux_decl_254 P.1 (fun v => algHomZmodDef_7 (N v : ZMod P.1)) u (auxDef_5373 (P.2 s))) x
  have cs := (abs_le.1 (aux_le_lem_2748 x.aux_sym_2728 (S.aux_sym_283 (aux_sym_3472 w s) (nnrealDef_161 j) P E).aux_sym_2728)).2
  have c₂ := mul_le_mul_of_nonneg_left ((aux_sym_6440.aux_le_lem_2853 hm _).trans_eq (hr s).1) (aux_sym_6881 x.aux_sym_2728)
  rw [aux_sym_6440.aux_eq_lem_6867 hm, (hr s).2, mul_zero, sub_zero, aux_sym_876] at cs
  rw [(hr s).1, dist_comm, aux_sym_876] at aux_sym_3679
  linarith [mul_le_mul_of_nonneg_left hx aux_sym_6612.le]
end AuxNs4321
open AuxNs4321

end aux_sym_5167.aux_sym_10058.AuxNs4887

end

end
