import Proofs.General.AuxModule143
import Proofs.WittVector.WittMvpolyAlgHom5
import Proofs.WittVector.WittMvpolyRingHom3

namespace aux_sym_4781.AuxNs2032.AuxNs5978
open aux_sym_5167
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450

private theorem mvpoly_le_lem_185 (r : ℕ) (v : Fin 3) :
    (aux_sym_282 r v).totalDegree ≤ r ^ 2 + 1 := by
  have aux_sym_4336 : (aux_sym_198 r v).totalDegree ≤ 1 := by
    fin_cases v <;> simp only [aux_sym_198, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · exact (totalDegree_X _).le
    · exact (totalDegree_X _).le
    · exact (totalDegree_add _ _).trans (max_le (totalDegree_X _).le (totalDegree_X _).le)
  have aux_sym_8200 : (∏ e : Fin r, (X (.inr (.inr (v, e))) : MvPolynomial (auxDef_13443 r) ℤ) ^
      ((e : ℕ) + 1)).totalDegree
      ≤ r ^ 2 := by
    refine (totalDegree_finsetProd _ _).trans ?_
    calc ∑ e : Fin r, ((X (.inr (.inr (v, e))) : MvPolynomial (auxDef_13443 r) ℤ) ^
        ((e : ℕ) + 1)).totalDegree
        ≤ ∑ _e : Fin r, r := Finset.sum_le_sum fun e _ => by
          rw [totalDegree_X_pow]
          exact e.2
      _ = r ^ 2 := by simp [sq]
  refine (totalDegree_sub _ _).trans (max_le (aux_sym_4336.trans (by omega)) ?_)
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_X]
  omega

section Prime
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m : ℕ)

private theorem aux_lem_25494 {ι : Type} [Fintype ι] [DecidableEq ι] (i : ι) :
    aux_sym_6310.aux_sym_3264 (auxDef_1737 p (fun _ : ι => m + 1) K (m + 1) Finset.univ) 1 m
        (aux_sym_3790 p (fun _ : ι => m + 1) K i) :=
  (mem_of_finset_lem_39 (p := p) (K := K) (dep := fun _ : ι => m + 1)
      (n := m + 1) Finset.univ i m).aux_lem_439 (by simp)

private theorem aux_lem_10563 (v : Fin 3) (e : ℕ) (l : Fin 2) :
    aux_sym_6310.aux_sym_3264 (auxDef_1737 p (auxDef_2553 3 (m + 1)) K (m + 1) Finset.univ) ((e + 1 : ℕ) : ℤ) m
        (aux_sym_3591 p K m v e l) := by
  set z := aux_sym_3790 p (auxDef_2553 3 (m + 1)) K
  have hm := AuxNs2270.aux_mono_lem_158 (p := p) (dep := auxDef_2553 3 (m + 1)) (K := K) (n := m + 1)
      (T := Finset.univ)
  have hA : aux_sym_6310.aux_sym_3264 (auxDef_1737 p (auxDef_2553 3 (m + 1)) K (m + 1) Finset.univ) ((e + 1 : ℕ) : ℤ) m
      (z 1 ^ e * z 2) :=
    (((aux_lem_25494 p K m 1).pow e).mul (aux_lem_25494 p K m 2)).aux_lem_439 (by push_cast; ring)
  have hB : aux_sym_6310.aux_sym_3264 (auxDef_1737 p (auxDef_2553 3 (m + 1)) K (m + 1) Finset.univ) ((e + 1 : ℕ) : ℤ) m (z 0) :=
    (aux_lem_25494 p K m 0).mono hm (by omega)
  have hC : aux_sym_6310.aux_sym_3264 (auxDef_1737 p (auxDef_2553 3 (m + 1)) K (m + 1) Finset.univ) ((e + 1 : ℕ) : ℤ) m
      (z 1 ^ e * z 2 - z 0) := by
    rw [sub_eq_add_neg]
    exact hA.add hB.aux_sym_191
  have hxo : aux_sym_3591 p K m v e l = ![![z 1 ^ e * z 2, z 0, z 1 ^ e * z 2 - z 0] v,
      ![z 0, z 1 ^ e * z 2, z 0] v] l := rfl
  rw [hxo]
  fin_cases l <;> fin_cases v
  · exact hA
  · exact hB
  · exact hC
  · exact hB
  · exact hA
  · exact hB

private theorem finset_lem_43 (r : ℕ) (v : Fin 3) :
    aux_sym_6310.aux_sym_3264 (auxDef_1737 p (fun _ : auxDef_13443 r => m + 1) K (m + 1) Finset.univ) ((r ^ 2 + 1 : ℕ) : ℤ) m
      (aevalDef_23 p K r m v) :=
  (AuxNs4345.aeval_of_witt_mvpoly_lem_2 (AuxNs2270.aux_mono_lem_158) zero_le_one (aux_lem_25494 p K m)
      (mvpoly_le_lem_185 r v)).aux_lem_439
    (by push_cast; ring)

end Prime

theorem aux_lem_1440 : primeDef_23 := by
  intro p _ K _ r m
  refine ⟨fun v e γ P _ hP => ?_, fun γ Q _ hQ => ?_⟩
  · have h := AuxNs2270.aux_mem_lem_1242 (fun _ => le_rfl) (fun l => aux_lem_10563 p K m v e l) hP
    simpa using h
  · have h := AuxNs2270.aux_mem_lem_1242 (fun _ => le_rfl) (fun l => finset_lem_43 p K m r l) hQ
    simpa using h

end aux_sym_4781.AuxNs2032.AuxNs5978
