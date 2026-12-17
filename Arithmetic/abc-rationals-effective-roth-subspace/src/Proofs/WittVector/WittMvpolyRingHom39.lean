import Proofs.General.AuxModule143
import Proofs.WittVector.WittMvpolyAlgHom5
import Proofs.WittVector.WittMvpolyRingHom3
import Proofs.WittVector.WittMvpolyLinearMapEq

open MvPolynomial
open aux_sym_4249.AuxNs4096.aux_sym_9450

noncomputable section
namespace aux_sym_4781.AuxNs2032.AuxNs5978
open aux_sym_5167

private def mvpolyFinsetProdDef (r : ℕ) (v : Fin 3) (e : Fin r) : Fin 3 → MvPolynomial (auxDef_13443 r) ℤ :=
  ![X (.inl (if v = 1 then 0 else 1)), X (.inr (.inr (v, e))),
    X (.inr (.inl v)) * ∏ e' ∈ Finset.univ.erase e, X (.inr (.inr (v, e'))) ^ ((e' : ℕ) + 1)]

private theorem mvpoly_le_lem_255 (r : ℕ) (v : Fin 3) (e : Fin r) (l : Fin 3) :
    (mvpolyFinsetProdDef r v e l).totalDegree ≤ r ^ 2 + 1 := by
  have hX : ∀ x : auxDef_13443 r, (X x : MvPolynomial (auxDef_13443 r) ℤ).totalDegree ≤ r ^ 2 + 1
      := fun x => by
    rw [totalDegree_X]; omega
  have h2 : ∑ e' : Fin r, ((e' : ℕ) + 1) ≤ r ^ 2 := by
    calc ∑ e' : Fin r, ((e' : ℕ) + 1) ≤ ∑ h_step_55399 : Fin r, r := Finset.sum_le_sum fun e' _ => e'.2
      _ = r ^ 2 := by simp [sq]
  fin_cases l
  · exact hX _
  · exact hX _
  · show (X _ * ∏ e' ∈ Finset.univ.erase e, _).totalDegree ≤ _
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X]
    have h1 : (∏ e' ∈ Finset.univ.erase e,
        (X (.inr (.inr (v, e'))) : MvPolynomial (auxDef_13443 r) ℤ) ^ ((e' : ℕ) + 1)).totalDegree ≤
          ∑ e' : Fin r, ((e' : ℕ) + 1) := by
      refine (totalDegree_finsetProd _ _).trans ?_
      refine (Finset.sum_le_sum fun e' _ => (totalDegree_X_pow _ _).le).trans ?_
      exact Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)
    omega

theorem aux_lem_4590 : ringHomAlgHomPrimeDef_3 := by
  intro p _ K _ r m v e
  set U := aux_sym_3790 p (fun _ : auxDef_13443 r => m + 1) K
  set z : aux_sym_3628 p (Fin 3) (AuxStruct4 K fun _ : auxDef_13443 r => m + 1) := fun l => aeval U
      (mvpolyFinsetProdDef r v e l) with hz
  refine ⟨ev K _ z, ?_, ?_, ?_⟩
  · rw [aux_lem_23598]
    simp [hz, mvpolyFinsetProdDef, U, aux_sym_3790, aux_decl_227]
  · intro γ Q _ hQ
    have hzI : ∀ l, aux_sym_6310.aux_sym_3264 (auxDef_1737 p (fun _ : auxDef_13443 r => m + 1) K (m + 1) Finset.univ)
        ((r ^ 2 + 1 : ℕ) : ℤ) m (z l) := by
      intro l
      have hu : ∀ i, aux_sym_6310.aux_sym_3264 (auxDef_1737 p (fun _ : auxDef_13443 r => m + 1) K
          (m + 1) Finset.univ) 1 m (U i) :=
        fun i => (mem_of_finset_lem_39 Finset.univ i m).aux_lem_439 (by simp)
      have h := AuxNs4345.aeval_of_witt_mvpoly_lem_2 AuxNs2270.aux_mono_lem_158 zero_le_one hu
          (mvpoly_le_lem_255 r v e l)
      simpa using h
    have := AuxNs2270.aux_mem_lem_1242 (fun _ => le_rfl) hzI hQ
    push_cast at this
    exact this
  · intro P
    refine DFunLike.congr_fun (aux_eq_lem_8218 fun i => ?_) P
    have aux_sym_5060 : ∀ l : Fin 3, WittVector.truncate (m + 1)
        (WittVector.map (ev K (auxDef_2553 3 (m + 1)) z : AuxStruct4 K (auxDef_2553 3 (m + 1)) →+* _)
            (aux_sym_3790 p (auxDef_2553 3 (m + 1)) K l)) =
          WittVector.truncate (m + 1) (z l) := fun l => witt_lem_63 (K := K)
              (dep := auxDef_2553 3 (m + 1)) z l
    have hR : aeval U ((X (.inr (.inl v)) : MvPolynomial (auxDef_13443 r) ℤ) *
        ∏ e' : Fin r, X (.inr (.inr (v, e'))) ^ ((e' : ℕ) + 1)) =
        z 1 ^ ((e : ℕ) + 1) * z 2 := by
      rw [show z 1 = aeval U (X (.inr (.inr (v, e)))) from rfl,
        show z 2 = aeval U ((X (.inr (.inl v)) : MvPolynomial (auxDef_13443 r) ℤ) *
          ∏ e' ∈ Finset.univ.erase e, X (.inr (.inr (v, e'))) ^ ((e' : ℕ) + 1)) from rfl,
        ← map_pow, ← map_mul, ← Finset.mul_prod_erase Finset.univ
          (fun e' : Fin r => (X (.inr (.inr (v, e'))) : MvPolynomial (auxDef_13443 r) ℤ) ^
              ((e' : ℕ) + 1))
          (Finset.mem_univ e)]
      congr 1
      ring
    have hrel : WittVector.truncate (m + 1) (aevalDef_23 p K r m v) =
        WittVector.truncate (m + 1) (aeval U (aux_sym_198 r v)) -
          WittVector.truncate (m + 1) (z 1) ^ ((e : ℕ) + 1) * WittVector.truncate
              (m + 1) (z 2) := by
      rw [← map_pow, ← map_mul, ← map_sub, ← hR, ← map_sub]
      rfl
    have h0 : z 0 = U (.inl (if v = 1 then 0 else 1)) := by
      simp [hz, mvpolyFinsetProdDef]
    show WittVector.truncate (m + 1) (U (.inl i)) = WittVector.truncate (m + 1) _
    simp only [Pi.add_apply, aux_sym_3628.map, aux_sym_3591]
    fin_cases v <;> fin_cases i <;> simp [aux_sym_4249.AuxNs4096.sig] <;> simp only
        [aux_sym_5060, h0] <;> simp_all [aux_sym_198]

end aux_sym_4781.AuxNs2032.AuxNs5978
