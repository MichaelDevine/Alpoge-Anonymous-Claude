import Proofs.WittVector.WittMvpolyPrime6
import Proofs.WittVector.WittMvpolyMatrixMem5

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs781.aux_sym_9507
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial aux_sym_5167.aux_sym_10058
open aux_sym_5167.AuxNs477.aux_sym_9507 (aux_lem_1860)

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem coeff_mem_of_witt_lem_11 (r m q : ℕ) (g₀ : WittVector p K) (θ : Fin q → WittVector p K)
    (v : Fin q) : (wittFinsetProdDef p K r m g₀ θ v).coeff 0 ∈ submoduleDef_45 p (auxDef_994 r m) K 1 (q / p ^ m) := by
  have hu : ∀ l, (aux_sym_3790 p (auxDef_994 r m) K l).coeff 0 ∈ submoduleDef_45 p (auxDef_994 r m) K 1 (1 / p ^ m) := fun l => by
    simpa using aux_sym_5167.AuxNs477.aux_sym_9507.AuxNs4905.coeff_mem_lem_38 (ω := 1) m l rfl 0 (Nat.zero_le m)
  have hf : ∀ u ∈ Finset.univ.erase v, (aux_sym_3790 p (auxDef_994 r m) K AuxNs4792.aux_decl_84).coeff 0 -
      C ((θ u).coeff 0) * (aux_sym_3790 p (auxDef_994 r m) K AuxNs4792.aux_sym_1845).coeff 0 ∈ submoduleDef_45 p (auxDef_994 r m) K 1 (1 / p ^ m) :=
    fun u _ => sub_mem (hu _)
      (by simpa using aux_sym_3570 (aux_sym_5167.AuxNs477.aux_sym_9507.AuxNs4905.aux_mem_lem_2473 ((θ u).coeff 0)) (hu _))
  have aux_sym_8200 := aux_sym_5167.AuxNs477.aux_sym_9507.AuxNs3940.sum_prod_mem_of_finset_lem_17 (Finset.univ.erase v) _ (fun _ => 1) _ hf
  simp only [pow_one, Nat.cast_one, one_mul, Finset.sum_const, nsmul_eq_mul] at aux_sym_8200
  rw [← WittVector.constantCoeff_apply]
  simp only [wittFinsetProdDef, map_mul, map_prod, map_sub, WittVector.constantCoeff_apply, WittVector.map_coeff]
  refine aux_sym_5167.AuxNs477.aux_sym_9507.AuxNs4905.aux_sym_6652 ?_
    (aux_sym_3570 (aux_sym_5167.AuxNs477.aux_sym_9507.AuxNs4905.aux_mem_lem_2473 (g₀.coeff 0)) aux_sym_8200)
  have hcard : ((Finset.univ.erase v).card : ℝ) ≤ q := by
    exact_mod_cast (Finset.card_erase_le).trans (by simp)
  have aux_sym_6094 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  rw [zero_add, ← div_eq_mul_one_div]
  exact div_le_div_of_nonneg_right hcard aux_sym_6094.le

theorem aux_sym_6760 (hP : AuxNs5554) (hH : AuxNs3459) : AuxNs989 := by
  intro p _ K _ r m k q g₀ θ v ρ j₀ c' Y w P N₀ D Λ Γ hw hG h_step_5868 hN h_step_41247 hΛ hΓ hx0 hx1 h_step_36184
  set y := wittFinsetProdDef p K r m g₀ θ v with hy
  set c := y.coeff 0 ^ (m + 1) with hc
  set x : aux_sym_3628 p (Fin 2) (AuxStruct4 K (auxDef_994 r m)) :=
    ![WittVector.teichmuller p c * aux_sym_3790 p (auxDef_994 r m) K AuxNs4792.aux_sym_1845,
      WittVector.map C (θ v) * (WittVector.teichmuller p c * aux_sym_3790 p (auxDef_994 r m) K AuxNs4792.aux_sym_1845) + Y * w] with hx
  set e : aux_sym_3628 p (Fin 2) (AuxStruct4 K (auxDef_994 r m)) := ![0, WittVector.map C c' * auxDef_7047 p K r m ρ j₀ * w] with he
  have aux_sym_3318 : c ^ N₀ * ev K _ (auxDef_6697 p K r m) P = ev K _ (x + e) P := by
    rw [← aux_lem_1860 p K (auxDef_2553 2 (m + 1)) _ (auxDef_6697 p K r m) c N₀ P h_step_5868]
    refine congrArg (fun f => f P) (aux_eq_lem_8218 (K := K) (dep := auxDef_2553 2 (m + 1))
      (z := fun l => WittVector.teichmuller p c * auxDef_6697 p K r m l) (z' := x + e) ?_)
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · simp only [x, e, auxDef_6697, Pi.add_apply, Matrix.cons_val_zero, add_zero]
    · have hs := hP p K r m q g₀ θ v w hw
      rw [hG, ← hy, ← hc] at hs
      simp only [x, e, auxDef_6697, Pi.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [show auxDef_2553 2 (m + 1) 1 = m + 1 from rfl, hs]
      exact congrArg (WittVector.truncate (m + 1)) (by ring)
  have aux_sym_5406 : y.coeff 0 ^ (p ^ m * ((m + 1) * D)) = c ^ (p ^ m * D - N₀) * c ^ N₀ := by
    rw [← pow_add, Nat.sub_add_cancel hN, hc, ← pow_mul]
    ring_nf
  have h_step_30432 := hH p K r m k ρ j₀ c' P x w D Λ Γ
    (aux_sym_5167.AuxNs477.aux_sym_9507.AuxNs989.aux_mem_lem_778 h_step_5868 hN) h_step_41247 hΛ hΓ
    (by intro i; fin_cases i; exacts [hx0, hx1]) h_step_36184
  have h_step_41959 : c ^ (p ^ m * D - N₀) ∈ submoduleDef_45 p (auxDef_994 r m) K 1 ((m + 1) * q * D) := by
    have h1 := aux_mem_lem_1507 (aux_mem_lem_1507 (coeff_mem_of_witt_lem_11 r m q g₀ θ v) (m + 1)) (p ^ m * D - N₀)
    refine aux_sym_5167.AuxNs477.aux_sym_9507.AuxNs4905.aux_sym_6652 ?_ h1
    have aux_sym_6094 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
    have hE : ((p ^ m * D - N₀ : ℕ) : ℝ) ≤ (p : ℝ) ^ m * D := by exact_mod_cast Nat.sub_le _ _
    have h_step_42058 : ((p ^ m * D - N₀ : ℕ) : ℝ) / (p : ℝ) ^ m ≤ D := by
      rw [div_le_iff₀ aux_sym_6094]; linarith
    calc ((p ^ m * D - N₀ : ℕ) : ℝ) * ((m + 1 : ℕ) * (q / (p : ℝ) ^ m))
        = (m + 1) * q * (((p ^ m * D - N₀ : ℕ) : ℝ) / (p : ℝ) ^ m) := by push_cast; ring
      _ ≤ (m + 1) * q * D := mul_le_mul_of_nonneg_left h_step_42058 (by positivity)
  have hmul := aux_sym_5167.AuxNs477.aux_sym_9507.AuxNs989.mem_of_submodule_lem_61 h_step_41959 h_step_30432
  have heq : ((Λ + Γ + (m + 1) * q) * D : ℝ) = (Λ + Γ) * D + (m + 1) * q * D := by ring
  rw [heq, aux_sym_5406, mul_assoc (c ^ (p ^ m * D - N₀)), aux_sym_3318, ← mul_sub]
  exact hmul

end aux_sym_5167.aux_sym_10058.AuxNs781.aux_sym_9507
