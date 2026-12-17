import Proofs.MvPolynomial.MvpolySubmodulePrimeMem6
import Proofs.MvPolynomial.MvpolySubmodulePrimeLe15
import Proofs.Finset.NnrealFinsetCardLe11
import Proofs.MvPolynomial.MvpolySubmodulePrimeEq7
import Proofs.MvPolynomial.MvpolyFinrankSubmoduleEq10
import Proofs.MvPolynomial.MvpolyNnrealFinsetEq3
import Proofs.MvPolynomial.MvpolySubmoduleLinearMapIff5
import Proofs.MvPolynomial.MvpolyLogNnrealLe3
import Proofs.General.Nnreal21
import Proofs.MvPolynomial.MvpolyFinrankSubmodule6
import Proofs.MvPolynomial.MvpolyFinrankSubmoduleLe5
import Proofs.MvPolynomial.MvpolyPrimeNnrealLe4
import Proofs.MvPolynomial.MvpolyPolyAlgHomNeZero
import Proofs.MvPolynomial.MvpolyExpLogLe
import Proofs.MvPolynomial.MvpolySubmodulePrime3
import Proofs.MvPolynomial.MvpolyPrimeFinsetEq5

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10514.AuxNs302
open aux_sym_4249 MvPolynomial aux_sym_5167.E aux_sym_5167.E.AuxNs5223

theorem of_card_lem_99 [AuxNs32] {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k Q : ℕ}
    (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k) (hφ : Fintype.card φ ≤ k) (hn : 0 < n) (hnk : n ≤ k)
    (hL : AuxNs6177 ι κ φ n s k)
    (hF : ∀ x : AuxStruct7 ι φ s k, (listDef_82 ι κ φ n s k x).AuxNs406 → (∀ l, (listDef_82 ι κ φ n s k x).τ l ≤ 1) →
      primeDef_102 (listDef_82 ι κ φ n s k x) Q Q) :
    mvpolyPrimeLogDef_3 ι κ φ n s k ((Q + 1) * AuxNs32.sz k) ((Q + 1) * AuxNs32.sz k) := by
  intro J pl w g τ γ M aux_sym_5952 hτ aux_sym_7039 hM h_step_19980
  have hs := hL.le
  have aux_sym_6640 : 1 ≤ k := le_trans hn hnk
  obtain ⟨hk, hwf⟩ := aux_lem_30933 ι κ φ n s k hι hκ hφ hn hnk hL
  have h_step_44336 : 1 ≤ AuxNs32.sz k := le_trans aux_sym_6640 hk.le
  have h_step_15765 : (0 : ℝ) < J :=
    lt_of_lt_of_le (by exact_mod_cast Nat.mul_pos (Nat.succ_pos _) h_step_44336) aux_sym_5952
  obtain ⟨x, hA, hG, -⟩ := aux_lem_10575 ι φ s k hι hφ aux_sym_6640 hs g τ γ (fun j f => aux_sym_17 (w j f) / J) hτ
    (fun j hj => ⟨fun f => ⟨((aux_sym_7039 j hj).1 f).1, div_nonneg (Real.log_nonneg (le_max_left _ _)) h_step_15765.le, by
      rw [div_le_iff₀ h_step_15765]; linarith [((aux_sym_7039 j hj).1 f).2.2.2]⟩, (aux_sym_7039 j hj).2.2.1, (aux_sym_7039 j hj).2.2.2⟩)
  have hM' : aux_sym_17 M ≤ ((listDef_82 ι κ φ n s k x).k : ℝ) * J :=
    h_step_19980.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk.le) h_step_15765.le)
  have h_step_35628 : (Q : ℝ) ≤ J := by
    refine le_trans ?_ aux_sym_5952
    exact_mod_cast (show Q ≤ (Q + 1) * AuxNs32.sz k from le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ h_step_44336))
  obtain ⟨q, hq, h_step_44009, aux_sym_5010, aux_sym_3246⟩ := hF x (hwf x) (aux_lem_2356 ι κ φ n s k x aux_sym_6640) J h_step_35628 M hM hM'
  refine ⟨q, hq, h_step_44009, aux_sym_5010, ?_⟩
  intro y e ρ h_step_25185 hρ h_step_16510
  obtain ⟨p, hp, N, h_step_3452, hkp, h_step_47642, aux_sym_4271, h_step_52211⟩ := aux_sym_3246 _ _
    (aux_lem_29615 aux_lem_5042 ι κ φ n s k hι hκ hφ hn hnk hL Q J pl w g τ γ M q y e ρ x aux_sym_5952 hτ
      (fun j hj => ⟨(aux_sym_7039 j hj).1, (aux_sym_7039 j hj).2.1⟩) h_step_44009 h_step_25185 (fun i => (hρ i).1) h_step_16510 hA)
  refine ⟨p, hp, h_step_3452, lt_trans hk hkp, ?_⟩
  intro z hz
  have hpq : ¬ (p : ℤ) ∣ q := fun h => h_step_3452 (Dvd.dvd.mul_right h M)
  obtain ⟨hrep, aux_sym_2075⟩ := aux_lem_13787 ι κ φ n s k pl w y e ρ q p z hp.out hpq (fun i => (hρ i).2) h_step_16510 hz
  exact aux_lem_2712 aux_sym_173 aux_lem_8818 aux_lem_2402 aux_decl_363 (aux_lem_31437 aux_lem_2402 aux_lem_32573 aux_lem_1880 aux_lem_16457 aux_lem_26961 aux_lem_18418) aux_sym_6475 ι κ φ n s k hι hκ hφ hn hnk hL z ρ (fun j f => X (pl j f)) g τ γ x p N
    (aux_sym_5721 (s := s) (k := k) n z ρ (fun j f => X (pl j f))) (fun v l => aux_sym_17 (mvpolyDef_204 (s := s) (k := k) n y w ρ pl v l) / J)
    (fun i f => aux_sym_17 (w i f) / J)
    (fun c => ⟨(hρ c).1.1, aux_sym_2075 c⟩) (fun j _ f => by rw [totalDegree_X]; exact aux_sym_6640) hkp h_step_47642 aux_sym_4271
    (fun _ _ => Int.ModEq.refl _) (fun _ _ => rfl) hG (h_step_52211 _ hrep) hA

end aux_sym_5167.aux_sym_10514.AuxNs302
