module
public import Proofs.Measure.MeasureZmodPrime47
import Proofs.ZMod.ZmodPrime
import Proofs.ZMod.ZmodPrimeNnreal8
import Proofs.Measure.MeasureTendstoNhdsEqZero

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096
open aux_sym_10020 aux_sym_1256
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {D : AuxNs413 W} [W.IsDense] (S : aux_sym_10109 D) {γ : ℝ → ℝ≥0}
  {n i j j' : ℕ}
namespace aux_sym_10109

private theorem zmod_lem_3 (hγ : aux_sym_8188 p γ) (hj : j ≤ n) (hj' : j' ≤ n) (h : j ≤ j' + i) :
    AuxNs4970.AuxStruct242 ((p : ZMod (p ^ n)) ^ i) (S.G γ n j) (S.G γ n j') := by
  induction i generalizing j' with
  | zero => exact S.sh γ n j j' 0 hγ hj hj' h
  | succ i ih =>
    rw [pow_succ]
    rcases le_or_gt j (j' + i) with le | lt
    · exact (ih hj' le).mul p
    · have mid : j' + 1 ≤ n := by omega
      have step : AuxNs4970.AuxStruct242 ((p : ZMod (p ^ n)) ^ 1) (S.G γ n (j' + 1)) (S.G γ n j') :=
        S.sh γ n (j' + 1) j' 1 hγ mid hj' le_rfl
      rw [pow_one] at step
      exact AuxNs783.of_zmod_lem_3 (S.aux_sym_10068 hγ hj) (S.aux_sym_10068 hγ mid) (S.aux_sym_10068 hγ hj').eqv (ih mid (by omega)) step

theorem zmod_lem_141 (hγ : aux_sym_8188 p γ) (hj : j ≤ n) (hj' : j' ≤ n) (h : j ≤ j' + i) (χ : ZMod (p ^ n)) :
    AuxNs4970.AuxStruct242 ((p : ZMod (p ^ n)) ^ i * χ) (S.G γ n j) (S.G γ n j') := (S.zmod_lem_3 hγ hj hj' h).mul χ

theorem eq_of_zmod_lem_143 (hγ : aux_sym_8188 p γ) (hj : j + 1 ≤ n) {E : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 E) :
    aux_decl_921 (aux_sym_27 p j ∘ E) (S.G γ n (j + 1) E) = S.G γ n j E := by
  have aux_sym_1391 : j ≤ n := j.le_succ.trans hj
  have hL : AuxNs2909 (aux_sym_27 p (j + 1) ∘ E) := hE.comp (zmod_lem_146 hj)
  have low : aux_sym_27 p j ∘ aux_sym_27 p (j + 1) ∘ E = aux_sym_27 p j ∘ E := funext fun ω => aux_sym_7056 j.le_succ hj _
  have upper := AuxNs783.aux_le_lem_5970 (D := D) (fun _ => hγ.1) hL ((S.aux_sym_2841 γ (j + 1) hγ).eqv.aux_sym_35 hL) (S.aux_sym_3679 γ _ _ hγ hL)
  rw [low, ← (S.aux_sym_3679 γ j _ hγ (hE.comp (zmod_lem_146 aux_sym_1391))).aux_decl_3.2.1] at upper
  have lower := (dist_le_lem_121 (aux_lem_5172 _).1 (aux_lem_5172 _).2 (S.G γ n (j + 1) E)).2.2.1 _ (S.aux_lem_10548 hγ aux_sym_1391 hE)
  have sq := S.gram γ γ n _ _ E hγ hγ aux_sym_1391 aux_sym_1391 hE
  rw [min_self, aux_sym_2604] at sq
  rw [S.gram γ γ n _ _ E hγ hγ hj aux_sym_1391 hE, min_eq_right j.le_succ, ← sq] at lower
  exact AuxNs1266.aux_eq_lem_10541 upper lower

end aux_sym_10109
end aux_sym_4249.AuxNs4096
