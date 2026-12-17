module
public import Proofs.Measure.MeasureIntegralZmod17
import Proofs.ZMod.ZmodPrime3
import Proofs.ZMod.ZmodPrimeNnreal48
import Proofs.Measure.MeasureTendstoNhdsEqZero3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.AuxNs4096
open _root_.aux_sym_4249
open aux_sym_10020 aux_sym_1256
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {D : AuxNs413 W} [W.IsDense] (S : aux_sym_10109 D) {γ : ℝ → ℝ≥0}
  {n i j j' : ℕ}
namespace aux_sym_10109

private theorem zmod_lem_3 (hγ : aux_sym_8188 p γ) (hj : j ≤ n) (hj' : j' ≤ n) (h : j ≤ j' + i) :
    AuxNs4970.AuxStruct242 ((p : ZMod (p ^ n)) ^ i) (S.G γ n j) (S.G γ n j') := by
  induction i generalizing j' with
  | zero => simpa using S.sh γ n j j' 0 hγ hj hj' (by simpa using h)
  | succ i ih =>
    have hk : min (j' + 1) n ≤ n := min_le_right _ _
    have low := ih hk (by omega)
    rw [pow_succ]
    exact AuxNs783.of_zmod_lem_3 (S.aux_sym_10068 hγ hj) (S.aux_sym_10068 hγ hk) (S.aux_sym_10068 hγ hj').eqv low
      (by simpa using S.sh γ n _ j' 1 hγ hk hj' (by simp))

theorem zmod_lem_141 (hγ : aux_sym_8188 p γ) (hj : j ≤ n) (hj' : j' ≤ n) (h : j ≤ j' + i) (χ : ZMod (p ^ n)) :
    AuxNs4970.AuxStruct242 ((p : ZMod (p ^ n)) ^ i * χ) (S.G γ n j) (S.G γ n j') :=
  (S.zmod_lem_3 hγ hj hj' h).mul χ

theorem eq_of_zmod_lem_143 (hγ : aux_sym_8188 p γ) (hj : j + 1 ≤ n) {E : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 E) :
    aux_decl_921 (aux_sym_27 p j ∘ E) (S.G γ n (j + 1) E) = S.G γ n j E := by
  have hL : AuxNs2909 (aux_sym_27 p (j + 1) ∘ E) := hE.comp (zmod_lem_146 hj)
  have aux_sym_8976 : aux_sym_27 p j ∘ (aux_sym_27 p (j + 1) ∘ E) = aux_sym_27 p j ∘ E :=
    funext fun ω => aux_sym_7056 j.le_succ hj (E ω)
  have le := AuxNs783.aux_le_lem_5970 (D := D) (γ := fun _ => γ) (fun _ => hγ.1) hL
    ((S.aux_sym_2841 γ (j + 1) hγ).eqv.aux_sym_35 hL) (S.aux_sym_3679 γ (j + 1) _ hγ hL)
  rw [aux_sym_8976, ← (S.aux_sym_3679 γ j _ hγ (hE.comp (zmod_lem_146 (by omega)))).aux_decl_3.2.1] at le
  have ge := (dist_le_lem_121 (aux_lem_5172 (X := W.M.F) (aux_sym_27 p j ∘ E)).1 (aux_lem_5172 _).2
    (S.G γ n (j + 1) E)).2.2.1 _ (S.aux_lem_10548 hγ (by omega) hE)
  have gram := S.gram γ γ n (j + 1) j E hγ hγ hj (by omega) hE
  have sq := S.gram γ γ n j j E hγ hγ (by omega) (by omega) hE
  rw [min_eq_right j.le_succ] at gram
  exact AuxNs1266.aux_eq_lem_10541 le (by rw [← aux_sym_2604, sq, min_self, ← gram]; exact ge)

end aux_sym_10109
end aux_sym_4249.aux_sym_6157.aux_sym_4249.AuxNs4096
