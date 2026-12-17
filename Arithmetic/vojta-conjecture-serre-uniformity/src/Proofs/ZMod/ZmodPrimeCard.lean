import Proofs.ZMod.ZmodPrimeEvalLe
import Proofs.General.ListEvalSumLe
import Proofs.General.CardEqZero
import Proofs.General.EvalLe
import Proofs.General.Eval
import Proofs.Finset.NnrealFinsetCardLe8
import Proofs.Finset.FinsetCardListIff
import Proofs.Finset.FinsetListEvalLe
import Proofs.General.ListEvalLe
import Proofs.Finset.FinsetListSumLe2
import Proofs.General.ListLe

namespace aux_sym_5167.aux_sym_10058
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_5167.E aux_sym_5167.E.AuxNs3967
open aux_sym_4249.AuxNs4096 (AuxStruct286)
open aux_sym_4249.AuxNs4096.AuxNs5507 (aux_decl_877)

variable {T : AuxNs4834} {s : AuxStruct286} {m : ℕ} {dp : T.V → T.ι → ℝ} {p : ℕ} [Fact p.Prime]
  {W : aux_sym_1256.zmodPrimeDef_17 p} {A : Type} [Fintype A]

theorem of_zmod_eval_lem (L : AuxNs1724 T s m dp (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)))
    (hH : AuxNs327 T s m) (aux_sym_4142 : ∀ r ∈ T.rules, ∀ f ∈ r.pl, 0 ≤ dp r.z f.ϖ ∧ dp r.z f.ϖ ≤ 1)
    (ξ : matrixZmodNnrealDef_2 W T.n) (Z : A → aux_sym_1797 → ZMod (p ^ T.n)) (wr : G.AuxStruct196 T.dep → A → AuxNs265 p) (σ : ℝ)
    (Y : T.V → T.ι → AuxNs265 p) (hY : Y T.o = 0)
    (h_step_51779 : ∀ x ∈ aux_sym_4681 T s, |AuxStruct315.val (x.eval L.val) -
      AuxStruct315.val ((x.map (G.AuxNs470.map fun v : aux_sym_3628 T => Y v.1)).eval (auxDef_2123 ξ Z wr σ))| ≤
        aux_decl_877 x * (1 / (1200 * (m : ℝ) ^ 6))) :
    E.sumDef_13 T (fun x x' => AuxStruct315.rel (evalDef_33 ξ Z wr σ s Y x) (evalDef_33 ξ Z wr σ s Y x'))
      dp (1 / m) := by
  have hε : (0 : ℝ) ≤ (1 / (1200 * (m : ℝ) ^ 6)) := by positivity
  have hw : 14 * m ^ 3 ≤ 35 * m ^ 3 := Nat.mul_le_mul_right _ (by norm_num)
  have h_step_9421 := aux_sym_8188.aux_lem_27313 aux_sym_8188.aux_lem_24845
  have h_step_23767 := aux_lem_19554 h_step_9421 aux_lem_21708 aux_lem_1042 aux_lem_1814 aux_lem_25386 aux_lem_28000 aux_sym_8188.aux_lem_27814
  have hPl := aux_lem_14196 h_step_9421 h_step_23767 aux_lem_1814 aux_lem_1042 aux_lem_25386 aux_lem_28000 aux_sym_8188.aux_lem_27814 aux_sym_8188.aux_lem_18170
  have hR := aux_lem_11094 hPl aux_sym_8188.aux_lem_24845 aux_lem_1814 aux_lem_1042 aux_lem_25386 aux_sym_8188.aux_lem_10636
    aux_sym_8188.aux_lem_17978 aux_lem_28000 aux_sym_8188.aux_lem_27814 aux_sym_8188.aux_lem_18170
  have hrd := le_of_zmod_eval_lem L hH hε le_rfl ξ Z wr σ Y hY h_step_51779
  obtain ⟨-, -, hk⟩ := hH.wf.card
  intro r hr
  have h_step_39066 := hR T s m dp _ _ L hH hε hw r hr
  obtain ⟨-, -, -, h_step_29846, h_step_20840, hlen, aux_sym_7039⟩ := aux_sym_8188.aux_lem_27814 T hH.wf T.k le_rfl r hr
  have hc : ∀ f ∈ r.pl, 0 ≤ dp r.z f.ϖ * f.g ∧ dp r.z f.ϖ * f.g ≤ T.k := by
    intro f hf
    obtain ⟨aux_sym_6653, aux_sym_1538⟩ := aux_sym_4142 r hr f hf
    obtain ⟨hg0, hgk, -⟩ := aux_sym_7039 f hf
    exact ⟨mul_nonneg aux_sym_6653 hg0, (mul_le_mul aux_sym_1538 hgk hg0 zero_le_one).trans_eq (one_mul _)⟩
  obtain ⟨aux_sym_9176, hC⟩ :=
    aux_lem_16589 r.pl (fun f => dp r.z f.ϖ * f.g) T.k T.k hlen (Nat.cast_nonneg _) hc
  obtain ⟨hr1, aux_sym_4352⟩ := hrd r hr
  have ht := aux_lem_30685 r.pl (fun f => dp r.z f.ϖ * f.g)
    (fun f => AuxStruct315.rel (L.ev T true r.S) (L.ev T false f.P))
    (fun f => AuxStruct315.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))
    (fun f => AuxStruct315.rel (evalDef_33 ξ Z wr σ s Y r.S) (evalDef_33 ξ Z wr σ s Y f.P))
    (fun f => AuxStruct315.rel (evalDef_33 ξ Z wr σ s Y r.S)
      (evalDef_33 ξ Z wr σ s Y (.atom (.t r.z {f.ϖ} r.θ))))
    r.γ (AuxStruct315.rel (L.ev T true r.S) (L.ev T false (r.K T.o)))
    (AuxStruct315.rel (evalDef_33 ξ Z wr σ s Y r.S) (evalDef_33 ξ Z wr σ s Y (r.K T.o)))
    (14 * (m : ℝ) * ((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)) / s.N)
    (2 * (((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)))) (by positivity)
    (fun f hf => (hc f hf).1) hr1 aux_sym_4352 h_step_39066
  exact ht.trans (add_le_add le_rfl (aux_decl_862 T.k m _ r.γ s.N hk hH.k hH.aux_sym_1412 aux_sym_9176 hC h_step_29846 h_step_20840))

end aux_sym_5167.aux_sym_10058
