import Proofs.ZMod.ZmodPrimeEval
import Proofs.General.AuxModule146
import Proofs.General.ListSumLe
import Proofs.General.ListSum
import Proofs.Finset.FinsetCardListIff
import Proofs.Finset.NnrealFinsetCardLe8
import Proofs.Finset.FinsetListSumLe2

namespace aux_sym_5167.aux_sym_10058
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_5167.E aux_sym_5167.E.AuxNs3967
open aux_sym_4249.AuxNs4096 (aux_sym_7815 AuxStruct286)
open aux_sym_4249.AuxNs4096.AuxNs5507 (aux_decl_877)

variable {T : AuxNs4834} {s : AuxStruct286} {m : ℕ} {dp : T.V → T.ι → ℝ} {w : ℕ} {ε : ℝ} {p : ℕ}
  [Fact p.Prime] {W : aux_sym_1256.zmodPrimeDef_17 p} {A : Type} [Fintype A]

theorem le_of_zmod_eval_lem (L : AuxNs1724 T s m dp w ε) (hH : AuxNs327 T s m) (hε : 0 ≤ ε)
    (hw : 35 * m ^ 3 ≤ w) (ξ : matrixZmodNnrealDef_2 W T.n) (Z : A → aux_sym_1797 → ZMod (p ^ T.n))
    (wr : G.AuxStruct196 T.dep → A → AuxNs265 p) (σ : ℝ) (Y : T.V → T.ι → AuxNs265 p) (hY : Y T.o = 0)
    (h_step_51779 : ∀ x ∈ aux_sym_4681 T s, |AuxStruct315.val (x.eval L.val) -
      AuxStruct315.val ((x.map (G.AuxNs470.map fun v : aux_sym_3628 T => Y v.1)).eval (auxDef_2123 ξ Z wr σ))| ≤
        aux_decl_877 x * ε) :
    ∀ r ∈ T.rules,
      |AuxStruct315.rel (L.ev T true r.S) (L.ev T false (r.K T.o)) -
          AuxStruct315.rel (evalDef_33 ξ Z wr σ s Y r.S) (evalDef_33 ξ Z wr σ s Y (r.K T.o))| ≤
        2 * (w * ε) ∧
      ∀ f ∈ r.pl, |AuxStruct315.rel (L.ev T true r.S) (L.ev T false f.P) -
          AuxStruct315.rel (evalDef_33 ξ Z wr σ s Y r.S) (evalDef_33 ξ Z wr σ s Y f.P)| ≤ 2 * (w * ε) ∧
        |AuxStruct315.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))) -
          AuxStruct315.rel (evalDef_33 ξ Z wr σ s Y r.S)
            (evalDef_33 ξ Z wr σ s Y (.atom (.t r.z {f.ϖ} r.θ)))| ≤ 2 * (w * ε) := by
  obtain ⟨hsize, -, h_step_21135⟩ := aux_sym_8188.aux_lem_33057 aux_lem_25386 aux_lem_1814 aux_lem_1042 aux_lem_28000 aux_sym_8188.aux_lem_27814 T s m hH
  have aux_sym_2965 : ∀ x ∈ aux_sym_4681 T s, (aux_decl_877 x : ℝ) * ε ≤ w * ε := fun x hx =>
    mul_le_mul_of_nonneg_right (by exact_mod_cast (hsize x hx).2.trans hw) hε
  have key : ∀ (b b' : Bool) (u u' : aux_sym_7815 (AuxNs4792 T.ι T.V)), up T s b u ∈ aux_sym_4681 T s →
      (up T s b u ⊓ up T s b' u') ∈ aux_sym_4681 T s →
      |AuxStruct315.rel (L.ev T b u) (L.ev T b' u') -
          AuxStruct315.rel (evalDef_33 ξ Z wr σ s Y u) (evalDef_33 ξ Z wr σ s Y u')| ≤ 2 * (w * ε) := by
    intro b b' u u' h₁ h₂
    rw [eval_of_zmod_lem ξ Z wr σ s Y hY b u, eval_of_zmod_lem ξ Z wr σ s Y hY b' u']
    exact (aux_lem_15011 _ _ _ _ (w * ε) (w * ε) ((h_step_51779 _ h₁).trans (aux_sym_2965 _ h₁))
      ((h_step_51779 _ h₂).trans (aux_sym_2965 _ h₂))).trans_eq (two_mul _).symm
  intro r hr
  obtain ⟨hS, hK, aux_sym_7039⟩ := h_step_21135 r hr
  exact ⟨key _ _ _ _ hS hK, fun f hf => ⟨key _ _ _ _ hS (aux_sym_7039 f hf).1, key _ _ _ _ hS (aux_sym_7039 f hf).2⟩⟩

end aux_sym_5167.aux_sym_10058
