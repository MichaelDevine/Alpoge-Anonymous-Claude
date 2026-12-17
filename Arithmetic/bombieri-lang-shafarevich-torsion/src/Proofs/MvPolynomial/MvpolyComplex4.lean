import Proofs.MvPolynomial.MvpolyComplex2
import Proofs.MvPolynomial.MvpolyComplexFinset3
import Proofs.MvPolynomial.MvpolyMatrixComplex47

set_option autoImplicit false
noncomputable section
namespace aux_sym_7646.C
open MvPolynomial aux_sym_4970 aux_sym_4970.AuxStruct245 aux_sym_4970.MvpolyComplexNs9 aux_sym_4033.aux_sym_7037.aux_sym_10384 aux_sym_7646.E
attribute [local irreducible] evalProdDef_2 mvpolyEvalDef_6 mvpolyEvalSumDef sumDef_42 optionEvalDef_3 auxDef_76 AuxStruct101 aux_sym_10420 aux_sym_6188 aux_sym_3715 aux_sym_2464 aux_sym_4950 AuxStruct54 aux_sym_6522 aux_sym_328

theorem aux_lem_1629 : AuxStruct91 → auxDef_13483 → complexDef_557 → complexDef_353 → auxDef_1988 complexDef_628 := by
  intro o gt ce bi Γ D k hs hN hn hd ha hb he hT hk hG hy hg E hE
  have K : AuxStruct41 := o.toLogStruct8.toAuxStruct41
  have y := aux_sym_7006 K hN
  have s1 : aux_sym_4937 Γ fun z => (D z).s + 1 := aux_lem_11114 K hs (aux_sym_2745 1)
  have n1 : aux_sym_4937 Γ fun z => (D z).n + 1 := aux_lem_11114 K hn (aux_sym_2745 1)
  have hc : aux_sym_4937 Γ fun z => (D z).N - ((D z).n + 1) := aux_lem_20048 K hN n1
  have aux_sym_8307 := aux_sym_7006 K s1
  have aux_sym_6521 := aux_sym_7006 K hT
  have a1 := aux_sym_5420 K (aux_sym_10707 K (aux_sym_2745 1) ha) (aux_sym_10707 K n1 hN)
  have sz := (o.fld_889.1 Γ _ aux_sym_6521).1 (fun z => (D z).y) hy
  have m := aux_lem_409 K Γ fun z => Fin ((D z).s + 1)
  have q := fun Z b aux_sym_5944 hb => (o.fld_889.1 (Γ.aux_sym_9982 fun z => Fin ((D z).s + 1)) _ (aux_sym_9633 K m y)).2 Z (fun z => (D z.1).G z.2) b aux_sym_5944 hG hb
  have a2 := aux_lem_13111 K aux_sym_8307 (q (fun _ => Set.univ) (fun z => (D z.1).d) (aux_sym_3149.complex_mem_lem_81 K _) (aux_sym_4826 K m hd :)).2.2.1
  have a3 := aux_sym_6763.aux_le_lem_7224 K hk (Φ := fun z e => evalProdDef_2 ((D z).N - ((D z).n + 1)) (D z).d e (D z).G) fun Δ σ c e aux_sym_7719 =>
    (o.fld_716 Δ _ (aux_sym_9633 K c aux_sym_8307) (fun b => (D (σ b)).N) (fun b => (D (σ b)).G) (aux_sym_4826 K c hN :) (aux_sym_3149.aux_sym_1208 K c (G := fun z => (D z).G) hG :)
      (fun b => (D (σ b)).N - ((D (σ b)).n + 1)) (fun b => (D (σ b)).d) e (aux_sym_4826 K c hc :) (aux_sym_4826 K c hd :) aux_sym_7719).1
  have g := gt Γ _ aux_sym_8307 (fun z => (D z).N) (fun z => (D z).G) hN hG (fun z => (D z).n) (fun z => (D z).d) fun z => (D z).a
  have aux_sym_6438 := (g k hn hd ha hk).1
  have aux_sym_6135 := (g (fun z => (D z).e) hn hd ha he).2
  have aux_sym_1912 := aux_lem_13111 K aux_sym_8307 (q (fun z => aux_sym_6188 (D z.1).y) (fun z => (D z.1).e)
    (pS K m (S := fun z => {u : Unit → ℂ | u () ∈ aux_sym_6188 (D z).y}) sz :) (aux_sym_4826 K m he :)).2.1
  have sg := (o.fld_251.2 Γ _ aux_sym_8307 (fun z => (D z).N) (fun z => (D z).G) hN hG).2 _ hc
  have aux_sym_569 := aux_sym_6838 K aux_sym_8307 (aux_sym_10172 K (aux_sym_4196 K aux_sym_8307 hc) (aux_sym_4196 K y hc))
  have a7 := aux_sym_5436 K y (Φ := fun z l => auxDef_76 (aux_sym_6188 (D z).y) (D z).e (aux_sym_10420 ((D z).N - ((D z).n + 1)) (D z).G) (X l ^ (D z).e)) fun Δ σ c l hl => by
    have p := o.fld_251.1 Δ _ (aux_sym_9633 K c y)
    have x := p.1 l hl
    exact o.fld_889.2.1 Δ _ (aux_sym_9633 K c aux_sym_569) (fun b => (D (σ b)).N) (fun b => aux_sym_10420 ((D (σ b)).N - ((D (σ b)).n + 1)) (D (σ b)).G) (aux_sym_4826 K c hN :)
      (aux_sym_3149.aux_sym_1208 K c (G := fun z => aux_sym_10420 ((D z).N - ((D z).n + 1)) (D z).G) sg :) (fun b => aux_sym_6188 (D (σ b)).y) (fun b => (D (σ b)).e)
      (fun b => X (l b) ^ (D (σ b)).e) (pS K c (S := fun z => {u : Unit → ℂ | u () ∈ aux_sym_6188 (D z).y}) sz :) (aux_sym_4826 K c he :)
      ((p.2.2.1 _ _ x x).2.2.2.1 (fun b => (D (σ b)).e) (aux_sym_4826 K c he :))
  have aux_sym_10581 := aux_sym_1504 K hk (Φ := fun z p => ∃ τ : Fin p → ℂ, sumDef_42 (E z) (k z) (D z).y τ ∧ optionEvalDef_3 (D z).n (k z) (D z).G (D z).y τ)
    fun Δ σ c p hp => aux_sym_1878 K (aux_sym_7006 K hp) (Φ := fun b τ => sumDef_42 (E (σ b)) (k (σ b)) (D (σ b)).y τ ∧
      optionEvalDef_3 (D (σ b)).n (k (σ b)) (D (σ b)).G (D (σ b)).y τ) fun Θ ρ c' τ hτ => by
      have u := aux_decl_406 K c c'
      have v := aux_sym_1632 K u (x := fun z => (D z).y) hy
      have p' := aux_sym_4826 K c' hp
      exact aux_sym_5420 K (ce Θ _ (aux_sym_9633 K u aux_sym_6521) (fun b => E (σ (ρ b))) (fun b => k (σ (ρ b))) (fun b => p (ρ b)) (fun b => (D (σ (ρ b))).y) τ (aux_sym_4826 K u hE :)
        (aux_sym_4826 K u hk :) p' v hτ) (bi Θ (fun b => D (σ (ρ b))) (fun b => k (σ (ρ b))) (aux_sym_4826 K u hs :) (aux_sym_4826 K u hN :) (aux_sym_4826 K u hn :) (aux_sym_4826 K u hd :)
        (aux_sym_4826 K u ha :) (aux_sym_4826 K u hb :) (aux_sym_4826 K u he :) (aux_sym_4826 K u hT :) (aux_sym_4826 K u hk :) (aux_sym_3149.aux_sym_1208 K u (G := fun z => (D z).G) hG :) v
        (aux_sym_1632 K u (x := fun z (w : Fin (D z).N × Fin (D z).N) => (D z).g w.1 w.2) hg :) (fun b => p (ρ b)) τ p' hτ)
  exact aux_decl_314 (aux_decl_375 K a1 (aux_decl_375 K a2 (aux_decl_375 K a3 (aux_decl_375 K aux_sym_6438 (aux_decl_375 K aux_sym_6135 (aux_decl_375 K (aux_sym_5420 K aux_sym_1912 a7) aux_sym_10581)))))) fun _ => Iff.rfl
end aux_sym_7646.C
