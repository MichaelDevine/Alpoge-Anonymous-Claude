import Proofs.MvPolynomial.MvpolyMatrixDet56
import Proofs.MvPolynomial.MvpolyMatrixComplex47

set_option autoImplicit false
namespace aux_sym_7646.E
open MvPolynomial aux_sym_4970.AuxStruct245 aux_sym_4970.MvpolyComplexNs9 aux_sym_4033.aux_sym_7037.aux_sym_10384 aux_sym_6763

theorem aux_sym_6763.aux_sym_7138 (K : AuxStruct41) (mem : mvpolyComplexCoeffDef_10) (aux_sym_5331 : mvpolyMatrixDetDef_26) (aux_sym_3187 : matrixComplexDef_20) (can : auxDef_4234) (aux_sym_4101 : auxDef_1380) {Γ : AuxStruct232} (D : Γ.α → AuxStruct249) {e : Γ.α → ℕ} (hs : aux_sym_4937 Γ fun z => (D z).s)
    (hN : aux_sym_4937 Γ fun z => (D z).N) (hn : aux_sym_4937 Γ fun z => (D z).n) (hd : aux_sym_4937 Γ fun z => (D z).d) (ha : aux_sym_4937 Γ fun z => (D z).a) (hb : aux_sym_4937 Γ fun z => (D z).b) (he : aux_sym_4937 Γ e)
    (hG : aux_sym_8188 Γ fun z => (D z).G) : aux_sym_4950 Γ fun z => aux_sym_49 (D z).n (D z).d (D z).a (D z).b (e z) (D z).G := by
  have J := aux_sym_7006 K (aux_decl_399 K hs)
  have V := aux_sym_7006 K hN
  have c := aux_lem_20048 K hN (aux_decl_399 K hn)
  have s := aux_sym_4101 Γ _ J _ (fun z => (D z).G) hN hG _ _ _ c hd he
  have h1 := aux_sym_5420 K (aux_sym_10707 K (aux_sym_2745 1) hd) (aux_sym_10707 K (aux_decl_399 K hn) hN)
  have h2 := aux_sym_5436 K J (Φ := fun z j => ((D z).G j).IsHomogeneous (D z).d) fun Θ τ m j hj =>
    ((mem.1 Θ _ (aux_sym_9633 K m V)).2 (fun _ => Set.univ) _ _ (complex_mem_lem_43 K Θ) (aux_sym_1208 K (fun z => (D z).G) m hG hj) (aux_sym_4826 K m hd)).2.2.1
  have h3 := ((aux_sym_3187 Γ _ _ hs hN).2 _ ((aux_sym_3187 Γ _ _ hs hN).1 (fun z => (D z).G) hG)).2.2
  have sg := (aux_sym_5331.2 Γ _ J _ (fun z => (D z).G) hN hG).2 _ c
  have h4 := aux_sym_5436 K V (Φ := fun z l => auxDef_76 Set.univ (e z) (aux_sym_10420 ((D z).N - ((D z).n + 1)) (D z).G) (X l ^ e z)) fun Θ τ m l hl => by
    have x := (aux_sym_5331.1 Θ _ (aux_sym_9633 K m V)).1 l hl
    exact mem.2.1 Θ _ (aux_sym_9633 K m (aux_sym_6838 K J (aux_sym_10172 K (aux_sym_4196 K J c) (aux_sym_4196 K V c)))) _ (fun b => aux_sym_10420 ((D (τ b)).N - ((D (τ b)).n + 1)) (D (τ b)).G) (aux_sym_4826 K m hN)
      (of_mvpoly_complex_lem_7 K (fun z => aux_sym_10420 ((D z).N - ((D z).n + 1)) (D z).G) m sg) (fun _ => Set.univ) _ _ (complex_mem_lem_43 K Θ) (aux_sym_4826 K m he) (((aux_sym_5331.1 Θ _ (aux_sym_9633 K m V)).2.2.1 _ _ x x).2.2.2.1 _ (aux_sym_4826 K m he))
  have h5 := can Γ _ J _ (fun z => (D z).G) hN hG _ _ _ _ hn ha hb he
  exact (aux_sym_5420 K h1 (aux_sym_5420 K h2 (aux_sym_5420 K h3 (aux_sym_5420 K s.1 (aux_sym_5420 K s.2 (aux_decl_375 K h4 h5))))) :)

theorem aux_lem_25564 : LogStruct8 → mvpolyComplexCoeffDef_10 → mvpolyMatrixDetDef_26 → matrixComplexDef_20 → auxDef_4234 → auxDef_1380 → auxDef_11992 := by
  intro f mem aux_sym_5331 aux_sym_3187 can aux_sym_4101 Γ D k hs hN hn hd ha hb _ _ hk hG _ _
  have K := f.toAuxStruct41
  exact aux_le_lem_7224 K hk (Φ := fun z e => aux_sym_49 (D z).n (D z).d (D z).a (D z).b e (D z).G) fun Δ σ m e he => aux_sym_6763.aux_sym_7138 K mem aux_sym_5331 aux_sym_3187 can aux_sym_4101 (fun b => D (σ b)) (aux_sym_4826 K m hs :) (aux_sym_4826 K m hN :)
    (aux_sym_4826 K m hn :) (aux_sym_4826 K m hd :) (aux_sym_4826 K m ha :) (aux_sym_4826 K m hb :) he (of_mvpoly_complex_lem_7 K (fun z => (D z).G) m hG)
end aux_sym_7646.E
