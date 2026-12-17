import Proofs.MvPolynomial.MvpolyMatrixDet56
import Proofs.MvPolynomial.MvpolyMatrixComplex47

set_option autoImplicit false
namespace aux_sym_7646.E
open MvPolynomial aux_sym_4970.AuxStruct245 aux_sym_4970.MvpolyComplexNs9 aux_sym_4033 aux_sym_4033.aux_sym_7037.aux_sym_10384 aux_sym_6763

theorem MvpolyComplexNs16.den (K : AuxStruct41) (val : aux_sym_7037.complexDef_230) (aux_sym_425 : auxDef_10350) {Γ : AuxStruct232} (D : Γ.α → AuxStruct249) {k : Γ.α → ℕ} {u : Γ.α → ℂ} (hs : aux_sym_4937 Γ fun z => (D z).s) (hN : aux_sym_4937 Γ fun z => (D z).N)
    (hn : aux_sym_4937 Γ fun z => (D z).n) (ha : aux_sym_4937 Γ fun z => (D z).a) (hb : aux_sym_4937 Γ fun z => (D z).b) (hT : aux_sym_4937 Γ fun z => (D z).T) (hk : aux_sym_4937 Γ k) (hG : aux_sym_8188 Γ fun z => (D z).G)
    (hy : aux_sym_3583 Γ fun z => (D z).y) (hu : aux_sym_2464 Γ u) : aux_sym_4950 Γ fun z => u z ≠ 0 ∧ aux_sym_7037.Val (k z) (D z).y (u z) ∧
      (∃ e' ≤ k z, ∃ γ, sumDef_141 {t | aux_sym_7037.Val (k z) (D z).y (u z * t)} (D z).n (D z).a (D z).b (k z) e' (D z).G γ) ∧ matrixEvalDef {t | aux_sym_7037.Val (k z) (D z).y (u z * t)} (k z) (D z).G := by
  have J := aux_sym_7006 K (aux_decl_399 K hs)
  have T := aux_sym_7006 K hT
  have w := aux_sym_5312 K Γ fun _ => Unit
  have aux_sym_5944 : aux_sym_1601 Γ fun z => {t | aux_sym_7037.Val (k z) (D z).y (u z * t)} :=
    (val _ _ (aux_sym_9633 K w T) (fun z => k z.1) (fun z => (D z.1).y) (fun z => u z.1 * z.2 ()) (aux_sym_4826 K w hk) (aux_sym_1632 K w hy :) (aux_sym_255 K (aux_sym_5665 K w hu) (aux_decl_227 K Γ))).1
  obtain ⟨Z, e⟩ : ∃ Z : Γ.α → Set ℂ, ∀ z, {t | aux_sym_7037.Val (k z) (D z).y (u z * t)} = Z z := ⟨_, fun _ => rfl⟩
  simp only [e] at aux_sym_5944 ⊢
  have h1 := (val Γ _ T k (fun z => (D z).y) u hk hy hu).1
  have h2 := aux_sym_1504 K hk (Φ := fun z e' => ∃ γ, sumDef_141 (Z z) (D z).n (D z).a (D z).b (k z) e' (D z).G γ) fun Δ σ m e' he =>
    aux_sym_425 Δ _ (aux_sym_9633 K m J) _ (fun b => (D (σ b)).G) (aux_sym_4826 K m hN) (of_mvpoly_complex_lem_7 K (fun z => (D z).G) m hG) (fun b => Z (σ b)) _ _ _ _ _ (pS K m aux_sym_5944 :) (aux_sym_4826 K m hn) (aux_sym_4826 K m ha) (aux_sym_4826 K m hb) (aux_sym_4826 K m hk) he
  have h3 := aux_sym_8060 K J hN (fun z => (D z).G) hG (fun z t => aux_sym_87 (Z z) (k z) t) fun Δ σ m t ht => aux_sym_176 K (Z := fun b => Z (σ b)) (pS K m aux_sym_5944 :) (aux_sym_4826 K m hk) ht
  exact (aux_sym_5420 K (aux_decl_457 K hu) (aux_sym_5420 K h1 (aux_sym_5420 K h2 h3)) :)

theorem aux_lem_7140 : LogStruct8 → mvpolyComplexCoeffDef_10 → mvpolyMatrixDetDef_26 → auxDef_11992 → auxDef_10350 → auxDef_1988 auxDef_12402 := by
  intro f mem _ aux_sym_3431 aux_sym_425 Γ D k hs hN hn hd ha hb he hT hk hG hy hg E _
  have K := f.toAuxStruct41
  have h1 := aux_sym_3431 Γ D k hs hN hn hd ha hb he hT hk hG hy hg
  have en := (mem.1 Γ _ (aux_sym_7006 K hT)).1 (fun z => (D z).y) hy
  have h2 := aux_sym_5436 K (aux_sym_7006 K (aux_decl_399 K hs)) (Φ := fun z j => AuxStruct101 (aux_sym_6188 (D z).y) (D z).d ((D z).G j)) fun Θ τ m j hj =>
    ((mem.1 Θ _ (aux_sym_9633 K m (aux_sym_7006 K hN))).2 (fun b => aux_sym_6188 (D (τ b)).y) _ _ (pS K m en :) (aux_sym_1208 K (fun z => (D z).G) m hG hj) (aux_sym_4826 K m hd)).2.1
  have h3 := aux_sym_10735 K (Φ := fun z u => u ≠ 0 ∧ aux_sym_7037.Val (k z) (D z).y u ∧ (∃ e' ≤ k z, ∃ γ, sumDef_141 {t | aux_sym_7037.Val (k z) (D z).y (u * t)} (D z).n (D z).a (D z).b (k z) e' (D z).G γ) ∧
    matrixEvalDef {t | aux_sym_7037.Val (k z) (D z).y (u * t)} (k z) (D z).G) fun Δ σ m u hu => MvpolyComplexNs16.den K f.fld_1182 aux_sym_425 (fun b => D (σ b)) (aux_sym_4826 K m hs :) (aux_sym_4826 K m hN :) (aux_sym_4826 K m hn :) (aux_sym_4826 K m ha :) (aux_sym_4826 K m hb :)
      (aux_sym_4826 K m hT :) (aux_sym_4826 K m hk) (of_mvpoly_complex_lem_7 K (fun z => (D z).G) m hG) (aux_sym_1632 K m hy :) hu
  exact (aux_decl_375 K h1 (aux_decl_375 K h2 h3) :)
end aux_sym_7646.E
