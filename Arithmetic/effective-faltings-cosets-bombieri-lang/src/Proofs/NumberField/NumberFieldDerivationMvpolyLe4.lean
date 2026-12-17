module
public import Proofs.NumberField.NumberFieldMvpolyMatrixEq25
public import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs2938.AuxNs2937
open aux_sym_4157 NumberField MvPolynomial Module Matrix aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.Field aux_sym_5167.V.AuxNs1934

theorem aux_sym_6339 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

theorem aux_sym_6714 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : aux_sym_388 g P) (hg : g ≤ g') :
    aux_sym_388 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem aux_lem_7501 {σ F : Type} [CommRing F] {e e' : ℕ} {t : σ → F} (h : aux_sym_6190 e t) (he : e ≤ e') :
    aux_sym_6190 e' t := by
  obtain ⟨H, h0, hb, hz⟩ := h
  exact ⟨H, h0, aux_sym_6714 hb he, hz⟩

theorem aux_sym_10705 {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K} (h : aux_sym_9536 g y x)
    (hg : g ≤ g') : aux_sym_9536 g' y x :=
  aux_lem_7501 h hg

theorem aux_lem_22205 {σ F : Type} [Field F] [NumberField F] {e e' : ℕ} {r r' : ℝ} {t : σ → F}
    (h : mvpolyDef_257 e r t) (he : e ≤ e') (hr : r ≤ r') : mvpolyDef_257 e' r' t := by
  obtain ⟨H, h0, hd, hc, hz⟩ := h
  exact ⟨H, h0, hd.trans he, fun α => (hc α).trans hr, hz⟩

theorem aux_lem_8730 {τ K : Type} [Field K] {g g' : ℕ} {y : τ → K} {S : Finset K} (h : AuxNs1384 g y S) (hg : g ≤ g') :
    AuxNs1384 g' y S :=
  ⟨h.1.trans hg, fun x hx => aux_sym_10705 (h.2 x hx) hg⟩

theorem aux_lem_32273 {τ K F : Type} [Field K] [Field F] {e e' : ℕ} {y : τ → K} {z : AuxStruct13 K F}
    (h : auxDef_12161 e y z) (he : e' ≤ e) : auxDef_12161 e' y z :=
  fun f hf => h f (aux_sym_10705 hf he)

namespace AuxStruct121
variable (X : AuxStruct121)

theorem aux_sym_7553 {g g' : ℕ} (h : X.AuxNs32 g) (hg : g ≤ g') : X.AuxNs32 g' :=
  ⟨h.indep, h.base, h.top, h.card_le.trans hg,
    ⟨fun j => aux_sym_10705 (h.size.1 j) hg, fun l => aux_sym_10705 (h.size.2.1 l) hg,
      fun i => aux_sym_10705 (h.size.2.2 i) hg⟩⟩

theorem aux_le_lem_1404 {N : ℕ} {J : ℝ} (h : X.AuxNs296 N J) : 0 ≤ J :=
  (Nat.cast_nonneg N).trans h.1

theorem aux_sym_6680 {g g' : ℕ} {J : ℝ} (h : X.aux_sym_7257 g J) (hg : g ≤ g') (aux_sym_5952 : 0 ≤ J) : X.aux_sym_7257 g' J := by
  have hm : (g : ℝ) * J ≤ g' * J := mul_le_mul_of_nonneg_right (by exact_mod_cast hg) aux_sym_5952
  exact ⟨fun l => (h.1 l).trans hm, fun i => (h.2 i).trans hm⟩

theorem aux_sym_1680 {N N' : ℕ} {J : ℝ} (h : X.AuxNs296 N J) (hN : N' ≤ N) : X.AuxNs296 N' J := by
  refine ⟨(Nat.cast_le.mpr hN).trans h.1, fun k => le_trans ?_ (h.2 k)⟩
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hN) (aux_sym_6339 _)

theorem aux_lem_20275 {g g' e e' : ℕ} {J : ℝ} (h : X.AuxNs1374 g e J) (hg : g ≤ g') (he : e' ≤ e) :
    X.AuxNs1374 g' e' J :=
  ⟨aux_sym_7553 X h.1 hg, aux_sym_6680 X h.2.1 hg (aux_le_lem_1404 X h.2.2.1), aux_sym_1680 X h.2.2.1 he,
    aux_lem_32273 h.2.2.2 he⟩

theorem aux_sym_1765 {g g' : ℕ} {Φ : Finset X.K} (h : X.AuxNs2493 g Φ) (hg : g ≤ g') : X.AuxNs2493 g' Φ :=
  ⟨aux_lem_8730 h.1 hg, h.2⟩

theorem aux_sym_6036 {g g' : ℕ} {κ : Type} {v : κ → Derivation ℚ X.K X.K} (h : X.AuxNs670 g v) (hg : g ≤ g') :
    X.AuxNs670 g' v :=
  ⟨h.1, h.2.1, fun a i => aux_sym_10705 (h.2.2 a i) hg⟩

theorem of_derivation_lem_192 {g g' r : ℕ} {v : Fin r → Derivation ℚ X.K X.K} (h : X.derivationSubmoduleDef_10 g v)
    (hg : g ≤ g') : X.derivationSubmoduleDef_10 g' v :=
  ⟨aux_sym_6036 X h.1 hg, h.2⟩

theorem aux_lem_14454 {e e' : ℕ} {r r' : ℝ} (h : X.AuxNs995 e r) (he : e ≤ e') (hr : r ≤ r') : X.AuxNs995 e' r' :=
  h.imp (fun h => aux_lem_7501 h he) fun h => aux_lem_22205 h he hr

theorem aux_lem_7618 {Λ Λ' : ℝ} (h : Λ ≤ Λ') (w : Option Nat.Primes) : bound Λ w ≤ bound Λ' w := by
  cases w with
  | none => exact Real.exp_le_exp.mpr h
  | some q => exact le_rfl

theorem of_derivation_finset_lem_6 {E : Finset Nat.Primes} {Φ : Finset X.K} {r : ℕ} {v : Fin r → Derivation ℚ X.K X.K}
    {Λ Λ' : ℝ} (h : X.derivationMatrixDetDef_15 E Φ v Λ) (hΛ : Λ ≤ Λ') : X.derivationMatrixDetDef_15 E Φ v Λ' := by
  obtain ⟨e, he, hb⟩ := h
  exact ⟨e, he, fun w f hf ha a => (hb w f hf ha a).trans (aux_lem_7618 hΛ w)⟩

theorem aux_lem_18281 (mono : auxDef_9063) {G G' : ℕ → ℕ} (values : AuxNs1781 G) (hG : aux_sym_8606 G) {g g₁ k : ℕ}
    {J : ℝ} (hg₁ : g ≤ g₁) (hk : g₁ ≤ G^[k] g) (hG' : ∀ b ≥ g, G^[k + 1 + 3] b ≤ G' b) (h : X.aux_decl_607 G' g J) :
    X.AuxNs1374 g₁ (G g₁) J := by
  have hle : g₁ ≤ G g₁ := (aux_sym_8606.aux_sym_117 hG g₁).le
  have hk' : G g₁ ≤ G^[k + 1] g := by
    rw [Function.iterate_succ_apply']; exact hG.1 hk
  have hd := mono G G' X g (G g₁) (k + 1) J hG (hg₁.trans hle) hk' hG' h
  have hr := (values X (G g₁) J).1 hd
  exact ⟨aux_sym_7553 X h.1 hg₁, aux_sym_6680 X h.2.1 hg₁ (aux_le_lem_1404 X hr.2.2.1), hr.2.2.1, hr.2.2.2⟩

def auxDef_4941 (hy : AlgebraicIndependent ℚ X.y) : AuxNs1828 := ⟨X.K, Fin X.m ⊕ Fin X.s, X.y, hy⟩

def auxDef_1759 {g : ℕ} (h : X.AuxNs32 g) : AuxNs1828 := auxDef_4941 X h.indep

end AuxStruct121
end aux_sym_5167.AuxNs105.AuxNs2938.AuxNs2937
