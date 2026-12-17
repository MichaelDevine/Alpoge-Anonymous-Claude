import Proofs.Galois.GaloisIntermediateFieldMvpoly2
import Proofs.MvPolynomial.MvpolyIdealComplexLe2
import Proofs.Matrix.MatrixTraceComplexDefs

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace aux_sym_4729.aux_sym_7103
open Matrix MvPolynomial aux_sym_6671 aux_sym_6671.AuxStruct54 AuxNs4961 aux_sym_4729.K
open aux_sym_6671.aux_sym_7103 (aux_decl_38)
variable {R R' j k n : ℕ} {a b : ℂ} {σ : Type}
theorem aux_decl_275 (h : aux_sym_1701 R a) : aux_sym_1701 (A j R) a := aux_sym_7446 h (aux_sym_151 le_rfl)
theorem aux_sym_1524 (h : aux_sym_1701 (A j R) a) (e : j ≤ k := by decide) : aux_sym_1701 (A k R) a := aux_sym_7446 h (aux_le_lem_8047 e)
theorem aux_decl_220 {P : MvPolynomial σ ℂ} (h : AuxNs30 (A j R) P) (e : j ≤ k := by decide) : AuxNs30 (A k R) P := AuxNs924.aux_sym_2248 h (aux_le_lem_8047 e)
theorem aux_decl_399 (B : aux_sym_6058 (A j R)) (i : ℕ) (h : i ≤ 9999 := by omega) : (aux_sym_4813 B).aux_sym_326 i ≤ A (j + 1) R := (aux_le_lem_1210 B i h).trans_eq aux_eq_lem_3028.symm
section
variable (B : aux_sym_6058 R)
include B
theorem aux_decl_43 (p : aux_sym_1701 (A j R) a) (q : aux_sym_1701 (A j R) b) : aux_sym_1701 (A (j + 1) R) (a * b) :=
  aux_sym_7446 (AuxNs924.aux_lem_24486 p q (aux_sym_2745 B (by decide))) (((aux_sym_4813 (aux_sym_7269 B (j := j))).aux_sym_212 0 4).trans (aux_decl_399 _ 1))
theorem aux_sym_7403 (p : aux_sym_1701 (A j R) a) (q : aux_sym_1701 (A j R) b) : aux_sym_1701 (A (j + 1) R) (a / b) := (div_eq_mul_inv a b).symm ▸ aux_decl_43 B p (AuxNs924.aux_lem_4805 q)
theorem aux_sym_859 (p : aux_sym_1701 (A j R) a) (q : aux_sym_1701 (A j R) b) : aux_sym_1701 (A (j + 1) R) (a - b) := by
  have : aux_sym_8737 ℂ (aux_sym_4813 (aux_sym_7269 B (j := j))) a 0 := ⟨fun _ => p⟩
  have : aux_sym_8737 ℂ (aux_sym_4813 (aux_sym_7269 B (j := j))) b 0 := ⟨fun _ => q⟩
  exact aux_sym_7446 ((aux_sym_4729.K.aux_sym_13 (K := ℂ) (aux_sym_4813 (aux_sym_7269 B (j := j))) 30 (b := a - b) :) ()) (aux_decl_399 _ 30)
theorem AuxNs283 (p : aux_sym_1701 (A j R) a) (q : n ≤ A j R) : aux_sym_1701 (A (j + 1) R) (a ^ n) := by
  have := AuxNs924.prod_lem_103 (s := Finset.range n) ((Finset.card_range n).trans_le q) fun _ _ => p
  rw [Finset.prod_const, Finset.card_range] at this
  exact aux_sym_7446 this (((aux_sym_4813 (aux_sym_7269 B (j := j))).aux_sym_212 0 4).trans (aux_decl_399 _ 1))
theorem aux_decl_444 {P : MvPolynomial σ ℂ} (p : aux_sym_1701 (A j R) a) (q : AuxNs30 (A j R) P) : AuxNs30 (A (j + 1) R) (C a * P) :=
  ⟨(smul_eq_C_mul P a ▸ totalDegree_smul_le a P).trans (up q.1 j.le_succ), fun m => (coeff_C_mul m a P).symm ▸ aux_decl_43 B p (q.2 m)⟩
theorem aux_decl_340 {x : σ → ℂ} (h : aux_sym_6445.aux_sym_1633 R x) (i i' : σ) : aux_sym_1701 (A 1 R) (x i / x i') :=
  let ⟨_, _, s, e⟩ := h; mul_div_mul_left _ _ s ▸ aux_sym_7403 B (j := 0) (e i) (e i')
variable [Fintype σ] (c : Fintype.card σ ≤ A j R)
include c
theorem aux_decl_338 {P : MvPolynomial σ ℂ} {v : σ → ℂ} (p : AuxNs30 (A j R) P) (q : ∀ i, aux_sym_1701 (A j R) (v i)) : aux_sym_1701 (A (j + 1) R) (eval v P) := by
  classical
  have : aux_sym_2733 (aux_sym_4813 (aux_sym_7269 B (j := j))) (Fintype.card σ) 0 := ⟨c⟩
  have : aux_sym_8737 ℂ (aux_sym_4813 (aux_sym_7269 B (j := j))) v 0 := ⟨fun i => q i.1⟩
  have := aux_sym_360.aux_sym_1783 (s := aux_sym_4813 (aux_sym_7269 B (j := j))) p
  exact aux_sym_7446 ((aux_sym_4729.K.aux_sym_13 (K := ℂ) (aux_sym_4813 (aux_sym_7269 B (j := j))) 30 (b := eval v P) :) ()) (aux_decl_399 _ 30)
theorem aux_sym_2072 [DecidableEq σ] {M : Matrix σ σ ℂ} (q : ∀ i l, aux_sym_1701 (A j R) (M i l)) : aux_sym_1701 (A (j + 1) R) M.det := by
  have : aux_sym_2733 (aux_sym_4813 (aux_sym_7269 B (j := j))) (Fintype.card σ) 0 := ⟨c⟩
  have : aux_sym_8737 ℂ (aux_sym_4813 (aux_sym_7269 B (j := j))) M 0 := ⟨fun i => q i.1 i.2.1⟩
  exact aux_sym_7446 ((aux_sym_4729.K.aux_sym_13 (K := ℂ) (aux_sym_4813 (aux_sym_7269 B (j := j))) 30 (b := M.det) :) ()) (aux_decl_399 _ 30)
end
variable {D : AuxStruct54} {y : aux_sym_3583 D.n ℝ}
theorem aux_sym_2017 (h : aux_sym_2788 D R) (q : auxDef_6426 ℝ R y) (i l) : aux_sym_1701 (A 2 R) (D.aux_sym_68 y i l) ∧ aux_sym_1701 (A 2 R) (D.pm y i l) := by
  have : aux_sym_9112 (aux_sym_4813 h.1) D.L 0 := ⟨h.2.1⟩
  have : aux_sym_8737 ℝ (aux_sym_4813 h.1) y 0 := ⟨q⟩
  exact ⟨(AuxNs366.aux_sym_8548.2.2 _ _ (aux_sym_7269 h.1 (j := 1))).2 fun x => AuxNs924.aux_sym_8505 ((aux_sym_4729.K.aux_sym_13 (K := ℝ) (aux_sym_4813 h.1) 30 (b := D.aux_sym_68 y) :) (i, l, x)) (aux_le_lem_1210 _ 30),
    (AuxNs366.aux_sym_8548.2.2 _ _ (aux_sym_7269 h.1 (j := 1))).2 fun x => AuxNs924.aux_sym_8505 ((aux_sym_4729.K.aux_sym_13 (K := ℝ) (aux_sym_4813 h.1) 30 (b := D.pm y) :) (i, l, x)) (aux_le_lem_1210 _ 30)⟩
theorem det_lem_53 (h : aux_sym_2788 D R) (q : auxDef_6426 ℝ R y) {α : aux_sym_5046 D.n ℚ} (s : AuxNs4330 R α) : aux_sym_1701 (A 3 R) (1 + (aux_decl_38 α - 1) * D.pm y).det := by
  have B := aux_sym_7269 h.1 (j := 2)
  have : aux_sym_2733 (aux_sym_4813 B) D.n 0 := ⟨aux_sym_151 h.2.1.1⟩
  have : aux_sym_8737 ℂ (aux_sym_4813 B) (D.pm y) 0 := ⟨fun i => (aux_sym_2017 h q i.1 i.2.1).2⟩
  have : aux_sym_8737 ℂ (aux_sym_4813 B) (aux_decl_38 α) 0 := ⟨fun i => aux_decl_275 (P.aux_sym_2284 (Rat.castHom ℂ) (s i.1 i.2.1))⟩
  exact aux_sym_7446 ((aux_sym_4729.K.aux_sym_13 (K := ℂ) (aux_sym_4813 B) 30 (b := (1 + (aux_decl_38 α - 1) * D.pm y).det) :) ()) (aux_decl_399 _ 30)

theorem aux_sym_9357 (e : R ≤ R') : aux_sym_9700 R ≤ aux_sym_9700 R' := IntermediateField.adjoin.mono _ _ _ fun _ h => aux_sym_7446 h e
theorem aux_sym_3214.up {K} (h : aux_sym_3214 K R) (e : R ≤ R') : aux_sym_3214 K R' := ⟨h.1, h.2.1.trans e, h.2.2.imp fun _ h => ⟨h.1.trans e, h.2⟩⟩
theorem aux_sym_235.up {K K' q} {α g : aux_sym_5046 n ℚ} (h : aux_sym_235 K q α g) (e : K ≤ K') : aux_sym_235 K' q α g := fun v μ u =>
  (h v μ u).imp fun _ h => ⟨⟨e h.1.1, h.1.2⟩, h.2⟩
theorem aux_lem_30134 (h : aux_sym_2788 D R) (e : R ≤ R') : aux_sym_2788 D R' :=
  ⟨h.1.trans e, ⟨h.2.1.1.trans e, fun i j k => (h.2.1.2 i j k).trans (Int.ofNat_le.2 e)⟩, fun i => AuxNs924.aux_sym_8505 (h.2.2 i) e⟩
theorem aux_lem_10524 (h : aux_sym_6445.aux_sym_1951 D R y) (e : R ≤ R') : aux_sym_6445.aux_sym_1951 D R' y := ⟨h.1, fun i => AuxNs924.aux_sym_8505 (h.2 i) e⟩

def aux_sym_1315 (c : ℕ) (f : ℕ → ℕ) : Prop := ∀ X : ℕ, 2 ≤ X → f X ≤ X ^ c
variable {c c' : ℕ} {f g : ℕ → ℕ}
theorem aux_sym_1315.const (n : ℕ) : aux_sym_1315 n fun _ => n := fun _ h => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h n)
theorem aux_sym_1315.aux_decl_6 : aux_sym_1315 1 fun X => X := fun _ _ => (pow_one _).ge
theorem aux_sym_1315.mul (h : aux_sym_1315 c f) (h' : aux_sym_1315 c' g) : aux_sym_1315 (c + c') fun X => f X * g X := fun X l =>
  (Nat.mul_le_mul (h X l) (h' X l)).trans_eq (pow_add ..).symm
theorem aux_sym_1315.add (h : aux_sym_1315 c f) (h' : aux_sym_1315 c' g) : aux_sym_1315 (c + c' + 1) fun X => f X + g X := fun X l => by
  have u := (h X l).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right c c'))
  have v := (h' X l).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left c' c))
  rw [pow_succ]; nlinarith
theorem aux_sym_1315.pow (h : aux_sym_1315 c f) (n : ℕ) : aux_sym_1315 (c * n) fun X => f X ^ n := fun X l => pow_mul X c n ▸ Nat.pow_le_pow_left (h X l) n
end aux_sym_4729.aux_sym_7103
