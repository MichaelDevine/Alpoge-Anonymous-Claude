import Proofs.MvPolynomial.MvpolyMatrixTrace17
import Proofs.MvPolynomial.MvpolyMatrixLinearMapLe3
import Proofs.Matrix.MatrixComplexEventually6
import Proofs.Matrix.MatrixTraceComplexDefs
import Proofs.Matrix.MatrixTraceLinearMapEq3
import Proofs.Matrix.MatrixSubmoduleLinearMapEq34
import Proofs.Matrix.MatrixDetSubmodule19

set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace aux_sym_4729.AuxNs3530.AuxNs6027
open Matrix aux_sym_6671 aux_sym_6671.AuxStruct54 Filter aux_sym_4729.K
variable {D : AuxStruct54} {R b : ℕ}

theorem aux_sym_9794 (c : aux_sym_298.AuxStruct68 D) : c.N ≤ D.n := by
  simpa using LinearMap.finrank_le_finrank_of_injective (f := c.B.mulVecLin) c.op.2.2.2.1
theorem aux_sym_2598 {σ τ : Type} [Finite σ] [Finite τ] (f g : σ → τ → ℝ) : ∀ᶠ u in atTop, ∀ i j, f i j ≤ u ∧ g i j ≤ u :=
  eventually_all.2 fun _ => eventually_all.2 fun _ => (eventually_ge_atTop _).and (eventually_ge_atTop _)
variable (h : aux_sym_2788 D R) (l : A 81 R ≤ b)
include h l
theorem aux_sym_3129 : ‖D.y₀‖ ≤ b := by
  have : aux_sym_4596 (aux_sym_10768 h.1) D 0 := ⟨h⟩
  exact (pi_norm_le_iff_of_nonneg b.cast_nonneg).2 (aux_sym_3388.aux_lem_25851 (AuxNs4961.aux_sym_7269 (j := 80) h.1) (S := fun u => ∀ i, |D.y₀ i| ≤ u) (aux_lem_13881 (aux_sym_10768 h.1) 80)
    (eventually_all.2 fun _ => eventually_ge_atTop _) (AuxNs4961.aux_eq_lem_6854.trans_le l) (u := b))
theorem aux_sym_7063 (c : aux_sym_298.AuxStruct68 D) (hB : auxDef_6426 ℂ R c.B) :
    ∃ P : Matrix (Fin c.N) (Fin D.n) ℂ, (P * c.B = 1 ∧ c.B * P = D.pm D.y₀) ∧ ∀ i p, ‖P p i‖ ≤ b ∧ ‖c.B i p‖ ≤ b := by
  have := aux_sym_1728.aux_sym_10768 AuxNs366.aux_lem_6265 h.1
  have : aux_sym_4596 (aux_sym_10768 h.1) D 0 := ⟨h⟩
  have : aux_sym_2733 (aux_sym_10768 h.1) c.N 0 := ⟨(aux_sym_9794 c).trans h.2.1.1⟩
  have : aux_sym_8737 ℝ (aux_sym_10768 h.1) c.B 1 := ⟨fun y => (aux_sym_8737.aux_decl_157 (K := ℝ) (s := aux_sym_10768 h.1) (i := 0) (z := c.B y.1 y.2.1) (hB (y.1, y.2.1, ()))).al y.2.2⟩
  have : aux_sym_8737 ℝ (aux_sym_10768 h.1) (D.pm D.y₀) 10 := ⟨aux_sym_13 _ 10⟩
  obtain ⟨G, k⟩ := aux_sym_2902.Ab.aux_sym_53 c L.aux_lem_25823 L.aux_lem_31058 aux_sym_10665.P.aux_sym_4150
  rw [c.op.2.2.2.2] at k
  exact aux_sym_3388.aux_lem_25851 (AuxNs4961.aux_sym_7269 (j := 80) h.1) (S := fun u => ∃ P : Matrix (Fin c.N) (Fin D.n) ℂ,
    (P * c.B = 1 ∧ c.B * P = D.pm D.y₀) ∧ ∀ i p, ‖P p i‖ ≤ u ∧ ‖c.B i p‖ ≤ u) (aux_lem_13881 (aux_sym_10768 h.1) 80)
    ((aux_sym_2598 _ _).mono fun u v => ⟨G, k, v⟩) (AuxNs4961.aux_eq_lem_6854.trans_le l) (u := b)
theorem aux_sym_9328 (Y τ H : aux_sym_5046 D.n ℂ) [aux_sym_8737 ℝ (aux_sym_10768 h.1) Y 30] [aux_sym_8737 ℝ (aux_sym_10768 h.1) τ 30] [aux_sym_8737 ℝ (aux_sym_10768 h.1) H 30] {e Ψ : aux_sym_5046 D.n ℂ}
    (m : e * e = e ∧ (∀ x, e * ad D.L ℂ x = ad D.L ℂ x * e) ∧ e * Y = 0 ∧ Ψ * ((aux_sym_9261 D.L ℂ)⁻¹ * τ + e - H) = 1) :
    ∃ e Ψ : aux_sym_5046 D.n ℂ, e * e = e ∧ (∀ x, e * ad D.L ℂ x = ad D.L ℂ x * e) ∧ e * Y = 0 ∧ Ψ * ((aux_sym_9261 D.L ℂ)⁻¹ * τ + e - H) = 1 ∧
      ∀ i j, ‖e i j‖ ≤ b ∧ ‖Ψ i j‖ ≤ b := by
  have := aux_sym_1728.aux_sym_10768 AuxNs366.aux_lem_6265 h.1
  have : aux_sym_4596 (aux_sym_10768 h.1) D 0 := ⟨h⟩
  have u := (L.det_ne_zero_lem_7 (R := ℂ) D.mem).isUnit
  obtain ⟨e, Ψ, Z, ⟨k, m⟩, n⟩ := aux_sym_3388.aux_lem_25851 (AuxNs4961.aux_sym_7269 (j := 80) h.1) (S := fun u => ∃ e Ψ Z : aux_sym_5046 D.n ℂ, (aux_sym_9261 D.L ℂ * Z = τ ∧ e * e = e ∧
    (∀ x, e * ad D.L ℂ x = ad D.L ℂ x * e) ∧ e * Y = 0 ∧ Ψ * (Z + e - H) = 1) ∧ ∀ i j, ‖e i j‖ ≤ u ∧ ‖Ψ i j‖ ≤ u) (aux_lem_13881 (aux_sym_10768 h.1) 80)
    ((aux_sym_2598 _ _).mono fun _ v => ⟨e, Ψ, _, ⟨mul_nonsing_inv_cancel_left _ _ u, m⟩, v⟩) (AuxNs4961.aux_eq_lem_6854.trans_le l) (u := b)
  exact ⟨e, Ψ, m.1, m.2.1, m.2.2.1, by rw [← k, nonsing_inv_mul_cancel_left _ _ u]; exact m.2.2.2, n⟩
omit h l

theorem aux_lem_8878 (F : ℕ → ℕ) : auxDef_11621 F := fun tr aux_sym_5355 g us ch D R b h l => by
  obtain ⟨c, hc⟩ := (ch D R _ h le_rfl).1
  have h1 := aux_sym_3388.aux_lem_3922 g h 1
  have l1 : A 81 (F^[1] R) ≤ b := (aux_sym_3388.aux_le_lem_3118 g R (k := 99)).trans l
  have c2 := (ch D _ b h1 (aux_sym_3388.aux_le_lem_3286 g l (j := 2))).2 c hc.1
  obtain ⟨P, p, q⟩ := aux_sym_7063 h1 l1 c hc.1
  have aux_sym_6682 := aux_sym_3388.aux_lem_30134 h (aux_sym_3388.aux_le_lem_3286 g l (j := 0))
  obtain ⟨e, Ψ, m⟩ := aux_sym_5355 D
  have : aux_sym_4596 (aux_sym_10768 h1.1) D 0 := ⟨h1⟩
  have : aux_sym_8737 ℝ (aux_sym_10768 h1.1) (D.pm D.y₀) 10 := ⟨aux_sym_13 _ 10⟩
  have : aux_sym_8737 ℝ (aux_sym_10768 h1.1) ((2 : ℂ)⁻¹ • (D.pm D.y₀ + D.aux_sym_68 D.y₀)) 30 := ⟨aux_sym_13 _ 30⟩
  have : aux_sym_8737 ℝ (aux_sym_10768 h1.1) (Matrix.of fun i j =>
    (D.pm D.y₀ * ad D.L ℂ (Pi.single i 1) * D.pm D.y₀ * ad D.L ℂ (Pi.single j 1)).trace) 30 := ⟨aux_sym_13 _ 30⟩
  have : aux_sym_8737 ℝ (aux_sym_10768 h1.1) (D.aux_sym_905 D.y₀) 30 := ⟨aux_sym_13 _ 30⟩
  exact ⟨⟨⟨aux_sym_6682.1, aux_sym_6682.2.1⟩, us D R b h (aux_sym_3388.aux_le_lem_3286 g l (j := 1)), fun y u y₁ v e => (tr D y u y₁ v e).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (show 65536 ≤ b from aux_sym_6682.1)) (AuxNs475.AuxNs6027.le_of_complex_lem_99 u _))⟩, ⟨c, P, p⟩, c2.1, ⟨aux_sym_3129 h1 l1, q⟩,
    fun y u => ⟨(c2.2.2 y u).1, fun v w => ((c2.2.2 y u).2.1 v w).imp_right fun k => k.trans ((mul_le_mul_of_nonneg_left
      (mem_closedBall_iff_norm.1 w) aux_sym_3388.aux_lt_lem_489.le).trans_eq (mul_inv_cancel₀ (a := aux_sym_3388.aux_sym_68 b y) aux_sym_3388.aux_lt_lem_489.ne'))⟩, aux_sym_9328 h1 l1 _ _ _ m⟩

end aux_sym_4729.AuxNs3530.AuxNs6027
