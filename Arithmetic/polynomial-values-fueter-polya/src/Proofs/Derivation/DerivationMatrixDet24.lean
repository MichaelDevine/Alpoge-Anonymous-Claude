module
public import Proofs.Derivation.DerivationMvpolyMatrix
import Proofs.Derivation.DerivationMatrixDetLe
import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1934.AuxNs5464
open aux_sym_4157 aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_6479 aux_sym_5167.V.AuxNs1934 aux_sym_5167.V.AuxNs1934.aux_sym_66 Matrix
open aux_sym_5167.V.aux_sym_6479.aux_sym_66 (aux_sym_195 AuxNs1230)

private theorem aux_sym_10705 {τ K : Type} [CommRing K] {e e' : ℕ} (h : e ≤ e') {y : τ → K} {x : K}
    (hx : aux_sym_9536 e y x) : aux_sym_9536 e' y x := by
  obtain ⟨H, h0, ⟨hd, hs⟩, hz⟩ := hx
  exact ⟨H, h0, ⟨hd.trans h, hs.trans (Nat.pow_le_pow_right two_pos h)⟩, hz⟩

private theorem aux_le_lem_5088 (x : ℚ) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem aux_lem_20275 {X : AuxStruct121} {g e e' : ℕ} {J : ℝ} (h : e' ≤ e) (hX : X.AuxNs1374 g e J) :
    X.AuxNs1374 g e' J := by
  obtain ⟨hsize, h_step_3968, ⟨aux_sym_5952, hc⟩, hgen⟩ := hX
  have h' : (e' : ℝ) ≤ e := Nat.cast_le.2 h
  exact ⟨hsize, h_step_3968, ⟨h'.trans aux_sym_5952, fun k =>
    (mul_le_mul_of_nonneg_right h' (aux_le_lem_5088 _)).trans (hc k)⟩,
    fun f hf => hgen f (aux_sym_10705 h hf)⟩

private theorem aux_le_lem_2798 (Λ : ℝ) (w : Option Nat.Primes) : 0 ≤ bound Λ w := by
  cases w <;> simp [bound, Real.exp_nonneg]

private theorem det_le_of_derivation_matrix_lem (aux_sym_7738 : AuxNs1230) (X : AuxStruct121) (E : Finset Nat.Primes) (Φ : Finset X.K)
    {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K) (e : Matrix (Fin r) (Fin r) ℚ) (Λ : ℝ) (w : Option Nat.Primes)
    (h_step_54498 : ∀ f ∈ Φ, X.aux_sym_9047 E w f → ∀ a, aux_sym_5179 w ((e *ᵥ X.row v f) a) ≤ bound Λ w) :
    aux_sym_5179 w e.det * X.finsetOptionDef_6 E Φ v w ≤ aux_decl_754 (aux_sym_195 w) (r.factorial : ℝ) * bound Λ w ^ r * 1 := by
  classical
  have hw : ∀ x, aux_sym_5179 w x = aux_sym_195 w x := fun x => (aux_sym_7738.1 w x).symm
  have hR : 0 ≤ aux_decl_754 (aux_sym_195 w) (r.factorial : ℝ) * bound Λ w ^ r :=
    mul_nonneg (aux_sym_5167.V.aux_sym_6479.AuxNs5464.AuxNs2099.aux_le_lem_6386 _ r) (pow_nonneg (aux_le_lem_2798 Λ w) r)
  rw [mul_one, hw, AuxStruct121.finsetOptionDef_6, aux_sym_219, Real.mul_iSup_of_nonneg ((aux_sym_195 w).nonneg _)]
  refine Real.iSup_le (fun f => ?_) hR
  by_cases aux_sym_3246 : ∀ b, X.aux_sym_9047 E w (f b).1
  · rw [← map_mul, mul_comm, ← det_transpose e, ← det_mul]
    refine aux_sym_5167.V.aux_sym_6479.AuxNs5464.AuxNs2099.det_le_of_matrix_lem (aux_sym_195 w) _ fun b c => ?_
    rw [← hw]
    have aux_sym_10077 := h_step_54498 _ (f b).2 (aux_sym_3246 b) c
    convert aux_sym_10077 using 2
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
      aux_sym_3246 b, ↓reduceIte]
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  · obtain ⟨b, hb⟩ := not_forall.1 aux_sym_3246
    have hz : (Matrix.of fun b a => (if X.aux_sym_9047 E w (f b).1 then X.row v (f b).1 else 0) a).det = 0 :=
      Matrix.det_eq_zero_of_row_eq_zero b fun a => by simp [hb]
    rw [hz, map_zero, mul_zero]
    exact hR

theorem aux_lem_7288 : auxDef_7994 := by
  intro aux_sym_7738 sum G G' hlift aux_sym_4871 X E Φ r g v Λ J h_step_14730 h_step_29544 h_step_31574 h_step_54498
  obtain ⟨e, he, h_step_45126⟩ := h_step_54498
  have h_step_2695 : G g ≤ G' g := hlift.le (i := 1) le_rfl (by norm_num)
  obtain ⟨hloc, hsupp, -, -⟩ := aux_sym_4871 X E Φ g (Fin r) v J (aux_lem_20275 h_step_2695 h_step_14730) h_step_29544 h_step_31574
  have key := sum (X.finsetOptionDef_6 E Φ v) (fun _ => 1) Λ (r.factorial : ℝ) r e.det he hsupp (by simp)
    fun w => ⟨(hloc w).1, one_pos, det_le_of_derivation_matrix_lem aux_sym_7738 X E Φ v e Λ w (h_step_45126 w)⟩
  have hfac : r.factorial ≤ G' r := hlift.le (hlift.1.aux_le_lem_55 (i := 0) le_rfl) (by norm_num)
  have h_step_4492 : (r.factorial : ℝ) ≤ G' r := by exact_mod_cast hfac
  simp only [Real.log_one, finsum_zero, zero_add] at key
  exact key.trans (by linarith)

end aux_sym_5167.V.AuxNs1934.AuxNs5464
