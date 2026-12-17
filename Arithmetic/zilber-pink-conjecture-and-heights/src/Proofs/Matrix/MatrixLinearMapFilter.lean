import Proofs.NumberField.NumberFieldMvpolyPoly139
import Proofs.Polynomial.PolyMatrixDetLe19
import Proofs.Matrix.MatrixTraceComplexDefs
import Proofs.Norm.NormLe3

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace aux_sym_4729.M.aux_sym_8725
open aux_sym_6671 aux_sym_6671.L Matrix Filter aux_sym_4729.K

theorem aux_sym_8329 {F : ℕ → ℕ} (G : AuxStruct114 F) : primeDef_67 (aux_sym_8270 F) := by
  intro D c 𝔱 R r w m h δ ⟨sd, aux_sym_8675, al, _⟩ hr rR ⟨aux_sym_6612, hm, β, _, _, e, aux_sym_9054⟩ t i j
  have b := sd.1
  have := aux_sym_1728.aux_sym_10768 AuxNs366.aux_lem_6265 b
  have : aux_sym_4596 (aux_sym_10768 b) D 0 := ⟨sd⟩
  have : aux_sym_8737 ℝ (aux_sym_10768 b) c 0 := ⟨al⟩
  have : aux_sym_8737 ℝ (aux_sym_10768 b) (D.aux_sym_6532 c) 12 := ⟨aux_sym_13 (aux_sym_10768 b) 12⟩
  have : aux_sym_2733 (aux_sym_10768 b) r 0 := ⟨rR⟩
  have fx : aux_sym_4062 δ *ᵥ c = c := (aux_lem_31391 (W := LinearMap.eqLocus (aux_sym_4062 δ).mulVecLin .id)).2
    (fun a k => (eq_of_matrix_lem_481 δ a).trans (congrArg aux_sym_8218 (t.2.1 a k))) aux_sym_8675.1.2.2
  have q := Z.AuxNs5435.aux_eq_lem_10551 (L := D.L) (aux_eq_lem_6556 hm) ((aux_eq_lem_15563 δ β).symm.trans ((congrArg aux_sym_4062 e).trans aux_eq_lem_4667)) c (Pi.single j 1)
  rw [fx] at q
  obtain ⟨v, aux_sym_6589⟩ : ∃ v, aux_sym_9261 D.L ℝ *ᵥ v = Pi.single i 1 :=
    ⟨(aux_sym_9261 D.L ℝ)⁻¹ *ᵥ Pi.single i 1, by rw [mulVec_mulVec, mul_nonsing_inv _ (det_ne_zero_lem_7 D.mem).isUnit, one_mulVec]⟩
  have k := (AuxNs366.aux_sym_7026 _ ((aux_sym_10768 b).aux_sym_8675 40)).1 (fun s => ∀ u : aux_sym_3583 D.n ℝ, u ⬝ᵥ D.aux_sym_6532 c *ᵥ u = D.aux_sym_6532 c j j → |u i| ≤ s) (aux_lem_13881 (aux_sym_10768 b) 40)
    ((eventually_ge_atTop (D.aux_sym_6532 c j j * (v ⬝ᵥ aux_sym_9137 D.L c *ᵥ v) + 1)).mono fun s l u e => by
      have := Z.AuxNs5435.aux_le_lem_5867 (connectedComponentIn_subset _ _ aux_sym_8675.1.1) u v
      rw [aux_sym_6589, dotProduct_single_one, show u ⬝ᵥ aux_sym_9137 D.L c *ᵥ u = _ from e, ← sq_abs] at this
      nlinarith [sq_nonneg (|u i| - 1), abs_nonneg (u i)]).frequently _ le_rfl _ (q.trans (by rw [mulVec_single_one, single_one_dotProduct]; rfl))
  rw [mulVec_single_one] at k
  replace k : |((δ i j : ℚ) : ℝ)| ≤ ((aux_sym_10768 b).aux_sym_326 41 : ℕ) := k.trans_eq (congrArg _ ((aux_sym_10768 b).aux_decl_289 40).symm)
  replace k : |δ i j| ≤ ((aux_sym_10768 b).aux_sym_326 41 : ℕ) := by exact_mod_cast k
  have n := Rat.coe_int_num_of_den_eq_one (aux_sym_9054 i j).1
  have l : (aux_sym_10768 b).aux_sym_326 42 ≤ aux_sym_8270 F R := aux_sym_4136 G (j := 42) (n := 99) (by decide) R
  refine Z.AuxNs5435.aux_lem_11460 (u := r) (v := (r * δ i j).num) (Nat.cast_pos.2 aux_sym_6612) (Nat.cast_le.2 ((aux_sym_5 (aux_sym_10768 b) r 42).trans l))
    (le_trans ?_ (Nat.cast_le.2 ((aux_sym_5 (aux_sym_10768 b) (r * (aux_sym_10768 b).aux_sym_326 41) 42).trans l))) (by rw [n, Int.cast_natCast])
  have : |((r * δ i j).num : ℚ)| ≤ r * ((aux_sym_10768 b).aux_sym_326 41 : ℕ) := by rw [n, abs_mul, Nat.abs_cast]; gcongr
  exact_mod_cast this

end aux_sym_4729.M.aux_sym_8725
