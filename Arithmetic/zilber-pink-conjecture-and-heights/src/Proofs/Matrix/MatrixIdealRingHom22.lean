import Proofs.Matrix.MatrixDetIdealEq5
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.PowerSeries.PowerSeriesMatrixIdeal2
import Proofs.Matrix.MatrixIdealRingHom17
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504.aux_sym_6424
open Matrix
open aux_sym_7836 (AuxNs4060)
variable {n l p N M : ℕ} {H : AuxNs4060 n l} {μ : Fin l → ℤ} {Λ : aux_sym_5566.AuxStruct24 l} {A B : Type} [CommRing A] [CommRing B]
  {g g' f k c G G' Γ Γ' : aux_sym_5046 n A} {Z : aux_sym_3583 n A} {φ : A →+* A}
namespace AuxStruct77
variable (E : AuxStruct77 H μ A)
include E
end AuxStruct77
theorem aux_lem_25084 (aux_sym_6886 : powerSeriesIdealRingHomDef) : ringHomDef_143 := aux_sym_6671.aux_sym_4504.AuxNs3454.up ( of_ideal_prime_lem_7 fun p n _ H μ Λ _ hp _ E A _ φ N G G' γ P a => by
  have E := E A _ P.2 (Ideal.mem_span_singleton_self _)
  refine ⟨E.ring_hom_lem_5 a, fun k _ h => ⟨of_det_lem_7 h (aux_sym_5810 P.1 a.up), (aux_sym_3805 · h)⟩, ?_⟩
  rintro m ψ _ aux_sym_3778 _ w ⟨g₀, α, α', β, β', rfl, h, e1, e2, rfl, aux_sym_7858, rfl⟩
  simp only [Set.forall_mem_insert, Set.forall_mem_singleton] at h
  obtain ⟨⟨a1, aux_sym_9003⟩, ⟨a2, aux_sym_6212⟩, ⟨a3, aux_sym_2337⟩, aux_sym_6438, aux_sym_4882⟩ := h
  obtain ⟨⟨g, b, e⟩, g', b', rfl⟩ := a.wn
  obtain rfl := aux_eq_lem_12943 P.1 e
  have o : ∀ M : aux_sym_5046 n A, (M.map MvPowerSeries.C).map (MvPowerSeries.constantCoeff : aux_sym_4890 m A →+* A) = M := fun M => rfl
  have aux_sym_755 := aux_decl_902 a.aux_sym_1126 MvPowerSeries.C (RingHom.ext w.2.2.2)
  have aux_sym_6595 := congrArg (·.map ψ) e2
  have aux_sym_8197 := congrArg (·.map MvPowerSeries.constantCoeff) aux_sym_7858
  simp only [AuxNs4985, Matrix.map_mul, eq_of_ring_hom_lem_222, o, aux_sym_6212, aux_sym_4882, mul_one] at aux_sym_7858 aux_sym_755 aux_sym_6595 aux_sym_8197
  refine ⟨⟨⟨⟨_, aux_lem_31527 (aux_lem_31527 (aux_lem_28887 (of_ring_hom_lem_48 a3 ψ)) (of_ring_hom_lem_48 b _)) a1, rfl⟩, _, aux_lem_31527 (aux_lem_31527 (of_ring_hom_lem_48 b' MvPowerSeries.C) a2) (aux_lem_28887 aux_sym_6438), ?_⟩,
    by simpa using aux_lem_9223 (aux_lem_9638 (p := p) aux_sym_6438) (of_ring_hom_lem_14 a.up _), ?_⟩, ?_, aux_sym_8197, by rw [Matrix.map_mul, aux_sym_4882, o, one_mul]⟩
  · rw [← mul_assoc, ← mul_assoc, ← aux_sym_7858, mul_nonsing_inv_cancel_right _ _ (det_lem_27 aux_sym_6438)]
  · rw [AuxNs4985, ← mul_assoc, aux_sym_7858, mul_assoc, e1, ← mul_assoc, aux_sym_755, Matrix.map_mul, ← mul_assoc _ (aux_sym_2935 p H μ _) (_ * α), mul_assoc (β'.map ψ),
      aux_sym_6595, mul_assoc _ (β.map ψ), mul_assoc (β.map ψ)⁻¹, mul_nonsing_inv_cancel_left _ _ (det_lem_27 (of_ring_hom_lem_48 a3 ψ))]
    simp only [mul_assoc]
  · have : (β.map ψ).map MvPowerSeries.constantCoeff = 1 := by
      rw [← Matrix.map_one φ (map_zero φ) (map_one φ), ← aux_sym_2337]
      exact Matrix.ext fun i j => DFunLike.congr_fun (eq_of_ring_hom_lem_23 aux_sym_6886 hp w) _
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_mul, eq_of_ring_hom_lem_222, aux_lem_25977 (det_lem_27 (of_ring_hom_lem_48 a3 ψ)), this, inv_one, one_mul, o, aux_sym_9003, mul_one])
theorem aux_lem_20998 : ringHomDef_12 := aux_sym_6671.aux_sym_4504.AuxNs3454.up ( of_ideal_prime_lem_7 fun p n _ H μ Λ _ _ _ E B _ φ N G G' Γ P l r a u u' => by
  have E := E B _ P.2 (Ideal.mem_span_singleton_self _)
  obtain ⟨k, g, aux_sym_5336, aux_sym_5555, g1, g2, c⟩ := E.aux_sym_156 P φ a.wn.1 u
  obtain ⟨k', g', k1', aux_sym_1630, aux_sym_5354, h_step_54695, c'⟩ := E.aux_sym_156 P φ a.wn.2 u'
  have b : Pair p H μ Λ φ N _ _ (k' * Γ * k⁻¹) := ⟨⟨⟨g, g1, rfl⟩, g', aux_sym_5354, rfl⟩, aux_lem_6271 k1' a.up (aux_lem_28887 aux_sym_5336),
    aux_sym_828 (aux_sym_7539 c (det_lem_27 aux_sym_5336)) (aux_sym_828 a.aux_sym_1126 c')⟩
  have e0 : aux_sym_7757 φ (aux_sym_2935 p H μ B * g) (k' * Γ * k⁻¹) N * k = k'.map (φ ^ N : B →+* B) * aux_sym_7757 φ G Γ N := by
    rw [aux_sym_7757, aux_sym_7757, mul_assoc, ring_hom_eq_lem_82 c, ← mul_assoc, ← Matrix.map_mul, nonsing_inv_mul_cancel_right _ _ (det_lem_27 aux_sym_5336),
      Matrix.map_mul, mul_assoc]
  generalize k' * Γ * k⁻¹ = Δ at b e0
  obtain ⟨V, v, hV⟩ : ∃ V, AuxNs1402 H μ Λ V ∧ Δ *ᵥ E.h = (p : B) ^ N • E.h + V :=
    ⟨_, E.aux_lem_31126 P.1 b.up (E.aux_decl_171 P aux_sym_5354 g2 h_step_54695 b.aux_sym_1126 (det_lem_27 g1)), (add_sub_cancel _ _).symm⟩
  obtain ⟨Y, -, y⟩ := E.aux_sym_302 P.1 g1 g2
  obtain ⟨Y', -, y'⟩ := E.aux_sym_302 P.1 aux_sym_5354 h_step_54695
  have e := congrArg (· *ᵥ E.h) b.aux_sym_1126
  have y := y 1 0 fun _ e => (e rfl).elim
  have hφ : Δ.map φ *ᵥ E.h = (p : B) ^ N • E.h + φ ∘ V := by
    rw [← E.aux_sym_5682 φ E, aux_eq_lem_1058, hV]; ext i; simp
  rw [one_smul, add_zero] at y
  simp only [← mulVec_mulVec E.h (_ * g'), ← mulVec_mulVec E.h (Δ.map φ)] at e
  rw [hV, y' _ _ v, y, mulVec_add, mulVec_smul, mulVec_smul, hφ] at e
  choose W hW using fun i => aux_sym_27 l r (a := V i) ⟨((p : B) ^ N • Y' + g' *ᵥ V) i - (Δ.map φ *ᵥ ((1 : B) • Y + g *ᵥ 0)) i, P.1.left (by
    have := congrFun e i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp] at this ⊢
    linear_combination -this)⟩
  have it : ∀ j ≤ N, ∃ X, AuxNs1402 H μ Λ X ∧ aux_decl_495 φ (aux_sym_2935 p H μ B * g') j *ᵥ Δ *ᵥ E.h = (p : B) ^ (N + j) • E.h + (p : B) ^ (2 * j + 1) • X :=
    fun j => by
    induction j with
    | zero => exact fun _ => ⟨W, fun i z => v i fun q => z (P.1.left.mul_left_eq_zero_iff.1 ((hW i).symm.trans q)), by
        rw [aux_decl_495, one_mulVec, hV, show V = (p : B) • W from funext hW]; simp⟩
    | succ j ih =>
      intro h
      obtain ⟨X, x, e⟩ := ih (by omega)
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      obtain ⟨Y, aux_sym_2778, y⟩ := E.aux_sym_302 P.1 (of_ring_hom_lem_48 aux_sym_5354 (φ ^ j)) (aux_decl_667 h_step_54695 _)
      refine ⟨_, aux_sym_8288.add (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) (aux_sym_8288.smul (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) aux_sym_2778 ((p : B) ^ d)) (E.aux_lem_7469 (of_ring_hom_lem_48 aux_sym_5354 (φ ^ j)) (aux_decl_667 h_step_54695 _) x), ?_⟩
      rw [ring_hom_eq_lem_66, ← mulVec_mulVec, e, Matrix.map_mul, eq_of_ring_hom_lem_222, y _ _ (aux_sym_8288.smul (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) x _), mulVec_smul]
      module
  obtain ⟨X, x, e⟩ := it N le_rfl
  have x' := aux_sym_8288.aux_sym_191 (S := {s | s ⬝ᵥ μ = -1 ∧ s ∈ Λ}) x
  have x'' := aux_sym_8288.smul x' (p : B)
  rw [mulVec_mulVec, ring_hom_eq_lem_82 b.aux_sym_1126, ← aux_sym_7757] at e
  have U := (aux_lem_9223 (aux_lem_9638 (E.aux_lem_4144 x'')) (E.ring_hom_lem_5 b).up).1 E.h
  rw [← mulVec_mulVec, e, mulVec_add, mulVec_smul, mulVec_smul, E.aux_eq_lem_10024 x'', E.aux_lem_1198 x'' x,
    show _ • (E.h + _) + _ = (p : B) ^ (0 + 2 * N) • E.h by module, L.aux_sym_8511, smul_mul_assoc, E.aux_eq_lem_6403] at U
  refine E.left P.1 (aux_sym_211 P) (of_ring_hom_lem_48 k1' (φ ^ N)) (aux_decl_667 aux_sym_1630 _) x' ?_
  rw [← e0, ← mul_assoc]
  refine aux_sym_3805 (fun i j h => ?_) aux_sym_5555
  have := congrFun₂ (aux_eq_lem_12856 (P.1.pow _) U) i j
  obtain ⟨a1, a2⟩ := abs_le.1 (E.w i)
  obtain ⟨a3, aux_sym_6438⟩ := abs_le.1 (E.w j)
  rw [aux_sym_6867, mul_diagonal, diagonal_mul] at this
  generalize (ex H _ * aux_sym_7757 φ _ Δ N : aux_sym_5046 n B) i j = z at *
  generalize H.wt i ⬝ᵥ μ = s at *
  generalize H.wt j ⬝ᵥ μ = t at *
  have t2 := E.aux_sym_105
  interval_cases s <;> interval_cases t <;> push_cast at this <;>
    first | linear_combination this | linear_combination Ring.inverse 2 * this - z * t2)
end aux_sym_6671.aux_sym_4504.aux_sym_6424
