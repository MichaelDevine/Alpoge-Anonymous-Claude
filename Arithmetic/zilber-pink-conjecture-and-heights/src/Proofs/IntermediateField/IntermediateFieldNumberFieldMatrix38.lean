import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrix22
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly157

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open aux_sym_4729.X
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6929.aux_sym_5898
open Matrix NumberField aux_sym_8460
open L (aux_sym_10576)
open aux_sym_10278 (aux_sym_9701)
theorem aux_lem_714 [aux_sym_4729.T.Sc] (aux_sym_2149 : aux_sym_6671.aux_sym_6929.T.numberFieldFinrankRingHomDef_42) (aux_sym_8633 : aux_sym_4436) : aux_sym_6671.aux_sym_6929.T.aux_sym_7659 := by
  intro c c₁
  obtain ⟨K, aux_sym_2149⟩ := aux_sym_2149 (c * c₁)
  refine ⟨0, fun C C' _ => ⟨(c₁ + 3 * K) * c₁, fun D D' i q s τ q₁ κ N h => ?_⟩⟩
  have := aux_decl_204 s
  have : NumberField ↥(s.L ⊔ s.L' ⊔ i.F) := {}
  have p := of_complex_lem_236 κ.b s.aux_sym_5284.1.fa.2.2.1
  have z := aux_sym_3994 s aux_sym_8633
  have g : ∀ d ∈ Q κ.D₁, aux_sym_10576 κ.D₁.L (aux_sym_9701 d.1) ∧ κ.b.J * κ.b.J' * aux_sym_9701 d.1 = aux_sym_9701 d.1 * (κ.b.J * κ.b.J') := fun d m =>
    (aux_sym_4990.aux_iff_lem_718.1 (aux_sym_4990.aux_sym_5801 (Rat.castHom ℂ) m.1)).imp id fun h => h _ p.d
  have u : ∀ d d' : aux_sym_5566 κ.D₁.n, aux_sym_9701 (d * d').1 = aux_sym_9701 d.1 * aux_sym_9701 d'.1 := fun d d' => of_matrix_lem_197 (Rat.castHom ℂ) d.1 d'.1
  have o : ∀ d : aux_sym_5566 κ.D₁.n, aux_sym_9701 d.1 * aux_sym_9701 d⁻¹.1 = 1 := fun d => by rw [← u, mul_inv_cancel]; exact matrix_eq_lem_144 (Rat.castHom ℂ)
  refine (aux_sym_4293 (fun A (φ : Fin s.R'.m → Fin s.R'.m) => ∀ k, ∃ c : ℂ, A *ᵥ s.R'.z k = c • κ.b.J *ᵥ s.R'.z (φ k))
    (fun A k => A *ᵥ s.R'.z k) (aux_sym_2149 _ (N * N) ((IntermediateField.finrank_sup_le _ _).trans
      (Nat.mul_le_mul s.aux_sym_638.2.2 κ.num.2.2.1)) (mul_pos h h)) ?_ ?_ ?_).trans (Nat.cast_le.2 ?_)
  · rintro _ ⟨d, m, -, a, rfl⟩
    have : ∀ k, ∃ j, ∃ c : ℂ, (aux_sym_9701 d⁻¹.1 * κ.b.J * i.e) *ᵥ s.R'.z k = c • κ.b.J *ᵥ s.R'.z j := fun k => by
      rw [← mulVec_mulVec, ← mulVec_mulVec]
      obtain w | w := z.2 k <;> rw [w]
      exacts [aux_sym_5058 s.R' p (g _ (inv_mem m)).1 (mul_eq_one_comm.1 (o d)) (g _ (inv_mem m)).2 a k w, ⟨k, 0, by simp⟩]
    exact Classical.skolem.1 this
  · rintro _ ⟨d, m, ⟨-, -, _, B, -, hB⟩, -, rfl⟩ _ ⟨d', m', ⟨-, -, A, _, hA, -⟩, -, rfl⟩ φ a a' k
    obtain ⟨x, a⟩ := a k
    obtain ⟨x', a'⟩ := a' k
    simp only [← mulVec_mulVec] at a a' ⊢
    by_cases aux_sym_6643 : κ.b.J *ᵥ i.e *ᵥ s.R'.z k = 0
    · exact ⟨1, ⟨one_mem _, (isIntegral_natCast _).mul isIntegral_one, fun σ => by rw [map_one, norm_one]⟩, by
        rw [aux_sym_6643, mulVec_zero, mulVec_zero, smul_zero]⟩
    have w := (z.2 k).resolve_right fun w => aux_sym_6643 (by rw [w, mulVec_zero])
    rw [w] at a a' aux_sym_6643 ⊢
    have n0 : ∀ (d : aux_sym_5566 κ.D₁.n) (x : ℂ), aux_sym_9701 d⁻¹.1 *ᵥ κ.b.J *ᵥ s.R'.z k = x • κ.b.J *ᵥ s.R'.z (φ k) → x ≠ 0 := fun d x a x0 =>
      aux_sym_6643 (by rw [← one_mulVec (κ.b.J *ᵥ _), ← o d, ← mulVec_mulVec, a, x0, zero_smul, mulVec_zero])
    have e : aux_sym_9701 d⁻¹.1 *ᵥ κ.b.J *ᵥ s.R'.z k = (x / x') • aux_sym_9701 d'⁻¹.1 *ᵥ κ.b.J *ᵥ s.R'.z k := by
      rw [a, a', smul_smul, div_mul_cancel₀ _ (n0 _ _ a')]
    have r := s.aux_sym_638.2.1.pr k
    obtain ⟨l, hl⟩ := aux_eq_lem_3924 s.R' (s.R'.aux_sym_6568 k) (aux_sym_4629 ∘ s.R'.z k)
    rw [← show (s.R'.π k).map aux_sym_4629 = _ from r.2.2.2.2.1, ← eq_of_matrix_lem_783, (s.R'.aux_sym_3763 k).2.1] at hl
    refine ⟨_, aux_sym_7358 (aux_sym_212 s) (H := A * B) ((aux_sym_4990.aux_decl_370 (Int.castRingHom ℚ) A B).trans (show aux_sym_7836.aux_sym_3395 A * aux_sym_7836.aux_sym_3395 B = _ by
      rw [hA, hB, smul_mul_smul_comm, Units.val_mul, coe_units_inv, Nat.cast_mul])) (g _ (mul_mem m' (inv_mem m))).1 aux_sym_6643
      (aux_decl_130 (fun a b => le_sup_right (a := s.L ⊔ s.L') (κ.b.rat.1 a b)) fun j =>
        (le_sup_right.trans le_sup_left : s.L' ≤ s.L ⊔ s.L' ⊔ i.F) (r.2.2.2.1 j)) (μ := l * -2)
      (mul_ne_zero (fun aux_sym_7933 => (s.R'.aux_sym_3763 k).1 (aux_sym_4990.aux_sym_3596 aux_sym_4629 (by rw [← hl, aux_sym_7933, zero_smul, aux_sym_4990.aux_decl_40]))) (by norm_num))
      (div_ne_zero (n0 _ _ a) (n0 _ _ a')) ?_ ?_, e⟩
    · rw [eq_of_matrix_lem_783, eq_of_matrix_complex_lem_277 aux_sym_4629 κ.b.rat.1 fun z m => (s.fl.1.2 z m aux_sym_4629).2, ← hl, ← aux_sym_10163 p, ← aux_sym_10163 p, mulVec_smul, mulVec_smul, aux_sym_5578,
        smul_smul, mulVec_smul]
    · rw [u, ← mulVec_mulVec, e, mulVec_smul, mulVec_mulVec, o, one_mulVec]
  · rintro _ ⟨d, m, -, -, rfl⟩ _ ⟨d', m', -, -, rfl⟩ e
    have : ∀ d ∈ Q κ.D₁, ∀ a b, (aux_sym_9701 d⁻¹.1 * κ.b.J) *ᵥ ad D.L ℂ a *ᵥ b =
        ad κ.D₁.L ℂ ((aux_sym_9701 d⁻¹.1 * κ.b.J) *ᵥ a) *ᵥ (aux_sym_9701 d⁻¹.1 * κ.b.J) *ᵥ b := fun d m a b => by
      simp only [← mulVec_mulVec, aux_sym_10163 p, (g _ (inv_mem m)).1.aux_sym_1028]
    exact aux_eq_lem_15793 s.R' s.aux_sym_5284.2.2.1.1 z (this d m) (this d' m') (congrFun e)
  · rw [Fintype.card_fun, Fintype.card_fin]
    exact aux_sym_373 ((card s.R').trans (κ.b.aux_sym_10091.2.2.1.2.1.ge.trans ((rank_le_height _).trans (Nat.le_of_add_right_le κ.num.2.1)))) h
end aux_sym_6671.aux_sym_6929.aux_sym_5898
