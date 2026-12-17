import Proofs.NumberField.NumberFieldMvpolyMatrixDefs5
import Proofs.MvPolynomial.MvpolySubmoduleIdeal3
import Proofs.Submodule.SubmoduleRingHomComplexNeZero
import Proofs.Matrix.MatrixRingHomComplexDefs
set_option autoImplicit false

namespace aux_sym_3085.P
open AuxNs1944 aux_sym_2950.T AuxNs2092.K
theorem aux_sym_6683 (hk : aux_sym_3085.aux_sym_7685) (ql : aux_sym_3085.AuxNs300) (cmp : aux_sym_3085.auxDef_10406) (aux_sym_6125 : aux_sym_3085.auxDef_578) : aux_sym_3085.auxDef_5761 := by
  intro g G _ e Λ u B I₁ I₂ I _ _ _ H₁ H₂ H y₁ y₂ y j k s₁ s₂ s h a
  obtain ⟨q₁, C₁, b₁⟩ := aux_sym_6125 g G e Λ u B I₁ H₁ y₁ s₁
  obtain ⟨q, C₀, b⟩ := aux_sym_6125 g G e Λ u B I H y s
  obtain ⟨h_step_45895, t₁, n₁, v₁⟩ := s₁.ex
  obtain ⟨h_step_9030, t₂, n₂, v₂⟩ := s₂.ex
  obtain ⟨ϑ, t, n, v⟩ := s.ex
  have f₁ := (MatrixRingHomNs7.sym (MatrixRingHomNs7.aux_sym_3597 H₁) t₁.diff n₁ t₁.aux_sym_5201 v₁).aux_sym_176 j
  have f₂ := MatrixRingHomNs7.sym (MatrixRingHomNs7.aux_sym_3597 H₂) t₂.diff n₂ t₂.aux_sym_5201 v₂
  have α := f₁.aux_sym_4751 f₂
  have β := (MatrixRingHomNs7.sym (MatrixRingHomNs7.aux_sym_3597 H) t.diff n t.aux_sym_5201 v).aux_sym_176 k
  rw [MatrixRingHomNs7.aux_sym_378 h] at α
  obtain ⟨m, Λ', F, le, T⟩ := B.aux_sym_3763
  obtain ⟨⟨C, cp, hC⟩, -⟩ := aux_sym_9507.aux_sym_5846 B.aux_sym_5846.2
  have pr : ∀ z w, z - w ∈ Λ → ∃ c : ℂ, F z = c • F w := fun z w m => (T.inj z w).2 (le m)
  obtain ⟨K, hK⟩ := cmp _ _ _ _ e _ _ F C α.diff β.diff (fun z => ⟨α.ne z, β.ne z⟩) ⟨isOpen_univ, isPreconnected_univ, complex_of_deriv_lem_4 isOpen_univ T.diff.differentiableOn,
    fun z _ => T.ne z, ⟨C, cp, Set.subset_univ _, fun z _ => (hC z).imp fun w h => ⟨h.1, pr z w h.2⟩⟩, fun z _ => T.aux_sym_8220 z⟩ cp fun z => (hC z).imp fun w h => ⟨h.1, (pr z w h.2).elim fun c r => by
      have p := α.aux_sym_5201 _ h.2 w
      have p' := β.aux_sym_5201 _ h.2 w
      rw [add_sub_cancel] at p p'
      exact ⟨_, c, p, p', r⟩⟩
  have key : ∀ a, j * aux_sym_7115 (ht ∘ y₁) a ≤ k * aux_sym_7115 (ht ∘ y) a + (K + j * C₁ + k * C₀) / 2 := fun a => by
    obtain ⟨z, m⟩ := B.aux_sym_1139 a
    obtain ⟨c, p⟩ := α.val z a m
    obtain ⟨c', p'⟩ := β.val z a m
    have w : |ht (aux_sym_4751 (aux_sym_176 j (aux_sym_4751 (y₁ a) (y₁ (-a)))) (aux_sym_4751 (y₂ a) (y₂ (-a)))) - ht (aux_sym_176 k (aux_sym_4751 (y a) (y (-a))))| ≤ K := hK z _ _ c c' p p'
    have m' : (-z, -a) ∈ u := neg_mem m
    rw [(hk _ _ (aux_sym_176 j (aux_sym_4751 (y₁ a) (y₁ (-a)))) (aux_sym_4751 (y₂ a) (y₂ (-a)))).2.2.2.1 ((f₁.val z a m).elim fun _ r => MatrixRingHomNs7.aux_sym_1030 (f₁.ne z) r) ((f₂.val z a m).elim fun _ r => MatrixRingHomNs7.aux_sym_1030 (f₂.ne z) r),
      (hk _ I (aux_sym_4751 (y₁ a) (y₁ (-a))) 0).2.2.2.2.1, (hk _ I (aux_sym_4751 (y a) (y (-a))) 0).2.2.2.2.1,
      (hk _ _ (y₁ a) (y₁ (-a))).2.2.2.1 ((v₁ z a m).elim fun _ r => MatrixRingHomNs7.aux_sym_1030 (n₁ z) r) ((v₁ _ _ m').elim fun _ r => MatrixRingHomNs7.aux_sym_1030 (n₁ _) r),
      (hk _ _ (y a) (y (-a))).2.2.2.1 ((v z a m).elim fun _ r => MatrixRingHomNs7.aux_sym_1030 (n z) r) ((v _ _ m').elim fun _ r => MatrixRingHomNs7.aux_sym_1030 (n _) r)] at w
    linarith [(abs_le.1 w).2, (hk _ I (aux_sym_4751 (y₂ a) (y₂ (-a))) 0).1, mul_le_mul_of_nonneg_left (abs_le.1 (b₁ a)).1 j.cast_nonneg, mul_le_mul_of_nonneg_left (abs_le.1 (b a)).2 k.cast_nonneg]
  refine MatrixRingHomNs7.fin (K := (K + j * C₁ + k * C₀) / 2) fun n => ?_
  have w := key (n • a)
  rwa [(ql G _ q₁.2).1, (ql G _ q.2).1, mul_left_comm, mul_left_comm (k : ℝ)] at w
end aux_sym_3085.P
