import Proofs.Matrix.MatrixTraceSubmodule14
import Proofs.NumberField.NumberFieldMatrixTrace12
import Proofs.MvPolynomial.MvpolyMatrixSubmodule18
import Proofs.Matrix.MatrixTraceFinrank4
import Proofs.Matrix.MatrixTraceFinrank14

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_7288.G
open Matrix aux_sym_9078
open aux_sym_9078.aux_sym_6091.G hiding aux_decl_215 aux_sym_216
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem aux_lem_13097 (F : aux_sym_2504) (aux_sym_10256 : aux_sym_3740) (aux_sym_5655 : AuxNs5713) (aux_sym_1009 : aux_sym_6662.auxDef_4536) (ms : traceSubmoduleComplexDef_2) (aux_sym_4651 : aux_sym_7320.auxDef_6398) (aux_sym_407 : submoduleDef_53) (aux_sym_2767 : aux_sym_3620.auxDef_8300) (aux_sym_9096 : submoduleCardSumDef) :
    auxDef_2241 := by
  rintro g r M Y R₀ hR hg hr - hY
  obtain ⟨c, c1, c0, red⟩ := aux_sym_1009 g R₀ hR hg
  have aux_sym_10729 := hR.E 1
  have g2 := AuxNs893.R.aux_sym_5847 hR hg hg
  have r2 := AuxNs893.R.aux_sym_5847 hR hr hr
  have aux_sym_7014 := AuxNs893.R.card_le_lem_379 (aux_sym_10729.E 1) (AuxNs893.R.aux_sym_5847 aux_sym_10729 g2 r2)
  have aux_sym_619 := AuxNs893.R.card_le_lem_379 aux_sym_10729 g2
  have aux_sym_2634 := AuxNs893.R.card_le_lem_119 aux_sym_10729 (AuxNs893.R.aux_sym_5847 hR hg hr)
  obtain ⟨e₁, b₁, ms⟩ := ms _ _ c c0 _ aux_sym_10729 g2 r2 c1
  obtain ⟨e₂, b₂, aux_sym_4651⟩ := aux_sym_4651 _ c c0 _ aux_sym_10729 g2 c1
  obtain ⟨e₃, b₃, aux_sym_407⟩ := aux_sym_407 _ _ aux_sym_10729 g2
  obtain ⟨e₄, b₄, aux_sym_9096⟩ := aux_sym_9096 _ _ ((aux_sym_10729.E 1).E 1) aux_sym_7014
  obtain ⟨C, h_step_42786, aux_sym_2767⟩ : ∃ C : ℕ, C ≤ aux_sym_3620.E 12 (aux_sym_3620.E 1 R₀) ∧ aux_sym_3620.AuxNs3778 (g + g) c C := ⟨_, le_rfl, aux_sym_2767 _ c _ aux_sym_10729 g2 c0 c1⟩
  simp only [aux_sym_3620.aux_eq_lem_9873] at aux_sym_7014 aux_sym_619 aux_sym_2634 b₁ b₂ b₃ b₄ h_step_42786
  obtain ⟨X, hX⟩ : ∃ X, X = (Y + 2) ^ e₁ := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = ((X + 2) ^ e₂ + 2) ^ e₃ := ⟨_, rfl⟩
  refine ⟨_, ?_, fun G _ ρ π 𝒯 𝔲 b κ N t D u hκ _ hb cl a ha s1 s2 => card_lem_118 F aux_sym_10256 aux_sym_5655 (Y := Y) (X := X) (X₁ := W + C * W ^ 2)
    (X₃ := (Fintype.card (aux_sym_6975 (g + g) × aux_sym_6975 (g + g)) * ((W + C * W ^ 2) * X) + (W + C * W ^ 2) * X + 2) ^ e₄) red
    (fun 𝔥 T x y z => ?_) (fun 𝔥 𝔫 τ aux_sym_3555 aux_sym_10014 aux_sym_1530 le nz sp => ?_) (fun ι A h x hx => ?_) M G ρ π 𝒯 𝔲 b κ N t D u hκ hb cl a ha s1
    (aux_lem_12831 s2)⟩
  · refine aux_sym_3620.up (aux_sym_3620.aux_sym_302 (k := 14) hR ?_)
    rw [aux_sym_2926, hW, hX]
    generalize Fintype.card (aux_sym_6975 ((g + g) + (r + r)) × aux_sym_6975 ((g + g) + (r + r))) = y₁, Fintype.card (aux_sym_6975 (g + g) × aux_sym_6975 (g + g)) = y₂,
      Fintype.card (aux_sym_6975 (g + r)) = y₃ at aux_sym_7014 aux_sym_619 aux_sym_2634 ⊢
    repeat' first | exact aux_sym_3620.Le.aux_decl_256 (aux_sym_3620.up (by with_reducible assumption) (by norm_num)) | exact aux_sym_3620.Le.aux_decl_256 (aux_sym_3620.aux_sym_8093 _ (by with_reducible assumption)) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow) | (apply aux_sym_3620.Le.aux_lem_283; decide)
  · obtain ⟨h, l, p, q, -⟩ := ms 𝔥 T Y x y z
    exact ⟨h, fun k i j => by rw [hX]; exact_mod_cast (p k i j).1, q⟩
  · obtain ⟨N₀, d0, n0⟩ := (aux_sym_4651 𝔥 τ aux_sym_10014).2 X (Nat.cast_nonneg _) fun x hx => Submodule.span_mono (fun _ h => And.intro h.1
      (h.2.imp fun _ h => And.intro h.2.symm fun i j => by exact_mod_cast h.1 i j)) (sp hx)
    obtain ⟨N', n1, d1⟩ := aux_sym_407 𝔥 𝔫 τ N₀ aux_sym_10014 aux_sym_1530.1 le nz ((aux_sym_5655 _ 𝔫 τ).2 aux_sym_1530).2.1 d0
    obtain ⟨v, vb, pj⟩ := aux_sym_2767 𝔫 τ N' aux_sym_3555 aux_sym_1530.1 d1
    have : N' ≤ W := hW ▸ n1.trans (Nat.pow_le_pow_left (Nat.add_le_add_right (by exact_mod_cast n0) 2) _)
    refine ⟨N', v, ⟨d1.1, pj⟩, this.trans (Nat.le_add_right _ _), fun p q => ?_⟩
    have y : |v p q| ≤ (C * N' ^ 2 : ℕ) := by exact_mod_cast vb p q
    exact y.trans (Int.ofNat_le.2 ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left this 2)).trans (Nat.le_add_left _ _)))
  · refine Submodule.span_mono ?_ ((aux_sym_9096 ι _ A 0 fun i => ⟨Int.natCast_nonneg _, h i⟩).1 x hx)
    rintro _ ⟨z, p, q⟩
    exact ⟨z, fun k => by exact_mod_cast p k, q⟩
end aux_sym_2832.aux_sym_7288.G
