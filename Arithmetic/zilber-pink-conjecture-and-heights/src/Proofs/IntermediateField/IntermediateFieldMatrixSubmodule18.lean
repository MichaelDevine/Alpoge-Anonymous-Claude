import Proofs.IntermediateField.IntermediateFieldMatrixTraceEq
import Proofs.IntermediateField.IntermediateFieldPolyMatrixLe11

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.aux_sym_5021.AuxNs3076
open aux_sym_6671 aux_sym_6671.L Matrix AuxNs924 IntermediateField Module
open aux_sym_6671.Top.U hiding aux_sym_10453
open aux_sym_6671.W (aux_sym_816 auxDef_194)
variable {F G : Sc} {R n m : ℕ} {D H : AuxStruct54}

theorem aux_sym_5283 (h : aux_sym_10637 F G) (aux_sym_10256 : aux_sym_6671.F.aux_sym_3740) (aux_sym_5655 : aux_sym_6671.F.AuxNs5713) (sp : aux_sym_2902.auxDef_11408) (li : aux_sym_556 F) (aux_sym_9323 : aux_sym_8373 F) (aux_sym_1168 : aux_sym_5127 F) (sub : matrixLinearMapDef_8 F) :
    auxDef_4967 G := fun D c 𝔱 U R b r => by
  have g := h.1
  have s := (aux_iff_lem_965.1 b.1).1.mono (aux_sym_4613 g R)
  have u := (aux_sym_1168.1 D c 𝔱 R b).1 U r
  obtain ⟨H, φ, inj, hom, la, z⟩ := Top.AuxNs5526.aux_lem_28615 aux_sym_10256 sp r.1.1 ((aux_sym_5655 D U c).2 r.1).2.1
  have iq := Top.AuxNs5526.linear_map_eq_of_matrix_lem_2 inj
  have e : U = LinearMap.range (φ.map (Int.cast : ℤ → ℚ)).mulVecLin := (Top.AuxNs5526.aux_eq_lem_6078 la).trans (Submodule.map_top _)
  have hq := Top.AuxNs5526.aux_eq_lem_1586 hom ℚ
  rw [← Top.AuxNs5526.aux_eq_lem_14906] at z
  obtain ⟨H', β, β', ψ, aux_sym_8407, -, -, aux_sym_5404, aux_sym_9087, aux_sym_7089, aux_sym_4226, aux_sym_3940, h_step_40029⟩ := sub D H _ (φ.map Int.cast) c s (aux_sym_332 iq) hq (e ▸ u) (b.2.2.2.mono (aux_sym_4613 g R)) z
  rw [← e] at h_step_40029
  have i : Function.Injective (ψ.map (Int.cast : ℤ → ℚ)).mulVec := fun x y q => by
    rw [aux_sym_3940, ← mulVec_mulVec, ← mulVec_mulVec] at q
    simpa [aux_sym_5404] using congrArg (β' *ᵥ ·) (LinearMap.ker_eq_bot.1 iq q)
  have w : ψ.map (Int.cast : ℤ → ℝ) = aux_sym_4062 (φ.map Int.cast) * aux_sym_4062 β := by rw [← aux_eq_lem_15563, ← aux_sym_3940]; exact (Top.AuxNs5526.aux_eq_lem_14906 ψ).symm
  have Λ := aux_sym_3000.AuxNs3592.comap_of_matrix_lem_3 aux_sym_10256 aux_sym_5655 sp b.2.1 r (φ := ψ) (fun x y q => aux_sym_2902.aux_injective_lem_79 (i ((aux_sym_2902.aux_eq_lem_11509 ψ x).symm.trans
      ((congrArg aux_sym_7755 q).trans (aux_sym_2902.aux_eq_lem_11509 ψ y))))) (fun x => Matrix.map_injective (Int.castRingHom ℚ).injective_int (by
    have a := fun {n} (L : MatrixSumStruct n) x => show (ad L ℤ x).map (Int.castRingHom ℚ) = ad L ℚ _ from aux_sym_4354.aux_eq_lem_10227 (c := L.c) _ x
    simp only [Matrix.map_mul, a, aux_sym_192]
    rw [show ψ.map (Int.castRingHom ℚ) = _ from aux_sym_3940, Matrix.mul_assoc, aux_sym_8407.2.2.1, ← Matrix.mul_assoc, hq, mulVec_mulVec, Matrix.mul_assoc]))
    h_step_40029 (by rw [w, ← mulVec_mulVec, ← Matrix.mul_assoc, show aux_sym_4062 β *ᵥ _ = _ from aux_sym_9087]; exact (congrArg (· * aux_sym_4062 β) z).trans (Matrix.zero_mul _))
  obtain ⟨s1, s2⟩ := aux_iff_lem_965.1 aux_sym_7089
  refine ⟨H', _, ψ, _, Λ, aux_lem_32202 (h.aux_sym_333 R 2) aux_sym_7089, aux_sym_5784.mono (h.aux_sym_333 R 3) fun x q => ?_, aux_sym_4226.mono (h.aux_sym_333 R 2), fun k => aux_sym_8505 (aux_lem_21782 g (aux_sym_8675 g s1.1)
    (b.2.2.2.mono (up g R 0 3) k) (of_matrix_card_lem_8 g s1.1 ((Fintype.card_fin _).trans_le s1.2.1) (aux_sym_4226.map (Int.castRingHom ℝ)) s2 k)) (h.aux_sym_333 R 4)⟩
  obtain ⟨y, aux_sym_2778, y2⟩ := (Submodule.span_le (p := Submodule.map (ψ.map (Int.cast : ℤ → ℚ)).mulVecLin (Submodule.span ℚ
    {x ∈ 𝔱.comap (ψ.map (Int.cast : ℤ → ℚ)).mulVecLin | aux_sym_8288 (F (F (F R))) x}))).2 (fun v a => by
      obtain ⟨y, aux_sym_2778, rfl⟩ := Λ.tor.ge a.1
      exact ⟨y, Submodule.subset_span ⟨aux_sym_2778, aux_sym_1952 li s1.1 s1.2.1 i (aux_sym_4226.map (Int.castRingHom ℚ)) a.2⟩, rfl⟩)
    (((aux_sym_9323 D _ U 𝔱 s).2.2.2 u).1 (b.2.2.1.mono (aux_sym_4613 g R)) (Λ.tor.le ⟨x, q, rfl⟩))
  exact i y2 ▸ aux_sym_2778

end aux_sym_4729.aux_sym_5021.AuxNs3076
