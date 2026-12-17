module
public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField4

@[expose] public section

namespace AuxNs3019.AuxNs6114.AuxNs3397

open aux_sym_4157 Matrix MvPolynomial

namespace AuxNs5408

variable {p : ℕ}

noncomputable def zmodDef_221 (u : aux_sym_335)
    (x y : (Fin 2 → ZMod 2) → (Fin 2 → ZMod p) → aux_sym_335) : auxDef_4741 p → aux_sym_335
  | none => u / 2
  | some (false, h, a) => x h a
  | some (true, h, a) => y h a

theorem complex_aeval_eq_of_weierstrass_lem (Λ : PeriodPair) (u : aux_sym_335)
    (x y : (Fin 2 → ZMod 2) → (Fin 2 → ZMod p) → aux_sym_335) (hu : (u : ℂ) = Λ.g₂)
    (hxy : ∀ h a, (x h a : ℂ) = Λ.weierstrassP (aux_sym_8280 Λ h a) ∧
      (y h a : ℂ) = Λ.derivWeierstrassP (aux_sym_8280 Λ h a))
    (P : MvPolynomial (auxDef_4741 p) ℤ) :
    ((aeval (zmodDef_221 u x y) P : aux_sym_335) : ℂ) = aeval (weierstrassComplexDef_3 Λ) P := by
  have aux_sym_6589 : (fun v => ((zmodDef_221 u x y v : aux_sym_335) : ℂ)) = weierstrassComplexDef_3 Λ := by
    funext v
    rcases v with _ | ⟨_ | _, h, a⟩
    · simp only [zmodDef_221, weierstrassComplexDef_3, IntermediateField.coe_div, hu]
      rfl
    · exact (hxy h a).1
    · exact (hxy h a).2
  rw [← aux_sym_6589]
  exact comp_aeval_apply (zmodDef_221 u x y)
    (IntermediateField.val (algebraicClosure ℚ ℂ)).toRingHom.toIntAlgHom P

theorem aeval_eq_of_mvpoly_matrix_lem_2 (σ : aux_sym_335 ≃ₐ[ℚ] aux_sym_335) (u : aux_sym_335)
    (x y : (Fin 2 → ZMod 2) → (Fin 2 → ZMod p) → aux_sym_335) (g : Matrix (Fin 2) (Fin 2) (ZMod p))
    (hu : σ u = u) (hg : ∀ h a, σ (x h a) = x h (a ᵥ* g) ∧ σ (y h a) = y h (a ᵥ* g))
    (P : MvPolynomial (auxDef_4741 p) ℤ) :
    σ (aeval (zmodDef_221 u x y) P) = aeval (zmodDef_221 u x y) (rename (matrixZmodDef_7 g) P) := by
  have aux_sym_6589 : (fun v => σ (zmodDef_221 u x y v)) = zmodDef_221 u x y ∘ matrixZmodDef_7 g := by
    funext v
    rcases v with _ | ⟨_ | _, h, a⟩
    · simp [zmodDef_221, matrixZmodDef_7, hu, map_ofNat]
    · exact (hg h a).1
    · exact (hg h a).2
  rw [aeval_rename, ← aux_sym_6589]
  exact comp_aeval_apply (zmodDef_221 u x y) σ.toAlgHom.toRingHom.toIntAlgHom P

end AuxNs5408

open AuxNs5408 in
theorem aux_lem_22506 : AuxNs5408 := by
  intro hfix hshift p _ L j Λ A Q N S b a k hL hS
  obtain ⟨-, -, ⟨u, -, hu, -⟩, x, y, hxy, hσ⟩ := hL
  set P := mvpolyMatrixZmodDef_3 Q S b a k
  have hmem : aeval (zmodDef_221 (u : aux_sym_335) x y) P ∈ L := by
    refine hfix L _ fun σ h_step_29290 => ?_
    obtain ⟨g, hgA, hunit, hg⟩ := hσ σ h_step_29290
    have hu' : σ (u : aux_sym_335) = u := (IntermediateField.mem_fixingSubgroup_iff _ σ).mp h_step_29290 u u.2
    rw [aeval_eq_of_mvpoly_matrix_lem_2 σ _ x y g hu' hg,
      hshift p Q N S b a k g hunit fun i m => hS i m g hgA hunit]
  exact ⟨⟨_, hmem⟩, complex_aeval_eq_of_weierstrass_lem Λ _ x y hu hxy P⟩

end AuxNs3019.AuxNs6114.AuxNs3397
