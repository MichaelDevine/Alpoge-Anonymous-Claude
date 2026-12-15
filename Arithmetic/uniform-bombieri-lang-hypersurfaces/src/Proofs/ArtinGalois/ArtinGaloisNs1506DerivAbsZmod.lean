module
public import Proofs.ArtinGalois.ArtinGaloisNs1506MvpolyPoly500

@[expose] public section

namespace Corollaries.CoreArithmeticNs3564.ArtinGaloisNs1506

open AbcStatement Matrix MvPolynomial

namespace ArtinGaloisNs2464

variable {p : ℕ}

noncomputable def IsDerivAbsZmodEqPred (u : Algebraic2)
    (x y : (Fin 2 → ZMod 2) → (Fin 2 → ZMod p) → Algebraic2) : mvpolyPolyDef_500 p → Algebraic2
  | none => u / 2
  | some (false, h, a) => x h a
  | some (true, h, a) => y h a

theorem artin_galois_eq_of_mvpoly_poly_lem_298 (Λ : PeriodPair) (u : Algebraic2)
    (x y : (Fin 2 → ZMod 2) → (Fin 2 → ZMod p) → Algebraic2) (hu : (u : ℂ) = Λ.g₂)
    (hxy : ∀ h a, (x h a : ℂ) = Λ.weierstrassP (matrixZmodZmodDef_12 Λ h a) ∧
      (y h a : ℂ) = Λ.derivWeierstrassP (matrixZmodZmodDef_12 Λ h a))
    (P : MvPolynomial (mvpolyPolyDef_500 p) ℤ) :
    ((aeval (IsDerivAbsZmodEqPred u x y) P : Algebraic2) : ℂ) = aeval (derivAbsDef Λ) P := by
  have core_arithmetic_eq_lem_15176 : (fun v => ((IsDerivAbsZmodEqPred u x y v : Algebraic2) : ℂ)) = derivAbsDef Λ := by
    funext v
    rcases v with _ | ⟨_ | _, h, a⟩
    · simp only [IsDerivAbsZmodEqPred, derivAbsDef, IntermediateField.coe_div, hu]
      rfl
    · exact (hxy h a).1
    · exact (hxy h a).2
  rw [← core_arithmetic_eq_lem_15176]
  exact comp_aeval_apply (IsDerivAbsZmodEqPred u x y)
    (IntermediateField.val (algebraicClosure ℚ ℂ)).toRingHom.toIntAlgHom P

theorem artin_galois_eq_of_mvpoly_poly_lem_380 (σ : Algebraic2 ≃ₐ[ℚ] Algebraic2) (u : Algebraic2)
    (x y : (Fin 2 → ZMod 2) → (Fin 2 → ZMod p) → Algebraic2) (g : Matrix (Fin 2) (Fin 2) (ZMod p))
    (hu : σ u = u) (hg : ∀ h a, σ (x h a) = x h (a ᵥ* g) ∧ σ (y h a) = y h (a ᵥ* g))
    (P : MvPolynomial (mvpolyPolyDef_500 p) ℤ) :
    σ (aeval (IsDerivAbsZmodEqPred u x y) P) = aeval (IsDerivAbsZmodEqPred u x y) (rename (mvpolyPolyDef_242 g) P) := by
  have core_arithmetic_eq_lem_15176 : (fun v => σ (IsDerivAbsZmodEqPred u x y v)) = IsDerivAbsZmodEqPred u x y ∘ mvpolyPolyDef_242 g := by
    funext v
    rcases v with _ | ⟨_ | _, h, a⟩
    · simp [IsDerivAbsZmodEqPred, mvpolyPolyDef_242, hu, map_ofNat]
    · exact (hg h a).1
    · exact (hg h a).2
  rw [aeval_rename, ← core_arithmetic_eq_lem_15176]
  exact comp_aeval_apply (IsDerivAbsZmodEqPred u x y) σ.toAlgHom.toRingHom.toIntAlgHom P

end ArtinGaloisNs2464

open ArtinGaloisNs2464 in
theorem artin_galois_eq_lem_7042 : ArtinGaloisNs2464 := by
  intro hfix hshift p _ L j Λ A Q N S b a k hL hS
  obtain ⟨-, -, ⟨u, -, hu, -⟩, x, y, hxy, hσ⟩ := hL
  set P := mvpolyPolyMvpolyDef_100 Q S b a k
  have hmem : aeval (IsDerivAbsZmodEqPred (u : Algebraic2) x y) P ∈ L := by
    refine hfix L _ fun σ h_step_hyp_33240 => ?_
    obtain ⟨g, hgA, hunit, hg⟩ := hσ σ h_step_hyp_33240
    have hu' : σ (u : Algebraic2) = u := (IntermediateField.mem_fixingSubgroup_iff _ σ).mp h_step_hyp_33240 u u.2
    rw [artin_galois_eq_of_mvpoly_poly_lem_380 σ _ x y g hu' hg,
      hshift p Q N S b a k g hunit fun i m => hS i m g hgA hunit]
  exact ⟨⟨_, hmem⟩, artin_galois_eq_of_mvpoly_poly_lem_298 Λ _ x y hu hxy P⟩

end Corollaries.CoreArithmeticNs3564.ArtinGaloisNs1506
