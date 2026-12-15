module
public import Proofs.PolynomialRings.PolynomialRingsNs1596PolynomialRingsEq

@[expose] public section

noncomputable section
namespace Arithmetic2.PolynomialRingsNs264.PolynomialRingsNs1596

open AbcStatement NumberField Height MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm

theorem finrank_eq_of_mvpoly_poly_lem (P : Pair) (m k : ℕ) {N : ℕ} (f : Fin N → P.K)
    (T : Fin P.n → Fin (P.M + 1)) (hT : AlgebraicIndependent ℚ (P.x ∘ T))
    (q : MvPolynomial (Fin (P.M + 1)) ℤ) (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ)
    (hq : aeval P.x q ≠ 0) (hp : ∀ i, aeval P.x q * f i = aeval P.x (p i)) (e : ℕ) :
    ∃ U : P.PolynomialRingsNs1768 f, ∀ (d : ℕ) (ε : ℝ) (err : ℝ → ℝ),
      (∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), finrank ℚ F = d →
        Specialises P.x y → ¬ Exceptional e (y ∘ T) → logHeight (fun i => aeval y (p i)) / d ≤
          m * P.IsPrimeSpectrumIdealNormIdealLtPred4 y + (k + ε) * (logHeight y / d) + err (Real.log |(discr F : ℝ)|)) →
      P.LogHeightDiscrFinrankStruct20 m k U d ε err := by
  classical
  obtain ⟨U, h_mem_hyp_3974, hU⟩ := polynomial_rings_exists_lem_312 P f T hT e hq
  refine ⟨U, fun d ε err H F _ _ hd φ => ?_⟩
  let g : Fin (P.M + 1) → U.A := fun i => ⟨P.x i, U.matrix_linear_mem_lem_1556 i⟩
  have zmodDef_48 (r : MvPolynomial (Fin (P.M + 1)) ℤ) : ((aeval g r : U.A) : P.K) = aeval P.x r := by
    simpa [g] using
      DFunLike.congr_fun (comp_aeval g (U.A.val : U.A →ₐ[ℚ] P.K).toRingHom.toIntAlgHom) r
  have hφ (r : MvPolynomial (Fin (P.M + 1)) ℤ) : aeval (fun i => φ (g i)) r = φ (aeval g r) := by
    simpa using (DFunLike.congr_fun (comp_aeval g (φ : U.A →+* F).toIntAlgHom) r).symm
  have supp_deg_mem_lem : (fun i => aeval (fun j => φ (g j)) (p i)) =
      φ ⟨aeval P.x q, h_mem_hyp_3974⟩ • fun i => φ ⟨f i, U.artin_galois_mem_lem_482 i⟩ := by
    funext i
    rw [hφ, Pi.smul_apply, smul_eq_mul, ← map_mul]
    congr 1
    apply Subtype.ext
    rw [zmodDef_48, ← hp]
    rfl
  have hy := H F (fun j => φ (g j)) hd (artin_galois_prop_of_inj_lem_4 P U φ) (hU F φ).2
  rwa [supp_deg_mem_lem, logHeight_smul_eq_logHeight _ (hU F φ).1] at hy

end Arithmetic2.PolynomialRingsNs264.PolynomialRingsNs1596
