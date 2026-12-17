module
public import Proofs.MvPolynomial.MvpolyRingHomAlgHomEq21

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs890.AuxNs4735

open aux_sym_4157 NumberField Height MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037

theorem number_field_finrank_le_of_mvpoly_lem (P : Pair) (m k : ℕ) {N : ℕ} (f : Fin N → P.K)
    (T : Fin P.n → Fin (P.M + 1)) (hT : AlgebraicIndependent ℚ (P.x ∘ T))
    (q : MvPolynomial (Fin (P.M + 1)) ℤ) (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ)
    (hq : aeval P.x q ≠ 0) (hp : ∀ i, aeval P.x q * f i = aeval P.x (p i)) (e : ℕ) :
    ∃ U : P.AuxNs5284 f, ∀ (d : ℕ) (ε : ℝ) (err : ℝ → ℝ),
      (∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), finrank ℚ F = d →
        AuxNs3351 P.x y → ¬ aux_sym_6190 e (y ∘ T) → logHeight (fun i => aeval y (p i)) / d ≤
          m * P.logSumDef_13 y + (k + ε) * (logHeight y / d) + err (Real.log |(discr F : ℝ)|)) →
      P.numberFieldFinrankAlgHomDef_32 m k U d ε err := by
  classical
  obtain ⟨U, h_step_51167, hU⟩ := alg_hom_ne_zero_lem_18 P f T hT e hq
  refine ⟨U, fun d ε err H F _ _ hd φ => ?_⟩
  let g : Fin (P.M + 1) → U.A := fun i => ⟨P.x i, U.aux_sym_6316 i⟩
  have aux_sym_1515 (r : MvPolynomial (Fin (P.M + 1)) ℤ) : ((aeval g r : U.A) : P.K) = aeval P.x r := by
    simpa [g] using
      DFunLike.congr_fun (comp_aeval g (U.A.val : U.A →ₐ[ℚ] P.K).toRingHom.toIntAlgHom) r
  have hφ (r : MvPolynomial (Fin (P.M + 1)) ℤ) : aeval (fun i => φ (g i)) r = φ (aeval g r) := by
    simpa using (DFunLike.congr_fun (comp_aeval g (φ : U.A →+* F).toIntAlgHom) r).symm
  have aux_sym_2955 : (fun i => aeval (fun j => φ (g j)) (p i)) =
      φ ⟨aeval P.x q, h_step_51167⟩ • fun i => φ ⟨f i, U.aux_sym_4011 i⟩ := by
    funext i
    rw [hφ, Pi.smul_apply, smul_eq_mul, ← map_mul]
    congr 1
    apply Subtype.ext
    rw [aux_sym_1515, ← hp]
    rfl
  have hy := H F (fun j => φ (g j)) hd (aux_sym_1130 P U φ) (hU F φ).2
  rwa [aux_sym_2955, logHeight_smul_eq_logHeight _ (hU F φ).1] at hy

end aux_sym_5167.AuxNs890.AuxNs4735
