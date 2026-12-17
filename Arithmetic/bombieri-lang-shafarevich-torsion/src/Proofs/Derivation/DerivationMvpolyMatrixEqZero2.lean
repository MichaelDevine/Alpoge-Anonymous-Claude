import Proofs.MvPolynomial.MvpolyMatrixDet56

set_option autoImplicit false
noncomputable section
namespace aux_sym_7646.E
open MvPolynomial aux_sym_4033.aux_sym_7037
open Filter hiding map

theorem aux_sym_2402.aux_decl_178 (aux_sym_9404 : derivationMvpolyMatrixDef_5) {s N : ℕ} {F : aux_sym_6570 s N ℂ} (g : GL (Fin N) ℂ) (t : ∀ Y, mvpolyMatrixSumDef_6 Y F = 0 → Y = 0) (D : Derivation ℚ ℂ ℂ)
    (a1 : ∀ α, D (F.coeff α) = 0) (a2 : ∀ α, D ((aux_sym_6299 g.val F).coeff α) = 0) : g.val.map D = 0 := by
  have aux_sym_9322 : ∀ {F : aux_sym_6570 s N ℂ}, (∀ α, D (F.coeff α) = 0) → derivationCoeffSumDef D F = 0 := fun {F} a =>
    MvPolynomial.ext _ _ fun α => (((aux_sym_9404 s N ℂ F).2.2.2.2.2.2.2.2.2 ℚ D).1 α).trans (a α)
  have h2 := aux_sym_9322 a2
  have z : ∀ w : Matrix (Fin N) (Fin N) ℂ, aux_sym_6299 w (0 : aux_sym_6570 s N ℂ) = 0 := fun w => map_zero _
  rw [((aux_sym_9404 s N ℂ F).2.2.2.2.2.2.2.2.2 ℚ D).2.2.2 g, aux_sym_9322 a1, z, zero_add, (aux_sym_9404 s N ℂ F).2.2.2.2.2.2.2.1, ← Matrix.mul_assoc, Units.mul_inv,
    Matrix.one_mul] at h2
  have h3 := congrArg (aux_sym_6299 (g⁻¹).val) h2
  rw [(aux_sym_9404 s N ℂ _).2.1, Units.mul_inv, (aux_sym_9404 s N ℂ _).1, z] at h3
  rw [← Matrix.mul_one (g.val.map D), ← g.inv_mul, ← Matrix.mul_assoc, t _ h3, Matrix.zero_mul]

theorem aux_lem_26064 : AuxStruct3 → AuxStruct338 → AuxNs416 detCoeffDef := fun o e D => by
  suffices h : ∀ᶠ k in atTop, detCoeffDef D k 0 from h.exists.imp fun _ a _ => a
  simp only [detCoeffDef, eventually_imp_distrib_left, eventually_all]
  refine fun d t a b i j => ((e.sized _ ℂ D.y _).2 (((o.aux_sym_7306 ℚ ℂ).1 _ _).2 fun δ z => ?_)).1
  have w : ∀ x ∈ aux_sym_6188 D.y, δ x = 0 := fun x m => m.elim (fun q => q ▸ map_zero δ) (z x)
  exact congrFun (congrFun (aux_sym_2402.aux_decl_178 o.aux_sym_6299 (Matrix.GeneralLinearGroup.mkOfDetNeZero D.g d) t δ (fun α => w _ (a α)) fun α => w _ (b α)) i) j
end aux_sym_7646.E
