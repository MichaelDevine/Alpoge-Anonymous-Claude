import Proofs.SchemesCurves.TorsionPointsDiffDerivNorm
import Proofs.CoreArithmetic.SchemesCurvesNs826CoreArithmeticEq

set_option autoImplicit false
noncomputable section
namespace TorsionPoints.P.SchemesCurvesNs826
open AbelianSetting CategoryTheory AlgebraicGeometry MonObj TorsionPoints Matrix

variable {K : Ground} {A B : AbelianVariety K} {g g' : ℕ}

theorem schemes_curves_prop_lem_442 (Φ : MatrixLinearNs718 A g) (Φ' : MatrixLinearNs718 B g') (X : ℕ)
    (hD : Dual (G := A.toGrp) (H := B.toGrp) Φ.t Φ'.t (Hom Φ.L Φ'.L ⊤)) (hT : CoreArithmeticNs1952 Φ.L Φ'.L X) :
    CoreArithmeticNs3080 X A B := by
  obtain ⟨N, val_fld_4070, hNX, hN⟩ := hT
  refine ⟨N, val_fld_4070, hNX, fun n hn φ hφ h_step_hyp_49662 => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ+, (m : ℕ) = n := ⟨⟨n, Nat.pos_of_ne_zero hn⟩, rfl⟩
  have h_step_hyp_50694 : ∀ p, Φ.t m (Multiplicative.ofAdd p) ^ (m : ℕ) = 1 :=
    fun p => ((Φ.IsMatrixMatrixExistsPred12 m).2 _).1 (MonoidHom.mem_range.2 ⟨_, rfl⟩)
  obtain ⟨M, hM⟩ := matrix_zmod_eq_of_inj_lem (Φ.t m) (Φ'.t m) (Φ.IsMatrixMatrixExistsPred12 m).2 (Φ'.IsMatrixMatrixExistsPred12 m).1 (Φ'.IsMatrixMatrixExistsPred12 m).2 hφ
  have hc : ∀ s, M * matrix_linear_exists_lem_470 m (Φ.L.ρ s) = matrix_linear_exists_lem_470 m (Φ'.L.ρ s) * M := by
    intro s
    refine core_arithmetic_eq_of_matrix_inj_lem (Φ'.t m) (Φ'.IsMatrixMatrixExistsPred12 m).1 fun p => ?_
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← hM, ← Φ'.law, ← hM, ← Φ.law]
    exact h_step_hyp_49662 s _ (h_step_hyp_50694 p)
  obtain ⟨a, haU, ha⟩ := hN m M hc
  obtain ⟨f, hf⟩ := hD.mor a haU
  refine ⟨f, fun P hP => ?_⟩
  obtain ⟨y, rfl⟩ := MonoidHom.mem_range.1 (((Φ.IsMatrixMatrixExistsPred12 m).2 P).2 hP)
  obtain ⟨p, rfl⟩ : ∃ p, Multiplicative.ofAdd p = y := ⟨Multiplicative.toAdd y, rfl⟩
  refine (hf m p).trans ?_
  rw [ha, smul_mulVec, ofAdd_nsmul, map_pow, ← hM]

theorem schemes_curves_prop_lem_514 (Φ : MatrixLinearNs718 A g) (X : ℕ)
    (hD : Dual (G := A.toGrp) (H := A.toGrp) Φ.t Φ.t (Hom Φ.L Φ.L ⊤)) (hI : TensorLiouvilleNs146 Φ.L X) :
    TensorLiouvilleNs8 X A := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m : ℕ+, (m : ℕ) = n := ⟨⟨n, Nat.pos_of_ne_zero hn⟩, rfl⟩
  obtain ⟨N, val_fld_4070, hNX, hN⟩ := hI m
  refine ⟨N, val_fld_4070, hNX, fun φ hφ h_step_hyp_57348 => ?_⟩
  have h_step_hyp_50694 : ∀ p, Φ.t m (Multiplicative.ofAdd p) ^ (m : ℕ) = 1 :=
    fun p => ((Φ.IsMatrixMatrixExistsPred12 m).2 _).1 (MonoidHom.mem_range.2 ⟨_, rfl⟩)
  obtain ⟨M, hM⟩ := matrix_zmod_eq_of_inj_lem (Φ.t m) (Φ.t m) (Φ.IsMatrixMatrixExistsPred12 m).2 (Φ.IsMatrixMatrixExistsPred12 m).1 (Φ.IsMatrixMatrixExistsPred12 m).2 hφ
  have hc : ∀ u ∈ Hom Φ.L Φ.L ⊤, M * IsAbsPropPred2 (ZMod m) u = IsAbsPropPred2 (ZMod m) u * M := by
    intro u hu
    obtain ⟨f, hf⟩ := hD.mor u hu
    refine core_arithmetic_eq_of_matrix_inj_lem (Φ.t m) (Φ.IsMatrixMatrixExistsPred12 m).1 fun p => ?_
    have h1 := hf m (M *ᵥ p)
    have h2 := hf m p
    have h3 := h_step_hyp_57348 f (Φ.t m (Multiplicative.ofAdd p)) (h_step_hyp_50694 p)
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← hM, ← h1, ← hM, ← h2]
    exact h3
  obtain ⟨l, hl⟩ := hN M hc
  refine ⟨l, fun P hP => ?_⟩
  obtain ⟨y, rfl⟩ := MonoidHom.mem_range.1 (((Φ.IsMatrixMatrixExistsPred12 m).2 P).2 hP)
  obtain ⟨p, rfl⟩ : ∃ p, Multiplicative.ofAdd p = y := ⟨Multiplicative.toAdd y, rfl⟩
  rw [hM, ← map_pow, ← ofAdd_nsmul, ← smul_mulVec, hl]
  clear hl
  induction l with
  | nil => simp
  | cons s l ih =>
    simp only [List.map_cons, List.sum_cons, List.prod_cons, add_mulVec, ofAdd_add, map_mul]
    rw [ih, Φ.law]

end TorsionPoints.P.SchemesCurvesNs826

theorem TorsionPoints.P.schemes_curves_eq_lem_968 : TorsionPoints.IsSchemesCurvesEqPred52 := fun _ _ _ _ _ _ Φ Φ' X =>
  ⟨TorsionPoints.P.SchemesCurvesNs826.schemes_curves_prop_lem_442 Φ Φ' X, TorsionPoints.P.SchemesCurvesNs826.schemes_curves_prop_lem_514 Φ X⟩
