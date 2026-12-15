import Proofs.SchemesCurves.TorsionPointsDiffDerivNorm

set_option autoImplicit false
noncomputable section
namespace TorsionPoints.P.CoreArithmeticNs1000
open AbelianSetting CategoryTheory MonObj Matrix Multiplicative

variable {K : Ground} {A : AbelianVariety K} {g : ℕ}

def pre (Φ : MatrixLinearNs718 A g) (n : ℕ+) (H : Subgroup (CoreArithmeticNs1034 A)) : AddSubgroup (MatrixLinearNs2372.artinGaloisDef_1040 g → ZMod n) where
  carrier := {p | Φ.t n (ofAdd p) ∈ H}
  zero_mem' := by
    show Φ.t n (ofAdd 0) ∈ H
    rw [ofAdd_zero, map_one]; exact H.one_mem
  add_mem' {a b} ha hb := by
    show Φ.t n (ofAdd (a + b)) ∈ H
    rw [ofAdd_add, map_mul]; exact H.mul_mem ha hb
  neg_mem' {a} ha := by
    show Φ.t n (ofAdd (-a)) ∈ H
    rw [ofAdd_neg, map_inv]; exact H.inv_mem ha

theorem artin_galois_exists_of_submodule_lem (Φ : MatrixLinearNs718 A g) (n : ℕ+) (H : Subgroup (CoreArithmeticNs1034 A)) (h : ∀ P ∈ H, ∀ s, arithmeticAction s P ∈ H) :
    Stab Φ.L n (pre Φ n H) := fun s p hp => by
  show Φ.t n (ofAdd (matrix_linear_exists_lem_470 n (Φ.L.ρ s) *ᵥ p)) ∈ H
  rw [← Φ.law]; exact h _ hp s

theorem IsConvexMeasureExistsPred2 (Φ : MatrixLinearNs718 A g) (n : ℕ+) (P : CoreArithmeticNs1034 A) (hP : P ^ (n : ℕ) = 1) : ∃ p, Φ.t n (ofAdd p) = P := by
  obtain ⟨x, hx⟩ := MonoidHom.mem_range.1 (((Φ.IsMatrixMatrixExistsPred12 n).2 P).2 hP)
  exact ⟨toAdd x, by rw [ofAdd_toAdd]; exact hx⟩

theorem tor (Φ : MatrixLinearNs718 A g) (n : ℕ+) (p : MatrixLinearNs2372.artinGaloisDef_1040 g → ZMod n) : Φ.t n (ofAdd p) ^ (n : ℕ) = 1 :=
  ((Φ.IsMatrixMatrixExistsPred12 n).2 _).1 (MonoidHom.mem_range.2 ⟨_, rfl⟩)

theorem _root_.TorsionPoints.P.convexMeasureDef_20 : TorsionPoints.IsSchemesCurvesEqPred328 := by
  intro K _ A _ g Φ X hD hS hP n hn H hH
  obtain ⟨m, rfl⟩ : ∃ m : ℕ+, (m : ℕ) = n := ⟨⟨n, Nat.pos_of_ne_zero hn⟩, rfl⟩
  have hst := artin_galois_exists_of_submodule_lem Φ m H (fun P h s => (hH P h).2 s)
  obtain ⟨MatrixLinearNs996, -, -, val_fld_4070, h_step_hyp_3530, -⟩ := hS 1 ⊥ (fun s p hp => by
    rw [AddSubgroup.mem_bot] at hp ⊢; rw [hp, Matrix.mulVec_zero])
  have hX : 1 ≤ X := le_trans val_fld_4070 h_step_hyp_3530
  by_cases hpr : (m : ℕ).Prime ∧ X < m
  · obtain ⟨u, hu, h1, h2⟩ := hP m (pre Φ m H) hst hpr.1 hpr.2
    obtain ⟨f, hf⟩ := hD.mor u hu
    refine ⟨1, f, one_pos, hX, ?_, ?_, fun _ _ P h_step_hyp_35220 => ?_⟩
    · intro P h_mem_hyp_3346
      obtain ⟨p, rfl⟩ := IsConvexMeasureExistsPred2 Φ m P h_mem_hyp_3346
      exact (congrArg (· ∈ H) (hf m p)).mpr (h1 p)
    · intro P h_step_hyp_35220
      obtain ⟨p, rfl⟩ := IsConvexMeasureExistsPred2 Φ m P (hH P h_step_hyp_35220).1
      refine ⟨Φ.t m (ofAdd p), tor Φ m p, ?_⟩
      rw [pow_one]
      exact (hf m p).trans (congrArg (fun x => Φ.t m (ofAdd x)) (h2 p h_step_hyp_35220))
    · obtain ⟨p, rfl⟩ := IsConvexMeasureExistsPred2 Φ m P (hH P h_step_hyp_35220).1
      exact (hf m p).trans (congrArg (fun x => Φ.t m (ofAdd x)) (h2 p h_step_hyp_35220))
  · obtain ⟨N, u, hu, hN, hNX, h1, h2⟩ := hS m (pre Φ m H) hst
    obtain ⟨f, hf⟩ := hD.mor u hu
    refine ⟨N, f, hN, hNX, ?_, ?_, fun h_eq_hyp_8490 h2' => absurd ⟨h_eq_hyp_8490, h2'⟩ hpr⟩
    · intro P h_mem_hyp_3346
      obtain ⟨p, rfl⟩ := IsConvexMeasureExistsPred2 Φ m P h_mem_hyp_3346
      exact (congrArg (· ∈ H) (hf m p)).mpr (h1 p)
    · intro P h_step_hyp_35220
      obtain ⟨p, rfl⟩ := IsConvexMeasureExistsPred2 Φ m P (hH P h_step_hyp_35220).1
      obtain ⟨q, hq⟩ := h2 p h_step_hyp_35220
      refine ⟨Φ.t m (ofAdd q), tor Φ m q, ?_⟩
      rw [← map_pow (Φ.t m), ← ofAdd_nsmul, ← hq]
      exact hf m q

end TorsionPoints.P.CoreArithmeticNs1000
