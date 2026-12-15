import Proofs.WittSubspace.ExplicitInequalitiesWittSubspaceExists
import Proofs.WittSubspace.PolynomialRingsNs106Prod66

noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs612.ExplicitInequalities
open WittSubspaceNs424 NumberField Height MvPolynomial Module Arithmetic2.V Arithmetic2.V.PolynomialRingsNs106

namespace AbelianHeightsNs478

private theorem combinatorics_graph_le_lem_1332 {G : ℕ → ℕ} (hG : EffectiveForm.CoreArithmeticNs3170 G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b))

private theorem polynomial_rings_le_lem_1000 {G G' : ℕ → ℕ} (h : EffectiveForm.Lift G G') (b : ℕ) : G b ≤ G' b := by
  refine le_trans ?_ (h.2 b)
  rw [Function.iterate_succ_apply']
  exact h.1.1 (Function.id_le_iterate_of_id_le (combinatorics_graph_le_lem_1332 h.1) 98 b)

private def IsAbelianHeightsPropPred (S : System) (lead : S.B → S.σ) (ε : ℝ) (e : ℕ) (F : Type) [Field F] [NumberField F]
    (T : ℝ) : Prop :=
  ∀ (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F), S.MatrixLinearNs104 x v → S.IsWittSubspaceNeZeroPred14 lead x →
    S.Exceptional e x ∨ logHeight (S.wittSubspaceDef_430 v) ≤ S.rhs ε 0 x + T

private def IsLogHeightLePred4 (S : System) (ε : ℝ) (e : ℕ) (F : Type) [Field F] [NumberField F] (T : ℝ) : Prop :=
  ∀ (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F), S.MatrixLinearNs104 x v →
    S.Exceptional e x ∨ logHeight (S.wittSubspaceDef_430 v) ≤ S.rhs ε 0 x + T

private theorem abelian_heights_prop_lem_66 (S : System) (hσ : IsEmpty S.σ) {ε : ℝ} (hε : 0 < ε) (e : ℕ) (F : Type)
    [Field F] [NumberField F] {T : ℝ} (hT : 0 ≤ T) : IsLogHeightLePred4 S ε e F T := by
  intro x v _
  refine Or.inr ?_
  have : Subsingleton {I : S.σ → S.σ ⊕ S.ν // S.β ∘ I = S.β ∘ Sum.inl} :=
    ⟨fun a b => Subtype.ext (funext fun s => (hσ.false s).elim)⟩
  rw [logHeight_eq_zero_of_subsingleton]
  simp only [System.rhs, Finset.univ_eq_empty, Finset.sum_empty, zero_add, Pi.zero_apply, zero_mul, add_zero]
  exact add_nonneg (mul_nonneg hε.le (Finset.sum_nonneg fun b _ => logHeight_nonneg _)) hT

open WittSubspaceNs962 in
private theorem abelian_heights_prop_lem_340 (S : System) {ε : ℝ} (hε : 0 < ε) {e : ℕ} (he : 1 ≤ e) (F : Type) [Field F]
    [NumberField F] {T : ℝ} (hT : 0 ≤ T) (hN : ∀ lead, S.IsWittSubspaceEqPred1426 lead → IsAbelianHeightsPropPred S lead ε e F T) :
    IsLogHeightLePred4 S ε e F T := by
  by_cases hσ : IsEmpty S.σ
  · exact abelian_heights_prop_lem_66 S hσ hε e F hT
  obtain ⟨s₀⟩ := not_isEmpty_iff.mp hσ
  have key : ∀ b, ∃ s, (∃ t, S.β (.inl t) = b) → S.β (.inl s) = b := fun b => by
    by_cases h : ∃ t, S.β (.inl t) = b
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨s₀, fun h' => absurd h' h⟩
  choose lead hlead using key
  have hL : S.IsWittSubspaceEqPred1426 lead := fun s => hlead _ ⟨s, rfl⟩
  have hB := hN lead hL
  intro x v hx
  by_cases hz : ∃ s, x (.inl s) = 0
  · obtain ⟨s, hs⟩ := hz
    exact Or.inl ⟨X s, X_ne_zero s, mvpoly_poly_prop_lem_158 _ he s, by simp [hs]⟩
  push Not at hz
  set c : S.B → F := fun b => (x (.inl (lead b)))⁻¹ with h_step_hyp_13634
  have hc : ∀ b, c b ≠ 0 := fun b => inv_ne_zero (hz _)
  choose k hk using S.homogeneous
  have diff_deriv_eq_lem_12 : ∀ i l, aeval (fun l => c (S.β l) * x l) (pderiv l (S.ρ i)) =
      (c (S.β l))⁻¹ * (prodDef_66 c (k i) * aeval x (pderiv l (S.ρ i))) := fun i l =>
    (eq_inv_mul_iff_mul_eq₀ (hc _)).mpr (deriv_eq_of_mvpoly_poly_lem_54 (hk i) c x l)
  obtain ⟨h1, h2, h3, h4⟩ := hx
  have h_step_hyp_3106 : S.MatrixLinearNs104 (fun l => c (S.β l) * x l) (fun s l => c (S.β l) / c (S.β (.inl s)) * v s l) := by
    refine ⟨fun i => ?_, ?_, fun s t => ?_, fun s i => ?_⟩
    · rw [matrix_linear_eq_of_mvpoly_poly_lem_46 (hk i), h1, mul_zero]
    · have hM : (Matrix.of fun i j => aeval (fun l => c (S.β l) * x l) (pderiv (.inr j) (S.ρ i))) =
          Matrix.diagonal (fun i => prodDef_66 c (k i)) * (Matrix.of fun i j => aeval x (pderiv (.inr j) (S.ρ i))) *
            Matrix.diagonal (fun j => (c (S.β (.inr j)))⁻¹) := by
        ext i j
        simp only [Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, diff_deriv_eq_lem_12]
        ring
      rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
      exact mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => mvpoly_poly_ne_zero_lem_322 hc _) h2)
        (Finset.prod_ne_zero_iff.mpr fun j _ => inv_ne_zero (hc _))
    · beta_reduce
      rw [h3]
      split_ifs with h
      · subst h
        simp [hc]
      · simp
    · beta_reduce
      have h_abs_hyp_36 : ∀ l, c (S.β l) / c (S.β (.inl s)) * v s l * aeval (fun l => c (S.β l) * x l) (pderiv l (S.ρ i)) =
          ((c (S.β (.inl s)))⁻¹ * prodDef_66 c (k i)) * (v s l * aeval x (pderiv l (S.ρ i))) := fun l => by
        rw [diff_deriv_eq_lem_12]
        have := hc (S.β l)
        field_simp
      rw [Finset.sum_congr rfl fun l _ => h_abs_hyp_36 l, ← Finset.mul_sum, h4, mul_zero]
  have h_step_hyp_58122 : S.IsWittSubspaceNeZeroPred14 lead (fun l => c (S.β l) * x l) := by
    refine ⟨fun s => mul_ne_zero (hc _) (hz s), fun s => ?_⟩
    simp only [hL s, h_step_hyp_13634]
    exact inv_mul_cancel₀ (hz _)
  rcases hB _ _ h_step_hyp_3106 h_step_hyp_58122 with hE | hle
  · obtain ⟨H, h_ne_zero_hyp_280, hHs, h_step_hyp_24646⟩ := hE
    refine Or.inl ⟨H, h_ne_zero_hyp_280, hHs, ?_⟩
    obtain ⟨polynomialRingsDef_150, h_le_hyp_1824⟩ := hHs.1
    have hs := matrix_linear_eq_of_mvpoly_poly_lem_46 (β := S.β ∘ Sum.inl) h_le_hyp_1824 c (x ∘ Sum.inl)
    have hs' : aeval ((fun l => c (S.β l) * x l) ∘ Sum.inl) H = prodDef_66 c polynomialRingsDef_150 * aeval (x ∘ Sum.inl) H := hs
    rw [h_step_hyp_24646] at hs'
    exact (mul_eq_zero.mp hs'.symm).resolve_left (mvpoly_poly_ne_zero_lem_322 hc _)
  · right
    have hP : S.wittSubspaceDef_430 (fun s l => c (S.β l) / c (S.β (.inl s)) * v s l) = S.wittSubspaceDef_430 v := by
      funext I
      have hM : (Matrix.of fun s t => c (S.β (I.1 t)) / c (S.β (.inl s)) * v s (I.1 t)) =
          Matrix.diagonal (fun s => (c (S.β (.inl s)))⁻¹) * (Matrix.of fun s t => v s (I.1 t)) *
            Matrix.diagonal (fun t => c (S.β (.inl t))) := by
        ext s t
        have hI : S.β (I.1 t) = S.β (.inl t) := congrFun I.2 t
        simp only [Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, hI]
        ring
      simp only [System.wittSubspaceDef_430]
      rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal, mul_comm,
        ← mul_assoc, ← Finset.prod_mul_distrib]
      simp [hc]
    have hH : ∀ b, logHeightDef S.β (fun l => c (S.β l) * x l) b = logHeightDef S.β x b := fun b => by
      simp only [logHeightDef]
      rw [show (fun l : {l // S.β l = b} => c (S.β l.1) * x l.1) = c b • fun l : {l // S.β l = b} => x l.1 from
        funext fun l => by simp [l.2]]
      exact logHeight_smul_eq_logHeight _ (hc b)
    have hR : S.rhs ε 0 (fun l => c (S.β l) * x l) = S.rhs ε 0 x := by
      simp only [System.rhs, hH]
    rw [← hP, ← hR]
    exact hle

end AbelianHeightsNs478

open AbelianHeightsNs478 in
theorem abelian_heights_eq_lem_2538 : AbelianHeightsNs478 := by
  intro hT G G' hL hN n σ ν B _ _ _ _ _ _ β ρ hn hρ F _ _ x v hx
  let S : System := { σ := σ, ν := ν, B := B, β := β, ρ := ρ, homogeneous := fun i => (hρ i).1 }
  have h_finrank_le_hyp_52 : 0 ≤ (finrank ℚ F : ℝ) * artinGaloisDef_10 (G n) F :=
    mul_nonneg (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans ((hT F).2.2.1 _))
  have hB : IsLogHeightLePred4 S (1 / (n + 1)) (G n) F (finrank ℚ F * artinGaloisDef_10 (G n) F) :=
    abelian_heights_prop_lem_340 S (by positivity) ((Nat.one_le_pow _ _ (by omega)).trans (hL.1.2 n)) F h_finrank_le_hyp_52
      fun lead hlead x v hx hnorm => hN S lead n hlead hn hρ F x v hx hnorm
  rcases hB x v hx with ⟨H, hH, hs, hx0⟩ | hle
  · exact Or.inl ⟨H, hH, convex_measure_le_lem_1580 (polynomial_rings_le_lem_1000 hL n) hs, hx0⟩
  · refine Or.inr (hle.trans ?_)
    simp only [System.rhs, Pi.zero_apply, zero_mul, add_zero]
    gcongr
    exact (hT F).2.1 _ _ (polynomial_rings_le_lem_1000 hL n)

end Arithmetic2.AllDegreesForm.WittSubspaceNs612.ExplicitInequalities
