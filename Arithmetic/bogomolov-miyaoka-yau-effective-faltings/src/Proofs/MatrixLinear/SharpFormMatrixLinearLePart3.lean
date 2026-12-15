module
public import Proofs.MatrixLinear.SharpFormLogHeightSubmodule

@[expose] public section

noncomputable section
namespace Arithmetic2.V.SharpForm
open Matrix
open Fintype (card)

private theorem matrix_linear_le_lem_558 (a k : ℕ) :
    a * sumDef_256 a k ≤ sumDef_256 a (k + 1) ∧ 2 * sumDef_256 a k ≤ sumDef_256 a (k + 1) := by
  unfold sumDef_256
  rw [pow_succ]
  constructor
  · calc a * (1000 * (a + 1)) ^ k ≤ (1000 * (a + 1)) * (1000 * (a + 1)) ^ k :=
          Nat.mul_le_mul_right _ (by omega)
      _ = (1000 * (a + 1)) ^ k * (1000 * (a + 1)) := mul_comm _ _
  · calc 2 * (1000 * (a + 1)) ^ k ≤ (1000 * (a + 1)) * (1000 * (a + 1)) ^ k :=
          Nat.mul_le_mul_right _ (by omega)
      _ = (1000 * (a + 1)) ^ k * (1000 * (a + 1)) := mul_comm _ _

private theorem core_arithmetic_le_lem_6308 {X b b' : ℕ} {σ : Type} {P : MvPolynomial σ ℤ} (hX : 1 ≤ X)
    (hb : b ≤ b') (h : Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.ConvexMeasurePermNs X b P) : Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960.ConvexMeasurePermNs X b' P := by
  obtain ⟨h₁, h₂⟩ := h
  exact ⟨h₁.trans hb, h₂.trans (Nat.pow_le_pow_right hX hb)⟩

private theorem matrix_linear_prop_lem_1478 {F : Type} [Field F] {𝒢 : Germ F} {a X L L' k k' : ℕ}
    (h : 𝒢.SchemesCurvesNs180 a X L k) (hL : L ≤ L') (hc : L' + sumDef_256 a k' ≤ L + sumDef_256 a k) :
    𝒢.SchemesCurvesNs180 a X L' k' := by
  obtain ⟨hs, h_lt_hyp_154, hX, hH⟩ := h
  refine ⟨hs, h_lt_hyp_154.trans hL, hX, fun H h_step_hyp_334 hHs => hH H h_step_hyp_334 (core_arithmetic_le_lem_6308 (by omega) ?_ hHs)⟩
  unfold size
  exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) hc)

private theorem matrix_linear_le_of_abs_lem (hR : MvpolyPolySumStruct8) {𝒢 : Germ ℚ} {a X L : ℕ} {κ : Type}
    {v : κ → Derivation ℚ 𝒢.K 𝒢.K} (h_le_hyp_4028 : 𝒢.SchemesCurvesNs180 a X L 4) (core_arithmetic_eq_lem_15176 : 𝒢.WittSubspaceNs64 X L v) {f : 𝒢.K}
    (hf : 𝒢.MatrixLinearNs2330 X L f) :
    ∀ ℓ : List κ, ℓ.length ≤ a → 𝒢.MatrixLinearNs2330 X (L + ℓ.length * sumDef_256 a 2) (submoduleDef_156 v ℓ f)
  | [], _ => by simpa [submoduleDef_156] using hf
  | i :: ℓ, hlen => by
    have hlen' : ℓ.length + 1 ≤ a := by simpa using hlen
    have ih := matrix_linear_le_of_abs_lem hR h_le_hyp_4028 core_arithmetic_eq_lem_15176 hf ℓ (by omega)
    have hX : 1 ≤ X := by have := h_le_hyp_4028.2.2.1; omega
    have h23 : a * sumDef_256 a 2 ≤ sumDef_256 a 3 ∧ 2 * sumDef_256 a 2 ≤ sumDef_256 a 3 := matrix_linear_le_lem_558 a 2
    have complex_analytic_lt_lem_12 : a * sumDef_256 a 3 ≤ sumDef_256 a 4 ∧ 2 * sumDef_256 a 3 ≤ sumDef_256 a 4 := matrix_linear_le_lem_558 a 3
    have hmul : (ℓ.length + 1) * sumDef_256 a 2 ≤ a * sumDef_256 a 2 := Nat.mul_le_mul_right _ hlen'
    rw [add_mul, one_mul] at hmul
    have hr : 𝒢.SchemesCurvesNs180 a X (L + ℓ.length * sumDef_256 a 2) 2 :=
      matrix_linear_prop_lem_1478 h_le_hyp_4028 (by omega) (by omega)
    have h_step_hyp_43026 : ∀ k, 𝒢.MatrixLinearNs2330 X (L + ℓ.length * sumDef_256 a 2) (v i (𝒢.T k)) := fun k =>
      (hR ℚ 𝒢 a X L).1 X _ _ hX le_rfl (by omega) (core_arithmetic_eq_lem_15176.2 i k)
    have h := (hR ℚ 𝒢 a X (L + ℓ.length * sumDef_256 a 2)).2.2.2.2.2.1 _ (v i) hr ih h_step_hyp_43026
    have e : L + (i :: ℓ).length * sumDef_256 a 2 = L + ℓ.length * sumDef_256 a 2 + sumDef_256 a 2 := by
      simp only [List.length_cons, add_mul, one_mul, add_assoc]
    rw [e]
    exact h

theorem matrix_linear_le_lem_1628 : IsMatrixLinearEqPred1880 := by
  intro hR h_step_hyp_9506 𝒢 a X L j κ ν _ _ v Ψ h_le_hyp_4028 hν hj core_arithmetic_eq_lem_15176 hΨ
  have hX : 1 ≤ X := by have := h_le_hyp_4028.2.2.1; omega
  have h23 : a * sumDef_256 a 2 ≤ sumDef_256 a 3 ∧ 2 * sumDef_256 a 2 ≤ sumDef_256 a 3 := matrix_linear_le_lem_558 a 2
  have complex_analytic_lt_lem_12 : a * sumDef_256 a 3 ≤ sumDef_256 a 4 ∧ 2 * sumDef_256 a 3 ≤ sumDef_256 a 4 := matrix_linear_le_lem_558 a 3
  have hreg : ∀ ℓ : List κ, ℓ.length ≤ j → ∀ l,
      𝒢.MatrixLinearNs2330 X (L + sumDef_256 a 3) (submoduleDef_156 v ℓ (Ψ l)) := by
    intro ℓ hℓ l
    have hmul : ℓ.length * sumDef_256 a 2 ≤ a * sumDef_256 a 2 := Nat.mul_le_mul_right _ (hℓ.trans hj)
    exact (hR ℚ 𝒢 a X _).1 X _ _ hX le_rfl (by omega)
      (matrix_linear_le_of_abs_lem hR h_le_hyp_4028 core_arithmetic_eq_lem_15176 (hΨ l) ℓ (by omega))
  refine ⟨hreg, ?_⟩
  have h_step_hyp_1824 : 𝒢.SchemesCurvesNs180 a X (L + sumDef_256 a 3) 2 := matrix_linear_prop_lem_1478 h_le_hyp_4028 (by omega) (by omega)
  classical
  let S : Set (List κ) := {ℓ | ℓ.length < j}
  let _ : Fintype S := (List.finite_length_lt κ j).fintype
  have hS : ∀ (s : S) l, 𝒢.MatrixLinearNs2330 X (L + sumDef_256 a 3) (submoduleDef_156 v s.1 (Ψ l)) :=
    fun s l => hreg s.1 (le_of_lt s.2) l
  let g : S → ν → ℚ := fun s => 𝒢.z.val ∘ submoduleDef_156 v s.1 ∘ Ψ
  let M : Matrix S ν 𝒢.K := Matrix.of fun s l => submoduleDef_156 v s.1 (Ψ l)
  have h_step_hyp_39804 : IsSubmoduleAbsExistsPred20 v Ψ j = Submodule.span 𝒢.K (Set.range M.row) := by
    unfold IsSubmoduleAbsExistsPred20
    congr 1
    ext x
    constructor
    · rintro ⟨ℓ, hℓ, rfl⟩
      exact ⟨⟨ℓ, hℓ⟩, rfl⟩
    · rintro ⟨s, rfl⟩
      exact ⟨s.1, s.2, rfl⟩
  have h_step_hyp_56944 : 𝒢.IsSubmoduleAbsExistsPred70 v Ψ j = Submodule.span ℚ (Set.range g) := by
    unfold Germ.IsSubmoduleAbsExistsPred70
    congr 1
    ext x
    constructor
    · rintro ⟨ℓ, hℓ, rfl⟩
      exact ⟨⟨ℓ, hℓ⟩, rfl⟩
    · rintro ⟨s, rfl⟩
      exact ⟨s.1, s.2, rfl⟩
  have h_eq_hyp_3526 : (M.map 𝒢.z.val).row = g := rfl
  obtain ⟨τ, e, he, h_mem_hyp_2074, hli⟩ := exists_linearIndependent' ℚ g
  have : Finite τ := Finite.of_injective e he
  let _ : Fintype τ := Fintype.ofFinite τ
  let q := (Fintype.equivFin τ).symm
  refine ⟨card τ, fun i => (e (q i)).1, fun i => (e (q i)).2, ?_, hli.comp q q.injective, ?_⟩
  · let N : Matrix (Fin (card τ)) ν 𝒢.K := Matrix.of fun i l => submoduleDef_156 v (e (q i)).1 (Ψ l)
    have h_lin_indep_hyp_6 : LinearIndependent ℚ (N.map 𝒢.z.val).row := hli.comp q q.injective
    have h_step_hyp_34940 : N.rank = card τ := by
      rw [← (h_step_hyp_9506 ℚ 𝒢 a X _ h_step_hyp_1824).1 _ _ N hν (fun i l => hS _ l), h_lin_indep_hyp_6.rank_matrix,
        Fintype.card_fin]
    have h_eq_hyp_4226 : M.rank = card τ := by
      rw [← (h_step_hyp_9506 ℚ 𝒢 a X _ h_step_hyp_1824).1 _ _ M hν (fun s l => hS s l),
        rank_eq_finrank_span_row, h_eq_hyp_3526, ← h_mem_hyp_2074, finrank_span_eq_card hli]
    have hle : Submodule.span 𝒢.K (Set.range N.row) ≤ Submodule.span 𝒢.K (Set.range M.row) := by
      apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩
      exact ⟨e (q i), rfl⟩
    change Submodule.span 𝒢.K (Set.range N.row) = IsSubmoduleAbsExistsPred20 v Ψ j
    rw [h_step_hyp_39804]
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    rw [← rank_eq_finrank_span_row, ← rank_eq_finrank_span_row, h_step_hyp_34940, h_eq_hyp_4226]
  · rw [h_step_hyp_56944, ← h_mem_hyp_2074]
    congr 1
    exact q.surjective.range_comp (g ∘ e)

end Arithmetic2.V.SharpForm
