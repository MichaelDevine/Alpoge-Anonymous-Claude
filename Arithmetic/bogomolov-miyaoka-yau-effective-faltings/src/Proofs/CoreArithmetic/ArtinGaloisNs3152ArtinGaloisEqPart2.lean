import Proofs.CoreArithmetic.ArtinGaloisNs3152CountSumMem402
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152

open Module
open scoped NNReal Classical

private theorem artin_galois_eq_zero_lem_6 {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F] (cl : LinearRecurrenceNs64)
    (P : Place k F) : P.val 0 = 0 := (P.matrix_linear_iff_lem_4 cl (Or.inl rfl)).2 (Or.inl rfl)

private theorem combinatorics_graph_ne_zero_lem_260 {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]
    {P : Place k F} {a : F} (h : P.nat_deg_exists_lem a ≠ 0) : a ≠ 0 := by
  rintro rfl
  exact h P.artin_galois_eq_zero_lem_4

theorem core_arithmetic_eq_lem_17408 : IsArtinGaloisEqPred2234 := by
  intro cl hI hP hL hR hK hE hIn artinGaloisDef_254 hPl convexMeasureDef_844 L Ω F _ _ _ _ _ b hb _ X B ⟨π₀, h₀⟩ matrix_linear_ne_zero_lem_412
  obtain ⟨p, hp⟩ := hE L Ω b hb B
  have hx : ∀ c, X.x ≠ algebraMap Ω F c := fun c h => by
    have := X.hD
    rw [h] at this
    simp at this
  have list : ∀ z : F, (∀ c, z ≠ algebraMap Ω F c) →
      ∃ (n : ℕ) (v : Fin (n + 1) → Valuation F ℝ≥0), Function.Injective v ∧ IsMatrixIffPred b v z := fun z hz =>
    hL L Ω F b hb z (core_arithmetic_eq_lem_23400 hz) (cl.artinGaloisDef_748 Ω F z hz).1
  obtain ⟨n₀, v₀, -, hv₀⟩ := list (matrix_linear_eq_lem_10600 X.x π₀.1 π₀.2) fun c h => by
    have hr : algebraMap Ω F (π₀.2 - π₀.1) ≠ 0 := by
      simpa [sub_eq_zero] using (Finset.mem_offDiag.1 h₀).2.2.symm
    rw [matrix_linear_eq_lem_10600, div_eq_iff hr, sub_eq_iff_eq_add, ← map_mul, ← map_add] at h
    exact hx _ h
  have g₀ := (hIn L Ω F b hb X.x B p _ hp π₀ h₀ ((hv₀ _).2 ⟨0, rfl⟩)).2
  obtain ⟨n, v, inj, core_arithmetic_eq_lem_15176⟩ := list _ ((hI L Ω F b hb _ _).2 g₀).2.2.1
  choose π hπ hg using fun i => artinGaloisDef_254 L Ω F b hb X.x B p (v i) hp hx ((core_arithmetic_eq_lem_15176 _).2 ⟨i, rfl⟩)
  obtain ⟨S, V, e, hV, he⟩ := hR L Ω F b hb _ v (fun i => matrix_linear_eq_lem_10600 X.x (π i).1 (π i).2) inj hg
  have full : IsMatrixIffPred b V.v (∑ π ∈ B.offDiag, coreArithmeticDef_40 X.x p π) := fun w => (core_arithmetic_eq_lem_15176 w).trans
    ⟨fun ⟨i, hi⟩ => ⟨e.symm i, by rw [(he _).1, e.apply_symm_apply, hi]⟩, fun ⟨i, hi⟩ => ⟨e i, (he i).1 ▸ hi⟩⟩
  have int : ∀ i, ∀ ρ ∈ B.offDiag, V.v i (coreArithmeticDef_40 X.x p ρ) ≤ 1 := fun i =>
    (he i).1 ▸ (hIn L Ω F b hb X.x B p _ hp _ (hπ _) (hg (e i))).1
  refine ⟨S, V, _, hV, ⟨full, matrix_linear_ne_zero_lem_412, fun i => ⟨_, hπ _, (he i).2⟩, ⟨p, hp, fun ρ hρ => ⟨fun y hy =>
    (hPl L Ω F b hb X.x B p y hp hx).1 hy ρ hρ, fun i => int i ρ hρ⟩⟩, fun y => (hPl L Ω F b hb X.x B p y hp hx).2,
    fun β hβ => ?_⟩, fun w => (full w).symm.trans ⟨artinGaloisDef_254 L Ω F b hb X.x B p w hp hx, fun ⟨ρ, hρ, h⟩ =>
      (hIn L Ω F b hb X.x B p w hp ρ hρ h).2⟩⟩
  rw [CoreArithmeticNs3360.MatrixLinearNs2330, (hV.sum_eq_lem_1344 _ _ (int β.1)).1]
  exact β.2.sum_mem_lem_1008 cl.artinGaloisDef_482 _ _ _ (convexMeasureDef_844 L Ω F b S V hb hV X.x B p β hp _ (hπ _) (he _).2 hβ)

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152
