import Proofs.CoreArithmetic.WittSubspaceNs1120CoreArithmeticEqPart2

noncomputable section

open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.CoreArithmeticNs2162.WittSubspaceNs1120.CoreArithmeticNs2572
open Genus
open HahnSeries (single)

theorem artin_galois_eq_lem_2452 {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {g n : ℕ} (M : SchemesCurvesNs12 R g n)
    (ρ : R →+* R') (ρ' : R' →+* R'') : (M.map ρ).map ρ' = M.map (ρ'.comp ρ) := by
  rfl

theorem core_arithmetic_eq_lem_13232 (core_arithmetic_eq_lem_11594 : IsMvpolyPolyDegLtPred4) (core_arithmetic_eq_lem_4442 : CoreArithmeticStruct500)
    {R ι : Type} [CommRing R] {g n : ℕ} (M : SchemesCurvesNs12 R g n) (C' : ι → CoreArithmeticNs2430 R g) (hg : 0 < g)
    (h_step_hyp_47216 : IsUnit (small g : R)) (hM : M.CoreArithmeticModelNs) (polynomial_rings_eq_lem_5442 : M.toCoreArithmeticNs2430.IsPolynomialRingsExistsPred114 C') :
    ∃ p : ι → Fin n → ℕ → R, M.IsPolynomialRingsExistsPred114 fun a => ⟨C' a, p a⟩ := by
  have hS := core_arithmetic_eq_lem_11594.cells.core_arithmetic_eq_lem_24118
  have key : ∀ a, ∃ (b : Fin (2 * g) → R) (Φ : R⸨X⸩ ≃ₐ[R] R⸨X⸩), M.toCoreArithmeticNs2430.CoreArithmeticNs3540 (C' a).card_le_of_prime_lem_16 b (C' a) ∧
      M.toCoreArithmeticNs2430.MatrixLinearNs62 (C' a) 1 Φ ∧ Φ (M.polynomial_rings_eq_lem_74 b) = single (-(2 * g : ℕ) : ℤ) 1 := by
    intro a
    obtain ⟨b, hb⟩ := polynomial_rings_eq_lem_5442.1 a
    obtain ⟨Φ, hΦ, h_step_hyp_11622⟩ := hb.1.2.2.2
    exact ⟨b, Φ, hb, hΦ, h_step_hyp_11622⟩
  choose b Φ h_exists_hyp_20 hiso h_step_hyp_11622 using key
  have core_arithmetic_eq_of_matrix_lem_356 : ∀ a (i : Fin n), ∃ q : ℕ → R, IsWittSubspacePropPred52 (C' a) q ∧ ∀ j, M.val i j = value_2 q (Φ a (M.f j)) := by
    intro a i
    obtain ⟨q, hq, -⟩ := ((core_arithmetic_eq_lem_4442 R g M.toCoreArithmeticNs2430 hM.1).2 (M.val i) (hM.2 i)).2.2.2.2.2 (C' a) 1 (Φ a)
      (h_exists_hyp_20 a).1.2.1 (hiso a) |>.1
    exact ⟨q, hq⟩
  choose q hq hqv using core_arithmetic_eq_of_matrix_lem_356
  refine ⟨q, fun a => ⟨b a, h_exists_hyp_20 a, ⟨(h_exists_hyp_20 a).1.2.1, fun i => hq a i⟩, Φ a, ⟨hiso a, fun i j => hqv a i j⟩, h_step_hyp_11622 a⟩,
    fun L _ ρ S b' D hD => ?_⟩
  obtain ⟨a, h_eq_hyp_8248⟩ := polynomial_rings_eq_lem_5442.2 L ρ S b' D.toCoreArithmeticNs2430 hD.1
  refine ⟨a, ?_⟩
  have hva : (C' a).CoreArithmeticModelNs := (h_exists_hyp_20 a).1.2.1
  have hML := (hS.val_fld_5560 R g M.toCoreArithmeticNs2430 hM.1).2.2.2.2.2.1 L ρ
  have val_fld_4704 := (hS.val_fld_5560 R g (C' a) hva).2.2.2.2.2.1 L ρ
  obtain ⟨Φ', h_step_hyp_48670, hcomm⟩ := (((hS.val_fld_4804 R).2 1).2 (Φ a) (hiso a).1).2.2.1 L ρ
  have h_step_hyp_48018 : (M.toCoreArithmeticNs2430.map ρ).MatrixLinearNs62 ((C' a).map ρ) (Units.map (ρ : R →* L) 1) Φ' :=
    hML.2.2.2.2 (C' a) 1 (Φ a) Φ' hva (hiso a) h_step_hyp_48670 hcomm
  rw [map_one] at h_step_hyp_48018
  obtain ⟨Φ₁, hΦ₁, -⟩ := hD.2.2
  have h_step_hyp_9502 : (small g : L) ≠ 0 := by
    have := (h_step_hyp_47216.map ρ).ne_zero
    simpa using this
  have h_step_hyp_4870 : Φ₁ = Φ' := by
    have h1 : (M.toCoreArithmeticNs2430.map ρ).MatrixLinearNs62 ((C' a).map ρ) 1 Φ₁ := by
      rw [← h_eq_hyp_8248]
      exact hΦ₁.1
    exact (core_arithmetic_eq_lem_11594.cells.val_fld_5428 L g (M.toCoreArithmeticNs2430.map ρ) 1 hML.1).1 _ _ _ hg h_step_hyp_9502 h1 h_step_hyp_48018
  have zmodDef_48 : ∀ i, D.val i = ρ ∘ q a i := by
    intro i
    have hP := (core_arithmetic_eq_lem_4442 R g M.toCoreArithmeticNs2430 hM.1).2 (M.val i) (hM.2 i)
    have hPL := (core_arithmetic_eq_lem_4442 L g (M.toCoreArithmeticNs2430.map ρ) hML.1).2 (ρ ∘ M.val i) (hP.2.2.2.2.1 L ρ).1
    have huniq := (hPL.2.2.2.2.2 ((C' a).map ρ) 1 Φ' val_fld_4704.1 h_step_hyp_48018).1
    have hQ := (core_arithmetic_eq_lem_4442 R g (C' a) hva).2 (q a i) (hq a i)
    refine huniq.unique ⟨?_, fun j => ?_⟩ ⟨(hQ.2.2.2.2.1 L ρ).1, fun j => ?_⟩
    · rw [← h_eq_hyp_8248]
      exact hD.2.1.2 i
    · rw [← h_step_hyp_4870]
      exact hΦ₁.2 i j
    · change ρ (M.val i j) = _
      rw [hqv a i j, ← (hQ.2.2.2.2.1 L ρ).2, ← hcomm]
      rfl
  cases D with
  | mk C v =>
    change C = (C' a).map ρ at h_eq_hyp_8248
    subst h_eq_hyp_8248
    change (⟨(C' a).map ρ, v⟩ : SchemesCurvesNs12 L g n) = ⟨(C' a).map ρ, fun i => ρ ∘ q a i⟩
    congr 1
    funext i
    exact zmodDef_48 i

theorem core_arithmetic_eq_lem_18302 (val_fld_2018 : WittSubspaceStruct34) {K K' ι : Type} [Field K] [Field K'] (ρ : K →+* K')
    {g n : ℕ} (hg : 0 < g) {M : SchemesCurvesNs12 K g n} {M' : ι → SchemesCurvesNs12 K g n} (hM : M.CoreArithmeticModelNs)
    (h : M.IsPolynomialRingsExistsPred114 M') : (M.map ρ).IsPolynomialRingsExistsPred114 (fun a => (M' a).map ρ) := by
  refine ⟨fun a => ?_, fun L _ ρ' S b D hD => ?_⟩
  · obtain ⟨b, hb⟩ := h.1 a
    exact ⟨ρ ∘ b, ((val_fld_2018 K g n M hg hM).2.2.2.2.2.2 K' ρ).2.1 _ _ _ hb⟩
  · rw [artin_galois_eq_lem_2452] at hD
    obtain ⟨a, ha⟩ := h.2 L (ρ'.comp ρ) S b D hD
    exact ⟨a, by rw [ha, artin_galois_eq_lem_2452]⟩

end Arithmetic2.MilnorWood.CoreArithmeticNs2162.WittSubspaceNs1120.CoreArithmeticNs2572
