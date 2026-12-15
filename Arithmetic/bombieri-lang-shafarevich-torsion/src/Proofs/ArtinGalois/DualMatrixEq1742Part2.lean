module
public import Proofs.CoreArithmetic.DualCoreArithmeticEqPart2

noncomputable section
namespace Arithmetic2.AbelianHeights.Dual
open Filter

namespace ArtinGaloisNs2906

variable {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ}

theorem matrix_eq_lem_1742 (c : ℚ) (q : Fin g ⊕ Fin g → ℚ) : (c : ℂ) • convex_measure_exists_lem_240 τ q = convex_measure_exists_lem_240 τ fun j => c * q j := by
  simp only [convex_measure_exists_lem_240, ← Matrix.mulVec_smul]
  congr 1
  funext j
  simp

theorem core_arithmetic_eq_of_matrix_lem_510 (q : Fin g ⊕ Fin g → ℚ) : convex_measure_exists_lem_240 τ (fun j => -q j) = -convex_measure_exists_lem_240 τ q := by
  simp only [convex_measure_exists_lem_240, ← Matrix.mulVec_neg]
  congr 1
  funext j
  simp

theorem artin_galois_eq_lem_3352 {M : ℕ} {p : Fin g → ℂ} (h : MatrixLinearNs2484 τ M p) : MatrixLinearNs2484 τ M (-p) := by
  obtain ⟨n, rfl⟩ := h
  refine ⟨-n, ?_⟩
  rw [← core_arithmetic_eq_of_matrix_lem_510]
  congr 1
  funext j
  simp only [Pi.neg_apply]
  push_cast
  ring

theorem artin_galois_iff_lem_440 {M : ℕ} {p q : Fin g → ℂ} : MatrixLinearNs2484 τ M (p - q) ↔ MatrixLinearNs2484 τ M (q - p) :=
  ⟨fun h => neg_sub p q ▸ artin_galois_eq_lem_3352 h, fun h => neg_sub q p ▸ artin_galois_eq_lem_3352 h⟩

theorem artin_galois_iff_lem_760 {c : ℕ} (hc : 0 < c) {p : Fin g → ℂ} : MatrixLinearNs2484 τ c ((c : ℂ) • p) ↔ MatrixLinearNs2484 τ 1 p := by
  have key : ∀ n : Fin g ⊕ Fin g → ℤ, (c : ℂ) • convex_measure_exists_lem_240 τ (fun j => ((1 : ℕ) : ℚ) * n j) = convex_measure_exists_lem_240 τ fun j => (c : ℚ) * n j :=
    fun n => by
      have := matrix_eq_lem_1742 (τ := τ) (c : ℚ) fun j => (n j : ℚ)
      simp only [Rat.cast_natCast] at this
      simpa only [Nat.cast_one, one_mul] using this
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, smul_right_injective (Fin g → ℂ) (Nat.cast_ne_zero.2 hc.ne' : (c : ℂ) ≠ 0) ?_⟩
    simp only
    rw [hn, key]
  · rintro ⟨n, rfl⟩
    exact ⟨n, key n⟩

end ArtinGaloisNs2906

open ArtinGaloisNs2906 in
public theorem artin_galois_eq_lem_4308 : IsCoreArithmeticEqPred1430 := by
  intro h_eq_hyp_8870 h_step_hyp_14516 h_eq_hyp_7568 h_step_hyp_20206 InfPlacePrimeCardStruct h_step_hyp_43650
  intro _ g M hM τ hEven hAlg E _ _ x hx Θ J _ Λ G F g' R hR W T Ψ _ _ x' hT hG h_step_hyp_7798 h_step_hyp_40574 h_step_hyp_35078 hx' h_step_hyp_24482
  obtain ⟨-, -, h_step_hyp_44918, -⟩ := h_step_hyp_14516 g M hM τ hEven hAlg
  obtain ⟨h_closed_hyp_24, h_step_hyp_26470⟩ := h_step_hyp_20206 g M hM τ hEven hAlg E x hx
  obtain ⟨h_step_hyp_22054, h_step_hyp_59450⟩ := h_step_hyp_20206 g' R hR W h_step_hyp_40574 h_step_hyp_35078 Ψ x' hx'
  haveI : Countable E := h_closed_hyp_24
  haveI : Countable Ψ := h_step_hyp_22054
  have h_step_hyp_14068 : (R : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hR.ne'
  let T' : (J → Fin g → ℂ) →ₗ[ℂ] (Fin g' → ℂ) := (R : ℂ) • T.toLinearMap
  have hT' : ∀ z, T' z = (R : ℂ) • T z := fun z => rfl
  have h_step_hyp_37398 : ∀ j p, MatrixLinearNs2484 τ M p → Λ j p := by
    rintro j p ⟨n, hn⟩
    have prop_fld_1538 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
    refine (hG j p).2 ⟨fun k => M * M * n k, ?_, ?_⟩
    · rw [hn]
      congr 1
      funext k
      push_cast
      field_simp
    · have h0 : (fun k => (((M * M * n k : ℤ)) : ZMod (M ^ 2))) = 0 := by
        funext k
        have : ((M ^ 2 : ℕ) : ZMod (M ^ 2)) = 0 := ZMod.natCast_self _
        rw [Pi.zero_apply]
        push_cast at this ⊢
        rw [← sq, this, zero_mul]
      rw [h0]
      exact zero_mem _
  have h_step_hyp_28186 : ∀ z : J → Fin g → ℂ, (∀ j, MatrixLinearNs2484 τ M (z j)) → MatrixLinearNs2484 W R (T' z) := fun z hz => by
    rw [hT']
    exact (artin_galois_iff_lem_760 hR).2 ((h_step_hyp_24482 z).2 fun j => h_step_hyp_37398 j _ (hz j))
  let e : (J → Fin g → ℂ) ≃ₜ (Unit → Fin g' → ℂ) :=
    (T.toContinuousLinearEquiv.toHomeomorph.trans (Homeomorph.smulOfNeZero (R : ℂ) h_step_hyp_14068)).trans
      (Homeomorph.funUnique Unit (Fin g' → ℂ)).symm
  have he : ∀ z, e z () = T' z := fun z => rfl
  have hgen : ∀ᶠ z in residual (J → Fin g → ℂ), (∃ ev : J → E →ₐ[ArtinGaloisStruct462] ℂ, (∀ j, CombinatoricsGraphAnalyticNs τ x (z j) (ev j)) ∧
      PolynomialRingsNs88 (E := fun _ => E) ev) ∧ ∃ matrix_linear_ne_zero_of_mvpoly_poly_lem_16 : Ψ →ₐ[ArtinGaloisStruct462] ℂ, CombinatoricsGraphAnalyticNs W x' (T' z) matrix_linear_ne_zero_of_mvpoly_poly_lem_16 := by
    refine (h_step_hyp_26470 J).and ?_
    have hW' := h_step_hyp_59450 Unit
    rw [← e.residual_map_eq] at hW'
    exact (Filter.eventually_map.1 hW').mono fun z ⟨ev, core_arithmetic_eq_lem_15176, _⟩ => ⟨ev (), he z ▸ core_arithmetic_eq_lem_15176 ()⟩
  obtain ⟨z, ⟨ev, core_arithmetic_eq_lem_15176, hind⟩, matrix_linear_ne_zero_of_mvpoly_poly_lem_16, hv'⟩ := (dense_of_mem_residual hgen).nonempty
  have hinj : Function.Injective matrix_linear_ne_zero_of_mvpoly_poly_lem_16 := (matrix_linear_ne_zero_of_mvpoly_poly_lem_16 : Ψ →+* ℂ).injective
  have key : ∀ σ : ℂ ≃ₐ[ArtinGaloisStruct462] ℂ, (∀ y, σ (matrix_linear_ne_zero_of_mvpoly_poly_lem_16 y) = matrix_linear_ne_zero_of_mvpoly_poly_lem_16 y) ↔ ∀ j (f : F j), σ (ev j f) = ev j f := by
    intro σ
    choose w hw using fun j => h_step_hyp_44918 σ (z j)
    have h_step_hyp_28296 : ConvexMeasureNs1152 W R σ (T' z) (T' w) := h_eq_hyp_7568 g M hM τ hEven hAlg g' R W J T' hR h_step_hyp_40574 h_step_hyp_35078 h_step_hyp_28186 σ z w hw
    obtain ⟨-, h_cont_hyp_126, hvp, -⟩ := InfPlacePrimeCardStruct g' R hR W h_step_hyp_40574 h_step_hyp_35078 Ψ x' hx' (T' z) matrix_linear_ne_zero_of_mvpoly_poly_lem_16 hv'
    have hq : CombinatoricsGraphAnalyticNs W x' (T' w) ((σ : ℂ →ₐ[ArtinGaloisStruct462] ℂ).comp matrix_linear_ne_zero_of_mvpoly_poly_lem_16) := (h_cont_hyp_126 σ (T' w)).1 h_step_hyp_28296
    have h1 : (∀ y, σ (matrix_linear_ne_zero_of_mvpoly_poly_lem_16 y) = matrix_linear_ne_zero_of_mvpoly_poly_lem_16 y) ↔ MatrixLinearNs2484 W R (T' w - T' z) := by
      constructor
      · intro h
        have hc : (σ : ℂ →ₐ[ArtinGaloisStruct462] ℂ).comp matrix_linear_ne_zero_of_mvpoly_poly_lem_16 = matrix_linear_ne_zero_of_mvpoly_poly_lem_16 := AlgHom.ext h
        rw [hc] at hq
        exact artin_galois_iff_lem_440.1 ((hvp (T' w)).1 hq)
      · intro h y
        have hq' : CombinatoricsGraphAnalyticNs W x' (T' w) matrix_linear_ne_zero_of_mvpoly_poly_lem_16 := (hvp (T' w)).2 (artin_galois_iff_lem_440.1 h)
        obtain ⟨huniq, -⟩ := InfPlacePrimeCardStruct g' R hR W h_step_hyp_40574 h_step_hyp_35078 Ψ x' hx' (T' w) matrix_linear_ne_zero_of_mvpoly_poly_lem_16 hq'
        exact AlgHom.congr_fun (huniq _ hq) y
    have h2 : MatrixLinearNs2484 W R (T' w - T' z) ↔ ∀ j, Λ j (w j - z j) := by
      rw [← map_sub, hT', artin_galois_iff_lem_760 hR, h_step_hyp_24482]
      rfl
    refine h1.trans (h2.trans (forall_congr' fun j => ?_))
    refine (h_step_hyp_43650 g M hM τ hEven hAlg E x hx Θ (Λ j) (G j) (z j) (ev j) σ (w j) hT (hG j) (core_arithmetic_eq_lem_15176 j) (hw j)).symm.trans ?_
    constructor
    · intro h f
      exact h f ((h_step_hyp_7798 j f).1 ⟨f, rfl⟩)
    · intro h y hy
      obtain ⟨f, rfl⟩ := (h_step_hyp_7798 j y).2 hy
      exact h f
  have core_arithmetic_prop_lem_2620 : ∀ j (f : F j), ev j f ∈ matrix_linear_ne_zero_of_mvpoly_poly_lem_16.range := fun j f =>
    (h_eq_hyp_8870 Ψ matrix_linear_ne_zero_of_mvpoly_poly_lem_16).1 (ev j f) fun σ hσ => (key σ).1 hσ j f
  let i : ∀ j, F j →ₐ[ArtinGaloisStruct462] Ψ := fun j =>
    (AlgEquiv.ofInjective matrix_linear_ne_zero_of_mvpoly_poly_lem_16 hinj).symm.toAlgHom.comp (((ev j).comp (F j).val).codRestrict matrix_linear_ne_zero_of_mvpoly_poly_lem_16.range (core_arithmetic_prop_lem_2620 j))
  have hi : ∀ j f, matrix_linear_ne_zero_of_mvpoly_poly_lem_16 (i j f) = ev j f := fun j f => by
    rw [← AlgEquiv.ofInjective_apply matrix_linear_ne_zero_of_mvpoly_poly_lem_16 hinj (i j f)]
    show ((AlgEquiv.ofInjective matrix_linear_ne_zero_of_mvpoly_poly_lem_16 hinj) ((AlgEquiv.ofInjective matrix_linear_ne_zero_of_mvpoly_poly_lem_16 hinj).symm ⟨ev j f, core_arithmetic_prop_lem_2620 j f⟩) : ℂ) = ev j f
    rw [AlgEquiv.apply_symm_apply]
  refine ⟨i, ?_, ?_⟩
  · intro j n y hy
    have h_submodule_mem_hyp_62 : LinearIndependent ArtinGaloisStruct462 ((F j).val.toLinearMap ∘ y) :=
      hy.map' _ (LinearMap.ker_eq_bot.2 Subtype.val_injective)
    have hE := hind j n _ h_submodule_mem_hyp_62
    rw [linearIndependent_iff'] at hE ⊢
    intro s c hs k hk
    have hmem : ∀ b ∈ IntermediateField.adjoin ArtinGaloisStruct462 (⋃ (j' : J) (_ : j' ≠ j), Set.range (i j')),
        matrix_linear_ne_zero_of_mvpoly_poly_lem_16 b ∈ IntermediateField.adjoin ArtinGaloisStruct462 (⋃ (j' : J) (_ : j' ≠ j), Set.range (ev j')) := by
      intro b hb
      have hb' : matrix_linear_ne_zero_of_mvpoly_poly_lem_16 b ∈ (IntermediateField.adjoin ArtinGaloisStruct462 (⋃ (j' : J) (_ : j' ≠ j), Set.range (i j'))).map matrix_linear_ne_zero_of_mvpoly_poly_lem_16 :=
        ⟨b, hb, rfl⟩
      rw [IntermediateField.adjoin_map] at hb'
      refine IntermediateField.adjoin.mono _ _ _ ?_ hb'
      rintro _ ⟨a, ha, rfl⟩
      simp only [Set.mem_iUnion, Set.mem_range] at ha ⊢
      obtain ⟨j', hj', f, rfl⟩ := ha
      exact ⟨j', hj', f, (hi j' f).symm⟩
    have := hE s (fun k => ⟨matrix_linear_ne_zero_of_mvpoly_poly_lem_16 (c k), hmem _ (c k).2⟩) (by
      have h := congrArg matrix_linear_ne_zero_of_mvpoly_poly_lem_16 hs
      simp only [map_sum, map_zero, Function.comp_apply] at h
      rw [← h]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [Function.comp_apply, Algebra.smul_def, map_mul, hi]
      rfl) k hk
    have h0 := congrArg Subtype.val this
    exact Subtype.ext (hinj (by simpa using h0))
  · refine eq_top_iff.2 fun a _ => ?_
    set Φ := IntermediateField.adjoin ArtinGaloisStruct462 (⋃ j, Set.range (i j))
    haveI : Countable Φ := Subtype.countable
    obtain ⟨φ, hφ⟩ := (h_eq_hyp_8870 Φ (matrix_linear_ne_zero_of_mvpoly_poly_lem_16.comp Φ.val)).1 (matrix_linear_ne_zero_of_mvpoly_poly_lem_16 a) fun σ h_step_hyp_14046 => by
      have hfix : ∀ j (f : F j), σ (ev j f) = ev j f := fun j f => by
        have := h_step_hyp_14046 ⟨i j f, IntermediateField.subset_adjoin _ _ (Set.mem_iUnion.2 ⟨j, f, rfl⟩)⟩
        simpa only [AlgHom.comp_apply, IntermediateField.val_mk, hi] using this
      exact (key σ).2 hfix a
    have : (φ : Ψ) = a := hinj hφ
    exact this ▸ φ.2

end Arithmetic2.AbelianHeights.Dual
