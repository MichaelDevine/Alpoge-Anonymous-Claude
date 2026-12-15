module
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsNs54
public import Proofs.MatrixLinear.MatrixLinearNs708ConvexMeasureEq
public import Proofs.PolynomialRings.GeneratedCotangentPolynomialRingsEqPart5
import Proofs.CombinatoricsGraph.EffectiveFormNormMvpolyPolySupp

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.PolynomialRingsNs1982
open MvPolynomial Arithmetic2.V.EffectiveForm

private theorem matrix_linear_eq_lem_11204 {E Ω : Type} [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [Algebra E Ω]
    {μ : MvPolynomial Unit ℤ} (hμ : μ ≠ 0) {c : Ω} (hc : aeval (fun _ => c) μ = 0) : ∃ e, algebraMap E Ω e = c := by
  have IsConvexMeasureExistsPred82 : IsAlgebraic ℤ c := by
    by_contra h
    have hind : AlgebraicIndependent ℤ fun _ : Unit => c := algebraicIndependent_unique_type_iff.2 h
    exact hμ (hind (hc.trans (map_zero _).symm))
  have hint : IsIntegral E c := (IsConvexMeasureExistsPred82.extendScalars (algebraMap ℤ E).injective_int).isIntegral
  exact RingHom.mem_range.1 (minpoly.mem_range_of_degree_eq_one E c
    (IsAlgClosed.degree_eq_one_of_irreducible E (minpoly.irreducible hint)))

private theorem matrix_linear_iff_lem_602 {τ τ' K : Type} [CommRing K] (e : τ ≃ τ') {y : τ' → K} {a : K} {g : ℕ}
    (h : AlgOfSize g y a) : AlgOfSize g (y ∘ e) a := by
  obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, hH⟩ := h
  refine ⟨rename (Option.map e.symm) H, fun h0 => h_ne_zero_hyp_280 ?_, h_step_hyp_60686.rename _, ?_⟩
  · exact rename_injective _ (Option.map_injective e.symm.injective) (h0.trans (map_zero _).symm)
  · rw [aeval_rename]
    refine (congrArg (fun v => aeval v H) ?_).trans hH
    funext o
    cases o <;> simp

theorem IdealPrimeStruct24 {G G' : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (h_eq_hyp_9156 : PolynomialRingsNs788 G G') (S : MatrixLinearNs708) {g : ℕ} {θ : S.k}
    (hS : S.PolynomialRingsNs1340 g θ) {ι' : Type} {σ : ι' → MvPolynomial (Fin (S.r + 1)) S.k} (h_ne_zero_hyp_1246 : ∀ i, Sized2 g θ (σ i))
    {o : Fin (S.r + 1)} {x : Fin (S.r + 1) → S.E} (hx : S.ω.IsAbelianHeightsEqZeroPred8 o x) (h_step_hyp_43982 : ∀ i, aeval x (σ i) = 0) {g₀ : ℕ}
    (hg₀ : g ≤ g₀) :
    ∃ (m : ℕ) (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra S.k Ω) (_ : Algebra S.E Ω)
      (_ : IsScalarTower S.k S.E Ω) (ξ : Fin (S.r + 1) → Ω) (T : Finset (Fin (S.r + 1))),
      g₀ ≤ m ∧ G^[50] m ≤ G' g₀ ∧ S.ω.IsAbelianHeightsEqZeroPred8 o ξ ∧ (∀ i, aeval ξ (σ i) = 0) ∧
      IsTranscendenceBasis S.E (fun t : T => ξ t) ∧ (∀ l, AlgOfSize m (fun t : T => ξ t) (ξ l)) ∧
      PolynomialRingsNs808 S.E ξ x ∧ ∀ h : MvPolynomial (Option (Fin (S.r + 1))) ℤ, Bounded2 (G^[50] m) h →
        aeval (fun i => i.elim (algebraMap S.k Ω θ) ξ) h ≠ 0 → aeval (fun i => i.elim (algebraMap S.k S.E θ) x) h ≠ 0 := by
  classical
  obtain ⟨_, hD, -⟩ := hS
  have h_step_hyp_6002 : ∀ i, Sized2 g θ (S.ρ i) := hD.2.2.2.2.2.2.1
  have h_step_hyp_53530 : S.r + 1 ≤ g := hD.2.2.2.1
  obtain ⟨μ, hμ0, h_step_hyp_38966, h_step_hyp_47262⟩ := hD.2.1
  have coreArithmeticDef_2274 : ∀ b, b ≤ G b := fun b => le_trans (by omega) (le_trans (Nat.le_self_pow (by omega) (b + 2)) (hG.2 b))
  let matrixDef_400 : Option (Fin (S.r + 1)) → S.E := fun i => i.elim (algebraMap S.k S.E θ) x
  obtain ⟨m, Ω, instF, instC, h_step_hyp_30556, W, T, hgm, h_le_hyp_11988, hspec, hbasis, hsize, h_eq_hyp_1274⟩ :=
    h_eq_hyp_9156 g₀ (Option (Fin (S.r + 1))) S.E matrixDef_400 (by simp; omega)
  letI h_step_hyp_15118 : Algebra S.k Ω := ((algebraMap S.E Ω).comp (algebraMap S.k S.E)).toAlgebra
  haveI instT : IsScalarTower S.k S.E Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h2 : 2 ≤ G^[50] m :=
    le_trans (le_trans (by omega) (le_trans (Nat.le_self_pow (by omega) (m + 2)) (hG.2 m)))
      (Function.id_le_iterate_of_id_le coreArithmeticDef_2274 49 (G m))
  have h_mem_hyp_1406 : ∀ h : MvPolynomial (Option (Fin (S.r + 1))) ℤ, Bounded2 (G^[50] m) h → aeval matrixDef_400 h = 0 →
      aeval W h = 0 := fun h hh hx => by_contra fun coeff_ne_zero_of_val_lem => h_eq_hyp_1274 h hh coeff_ne_zero_of_val_lem hx
  have h_le_hyp_13138 : g ≤ G^[50] m := (hg₀.trans hgm).trans (Function.id_le_iterate_of_id_le coreArithmeticDef_2274 50 m)
  have h_step_hyp_17696 : W none = algebraMap S.k Ω θ := by
    have h_step_hyp_18784 : aeval (fun _ : Unit => W none) μ = 0 := by
      have h := h_mem_hyp_1406 (rename (fun _ => none) μ) ((h_step_hyp_38966.rename _).mono h_le_hyp_13138) (by
        rw [aeval_rename]
        have h := comp_aeval_apply (f := fun _ : Unit => θ) (algebraMap S.k S.E).toIntAlgHom μ
        rw [h_step_hyp_47262, map_zero] at h
        exact h.symm)
      rwa [aeval_rename] at h
    obtain ⟨e, he⟩ := matrix_linear_eq_lem_11204 (E := S.E) hμ0 h_step_hyp_18784
    have hx0 := hspec (X none - C e) (by
      rw [map_sub, aeval_X, aeval_C, ← he]
      exact sub_self _)
    rw [map_sub, aeval_X, aeval_C, sub_eq_zero, Algebra.algebraMap_self, RingHom.id_apply] at hx0
    rw [← he, ← hx0]
    exact (IsScalarTower.algebraMap_apply S.k S.E Ω θ).symm
  let ξ : Fin (S.r + 1) → Ω := fun l => W (some l)
  have h_step_hyp_38784 : (fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.k Ω θ) ξ) = W := by
    funext i
    rcases i with _ | l
    · exact h_step_hyp_17696.symm
    · rfl
  have h_eq_hyp_6796 : ∀ p : MvPolynomial (Fin (S.r + 1)) S.k, Sized2 g θ p → aeval x p = 0 → aeval ξ p = 0 := by
    intro p ⟨q, hq, hqp⟩ hp
    have hx0 : aeval matrixDef_400 q = 0 := by
      rw [GeneratedCotangent.polynomial_rings_eq_of_mvpoly_poly_lem_426 θ q matrixDef_400 rfl, hqp]
      exact hp
    have h := h_mem_hyp_1406 q (hq.mono h_le_hyp_13138) hx0
    rwa [GeneratedCotangent.polynomial_rings_eq_of_mvpoly_poly_lem_426 θ q W h_step_hyp_17696, hqp] at h
  have h_step_hyp_59752 : ξ o = 1 := by
    have h := h_mem_hyp_1406 (X (some o) - 1) (((mvpoly_poly_inj_le_lem_8 _).core_arithmetic_prop_lem_12 (mvpoly_poly_eq_lem_34 1)).mono h2) (by
      rw [map_sub, aeval_X, map_one]
      exact sub_eq_zero.2 hx.2.1)
    rwa [map_sub, aeval_X, map_one, sub_eq_zero] at h
  have hnone : none ∉ T := by
    intro hT
    refine hbasis.1.transcendental ⟨none, hT⟩ ?_
    change IsAlgebraic S.E (W none)
    rw [h_step_hyp_17696, IsScalarTower.algebraMap_apply S.k S.E Ω]
    exact isAlgebraic_algebraMap _
  let T₀ : Finset (Fin (S.r + 1)) := Finset.univ.filter fun l => some l ∈ T
  let e : T₀ ≃ T := Equiv.ofBijective (fun t => ⟨some t.1, (Finset.mem_filter.1 t.2).2⟩) (by
    constructor
    · intro a b hab
      exact Subtype.ext (Option.some_injective _ (congrArg Subtype.val hab))
    · rintro ⟨_ | l, hl⟩
      · exact absurd hl hnone
      · exact ⟨⟨l, Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩⟩, rfl⟩)
  have h_step_hyp_24994 : IsTranscendenceBasis S.E fun t : T₀ => ξ t := by
    refine ⟨hbasis.1.comp e e.injective, fun s hs hsub => ?_⟩
    have hr : Set.range (fun t : T₀ => ξ t) = Set.range fun t : T => W t :=
      EquivLike.range_comp (fun t : T => W t) e
    rw [hr] at hsub ⊢
    exact hbasis.2 s hs hsub
  have h_step_hyp_260 : S.ω.IsAbelianHeightsEqZeroPred8 o ξ := ⟨hx.1, h_step_hyp_59752, fun i => h_eq_hyp_6796 _ (h_step_hyp_6002 i) (hx.2.2 i)⟩
  have h_eq_hyp_7724 : ∀ i, aeval ξ (σ i) = 0 := fun i => h_eq_hyp_6796 _ (h_ne_zero_hyp_1246 i) (h_step_hyp_43982 i)
  have hcomp : (fun t : T₀ => ξ t) = (fun t : T => W t) ∘ e := funext fun t => rfl
  have log_height_finrank_log_le_lem_8 : ∀ l, AlgOfSize m (fun t : T₀ => ξ t) (ξ l) := by
    intro l
    rw [hcomp]
    exact matrix_linear_iff_lem_602 e (hsize (some l))
  have mvpoly_poly_submodule_exists_lem_6 : PolynomialRingsNs808 S.E ξ x := by
    intro q hq
    have h := hspec (rename some q) (by rw [aeval_rename]; exact hq)
    rwa [aeval_rename] at h
  have h_step_hyp_25950 : ∀ h : MvPolynomial (Option (Fin (S.r + 1))) ℤ, Bounded2 (G^[50] m) h →
      aeval (fun i => i.elim (algebraMap S.k Ω θ) ξ) h ≠ 0 → aeval matrixDef_400 h ≠ 0 := by
    intro h hb coeff_ne_zero_of_val_lem
    rw [h_step_hyp_38784] at coeff_ne_zero_of_val_lem
    exact h_eq_hyp_1274 h hb coeff_ne_zero_of_val_lem
  exact ⟨m, Ω, instF, instC, h_step_hyp_15118, h_step_hyp_30556, instT, ξ, T₀, hgm, h_le_hyp_11988, h_step_hyp_260, h_eq_hyp_7724, h_step_hyp_24994, log_height_finrank_log_le_lem_8, mvpoly_poly_submodule_exists_lem_6, h_step_hyp_25950⟩

end Corollaries.LogCotangent.PolynomialRingsNs1982
