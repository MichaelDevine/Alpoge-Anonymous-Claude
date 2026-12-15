import Proofs.MatrixLinear.MixedShimuraBoundsAbelianHeightsNs252
import Proofs.MatrixLinear.PolynomialRingsNs8MatrixLinearNs1060
import Proofs.MatrixLinear.AbelianHeightsNs16MatrixSumEq

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.IsSaturated
open Matrix Complex PureShimura PureShimura.L MixedShimura MixedShimura.S Set MatrixLinearNs2372.F
open MixedShimura.PolynomialRingsNs8 (nu_2 matrix_linear_mem_lem_1738 CoreArithmeticNs2664 CoreArithmeticNs3388 matrix_linear_ne_zero_lem_160 submodule_mem_lem_122 abs_le_lem_986 matrix_linear_mem_lem_418 tensor_liouville_eq_lem_242)
open OptimalSubvarieties (complexAnalyticDef_42)
open CoreArithmeticNs192.PolynomialRingsNs1144 (linear_recurrence_iff_lem_94 core_arithmetic_subset_lem_24)

section
variable {A : Type} {X : Set A} {𝓕 𝓖 : Set (A → ℂ)} {IsMultiplicativeSpectrumPoint MatrixLinearNs1734 : Set A → Prop} {c : ℕ}
theorem complex_analytic_exists_lem_30 (cl : ∀ W, Closed2 X 𝓖 W → Closed2 X 𝓕 W) {W} (w : Subvariety X 𝓕 W) :
    ∃ W', Subvariety X 𝓖 W' ∧ W ⊆ W' ∧ ∀ Z, Closed2 X 𝓖 Z → W ⊆ Z → W' ⊆ Z := by
  have k : ∀ Z, Closed2 X 𝓖 Z → W ⊆ Z → {x ∈ X | ∀ f ∈ {f ∈ 𝓖 | ∀ y ∈ W, f y = 0}, f x = 0} ⊆ Z := by
    rintro _ ⟨T, t, rfl⟩ s x m
    exact ⟨m.1, fun f u => m.2 f ⟨t u, fun y v => (s v).2 f u⟩⟩
  have s : W ⊆ {x ∈ X | ∀ f ∈ {f ∈ 𝓖 | ∀ y ∈ W, f y = 0}, f x = 0} := fun x m => ⟨core_arithmetic_subset_lem_24 w.1 m, fun f u => u.2 x m⟩
  exact ⟨_, ⟨⟨_, fun _ u => u.1, rfl⟩, w.2.1.mono s, fun Y Z y z u =>
    (w.2.2 Y Z (cl Y y) (cl Z z) (s.trans u)).imp (k Y y) (k Z z)⟩, s, k⟩
theorem complex_analytic_prop_lem_18 (cl : ∀ W, Closed2 X 𝓖 W → Closed2 X 𝓕 W) (artin_galois_le_lem_2234 : ∀ W, Subvariety X 𝓖 W → Subvariety X 𝓕 W)
    (matrixLinearDef_510 : ∀ W, Subvariety X 𝓖 W → dim X 𝓕 W = dim X 𝓖 W + c ∧ BddAbove (chains_2 X 𝓕 W)) (top : MatrixLinearNs1734 X)
    (s1 : ∀ S, MatrixLinearNs1734 S → IsMultiplicativeSpectrumPoint S ∧ Subvariety X 𝓖 S) (s2 : ∀ S W, IsMultiplicativeSpectrumPoint S → Subvariety X 𝓖 W → W ⊆ S → MatrixLinearNs1734 S) {V W} (v : Closed2 X 𝓖 V)
    (o : Optimal X 𝓖 MatrixLinearNs1734 V W) : Optimal X 𝓕 IsMultiplicativeSpectrumPoint V W := by
  have sd : ∀ Y Y', W ⊆ Y → Y ⊆ Y' → Y' ⊆ X → (∀ Z, Closed2 X 𝓖 Z → Y ⊆ Z → Y' ⊆ Z) →
      sInf {n | ∃ S, IsMultiplicativeSpectrumPoint S ∧ Y ⊆ S ∧ dim X 𝓕 S = n} = sInf {n | ∃ S, MatrixLinearNs1734 S ∧ Y' ⊆ S ∧ dim X 𝓖 S = n} + c := fun Y Y' a b x k => by
    obtain ⟨S, p, q, e⟩ := Nat.sInf_mem (s := {n | ∃ S, MatrixLinearNs1734 S ∧ Y' ⊆ S ∧ dim X 𝓖 S = n}) ⟨_, X, top, x, rfl⟩
    obtain ⟨S', p', q', e'⟩ := Nat.sInf_mem (s := {n | ∃ S, IsMultiplicativeSpectrumPoint S ∧ Y ⊆ S ∧ dim X 𝓕 S = n}) ⟨_, X, (s1 X top).1, b.trans x, rfl⟩
    have t := s2 S' W p' o.1 (a.trans q')
    refine le_antisymm (Nat.sInf_le ⟨S, (s1 S p).1, b.trans q, by rw [(matrixLinearDef_510 S (s1 S p).2).1, e]⟩) ?_
    rw [← e', (matrixLinearDef_510 S' (s1 S' t).2).1]
    refine Nat.add_le_add_right (Nat.sInf_le ?_) c
    exact ⟨S', t, k S' (s1 S' t).2.1 q', rfl⟩
  refine ⟨artin_galois_le_lem_2234 W o.1, o.2.1, fun W' w l m => ?_⟩
  obtain ⟨W'', u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := complex_analytic_exists_lem_30 cl w
  have := o.2.2 W'' u1 (l.trans_subset core_arithmetic_eq_lem_20322) (wittMvpolyPolyDef_84 V v m)
  have d : dim X 𝓕 W' ≤ dim X 𝓕 W'' := csSup_le_csSup' (matrixLinearDef_510 _ u1).2 (CoreArithmeticNs192.PolynomialRingsNs1144.core_arithmetic_le_lem_1262 core_arithmetic_eq_lem_20322)
  unfold MatrixLinearNs2372.F.defect at this ⊢
  rw [sd W W subset_rfl subset_rfl (core_arithmetic_subset_lem_24 o.1.1) fun _ _ => id, sd W' W'' l.1 core_arithmetic_eq_lem_20322 (core_arithmetic_subset_lem_24 u1.1) wittMvpolyPolyDef_84, (matrixLinearDef_510 W o.1).1]
  rw [(matrixLinearDef_510 _ u1).1] at d
  omega
end

variable {n k δ : ℕ} {D : SchemesCurvesNs262 n} {μ₀ μ s : IsPolynomialRingsEqPred490 n ℂ} {Γ : Subgroup (matrixLinearDef_768 n)} {W Y Z S : Set (IsPolynomialRingsEqPred490 n ℂ)} {F : IsPolynomialRingsEqPred490 n ℂ → ℂ}
  {σ : Finset (IsPolynomialRingsEqPred490 n ℚ)} {f : IsPolynomialRingsEqPred490 n ℚ → MixedShimura.MatrixLinearNs718 D μ₀ → ℂ} {B : MixedShimura.MatrixLinearNs718 D μ₀}
abbrev coreArithmeticDef_854 (D : SchemesCurvesNs262 n) : Submodule ℂ (IsPolynomialRingsEqPred490 n ℂ) := OptimalSubvarieties.submoduleDef_192 ℂ (D.u : Set (IsPolynomialRingsEqPred490 n ℚ))
def artin_galois_exists_lem_268 (D : SchemesCurvesNs262 n) (μ₀ : IsPolynomialRingsEqPred490 n ℂ) (Z : Set (IsPolynomialRingsEqPred490 n ℂ)) : Set (IsPolynomialRingsEqPred490 n ℂ) := {μ ∈ MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀ | ∀ s ∈ coreArithmeticDef_854 D, nu_2 D (-s) *ᵥ μ ∈ Z}
theorem complex_analytic_subset_lem_4 : artin_galois_exists_lem_268 D μ₀ Z ⊆ Z := fun μ m => by simpa [matrix_linear_mem_lem_1738] using m.2 0 (zero_mem _)
theorem complex_analytic_exists_lem_64 (w : W ⊆ MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (h : AbelianHeightsNs16.IsComplexAnalyticMemPred2 D W) (l : W ⊆ Z) : W ⊆ artin_galois_exists_lem_268 D μ₀ Z :=
  fun μ m => ⟨w m, fun _ u => l (h _ (neg_mem u) μ m)⟩
theorem complex_analytic_exists_lem_122 (m : μ ∈ MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (h : μ ∉ artin_galois_exists_lem_268 D μ₀ Z) : ∃ s ∈ coreArithmeticDef_854 D, nu_2 D (-s) *ᵥ μ ∉ Z := by
  by_contra! h'; exact h ⟨m, h'⟩
theorem matrix_norm_sum_eq_lem {χ} {f : MixedShimura.MatrixLinearNs718 D μ₀ → ℂ} (h : MixedShimura.IsForm D.IsWittSubspaceLePred2 μ₀ Γ k χ f) : MixedShimura.IsForm D μ₀ Γ k χ f := ⟨h.1, h.2, h.3, h.4, h.5⟩
theorem matrix_linear_le_of_tot_deg_lem (h : CutOutInWeight D μ₀ Γ δ Z) : CutOutInWeight D.IsWittSubspaceLePred2 μ₀ Γ δ Z := h.imp fun _ t => ⟨fun _ y =>
  let ⟨k, l, σ, f, p, q⟩ := t.1 y
  ⟨k, l, σ, f, fun χ o => ⟨(p χ o).1, ⟨(p χ o).2.1.1, (p χ o).2.1.2, (p χ o).2.1.3, (p χ o).2.1.4, (p χ o).2.1.5⟩, fun _ _ x v => by
    rw [(Submodule.mem_bot _).1 v, dotProduct_zero, dotProduct_zero]⟩, q⟩, t.2⟩
theorem mvpoly_poly_eq_lem_12 (h : μ ∈ MixedShimura.matrix_linear_nonempty_lem_12 D) (u : s ∈ G D ℂ 2) : ad D.L ℂ s *ᵥ μ = s := by
  obtain ⟨J, v, t, h, core_arithmetic_eq_lem_15176, ht, rfl⟩ := h
  have v1 : mvpoly_poly_eq_lem_10 v ∈ G D ℂ 1 := matrix_linear_mem_lem_418 core_arithmetic_eq_lem_15176
  have e : (1 + ad D.L ℝ v + (2 : ℝ)⁻¹ • ad D.L ℝ v ^ 2).map ofReal =
      1 + ad D.L ℂ (mvpoly_poly_eq_lem_10 v) + (2 : ℂ)⁻¹ • (ad D.L ℂ (mvpoly_poly_eq_lem_10 v) * ad D.L ℂ (mvpoly_poly_eq_lem_10 v)) := by
    have a : ofRealHom.mapMatrix (ad D.L ℝ v) = ad D.L ℂ (mvpoly_poly_eq_lem_10 v) := MixedShimura.S.matrix_sum_eq_lem_132 ofRealHom v
    show ofRealHom.mapMatrix _ = _
    rw [map_add, map_add, map_one, matrix_eq_lem_2142, map_pow, a, pow_two]
  have z : ∀ x, ad D.L ℂ s *ᵥ ad D.L ℂ (mvpoly_poly_eq_lem_10 v) *ᵥ x = 0 := fun x => by
    rw [matrix_linear_eq_lem_128, matrix_linear_eq_zero_lem_260 u v1, sum_eq_zero_lem_176, zero_mulVec, matrix_linear_eq_zero_lem_1566 v1 (abs_le_lem_986 u x), add_zero]
  have j : ad D.L ℂ s *ᵥ mvpoly_poly_eq_lem_10 J = 0 := by
    have : ∀ x ∈ G D ℝ 2, ad D.L ℂ (mvpoly_poly_eq_lem_10 J) *ᵥ mvpoly_poly_eq_lem_10 x = 0 := fun x m => by
      have := congrArg (fun y : IsPolynomialRingsEqPred490 n ℝ => ofRealHom ∘ y) (h.2.2.2 x m)
      simp only [AbelianHeightsNs16.linear_recurrence_eq_lem_50, AbelianHeightsNs16.matrix_sum_eq_lem_132] at this
      exact this.trans (funext fun _ => ofReal_zero)
    obtain ⟨p, p1, q, witt_subspace_eq_lem_336, rfl⟩ := MixedShimura.PolynomialRingsNs8.linear_recurrence_exists_lem_120 u
    rw [matrix_eq_lem_1910, mulVec_add, mulVec_smul, this p p1, this q witt_subspace_eq_lem_336, smul_zero, add_zero, neg_zero]
  rw [e, show (fun i => -I * J i - D.w i / 2 : IsPolynomialRingsEqPred490 n ℂ) = (-I) • mvpoly_poly_eq_lem_10 J - (2 : ℂ)⁻¹ • matrix_det_eq_lem_2 ℂ D.w from funext fun i => by
    simp [mvpoly_poly_eq_lem_10, MixedShimura.matrix_det_eq_lem_2, div_eq_inv_mul], ← mulVec_mulVec, add_mulVec, one_mulVec, mulVec_add, matrix_linear_eq_zero_lem_1064 u (abs_le_lem_986 ht _), add_zero, add_mulVec,
    add_mulVec, one_mulVec, smul_mulVec, ← mulVec_mulVec, mulVec_add, mulVec_add, mulVec_smul, z, z, smul_zero, add_zero, add_zero,
    mulVec_sub, mulVec_smul, mulVec_smul, j, matrix_linear_mem_lem_626 u]
  simp [smul_smul]
theorem polynomial_rings_eq_of_mvpoly_poly_lem_1058 (aut : MixedShimura.IsArtinGaloisExistsPred448) (p : μ₀ ∈ MixedShimura.matrix_linear_nonempty_lem_12 D) (h : MixedShimura.WittSubspaceNs904 D μ₀ Γ S) : MixedShimura.WittSubspaceNs904 D.IsWittSubspaceLePred2 μ₀ Γ S :=
  (AbelianHeightsNs16.matrix_linear_iff_lem_374 (D := D.IsWittSubspaceLePred2) aut p).2 (((AbelianHeightsNs16.matrix_linear_iff_lem_374 aut p).1 h).imp fun _ u => ⟨⟨u.1.1, bot_le⟩, u.2⟩)
theorem complex_analytic_prop_lem_54 (aut : MixedShimura.IsArtinGaloisExistsPred448) (p : μ₀ ∈ MixedShimura.matrix_linear_nonempty_lem_12 D) (a : MixedShimura.SchemesCurvesGaloisNs D μ₀ Γ) (h : MixedShimura.WittSubspaceNs904 D.IsWittSubspaceLePred2 μ₀ Γ S) (w : AbelianHeightsNs16.IsComplexAnalyticMemPred2 D W) (m : μ ∈ W)
    (d : μ ∈ MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (l : W ⊆ S) : MixedShimura.WittSubspaceNs904 D μ₀ Γ S := by
  obtain ⟨U, u, t, rfl⟩ := (AbelianHeightsNs16.matrix_linear_iff_lem_374 (D := D.IsWittSubspaceLePred2) aut p).1 h
  refine (AbelianHeightsNs16.matrix_linear_iff_lem_374 aut p).2 ⟨U, ⟨u.1, fun x v => ?_⟩, t, rfl⟩
  have x1 : matrix_det_eq_lem_2 ℂ x ∈ coreArithmeticDef_854 D := Submodule.subset_span ⟨x, v, rfl⟩
  choose γ g y core_arithmetic_le_lem_1694 y2 using fun t : ℂ => l (w _ (Submodule.smul_mem _ t x1) μ m)
  have : Countable (matrixLinearDef_768 n) := Function.Injective.countable (β := Fin n → Fin n → ℤ) (Units.val_injective (α := CoreArithmeticNs1920 n ℤ))
  have : Uncountable ℂ := ofReal_injective.uncountable
  obtain ⟨t, t', e, ne⟩ := Function.not_injective_iff.1 (not_injective_uncountable_countable γ)
  have e2 : (t - t') • matrix_det_eq_lem_2 ℂ x = y t - y t' := by
    have k : ∀ t, AbelianHeightsNs16.ac (γ t) (y t) = μ + t • matrix_det_eq_lem_2 ℂ x := fun t => by
      rw [← y2, add_mulVec, one_mulVec, mvpoly_poly_eq_lem_12 (connectedComponentIn_subset _ _ d) (submodule_mem_lem_122 (Submodule.smul_mem _ t x1))]
    have f := AbelianHeightsNs16.LinearRecurrenceNs94.polynomial_rings_exists_lem (a.1 _ (inv_mem (g t))) (submodule_mem_lem_122 x1)
    rw [← AbelianHeightsNs16.matrix_linear_eq_lem_13912 (γ t) (y t), ← AbelianHeightsNs16.matrix_linear_eq_lem_13912 (γ t') (y t'), k, k, ← e, AbelianHeightsNs16.ac, AbelianHeightsNs16.ac, ← mulVec_sub, add_sub_add_left_eq_sub,
      ← sub_smul, mulVec_smul, f]
  have core_arithmetic_le_lem_5742 : matrix_det_eq_lem_2 ℂ x ∈ OptimalSubvarieties.submoduleDef_192 ℂ (U : Set (IsPolynomialRingsEqPred490 n ℚ)) :=
    (Submodule.smul_mem_iff _ (sub_ne_zero.2 ne)).1 (e2 ▸ sub_mem (core_arithmetic_le_lem_1694 t).2 (core_arithmetic_le_lem_1694 t').2)
  obtain ⟨φ, hφ⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℂ).injective)
  have := matrix_linear_mem_of_submodule_lem_112.1 core_arithmetic_le_lem_5742 φ
  rwa [show φ ∘ matrix_det_eq_lem_2 ℂ x = x from funext fun i => LinearMap.congr_fun hφ (x i)] at this

variable (c : CoreArithmeticNs2664 D μ₀)
include c
theorem shift (p : ∀ χ ∈ σ, MixedShimura.IsForm D μ₀ Γ k χ (f χ)) (q : ∀ μ B, MixedShimura.IsFrame D μ₀ μ B → (F μ = 0 ↔ ∑ χ ∈ σ, f χ B = 0))
    (y : MixedShimura.IsFrame D μ₀ μ B) (u : s ∈ coreArithmeticDef_854 D) : F (nu_2 D (-s) *ᵥ μ) = 0 ↔ ∑ χ ∈ σ, complexAnalyticDef_42 (matrix_det_eq_lem_2 ℂ χ ⬝ᵥ s) * f χ B = 0 :=
  (q _ _ (c.matrix_linear_mem_lem_1902 (submodule_mem_lem_122 u) y)).trans (Eq.to_iff (congrArg (· = 0) (Finset.sum_congr rfl fun χ v => (p χ v).index s (submodule_mem_lem_122 u) _ _ y)))
theorem split (p : ∀ χ ∈ σ, MixedShimura.IsForm D μ₀ Γ k χ (f χ)) (q : ∀ μ B, MixedShimura.IsFrame D μ₀ μ B → (F μ = 0 ↔ ∑ χ ∈ σ, f χ B = 0))
    (m : μ ∈ MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (u : s ∈ coreArithmeticDef_854 D) (ne : F (nu_2 D (-s) *ᵥ μ) ≠ 0) : ∃ σ' ⊆ σ, (∀ χ ∈ σ', ∀ χ' ∈ σ', CoreArithmeticNs3388 D χ χ') ∧
      ∃ Φ : IsPolynomialRingsEqPred490 n ℂ → ℂ, (∀ μ B, MixedShimura.IsFrame D μ₀ μ B → (Φ μ = 0 ↔ ∑ χ ∈ σ', f χ B = 0)) ∧ Φ μ ≠ 0 ∧
        ∀ μ' ∈ MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, (∀ s ∈ coreArithmeticDef_854 D, F (nu_2 D (-s) *ᵥ μ') = 0) → Φ μ' = 0 := by
  classical
  obtain ⟨ψ, hψ⟩ : ∃ ψ : IsPolynomialRingsEqPred490 n ℚ → Multiplicative (coreArithmeticDef_854 D) →* ℂ, ∀ χ s, ψ χ s = complexAnalyticDef_42 (matrix_det_eq_lem_2 ℂ χ ⬝ᵥ s.toAdd.1) :=
    ⟨fun χ => ⟨⟨fun s => complexAnalyticDef_42 (matrix_det_eq_lem_2 ℂ χ ⬝ᵥ s.toAdd.1), by simp [complexAnalyticDef_42]⟩, fun s t => by simp [tensor_liouville_eq_lem_242]⟩, fun _ _ => rfl⟩
  have matrix_linear_le_lem_2338 : ∀ (t : Multiplicative (coreArithmeticDef_854 D)) B, ∑ χ ∈ σ, complexAnalyticDef_42 (matrix_det_eq_lem_2 ℂ χ ⬝ᵥ t.toAdd.1) * f χ B =
      ∑ j ∈ σ.image ψ, (∑ χ ∈ σ with ψ χ = j, f χ B) * j t := fun t B => by
    rw [← Finset.sum_fiberwise_of_maps_to (fun χ o => Finset.mem_image_of_mem ψ o : ∀ χ ∈ σ, ψ χ ∈ σ.image ψ)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun χ v => by rw [← (Finset.mem_filter.1 v).2, hψ, mul_comm]
  obtain ⟨B, y⟩ := c.ex μ m
  obtain ⟨j, o, ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((matrix_linear_le_lem_2338 (.ofAdd ⟨s, u⟩) B).symm.trans_ne (mt (shift c p q y u).2 ne))
  have complex_analytic_eq_lem_432 : ∀ χ ∈ σ.filter (ψ · = j), ∀ χ' ∈ σ.filter (ψ · = j), CoreArithmeticNs3388 D χ χ' := fun χ v χ' v' => matrix_linear_ne_zero_lem_160 fun s u =>
    (hψ χ (.ofAdd ⟨s, u⟩)).symm.trans (by rw [(Finset.mem_filter.1 v).2.trans (Finset.mem_filter.1 v').2.symm, hψ]; rfl)
  obtain ⟨χ₁, matrix_linear_le_lem_2040, e1⟩ := Finset.mem_image.1 o
  obtain ⟨Φ, -, a2⟩ := c.forms (Γ := Γ) (k := k) (χ := χ₁) (F := ∑ χ ∈ σ with ψ χ = j, f χ) (sum_mem fun χ v =>
    Submodule.subset_span ⟨χ, p χ (Finset.mem_filter.1 v).1, complex_analytic_eq_lem_432 χ v χ₁ (Finset.mem_filter.2 ⟨matrix_linear_le_lem_2040, e1⟩)⟩)
  simp only [Finset.sum_apply] at a2
  refine ⟨_, Finset.filter_subset _ _, complex_analytic_eq_lem_432, Φ, a2, mt (a2 μ B y).1 (left_ne_zero_of_mul ne), fun μ' m' z => ?_⟩
  obtain ⟨B', y'⟩ := c.ex μ' m'
  refine (a2 μ' B' y').2 (linearIndependent_iff'.1 (linearIndependent_monoidHom _ ℂ) _ (fun j => ∑ χ ∈ σ with ψ χ = j, f χ B')
    (funext fun t => ?_) _ o)
  rw [Finset.sum_apply]
  exact (matrix_linear_le_lem_2338 t B').symm.trans ((shift c p q y' t.toAdd.2).1 (z _ t.toAdd.2))
theorem complex_analytic_eq_lem_54 (h : Closed2 (MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (MixedShimura.forms D.IsWittSubspaceLePred2 μ₀ Γ) Z) : Closed2 (MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (MixedShimura.forms D μ₀ Γ) (artin_galois_exists_lem_268 D μ₀ Z) :=
  linear_recurrence_iff_lem_94.2 ⟨fun _ m => m.1, fun μ m z => by
    obtain ⟨s, u, t⟩ := complex_analytic_exists_lem_122 m z
    obtain ⟨F, ⟨k, σ, f, p, q⟩, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := (linear_recurrence_iff_lem_94.1 h).2 _ (c.prop_fld_1964 μ m _ (neg_mem (submodule_mem_lem_122 u))) t
    obtain ⟨σ', l, complex_analytic_eq_lem_432, Φ, a1, a2, a3⟩ := split (D := D) c (f := f) (fun χ v => matrix_norm_sum_eq_lem (p χ v).1) q m u polynomial_rings_eq_lem_4406
    exact ⟨Φ, ⟨k, σ', f, fun χ v => ⟨matrix_norm_sum_eq_lem (p χ (l v)).1, complex_analytic_eq_lem_432 χ v⟩, a1⟩, a2, fun μ' m' => a3 μ' m'.1 fun s u => polynomial_rings_eq_lem_3516 _ (m'.2 s u)⟩⟩
theorem complex_analytic_eq_lem_422 (h : CutOutInWeight D.IsWittSubspaceLePred2 μ₀ Γ δ Z) : CutOutInWeight D μ₀ Γ δ (artin_galois_exists_lem_268 D μ₀ Z) :=
  (linear_recurrence_iff_lem_94 (X := MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (𝓕 := formsLe D μ₀ Γ δ)).2 ⟨fun _ m => m.1, fun μ m z => by
    obtain ⟨s, u, t⟩ := complex_analytic_exists_lem_122 m z
    obtain ⟨F, ⟨k, kl, σ, f, p, q⟩, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := ((linear_recurrence_iff_lem_94 (X := MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (𝓕 := formsLe D.IsWittSubspaceLePred2 μ₀ Γ δ)).1 h).2 _
      (c.prop_fld_1964 μ m _ (neg_mem (submodule_mem_lem_122 u))) t
    obtain ⟨σ', l, complex_analytic_eq_lem_432, Φ, a1, a2, a3⟩ := split (D := D) c (f := f) (fun χ v => matrix_norm_sum_eq_lem (p χ v).2.1) q m u polynomial_rings_eq_lem_4406
    exact ⟨Φ, ⟨k, kl, σ', f, fun χ v => ⟨(p χ (l v)).1, matrix_norm_sum_eq_lem (p χ (l v)).2.1, complex_analytic_eq_lem_432 χ v⟩, a1⟩, a2,
      fun μ' m' => a3 μ' m'.1 fun s u => polynomial_rings_eq_lem_3516 _ (m'.2 s u)⟩⟩
theorem complex_analytic_mem_lem_44 (y : Closed2 (MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (MixedShimura.forms D.IsWittSubspaceLePred2 μ₀ Γ) Y) (z : Closed2 (MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (MixedShimura.forms D.IsWittSubspaceLePred2 μ₀ Γ) Z)
    (m : μ ∈ artin_galois_exists_lem_268 D μ₀ (Y ∪ Z)) : μ ∈ artin_galois_exists_lem_268 D μ₀ Y ∪ artin_galois_exists_lem_268 D μ₀ Z := by
  by_contra h
  obtain ⟨s, u, t⟩ := complex_analytic_exists_lem_122 m.1 (mt Or.inl h)
  obtain ⟨s', u', t'⟩ := complex_analytic_exists_lem_122 m.1 (mt Or.inr h)
  obtain ⟨B, b⟩ := c.ex μ m.1
  have L : ∀ t : ℂ, s + t • (s' - s) ∈ coreArithmeticDef_854 D := fun t => add_mem u (Submodule.smul_mem _ t (sub_mem u' u))
  have k : ∀ {Y}, Closed2 (MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (MixedShimura.forms D.IsWittSubspaceLePred2 μ₀ Γ) Y → ∀ t₀ : ℂ, nu_2 D (-(s + t₀ • (s' - s))) *ᵥ μ ∉ Y → ∃ φ : ℂ → ℂ,
      AnalyticOnNhd ℂ φ univ ∧ φ t₀ ≠ 0 ∧ ∀ t, nu_2 D (-(s + t • (s' - s))) *ᵥ μ ∈ Y → φ t = 0 := fun y t₀ n => by
    obtain ⟨F, ⟨k, σ, f, p, q⟩, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := (linear_recurrence_iff_lem_94.1 y).2 _ (c.prop_fld_1964 μ m.1 _ (neg_mem (submodule_mem_lem_122 (L t₀)))) n
    have sh := fun t => shift (D := D) c (f := f) (fun χ v => matrix_norm_sum_eq_lem (p χ v).1) q b (L t)
    refine ⟨fun t => ∑ χ ∈ σ, complexAnalyticDef_42 (matrix_det_eq_lem_2 ℂ χ ⬝ᵥ (s + t • (s' - s))) * f χ B, fun t _ => Differentiable.analyticAt ?_ t,
      mt (sh t₀).2 polynomial_rings_eq_lem_4406, fun t v => (sh t).1 (polynomial_rings_eq_lem_3516 _ v)⟩
    simp only [complexAnalyticDef_42, dotProduct_add, dotProduct_smul, smul_eq_mul]
    fun_prop
  obtain ⟨φ, a1, a2, a3⟩ := k y 0 (by rwa [zero_smul, add_zero])
  obtain ⟨φ', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := k z 1 (by rwa [one_smul, add_sub_cancel])
  rcases a1.eq_zero_or_eq_zero_of_mul_eq_zero mvpoly_poly_eq_lem_1986 (fun t _ => mul_eq_zero.2 ((m.2 _ (L t)).imp (a3 t) (polynomial_rings_eq_lem_3516 t))) isPreconnected_univ
    with o | o
  exacts [a2 (o 0 trivial), polynomial_rings_eq_lem_4406 (o 1 trivial)]
theorem matrix_linear_eq_lem_9180 (a : MixedShimura.SchemesCurvesGaloisNs D μ₀ Γ) (w : Subvariety (MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (MixedShimura.forms D μ₀ Γ) W) :
    Subvariety (MixedShimura.matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (MixedShimura.forms D.IsWittSubspaceLePred2 μ₀ Γ) W :=
  have h := (c.artin_galois_prop_of_prime_lem_46 a W).1 w.1
  ⟨h.1, w.2.1, fun _ _ y z l => (w.2.2 _ _ (complex_analytic_eq_lem_54 c y) (complex_analytic_eq_lem_54 c z) fun _ m =>
    complex_analytic_mem_lem_44 c y z (complex_analytic_exists_lem_64 (core_arithmetic_subset_lem_24 w.1) (AbelianHeightsNs16.matrix_eq_lem_84 h.2) l m)).imp (·.trans complex_analytic_subset_lem_4) (·.trans complex_analytic_subset_lem_4)⟩

end MixedShimuraBounds.IsSaturated
