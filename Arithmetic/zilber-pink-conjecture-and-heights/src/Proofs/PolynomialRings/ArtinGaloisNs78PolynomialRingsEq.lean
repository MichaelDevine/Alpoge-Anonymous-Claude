import Proofs.PolynomialRings.ArtinGaloisNs78Det12
import Proofs.PolynomialRings.MatrixLinearNs746MatrixLinearLe
import Proofs.CombinatoricsGraph.BAbsIff140

set_option autoImplicit false
noncomputable section
namespace MixedShimuraBounds.ArtinGaloisNs78
open Matrix Complex PureShimura PureShimura.L MixedShimura MixedShimura.S MixedShimura.MatrixLinearNs746 MixedShimura.ConvexMeasureNs386 MixedShimura.CoreArithmeticNs3622 MvPolynomial
open OptimalSubvarieties (matrixLinearDef_1370 matrixMatrixDef_14)
open PureShimura.CombinatoricsGraphNs1064 (matrixMatrixDef_4 IsAbsPropPred2)
variable {n : ℕ} {D : SchemesCurvesNs262 n} {μ₀ : IsPolynomialRingsEqPred490 n ℂ} {χ χ' : IsPolynomialRingsEqPred490 n ℚ} {φ φ' : IsPolynomialRingsEqPred490 n ℂ → ℂ} {Γ : Subgroup (matrixLinearDef_768 n)}

theorem polynomial_rings_eq_lem_3250 {δ V} (h : V ⊆ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀) (k : ∀ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, μ ∉ V → ∃ F ∈ formsLe D μ₀ Γ δ, F μ ≠ 0 ∧ ∀ ν ∈ V, F ν = 0) :
    CutOutInWeight D μ₀ Γ δ V := ⟨{F ∈ formsLe D μ₀ Γ δ | ∀ ν ∈ V, F ν = 0}, fun _ => And.left, Set.ext fun μ =>
  ⟨fun m => ⟨h m, fun _ p => p.2 μ m⟩, fun m => by_contra fun c => let ⟨F, a, b, d⟩ := k μ m.1 c; b (m.2 F ⟨a, d⟩)⟩⟩
structure PolynomialRingsNs442 (D : SchemesCurvesNs262 n) (μ₀ : IsPolynomialRingsEqPred490 n ℂ) (χ : IsPolynomialRingsEqPred490 n ℚ) (φ : IsPolynomialRingsEqPred490 n ℂ → ℂ) : Prop where
  ho : ∃ f : MatrixLinearNs718 D μ₀ → ℂ, ∀ μ F, IsFrame D μ₀ μ F → AnalyticAt ℂ f F ∧ f F = φ μ
  primeDef_258 : ∀ s ∈ G D ℂ 2, ∀ μ ∈ matrix_linear_prop_of_mvpoly_poly_lem_2 D μ₀, φ ((1 + ad D.L ℂ (-s)) *ᵥ μ) = OptimalSubvarieties.complexAnalyticDef_42 (matrix_det_eq_lem_2 ℂ χ ⬝ᵥ s) * φ μ
theorem PolynomialRingsNs442.mul (h : PolynomialRingsNs442 D μ₀ χ φ) (h' : PolynomialRingsNs442 D μ₀ χ' φ') : PolynomialRingsNs442 D μ₀ (χ + χ') fun μ => φ μ * φ' μ :=
  ⟨h.ho.elim fun f p => h'.ho.elim fun f' q => ⟨f * f', fun μ F m => ⟨(p μ F m).1.mul (q μ F m).1,
    congrArg₂ (· * ·) (p μ F m).2 (q μ F m).2⟩⟩, fun s a μ m => by
      rw [h.primeDef_258 s a μ m, h'.primeDef_258 s a μ m, show matrix_det_eq_lem_2 ℂ (χ + χ') = matrix_det_eq_lem_2 ℂ χ + matrix_det_eq_lem_2 ℂ χ' from funext fun _ => Rat.cast_add _ _, add_dotProduct,
        OptimalSubvarieties.complexAnalyticDef_42, OptimalSubvarieties.complexAnalyticDef_42, OptimalSubvarieties.complexAnalyticDef_42, mul_add, Complex.exp_add, mul_mul_mul_comm]⟩
def ArtinGaloisNs2100 (w i : ℕ) (χ : IsPolynomialRingsEqPred490 n ℚ) : Prop := ∀ k, ∃ z : ℤ, z.natAbs ≤ i * (w * w.factorial) ∧ χ k = z / (w.factorial : ℕ)
theorem polynomial_rings_eq_lem_1442 (w i : ℕ) : ArtinGaloisNs2100 w i (0 : IsPolynomialRingsEqPred490 n ℚ) := fun _ => ⟨0, Nat.zero_le _, by simp⟩
theorem polynomial_rings_eq_lem_774 {w : ℕ} (h : ∀ k, PureShimuraBounds.AbelianHeightsNs252 w (χ k)) : ArtinGaloisNs2100 w 1 χ := fun k => by
  obtain ⟨a, d, p, d0, q, e⟩ := PureShimuraBounds.B.abs_iff_lem_140.1 (h k)
  obtain ⟨c, b⟩ := Nat.dvd_factorial d0 q
  have c0 : c ≠ 0 := right_ne_zero_of_mul (b ▸ w.factorial_ne_zero)
  refine ⟨a * c, by
    rw [Int.natAbs_mul, Int.natAbs_natCast, one_mul]; exact Nat.mul_le_mul p (b ▸ Nat.le_mul_of_pos_left c d0), ?_⟩
  rw [e, b, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, mul_div_mul_right _ _ (Nat.cast_ne_zero.2 c0)]
section
variable {κ κ' : Type} [Fintype κ] [Fintype κ'] (D μ₀) (u : IsPolynomialRingsEqPred490 n ℂ → κ → ℂ) (v : IsPolynomialRingsEqPred490 n ℂ → κ' → ℂ) (w : ℕ)
structure WittSubspaceNs282 (i j : ℕ) (χ : IsPolynomialRingsEqPred490 n ℚ) (φ : IsPolynomialRingsEqPred490 n ℂ → ℂ) : Prop where
  polyDef_88 : PolynomialRingsNs442 D μ₀ χ φ
  ht : ArtinGaloisNs2100 w i χ
  law : ∀ μ μ' (s s' : ℂ), u μ = s • u μ' → v μ = s' • v μ' → φ μ = s ^ i * s' ^ j * φ μ'
  IsMvpolyPolyCardExistsPred10 : ∃ C : ℝ, 0 ≤ C ∧ ∀ μ, ‖φ μ‖ ≤ C * ‖u μ‖ ^ i * ‖v μ‖ ^ j
variable {D μ₀ u v w} {i j i' j' k : ℕ} {ι : Type}
theorem WittSubspaceNs282.c (c : ℂ) : WittSubspaceNs282 D μ₀ u v w 0 0 0 fun _ => c :=
  ⟨⟨(ArtinGaloisNs636.c c).ho, (ArtinGaloisNs636.c c).primeDef_258⟩, polynomial_rings_eq_lem_1442 w 0, fun _ _ _ _ _ _ => by simp, ‖c‖, norm_nonneg c, fun _ => by simp⟩
theorem WittSubspaceNs282.mul (h : WittSubspaceNs282 D μ₀ u v w i j χ φ) (h' : WittSubspaceNs282 D μ₀ u v w i' j' χ' φ') :
    WittSubspaceNs282 D μ₀ u v w (i + i') (j + j') (χ + χ') fun μ => φ μ * φ' μ := by
  obtain ⟨C, p, b⟩ := h.IsMvpolyPolyCardExistsPred10
  obtain ⟨C', p', b'⟩ := h'.IsMvpolyPolyCardExistsPred10
  refine ⟨h.polyDef_88.mul h'.polyDef_88, fun k => ?_, fun μ μ' s s' x y => by rw [h.law μ μ' s s' x y, h'.law μ μ' s s' x y]; ring, C * C',
    mul_nonneg p p', fun μ => (norm_mul_le _ _).trans ((mul_le_mul (b μ) (b' μ) (norm_nonneg _) (by positivity)).trans_eq (by ring))⟩
  obtain ⟨z, x, y⟩ := h.ht k
  obtain ⟨z', x', y'⟩ := h'.ht k
  exact ⟨z + z', (Int.natAbs_add_le _ _).trans ((add_le_add x x').trans_eq (add_mul _ _ _).symm), by
    rw [Pi.add_apply, y, y', Int.cast_add, add_div]⟩
theorem WittSubspaceNs282.pow (h : WittSubspaceNs282 D μ₀ u v w i j χ φ) (k : ℕ) : WittSubspaceNs282 D μ₀ u v w (k * i) (k * j) (k • χ) fun μ => φ μ ^ k := by
  induction k with
  | zero => simpa using WittSubspaceNs282.c 1
  | succ k integrable_deriv_eq_of_cont_lem => simpa only [pow_succ, succ_nsmul, Nat.succ_mul] using integrable_deriv_eq_of_cont_lem.mul h
theorem WittSubspaceNs282.core_arithmetic_prop_lem_8 (q : ArtinGaloisNs2100 w i χ) (t : Finset ι) {φ : ι → IsPolynomialRingsEqPred490 n ℂ → ℂ} (h : ∀ x ∈ t, WittSubspaceNs282 D μ₀ u v w i j χ (φ x)) :
    WittSubspaceNs282 D μ₀ u v w i j χ fun μ => ∑ x ∈ t, φ x μ :=
  Finset.sum_fn t φ ▸ Finset.sum_induction φ (WittSubspaceNs282 D μ₀ u v w i j χ) (fun _ _ h h' => ⟨⟨h.polyDef_88.ho.elim fun f p => h'.polyDef_88.ho.elim fun f' q =>
    ⟨f + f', fun μ F m => ⟨(p μ F m).1.add (q μ F m).1, congrArg₂ (· + ·) (p μ F m).2 (q μ F m).2⟩⟩,
      fun s a μ m => by rw [Pi.add_apply, h.polyDef_88.primeDef_258 s a μ m, h'.polyDef_88.primeDef_258 s a μ m, Pi.add_apply, mul_add]⟩, q,
      fun μ μ' s s' x y => by rw [Pi.add_apply, h.law μ μ' s s' x y, h'.law μ μ' s s' x y, Pi.add_apply, mul_add],
      h.IsMvpolyPolyCardExistsPred10.elim fun C b => h'.IsMvpolyPolyCardExistsPred10.elim fun C' b' => ⟨C + C', add_nonneg b.1 b'.1, fun μ =>
        (norm_add_le_of_le (b.2 μ) (b'.2 μ)).trans_eq (by ring)⟩⟩)
    ⟨⟨(ArtinGaloisNs636.c 0).ho, fun _ _ _ _ => (mul_zero _).symm⟩, q, fun _ _ _ _ _ _ => (mul_zero _).symm, 0, le_rfl, fun _ => by simp⟩ h
variable {χ : ι → IsPolynomialRingsEqPred490 n ℚ} {φ : ι → IsPolynomialRingsEqPred490 n ℂ → ℂ} (h : ∀ x, WittSubspaceNs282 D μ₀ u v w i j (χ x) (φ x))
include h
theorem WittSubspaceNs282.prod_eq_lem_2 (β : ι → ℕ) (t : Finset ι) :
    WittSubspaceNs282 D μ₀ u v w ((∑ x ∈ t, β x) * i) ((∑ x ∈ t, β x) * j) (∑ x ∈ t, β x • χ x) fun μ => ∏ x ∈ t, φ x μ ^ β x := by
  induction t using Finset.cons_induction with
  | empty => simpa using WittSubspaceNs282.c 1
  | cons x t _ ih => simpa only [Finset.sum_cons, Finset.prod_cons, add_mul] using ((h x).pow _).mul ih
theorem WittSubspaceNs282.core_arithmetic_eq_lem_20320 {P : MvPolynomial ι ℂ} (hP : P.IsHomogeneous k) {β} (m : β ∈ P.support) : WittSubspaceNs282 D μ₀ u v w (k * i) (k * j)
    (∑ x ∈ β.support, β x • χ x) fun μ => P.coeff β * ∏ x ∈ β.support, φ x μ ^ β x := by
  simpa only [zero_add, ← hP.degree_eq_sum_deg_support m] using (WittSubspaceNs282.c _).mul (WittSubspaceNs282.prod_eq_lem_2 h β β.support)
theorem WittSubspaceNs282.convex_measure_eq_lem_120 {P : MvPolynomial ι ℂ} (hP : P.IsHomogeneous k) (h' : WittSubspaceNs282 D μ₀ u v w i' j' χ' φ') :
    ∃ (s : Finset (IsPolynomialRingsEqPred490 n ℚ)) (ψ : IsPolynomialRingsEqPred490 n ℚ → IsPolynomialRingsEqPred490 n ℂ → ℂ), (∀ c ∈ s, WittSubspaceNs282 D μ₀ u v w (k * i + i') (k * j + j') c (ψ c)) ∧
      ∀ μ, ∑ c ∈ s, ψ c μ = eval (φ · μ) P * φ' μ := by
  classical
  let f := fun β : ι →₀ ℕ => ∑ x ∈ β.support, β x • χ x + χ'
  refine ⟨P.support.image f, fun c μ => ∑ β ∈ P.support.filter (f · = c), (P.coeff β * ∏ x ∈ β.support, φ x μ ^ β x) * φ' μ,
    Finset.forall_mem_image.2 fun β m => .core_arithmetic_prop_lem_8 ((WittSubspaceNs282.core_arithmetic_eq_lem_20320 h hP m).mul h').ht _ fun β' m' => ?_, fun μ => by
      rw [Finset.sum_fiberwise_of_maps_to fun β m => Finset.mem_image_of_mem f m, eval_eq, Finset.sum_mul]⟩
  exact (congrArg (WittSubspaceNs282 D μ₀ u v w _ _ · _) (Finset.mem_filter.1 m').2).mp ((WittSubspaceNs282.core_arithmetic_eq_lem_20320 h hP (Finset.mem_filter.1 m').1).mul h')
end
theorem mvpoly_poly_eq_lem_1210 {k f} (h : IsForm D μ₀ Γ k χ f) : IsForm D.IsWittSubspaceLePred2 μ₀ Γ k χ f := ⟨h.1, h.2, h.3, h.4, h.5⟩
theorem polynomial_rings_eq_of_mvpoly_poly_lem_866 {a b : Type} [Fintype a] [Fintype b] (s : MvPolynomial (a × b) ℂ) (F : a → b → ℂ) :
    AnalyticAt ℂ (fun F : a → b → ℂ => schemesCurvesDef_666 s (of F)) F := by
  simpa only [schemesCurvesDef_666, coe_aeval_eq_eval, aeval_eq_eval, of_apply] using AnalyticAt.aeval_mvPolynomial (f := fun (F : a → b → ℂ) (i : a × b) => F i.1 i.2)
    (fun i => ((ContinuousLinearMap.proj i.2).comp (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => b → ℂ) i.1)).analyticAt F) s
theorem card_abs_le_lem_130 {y z : ℝ} (h : y ^ 2 ≤ z) : y ≤ 1 + z := by nlinarith [sq_nonneg (y - 1), sq_nonneg y]
variable (a : CoreArithmeticStruct268) (x : CoreArithmeticStruct38) (artinGaloisDef_260 : IsArtinGaloisExistsPred448) (h₀ : μ₀ ∈ matrix_linear_nonempty_lem_12 D) {g r : ℕ} {B : CoreArithmeticNs3622 g} {𝔲 : OptimalSubvarieties.Sub r} (e : CoreArithmeticNs40 D μ₀ r B 𝔲)
include a artinGaloisDef_260 h₀
include x in
theorem polynomial_rings_eq_lem_5252 {θ} (h : B.D.ComplexAnalyticNs154 θ) : PolynomialRingsNs442 D μ₀ 0 fun μ => θ (e.σ μ).2 := by
  obtain ⟨ψ, p, q⟩ := ((x.matrix_linear_eq_lem_3836 B.D).2.1 θ h).2.1
  refine ⟨artin_galois_prop_lem_1672 (fun k => (combinatorics_graph_exists_of_mvpoly_poly_lem_4 e a.G.f.val_fld_574 a.l.val_fld_388 a.l.val_fld_5166 artinGaloisDef_260 h₀ x.ch x.aut).2 (LinearMap.proj k)) fun μ m =>
    ⟨p _ ⟨_, (IsConvexMeasureExistsPred2 e m).2.1, rfl⟩, (q _ (IsConvexMeasureExistsPred2 e m).2.1).symm⟩, fun s h μ m => ?_⟩
  rw [(shift e a.G.f.val_fld_574 a.l.val_fld_388 a.l.val_fld_5166 artinGaloisDef_260 h₀ m ((G D ℂ 2).neg_mem h)).1, polynomial_rings_eq_lem_1404, one_mul]
end MixedShimuraBounds.ArtinGaloisNs78
