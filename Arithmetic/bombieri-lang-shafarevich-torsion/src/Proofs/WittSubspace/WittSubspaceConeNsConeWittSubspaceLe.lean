import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart22

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2.WittSubspaceConeNs
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666
open Arithmetic2.E.CoreArithmeticNs3364 (CoreArithmeticNs82)

section Cone
variable {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X]

theorem witt_subspace_le_lem_302 {h z V : X} {c : ℝ≥0} {κ : ℝ}
    (h_step_hyp_52662 : (c + 2) * norm_integral_eq_of_measurable_lem z ^ 2 - κ ≤ tensorLiouvilleDef_126 h z) (h_le_hyp_3440 : dist h V ≤ c * norm_integral_eq_of_measurable_lem z)
    (hzV : tensorLiouvilleDef_126 z V = 2 * norm_integral_eq_of_measurable_lem z ^ 2 - κ) : dist h (c • z ⊞₂ V) ≤ 0 := by
  have hy := convex_measure_le_lem_3684 h (c • z) V
  rw [convex_measure_eq_lem_5064] at hy
  have hn := convex_measure_le_lem_3988 (c • z) V
  rw [convex_measure_eq_lem_6884, convex_measure_eq_lem_1146] at hn
  have hsq : dist h V ^ 2 ≤ (c * norm_integral_eq_of_measurable_lem z) ^ 2 := pow_le_pow_left₀ dist_nonneg h_le_hyp_3440 2
  rw [abs_le_lem_16] at hsq
  have hd := abs_le_lem_16 h (c • z ⊞₂ V)
  have hc : (0 : ℝ) ≤ c := c.2
  have hle : dist h (c • z ⊞₂ V) ^ 2 ≤ 0 := by
    rw [hd, hn]; nlinarith
  nlinarith [dist_nonneg (x := h) (y := c • z ⊞₂ V)]

theorem witt_subspace_eq_lem_3156 {z V : X} {κ : ℝ}
    (h_exp_le_hyp_62 : tensorLiouvilleDef_126 V V + 4 * norm_integral_eq_of_measurable_lem z ^ 2 - 4 * tensorLiouvilleDef_126 z V = 2 * κ) :
    dist V ((2 : ℝ≥0) • z) = √(2 * κ) := by
  have hd := abs_le_lem_16 V ((2 : ℝ≥0) • z)
  rw [convex_measure_eq_lem_6884, convex_measure_eq_lem_5064, ← convex_measure_eq_zero_lem_266, convex_measure_eq_lem_500 V z] at hd
  push_cast at hd
  rw [← Real.sqrt_sq dist_nonneg, hd, ← h_exp_le_hyp_62]
  ring_nf

theorem witt_subspace_le_lem_46 (z V : X) (c : ℝ≥0) :
    dist (c • z ⊞₂ V) ((c + 2) • z) ≤ dist V ((2 : ℝ≥0) • z) := by
  rw [← convex_measure_mem_lem_142 c 2 z]
  simpa using convex_measure_eq_lem_7224 (c • z) V (c • z) ((2 : ℝ≥0) • z)

theorem witt_subspace_le_lem_170 {h z V : X} {c : ℝ≥0} {κ : ℝ}
    (h_step_hyp_52662 : (c + 2) * norm_integral_eq_of_measurable_lem z ^ 2 - κ ≤ tensorLiouvilleDef_126 h z) (h_le_hyp_3440 : dist h V ≤ c * norm_integral_eq_of_measurable_lem z)
    (hzV : tensorLiouvilleDef_126 z V = 2 * norm_integral_eq_of_measurable_lem z ^ 2 - κ) (h_exp_le_hyp_62 : tensorLiouvilleDef_126 V V + 4 * norm_integral_eq_of_measurable_lem z ^ 2 - 4 * tensorLiouvilleDef_126 z V = 2 * κ) :
    dist h ((c + 2) • z) ≤ √(2 * κ) :=
  calc dist h ((c + 2) • z) ≤ dist h (c • z ⊞₂ V) + dist (c • z ⊞₂ V) ((c + 2) • z) :=
        dist_triangle _ _ _
    _ ≤ 0 + dist V ((2 : ℝ≥0) • z) :=
        add_le_add (witt_subspace_le_lem_302 h_step_hyp_52662 h_le_hyp_3440 hzV) (witt_subspace_le_lem_46 z V c)
    _ = √(2 * κ) := by rw [zero_add, witt_subspace_eq_lem_3156 h_exp_le_hyp_62]

omit [CoreArithmeticNs176 X] in
theorem witt_subspace_eq_lem_1684 {c : ℝ≥0} (hc : c ≤ 1) (x : X) :
    dist (c • x) x = (1 - c) * norm_integral_eq_of_measurable_lem x := by
  have h := CoreArithmeticNs3666.abs_eq_fld c 1 x
  rw [one_smul] at h
  rw [h, CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem, NNReal.coe_one, abs_of_nonpos (by simpa using hc)]
  ring

end Cone

section Strong
variable {p : ℕ} [Fact p.Prime] (W : MatrixLinearNs370.primeZmodDef_40 p)

theorem witt_subspace_eq_of_inj_zmod_lem {k : ℕ} {N : Fin (k + 2) → OnePoint (AlgebraicClosure (ZMod p))}
    (hN : Function.Injective N) (a b : W.M.F) (s : OnePoint (AlgebraicClosure (ZMod p))) :
    primeDef_4 p N (Fin.cons a (Fin.cons b 0) : Fin (k + 2) → W.M.F) s = a ⊞₂ b := by
  classical
  have matrix_linear_le_lem_662 : N 0 ≠ N 1 := hN.ne (by simp)
  unfold primeDef_4
  refine (MatrixLinearNs370.convex_measure_eq_lem_1262 p _ s (N := {N 0, N 1}) ?_ ?_).trans ?_
  · intro v core_arithmetic_eq_lem_15176
    simp only [Finset.mem_insert, Finset.mem_singleton] at core_arithmetic_eq_lem_15176
    rcases core_arithmetic_eq_lem_15176 with rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · intro v core_arithmetic_eq_lem_15176 hv'
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 core_arithmetic_eq_lem_15176
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv'
    rw [hN.extend_apply]
    refine Fin.cases (fun h => absurd rfl h.1) (fun i h => ?_) v hv'
    exact Fin.cases (fun h' => absurd rfl h'.2) (fun j _ => rfl) i h
  · refine (MatrixLinearNs370.inj_eq_lem_210 p _ s matrix_linear_le_lem_662).trans ?_
    rw [hN.extend_apply, hN.extend_apply]
    rfl

theorem sum_le_of_inj_zmod_lem {k : ℕ} {N : Fin k → OnePoint (AlgebraicClosure (ZMod p))}
    (hN : Function.Injective N) (z z' : Fin k → W.M.F) (s : OnePoint (AlgebraicClosure (ZMod p))) :
    dist (primeDef_4 p N z s) (primeDef_4 p N z' s) ≤ ∑ v, dist (z v) (z' v) := by
  classical
  unfold primeDef_4
  refine (MatrixLinearNs370.sum_eq_zero_lem_60 p _ _ _ s).trans_eq ?_
  rw [Finset.sum_image hN.injOn]
  simp only [hN.extend_apply]

theorem witt_subspace_prop_of_inj_sum_lem (k : ℕ) (N : Fin (k + 2) → ℤ) (u : Fin (k + 2) → W.M.F) (s : WittSubspaceNs46 p)
    (hN : Function.Injective (fun v => (N v : ZMod p))) :
    dist (primeDef_4 p (fun v => zmodZmodDef_250 (N v : ZMod p)) u (coeffDef_52 s)) (u 0 ⊞₂ u 1) ≤
      ∑ v : Fin k, norm_integral_eq_of_measurable_lem (u v.succ.succ) := by
  have hK : Function.Injective (fun v => zmodZmodDef_250 (N v : ZMod p)) := fun v v' h =>
    hN ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (OnePoint.coe_injective h))
  set u' : Fin (k + 2) → W.M.F := Fin.cons (u 0) (Fin.cons (u 1) 0)
  have h_step_hyp_18170 := witt_subspace_eq_of_inj_zmod_lem W hK (u 0) (u 1) (coeffDef_52 s)
  calc dist (primeDef_4 p (fun v => zmodZmodDef_250 (N v : ZMod p)) u (coeffDef_52 s)) (u 0 ⊞₂ u 1)
      = dist (primeDef_4 p (fun v => zmodZmodDef_250 (N v : ZMod p)) u (coeffDef_52 s))
          (primeDef_4 p (fun v => zmodZmodDef_250 (N v : ZMod p)) u' (coeffDef_52 s)) := by rw [h_step_hyp_18170]
    _ ≤ ∑ v, dist (u v) (u' v) := sum_le_of_inj_zmod_lem W hK u u' _
    _ = ∑ v : Fin k, CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem (u v.succ.succ) := by
      simp [Fin.sum_univ_succ, u', CoreArithmeticNs3666.norm_integral_eq_of_measurable_lem]

end Strong

section ConvexMeasureNs1754
variable {R 𝒜 σ B : Type} [CommRing R] [Fintype B] [DecidableEq σ]

theorem witt_subspace_eq_of_inj_lem_10 {top : B → σ} (ht : Function.Injective top) (bot : B → σ)
    (c : B → R) (w : σ → 𝒜 → R) (β : B) (l : 𝒜) :
    coreArithmeticDef_198 top bot c w (top β) l = w (top β) l + c β * w (bot β) l := by
  simp only [coreArithmeticDef_198]
  rw [Finset.sum_eq_single β (fun β' _ h => by simp [ht.ne h]) (by simp)]
  simp

theorem witt_subspace_eq_lem_428 {top : B → σ} (bot : B → σ) (c : B → R) (w : σ → 𝒜 → R)
    {α : σ} (h : ∀ β, top β ≠ α) (l : 𝒜) : coreArithmeticDef_198 top bot c w α l = w α l := by
  simp [coreArithmeticDef_198, h]

omit [CommRing R] [Fintype B] [DecidableEq σ] in
theorem witt_subspace_eq_lem_2430 {top bot : B → σ} {f g : σ → 𝒜 → R} (htop : ∀ β, f (top β) = g (top β))
    (hbot : ∀ β, f (bot β) = g (bot β))
    (h_step_hyp_4914 : ∀ α, (∀ β, top β ≠ α) → (∀ β, bot β ≠ α) → f α = g α) : f = g := by
  funext α
  by_cases h : ∃ β, top β = α
  · obtain ⟨β, rfl⟩ := h
    exact htop β
  by_cases h' : ∃ β, bot β = α
  · obtain ⟨β, rfl⟩ := h'
    exact hbot β
  simp only [not_exists] at h h'
  exact h_step_hyp_4914 α h h'

omit [Fintype B] [DecidableEq σ] in
def injDef_86 (bot : B → σ) (d : R) : σ → R := Function.extend bot (fun _ => d) 1

omit [Fintype B] [DecidableEq σ] in
theorem witt_subspace_eq_of_inj_lem_4 {bot : B → σ} (hb : Function.Injective bot) (d : R) (β : B) :
    injDef_86 bot d (bot β) = d :=
  hb.extend_apply _ _ β

omit [Fintype B] [DecidableEq σ] in
theorem witt_subspace_eq_lem_854 {bot : B → σ} (d : R) {α : σ} (h : ∀ β, bot β ≠ α) :
    injDef_86 bot d α = 1 :=
  Function.extend_apply' _ _ _ fun ⟨β, e⟩ => h β e

def IsWittSubspaceNePred2 (top bot : B → σ) (x y : R) (w : σ → 𝒜 → R) : σ → 𝒜 → R :=
  coreArithmeticDef_198 bot top (fun _ => 1) (coreArithmeticDef_556 (injDef_86 bot (y - x)) (coreArithmeticDef_198 top bot (fun _ => x) w))

theorem witt_subspace_eq_lem_406 {top bot : B → σ} (x y : R) (w : σ → 𝒜 → R) {α : σ}
    (h : ∀ β, top β ≠ α) (h' : ∀ β, bot β ≠ α) (l : 𝒜) : IsWittSubspaceNePred2 top bot x y w α l = w α l := by
  rw [IsWittSubspaceNePred2, witt_subspace_eq_lem_428 _ _ _ h', coreArithmeticDef_556, witt_subspace_eq_lem_854 _ h',
    one_mul, witt_subspace_eq_lem_428 _ _ _ h]

variable {top bot : B → σ} (ht : Function.Injective top) (hb : Function.Injective bot)
  (lin_indep_submodule_disjoint_exists_lem : ∀ β β', top β ≠ bot β')
include ht lin_indep_submodule_disjoint_exists_lem

theorem witt_subspace_eq_lem_1526 (x y : R) (w : σ → 𝒜 → R) (β : B) (l : 𝒜) :
    IsWittSubspaceNePred2 top bot x y w (top β) l = w (top β) l + x * w (bot β) l := by
  rw [IsWittSubspaceNePred2, witt_subspace_eq_lem_428 _ _ _ (fun β' => (lin_indep_submodule_disjoint_exists_lem β β').symm), coreArithmeticDef_556,
    witt_subspace_eq_lem_854 _ (fun β' => (lin_indep_submodule_disjoint_exists_lem β β').symm), one_mul, witt_subspace_eq_of_inj_lem_10 ht]

include hb in
theorem witt_subspace_eq_lem_1878 (x y : R) (w : σ → 𝒜 → R) (β : B) (l : 𝒜) :
    IsWittSubspaceNePred2 top bot x y w (bot β) l = w (top β) l + y * w (bot β) l := by
  rw [IsWittSubspaceNePred2, witt_subspace_eq_of_inj_lem_10 hb, coreArithmeticDef_556, coreArithmeticDef_556, witt_subspace_eq_of_inj_lem_4 hb,
    witt_subspace_eq_lem_854 _ (fun β' => (lin_indep_submodule_disjoint_exists_lem β β').symm), witt_subspace_eq_of_inj_lem_10 ht,
    witt_subspace_eq_lem_428 _ _ _ (fun β' => lin_indep_submodule_disjoint_exists_lem β' β)]
  ring

end ConvexMeasureNs1754

section Swap
variable {σ B : Type} {top bot : B → σ}

def injDef_88 (top bot : B → σ) : σ → σ := Function.extend top bot (Function.extend bot top id)

theorem witt_subspace_eq_of_inj_lem_2 (ht : Function.Injective top) (β : B) :
    injDef_88 top bot (top β) = bot β :=
  ht.extend_apply _ _ β

theorem witt_subspace_eq_of_inj_lem_18 (hb : Function.Injective bot) (lin_indep_submodule_disjoint_exists_lem : ∀ β β', top β ≠ bot β')
    (β : B) : injDef_88 top bot (bot β) = top β := by
  rw [injDef_88, Function.extend_apply' _ _ _ fun ⟨β', e⟩ => lin_indep_submodule_disjoint_exists_lem β' β e, hb.extend_apply]

theorem witt_subspace_eq_lem_3230 {α : σ} (h : ∀ β, top β ≠ α) (h' : ∀ β, bot β ≠ α) :
    injDef_88 top bot α = α := by
  rw [injDef_88, Function.extend_apply' _ _ _ fun ⟨β, e⟩ => h β e,
    Function.extend_apply' _ _ _ fun ⟨β, e⟩ => h' β e, id]

theorem witt_subspace_prop_of_inj_lem_8 (ht : Function.Injective top) (hb : Function.Injective bot)
    (lin_indep_submodule_disjoint_exists_lem : ∀ β β', top β ≠ bot β') : Function.Involutive (injDef_88 top bot) := by
  intro α
  by_cases h : ∃ β, top β = α
  · obtain ⟨β, rfl⟩ := h
    rw [witt_subspace_eq_of_inj_lem_2 ht, witt_subspace_eq_of_inj_lem_18 hb lin_indep_submodule_disjoint_exists_lem]
  by_cases h' : ∃ β, bot β = α
  · obtain ⟨β, rfl⟩ := h'
    rw [witt_subspace_eq_of_inj_lem_18 hb lin_indep_submodule_disjoint_exists_lem, witt_subspace_eq_of_inj_lem_2 ht]
  simp only [not_exists] at h h'
  rw [witt_subspace_eq_lem_3230 h h', witt_subspace_eq_lem_3230 h h']

theorem witt_subspace_eq_of_inj_lem_6 {R 𝒜 : Type} [CommRing R] [Fintype B] [DecidableEq σ]
    (ht : Function.Injective top) (hb : Function.Injective bot) (lin_indep_submodule_disjoint_exists_lem : ∀ β β', top β ≠ bot β')
    (x y : R) (w : σ → 𝒜 → R) :
    IsWittSubspaceNePred2 top bot x y w ∘ injDef_88 top bot = IsWittSubspaceNePred2 top bot y x w := by
  refine witt_subspace_eq_lem_2430 (top := top) (bot := bot) (fun β => ?_) (fun β => ?_) (fun α h h' => ?_)
  · funext l
    simp only [Function.comp_apply, witt_subspace_eq_of_inj_lem_2 ht, witt_subspace_eq_lem_1878 ht hb lin_indep_submodule_disjoint_exists_lem,
      witt_subspace_eq_lem_1526 ht lin_indep_submodule_disjoint_exists_lem]
  · funext l
    simp only [Function.comp_apply, witt_subspace_eq_of_inj_lem_18 hb lin_indep_submodule_disjoint_exists_lem, witt_subspace_eq_lem_1878 ht hb lin_indep_submodule_disjoint_exists_lem,
      witt_subspace_eq_lem_1526 ht lin_indep_submodule_disjoint_exists_lem]
  · funext l
    simp only [Function.comp_apply, witt_subspace_eq_lem_3230 h h', witt_subspace_eq_lem_406 _ _ _ h h']

end Swap

section Frames
variable {A : ConvexMeasureReductionNs} {𝒜 σ : Type} (P : A.CoreArithmeticInjNs2)

theorem witt_subspace_prop_lem_962 {w : σ → 𝒜 → A.CoreArithmeticNs16} {u : σ → A.CoreArithmeticNs16} (hw : ConvexMeasureNs2250 P w)
    (hu : ∀ α, IsUnit (P.2 (u α))) : ConvexMeasureNs2250 P (coreArithmeticDef_556 u w) := by
  have hu0 : ∀ α, IsUnit ((P.2 (u α)).coeff 0) := fun α => by
    simpa using (hu α).map (WittVector.constantCoeff (p := P.1) (R := MatrixLinearNs370.AlgClosureLoc6 P.1))
  unfold ConvexMeasureNs2250 IsFrame at hw ⊢
  convert hw.units_smul (fun α => (hu0 α).unit) using 1
  funext α l
  simp [coreArithmeticDef_556, WittVector.mul_coeff_zero, Units.smul_def]

theorem witt_subspace_prop_of_inj_lem_6 {B : Type} {bot : B → σ} (hb : Function.Injective bot) {d : A.CoreArithmeticNs16}
    (hd : IsUnit (P.2 d)) (α : σ) : IsUnit (P.2 (injDef_86 bot d α)) := by
  by_cases h : ∃ β, bot β = α
  · obtain ⟨β, rfl⟩ := h
    rwa [witt_subspace_eq_of_inj_lem_4 hb]
  · rw [witt_subspace_eq_lem_854 _ (fun β e => h ⟨β, e⟩), map_one]
    exact isUnit_one

theorem matrix_eq_of_inj_lem_12 {B : Type} [Fintype B] [DecidableEq σ] {top bot : B → σ}
    (hb : Function.Injective bot) (lin_indep_submodule_disjoint_exists_lem : ∀ β β', top β ≠ bot β') (w : σ → 𝒜 → A.CoreArithmeticNs16) (Q c : A.CoreArithmeticNs16)
    (t : WittSubspaceNs46 P.1) (h : P.2 Q * t = P.2 c) :
    matrixMatrixDef_234 top bot t (Matrix.of fun α l => P.2 (coreArithmeticDef_556 (injDef_86 bot Q) w α l)) =
      Matrix.of fun α l =>
        P.2 (coreArithmeticDef_556 (injDef_86 bot Q) (coreArithmeticDef_198 top bot (fun _ => c) w) α l) := by
  funext α l
  simp only [matrixMatrixDef_234, coreArithmeticDef_198, coreArithmeticDef_556, Matrix.of_apply, map_mul, map_add, map_sum, mul_add,
    Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun β _ => ?_
  by_cases e : top β = α
  · subst e
    simp only [↓reduceIte, witt_subspace_eq_of_inj_lem_4 hb, witt_subspace_eq_lem_854 _ (fun β' => (lin_indep_submodule_disjoint_exists_lem β β').symm),
      map_one, one_mul, map_mul, ← h]
    ring
  · simp [e]

variable {n : ℕ} (S : CoreArithmeticNs106 A n) [Fintype 𝒜] [DecidableEq 𝒜] [Fintype σ]

theorem witt_subspace_eq_lem_900 {P : A.CoreArithmeticInjNs2} (hP : P ∈ S.W) {E : ConvexMeasureNs1482 A n P 𝒜}
    (deriv_norm_eventually_lem : MatrixLinearNs1134 fun ω α => E α ω) {w : σ → 𝒜 → A.CoreArithmeticNs16} {u : σ → A.CoreArithmeticNs16} (hw : ConvexMeasureNs2250 P w)
    (hu : ∀ α, IsUnit (P.2 (u α))) (a : σ × Fin n → ℝ≥0) :
    S.IsConvexMeasureExistsPred2 (coreArithmeticDef_556 u w) a P E = S.IsConvexMeasureExistsPred2 w a P E := by
  have e := (S.cont P hP).IsAbsExistsPred204.unit E (Matrix.of fun α l => P.2 (w α l)) a (fun α => P.2 (u α)) deriv_norm_eventually_lem
    hw hu
  simp only [CoreArithmeticNs106.IsConvexMeasureExistsPred2, coreArithmeticDef_556, map_mul]
  exact e

end Frames
theorem witt_subspace_prop_of_prime_zmod_lem {p : ℕ} [Fact p.Prime] {a b : ℤ} (h : (a : ZMod p) ≠ (b : ZMod p)) :
    IsUnit ((a : WittSubspaceNs46 p) - (b : WittSubspaceNs46 p)) := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  rw [← WittVector.constantCoeff_apply, map_sub, map_intCast, map_intCast]
  intro e
  apply h
  have e' : algebraMap (ZMod p) (MatrixLinearNs370.AlgClosureLoc6 p) (a : ZMod p) =
      algebraMap (ZMod p) (MatrixLinearNs370.AlgClosureLoc6 p) (b : ZMod p) := by
    simpa [sub_eq_zero] using e
  exact (algebraMap (ZMod p) (MatrixLinearNs370.AlgClosureLoc6 p)).injective e'

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2.WittSubspaceConeNs
