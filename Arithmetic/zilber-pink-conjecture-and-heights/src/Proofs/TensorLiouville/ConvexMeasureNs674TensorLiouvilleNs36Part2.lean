module

public import Proofs.TensorLiouville.LiouvilleMeasureExtractiTensorLiouville106Part2
import Proofs.CoreArithmetic.CoreArithmeticNs3410ConvexMeasure1378Part2
import Proofs.CombinatoricsGraph.LiouvilleMeasureExtractiCombinatoricsGraph734

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.ConvexMeasureNs674
open CoreArithmeticNs3410

variable {ι ρ κ ρ' κ' : Type} {U : Ultrafilter ι} {I : ι → Finset matrixDef_658} {E : ι → Finset ℝ}

variable (U I E) in
structure TensorLiouvilleNs36 : Prop where
  names : ∀ I₀, ∀ᶠ a in (U : Filter ι), I₀ ⊆ I a
  levels : ∀ E₀ : Finset ℝ, (∀ e ∈ E₀, 0 < e) → ∀ᶠ a in (U : Filter ι), E₀ ⊆ E a
  pos : ∀ a, ∀ e ∈ E a, 0 < e

namespace TensorLiouvilleNs36
variable (ex : TensorLiouvilleNs36 U I E)
include ex

theorem coreArithmeticDef_2316 {x : ConvexMeasureNs406 matrixDef_658} (hx : x.Chain2) : ∀ᶠ a in (U : Filter ι), Local2 (I a) (E a) x := by
  obtain ⟨I₀, hI⟩ := hx.1
  obtain ⟨E₀, hE⟩ := combinatorics_graph_exists_lem_278 hx.1
  filter_upwards [ex.names I₀, ex.levels E₀ hE.1] with a h₁ h₂
  exact ⟨hx, CombinatoricsGraphNs422.combinatorics_graph_prop_lem_668 hI h₁, hE.mono h₂ (ex.pos a)⟩

theorem valid [DecidableEq ρ] [Finite κ] {s : WittSubspaceNs1120 matrixDef_658 ρ κ} (hs : s.CoreArithmeticModelNs ConvexMeasureNs406.Chain2) :
    ∀ᶠ a in (U : Filter ι), s.CoreArithmeticModelNs (Local2 (I a) (E a)) := by
  filter_upwards [eventually_all.2 fun i => ex.coreArithmeticDef_2316 (hs.1 i)] with a ha using ⟨ha, hs.2⟩

theorem rename {g : Equiv.Perm (ConvexMeasureStruct2 matrixDef_658)} (hg : ConvexMeasureNs1526 g) :
    ∀ᶠ a in (U : Filter ι), Renaming g (I a) := by
  obtain ⟨I₀, hI⟩ := hg
  filter_upwards [ex.names I₀] with a ha using CombinatoricsGraphNs422.combinatorics_graph_iff_lem_450 hI ha

end TensorLiouvilleNs36

def MatrixLinearNs1402 (I : Finset matrixDef_658) (E : Finset ℝ) (f J : MatrixStruct66 matrixDef_658) (ℓ : ℕ) : Prop :=
  TensorLiouvilleStruct6 I E f J ℓ ∧ IsTensorLiouvilleEqPred54 I E f ∧ SumStruct120 I E f

variable [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ']
  {J : MatrixStruct66 matrixDef_658} {ℓ : ℕ}

namespace MatrixLinearNs1402
variable {I : Finset matrixDef_658} {E : Finset ℝ} {f : MatrixStruct66 matrixDef_658} (h : MatrixLinearNs1402 I E f J ℓ) {s : WittSubspaceNs1120 matrixDef_658 ρ κ}
  (hs : s.CoreArithmeticModelNs (Local2 I E))
include h hs

theorem log_card_sum_le_lem_2 {c : ρ → κ} (hc : ∀ j j', s.v j' (c j) = if j' = j then 1 else 0) :
    ∑ j, s.β (c j) ≤ f s := by
  have hd : ∀ j, Local2 I E (s.x (c j)) := fun j => hs.1 (c j)
  rw [← h.2.2 (fun j => s.x (c j)) (fun j => s.β (c j)) hd]
  refine CoreArithmeticNs3258.le h.1.mono (core_arithmetic_eq_lem_3492 hd _) hs (e := Equiv.refl ρ) ⟨fun j i => ?_, fun _ => rfl,
    fun _ => rfl⟩
  simp [WittSubspaceNs1120.prod_eq_lem_8, Matrix.one_apply, hc]

theorem witt_subspace_prop_lem_2 {t : WittSubspaceNs1120 matrixDef_658 ρ' κ'} (ht : t.CoreArithmeticModelNs (Local2 I E)) {c : ℝ}
    (e : f (t.core_arithmetic_prop_lem_8 s) = f (s.core_arithmetic_prop_lem_8 s) + c) : f t = f s + c := by
  have h₁ := h.2.1 t s ht hs
  have h₂ := h.2.1 s s hs hs
  linarith

end MatrixLinearNs1402

def IsTendstoEventuallyPred (U : Ultrafilter ι) (f : ι → MatrixStruct66 matrixDef_658) : MatrixStruct66 matrixDef_658 := fun s => tendstoDef_26 U fun a => f a s

variable {f : ι → MatrixStruct66 matrixDef_658} (h : ∀ᶠ a in (U : Filter ι), MatrixLinearNs1402 (I a) (E a) (f a) J ℓ)
include h

theorem tendsto_eq_lem_356 {s : WittSubspaceNs1120 matrixDef_658 ρ κ}
    (hs : ∀ᶠ a in (U : Filter ι), s.CoreArithmeticModelNs (Local2 (I a) (E a))) :
    Tendsto (fun a => f a s) U (𝓝 (IsTendstoEventuallyPred U f s)) := by
  obtain ⟨a₀, h₀⟩ := hs.exists
  choose c hc using h₀.2
  refine tendsto_eq_lem_214 U (C := max |∑ j, s.β (c j)| |J s|) ?_
  filter_upwards [h, hs] with a ha hsa
  exact abs_le_max_abs_abs (ha.log_card_sum_le_lem_2 hsa hc) (ha.1.le s hsa)

omit [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] in
theorem tensor_liouville_eq_lem_404 {s : WittSubspaceNs1120 matrixDef_658 ρ κ} {t : WittSubspaceNs1120 matrixDef_658 ρ' κ'}
    (hs : ∀ᶠ a in (U : Filter ι), s.CoreArithmeticModelNs (Local2 (I a) (E a)))
    {c : ℝ} (e : ∀ᶠ a in (U : Filter ι), f a t = f a s + c) : IsTendstoEventuallyPred U f t = IsTendstoEventuallyPred U f s + c :=
  tensor_liouville_eq_lem_350 (((tendsto_eq_lem_356 h hs).add_const c).congr' (e.mono fun _ => Eq.symm))

theorem tensor_liouville_le_lem_22 {s : WittSubspaceNs1120 matrixDef_658 ρ κ} {t : WittSubspaceNs1120 matrixDef_658 ρ' κ'}
    (hs : ∀ᶠ a in (U : Filter ι), s.CoreArithmeticModelNs (Local2 (I a) (E a)))
    (ht : ∀ᶠ a in (U : Filter ι), t.CoreArithmeticModelNs (Local2 (I a) (E a)))
    (e : ∀ᶠ a in (U : Filter ι), f a s ≤ f a t) : IsTendstoEventuallyPred U f s ≤ IsTendstoEventuallyPred U f t :=
  le_of_tendsto_of_tendsto (tendsto_eq_lem_356 h hs) (tendsto_eq_lem_356 h ht) e

variable (ex : TensorLiouvilleNs36 U I E)
include ex

theorem tensor_liouville_prop_lem_176 : CoreArithmeticNs134 ConvexMeasureNs406.Chain2 (IsTendstoEventuallyPred U f) where
  add s s' hs hs' := by
    have v := ex.valid hs
    have v' := ex.valid hs'
    refine tensor_liouville_eq_lem_350 (((tendsto_eq_lem_356 h v).add (tendsto_eq_lem_356 h v')).congr' ?_)
    filter_upwards [h, v, v'] with a ha h₁ h₂ using (ha.2.1 s s' h₁ h₂).symm
  diag x β hx := by
    refine tensor_liouville_eq_lem_350 (tendsto_const_nhds.congr' ?_)
    filter_upwards [h, eventually_all.2 fun j => ex.coreArithmeticDef_2316 (hx j)] with a ha hl
    exact (ha.2.2 x β hl).symm
  mono s s' p p' q hs hs' hp hp' core_arithmetic_eq_lem_15176 hq := by
    refine tensor_liouville_le_lem_22 h (ex.valid hs') (ex.valid hs) ?_
    filter_upwards [h, ex.valid hs, ex.valid hs'] with a ha h₁ h₂
    exact ha.1.mono s s' p p' q h₁ h₂ hp hp' core_arithmetic_eq_lem_15176 hq
  det_eq_lem_342 s u s' hs hs' hb := by
    refine tensor_liouville_le_lem_22 h (ex.valid (convex_measure_prop_lem_1378 hs hs')) (ex.valid hb) ?_
    filter_upwards [h, ex.valid hs, ex.valid hs', ex.valid hb] with a ha h₁ h₂ h₃
    exact ha.1.det_eq_lem_342 s u s' h₁ h₂ h₃
  move s g hs hg := by
    refine (tensor_liouville_eq_lem_404 h (ex.valid hs) (c := 0) ?_).trans (add_zero _)
    filter_upwards [h, ex.valid hs, ex.rename hg] with a ha h₁ hr
    refine ha.witt_subspace_prop_lem_2 h₁ (t := s.convexMeasureDef_724 (ConvexMeasureNs406.move g)) ⟨fun i => combinatorics_graph_prop_lem_734 (h₁.1 i) hr, h₁.2⟩ ?_
    rw [add_zero]
    exact ha.1.move s s g h₁ h₁ hr
  context s I₁ I₂ x' hs hI hx' h_mem_hyp_3220 hd := by
    refine (tensor_liouville_eq_lem_404 h (ex.valid hs) (c := 0) ?_).trans (add_zero _)
    filter_upwards [h, ex.valid hs, ex.coreArithmeticDef_2316 hx', ex.names I₁, ex.names I₂] with a ha h₁ hl e₁ e₂
    refine ha.witt_subspace_prop_lem_2 h₁ (t := s.convexMeasureDef_724 fun x => x.add x')
      ⟨fun i => combinatorics_graph_le_lem_1734 (h₁.1 i) hl, h₁.2⟩ ?_
    rw [add_zero]
    exact ha.1.context s s I₁ I₂ x' h₁ h₁ hI hl h_mem_hyp_3220 hd e₁ e₂
  raise s c hs := by
    refine tensor_liouville_eq_lem_404 h (ex.valid hs) ?_
    filter_upwards [h, ex.valid hs] with a ha h₁
    exact ha.witt_subspace_prop_lem_2 h₁ (t := s.convexMeasureDef_232 fun i => s.β i + c) h₁ (ha.1.raise s s c h₁ h₁)

omit h in
theorem tensor_liouville_eq_of_prime_lem_2 {P : ι → Finset ℕ}
    (IsDisjointAbsPrimeEventuallyPred : ∀ ℓ : ℕ, ℓ.Prime → ∀ᶠ a in (U : Filter ι), ℓ ∈ P a)
    {Δ : ι → ℕ → MatrixStruct66 matrixDef_658} (log_exp_le_of_norm_lem_12 : ∀ a, ∀ ℓ ∈ P a, MatrixLinearNs1402 (I a) (E a) (Δ a ℓ) J ℓ)
    (star : ∀ a, LogSumStruct8 (I a) (E a) J (P a) (Δ a)) :
    PolynomialRingsNs2322 ConvexMeasureNs406.Chain2 J fun ℓ => IsTendstoEventuallyPred U fun a => Δ a ℓ := by
  have hst (ℓ : ℕ) (hℓ : ℓ.Prime) : ∀ᶠ a in (U : Filter ι), MatrixLinearNs1402 (I a) (E a) (Δ a ℓ) J ℓ :=
    (IsDisjointAbsPrimeEventuallyPred ℓ hℓ).mono fun a ha => log_exp_le_of_norm_lem_12 a ℓ ha
  refine ⟨fun ℓ hℓ => tensor_liouville_prop_lem_176 (hst ℓ hℓ) ex, fun ℓ hℓ => ?_, fun ℓ hℓ => ?_, ?_⟩
  · intro _ _ _ _ _ _ s i hs hs'
    refine (tensor_liouville_eq_lem_404 (hst ℓ hℓ) (ex.valid hs) (c := 0) ?_).trans (add_zero _)
    filter_upwards [hst ℓ hℓ, ex.valid hs, ex.valid hs'] with a ha h₁ h₂
    rw [add_zero]
    exact ha.1.prime s i h₁ h₂
  · intro _ _ _ _ _ s hs
    refine le_of_tendsto (tendsto_eq_lem_356 (hst ℓ hℓ) (ex.valid hs)) ?_
    filter_upwards [hst ℓ hℓ, ex.valid hs] with a ha h₁ using ha.1.le s h₁
  · intro _ _ _ _ _ s hs P₀ hP₀ ε hε
    beta_reduce
    have T := tendsto_finsetSum P₀ fun ℓ hℓ =>
      ((tendsto_eq_lem_356 (hst ℓ (hP₀ ℓ hℓ)) (ex.valid hs)).const_sub (J s)).const_mul (Real.log ℓ)
    obtain ⟨a, hlt, hsub, h₁⟩ := ((T.eventually (lt_mem_nhds (sub_lt_self _ (half_pos hε)))).and
      (((eventually_all_finset P₀).2 fun ℓ hℓ => IsDisjointAbsPrimeEventuallyPred ℓ (hP₀ ℓ hℓ)).and (ex.valid hs))).exists
    obtain ⟨sh, w, h_coeff_eq_hyp_48, hw, hle⟩ := star a s h₁ (ε / 2) (half_pos hε)
    refine ⟨sh, w, h_coeff_eq_hyp_48, hw, ?_⟩
    have := sum_le_sum_of_subset_of_nonneg hsub fun ℓ hℓ _ =>
      mul_nonneg (Real.log_natCast_nonneg ℓ) (sub_nonneg.2 ((log_exp_le_of_norm_lem_12 a ℓ hℓ).1.le s h₁))
    linarith

end PlacedTensorLiouville.LiouvilleMeasureExtraction.ConvexMeasureNs674
