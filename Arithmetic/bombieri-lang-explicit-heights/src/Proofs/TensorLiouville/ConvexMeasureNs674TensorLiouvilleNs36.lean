module

public import Proofs.TensorLiouville.LiouvilleMeasureExtractiTensorLiouville106
import Proofs.CoreArithmetic.CoreArithmeticNs3410ConvexMeasure1378
import Proofs.CombinatoricsGraph.LiouvilleMeasureExtractiCombinatoricsGraph1578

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
    ∀ᶠ a in (U : Filter ι), s.CoreArithmeticModelNs (Local2 (I a) (E a)) :=
  (eventually_all.2 fun i => ex.coreArithmeticDef_2316 (hs.1 i)).mono fun _ h => ⟨h, hs.2⟩

theorem rename {g : Equiv.Perm (ConvexMeasureStruct2 matrixDef_658)} (hg : ConvexMeasureNs1526 g) : ∀ᶠ a in (U : Filter ι), Renaming g (I a) :=
  hg.elim fun I₀ h => (ex.names I₀).mono fun _ => CombinatoricsGraphNs422.combinatorics_graph_iff_lem_450 h

end TensorLiouvilleNs36

def MatrixLinearNs1402 (I : Finset matrixDef_658) (E : Finset ℝ) (f J : MatrixStruct66 matrixDef_658) (ℓ : ℕ) : Prop :=
  TensorLiouvilleStruct6 I E f J ℓ ∧ IsTensorLiouvilleEqPred54 I E f ∧ SumStruct120 I E f

variable [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] {J : MatrixStruct66 matrixDef_658} {ℓ : ℕ}

namespace MatrixLinearNs1402
variable {I : Finset matrixDef_658} {E : Finset ℝ} {f : MatrixStruct66 matrixDef_658} (h : MatrixLinearNs1402 I E f J ℓ) {s : WittSubspaceNs1120 matrixDef_658 ρ κ}
  (hs : s.CoreArithmeticModelNs (Local2 I E))
include h hs

theorem log_card_sum_le_lem_2 {c : ρ → κ} (hc : ∀ j j', s.v j' (c j) = if j' = j then 1 else 0) : ∑ j, s.β (c j) ≤ f s := by
  have mvpolyPolyDerivDef_50 : CoreArithmeticNs3258 (WittSubspaceNs1120.prod_eq_lem_8 (fun j => s.x (c j)) fun j => s.β (c j)) s (Equiv.refl ρ) c :=
    ⟨fun j i => (Matrix.one_apply (α := ℤ)).trans (hc i j).symm, fun _ => rfl, fun _ => rfl⟩
  exact (h.2.2 _ _ fun j => hs.1 (c j)).ge.trans (mvpolyPolyDerivDef_50.le h.1.mono (core_arithmetic_eq_lem_3492 (fun _ => hs.1 _) _) hs)

theorem witt_subspace_prop_lem_2 {t : WittSubspaceNs1120 matrixDef_658 ρ' κ'} (ht : t.CoreArithmeticModelNs (Local2 I E)) {c : ℝ} (e : f (t.core_arithmetic_prop_lem_8 s) = f (s.core_arithmetic_prop_lem_8 s) + c) :
    f t = f s + c := by
  have e₁ : f (t.core_arithmetic_prop_lem_8 s) = f t + f s := h.2.1 t s ht hs
  have e₂ : f (s.core_arithmetic_prop_lem_8 s) = f s + f s := h.2.1 s s hs hs
  linarith

end MatrixLinearNs1402

def IsTendstoEventuallyPred (U : Ultrafilter ι) (f : ι → MatrixStruct66 matrixDef_658) : MatrixStruct66 matrixDef_658 := fun s => tendstoDef_26 U fun a => f a s

variable {f : ι → MatrixStruct66 matrixDef_658} (h : ∀ᶠ a in (U : Filter ι), MatrixLinearNs1402 (I a) (E a) (f a) J ℓ)
include h

theorem tendsto_eq_lem_356 {s : WittSubspaceNs1120 matrixDef_658 ρ κ} (hs : ∀ᶠ a in (U : Filter ι), s.CoreArithmeticModelNs (Local2 (I a) (E a))) :
    Tendsto (fun a => f a s) U (𝓝 (IsTendstoEventuallyPred U f s)) := by
  obtain ⟨_, h₀⟩ := hs.exists
  choose c hc using h₀.2
  refine tendsto_eq_lem_214 U (C := max |∑ j, s.β (c j)| |J s|) ?_
  filter_upwards [h, hs] with a ha core_arithmetic_eq_lem_15176
  exact abs_le_max_abs_abs (ha.log_card_sum_le_lem_2 core_arithmetic_eq_lem_15176 hc) (ha.1.le s core_arithmetic_eq_lem_15176)

omit [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] in
theorem tensor_liouville_eq_lem_404 {s : WittSubspaceNs1120 matrixDef_658 ρ κ} {t : WittSubspaceNs1120 matrixDef_658 ρ' κ'} (hs : ∀ᶠ a in (U : Filter ι), s.CoreArithmeticModelNs (Local2 (I a) (E a)))
    {c : ℝ} (e : ∀ᶠ a in (U : Filter ι), f a t = f a s + c) : IsTendstoEventuallyPred U f t = IsTendstoEventuallyPred U f s + c :=
  tensor_liouville_eq_lem_350 (((tendsto_eq_lem_356 h hs).add_const c).congr' (e.mono fun _ => Eq.symm))

theorem tensor_liouville_le_lem_22 {s : WittSubspaceNs1120 matrixDef_658 ρ κ} {t : WittSubspaceNs1120 matrixDef_658 ρ' κ'} (hs : ∀ᶠ a in (U : Filter ι), s.CoreArithmeticModelNs (Local2 (I a) (E a)))
    (ht : ∀ᶠ a in (U : Filter ι), t.CoreArithmeticModelNs (Local2 (I a) (E a))) (e : ∀ᶠ a in (U : Filter ι), f a s ≤ f a t) :
    IsTendstoEventuallyPred U f s ≤ IsTendstoEventuallyPred U f t :=
  le_of_tendsto_of_tendsto (tendsto_eq_lem_356 h hs) (tendsto_eq_lem_356 h ht) e

variable (ex : TensorLiouvilleNs36 U I E)
include ex

theorem tensor_liouville_prop_lem_176 : CoreArithmeticNs134 ConvexMeasureNs406.Chain2 (IsTendstoEventuallyPred U f) where
  add s s' hs hs' := by
    refine tensor_liouville_eq_lem_350 (((tendsto_eq_lem_356 h (ex.valid hs)).add (tendsto_eq_lem_356 h (ex.valid hs'))).congr' ?_)
    filter_upwards [h, ex.valid hs, ex.valid hs'] with a ha core_arithmetic_eq_lem_15176 hv'
    exact (ha.2.1 s s' core_arithmetic_eq_lem_15176 hv').symm
  diag x β hx := by
    refine tensor_liouville_eq_lem_350 (tendsto_const_nhds.congr' ?_)
    filter_upwards [h, ex.valid (core_arithmetic_eq_lem_3492 hx β)] with a ha core_arithmetic_eq_lem_15176
    exact (ha.2.2 x β core_arithmetic_eq_lem_15176.1).symm
  mono s s' p p' q hs hs' e e' core_arithmetic_eq_lem_15176 hq := by
    refine tensor_liouville_le_lem_22 h (ex.valid hs') (ex.valid hs) ?_
    filter_upwards [h, ex.valid hs, ex.valid hs'] with a ha h₁ h₂
    exact ha.1.mono s s' p p' q h₁ h₂ e e' core_arithmetic_eq_lem_15176 hq
  det_eq_lem_342 s u s' hs hs' hu := by
    refine tensor_liouville_le_lem_22 h (ex.valid (convex_measure_prop_lem_1378 hs hs')) (ex.valid hu) ?_
    filter_upwards [h, ex.valid hs, ex.valid hs', ex.valid hu] with a ha h₁ h₂ h₃
    exact ha.1.det_eq_lem_342 s u s' h₁ h₂ h₃
  move s g hs hg := by
    refine (tensor_liouville_eq_lem_404 h (ex.valid hs) ?_).trans (add_zero _)
    filter_upwards [h, ex.valid hs, ex.rename hg] with a ha core_arithmetic_eq_lem_15176 core_arithmetic_eq_lem_22754
    exact ha.witt_subspace_prop_lem_2 (t := s.convexMeasureDef_724 (ConvexMeasureNs406.move g)) core_arithmetic_eq_lem_15176 ⟨fun i => combinatorics_graph_prop_lem_734 (core_arithmetic_eq_lem_15176.1 i) core_arithmetic_eq_lem_22754, core_arithmetic_eq_lem_15176.2⟩
      ((ha.1.move s s g core_arithmetic_eq_lem_15176 core_arithmetic_eq_lem_15176 core_arithmetic_eq_lem_22754).trans (add_zero _).symm)
  context s I₁ I₂ x' hs on hx' val_fld_6358 hd := by
    refine (tensor_liouville_eq_lem_404 h (ex.valid hs) ?_).trans (add_zero _)
    filter_upwards [h, ex.valid hs, ex.coreArithmeticDef_2316 hx', ex.names I₁, ex.names I₂] with a ha core_arithmetic_eq_lem_15176 loc h₁ h₂
    exact ha.witt_subspace_prop_lem_2 (t := s.convexMeasureDef_724 fun x => x.add x') core_arithmetic_eq_lem_15176 ⟨fun i => combinatorics_graph_le_lem_1734 (core_arithmetic_eq_lem_15176.1 i) loc, core_arithmetic_eq_lem_15176.2⟩
      ((ha.1.context s s I₁ I₂ x' core_arithmetic_eq_lem_15176 core_arithmetic_eq_lem_15176 on loc val_fld_6358 hd h₁ h₂).trans (add_zero _).symm)
  raise s c hs := by
    refine tensor_liouville_eq_lem_404 h (ex.valid hs) ?_
    filter_upwards [h, ex.valid hs] with a ha core_arithmetic_eq_lem_15176
    exact ha.witt_subspace_prop_lem_2 (t := s.convexMeasureDef_232 fun i => s.β i + c) core_arithmetic_eq_lem_15176 core_arithmetic_eq_lem_15176 (ha.1.raise s s c core_arithmetic_eq_lem_15176 core_arithmetic_eq_lem_15176)

theorem tensor_liouville_eq_lem_490 [DecidableEq κ] {s : WittSubspaceNs1120 matrixDef_658 ρ κ} {i : κ} (hs : s.CoreArithmeticModelNs ConvexMeasureNs406.Chain2)
    (hi : (s.combinatorics_graph_eq_lem_4342 i ℓ 1).CoreArithmeticModelNs ConvexMeasureNs406.Chain2) : IsTendstoEventuallyPred U f (s.combinatorics_graph_eq_lem_4342 i ℓ 1) = IsTendstoEventuallyPred U f s := by
  refine (tensor_liouville_eq_lem_404 h (ex.valid hs) ?_).trans (add_zero _)
  filter_upwards [h, ex.valid hs, ex.valid hi] with a ha h₁ h₂
  exact (ha.1.prime s i h₁ h₂).trans (add_zero _).symm

theorem prime_eventually_lem_14 {s : WittSubspaceNs1120 matrixDef_658 ρ κ} (hs : s.CoreArithmeticModelNs ConvexMeasureNs406.Chain2) : IsTendstoEventuallyPred U f s ≤ J s := by
  refine le_of_tendsto (tendsto_eq_lem_356 h (ex.valid hs)) ?_
  filter_upwards [h, ex.valid hs] with a ha core_arithmetic_eq_lem_15176
  exact ha.1.le s core_arithmetic_eq_lem_15176

omit h in
theorem tensor_liouville_eq_of_prime_lem_2 {P : ι → Finset ℕ} (IsDisjointAbsPrimeEventuallyPred : ∀ ℓ : ℕ, ℓ.Prime → ∀ᶠ a in (U : Filter ι), ℓ ∈ P a)
    {Δ : ι → ℕ → MatrixStruct66 matrixDef_658} (log_exp_le_of_norm_lem_12 : ∀ a, ∀ ℓ ∈ P a, MatrixLinearNs1402 (I a) (E a) (Δ a ℓ) J ℓ)
    (star : ∀ a, LogSumStruct8 (I a) (E a) J (P a) (Δ a)) :
    PolynomialRingsNs2322 ConvexMeasureNs406.Chain2 J fun ℓ => IsTendstoEventuallyPred U fun a => Δ a ℓ :=
  have h : ∀ {ℓ : ℕ}, ℓ.Prime → ∀ᶠ a in (U : Filter ι), MatrixLinearNs1402 (I a) (E a) (Δ a ℓ) J ℓ :=
    fun hℓ => (IsDisjointAbsPrimeEventuallyPred _ hℓ).mono fun a => log_exp_le_of_norm_lem_12 a _
  { witt_subspace_eq_of_mvpoly_poly_lem_350 := fun _ hℓ => tensor_liouville_prop_lem_176 (h hℓ) ex
    prime := fun _ hℓ _ _ _ _ _ _ _ _ hs hi => tensor_liouville_eq_lem_490 (h hℓ) ex hs hi
    le := fun _ hℓ _ _ _ _ _ _ hs => prime_eventually_lem_14 (h hℓ) ex hs
    star := fun s hs P₀ hP ε hε => by
      have lim : Tendsto (fun a => ∑ ℓ ∈ P₀, Real.log ℓ * (J s - Δ a ℓ s)) U
          (𝓝 (∑ ℓ ∈ P₀, Real.log ℓ * (J s - IsTendstoEventuallyPred U (fun a => Δ a ℓ) s))) :=
        tendsto_finsetSum _ fun ℓ hℓ => ((tendsto_eq_lem_356 (h (hP ℓ hℓ)) (ex.valid hs)).const_sub _).const_mul _
      have sub : ∀ᶠ a in (U : Filter ι), ∀ ℓ ∈ P₀, ℓ ∈ P a :=
        (eventually_all_finset P₀).2 fun ℓ hℓ => IsDisjointAbsPrimeEventuallyPred ℓ (hP ℓ hℓ)
      obtain ⟨a, sum_ne_zero_of_abs_lem, core_arithmetic_eq_lem_15176, hsub⟩ :=
        ((lim.eventually (lt_mem_nhds (sub_lt_self _ (half_pos hε)))).and ((ex.valid hs).and sub)).exists
      obtain ⟨sh, w, share, sum_exists_of_abs_lem, sumDef_256⟩ := star a s core_arithmetic_eq_lem_15176 (ε / 2) (half_pos hε)
      have more : ∑ ℓ ∈ P₀, Real.log ℓ * (J s - Δ a ℓ s) ≤ ∑ ℓ ∈ P a, Real.log ℓ * (J s - Δ a ℓ s) :=
        sum_le_sum_of_subset_of_nonneg hsub fun ℓ hℓ _ =>
          mul_nonneg (Real.log_natCast_nonneg ℓ) (sub_nonneg.2 ((log_exp_le_of_norm_lem_12 a ℓ hℓ).1.le s core_arithmetic_eq_lem_15176))
      exact ⟨sh, w, share, sum_exists_of_abs_lem, by linarith⟩ }

end PlacedTensorLiouville.LiouvilleMeasureExtraction.ConvexMeasureNs674
