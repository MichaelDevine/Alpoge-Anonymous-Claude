module

public import Proofs.Measure.MeasureZmodPrimeLe5
import Proofs.Measure.MeasureIntegralSubgroupEq
import Proofs.Measure.MeasureZmodPrime32

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355
variable {p : ℕ} [Fact p.Prime] {M : aux_sym_3844.{0} (aux_sym_7932 p)} {Γ : Type} [Group Γ]

def aux_sym_7570 (V x : ℕ → M.F) : Prop :=
  ∀ ε > 0, ∃ A : ℝ, ∀ᶠ d in atTop, ∫ t, (max (|t| - A) 0) ^ 2 ∂measureDef_9 (x d) (V d) ≤ ε

structure AuxNs6015 (a : AuxStruct247 Γ M) (V : ℕ → M.F) where
  N : aux_sym_3844.{0} (aux_sym_7932 p)
  mass : N.aux_sym_127 = 1
  U : Ultrafilter ℕ
  hU : (U : Filter ℕ) ≤ atTop
  aux_sym_8744 : aux_sym_3844.AuxStruct334 M N
  low : (ℕ → M.F) → N.F
  fld_2555 : ∀ x y, aux_sym_7570 V x → aux_sym_7570 V y → dist (low x) (low y) = aux_sym_10758 U fun d => distNnrealIInfDef (V d) (x d) (y d)
  aux_sym_7408 : ∀ u, aux_sym_8744.aux_sym_4638 u = low fun d => u ⊞₂ V d
  b : AuxStruct247 Γ N
  fld_396 : ∀ g x, aux_sym_7570 V x → b.aux_sym_4638 g (low x) = low fun d => a.aux_sym_4638 g (x d)
  fld_2128 : ∀ g (ι : Type) [Fintype ι] (S : M.Sub ι), (b.hom g).app ι (aux_sym_8744.aux_sym_8744 ι S) = aux_sym_8744.aux_sym_8744 ι ((a.hom g).app ι S)
  bot : ∀ (C : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) s,
    (∀ᶠ d in atTop, aux_sym_6129 (V d) (aux_sym_312 p C z s) ≤ ∑ v ∈ C, aux_sym_6129 (V d) (z v)) →
    aux_sym_8744.aux_sym_4638 (aux_sym_312 p C z s) = aux_sym_312 p C (fun v => aux_sym_8744.aux_sym_4638 (z v)) s

private theorem aux_sym_7570.aux_sym_6996 {V x : ℕ → M.F} (hx : aux_sym_7570 V x) {N : ℕ → aux_sym_3844.{0} (aux_sym_7932 p)} {aux_sym_8744 : ∀ d, aux_sym_3844.AuxStruct334 M (N d)}
    {V' : ∀ d, (N d).F} (h : ∀ d, aux_sym_3844.AuxNs2751 (aux_sym_8744 d) (V d) (V' d)) {𝒰 : Ultrafilter ℕ}
    (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) : aux_sym_6440.AuxNs2532 𝒰 fun d => (aux_sym_8744 d).aux_sym_4638 (x d) ⊞₂ V' d := fun ε hε => by
  obtain ⟨A, hA⟩ := hx (ε ^ 2) (by positivity)
  exact ⟨A.toNNReal, h𝒰 <| hA.mono fun d hd =>
    (pow_le_pow_iff_left₀ dist_nonneg hε.le two_ne_zero).1 ((AuxNs1425.integral_dist_le_lem_4 (h d) (x d) A).trans hd)⟩

theorem nonempty_of_eventually_filter_lem_2 (hM : M.aux_sym_127 = 1) (a : AuxStruct247 Γ M) (V : ℕ → M.F) (h : ∀ g, ∀ᶠ d in atTop, a.aux_sym_4638 g (V d) = V d) :
    Nonempty (AuxNs6015 a V) := by
  let H : ℕ → Subgroup Γ := fun d => @MulAction.stabilizer Γ M.F _ (AuxNs1425.toF a).auxDef_183 (V d)
  choose N aux_sym_8744 V' b aux_sym_6637 fix aux_sym_2144 bot using fun d => zmod_finset_le_lem_24 (a.comp (H d).subtype) (V d) fun g => g.2
  have h𝒰 : (hyperfilter ℕ : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  obtain ⟨Ω, ⟨U⟩⟩ := aux_sym_3844.aux_lem_18631 (hyperfilter ℕ) N M.aux_sym_127 fun d => (aux_sym_8744 d).aux_sym_127.le
  obtain ⟨B, π, hπ, hB⟩ := AuxNs1425.eventually_filter_eq_of_subgroup_lem U H (fun g => h𝒰 (h g)) fun d => AuxNs1425.toF (b d)
  have h_step_1766 : ∀ g, ∀ᶠ d in (hyperfilter ℕ : Filter ℕ), ∀ (ι : Type) [Fintype ι] (S : M.Sub ι),
      ((b d).hom (π g d)).app ι ((aux_sym_8744 d).aux_sym_8744 ι S) = (aux_sym_8744 d).aux_sym_8744 ι ((a.hom g).app ι S) :=
    fun g => (hπ g).mono fun d hd ι _ S =>
      (aux_sym_2144 d (π g d) ι S).trans (congrArg (fun γ => (aux_sym_8744 d).aux_sym_8744 ι ((a.hom γ).app ι S)) hd)
  refine ⟨{
    N := Ω
    mass := (U.aux_sym_10573 aux_sym_8744).aux_sym_127.trans hM
    U := hyperfilter ℕ
    hU := h𝒰
    aux_sym_8744 := U.aux_sym_10573 aux_sym_8744
    low := fun x => U.aux_decl_25 fun d => (aux_sym_8744 d).aux_sym_4638 (x d) ⊞₂ V' d
    fld_2555 := fun x y hx hy => ?_
    aux_sym_7408 := fun u => ?_
    b := AuxNs1425.auxDef_7734 B
    fld_396 := fun g x hx => ?_
    fld_2128 := fun g ι _ S => (hB g ι _).trans (U.aux_eq_lem_16480 ((h_step_1766 g).mono fun d hd => hd ι S))
    bot := fun C z s hz => AuxNs1425.eq_of_eventually_filter_lem_16 C z s U aux_sym_8744 (h𝒰 (hz.mono fun d hd => bot d C z s hd)) }⟩
  · refine (aux_eq_lem_6276 ?_).symm
    simpa only [AuxNs1425.dist_eq_lem_27 (aux_sym_6637 _)] using (U.auxDef_7650 Unit).tendsto_nhds_lem_268 (hx.aux_sym_6996 aux_sym_6637 h𝒰) (hy.aux_sym_6996 aux_sym_6637 h𝒰)
  · simp only [AuxNs1425.aux_eq_lem_7155 (aux_sym_6637 _), U.aux_eq_lem_12887]
  · refine (U.aux_eq_lem_13758 (b := B) (fun d => (b d).aux_sym_6360 (π g d)) (hB g Unit) (hx.aux_sym_6996 aux_sym_6637 h𝒰)).trans ?_
    refine (U.auxDef_7650 Unit).eq_of_eventually_lem_4 ((h_step_1766 g).mono fun d hd => ?_)
    rw [aux_sym_3844.aux_sym_1736]
    exact congrArg₂ _ (aux_sym_6440.ext (funext fun c => hd Unit _)) (fix d (π g d))

theorem of_eventually_filter_lem_20 {V x : ℕ → M.F} {y y' : M.F} (h : ∀ᶠ d in atTop, measureDef_9 (x d) (V d) = measureDef_9 y y') :
    aux_sym_7570 V x := fun ε hε => by
  obtain ⟨A, hA⟩ := ((AuxNs1425.tendsto_nhds_lem_56 (AuxNs1425.aux_lem_2067 y y')).eventually_le_const hε).exists
  exact ⟨A, h.mono fun d hd => by rwa [hd]⟩
theorem aux_lem_10951 (V : ℕ → M.F) (u : M.F) : aux_sym_7570 V fun d => u ⊞₂ V d :=
  of_eventually_filter_lem_20 (.of_forall fun d => AuxNs1425.aux_eq_lem_13063 (V d) u)
theorem aux_sym_7570.congr {V x y : ℕ → M.F} (h : aux_sym_7570 V x) (e : ∀ᶠ d in atTop, x d = y d) : aux_sym_7570 V y := fun ε hε => by
  obtain ⟨A, hA⟩ := h ε hε
  exact ⟨A, (hA.and e).mono fun d hd => hd.2 ▸ hd.1⟩

private theorem aux_lem_16117 (V : ℕ → M.F) : aux_sym_7570 V V := by simpa only [aux_sym_3680] using aux_lem_10951 V 0

private theorem aux_sym_7570.aux_decl_379 {V x : ℕ → M.F} (h : aux_sym_7570 V x) : ∃ C, ∀ᶠ d in atTop, dist (x d) (V d) ≤ C := by
  obtain ⟨A, hA⟩ := h 1 one_pos
  refine ⟨√(2 * 1 + 2 * A ^ 2 * M.aux_sym_127), hA.mono fun d hd => Real.le_sqrt_of_sq_le ?_⟩
  linarith [AuxNs1425.integral_dist_le_lem_8 (x d) (V d) A]

namespace AuxNs6015
variable {a : AuxStruct247 Γ M} {V : ℕ → M.F} (T : AuxNs6015 a V)

private theorem tendsto_nhds_lem_268 {x y : ℕ → M.F} (hx : aux_sym_7570 V x) (hy : aux_sym_7570 V y) :
    Tendsto (fun d => distNnrealIInfDef (V d) (x d) (y d)) T.U (𝓝 (dist (T.low x) (T.low y))) := by
  obtain ⟨C, hC⟩ := hx.aux_decl_379
  obtain ⟨D, hD⟩ := hy.aux_decl_379
  rw [T.fld_2555 x y hx hy]
  refine tendsto_nhds_lem_109 (C := C + D) _ (T.hU ((hC.and hD).mono fun d hd => ?_))
  rw [abs_of_nonneg (aux_le_lem_8617 _ _ _)]
  linarith [dist_le_lem_277 (V d) (x d) (y d), dist_triangle_right (x d) (y d) (V d), hd.1, hd.2]

private theorem aux_eq_lem_283 {f : ℕ → ℝ} {r s : ℝ} (h : Tendsto f T.U (𝓝 s)) (e : ∀ᶠ d in atTop, f d = r) : s = r :=
  tendsto_nhds_unique h (tendsto_const_nhds.congr' (T.hU (e.mono fun _ hd => hd.symm)))

private theorem le_of_eventually_lem {f g : ℕ → ℝ} {r s : ℝ} (h : Tendsto f T.U (𝓝 r)) (h' : Tendsto g T.U (𝓝 s))
    (e : ∀ᶠ d in atTop, f d ≤ g d) : r ≤ s := le_of_tendsto_of_tendsto h h' (T.hU e)

theorem eq_of_eventually_filter_lem_7 {x y : ℕ → M.F} (h : aux_sym_7570 V x) (e : ∀ᶠ d in atTop, x d = y d) : T.low x = T.low y :=
  dist_eq_zero.1 <| T.aux_eq_lem_283 (T.tendsto_nhds_lem_268 h (h.congr e)) <| e.mono fun d hd =>
    le_antisymm (by simpa only [hd, dist_self] using dist_le_lem_277 (V d) (y d) (y d)) (aux_le_lem_8617 _ _ _)
theorem aux_eq_zero_lem_1954 : T.low V = 0 := by simpa only [aux_sym_3680, aux_sym_3844.AuxStruct334.aux_eq_zero_lem_919] using (T.aux_sym_7408 0).symm
theorem aux_eq_lem_4487 (g : Γ) (u : M.F) : T.b.aux_sym_4638 g (T.aux_sym_8744.aux_sym_4638 u) = T.aux_sym_8744.aux_sym_4638 (a.aux_sym_4638 g u) :=
  aux_sym_6440.ext (funext fun c => T.fld_2128 g Unit (u.step c))

private theorem tendsto_nhds_lem_254 {x : ℕ → M.F} (h : aux_sym_7570 V x) :
    Tendsto (fun d => dist (x d) (V d)) T.U (𝓝 (aux_sym_2804 (T.low x))) := by
  simpa only [AuxNs1425.dist_eq_lem_151, T.aux_eq_zero_lem_1954, aux_sym_2804] using T.tendsto_nhds_lem_268 h (aux_lem_16117 V)

theorem aux_eq_lem_16316 {x : ℕ → M.F} (h : aux_sym_7570 V x) {r : ℝ} (e : ∀ᶠ d in atTop, dist (x d) (V d) = r) :
    aux_sym_2804 (T.low x) = r := T.aux_eq_lem_283 (T.tendsto_nhds_lem_254 h) e

private theorem tendsto_nhds_lem_260 {x : ℕ → M.F} (hx : aux_sym_7570 V x) (u : M.F) :
    Tendsto (fun d => (dist (x d) (V d) ^ 2 + aux_sym_2804 u ^ 2 - distNnrealIInfDef (V d) (x d) (u ⊞₂ V d) ^ 2) / 2) T.U
      (𝓝 (aux_sym_6129 (T.low x) (T.aux_sym_8744.aux_sym_4638 u))) := by
  rw [aux_sym_6129, aux_sym_3844.AuxStruct334.aux_eq_lem_13179, T.aux_sym_7408]
  exact ((((T.tendsto_nhds_lem_254 hx).pow 2).add_const _).sub ((T.tendsto_nhds_lem_268 hx (aux_lem_10951 V u)).pow 2)).div_const 2

theorem le_of_eventually_filter_lem_14 {x : ℕ → M.F} (hx : aux_sym_7570 V x) (u : M.F) {r : ℝ}
    (h : ∀ᶠ d in atTop, r ≤ aux_sym_6129 (x d) u - aux_sym_6129 (V d) u) : r ≤ aux_sym_6129 (T.low x) (T.aux_sym_8744.aux_sym_4638 u) :=
  T.le_of_eventually_lem tendsto_const_nhds (T.tendsto_nhds_lem_260 hx u) (h.mono fun _ hd => hd.trans (AuxNs1425.dist_le_lem_71 _ _ _))
theorem eq_of_eventually_filter_lem_15 {x : ℕ → M.F} (h : aux_sym_7570 V x) {r : ℝ} (e : ∀ᶠ d in atTop, (x d).aux_sym_181 - (V d).aux_sym_181 = r) :
    (T.low x).aux_sym_181 = r := by
  have key : ∀ c : ℝ, c * r ≤ c * (T.low x).aux_sym_181 := fun c => by
    have := T.le_of_eventually_filter_lem_14 h (aux_sym_6440.const c) (r := c * r) <| e.mono fun d hd => by
      rw [aux_sym_876, aux_sym_876 (V d), aux_sym_6440.aux_eq_lem_2372, aux_sym_6440.aux_eq_lem_2372, ← hd, mul_sub]
    rwa [aux_sym_3844.AuxStruct334.aux_sym_4638, aux_sym_6440.aux_eq_lem_8661, aux_sym_876, aux_sym_6440.aux_eq_lem_2372] at this
  linarith [key 1, key (-1)]
theorem dist_eq_of_eventually_filter_lem {u u' : M.F} (h : ∀ᶠ d in atTop, aux_sym_6129 (V d) (u ⊞₂ u') = aux_sym_6129 (V d) u + aux_sym_6129 (V d) u') :
    dist (T.aux_sym_8744.aux_sym_4638 u) (T.aux_sym_8744.aux_sym_4638 u') = dist u u' ∧ T.aux_sym_8744.aux_sym_4638 (u ⊞₂ u') = T.aux_sym_8744.aux_sym_4638 u ⊞₂ T.aux_sym_8744.aux_sym_4638 u' := by
  have iso : dist (T.aux_sym_8744.aux_sym_4638 u) (T.aux_sym_8744.aux_sym_4638 u') = dist u u' := by
    rw [T.aux_sym_7408, T.aux_sym_7408]
    exact T.aux_eq_lem_283 (T.tendsto_nhds_lem_268 (aux_lem_10951 V u) (aux_lem_10951 V u')) (h.mono fun _ => AuxNs1425.dist_eq_lem_131)
  exact ⟨iso, aux_sym_6440.eq_of_dist_lem_11 _ _ _ iso⟩
theorem eq_of_nnreal_lem_456 (c : ℝ≥0) (u : M.F) : T.aux_sym_8744.aux_sym_4638 (c • u) = c • T.aux_sym_8744.aux_sym_4638 u := T.aux_sym_8744.eq_of_nnreal_lem_300 c u
theorem dist_eq_lem_27 {x y : ℕ → M.F} (hx : aux_sym_7570 V x) (hy : aux_sym_7570 V y) {r : ℝ}
    (h : ∀ᶠ d in atTop, aux_sym_6129 (V d) (x d ⊞₂ y d) = aux_sym_6129 (V d) (x d) + aux_sym_6129 (V d) (y d) ∧ dist (x d) (y d) = r) :
    dist (T.low x) (T.low y) = r :=
  T.aux_eq_lem_283 (T.tendsto_nhds_lem_268 hx hy) (h.mono fun _ hd => (AuxNs1425.dist_eq_lem_5 hd.1).trans hd.2)
theorem dist_le_of_eventually_filter_lem_8 {x y : ℕ → M.F} (hx : aux_sym_7570 V x) (hy : aux_sym_7570 V y) {r : ℝ}
    (h : ∀ᶠ d in atTop, dist (x d) (y d) ≤ r) : dist (T.low x) (T.low y) ≤ r :=
  T.le_of_eventually_lem (T.tendsto_nhds_lem_268 hx hy) tendsto_const_nhds (h.mono fun _ hd => (dist_le_lem_277 _ _ _).trans hd)
theorem aux_eq_lem_7155 {x y z : ℕ → M.F} (hx : aux_sym_7570 V x) (hy : aux_sym_7570 V y) (hz : aux_sym_7570 V z)
    (h : ∀ᶠ d in atTop, aux_sym_6129 (V d) (x d ⊞₂ y d) = aux_sym_6129 (V d) (x d) + aux_sym_6129 (V d) (y d) ∧ x d ⊞₂ y d = z d ⊞₂ V d) :
    T.low x ⊞₂ T.low y = T.low z := by
  have norm : aux_sym_2804 (T.low z) ^ 2 = aux_sym_2804 (T.low x ⊞₂ T.low y) ^ 2 := by
    have lim := ((((T.tendsto_nhds_lem_254 hx).pow 2).const_mul 2).add (((T.tendsto_nhds_lem_254 hy).pow 2).const_mul 2)).sub
      ((T.tendsto_nhds_lem_268 hx hy).pow 2)
    have := tendsto_nhds_unique_of_eventuallyEq ((T.tendsto_nhds_lem_254 hz).pow 2) lim <| T.hU <| h.mono fun d hd => by
      simp only [AuxNs1425.dist_eq_lem_5 hd.1]
      exact AuxNs1425.dist_eq_lem_12 hd.1 hd.2
    rw [this, aux_eq_lem_15214, dist_lem]
    ring
  have h₁ : dist (T.low z) (T.low x) ≤ aux_sym_2804 (T.low y) :=
    T.le_of_eventually_lem (T.tendsto_nhds_lem_268 hz hx) (T.tendsto_nhds_lem_254 hy) (h.mono fun _ hd => AuxNs1425.dist_le_lem_158 hd.2)
  have h₂ : dist (T.low z) (T.low y) ≤ aux_sym_2804 (T.low x) :=
    T.le_of_eventually_lem (T.tendsto_nhds_lem_268 hz hy) (T.tendsto_nhds_lem_254 hx)
      (h.mono fun _ hd => AuxNs1425.dist_le_lem_158 ((aux_sym_7494 _ _).trans hd.2))
  refine (aux_eq_lem_16131 ?_ ?_).symm
  · exact (pow_left_inj₀ (aux_sym_6881 _) (aux_sym_6881 _) two_ne_zero).1 norm |>.le
  · have h₃ := pow_le_pow_left₀ dist_nonneg h₁ 2
    have h₄ := pow_le_pow_left₀ dist_nonneg h₂ 2
    rw [dist_lem] at h₃ h₄
    linarith
theorem eq_of_eventually_filter_lem_3 {x : ℕ → M.F} {u : M.F} (hx : aux_sym_7570 V x) (hz : aux_sym_7570 V fun d => x d ⊞₂ u)
    (h : ∀ᶠ d in atTop, aux_sym_6129 (V d) (x d ⊞₂ u) = aux_sym_6129 (V d) (x d) + aux_sym_6129 (V d) u) :
    T.low x ⊞₂ T.aux_sym_8744.aux_sym_4638 u = T.low fun d => x d ⊞₂ u := by
  rw [T.aux_sym_7408]
  refine T.aux_eq_lem_7155 hx (aux_lem_10951 V u) hz (h.mono fun d hd => ?_)
  have e : x d ⊞₂ (u ⊞₂ V d) = x d ⊞₂ u ⊞₂ V d := by
    simpa only [aux_sym_10020.nnreal_eq_zero_lem_2, aux_sym_4274, zero_add, one_smul] using eq_of_nnreal_lem_160 (V d) (x d) u hd 0 1
  exact ⟨by rw [e, AuxNs1425.aux_eq_lem_5545, AuxNs1425.aux_eq_lem_5545, hd, add_assoc], e⟩
theorem eventually_filter_lem_31 {n n' : M.F} (h : aux_sym_6440.aux_sym_9799 n n') (hk : ∀ᶠ d in atTop, aux_sym_6440.AuxNs5301 n n' (V d)) :
    aux_sym_6440.aux_sym_9799 (T.aux_sym_8744.aux_sym_4638 n) (T.aux_sym_8744.aux_sym_4638 n') ∧ (∀ u, aux_sym_6440.AuxNs5301 n n' u → aux_sym_6440.AuxNs5301 (T.aux_sym_8744.aux_sym_4638 n) (T.aux_sym_8744.aux_sym_4638 n') (T.aux_sym_8744.aux_sym_4638 u)) ∧
    ∀ x, aux_sym_7570 V x → (∀ᶠ d in atTop, aux_sym_6440.AuxNs5301 n n' (x d)) → aux_sym_6440.AuxNs5301 (T.aux_sym_8744.aux_sym_4638 n) (T.aux_sym_8744.aux_sym_4638 n') (T.low x) := by
  have zero : n ⊞₂ n' = 0 := h
  have aux_sym_2786 : aux_sym_6440.aux_sym_9799 (T.aux_sym_8744.aux_sym_4638 n) (T.aux_sym_8744.aux_sym_4638 n') := by
    have := (T.dist_eq_of_eventually_filter_lem (u := n) (u' := n') <| hk.mono fun d hd => by
      rw [zero, aux_eq_zero_lem_235, (h.aux_sym_6701 _).1 hd]).2
    rw [zero, aux_sym_3844.AuxStruct334.aux_eq_zero_lem_919] at this
    exact this.symm
  refine ⟨aux_sym_2786, fun u hu => (aux_sym_2786.aux_sym_6701 _).2 (le_antisymm (aux_sym_2786.aux_le_lem_6218 _) ?_),
    fun x hx hx' => (aux_sym_2786.aux_sym_6701 _).2 (le_antisymm (aux_sym_2786.aux_le_lem_6218 _) ?_)⟩
  · linarith [(h.aux_sym_6701 _).1 hu, T.aux_sym_8744.aux_le_lem_6218 u n, T.aux_sym_8744.aux_le_lem_6218 u n']
  · refine T.le_of_eventually_lem tendsto_const_nhds ((T.tendsto_nhds_lem_260 hx n).add (T.tendsto_nhds_lem_260 hx n')) ?_
    filter_upwards [hk, hx'] with d h₁ h₂
    linarith [(h.aux_sym_6701 _).1 h₁, (h.aux_sym_6701 _).1 h₂, AuxNs1425.dist_le_lem_71 (V d) (x d) n, AuxNs1425.dist_le_lem_71 (V d) (x d) n']
end AuxNs6015

end aux_sym_4249.aux_sym_1256
