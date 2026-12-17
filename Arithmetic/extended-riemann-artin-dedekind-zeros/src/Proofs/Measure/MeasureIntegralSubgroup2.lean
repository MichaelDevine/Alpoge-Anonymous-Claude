module

public import Proofs.Measure.MeasureZmodPrimeLe38
import Proofs.Measure.MeasureIntegralSubgroupEq2
import Proofs.Measure.MeasureZmodPrime108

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
  fld_2555 : ∀ x y, aux_sym_7570 V x → aux_sym_7570 V y →
    dist (low x) (low y) = aux_sym_10758 U fun d => distNnrealIInfDef (V d) (x d) (y d)
  aux_sym_7408 : ∀ u, aux_sym_8744.aux_sym_4638 u = low fun d => u ⊞₂ V d
  b : AuxStruct247 Γ N
  fld_396 : ∀ g x, aux_sym_7570 V x → b.aux_sym_4638 g (low x) = low fun d => a.aux_sym_4638 g (x d)
  fld_2128 : ∀ g (ι : Type) [Fintype ι] (S : M.Sub ι),
    (b.hom g).app ι (aux_sym_8744.aux_sym_8744 ι S) = aux_sym_8744.aux_sym_8744 ι ((a.hom g).app ι S)
  bot : ∀ (C : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) s,
    (∀ᶠ d in atTop, aux_sym_6129 (V d) (aux_sym_312 p C z s) ≤ ∑ v ∈ C, aux_sym_6129 (V d) (z v)) →
    aux_sym_8744.aux_sym_4638 (aux_sym_312 p C z s) = aux_sym_312 p C (fun v => aux_sym_8744.aux_sym_4638 (z v)) s

theorem nonempty_of_eventually_filter_lem_2 (hM : M.aux_sym_127 = 1) (a : AuxStruct247 Γ M) (V : ℕ → M.F)
    (h : ∀ g, ∀ᶠ d in atTop, a.aux_sym_4638 g (V d) = V d) : Nonempty (AuxNs6015 a V) := by
  let H : ℕ → Subgroup Γ := fun d =>
    @MulAction.stabilizer Γ M.F _ (AuxNs1425.toF a).auxDef_183 (V d)
  choose N aux_sym_8744 V' b aux_sym_6637 fix aux_sym_2144 bot using fun d =>
    zmod_finset_le_lem_24 (a.comp (H d).subtype) (V d) fun g => g.2
  let 𝒰 : Ultrafilter ℕ := hyperfilter ℕ
  have h𝒰 : (𝒰 : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  obtain ⟨Ω, ⟨U⟩⟩ := aux_sym_3844.aux_lem_18631 𝒰 N M.aux_sym_127 fun d => (aux_sym_8744 d).aux_sym_127.le
  obtain ⟨B, π, hπ, hB⟩ :=
    AuxNs1425.eventually_filter_eq_of_subgroup_lem U H (fun g => h𝒰 (h g)) fun d => AuxNs1425.toF (b d)
  have aux_sym_6996 : ∀ x, aux_sym_7570 V x → aux_sym_6440.AuxNs2532 𝒰 fun d => (aux_sym_8744 d).aux_sym_4638 (x d) ⊞₂ V' d := fun x hx ε hε => by
    obtain ⟨A, hA⟩ := hx (ε ^ 2) (by positivity)
    refine ⟨A.toNNReal,
      h𝒰 (hA.mono fun d hd => (pow_le_pow_iff_left₀ dist_nonneg hε.le two_ne_zero).1 ?_)⟩
    rw [aux_sym_6440.integral_dist_eq_of_nnreal_lem, AuxNs1425.aux_eq_lem_2206 (aux_sym_6637 d)]
    exact (integral_mono (AuxNs1425.integrable_lem_8 (AuxNs1425.aux_lem_2067 _ _) _)
      (AuxNs1425.integrable_lem_8 (AuxNs1425.aux_lem_2067 _ _) A) fun t =>
        pow_le_pow_left₀ (le_max_right _ _)
          (max_le_max (by linarith [Real.le_coe_toNNReal A]) le_rfl) 2).trans hd
  refine ⟨{ N := Ω
            mass := tendsto_nhds_unique U.tendsto_nhds_lem_223
              (tendsto_const_nhds.congr fun d => ((aux_sym_8744 d).aux_sym_127.trans hM).symm)
            U := 𝒰, hU := h𝒰, aux_sym_8744 := U.aux_sym_10573 aux_sym_8744
            low := fun x => U.aux_decl_25 fun d => (aux_sym_8744 d).aux_sym_4638 (x d) ⊞₂ V' d
            fld_2555 := fun x y hx hy => ((((U.auxDef_7650 Unit).tendsto_nhds_lem_268 (aux_sym_6996 x hx) (aux_sym_6996 y hy)).congr
              fun d => AuxNs1425.dist_eq_lem_27 (aux_sym_6637 d) (x d) (y d)).limUnder_eq).symm
            aux_sym_7408 := fun u => (U.aux_eq_lem_12887 aux_sym_8744 u).trans
              (congrArg U.aux_decl_25 (funext fun d => (AuxNs1425.aux_eq_lem_7155 (aux_sym_6637 d) u).symm))
            b := ⟨B.toAuxStruct247, B.aux_sym_6360⟩
            fld_396 := fun g x hx => ?_
            fld_2128 := fun g ι _ S => ?_
            bot := fun C z s hV => AuxNs1425.eq_of_eventually_filter_lem_16 C z s U aux_sym_8744
              (h𝒰 (hV.mono fun d hd => bot d C z s hd)) }⟩
  · refine (U.aux_eq_lem_13758 (b := B) (φ := fun d => (b d).hom (π g d)) (fun d => (b d).aux_sym_6360 _)
      (hB g Unit) (aux_sym_6996 x hx)).trans
        ((U.auxDef_7650 Unit).eq_of_eventually_lem_4 ((hπ g).mono fun d hd => ?_))
    generalize π g d = k at hd ⊢; subst hd
    rw [aux_sym_3844.aux_sym_1736]
    exact congrArg₂ (· ⊞₂ ·) (aux_sym_6440.ext (funext fun c => aux_sym_2144 d k Unit _)) (fix d k)
  · rw [U.aux_eq_lem_4615, U.aux_eq_lem_4615]
    refine (hB g ι _).trans (U.aux_eq_lem_16480 ((hπ g).mono fun d hd => ?_))
    generalize π g d = k at hd ⊢; subst hd
    exact aux_sym_2144 d k ι S

theorem of_eventually_filter_lem_20 {V x : ℕ → M.F} {y y' : M.F}
    (h : ∀ᶠ d in atTop, measureDef_9 (x d) (V d) = measureDef_9 y y') : aux_sym_7570 V x := fun ε hε => by
  obtain ⟨A, hA⟩ := ((AuxNs1425.tendsto_nhds_lem_56 (AuxNs1425.aux_lem_2067 y y')).eventually
    (ge_mem_nhds hε)).exists
  exact ⟨A, h.mono fun d hd => hd ▸ hA⟩

theorem aux_lem_10951 (V : ℕ → M.F) (u : M.F) : aux_sym_7570 V fun d => u ⊞₂ V d :=
  of_eventually_filter_lem_20 (Eventually.of_forall fun d => AuxNs1425.aux_eq_lem_13063 (V d) u)

theorem aux_sym_7570.congr {V x y : ℕ → M.F} (h : aux_sym_7570 V x) (e : ∀ᶠ d in atTop, x d = y d) : aux_sym_7570 V y :=
  fun ε hε => (h ε hε).imp fun _ hA => (hA.and e).mono fun _ ⟨hd, hxy⟩ => hxy ▸ hd

namespace AuxNs6015

variable {a : AuxStruct247 Γ M} {V : ℕ → M.F} (T : AuxNs6015 a V)

private theorem eventually_filter_le_lem_16 {x : ℕ → M.F} (hx : aux_sym_7570 V x) :
    ∃ C : ℝ, ∀ᶠ d in atTop, dist (x d) (V d) ≤ C := by
  obtain ⟨A, hA⟩ := hx 1 one_pos
  refine ⟨3 + 2 * A ^ 2 * M.aux_sym_127, hA.mono fun d hd => ?_⟩
  nlinarith [AuxNs1425.integral_dist_le_lem_8 (x d) (V d) A, sq_nonneg (dist (x d) (V d) - 1)]

private theorem tendsto_nhds_lem_116 {x y : ℕ → M.F} (hx : aux_sym_7570 V x) (hy : aux_sym_7570 V y) :
    Tendsto (fun d => distNnrealIInfDef (V d) (x d) (y d)) T.U (𝓝 (dist (T.low x) (T.low y))) := by
  obtain ⟨C, hC⟩ := eventually_filter_le_lem_16 hx
  obtain ⟨C', hC'⟩ := eventually_filter_le_lem_16 hy
  rw [T.fld_2555 x y hx hy]
  refine tendsto_nhds_lem_109 T.U (C := C + C') (T.hU ((hC.and hC').mono fun d hd => ?_))
  rw [abs_of_nonneg (aux_le_lem_8617 _ _ _)]
  exact (aux_le_lem_4739 _ _ _ _).trans (add_le_add ((dist_le_lem_277 _ _ _).trans hd.1)
    ((dist_le_lem_277 _ _ _).trans (by rw [dist_comm]; exact hd.2)))

theorem aux_eq_zero_lem_1954 : T.low V = 0 := by
  simpa only [aux_sym_3680, aux_sym_3844.AuxStruct334.aux_eq_zero_lem_919] using (T.aux_sym_7408 0).symm

private theorem tendsto_nhds_lem_236 {x : ℕ → M.F} (hx : aux_sym_7570 V x) :
    Tendsto (fun d => dist (x d) (V d)) T.U (𝓝 (aux_sym_2804 (T.low x))) := by
  have e := tendsto_nhds_lem_116 T hx
    ((aux_lem_10951 V 0).congr (.of_forall fun d => aux_sym_3680 (V d)))
  rw [T.aux_eq_zero_lem_1954] at e
  simpa only [AuxNs1425.dist_eq_lem_5 (AuxNs1425.aux_eq_lem_5545 _ _), aux_sym_2804] using e

private theorem tendsto_nhds_lem_238 {x : ℕ → M.F} (hx : aux_sym_7570 V x) (u : M.F) :
    Tendsto (fun d => (dist (x d) (V d) ^ 2 + aux_sym_2804 u ^ 2 - distNnrealIInfDef (V d) (x d) (u ⊞₂ V d) ^ 2) / 2)
      T.U (𝓝 (aux_sym_6129 (T.low x) (T.aux_sym_8744.aux_sym_4638 u))) := by
  rw [aux_sym_6129, aux_sym_3844.AuxStruct334.aux_eq_lem_13179, T.aux_sym_7408 u]
  exact ((((tendsto_nhds_lem_236 T hx).pow 2).add_const _).sub
    ((tendsto_nhds_lem_116 T hx (aux_lem_10951 V u)).pow 2)).div_const 2

theorem aux_eq_lem_4487 (g : Γ) (u : M.F) : T.b.aux_sym_4638 g (T.aux_sym_8744.aux_sym_4638 u) = T.aux_sym_8744.aux_sym_4638 (a.aux_sym_4638 g u) :=
  aux_sym_6440.ext (funext fun t => T.fld_2128 g Unit (u.step t))

theorem aux_eq_lem_16316 {x : ℕ → M.F} (h : aux_sym_7570 V x) {r : ℝ} (e : ∀ᶠ d in atTop, dist (x d) (V d) = r) :
    aux_sym_2804 (T.low x) = r :=
  tendsto_nhds_unique (tendsto_nhds_lem_236 T h)
    (tendsto_const_nhds.congr' ((e.filter_mono T.hU).mono fun _ hd => hd.symm))

theorem le_of_eventually_filter_lem_14 {x : ℕ → M.F} (hx : aux_sym_7570 V x) (u : M.F) {r : ℝ}
    (h : ∀ᶠ d in atTop, r ≤ aux_sym_6129 (x d) u - aux_sym_6129 (V d) u) : r ≤ aux_sym_6129 (T.low x) (T.aux_sym_8744.aux_sym_4638 u) :=
  ge_of_tendsto (tendsto_nhds_lem_238 T hx u)
    ((h.filter_mono T.hU).mono fun d hd => hd.trans (AuxNs1425.dist_le_lem_71 (V d) (x d) u))

theorem eq_of_eventually_filter_lem_15 {x : ℕ → M.F} (h : aux_sym_7570 V x) {r : ℝ}
    (e : ∀ᶠ d in atTop, (x d).aux_sym_181 - (V d).aux_sym_181 = r) : (T.low x).aux_sym_181 = r := by
  have k : ∀ c : ℝ, T.aux_sym_8744.aux_sym_4638 (aux_sym_6440.const c) = aux_sym_6440.const c := fun c => aux_sym_6440.aux_eq_lem_8661 _ _ _ c
  have aux_sym_5121 : ∀ (z : M.F) (c : ℝ), aux_sym_6129 z (aux_sym_6440.const c) = c * z.aux_sym_181 := fun z c => by
    rw [aux_sym_876, aux_sym_6440.aux_eq_lem_2372]
  have a1 := T.le_of_eventually_filter_lem_14 h (aux_sym_6440.const 1) (r := r) (e.mono fun d hd => by rw [aux_sym_5121, aux_sym_5121]; linarith)
  have a2 :=
    T.le_of_eventually_filter_lem_14 h (aux_sym_6440.const (-1)) (r := -r) (e.mono fun d hd => by rw [aux_sym_5121, aux_sym_5121]; linarith)
  rw [k, aux_sym_876, aux_sym_6440.aux_eq_lem_2372] at a1 a2
  linarith

theorem dist_eq_of_eventually_filter_lem {u u' : M.F} (h : ∀ᶠ d in atTop, aux_sym_6129 (V d) (u ⊞₂ u') = aux_sym_6129 (V d) u + aux_sym_6129 (V d) u') :
    dist (T.aux_sym_8744.aux_sym_4638 u) (T.aux_sym_8744.aux_sym_4638 u') = dist u u' ∧
      T.aux_sym_8744.aux_sym_4638 (u ⊞₂ u') = T.aux_sym_8744.aux_sym_4638 u ⊞₂ T.aux_sym_8744.aux_sym_4638 u' := by
  have d1 : dist (T.aux_sym_8744.aux_sym_4638 u) (T.aux_sym_8744.aux_sym_4638 u') = dist u u' := by
    rw [T.aux_sym_7408 u, T.aux_sym_7408 u']
    exact tendsto_nhds_unique (tendsto_nhds_lem_116 T (aux_lem_10951 V u) (aux_lem_10951 V u'))
      (tendsto_const_nhds.congr'
        ((h.filter_mono T.hU).mono fun d hd => (AuxNs1425.dist_eq_lem_131 hd).symm))
  exact ⟨d1, T.aux_sym_8744.aux_eq_lem_15705 (by simp only [aux_sym_6129, aux_sym_3844.AuxStruct334.aux_eq_lem_13179, d1])⟩

theorem eq_of_nnreal_lem_456 (c : ℝ≥0) (u : M.F) : T.aux_sym_8744.aux_sym_4638 (c • u) = c • T.aux_sym_8744.aux_sym_4638 u := T.aux_sym_8744.eq_of_nnreal_lem_300 c u

theorem dist_eq_lem_27 {x y : ℕ → M.F} (hx : aux_sym_7570 V x) (hy : aux_sym_7570 V y) {r : ℝ}
    (h : ∀ᶠ d in atTop,
      aux_sym_6129 (V d) (x d ⊞₂ y d) = aux_sym_6129 (V d) (x d) + aux_sym_6129 (V d) (y d) ∧ dist (x d) (y d) = r) :
    dist (T.low x) (T.low y) = r :=
  tendsto_nhds_unique (tendsto_nhds_lem_116 T hx hy) (tendsto_const_nhds.congr'
    ((h.filter_mono T.hU).mono fun _ hd => ((AuxNs1425.dist_eq_lem_5 hd.1).trans hd.2).symm))

theorem dist_le_of_eventually_filter_lem_8 {x y : ℕ → M.F} (hx : aux_sym_7570 V x) (hy : aux_sym_7570 V y) {r : ℝ}
    (h : ∀ᶠ d in atTop, dist (x d) (y d) ≤ r) : dist (T.low x) (T.low y) ≤ r :=
  le_of_tendsto (tendsto_nhds_lem_116 T hx hy)
    ((h.filter_mono T.hU).mono fun _ hd => (dist_le_lem_277 _ _ _).trans hd)

theorem eq_of_eventually_filter_lem_7 {x y : ℕ → M.F} (h : aux_sym_7570 V x) (e : ∀ᶠ d in atTop, x d = y d) :
    T.low x = T.low y :=
  dist_le_zero.1 (T.dist_le_of_eventually_filter_lem_8 h (h.congr e) (e.mono fun d hd => by rw [hd, dist_self]))

theorem aux_eq_lem_7155 {x y z : ℕ → M.F} (hx : aux_sym_7570 V x) (hy : aux_sym_7570 V y) (hz : aux_sym_7570 V z)
    (h : ∀ᶠ d in atTop,
      aux_sym_6129 (V d) (x d ⊞₂ y d) = aux_sym_6129 (V d) (x d) + aux_sym_6129 (V d) (y d) ∧ x d ⊞₂ y d = z d ⊞₂ V d) :
    T.low x ⊞₂ T.low y = T.low z := by
  have ta := tendsto_nhds_lem_236 T hx
  have tb := tendsto_nhds_lem_236 T hy
  have ev := h.filter_mono T.hU
  have hz2 : aux_sym_2804 (T.low z) ^ 2 =
      2 * aux_sym_2804 (T.low x) ^ 2 + 2 * aux_sym_2804 (T.low y) ^ 2 - dist (T.low x) (T.low y) ^ 2 :=
    tendsto_nhds_unique ((tendsto_nhds_lem_236 T hz).pow 2)
      ((((ta.pow 2).const_mul 2).add ((tb.pow 2).const_mul 2)).sub
        ((tendsto_nhds_lem_116 T hx hy).pow 2) |>.congr' (ev.mono fun d hd => by
          dsimp only; rw [AuxNs1425.dist_eq_lem_5 hd.1, AuxNs1425.dist_eq_lem_12 hd.1 hd.2]))
  have hn : aux_sym_2804 (T.low x ⊞₂ T.low y) ^ 2 = aux_sym_2804 (T.low z) ^ 2 := by rw [aux_eq_lem_15214, hz2, aux_sym_6129]; ring
  have d1 : dist (T.low z) (T.low x) ≤ aux_sym_2804 (T.low y) :=
    le_of_tendsto_of_tendsto (tendsto_nhds_lem_116 T hz hx) tb
      (ev.mono fun d hd => AuxNs1425.dist_le_lem_158 hd.2)
  have d2 : dist (T.low z) (T.low y) ≤ aux_sym_2804 (T.low x) :=
    le_of_tendsto_of_tendsto (tendsto_nhds_lem_116 T hz hy) ta
      (ev.mono fun d hd => AuxNs1425.dist_le_lem_158 ((aux_sym_7494 _ _).trans hd.2))
  refine (aux_eq_lem_16131 ((pow_left_inj₀ (aux_sym_6881 _) (aux_sym_6881 _) two_ne_zero).1 hn).ge ?_).symm
  rw [hn, aux_sym_6129, aux_sym_6129]
  nlinarith [hn, pow_le_pow_left₀ dist_nonneg d1 2, pow_le_pow_left₀ dist_nonneg d2 2]

theorem eq_of_eventually_filter_lem_3 {x : ℕ → M.F} {u : M.F} (hx : aux_sym_7570 V x) (hz : aux_sym_7570 V fun d => x d ⊞₂ u)
    (h : ∀ᶠ d in atTop, aux_sym_6129 (V d) (x d ⊞₂ u) = aux_sym_6129 (V d) (x d) + aux_sym_6129 (V d) u) :
    T.low x ⊞₂ T.aux_sym_8744.aux_sym_4638 u = T.low fun d => x d ⊞₂ u := by
  rw [T.aux_sym_7408 u]
  refine T.aux_eq_lem_7155 hx (aux_lem_10951 V u) hz (h.mono fun d hd => ?_)
  have r := eq_of_nnreal_lem_160 (V d) (x d) u hd 0 1
  simp only [aux_sym_10020.nnreal_eq_zero_lem_2, one_smul, aux_sym_4274, zero_add] at r
  refine ⟨?_, r⟩
  rw [r, AuxNs1425.aux_eq_lem_5545, hd, AuxNs1425.aux_eq_lem_5545]
  ring

theorem eventually_filter_lem_31 {n n' : M.F} (h : aux_sym_6440.aux_sym_9799 n n') (hk : ∀ᶠ d in atTop, aux_sym_6440.AuxNs5301 n n' (V d)) :
    aux_sym_6440.aux_sym_9799 (T.aux_sym_8744.aux_sym_4638 n) (T.aux_sym_8744.aux_sym_4638 n') ∧
    (∀ u, aux_sym_6440.AuxNs5301 n n' u → aux_sym_6440.AuxNs5301 (T.aux_sym_8744.aux_sym_4638 n) (T.aux_sym_8744.aux_sym_4638 n') (T.aux_sym_8744.aux_sym_4638 u)) ∧
    ∀ x, aux_sym_7570 V x → (∀ᶠ d in atTop, aux_sym_6440.AuxNs5301 n n' (x d)) →
      aux_sym_6440.AuxNs5301 (T.aux_sym_8744.aux_sym_4638 n) (T.aux_sym_8744.aux_sym_4638 n') (T.low x) := by
  have h0 : n ⊞₂ n' = 0 := h
  have aux_sym_2786 : aux_sym_6440.aux_sym_9799 (T.aux_sym_8744.aux_sym_4638 n) (T.aux_sym_8744.aux_sym_4638 n') := by
    have g := (T.dist_eq_of_eventually_filter_lem (u := n) (u' := n') (hk.mono fun d hd => ?_)).2
    · show T.aux_sym_8744.aux_sym_4638 n ⊞₂ T.aux_sym_8744.aux_sym_4638 n' = 0
      rw [← g, h0, aux_sym_3844.AuxStruct334.aux_eq_zero_lem_919]
    · rw [h0, (h.aux_sym_6701 (V d)).1 hd]; simp [aux_sym_6129, aux_sym_2804]
  have low : ∀ x, aux_sym_7570 V x → (∀ᶠ d in atTop, aux_sym_6440.AuxNs5301 n n' (x d)) →
      aux_sym_6440.AuxNs5301 (T.aux_sym_8744.aux_sym_4638 n) (T.aux_sym_8744.aux_sym_4638 n') (T.low x) := fun x hx hxk => by
    rw [aux_sym_2786.aux_sym_6701]
    refine le_antisymm (aux_le_lem_7342 aux_sym_2786 _)
      (ge_of_tendsto ((tendsto_nhds_lem_238 T hx n).add (tendsto_nhds_lem_238 T hx n'))
        (((hxk.filter_mono T.hU).and (hk.filter_mono T.hU)).mono fun d hd => ?_))
    linarith [AuxNs1425.dist_le_lem_71 (V d) (x d) n, AuxNs1425.dist_le_lem_71 (V d) (x d) n',
      (h.aux_sym_6701 _).1 hd.1, (h.aux_sym_6701 _).1 hd.2]
  refine ⟨aux_sym_2786, fun u hu => ?_, low⟩
  rw [T.aux_sym_7408 u]
  exact low _ (aux_lem_10951 V u) (hk.mono fun d hd => h.aux_lem_29127 hu hd)

end AuxNs6015

end aux_sym_4249.aux_sym_1256
