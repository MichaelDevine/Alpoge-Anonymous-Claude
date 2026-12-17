module

public import Proofs.Measure.MeasureFilterDist3
public import Proofs.Measure.MeasureMatrixSubgroup2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs478
open aux_sym_10020 AuxNs355
variable {K : Type} [Field K] {G : Type} [Group G]

section AuxNs3783
variable {M : aux_sym_3844.{0} K} {b b' : M.F} {c : ℕ → aux_sym_10033.AuxNs66 M} (hc : ∀ n, AuxNs1819 b b' (n + 1) (c n))
include hc

theorem tendsto_nhds_lem_154 : Tendsto (fun n : ℕ => dist (((n + 1 : ℕ) : ℝ≥0)⁻¹ • (c n).z) b) atTop (𝓝 0) := by
  have lim := ((tendsto_const_div_atTop_nhds_zero_nat (√M.aux_sym_127)).add (aux_sym_6440.tendsto_nhds_lem_263 b)).comp
    (tendsto_add_atTop_nat 1)
  rw [add_zero] at lim
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => (hc n).aux_le_lem_87 n.succ_ne_zero) lim

theorem tendsto_nhds_lem_164 (h : aux_sym_6440.aux_sym_9799 b b') (x : M.F) :
    Tendsto (fun n => aux_sym_6129 ((c n).aux_sym_10573.aux_sym_4638 x) b) atTop (𝓝 (aux_sym_6129 x b)) ∧
      Tendsto (fun n => aux_sym_6129 ((c n).aux_sym_10573.aux_sym_4638 x) b') atTop (𝓝 (-aux_sym_6129 x b)) := by
  have lim := (tendsto_nhds_lem_154 hc).const_mul (2 * aux_sym_2804 x)
  rw [mul_zero] at lim
  have aux_sym_6827 : ∀ n, |aux_sym_6129 ((c n).aux_sym_10573.aux_sym_4638 x) b - aux_sym_6129 x b| ≤ 2 * aux_sym_2804 x * dist (((n + 1 : ℕ) : ℝ≥0)⁻¹ • (c n).z) b ∧
      |aux_sym_6129 ((c n).aux_sym_10573.aux_sym_4638 x) b' - -aux_sym_6129 x b| ≤ 2 * aux_sym_2804 x * dist (((n + 1 : ℕ) : ℝ≥0)⁻¹ • (c n).z) b := fun n => by
    set δ : ℝ≥0 := ((n + 1 : ℕ) : ℝ≥0)⁻¹
    have h₁ := abs_le.1 (aux_le_lem_3977 ((c n).aux_sym_10573.aux_sym_4638 x) (δ • (c n).z) b)
    have h₂ := abs_le.1 (aux_le_lem_3977 ((c n).aux_sym_10573.aux_sym_4638 x) (δ • (c n).z') b')
    have h₃ := abs_le.1 (aux_le_lem_3977 x (δ • (c n).z) b)
    have h₄ := (((c n).aux_sym_2786.smul δ).aux_sym_6701 _).1 ((c n).aux_sym_2786.of_nnreal_lem_149 (aux_lem_13120 (c n) x) δ)
    have h₅ : aux_sym_6129 ((c n).aux_sym_10573.aux_sym_4638 x) (δ • (c n).z) = aux_sym_6129 x (δ • (c n).z) := by
      rw [eq_of_nnreal_lem_359, eq_of_nnreal_lem_359, (c n).aux_eq_lem_11726]
    rw [(hc n).dist_le' h] at h₂
    rw [(c n).aux_sym_10573.aux_eq_lem_13179] at h₁ h₂
    exact ⟨abs_le.2 ⟨by linarith [h₁.2, h₃.1], by linarith [h₁.1, h₃.2]⟩,
      abs_le.2 ⟨by linarith [h₂.2, h₃.2], by linarith [h₂.1, h₃.1]⟩⟩
  exact ⟨tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => (aux_sym_6827 n).1) lim),
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => (aux_sym_6827 n).2) lim)⟩

theorem dist_le_lem_218 (h : aux_sym_6440.aux_sym_9799 b b') {N : aux_sym_3844.{0} K} {g : aux_sym_3844.AuxStruct334 M N} {V' : N.F} (hg : aux_sym_3844.AuxNs2751 g b V')
    (n : ℕ) (x y : M.F) : dist (g.aux_sym_4638 x) (g.aux_sym_4638 y) ≤ dist ((c n).aux_sym_10573.aux_sym_4638 x) ((c n).aux_sym_10573.aux_sym_4638 y) := by
  obtain rfl := aux_eq_lem_10103 hg h
  have factor := fun w => (hc n).aux_eq_lem_10121 n.succ_ne_zero g hg.aux_sym_2786 (hg.aux_sym_4277 w).le (hg.aux_sym_10934 w)
  rw [← factor x, ← factor y]
  simpa using g.aux_lem_6366.dist_le_mul _ _
end AuxNs3783

theorem of_dist_lem_9 {M N P : aux_sym_3844.{0} K} {g : aux_sym_3844.AuxStruct334 M N} {D : aux_sym_3844.AuxStruct334 M P} {V : M.F} {V' : N.F} {W : P.F}
    (hg : aux_sym_3844.AuxNs2751 g V V') (aux_sym_2786 : aux_sym_6440.aux_sym_9799 (D.aux_sym_4638 V) W) (aux_sym_10934 : ∀ x, aux_sym_6440.AuxNs5301 (D.aux_sym_4638 V) W (D.aux_sym_4638 x))
    (aux_sym_4277 : ∀ x, aux_sym_6129 (D.aux_sym_4638 x) (D.aux_sym_4638 V) = aux_sym_6129 x V)
    (le : ∀ x y, dist (g.aux_sym_4638 x) (g.aux_sym_4638 y) ≤ dist (D.aux_sym_4638 x) (D.aux_sym_4638 y)) : aux_sym_3844.AuxNs2751 D V W := by
  refine ⟨aux_sym_2786, aux_sym_10934, aux_sym_4277, fun x y => ?_⟩
  have box : ∀ (r : ℝ≥0) w, D.aux_sym_4638 (r • V ⊞₂ w) = D.aux_sym_4638 w ⊞₂ r • D.aux_sym_4638 V := fun r w => by
    rw [aux_sym_7494, D.aux_eq_lem_15705, D.eq_of_nnreal_lem_300]
    rw [D.eq_of_nnreal_lem_300, eq_of_nnreal_lem_359, eq_of_nnreal_lem_359, aux_sym_4277]
  have ge : dist (D.aux_sym_4638 x) (D.aux_sym_4638 y) ≤ dist (g.aux_sym_4638 x) (g.aux_sym_4638 y) := ge_of_tendsto' (hg.dist_eq x y) fun r => by
    rw [← (aux_sym_2786.smul r).dist_lem_19 (aux_sym_2786.of_nnreal_lem_149 (aux_sym_10934 x) r) (aux_sym_2786.of_nnreal_lem_149 (aux_sym_10934 y) r), ← box, ← box]
    simpa using D.aux_lem_6366.dist_le_mul _ _
  rw [le_antisymm ge (le x y)]
  exact hg.dist_eq x y

theorem aux_le_lem_7466 (S : AuxNs3481 K G) (b b' : S.src.M.F) (h : aux_sym_6440.aux_sym_9799 (S.d.aux_sym_4638 b) (S.d.aux_sym_4638 b'))
    (hb : ∀ g, S.src.a.aux_sym_4638 g b = b) (hb' : ∀ g, S.src.a.aux_sym_4638 g b' = b') :
    ∃ (T : AuxNs3481 K G) (E : Ext S T) (c : AuxNs1852 S.src.a T.src.a), aux_sym_3844.AuxNs2751 c.toAuxStruct334 b (E.i.aux_sym_4638 b') ∧
      (∀ x, aux_sym_6440.AuxNs5301 b b' x → c.aux_sym_4638 x = E.i.aux_sym_4638 x) ∧
      ∀ x, aux_sym_6129 (S.d.aux_sym_4638 x) (S.d.aux_sym_4638 b) ≤ aux_sym_6129 x b → aux_sym_6440.AuxNs5301 (S.d.aux_sym_4638 b) (S.d.aux_sym_4638 b') (S.d.aux_sym_4638 x) →
        T.d.aux_sym_4638 (c.aux_sym_4638 x) = E.i'.aux_sym_4638 (S.d.aux_sym_4638 x) := by
  have ho : aux_sym_6440.aux_sym_9799 b b' := aux_lem_12181 S.d.toAuxStruct334 h
  choose c hc using fun n : ℕ => aux_exists_lem_210 ho n.succ_ne_zero
  obtain ⟨T, ⟨E⟩⟩ := aux_exists_lem_128 (hyperfilter ℕ) S
  have one : ∀ _ : ℕ, S.src.M.aux_sym_127 = 1 := fun _ => S.src.one
  obtain ⟨D, aux_sym_8744, aux_sym_4638⟩ := E.U.aux_eq_lem_3795 one Set.univ univ_mem fun n _ => (c n).aux_sym_10573
  have aux_sym_10867 := fun x => (aux_sym_4638 x (fun n => (c n).aux_sym_10573.aux_sym_4638 x) fun _ _ => rfl).1
  have lim := fun x => (aux_sym_4638 x (fun n => (c n).aux_sym_10573.aux_sym_4638 x) fun _ _ => rfl).2
  have aux_sym_2144 : ∀ g ι [Fintype ι] (A : S.src.M.Sub ι),
      D.aux_sym_8744 ι ((S.src.a.hom g).app ι A) = (T.src.a.hom g).app ι (D.aux_sym_8744 ι A) := fun g ι _ A => by
    rw [aux_sym_8744 ι A _ fun _ _ => rfl, E.act]
    symm
    refine (aux_sym_8744 ι _ _ fun n _ => ?_).symm
    obtain ⟨hz, hz'⟩ := (hc n).aux_decl_66 ho S.src.a g (hb g) (hb' g)
    exact (aux_eq_lem_10913 (c n) S.src.a g hz hz' ι A).symm
  have fix : ∀ x, aux_sym_6440.AuxNs5301 b b' x → D.aux_sym_4638 x = E.i.aux_sym_4638 x := fun x hx => by
    rw [lim, E.aux_eq_lem_9457]
    exact congrArg _ (funext fun n => aux_eq_lem_16593 (c n) ((hc n).aux_sym_10934 x hx))
  have prod : ∀ x, aux_sym_6129 (D.aux_sym_4638 x) (E.i.aux_sym_4638 b) = aux_sym_6129 x b ∧ aux_sym_6129 (D.aux_sym_4638 x) (E.i.aux_sym_4638 b') = -aux_sym_6129 x b := fun x => by
    rw [lim, E.aux_eq_lem_9457, E.aux_eq_lem_9457]
    exact ⟨tendsto_nhds_unique (E.U.tendsto_nhds_lem_260 one (aux_sym_10867 x) (AuxNs458.const b))
        ((tendsto_nhds_lem_164 hc ho x).1.mono_left Nat.hyperfilter_le_atTop),
      tendsto_nhds_unique (E.U.tendsto_nhds_lem_260 one (aux_sym_10867 x) (AuxNs458.const b'))
        ((tendsto_nhds_lem_164 hc ho x).2.mono_left Nat.hyperfilter_le_atTop)⟩
  have aux_sym_2786 : aux_sym_6440.aux_sym_9799 (E.i.aux_sym_4638 b) (E.i.aux_sym_4638 b') := (aux_lem_8935 _ _).2 ho
  rw [← fix b ho.aux_sym_5519] at prod aux_sym_2786
  obtain ⟨N, g, V', hg⟩ := S.src.M.aux_exists_lem_313 b
  refine ⟨T, E.toExt, ⟨D, aux_sym_2144⟩, ?_, fix, fun x hip hx => ?_⟩
  · refine of_dist_lem_9 hg aux_sym_2786 (fun x => (aux_sym_2786.aux_sym_6701 _).2 ?_) (fun x => (prod x).1) fun x y => ?_
    · rw [(prod x).1, (prod x).2, add_neg_cancel]
    · rw [lim, lim]
      exact ge_of_tendsto' (E.U.tendsto_nhds_lem_268 one (aux_sym_10867 x) (aux_sym_10867 y)) fun n => dist_le_lem_218 hc ho hg n x y
  · refine (congrArg T.d.aux_sym_4638 (lim x)).trans ?_
    rw [E.aux_eq_lem_6384 (aux_sym_10867 x), E.aux_eq_lem_2926]
    exact congrArg _ (funext fun n => (hc n).aux_eq_lem_10121 n.succ_ne_zero S.d.toAuxStruct334 h hip hx)

theorem aux_eq_lem_10699 (O : AuxNs12 K G) (V : O.M.F) (hV : ∀ g, O.a.aux_sym_4638 g V = V) :
    ∃ (O' : AuxNs12 K G) (c : AuxNs1852 O.a O'.a) (V' : O'.M.F),
      aux_sym_3844.AuxNs2751 c.toAuxStruct334 V V' ∧ ∀ g, O'.a.aux_sym_4638 g V' = V' := by
  obtain ⟨N, d, V', a', aux_sym_8744, aux_sym_2144, fix, -⟩ := O.M.aux_eq_lem_1427 V ⟨O.a.toAuxStruct247, O.a.aux_sym_6360⟩ hV
  exact ⟨⟨N, ⟨a'.toAuxStruct247, a'.aux_sym_6360⟩, d.aux_sym_127.trans O.one⟩, ⟨d, aux_sym_2144⟩, V', aux_sym_8744, fix⟩

end aux_sym_4249.aux_sym_1256.AuxNs478
