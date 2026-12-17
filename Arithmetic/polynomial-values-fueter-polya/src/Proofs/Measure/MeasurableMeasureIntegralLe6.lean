module

public import Proofs.Measure.MeasurableMeasureMatrixEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs2796
open aux_sym_10020 AuxNs355
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {j : ℕ} {η l : ℝ} {D : AuxNs413 W} {G : aux_sym_6687 W j}

section Cone
variable {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {u : ℕ → X} {x z : X} {c : ℝ}
theorem aux_le_lem_4035 (h : ∀ i, c ≤ aux_sym_6129 (u i) z) (N : ℕ) : c ≤ aux_sym_6129 (aux_sym_2528 u N) z := by
  refine le_trans ?_ ((dist_finset_le_lem_4 u N).1 z)
  rw [le_div_iff₀ (by positivity)]
  simpa [mul_comm] using Finset.card_nsmul_le_sum (Finset.range (N + 1)) _ _ fun i _ => h i
omit [AuxNs355 X] in
theorem le_of_tendsto_nhds_lem_24 (lim : Tendsto u atTop (𝓝 x)) (h : ∀ i, c ≤ aux_sym_6129 (u i) z) : c ≤ aux_sym_6129 x z :=
  ge_of_tendsto' ((continuous_lem_125.tendsto (x, z)).comp (lim.prodMk_nhds tendsto_const_nhds)) h
end Cone

def auxDef_8028 (O : AuxNs5555 D η l G) (a b : aux_sym_7019 p j) : O.T.N.F :=
  aux_sym_5292 η l • (O.G' a ⊞₂ O.G' b) ⊞₂ O.Z.F (aux_sym_18 η l) (zmodDef_53 a)
def auxDef_13791 (D : AuxNs413 W) (η l : ℝ) (j : ℕ) : W.M.F :=
  aux_sym_92 D η l j (aux_sym_5292 η l) (aux_sym_18 η l) (aux_sym_7866 p j 0) ⊞₂ aux_sym_92 D η l j (aux_sym_5292 η l) 0 (aux_sym_7866 p j 1)

theorem aux_le_lem_5381 (O : AuxNs5555 D η l G) (u u' : W.M.F) : aux_sym_6129 u u' ≤ aux_sym_6129 (O.aux_sym_8744 u) (O.aux_sym_8744 u') :=
  (aux_sym_6440.aux_le_lem_396 _ _ _ u u').1
theorem aux_sym_9635 (O : AuxNs5555 D η l G) (u : W.M.F) : aux_sym_2804 (O.aux_sym_8744 u) = aux_sym_2804 u := (aux_sym_6440.aux_le_lem_396 _ _ _ u u).2

variable [W.IsDense] (O : AuxNs5555 D η l G) (h : aux_sym_5591 p η l) (hG : aux_sym_8606 D η l j G)
include h hG
theorem aux_lem_8198 : AuxStruct273 (G.up (j + 1)) := (hG.zmod_lt_lem_8 h j.le_succ).1
theorem aux_eq_lem_1700 {a b : ℕ} (hab : a ≠ b) :
    O.G' (aux_sym_253 a) ⊞₂ O.G' (aux_sym_253 b) = O.aux_sym_8744 (G.up (j + 1) (aux_sym_7866 p j a) ⊞₂ G.up (j + 1) (aux_sym_7866 p j b)) :=
  (aux_eq_lem_11569 O h hG 1 hab).trans (by rw [aux_sym_2010, aux_eq_lem_14272 hab]; rfl)
theorem aux_lem_3968 {a b : aux_sym_7019 p j} (ha : zmodDef_53 a ≠ 0) (hb : zmodDef_53 b ≠ 0) : O.Z.AuxNs3975 (O.G' a ⊞₂ O.G' b) :=
  O.Z.aux_lem_11811.cone.box _ (O.aux_lem_7941 h hG ha) _ (O.aux_lem_7941 h hG hb)
theorem aux_eq_lem_3187 {L : aux_sym_1797 → ZMod (p ^ (j + 1))} (hL : AuxNs2909 L) : aux_sym_2804 (G.up (j + 1) L) ^ 2 = j * aux_sym_197 η :=
  hG.aux_sym_9005 h (hL.comp (zmod_lem_146 j.le_succ))
theorem eq_zero_of_zmod_lem_38 {L L' : aux_sym_1797 → ZMod (p ^ (j + 1))} (hL : AuxNs2909 (aux_sym_352 L L')) :
    aux_sym_6129 (G.up (j + 1) L) (G.up (j + 1) L') = 0 :=
  let ⟨u, u', i⟩ := aux_sym_3104.1 hL
  aux_eq_zero_lem_338 i ((aux_lem_8198 h hG).aux_sym_3123 L u) ((aux_lem_8198 h hG).eqv.aux_sym_35 u) ((aux_lem_8198 h hG).eqv.aux_sym_35 u')
theorem aux_eq_lem_7151 : aux_sym_2804 (O.G' (aux_sym_253 0) ⊞₂ O.G' (aux_sym_253 1)) ^ 2 = 2 * (j * aux_sym_197 η) := by
  rw [aux_eq_lem_1700 O h hG zero_ne_one, aux_sym_9635, aux_eq_lem_15214, aux_eq_lem_3187 h hG (aux_lem_10079 0).aux_sym_4795, aux_eq_lem_3187 h hG (aux_lem_10079 1).aux_sym_4795,
    eq_zero_of_zmod_lem_38 h hG (aux_lem_31127 zero_ne_one).aux_sym_4795]
  ring
theorem integral_lem_10 : aux_sym_2804 (auxDef_8028 O (aux_sym_253 0) (aux_sym_253 1)) ^ 2 =
    aux_sym_5292 η l ^ 2 * (2 * (j * aux_sym_197 η)) + ∫ μ, (aux_sym_18 η l μ * aux_sym_18 η l μ : ℝ) ∂measureEnnrealDef p := by
  rw [auxDef_8028, aux_eq_lem_15214, aux_eq_lem_14871, mul_pow, aux_eq_lem_7151 O h hG, ← aux_sym_2604 (O.Z.F _ _),
    O.Z.aux_eq_lem_7142 (aux_lem_4157 η l) (aux_lem_4157 η l) (aux_ne_zero_lem_203 0), O.aux_decl_3 h hG, aux_sym_1725,
    ((aux_lem_3968 O h hG (aux_ne_zero_lem_203 0) (aux_ne_zero_lem_203 1)).aux_sym_8338 (aux_lem_4157 η l)).1 _ (aux_ne_zero_lem_203 0)]
  ring
omit hG in
theorem integral_lem_20 : aux_sym_2804 (auxDef_13791 D η l j) ^ 2 =
    aux_sym_5292 η l ^ 2 * (2 * (j * aux_sym_197 η)) + ∫ μ, (aux_sym_18 η l μ * aux_sym_18 η l μ : ℝ) ∂measureEnnrealDef p := by
  have zero : aux_sym_5666 p 0 := aux_sym_5666.const 0
  rw [← aux_sym_2604, auxDef_13791, aux_sym_92, aux_sym_92, (aux_lem_18576 D (aux_sym_10382 (aux_lem_4157 η l)) (aux_sym_10382 zero)
    (aux_sym_10382 (aux_lem_4157 η l)) (aux_sym_10382 zero) (aux_lem_31127 zero_ne_one).aux_sym_4795).2, ← aux_sym_92, ← aux_sym_92,
    integral_of_zmod_nnreal_lem_2 h (aux_lem_4157 η l) (aux_lem_4157 η l) (aux_lem_10079 0).aux_sym_4795, integral_of_zmod_nnreal_lem_2 h zero zero (aux_lem_10079 1).aux_sym_4795]
  simp
  ring

theorem finsupp_lem_4 (g : aux_sym_2902 p j) (a : ℕ) : AuxNs1563 G g (Finsupp.single a (-1)) ((auxDef_9214 aux_sym_5913 g a).aux_sym_191 W) := by
  have := aux_lem_17804 h hG g (Finsupp.single a (-((1 : ℝ≥0) : ℝ)))
  rwa [aux_eq_lem_1237, one_smul] at this
omit [Fact p.Prime] [W.IsDense] h hG in
theorem aux_eq_lem_9645 (i : ℕ) : aux_sym_5458 (auxDef_3582 p j i) {0, 1} = aux_sym_5458 1 {0, 1} :=
  aux_eq_lem_8419 ((aux_ne_lem_69 i).2.2 0 (by omega) (by omega)) ((aux_ne_lem_69 i).2.2 1 (by omega) (by omega))
theorem finsupp_lem_30 (i : ℕ) : AuxNs1563 G (auxDef_3582 p j i) (Finsupp.single 0 (-1) + Finsupp.single 1 (-1))
    (auxDef_1906 W j (2 * i + 2) (2 * i + 3)) := by
  rw [← aux_eq_lem_7011, aux_eq_lem_13549 _ zero_ne_one]
  exact (finsupp_lem_4 h hG _ 0).box h hG (finsupp_lem_4 h hG _ 1)

variable {O} {h_step_12601 h_step_26546 : ℝ → ℝ≥0} {S : Set ℝ} {u : W.M.F}
theorem aux_lem_28853 (hu : AuxNs1563 G 1 (aux_sym_5783 {0, 1} (aux_sym_162 p l)) u) (i : ℕ) :
    AuxNs1563 G 1 (aux_sym_5783 {0, 1} (aux_sym_5292 η l)) (nnrealDef_220 j (aux_sym_153 η l) u i) := by
  refine aux_lem_23856 h hG (aux_eq_lem_9645 i) ?_
  have e : aux_sym_5783 {0, 1} (aux_sym_5292 η l) = aux_sym_5783 {0, 1} (aux_sym_162 p l) +
      (aux_sym_153 η l : ℝ) • (Finsupp.single 0 (-1) + Finsupp.single 1 (-1)) := by
    rw [finsupp_eq_of_nnreal_lem_3 zero_ne_one, finsupp_eq_of_nnreal_lem_3 zero_ne_one, aux_sym_7628 h, smul_add, add_add_add_comm]
    simp
  rw [e]
  exact (aux_lem_23856 h hG (aux_eq_lem_9645 i).symm hu).box h hG ((finsupp_lem_30 h hG i).smul h hG (aux_sym_153 η l))

theorem aux_decl_171 (hb : AuxNs2234 p η l h_step_12601 h_step_26546) (hS : MeasurableSet S) (hA : aux_sym_3054 η l ⊆ S)
    (hu : AuxStruct209 O (aux_sym_162 p l) (S.indicator h_step_12601) (S.indicator h_step_26546) u) (i : ℕ) :
    aux_sym_2804 (auxDef_8028 O (aux_sym_253 0) (aux_sym_253 1)) ^ 2 ≤ aux_sym_6129 (O.aux_sym_8744 (nnrealDef_220 j (aux_sym_153 η l) u i)) (auxDef_8028 O (aux_sym_253 0) (aux_sym_253 1)) := by
  have hψ := aux_lem_4157 (p := p) η l
  have g₀ := aux_lem_31127 (p := p) (j := j) zero_ne_one
  obtain ⟨u₀, u₁, ind⟩ := aux_sym_3104.1 g₀.aux_sym_4795
  have aux_sym_4773 := aux_lem_3968 O h hG (aux_ne_zero_lem_203 0) (aux_ne_zero_lem_203 1)
  set V := O.G' (aux_sym_253 0) ⊞₂ O.G' (aux_sym_253 1) with hV
  set ψ := O.Z.F (aux_sym_18 η l) (zmodDef_53 (aux_sym_253 0 : aux_sym_7019 p j)) with h_step_45523
  set n := auxDef_1906 W j (2 * i + 2) (2 * i + 3) with hn
  have n₁ : -(2 * (j * aux_sym_197 η)) ≤ aux_sym_6129 (O.aux_sym_8744 n) V := by
    rw [hV, aux_eq_lem_1700 O h hG zero_ne_one]
    refine le_trans (le_of_eq ?_) (aux_le_lem_5381 O _ _)
    have f₀ := (aux_lem_8198 h hG).eqv.aux_sym_35 u₀
    have f₁ := (aux_lem_8198 h hG).eqv.aux_sym_35 u₁
    have par : _ + _ = _ := aux_lem_2025 (W := W) (aux_lem_19688 (aux_lem_26292 i) (aux_lem_10403 (aux_lem_8198 h hG).eqv (aux_lem_8198 h hG).eqv g₀.aux_sym_4795))
    rw [aux_eq_lem_7011, (aux_lem_26292 i).top, aux_sym_876, aux_eq_lem_5648 g₀.aux_sym_4795 (f₀.mono (aux_sym_10186 _ _)) (f₁.mono (aux_sym_2975 _ _)),
      (aux_sym_9780 ind).1, aux_eq_lem_7479 ind (aux_lem_13361 u₀.1) (aux_sym_9660 u₀.1) (aux_sym_9660 u₁.1) f₁, aux_sym_7494,
      aux_eq_lem_7479 ind.symm (aux_lem_13361 u₁.1) (aux_sym_9660 u₁.1) (aux_sym_9660 u₀.1) f₀, (hG.zmod_lt_lem_8 h j.le_succ).2.2.2.2.1 _ u₀,
      (hG.zmod_lt_lem_8 h j.le_succ).2.2.2.2.1 _ u₁] at par
    rw [aux_sym_876]
    linarith
  have n₂ : -∫ μ, (aux_sym_18 η l μ : ℝ) ∂measureEnnrealDef p ≤ aux_sym_6129 (O.aux_sym_8744 n) ψ := by
    have m₀ := (O.aux_sym_127 h hG hψ (auxDef_3582 p j i) 0 0).2
    have m₁ := (O.aux_sym_127 h hG hψ (auxDef_3582 p j i) 1 0).2
    rw [(aux_ne_lem_69 i).2.2 0 (by omega) (by omega), O.aux_decl_3 h hG] at m₀ m₁
    rw [hn, ← aux_eq_lem_7011, aux_eq_lem_13549 _ zero_ne_one, AuxNs5555.aux_sym_8744,
      (dist_eq_lem_82 h hG O.T (aux_mem_lem_1884 (finsupp_lem_4 h hG _ 0)) (aux_mem_lem_1884 (finsupp_lem_4 h hG _ 1))).2.1, aux_sym_876]
    refine le_trans (le_of_eq ?_) (aux_lem_27896 _ _ _)
    rw [aux_sym_876, aux_sym_876 ψ, m₀, m₁]
    simp
  have c₁ : aux_sym_162 p l * (2 * (j * aux_sym_197 η)) ≤ aux_sym_6129 V (O.aux_sym_8744 u) := by
    rw [hu.aux_sym_8744]
    refine le_trans ?_ ((add_le_add le_rfl (aux_lem_27896 _ _ _)).trans (aux_lem_27896 _ _ _))
    rw [eq_of_nnreal_lem_359, aux_sym_2604, aux_eq_lem_7151 O h hG, (aux_sym_4773.aux_sym_8338 (hb.hp.aux_decl_155 hS)).1 _ (by simp),
      (aux_sym_4773.aux_sym_8338 (hb.hm.aux_decl_155 hS)).1 _ (by simp)]
    simp
  have c₂ : ∫ μ, (aux_sym_18 η l μ * aux_sym_18 η l μ : ℝ) ∂measureEnnrealDef p + aux_sym_153 η l * ∫ μ, (aux_sym_18 η l μ : ℝ) ∂measureEnnrealDef p ≤ aux_sym_6129 ψ (O.aux_sym_8744 u) := by
    rw [hu.aux_sym_8744]
    refine le_trans ?_ ((add_le_add le_rfl (aux_lem_27896 _ _ _)).trans (aux_lem_27896 _ _ _))
    have hd : (Finsupp.single 0 1 : auxDef_270 p) ≠ 0 := by simp
    have hθ : aux_sym_5666 p fun _ => aux_sym_153 η l := aux_sym_5666.const _
    have add := aux_lem_27896 (O.Z.F (aux_sym_18 η l) (Finsupp.single 0 1)) (O.Z.F (aux_sym_18 η l) (Finsupp.single 0 1))
      (O.Z.F (fun _ => aux_sym_153 η l) (Finsupp.single 0 1))
    rw [← O.Z.aux_sym_8892 hψ hθ hd, O.Z.aux_eq_lem_7142 hψ hψ hd, O.Z.aux_eq_lem_7142 hψ hθ hd, O.Z.aux_eq_lem_7142 hψ (hψ.add hθ) hd,
      integral_mul_const, mul_comm] at add
    rw [eq_of_nnreal_lem_359, aux_sym_876, h_step_45523, (aux_sym_4773.aux_sym_8338 hψ).1 _ (aux_ne_zero_lem_203 0), finsupp_eq_lem_118,
      O.Z.aux_eq_lem_7142 hψ (hb.hp.aux_decl_155 hS) hd, O.Z.aux_sym_2729 hψ (hb.hm.aux_decl_155 hS) (lin_indep_zmod_lem_8 zero_ne_one),
      mul_zero, zero_add, add_zero, ← O.aux_decl_3 h hG]
    refine add.trans_eq (integral_congr_ae ?_)
    filter_upwards [show Set.Ico (1 : ℝ) p ∈ ae O.Z.m from O.Z.aux_eq_zero_lem_292] with μ hμ
    rw [Pi.add_apply, NNReal.coe_add]
    linarith [hb.indicator_lem h hA hμ]
  rw [nnrealDef_220, AuxNs5555.aux_sym_8744, (dist_eq_lem_82 h hG O.T (aux_mem_lem_1884 (aux_lem_23856 h hG (aux_eq_lem_9645 i).symm hu.aux_sym_4902))
    (aux_mem_lem_1884 ((finsupp_lem_30 h hG i).smul h hG (aux_sym_153 η l)))).2.1, O.T.eq_of_nnreal_lem_456, integral_lem_10 O h hG, aux_sym_876]
  refine le_trans ?_ (aux_lem_27896 _ _ _)
  have b₁ := aux_lem_27896 (O.aux_sym_8744 u) (aux_sym_5292 η l • V) ψ
  have b₂ := aux_lem_27896 (O.aux_sym_8744 n) (aux_sym_5292 η l • V) ψ
  rw [eq_of_nnreal_lem_359] at b₁ b₂
  rw [eq_of_nnreal_lem_359, auxDef_8028, ← hV, ← h_step_45523, aux_sym_876 _ (O.aux_sym_8744 u), aux_sym_876 _ (O.aux_sym_8744 n)]
  rw [aux_sym_876] at c₁ c₂
  rw [aux_sym_7628 h, NNReal.coe_add] at c₁
  have r := (aux_sym_5292 η l).coe_nonneg
  have t := (aux_sym_153 η l).coe_nonneg
  linarith [mul_le_mul_of_nonneg_left c₁ r, mul_le_mul_of_nonneg_left b₂ t, mul_le_mul_of_nonneg_left n₂ t,
    mul_le_mul_of_nonneg_left n₁ (mul_nonneg t r)]

structure AuxNs6770 (O : AuxNs5555 D η l G) (u Φ : W.M.F) : Prop where
  aux_sym_1945 : Φ ∈ aux_sym_7765 G 1 {0, 1} (aux_sym_5292 η l)
  aux_sym_8744 : O.aux_sym_8744 Φ = auxDef_8028 O (aux_sym_253 0) (aux_sym_253 1)
  on : AuxNs6681 (aux_sym_1563 p j 0 1) Φ
  aux_sym_3679 : aux_sym_7087 (auxDef_1815 W j) Φ (auxDef_13791 D η l j)
  cut : aux_sym_34 (aux_sym_9334 p j 0 1) Φ → aux_sym_23 W (aux_sym_153 η l) u = Φ

theorem aux_lem_21994 (hb : AuxNs2234 p η l h_step_12601 h_step_26546) (hS : MeasurableSet S) (hA : aux_sym_3054 η l ⊆ S)
    (hu : AuxStruct209 O (aux_sym_162 p l) (S.indicator h_step_12601) (S.indicator h_step_26546) u) : ∃ Φ, AuxNs6770 O u Φ := by
  have hp : 3 ≤ p := by linarith [h.aux_sym_9678]
  have aux_sym_8338 := fun {a} (ha : aux_sym_5666 p a) => aux_sym_10382 (η := η) (l := l) (j := j) (ϱ := aux_sym_162 p l) ha
  obtain ⟨C, up⟩ := aux_decl_293 D hp (aux_sym_8338 (hb.hp.aux_decl_155 hS)) (aux_sym_8338 (hb.hm.aux_decl_155 hS)) (aux_sym_153 η l) hu.fix hu.aux_sym_3679
    (ξ := auxDef_13791 D η l j) (by
      rw [auxDef_13791, aux_sym_92, aux_sym_92]
      congr 1
      · exact aux_eq_lem_1282 D (aux_sym_10382 (aux_lem_4157 η l))
          (fun i => (aux_sym_8338 (hb.hp.aux_decl_155 hS) i).aux_sym_60 measurable_const)
          (fun i hi μ hμ => (hb.aux_sym_233 h hA hi hμ).1.symm) (aux_lem_10079 0).aux_sym_4795
      · exact aux_eq_lem_1282 D (aux_sym_10382 (aux_sym_5666.const 0))
          (fun i => (aux_sym_8338 (hb.hm.aux_decl_155 hS) i).aux_sym_60 measurable_const)
          (fun i hi μ hμ => (hb.aux_sym_233 h hA hi hμ).2.symm) (aux_lem_10079 1).aux_sym_4795)
  set aux_sym_444 := auxDef_8028 O (aux_sym_253 0) (aux_sym_253 1)
  set β : ℕ → ℕ → W.M.F := fun m N => aux_sym_2528 (fun i => nnrealDef_220 j (aux_sym_153 η l) u (m + i)) N with hβ
  choose r r₀ r₁ r₂ using up
  have aux_sym_4902 : ∀ m N, AuxNs1563 G 1 (aux_sym_5783 {0, 1} (aux_sym_5292 η l)) (β m N) := fun m N =>
    AuxNs1563.aux_sym_5596 h hG (fun i => aux_lem_28853 h hG hu.aux_sym_4902 (m + i)) N
  have low : ∀ m N, aux_sym_2804 aux_sym_444 ^ 2 ≤ aux_sym_6129 (O.aux_sym_8744 (β m N)) aux_sym_444 := fun m N => by
    rw [hβ, AuxNs5555.aux_sym_8744, aux_eq_lem_7815 h hG O.T fun i => aux_mem_lem_1884 (aux_lem_28853 h hG hu.aux_sym_4902 (m + i))]
    exact aux_le_lem_4035 (fun i => aux_decl_171 h hG hb hS hA hu (m + i)) N
  have aux_sym_6827 : ∀ m N, dist (O.aux_sym_8744 (β m N)) aux_sym_444 ^ 2 + r m N ^ 2 ≤ C / (N + 1) := fun m N => by
    have := r₁ m N
    rw [integral_lem_20 h, ← integral_lem_10 O h hG] at this
    rw [dist_lem, aux_sym_9635]
    linarith [low m N]
  have ε : Tendsto (fun N : ℕ => √(C / (N + 1))) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat C |>.comp (tendsto_add_atTop_nat 1)).sqrt
  have h_step_21 : ∀ m, Tendsto (fun N => O.aux_sym_8744 (β m N)) atTop (𝓝 aux_sym_444) := fun m => tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun N => Real.le_sqrt_of_sq_le (by nlinarith [aux_sym_6827 m N])) ε)
  have iso : ∀ {x y}, x ∈ auxDef_14229 G 1 → y ∈ auxDef_14229 G 1 → dist (O.aux_sym_8744 x) (O.aux_sym_8744 y) = dist x y := fun hx hy =>
    (dist_eq_lem_82 h hG O.T hx hy).1
  obtain ⟨Φ, lim⟩ : ∃ Φ, Tendsto (β 0) atTop (𝓝 Φ) := by
    refine cauchySeq_tendsto_of_complete ?_
    have := (h_step_21 0).cauchySeq
    rw [Metric.cauchySeq_iff] at this ⊢
    simpa only [iso (aux_mem_lem_1884 (aux_sym_4902 0 _)) (aux_mem_lem_1884 (aux_sym_4902 0 _))] using this
  have aux_sym_1945 : Φ ∈ aux_sym_7765 G 1 {0, 1} (aux_sym_5292 η l) := mem_closure_of_tendsto lim (Eventually.of_forall (aux_sym_4902 0))
  have aux_sym_8744 : O.aux_sym_8744 Φ = aux_sym_444 := by
    refine tendsto_nhds_unique (tendsto_iff_dist_tendsto_zero.2 ?_) (h_step_21 0)
    simpa only [iso (aux_mem_lem_1884 (aux_sym_4902 0 _)) (aux_sym_7765.aux_mem_lem_920 aux_sym_1945)] using tendsto_iff_dist_tendsto_zero.1 lim
  have lim' : ∀ m, Tendsto (β m) atTop (𝓝 Φ) := fun m => tendsto_iff_dist_tendsto_zero.2 (by
    simpa only [← aux_sym_8744, iso (aux_mem_lem_1884 (aux_sym_4902 m _)) (aux_sym_7765.aux_mem_lem_920 aux_sym_1945)] using tendsto_iff_dist_tendsto_zero.1 (h_step_21 m))
  have on : AuxNs6681 (aux_sym_1563 p j 0 1) Φ := fun γ I hγ hd => by
    obtain ⟨m, hm⟩ := aux_lem_3416 (p := p) (j := j) I
    refine (aux_eq_lem_13789 {γ}).2.mem_of_tendsto (lim' m) (Eventually.of_forall fun N => ?_) γ rfl
    refine (dist_finset_le_lem_4 _ N).2.2.2 _ ((aux_eq_lem_13789 {γ}).1.aux_sym_571 (aux_eq_lem_13789 {γ}).2) fun i _ _ e => ?_
    exact e ▸ of_nnreal_lem_148 hu.fix _ (m + i) γ I hγ (Finset.disjoint_union_left.2 ⟨hd, hm _ (by omega)⟩)
  refine ⟨Φ, aux_sym_1945, aux_sym_8744, on, le_antisymm ?_ (aux_le_lem_8617 _ _ _), fun fix => ?_⟩
  · have t₁ := tendsto_iff_dist_tendsto_zero.1 lim
    have t₂ : Tendsto (r 0) atTop (𝓝 0) :=
      squeeze_zero (r₀ 0) (fun N => Real.le_sqrt_of_sq_le (by nlinarith [aux_sym_6827 0 N])) ε
    refine ge_of_tendsto' (by simpa using (t₁.add t₂).add ε) fun N => ?_
    rw [dist_comm]
    exact r₂ 0 N Φ on
  · have pr : ∀ i, aux_sym_23 W (aux_sym_153 η l) u = aux_decl_921 (aux_sym_9334 p j 0 1) (nnrealDef_220 j (aux_sym_153 η l) u i) := fun i => by
      rw [aux_eq_lem_11924 (aux_lem_26292 i) hu.fix, aux_eq_lem_7011, nnrealDef_220]
    have cone := aux_lem_5172 (X := W.M.F) (aux_sym_9334 p j 0 1)
    have h₁ : aux_sym_2804 (aux_sym_23 W (aux_sym_153 η l) u) ^ 2 ≤ aux_sym_6129 Φ (aux_sym_23 W (aux_sym_153 η l) u) :=
      le_of_tendsto_nhds_lem_24 lim fun N => aux_le_lem_4035 (fun i => by rw [pr (0 + i)]; exact (dist_le_lem_121 cone.1 cone.2 _).2.1.ge) N
    have h₂ := (dist_le_lem_121 cone.1 cone.2 (nnrealDef_220 j (aux_sym_153 η l) u 0)).2.2.2.2 Φ fix
    have h₃ := aux_decl_171 h hG hb hS hA hu 0
    rw [← aux_decl_921, ← pr 0] at h₂
    rw [show auxDef_8028 O (aux_sym_253 0) (aux_sym_253 1) = O.aux_sym_8744 Φ from aux_sym_8744.symm, aux_sym_9635,
      (dist_eq_lem_82 h hG O.T (aux_mem_lem_1884 (aux_lem_28853 h hG hu.aux_sym_4902 0)) (aux_sym_7765.aux_mem_lem_920 aux_sym_1945)).2.2] at h₃
    have h₄ := dist_lem Φ (aux_sym_23 W (aux_sym_153 η l) u)
    exact (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _)))).symm

end aux_sym_4249.aux_sym_1256.AuxNs2796
