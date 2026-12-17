module

public import Proofs.Measure.MeasurableMeasureMatrixEq11

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs2796
export _root_.aux_sym_4249.aux_sym_1256.AuxNs2796 (aux_eq_zero_lem_9)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs2796
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (aux_sym_23 aux_eq_lem_11924)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs2796
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256 _root_.aux_sym_4249.aux_sym_1256.AuxNs2796
open aux_sym_10020 AuxNs355
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {j : ℕ} {η l : ℝ} {D : AuxNs413 W} {G : aux_sym_6687 W j}

section Cone
variable {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {u : ℕ → X} {x z : X} {c : ℝ}
theorem aux_le_lem_4035 (h : ∀ i, c ≤ aux_sym_6129 (u i) z) (N : ℕ) : c ≤ aux_sym_6129 (aux_sym_2528 u N) z := by
  refine le_trans ?_ ((dist_finset_le_lem_4 u N).1 z)
  rw [le_div_iff₀ (by positivity)]
  calc c * (N + 1) = ∑ _i ∈ Finset.range (N + 1), c := by simp; ring
    _ ≤ _ := Finset.sum_le_sum fun i _ => h i
omit [AuxNs355 X] in
theorem le_of_tendsto_nhds_lem_24 (lim : Tendsto u atTop (𝓝 x)) (h : ∀ i, c ≤ aux_sym_6129 (u i) z) : c ≤ aux_sym_6129 x z := by
  have hc : Continuous fun y : X => aux_sym_6129 y z := by unfold aux_sym_6129 aux_sym_2804; fun_prop
  exact ge_of_tendsto ((hc.tendsto x).comp lim) (Eventually.of_forall h)
end Cone

def auxDef_8028 (O : AuxNs5555 D η l G) (a b : aux_sym_7019 p j) : O.T.N.F :=
  aux_sym_5292 η l • (O.G' a ⊞₂ O.G' b) ⊞₂ O.Z.F (aux_sym_18 η l) (zmodDef_53 a)
def auxDef_13791 (D : AuxNs413 W) (η l : ℝ) (j : ℕ) : W.M.F :=
  aux_sym_92 D η l j (aux_sym_5292 η l) (aux_sym_18 η l) (aux_sym_7866 p j 0) ⊞₂ aux_sym_92 D η l j (aux_sym_5292 η l) 0 (aux_sym_7866 p j 1)

theorem aux_le_lem_5381 (O : AuxNs5555 D η l G) (u u' : W.M.F) : aux_sym_6129 u u' ≤ aux_sym_6129 (O.aux_sym_8744 u) (O.aux_sym_8744 u') :=
  O.T.aux_sym_8744.aux_le_lem_6218 u u'
theorem aux_sym_9635 (O : AuxNs5555 D η l G) (u : W.M.F) : aux_sym_2804 (O.aux_sym_8744 u) = aux_sym_2804 u :=
  O.T.aux_sym_8744.aux_eq_lem_13179 u
variable [W.IsDense] (O : AuxNs5555 D η l G) (h : aux_sym_5591 p η l) (hG : aux_sym_8606 D η l j G)
include h hG
theorem aux_lem_8198 : AuxStruct273 (G.up (j + 1)) :=
  (hG.zmod_lt_lem_8 h j.le_succ).1
theorem aux_eq_lem_1700 {a b : ℕ} (hab : a ≠ b) :
    O.G' (aux_sym_253 a) ⊞₂ O.G' (aux_sym_253 b) = O.aux_sym_8744 (G.up (j + 1) (aux_sym_7866 p j a) ⊞₂ G.up (j + 1) (aux_sym_7866 p j b)) := by
  have e := aux_eq_lem_11569 O h hG 1 hab
  rw [aux_sym_2010, aux_eq_lem_14272 hab] at e
  exact e
theorem aux_lem_3968 {a b : aux_sym_7019 p j} (ha : zmodDef_53 a ≠ 0) (hb : zmodDef_53 b ≠ 0) : O.Z.AuxNs3975
    (O.G' a ⊞₂ O.G' b) := by
  exact O.Z.aux_lem_11811.cone.box _ (O.aux_lem_7941 h hG ha) _ (O.aux_lem_7941 h hG hb)
theorem aux_eq_lem_3187 {L : aux_sym_1797 → ZMod (p ^ (j + 1))} (hL : AuxNs2909 L) : aux_sym_2804 (G.up (j + 1) L) ^ 2 = j * aux_sym_197 η :=
    by
  rw [aux_sym_6687.up]
  exact hG.aux_sym_9005 h (hL.comp (zmod_lem_146 j.le_succ))
theorem eq_zero_of_zmod_lem_38 {L L' : aux_sym_1797 → ZMod (p ^ (j + 1))} (hL : AuxNs2909 (aux_sym_352 L L')) :
    aux_sym_6129 (G.up (j + 1) L) (G.up (j + 1) L') = 0 := by
  obtain ⟨u₁, aux_sym_2424, ind⟩ := aux_sym_3104.1 hL
  have n := aux_lem_8198 h hG
  exact aux_eq_zero_lem_338 ind (n.aux_sym_3123 _ u₁) (n.eqv.aux_sym_35 u₁) (n.eqv.aux_sym_35 aux_sym_2424)
theorem aux_eq_lem_7151 : aux_sym_2804 (O.G' (aux_sym_253 0) ⊞₂ O.G' (aux_sym_253 1)) ^ 2 = 2 * (j * aux_sym_197 η) := by
  have u := (aux_lem_31127 (p := p) (j := j) zero_ne_one).aux_sym_4795
  rw [aux_eq_lem_1700 O h hG zero_ne_one, aux_sym_9635, aux_eq_lem_15214, aux_eq_lem_3187 h hG (aux_sym_3104.1 u).1,
      aux_eq_lem_3187 h hG (aux_sym_3104.1 u).2.1,
    eq_zero_of_zmod_lem_38 h hG u]
  ring
theorem integral_lem_10 : aux_sym_2804 (auxDef_8028 O (aux_sym_253 0) (aux_sym_253 1)) ^ 2 =
    aux_sym_5292 η l ^ 2 * (2 * (j * aux_sym_197 η)) + ∫ μ, (aux_sym_18 η l μ * aux_sym_18 η l μ : ℝ) ∂measureEnnrealDef p := by
  have hψ := aux_lem_4157 (p := p) η l
  have k := ((O.Z.aux_lem_11811.cone.smul (aux_sym_5292 η l) _
    (aux_lem_3968 O h hG (aux_ne_zero_lem_203 (p := p) (j := j) 0) (aux_ne_zero_lem_203 (p := p) (j :=
        j) 1))).aux_sym_8338 hψ).1 _ (aux_ne_zero_lem_203 (p := p) (j := j) 0)
  rw [auxDef_8028, aux_eq_lem_15214, k, aux_eq_lem_14871, mul_pow, aux_eq_lem_7151 O h hG, ← aux_sym_2604,
      O.Z.aux_eq_lem_7142 hψ hψ (aux_ne_zero_lem_203 (p := p) (j := j) 0), O.aux_decl_3 h hG]
  ring
omit hG in
theorem integral_lem_20 : aux_sym_2804 (auxDef_13791 D η l j) ^ 2 =
    aux_sym_5292 η l ^ 2 * (2 * (j * aux_sym_197 η)) + ∫ μ, (aux_sym_18 η l μ * aux_sym_18 η l μ : ℝ) ∂measureEnnrealDef p := by
  obtain ⟨u₀, u₁, ind⟩ := aux_sym_3104.1 (aux_lem_31127 (p := p) (j := j) zero_ne_one).aux_sym_4795
  have hψ := aux_lem_4157 (p := p) η l
  have h0 : aux_sym_5666 p (0 : ℝ → ℝ≥0) := aux_sym_5666.const 0
  have aux_sym_4 : AuxStruct273 (aux_sym_92 D η l j (aux_sym_5292 η l) (aux_sym_18 η l)) := of_nnreal_lem_153 fun i => aux_sym_10382 hψ i
  have aux_sym_6050 : AuxStruct273 (aux_sym_92 D η l j (aux_sym_5292 η l) 0) := of_nnreal_lem_153 fun i => aux_sym_10382 h0 i
  rw [auxDef_13791, aux_eq_lem_15214, ← aux_sym_2604, ← aux_sym_2604, integral_of_zmod_nnreal_lem_2 h hψ hψ u₀, integral_of_zmod_nnreal_lem_2 h h0 h0 u₁,
    aux_eq_zero_lem_338 ind (aux_sym_4.aux_sym_3123 _ u₀) (aux_sym_4.eqv.aux_sym_35 u₀) (aux_sym_6050.eqv.aux_sym_35 u₁)]
  simp only [Pi.zero_apply, NNReal.coe_zero, mul_zero, MeasureTheory.integral_zero]
  ring
theorem finsupp_lem_4 (g : aux_sym_2902 p j) (a : ℕ) : AuxNs1563 G g (Finsupp.single a (-1)) ((auxDef_9214 aux_sym_5913 g a).aux_sym_191 W) := by
  have e := aux_lem_17804 h hG g (Finsupp.single a (-((1 : ℝ≥0) : ℝ)))
  rw [aux_eq_lem_1237, one_smul] at e
  simpa using e
omit [Fact p.Prime] [W.IsDense] h hG in
theorem aux_eq_lem_9645 (i : ℕ) : aux_sym_5458 (auxDef_3582 p j i) {0, 1} = aux_sym_5458 1 {0, 1} := by
  have e := (aux_ne_lem_69 (p := p) (j := j) i).2.2
  exact aux_eq_lem_8419 (e 0 (by omega) (by omega)) (e 1 (by omega) (by omega))
theorem finsupp_lem_30 (i : ℕ) : AuxNs1563 G (auxDef_3582 p j i) (Finsupp.single 0 (-1) + Finsupp.single 1 (-1))
    (auxDef_1906 W j (2 * i + 2) (2 * i + 3)) := by
  rw [← aux_eq_lem_7011, aux_eq_lem_13549 _ zero_ne_one]
  exact (finsupp_lem_4 h hG _ 0).box h hG (finsupp_lem_4 h hG _ 1)
variable {O} {h_step_12601 h_step_26546 : ℝ → ℝ≥0} {S : Set ℝ} {u : W.M.F}
theorem aux_lem_28853 (hu : AuxNs1563 G 1 (aux_sym_5783 {0, 1} (aux_sym_162 p l)) u) (i : ℕ) :
    AuxNs1563 G 1 (aux_sym_5783 {0, 1} (aux_sym_5292 η l)) (nnrealDef_220 j (aux_sym_153 η l) u i) := by
  have hb := (aux_lem_23856 h hG (aux_eq_lem_9645 i).symm hu).box h hG ((finsupp_lem_30 h hG i).smul h hG (aux_sym_153 η l))
  unfold nnrealDef_220
  refine aux_lem_23856 h hG (aux_eq_lem_9645 i) ?_
  convert hb using 1
  rw [finsupp_eq_of_nnreal_lem_3 zero_ne_one, finsupp_eq_of_nnreal_lem_3 zero_ne_one, aux_sym_7628 h]
  ext k
  simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul,
      NNReal.coe_add]
  split_ifs <;> ring
theorem aux_decl_171 (hb : AuxNs2234 p η l h_step_12601 h_step_26546) (hS : MeasurableSet S) (hA : aux_sym_3054 η l ⊆ S)
    (hu : AuxStruct209 O (aux_sym_162 p l) (S.indicator h_step_12601) (S.indicator h_step_26546) u) (i : ℕ) :
    aux_sym_2804 (auxDef_8028 O (aux_sym_253 0) (aux_sym_253 1)) ^ 2 ≤ aux_sym_6129 (O.aux_sym_8744 (nnrealDef_220 j (aux_sym_153 η l) u i)) (auxDef_8028 O (aux_sym_253 0) (aux_sym_253 1)) := by
  set g := auxDef_3582 p j i
  set n : ℕ → W.M.F := fun k => (auxDef_9214 aux_sym_5913 g k).aux_sym_191 W
  set θ := aux_sym_153 η l
  have hψ := aux_lem_4157 (p := p) η l
  have ha := hb.hp.aux_decl_155 hS
  have ha' := hb.hm.aux_decl_155 hS
  have e0 := aux_ne_zero_lem_203 (p := p) (j := j) 0
  have e1 := aux_ne_zero_lem_203 (p := p) (j := j) 1
  have sup : ∀ x y z : O.T.N.F, aux_sym_6129 x z + aux_sym_6129 y z ≤ aux_sym_6129 (x ⊞₂ y) z := fun x y z => by
    simpa only [aux_sym_876 _ z] using aux_lem_27896 z x y
  have aux_sym_1412 : ∀ k, n k ∈ auxDef_14229 G g := fun k => aux_mem_lem_1884 (finsupp_lem_4 h hG g k)
  have aux_sym_3946 : O.aux_sym_8744 (nnrealDef_220 j θ u i) = O.aux_sym_8744 u ⊞₂ θ • (O.aux_sym_8744 (n 0) ⊞₂ O.aux_sym_8744 (n 1)) := by
    have a : O.aux_sym_8744 (nnrealDef_220 j θ u i) = O.aux_sym_8744 u ⊞₂ O.aux_sym_8744 (θ • auxDef_1906 W j (2 * i + 2) (2 * i + 3)) :=
      (dist_eq_lem_82 h hG O.T (aux_mem_lem_1884 (aux_lem_23856 h hG (aux_eq_lem_9645 i).symm hu.aux_sym_4902))
        (aux_mem_lem_1884 ((finsupp_lem_30 h hG i).smul h hG θ))).2.1
    have b : O.aux_sym_8744 (auxDef_1906 W j (2 * i + 2) (2 * i + 3)) = O.aux_sym_8744 (n 0) ⊞₂ O.aux_sym_8744 (n 1) := by
      rw [← aux_eq_lem_7011, aux_eq_lem_13549 _ zero_ne_one]; exact (dist_eq_lem_82 h hG O.T (aux_sym_1412 0) (aux_sym_1412 1)).2.1
    rw [a, ← b]; exact congrArg _ (O.T.aux_sym_8744.eq_of_nnreal_lem_300 _ _)
  have h_step_419 : ∀ k m, m < 2 → aux_sym_6129 (O.aux_sym_8744 (n k)) (O.G' (aux_sym_253 m)) = if k = m then -(j * aux_sym_197 η) else 0 := by
    intro k m hm
    have aux_sym_2756 := aux_ne_zero_lem_581 g m
    have on : ∀ {x : W.M.F},
        aux_sym_34 (aux_sym_9634 (aux_sym_53 g m)) x → (auxDef_9214 aux_sym_5913 g m).aux_sym_7508 x := fun hx => hx.on (aux_lem_1318 g m).ge
    have h_step_19418 := on ((aux_lem_8198 h hG).eqv.aux_sym_35 (aux_lem_17204 aux_sym_2756))
    rw [← (aux_ne_lem_69 i).2.2 m (by omega) (by omega), aux_sym_876]
    refine ((dist_eq_lem_82 h hG O.T (aux_mem_lem_1884 (AuxNs5555.nnreal_finsupp_lem h hG g m)) (aux_sym_1412 k)).2.2).trans ?_
    split_ifs with aux_sym_9143
    · subst aux_sym_9143
      have e := AuxNs1518.aux_lem_18391 h hG g k
      rw [(AuxNs1518.aux_lem_10161 (on ((hG.aux_lem_32039 h).eqv.aux_sym_35 (aux_lem_17204 aux_sym_2756)))).aux_lem_27896 (AuxNs1518.aux_eq_zero_lem_812 _)
        (AuxNs1518.aux_lem_10161 h_step_19418), aux_sym_876 _ (aux_sym_7783 _ _ _ _ _), (hG.nnreal_eq_zero_lem_8 h (aux_lem_17204 aux_sym_2756)).2.1] at e
      linarith
    refine aux_sym_9868 ((aux_lem_8198 h hG).aux_sym_3123 _ (aux_lem_17204 aux_sym_2756)) h_step_19418 ?_
    simp only [aux_sym_788.aux_sym_10349, n, auxDef_9214, aux_sym_788.aux_sym_191, inv_smul_smul]
    refine (of_finset_lem_247 (aux_sym_1917.aux_lem_19386 le_top) : AuxNs6681 _ (finsetDef_215 W _)).aux_sym_90
        (Finset.disjoint_singleton.2 fun e => ?_)
    exact aux_sym_9143 (aux_sym_5913.injective (congrArg Prod.snd e : aux_sym_5913 m = aux_sym_5913 k)).symm
  have ms : ∀ k, aux_sym_6129 (O.aux_sym_8744 (n k)) (O.Z.F (aux_sym_18 η l) (zmodDef_53 (aux_sym_253 0 : aux_sym_7019 p j))) =
      -(if k = 0 then ∫ μ, (aux_sym_18 η l μ : ℝ) ∂O.Z.m else 0) := fun k => by
    rw [← (aux_ne_lem_69 i).2.2 0 (by omega) (by omega)]; exact (O.aux_sym_127 h hG hψ _ k 0).2
  have aux_sym_9048 := aux_lem_3968 O h hG e0 e1
  have aux_sym_1632 : ∀ {γ}, aux_sym_5666 p γ → ∀ {d : auxDef_270 p},
      d ≠ 0 → aux_sym_6129 (O.Z.F γ d) (O.G' (aux_sym_253 0) ⊞₂ O.G' (aux_sym_253 1)) = 0 :=
    fun hγ _ hd => (aux_sym_876 _ _).trans ((aux_sym_9048.aux_sym_8338 hγ).1 _ hd)
  have aux_sym_9835 := hu.aux_sym_8744
  rw [← finsupp_eq_lem_118, ← finsupp_eq_lem_118] at aux_sym_9835
  have ind := lin_indep_zmod_lem_8 (p := p) (one_ne_zero : (1 : ℕ) ≠ 0)
  rw [← finsupp_eq_lem_118 (p := p) (j := j) 0, ← finsupp_eq_lem_118 (p := p) (j := j) 1] at ind
  have bV : aux_sym_162 p l * aux_sym_5292 η l * (2 * (j * aux_sym_197 η)) ≤
      aux_sym_6129 (O.aux_sym_8744 u) (aux_sym_5292 η l • (O.G' (aux_sym_253 0) ⊞₂ O.G' (aux_sym_253 1))) := by
    rw [aux_sym_9835]
    refine le_trans ?_ (sup _ _ _)
    refine le_trans ?_ (add_le_add le_rfl (sup _ _ _))
    rw [aux_sym_3973, aux_sym_2604, aux_eq_lem_7151 O h hG, eq_of_nnreal_lem_359, eq_of_nnreal_lem_359, aux_sym_1632 ha e0, aux_sym_1632 ha' e1]
    simp
  have aux_sym_6110 : ∫ μ, (S.indicator h_step_12601 μ * aux_sym_18 η l μ : ℝ) ∂O.Z.m ≤
      aux_sym_6129 (O.aux_sym_8744 u) (O.Z.F (aux_sym_18 η l) (zmodDef_53 (aux_sym_253 0 : aux_sym_7019 p j))) := by
    rw [aux_sym_9835]
    refine le_trans ?_ (sup _ _ _)
    refine le_trans ?_ (add_le_add le_rfl (sup _ _ _))
    rw [aux_sym_1725, aux_sym_876 _ (O.Z.F (aux_sym_18 η l) _), aux_sym_1632 hψ e0, O.Z.aux_eq_lem_7142 ha hψ e0,
        O.Z.aux_sym_2729 ha' hψ ind]
    simp
  have bN : ∀ k, aux_sym_5292 η l * ((if k = 0 then -(j * aux_sym_197 η) else 0) + if k = 1 then -(j * aux_sym_197 η) else 0) -
      (if k = 0 then ∫ μ,
          (aux_sym_18 η l μ : ℝ) ∂O.Z.m else 0) ≤ aux_sym_6129 (O.aux_sym_8744 (n k)) (auxDef_8028 O (aux_sym_253 0) (aux_sym_253 1)) := fun k => by
    refine le_trans ?_ (aux_lem_27896 _ _ _)
    rw [eq_of_nnreal_lem_359, ms k, ← h_step_419 k 0 (by norm_num), ← h_step_419 k 1 (by norm_num)]
    have := aux_lem_27896 (O.aux_sym_8744 (n k)) (O.G' (aux_sym_253 0)) (O.G' (aux_sym_253 1))
    have := (aux_sym_5292 η l).coe_nonneg
    nlinarith
  have hm : O.Z.m (Set.Ico 1 (p : ℝ))ᶜ = 0 := O.Z.aux_eq_zero_lem_292
  have hint : ∫ μ, (S.indicator h_step_12601 μ * aux_sym_18 η l μ : ℝ) ∂O.Z.m =
      ∫ μ, (aux_sym_18 η l μ * aux_sym_18 η l μ : ℝ) ∂O.Z.m + θ * ∫ μ, (aux_sym_18 η l μ : ℝ) ∂O.Z.m := by
    rw [← integral_const_mul, ← integral_add (by simpa using (hψ.mul hψ).integrable_lem hm)
      ((hψ.integrable_lem hm).const_mul _)]
    refine integral_congr_ae ?_
    filter_upwards [show ∀ᵐ μ ∂O.Z.m, μ ∈ Set.Ico 1 (p : ℝ) by rw [ae_iff]; exact hm] with μ hμ
    exact hb.indicator_lem h hA hμ
  have h_step_47648 := integral_lem_10 O h hG
  rw [← O.aux_decl_3 h hG] at h_step_47648
  have aux_sym_3389 := bN 0
  have aux_sym_8407 := bN 1
  simp only [if_true, if_false, one_ne_zero, zero_ne_one, zero_add, add_zero] at aux_sym_3389 aux_sym_8407
  have h_step_1057 := mul_le_mul_of_nonneg_left (le_trans (add_le_add aux_sym_3389 aux_sym_8407) (sup _ _ _)) θ.coe_nonneg
  rw [aux_sym_3946]
  refine le_trans ?_ (sup _ _ _)
  rw [aux_sym_1725]
  have bu : _ ≤ aux_sym_6129 (O.aux_sym_8744 u) (auxDef_8028 O (aux_sym_253 0) (aux_sym_253 1)) := le_trans (add_le_add bV aux_sym_6110) (aux_lem_27896 _ _ _)
  rw [show ((aux_sym_162 p l : ℝ≥0) : ℝ) = aux_sym_5292 η l + θ by rw [aux_sym_7628 h, NNReal.coe_add], hint] at bu
  rw [h_step_47648]
  ring_nf at bu h_step_1057 ⊢
  linarith
structure AuxNs6770 (O : AuxNs5555 D η l G) (u Φ : W.M.F) : Prop where
  aux_sym_1945 : Φ ∈ aux_sym_7765 G 1 {0, 1} (aux_sym_5292 η l)
  aux_sym_8744 : O.aux_sym_8744 Φ = auxDef_8028 O (aux_sym_253 0) (aux_sym_253 1)
  on : AuxNs6681 (aux_sym_1563 p j 0 1) Φ
  aux_sym_3679 : aux_sym_7087 (auxDef_1815 W j) Φ (auxDef_13791 D η l j)
  cut : aux_sym_34 (aux_sym_9334 p j 0 1) Φ → aux_sym_23 W (aux_sym_153 η l) u = Φ

theorem aux_lem_21994 (hb : AuxNs2234 p η l h_step_12601 h_step_26546) (hS : MeasurableSet S) (hA : aux_sym_3054 η l ⊆ S)
    (hu : AuxStruct209 O (aux_sym_162 p l) (S.indicator h_step_12601) (S.indicator h_step_26546) u) : ∃ Φ, AuxNs6770 O u Φ := by
  have hψ := aux_lem_4157 (p := p) η l
  have ha := hb.hp.aux_decl_155 hS
  have ha' := hb.hm.aux_decl_155 hS
  obtain ⟨u₀, u₁, -⟩ := aux_sym_3104.1 (aux_lem_31127 (p := p) (j := j) zero_ne_one).aux_sym_4795
  obtain ⟨C,
      hC⟩ := aux_decl_293 D (by linarith [h.aux_sym_9678]) (aux_sym_10382 ha) (aux_sym_10382 ha')
          (aux_sym_153 η l) hu.fix
    hu.aux_sym_3679 (ξ := auxDef_13791 D η l j) (by
      rw [auxDef_13791, aux_sym_92, aux_sym_92]
      congr 1
      · exact aux_eq_lem_1282 D (aux_sym_10382 hψ) (fun i =>
          (aux_sym_10382 ha i).aux_sym_60 measurable_const)
          (fun i hi μ hμ => (hb.aux_sym_233 h hA hi hμ).1.symm) u₀
      · exact aux_eq_lem_1282 D (aux_sym_10382 (aux_sym_5666.const 0)) (fun i => (aux_sym_10382 ha' i).aux_sym_60
          measurable_const) (fun i hi μ hμ => (hb.aux_sym_233 h hA hi hμ).2.symm) u₁)
  set ξ := auxDef_8028 O (aux_sym_253 0) (aux_sym_253 1)
  set v := nnrealDef_220 j (aux_sym_153 η l) u with aux_sym_6589
  set b : ℕ → ℕ → W.M.F := fun m N => aux_sym_2528 (fun i => v (m + i)) N
  set δ : ℕ → ℝ := fun N => √(C / (N + 1))
  have aux_sym_9404 : ∀ m N, AuxNs1563 G 1 (aux_sym_5783 {0, 1} (aux_sym_5292 η l)) (b m N) :=
    fun m N => AuxNs1563.aux_sym_5596 h hG (fun i => aux_lem_28853 h hG hu.aux_sym_4902 (m + i)) N
  have e : ∀ {X : Type} [MetricSpace X] [aux_sym_10020 X] (x y : X),
      dist x y ^ 2 = aux_sym_2804 x ^ 2 + aux_sym_2804 y ^ 2 - 2 * aux_sym_6129 x y :=
    fun x y => by unfold aux_sym_6129; ring
  have key : ∀ m N, dist (O.aux_sym_8744 (b m N)) ξ ≤ δ N ∧
      ∀ z, AuxNs6681 (aux_sym_1563 p j 0 1) z → distNnrealIInfDef (auxDef_1815 W j) z (auxDef_13791 D η l j) ≤ dist (b m N) z + 2 * δ N :=
          by
    intro m N
    obtain ⟨r, -, hr, hx⟩ := hC m N
    have lo : aux_sym_2804 ξ ^ 2 ≤ aux_sym_6129 (O.aux_sym_8744 (b m N)) ξ := by
      show _ ≤ aux_sym_6129 (O.T.aux_sym_8744.aux_sym_4638 (aux_sym_2528 (fun i => nnrealDef_220 j (aux_sym_153 η l) u (m + i)) N)) _
      rw [aux_eq_lem_7815 h hG O.T (fun i => aux_mem_lem_1884 (aux_lem_28853 h hG hu.aux_sym_4902 (m + i)))]
      exact aux_le_lem_4035 (fun i => aux_decl_171 h hG hb hS hA hu (m + i)) N
    have c := (le_abs_self _).trans (aux_le_lem_2748 (O.aux_sym_8744 (b m N)) ξ)
    rw [aux_sym_9635] at c
    have n := integral_lem_20 (D := D) (j := j) h
    rw [← integral_lem_10 O h hG] at n
    have := aux_sym_6881 ξ
    have := aux_sym_6881 (b m N)
    have : aux_sym_2804 ξ ≤ aux_sym_2804 (b m N) := by nlinarith
    have := pow_le_pow_left₀ (aux_sym_6881 ξ) this 2
    refine ⟨Real.le_sqrt_of_sq_le (by rw [e, aux_sym_9635]; linarith [sq_nonneg r]),
        fun z hz => (hx z hz).trans ?_⟩
    have : r ≤ δ N := (le_abs_self r).trans (Real.abs_le_sqrt (by linarith))
    rw [dist_comm]
    linarith
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have t := (Real.continuous_sqrt.tendsto 0).comp
      (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) : Tendsto
        (fun N : ℕ => C / ((N : ℝ) + 1)) atTop (𝓝 0))
    rwa [Real.sqrt_zero] at t
  have tg : ∀ m, Tendsto (fun N => O.aux_sym_8744 (b m N)) atTop (𝓝 ξ) := fun m =>
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun N => (key m N).1) hδ)
  have iso : ∀ m m' N N', dist (b m N) (b m' N') = dist (O.aux_sym_8744 (b m N)) (O.aux_sym_8744 (b m' N')) :=
    fun m m' N N' => (dist_eq_lem_82 h hG O.T (aux_mem_lem_1884 (aux_sym_9404 m N)) (aux_mem_lem_1884 (aux_sym_9404 m' N'))).1.symm
  obtain ⟨Φ, hΦ⟩ := cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.2 fun ε hε =>
    (Metric.cauchySeq_iff.1
        (tg 0).cauchySeq ε hε).imp fun K hK a ha c hc => iso 0 0 a c ▸ hK a ha c hc)
  have all : ∀ m, Tendsto (b m) atTop (𝓝 Φ) := fun m => tendsto_iff_dist_tendsto_zero.2 <|
    squeeze_zero (fun _ => dist_nonneg) (fun N => (dist_triangle _ (b 0 N) _).trans (add_le_add
      ((iso m 0 N N).trans_le ((dist_triangle_right _ _ ξ).trans (add_le_add (key m N).1
          (key 0 N).1))) le_rfl))
      (by have := (hδ.add hδ).add (tendsto_iff_dist_tendsto_zero.1 hΦ); rwa [add_zero,
          add_zero] at this)
  have h_step_6188 : O.aux_sym_8744 Φ = ξ :=
      tendsto_nhds_unique ((O.T.aux_sym_8744.aux_lem_6366.continuous.tendsto Φ).comp hΦ) (tg 0)
  have h_step_8042 : AuxNs6681 (aux_sym_1563 p j 0 1) Φ := by
    intro g I' hg hd
    obtain ⟨m, hm⟩ := aux_lem_3416 (p := p) (j := j) I'
    have cone := aux_eq_lem_13789 (X := W.M.F) {g}
    have fix : ∀ N, b m N = g • b m N := fun N => by
      have e := (dist_finset_le_lem_4 (fun i => v (m + i)) N).2.2.2 _ (cone.1.aux_sym_571 cone.2) fun i _ => by
        simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, forall_eq]
        exact of_nnreal_lem_148 hu.fix _ (m + i) g I' hg (Finset.disjoint_union_left.2 ⟨hd,
            hm _ (by omega)⟩)
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff, forall_eq] at e
      exact e.symm
    exact tendsto_nhds_unique (((continuous_const_smul g).tendsto Φ).comp (all m))
        ((all m).congr fix)
  refine ⟨Φ, ⟨mem_closure_of_tendsto hΦ (Eventually.of_forall (aux_sym_9404 0)), h_step_6188, h_step_8042,
      le_antisymm (ge_of_tendsto'
    (by have := (tendsto_iff_dist_tendsto_zero.1 hΦ).add (hδ.const_mul 2); rwa [mul_zero,
        add_zero] at this)
      fun N => (key 0 N).2 Φ h_step_8042) (aux_le_lem_8617 _ _ _), fun h_step_47670 => ?_⟩⟩
  have aux_sym_1123 := aux_lem_5172 (X := W.M.F) (aux_sym_9334 p j 0 1)
  have aux_sym_1114 : ∀ i, (auxDef_4650 (auxDef_3582 p j i) 0 1).top W = (auxDef_4650 (auxDef_3582 p j 0) 0 1).top W := fun i => by
    simp only [aux_sym_788.top]; rw [← aux_lem_26292 i, ← aux_lem_26292 0]
  have par : ∀ {y} i, aux_sym_34 (aux_sym_9334 p j 0 1) y →
      aux_sym_10020.aux_sym_5591 ((auxDef_4650 (auxDef_3582 p j i) 0 1).top W) ((auxDef_4650 (auxDef_3582 p j i) 0 1).aux_sym_191 W) y :=
    fun i hy => aux_lem_2025 (hy.on (le_of_eq (aux_lem_26292 i).symm))
  have aux_sym_5716 : ∀ y, aux_sym_34 (aux_sym_9334 p j 0 1) y → ∀ i, aux_sym_6129 (v i) y = aux_sym_6129 (v 0) y := by
    suffices ∀ y, aux_sym_34 (aux_sym_9334 p j 0 1) y → ∀ i,
        aux_sym_6129 (v i) y = aux_sym_6129 y u - aux_sym_153 η l * aux_sym_6129 y ((auxDef_4650 (auxDef_3582 p j 0) 0 1).top W)
      from fun y hy i => by rw [this y hy, this y hy]
    intro y hy i
    have aux_sym_10818 := par i hy
    unfold aux_sym_10020.aux_sym_5591 at aux_sym_10818
    rw [aux_sym_876, ← aux_sym_1114 i, aux_sym_6589, nnrealDef_220, ← aux_eq_lem_7011, ((par i hu.fix).symm.aux_lem_238 (aux_sym_153 η l)).aux_lem_27896
      (aux_lem_20007 (aux_eq_zero_lem_9 _) _) ((par i hy).symm.aux_lem_238 _), eq_of_nnreal_lem_359]
    linear_combination (aux_sym_153 η l : ℝ) * aux_sym_10818
  have nb : ∀ i, aux_sym_2804 (v i) ≤ aux_sym_2804 u + aux_sym_153 η l * aux_sym_2804 ((auxDef_4650 (auxDef_3582 p j 0) 0 1).top W) := fun i => by
    rw [aux_sym_6589, nnrealDef_220, ← aux_eq_lem_7011, ← aux_sym_1114 i, (dist_eq_lem_16 (aux_eq_zero_lem_9 _)).1, ← aux_eq_lem_14871]
    simpa [aux_sym_2804] using dist_lem_19 u (aux_sym_153 η l • (auxDef_4650 (auxDef_3582 p j i) 0 1).aux_sym_191 W) 0 0
  have pc := dist_le_lem_121 aux_sym_1123.1 aux_sym_1123.2 (v 0)
  set P := proj {y : W.M.F | aux_sym_34 (aux_sym_9334 p j 0 1) y} (v 0)
  have h_step_23449 : ∀ z : W.M.F, Continuous fun y => aux_sym_6129 y z := fun z => by unfold aux_sym_6129 aux_sym_2804; fun_prop
  have aux_sym_9583 : aux_sym_2804 P ^ 2 ≤ aux_sym_6129 Φ P :=
    ge_of_tendsto ((h_step_23449 _).continuousAt.tendsto.comp hΦ) (Eventually.of_forall fun N => le_trans
        (le_of_eq (by
      rw [Finset.sum_congr rfl fun i _ => aux_sym_5716 P pc.1 (0 + i), Finset.sum_const, Finset.card_range,
          nsmul_eq_mul,
        pc.2.1]
      push_cast; field_simp)) ((dist_finset_le_lem_4 (fun i => v (0 + i)) N).1 _))
  have h_step_29648 : ∀ N,
      aux_sym_2804 (b 0 N) ^ 2 ≤ aux_sym_6129 (v 0) Φ + (aux_sym_2804 u + aux_sym_153 η l * aux_sym_2804 ((auxDef_4650 (auxDef_3582 p j 0) 0 1).top W)) *
      dist (b 0 N) Φ := by
    intro N
    have s := (dist_finset_le_lem_4 (fun i => v (0 + i)) N).2.1
    rw [Finset.sum_congr rfl fun i _ => (show dist (b 0 N) (v (0 + i)) ^ 2 =
        aux_sym_2804 (b 0 N) ^ 2 + aux_sym_2804 (v (0 + i)) ^ 2 -
      2 * aux_sym_6129 (v (0 + i)) (b 0 N) by rw [e, aux_sym_876]), Finset.sum_sub_distrib,
          Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum] at s
    have t : ∑ i ∈ Finset.range (N + 1), aux_sym_6129 (v (0 + i)) (b 0 N) ≤ ∑ i ∈ Finset.range (N + 1),
        (aux_sym_6129 (v 0) Φ + (aux_sym_2804 u + aux_sym_153 η l * aux_sym_2804 ((auxDef_4650 (auxDef_3582 p j 0) 0 1).top W)) * dist (b 0 N) Φ) :=
      Finset.sum_le_sum fun i _ => by
        have := dist_le_lem_5 (v (0 + i)) (b 0 N) Φ
        rw [aux_sym_5716 Φ h_step_47670] at this
        nlinarith [nb (0 + i), dist_nonneg (x := b 0 N) (y := Φ)]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at t
    push_cast at s t
    have hN : (0 : ℝ) < N + 1 := by positivity
    field_simp at s
    refine le_of_mul_le_mul_left ?_ hN
    linarith
  have cn : Continuous (aux_sym_2804 : W.M.F → ℝ) := by unfold aux_sym_2804; fun_prop
  have t := tendsto_const_nhds (x := aux_sym_6129 (v 0) Φ) |>.add
    ((tendsto_const_nhds (x := aux_sym_2804 u + aux_sym_153 η l * aux_sym_2804 ((auxDef_4650 (auxDef_3582 p j 0) 0 1).top W))).mul
      (tendsto_iff_dist_tendsto_zero.1 hΦ))
  rw [mul_zero, add_zero] at t
  have := le_of_tendsto_of_tendsto' (((cn.tendsto Φ).comp hΦ).pow 2) t h_step_29648
  have := pc.2.2.2.2 Φ h_step_47670
  have := e Φ P
  rw [aux_eq_lem_11924 (aux_lem_26292 0) hu.fix (aux_sym_153 η l), aux_eq_lem_7011]
  show P = Φ
  exact (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith)
      (sq_nonneg _)))).symm
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs2796
