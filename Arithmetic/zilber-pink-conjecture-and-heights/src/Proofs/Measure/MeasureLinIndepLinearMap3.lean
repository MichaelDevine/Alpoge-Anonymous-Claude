module

public import Proofs.Measure.MeasurableMeasureIntegralLe51

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxStruct247
export _root_.aux_sym_4249.aux_sym_1256.AuxStruct247 (aux_sym_4638)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxStruct247
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_788
export _root_.aux_sym_4249.aux_sym_1256.aux_sym_788 (aux_sym_7508)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_788
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs2796
export _root_.aux_sym_4249.aux_sym_1256.AuxNs2796 (aux_eq_lem_11363 iff_of_finset_lem_50 iff_of_finset_lem_6)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs2796
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (dist_eq_lem_138)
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

section AuxNs857
variable {M : aux_sym_3844.{0} (aux_sym_7932 p)} {B : AuxNs857 p M} {γ : ℝ → ℝ≥0} {y y' : M.F} {d d' : auxDef_270 p}
theorem finsupp_lem_57 (i : ℕ) : AuxNs5229 p (Finsupp.lapply i) := by
  refine ⟨fun h => ?_, (eventually_ne_atTop i).mono fun n hn => ?_⟩
  · simpa using LinearMap.congr_fun h (Finsupp.single i 1)
  · simp [e, Finsupp.single_apply, hn.symm]
theorem finsupp_lem_22 (hγ : aux_sym_5666 p γ) (hy : B.AuxNs3975 y) {i : ℕ} (hd : d i ≠ 0) :
    aux_sym_10020.aux_sym_5591 (B.F γ d) (B.H γ (Finsupp.lapply i)) y :=
  ((B.aux_sym_2786 hγ (finsupp_lem_57 i) hd).aux_sym_6701 y).1 ((hy.aux_sym_8338 hγ).2.2 d _ (finsupp_lem_57 i) hd)
theorem aux_eq_lem_6120 (hγ : aux_sym_5666 p γ) (hy : B.AuxNs3975 y) (hy' : B.AuxNs3975 y') (hd : d ≠ 0) :
    (y ⊞₂ B.F γ d) ⊞₂ y' = (y ⊞₂ y') ⊞₂ B.F γ d := by
  obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
    by_contra! h0
    exact hd (Finsupp.ext h0)
  have o := B.aux_sym_2786 hγ (finsupp_lem_57 i) hi
  rw [aux_sym_7494 _ y', ← aux_sym_10020.aux_sym_5591.aux_lem_58 o (finsupp_lem_22 hγ hy' hi) (finsupp_lem_22 hγ hy hi),
    aux_sym_7494 y' y]
theorem eq_of_lin_indep_zmod_lem_3 (hγ : aux_sym_5666 p γ) (hy : B.AuxNs3975 y) (hy' : B.AuxNs3975 y')
    (ind : LinearIndependent (ZMod p) ![d, d']) {i : ℕ} (hd : d i ≠ 0) (hd' : d' i = 0) :
    (y ⊞₂ B.F γ d) ⊞₂ (y' ⊞₂ B.F γ d') = (y ⊞₂ y') ⊞₂ (B.F γ d ⊞₂ B.F γ d') := by
  have h_step_1690 : d' ≠ 0 := by simpa using ind.ne_zero 1
  have o := B.aux_sym_2786 hγ (finsupp_lem_57 i) hd
  have q : aux_sym_10020.aux_sym_5591 (B.F γ d) (B.H γ (Finsupp.lapply i)) (B.F γ d') := by
    rw [aux_sym_10020.aux_sym_5591, aux_sym_876, B.aux_sym_2729 hγ hγ ind,
      B.aux_eq_zero_lem_1381 hγ hγ (finsupp_lem_57 i) h_step_1690 (by simpa using hd'), add_zero]
  have hz := aux_sym_10020.aux_sym_5591.box o (finsupp_lem_22 hγ hy' hd) q
  have h_step_17688 := aux_sym_10020.aux_sym_5591.box o (finsupp_lem_22 hγ hy' hd) (finsupp_lem_22 hγ hy hd)
  rw [aux_sym_7494 (y ⊞₂ B.F γ d), ← aux_sym_10020.aux_sym_5591.aux_lem_58 o hz (finsupp_lem_22 hγ hy hd),
    aux_eq_lem_6120 hγ hy' hy h_step_1690, aux_sym_10020.aux_sym_5591.aux_lem_58 o h_step_17688 q, aux_sym_7494 y' y, aux_sym_7494 (B.F γ d')]
end AuxNs857

private theorem iff_of_finset_lem_62 {I : Finset aux_sym_247} {a b : aux_sym_1797} : aux_sym_90 I a b ↔ ∀ n ∉ I, a n = b n :=
  ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n n.2⟩
private theorem iff_of_finset_lem_42 {I : Finset aux_sym_247} {a b : aux_sym_1797} : aux_sym_3124 I a b ↔ ∀ n ∈ I, a n = b n :=
  ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n n.2⟩

private theorem of_finset_lem_63 {γ : auxDef_4947} {J : Finset aux_sym_247} (hγ : Renaming γ.1 J) (I : Finset aux_sym_247) :
    Renaming γ.1 (J ∪ I) := by
  refine ⟨fun ω => iff_of_finset_lem_62.2 fun n hn =>
    iff_of_finset_lem_62.1 (hγ.1 ω) n fun h => hn (Finset.mem_union_left _ h),
    fun ω ω' e => iff_of_finset_lem_42.2 fun n hn => ?_⟩
  by_cases aux_sym_5952 : n ∈ J
  · exact iff_of_finset_lem_42.1 (hγ.2 ω ω' (iff_of_finset_lem_42.2 fun m hm =>
      iff_of_finset_lem_42.1 e m (Finset.mem_union_left _ hm))) n aux_sym_5952
  · rw [iff_of_finset_lem_62.1 (hγ.1 ω) n aux_sym_5952, iff_of_finset_lem_62.1 (hγ.1 ω') n aux_sym_5952]
    exact iff_of_finset_lem_42.1 e n hn

omit [Fact p.Prime] in
theorem of_finset_lem_163 {γ : auxDef_4947} {I J : Finset aux_sym_247} (hγ : Renaming γ.1 I) (hd : Disjoint J I)
    {a b : aux_sym_1797}
    (h : aux_sym_90 J a b) : aux_sym_90 J (γ.1 a) (γ.1 b) := by
  rw [iff_of_finset_lem_62] at h ⊢
  intro n hn
  by_cases hI : n ∈ I
  · have hf : aux_sym_3124 I a b := iff_of_finset_lem_42.2 fun m hm => h m (Finset.disjoint_right.1 hd hm)
    exact iff_of_finset_lem_42.1 (hγ.2 a b hf) n hI
  · rw [iff_of_finset_lem_62.1 (hγ.1 a) n hI, iff_of_finset_lem_62.1 (hγ.1 b) n hI]
    exact h n hn
private theorem aux_eq_lem_9976 (a b : aux_sym_7019 p j) : aux_sym_9634 (a + b) = fun ω => aux_sym_9634 a ω + aux_sym_9634 b ω := aux_lem_32335 aux_sym_5913 a b
private theorem aux_lem_7869 (i : ℕ) : aux_sym_53 (auxDef_3582 p j i * auxDef_14117 p j i) 0 = aux_sym_253 0 + aux_sym_253 (2 * i + 2) ∧
    aux_sym_53 (auxDef_3582 p j i * auxDef_14117 p j i) 1 = aux_sym_253 1 + aux_sym_253 (2 * i + 3) ∧
    aux_sym_53 (auxDef_3582 p j i * auxDef_14117 p j i) (2 * i + 2) = aux_sym_253 0 ∧ aux_sym_53 (auxDef_3582 p j i * auxDef_14117 p j i) (2 * i + 3) = aux_sym_253 1 ∧
    ∀ l, l ≠ 0 → l ≠ 1 → l ≠ 2 * i + 2 → l ≠ 2 * i + 3 → aux_sym_53 (auxDef_3582 p j i * auxDef_14117 p j i) l = aux_sym_253 l := by
  rw [aux_eq_lem_14646, aux_eq_lem_14646, aux_eq_lem_14646, aux_eq_lem_14646, (aux_ne_zero_lem_183 i).1, (aux_ne_zero_lem_183 i).2.1, (aux_ne_zero_lem_183 i).2.2.1,
    (aux_ne_zero_lem_183 i).2.2.2.1]
  exact ⟨(aux_ne_lem_69 i).1, (aux_ne_lem_69 i).2.1, (aux_ne_lem_69 i).2.2 0 (by omega) (by omega),
    (aux_ne_lem_69 i).2.2 1 (by omega) (by omega), fun l a b c d => by
      rw [aux_eq_lem_14646, (aux_ne_zero_lem_183 i).2.2.2.2 l a b c d]
      exact (aux_ne_lem_69 i).2.2 l c d⟩
variable [W.IsDense] {O : AuxNs5555 D η l G} (h : aux_sym_5591 p η l) (hG : aux_sym_8606 D η l j G) {u Φ : W.M.F}
omit h hG in
theorem AuxNs6770.aux_sym_3123 (hΦ : AuxNs6770 O u Φ) : AuxNs3846 Φ := by
  obtain ⟨Ξ, h_step_14826, R⟩ := aux_exists_lem_588 W j 2
  have zero : aux_sym_5666 p 0 := aux_sym_5666.const 0
  have n₀ := of_nnreal_lem_153 (D := D) (j := j + 1)
    (aux_sym_10382 (η := η) (l := l) (j := j) (ϱ := aux_sym_5292 η l) (aux_lem_4157 η l))
  have n₁ := of_nnreal_lem_153 (D := D) (j := j + 1)
    (aux_sym_10382 (η := η) (l := l) (j := j) (ϱ := aux_sym_5292 η l) zero)
  have u₀ := (aux_lem_10079 (p := p) (j := j) 0).aux_sym_4795
  have u₁ := (aux_lem_10079 (p := p) (j := j) 1).aux_sym_4795
  have on : AuxNs6681 (aux_sym_1563 p j 0 1) (auxDef_13791 D η l j) :=
    (of_finset_lem_31 _).1.box _ (((aux_lem_10079 0).aux_sym_7447 (n₀.eqv.aux_sym_35 u₀)).mono Finset.subset_union_left) _
      (((aux_lem_10079 1).aux_sym_7447 (n₁.eqv.aux_sym_35 u₁)).mono Finset.subset_union_right)
  have aux_sym_3679 : aux_sym_7087 Ξ Φ (auxDef_13791 D η l j) := by
    rw [aux_sym_7087, R.two 0 (by norm_num) 1 (by norm_num) zero_ne_one Φ _ hΦ.on on]
    exact hΦ.aux_sym_3679
  have aux_sym_4773 : aux_sym_6440.AuxNs5301 Ξ h_step_14826 (auxDef_13791 D η l j) :=
    (aux_lem_18574 R.aux_sym_2786).box _
      (R.of_nnreal_lem_182 D (aux_sym_10382 (aux_lem_4157 η l)) (a := 0) (by norm_num)) _
      (R.of_nnreal_lem_182 D (aux_sym_10382 zero) (a := 1) (by norm_num))
  have := aux_sym_7087.aux_sym_3123 R.aux_sym_2786 aux_sym_4773 aux_sym_3679 (aux_lem_32603 n₀ n₁ (aux_lem_31127 zero_ne_one).aux_sym_4795) R.inv 0
  simpa using this
include h hG
theorem aux_eq_lem_8060 (g : aux_sym_2902 p j) {a : aux_sym_7019 p j} (ha : zmodDef_53 a ≠ 0) :
    O.T.b.aux_sym_4638 g (O.G' a) = O.G' (g.1 a) := by
  rw [AuxNs5555.G', AuxNs5555.G', AuxNs5555.aux_sym_8744, AuxNs5555.aux_sym_8744, O.T.aux_eq_lem_4487, aux_eq_lem_8247,
    (aux_lem_8198 h hG).eqv.aux_eq_lem_6401 g ha]
theorem AuxNs6770.move (hΦ : AuxNs6770 O u Φ) (g : aux_sym_2902 p j) : aux_sym_7793 _ aux_sym_5913 g • Φ ∈ aux_sym_7765 G g {0, 1} (aux_sym_5292 η l) ∧
    O.aux_sym_8744 (aux_sym_7793 _ aux_sym_5913 g • Φ) = auxDef_8028 O (aux_sym_53 g 0) (aux_sym_53 g 1) ∧ (auxDef_4650 g 0 1).aux_sym_7508 (aux_sym_7793 _ aux_sym_5913 g • Φ) := by
  refine ⟨by simpa using aux_sym_7765.move h hG hΦ.aux_sym_1945 g, ?_, ?_⟩
  · have hb : ∀ x y, O.T.b.aux_sym_4638 g (x ⊞₂ y) = O.T.b.aux_sym_4638 g x ⊞₂ O.T.b.aux_sym_4638 g y := fun x y => by
      simp only [AuxStruct247.aux_sym_4638, aux_sym_1736]
    have hs : ∀ (c : ℝ≥0) x, O.T.b.aux_sym_4638 g (c • x) = c • O.T.b.aux_sym_4638 g x := fun c x => by
      simp only [AuxStruct247.aux_sym_4638, aux_sym_10195]
    simp only [AuxNs5555.aux_sym_8744]
    rw [← aux_eq_lem_8247, ← O.T.aux_eq_lem_4487, ← AuxNs5555.aux_sym_8744, hΦ.aux_sym_8744, auxDef_8028, auxDef_8028, hb, hs, hb,
      aux_eq_lem_8060 h hG g (aux_ne_zero_lem_203 0), aux_eq_lem_8060 h hG g (aux_ne_zero_lem_203 1),
      O.aux_sym_9433 h hG (aux_lem_4157 η l) g (aux_ne_zero_lem_203 0)]
  · simp only [aux_sym_788.aux_sym_7508, auxDef_4650, inv_smul_smul]
    exact hΦ.on
theorem aux_mem_lem_437 (O : AuxNs5555 D η l G) (g : aux_sym_2902 p j) (a : ℕ) :
    G.up (j + 1) (aux_sym_9634 (aux_sym_53 g a)) ∈ auxDef_14229 G g :=
  aux_mem_lem_1884 (AuxNs5555.nnreal_finsupp_lem h hG g a)
theorem aux_lem_11307 (g : aux_sym_2902 p j) (a b c d : ℕ) :
    (O.G' (aux_sym_53 g a) ⊞₂ O.G' (aux_sym_53 g b)) ⊞₂ (O.G' (aux_sym_53 g c) ⊞₂ O.G' (aux_sym_53 g d)) =
    O.aux_sym_8744 ((G.up (j + 1) (aux_sym_9634 (aux_sym_53 g a)) ⊞₂ G.up (j + 1) (aux_sym_9634 (aux_sym_53 g b))) ⊞₂
      (G.up (j + 1) (aux_sym_9634 (aux_sym_53 g c)) ⊞₂ G.up (j + 1) (aux_sym_9634 (aux_sym_53 g d)))) := by
  have m := aux_mem_lem_437 h hG O g
  have k := (aux_lem_18337 h hG g).1
  simp only [AuxNs5555.G', AuxNs5555.aux_sym_8744]
  rw [(dist_eq_lem_82 h hG O.T (k.box _ (m a) _ (m b)) (k.box _ (m c) _ (m d))).2.1,
    (dist_eq_lem_82 h hG O.T (m a) (m b)).2.1, (dist_eq_lem_82 h hG O.T (m c) (m d)).2.1]
private theorem mem_of_finset_lem_94 (g : aux_sym_2902 p j) (s : Finset ℕ) :
    ∃ K : Set W.M.F, AuxNs938 K ∧ ∀ l ∈ s, G.up (j + 1) (aux_sym_9634 (aux_sym_53 g l)) ∈ K := by
  obtain ⟨K, f, m, -⟩ := aux_mem_lem_1470 (aux_sym_7945.aux_lem_21082 g s)
    (x := fun i : s => G.up (j + 1) (aux_sym_9634 (aux_sym_53 g i))) fun i =>
      ⟨(aux_lem_8198 h hG).aux_sym_3123 _ (AuxNs3348.aux_lem_28827 g i), (aux_lem_8198 h hG).eqv.aux_sym_35 (AuxNs3348.aux_lem_28827 g i)⟩
  exact ⟨K, f, fun l hl => m ⟨l, hl⟩⟩
theorem aux_lem_20170 (i : ℕ) :
    auxDef_8028 O (aux_sym_253 0 + aux_sym_253 (2 * i + 2)) (aux_sym_253 1 + aux_sym_253 (2 * i + 3)) ⊞₂
      auxDef_8028 O (aux_sym_253 (2 * i + 2)) (aux_sym_253 (2 * i + 3)) =
      auxDef_8028 O (aux_sym_253 0) (aux_sym_253 1) ⊞₂ auxDef_8028 O (aux_sym_253 (2 * i + 2)) (aux_sym_253 (2 * i + 3)) := by
  have hψ := aux_lem_4157 (p := p) η l
  have b₂ : aux_sym_53 (auxDef_6922 p j i) (2 * i + 2) = aux_sym_253 (2 * i + 2) := (aux_ne_zero_lem_973 i).2.2 _ (by omega) (by omega)
  have b₃ : aux_sym_53 (auxDef_6922 p j i) (2 * i + 3) = aux_sym_253 (2 * i + 3) := (aux_ne_zero_lem_973 i).2.2 _ (by omega) (by omega)
  have aux_sym_9048 : ∀ {a b : aux_sym_7019 p j}, zmodDef_53 a ≠ 0 → zmodDef_53 b ≠ 0 → O.Z.AuxNs3975 (aux_sym_5292 η l • (O.G' a ⊞₂ O.G' b)) :=
    fun ha hb => O.Z.aux_lem_11811.cone.smul _ _ (aux_lem_3968 O h hG ha hb)
  have k₂ := aux_sym_9048 (aux_ne_zero_lem_203 (2 * i + 2)) (aux_ne_zero_lem_203 (2 * i + 3))
  have h_step_39910 : LinearIndependent (ZMod p) ![zmodDef_53 (aux_sym_253 0 : aux_sym_7019 p j), zmodDef_53 (aux_sym_253 (2 * i + 2) : aux_sym_7019 p j)] :=
    aux_lem_21082 1 (show 0 ≠ 2 * i + 2 by omega)
  have li : LinearIndependent (ZMod p)
      ![zmodDef_53 (aux_sym_253 0 + aux_sym_253 (2 * i + 2) : aux_sym_7019 p j), zmodDef_53 (aux_sym_253 (2 * i + 2) : aux_sym_7019 p j)] := by
    simpa only [(aux_ne_zero_lem_973 i).1, b₂] using aux_lem_21082 (auxDef_6922 p j i) (show 0 ≠ 2 * i + 2 by omega)
  have hB : zmodDef_53 (aux_sym_253 1 + aux_sym_253 (2 * i + 3) : aux_sym_7019 p j) ≠ 0 := (aux_ne_zero_lem_973 i).2.1 ▸ aux_ne_zero_lem_581 (auxDef_6922 p j i) 1
  obtain ⟨K, f, m⟩ := mem_of_finset_lem_94 h hG (auxDef_6922 p j i) {0, 1, 2 * i + 2, 2 * i + 3}
  obtain ⟨K₀, f₀, m₀⟩ := mem_of_finset_lem_94 h hG 1 {0, 1, 2 * i + 2, 2 * i + 3}
  have le := (hG.zmod_lt_lem_8 h j.le_succ).2.1
  have e₁ := aux_lem_11307 h hG (O := O) (auxDef_6922 p j i) 0 1 (2 * i + 2) (2 * i + 3)
  have e₀ := aux_lem_11307 h hG (O := O) 1 0 1 (2 * i + 2) (2 * i + 3)
  rw [AuxNs938.aux_sym_6586 f (m 0 (by simp)) (m 1 (by simp)) (m (2 * i + 2) (by simp))
      (m (2 * i + 3) (by simp)),
    (aux_ne_zero_lem_973 i).1, (aux_ne_zero_lem_973 i).2.1, b₂, b₃, aux_eq_lem_9976, aux_eq_lem_9976,
    le _ _ (aux_lem_31127 (p := p) (j := j) (a := 0) (b := 2 * i + 2) (by omega)).aux_sym_4795,
    le _ _ (aux_lem_31127 (p := p) (j := j) (a := 1) (b := 2 * i + 3) (by omega)).aux_sym_4795] at e₁
  rw [AuxNs938.aux_sym_6586 f₀ (m₀ 0 (by simp)) (m₀ 1 (by simp)) (m₀ (2 * i + 2) (by simp))
    (m₀ (2 * i + 3) (by simp))] at e₀
  simp only [auxDef_8028]
  rw [eq_of_lin_indep_zmod_lem_3 hψ (aux_sym_9048 (by simpa using li.ne_zero 0) hB) k₂ li (i := 0)
      (by simp [aux_eq_lem_8300, finsupp_eq_lem_118])
      (by simp [finsupp_eq_lem_118, Finsupp.single_apply]),
    eq_of_lin_indep_zmod_lem_3 hψ (aux_sym_9048 (aux_ne_zero_lem_203 0) (aux_ne_zero_lem_203 1)) k₂ h_step_39910 (i := 0) (by simp [finsupp_eq_lem_118])
      (by simp [finsupp_eq_lem_118, Finsupp.single_apply]),
    aux_eq_lem_8300, O.Z.aux_sym_4246 hψ h_step_39910, ← aux_sym_7451, ← aux_sym_7451, e₁.trans e₀.symm]
  rfl
theorem AuxNs6770.flat (hΦ : AuxNs6770 O u Φ) (i : ℕ) :
    aux_sym_7793 _ aux_sym_5913 (auxDef_3582 p j i * auxDef_14117 p j i) • Φ ⊞₂ aux_sym_7793 _ aux_sym_5913 (auxDef_14117 p j i) • Φ =
    Φ ⊞₂ aux_sym_7793 _ aux_sym_5913 (auxDef_14117 p j i) • Φ := by
  have f := aux_lem_7869 (p := p) (j := j) i
  have b₂ : aux_sym_53 (auxDef_6922 p j i) (2 * i + 2) = aux_sym_253 (2 * i + 2) := (aux_ne_zero_lem_973 i).2.2 _ (by omega) (by omega)
  have b₃ : aux_sym_53 (auxDef_6922 p j i) (2 * i + 3) = aux_sym_253 (2 * i + 3) := (aux_ne_zero_lem_973 i).2.2 _ (by omega) (by omega)
  have aux_sym_7235 := hΦ.move h hG (auxDef_3582 p j i * auxDef_14117 p j i)
  have aux_sym_10237 := hΦ.move h hG (auxDef_14117 p j i)
  rw [f.1, f.2.1] at aux_sym_7235
  rw [(aux_ne_zero_lem_183 i).1, (aux_ne_zero_lem_183 i).2.1] at aux_sym_10237
  have hd : Disjoint ({0, 1} : Finset ℕ) {2 * i + 2, 2 * i + 3} := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    omega
  have xA :=
    aux_sym_7765.aux_sym_251 h hG (aux_eq_lem_8419 (f.1.trans (aux_ne_zero_lem_973 i).1.symm) (f.2.1.trans (aux_ne_zero_lem_973 i).2.1.symm)) aux_sym_7235.1
  have xC := aux_sym_7765.aux_sym_251 h hG (aux_eq_lem_8419 ((aux_ne_zero_lem_183 i).1.trans b₂.symm) ((aux_ne_zero_lem_183 i).2.1.trans b₃.symm)) aux_sym_10237.1
  have h_step_8208 := aux_sym_7765.aux_sym_251 h hG (g' := 1) (aux_eq_lem_8419 (aux_ne_zero_lem_183 i).1 (aux_ne_zero_lem_183 i).2.1) aux_sym_10237.1
  have s₄ : aux_sym_5458 1 ({0, 1} ∪ {2 * i + 2, 2 * i + 3}) =
      aux_sym_5458 (auxDef_6922 p j i) ({0, 1} ∪ {2 * i + 2, 2 * i + 3}) := by
    have m := fun l (hl : l ∈ ({0, 1} ∪ {2 * i + 2, 2 * i + 3} : Finset ℕ)) => aux_sym_1381 (auxDef_6922 p j i) hl
    have m₁ := fun l (hl : l ∈ ({0, 1} ∪ {2 * i + 2, 2 * i + 3} : Finset ℕ)) =>
      aux_sym_1381 (1 : aux_sym_2902 p j) hl
    refine aux_eq_lem_7846 (fun l hl => ?_) (fun l hl => ?_) <;>
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hl <;>
      rcases hl with (rfl | rfl) | (rfl | rfl)
    · have := sub_mem (m 0 (by simp)) (m (2 * i + 2) (by simp))
      rwa [(aux_ne_zero_lem_973 i).1, b₂, add_sub_cancel_right] at this
    · have := sub_mem (m 1 (by simp)) (m (2 * i + 3) (by simp))
      rwa [(aux_ne_zero_lem_973 i).2.1, b₃, add_sub_cancel_right] at this
    · exact (show aux_sym_253 (2 * i + 2) ∈ _ from b₂ ▸ m (2 * i + 2) (by simp))
    · exact (show aux_sym_253 (2 * i + 3) ∈ _ from b₃ ▸ m (2 * i + 3) (by simp))
    · rw [(aux_ne_zero_lem_973 i).1]
      exact add_mem (m₁ 0 (by simp)) (m₁ (2 * i + 2) (by simp))
    · rw [(aux_ne_zero_lem_973 i).2.1]
      exact add_mem (m₁ 1 (by simp)) (m₁ (2 * i + 3) (by simp))
    · rw [b₂]
      exact m₁ _ (by simp)
    · rw [b₃]
      exact m₁ _ (by simp)
  apply dist_eq_zero.1
  rw [← (dist_eq_lem_82 h hG O.T (aux_sym_7765.aux_mem_lem_920 (aux_sym_7765.box h hG hd xA xC))
      (aux_sym_7765.aux_mem_lem_920 (aux_sym_7765.aux_sym_251 h hG s₄ (aux_sym_7765.box h hG hd hΦ.aux_sym_1945 h_step_8208)))).1,
    (dist_eq_lem_82 h hG O.T (aux_sym_7765.aux_mem_lem_920 xA) (aux_sym_7765.aux_mem_lem_920 xC)).2.1,
    (dist_eq_lem_82 h hG O.T (aux_sym_7765.aux_mem_lem_920 hΦ.aux_sym_1945) (aux_sym_7765.aux_mem_lem_920 h_step_8208)).2.1,
    show O.T.aux_sym_8744.aux_sym_4638 _ = _ from aux_sym_7235.2.1, show O.T.aux_sym_8744.aux_sym_4638 _ = _ from aux_sym_10237.2.1,
    show O.T.aux_sym_8744.aux_sym_4638 _ = _ from hΦ.aux_sym_8744,
    aux_lem_20170 h hG i,
    dist_self]

omit h hG in
private theorem eq_of_finset_lem_338 {γ : auxDef_4947} {I : Finset aux_sym_247} (hγ : Renaming γ.1 I) {l : ℕ}
    (hl : aux_sym_7388 p j l ∉ I)
    (ω : aux_sym_1797) : aux_sym_9634 (aux_sym_253 l : aux_sym_7019 p j) (γ.1 ω) = aux_sym_9634 (aux_sym_253 l) ω := by
  have := (aux_iff_lem_1797 (aux_sym_2305 p j) (aux_sym_5913 l) (γ.1 ω) ω).2 (iff_of_finset_lem_62.1 (hγ.1 ω) _ hl)
  rw [← aux_eq_lem_1619] at this
  exact this
theorem AuxNs6770.aux_sym_35 (hΦ : AuxNs6770 O u Φ) : aux_sym_34 (aux_sym_9334 p j 0 1) Φ := by
  intro γ hγ
  have aux_sym_6589 : ∀ ω, aux_sym_9334 p j 0 1 (γ.1 ω) = aux_sym_9334 p j 0 1 ω := fun ω => by
    simpa using (congrFun hγ (γ.1 ω)).symm
  obtain ⟨J, aux_sym_5952⟩ := γ.2
  obtain ⟨m, hm⟩ := aux_lem_3416 (p := p) (j := j) (J ∪ aux_sym_1563 p j 0 1)
  have h_step_1956 := hm m le_rfl
  have aux_sym_3399 := Finset.disjoint_union_right.1 h_step_1956
  have f := aux_lem_7869 (p := p) (j := j) m
  have mem₂ : aux_sym_7388 p j (2 * m + 2) ∈ aux_sym_1563 p j (2 * m + 2) (2 * m + 3) := by simp [aux_sym_1563]
  have h_step_28000 : aux_sym_7388 p j (2 * m + 3) ∈ aux_sym_1563 p j (2 * m + 2) (2 * m + 3) := by simp [aux_sym_1563]
  have h_step_50287 : ∀ (δ : auxDef_4947) (I : Finset aux_sym_247), Renaming δ.1 I →
      Disjoint (aux_sym_1563 p j (2 * m + 2) (2 * m + 3)) I →
      ∀ (g : aux_sym_2902 p j) {y : W.M.F}, (auxDef_4650 g 0 1).aux_sym_7508 y →
      (auxDef_4650 g 0 1).aux_sym_5928 = aux_sym_90 (aux_sym_1563 p j (2 * m + 2) (2 * m + 3)) →
      (∀ ω, aux_sym_9634 (aux_sym_53 g 0) (δ.1 ω) = aux_sym_9634 (aux_sym_53 g 0) ω) → (∀ ω, aux_sym_9634 (aux_sym_53 g 1) (δ.1 ω) = aux_sym_9634 (aux_sym_53 g 1) ω) →
      δ • y = y := by
    intro δ I hδ hd g y hy hc e₀ e₁
    refine aux_eq_lem_11363 hy (fun ω => ?_) (fun a b hab => ?_)
    · have e := aux_lem_12105 g (zero_ne_one (α := ℕ))
      rw [aux_sym_788.Is] at e
      rw [← e]
      show aux_sym_352 (aux_sym_9634 (aux_sym_53 g 0)) (aux_sym_9634 (aux_sym_53 g 1)) (δ.1 ω) = aux_sym_352 (aux_sym_9634 (aux_sym_53 g 0)) (aux_sym_9634 (aux_sym_53 g 1)) ω
      simp only [aux_sym_352, e₀, e₁]
    · rw [hc] at hab ⊢
      exact of_finset_lem_163 hδ hd hab
  have w₂ := eq_of_finset_lem_338 aux_sym_5952 (fun h => Finset.disjoint_left.1 aux_sym_3399.1 mem₂ h)
  have w₃ := eq_of_finset_lem_338 aux_sym_5952 (fun h => Finset.disjoint_left.1 aux_sym_3399.1 h_step_28000 h)
  have aux_sym_8221 : γ • aux_sym_7793 _ aux_sym_5913 (auxDef_3582 p j m * auxDef_14117 p j m) • Φ = aux_sym_7793 _ aux_sym_5913 (auxDef_3582 p j m * auxDef_14117 p j m) • Φ :=
    h_step_50287 γ J aux_sym_5952 aux_sym_3399.1 _ (hΦ.move h hG _).2.2
      (aux_eq_lem_11798 ⟨by omega, by omega⟩ f.2.2.1 f.2.2.2.1 f.2.2.2.2)
      (fun ω => by
        rw [f.1, aux_eq_lem_9976]
        exact congrArg₂ (· + ·) (congrArg Prod.fst (aux_sym_6589 ω)) (w₂ ω))
      (fun ω => by
        rw [f.2.1, aux_eq_lem_9976]
        exact congrArg₂ (· + ·) (congrArg Prod.snd (aux_sym_6589 ω)) (w₃ ω))
  have h_step_33403 := aux_eq_lem_11798 (g := auxDef_14117 p j m) ⟨by omega, by omega⟩ (aux_ne_zero_lem_183 m).2.2.1 (aux_ne_zero_lem_183 m).2.2.2.1
    (aux_ne_zero_lem_183 m).2.2.2.2
  have h_step_38911 : AuxNs6681 (aux_sym_1563 p j (2 * m + 2) (2 * m + 3)) (aux_sym_7793 _ aux_sym_5913 (auxDef_14117 p j m) • Φ) :=
    fun δ I hδ hd =>
    h_step_50287 δ I hδ hd _ (hΦ.move h hG _).2.2 h_step_33403
      (fun ω => by
        rw [(aux_ne_zero_lem_183 m).1]
        exact eq_of_finset_lem_338 hδ (fun h => Finset.disjoint_left.1 hd mem₂ h) ω)
      (fun ω => by
        rw [(aux_ne_zero_lem_183 m).2.1]
        exact eq_of_finset_lem_338 hδ (fun h => Finset.disjoint_left.1 hd h_step_28000 h) ω)
  have aux_sym_10901 : γ • aux_sym_7793 _ aux_sym_5913 (auxDef_14117 p j m) • Φ = aux_sym_7793 _ aux_sym_5913 (auxDef_14117 p j m) • Φ :=
    h_step_38911 γ J aux_sym_5952 aux_sym_3399.1
  have fl := hΦ.flat h hG m
  have e : γ • Φ ⊞₂ aux_sym_7793 _ aux_sym_5913 (auxDef_14117 p j m) • Φ = Φ ⊞₂ aux_sym_7793 _ aux_sym_5913 (auxDef_14117 p j m) • Φ := by
    have := congrArg (γ • ·) fl
    simp only [aux_sym_5795, aux_sym_8221, aux_sym_10901] at this
    rw [← this, fl]
  have h_step_33037 : AuxNs1285 W (aux_sym_1563 p j (2 * m + 2) (2 * m + 3)) (γ • Φ) :=
    ((hΦ.on.mono (Finset.subset_union_right (s₁ := J))).renaming (of_finset_lem_63 aux_sym_5952 _)).aux_sym_90 h_step_1956
  have := (dist_eq_lem_138 (B := aux_sym_788.aux_decl_51 _) ((AuxNs6770.aux_sym_3123 hΦ).g _) (iff_of_finset_lem_6.2 h_step_38911) (iff_of_finset_lem_50.2 h_step_33037)
    (iff_of_finset_lem_50.2 (hΦ.on.aux_sym_90 aux_sym_3399.2))).1
  rw [aux_sym_7494 _ (γ • Φ), aux_sym_7494 _ Φ, e, dist_self] at this
  exact dist_eq_zero.1 this.symm
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs2796
