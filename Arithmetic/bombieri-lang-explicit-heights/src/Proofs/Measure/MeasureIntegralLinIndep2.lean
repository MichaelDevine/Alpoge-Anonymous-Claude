module

public import Proofs.Measure.MeasureMatrixZmod3
public import Proofs.Measure.MeasureZmodPrime38

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs1266
open aux_sym_10020 AuxNs355
variable {p : ℕ} [Fact p.Prime]

section AuxNs857
theorem lin_indep_zmod_lem_7 {d d' : auxDef_270 p} {φ : AuxNs781 p} (hd : d ≠ 0) (h : φ d = 0) (h' : φ d' ≠ 0) :
    LinearIndependent (ZMod p) ![d, d'] := LinearIndependent.pair_iff.2 fun s t e => by
  have ht : t = 0 := by simpa [h, h'] using congrArg φ e
  exact ⟨by simpa [ht, hd] using e, ht⟩
theorem finsupp_lem_57 (a : ℕ) : AuxNs5229 p (Finsupp.lapply a) :=
  ⟨fun e => by simpa using LinearMap.congr_fun e (Finsupp.single a 1),
    (eventually_ne_atTop a).mono fun n hn => by simp [e, hn.symm]⟩

variable {M : aux_sym_3844.{0} (aux_sym_7932 p)} (B : AuxNs857 p M) {γ γ' δ : ℝ → ℝ≥0} (hγ : aux_sym_5666 p γ) (hγ' : aux_sym_5666 p γ')
  {d d' : auxDef_270 p} {φ φ' : AuxNs781 p} (hφ : AuxNs5229 p φ) (hφ' : AuxNs5229 p φ')
include hγ hγ' hφ hφ'
theorem aux_sym_2044 (h₁ : φ d ≠ 0) (h₂ : φ' d' ≠ 0) (h₃ : φ' d = 0) {k k' : M.F} (hk : B.AuxNs3975 k)
    (hk' : B.AuxNs3975 k') :
    (k ⊞₂ B.F γ d) ⊞₂ (k' ⊞₂ B.F γ' d') = (k ⊞₂ k') ⊞₂ (B.F γ d ⊞₂ B.F γ' d') := by
  have hd : d ≠ 0 := fun e => h₁ (by simp [e])
  have o₁ := B.aux_sym_2786 hγ hφ h₁
  have o₂ := B.aux_sym_2786 hγ' hφ' h₂
  have p₁ : ∀ k, B.AuxNs3975 k → aux_sym_10020.aux_sym_5591 (B.F γ d) (B.H γ φ) k := fun k hk =>
    (o₁.aux_sym_6701 k).1 ((hk.aux_sym_8338 hγ).2.2 d φ hφ h₁)
  have p₂ : ∀ k, B.AuxNs3975 k → aux_sym_10020.aux_sym_5591 (B.F γ' d') (B.H γ' φ') k := fun k hk =>
    (o₂.aux_sym_6701 k).1 ((hk.aux_sym_8338 hγ').2.2 d' φ' hφ' h₂)
  have p₃ : aux_sym_10020.aux_sym_5591 (B.F γ' d') (B.H γ' φ') (B.F γ d) := by
    rw [aux_sym_10020.aux_sym_5591, B.aux_sym_2729 hγ hγ' (lin_indep_zmod_lem_7 hd h₃ h₂), B.aux_eq_zero_lem_1381 hγ hγ' hφ' hd h₃, add_zero]
  rw [← aux_sym_10020.aux_sym_5591.aux_lem_58 o₂ (aux_sym_10020.aux_sym_5591.box o₂ (p₂ k hk) p₃) (p₂ k' hk'), aux_sym_7494 _ k',
    ← aux_sym_10020.aux_sym_5591.aux_lem_58 o₁ (p₁ k' hk') (p₁ k hk), aux_sym_7494 k' k,
    aux_sym_10020.aux_sym_5591.aux_lem_58 o₂ (p₂ _ (B.aux_lem_11811.cone.box _ hk _ hk')) p₃]
theorem integral_le_lem (hδ : aux_sym_5666 p δ) (le : δ ≤ γ) (le' : δ ≤ γ') (h₁ : φ d = 1) (h₂ : φ d' = 0) (h₃ : φ' d = 0)
    (h₄ : φ' d' = 1) : ∫ μ, (δ μ * δ μ : ℝ) ∂B.m ≤ aux_sym_6129 (B.F δ d) (B.F γ d' ⊞₂ B.F γ' (d + d')) := by
  have hd : d ≠ 0 := fun e => by simp [e] at h₁
  have hd' : d' ≠ 0 := fun e => by simp [e] at h₄
  have hs : d + d' ≠ 0 := fun e => by simpa [h₁, h₂] using congrArg φ e
  have li := lin_indep_zmod_lem_7 hd h₃ (h₄.trans_ne one_ne_zero)
  have h_step_19150 := lin_indep_zmod_lem_7 (d' := d + d') hd h₃ (by simp [h₃, h₄])
  have hψ : AuxNs5229 p (φ' - φ) := ⟨fun e => by simpa [h₂, h₄] using LinearMap.congr_fun e d',
    (hφ.2.and hφ'.2).mono fun n hn => by simp [hn.1, hn.2]⟩
  obtain ⟨𝒦, flat, mem, -⟩ := B.aux_lem_3432 ![d', d + d'] ![φ' - φ, φ] (Fin.forall_fin_two.2 ⟨hψ, hφ⟩)
    (by simp [Fin.forall_fin_two, h₁, h₂, h₃, h₄])
  have h_step_5350 := hγ.aux_sym_60 hδ.1
  have h_step_55278 := hγ'.aux_sym_60 hδ.1
  have split : B.F γ d' ⊞₂ B.F γ' (d + d') =
      (B.F δ d ⊞₂ B.F δ d') ⊞₂ (B.F (γ - δ) d' ⊞₂ B.F (γ' - δ) (d + d')) := by
    rw [← B.aux_sym_4246 hδ li, aux_sym_7494 _ (B.F δ d')]
    conv_lhs => rw [← add_tsub_cancel_of_le le, ← add_tsub_cancel_of_le le', B.aux_sym_8892 hδ h_step_5350 hd', B.aux_sym_8892 hδ h_step_55278 hs]
    exact aux_eq_lem_10110 flat (mem _ 0 hδ).1 (mem _ 0 h_step_5350).1 (mem _ 1 hδ).1 (mem _ 1 h_step_55278).1
  have i₁ := aux_lem_27896 (B.F δ d) (B.F δ d ⊞₂ B.F δ d') (B.F (γ - δ) d' ⊞₂ B.F (γ' - δ) (d + d'))
  have i₂ := aux_lem_27896 (B.F δ d) (B.F δ d) (B.F δ d')
  have i₃ := aux_lem_27896 (B.F δ d) (B.F (γ - δ) d') (B.F (γ' - δ) (d + d'))
  rw [B.aux_eq_lem_7142 hδ hδ hd, B.aux_sym_2729 hδ hδ li] at i₂
  rw [B.aux_sym_2729 hδ h_step_5350 li, B.aux_sym_2729 hδ h_step_55278 h_step_19150] at i₃
  rw [split]
  linarith
end AuxNs857

variable {W : zmodPrimeDef_17 p} {j : ℕ}
theorem finsupp_eq_lem_118 (m : ℕ) : zmodDef_53 (aux_sym_253 m : aux_sym_7019 p j) = Finsupp.single m 1 := by
  rw [zmodDef_53, Finsupp.mapRange_single, zmod_eq_lem_245]
theorem aux_eq_lem_8300 (a b : aux_sym_7019 p j) : zmodDef_53 (a + b) = zmodDef_53 a + zmodDef_53 b := Finsupp.mapRange_add aux_sym_1907 a b
theorem aux_ne_zero_lem_203 (m : ℕ) : zmodDef_53 (aux_sym_253 m : aux_sym_7019 p j) ≠ 0 := by simp [finsupp_eq_lem_118]
theorem aux_lem_14417 : AuxNs1144 fun m => aux_sym_9634 (aux_sym_253 m : aux_sym_7019 p j) := fun _ _ _ i => aux_lem_14047 1 i
theorem aux_eq_lem_11340 {m : ℕ} (hm : m ≠ 0) : ∃ g : aux_sym_2902 p j, aux_sym_53 g 0 = aux_sym_253 0 + aux_sym_253 m ∧ aux_sym_53 g m = aux_sym_253 m := by
  obtain ⟨g, hg⟩ := aux_lem_30523 (p := p) (n := j) ![aux_sym_253 m, aux_sym_253 0 + aux_sym_253 m] (by
    convert lin_indep_zmod_lem_7 (p := p) (d := Finsupp.single m (1 : ZMod p))
      (d' := Finsupp.single 0 (1 : ZMod p) + Finsupp.single m (1 : ZMod p)) (φ := Finsupp.lapply 0)
      (by simp) (by simp [hm.symm]) (by simp [hm.symm]) using 1
    funext i
    fin_cases i <;> simp [aux_eq_lem_8300, finsupp_eq_lem_118]) ⟨![m, 0], by
      intro a b
      fin_cases a <;> fin_cases b <;> simp [hm, hm.symm]⟩
  exact ⟨g, hg 1, hg 0⟩
theorem finsupp_of_nnreal_lem_2 (g : aux_sym_2902 p j) {a b : ℕ} (hab : a ≠ b) {s t : ℝ≥0} (hs : s ≠ 0) (ht : t ≠ 0) :
    aux_sym_318 W aux_sym_5913 g (Finsupp.single a (s : ℝ) + Finsupp.single b (t : ℝ)) =
      s • aux_sym_9505 W (aux_sym_9634 (aux_sym_53 g a)) ⊞₂ t • aux_sym_9505 W (aux_sym_9634 (aux_sym_53 g b)) := by
  have level : ∀ (n n' : W.M.F) (c : ℝ≥0), aux_sym_5807 n n' c = c • n := fun n n' c => by
    simp [aux_sym_5807, Real.toNNReal_of_nonpos (neg_nonpos.2 c.coe_nonneg)]
  have supp : (Finsupp.single a (s : ℝ) + Finsupp.single b (t : ℝ)).support = {a, b} := by
    ext i
    by_cases h : i = a <;> by_cases h' : i = b <;> simp_all [Finsupp.single_apply, eq_comm]
  rw [aux_sym_318, supp, aux_eq_lem_14272 hab, (aux_lem_1318 g a).top, (aux_lem_1318 g b).top]
  simp [hab, hab.symm, level]

variable [W.IsDense] {D : AuxNs413 W} {η l : ℝ} {G : aux_sym_6687 W j} {O : AuxNs5555 D η l G} (h : aux_sym_5591 p η l)
  (hG : aux_sym_8606 D η l j G) {c ϱ : ℝ≥0} {β : ℝ → ℝ≥0} {x : aux_sym_6687 W (j + 1)} (hx : O.Lift ϱ β x) {m : ℕ} (hm : m ≠ 0)
omit [W.IsDense] in
theorem zmod_of_nnreal_lem_2 (c : ℝ≥0) : Eqv fun E : aux_sym_1797 → ZMod (p ^ (j + 1)) => c • aux_sym_9505 W E := fun g E hE => by
  rw [smul_comm, aux_sym_7913 g hE.1]
include h hG
theorem finsupp_lem_52 (g : aux_sym_2902 p j) (i : ℕ) (c : ℝ≥0) : AuxNs1563 G g (Finsupp.single i c) (c • aux_sym_9505 W (aux_sym_9634 (aux_sym_53 g i))) :=
  finsupp_of_nnreal_lem_3 h hG g i (zmod_of_nnreal_lem_2 c) (aux_lem_10197.smul c) fun L hL => by
    rw [aux_sym_1725, (hG.zmod_lt_lem_8 h j.le_succ).2.2.2.2.1 L hL]
include hx hm
theorem finsupp_lem_58 (hc : c ≠ 0) (le : c ≤ ϱ) :
    AuxNs1563 G 1 (Finsupp.single m (ϱ : ℝ) + Finsupp.single 0 (c : ℝ)) (auxDef_2135 c x (aux_sym_9634 (aux_sym_253 0)) (aux_sym_9634 (aux_sym_253 m))) := by
  obtain ⟨g, g₀, g₁⟩ := aux_eq_lem_11340 (p := p) (j := j) hm
  have h_step_2350 : ϱ ≠ 0 := (pos_iff_ne_zero.2 hc |>.trans_le le).ne'
  have := AuxNs1563.box h hG (hx.aux_sym_4902 h hG g m) (finsupp_lem_52 h hG g 0 c)
  rw [g₀, g₁, aux_sym_9634, aux_sym_9634, aux_lem_32335] at this
  refine AuxNs1563.congr h hG this ?_
  rw [finsupp_of_nnreal_lem_2 g hm h_step_2350 hc, finsupp_of_nnreal_lem_2 1 hm h_step_2350 hc, g₀, g₁, aux_sym_9634, aux_sym_9634, aux_lem_32335, aux_sym_7494, aux_sym_7494 (ϱ • _)]
  exact Le.of_nnreal_lem_47 (zmod_of_nnreal_lem_2 c) (aux_lem_10197.smul c) le _ _ (aux_lem_14417.aux_sym_352 hm.symm)

theorem finsupp_lem_17 (le : c ≤ ϱ) : O.aux_sym_8744 (auxDef_2135 c x (aux_sym_9634 (aux_sym_253 0)) (aux_sym_9634 (aux_sym_253 m))) =
    ((ϱ • O.G' (aux_sym_253 m) ⊞₂ c • O.G' (aux_sym_253 0)) ⊞₂ (O.Z.F β (Finsupp.single m 1) ⊞₂
      O.Z.F (fun _ => c) (Finsupp.single 0 1 + Finsupp.single m 1))) ⊞₂
        O.aux_sym_8744 (c • aux_sym_7783 D η l j (aux_sym_9634 (aux_sym_253 0 + aux_sym_253 m))) := by
  obtain ⟨g, g₀, g₁⟩ := aux_eq_lem_11340 (p := p) (j := j) hm
  have pair := aux_lem_14417 (p := p) (j := j).aux_sym_352 hm.symm
  have aux_sym_3370 : AuxNs2909 (aux_sym_1256.aux_sym_352 (aux_sym_9634 (aux_sym_253 m : aux_sym_7019 p j)) (aux_sym_9634 (aux_sym_253 0 + aux_sym_253 m : aux_sym_7019 p j))) := by
    rw [aux_sym_9634, aux_sym_9634, aux_lem_32335]
    exact aux_lem_10428 pair
  have hS := aux_sym_10511 aux_sym_3370
  have aux_sym_2528 : zmodDef_53 (aux_sym_253 0 + aux_sym_253 m : aux_sym_7019 p j) = Finsupp.single 0 1 + Finsupp.single m 1 := by
    rw [aux_eq_lem_8300, finsupp_eq_lem_118, finsupp_eq_lem_118]
  have h_step_1454 : zmodDef_53 (aux_sym_253 0 + aux_sym_253 m : aux_sym_7019 p j) ≠ 0 := fun e => by simpa [aux_sym_2528, hm.symm] using DFunLike.congr_fun e 0
  have aux_sym_4565 := (O.aux_lem_468 h hG).smul h hG c
  have aux_sym_6553 := fun c => (O.aux_lem_27726 h hG).smul h hG c
  simp only [mul_one] at aux_sym_4565 aux_sym_6553
  have split : auxDef_2135 c x (aux_sym_9634 (aux_sym_253 0)) (aux_sym_9634 (aux_sym_253 m)) = (x (aux_sym_9634 (aux_sym_253 m)) ⊞₂ c • auxDef_6216 G (aux_sym_9634 (aux_sym_253 0 + aux_sym_253 m))) ⊞₂
      c • aux_sym_7783 D η l j (aux_sym_9634 (aux_sym_253 0 + aux_sym_253 m)) := by
    rw [← (dist_eq_lem_62 (aux_lem_29603 aux_sym_3370) (hx.aux_sym_2841.aux_sym_3123 _ (aux_sym_9113 aux_sym_3370)) (hx.aux_sym_2841.eqv.aux_sym_35 (aux_sym_9113 aux_sym_3370))
      (aux_sym_4565.aux_sym_2841.eqv.aux_sym_35 hS) ((aux_lem_5172 _).1.smul c _ ((hG.aux_lem_32039 h).eqv.aux_sym_35 hS))).2, ← aux_sym_7451, hG.aux_sym_5057 h hS,
      aux_sym_9634, aux_sym_9634, aux_sym_9634, aux_lem_32335]
    rfl
  have u₁ := hx.aux_sym_4902 h hG g m
  have aux_sym_2424 := aux_sym_4565.aux_sym_4902 h hG g 0
  have u₃ := finsupp_lem_52 h hG g 0 c
  have v₁ := (aux_sym_6553 ϱ).aux_sym_4902 h hG g m
  have v₂ := (aux_sym_6553 c).aux_sym_4902 h hG g 0
  have w₁ := (aux_sym_6553 ϱ).aux_sym_4902 h hG 1 m
  have w₂ := (aux_sym_6553 c).aux_sym_4902 h hG 1 0
  have C0 := (eventually_filter_eq_zero_lem_3 h hG g 0).2
  rw [g₀] at aux_sym_2424 u₃ v₂ C0
  rw [g₁] at u₁ v₁
  have add : ∀ᶠ d in atTop, aux_sym_6129 (aux_sym_1152 G d) ((x (aux_sym_9634 (aux_sym_253 m)) ⊞₂ c • auxDef_6216 G (aux_sym_9634 (aux_sym_253 0 + aux_sym_253 m))) ⊞₂
      c • aux_sym_7783 D η l j (aux_sym_9634 (aux_sym_253 0 + aux_sym_253 m))) = aux_sym_6129 (aux_sym_1152 G d) (x (aux_sym_9634 (aux_sym_253 m)) ⊞₂ c • auxDef_6216 G (aux_sym_9634 (aux_sym_253 0 + aux_sym_253 m))) +
        aux_sym_6129 (aux_sym_1152 G d) (c • aux_sym_7783 D η l j (aux_sym_9634 (aux_sym_253 0 + aux_sym_253 m))) := by
    filter_upwards [AuxNs1563.box h hG u₁ aux_sym_2424, AuxNs1563.box h hG u₁ u₃, C0] with d e₁ e₂ e₃
    have e₃ := (e₃ ⊥ bot_le).1
    rw [aux_eq_lem_12005 h hG] at e₃
    rw [← split, e₁.2, eq_of_nnreal_lem_359, e₃, mul_zero, add_zero, ← e₂.2, aux_sym_9634, aux_sym_9634, aux_sym_9634, aux_lem_32335]
    rfl
  have h_step_29125 : ϱ • O.G' (aux_sym_253 m) ⊞₂ c • O.G' (aux_sym_253 0 + aux_sym_253 m) = ϱ • O.G' (aux_sym_253 m) ⊞₂ c • O.G' (aux_sym_253 0) := by
    have e := (aux_sym_6553 c).mono h hG (aux_sym_6553 ϱ) le (fun _ _ => by simp) _ _ pair
    rw [← aux_lem_32335, aux_sym_7494, aux_sym_7494 (c • _)] at e
    simp only [← O.T.eq_of_nnreal_lem_456]
    rw [← (dist_eq_lem_82 h hG O.T (subset_closure ⟨_, v₁⟩) (subset_closure ⟨_, v₂⟩)).2.1, e]
    exact (dist_eq_lem_82 h hG O.T (subset_closure ⟨_, w₁⟩) (subset_closure ⟨_, w₂⟩)).2.1
  have aux_sym_4773 : ∀ (c : ℝ≥0) (a : aux_sym_7019 p j), zmodDef_53 a ≠ 0 → O.Z.AuxNs3975 (c • O.G' a) := fun c a ha =>
    O.Z.aux_lem_11811.cone.smul c _ (O.aux_lem_7941 h hG ha)
  have const : c • (1 : ℝ → ℝ≥0) = fun _ => c := funext fun _ => mul_one c
  rw [split, AuxNs5555.aux_sym_8744, (O.T.dist_eq_of_eventually_filter_lem add).2, (dist_eq_lem_82 h hG O.T (subset_closure ⟨_, u₁⟩) (subset_closure ⟨_, aux_sym_2424⟩)).2.1,
    ← AuxNs5555.aux_sym_8744, ← AuxNs5555.aux_sym_8744, hx.aux_eq_lem_10386 h hG (aux_ne_zero_lem_203 m), aux_sym_4565.aux_eq_lem_10386 h hG h_step_1454, aux_sym_2528, finsupp_eq_lem_118, const,
    aux_sym_2044 O.Z hx.aux_sym_8338 (aux_sym_5666.const c) (finsupp_lem_57 m) (finsupp_lem_57 0) (by simp) (by simp [hm.symm])
      (by simp [hm.symm]) (aux_sym_4773 _ _ (aux_ne_zero_lem_203 m)) (aux_sym_4773 _ _ h_step_1454), h_step_29125]

omit hx hm in
theorem aux_eq_lem_11370 (m : ℕ) : aux_sym_2804 (O.G' (aux_sym_253 m)) ^ 2 = j * aux_sym_197 η := by
  rw [AuxNs5555.G', AuxNs5555.aux_sym_8744, aux_sym_3844.AuxStruct334.aux_sym_4638, (aux_sym_6440.aux_le_lem_396 _ _ _ _ 0).2]
  exact hG.aux_sym_9005 h ((aux_lem_17204 (aux_ne_zero_lem_203 m)).comp (zmod_lem_146 j.le_succ))

theorem aux_decl_171 (le : c ≤ ϱ) : c * c * (j * aux_sym_197 η) + ∫ μ, (((fun _ => c) ⊓ β) μ * ((fun _ => c) ⊓ β) μ : ℝ) ∂O.Z.m ≤
    aux_sym_6129 (O.aux_sym_8744 (auxDef_2135 c x (aux_sym_9634 (aux_sym_253 0)) (aux_sym_9634 (aux_sym_253 m))))
      (c • O.G' (aux_sym_253 0) ⊞₂ O.Z.F ((fun _ => c) ⊓ β) (Finsupp.single 0 1)) := by
  have hδ : aux_sym_5666 p ((fun _ => c) ⊓ β) := (aux_sym_5666.const c).min hx.aux_sym_8338.1
  have pair := aux_lem_14417 (p := p) (j := j).aux_sym_352 hm.symm
  have aux_sym_3370 : AuxNs2909 (aux_sym_1256.aux_sym_352 (aux_sym_9634 (aux_sym_253 0 : aux_sym_7019 p j)) (aux_sym_9634 (aux_sym_253 0 + aux_sym_253 m : aux_sym_7019 p j))) := by
    rw [aux_sym_9634, aux_sym_9634, aux_lem_32335]
    exact aux_lem_3356 pair
  have h_step_2443 := (O.aux_lem_27726 h hG).aux_sym_2841
  have aux_sym_10901 : aux_sym_34 (aux_sym_9634 (aux_sym_253 0 + aux_sym_253 m : aux_sym_7019 p j)) (c • aux_sym_7783 D η l j (aux_sym_9634 (aux_sym_253 0 + aux_sym_253 m))) :=
    (aux_lem_5172 _).1.smul c _ ((hG.aux_lem_32039 h).eqv.aux_sym_35 (aux_sym_10511 aux_sym_3370))
  have k₀ := O.aux_lem_7941 h hG (aux_ne_zero_lem_203 0)
  have k₁ := O.aux_lem_7941 h hG (aux_ne_zero_lem_203 m)
  have cone := O.Z.aux_lem_11811.cone
  have ne : ∀ m, (Finsupp.single m 1 : auxDef_270 p) ≠ 0 := fun m => by simp
  have ne' : (Finsupp.single 0 1 + Finsupp.single m 1 : auxDef_270 p) ≠ 0 := fun e => by
    simpa [hm.symm] using DFunLike.congr_fun e 0
  have a₁ : 0 ≤ aux_sym_6129 (O.G' (aux_sym_253 0)) (O.G' (aux_sym_253 m)) :=
    (aux_eq_zero_lem_338 (aux_lem_29603 pair) (h_step_2443.aux_sym_3123 _ (aux_sym_9113 pair)) (h_step_2443.eqv.aux_sym_35 (aux_sym_9113 pair))
      (h_step_2443.eqv.aux_sym_35 (aux_sym_10511 pair))).ge.trans (aux_sym_6440.aux_le_lem_396 _ _ _ _ _).1
  have a₂ : 0 ≤ aux_sym_6129 (O.G' (aux_sym_253 0)) (O.aux_sym_8744 (c • aux_sym_7783 D η l j (aux_sym_9634 (aux_sym_253 0 + aux_sym_253 m)))) :=
    (aux_eq_zero_lem_338 (aux_lem_29603 aux_sym_3370) (h_step_2443.aux_sym_3123 _ (aux_sym_9113 aux_sym_3370)) (h_step_2443.eqv.aux_sym_35 (aux_sym_9113 aux_sym_3370)) aux_sym_10901).ge.trans
      (aux_sym_6440.aux_le_lem_396 _ _ _ _ _).1
  have a₃ := aux_lem_27896 (O.G' (aux_sym_253 0)) (ϱ • O.G' (aux_sym_253 m)) (c • O.G' (aux_sym_253 0))
  have a₄ := aux_lem_27896 (O.G' (aux_sym_253 0)) (O.Z.F β (Finsupp.single m 1))
    (O.Z.F (fun _ => c) (Finsupp.single 0 1 + Finsupp.single m 1))
  rw [eq_of_nnreal_lem_359, eq_of_nnreal_lem_359, aux_sym_2604, aux_eq_lem_11370 h hG] at a₃
  rw [(k₀.aux_sym_8338 hx.aux_sym_8338).1 _ (ne m), (k₀.aux_sym_8338 (aux_sym_5666.const c)).1 _ ne'] at a₄
  have b₁ := (AuxNs857.AuxNs3975.aux_sym_8338 (cone.box _ (cone.smul ϱ _ k₁) _ (cone.smul c _ k₀)) hδ).1 _ (ne 0)
  have b₂ := integral_le_lem O.Z hx.aux_sym_8338 (aux_sym_5666.const c) (finsupp_lem_57 0) (finsupp_lem_57 m) hδ inf_le_right inf_le_left
    (d := Finsupp.single 0 1) (d' := Finsupp.single m 1) (by simp) (by simp [hm.symm]) (by simp [hm]) (by simp)
  have b₃ := O.aux_sym_233 h hG hδ (aux_sym_10901.mono (Z' := aux_sym_9859 (finsetDef_233 _ aux_sym_5913 _)) fun _ _ e =>
    of_zmod_finset_lem_26 aux_sym_5913 (Finset.subset_range_sup_succ _) fun n hn => congrFun e ⟨n, hn⟩) (ne 0)
  have three : ∀ z k b w : O.T.N.F, aux_sym_6129 z k + aux_sym_6129 z b + aux_sym_6129 z w ≤ aux_sym_6129 z ((k ⊞₂ b) ⊞₂ w) := fun z k b w =>
    (add_le_add (aux_lem_27896 z k b) le_rfl).trans (aux_lem_27896 z _ w)
  rw [finsupp_lem_17 h hG hx hm le]
  refine le_trans ?_ (aux_lem_27896 _ _ _)
  rw [eq_of_nnreal_lem_359, aux_sym_876 _ (O.G' _), aux_sym_876 _ (O.Z.F _ _)]
  refine add_le_add ?_ (le_trans ?_ (three _ _ _ _))
  · rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (three _ _ _ _)) c.2
    linarith [mul_nonneg ϱ.coe_nonneg a₁]
  · rw [aux_sym_876] at b₁
    linarith

end aux_sym_4249.aux_sym_1256.AuxNs1266
