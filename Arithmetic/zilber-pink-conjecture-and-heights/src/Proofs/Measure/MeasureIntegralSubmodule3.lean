module

public import Proofs.Measure.MeasureMatrixZmod34
public import Proofs.Measure.MeasureZmodPrime167

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs1266
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355
variable {p : ℕ} [Fact p.Prime]

section AuxNs857
theorem lin_indep_zmod_lem_7 {d d' : auxDef_270 p} {φ : AuxNs781 p} (hd : d ≠ 0) (h : φ d = 0) (h' : φ d' ≠ 0) :
    LinearIndependent (ZMod p) ![d, d'] := by
  refine LinearIndependent.pair_iff.2 fun s t e => ?_
  have e' := congrArg φ e
  simp [h, h'] at e'
  subst e'
  simp_all
theorem finsupp_lem_57 (a : ℕ) : AuxNs5229 p (Finsupp.lapply a) := AuxNs1518.finsupp_lem_57 a
variable {M : aux_sym_3844.{0} (aux_sym_7932 p)} (B : AuxNs857 p M) {γ γ' δ : ℝ → ℝ≥0} (hγ : aux_sym_5666 p γ)
  (hγ' : aux_sym_5666 p γ') {d d' : auxDef_270 p} {φ φ' : AuxNs781 p} (hφ : AuxNs5229 p φ) (hφ' : AuxNs5229 p φ')
include hγ hγ' hφ hφ'
theorem aux_sym_2044 (h₁ : φ d ≠ 0) (h₂ : φ' d' ≠ 0) (h₃ : φ' d = 0) {k k' : M.F} (hk : B.AuxNs3975 k)
    (hk' : B.AuxNs3975 k') :
    (k ⊞₂ B.F γ d) ⊞₂ (k' ⊞₂ B.F γ' d') = (k ⊞₂ k') ⊞₂ (B.F γ d ⊞₂ B.F γ' d') := by
  have hd : d ≠ 0 := fun e => h₁ (by rw [e, map_zero])
  have o := B.aux_sym_2786 hγ' hφ' h₂
  have K := (aux_lem_1103 B.aux_sym_10508 o).cone
  have h_step_28570 : aux_sym_6440.AuxNs5301 (B.F γ' d') (B.H γ' φ') (B.F γ d) := (o.aux_sym_6701 _).2 (by
    rw [B.aux_sym_2729 hγ hγ' (lin_indep_zmod_lem_7 hd h₃ h₂), B.aux_eq_zero_lem_1381 hγ hγ' hφ' hd h₃, add_zero])
  have aux_sym_2730 := (hk.aux_sym_8338 hγ').2.2 d' φ' hφ' h₂
  have h_step_25357 := (hk'.aux_sym_8338 hγ').2.2 d' φ' hφ' h₂
  rw [← o.aux_eq_lem_3409 (K.box _ aux_sym_2730 _ h_step_28570) h_step_25357, aux_sym_7494 (k ⊞₂ _) k', ← (B.aux_sym_2786 hγ hφ h₁).aux_eq_lem_3409
    ((hk'.aux_sym_8338 hγ).2.2 d φ hφ h₁) ((hk.aux_sym_8338 hγ).2.2 d φ hφ h₁), aux_sym_7494 k' k,
    o.aux_eq_lem_3409 (K.box _ aux_sym_2730 _ h_step_25357) h_step_28570]
theorem integral_le_lem (hδ : aux_sym_5666 p δ) (le : δ ≤ γ) (le' : δ ≤ γ') (h₁ : φ d = 1) (h₂ : φ d' = 0)
    (h₃ : φ' d = 0) (h₄ : φ' d' = 1) :
    ∫ μ, (δ μ * δ μ : ℝ) ∂B.m ≤ aux_sym_6129 (B.F δ d) (B.F γ d' ⊞₂ B.F γ' (d + d')) := by
  have ha := hγ.aux_sym_60 hδ.1
  have hb := hγ'.aux_sym_60 hδ.1
  have hd : d ≠ 0 := fun e => by simp [e] at h₁
  have li := lin_indep_zmod_lem_7 hd h₃ (show φ' d' ≠ 0 by simp [h₄])
  have h_step_19150 := lin_indep_zmod_lem_7 (d' := d + d') hd h₃ (by simp [h₃, h₄])
  have hψ : ∀ α, AuxNs5229 p (![φ, φ' - φ] α) := fun α => by
    fin_cases α
    · exact hφ
    · refine ⟨fun e => by simpa [h₂, h₄] using LinearMap.congr_fun e d', ?_⟩
      filter_upwards [hφ.2, hφ'.2] with n e e'
      simp [e, e']
  obtain ⟨𝒦, flat, mem, -⟩ := B.aux_lem_3432 ![d + d', d'] ![φ, φ' - φ] hψ fun α β => by
    fin_cases α <;> fin_cases β <;> simp [h₁, h₂, h₃, h₄]
  have m₀ : ∀ ε, aux_sym_5666 p ε → B.F ε (d + d') ∈ 𝒦 := fun ε hε => (mem ε 0 hε).1
  have m₁ : ∀ ε, aux_sym_5666 p ε → B.F ε d' ∈ 𝒦 := fun ε hε => (mem ε 1 hε).1
  have s : ∀ ε, δ ≤ ε → ε = δ + (ε - δ) := fun ε le => (add_tsub_cancel_of_le le).symm
  rw [s γ le, s γ' le']
  rw [B.aux_sym_8892 hδ ha (show d' ≠ 0 from li.ne_zero 1),
    B.aux_sym_8892 hδ hb (show d + d' ≠ 0 from h_step_19150.ne_zero 1),
    AuxNs1266.aux_eq_lem_10110 flat (m₁ δ hδ) (m₁ _ ha) (m₀ δ hδ) (m₀ _ hb), aux_sym_7494 (B.F δ d'),
    B.aux_sym_4246 hδ li]
  refine le_trans ?_ ((add_le_add (aux_lem_27896 _ _ _) (aux_lem_27896 _ _ _)).trans (aux_lem_27896 _ _ _))
  rw [B.aux_eq_lem_7142 hδ hδ hd, B.aux_sym_2729 hδ hδ li, B.aux_sym_2729 hδ ha li, B.aux_sym_2729 hδ hb h_step_19150]
  simp
end AuxNs857

variable {W : zmodPrimeDef_17 p} {j : ℕ}
theorem finsupp_eq_lem_118 (m : ℕ) : zmodDef_53 (aux_sym_253 m : aux_sym_7019 p j) = Finsupp.single m 1 := AuxNs1518.finsupp_eq_lem_118 m
theorem aux_eq_lem_8300 (a b : aux_sym_7019 p j) : zmodDef_53 (a + b) = zmodDef_53 a + zmodDef_53 b := AuxNs1518.aux_eq_lem_8300 a b
theorem aux_ne_zero_lem_203 (m : ℕ) : zmodDef_53 (aux_sym_253 m : aux_sym_7019 p j) ≠ 0 := AuxNs3348.aux_ne_zero_lem_203 m
theorem aux_lem_14417 : AuxNs1144 fun m => aux_sym_9634 (aux_sym_253 m : aux_sym_7019 p j) := fun _ _ _ i => aux_lem_14047 1 i
theorem aux_eq_lem_11340 {m : ℕ} (hm : m ≠ 0) :
    ∃ g : aux_sym_2902 p j, aux_sym_53 g 0 = aux_sym_253 0 + aux_sym_253 m ∧ aux_sym_53 g m = aux_sym_253 m := by
  have e : (fun i => zmodDef_53 (![aux_sym_253 0 + aux_sym_253 m, aux_sym_253 m] i : aux_sym_7019 p j)) =
      ![Finsupp.single 0 1 + Finsupp.single m 1, Finsupp.single m 1] := by
    funext i
    fin_cases i <;> simp [aux_eq_lem_8300, finsupp_eq_lem_118]
  obtain ⟨g, hg⟩ := aux_lem_30523 ![aux_sym_253 0 + aux_sym_253 m, aux_sym_253 m]
    (e ▸ lin_indep_zmod_lem_7 (φ := Finsupp.lapply m - Finsupp.lapply 0)
      (fun h => by simpa [hm, hm.symm] using DFunLike.congr_fun h 0) (by simp [hm, hm.symm])
      (by simp [hm, hm.symm]))
    ⟨![0, m], fun a b e => by fin_cases a <;> fin_cases b <;> simp_all [eq_comm]⟩
  exact ⟨g, hg 0, hg 1⟩
private theorem submodule_zmod_lem_3 (g : aux_sym_2902 p j) {m : ℕ} (g₀ : aux_sym_53 g 0 = aux_sym_253 0 + aux_sym_253 m) (aux_sym_7426 : aux_sym_53 g m = aux_sym_253 m) :
    Submodule.span (ZMod (p ^ (j + 1))) (aux_sym_53 g '' ({0, m} : Finset ℕ)) =
      Submodule.span (ZMod (p ^ (j + 1))) (aux_sym_53 1 '' ({0, m} : Finset ℕ)) := by
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton, g₀,
    aux_sym_7426, AuxNs1518.aux_lem_32901]
  refine Submodule.span_eq_span ?_ ?_ <;> rintro v (rfl | rfl) <;>
    rw [SetLike.mem_coe, Submodule.mem_span_pair]
  exacts [⟨1, 1, by simp⟩, ⟨0, 1, by simp⟩, ⟨1, -1, by simp⟩, ⟨0, 1, by simp⟩]
theorem finsupp_of_nnreal_lem_2 (g : aux_sym_2902 p j) {a b : ℕ} (hab : a ≠ b) {s t : ℝ≥0} (hs : s ≠ 0) (ht : t ≠ 0) :
    aux_sym_318 W aux_sym_5913 g (Finsupp.single a (s : ℝ) + Finsupp.single b (t : ℝ)) =
      s • aux_sym_9505 W (aux_sym_9634 (aux_sym_53 g a)) ⊞₂ t • aux_sym_9505 W (aux_sym_9634 (aux_sym_53 g b)) := by
  rw [aux_sym_318, AuxNs3348.eq_of_finset_lem_130 hab, (aux_lem_1318 g a).top, (aux_lem_1318 g b).top]
  · simp [AuxNs3348.eq_of_nnreal_lem_98, Finsupp.single_apply, hab, hab.symm]
  · exact Finsupp.support_add.trans
      (Finset.union_subset_union Finsupp.support_single_subset Finsupp.support_single_subset)
  · intro i hi
    rw [Finsupp.notMem_support_iff.1 hi]
    exact (AuxNs3348.eq_of_nnreal_lem_98 _ _ 0).trans (aux_sym_10020.nnreal_eq_zero_lem_2 _)
private theorem aux_eq_lem_2654 {K : Type} [Field K] {M : aux_sym_3844.{0} K} {w a b : M.F} {c ϱ : ℝ≥0}
    (le : c ≤ ϱ) (e : c • w ⊞₂ c • a = c • w ⊞₂ c • b) : ϱ • w ⊞₂ c • a = ϱ • w ⊞₂ c • b := by
  obtain ⟨δ, rfl⟩ := exists_add_of_le le
  have k : ∀ v, (c + δ) • w ⊞₂ c • v = (c • w ⊞₂ c • v) ⊞₂ δ • w := fun v => by
    rw [aux_sym_7494 ((c + δ) • w), ← aux_sym_1256.eq_of_nnreal_lem_262, aux_sym_7494 (c • v)]
  rw [k, k, e]
variable [W.IsDense] {D : AuxNs413 W} {η l : ℝ} {G : aux_sym_6687 W j} {O : AuxNs5555 D η l G} (h : aux_sym_5591 p η l)
  (hG : aux_sym_8606 D η l j G) {c ϱ : ℝ≥0} {β : ℝ → ℝ≥0} {x : aux_sym_6687 W (j + 1)} (hx : O.Lift ϱ β x)
  {m : ℕ} (hm : m ≠ 0)
omit [W.IsDense] in
theorem zmod_of_nnreal_lem_2 (c : ℝ≥0) : Eqv fun E : aux_sym_1797 → ZMod (p ^ (j + 1)) => c • aux_sym_9505 W E :=
  aux_lem_13833.smul c
include h hG
theorem finsupp_lem_52 (g : aux_sym_2902 p j) (i : ℕ) (c : ℝ≥0) :
    AuxNs1563 G g (Finsupp.single i c) (c • aux_sym_9505 W (aux_sym_9634 (aux_sym_53 g i))) :=
  ((AuxNs5555.finsupp_lem_52 h hG g i).smul h hG c).congr h hG (congrArg _ (by simp))
include hx hm
theorem finsupp_lem_58 (hc : c ≠ 0) (le : c ≤ ϱ) :
    AuxNs1563 G 1 (Finsupp.single m (ϱ : ℝ) + Finsupp.single 0 (c : ℝ))
      (auxDef_2135 c x (aux_sym_9634 (aux_sym_253 0)) (aux_sym_9634 (aux_sym_253 m))) := by
  obtain ⟨g, g₀, aux_sym_7426⟩ := aux_eq_lem_11340 (p := p) (j := j) hm
  have hu := (hx.aux_sym_4902 h hG g m).box h hG (finsupp_lem_52 h hG g 0 c)
  rw [aux_sym_7426, g₀, show aux_sym_9634 (aux_sym_253 0 + aux_sym_253 m : aux_sym_7019 p j) = _ from aux_lem_32335 aux_sym_5913 _ _] at hu
  refine hu.congr h hG ?_
  have hb : ∀ i, (Finsupp.single 0 (c : ℝ) + Finsupp.single m (c : ℝ) : ℕ →₀ ℝ) i =
      if i ∈ ({0, m} : Finset ℕ) then (c : ℝ) else 0 := fun i => by
    by_cases h₀ : i = 0 <;> by_cases h₁ : i = m <;> simp_all [Finsupp.single_apply, eq_comm]
  have h_step_2350 : ϱ ≠ 0 := (lt_of_lt_of_le (pos_iff_ne_zero.2 hc) le).ne'
  have key := eq_of_submodule_zmod_lem_3 h hG g 1 _ _ (submodule_zmod_lem_3 g g₀ aux_sym_7426) c _ _ hb hb
  rw [finsupp_of_nnreal_lem_2 g (Ne.symm hm) hc hc, finsupp_of_nnreal_lem_2 1 (Ne.symm hm) hc hc, g₀, aux_sym_7426, AuxNs1518.aux_lem_32901,
    AuxNs1518.aux_lem_32901] at key
  rw [finsupp_of_nnreal_lem_2 g hm h_step_2350 hc, finsupp_of_nnreal_lem_2 1 hm h_step_2350 hc, g₀, aux_sym_7426, AuxNs1518.aux_lem_32901, AuxNs1518.aux_lem_32901]
  exact aux_eq_lem_2654 le ((aux_sym_7494 _ _).trans (key.trans (aux_sym_7494 _ _)))
theorem finsupp_lem_17 (le : c ≤ ϱ) : O.aux_sym_8744 (auxDef_2135 c x (aux_sym_9634 (aux_sym_253 0)) (aux_sym_9634 (aux_sym_253 m))) =
    ((ϱ • O.G' (aux_sym_253 m) ⊞₂ c • O.G' (aux_sym_253 0)) ⊞₂ (O.Z.F β (Finsupp.single m 1) ⊞₂
      O.Z.F (fun _ => c) (Finsupp.single 0 1 + Finsupp.single m 1))) ⊞₂
        O.aux_sym_8744 (c • aux_sym_7783 D η l j (aux_sym_9634 (aux_sym_253 0 + aux_sym_253 m))) := by
  obtain ⟨g, g₀, aux_sym_7426⟩ := aux_eq_lem_11340 (p := p) (j := j) hm
  have b₀ : zmodDef_53 (aux_sym_53 g 0) = Finsupp.single 0 1 + Finsupp.single m 1 := by
    rw [g₀, aux_eq_lem_8300, finsupp_eq_lem_118, finsupp_eq_lem_118]
  rw [← g₀, show auxDef_2135 c x (aux_sym_9634 (aux_sym_253 0)) (aux_sym_9634 (aux_sym_253 m)) = x (aux_sym_9634 (aux_sym_253 m)) ⊞₂ c • aux_sym_9505 W (aux_sym_9634 (aux_sym_53 g 0)) by
    rw [auxDef_2135, g₀, show aux_sym_9634 (aux_sym_253 0 + aux_sym_253 m : aux_sym_7019 p j) = _ from aux_lem_32335 aux_sym_5913 _ _]]
  have hp := (show AuxNs1144 fun l => aux_sym_9634 (aux_sym_53 g l) from fun _ _ _ i => aux_lem_14047 g i).aux_sym_352
    (a := 0) (b := m) hm.symm
  simp only [aux_sym_7426] at hp
  have h_step_17011 : AuxNs2909 (aux_sym_9634 (aux_sym_53 g 0)) := aux_sym_9113 hp
  have n₀ := AuxNs1518.aux_ne_zero_lem_581 g 0
  have fix := (aux_lem_5172 (X := W.M.F) (aux_sym_9634 (aux_sym_53 g 0))).1
  have aux_sym_10936 := hx.aux_sym_4902 h hG g m
  have i₁ := AuxNs5555.nnreal_finsupp_lem h hG g m
  rw [aux_sym_7426] at aux_sym_10936 i₁
  have h_step_43354 : AuxNs1563 G g (Finsupp.single 0 (c : ℝ)) (c • auxDef_6216 G (aux_sym_9634 (aux_sym_53 g 0))) :=
    (((O.aux_lem_468 h hG).aux_sym_4902 h hG g 0).smul h hG c).congr h hG (congrArg _ (by simp))
  have A := (dist_eq_lem_155 (aux_lem_29603 hp) (((hG.aux_sym_7143 h).aux_sym_3123 _ h_step_17011).smul c)
    (((hG.aux_lem_32039 h).aux_sym_3123 _ h_step_17011).smul c)
    (by rw [← aux_sym_7451, hG.aux_sym_5057 h h_step_17011]; exact (aux_lem_13361 h_step_17011.1).smul c)
    (fix.smul c _ ((hG.aux_sym_7143 h).eqv.aux_sym_35 h_step_17011)) (fix.smul c _ ((hG.aux_lem_32039 h).eqv.aux_sym_35 h_step_17011))
    (hx.aux_sym_2841.eqv.aux_sym_35 (aux_sym_10511 hp)) (aux_lem_5172 (X := W.M.F) _).1.zero).2.2
  rw [aux_sym_4274, aux_sym_4274, ← aux_sym_7451, hG.aux_sym_5057 h h_step_17011, aux_sym_7494 (c • auxDef_6216 G (aux_sym_9634 (aux_sym_53 g 0))),
    aux_sym_7494 (c • aux_sym_9505 W (aux_sym_9634 (aux_sym_53 g 0)))] at A
  have hV := eq_of_submodule_zmod_lem h hG g 1 {0, m} {0, m} (submodule_zmod_lem_3 g g₀ aux_sym_7426)
  simp only [aux_sym_2010, AuxNs1266.aux_eq_lem_14272 (Ne.symm hm), aux_sym_7426, AuxNs1518.aux_lem_32901] at hV
  have h_step_46900 := (O.aux_eq_lem_8526 h hG aux_sym_10936.aux_sym_208 h_step_43354.aux_sym_208).trans (by
    rw [hx.aux_eq_lem_10386 h hG (aux_ne_zero_lem_203 m), finsupp_eq_lem_118,
      ((O.aux_lem_468 h hG).smul h hG c).aux_eq_lem_10386 h hG n₀, mul_one,
      show c • (1 : ℝ → ℝ≥0) = fun _ => c from funext fun _ => by simp, b₀])
  have cone := O.Z.aux_lem_11811.cone
  refine (congrArg O.aux_sym_8744 A.symm).trans ((O.T.dist_eq_of_eventually_filter_lem ?_).2.trans ?_)
  · filter_upwards [aux_sym_10936.box h hG (finsupp_lem_52 h hG g 0 c), aux_sym_10936.box h hG h_step_43354, AuxNs1518.eventually_filter_eq_zero_lem_4 h hG g 0]
      with n e₁ e₂ e₃
    rw [A, e₁.2, ← e₂.2, eq_of_nnreal_lem_359, e₃, mul_zero, add_zero]
  show O.aux_sym_8744 _ ⊞₂ O.aux_sym_8744 _ = _
  exact congrArg (· ⊞₂ _) (h_step_46900.trans ((aux_sym_2044 O.Z hx.aux_sym_8338 (aux_sym_5666.const c) (finsupp_lem_57 m)
    (finsupp_lem_57 0) (d := Finsupp.single m 1) (d' := Finsupp.single 0 1 + Finsupp.single m 1)
    (by simp) (by simp [hm]) (by simp [hm]) (cone.smul ϱ _ (O.aux_lem_7941 h hG (aux_ne_zero_lem_203 m)))
    (cone.smul c _ (O.aux_lem_7941 h hG n₀))).trans (congrArg (· ⊞₂ _)
    (aux_eq_lem_2654 (w := O.G' (aux_sym_253 m)) (a := O.G' (aux_sym_53 g 0)) (b := O.G' (aux_sym_253 0))
      le ((aux_sym_7451 c _ _).symm.trans ((congrArg (c • ·)
      ((O.aux_eq_lem_8526 h hG i₁.aux_sym_208 (AuxNs5555.nnreal_finsupp_lem h hG g 0).aux_sym_208).symm.trans ((congrArg O.aux_sym_8744
        ((aux_sym_7494 _ _).trans (hV.trans (aux_sym_7494 _ _)))).trans
        (O.aux_eq_lem_8526 h hG (AuxNs5555.nnreal_finsupp_lem h hG 1 m).aux_sym_208 (AuxNs5555.nnreal_finsupp_lem h hG 1 0).aux_sym_208)))).trans
      (aux_sym_7451 c _ _)))))))
omit hx hm in
theorem aux_eq_lem_11370 (m : ℕ) : aux_sym_2804 (O.G' (aux_sym_253 m)) ^ 2 = j * aux_sym_197 η := by
  rw [← aux_sym_2604]
  exact O.aux_eq_lem_3194 h hG 1 m
theorem aux_decl_171 (le : c ≤ ϱ) :
    c * c * (j * aux_sym_197 η) + ∫ μ, (((fun _ => c) ⊓ β) μ * ((fun _ => c) ⊓ β) μ : ℝ) ∂O.Z.m ≤
      aux_sym_6129 (O.aux_sym_8744 (auxDef_2135 c x (aux_sym_9634 (aux_sym_253 0)) (aux_sym_9634 (aux_sym_253 m))))
        (c • O.G' (aux_sym_253 0) ⊞₂ O.Z.F ((fun _ => c) ⊓ β) (Finsupp.single 0 1)) := by
  have hδ := (aux_sym_5666.const (p := p) c).min hx.aux_sym_8338.1
  have aux_sym_7648 := (aux_lem_14417 (p := p) (j := j)).aux_sym_352 hm.symm
  have h_step_8232 : AuxNs2909 (aux_sym_1256.aux_sym_352 (aux_sym_9634 (aux_sym_253 0 : aux_sym_7019 p j)) (aux_sym_9634 (aux_sym_253 0 + aux_sym_253 m : aux_sym_7019 p j))) := by
    rw [show aux_sym_9634 (aux_sym_253 0 + aux_sym_253 m : aux_sym_7019 p j) = _ from aux_lem_32335 aux_sym_5913 _ _]
    exact aux_lem_3356 aux_sym_7648
  have h_step_2443 := (O.aux_lem_27726 h hG).aux_sym_2841
  have aux_sym_5426 := (aux_lem_5172 (X := W.M.F) _).1.smul c _ ((hG.aux_lem_32039 h).eqv.aux_sym_35 (aux_sym_10511 h_step_8232))
  have k₀ := O.aux_lem_7941 h hG (aux_ne_zero_lem_203 0)
  have cone := O.Z.aux_lem_11811.cone
  have h_step_43406 := aux_lem_27896 (O.G' (aux_sym_253 0)) (ϱ • O.G' (aux_sym_253 m)) (c • O.G' (aux_sym_253 0))
  rw [eq_of_nnreal_lem_359, eq_of_nnreal_lem_359, aux_sym_2604, aux_eq_lem_11370 h hG] at h_step_43406
  have aux_sym_2350 := aux_lem_27896 (O.G' (aux_sym_253 0)) (O.Z.F β (Finsupp.single m 1))
    (O.Z.F (fun _ => c) (Finsupp.single 0 1 + Finsupp.single m 1))
  rw [(k₀.aux_sym_8338 hx.aux_sym_8338).1 _ (by simp), (k₀.aux_sym_8338 (aux_sym_5666.const c)).1 _ fun e => by
    simpa [hm.symm] using DFunLike.congr_fun e 0] at aux_sym_2350
  have aux_sym_3884 := mul_nonneg ϱ.coe_nonneg ((aux_eq_zero_lem_338 (aux_lem_29603 aux_sym_7648) (h_step_2443.aux_sym_3123 _ (aux_sym_9113 aux_sym_7648))
    (h_step_2443.eqv.aux_sym_35 (aux_sym_9113 aux_sym_7648)) (h_step_2443.eqv.aux_sym_35 (aux_sym_10511 aux_sym_7648))).ge.trans (O.aux_le_lem_5381 _ _))
  have aux_sym_2037 := (aux_eq_zero_lem_338 (aux_lem_29603 h_step_8232) (h_step_2443.aux_sym_3123 _ (aux_sym_9113 h_step_8232)) (h_step_2443.eqv.aux_sym_35 (aux_sym_9113 h_step_8232))
    aux_sym_5426).ge.trans (O.aux_le_lem_5381 _ _)
  have h_step_9564 := ((cone.box _ (cone.smul ϱ _ (O.aux_lem_7941 h hG (aux_ne_zero_lem_203 m))) _
    (cone.smul c _ k₀)).aux_sym_8338 hδ).1 (Finsupp.single 0 1) (by simp)
  rw [aux_sym_876] at h_step_9564
  have aux_sym_1291 := integral_le_lem O.Z hx.aux_sym_8338 (aux_sym_5666.const c) (finsupp_lem_57 0) (finsupp_lem_57 m) hδ
    inf_le_right inf_le_left (d := Finsupp.single 0 1) (d' := Finsupp.single m 1) (by simp)
    (by simp [hm.symm]) (by simp [hm]) (by simp)
  have aux_sym_10798 := O.aux_sym_233 h hG hδ (aux_sym_5426.mono (Z' := aux_sym_9859 (finsetDef_233 _ aux_sym_5913 _)) fun _ _ e =>
    of_zmod_finset_lem_26 aux_sym_5913 (Finset.subset_range_sup_succ _) fun n hn => congrFun e ⟨n, hn⟩)
    (by simp : (Finsupp.single 0 1 : auxDef_270 p) ≠ 0)
  rw [finsupp_lem_17 h hG hx hm le]
  refine le_trans ?_ (aux_lem_27896 _ _ _)
  rw [eq_of_nnreal_lem_359, aux_sym_876 _ (O.G' _), aux_sym_876 _ (O.Z.F _ _), mul_assoc]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ c.2) ?_ <;>
    refine le_trans ?_ ((add_le_add (aux_lem_27896 _ _ _) le_rfl).trans (aux_lem_27896 _ _ _)) <;> linarith
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs1266
