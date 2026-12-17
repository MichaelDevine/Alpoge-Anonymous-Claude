module

public import Proofs.Measure.MeasureZmodPrime162

import Proofs.Measure.MeasureIntegralZmodEqZero5

import Proofs.Measure.MeasureZmodPrimeEq67

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_788
export _root_.aux_sym_4249.aux_sym_1256.aux_sym_788 (auxDef_12924)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_788
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.Eqv
export _root_.aux_sym_4249.aux_sym_1256.Eqv (aux_sym_35)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.Eqv
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs3846
export _root_.aux_sym_4249.aux_sym_1256.AuxNs3846 (smul)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.AuxNs3846
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.Le
export _root_.aux_sym_4249.aux_sym_1256.Le (smul)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.Le
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (aux_eq_zero_lem_1848 sum_lem_175 aux_decl_243 eq_of_nnreal_lem_159 aux_decl_921 aux_eq_lem_9214)
export _root_.aux_sym_4249.aux_sym_1256 (aux_eq_lem_11515 dist_le_lem_121 up)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
open _root_.aux_sym_4249 _root_.aux_sym_4249.aux_sym_1256

open aux_sym_10020 AuxNs355

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p}

variable [W.IsDense] {D : AuxNs413 W} {η l : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ]

theorem finset_eq_of_matrix_zmod_lem {n : ℕ} {E : σ → aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 fun ω α => E α ω)
    (g : Matrix σ σ (ZMod (p ^ n))) (hg : IsUnit g) : zmodFinsetDef_2 W n (fun α => aux_sym_378 (g α) E) = zmodFinsetDef_2 W n E ∧
      zmodFinsetDef_2 W n E = aux_sym_4518 (Finset.range n) fun i => aux_sym_9505 W fun ω α => aux_sym_27 p i (E α ω) :=
  ⟨AuxNs6494.aux_sym_3289 (of_matrix_zmod_lem_5 E hg) hE, finset_eq_lem_114 hE⟩

private theorem aux_eq_lem_2155 {Γ Δ Θ : Type} {A : aux_sym_1797 → Γ} {C : aux_sym_1797 → Δ} {J : aux_sym_1797 → Θ}
    (hind : Indep A C) (hsplit : aux_sym_9505 W A ⊞₂ aux_sym_9505 W C = aux_sym_9505 W J) {y : W.M.F} (hy : aux_sym_34 A y ∨ aux_sym_34 C y) :
    aux_sym_6129 y (aux_sym_9505 W J) = aux_sym_6129 y (aux_sym_9505 W A) + aux_sym_6129 y (aux_sym_9505 W C) := by
  rw [← hsplit, ← (aux_sym_9780 hind).1]
  rcases hy with hy | hy
  · rw [(aux_eq_zero_lem_205 hind hy).1, (aux_eq_zero_lem_205 hind hy).2, add_zero]
  · rw [(aux_sym_9780 hind).1, aux_sym_7494, ← (aux_sym_9780 hind.symm).1, (aux_eq_zero_lem_205 hind.symm hy).1,
      (aux_eq_zero_lem_205 hind.symm hy).2, zero_add]

theorem lt_of_zmod_lem_11 {n : ℕ} {E : σ → aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 fun ω α => E α ω) {B : aux_sym_788}
    (hB : B.Is fun ω α => E α ω) : ∃ h_step_14826, aux_sym_6440.aux_sym_9799 (zmodFinsetDef_2 W n E) h_step_14826 ∧
        (AuxNs3846 (zmodFinsetDef_2 W n E) ∧ B.aux_sym_7508 (zmodFinsetDef_2 W n E)) ∧
      (AuxNs3846 h_step_14826 ∧ B.aux_sym_7508 h_step_14826) ∧ (∀ y, B.aux_sym_10349 W y → aux_sym_6440.AuxNs5301 (zmodFinsetDef_2 W n E) h_step_14826 y) ∧
      ∀ i < n, ∀ y, aux_sym_34 (fun ω α => aux_sym_1611 p i (E α ω)) y → aux_sym_6440.AuxNs5301 (zmodFinsetDef_2 W n E) h_step_14826 y := by
  obtain ⟨D⟩ := aux_lem_16472 (W := W)
  obtain ⟨𝒦, hK'⟩ := aux_exists_lem_532 D hE
  have hK := hK'.flat
  have hKN : ∀ x ∈ 𝒦, AuxNs3846 x ∧ aux_sym_34 (fun ω α => E α ω) x := fun x hx => ⟨hK'.aux_sym_3123 x hx, hK'.fix x hx⟩
  have h_step_20132 := finset_eq_lem_114 (W := W) hE
  have hind : ∀ k ≤ n, Indep (zmodDef_18 k E) (zmodDef_133 k E) := fun k hk => aux_lem_16523 hE hk
  have hsplit : ∀ k ≤ n, aux_sym_9505 W (zmodDef_18 k E) ⊞₂ aux_sym_9505 W (zmodDef_133 k E) = aux_sym_9505 W fun ω α => E α ω :=
      fun k hk => by
    rw [← aux_eq_lem_1934 hk, (aux_sym_9780 (hind k hk)).1]
  have aux_sym_5952 : (aux_sym_9505 W fun ω α => E α ω) ∈ 𝒦 := by
    rw [← hsplit 0 (Nat.zero_le _)]; exact hK.box _ (hK'.low (Nat.zero_le _)) _ (hK'.high 0)
  have hlo : ∀ k ∈ Finset.range n, aux_sym_9505 W (zmodDef_18 k E) ∈ 𝒦 := fun k hk => hK'.low
      (Finset.mem_range.1 hk).le
  have hhi : ∀ k ∈ Finset.range n, aux_sym_9505 W (zmodDef_133 k E) ∈ 𝒦 := fun k _ => hK'.high k
  have hx : zmodFinsetDef_2 W n E ∈ 𝒦 := h_step_20132 ▸ hK.aux_mem_lem_868 hlo
  have hxc : (aux_sym_4518 (Finset.range n) fun k => aux_sym_9505 W (zmodDef_133 k E)) ∈ 𝒦 := hK.aux_mem_lem_868 hhi
  have hon : ∀ z ∈ 𝒦, B.aux_sym_7508 z := fun z hz => aux_sym_34.on (hKN z hz).2 (le_of_eq hB.symm)
  have htop : aux_sym_788.top W B = aux_sym_9505 W fun ω α => E α ω := aux_sym_788.Is.top hB
  have hsum : zmodFinsetDef_2 W n E ⊞₂ (aux_sym_4518 (Finset.range n) fun k => aux_sym_9505 W (zmodDef_133 k E)) = (n : NNReal) •
      aux_sym_788.top W B := by
    rw [htop]
    refine hK.ext (hK.box _ hx _ hxc) (hK.smul _ _ aux_sym_5952) fun z hz => ?_
    rw [hK.add _ hx _ hxc _ hz, h_step_20132, hK.sum_lem_175 hz hlo, hK.sum_lem_175 hz hhi,
      ← Finset.sum_add_distrib, eq_of_nnreal_lem_359,
      Finset.sum_congr rfl fun k hk => (hK.add _ (hlo k hk) _ (hhi k hk) _ hz).symm]
    rw [Finset.sum_congr rfl fun k hk => by rw [hsplit k (Finset.mem_range.1 hk).le]]
    simp
  obtain ⟨h_step_19063, hN', h_step_54922, h_step_1592⟩ := le_of_nnreal_lem_63 ⟨(hKN _ hxc).1, hon _ hxc⟩ (hon _ hx) hsum
  refine ⟨_, h_step_19063, ⟨(hKN _ hx).1, hon _ hx⟩, ⟨hN', h_step_54922⟩,
    fun y hy => (aux_eq_zero_lem_1848 h_step_19063 ⟨(hKN _ hx).1, hon _ hx⟩ ⟨hN', h_step_54922⟩ hy).1, fun i hi y hy => ?_⟩
  have h_step_37921 : auxDef_10189 (fun ω α => aux_sym_1611 p i (E α ω)) fun ω α => E α ω := fun ω ω' e => by
    funext α; exact congrArg (aux_sym_1611 p i) (congrFun e α)
  have h_step_18365 : B.aux_sym_7508 y := aux_sym_34.on hy (by unfold aux_sym_788.auxDef_12924; rw [← hB]; exact aux_le_lem_491 h_step_37921)
  refine h_step_1592 y h_step_18365 ?_
  have heq : ∀ k ∈ Finset.range n, aux_sym_6129 y (aux_sym_788.top W B) = aux_sym_6129 y (aux_sym_9505 W (zmodDef_18 k E)) + aux_sym_6129 y
      (aux_sym_9505 W (zmodDef_133 k E)) :=
    fun k hk => by
      have aux_sym_11025 := (Finset.mem_range.1 hk).le
      rw [htop]
      refine aux_eq_lem_2155 (hind k aux_sym_11025) (hsplit k aux_sym_11025) ?_
      by_cases hik : k ≤ i
      · exact .inr (aux_sym_34.mono hy fun ω ω' e => funext fun α => congrFun e ⟨(α, ⟨i, hi⟩), hik⟩)
      · refine .inl (aux_sym_34.mono hy fun ω ω' e => funext fun α => ?_)
        rw [← eq_of_zmod_lem_174 (not_le.1 hik) aux_sym_11025, show aux_sym_27 p k (E α ω) = _ from congrFun e α,
          eq_of_zmod_lem_174 (not_le.1 hik) aux_sym_11025]
  have h1 := sum_lem_175 y (Finset.range n) fun k => aux_sym_9505 W (zmodDef_18 k E)
  have h2 := sum_lem_175 y (Finset.range n) fun k => aux_sym_9505 W (zmodDef_133 k E)
  rw [h_step_20132]
  calc ((n : NNReal) : ℝ) * aux_sym_6129 y (aux_sym_788.top W B)
      = ∑ k ∈ Finset.range n, (aux_sym_6129 y (aux_sym_9505 W (zmodDef_18 k E)) + aux_sym_6129 y (aux_sym_9505 W (zmodDef_133 k E))) := by
        rw [← Finset.sum_congr rfl heq]; simp
    _ ≤ _ := by rw [Finset.sum_add_distrib]; exact add_le_add h1 h2

theorem aux_sym_7565 {n : ℕ} {E : σ → aux_sym_1797 → ZMod (p ^ (n + 1))} (hE : AuxNs2909 fun ω α => E α ω)
    (g : Matrix σ σ (ZMod (p ^ (n + 1)))) (hg : IsUnit g) (γ : σ → ℕ → ℝ → ℝ≥0)
        (hγ : ∀ α i, aux_sym_5666 p (γ α i))
    (x : σ → W.M.F) (hx : ∀ α, aux_sym_34 (aux_sym_378 (g α) E) (x α))
    (h : ∀ α, aux_sym_7087 (aux_sym_6141 W (n + 1) (aux_sym_378 (g α) E)) (x α) (nnreal_aux_3 D (n + 1) (γ α) (aux_sym_378 (g α) E)))
        (hp : 3 ≤ p) :
    aux_sym_7087 (zmodFinsetDef_2 W (n + 1) E) (aux_sym_4518 Finset.univ x) (aux_sym_4518 Finset.univ fun α =>
      aux_sym_4518 (Finset.range (n + 1)) fun i => D.aux_sym_2265 (γ α i) (aux_sym_623 i (g α) E)) := by
  have key := finset_of_matrix_zmod_lem_2 (D := D) hE hg hγ hx h hp
  convert key using 2
  funext α
  rw [nnreal_aux_3]
  exact aux_eq_lem_11186 fun i hi => by rw [eq_of_zmod_lem_117 _ _ (Finset.mem_range.1 hi)]

theorem iff_of_zmod_lem_17 {n : ℕ} {E : σ → aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 fun ω α => E α ω)
    {τ : Type} [Fintype τ] (i : τ ↪ σ)
    {x y : W.M.F} (hx : aux_sym_34 (fun ω β => E (i β) ω) x) (hy : aux_sym_34 (fun ω β => E (i β) ω) y) :
    aux_sym_7087 (zmodFinsetDef_2 W n E) x y ↔ aux_sym_7087 (zmodFinsetDef_2 W n (E ∘ i)) x y := by
  show distNnrealIInfDef _ x y = 0 ↔ distNnrealIInfDef _ x y = 0
  rw [eq_of_zmod_lem_366 hE i hx hy]

theorem integral_nnreal_le_of_zmod_lem (h : aux_sym_5591 p η l) {j : ℕ} {ϱ : ℝ≥0} {γ} (hγ : aux_sym_5666 p γ)
    {q y : aux_sym_6687 W (j + 1)} (hq : Eqv q)
    (hy : Eqv y) (aux_sym_8639 : ∀ L, AuxNs2909 L → aux_sym_7087 (aux_sym_6141 W (j + 1) L) (q L) (aux_sym_92 D η l j ϱ γ L))
    (ny : ∀ L, AuxNs2909 L → aux_sym_7087 (aux_sym_6141 W (j + 1) L) (y L) (aux_sym_92 D η l j ϱ 0 L))
        {E₁ E₂ : aux_sym_1797 → ZMod (p ^ (j + 1))}
    (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) (C : Finset (OnePoint (ZMod p))) (s) :
    aux_sym_2804 (aux_sym_312 p C (aux_sym_5829 q y E₁ E₂) s) ^ 2 ≤
      2 * (C.card * ϱ) ^ 2 * (j * aux_sym_197 η) + ∫ μ, (measure_integrable_eq_zero_of_finset_lem C).choose μ (γ μ) ∂measureEnnrealDef p ∧
    (2 * (C.card * ϱ) ^ 2 * (j * aux_sym_197 η) + ∫ μ, (measure_integrable_eq_zero_of_finset_lem C).choose μ (γ μ) ∂measureEnnrealDef p ≤
        aux_sym_2804 (aux_sym_312 p C (aux_sym_5829 q y E₁ E₂) s) ^ 2 → 3 ≤ C.card → s ∉ C →
      aux_sym_7087 (zmodFinsetDef_2 W (j + 1) ![E₁, E₂]) (aux_sym_312 p C (aux_sym_5829 q y E₁ E₂) s)
        (((C.card : ℝ≥0) * ϱ) • zmodDef_213 D η l j E₁ E₂ ⊞₂ zmodNnrealFinsetDef_14 D η l j γ C E₁ E₂ s) ∧
      ∀ t : ℝ≥0, AuxNs3846 (aux_sym_312 p C (aux_sym_5829 q y E₁ E₂) s ⊞₂ t • zmodFinsetDef_2 W (j + 1) ![E₁, E₂])) :=
  integral_nnreal_le_of_zmod_lem_2 hE h hγ hq hy aux_sym_8639 ny C s

private theorem aux_eq_lem_8008 {x y : W.M.F} (h : aux_sym_2804 x ≤ aux_sym_2804 y)
    (h' : aux_sym_2804 y ^ 2 ≤ aux_sym_6129 x y) : x = y := by
  have hx : 0 ≤ aux_sym_2804 x := dist_nonneg
  have hd : dist x y ^ 2 ≤ 0 := by simp only [aux_sym_6129] at h'; nlinarith
  exact dist_le_zero.mp (by nlinarith [dist_nonneg (x := x) (y := y)])

private theorem of_nnreal_lem_132 {j : ℕ} {G : aux_sym_6687 W j} (hG : Eqv G) (t : ℝ≥0) : Eqv fun L => t • G L :=
  fun g L hL => by rw [smul_comm, hG g L hL]

theorem aux_sym_8606.eq_of_zmod_nnreal_lem_72 (h : aux_sym_5591 p η l) {j : ℕ} {G : aux_sym_6687 W j} (hG : aux_sym_8606 D η l j G)
    {c ϱ : ℝ≥0} (h_step_2350 : c ≤ ϱ)
    {E : aux_sym_1797 → ZMod (p ^ j)} (hE : AuxNs2909 E) : aux_decl_243 W c (fun E => ϱ • G E) E = c • G E := by
  obtain ⟨E', h_step_42058, hI⟩ := aux_lem_9289 (ZMod (p ^ j)) hE.1
  have hP : AuxNs2909 (aux_sym_352 E E') := aux_sym_3104.mpr ⟨hE, h_step_42058, hI.symm⟩
  rw [eq_of_nnreal_lem_159 (of_nnreal_lem_132 hG.aux_sym_2841.eqv ϱ) c hP]
  obtain ⟨-, -, hI⟩ := aux_sym_3104.mp hP
  have hK := aux_lem_5172 (X := W.M.F) E
  have hpr := dist_le_lem_121 hK.1 hK.2 (ϱ • G E' ⊞₂ c • aux_sym_9505 W fun ω => E ω + E' ω)
  cases j with
  | zero =>
    have hz : ∀ {L : aux_sym_1797 → ZMod (p ^ 0)}, AuxNs2909 L → G L = 0 := fun hL => by
      have h := aux_sym_8606.aux_sym_9005 h hG hL
      rw [Nat.cast_zero, zero_mul] at h
      exact dist_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h)
    have : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.mpr (pow_zero p)
    have hA : (fun ω => E ω + E' ω) = fun _ => (0 : ZMod (p ^ 0)) := funext fun _ =>
        Subsingleton.elim _ _
    rw [hA, aux_eq_zero_lem_579, hz hE, hz h_step_42058, aux_sym_10020.eq_zero_of_nnreal_lem, aux_sym_10020.eq_zero_of_nnreal_lem, aux_sym_4274]
    have h2 := (dist_le_lem_121 hK.1 hK.2 0).2.1
    rw [aux_eq_zero_lem_1076] at h2
    exact dist_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h2.symm)
  | succ n =>
  set A : aux_sym_1797 → ZMod (p ^ (n + 1)) := fun ω => E ω + E' ω with hA
  have h_step_6701 : Indep A E := (Indep.aux_sym_4519 h_step_42058 hI.symm fun a => Equiv.addLeft a).2
  have h_step_13758 : Indep A E' := (Indep.aux_sym_4519 hE hI fun a => Equiv.addRight a).2
  have h_step_43301 : AuxNs2909 A := (Indep.aux_sym_4519 hE hI fun a => Equiv.addRight a).1
  have hfix : ∀ {Γ : Type} (Z : aux_sym_1797 → Γ), _ := fun {Γ} Z => (aux_lem_5172 (X := W.M.F) Z).1
  have h_step_28596 : ∀ {L : aux_sym_1797 → ZMod (p ^ (n + 1))}, AuxNs2909 L → aux_sym_34 L (G L) := fun hL =>
      Eqv.aux_sym_35 hG.aux_sym_2841.eqv hL
  have h_step_27925 : ∀ {L : aux_sym_1797 → ZMod (p ^ (n + 1))}, AuxNs2909 L → AuxNs3846 (G L) := fun hL => hG.aux_sym_2841.aux_sym_3123 _ hL
  have h_step_44322 : aux_sym_34 A (c • aux_sym_9505 W A) := (hfix A).smul c _ (aux_sym_9660 h_step_43301.1)
  have hu : aux_sym_34 E (c • G E) := (hfix E).smul c _ (h_step_28596 hE)
  set z := ϱ • G E' ⊞₂ c • aux_sym_9505 W A with hz
  show proj {y | aux_sym_34 E y} z = c • G E
  set m := proj {y : W.M.F | aux_sym_34 E y} z
  have hnm : aux_sym_2804 m ^ 2 ≤ aux_sym_2804 (c • G E) * aux_sym_2804 m := by
    rw [← hpr.2.1, hz, aux_sym_7494]; exact aux_sym_8606.aux_le_lem_10522 hP h hG h_step_2350 hpr.1
  have h1 : aux_sym_2804 m ≤ aux_sym_2804 (c • G E) := by
    by_contra hlt
    have h0 : 0 ≤ aux_sym_2804 (c • G E) := dist_nonneg
    nlinarith [mul_lt_mul_of_pos_right (not_le.1 hlt) (h0.trans_lt (not_le.1 hlt))]
  have hX : ϱ • G E' = (ϱ - c) • G E' ⊞₂ c • G E' := by rw [aux_sym_2792, tsub_add_cancel_of_le h_step_2350]
  have h_step_34582 : AuxNs3846 ((ϱ - c) • G E' ⊞₂ c • G E') := by rw [← hX]; exact AuxNs3846.smul (h_step_27925 h_step_42058) ϱ
  have h_step_45794 := (dist_eq_lem_155 h_step_13758.symm (AuxNs3846.smul (h_step_27925 h_step_42058) (ϱ - c)) (AuxNs3846.smul (h_step_27925 h_step_42058) c) h_step_34582
    ((hfix E').smul _ _ (h_step_28596 h_step_42058)) ((hfix E').smul _ _ (h_step_28596 h_step_42058)) (hfix A).zero h_step_44322).2.2
  rw [aux_sym_4274, aux_sym_7494 0, aux_sym_4274] at h_step_45794
  have hneg : (fun ω => E ω + -A ω) = fun ω =>
      (((-1 : (ZMod (p ^ (n + 1)))ˣ) : ZMod (p ^ (n + 1))) * E' ω) := by
    funext ω; simp only [hA, Units.val_neg, Units.val_one]; ring
  have hshift := eq_of_nnreal_lem_301 (of_nnreal_lem_132 hG.aux_sym_2841.eqv c) (Le.smul (aux_sym_8606.aux_sym_10656 h hG) c) hE
      h_step_6701.symm fun a => -a
  beta_reduce at hshift
  rw [hneg, hG.unit _ E' h_step_42058] at hshift
  have hzeq : z = (ϱ - c) • G E' ⊞₂ (c • G E ⊞₂ c • aux_sym_9505 W A) := by rw [hz, hX, ← h_step_45794, hshift]
  have h_step_5788 : aux_sym_6129 (c • G E) ((ϱ - c) • G E') = 0 := aux_eq_zero_lem_338 hI (AuxNs3846.smul (h_step_27925 hE) c) hu
      ((hfix E').smul _ _ (h_step_28596 h_step_42058))
  have h_step_2019 : aux_sym_6129 (c • G E) (c • aux_sym_9505 W A) = 0 := aux_eq_zero_lem_338 h_step_6701.symm (AuxNs3846.smul (h_step_27925 hE) c) hu h_step_44322
  have aux_sym_8976 : aux_sym_2804 (c • G E) ^ 2 ≤ aux_sym_6129 (c • G E) z := by
    rw [hzeq]
    have e1 := aux_lem_27896 (c • G E) ((ϱ - c) • G E') (c • G E ⊞₂ c • aux_sym_9505 W A)
    have e2 := aux_lem_27896 (c • G E) (c • G E) (c • aux_sym_9505 W A)
    have aux_sym_7858 := aux_sym_2604 (c • G E)
    linarith
  exact aux_eq_lem_8008 h1 ((aux_sym_8976.trans_eq (aux_sym_876 _ _)).trans (hpr.2.2.1 _ hu))

theorem aux_sym_8606.eq_of_zmod_nnreal_lem_9 (h : aux_sym_5591 p η l) {j : ℕ} {G : aux_sym_6687 W j} (hG : aux_sym_8606 D η l j G)
    {c ϱ : ℝ≥0} (h_step_2350 : c ≤ ϱ)
    {E : aux_sym_1797 → ZMod (p ^ (j + 1))} {E' : aux_sym_1797 → ZMod (p ^ j)} (hE : AuxNs2909 (aux_sym_352 E E')) :
    aux_decl_921 E (c • aux_sym_9505 W (fun ω => E ω + up p j (E' ω)) ⊞₂ ϱ • G E') = c • auxDef_6216 G E := by
  obtain ⟨h_step_20940, h_step_26162, hI⟩ := aux_sym_3104.1 hE
  have hS : AuxNs2909 (aux_sym_352 (aux_sym_1611 p 0 ∘ E) (aux_sym_5456 p j ∘ E)) :=
    h_step_20940.comp (aux_lem_18682 (Equiv.ofBijective _ (zmod_bijective_lem_7 j)))
  obtain ⟨v₀, v₁, h_step_53578⟩ := aux_sym_3104.1 hS
  have aux_sym_6869 : auxDef_10189 E (aux_sym_352 (aux_sym_1611 p 0 ∘ E) (aux_sym_5456 p j ∘ E)) := fun _ _ e => (zmod_bijective_lem_7 j).1 e
  have aux_sym_7538 : auxDef_10189 (aux_sym_352 (aux_sym_1611 p 0 ∘ E) (aux_sym_5456 p j ∘ E)) E := fun _ _ e => by simp [e]
  have iA : Indep (aux_sym_1611 p 0 ∘ E) (aux_sym_352 E' (aux_sym_5456 p j ∘ E)) :=
    ((hI.symm.mono (fun _ _ e => e) aux_sym_7538).aux_lem_58 h_step_53578).2
  have aux_sym_6562 : Indep (aux_sym_5456 p j ∘ E) E' := hI.mono (fun _ _ => congrArg _) fun _ _ e => e
  have hU := (aux_sym_6562.aux_sym_4519 v₁ fun a => Equiv.addRight a).1
  change AuxNs2909 fun ω => (aux_sym_5456 p j ∘ E) ω + E' ω at hU
  have lo : auxDef_10189 (fun ω => (aux_sym_5456 p j ∘ E) ω + E' ω) (aux_sym_352 E' (aux_sym_5456 p j ∘ E)) := fun _ _ e =>
    congrArg (fun a => a.2 + a.1) e
  have hF : aux_sym_9505 W (fun ω => E ω + up p j (E' ω)) = aux_sym_9505 W (aux_sym_1611 p 0 ∘ E) ⊞₂ aux_sym_9505 W fun ω => (aux_sym_5456 p j ∘ E)
      ω + E' ω := by
    rw [← (aux_sym_9780 (iA.mono (fun _ _ e => e) lo)).1]
    refine aux_eq_lem_12077 (fun ω ω' e => (zmod_bijective_lem_7 j).1 ?_) fun ω ω' e => ?_
    · simp only [aux_sym_2557]; exact e
    · have := congrArg (fun a => (aux_sym_1611 p 0 a, aux_sym_5456 p j a)) e
      simp only [aux_sym_2557] at this; exact this
  have aux_sym_3759 := (aux_lem_13361 (W := W) v₀.1).smul c
  have aux_sym_2679 := (aux_lem_5172 _).1.smul c _ (aux_sym_9660 (W := W) v₀.1)
  have aux_sym_9390 := (aux_lem_5172 _).1.smul c _ ((aux_sym_9660 (W := W) hU.1).mono lo)
  have aux_sym_8907 := (aux_lem_5172 (aux_sym_352 E' (aux_sym_5456 p j ∘ E))).1.smul ϱ _
      ((hG.aux_sym_2841.eqv.aux_sym_35 h_step_26162).mono fun _ _ => congrArg Prod.fst)
  rw [hF, aux_sym_7451, ← (dist_eq_lem_62 iA aux_sym_3759 aux_sym_2679 aux_sym_9390 aux_sym_8907).2, aux_eq_lem_9214 aux_sym_6869 aux_sym_7538,
    aux_eq_lem_11515 iA (fun _ _ => congrArg Prod.snd) aux_sym_3759 aux_sym_2679 ((aux_lem_5172 _).1.box _ aux_sym_9390 _ aux_sym_8907),
        aux_sym_7494 _ (ϱ • _),
    ← eq_of_nnreal_lem_159 (of_nnreal_lem_132 hG.aux_sym_2841.eqv ϱ) c (aux_sym_3104.2 ⟨v₁, h_step_26162, aux_sym_6562⟩), hG.eq_of_zmod_nnreal_lem_72 h h_step_2350 v₁,
    auxDef_6216, aux_sym_7451]

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
