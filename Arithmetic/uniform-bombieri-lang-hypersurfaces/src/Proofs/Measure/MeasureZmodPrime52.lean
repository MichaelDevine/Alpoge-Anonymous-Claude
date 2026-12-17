module

public import Proofs.Measure.MeasureMatrixRingHom2

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 AuxNs355
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {σ : Type} [Fintype σ] {n : ℕ}

abbrev zmodDef_18 (i : ℕ) (E : σ → aux_sym_1797 → ZMod (p ^ n)) : aux_sym_1797 → σ → ZMod (p ^ i) := fun ω α => aux_sym_27 p i (E α ω)
abbrev zmodDef_133 (i : ℕ) (E : σ → aux_sym_1797 → ZMod (p ^ n)) : aux_sym_1797 → {a : σ × Fin n // i ≤ a.2} → ZMod p :=
  fun ω a => aux_sym_1611 p a.1.2 (E a.1.1 ω)

structure AuxNs2004 (D : AuxNs413 W) (E : σ → aux_sym_1797 → ZMod (p ^ n)) (𝒦 : Set W.M.F) : Prop where
  flat : AuxNs938 𝒦
  aux_sym_2265 : ∀ {γ}, aux_sym_5666 p γ → ∀ α, ∀ i < n, D.aux_sym_2265 γ (aux_sym_1611 p i ∘ E α) ∈ 𝒦
  aux_sym_3123 : ∀ x ∈ 𝒦, AuxNs3846 x
  fix : ∀ x ∈ 𝒦, aux_sym_34 (fun ω α => E α ω) x
  aux_sym_8746 : ∀ {Δ : Type} (Z : aux_sym_1797 → Δ) (P : σ → ℕ → Prop),
    (∀ ω ω', Z ω = Z ω' ↔ ∀ α, ∀ i < n, P α i → aux_sym_1611 p i (E α ω) = aux_sym_1611 p i (E α ω')) → aux_sym_9505 W Z ∈ 𝒦

namespace AuxNs2004
variable {D : AuxNs413 W} {E : σ → aux_sym_1797 → ZMod (p ^ n)} {𝒦 : Set W.M.F} (h : AuxNs2004 D E 𝒦)
include h
omit [Fintype σ] in
theorem aux_sym_27 (α : σ) {i : ℕ} (hi : i ≤ n) : aux_sym_9505 W (aux_sym_27 p i ∘ E α) ∈ 𝒦 :=
  h.aux_sym_8746 _ (fun β k => β = α ∧ k < i) fun _ _ => (iff_of_zmod_lem_8 hi _ _).trans
    ⟨fun e _ k _ hk => hk.1 ▸ e k hk.2, fun e k hk => e α k (hk.trans_le hi) ⟨rfl, hk⟩⟩
omit [Fintype σ] in
theorem low {i : ℕ} (hi : i ≤ n) : aux_sym_9505 W (zmodDef_18 i E) ∈ 𝒦 :=
  h.aux_sym_8746 _ (fun _ k => k < i) fun _ _ => funext_iff.trans (forall_congr' fun _ => (iff_of_zmod_lem_8 hi _ _).trans
    ⟨fun e k _ hk => e k hk, fun e k hk => e k (hk.trans_le hi) hk⟩)
omit [Fintype σ] in
theorem high (i : ℕ) : aux_sym_9505 W (zmodDef_133 i E) ∈ 𝒦 :=
  h.aux_sym_8746 _ (fun _ k => i ≤ k) fun _ _ => funext_iff.trans
    ⟨fun e α k hk hi => e ⟨(α, ⟨k, hk⟩), hi⟩, fun e a => e _ _ a.1.2.2 a.2⟩
omit [Fintype σ] in
theorem aux_sym_6817 (α : σ) : aux_sym_6141 W n (E α) ∈ 𝒦 := h.flat.aux_mem_lem_868 fun _ hi => h.aux_sym_27 α (Finset.mem_range.1 hi).le
theorem aux_sym_3289 : zmodFinsetDef_2 W n E ∈ 𝒦 := h.flat.aux_mem_lem_868 fun α _ => h.aux_sym_6817 α
omit [Fintype σ] in
theorem nnreal_aux_3 {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, aux_sym_5666 p (γ i)) (α : σ) : nnreal_aux_3 D n γ (E α) ∈ 𝒦 :=
  h.flat.aux_mem_lem_868 fun i hi => h.aux_sym_2265 (hγ i) α i (Finset.mem_range.1 hi)
end AuxNs2004

variable [W.IsDense] [DecidableEq σ] {E L : σ → aux_sym_1797 → ZMod (p ^ n)}
theorem aux_exists_lem_532 (D : AuxNs413 W) (hE : AuxNs2909 fun ω α => E α ω) : ∃ 𝒦, AuxNs2004 D E 𝒦 := by
  classical
  have hd := aux_sym_8692 hE
  obtain ⟨𝒦, flat, aux_sym_2265, mem, -⟩ := D.flat (E := fun a : σ × Fin n => aux_sym_1611 p a.2 ∘ E a.1) hd
  refine ⟨𝒦, flat, fun hγ α i hi => aux_sym_2265 _ (α, ⟨i, hi⟩) hγ, fun x hx => (mem x hx).1,
    fun x hx => (mem x hx).2.mono fun ω ω' e => funext fun a => congrArg (aux_sym_1611 p a.2) (congrFun e a.1), fun Z P aux_sym_5944 => ?_⟩
  rw [eq_of_finset_lem_384 hd (Finset.univ.filter fun a => P a.1 a.2) fun ω ω' => (aux_sym_5944 ω ω').trans
    ⟨fun e a ha => e _ _ a.2.2 (Finset.mem_filter.1 ha).2, fun e α i hi hP => e (α, ⟨i, hi⟩) (by simpa using hP)⟩]
  refine flat.aux_mem_lem_868 fun a _ => ?_
  rw [← D.one _ ((aux_iff_lem_1763.1 hd).1 a)]
  exact aux_sym_2265 _ a (aux_sym_5666.const 1)

omit [W.IsDense] in
theorem aux_lem_13317 (hE : AuxNs2909 fun ω α => E α ω) {i : ℕ} (hi : i ≤ n) : AuxNs2909 (zmodDef_18 i E) := by
  have := hE.comp (aux_lem_30302 ((ZMod.castHom (pow_dvd_pow p hi) (ZMod (p ^ i))).toAddMonoidHom.compLeft σ)
    (ZMod.castHom_surjective (pow_dvd_pow p hi)).comp_left)
  convert this using 1
  funext ω α
  exact zmod_eq_lem_170 hi _

theorem finset_eq_lem_114 (hE : AuxNs2909 fun ω α => E α ω) : zmodFinsetDef_2 W n E = aux_sym_4518 (Finset.range n) fun i => aux_sym_9505 W (zmodDef_18 i E) := by
  obtain ⟨D⟩ := aux_lem_16472 (W := W)
  obtain ⟨𝒦, h⟩ := aux_exists_lem_532 D hE
  refine (h.flat.eq_of_finset_lem_68 fun α _ i hi => h.aux_sym_27 α (Finset.mem_range.1 hi).le).trans (aux_eq_lem_11186 fun i hi => ?_)
  exact (eq_of_finset_lem_384 (e := fun α => aux_sym_27 p i ∘ E α) (aux_lem_13317 hE (Finset.mem_range.1 hi).le) Finset.univ
    fun _ _ => by simp [funext_iff]).symm

omit [W.IsDense] [Fintype σ] [DecidableEq σ] in
theorem AuxNs6494.aux_eq_lem_10333 (h : AuxNs6494 E L) {i : ℕ} (hi : i ≤ n) : aux_sym_9505 W (zmodDef_18 i L) = aux_sym_9505 W (zmodDef_18 i E) :=
  aux_eq_lem_12077 (fun ω ω' e => funext ((h i hi ω ω').1 (congrFun e))) fun ω ω' e => funext ((h i hi ω ω').2 (congrFun e))

theorem AuxNs6494.aux_sym_3289 (h : AuxNs6494 E L) (hE : AuxNs2909 fun ω α => E α ω) : zmodFinsetDef_2 W n L = zmodFinsetDef_2 W n E := by
  rw [finset_eq_lem_114 hE, finset_eq_lem_114 (h.aux_sym_4795 hE)]
  exact aux_eq_lem_11186 fun i hi => h.aux_eq_lem_10333 (Finset.mem_range.1 hi).le

omit [W.IsDense] in
theorem aux_lem_16523 (hE : AuxNs2909 fun ω α => E α ω) {i : ℕ} (hi : i ≤ n) : Indep (zmodDef_18 i E) (zmodDef_133 i E) :=
  aux_lem_4968 (aux_sym_8692 hE) (fun a => a.2 < i)
    (fun _ _ e => funext fun α => (iff_of_zmod_lem_8 hi _ _).2 fun k hk => e (α, ⟨k, hk.trans_le hi⟩) hk)
    fun _ _ e => funext fun a => e a.1 a.2.not_gt

omit [W.IsDense] [Fintype σ] [DecidableEq σ] in
theorem aux_eq_lem_1934 {i : ℕ} (hi : i ≤ n) : aux_sym_9505 W (aux_sym_352 (zmodDef_18 i E) (zmodDef_133 i E)) = aux_sym_9505 W fun ω α => E α ω := by
  refine aux_eq_lem_12077 (fun ω ω' e => Prod.ext (funext fun α => congrArg (aux_sym_27 p i) (congrFun e α))
    (funext fun a => congrArg (aux_sym_1611 p a.1.2) (congrFun e a.1.1))) fun ω ω' e => funext fun α => (zmod_bijective_lem_5 n).1 ?_
  funext k
  rcases lt_or_ge k.1 i with hk | hk
  · exact (iff_of_zmod_lem_8 hi _ _).1 (congrFun (congrArg Prod.fst e) α) k hk
  · exact congrFun (congrArg Prod.snd e) ⟨(α, k), hk⟩

theorem le_of_nnreal_lem_63 {B : aux_sym_788} {x aux_sym_10735 : W.M.F} (hxc : AuxNs3846 aux_sym_10735 ∧ B.aux_sym_7508 aux_sym_10735) (hx : B.aux_sym_7508 x) {ϱ : ℝ≥0}
    (h : x ⊞₂ aux_sym_10735 = ϱ • B.top W) : aux_sym_6440.aux_sym_9799 x (aux_sym_10735 ⊞₂ ϱ • B.aux_sym_191 W) ∧ AuxNs3846 (aux_sym_10735 ⊞₂ ϱ • B.aux_sym_191 W) ∧
      B.aux_sym_7508 (aux_sym_10735 ⊞₂ ϱ • B.aux_sym_191 W) ∧
      ∀ u, B.aux_sym_7508 u → ϱ * aux_sym_6129 u (B.top W) ≤ aux_sym_6129 u x + aux_sym_6129 u aux_sym_10735 → aux_sym_6440.AuxNs5301 x (aux_sym_10735 ⊞₂ ϱ • B.aux_sym_191 W) u := by
  have aux_sym_2786 : ϱ • B.aux_sym_191 W ⊞₂ ϱ • B.top W = 0 := aux_lem_20007 ((aux_sym_7494 _ _).trans B.aux_sym_2786) ϱ
  have par : ∀ u : W.M.F, B.aux_sym_7508 u → aux_sym_10020.aux_sym_5591 (ϱ • B.aux_sym_191 W) (ϱ • B.top W) u := fun u hu =>
    (aux_sym_10020.aux_sym_5591.symm ((B.aux_sym_2786.aux_sym_6701 u).1 (aux_sym_788.aux_lem_21342 hu))).aux_lem_238 ϱ
  have aux_sym_1109 : aux_sym_6440.aux_sym_9799 x (aux_sym_10735 ⊞₂ ϱ • B.aux_sym_191 W) := by
    rw [aux_sym_6440.aux_sym_9799, ← aux_sym_10020.aux_sym_5591.aux_lem_58 aux_sym_2786 (par x hx) (par aux_sym_10735 hxc.2), h, aux_sym_7494]
    exact aux_sym_2786
  refine ⟨aux_sym_1109, (of_nnreal_lem_262 B.aux_sym_2786 ⟨B.aux_sym_3123.1, B.aux_lem_7423.1.aux_sym_6757⟩ ⟨B.aux_sym_3123.2, B.aux_lem_7423.2.aux_sym_6757⟩ hxc.1
    (aux_sym_788.aux_lem_21342 hxc.2) ϱ).2, (aux_sym_6925 B).1.box _ hxc.2 _ ((aux_sym_6925 B).1.smul _ _ B.aux_lem_7423.2), fun u hu e => ?_⟩
  have h₁ := aux_lem_27896 u x aux_sym_10735
  have h₂ : aux_sym_6129 u (ϱ • B.aux_sym_191 W) + aux_sym_6129 u (ϱ • B.top W) = 0 := par u hu
  rw [h] at h₁
  rw [aux_sym_1109.aux_sym_6701, aux_sym_10020.aux_sym_5591.aux_lem_27896 aux_sym_2786 (par aux_sym_10735 hxc.2) (par u hu)]
  rw [eq_of_nnreal_lem_359 _ u (B.top W)] at h₁ h₂
  linarith

theorem aux_lt_lem_943 (hE : AuxNs2909 fun ω α => E α ω) {B : aux_sym_788} (hB : B.Is fun ω α => E α ω) :
    ∃ h_step_14826, aux_sym_6440.aux_sym_9799 (zmodFinsetDef_2 W n E) h_step_14826 ∧ (AuxNs3846 (zmodFinsetDef_2 W n E) ∧ B.aux_sym_7508 (zmodFinsetDef_2 W n E)) ∧
      (AuxNs3846 h_step_14826 ∧ B.aux_sym_7508 h_step_14826) ∧ (∀ y, B.aux_sym_10349 W y → aux_sym_6440.AuxNs5301 (zmodFinsetDef_2 W n E) h_step_14826 y) ∧
      ∀ i < n, ∀ y, aux_sym_34 (fun ω α => aux_sym_1611 p i (E α ω)) y → aux_sym_6440.AuxNs5301 (zmodFinsetDef_2 W n E) h_step_14826 y := by
  obtain ⟨D⟩ := aux_lem_16472 (W := W)
  obtain ⟨𝒦, h⟩ := aux_exists_lem_532 D hE
  have le : ∀ i ∈ Finset.range n, i ≤ n := fun i hi => (Finset.mem_range.1 hi).le
  have on : ∀ x ∈ 𝒦, AuxNs3846 x ∧ B.aux_sym_7508 x := fun x hx => ⟨h.aux_sym_3123 x hx, (h.fix x hx).on hB.ge⟩
  have high : (aux_sym_4518 (Finset.range n) fun i => aux_sym_9505 W (zmodDef_133 i E)) ∈ 𝒦 := h.flat.aux_mem_lem_868 fun i _ => h.high i
  have sum : zmodFinsetDef_2 W n E ⊞₂ (aux_sym_4518 (Finset.range n) fun i => aux_sym_9505 W (zmodDef_133 i E)) = (n : ℝ≥0) • B.top W := by
    rw [finset_eq_lem_114 hE, ← h.flat.aux_sym_8544 (fun i hi => h.low (le i hi)) fun i _ => h.high i,
      aux_eq_lem_11186 fun i hi => (aux_sym_9780 (aux_lem_16523 hE (le i hi))).1.symm.trans (aux_eq_lem_1934 (le i hi)),
      nnreal_card_eq_of_finset_lem, Finset.card_range, hB.top]
  obtain ⟨aux_sym_2786, aux_sym_3123, aux_sym_10396, aux_sym_10934⟩ := le_of_nnreal_lem_63 (on _ high) (on _ h.aux_sym_3289).2 sum
  refine ⟨_, aux_sym_2786, on _ h.aux_sym_3289, ⟨aux_sym_3123, aux_sym_10396⟩, fun y hy => (aux_eq_zero_lem_1848 aux_sym_2786 (on _ h.aux_sym_3289) ⟨aux_sym_3123, aux_sym_10396⟩ hy).1, fun i hi y hy => ?_⟩
  refine aux_sym_10934 y ((hy.mono fun ω ω' e => funext fun α => congrArg _ (congrFun e α)).on hB.ge) ?_
  have aux_sym_805 : ∀ k ∈ Finset.range n, aux_sym_6129 y (B.top W) = aux_sym_6129 y (aux_sym_9505 W (zmodDef_18 k E)) + aux_sym_6129 y (aux_sym_9505 W (zmodDef_133 k E)) := by
    intro k hk
    have ind := aux_lem_16523 hE (le k hk)
    rw [hB.top, ← aux_eq_lem_1934 (le k hk)]
    rcases lt_or_ge i k with hik | hik
    · obtain ⟨e₁, e₂⟩ := aux_eq_zero_lem_205 ind (hy.mono fun ω ω' e => funext fun α =>
        (iff_of_zmod_lem_8 (le k hk) _ _).1 (congrFun e α) i hik)
      rw [e₁, e₂, add_zero]
    · obtain ⟨e₁, e₂⟩ := aux_eq_zero_lem_205 ind.symm (hy.mono fun ω ω' e => funext fun α => congrFun e ⟨(α, ⟨i, hi⟩), hik⟩)
      rw [e₂, zero_add, ← e₁]
      exact congrArg _ (aux_eq_lem_12077 (fun _ _ e => congrArg Prod.swap e) fun _ _ e => congrArg Prod.swap e)
  rw [finset_eq_lem_114 hE]
  refine le_trans (le_of_eq ?_) (add_le_add (sum_lem_175 y _ _) (sum_lem_175 y _ _))
  rw [← Finset.sum_add_distrib, ← Finset.sum_congr rfl aux_sym_805]
  simp

end aux_sym_4249.aux_sym_1256
