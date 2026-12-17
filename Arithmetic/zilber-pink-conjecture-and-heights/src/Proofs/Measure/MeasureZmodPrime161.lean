module

public import Proofs.Measure.MeasureMatrixRingHom5

namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_788
export _root_.aux_sym_4249.aux_sym_1256.aux_sym_788 (aux_sym_3123)
end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256.aux_sym_788
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
export _root_.aux_sym_4249.aux_sym_1256 (aux_sym_9868 aux_lem_30302 aux_eq_lem_11186 nnreal_card_eq_of_finset_lem)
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
theorem aux_sym_27 (α : σ) {i : ℕ} (hi : i ≤ n) : aux_sym_9505 W (aux_sym_27 p i ∘ E α) ∈ 𝒦 := by
  refine h.aux_sym_8746 _ (fun β k => β = α ∧ k < i) fun ω ω' => ?_
  rw [Function.comp_apply, Function.comp_apply, iff_of_zmod_lem_8 hi]
  exact ⟨fun hd => by rintro β k - ⟨rfl, hk⟩; exact hd k hk, fun hd k hk => hd α k (hk.trans_le hi) ⟨rfl, hk⟩⟩

omit [Fintype σ] in
theorem low {i : ℕ} (hi : i ≤ n) : aux_sym_9505 W (zmodDef_18 i E) ∈ 𝒦 := by
  refine h.aux_sym_8746 _ (fun _ k => k < i) fun ω ω' => ?_
  simp only [zmodDef_18, funext_iff, iff_of_zmod_lem_8 hi]
  exact ⟨fun hd β k _ hk => hd β k hk, fun hd β k hk => hd β k (hk.trans_le hi) hk⟩

omit [Fintype σ] in
theorem high (i : ℕ) : aux_sym_9505 W (zmodDef_133 i E) ∈ 𝒦 := by
  refine h.aux_sym_8746 _ (fun _ k => i ≤ k) fun ω ω' => ?_
  simp only [zmodDef_133, funext_iff, Subtype.forall, Prod.forall, Fin.forall_iff]

omit [Fintype σ] in
theorem aux_sym_6817 (α : σ) : aux_sym_6141 W n (E α) ∈ 𝒦 := by
  exact h.flat.aux_mem_lem_868 fun i hi => h.aux_sym_27 α (Finset.mem_range.1 hi).le

theorem aux_sym_3289 : zmodFinsetDef_2 W n E ∈ 𝒦 := by
  exact h.flat.aux_mem_lem_868 fun α _ => h.aux_sym_6817 α

omit [Fintype σ] in
theorem nnreal_aux_3 {γ : ℕ → ℝ → ℝ≥0} (hγ : ∀ i, aux_sym_5666 p (γ i)) (α : σ) : nnreal_aux_3 D n γ (E α) ∈ 𝒦 := by
  exact h.flat.aux_mem_lem_868 fun i hi => h.aux_sym_2265 (hγ i) α i (Finset.mem_range.1 hi)

end AuxNs2004

variable [W.IsDense] [DecidableEq σ] {E L : σ → aux_sym_1797 → ZMod (p ^ n)}

theorem aux_exists_lem_532 (D : AuxNs413 W) (hE : AuxNs2909 fun ω α => E α ω) : ∃ 𝒦, AuxNs2004 D E 𝒦 := by
  classical
  have hF := aux_sym_8692 hE
  obtain ⟨𝒦, aux_sym_10493, h_step_44527, hfix, -⟩ := AuxNs413.flat D hF
  refine ⟨𝒦, aux_sym_10493, fun hγ α i hi => h_step_44527 _ (α, ⟨i, hi⟩) hγ, fun x hx => (hfix x hx).1,
    fun x hx => (hfix x hx).2.mono fun ω ω' hw => funext fun q => congrArg (aux_sym_1611 p q.2) (congrFun hw q.1),
    fun Z P aux_sym_5944 => ?_⟩
  rw [eq_of_finset_lem_384 hF (Finset.univ.filter fun q : σ × Fin n => P q.1 q.2) fun ω ω' => by
    rw [aux_sym_5944]; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.forall, Fin.forall_iff, Function.comp_apply]]
  refine aux_sym_10493.aux_mem_lem_868 fun q _ => ?_
  rw [← D.one (aux_sym_1611 p q.2 ∘ E q.1) ((aux_iff_lem_1763.1 hF).1 q)]
  exact h_step_44527 1 q aux_sym_2444.aux_lem_24873

omit [W.IsDense] in
theorem aux_lem_13317 (hE : AuxNs2909 fun ω α => E α ω) {i : ℕ} (hi : i ≤ n) : AuxNs2909 (zmodDef_18 i E) := by
  let c := ZMod.castHom (pow_dvd_pow p hi) (ZMod (p ^ i))
  have hf : Function.Surjective (AddMonoidHom.compLeft c.toAddMonoidHom σ) := fun v =>
    ⟨fun α => (ZMod.ringHom_surjective c (v α)).choose,
      funext fun α => (ZMod.ringHom_surjective c (v α)).choose_spec⟩
  convert hE.comp (aux_lem_30302 _ hf) using 1
  funext ω α
  exact zmod_eq_lem_170 hi (E α ω)

theorem finset_eq_lem_114 (hE : AuxNs2909 fun ω α => E α ω) : zmodFinsetDef_2 W n E = aux_sym_4518 (Finset.range n) fun i => aux_sym_9505 W (zmodDef_18 i E) := by
  obtain ⟨D⟩ := aux_lem_16472 (W := W)
  obtain ⟨𝒦, h⟩ := aux_exists_lem_532 D hE
  unfold zmodFinsetDef_2 aux_sym_6141
  rw [h.flat.eq_of_finset_lem_68 (u := fun α i => aux_sym_9505 W (aux_sym_27 p i ∘ E α)) fun α _ i hi => h.aux_sym_27 α (Finset.mem_range.1 hi).le]
  exact aux_eq_lem_11186 fun i hi => (eq_of_finset_lem_384 (e := fun α => aux_sym_27 p i ∘ E α) (aux_lem_13317 hE (Finset.mem_range.1 hi).le)
    Finset.univ fun ω ω' => by simp [funext_iff]).symm

omit [W.IsDense] [Fintype σ] [DecidableEq σ] in
theorem AuxNs6494.aux_eq_lem_10333 (h : AuxNs6494 E L) {i : ℕ} (hi : i ≤ n) : aux_sym_9505 W (zmodDef_18 i L) = aux_sym_9505 W (zmodDef_18 i E) := by
  exact aux_eq_lem_12077 (fun ω ω' hw => funext ((h i hi ω ω').1 (congrFun hw)))
    fun ω ω' hw => funext ((h i hi ω ω').2 (congrFun hw))

theorem AuxNs6494.aux_sym_3289 (h : AuxNs6494 E L) (hE : AuxNs2909 fun ω α => E α ω) : zmodFinsetDef_2 W n L = zmodFinsetDef_2 W n E := by
  rw [finset_eq_lem_114 (h.aux_sym_4795 hE), finset_eq_lem_114 hE]
  exact aux_eq_lem_11186 fun i hi => h.aux_eq_lem_10333 (Finset.mem_range.1 hi).le

omit [W.IsDense] in
theorem aux_lem_16523 (hE : AuxNs2909 fun ω α => E α ω) {i : ℕ} (hi : i ≤ n) : Indep (zmodDef_18 i E) (zmodDef_133 i E) := by
  exact aux_lem_4968 (aux_sym_8692 hE) (fun q : σ × Fin n => (q.2 : ℕ) < i)
    (fun ω ω' hd => funext fun α => (iff_of_zmod_lem_8 hi _ _).2 fun k hk => hd (α, ⟨k, hk.trans_le hi⟩) hk)
    fun ω ω' hd => funext fun a => hd a.1 (not_lt.2 a.2)

omit [W.IsDense] [Fintype σ] [DecidableEq σ] in
theorem aux_eq_lem_1934 {i : ℕ} (hi : i ≤ n) : aux_sym_9505 W (aux_sym_352 (zmodDef_18 i E) (zmodDef_133 i E)) = aux_sym_9505 W fun ω α => E α ω := by
  refine aux_eq_lem_12077 (fun ω ω' hw => Prod.ext (funext fun α => congrArg (aux_sym_27 p i) (congrFun hw α))
    (funext fun a => congrArg (aux_sym_1611 p a.1.2) (congrFun hw a.1.1))) fun ω ω' hw => funext fun α => ?_
  have h2 := (iff_of_zmod_lem_8 le_rfl (E α ω) (E α ω')).2 fun k hk => by
    by_cases hki : k < i
    · exact (iff_of_zmod_lem_8 hi _ _).1 (congrFun (congrArg Prod.fst hw) α) k hki
    · exact congrFun (congrArg Prod.snd hw) ⟨(α, ⟨k, hk⟩), not_lt.1 hki⟩
  rwa [eq_of_zmod_lem_193, eq_of_zmod_lem_193] at h2

private theorem aux_lem_11032 (B : aux_sym_788) {q : W.M.F} (hq : aux_sym_6945 q) : B.aux_sym_10349 W q :=
  AuxNs6681.aux_sym_90 (I := ∅) (fun g _ _ _ => by rw [hq B.g⁻¹, hq g]) (Finset.disjoint_empty_right _)

omit [W.IsDense] in
private theorem of_nnreal_lem_265 {B : aux_sym_788} {y : W.M.F} (hy : B.aux_sym_7508 y) (c : ℝ≥0) : B.aux_sym_7508 (c • y) := by
  show AuxNs6681 B.I (B.g⁻¹ • c • y)
  rw [smul_comm]
  exact fun g I' hr hd => by rw [smul_comm, hy g I' hr hd]

omit [W.IsDense] in
private theorem sum_le_of_finset_lem_70 (y : W.M.F) {τ : Type} (s : Finset τ) (u : τ → W.M.F) :
    ∑ j ∈ s, aux_sym_6129 y (u j) ≤ aux_sym_6129 y (aux_sym_4518 s u) := by
  rw [aux_sym_4518, ← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.foldr_cons, List.sum_cons]; linarith [aux_lem_27896 y (u a) (l.map u |>.foldr (· ⊞₂ ·) 0)]

theorem le_of_nnreal_lem_63 {B : aux_sym_788} {x aux_sym_10735 : W.M.F} (hxc : AuxNs3846 aux_sym_10735 ∧ B.aux_sym_7508 aux_sym_10735) (hx : B.aux_sym_7508 x) {ϱ : ℝ≥0}
    (h : x ⊞₂ aux_sym_10735 = ϱ • B.top W) : aux_sym_6440.aux_sym_9799 x (aux_sym_10735 ⊞₂ ϱ • B.aux_sym_191 W) ∧ AuxNs3846 (aux_sym_10735 ⊞₂ ϱ • B.aux_sym_191 W) ∧
      B.aux_sym_7508 (aux_sym_10735 ⊞₂ ϱ • B.aux_sym_191 W) ∧
      ∀ u, B.aux_sym_7508 u → ϱ * aux_sym_6129 u (B.top W) ≤ aux_sym_6129 u x + aux_sym_6129 u aux_sym_10735 → aux_sym_6440.AuxNs5301 x (aux_sym_10735 ⊞₂ ϱ • B.aux_sym_191 W) u := by
  have h_step_14239 : AuxNs3846 x := fun q hq => by
    have h1 := aux_lem_27896 q x aux_sym_10735
    rw [h, eq_of_nnreal_lem_359, aux_sym_876 q x, aux_sym_876 q aux_sym_10735, aux_sym_9868 hxc.1 hxc.2 (aux_lem_11032 B hq), aux_sym_876 q] at h1
    nlinarith [mul_nonpos_of_nonneg_of_nonpos ϱ.coe_nonneg ((aux_sym_788.aux_sym_3123 B).1 q hq)]
  rcases eq_or_ne ϱ 0 with rfl | h_step_2350
  · rw [aux_sym_10020.nnreal_eq_zero_lem_2] at h
    rw [aux_sym_10020.nnreal_eq_zero_lem_2, aux_sym_4274]
    refine ⟨h, hxc.1, hxc.2, fun u _ hu => (aux_sym_6440.aux_sym_9799.aux_iff_lem_232 h).2 ?_⟩
    have h1 := aux_lem_27896 u x aux_sym_10735
    rw [h, aux_eq_zero_lem_235] at h1
    show aux_sym_6129 u x + aux_sym_6129 u aux_sym_10735 = 0
    simp only [NNReal.coe_zero, zero_mul] at hu
    linarith
  have h_step_14939 : ∀ y : W.M.F, ϱ • ϱ⁻¹ • y = y := fun y => by rw [smul_smul, mul_inv_cancel₀ h_step_2350, one_smul]
  have h1 : ϱ⁻¹ • x ⊞₂ ϱ⁻¹ • aux_sym_10735 = B.top W := by rw [← aux_sym_7451, h, smul_smul, inv_mul_cancel₀ h_step_2350, one_smul]
  obtain ⟨h_step_19063, hN, hon, hk⟩ := aux_sym_158 ⟨h_step_14239.smul _, of_nnreal_lem_265 hx _⟩ ⟨hxc.1.smul _, of_nnreal_lem_265 hxc.2 _⟩ h1
  have aux_sym_2202 : ϱ • (ϱ⁻¹ • aux_sym_10735 ⊞₂ B.aux_sym_191 W) = aux_sym_10735 ⊞₂ ϱ • B.aux_sym_191 W := by rw [aux_sym_7451, h_step_14939]
  refine ⟨by simpa only [h_step_14939, aux_sym_2202] using h_step_19063.smul ϱ, aux_sym_2202 ▸ hN.smul ϱ, aux_sym_2202 ▸ of_nnreal_lem_265 hon ϱ, fun u hu hle => ?_⟩
  have hk := (hk u hu).2 (by
    rw [eq_of_nnreal_lem_359, eq_of_nnreal_lem_359, ← mul_add]
    calc aux_sym_6129 u (B.top W) = ((ϱ⁻¹ : ℝ≥0) : ℝ) * (ϱ * aux_sym_6129 u (B.top W)) := by
          rw [← mul_assoc, ← NNReal.coe_mul, inv_mul_cancel₀ h_step_2350, NNReal.coe_one, one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hle (ϱ⁻¹).coe_nonneg)
  simpa only [h_step_14939, aux_sym_2202] using h_step_19063.of_nnreal_lem_149 hk ϱ

theorem aux_lt_lem_943 (hE : AuxNs2909 fun ω α => E α ω) {B : aux_sym_788} (hB : B.Is fun ω α => E α ω) :
    ∃ h_step_14826, aux_sym_6440.aux_sym_9799 (zmodFinsetDef_2 W n E) h_step_14826 ∧ (AuxNs3846 (zmodFinsetDef_2 W n E) ∧ B.aux_sym_7508 (zmodFinsetDef_2 W n E)) ∧
      (AuxNs3846 h_step_14826 ∧ B.aux_sym_7508 h_step_14826) ∧ (∀ y, B.aux_sym_10349 W y → aux_sym_6440.AuxNs5301 (zmodFinsetDef_2 W n E) h_step_14826 y) ∧
      ∀ i < n, ∀ y, aux_sym_34 (fun ω α => aux_sym_1611 p i (E α ω)) y → aux_sym_6440.AuxNs5301 (zmodFinsetDef_2 W n E) h_step_14826 y := by
  obtain ⟨D⟩ := aux_lem_16472 (W := W)
  obtain ⟨𝒦, h⟩ := aux_exists_lem_532 D hE
  have hon : ∀ x ∈ 𝒦, AuxNs3846 x ∧ B.aux_sym_7508 x := fun x hx => ⟨h.aux_sym_3123 x hx, (h.fix x hx).on hB.ge⟩
  have hm : ∀ i ∈ Finset.range n, aux_sym_9505 W (zmodDef_18 i E) ∈ 𝒦 := fun i hi => h.low (Finset.mem_range.1 hi).le
  have hm' : ∀ i ∈ Finset.range n, aux_sym_9505 W (zmodDef_133 i E) ∈ 𝒦 := fun i _ => h.high i
  have hmm : ∀ i ∈ Finset.range n, aux_sym_9505 W (zmodDef_18 i E) ⊞₂ aux_sym_9505 W (zmodDef_133 i E) ∈ 𝒦 :=
    fun i hi => h.flat.box _ (hm i hi) _ (hm' i hi)
  have hT : ∀ i ≤ n, B.top W = aux_sym_9505 W (aux_sym_352 (zmodDef_18 i E) (zmodDef_133 i E)) := fun i hi => by rw [hB.top, aux_eq_lem_1934 hi]
  have hsum : zmodFinsetDef_2 W n E ⊞₂ aux_sym_4518 (Finset.range n) (fun i => aux_sym_9505 W (zmodDef_133 i E)) = (n : ℝ≥0) • B.top W := by
    rw [finset_eq_lem_114 hE, show (n : ℝ≥0) = ((Finset.range n).card : ℝ≥0) by simp, ← nnreal_card_eq_of_finset_lem,
      aux_eq_lem_11186 fun i hi => (hT i (Finset.mem_range.1 hi).le).trans (aux_sym_9780 (aux_lem_16523 hE (Finset.mem_range.1 hi).le)).1]
    refine h.flat.ext (h.flat.box _ (h.flat.aux_mem_lem_868 hm) _ (h.flat.aux_mem_lem_868 hm')) (h.flat.aux_mem_lem_868 hmm) fun z hz => ?_
    rw [h.flat.add _ (h.flat.aux_mem_lem_868 hm) _ (h.flat.aux_mem_lem_868 hm') _ hz, h.flat.sum_lem_175 hz hm, h.flat.sum_lem_175 hz hm',
      h.flat.sum_lem_175 hz hmm, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i hi => (h.flat.add _ (hm i hi) _ (hm' i hi) _ hz).symm
  have hx := hon _ h.aux_sym_3289
  obtain ⟨h_step_19063, hN, h_step_23016, hk⟩ := le_of_nnreal_lem_63 (hon _ (h.flat.aux_mem_lem_868 hm')) hx.2 hsum
  refine ⟨_, h_step_19063, hx, ⟨hN, h_step_23016⟩, fun y hy => (h_step_19063.aux_sym_6701 y).2 ?_, fun i hi y hy => ?_⟩
  · rw [aux_sym_876 y, aux_sym_876 y, aux_sym_9868 hx.1 hx.2 hy, aux_sym_9868 hN h_step_23016 hy, add_zero]
  have h_step_40408 : aux_sym_34 (fun ω α => E α ω) y := hy.mono fun ω ω' hw => funext fun α => congrArg (aux_sym_1611 p i) (congrFun hw α)
  refine hk y (h_step_40408.on hB.ge) ?_
  have key : ∀ j ∈ Finset.range n, aux_sym_6129 y (B.top W) = aux_sym_6129 y (aux_sym_9505 W (zmodDef_18 j E)) + aux_sym_6129 y (aux_sym_9505 W (zmodDef_133 j E)) := by
    intro j hj
    have hjn := (Finset.mem_range.1 hj).le
    rcases lt_or_ge i j with hij | hji
    · have hl : aux_sym_34 (zmodDef_18 j E) y := hy.mono fun ω ω' hw => funext fun α =>
        (iff_of_zmod_lem_8 hjn _ _).1 (congrFun hw α) i hij
      obtain ⟨e1, e2⟩ := aux_eq_zero_lem_205 (aux_lem_16523 hE hjn) hl
      rw [hT j hjn, e1, e2, add_zero]
    · have hh : aux_sym_34 (zmodDef_133 j E) y := hy.mono fun ω ω' hw => funext fun α => congrFun hw ⟨(α, ⟨i, hi⟩), hji⟩
      obtain ⟨e1, e2⟩ := aux_eq_zero_lem_205 (aux_lem_16523 hE hjn).symm hh
      rw [hT j hjn, aux_eq_lem_12077 (Z' := aux_sym_352 (zmodDef_133 j E) (zmodDef_18 j E)) (fun ω ω' hw => Prod.ext (congrArg Prod.snd hw)
        (congrArg Prod.fst hw)) (fun ω ω' hw => Prod.ext (congrArg Prod.snd hw) (congrArg Prod.fst hw)), e1, e2, zero_add]
  have hs := Finset.sum_congr rfl key
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
  rw [finset_eq_lem_114 hE, NNReal.coe_natCast, hs]
  linarith [sum_le_of_finset_lem_70 y (Finset.range n) fun j => aux_sym_9505 W (zmodDef_18 j E), sum_le_of_finset_lem_70 y (Finset.range n) fun j => aux_sym_9505 W (zmodDef_133 j E)]

end aux_sym_4249.aux_sym_6157.aux_sym_4249.aux_sym_1256
