import Proofs.Valuation.ValuationAlgHomSubring2
import Proofs.Submodule.SubmoduleLocalRingAlgHom
import Proofs.IntermediateField.IntermediateFieldValuationFinrankEqZero

noncomputable section

namespace aux_sym_5167.AuxNs6291

open Module
open scoped NNReal Classical

set_option linter.unusedSectionVars false

theorem aux_eq_lem_2543 (a : ℝ≥0) (n : ℤ) : aux_sym_6360 (a ^ n) = n * aux_sym_6360 a := by
  unfold aux_sym_6360
  rw [NNReal.coe_zpow, Real.log_zpow]
  ring

theorem iff_of_nnreal_lem_7 {a a' : ℝ≥0} (ha : a ≠ 0) (ha' : a' ≠ 0) : aux_sym_6360 a ≤ aux_sym_6360 a' ↔ a' ≤ a := by
  unfold aux_sym_6360
  rw [neg_le_neg_iff, Real.log_le_log_iff (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ha'))
    (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ha))]
  exact NNReal.coe_le_coe

theorem iff_of_nnreal_lem_11 {a : ℝ≥0} (ha : a ≠ 0) : 0 < aux_sym_6360 a ↔ a < 1 := by
  unfold aux_sym_6360
  rw [neg_pos, Real.log_neg_iff (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ha))]
  exact NNReal.coe_lt_one

theorem of_nnreal_lem_7 {a : ℝ≥0} (h : aux_sym_6360 a = 1) : a ≠ 0 ∧ a < 1 := by
  have ha : a ≠ 0 := by
    rintro rfl
    simp [aux_sym_6360] at h
  exact ⟨ha, (iff_of_nnreal_lem_11 ha).mp (by rw [h]; exact one_pos)⟩

section AuxStruct285

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]
variable {b : Valuation Ω ℝ≥0} {S : AuxNs5357 L} {M : AuxStruct285 F S}

namespace AuxStruct159
variable (h : AuxStruct159 b M)
include h

theorem aux_eq_zero_lem_566 (i : S.ι) : M.red i 0 = 0 :=
  (h.aux_sym_2057 i 0 (by simp)).mpr (by simp)

theorem aux_lem_22769 (i : S.ι) : M.red i 1 = 1 := by
  simpa using h.aux_sym_4371 i 1

theorem aux_eq_lem_4339 {i : S.ι} {f : F} (hf : M.v i f ≤ 1) : M.red i (-f) = -M.red i f := by
  have h1 := h.aux_sym_3771 i f (-f) hf (by rwa [Valuation.map_neg])
  rw [add_neg_cancel, h.aux_eq_zero_lem_566 i] at h1
  exact (neg_eq_of_add_eq_zero_right h1.symm).symm

theorem aux_eq_lem_5028 {i : S.ι} {f f' : F} (hf : M.v i f ≤ 1) (hf' : M.v i f' ≤ 1) :
    M.red i (f - f') = M.red i f - M.red i f' := by
  rw [sub_eq_add_neg, h.aux_sym_3771 i f (-f') hf (by rwa [Valuation.map_neg]), h.aux_eq_lem_4339 hf', sub_eq_add_neg]

theorem aux_le_lem_7799 {i : S.ι} {f f' : F} (hf : M.v i f ≤ 1) (hf' : M.v i f' ≤ 1) : M.v i (f - f') ≤ 1 :=
  le_trans (Valuation.map_sub _ _ _) (max_le hf hf')

theorem aux_le_lem_9934 {i : S.ι} {f f' : F} (hf : M.v i f ≤ 1) (hf' : M.v i f' ≤ 1) : M.v i (f + f') ≤ 1 :=
  le_trans (Valuation.map_add _ _ _) (max_le hf hf')

theorem aux_le_lem_6363 {i : S.ι} {f f' : F} (hf : M.v i f ≤ 1) (hf' : M.v i f' ≤ 1) : M.v i (f * f') ≤ 1 := by
  rw [Valuation.map_mul]
  exact mul_le_one' hf hf'

theorem aux_eq_lem_5221 {i : S.ι} {f : F} (hf : M.v i f ≤ 1) (n : ℕ) : M.red i (f ^ n) = M.red i f ^ n := by
  induction n with
  | zero => simpa using h.aux_lem_22769 i
  | succ n ih =>
    rw [pow_succ, h.aux_sym_6601 i _ _ (by rw [Valuation.map_pow]; exact pow_le_one₀ (by simp) hf) hf, ih, pow_succ]

theorem sum_lem_128 {i : S.ι} {ι : Type} (s : Finset ι) (g : ι → F) (hg : ∀ j ∈ s, M.v i (g j) ≤ 1) :
    M.red i (∑ j ∈ s, g j) = ∑ j ∈ s, M.red i (g j) ∧ M.v i (∑ j ∈ s, g j) ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using h.aux_eq_zero_lem_566 i, by simp⟩
  | insert a s ha ih =>
    have ih' := ih fun j hj => hg j (Finset.mem_insert_of_mem hj)
    have hga := hg a (Finset.mem_insert_self a s)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, h.aux_sym_3771 i _ _ hga ih'.2, ih'.1]
    exact ⟨rfl, h.aux_le_lem_9934 hga ih'.2⟩

theorem prod_le_of_finset_lem_4 {i : S.ι} {ι : Type} (s : Finset ι) (g : ι → F) (hg : ∀ j ∈ s, M.v i (g j) ≤ 1) :
    M.red i (∏ j ∈ s, g j) = ∏ j ∈ s, M.red i (g j) ∧ M.v i (∏ j ∈ s, g j) ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using h.aux_lem_22769 i, by simp⟩
  | insert a s ha ih =>
    have ih' := ih fun j hj => hg j (Finset.mem_insert_of_mem hj)
    have hga := hg a (Finset.mem_insert_self a s)
    rw [Finset.prod_insert ha, Finset.prod_insert ha, h.aux_sym_6601 i _ _ hga ih'.2, ih'.1]
    exact ⟨rfl, h.aux_le_lem_6363 hga ih'.2⟩

theorem aux_iff_lem_2068 {i : S.ι} {f : F} (hf : M.v i f ≤ 1) : M.v i f = 1 ↔ M.red i f ≠ 0 := by
  rw [Ne, h.aux_sym_2057 i f hf, not_lt]
  exact ⟨fun e => e.ge, fun e => le_antisymm hf e⟩

theorem aux_eq_lem_11444 {i : S.ι} {f : F} (hf : M.v i f = 1) : M.red i f⁻¹ = (M.red i f)⁻¹ := by
  have aux_sym_706 : f ≠ 0 := by
    rintro rfl
    simp at hf
  have hi : M.v i f⁻¹ = 1 := by rw [map_inv₀, hf, inv_one]
  have h1 := h.aux_sym_6601 i f f⁻¹ hf.le hi.le
  rw [mul_inv_cancel₀ aux_sym_706, h.aux_lem_22769 i] at h1
  exact (eq_inv_of_mul_eq_one_right h1.symm)

theorem aux_eq_lem_15086 {i : S.ι} {f g : F} (hf : M.v i f ≤ 1) (hg : M.v i g = 1) :
    M.red i (f / g) = M.red i f / M.red i g := by
  have hi : M.v i g⁻¹ = 1 := by rw [map_inv₀, hg, inv_one]
  rw [div_eq_mul_inv, h.aux_sym_6601 i _ _ hf hi.le, h.aux_eq_lem_11444 hg, div_eq_mul_inv]

theorem aux_eq_lem_1979 {i : S.ι} {f : F} (hf : M.v i f = 1) (n : ℤ) : M.red i (f ^ n) = M.red i f ^ n := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast, zpow_natCast, h.aux_eq_lem_5221 hf.le]
  · have hm : M.v i (f ^ m) = 1 := by rw [Valuation.map_pow, hf, one_pow]
    rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, h.aux_eq_lem_11444 hm, h.aux_eq_lem_5221 hf.le]

theorem aux_iff_lem_1135 {i : S.ι} {f f' : F} (hf : M.v i f ≤ 1) (hf' : M.v i f' ≤ 1) :
    M.red i f = M.red i f' ↔ M.v i (f - f') < 1 := by
  rw [← sub_eq_zero, ← h.aux_eq_lem_5028 hf hf']
  exact h.aux_sym_2057 i _ (h.aux_le_lem_7799 hf hf')

theorem aux_eq_lem_1998 (i : S.ι) (c : Ω) (f : F) : M.v i (c • f) = b c * M.v i f := by
  rw [Algebra.smul_def, Valuation.map_mul, h.ext]

theorem alg_hom_eq_lem_362 {i : S.ι} {c : L} (hc : b (algebraMap L Ω c) ≤ 1) {f : F} (hf : M.v i f ≤ 1) :
    M.red i (algebraMap L Ω c • f) = algebraMap L (S.K i) c * M.red i f := by
  rw [Algebra.smul_def, h.aux_sym_6601 i _ _ (by rw [h.ext]; exact hc) hf, h.aux_sym_4371]

theorem alg_hom_eq_lem_282 {i : S.ι} {c : Ω} {c0 : L} (hc0 : b (algebraMap L Ω c0) ≤ 1)
    (hc : b (c - algebraMap L Ω c0) < 1) : M.red i (algebraMap Ω F c) = algebraMap L (S.K i) c0 := by
  rw [← h.aux_sym_4371 i c0]
  have h0 : M.v i (algebraMap Ω F (algebraMap L Ω c0)) ≤ 1 := by rw [h.ext]; exact hc0
  have h1 : M.v i (algebraMap Ω F c) ≤ 1 := by
    rw [h.ext]
    calc b c = b ((c - algebraMap L Ω c0) + algebraMap L Ω c0) := by rw [sub_add_cancel]
      _ ≤ max (b (c - algebraMap L Ω c0)) (b (algebraMap L Ω c0)) := Valuation.map_add _ _ _
      _ ≤ 1 := max_le hc.le hc0
  rw [h.aux_iff_lem_1135 h1 h0, ← map_sub, h.ext]
  exact hc

end AuxStruct159

end AuxStruct285

section valuationAlgHomNnrealDef_13
variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem aux_sym_3292.aux_eq_lem_84 (b : aux_sym_3292 L t) {a : L} (ha : a ≠ 0) : b.1 (algebraMap L Ω a) = 1 := b.2.1 a ha

theorem aux_sym_3292.alg_hom_le_lem (b : aux_sym_3292 L t) (a : L) : b.1 (algebraMap L Ω a) ≤ 1 := by
  by_cases ha : a = 0
  · simp [ha]
  · exact (b.aux_eq_lem_84 ha).le

theorem aux_sym_3292.aux_lem_6 (b : aux_sym_3292 L t) : ∃ c : Ω, c ≠ 0 ∧ b.1 c < 1 := by
  rcases b.2.2 with h | ⟨c, h⟩
  · have h' : aux_sym_6360 (b.1 t⁻¹) = 1 := by rw [map_inv₀, aux_eq_lem_503, h]; norm_num
    obtain ⟨h1, h2⟩ := of_nnreal_lem_7             h'
    exact ⟨t⁻¹, fun e => h1 (by rw [e,     map_zero]), h2⟩
  · obtain ⟨h1, h2⟩ := of_nnreal_lem_7 h
    exact ⟨_, fun e => h1 (by rw [e, map_zero]), h2⟩

theorem aux_sym_3292.lt_of_nnreal_lem (b : aux_sym_3292 L t) {r : ℝ≥0} (hr : 0 < r) {c : Ω} (hc : b.1 c < 1) :
    ∃ N : ℕ, b.1 (c ^ N) < r := by
  obtain ⟨N, hN⟩ := NNReal.exists_pow_lt_of_lt_one hr hc
  exact ⟨N, by rwa [map_pow]⟩

theorem AuxNs311.aux_lem_159 (hB : AuxNs311 L t) (c : Ω) {k : ℕ} (hk : 0 < k) : ∃ ξ : Ω, ξ ^ k = c := by
  haveI := hB.closed
  exact IsAlgClosed.exists_pow_nat_eq c hk

theorem AuxNs311.aux_lem_595 (hB : AuxNs311 L t) : Infinite L := by
  haveI := hB.fld_2584
  infer_instance

end valuationAlgHomNnrealDef_13

namespace AuxNs5357
variable {L : Type} [Field L] (S : AuxNs5357 L)

theorem aux_iff_lem_1779 {β : S.aux_sym_10325} : β ∈ S.aux_decl_114 ↔ S.aux_sym_2786 β ≠ β := by
  unfold aux_decl_114
  rw [Set.Finite.mem_toFinset]
  rfl

theorem aux_iff_lem_272 {β : S.aux_sym_10325} : β ∉ S.aux_decl_114 ↔ S.aux_sym_2786 β = β := by
  rw [S.aux_iff_lem_1779, not_not]

theorem aux_lem_12899 : Function.Involutive S.aux_sym_2786 := S.aux_sym_5386

theorem aux_sym_9172 : Function.Injective S.aux_sym_2786 := S.aux_lem_12899.injective

theorem aux_bijective_lem_13 : Function.Bijective S.aux_sym_2786 := S.aux_lem_12899.bijective

theorem aux_sym_1375 {β : S.aux_sym_10325} : S.aux_sym_2786 β ∈ S.aux_decl_114 ↔ β ∈ S.aux_decl_114 := by
  rw [S.aux_iff_lem_1779, S.aux_iff_lem_1779, S.aux_sym_5386, ne_comm]

theorem aux_lem_29640 (hI : auxDef_6208) (i : S.ι) :
    {P : aux_sym_9762 L (S.K i) | (⟨i, P⟩ : S.aux_sym_10325) ∉ S.aux_decl_114}.Infinite := by
  haveI := hI L (S.K i)
  have hfin : {P : aux_sym_9762 L (S.K i) | (⟨i, P⟩ : S.aux_sym_10325) ∈ S.aux_decl_114}.Finite :=
    Set.Finite.preimage sigma_mk_injective.injOn S.aux_decl_114.finite_toSet
  have h2 := (Set.infinite_univ (α := aux_sym_9762 L (S.K i))).diff hfin
  convert h2 using 1
  ext P
  simp

end AuxNs5357

namespace AuxStruct121
variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]
variable {S : AuxNs5357 L} (M : AuxStruct121 Ω F S)

theorem aux_sym_9276 (x : aux_sym_9762 Ω F) : M.Over x (M.sp x) := Or.inl rfl

theorem aux_sym_5876 {x : aux_sym_9762 Ω F} {β : S.aux_sym_10325} : M.Over x (S.aux_sym_2786 β) ↔ M.Over x β := by
  unfold Over
  rw [S.aux_sym_5386]
  exact Or.comm

theorem aux_sym_5340 {x : aux_sym_9762 Ω F} {β γ : S.aux_sym_10325} (hβ : M.Over x β) (hγ : M.Over x γ) :
    γ = β ∨ γ = S.aux_sym_2786 β := by
  rcases hβ with h1 | h1 <;> rcases hγ with h2 | h2
  · left
    rw [← h2, h1]
  · right
    calc γ = S.aux_sym_2786 (S.aux_sym_2786 γ) := (S.aux_sym_5386 γ).symm
      _ = S.aux_sym_2786 β := by rw [← h2, h1]
  · right
    rw [← h2, h1]
  · left
    exact S.aux_sym_9172 (h2.symm.trans h1)

theorem aux_lem_29337 (β : S.aux_sym_10325) : M.AuxStruct4 (S.aux_sym_2786 β) = M.AuxStruct4 β := by
  ext a
  simp only [AuxStruct4, Set.mem_setOf_eq, M.aux_sym_5876, S.aux_sym_5386]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, h3, h2⟩

variable [AuxNs699 Ω F]

def ring (hC : AuxNs2638) (β : S.aux_sym_10325) : Subring F where
  carrier := M.AuxStruct4 β
  zero_mem' := ⟨fun x _ => x.aux_sym_10205 0, by simp, by simp⟩
  one_mem' := ⟨fun x _ => by simpa using x.aux_sym_1816 hC.fld_124 (1 : Ω), by simp, by simp⟩
  add_mem' := fun {a a'} ha ha' => ⟨fun x hx => hC.aux_sym_3120 Ω F x 0 a a' (ha.1 x hx) (ha'.1 x hx),
    le_trans (Valuation.map_add _ _ _) (max_le ha.2.1 ha'.2.1),
    le_trans (Valuation.map_add _ _ _) (max_le ha.2.2 ha'.2.2)⟩
  mul_mem' := fun {a a'} ha ha' => ⟨fun x hx => by simpa using x.aux_sym_1014 hC.aux_sym_7194 (ha.1 x hx) (ha'.1 x hx),
    by rw [Valuation.map_mul]; exact mul_le_one' ha.2.1 ha'.2.1,
    by rw [Valuation.map_mul]; exact mul_le_one' ha.2.2 ha'.2.2⟩
  neg_mem' := fun {a} ha => ⟨fun x hx => x.aux_sym_7075 hC.aux_sym_7194 (ha.1 x hx),
    by rw [Valuation.map_neg]; exact ha.2.1, by rw [Valuation.map_neg]; exact ha.2.2⟩

theorem aux_eq_lem_573 (hC : AuxNs2638) (β : S.aux_sym_10325) : (M.ring hC β : Set F) = M.AuxStruct4 β := rfl

theorem aux_lem_23645 (hC : AuxNs2638) (β : S.aux_sym_10325) {a : F} : a ∈ M.ring hC β ↔ a ∈ M.AuxStruct4 β := Iff.rfl

theorem alg_hom_mem_of_valuation_nnreal_lem_2 (hC : AuxNs2638) {b : Valuation Ω ℝ≥0} (h : AuxStruct159 b M.toAuxStruct285) (β : S.aux_sym_10325) {c : Ω}
    (hc : b c ≤ 1) : algebraMap Ω F c ∈ M.AuxStruct4 β :=
  ⟨fun x _ => x.aux_sym_1816 hC.fld_124 c, by rw [h.ext]; exact hc, by rw [h.ext]; exact hc⟩

theorem aux_mem_lem_1924 (hC : AuxNs2638) (β : S.aux_sym_10325) {a : F} (ha : a ∈ M.AuxStruct4 β) (n : ℕ) : a ^ n ∈ M.AuxStruct4 β :=
  (M.ring hC β).pow_mem ha n

theorem sum_mem_of_finset_lem_24 (hC : AuxNs2638) (β : S.aux_sym_10325) {ι : Type} (s : Finset ι) (g : ι → F)
    (hg : ∀ j ∈ s, g j ∈ M.AuxStruct4 β) : ∑ j ∈ s, g j ∈ M.AuxStruct4 β :=
  (M.ring hC β).sum_mem hg

theorem prod_mem_of_finset_lem_27 (hC : AuxNs2638) (β : S.aux_sym_10325) {ι : Type} (s : Finset ι) (g : ι → F)
    (hg : ∀ j ∈ s, g j ∈ M.AuxStruct4 β) : ∏ j ∈ s, g j ∈ M.AuxStruct4 β :=
  (M.ring hC β).prod_mem hg

end AuxStruct121


section Values
variable {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F] (P : aux_sym_9762 k F)

namespace aux_sym_9762

theorem alg_hom_lem_99 (hC : AuxNs2638) {a : F} (ha : P.aux_decl_218 0 a) : P.aux_decl_218 1 (a - algebraMap k F (P.val a)) :=
  P.aux_sym_1310 hC.aux_sym_7926 ha

theorem aux_lem_319 (hC : AuxNs2638) : P.val (1 : F) = 1 := by
  simpa using P.alg_hom_eq_lem_71 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 (1 : k)

theorem aux_eq_lem_77 (hC : AuxNs2638) {a : F} (ha : P.aux_decl_218 0 a) : P.val (-a) = -P.val a := by
  apply P.aux_lem_611 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926
  have h : -a - algebraMap k F (-P.val a) = -(a - algebraMap k F (P.val a)) := by rw [map_neg]; ring
  rw [h]
  exact P.aux_sym_7075 hC.aux_sym_7194 (P.alg_hom_lem_99 hC ha)

theorem aux_lem_432 (hC : AuxNs2638) {a a' : F} (ha : P.aux_decl_218 0 a) (ha' : P.aux_decl_218 0 a') :
    P.val (a - a') = P.val a - P.val a' := by
  rw [sub_eq_add_neg, P.aux_lem_530 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 ha (P.aux_sym_7075 hC.aux_sym_7194 ha'),
    P.aux_eq_lem_77 hC ha', sub_eq_add_neg]

theorem aux_lem_14900 (hC : AuxNs2638) {a : F} (ha : P.aux_decl_218 0 a) (n : ℕ) : P.aux_decl_218 0 (a ^ n) := by
  induction n with
  | zero => simpa using P.aux_sym_1816 hC.fld_124 (1 : k)
  | succ n ih => simpa [pow_succ] using P.aux_sym_1014 hC.aux_sym_7194 ih ha

theorem aux_lem_531 (hC : AuxNs2638) {a : F} (ha : P.aux_decl_218 0 a) (n : ℕ) : P.val (a ^ n) = P.val a ^ n := by
  induction n with
  | zero => simpa using P.aux_lem_319 hC
  | succ n ih =>
    rw [pow_succ, P.aux_lem_585 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 (P.aux_lem_14900 hC ha n) ha, ih,
      pow_succ]

theorem aux_iff_lem_8 (hC : AuxNs2638) {a : F} (ha : P.aux_decl_218 0 a) : P.val a = 0 ↔ P.aux_decl_218 1 a := by
  constructor
  · intro h
    simpa [h] using P.alg_hom_lem_99 hC ha
  · intro h
    exact P.aux_lem_611 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 (by simpa using h)

theorem aux_iff_lem_31 (hC : AuxNs2638) {a : F} (ha0 : a ≠ 0) (ha : P.aux_decl_218 0 a) : P.val a ≠ 0 ↔ P.aux_sym_61 a = 0 := by
  rw [Ne, P.aux_iff_lem_8 hC ha, P.aux_iff_lem_967 ha0]
  have := (P.aux_iff_lem_967 ha0).mp ha
  omega

theorem aux_lem_32867 (hC : AuxNs2638) {a : F} (ha0 : a ≠ 0) (ha : P.aux_sym_61 a = 0) : P.aux_decl_218 0 a⁻¹ :=
  Or.inr (by rw [P.aux_eq_lem_15486 hC.aux_sym_7194 ha0, ha]; rfl)

theorem aux_sym_63 (hC : AuxNs2638) {a : F} (ha0 : a ≠ 0) (ha : P.aux_sym_61 a = 0) : P.val a⁻¹ = (P.val a)⁻¹ := by
  have h1 := P.aux_lem_585 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 (Or.inr ha.ge) (P.aux_lem_32867 hC ha0 ha)
  rw [mul_inv_cancel₀ ha0, P.aux_lem_319 hC] at h1
  exact eq_inv_of_mul_eq_one_right h1.symm

theorem aux_lem_517 (hC : AuxNs2638) {a a' : F} (ha : P.aux_decl_218 0 a) (ha0 : a' ≠ 0) (ha' : P.aux_sym_61 a' = 0) :
    P.val (a / a') = P.val a / P.val a' := by
  rw [div_eq_mul_inv, P.aux_lem_585 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 ha (P.aux_lem_32867 hC ha0 ha'),
    P.aux_sym_63 hC ha0 ha', div_eq_mul_inv]

theorem aux_eq_lem_201 (hC : AuxNs2638) {a : F} (ha0 : a ≠ 0) (ha : P.aux_sym_61 a = 0) (n : ℤ) :
    P.val (a ^ n) = P.val a ^ n := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast, zpow_natCast, P.aux_lem_531 hC (Or.inr ha.ge)]
  · have hm : P.aux_sym_61 (a ^ m) = 0 := by rw [P.aux_lem_108 hC.aux_sym_7194 ha0, ha, mul_zero]
    rw [zpow_neg, zpow_neg, zpow_natCast,  zpow_natCast, P.aux_sym_63 hC (pow_ne_zero m ha0) hm,
      P.aux_lem_531 hC (Or.inr ha.ge)]

theorem aux_lem_119 (hC : AuxNs2638) (c : k) {a : F} (ha : P.aux_decl_218 0 a) : P.val (c • a) = c * P.val a := by
  rw [Algebra.smul_def, P.aux_lem_585 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 (P.aux_sym_1816 hC.fld_124 c) ha,
    P.alg_hom_eq_lem_71 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926]

theorem aux_lem_25731 (hC : AuxNs2638) {a a' : F} (ha : a ≠ 0) (h : P.aux_sym_61 a < P.aux_sym_61 a') :
    P.aux_sym_61 (a + a') = P.aux_sym_61 a := by
  have hM := hC.aux_sym_7194
  have hA := hC.aux_sym_3120
  have h1 : P.aux_decl_218 (P.aux_sym_61 a) (a + a') := hA k F P _ a a' (Or.inr le_rfl) (Or.inr h.le)
  have hs : a + a' ≠ 0 := by
    intro e
    have e2 : a = -a' := eq_neg_of_add_eq_zero_left e
    rw [e2, P.aux_sym_285 hM] at h
    exact lt_irrefl _ h
  rcases h1 with e | h1
  · exact absurd e hs
  by_contra aux_sym_8036
  have h2 : P.aux_decl_218 (P.aux_sym_61 a + 1) (a + a') := Or.inr (by omega)
  have h3 : P.aux_decl_218 (P.aux_sym_61 a + 1) a' := Or.inr (by omega)
  have h4 := P.aux_sym_3675 hM hA h2 h3
  rw [add_sub_cancel_right] at h4
  rcases h4 with e | e
  · exact ha e
  · omega

theorem aux_eq_lem_2166 (hC : AuxNs2638) {a a' : F} (ha : a ≠ 0) (ha' : a' ≠ 0) (h : P.aux_sym_61 a ≠ P.aux_sym_61 a') :
    P.aux_sym_61 (a + a') = min (P.aux_sym_61 a) (P.aux_sym_61 a') := by
  rcases lt_or_gt_of_ne h with h' | h'
  · rw [P.aux_lem_25731 hC ha h', min_eq_left h'.le]
  · rw [add_comm, P.aux_lem_25731 hC ha' h', min_eq_right h'.le]

end aux_sym_9762

end Values

section Transport
variable {k F F' : Type} [Field k] [Field F] [Field F'] [Algebra k F] [Algebra k F']

theorem aux_sym_9762.aux_eq_lem_14664 {P Q : aux_sym_9762 k F} (h : P.R = Q.R) : P = Q := by
  cases P
  cases Q
  cases h
  rfl

def AuxNs1877.symm (φ : AuxNs1877 k F F') : AuxNs1877 k F' F where
  σ := φ.σ.symm
  τ := φ.τ.symm
  comm c := by
    apply φ.σ.injective
    rw [RingEquiv.apply_symm_apply, φ.comm, RingEquiv.apply_symm_apply]

theorem aux_sym_9762.aux_eq_lem_8697 (φ : AuxNs1877 k F F') (P : aux_sym_9762 k F) : (P.aux_sym_166 φ).aux_sym_166 φ.symm = P := by
  apply aux_sym_9762.aux_eq_lem_14664
  ext a
  simp [aux_sym_9762.aux_sym_166, AuxNs1877.symm, ValuationSubring.mem_comap]

theorem aux_sym_9762.aux_eq_lem_7345 (φ : AuxNs1877 k F F') (Q : aux_sym_9762 k F') : (Q.aux_sym_166 φ.symm).aux_sym_166 φ = Q := by
  apply aux_sym_9762.aux_eq_lem_14664
  ext a
  simp [aux_sym_9762.aux_sym_166, AuxNs1877.symm, ValuationSubring.mem_comap]

theorem aux_sym_9762.aux_bijective_lem_27 (φ : AuxNs1877 k F F') : Function.Bijective (aux_sym_9762.aux_sym_166 (k := k) φ) :=
  Function.bijective_iff_has_inverse.mpr ⟨aux_sym_9762.aux_sym_166 φ.symm, aux_sym_9762.aux_eq_lem_8697 φ, aux_sym_9762.aux_eq_lem_7345 φ⟩

end Transport

namespace AuxStruct121
variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]
variable {S : AuxNs5357 L} (M : AuxStruct121 Ω F S)

def aux_sym_4293 (β : S.aux_sym_10325) (a : F) : ℤ := ∑ᶠ (x) (_ : M.Over x β), x.aux_sym_61 a

theorem sum_eq_of_finset_lem_113 (β : S.aux_sym_10325) (a : F) (s : Finset (aux_sym_9762 Ω F))
    (hs : ∀ x, M.Over x β → x.aux_sym_61 a ≠ 0 → x ∈ s) :
    M.aux_sym_4293 β a = ∑ x ∈ s, if M.Over x β then x.aux_sym_61 a else 0 := by
  unfold aux_sym_4293
  have e : (fun x => ∑ᶠ (_ : M.Over x β), x.aux_sym_61 a) = fun x => if M.Over x β then x.aux_sym_61 a else 0 :=
    funext fun x => finsum_eq_if
  rw [e]
  apply finsum_eq_sum_of_support_subset
  intro x hx
  rw [Function.mem_support] at hx
  split_ifs at hx with h
  · exact hs x h hx
  · exact absurd rfl hx

variable [AuxNs699 Ω F]

theorem aux_lem_11892 (hC : AuxNs2638) (β : S.aux_sym_10325) {a a' : F} (ha : a ≠ 0) (ha' : a' ≠ 0) :
    M.aux_sym_4293 β (a * a') = M.aux_sym_4293 β a + M.aux_sym_4293 β a' := by
  have hM := hC.aux_sym_7194
  let s := (hC.fld_2726 Ω F a ha).toFinset ∪ (hC.fld_2726 Ω F a' ha').toFinset
  have h1 : ∀ x : aux_sym_9762 Ω F, M.Over x β → x.aux_sym_61 (a * a') ≠ 0 → x ∈ s := by
    intro x _ hx
    rw [hM Ω F x a a' ha ha'] at hx
    simp only [s, Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
    omega
  have h2 : ∀ x : aux_sym_9762 Ω F, M.Over x β → x.aux_sym_61 a ≠ 0 → x ∈ s := by
    intro x _ hx
    simp [s, hx]
  have h3 : ∀ x : aux_sym_9762 Ω F, M.Over x β → x.aux_sym_61 a' ≠ 0 → x ∈ s := by
    intro x _ hx
    simp [s, hx]
  rw [M.sum_eq_of_finset_lem_113 β _ s h1, M.sum_eq_of_finset_lem_113 β _ s h2, M.sum_eq_of_finset_lem_113 β _ s h3, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  split_ifs
  · exact hM Ω F x a a' ha ha'
  · rfl

theorem aux_eq_lem_8728 (hC : AuxNs2638) (β : S.aux_sym_10325) {a : F} (ha : a ≠ 0) : M.aux_sym_4293 β a⁻¹ = -M.aux_sym_4293 β a := by
  let s := (hC.fld_2726 Ω F a ha).toFinset
  have h1 : ∀ x : aux_sym_9762 Ω F, M.Over x β → x.aux_sym_61 a⁻¹ ≠ 0 → x ∈ s := by
    intro x _ hx
    rw [x.aux_eq_lem_15486 hC.aux_sym_7194 ha] at hx
    simp only [s, Set.Finite.mem_toFinset, Set.mem_setOf_eq]
    omega
  have h2 : ∀ x : aux_sym_9762 Ω F, M.Over x β → x.aux_sym_61 a ≠ 0 → x ∈ s := by
    intro x _ hx
    simp [s, hx]
  rw [M.sum_eq_of_finset_lem_113 β _ s h1, M.sum_eq_of_finset_lem_113 β _ s h2, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro x _
  split_ifs
  · exact x.aux_eq_lem_15486 hC.aux_sym_7194 ha
  · rfl

theorem alg_hom_eq_zero_lem_7 (hC : AuxNs2638) (β : S.aux_sym_10325) {c : Ω} (hc : c ≠ 0) : M.aux_sym_4293 β (algebraMap Ω F c) = 0 := by
  rw [M.sum_eq_of_finset_lem_113 β _ ∅ fun x _ hx => absurd (hC.fld_124 Ω F x c hc) hx]
  simp

theorem aux_eq_lem_3757 (hC : AuxNs2638) (β : S.aux_sym_10325) {c : Ω} (hc : c ≠ 0) (a : F) : M.aux_sym_4293 β (c • a) = M.aux_sym_4293 β a := by
  unfold aux_sym_4293
  rw [Algebra.smul_def]
  congr 1
  funext x
  rw [x.alg_hom_eq_lem_51 hC.aux_sym_7194 hC.fld_124 hc]

theorem aux_eq_lem_4049 (hC : AuxNs2638) (β : S.aux_sym_10325) {a : F} (ha : a ≠ 0) (n : ℕ) : M.aux_sym_4293 β (a ^ n) = n * M.aux_sym_4293 β a := by
  induction n with
  | zero => simpa using M.alg_hom_eq_zero_lem_7 hC β (one_ne_zero (α := Ω))
  | succ n ih =>
    rw [pow_succ, M.aux_lem_11892 hC β (pow_ne_zero n ha) ha, ih]
    push_cast
    ring

theorem aux_eq_lem_12332 (hC : AuxNs2638) (β : S.aux_sym_10325) {a : F} (ha : a ≠ 0) (n : ℤ) : M.aux_sym_4293 β (a ^ n) = n * M.aux_sym_4293 β a := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast, M.aux_eq_lem_4049 hC β ha]
  · rw [zpow_neg, zpow_natCast, M.aux_eq_lem_8728 hC β (pow_ne_zero m ha), M.aux_eq_lem_4049 hC β ha]
    ring

end AuxStruct121

namespace AuxStruct121
variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [AuxNs699 Ω F]
variable {S : AuxNs5357 L} (M : AuxStruct121 Ω F S)

theorem sum_eq_lem_143 (hC : AuxNs2638) (β : S.aux_sym_10325) {a : F} (ha : a ≠ 0) :
    M.aux_sym_4293 β a = ∑ x ∈ (hC.fld_2726 Ω F a ha).toFinset, if M.Over x β then x.aux_sym_61 a else 0 :=
  M.sum_eq_of_finset_lem_113 β a _ fun x _ hx => by simp [hx]

theorem aux_le_lem_8855 {β : S.aux_sym_10325} {a : F} (hp : ∀ x, M.Over x β → x.aux_decl_218 0 a) (ha : a ≠ 0) (x : aux_sym_9762 Ω F) :
    0 ≤ if M.Over x β then x.aux_sym_61 a else 0 := by
  split_ifs with h
  · exact (x.aux_iff_lem_967 ha).mp (hp x h)
  · exact le_rfl

theorem aux_le_lem_10130 (hC : AuxNs2638) {β : S.aux_sym_10325} {a : F} (ha : a ≠ 0) (hp : ∀ x, M.Over x β → x.aux_decl_218 0 a) :
    0 ≤ M.aux_sym_4293 β a := by
  rw [M.sum_eq_lem_143 hC β ha]
  exact Finset.sum_nonneg fun x _ => M.aux_le_lem_8855 hp ha x

theorem aux_le_lem_6204 (hC : AuxNs2638) {β : S.aux_sym_10325} {a : F} (ha : a ≠ 0) (hp : ∀ x, M.Over x β → x.aux_decl_218 0 a)
    {x : aux_sym_9762 Ω F} (hx : M.Over x β) : x.aux_sym_61 a ≤ M.aux_sym_4293 β a := by
  by_cases h0 : x.aux_sym_61 a = 0
  · rw [h0]
    exact M.aux_le_lem_10130 hC ha hp
  rw [M.sum_eq_lem_143 hC β ha]
  have hmem : x ∈ (hC.fld_2726 Ω F a ha).toFinset := by simp [h0]
  have := Finset.single_le_sum (fun y _ => M.aux_le_lem_8855 hp ha y) hmem
  simpa [hx] using this

theorem aux_iff_lem_1819 (hC : AuxNs2638) {β : S.aux_sym_10325} {a : F} (ha : a ≠ 0) (hp : ∀ x, M.Over x β → x.aux_decl_218 0 a) :
    M.aux_sym_4293 β a = 0 ↔ ∀ x, M.Over x β → x.aux_sym_61 a = 0 := by
  rw [M.sum_eq_lem_143 hC β ha, Finset.sum_eq_zero_iff_of_nonneg fun x _ => M.aux_le_lem_8855 hp ha x]
  constructor
  · intro h x hx
    by_contra h0
    have := h x (by simp [h0])
    simp [hx, h0] at this
  · intro h x _
    split_ifs with hx
    · exact h x hx
    · rfl

end AuxStruct121

end aux_sym_5167.AuxNs6291
