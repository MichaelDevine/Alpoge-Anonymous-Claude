module
public import Proofs.Measure.MeasurableMeasureIntegrable40
public import Proofs.ZMod.ZmodPrimeNnreal14
import Proofs.Measure.MeasurePrimeNnreal
import Proofs.Measure.MeasureZmodPrime45
import all Proofs.Measure.MeasureZmodPrime14

@[expose] public section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096.AuxNs4085
open aux_sym_10020 aux_sym_1256
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {n j j' : ℕ} {η l η' l' η'' l'' : ℝ}

def aux_sym_853 (γ : ℝ → ℝ≥0) (j : ℕ) : ℕ → ℝ → ℝ≥0 := fun i => if i < j then γ else 0
def low (D : AuxNs413 W) (n : ℕ) (γ : ℝ → ℝ≥0) (j : ℕ) : aux_sym_6687 W n := nnreal_aux_3 D n (aux_sym_853 γ j)

theorem of_nnreal_lem_108 {γ : ℝ → ℝ≥0} (h : aux_sym_5666 p γ) (j i : ℕ) : aux_sym_5666 p (aux_sym_853 γ j i) := by
  unfold aux_sym_853
  split_ifs
  exacts [h, AuxNs4970.aux_lem_25878]

variable {D : AuxNs413 W} [W.IsDense] {E : aux_sym_1797 → ZMod (p ^ n)}

theorem aux_lem_11699 (hp : 7 ≤ p) (hE : AuxNs2909 E) {γ γ' : ℝ → ℝ≥0} (h : aux_sym_5666 p γ) (h' : aux_sym_5666 p γ') (hj : j ≤ n) :
    aux_sym_6129 (low D n γ j E) (low D n γ' j' E) = (min j j' : ℕ) * integralPrimeNnrealDef p γ γ' := by
  rw [low, low, (integral_finset_eq_of_zmod_lem (of_nnreal_lem_108 h j) (of_nnreal_lem_108 h' j') 1 hE).2.2, D.aux_sym_3515 (by omega),
    ← Finset.sum_subset (Finset.range_mono ((min_le_left j j').trans hj)) fun i _ hi => ?_,
    Finset.sum_congr rfl (g := fun _ => integralPrimeNnrealDef p γ γ') fun i hi => ?_, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  · obtain ⟨h₁, h₂⟩ := lt_min_iff.1 (Finset.mem_range.1 hi)
    simp only [aux_sym_853, h₁, h₂, ite_true, integralPrimeNnrealDef]
  · rcases min_le_iff.1 (not_lt.1 (Finset.mem_range.not.1 hi)) with h₁ | h₁ <;> simp [aux_sym_853, h₁.not_gt]

theorem aux_lem_18324 (D : AuxNs413 W) (hE : AuxNs2909 E) :
    ∃ h_step_14826, aux_sym_6440.aux_sym_9799 (aux_sym_6141 W n E) h_step_14826 ∧ ∀ y ∈ AuxNs4970.zmodDef_190 D E, aux_sym_6440.AuxNs5301 (aux_sym_6141 W n E) h_step_14826 y := by
  obtain ⟨E', -, ind⟩ := aux_lem_9289 Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.aux_lem_17258 ind.symm
  obtain ⟨aux_sym_2786, -, -, aux_sym_10934, -⟩ := nnreal_of_zmod_lem_9 (D := D) hE hB
  refine ⟨_, aux_sym_2786, ?_⟩
  rintro _ ⟨γ, hγ, rfl⟩
  exact aux_sym_10934 γ hγ

omit [W.IsDense] in
theorem aux_mem_lem_1745 {γ : ℝ → ℝ≥0} (h : aux_sym_5666 p γ) (j : ℕ) : low D n γ j E ∈ AuxNs4970.zmodDef_190 D E :=
  ⟨_, of_nnreal_lem_108 h j, rfl⟩

section One
variable (h : aux_sym_1256.aux_sym_5591 p η l) (L : AuxNs896 D η l)
include h
theorem aux_lem_20519 (hj : j ≤ n) (hE : AuxNs2909 E) : aux_sym_7087 (aux_sym_6141 W n E) ((L.G j).up n E) (low D n (aux_sym_6937 η l) j E) :=
  ((L.good j).zmod_lt_lem_8 h hj).2.2.2.2.2 E hE
theorem aux_eq_lem_5304 (hj : j ≤ n) (hE : AuxNs2909 E) : aux_sym_2804 ((L.G j).up n E) ^ 2 = j * aux_sym_197 η :=
  (L.good j).aux_sym_9005 h (AuxNs4037.aux_lem_6633 hj hE)
theorem aux_le_lem_377 (hj : j ≤ n) (hE : AuxNs2909 E) {u : W.M.F} (hu : aux_sym_34 E u) : 0 ≤ aux_sym_6129 ((L.G j).up n E) u :=
  aux_le_lem_4315 ((L.good j).zmod_lt_lem_8 h hj).1 ((L.good j).zmod_lt_lem_8 h hj).2.1 hE (hu.aux_lem_32935 hE.1)
theorem aux_le_lem_5229 (hj : j ≤ n) (hE : AuxNs2909 E) {y : aux_sym_6687 W n} (hy : Eqv y) (le : Le ((L.G j).up n) y) :
    j * aux_sym_197 η ≤ aux_sym_6129 ((L.G j).up n E) (y E) := by
  obtain ⟨aux_sym_2841, -, aux_sym_3896, -⟩ := (L.good j).zmod_lt_lem_8 h hj
  have := le_of_nnreal_lem_94 (ϱ := 1) aux_sym_2841 (by simpa only [one_smul] using aux_sym_3896) hE.1 (f := id) hE (hy.aux_sym_35 hE)
    (aux_iff_lem_910.1 (aux_sym_85.1 le) E hE)
  rwa [zero_mul, sub_zero, Function.id_comp, aux_eq_lem_5304 h L hj hE] at this
theorem zmod_lem_108 (i : Fin 2) (hj : j ≤ n) (hj' : j' ≤ n) (hi : j ≤ j' + i) :
    AuxNs4970.AuxStruct242 ((p : ZMod (p ^ n)) ^ (i : ℕ)) ((L.G j).up n) ((L.G j').up n) := by
  rcases le_or_gt j j' with hle | hlt
  · simpa using (AuxNs4970.aux_iff_lem_1824.2 (L.aux_lem_32471 h hle hj')).mul ((p : ZMod (p ^ n)) ^ (i : ℕ))
  · obtain rfl : i = 1 := by omega
    obtain rfl : j = j' + 1 := by omega
    obtain ⟨O, hG', -⟩ := L.step j'
    intro E E' hE
    simpa using AuxNs4037.aux_lem_8059 h (L.good j') hj hG' hE
end One

section Two
variable (h : aux_sym_1256.aux_sym_5591 p η l) (h' : aux_sym_1256.aux_sym_5591 p η' l') (L : AuxNs896 D η l) (L' : AuxNs896 D η' l')
include h h'
theorem aux_le_lem_3374 (hj : j ≤ n) (hj' : j' ≤ n) (hE : AuxNs2909 E) :
    aux_sym_6129 ((L.G j).up n E) ((L'.G j').up n E) ≤ (min j j' : ℕ) * integralPrimeNnrealDef p (aux_sym_6937 η l) (aux_sym_6937 η' l') := by
  obtain ⟨h_step_14826, aux_sym_2786, aux_sym_10934⟩ := aux_lem_18324 D hE
  rw [← aux_lem_11699 (D := D) h.aux_sym_9678 hE (aux_sym_9561 η l) (aux_sym_9561 η' l') hj]
  exact (aux_le_lem_9550 aux_sym_2786 (aux_sym_10934 _ (aux_mem_lem_1745 (aux_sym_9561 η l) j)) (aux_sym_10934 _ (aux_mem_lem_1745 (aux_sym_9561 η' l') j'))
    (aux_lem_20519 h L hj hE) (aux_lem_20519 h' L' hj' hE)).1
theorem aux_le_lem_5899 (sub : aux_sym_3054 η' l' ⊆ aux_sym_3054 η l) (hj : j ≤ j') (hj' : j' ≤ n) (hE : AuxNs2909 E) :
    j * aux_sym_197 η' ≤ aux_sym_6129 ((L'.G j).up n E) ((L.G j').up n E) := by
  have aux_sym_2841 := fun i (hi : i ≤ n) => AuxNs4037.aux_lem_33210 hi (L'.good i).aux_sym_2841
  have top := (AuxNs4037.aux_lem_33210 hj' (L.good j').aux_sym_2841).eqv
  exact aux_le_lem_5229 h' L' (hj.trans hj') hE top (Le.trans (aux_sym_2841 j (hj.trans hj')).eqv (aux_sym_2841 j' hj') top
    (L'.aux_lem_32471 h' hj hj') (AuxNs4037.aux_lem_32471 hj' (aux_sym_266 h h' sub L L' j')))
end Two

omit [Fact p.Prime] in
theorem aux_sym_10720 (h : aux_sym_1256.aux_sym_5591 p η l) : 0 < lo η l := mul_pos (by linarith [h.aux_sym_1247]) (by linarith [h.aux_sym_2271])
omit [Fact p.Prime] in
theorem aux_lt_lem_1026 (h : aux_sym_1256.aux_sym_5591 p η l) : lo η l < aux_sym_231 η l := by rw [lo, aux_sym_231]; nlinarith [h.aux_sym_5940, h.aux_sym_1247]
omit [Fact p.Prime] in
theorem aux_lem_356 (h : aux_sym_1256.aux_sym_5591 p η l) : 5 * aux_sym_231 η l < 6 * lo η l := by rw [lo, aux_sym_231]; nlinarith [h.aux_sym_2271, h.aux_sym_1247]
omit [Fact p.Prime] in
theorem log_eq_lem_32 (h : aux_sym_1256.aux_sym_5591 p η l) : aux_sym_197 η = Real.log (aux_sym_231 η l) - Real.log (lo η l) := by
  have aux_sym_7933 : l ≠ 0 := ne_of_gt (by linarith [h.aux_sym_1247])
  rw [← Real.log_div ((aux_sym_10720 h).trans (aux_lt_lem_1026 h)).ne' (aux_sym_10720 h).ne', lo, aux_sym_231, mul_div_mul_left _ _ aux_sym_7933, aux_sym_197]

omit [Fact p.Prime] in
theorem indicator_lem_3 (η l η' l' μ : ℝ) : (aux_sym_6937 η l μ * aux_sym_6937 η' l' μ : ℝ) =
    (Set.Ioo (max (lo η l) (lo η' l')) (min (aux_sym_231 η l) (aux_sym_231 η' l'))).indicator 1 μ := by
  rw [← Set.Ioo_inter_Ioo, Set.inter_indicator_one]
  by_cases a : μ ∈ aux_sym_3054 η l <;> by_cases b : μ ∈ aux_sym_3054 η' l' <;> simp [aux_sym_6937, a, b, ← aux_sym_3054.eq_1]
theorem aux_eq_zero_lem_716 (h : min (aux_sym_231 η l) (aux_sym_231 η' l') ≤ max (lo η l) (lo η' l')) :
    integralPrimeNnrealDef p (aux_sym_6937 η l) (aux_sym_6937 η' l') = 0 := by
  simp [integralPrimeNnrealDef, indicator_lem_3, Set.Ioo_eq_empty h.not_gt]
theorem aux_eq_lem_1130 (h : aux_sym_1256.aux_sym_5591 p η'' l'') (a : lo η'' l'' = max (lo η l) (lo η' l'))
    (b : aux_sym_231 η'' l'' = min (aux_sym_231 η l) (aux_sym_231 η' l')) : integralPrimeNnrealDef p (aux_sym_6937 η l) (aux_sym_6937 η' l') = aux_sym_197 η'' := by
  rw [← h.integral_eq_lem_21.1, integralPrimeNnrealDef]
  refine integral_congr_ae (.of_forall fun μ => ?_)
  simp only [indicator_lem_3, ← a, ← b]
  by_cases c : μ ∈ aux_sym_3054 η'' l'' <;> simp [aux_sym_6937, c, ← aux_sym_3054.eq_1]

theorem aux_sym_782 (h : aux_sym_1256.aux_sym_5591 p η l) (h' : aux_sym_1256.aux_sym_5591 p η' l') (h'' : aux_sym_1256.aux_sym_5591 p η'' l'') (L : AuxNs896 D η l)
    (L' : AuxNs896 D η' l') (L'' : AuxNs896 D η'' l'') (a : lo η' l' = lo η l) (b : aux_sym_231 η' l' = lo η'' l'')
    (c : aux_sym_231 η'' l'' = aux_sym_231 η l) (hj : j ≤ n) (hE : AuxNs2909 E) :
    (L.G j).up n E = (L'.G j).up n E ⊞₂ (L''.G j).up n E := by
  have sub' : aux_sym_3054 η' l' ⊆ aux_sym_3054 η l := Set.Ioo_subset_Ioo a.ge (by rw [b, ← c]; exact (aux_lt_lem_1026 h'').le)
  have h_step_2383 : aux_sym_3054 η'' l'' ⊆ aux_sym_3054 η l := Set.Ioo_subset_Ioo (by rw [← a, ← b]; exact (aux_lt_lem_1026 h').le) c.le
  have h₁ := aux_le_lem_5899 h h' L L' sub' le_rfl hj hE
  have h₂ := aux_le_lem_5899 h h'' L L'' h_step_2383 le_rfl hj hE
  have h₃ := aux_le_lem_3374 h' h'' L' L'' hj hj hE
  rw [aux_eq_zero_lem_716 ((min_le_left _ _).trans (b.le.trans (le_max_right _ _))), mul_zero] at h₃
  have h₄ := aux_lem_27896 ((L.G j).up n E) ((L'.G j).up n E) ((L''.G j).up n E)
  have add : aux_sym_197 η = aux_sym_197 η' + aux_sym_197 η'' := by rw [log_eq_lem_32 h, log_eq_lem_32 h', log_eq_lem_32 h'', a, b, c]; ring
  refine dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _)))
  rw [dist_lem, aux_eq_lem_15214, aux_eq_lem_5304 h L hj hE, aux_eq_lem_5304 h' L' hj hE, aux_eq_lem_5304 h'' L'' hj hE, add]
  rw [aux_sym_876] at h₁ h₂
  linarith

variable (D) in
theorem aux_lem_29187 (h : aux_sym_1256.aux_sym_5591 p η l) (hI : aux_sym_3054 η l ⊆ aux_decl_165 p) {a b : ℝ} (ha : lo η l ≤ a) (hab : a < b)
    (hb : b ≤ aux_sym_231 η l) : ∃ η' l', aux_sym_1256.aux_sym_5591 p η' l' ∧ lo η' l' = a ∧ aux_sym_231 η' l' = b ∧ Nonempty (AuxNs896 D η' l') := by
  obtain ⟨h₁, h₂⟩ := (Set.Ioo_subset_Ioo_iff (aux_lt_lem_1026 h)).1 hI
  obtain ⟨η', l', h', e₁, e₂⟩ := aux_eq_lem_3971 h.aux_sym_9678 (h₁.trans ha) hab (hb.trans h₂) (by linarith [aux_lem_356 h])
  exact ⟨η', l', h', e₁, e₂, aux_lem_16527 h'⟩

def AuxNs1162 (L' : AuxNs896 D η' l') (L : AuxNs896 D η l) : Prop :=
  ∀ ⦃n j : ℕ⦄, j ≤ n → ∀ ⦃E : aux_sym_1797 → ZMod (p ^ n)⦄, AuxNs2909 E → ∀ ⦃u : W.M.F⦄, aux_sym_34 E u →
    aux_sym_6129 u ((L'.G j).up n E) ≤ aux_sym_6129 u ((L.G j).up n E)

theorem aux_lem_14644 (h : aux_sym_1256.aux_sym_5591 p η l) (h' : aux_sym_1256.aux_sym_5591 p η' l') (h'' : aux_sym_1256.aux_sym_5591 p η'' l'') (L : AuxNs896 D η l)
    (L' : AuxNs896 D η' l') (L'' : AuxNs896 D η'' l'') (a : lo η' l' = lo η l) (b : aux_sym_231 η' l' = lo η'' l'')
    (c : aux_sym_231 η'' l'' = aux_sym_231 η l) : AuxNs1162 L' L ∧ AuxNs1162 L'' L := by
  constructor <;> intro n j hj E hE u hu <;> rw [aux_sym_782 h h' h'' L L' L'' a b c hj hE] <;>
    refine le_trans ?_ (aux_lem_27896 _ _ _)
  · exact le_add_of_nonneg_right (aux_sym_876 u _ ▸ aux_le_lem_377 h'' L'' hj hE hu)
  · exact le_add_of_nonneg_left (aux_sym_876 u _ ▸ aux_le_lem_377 h' L' hj hE hu)

theorem aux_lem_244 (h : aux_sym_1256.aux_sym_5591 p η l) (hI : aux_sym_3054 η l ⊆ aux_decl_165 p) (L : AuxNs896 D η l) {a : ℝ} (ha : lo η l ≤ a)
    (hb : a < aux_sym_231 η l) :
    ∃ η' l', aux_sym_1256.aux_sym_5591 p η' l' ∧ lo η' l' = a ∧ aux_sym_231 η' l' = aux_sym_231 η l ∧ ∃ L' : AuxNs896 D η' l', AuxNs1162 L' L := by
  rcases ha.eq_or_lt with e | lt
  · exact ⟨η, l, h, e, rfl, L, fun _ _ _ _ _ _ _ => le_rfl⟩
  · obtain ⟨η₁, l₁, h₁, a₁, b₁, ⟨L₁⟩⟩ := aux_lem_29187 D h hI le_rfl lt hb.le
    obtain ⟨η₂, l₂, h₂, a₂, b₂, ⟨L₂⟩⟩ := aux_lem_29187 D h hI ha hb le_rfl
    exact ⟨η₂, l₂, h₂, a₂, b₂, L₂, (aux_lem_14644 h h₁ h₂ L L₁ L₂ a₁ (b₁.trans a₂.symm) b₂).2⟩
theorem aux_eq_lem_11534 (h : aux_sym_1256.aux_sym_5591 p η l) (hI : aux_sym_3054 η l ⊆ aux_decl_165 p) (L : AuxNs896 D η l) {b : ℝ} (ha : lo η l < b)
    (hb : b ≤ aux_sym_231 η l) :
    ∃ η' l', aux_sym_1256.aux_sym_5591 p η' l' ∧ lo η' l' = lo η l ∧ aux_sym_231 η' l' = b ∧ ∃ L' : AuxNs896 D η' l', AuxNs1162 L' L := by
  rcases hb.eq_or_lt with e | lt
  · exact ⟨η, l, h, rfl, e.symm, L, fun _ _ _ _ _ _ _ => le_rfl⟩
  · obtain ⟨η₁, l₁, h₁, a₁, b₁, ⟨L₁⟩⟩ := aux_lem_29187 D h hI le_rfl ha hb
    obtain ⟨η₂, l₂, h₂, a₂, b₂, ⟨L₂⟩⟩ := aux_lem_29187 D h hI ha.le lt le_rfl
    exact ⟨η₁, l₁, h₁, a₁, b₁, L₁, (aux_lem_14644 h h₁ h₂ L L₁ L₂ a₁ (b₁.trans a₂.symm) b₂).1⟩

theorem aux_le_lem_993 (h : aux_sym_1256.aux_sym_5591 p η l) (h' : aux_sym_1256.aux_sym_5591 p η' l') (hI : aux_sym_3054 η l ⊆ aux_decl_165 p) (L : AuxNs896 D η l)
    (L' : AuxNs896 D η' l') (hj : j ≤ j') (hj' : j' ≤ n) (hE : AuxNs2909 E) :
    j * integralPrimeNnrealDef p (aux_sym_6937 η l) (aux_sym_6937 η' l') ≤ aux_sym_6129 ((L.G j).up n E) ((L'.G j').up n E) := by
  have fix := (AuxNs4037.aux_lem_33210 hj' (L'.good j').aux_sym_2841).eqv.aux_sym_35 hE
  rcases le_or_gt (min (aux_sym_231 η l) (aux_sym_231 η' l')) (max (lo η l) (lo η' l')) with aux_sym_2866 | lt
  · rw [aux_eq_zero_lem_716 aux_sym_2866, mul_zero]
    exact aux_le_lem_377 h L (hj.trans hj') hE fix
  obtain ⟨η₁, l₁, h₁, a₁, b₁, L₁, h_step_54853⟩ := aux_lem_244 h hI L (le_max_left _ (lo η' l'))
    (lt.trans_le (min_le_left _ _))
  have hI₁ : aux_sym_3054 η₁ l₁ ⊆ aux_decl_165 p := (Set.Ioo_subset_Ioo (a₁ ▸ le_max_left _ _) b₁.le).trans hI
  obtain ⟨η₂, l₂, h₂, a₂, b₂, L₂, h_step_24905⟩ := aux_eq_lem_11534 h₁ hI₁ L₁ (a₁ ▸ lt) (b₁ ▸ min_le_left _ _)
  have sub : aux_sym_3054 η₂ l₂ ⊆ aux_sym_3054 η' l' :=
    Set.Ioo_subset_Ioo (by rw [a₂, a₁]; exact le_max_right _ _) (b₂ ▸ min_le_right _ _)
  rw [aux_eq_lem_1130 h₂ (a₂.trans a₁) b₂, aux_sym_876]
  exact ((aux_le_lem_5899 h' h₂ L' L₂ sub hj hj' hE).trans_eq (aux_sym_876 _ _)).trans
    ((h_step_24905 (hj.trans hj') hE fix).trans (h_step_54853 (hj.trans hj') hE fix))

omit [W.IsDense] in
theorem eq_of_nnreal_lem_179 (γ γ' : ℝ → ℝ≥0) : integralPrimeNnrealDef p γ γ' = integralPrimeNnrealDef p γ' γ := by simp only [integralPrimeNnrealDef, mul_comm]

theorem aux_eq_lem_14130 (h : aux_sym_1256.aux_sym_5591 p η l) (h' : aux_sym_1256.aux_sym_5591 p η' l') (hI : aux_sym_3054 η l ⊆ aux_decl_165 p) (hI' : aux_sym_3054 η' l' ⊆ aux_decl_165 p)
    (L : AuxNs896 D η l) (L' : AuxNs896 D η' l') (hj : j ≤ n) (hj' : j' ≤ n) (hE : AuxNs2909 E) :
    aux_sym_6129 ((L.G j).up n E) ((L'.G j').up n E) = (min j j' : ℕ) * integralPrimeNnrealDef p (aux_sym_6937 η l) (aux_sym_6937 η' l') := by
  refine le_antisymm (aux_le_lem_3374 h h' L L' hj hj' hE) ?_
  rcases le_total j j' with le | le
  · rw [min_eq_left le]
    exact aux_le_lem_993 h h' hI L L' le hj' hE
  · rw [min_eq_right le, eq_of_nnreal_lem_179, aux_sym_876]
    exact aux_le_lem_993 h' h hI' L' L le hj hE

end aux_sym_4249.AuxNs4096.AuxNs4085
