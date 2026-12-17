module
public import Proofs.Measure.MeasurableMeasureIntegrable155
public import Proofs.ZMod.ZmodPrimeNnreal39
import Proofs.Measure.MeasurePrimeNnreal8
import Proofs.Measure.MeasureZmodPrime152
import all Proofs.Measure.MeasureZmodPrime157

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section
open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_6157.aux_sym_4249.AuxNs4096.AuxNs4085
open _root_.aux_sym_4249
open aux_sym_10020 aux_sym_1256
variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {n j j' : ℕ} {η l η' l' η'' l'' : ℝ}

def aux_sym_853 (γ : ℝ → ℝ≥0) (j : ℕ) : ℕ → ℝ → ℝ≥0 := fun i => if i < j then γ else 0
def low (D : AuxNs413 W) (n : ℕ) (γ : ℝ → ℝ≥0) (j : ℕ) : aux_sym_6687 W n := nnreal_aux_3 D n (aux_sym_853 γ j)

theorem of_nnreal_lem_108 {γ : ℝ → ℝ≥0} (h : aux_sym_5666 p γ) (j i : ℕ) : aux_sym_5666 p (aux_sym_853 γ j i) := by
  unfold aux_sym_853
  split_ifs
  exacts [h, AuxNs4970.aux_lem_25878]

omit [Fact p.Prime] in
private theorem lt_of_nnreal_lem_5 (γ γ' : ℝ → ℝ≥0) (j j' i : ℕ) (μ : ℝ) :
    (aux_sym_853 γ j i μ * aux_sym_853 γ' j' i μ : ℝ) = if i < min j j' then (γ μ * γ' μ : ℝ) else 0 := by
  simp only [aux_sym_853, lt_min_iff]
  split_ifs <;> simp_all

variable {D : AuxNs413 W} [W.IsDense] {E : aux_sym_1797 → ZMod (p ^ n)}

theorem aux_lem_11699 (hp : 7 ≤ p) (hE : AuxNs2909 E) {γ γ' : ℝ → ℝ≥0} (h : aux_sym_5666 p γ) (h' : aux_sym_5666 p γ')
    (hj : j ≤ n) :
    aux_sym_6129 (low D n γ j E) (low D n γ' j' E) = (min j j' : ℕ) * integralPrimeNnrealDef p γ γ' := by
  have hm : min j j' ≤ n := (min_le_left j j').trans hj
  have z : ∑ i ∈ Finset.Ico (min j j') n, ∫ μ, (aux_sym_853 γ j i μ * aux_sym_853 γ' j' i μ : ℝ) ∂measureEnnrealDef p = 0 :=
    Finset.sum_eq_zero fun i hi => by
      simp only [lt_of_nnreal_lem_5, (Finset.mem_Ico.1 hi).1.not_gt, ↓reduceIte, integral_zero]
  rw [low, low, (integral_finset_eq_of_zmod_lem (of_nnreal_lem_108 h j) (of_nnreal_lem_108 h' j') 1 hE).2.2, D.aux_sym_3515 (by omega),
    ← Finset.sum_range_add_sum_Ico _ hm, z, add_zero,
    Finset.sum_congr rfl (g := fun _ => integralPrimeNnrealDef p γ γ') fun i hi => by
      simp only [lt_of_nnreal_lem_5, Finset.mem_range.1 hi, ↓reduceIte, integralPrimeNnrealDef],
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem aux_lem_18324 (D : AuxNs413 W) (hE : AuxNs2909 E) :
    ∃ h_step_14826, aux_sym_6440.aux_sym_9799 (aux_sym_6141 W n E) h_step_14826 ∧ ∀ y ∈ AuxNs4970.zmodDef_190 D E, aux_sym_6440.AuxNs5301 (aux_sym_6141 W n E) h_step_14826 y := by
  obtain ⟨B, hB⟩ := hE.aux_exists_lem_448
  obtain ⟨aux_sym_2786, -, -, aux_sym_10934, -⟩ := nnreal_of_zmod_lem_9 (D := D) hE hB
  exact ⟨_, aux_sym_2786, fun _ ⟨γ, hγ, e⟩ => e ▸ aux_sym_10934 γ hγ⟩

omit [W.IsDense] in
theorem aux_mem_lem_1745 {γ : ℝ → ℝ≥0} (h : aux_sym_5666 p γ) (j : ℕ) : low D n γ j E ∈ AuxNs4970.zmodDef_190 D E :=
  ⟨aux_sym_853 γ j, of_nnreal_lem_108 h j, rfl⟩

section One
variable (h : aux_sym_1256.aux_sym_5591 p η l) (L : AuxNs896 D η l)
include h
theorem aux_lem_20519 (hj : j ≤ n) (hE : AuxNs2909 E) :
    aux_sym_7087 (aux_sym_6141 W n E) ((L.G j).up n E) (low D n (aux_sym_6937 η l) j E) :=
  ((L.good j).zmod_lt_lem_8 h hj).2.2.2.2.2 E hE

theorem aux_eq_lem_5304 (hj : j ≤ n) (hE : AuxNs2909 E) : aux_sym_2804 ((L.G j).up n E) ^ 2 = j * aux_sym_197 η :=
  (L.good j).aux_sym_9005 h (AuxNs4037.aux_lem_6633 hj hE)

theorem aux_le_lem_377 (hj : j ≤ n) (hE : AuxNs2909 E) {u : W.M.F} (hu : aux_sym_34 E u) :
    0 ≤ aux_sym_6129 ((L.G j).up n E) u :=
  aux_le_lem_4315 ((L.good j).zmod_lt_lem_8 h hj).1 ((L.good j).zmod_lt_lem_8 h hj).2.1 hE (hu.aux_lem_32935 hE.1)

theorem aux_le_lem_5229 (hj : j ≤ n) (hE : AuxNs2909 E) {y : aux_sym_6687 W n} (hy : Eqv y) (le : Le ((L.G j).up n) y) :
    j * aux_sym_197 η ≤ aux_sym_6129 ((L.G j).up n E) (y E) := by
  obtain ⟨aux_sym_2841, -, aux_sym_10656, -⟩ := (L.good j).zmod_lt_lem_8 h hj
  simpa only [Function.id_comp, zero_mul, sub_zero, aux_eq_lem_5304 h L hj hE] using
    le_of_nnreal_lem_94 (δ := 0) aux_sym_2841 (ϱ := 1) (by simpa only [one_smul] using aux_sym_10656) hE.1
      (f := id) hE (hy.aux_sym_35 hE) ((aux_iff_lem_910.1 (aux_sym_85.1 le)) E hE)

theorem zmod_lem_108 (i : Fin 2) (hj : j ≤ n) (hj' : j' ≤ n) (hi : j ≤ j' + i) :
    AuxNs4970.AuxStruct242 ((p : ZMod (p ^ n)) ^ (i : ℕ)) ((L.G j).up n) ((L.G j').up n) := by
  rcases le_or_gt j j' with hle | hlt
  · simpa using (AuxNs4970.aux_iff_lem_1824.2 (AuxNs896.aux_lem_32471 h L hle hj')).mul ((p : ZMod (p ^ n)) ^ (i : ℕ))
  · obtain rfl : i = 1 := by omega
    obtain rfl : j = j' + 1 := by omega
    obtain ⟨O, hG', -⟩ := L.step j'
    refine fun E E' h_step_42058 => ?_
    simpa using AuxNs4037.aux_lem_8059 h (L.good j') hj hG' h_step_42058

end One

section Two
variable (h : aux_sym_1256.aux_sym_5591 p η l) (h' : aux_sym_1256.aux_sym_5591 p η' l') (L : AuxNs896 D η l)
  (L' : AuxNs896 D η' l')
include h h'
theorem aux_le_lem_3374 (hj : j ≤ n) (hj' : j' ≤ n) (hE : AuxNs2909 E) :
    aux_sym_6129 ((L.G j).up n E) ((L'.G j').up n E) ≤ (min j j' : ℕ) * integralPrimeNnrealDef p (aux_sym_6937 η l) (aux_sym_6937 η' l') := by
  obtain ⟨h_step_14826, aux_sym_2786, aux_sym_10934⟩ := aux_lem_18324 D hE
  rw [← aux_lem_11699 (D := D) h.aux_sym_9678 hE (aux_sym_9561 η l) (aux_sym_9561 η' l') hj]
  exact (aux_le_lem_9550 aux_sym_2786 (aux_sym_10934 _ (aux_mem_lem_1745 (aux_sym_9561 η l) j))
    (aux_sym_10934 _ (aux_mem_lem_1745 (aux_sym_9561 η' l') j')) (aux_lem_20519 h L hj hE) (aux_lem_20519 h' L' hj' hE)).1

theorem aux_le_lem_5899 (sub : aux_sym_3054 η' l' ⊆ aux_sym_3054 η l) (hj : j ≤ j') (hj' : j' ≤ n) (hE : AuxNs2909 E) :
    j * aux_sym_197 η' ≤ aux_sym_6129 ((L'.G j).up n E) ((L.G j').up n E) := by
  have r := (L.good j').zmod_lt_lem_8 h hj'
  refine aux_le_lem_5229 h' L' (hj.trans hj') hE r.1.eqv
    (Le.trans ?_ ((L'.good j').zmod_lt_lem_8 h' hj').1 r.1.eqv
    (AuxNs896.aux_lem_32471 h' L' hj hj') (AuxNs4037.aux_lem_32471 hj' (aux_sym_4249.AuxNs4096.aux_sym_266 h h' sub L L' j')))
  exact ((L'.good j).zmod_lt_lem_8 h' (hj.trans hj')).1.eqv

end Two

omit [Fact p.Prime] in
theorem aux_sym_10720 (h : aux_sym_1256.aux_sym_5591 p η l) : 0 < lo η l := by
  rw [lo]; nlinarith [h.aux_sym_2271, h.aux_decl_269]

omit [Fact p.Prime] in
theorem aux_lt_lem_1026 (h : aux_sym_1256.aux_sym_5591 p η l) : lo η l < aux_sym_231 η l := by
  rw [lo, aux_sym_231]; nlinarith [h.aux_sym_5940, h.aux_decl_269]

omit [Fact p.Prime] in
theorem aux_lem_356 (h : aux_sym_1256.aux_sym_5591 p η l) : 5 * aux_sym_231 η l < 6 * lo η l := by
  rw [lo, aux_sym_231]; nlinarith [h.aux_sym_2271, h.aux_decl_269]

omit [Fact p.Prime] in
theorem log_eq_lem_32 (h : aux_sym_1256.aux_sym_5591 p η l) : aux_sym_197 η = Real.log (aux_sym_231 η l) - Real.log (lo η l) := by
  rw [← Real.log_div (aux_sym_10720 h |>.trans (aux_lt_lem_1026 h)).ne' (aux_sym_10720 h).ne', aux_sym_197, aux_sym_231, lo,
    mul_div_mul_left _ _ (by linarith [h.aux_decl_269] : (0 : ℝ) < l).ne']

omit [Fact p.Prime] in
theorem indicator_lem_3 (η l η' l' μ : ℝ) : (aux_sym_6937 η l μ * aux_sym_6937 η' l' μ : ℝ) =
    (Set.Ioo (max (lo η l) (lo η' l')) (min (aux_sym_231 η l) (aux_sym_231 η' l'))).indicator 1 μ := by
  simp only [aux_sym_6937, aux_sym_3054, Set.indicator_apply, Set.mem_Ioo, max_lt_iff, lt_min_iff]
  split_ifs <;> simp_all

theorem aux_eq_zero_lem_716 (h : min (aux_sym_231 η l) (aux_sym_231 η' l') ≤ max (lo η l) (lo η' l')) :
    integralPrimeNnrealDef p (aux_sym_6937 η l) (aux_sym_6937 η' l') = 0 := by
  simp only [integralPrimeNnrealDef, indicator_lem_3, Set.Ioo_eq_empty_of_le h, Set.indicator_empty, integral_zero]

theorem aux_eq_lem_1130 (h : aux_sym_1256.aux_sym_5591 p η'' l'') (a : lo η'' l'' = max (lo η l) (lo η' l'))
    (b : aux_sym_231 η'' l'' = min (aux_sym_231 η l) (aux_sym_231 η' l')) : integralPrimeNnrealDef p (aux_sym_6937 η l) (aux_sym_6937 η' l') = aux_sym_197 η'' := by
  rw [integralPrimeNnrealDef, ← h.integral_eq_lem_21.1]
  congr 1
  funext μ
  rw [indicator_lem_3, ← a, ← b]
  simp only [aux_sym_6937, aux_sym_3054, Set.indicator_apply]
  split_ifs <;> simp

theorem aux_sym_782 (h : aux_sym_1256.aux_sym_5591 p η l) (h' : aux_sym_1256.aux_sym_5591 p η' l')
    (h'' : aux_sym_1256.aux_sym_5591 p η'' l'') (L : AuxNs896 D η l) (L' : AuxNs896 D η' l')
    (L'' : AuxNs896 D η'' l'') (a : lo η' l' = lo η l) (b : aux_sym_231 η' l' = lo η'' l'')
    (c : aux_sym_231 η'' l'' = aux_sym_231 η l) (hj : j ≤ n) (hE : AuxNs2909 E) :
    (L.G j).up n E = (L'.G j).up n E ⊞₂ (L''.G j).up n E := by
  have s' :=
    aux_le_lem_5899 h h' L L' (Set.Ioo_subset_Ioo a.ge (by linarith [aux_lt_lem_1026 h''])) le_rfl hj hE
  have s'' :=
    aux_le_lem_5899 h h'' L L'' (Set.Ioo_subset_Ioo (by linarith [aux_lt_lem_1026 h']) c.le) le_rfl hj hE
  have x := aux_le_lem_3374 h' h'' L' L'' hj hj hE
  rw [aux_eq_zero_lem_716 (by rw [b]; exact (min_le_left _ _).trans (le_max_right _ _)), mul_zero] at x
  have w : (j : ℝ) * aux_sym_197 η = j * aux_sym_197 η' + j * aux_sym_197 η'' := by
    rw [log_eq_lem_32 h, log_eq_lem_32 h', log_eq_lem_32 h'', a, b, c]; ring
  have d := dist_lem ((L.G j).up n E) ((L'.G j).up n E ⊞₂ (L''.G j).up n E)
  rw [aux_eq_lem_15214, aux_eq_lem_5304 h L hj hE, aux_eq_lem_5304 h' L' hj hE, aux_eq_lem_5304 h'' L'' hj hE] at d
  have aux_sym_3409 := aux_lem_27896 ((L.G j).up n E) ((L'.G j).up n E) ((L''.G j).up n E)
  rw [aux_sym_876 _ ((L'.G j).up n E), aux_sym_876 _ ((L''.G j).up n E)] at aux_sym_3409
  refine (dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm ?_ (sq_nonneg _))))
  linarith

variable (D) in
theorem aux_lem_29187 (h : aux_sym_1256.aux_sym_5591 p η l) (hI : aux_sym_3054 η l ⊆ aux_decl_165 p) {a b : ℝ} (ha : lo η l ≤ a)
    (hab : a < b) (hb : b ≤ aux_sym_231 η l) :
    ∃ η' l', aux_sym_1256.aux_sym_5591 p η' l' ∧ lo η' l' = a ∧ aux_sym_231 η' l' = b ∧ Nonempty (AuxNs896 D η' l') := by
  obtain ⟨h2, hp⟩ := (Set.Ioo_subset_Ioo_iff (aux_lt_lem_1026 h)).1 hI
  obtain ⟨η', l', h', e, e'⟩ :=
    aux_eq_lem_3971 h.aux_sym_9678 (by linarith) hab (by linarith) (by linarith [aux_lem_356 h])
  exact ⟨η', l', h', e, e', aux_lem_16527 h'⟩

def AuxNs1162 (L' : AuxNs896 D η' l') (L : AuxNs896 D η l) : Prop :=
  ∀ ⦃n j : ℕ⦄, j ≤ n → ∀ ⦃E : aux_sym_1797 → ZMod (p ^ n)⦄, AuxNs2909 E → ∀ ⦃u : W.M.F⦄, aux_sym_34 E u →
    aux_sym_6129 u ((L'.G j).up n E) ≤ aux_sym_6129 u ((L.G j).up n E)

theorem aux_lem_14644 (h : aux_sym_1256.aux_sym_5591 p η l) (h' : aux_sym_1256.aux_sym_5591 p η' l')
    (h'' : aux_sym_1256.aux_sym_5591 p η'' l'') (L : AuxNs896 D η l) (L' : AuxNs896 D η' l')
    (L'' : AuxNs896 D η'' l'') (a : lo η' l' = lo η l) (b : aux_sym_231 η' l' = lo η'' l'')
    (c : aux_sym_231 η'' l'' = aux_sym_231 η l) : AuxNs1162 L' L ∧ AuxNs1162 L'' L := by
  refine ⟨fun n j hj E hE u hu => ?_, fun n j hj E hE u hu => ?_⟩ <;>
    rw [aux_sym_782 h h' h'' L L' L'' a b c hj hE] <;>
    linarith [aux_lem_27896 u ((L'.G j).up n E) ((L''.G j).up n E), aux_le_lem_377 h'' L'' hj hE hu,
      aux_le_lem_377 h' L' hj hE hu, aux_sym_876 u ((L''.G j).up n E), aux_sym_876 u ((L'.G j).up n E)]

theorem aux_lem_244 (h : aux_sym_1256.aux_sym_5591 p η l) (hI : aux_sym_3054 η l ⊆ aux_decl_165 p) (L : AuxNs896 D η l) {a : ℝ}
    (ha : lo η l ≤ a) (hb : a < aux_sym_231 η l) :
    ∃ η' l', aux_sym_1256.aux_sym_5591 p η' l' ∧ lo η' l' = a ∧ aux_sym_231 η' l' = aux_sym_231 η l ∧
      ∃ L' : AuxNs896 D η' l', AuxNs1162 L' L := by
  rcases ha.eq_or_lt with rfl | ha
  · exact ⟨η, l, h, rfl, rfl, L, fun _ _ _ _ _ _ _ => le_rfl⟩
  obtain ⟨η₁, l₁, h₁, e₁, f₁, ⟨L₁⟩⟩ := aux_lem_29187 D h hI le_rfl ha hb.le
  obtain ⟨η₂, l₂, h₂, e₂, f₂, ⟨L₂⟩⟩ := aux_lem_29187 D h hI ha.le hb le_rfl
  exact ⟨η₂, l₂, h₂, e₂, f₂, L₂, (aux_lem_14644 h h₁ h₂ L L₁ L₂ e₁ (f₁.trans e₂.symm) f₂).2⟩

theorem aux_eq_lem_11534 (h : aux_sym_1256.aux_sym_5591 p η l) (hI : aux_sym_3054 η l ⊆ aux_decl_165 p) (L : AuxNs896 D η l) {b : ℝ}
    (ha : lo η l < b) (hb : b ≤ aux_sym_231 η l) :
    ∃ η' l', aux_sym_1256.aux_sym_5591 p η' l' ∧ lo η' l' = lo η l ∧ aux_sym_231 η' l' = b ∧
      ∃ L' : AuxNs896 D η' l', AuxNs1162 L' L := by
  rcases hb.eq_or_lt with rfl | hb
  · exact ⟨η, l, h, rfl, rfl, L, fun _ _ _ _ _ _ _ => le_rfl⟩
  obtain ⟨η₁, l₁, h₁, e₁, f₁, ⟨L₁⟩⟩ := aux_lem_29187 D h hI le_rfl ha hb.le
  obtain ⟨η₂, l₂, h₂, e₂, f₂, ⟨L₂⟩⟩ := aux_lem_29187 D h hI ha.le hb le_rfl
  exact ⟨η₁, l₁, h₁, e₁, f₁, L₁, (aux_lem_14644 h h₁ h₂ L L₁ L₂ e₁ (f₁.trans e₂.symm) f₂).1⟩

theorem aux_le_lem_993 (h : aux_sym_1256.aux_sym_5591 p η l) (h' : aux_sym_1256.aux_sym_5591 p η' l') (hI : aux_sym_3054 η l ⊆ aux_decl_165 p)
    (L : AuxNs896 D η l) (L' : AuxNs896 D η' l') (hj : j ≤ j') (hj' : j' ≤ n) (hE : AuxNs2909 E) :
    j * integralPrimeNnrealDef p (aux_sym_6937 η l) (aux_sym_6937 η' l') ≤ aux_sym_6129 ((L.G j).up n E) ((L'.G j').up n E) := by
  have hu := ((L'.good j').zmod_lt_lem_8 h' hj').1.eqv.aux_sym_35 hE
  by_cases hd : min (aux_sym_231 η l) (aux_sym_231 η' l') ≤ max (lo η l) (lo η' l')
  · rw [aux_eq_zero_lem_716 hd, mul_zero]
    exact aux_le_lem_377 h L (hj.trans hj') hE hu
  push Not at hd
  obtain ⟨η₁, l₁, h₁, e₁, f₁, L₁, b₁⟩ :=
    aux_lem_244 h hI L (le_max_left _ _) (hd.trans_le (min_le_left _ _))
  have s₁ : aux_sym_3054 η₁ l₁ ⊆ aux_sym_3054 η l := Set.Ioo_subset_Ioo (e₁ ▸ le_max_left _ _) f₁.le
  obtain ⟨η₂, l₂, h₂, e₂, f₂, L₂, b₂⟩ :=
    aux_eq_lem_11534 h₁ (s₁.trans hI) L₁ (e₁ ▸ hd) (f₁ ▸ min_le_left _ _)
  have s := aux_le_lem_5899 h' h₂ L' L₂
    (Set.Ioo_subset_Ioo (e₂.trans e₁ ▸ le_max_right _ _) (f₂ ▸ min_le_right _ _)) hj hj' hE
  rw [aux_eq_lem_1130 h₂ (e₂.trans e₁) f₂, aux_sym_876]
  exact (s.trans_eq (aux_sym_876 _ _)).trans ((b₂ (hj.trans hj') hE hu).trans (b₁ (hj.trans hj') hE hu))

omit [W.IsDense] in
theorem eq_of_nnreal_lem_179 (γ γ' : ℝ → ℝ≥0) : integralPrimeNnrealDef p γ γ' = integralPrimeNnrealDef p γ' γ := by
  simp only [integralPrimeNnrealDef, mul_comm]

theorem aux_eq_lem_14130 (h : aux_sym_1256.aux_sym_5591 p η l) (h' : aux_sym_1256.aux_sym_5591 p η' l') (hI : aux_sym_3054 η l ⊆ aux_decl_165 p)
    (hI' : aux_sym_3054 η' l' ⊆ aux_decl_165 p) (L : AuxNs896 D η l) (L' : AuxNs896 D η' l') (hj : j ≤ n) (hj' : j' ≤ n)
    (hE : AuxNs2909 E) :
    aux_sym_6129 ((L.G j).up n E) ((L'.G j').up n E) = (min j j' : ℕ) * integralPrimeNnrealDef p (aux_sym_6937 η l) (aux_sym_6937 η' l') := by
  refine le_antisymm (aux_le_lem_3374 h h' L L' hj hj' hE) ?_
  rcases le_total j j' with h_step_34372 | h_step_34372
  · rw [min_eq_left h_step_34372]
    exact aux_le_lem_993 h h' hI L L' h_step_34372 hj' hE
  · rw [min_eq_right h_step_34372, aux_sym_876, eq_of_nnreal_lem_179]
    exact aux_le_lem_993 h' h hI' L' L h_step_34372 hj hE

end aux_sym_4249.aux_sym_6157.aux_sym_4249.AuxNs4096.AuxNs4085
