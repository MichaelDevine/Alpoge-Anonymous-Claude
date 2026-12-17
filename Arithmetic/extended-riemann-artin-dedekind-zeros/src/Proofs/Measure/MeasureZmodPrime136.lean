module

public import Proofs.Measure.MeasurePrimeEventually5
public import Proofs.General.AuxModule58
import Proofs.ZMod.ZmodFinsetCardLe5

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020

variable {Γ Δ : Type}

def aux_sym_1850 {q : ℕ} (X : aux_sym_1797 → ZMod q) : aux_sym_1797 → ℤ := fun ω => ((X ω).val : ℤ)
def aux_sym_4713 (m : ℕ) (V : aux_sym_1797 → ℤ) : aux_sym_1797 → ZMod m := fun ω => (V ω : ZMod m)
def aux_sym_76 {q : ℕ} (X : aux_sym_1797 → ZMod q) (V : aux_sym_1797 → ℤ) : aux_sym_1797 → ZMod q := fun ω => X ω + (V ω : ZMod q)
def aux_sym_7357 (s : Sc) {m : ℕ} [NeZero m] (E : aux_sym_1797 → ZMod m) (V : aux_sym_1797 → ℤ) : Prop :=
  AuxNs2909 E ∧ aux_sym_297 (fun ω => E ω ≠ aux_sym_4713 m V ω) ≤ s.J⁻¹ ^ 4
instance (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩
instance (p : Nat.Primes) : NeZero (p : ℕ) := ⟨p.2.ne_zero⟩
def AuxNs2627 (s : Sc) (n C₀ : ℕ) (V : aux_sym_1797 → ℤ) : Prop := Loc V ∧ ∀ p : aux_sym_4191 C₀ s.J,
  ∃ E : aux_sym_1797 → ZMod ((p.1 : ℕ) ^ n), AuxNs2909 E ∧ aux_sym_297 (fun ω => E ω ≠ aux_sym_4713 _ V ω) ≤ 2 * s.J⁻¹ ^ 5
open Classical in
def AuxNs131 (J z : ℝ) (L : aux_sym_1797 → ℤ) : Prop :=
  ∃ I, aux_sym_384.aux_sym_7508 (Setoid.ker L) I ∧ ∀ A : Set ℤ, |finsetDef_295 I (fun ω => L ω ∈ A) -
    (((Finset.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋).filter (· ∈ A)).card : ℝ) /
      (2 * ⌊Real.exp z⌋ + 1)| ≤ J⁻¹ ^ 5
def aux_decl_140 (z : ℝ) (l : ℕ) : aux_sym_1797 → ℤ :=
  fun ω => aux_sym_1850 (aux_sym_271 (2 * ⌊Real.exp z⌋₊ + 1) l) ω - ⌊Real.exp z⌋₊
def expDef_77 (z : ℝ) (l : ℕ) : aux_sym_247 := aux_sym_225 (2 * ⌊Real.exp z⌋₊ + 1) l

structure Box (q q' : ℕ) where
  aux_sym_7812 : ℕ
  aux_sym_4378 : ℕ
  ne : aux_sym_225 q aux_sym_7812 ≠ aux_sym_225 q' aux_sym_4378
  g : ℕ → auxDef_4947
  g_add : ∀ v v', g (v + v') = g v * g v'
  aux_sym_9758 : ∀ v, Renaming (g v).1 {aux_sym_225 q aux_sym_7812, aux_sym_225 q' aux_sym_4378}
  aux_sym_3776 : ∀ v : ℕ, aux_decl_574 (g v) (aux_sym_271 q aux_sym_7812) = aux_sym_76 (aux_sym_271 q aux_sym_7812) fun ω => v * aux_sym_1850 (aux_sym_271 q' aux_sym_4378) ω
  aux_sym_2423 : ∀ v, aux_decl_574 (g v) (aux_sym_271 q' aux_sym_4378) = aux_sym_271 q' aux_sym_4378
namespace Box
variable {q q' : ℕ} (B : Box q q')
abbrev X : aux_sym_1797 → ZMod q := aux_sym_271 q B.aux_sym_7812
abbrev Y : aux_sym_1797 → ZMod q' := aux_sym_271 q' B.aux_sym_4378
abbrev I : Finset aux_sym_247 := {aux_sym_225 q B.aux_sym_7812, aux_sym_225 q' B.aux_sym_4378}
theorem aux_sym_4795 [NeZero q] [NeZero q'] (h : 2 ≤ q) (h' : 2 ≤ q') : AuxNs2909 (aux_sym_352 B.X B.Y) := by
  exact aux_sym_3104.2 ⟨AuxNs325.aux_lem_11655 h _, AuxNs325.aux_lem_11655 h' _, AuxNs325.aux_lem_18645 B.ne⟩
theorem aux_lem_31701 (h : 2 ≤ q) (h' : 2 ≤ q') :
    auxDef_10189 (aux_sym_352 B.X B.Y) (aux_sym_9859 B.I) ∧ auxDef_10189 (aux_sym_9859 B.I) (aux_sym_352 B.X B.Y) := by
  haveI : NeZero q := ⟨by omega⟩
  haveI : NeZero q' := ⟨by omega⟩
  refine ⟨fun ω ω' e => ?_, fun ω ω' e => funext fun ⟨n, hn⟩ => ?_⟩
  · exact Prod.ext
      (congrArg (fun x => (Fin.val x : ZMod q)) (congrFun e ⟨_, Finset.mem_insert_self _ _⟩))
      (congrArg (fun x => (Fin.val x : ZMod q'))
        (congrFun e ⟨_, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩))
  · rcases Finset.mem_insert.1 hn with rfl | hn
    · exact (AuxNs325.aux_sym_2394 h B.aux_sym_7812).injective (congrArg Prod.fst e)
    · obtain rfl := Finset.mem_singleton.1 hn
      exact (AuxNs325.aux_sym_2394 h' B.aux_sym_4378).injective (congrArg Prod.snd e)
end Box
set_option linter.unusedVariables false in
theorem aux_lem_2581 {q q' : ℕ} (h : 2 ≤ q) (h' : 2 ≤ q') {aux_sym_7812 aux_sym_4378 : ℕ} (ne : aux_sym_225 q aux_sym_7812 ≠ aux_sym_225 q' aux_sym_4378) :
    ∃ B : Box q q', B.aux_sym_7812 = aux_sym_7812 ∧ B.aux_sym_4378 = aux_sym_4378 := by
  haveI : NeZero q := ⟨by omega⟩
  exact ⟨⟨aux_sym_7812, aux_sym_4378, ne, fun v => AuxNs325.auxDef_5217 h ne v,
    fun v v' => by rw [Nat.cast_add, AuxNs325.aux_eq_lem_12679], fun v => AuxNs325.aux_lem_15254 h ne v,
    fun v => AuxNs325.aux_eq_lem_15664 h ne v, fun v => AuxNs325.aux_eq_lem_6458 h ne v⟩, rfl, rfl⟩
theorem exists_of_finset_lem_3 (q : ℕ) (I : Finset aux_sym_247) : ∃ l, aux_sym_225 q l ∉ I := by
  exact (Infinite.exists_notMem_finset (I.image Prod.snd)).imp fun l hl h =>
    hl (Finset.mem_image_of_mem Prod.snd h)
theorem finset_lem_55 (q l : ℕ) :
    DependsOn (aux_sym_271 q l) (({aux_sym_225 q l} : Finset aux_sym_247) : Set aux_sym_247) := by
  exact AuxNs325.finset_lem_55 q l
theorem eq_of_finset_lem_15 (q l : ℕ) (I : Finset aux_sym_247) :
    ∃ (g : auxDef_4947) (l' : ℕ), aux_sym_225 q l' ∉ I ∧ aux_decl_574 g (aux_sym_271 q l) = aux_sym_271 q l' := by
  obtain ⟨g, I', hd, τ, hg, -, hI, -⟩ := finset_exists_lem_3 {aux_sym_225 q l} I
  have hm : auxDef_1269 τ (aux_sym_225 q l) ∈ I' := hI ▸ Finset.mem_image_of_mem _ (Finset.mem_singleton_self _)
  refine ⟨g, τ (q - 2) l, fun h => Finset.disjoint_left.1 hd hm (Finset.mem_union_right _ h),
    funext fun ω => ?_⟩
  show ((g.1.symm ω (aux_sym_225 q l) : ℕ) : ZMod q) = _
  rw [hg]
  rfl
theorem finset_le_lem_22 [Fintype Γ] {Z : aux_sym_1797 → Δ} {V E₀ : aux_sym_1797 → Γ} (hV : Loc V) (h₀ : AuxNs2909 E₀)
    (hi : Indep E₀ Z)
    (I : Finset aux_sym_247) : ∃ (E : aux_sym_1797 → Γ) (U : Finset aux_sym_247), Disjoint I U ∧ AuxNs2909 E ∧ Indep E Z ∧
      aux_sym_297 (fun ω => E ω ≠ V ω) ≤ aux_sym_297 (fun ω => E₀ ω ≠ V ω) ∧ auxDef_10189 E (aux_sym_352 (aux_sym_352 Z V) (aux_sym_9859 U)) := by
  exact AuxNs325.finset_le_lem_22 hV h₀ hi I
theorem aux_sym_7357.aux_decl_574 {s : Sc} {m : ℕ} [NeZero m] {E : aux_sym_1797 → ZMod m} {V : aux_sym_1797 → ℤ} (h : aux_sym_7357 s E V)
    (hV : Loc V) (g : auxDef_4947) :
    aux_sym_7357 s (aux_decl_574 g E) (aux_decl_574 g V) := by
  exact ⟨h.1.aux_decl_574 g, (aux_eq_lem_7317 g (A := fun ω => E ω ≠ aux_sym_4713 m V ω)
    (AuxNs325.aux_sym_9630 h.1.1 (hV.comp _) Ne)).trans_le h.2⟩
theorem aux_le_lem_4354 {q : ℕ} [NeZero q] {X : aux_sym_1797 → ZMod q} {V : aux_sym_1797 → ℤ} (hX : AuxNs2909 X) (hi : Indep X V)
    {m : ℝ}
    (hm : ∀ ω, |(V ω : ℝ)| ≤ m) : aux_sym_297 (fun ω => aux_sym_1850 (aux_sym_76 X V) ω ≠ aux_sym_1850 X ω + V ω) ≤ m / q := by
  exact AuxNs325.aux_le_lem_4354 hX hi hm
theorem aux_lem_18055 {q m : ℕ} [NeZero q] [NeZero m] (hm : m ≤ q) {X : aux_sym_1797 → ZMod q} {Z : aux_sym_1797 → Δ}
    (hX : AuxNs2909 X) (hi : Indep X Z) : ∃ (E : aux_sym_1797 → ZMod m) (Q : aux_sym_1797 → Fin (q / m)), AuxNs2909 (aux_sym_352 E Q) ∧
      Indep (aux_sym_352 E Q) Z ∧
      aux_sym_297 (fun ω => aux_sym_1850 X ω ≠ aux_sym_1850 E ω + m * (Q ω : ℕ)) ≤ m / q := by
  have : NeZero (q / m) := ⟨(Nat.div_pos hm (NeZero.pos m)).ne'⟩
  obtain ⟨E, K, hE, hi', hτ⟩ := AuxNs325.aux_lem_16472 (m := m) rfl hX hi
  let e := (Equiv.refl (ZMod m)).prodCongr (AuxNs325.zmodDef_169 (q / m)).symm
  exact ⟨E, fun ω => (AuxNs325.zmodDef_169 _).symm (K ω), hE.comp (aux_lem_18682 e),
    AuxNs325.aux_lem_28188 hi' fun _ _ h => congrArg e h, hτ⟩
private theorem eventually_le_lem_16 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in aux_decl_282, s.J ^ 20 ≤ s.aux_sym_363 n C₀ ∧
    ∀ p : aux_sym_4191 C₀ s.J, (((p.1 : ℕ) ^ n : ℕ) : ℝ) * s.J ^ 20 ≤ s.aux_sym_363 n C₀ := by
  filter_upwards [eventually_le_lem_39 n h, eventually_le_lem_14 1] with s hs aux_sym_5952
  have h1 : 1 ≤ 2 * s.J ^ C₀ := by nlinarith [one_le_pow₀ (n := C₀) aux_sym_5952]
  refine ⟨le_trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ h1)) hs.2.2,
    fun p => le_trans ?_ hs.2.2⟩
  gcongr
  push_cast
  exact (pow_le_pow_left₀ (by positivity) p.2.2 n).trans (pow_le_pow_right₀ h1 (by omega))
private theorem aux_lem_12409 {J a q : ℝ} (aux_sym_5952 : 2 ≤ J) (ha : 0 ≤ a) (h : a * J ^ 15 ≤ q)
    (hq : 0 < q) :
    a ≤ q ∧ 64 * (a / q) ≤ J⁻¹ ^ 5 := by
  have h_step_42554 : 64 * J ^ 5 ≤ J ^ 15 := by
    nlinarith [pow_le_pow_left₀ (by norm_num) aux_sym_5952 10, pow_pos (by linarith : (0 : ℝ) < J) 5]
  refine ⟨by nlinarith [one_le_pow₀ (n := 15) (by linarith : (1 : ℝ) ≤ J)], ?_⟩
  rw [inv_pow, ← one_div, mul_div_assoc',
    div_le_div_iff₀ hq (pow_pos (show (0 : ℝ) < J by linarith) 5)]
  linarith [mul_le_mul_of_nonneg_left h_step_42554 ha]
private theorem zmod_eventually_lem (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in aux_decl_282, ∀ (q : ℕ) [NeZero q]
    (X : aux_sym_1797 → ZMod q)
    (c : ℤ), s.aux_sym_363 n C₀ ≤ q → AuxNs2909 X → ∀ p : aux_sym_4191 C₀ s.J, ∃ E : aux_sym_1797 → ZMod ((p.1 : ℕ) ^ n), AuxNs2909 E ∧
      aux_sym_297 (fun ω => E ω ≠ aux_sym_4713 _ (fun ω => aux_sym_1850 X ω - c) ω) ≤ s.J⁻¹ ^ 5 := by
  filter_upwards [eventually_le_lem_16 n h, eventually_le_lem_14 2] with s hb aux_sym_5952 q _ X c hq hX p
  have hq' : (0 : ℝ) < q := Nat.cast_pos.2 (NeZero.pos q)
  have m0 := Nat.cast_nonneg (α := ℝ) ((p.1 : ℕ) ^ n)
  have hm := aux_lem_12409 aux_sym_5952 m0 (q := q) ((mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ (by linarith) (by norm_num)) m0).trans
      ((hb.2 p).trans (by exact_mod_cast hq))) hq'
  obtain ⟨E, hE, -, hτ⟩ := AuxNs325.aux_lem_8555 (m := (p.1 : ℕ) ^ n) (by exact_mod_cast hm.1) hX
    (AuxNs325.aux_lem_29309 hX.1)
  refine ⟨fun ω => E ω - c, hE.comp (aux_lem_18682 (Equiv.subRight (c : ZMod ((p.1 : ℕ) ^ n)))),
    (AuxNs325.aux_eq_lem_4678 fun ω => ?_).trans_le (hτ.trans ?_)⟩
  · simp only [aux_sym_4713, aux_sym_1850, Int.cast_sub, Int.cast_natCast, ne_eq, sub_left_inj]
  · linarith [div_nonneg m0 hq'.le]
theorem zmod_eventually_le_lem_11 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in aux_decl_282, ∀ (q : ℕ) [NeZero q]
    (X : aux_sym_1797 → ZMod q),
    s.aux_sym_363 n C₀ ≤ q → AuxNs2909 X → AuxNs2627 s n C₀ (aux_sym_1850 X) := by
  filter_upwards [zmod_eventually_lem n h, eventually_le_lem_14 0] with s hs aux_sym_5952 q _ X hq hX
  refine ⟨hX.1.comp fun x => (x.val : ℤ), fun p => ?_⟩
  obtain ⟨E, hE, hτ⟩ := hs q X 0 hq hX p
  simp only [sub_zero] at hτ
  exact ⟨E, hE, hτ.trans (by linarith [pow_nonneg (inv_nonneg.2 aux_sym_5952) 5])⟩
theorem AuxNs2627.hat : ∀ᶠ s : Sc in aux_decl_282, ∀ {n C₀ : ℕ} {V : aux_sym_1797 → ℤ}, AuxNs2627 s n C₀ V → ∀ p : aux_sym_4191 C₀ s.J,
    ∃ E : aux_sym_1797 → ZMod ((p.1 : ℕ) ^ n), aux_sym_7357 s E V := by
  filter_upwards [eventually_le_lem_14 2] with s aux_sym_5952 n C₀ V hV p
  obtain ⟨E, hE, hτ⟩ := hV.2 p
  exact ⟨E, hE, hτ.trans (by
    nlinarith [inv_anti₀ two_pos aux_sym_5952, pow_nonneg (inv_nonneg.2 (by linarith : (0 : ℝ) ≤ s.J)) 4])⟩
theorem eventually_le_lem_22 (c : ℕ) : ∀ᶠ s : Sc in aux_decl_282, ∀ τ N : ℝ, 0 ≤ τ → τ ≤ s.J⁻¹ ^ 3 → N ≤ s.J →
    s.lam ^ c * √(Real.binEntropy τ + τ * N) ≤ s.aux_sym_1530 c := by
  filter_upwards [eventually_lem_13, eventually_le_lem_51 3 (c * (2 * 2))] with s ⟨h2, h3, h4⟩ aux_sym_5952 τ N h0 hτ hN
  have aux_sym_9461 : 0 < s.J := by linarith
  have aux_sym_7933 := pow_pos (by linarith : 0 < s.lam) c
  have i0 := inv_nonneg.2 aux_sym_9461.le
  have aux_sym_7635 : s.J⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hτ1 : τ ≤ s.J⁻¹ ^ 2 := hτ.trans (pow_le_pow_of_le_one i0 aux_sym_7635 (by norm_num))
  have := AuxNs325.aux_le_lem_9512 h0 (hτ1.trans (pow_le_one₀ i0 aux_sym_7635))
  have := Real.sqrt_le_iff.2 ⟨i0, hτ1⟩
  have := mul_le_mul_of_nonneg_right hτ1 aux_sym_9461.le
  have : s.J⁻¹ ^ 2 * s.J = s.J⁻¹ := by rw [pow_two, mul_assoc, inv_mul_cancel₀ aux_sym_9461.ne', mul_one]
  have : 3 * s.J⁻¹ ≤ (s.aux_sym_1530 c ^ 2) ^ 2 := by
    rw [Sc.aux_sym_1530, ← pow_mul, ← pow_mul, inv_pow, ← div_eq_mul_inv, div_le_iff₀ aux_sym_9461, inv_mul_eq_div,
      le_div_iff₀ (pow_pos (by linarith) _)]
    exact aux_sym_5952
  calc _ ≤ s.lam ^ c * s.aux_sym_1530 c ^ 2 := mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.2
        ⟨by positivity, by linarith [mul_le_mul_of_nonneg_left hN h0]⟩) aux_sym_7933.le
    _ = s.aux_sym_1530 c := by rw [Sc.aux_sym_1530, inv_pow, pow_two, ← mul_assoc, mul_inv_cancel₀ aux_sym_7933.ne', one_mul]
theorem AuxNs131.aux_decl_367 {J z : ℝ} {L : aux_sym_1797 → ℤ} (h : AuxNs131 J z L) : Loc L := by
  exact h.imp fun _ h => iff_of_finset_lem_54.2 h.1
open Classical in
private theorem aux_iff_lem_2029 {J z : ℝ} {L : aux_sym_1797 → ℤ} : AuxNs131 J z L ↔ Loc L ∧
    ∀ A : Set ℤ, |aux_sym_297 (fun ω => L ω ∈ A) -
      𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊, if a ∈ A then (1 : ℝ) else 0| ≤
        J⁻¹ ^ 5 := by
  have e : ∀ A : Set ℤ, (((Finset.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋).filter (· ∈ A)).card : ℝ) /
      (2 * ⌊Real.exp z⌋ + 1) = 𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊,
        if a ∈ A then (1 : ℝ) else 0 := fun A => by
    rw [Finset.expect_eq_sum_div_card, Finset.sum_boole, Int.card_Icc,
      ← Int.natCast_floor_eq_floor (Real.exp_pos z).le]
    congr 1
    norm_cast
    omega
  constructor
  · rintro ⟨I, hI, h⟩
    refine ⟨⟨I, iff_of_finset_lem_54.2 hI⟩, fun A => ?_⟩
    rw [← e, eq_of_finset_lem_196 fun _ _ e' => congrArg (· ∈ A) (iff_of_finset_lem_54.2 hI e')]
    exact h A
  · rintro ⟨⟨I, hI⟩, h⟩
    refine ⟨I, iff_of_finset_lem_54.1 hI, fun A => ?_⟩
    rw [e, ← eq_of_finset_lem_196 fun _ _ e' => congrArg (· ∈ A) (hI e')]
    exact h A
private theorem aux_le_lem_3984 {z : ℝ} (hz : 0 ≤ z) : 2 ≤ 2 * ⌊Real.exp z⌋₊ + 1 := by
  have : 1 ≤ ⌊Real.exp z⌋₊ := Nat.le_floor (by simpa using Real.one_le_exp hz)
  omega
open Classical in
private theorem exp_finset_mem_lem_3 {z : ℝ} (hz : 0 ≤ z) (l : ℕ) (A : Set ℤ) : aux_sym_297 (fun ω => aux_decl_140 z l ω ∈ A) =
    𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊, if a ∈ A then (1 : ℝ) else 0 := by
  have hX := AuxNs325.aux_lem_11655 (aux_le_lem_3984 hz) l
  simp only [aux_decl_140, aux_sym_1850, sub_eq_add_neg]
  rw [AuxNs325.finset_of_zmod_lem_9 hX (AuxNs325.aux_lem_29309 hX.1) (-⌊Real.exp z⌋₊) fun _ a => a ∈ A]
  refine Finset.expect_congr ?_ fun a _ => by by_cases ha : a ∈ A <;> simp [aux_sym_297, ha]
  ext a
  simp only [Finset.mem_Icc, Finset.mem_Ico]
  push_cast
  omega
private theorem aux_lem_12930 (z : ℝ) (l : ℕ) : Loc (aux_decl_140 z l) := by
  exact Loc.comp ⟨_, AuxNs325.finset_lem_55 _ l⟩ fun x : ZMod (2 * ⌊Real.exp z⌋₊ + 1) =>
    (x.val : ℤ) - ⌊Real.exp z⌋₊
theorem aux_lem_12322 {J z : ℝ} (aux_sym_5952 : 0 ≤ J) (hz : 0 ≤ z) (l : ℕ) : AuxNs131 J z (aux_decl_140 z l) := by
  exact aux_iff_lem_2029.2 ⟨aux_lem_12930 z l, fun A => by
    rw [exp_finset_mem_lem_3 hz, sub_self, abs_zero]; exact pow_nonneg (inv_nonneg.2 aux_sym_5952) 5⟩
set_option linter.unusedVariables false in
theorem aux_lem_20220 {z : ℝ} (hz : 0 ≤ z) (l : ℕ) (ω : aux_sym_1797) : |(aux_decl_140 z l ω : ℝ)| ≤ Real.exp z := by
  have h₁ : ((aux_sym_271 (2 * ⌊Real.exp z⌋₊ + 1) l ω).val : ℝ) ≤ 2 * ⌊Real.exp z⌋₊ := by
    exact_mod_cast Nat.lt_succ_iff.1 (ZMod.val_lt _)
  have h₂ := Nat.floor_le (Real.exp_pos z).le
  simp only [aux_decl_140, aux_sym_1850, Int.cast_sub, Int.cast_natCast, abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (aux_sym_271 (2 * ⌊Real.exp z⌋₊ + 1) l ω).val]
theorem finset_lem_14 (z : ℝ) (l : ℕ) :
    DependsOn (aux_decl_140 z l) (({expDef_77 z l} : Finset aux_sym_247) : Set aux_sym_247) := by
  exact fun _ _ e => congrArg (fun x : ZMod (2 * ⌊Real.exp z⌋₊ + 1) => (x.val : ℤ) - ⌊Real.exp z⌋₊)
    (AuxNs325.finset_lem_55 _ l e)
theorem AuxNs131.aux_sym_1480 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in aux_decl_282, ∀ (z : ℝ) (L : aux_sym_1797 → ℤ),
    s.AuxNs4597 n C₀ ≤ z → AuxNs131 s.J z L → AuxNs2627 s n C₀ L := by
  filter_upwards [zmod_eventually_lem n h] with s hs z L hz hL
  obtain ⟨hl, hL⟩ := aux_iff_lem_2029.1 hL
  have z0 := (Real.log_natCast_nonneg _).trans hz
  have hq : s.aux_sym_363 n C₀ ≤ 2 * ⌊Real.exp z⌋₊ + 1 := by
    have := Nat.le_floor ((Real.le_exp_log _).trans (Real.exp_le_exp.2 hz))
    omega
  refine ⟨hl, fun p => ?_⟩
  obtain ⟨E, hE, hτ⟩ := hs _ (aux_sym_271 _ 0) ⌊Real.exp z⌋₊ hq (AuxNs325.aux_lem_11655 (aux_le_lem_3984 z0) 0) p
  exact (AuxNs325.aux_lem_21860 (AuxNs325.aux_lem_10750 ()) (V := aux_sym_4713 ((p.1 : ℕ) ^ n) L)
    (hl.comp _) (τ := 2 * s.J⁻¹ ^ 5) fun A => by
      have a := hL {a | ((), (a : ZMod _)) ∈ A}
      have b := AuxNs325.aux_le_lem_7304 E (aux_sym_4713 _ (aux_decl_140 z 0)) fun c => ((), c) ∈ A
      rw [← exp_finset_mem_lem_3 z0 0] at a
      rw [AuxNs325.aux_eq_lem_14091 hE (AuxNs325.aux_lem_29309 hE.1) fun _ c => ((), c) ∈ A] at b
      simp only [aux_sym_4713, aux_decl_140, Set.mem_setOf_eq] at a b hτ ⊢
      linarith [(abs_le.1 a).2, (abs_le.1 b).1]).imp fun _ h => ⟨h.1, h.2.2⟩
theorem AuxNs131.conj {J z : ℝ} {L L' : aux_sym_1797 → ℤ} (h : AuxNs131 J z L) (h' : AuxNs131 J z L') :
    ∃ g : auxDef_4947, aux_sym_297 (fun ω => aux_decl_574 g L ω ≠ L' ω) ≤ 2 * J⁻¹ ^ 5 := by
  obtain ⟨hL, h₁⟩ := aux_iff_lem_2029.1 h
  obtain ⟨hL', h₂⟩ := aux_iff_lem_2029.1 h'
  exact (AuxNs325.aux_le_lem_9096 (AuxNs325.aux_lem_10750 ()) hL' hL (τ := 2 * J⁻¹ ^ 5) fun A => by
    have a := h₁ {a | ((), a) ∈ A}
    have b := h₂ {a | ((), a) ∈ A}
    simp only [Set.mem_setOf_eq] at a b ⊢
    linarith [(abs_le.1 a).1, (abs_le.1 b).2]).imp fun _ h => h.2
def expDef_26 (z : ℝ) : ℕ := ⌊Real.exp (z / 2)⌋₊
theorem eventually_log_le_lem (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in aux_decl_282, ∀ (z : ℝ) (l l' : ℕ),
    30 * s.AuxNs4597 n C₀ ≤ z →
    expDef_77 (z / 2 + s.AuxNs4597 n C₀) l ≠ expDef_77 (z - Real.log (expDef_26 z)) l' →
    let X := aux_decl_140 (z / 2 + s.AuxNs4597 n C₀) l
    let Y := aux_decl_140 (z - Real.log (expDef_26 z)) l'
    let L := fun ω => X ω + expDef_26 z * Y ω
    AuxNs131 s.J z L ∧
    (∀ v : ℤ, |(v : ℝ)| ≤ s.lam → ∃ g : auxDef_4947,
      aux_sym_297 (fun ω => aux_decl_574 g (aux_sym_352 X Y) ω ≠ (X ω + v * Y ω, Y ω)) ≤ s.J⁻¹ ^ 5) ∧
    ∀ p : aux_sym_4191 C₀ s.J, ∃ E : aux_sym_1797 → ZMod ((p.1 : ℕ) ^ n), AuxNs2909 E ∧ Indep E L ∧
      aux_sym_297 (fun ω => E ω ≠ aux_sym_4713 _ Y ω) ≤ s.J⁻¹ ^ 5 := by
  filter_upwards [eventually_le_lem_16 n h, eventually_le_lem_39 n h, eventually_lem_13] with s hb hD ⟨t2, aux_sym_4070, h_step_25173⟩ z l l' hz aux_sym_8036
  intro X Y L
  have aux_sym_2033 : (2 : ℝ) ≤ s.J := by linarith
  have h_step_8576 : (2 : ℝ) ≤ s.J ^ 20 := aux_sym_2033.trans (le_self_pow₀ (by linarith) (by norm_num))
  have h_step_53580 : s.J ^ 15 ≤ s.J ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have aux_sym_9577 : (0 : ℝ) < s.aux_sym_363 n C₀ := by linarith [hb.1]
  have aux_sym_1682 : Real.exp (s.AuxNs4597 n C₀) = s.aux_sym_363 n C₀ := Real.exp_log aux_sym_9577
  have hx2 : Real.exp (z / 2) ^ 2 = Real.exp z := by rw [← Real.exp_nat_mul]; ring_nf
  have h_step_14152 : (s.aux_sym_363 n C₀ : ℝ) ^ 2 ≤ Real.exp (z / 2) := by
    rw [← aux_sym_1682, ← Real.exp_nat_mul]; exact Real.exp_le_exp.2 (by push_cast; linarith [hD.1])
  have : NeZero (expDef_26 z) := ⟨(Nat.floor_pos.2 (by nlinarith)).ne'⟩
  obtain ⟨k, hk⟩ : ∃ k, (2 * ⌊Real.exp (z / 2 + s.AuxNs4597 n C₀)⌋₊ + 1) / expDef_26 z = k := ⟨_, rfl⟩
  obtain ⟨⟨A1, aux_sym_10729, h₁, h₂⟩, aux_sym_825, f1, f2, aux_sym_2616, aux_sym_9157⟩ := AuxNs325.aux_le_lem_9528 (D := s.aux_sym_363 n C₀) (Q := expDef_26 z)
    (B := ⌊Real.exp (z - Real.log (expDef_26 z))⌋₊) (M := ⌊Real.exp z⌋₊) (by linarith [hb.1]) h_step_14152
    (by rw [Real.exp_add, aux_sym_1682]) rfl
    (by rw [Real.exp_sub, Real.exp_log (Nat.cast_pos.2 (NeZero.pos _)), hx2]) (by rw [hx2]) hk
  have : NeZero k := ⟨Nat.one_le_iff_ne_zero.1 ((Nat.one_le_cast (α := ℝ)).1 (by linarith [hb.1]))⟩
  have hu := aux_sym_3104.2
    ⟨AuxNs325.aux_lem_11655 (by omega) l, AuxNs325.aux_lem_11655 (by omega) l', AuxNs325.aux_lem_18645 aux_sym_8036⟩
  have s1 := (aux_lem_12409 aux_sym_2033 zero_le_one (q := s.aux_sym_363 n C₀) (by linarith [hb.1]) aux_sym_9577).2
  have d0 : 0 ≤ 1 / (s.aux_sym_363 n C₀ : ℝ) := one_div_nonneg.2 aux_sym_9577.le
  simp only [div_eq_mul_inv] at f1 f2 aux_sym_2616 aux_sym_9157 s1 d0
  refine ⟨aux_iff_lem_2029.2 ⟨AuxNs325.aux_sym_9630 (aux_lem_12930 _ l) (aux_lem_12930 _ l') fun a b => a + expDef_26 z * b,
    fun S => (AuxNs325.finset_le_lem_34 hk hu h₁ h₂ S).trans ?_⟩, fun v aux_sym_6589 => ?_, fun p => ?_⟩
  · simp only [div_eq_mul_inv]
    linarith
  · obtain ⟨g, hg⟩ := AuxNs325.aux_le_lem_6932 hu v
    have s2 := (aux_lem_12409 aux_sym_2033 (by linarith : (0 : ℝ) ≤ s.J) (q := s.aux_sym_363 n C₀)
      (by nlinarith [pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ s.J) (by norm_num : 16 ≤ 20),
                hb.1]) aux_sym_9577).2
    have := mul_le_mul (aux_sym_6589.trans h_step_25173) aux_sym_9157 (by positivity) (by linarith)
    refine ⟨g, hg.trans ?_⟩
    simp only [div_eq_mul_inv, mul_assoc] at this s2 ⊢
    linarith
  · have m0 := Nat.cast_nonneg (α := ℝ) ((p.1 : ℕ) ^ n)
    have aux_sym_7098 := (aux_lem_12409 aux_sym_2033 m0 (q := s.aux_sym_363 n C₀)
      (by nlinarith [hb.2 p, mul_le_mul_of_nonneg_left h_step_53580 m0]) aux_sym_9577).2
    obtain ⟨E, hE, hi, hτ⟩ := AuxNs325.zmod_le_lem_5 hk
      ((Nat.cast_le (α := ℝ)).1 (by nlinarith [hb.2 p, mul_le_mul_of_nonneg_left h_step_8576 m0])) hu
    refine ⟨E, hE, hi, hτ.trans ?_⟩
    have := div_le_div_of_nonneg_left m0 (by linarith) aux_sym_825
    rw [div_div_eq_mul_div] at this
    simp only [div_eq_mul_inv] at this aux_sym_7098 ⊢
    linarith
end aux_sym_4249.aux_sym_1256
