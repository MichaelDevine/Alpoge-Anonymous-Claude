module

public import Proofs.Measure.MeasurePrimeEventually2
public import Proofs.General.AuxModule58
import Proofs.ZMod.ZmodFinsetCardLe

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
    (((Finset.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋).filter (· ∈ A)).card : ℝ) / (2 * ⌊Real.exp z⌋ + 1)| ≤ J⁻¹ ^ 5
def aux_decl_140 (z : ℝ) (l : ℕ) : aux_sym_1797 → ℤ := fun ω => aux_sym_1850 (aux_sym_271 (2 * ⌊Real.exp z⌋₊ + 1) l) ω - ⌊Real.exp z⌋₊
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
theorem aux_sym_4795 [NeZero q] [NeZero q'] (h : 2 ≤ q) (h' : 2 ≤ q') : AuxNs2909 (aux_sym_352 B.X B.Y) :=
  aux_sym_3104.2 ⟨AuxNs325.aux_lem_11655 h _, AuxNs325.aux_lem_11655 h' _, AuxNs325.aux_lem_18645 B.ne⟩
theorem aux_lem_31701 (h : 2 ≤ q) (h' : 2 ≤ q') : auxDef_10189 (aux_sym_352 B.X B.Y) (aux_sym_9859 B.I) ∧ auxDef_10189 (aux_sym_9859 B.I) (aux_sym_352 B.X B.Y) := by
  have : NeZero q := ⟨by omega⟩
  have : NeZero q' := ⟨by omega⟩
  refine ⟨fun ω ω' e => Prod.ext ?_ ?_, fun ω ω' e => funext fun ⟨n, hn⟩ => ?_⟩
  · exact congrArg (AuxNs325.aux_sym_2394 h _) (congrFun e ⟨aux_sym_225 q B.aux_sym_7812, by simp⟩)
  · exact congrArg (AuxNs325.aux_sym_2394 h' _) (congrFun e ⟨aux_sym_225 q' B.aux_sym_4378, by simp⟩)
  · rcases Finset.mem_insert.1 hn with rfl | hn
    · exact (AuxNs325.aux_sym_2394 h _).injective (congrArg Prod.fst e)
    · obtain rfl := Finset.mem_singleton.1 hn
      exact (AuxNs325.aux_sym_2394 h' _).injective (congrArg Prod.snd e)
end Box
set_option linter.unusedVariables false in
theorem aux_lem_2581 {q q' : ℕ} (h : 2 ≤ q) (h' : 2 ≤ q') {aux_sym_7812 aux_sym_4378 : ℕ} (ne : aux_sym_225 q aux_sym_7812 ≠ aux_sym_225 q' aux_sym_4378) :
    ∃ B : Box q q', B.aux_sym_7812 = aux_sym_7812 ∧ B.aux_sym_4378 = aux_sym_4378 :=
  have : NeZero q := ⟨by omega⟩
  ⟨⟨aux_sym_7812, aux_sym_4378, ne, fun v => AuxNs325.auxDef_5217 h ne v, fun v v' => by rw [Nat.cast_add, AuxNs325.aux_eq_lem_12679],
    fun v => AuxNs325.aux_lem_15254 h ne v, fun v => AuxNs325.aux_eq_lem_15664 h ne v,
    fun v => AuxNs325.aux_eq_lem_6458 h ne v⟩, rfl, rfl⟩
theorem exists_of_finset_lem_3 (q : ℕ) (I : Finset aux_sym_247) : ∃ l, aux_sym_225 q l ∉ I := by
  obtain ⟨l, hl⟩ := Infinite.exists_notMem_finset (I.image Prod.snd)
  exact ⟨l, fun h => hl (Finset.mem_image_of_mem Prod.snd h)⟩
theorem finset_lem_55 (q l : ℕ) : DependsOn (aux_sym_271 q l) (({aux_sym_225 q l} : Finset aux_sym_247) : Set aux_sym_247) :=
  AuxNs325.finset_lem_55 q l
theorem eq_of_finset_lem_15 (q l : ℕ) (I : Finset aux_sym_247) :
    ∃ (g : auxDef_4947) (l' : ℕ), aux_sym_225 q l' ∉ I ∧ aux_decl_574 g (aux_sym_271 q l) = aux_sym_271 q l' := by
  obtain ⟨g, I', hd, τ, hg, -, hI, -⟩ := finset_exists_lem_3 {aux_sym_225 q l} I
  refine ⟨g, τ (q - 2) l, fun h => Finset.disjoint_left.1 hd ?_ (Finset.mem_union_right _ h), ?_⟩
  · exact hI ▸ Finset.mem_image_of_mem (auxDef_1269 τ) (Finset.mem_singleton_self (aux_sym_225 q l))
  · rw [aux_decl_574, hg]
    rfl

theorem finset_le_lem_22 [Fintype Γ] {Z : aux_sym_1797 → Δ} {V E₀ : aux_sym_1797 → Γ} (hV : Loc V) (h₀ : AuxNs2909 E₀) (hi : Indep E₀ Z)
    (I : Finset aux_sym_247) : ∃ (E : aux_sym_1797 → Γ) (U : Finset aux_sym_247), Disjoint I U ∧ AuxNs2909 E ∧ Indep E Z ∧
      aux_sym_297 (fun ω => E ω ≠ V ω) ≤ aux_sym_297 (fun ω => E₀ ω ≠ V ω) ∧ auxDef_10189 E (aux_sym_352 (aux_sym_352 Z V) (aux_sym_9859 U)) :=
  AuxNs325.finset_le_lem_22 hV h₀ hi I
theorem aux_sym_7357.aux_decl_574 {s : Sc} {m : ℕ} [NeZero m] {E : aux_sym_1797 → ZMod m} {V : aux_sym_1797 → ℤ} (h : aux_sym_7357 s E V) (hV : Loc V) (g : auxDef_4947) :
    aux_sym_7357 s (aux_decl_574 g E) (aux_decl_574 g V) :=
  ⟨h.1.aux_decl_574 g, (aux_eq_lem_7317 g (AuxNs325.aux_sym_9630 h.1.1 hV fun e v => e ≠ (v : ZMod m))).trans_le h.2⟩
theorem aux_le_lem_4354 {q : ℕ} [NeZero q] {X : aux_sym_1797 → ZMod q} {V : aux_sym_1797 → ℤ} (hX : AuxNs2909 X) (hi : Indep X V) {m : ℝ}
    (hm : ∀ ω, |(V ω : ℝ)| ≤ m) : aux_sym_297 (fun ω => aux_sym_1850 (aux_sym_76 X V) ω ≠ aux_sym_1850 X ω + V ω) ≤ m / q :=
  AuxNs325.aux_le_lem_4354 hX hi hm
theorem aux_lem_18055 {q m : ℕ} [NeZero q] [NeZero m] (hm : m ≤ q) {X : aux_sym_1797 → ZMod q} {Z : aux_sym_1797 → Δ} (hX : AuxNs2909 X)
    (hi : Indep X Z) : ∃ (E : aux_sym_1797 → ZMod m) (Q : aux_sym_1797 → Fin (q / m)), AuxNs2909 (aux_sym_352 E Q) ∧ Indep (aux_sym_352 E Q) Z ∧
      aux_sym_297 (fun ω => aux_sym_1850 X ω ≠ aux_sym_1850 E ω + m * (Q ω : ℕ)) ≤ m / q := by
  have : NeZero (q / m) := ⟨(Nat.div_pos hm (NeZero.pos m)).ne'⟩
  obtain ⟨E, K, hE, h_step_53596, hτ⟩ := AuxNs325.aux_lem_16472 (m := m) rfl hX hi
  exact ⟨E, fun ω => (AuxNs325.zmodDef_169 _).symm (K ω),
    hE.comp (aux_lem_18682 ((Equiv.refl _).prodCongr (AuxNs325.zmodDef_169 _).symm)),
    AuxNs325.aux_lem_28188 h_step_53596 fun _ _ e => congrArg (Prod.map id (AuxNs325.zmodDef_169 _).symm) e, hτ⟩
private theorem eventually_le_lem_16 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in aux_decl_282, s.J ^ 20 ≤ s.aux_sym_363 n C₀ ∧
    ∀ p : aux_sym_4191 C₀ s.J, (((p.1 : ℕ) ^ n : ℕ) : ℝ) * s.J ^ 20 ≤ s.aux_sym_363 n C₀ := by
  filter_upwards [eventually_le_lem_39 n h, eventually_le_lem_14 1] with s hs aux_sym_5952
  have h1 : 1 ≤ 2 * s.J ^ C₀ := by linarith [one_le_pow₀ (n := C₀) aux_sym_5952]
  refine ⟨le_trans (le_mul_of_one_le_left (by positivity) (one_le_pow₀ h1)) hs.2.2, fun p => le_trans ?_ hs.2.2⟩
  push_cast
  gcongr
  exact (pow_le_pow_left₀ (by positivity) p.2.2 n).trans (pow_le_pow_right₀ h1 (by omega))
private theorem aux_lem_12409 {J a q : ℝ} (aux_sym_5952 : 2 ≤ J) (ha : 0 ≤ a) (h : a * J ^ 15 ≤ q) (hq : 0 < q) :
    a ≤ q ∧ 64 * (a / q) ≤ J⁻¹ ^ 5 := by
  have h_step_42554 : (64 : ℝ) ≤ J ^ 10 := le_trans (by norm_num) (pow_le_pow_left₀ zero_le_two aux_sym_5952 10)
  refine ⟨(le_mul_of_one_le_right ha (one_le_pow₀ (by linarith))).trans h, ?_⟩
  rw [inv_pow, ← mul_div_assoc, ← one_div, div_le_div_iff₀ hq (by positivity), one_mul]
  calc 64 * a * J ^ 5 ≤ J ^ 10 * a * J ^ 5 := by gcongr
    _ = a * J ^ 15 := by ring
    _ ≤ q := h
private theorem zmod_eventually_lem (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in aux_decl_282, ∀ (q : ℕ) [NeZero q] (X : aux_sym_1797 → ZMod q)
    (c : ℤ), s.aux_sym_363 n C₀ ≤ q → AuxNs2909 X → ∀ p : aux_sym_4191 C₀ s.J, ∃ E : aux_sym_1797 → ZMod ((p.1 : ℕ) ^ n), AuxNs2909 E ∧
      aux_sym_297 (fun ω => E ω ≠ aux_sym_4713 _ (fun ω => aux_sym_1850 X ω - c) ω) ≤ s.J⁻¹ ^ 5 := by
  filter_upwards [eventually_le_lem_16 n h, eventually_le_lem_14 2] with s hs aux_sym_5952 q _ X c hq hX p
  have hq' : (s.aux_sym_363 n C₀ : ℝ) ≤ q := by exact_mod_cast hq
  have h_step_8262 : s.J ^ 15 ≤ s.J ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
  obtain ⟨hm, hτ⟩ := aux_lem_12409 aux_sym_5952 (Nat.cast_nonneg ((p.1 : ℕ) ^ n)) (q := q)
    (le_trans (by gcongr) ((hs.2 p).trans hq')) (by exact_mod_cast NeZero.pos q)
  obtain ⟨E, hE, -, h_step_42058⟩ := AuxNs325.aux_lem_8555 (Nat.cast_le.1 hm) hX (AuxNs325.aux_lem_29309 hX.1)
  refine ⟨fun ω => E ω - c, hE.comp (aux_lem_18682 (Equiv.subRight (c : ZMod ((p.1 : ℕ) ^ n)))),
    (AuxNs325.aux_le_lem_3536 h_step_42058 fun ω e => by simp [aux_sym_4713, aux_sym_1850, e]).trans ?_⟩
  linarith [(by positivity : 0 ≤ (((p.1 : ℕ) ^ n : ℕ) : ℝ) / q)]
theorem zmod_eventually_le_lem_11 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in aux_decl_282, ∀ (q : ℕ) [NeZero q] (X : aux_sym_1797 → ZMod q),
    s.aux_sym_363 n C₀ ≤ q → AuxNs2909 X → AuxNs2627 s n C₀ (aux_sym_1850 X) := by
  filter_upwards [zmod_eventually_lem n h, eventually_le_lem_14 0] with s hs aux_sym_5952 q _ X hq hX
  refine ⟨hX.1.comp fun x => (x.val : ℤ), fun p => ?_⟩
  obtain ⟨E, hE, hτ⟩ := hs q X 0 hq hX p
  simp only [sub_zero] at hτ
  exact ⟨E, hE, hτ.trans (le_mul_of_one_le_left (by positivity) one_le_two)⟩
theorem AuxNs2627.hat : ∀ᶠ s : Sc in aux_decl_282, ∀ {n C₀ : ℕ} {V : aux_sym_1797 → ℤ}, AuxNs2627 s n C₀ V → ∀ p : aux_sym_4191 C₀ s.J,
    ∃ E : aux_sym_1797 → ZMod ((p.1 : ℕ) ^ n), aux_sym_7357 s E V := by
  filter_upwards [eventually_le_lem_14 2] with s aux_sym_5952 n C₀ V hV p
  obtain ⟨E, hE, hτ⟩ := hV.2 p
  refine ⟨E, hE, hτ.trans ?_⟩
  calc 2 * s.J⁻¹ ^ 5 ≤ s.J * s.J⁻¹ ^ 5 := by gcongr
    _ = s.J⁻¹ ^ 4 := by field_simp
theorem eventually_le_lem_22 (c : ℕ) : ∀ᶠ s : Sc in aux_decl_282, ∀ τ N : ℝ, 0 ≤ τ → τ ≤ s.J⁻¹ ^ 3 → N ≤ s.J →
    s.lam ^ c * √(Real.binEntropy τ + τ * N) ≤ s.aux_sym_1530 c := by
  filter_upwards [eventually_le_lem_51 3 (4 * c), eventually_le_lem_14 1, eventually_le_lem_19 1] with s hc aux_sym_5952 hl τ N h0 hτ hN
  have h_step_35628 : 0 < s.J := by linarith
  have hi : s.J⁻¹ ≤ 1 := inv_le_one_of_one_le₀ aux_sym_5952
  have h32 : s.J⁻¹ ^ 3 ≤ s.J⁻¹ ^ 2 := pow_le_pow_of_le_one (by positivity) hi (by norm_num)
  have hH : Real.binEntropy τ ≤ 2 * s.J⁻¹ :=
    (AuxNs325.aux_le_lem_9512 h0 (hτ.trans (pow_le_one₀ (by positivity) hi))).trans
      (by gcongr; exact Real.sqrt_le_iff.2 ⟨by positivity, hτ.trans h32⟩)
  have h_step_42157 : τ * N ≤ s.J⁻¹ :=
    calc τ * N ≤ τ * s.J := by gcongr
      _ ≤ s.J⁻¹ ^ 2 * s.J := by gcongr; exact hτ.trans h32
      _ = s.J⁻¹ := by field_simp
  have hsq : √(Real.binEntropy τ + τ * N) ≤ s.lam⁻¹ ^ (2 * c) := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, le_trans (show _ ≤ 3 * s.J⁻¹ by linarith) ?_⟩
    rw [← pow_mul, inv_pow, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ h_step_35628 (by positivity), one_mul,
      show 2 * c * 2 = 4 * c by ring]
    exact hc
  calc s.lam ^ c * √(Real.binEntropy τ + τ * N) ≤ s.lam ^ c * s.lam⁻¹ ^ (2 * c) := by gcongr
    _ = s.aux_sym_1530 c := by rw [Sc.aux_sym_1530, two_mul, pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by positivity)]; simp

theorem AuxNs131.aux_decl_367 {J z : ℝ} {L : aux_sym_1797 → ℤ} (h : AuxNs131 J z L) : Loc L :=
  let ⟨I, hI, _⟩ := h
  ⟨I, iff_of_finset_lem_54.2 hI⟩
open Classical in
private theorem aux_iff_lem_2029 {J z : ℝ} {L : aux_sym_1797 → ℤ} : AuxNs131 J z L ↔ Loc L ∧ ∀ A : Set ℤ, |aux_sym_297 (fun ω => L ω ∈ A) -
    𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊, if a ∈ A then (1 : ℝ) else 0| ≤ J⁻¹ ^ 5 := by
  have box : ∀ A : Set ℤ, (𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊, if a ∈ A then (1 : ℝ) else 0) =
      (((Finset.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋).filter (· ∈ A)).card : ℝ) / (2 * ⌊Real.exp z⌋ + 1) := fun A => by
    have c : (Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊).card = 2 * ⌊Real.exp z⌋₊ + 1 := by
      rw [Int.card_Icc]; omega
    rw [Finset.expect_eq_sum_div_card, Finset.sum_boole, c, ← Int.natCast_floor_eq_floor (Real.exp_pos z).le]
    push_cast
    rfl
  have count : ∀ {I : Finset aux_sym_247}, DependsOn L (I : Set aux_sym_247) → ∀ A : Set ℤ,
      aux_sym_297 (fun ω => L ω ∈ A) = finsetDef_295 I fun ω => L ω ∈ A := fun hI A => eq_of_finset_lem_196 fun _ _ e => by rw [hI e]
  simp only [box]
  exact ⟨fun ⟨I, hI, h⟩ => ⟨⟨I, iff_of_finset_lem_54.2 hI⟩, fun A => count (iff_of_finset_lem_54.2 hI) A ▸ h A⟩,
    fun ⟨⟨I, hI⟩, h⟩ => ⟨I, iff_of_finset_lem_54.1 hI, fun A => count hI A ▸ h A⟩⟩
private theorem aux_le_lem_3984 {z : ℝ} (hz : 0 ≤ z) : 2 ≤ 2 * ⌊Real.exp z⌋₊ + 1 := by
  have : 1 ≤ ⌊Real.exp z⌋₊ := Nat.le_floor (by simpa using hz)
  omega
open Classical in
private theorem exp_finset_mem_lem_3 {z : ℝ} (hz : 0 ≤ z) (l : ℕ) (A : Set ℤ) : aux_sym_297 (fun ω => aux_decl_140 z l ω ∈ A) =
    𝔼 a ∈ Finset.Icc (-⌊Real.exp z⌋₊ : ℤ) ⌊Real.exp z⌋₊, if a ∈ A then (1 : ℝ) else 0 := by
  have hX := AuxNs325.aux_lem_11655 (aux_le_lem_3984 hz) l
  refine (AuxNs325.aux_eq_lem_7618 hX fun x => (x.val : ℤ) + -⌊Real.exp z⌋₊ ∈ A).trans
    ((AuxNs325.zmod_finset_eq_lem_7 _ _ fun a => if a ∈ A then (1 : ℝ) else 0).trans (Finset.expect_congr ?_ fun _ _ => rfl))
  ext a
  rw [Finset.mem_Ico, Finset.mem_Icc]
  omega
private theorem aux_lem_12930 (z : ℝ) (l : ℕ) : Loc (aux_decl_140 z l) :=
  Loc.comp ⟨_, finset_lem_55 _ l⟩ fun x : ZMod (2 * ⌊Real.exp z⌋₊ + 1) => (x.val : ℤ) - ⌊Real.exp z⌋₊
theorem aux_lem_12322 {J z : ℝ} (aux_sym_5952 : 0 ≤ J) (hz : 0 ≤ z) (l : ℕ) : AuxNs131 J z (aux_decl_140 z l) :=
  aux_iff_lem_2029.2 ⟨aux_lem_12930 z l, fun A => by rw [exp_finset_mem_lem_3 hz, sub_self, abs_zero]; positivity⟩
set_option linter.unusedVariables false in
theorem aux_lem_20220 {z : ℝ} (hz : 0 ≤ z) (l : ℕ) (ω : aux_sym_1797) : |(aux_decl_140 z l ω : ℝ)| ≤ Real.exp z := by
  have hlt := ZMod.val_lt (aux_sym_271 (2 * ⌊Real.exp z⌋₊ + 1) l ω)
  have hb : |aux_decl_140 z l ω| ≤ ⌊Real.exp z⌋₊ := by
    rw [aux_decl_140, aux_sym_1850, abs_le]
    omega
  exact le_trans (by exact_mod_cast hb) (Nat.floor_le (Real.exp_pos z).le)
theorem finset_lem_14 (z : ℝ) (l : ℕ) : DependsOn (aux_decl_140 z l) (({expDef_77 z l} : Finset aux_sym_247) : Set aux_sym_247) :=
  fun _ _ e => by simp only [aux_decl_140, aux_sym_1850, finset_lem_55 _ l e]
theorem AuxNs131.aux_sym_1480 (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in aux_decl_282, ∀ (z : ℝ) (L : aux_sym_1797 → ℤ),
    s.AuxNs4597 n C₀ ≤ z → AuxNs131 s.J z L → AuxNs2627 s n C₀ L := by
  filter_upwards [zmod_eventually_lem n h, eventually_le_lem_39 n h, aux_lem_1510 1] with s hs hD ht z L hz hL
  have h_step_18726 : 0 ≤ z := by linarith [hD.1]
  refine ⟨hL.aux_decl_367, fun p => ?_⟩
  have hq : s.aux_sym_363 n C₀ ≤ 2 * ⌊Real.exp z⌋₊ + 1 := by
    have : s.aux_sym_363 n C₀ ≤ ⌊Real.exp z⌋₊ :=
      Nat.le_floor ((Real.le_exp_log _).trans (Real.exp_le_exp.2 hz))
    omega
  obtain ⟨E, hE, hτ⟩ := hs _ _ ⌊Real.exp z⌋₊ hq (AuxNs325.aux_lem_11655 (aux_le_lem_3984 h_step_18726) 0) p
  obtain ⟨I, hI, hI'⟩ := AuxNs325.aux_lem_6477 (aux_lem_12930 z 0) hL.aux_decl_367
  obtain ⟨g, -, hg⟩ := le_of_finset_lem_128 hI hI' (ε := s.J⁻¹ ^ 5) fun A => by
    rw [exp_finset_mem_lem_3 h_step_18726]
    exact (abs_sub_le_iff.1 ((aux_iff_lem_2029.1 hL).2 A)).2
  replace hτ := (aux_eq_lem_7317 g (AuxNs325.aux_sym_9630 hE.1 (aux_lem_12930 z 0) fun e v => e ≠ (v : ZMod _))).trans_le hτ
  refine ⟨aux_decl_574 g E, hE.aux_decl_574 g, le_trans (AuxNs325.aux_le_lem_2945 fun ω h₁ h₂ => ?_) ((add_le_add hτ hg).trans_eq (by ring))⟩
  rw [aux_sym_4713, ← not_not.1 h₂]
  exact h₁
theorem AuxNs131.conj {J z : ℝ} {L L' : aux_sym_1797 → ℤ} (h : AuxNs131 J z L) (h' : AuxNs131 J z L') :
    ∃ g : auxDef_4947, aux_sym_297 (fun ω => aux_decl_574 g L ω ≠ L' ω) ≤ 2 * J⁻¹ ^ 5 := by
  obtain ⟨I, hI, hI'⟩ := AuxNs325.aux_lem_6477 h.aux_decl_367 h'.aux_decl_367
  obtain ⟨g, -, hg⟩ := le_of_finset_lem_128 hI hI' (ε := 2 * J⁻¹ ^ 5) fun A => by
    linarith [abs_sub_le_iff.1 ((aux_iff_lem_2029.1 h).2 A), abs_sub_le_iff.1 ((aux_iff_lem_2029.1 h').2 A)]
  exact ⟨g, hg⟩
def expDef_26 (z : ℝ) : ℕ := ⌊Real.exp (z / 2)⌋₊
theorem eventually_log_le_lem (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) : ∀ᶠ s : Sc in aux_decl_282, ∀ (z : ℝ) (l l' : ℕ), 30 * s.AuxNs4597 n C₀ ≤ z →
    expDef_77 (z / 2 + s.AuxNs4597 n C₀) l ≠ expDef_77 (z - Real.log (expDef_26 z)) l' →
    let X := aux_decl_140 (z / 2 + s.AuxNs4597 n C₀) l
    let Y := aux_decl_140 (z - Real.log (expDef_26 z)) l'
    let L := fun ω => X ω + expDef_26 z * Y ω
    AuxNs131 s.J z L ∧
    (∀ v : ℤ, |(v : ℝ)| ≤ s.lam → ∃ g : auxDef_4947,
      aux_sym_297 (fun ω => aux_decl_574 g (aux_sym_352 X Y) ω ≠ (X ω + v * Y ω, Y ω)) ≤ s.J⁻¹ ^ 5) ∧
    ∀ p : aux_sym_4191 C₀ s.J, ∃ E : aux_sym_1797 → ZMod ((p.1 : ℕ) ^ n), AuxNs2909 E ∧ Indep E L ∧
      aux_sym_297 (fun ω => E ω ≠ aux_sym_4713 _ Y ω) ≤ s.J⁻¹ ^ 5 := by
  filter_upwards [eventually_le_lem_16 n h, eventually_le_lem_14 2, eventually_lem_13] with s hs aux_sym_5952 hpos z l l' hz ne X Y L
  set D : ℝ := (s.aux_sym_363 n C₀ : ℝ)
  have h_step_8262 : ∀ a : ℝ, a ≤ s.J ^ 5 → a * s.J ^ 15 ≤ D := fun a ha =>
    le_trans (by rw [show 20 = 5 + 15 from rfl, pow_add]; gcongr) hs.1
  have h_step_39318 : s.J ≤ s.J ^ 5 := le_self_pow₀ (by linarith) (by norm_num)
  have hD : 2 ≤ D := (aux_sym_5952.trans (le_self_pow₀ (by linarith) (by norm_num))).trans hs.1
  have hD0 : 0 < D := by linarith
  have aux_sym_1682 : Real.exp (s.AuxNs4597 n C₀) = D := Real.exp_log hD0
  have hΔ : 0 ≤ s.AuxNs4597 n C₀ := Real.log_nonneg (by linarith)
  have hx : D ^ 2 ≤ Real.exp (z / 2) := by
    rw [← aux_sym_1682, ← Real.exp_nat_mul]
    exact Real.exp_le_exp.2 (by push_cast; linarith)
  have hQ : 0 < expDef_26 z := Nat.floor_pos.2 (Real.one_le_exp (by linarith))
  have aux_sym_3994 : Real.exp z = Real.exp (z / 2) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  obtain ⟨⟨hA, hB, hM₁, hM₂⟩, hk, e₁, e₂, e₃, e₄⟩ := AuxNs325.aux_le_lem_9528 hD hx (A := ⌊Real.exp (z / 2 + s.AuxNs4597 n C₀)⌋₊)
    (B := ⌊Real.exp (z - Real.log (expDef_26 z))⌋₊) (Q := expDef_26 z) (M := ⌊Real.exp z⌋₊) (by rw [Real.exp_add, aux_sym_1682]) rfl
    (by rw [Real.exp_sub, Real.exp_log (by exact_mod_cast hQ), aux_sym_3994]) (by rw [aux_sym_3994]) rfl
  have : NeZero (expDef_26 z) := ⟨hQ.ne'⟩
  have : NeZero ((2 * ⌊Real.exp (z / 2 + s.AuxNs4597 n C₀)⌋₊ + 1) / expDef_26 z) := ⟨fun e => by
    rw [e, Nat.cast_zero] at hk
    linarith⟩
  have hXY := aux_sym_3104.2 ⟨AuxNs325.aux_lem_11655 (l := l) (by omega), AuxNs325.aux_lem_11655 (l := l') (by omega),
    AuxNs325.aux_lem_18645 ne⟩
  have small := (aux_lem_12409 aux_sym_5952 zero_le_one (h_step_8262 1 (by linarith)) hD0).2
  have aux_sym_8197 : 6 / D = 6 * (1 / D) := by ring
  have h0 : 0 ≤ 1 / D := by positivity
  refine ⟨aux_iff_lem_2029.2 ⟨AuxNs325.aux_sym_9630 (aux_lem_12930 _ l) (aux_lem_12930 _ l') fun a b => a + expDef_26 z * b, fun A =>
    (AuxNs325.finset_le_lem_34 rfl hXY hM₁ hM₂ A).trans (by linarith)⟩, fun v aux_sym_6589 => ?_, fun p => ?_⟩
  · obtain ⟨g, hg⟩ := AuxNs325.aux_le_lem_6932 hXY v
    refine ⟨g, hg.trans ?_⟩
    have hv' := (aux_lem_12409 aux_sym_5952 (abs_nonneg (v : ℝ)) (h_step_8262 _ (by linarith [hpos.2.2])) hD0).2
    calc _ ≤ |(v : ℝ)| * (2 / D) := by rw [mul_div_assoc]; gcongr
      _ = 2 * (|(v : ℝ)| / D) := by ring
      _ ≤ _ := by linarith [(by positivity : 0 ≤ |(v : ℝ)| / D)]
  ·
    have hm : (((p.1 : ℕ) ^ n : ℕ) : ℝ) * 4 * s.J ^ 15 ≤ D := by
      refine le_trans ?_ (hs.2 p)
      rw [mul_assoc, show 20 = 5 + 15 from rfl, pow_add]
      gcongr
      exact le_trans (by norm_num) (pow_le_pow_left₀ zero_le_two aux_sym_5952 5)
    obtain ⟨hm₁, hm₂⟩ := aux_lem_12409 aux_sym_5952 (Nat.cast_nonneg ((p.1 : ℕ) ^ n)) (le_trans (by linarith) hk) (by linarith)
    obtain ⟨E, hE, hi, hτ⟩ := AuxNs325.zmod_le_lem_5 rfl (Nat.cast_le.1 hm₁) hXY
    have h_step_35628 : 0 ≤ s.J⁻¹ ^ 5 := by positivity
    exact ⟨E, hE, hi, hτ.trans (by linarith)⟩

end aux_sym_4249.aux_sym_1256
