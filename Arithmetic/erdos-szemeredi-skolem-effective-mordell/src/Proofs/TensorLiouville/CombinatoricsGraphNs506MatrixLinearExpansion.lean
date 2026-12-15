module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleDirectedConvexMeasureLe
public import Proofs.TensorLiouville.PlacedTensorLiouvilleTendsto26

@[expose] public section

open Filter Topology
noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphNs506
open ConvexMeasureNs2062
universe u

variable {I : Type} (𝒰 : Ultrafilter I) (L : I → Type u) [∀ i, CoreArithmeticExtendNs4 (L i)]

def MatrixLinearExpansionNs (a b : ∀ i, L i) : Prop := Tendsto (fun i => convexMeasureDef_34 (a i) (b i)) 𝒰 (𝓝 0)

variable {𝒰 L}

theorem MatrixLinearExpansionNs.core_arithmetic_le_lem_78 {a b : ∀ i, L i} {f : I → ℝ} (hf : Tendsto f 𝒰 (𝓝 0)) (h : ∀ i, convexMeasureDef_34 (a i) (b i) ≤ f i) :
    MatrixLinearExpansionNs 𝒰 L a b := squeeze_zero (fun _ => convex_measure_le_lem_3026 ..) h hf

theorem MatrixLinearExpansionNs.tensor_liouville_eq_lem_8 {a b : ∀ i, L i} (h : ∀ᶠ i in (𝒰 : Filter I), a i = b i) : MatrixLinearExpansionNs 𝒰 L a b :=
  tendsto_const_nhds.congr' (h.mono fun i hi => by simp only [hi, convex_measure_eq_zero_lem_548])

theorem MatrixLinearExpansionNs.symm {a b : ∀ i, L i} (h : MatrixLinearExpansionNs 𝒰 L a b) : MatrixLinearExpansionNs 𝒰 L b a := .core_arithmetic_le_lem_78 h fun _ => (convex_measure_le_lem_2826 ..).le

theorem MatrixLinearExpansionNs.trans {a b c : ∀ i, L i} (h : MatrixLinearExpansionNs 𝒰 L a b) (h' : MatrixLinearExpansionNs 𝒰 L b c) : MatrixLinearExpansionNs 𝒰 L a c :=
  .core_arithmetic_le_lem_78 (by simpa using Tendsto.add h h') fun i => convex_measure_eq_zero_lem_780 _ (b i) _

theorem MatrixLinearExpansionNs.abs_eq_lem_14 {a a' b b' : ∀ i, L i} (h : MatrixLinearExpansionNs 𝒰 L a a') (h' : MatrixLinearExpansionNs 𝒰 L b b') : MatrixLinearExpansionNs 𝒰 L (a ⊔ b) (a' ⊔ b') := by
  have h₁ : MatrixLinearExpansionNs 𝒰 L (a ⊔ b) (a' ⊔ b) := .core_arithmetic_le_lem_78 h fun _ => convex_measure_le_lem_3904 ..
  have h₂ : MatrixLinearExpansionNs 𝒰 L (b ⊔ a') (b' ⊔ a') := .core_arithmetic_le_lem_78 h' fun _ => convex_measure_le_lem_3904 ..
  rw [sup_comm b, sup_comm b'] at h₂
  exact h₁.trans h₂

theorem MatrixLinearExpansionNs.convex_measure_prop_lem_8 {a a' b b' : ∀ i, L i} (h : MatrixLinearExpansionNs 𝒰 L a a') (h' : MatrixLinearExpansionNs 𝒰 L b b') : MatrixLinearExpansionNs 𝒰 L (a ⊓ b) (a' ⊓ b') := by
  have h₁ : MatrixLinearExpansionNs 𝒰 L (a ⊓ b) (a' ⊓ b) := .core_arithmetic_le_lem_78 h fun _ => mono_le_lem_122 ..
  have h₂ : MatrixLinearExpansionNs 𝒰 L (b ⊓ a') (b' ⊓ a') := .core_arithmetic_le_lem_78 h' fun _ => mono_le_lem_122 ..
  rw [inf_comm b, inf_comm b'] at h₂
  exact h₁.trans h₂

variable (𝒰 L)

def IsTensorLiouvilleEqPred22 : Setoid (∀ i, L i) := ⟨MatrixLinearExpansionNs 𝒰 L, fun _ => .tensor_liouville_eq_lem_8 (.of_forall fun _ => rfl), .symm, .trans⟩

def TensorLiouvilleNs176 : Type u := Quotient (IsTensorLiouvilleEqPred22 𝒰 L)

variable {L}

def TensorLiouvilleNs176.mk (a : ∀ i, L i) : TensorLiouvilleNs176 𝒰 L := Quotient.mk (IsTensorLiouvilleEqPred22 𝒰 L) a

variable {𝒰}

theorem TensorLiouvilleNs176.surj_iff_lem_4 : Function.Surjective (TensorLiouvilleNs176.mk 𝒰 (L := L)) := Quotient.mk_surjective

theorem TensorLiouvilleNs176.tensor_liouville_iff_lem_72 {a b : ∀ i, L i} : TensorLiouvilleNs176.mk 𝒰 a = TensorLiouvilleNs176.mk 𝒰 b ↔ MatrixLinearExpansionNs 𝒰 L a b := Quotient.eq

instance : Max (TensorLiouvilleNs176 𝒰 L) := ⟨Quotient.map₂ (· ⊔ ·) fun _ _ h _ _ h' => MatrixLinearExpansionNs.abs_eq_lem_14 h h'⟩
instance : Min (TensorLiouvilleNs176 𝒰 L) := ⟨Quotient.map₂ (· ⊓ ·) fun _ _ h _ _ h' => MatrixLinearExpansionNs.convex_measure_prop_lem_8 h h'⟩

theorem TensorLiouvilleNs176.tensor_liouville_eq_lem_306 (a b : ∀ i, L i) : TensorLiouvilleNs176.mk 𝒰 (a ⊔ b) = TensorLiouvilleNs176.mk 𝒰 a ⊔ TensorLiouvilleNs176.mk 𝒰 b := rfl
theorem TensorLiouvilleNs176.tensor_liouville_eq_lem_918 (a b : ∀ i, L i) : TensorLiouvilleNs176.mk 𝒰 (a ⊓ b) = TensorLiouvilleNs176.mk 𝒰 a ⊓ TensorLiouvilleNs176.mk 𝒰 b := rfl

instance : Lattice (TensorLiouvilleNs176 𝒰 L) :=
  Lattice.mk'
    (TensorLiouvilleNs176.surj_iff_lem_4.forall₂.2 fun a b => congrArg (TensorLiouvilleNs176.mk 𝒰) (sup_comm a b))
    (TensorLiouvilleNs176.surj_iff_lem_4.forall₃.2 fun a b c => congrArg (TensorLiouvilleNs176.mk 𝒰) (sup_assoc a b c))
    (TensorLiouvilleNs176.surj_iff_lem_4.forall₂.2 fun a b => congrArg (TensorLiouvilleNs176.mk 𝒰) (inf_comm a b))
    (TensorLiouvilleNs176.surj_iff_lem_4.forall₃.2 fun a b c => congrArg (TensorLiouvilleNs176.mk 𝒰) (inf_assoc a b c))
    (TensorLiouvilleNs176.surj_iff_lem_4.forall₂.2 fun _ _ => congrArg (TensorLiouvilleNs176.mk 𝒰) sup_inf_self)
    (TensorLiouvilleNs176.surj_iff_lem_4.forall₂.2 fun _ _ => congrArg (TensorLiouvilleNs176.mk 𝒰) inf_sup_self)

variable (𝒰 L) in
def TensorLiouvilleNs176.IsSubmoduleIffPred : LatticeHom (∀ i, L i) (TensorLiouvilleNs176 𝒰 L) := ⟨⟨TensorLiouvilleNs176.mk 𝒰, TensorLiouvilleNs176.tensor_liouville_eq_lem_306⟩, TensorLiouvilleNs176.tensor_liouville_eq_lem_918⟩

theorem TensorLiouvilleNs176.mono_eventually_lem : Monotone (TensorLiouvilleNs176.mk 𝒰 (L := L)) := OrderHomClass.mono (TensorLiouvilleNs176.IsSubmoduleIffPred 𝒰 L)

theorem TensorLiouvilleNs176.tensor_liouville_le_lem_226 {a b : ∀ i, L i} (h : ∀ᶠ i in (𝒰 : Filter I), a i ≤ b i) :
    TensorLiouvilleNs176.mk 𝒰 a ≤ TensorLiouvilleNs176.mk 𝒰 b :=
  sup_eq_right.1 (TensorLiouvilleNs176.tensor_liouville_iff_lem_72.2 (.tensor_liouville_eq_lem_8 (h.mono fun _ hi => sup_eq_right.2 hi)))

instance : BoundedOrder (TensorLiouvilleNs176 𝒰 L) where
  top := TensorLiouvilleNs176.mk 𝒰 ⊤
  le_top := TensorLiouvilleNs176.surj_iff_lem_4.forall.2 fun _ => TensorLiouvilleNs176.mono_eventually_lem le_top
  bot := TensorLiouvilleNs176.mk 𝒰 ⊥
  bot_le := TensorLiouvilleNs176.surj_iff_lem_4.forall.2 fun _ => TensorLiouvilleNs176.mono_eventually_lem bot_le

theorem tensor_liouville_eventually_of_tendsto_mono_lem {a : ℕ → ∀ i, L i} (ha : Monotone a) {w : ℕ → ℝ}
    (hw : ∀ n, Tendsto (fun i => val (a n i)) 𝒰 (𝓝 (w n))) {M : ℝ} (hM : ∀ n, w n ≤ M) :
    ∃ b : ∀ i, L i, (∀ n, ∀ᶠ i in (𝒰 : Filter I), a n i ≤ b i) ∧
      ∀ k : ℕ, ∀ᶠ i in (𝒰 : Filter I), val (b i) ≤ M + 1 / (k + 1) := by
  obtain ⟨m, hm, hp⟩ := tensor_liouville_lt_lem_42 𝒰 (fun n i => val (a n i) < M + 1 / (n + 1)) fun n =>
    (hw n).eventually (gt_mem_nhds ((hM n).trans_lt (lt_add_of_pos_right _ Nat.one_div_pos_of_nat)))
  have hm' : ∀ n : ℕ, ∀ᶠ i in (𝒰 : Filter I), n < m i := fun n =>
    (hm (n + 1)).mono fun i hi => (Nat.cast_lt.2 n.lt_succ_self).trans_le hi
  refine ⟨fun i => ⨆ n : {n : ℕ // n < m i}, a n i, fun n => (hm' n).mono fun i hi => ?_,
    fun k => (hm' k).mono fun i hi => ?_⟩
  · exact le_iSup (fun n : {n : ℕ // n < m i} => a n i) ⟨n, hi⟩
  · have : Nonempty {n : ℕ // n < m i} := ⟨⟨k, hi⟩⟩
    have mono : Monotone fun n : {n : ℕ // n < m i} => a n i := fun _ _ h => ha h i
    refine (CoreArithmeticExtendNs4.convex_measure_eq_lem_2968 mono.directed_le).2 (Set.forall_mem_range.2 fun n => ?_)
    rcases le_total n.1 k with h | h
    · exact (convex_measure_le_lem_2072 (ha h i)).trans (hp i k hi).le
    · exact (hp i n n.2).le.trans (add_le_add_right (Nat.one_div_le_one_div h) M)

theorem tensor_liouville_eventually_of_tendsto_lem_2 {a : ℕ → ∀ i, L i} (ha : Antitone a) {w : ℕ → ℝ}
    (hw : ∀ n, Tendsto (fun i => val (a n i)) 𝒰 (𝓝 (w n))) {M : ℝ} (hM : ∀ n, M ≤ w n) :
    ∃ b : ∀ i, L i, (∀ n, ∀ᶠ i in (𝒰 : Filter I), b i ≤ a n i) ∧
      ∀ k : ℕ, ∀ᶠ i in (𝒰 : Filter I), M - 1 / (k + 1) ≤ val (b i) := by
  obtain ⟨m, hm, hp⟩ := tensor_liouville_lt_lem_42 𝒰 (fun n i => M - 1 / (n + 1) < val (a n i)) fun n =>
    (hw n).eventually (lt_mem_nhds ((sub_lt_self _ Nat.one_div_pos_of_nat).trans_le (hM n)))
  have hm' : ∀ n : ℕ, ∀ᶠ i in (𝒰 : Filter I), n < m i := fun n =>
    (hm (n + 1)).mono fun i hi => (Nat.cast_lt.2 n.lt_succ_self).trans_le hi
  refine ⟨fun i => ⨅ n : {n : ℕ // n < m i}, a n i, fun n => (hm' n).mono fun i hi => ?_,
    fun k => (hm' k).mono fun i hi => ?_⟩
  · exact iInf_le (fun n : {n : ℕ // n < m i} => a n i) ⟨n, hi⟩
  · have : Nonempty {n : ℕ // n < m i} := ⟨⟨k, hi⟩⟩
    have anti : Antitone fun n : {n : ℕ // n < m i} => a n i := fun _ _ h => ha h i
    refine (CoreArithmeticExtendNs4.convex_measure_eq_lem_1810 anti.directed_ge).2 (Set.forall_mem_range.2 fun n => ?_)
    rcases le_total n.1 k with h | h
    · exact (hp i k hi).le.trans (convex_measure_le_lem_2072 (ha h i))
    · exact (sub_le_sub_left (Nat.one_div_le_one_div h) M).trans (hp i n n.2).le

theorem TensorLiouvilleNs176.mono_eq_lem_112 {A : ℕ → TensorLiouvilleNs176 𝒰 L} (hA : Monotone A) :
    ∃ a : ℕ → ∀ i, L i, Monotone a ∧ ∀ n, TensorLiouvilleNs176.mk 𝒰 (a n) = A n := by
  choose r hr using fun n => TensorLiouvilleNs176.surj_iff_lem_4 (A n)
  refine ⟨partialSups r, (partialSups r).monotone, fun n => ?_⟩
  induction n with
  | zero => exact hr 0
  | succ n ih =>
    rw [partialSups_add_one, TensorLiouvilleNs176.tensor_liouville_eq_lem_306, ih, hr]
    exact sup_eq_right.2 (hA n.le_succ)

theorem TensorLiouvilleNs176.tensor_liouville_eq_lem_852 {A : ℕ → TensorLiouvilleNs176 𝒰 L} (hA : Antitone A) :
    ∃ a : ℕ → ∀ i, L i, Antitone a ∧ ∀ n, TensorLiouvilleNs176.mk 𝒰 (a n) = A n := by
  choose r hr using fun n => TensorLiouvilleNs176.surj_iff_lem_4 (A n)
  refine ⟨fun n => n.rec (r 0) fun k c => c ⊓ r (k + 1), antitone_nat_of_succ_le fun _ => inf_le_left, fun n => ?_⟩
  induction n with
  | zero => exact hr 0
  | succ n ih =>
    rw [TensorLiouvilleNs176.tensor_liouville_eq_lem_918, ih, hr]
    exact inf_eq_right.2 (hA n.le_succ)

variable {C : ℝ} (hC : ∀ᶠ i in (𝒰 : Filter I), mass_2 (L i) ≤ C)
include hC

theorem tendsto_eq_lem_88 (a : ∀ i, L i) : Tendsto (fun i => val (a i)) 𝒰 (𝓝 (tendstoDef_26 𝒰 fun i => val (a i))) :=
  tendsto_eq_lem_214 𝒰 (hC.mono fun _ hi => (abs_of_nonneg (CoreArithmeticExtendNs4.convex_measure_le_lem_4022 _)).trans_le ((CoreArithmeticExtendNs4.convex_measure_le_lem_156 _).trans hi))

theorem MatrixLinearExpansionNs.tensor_liouville_eq_lem_350 {a b : ∀ i, L i} (h : MatrixLinearExpansionNs 𝒰 L a b) :
    (tendstoDef_26 𝒰 fun i => val (a i)) = tendstoDef_26 𝒰 fun i => val (b i) :=
  sub_eq_zero.1 <| abs_nonpos_iff.1 <| le_of_tendsto_of_tendsto'
    ((tendsto_eq_lem_88 hC a).sub (tendsto_eq_lem_88 hC b)).abs h fun _ => abs_le_lem_772 ..

def TensorLiouvilleNs176.val : TensorLiouvilleNs176 𝒰 L → ℝ := Quotient.lift (fun a => tendstoDef_26 𝒰 fun i => PlacedTensorLiouville.val (a i)) fun _ _ h => MatrixLinearExpansionNs.tensor_liouville_eq_lem_350 hC h

theorem TensorLiouvilleNs176.tendsto_eq_lem_292 (a : ∀ i, L i) : Tendsto (fun i => PlacedTensorLiouville.val (a i)) 𝒰 (𝓝 (TensorLiouvilleNs176.val hC (TensorLiouvilleNs176.mk 𝒰 a))) :=
  tendsto_eq_lem_88 hC a

theorem TensorLiouvilleNs176.matrix_linear_exists_of_matrix_lem_30 (A B : TensorLiouvilleNs176 𝒰 L) : TensorLiouvilleNs176.val hC (A ⊔ B) + TensorLiouvilleNs176.val hC (A ⊓ B) = TensorLiouvilleNs176.val hC A + TensorLiouvilleNs176.val hC B := by
  obtain ⟨a, rfl⟩ := TensorLiouvilleNs176.surj_iff_lem_4 A
  obtain ⟨b, rfl⟩ := TensorLiouvilleNs176.surj_iff_lem_4 B
  exact tendsto_nhds_unique ((TensorLiouvilleNs176.tendsto_eq_lem_292 hC (a ⊔ b)).add (TensorLiouvilleNs176.tendsto_eq_lem_292 hC (a ⊓ b)))
    (((TensorLiouvilleNs176.tendsto_eq_lem_292 hC a).add (TensorLiouvilleNs176.tendsto_eq_lem_292 hC b)).congr fun i => (ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 (a i) (b i)).symm)

theorem TensorLiouvilleNs176.strict : StrictMono (TensorLiouvilleNs176.val hC) := by
  intro A B hAB
  obtain ⟨a, rfl⟩ := TensorLiouvilleNs176.surj_iff_lem_4 A
  obtain ⟨b, rfl⟩ := TensorLiouvilleNs176.surj_iff_lem_4 B
  have hb : TensorLiouvilleNs176.mk 𝒰 (a ⊔ b) = TensorLiouvilleNs176.mk 𝒰 b := sup_eq_right.2 hAB.le
  rw [← hb] at hAB ⊢
  have hd : Tendsto (fun i => convexMeasureDef_34 (a i) ((a ⊔ b) i)) 𝒰 (𝓝 (TensorLiouvilleNs176.val hC (TensorLiouvilleNs176.mk 𝒰 (a ⊔ b)) - TensorLiouvilleNs176.val hC (TensorLiouvilleNs176.mk 𝒰 a))) :=
    ((TensorLiouvilleNs176.tendsto_eq_lem_292 hC (a ⊔ b)).sub (TensorLiouvilleNs176.tendsto_eq_lem_292 hC a)).congr fun i => (convex_measure_eq_lem_1834 le_sup_left).symm
  refine sub_pos.1 ((ge_of_tendsto' hd fun _ => convex_measure_le_lem_3026 ..).lt_of_ne fun h => hAB.ne (TensorLiouvilleNs176.tensor_liouville_iff_lem_72.2 ?_))
  rwa [← h] at hd

theorem TensorLiouvilleNs176.up (A : ℕ → TensorLiouvilleNs176 𝒰 L) (hA : Monotone A) (hb : BddAbove (Set.range fun n => TensorLiouvilleNs176.val hC (A n))) :
    ∃ B, (∀ n, A n ≤ B) ∧ Tendsto (fun n => TensorLiouvilleNs176.val hC (A n)) atTop (𝓝 (TensorLiouvilleNs176.val hC B)) := by
  obtain ⟨a, ha, hr⟩ := TensorLiouvilleNs176.mono_eq_lem_112 hA
  obtain rfl : A = fun n => TensorLiouvilleNs176.mk 𝒰 (a n) := funext fun n => (hr n).symm
  obtain ⟨b, hab, core_arithmetic_eq_lem_15176⟩ := tensor_liouville_eventually_of_tendsto_mono_lem ha (fun n => TensorLiouvilleNs176.tendsto_eq_lem_292 hC (a n)) (le_ciSup hb)
  have hle : ∀ n, TensorLiouvilleNs176.mk 𝒰 (a n) ≤ TensorLiouvilleNs176.mk 𝒰 b := fun n => TensorLiouvilleNs176.tensor_liouville_le_lem_226 (hab n)
  refine ⟨TensorLiouvilleNs176.mk 𝒰 b, hle, ?_⟩
  suffices h : TensorLiouvilleNs176.val hC (TensorLiouvilleNs176.mk 𝒰 b) = ⨆ n, TensorLiouvilleNs176.val hC (TensorLiouvilleNs176.mk 𝒰 (a n)) from
    h ▸ tendsto_atTop_ciSup ((TensorLiouvilleNs176.strict hC).monotone.comp hA) hb
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (ciSup_le fun n => (TensorLiouvilleNs176.strict hC).monotone (hle n))
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  exact (le_of_tendsto (TensorLiouvilleNs176.tendsto_eq_lem_292 hC b) (core_arithmetic_eq_lem_15176 k)).trans (add_le_add_right hk.le _)

theorem TensorLiouvilleNs176.ideal_prime_eq_zero_lem (A : ℕ → TensorLiouvilleNs176 𝒰 L) (hA : Antitone A) (hb : BddBelow (Set.range fun n => TensorLiouvilleNs176.val hC (A n))) :
    ∃ B, (∀ n, B ≤ A n) ∧ Tendsto (fun n => TensorLiouvilleNs176.val hC (A n)) atTop (𝓝 (TensorLiouvilleNs176.val hC B)) := by
  obtain ⟨a, ha, hr⟩ := TensorLiouvilleNs176.tensor_liouville_eq_lem_852 hA
  obtain rfl : A = fun n => TensorLiouvilleNs176.mk 𝒰 (a n) := funext fun n => (hr n).symm
  obtain ⟨b, hab, core_arithmetic_eq_lem_15176⟩ := tensor_liouville_eventually_of_tendsto_lem_2 ha (fun n => TensorLiouvilleNs176.tendsto_eq_lem_292 hC (a n)) (ciInf_le hb)
  have hle : ∀ n, TensorLiouvilleNs176.mk 𝒰 b ≤ TensorLiouvilleNs176.mk 𝒰 (a n) := fun n => TensorLiouvilleNs176.tensor_liouville_le_lem_226 (hab n)
  refine ⟨TensorLiouvilleNs176.mk 𝒰 b, hle, ?_⟩
  suffices h : TensorLiouvilleNs176.val hC (TensorLiouvilleNs176.mk 𝒰 b) = ⨅ n, TensorLiouvilleNs176.val hC (TensorLiouvilleNs176.mk 𝒰 (a n)) from
    h ▸ tendsto_atTop_ciInf ((TensorLiouvilleNs176.strict hC).monotone.comp_antitone hA) hb
  refine le_antisymm (le_ciInf fun n => (TensorLiouvilleNs176.strict hC).monotone (hle n)) (le_of_forall_sub_le fun ε hε => ?_)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  exact (sub_le_sub_left hk.le _).trans (ge_of_tendsto (TensorLiouvilleNs176.tendsto_eq_lem_292 hC b) (core_arithmetic_eq_lem_15176 k))

@[reducible] def TensorLiouvilleNs176.tensorLiouvilleDef_148 : ConvexMeasureNs2062 (TensorLiouvilleNs176 𝒰 L) where
  val := TensorLiouvilleNs176.val hC
  matrix_linear_exists_of_matrix_lem_30 := TensorLiouvilleNs176.matrix_linear_exists_of_matrix_lem_30 hC
  strict := TensorLiouvilleNs176.strict hC
  up := TensorLiouvilleNs176.up hC
  down := TensorLiouvilleNs176.ideal_prime_eq_zero_lem hC

theorem TensorLiouvilleNs176.tensor_liouville_eq_zero_lem_4 : TensorLiouvilleNs176.val hC ⊥ = 0 :=
  tensor_liouville_eq_lem_350 (tendsto_const_nhds.congr fun _ => CoreArithmeticExtendNs4.val_bot.symm)

@[reducible] def TensorLiouvilleNs176.tensorLiouvilleDef_80 : CoreArithmeticExtendNs4 (TensorLiouvilleNs176 𝒰 L) := @CoreArithmeticExtendNs4.convexMeasureDef_262 _ _ _ (TensorLiouvilleNs176.tensorLiouvilleDef_148 hC) (TensorLiouvilleNs176.tensor_liouville_eq_zero_lem_4 hC)

end PlacedTensorLiouville.CombinatoricsGraphNs506
