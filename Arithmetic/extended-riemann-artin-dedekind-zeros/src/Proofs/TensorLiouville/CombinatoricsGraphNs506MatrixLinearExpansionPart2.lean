module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleDirectedConvexMeasureLePart2
public import Proofs.TensorLiouville.PlacedTensorLiouvilleTendsto26Part2

@[expose] public section

open Filter Topology
noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphNs506
open ConvexMeasureNs2062
universe u

variable {I : Type} (𝒰 : Ultrafilter I) (L : I → Type u) [∀ i, CoreArithmeticExtendNs4 (L i)]

def MatrixLinearExpansionNs (a b : ∀ i, L i) : Prop := Tendsto (fun i => convexMeasureDef_34 (a i) (b i)) 𝒰 (𝓝 0)

variable {𝒰 L}

theorem MatrixLinearExpansionNs.core_arithmetic_le_lem_78 {a b : ∀ i, L i} {f : I → ℝ} (hf : Tendsto f 𝒰 (𝓝 0))
    (h : ∀ i, convexMeasureDef_34 (a i) (b i) ≤ f i) :
    MatrixLinearExpansionNs 𝒰 L a b :=
  squeeze_zero (fun _ => convex_measure_le_lem_3026 _ _) h hf

theorem MatrixLinearExpansionNs.tensor_liouville_eq_lem_8 {a b : ∀ i, L i} (h : ∀ᶠ i in (𝒰 : Filter I), a i = b i) :
    MatrixLinearExpansionNs 𝒰 L a b :=
  tendsto_const_nhds.congr' (h.mono fun _ hi => by simp only [hi, convex_measure_eq_zero_lem_548])

theorem MatrixLinearExpansionNs.symm {a b : ∀ i, L i} (h : MatrixLinearExpansionNs 𝒰 L a b) : MatrixLinearExpansionNs 𝒰 L b a :=
  Tendsto.congr (fun _ => convex_measure_le_lem_2826 _ _) h

theorem MatrixLinearExpansionNs.trans {a b c : ∀ i, L i} (h : MatrixLinearExpansionNs 𝒰 L a b) (h' : MatrixLinearExpansionNs 𝒰 L b c) : MatrixLinearExpansionNs 𝒰 L a c :=
  MatrixLinearExpansionNs.core_arithmetic_le_lem_78 (by simpa using Tendsto.add h h') fun i => convex_measure_eq_zero_lem_780 (a i) (b i) (c i)

theorem MatrixLinearExpansionNs.abs_eq_lem_14 {a a' b b' : ∀ i, L i} (h : MatrixLinearExpansionNs 𝒰 L a a') (h' : MatrixLinearExpansionNs 𝒰 L b b') :
    MatrixLinearExpansionNs 𝒰 L (a ⊔ b) (a' ⊔ b') :=
  MatrixLinearExpansionNs.core_arithmetic_le_lem_78 (by simpa using Tendsto.add h h') fun i =>
    (convex_measure_eq_zero_lem_780 (a i ⊔ b i) (a' i ⊔ b i) (a' i ⊔ b' i)).trans (add_le_add (convex_measure_le_lem_3904 ..)
      (by rw [sup_comm (a' i), sup_comm (a' i)]; exact convex_measure_le_lem_3904 ..))

theorem MatrixLinearExpansionNs.convex_measure_prop_lem_8 {a a' b b' : ∀ i, L i} (h : MatrixLinearExpansionNs 𝒰 L a a') (h' : MatrixLinearExpansionNs 𝒰 L b b') :
    MatrixLinearExpansionNs 𝒰 L (a ⊓ b) (a' ⊓ b') :=
  MatrixLinearExpansionNs.core_arithmetic_le_lem_78 (by simpa using Tendsto.add h h') fun i =>
    (convex_measure_eq_zero_lem_780 (a i ⊓ b i) (a' i ⊓ b i) (a' i ⊓ b' i)).trans (add_le_add (mono_le_lem_122 ..)
      (by rw [inf_comm (a' i), inf_comm (a' i)]; exact mono_le_lem_122 ..))

variable (𝒰 L)

def IsTensorLiouvilleEqPred22 : Setoid (∀ i, L i) :=
  ⟨MatrixLinearExpansionNs 𝒰 L, fun _ => .tensor_liouville_eq_lem_8 (.of_forall fun _ => rfl), .symm, .trans⟩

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

theorem TensorLiouvilleNs176.mono_eventually_lem : Monotone (TensorLiouvilleNs176.mk 𝒰 (L := L)) := fun _ _ h =>
  sup_eq_right.1 (congrArg (TensorLiouvilleNs176.mk 𝒰) (sup_eq_right.2 h))

theorem TensorLiouvilleNs176.tensor_liouville_le_lem_226 {a b : ∀ i, L i} (h : ∀ᶠ i in (𝒰 : Filter I), a i ≤ b i) :
    TensorLiouvilleNs176.mk 𝒰 a ≤ TensorLiouvilleNs176.mk 𝒰 b :=
  inf_eq_left.1 <| TensorLiouvilleNs176.tensor_liouville_iff_lem_72.2 (.tensor_liouville_eq_lem_8 (h.mono fun _ => inf_eq_left.2))

instance : BoundedOrder (TensorLiouvilleNs176 𝒰 L) where
  top := TensorLiouvilleNs176.mk 𝒰 ⊤
  le_top := TensorLiouvilleNs176.surj_iff_lem_4.forall.2 fun _ => TensorLiouvilleNs176.mono_eventually_lem le_top
  bot := TensorLiouvilleNs176.mk 𝒰 ⊥
  bot_le := TensorLiouvilleNs176.surj_iff_lem_4.forall.2 fun _ => TensorLiouvilleNs176.mono_eventually_lem bot_le

theorem tensor_liouville_eventually_of_tendsto_mono_lem {a : ℕ → ∀ i, L i} (ha : Monotone a) {w : ℕ → ℝ}
    (hw : ∀ n, Tendsto (fun i => val (a n i)) 𝒰 (𝓝 (w n))) {M : ℝ} (hM : ∀ n, w n ≤ M) :
    ∃ b : ∀ i, L i, (∀ n, ∀ᶠ i in (𝒰 : Filter I), a n i ≤ b i) ∧
      ∀ k : ℕ, ∀ᶠ i in (𝒰 : Filter I), val (b i) ≤ M + 1 / (k + 1) := by
  obtain ⟨m, hm1, matrix_linear_eq_zero_lem_508⟩ := tensor_liouville_lt_lem_42 𝒰 (fun n i => val (a n i) ≤ M + 1 / (n + 1))
    fun n => ((hw n).eventually (gt_mem_nhds (lt_add_of_le_of_pos (hM n)
      Nat.one_div_pos_of_nat))).mono fun _ h => h.le
  refine ⟨fun i => ⨆ j : {n : ℕ // (n : ℕ∞) < m i}, a j i, fun n => ?_, fun k => ?_⟩
  · filter_upwards [hm1 (n + 1)] with i hi using
      le_iSup_of_le ⟨n, (Nat.cast_lt.2 n.lt_succ_self).trans_le hi⟩ le_rfl
  refine (hm1 (k + 1)).mono fun i hi => ?_
  have hk : (k : ℕ∞) < m i := (Nat.cast_lt.2 k.lt_succ_self).trans_le hi
  have : Nonempty {n : ℕ // (n : ℕ∞) < m i} := ⟨⟨k, hk⟩⟩
  refine (CoreArithmeticExtendNs4.convex_measure_eq_lem_2968 ?_).2 ?_
  · exact Monotone.directed_le fun _ _ h => ha h i
  rintro _ ⟨⟨n, hn⟩, rfl⟩
  rcases le_total k n with h | h
  · exact (matrix_linear_eq_zero_lem_508 i n hn).trans ((add_le_add_iff_left M).2 (Nat.one_div_le_one_div h))
  · exact (convex_measure_le_lem_2072 (ha h i)).trans (matrix_linear_eq_zero_lem_508 i k hk)

theorem tensor_liouville_eventually_of_tendsto_lem_2 {a : ℕ → ∀ i, L i} (ha : Antitone a) {w : ℕ → ℝ}
    (hw : ∀ n, Tendsto (fun i => val (a n i)) 𝒰 (𝓝 (w n))) {M : ℝ} (hM : ∀ n, M ≤ w n) :
    ∃ b : ∀ i, L i, (∀ n, ∀ᶠ i in (𝒰 : Filter I), b i ≤ a n i) ∧
      ∀ k : ℕ, ∀ᶠ i in (𝒰 : Filter I), M - 1 / (k + 1) ≤ val (b i) := by
  obtain ⟨m, hm1, matrix_linear_eq_zero_lem_508⟩ := tensor_liouville_lt_lem_42 𝒰 (fun n i => M - 1 / (n + 1) ≤ val (a n i))
    fun n => ((hw n).eventually (lt_mem_nhds ((sub_lt_self M
      Nat.one_div_pos_of_nat).trans_le (hM n)))).mono fun _ h => h.le
  refine ⟨fun i => ⨅ j : {n : ℕ // (n : ℕ∞) < m i}, a j i, fun n => ?_, fun k => ?_⟩
  · filter_upwards [hm1 (n + 1)] with i hi using
      iInf_le_of_le ⟨n, (Nat.cast_lt.2 n.lt_succ_self).trans_le hi⟩ le_rfl
  refine (hm1 (k + 1)).mono fun i hi => ?_
  have hk : (k : ℕ∞) < m i := (Nat.cast_lt.2 k.lt_succ_self).trans_le hi
  have : Nonempty {n : ℕ // (n : ℕ∞) < m i} := ⟨⟨k, hk⟩⟩
  refine (CoreArithmeticExtendNs4.convex_measure_eq_lem_1810 ?_).2 ?_
  · exact Antitone.directed_ge fun _ _ h => ha h i
  rintro _ ⟨⟨n, hn⟩, rfl⟩
  rcases le_total k n with h | h
  · exact (sub_le_sub_left (Nat.one_div_le_one_div h) M).trans (matrix_linear_eq_zero_lem_508 i n hn)
  · exact (matrix_linear_eq_zero_lem_508 i k hk).trans (convex_measure_le_lem_2072 (ha h i))

theorem TensorLiouvilleNs176.mono_eq_lem_112 {A : ℕ → TensorLiouvilleNs176 𝒰 L} (hA : Monotone A) :
    ∃ a : ℕ → ∀ i, L i, Monotone a ∧ ∀ n, TensorLiouvilleNs176.mk 𝒰 (a n) = A n := by
  choose r hr using fun n => TensorLiouvilleNs176.surj_iff_lem_4 (A n)
  refine ⟨fun n => Nat.rec (r 0) (fun k x => x ⊔ r (k + 1)) n,
    monotone_nat_of_le_succ fun n => le_sup_left, fun n => ?_⟩
  induction n with
  | zero => exact hr 0
  | succ n ih => exact (congrArg₂ (· ⊔ ·) ih (hr _)).trans (sup_eq_right.2 (hA n.le_succ))

theorem TensorLiouvilleNs176.tensor_liouville_eq_lem_852 {A : ℕ → TensorLiouvilleNs176 𝒰 L} (hA : Antitone A) :
    ∃ a : ℕ → ∀ i, L i, Antitone a ∧ ∀ n, TensorLiouvilleNs176.mk 𝒰 (a n) = A n := by
  choose r hr using fun n => TensorLiouvilleNs176.surj_iff_lem_4 (A n)
  refine ⟨fun n => Nat.rec (r 0) (fun k x => x ⊓ r (k + 1)) n,
    antitone_nat_of_succ_le fun n => inf_le_left, fun n => ?_⟩
  induction n with
  | zero => exact hr 0
  | succ n ih => exact (congrArg₂ (· ⊓ ·) ih (hr _)).trans (inf_eq_right.2 (hA n.le_succ))

variable {C : ℝ} (hC : ∀ᶠ i in (𝒰 : Filter I), mass_2 (L i) ≤ C)
include hC

theorem tendsto_eq_lem_88 (a : ∀ i, L i) :
    Tendsto (fun i => val (a i)) 𝒰 (𝓝 (tendstoDef_26 𝒰 fun i => val (a i))) :=
  tendsto_eq_lem_214 𝒰 (hC.mono fun _ hi =>
    (abs_of_nonneg (CoreArithmeticExtendNs4.convex_measure_le_lem_4022 _)).trans_le ((CoreArithmeticExtendNs4.convex_measure_le_lem_156 _).trans hi))

theorem MatrixLinearExpansionNs.tensor_liouville_eq_lem_350 {a b : ∀ i, L i} (h : MatrixLinearExpansionNs 𝒰 L a b) :
    (tendstoDef_26 𝒰 fun i => val (a i)) = tendstoDef_26 𝒰 fun i => val (b i) := by
  refine (PlacedTensorLiouville.tensor_liouville_eq_lem_350 ?_).symm
  simpa using (tendsto_eq_lem_88 hC a).sub (squeeze_zero_norm (fun i => abs_le_lem_772 _ _) h)

def TensorLiouvilleNs176.val : TensorLiouvilleNs176 𝒰 L → ℝ :=
  Quotient.lift (fun a => tendstoDef_26 𝒰 fun i => PlacedTensorLiouville.val (a i)) fun _ _ h => MatrixLinearExpansionNs.tensor_liouville_eq_lem_350 hC h

theorem TensorLiouvilleNs176.tendsto_eq_lem_292 (a : ∀ i, L i) :
    Tendsto (fun i => PlacedTensorLiouville.val (a i)) 𝒰 (𝓝 (TensorLiouvilleNs176.val hC (TensorLiouvilleNs176.mk 𝒰 a))) :=
  tendsto_eq_lem_88 hC a

theorem TensorLiouvilleNs176.matrix_linear_exists_of_matrix_lem_30 (A B : TensorLiouvilleNs176 𝒰 L) :
    TensorLiouvilleNs176.val hC (A ⊔ B) + TensorLiouvilleNs176.val hC (A ⊓ B) = TensorLiouvilleNs176.val hC A + TensorLiouvilleNs176.val hC B := by
  induction A, B using Quotient.inductionOn₂ with | _ a b
  exact tendsto_nhds_unique (((TensorLiouvilleNs176.tendsto_eq_lem_292 hC (a ⊔ b)).add (TensorLiouvilleNs176.tendsto_eq_lem_292 hC (a ⊓ b))).congr
    fun i => ConvexMeasureNs2062.matrix_linear_exists_of_matrix_lem_30 (a i) (b i)) ((TensorLiouvilleNs176.tendsto_eq_lem_292 hC a).add (TensorLiouvilleNs176.tendsto_eq_lem_292 hC b))

theorem TensorLiouvilleNs176.strict : StrictMono (TensorLiouvilleNs176.val hC) := by
  intro A B hAB
  obtain ⟨a, rfl⟩ := TensorLiouvilleNs176.surj_iff_lem_4 A
  obtain ⟨b, rfl⟩ := TensorLiouvilleNs176.surj_iff_lem_4 B
  have e := (inf_eq_left.2 hAB.le).symm
  rw [e] at hAB ⊢
  have hd := ((TensorLiouvilleNs176.tendsto_eq_lem_292 hC b).sub (TensorLiouvilleNs176.tendsto_eq_lem_292 hC (a ⊓ b))).congr fun i =>
    (convex_measure_eq_lem_1834 (inf_le_right : a i ⊓ b i ≤ b i)).symm
  exact (sub_nonneg.1 (ge_of_tendsto' hd fun i => convex_measure_le_lem_3026 _ _)).lt_of_ne fun h =>
    hAB.ne (TensorLiouvilleNs176.tensor_liouville_iff_lem_72.2 (by rwa [h, sub_self] at hd))

theorem TensorLiouvilleNs176.up (A : ℕ → TensorLiouvilleNs176 𝒰 L) (hA : Monotone A)
    (hb : BddAbove (Set.range fun n => TensorLiouvilleNs176.val hC (A n))) :
    ∃ B, (∀ n, A n ≤ B) ∧ Tendsto (fun n => TensorLiouvilleNs176.val hC (A n)) atTop (𝓝 (TensorLiouvilleNs176.val hC B)) := by
  obtain ⟨a, ha, h_le_hyp_12114⟩ := TensorLiouvilleNs176.mono_eq_lem_112 hA
  obtain ⟨b, hab, h_step_hyp_49306⟩ := tensor_liouville_eventually_of_tendsto_mono_lem (w := fun n => TensorLiouvilleNs176.val hC (A n)) ha
    (fun n => by simpa only [h_le_hyp_12114 n] using TensorLiouvilleNs176.tendsto_eq_lem_292 hC (a n)) (le_ciSup hb)
  have hle : ∀ n, A n ≤ TensorLiouvilleNs176.mk 𝒰 b := fun n => h_le_hyp_12114 n ▸ TensorLiouvilleNs176.tensor_liouville_le_lem_226 (hab n)
  refine ⟨TensorLiouvilleNs176.mk 𝒰 b, hle, ?_⟩
  rw [le_antisymm (sub_nonpos.1 (ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat fun k =>
      sub_le_iff_le_add'.2 (le_of_tendsto (TensorLiouvilleNs176.tendsto_eq_lem_292 hC b) (h_step_hyp_49306 k))))
      (ciSup_le fun n => (TensorLiouvilleNs176.strict hC).monotone (hle n))]
  exact tendsto_atTop_ciSup ((TensorLiouvilleNs176.strict hC).monotone.comp hA) hb

theorem TensorLiouvilleNs176.ideal_prime_eq_zero_lem (A : ℕ → TensorLiouvilleNs176 𝒰 L) (hA : Antitone A)
    (hb : BddBelow (Set.range fun n => TensorLiouvilleNs176.val hC (A n))) :
    ∃ B, (∀ n, B ≤ A n) ∧ Tendsto (fun n => TensorLiouvilleNs176.val hC (A n)) atTop (𝓝 (TensorLiouvilleNs176.val hC B)) := by
  obtain ⟨a, ha, h_le_hyp_12114⟩ := TensorLiouvilleNs176.tensor_liouville_eq_lem_852 hA
  obtain ⟨b, hab, h_step_hyp_49306⟩ := tensor_liouville_eventually_of_tendsto_lem_2 (w := fun n => TensorLiouvilleNs176.val hC (A n)) ha
    (fun n => by simpa only [h_le_hyp_12114 n] using TensorLiouvilleNs176.tendsto_eq_lem_292 hC (a n)) (ciInf_le hb)
  have hle : ∀ n, TensorLiouvilleNs176.mk 𝒰 b ≤ A n := fun n => h_le_hyp_12114 n ▸ TensorLiouvilleNs176.tensor_liouville_le_lem_226 (hab n)
  refine ⟨TensorLiouvilleNs176.mk 𝒰 b, hle, ?_⟩
  rw [le_antisymm (le_ciInf fun n => (TensorLiouvilleNs176.strict hC).monotone (hle n))
      (sub_nonpos.1 (ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat fun k =>
        sub_le_comm.1 (ge_of_tendsto (TensorLiouvilleNs176.tendsto_eq_lem_292 hC b) (h_step_hyp_49306 k))))]
  exact tendsto_atTop_ciInf ((TensorLiouvilleNs176.strict hC).monotone.comp_antitone hA) hb

@[reducible] def TensorLiouvilleNs176.tensorLiouvilleDef_148 : ConvexMeasureNs2062 (TensorLiouvilleNs176 𝒰 L) where
  val := TensorLiouvilleNs176.val hC
  matrix_linear_exists_of_matrix_lem_30 := TensorLiouvilleNs176.matrix_linear_exists_of_matrix_lem_30 hC
  strict := TensorLiouvilleNs176.strict hC
  up := TensorLiouvilleNs176.up hC
  down := TensorLiouvilleNs176.ideal_prime_eq_zero_lem hC

theorem TensorLiouvilleNs176.tensor_liouville_eq_zero_lem_4 : TensorLiouvilleNs176.val hC ⊥ = 0 :=
  tendsto_nhds_unique (TensorLiouvilleNs176.tendsto_eq_lem_292 hC ⊥)
    (tendsto_const_nhds.congr fun i => (CoreArithmeticExtendNs4.val_bot (L := L i)).symm)

@[reducible] def TensorLiouvilleNs176.tensorLiouvilleDef_80 : CoreArithmeticExtendNs4 (TensorLiouvilleNs176 𝒰 L) := @CoreArithmeticExtendNs4.convexMeasureDef_262 _ _ _ (TensorLiouvilleNs176.tensorLiouvilleDef_148 hC) (TensorLiouvilleNs176.tensor_liouville_eq_zero_lem_4 hC)

end PlacedTensorLiouville.CombinatoricsGraphNs506
