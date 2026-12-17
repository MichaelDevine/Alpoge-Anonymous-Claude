module
public import Proofs.Measure.MeasurePolyMatrix14
import Proofs.Measure.MeasurableMeasureIntegrableLe64
import Proofs.Measure.MeasureIntegralFilterMem
import Proofs.Matrix.MatrixSubmoduleEnnrealEq9
import Proofs.Measure.MeasureIntegralFilter11

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355
theorem AuxNs639.aux_lem_250 {L : Type*} [aux_sym_7861 L] {f : ℝ → L} (anti : Antitone f)
    (left : ∀ a, ∃ ε > 0, ∀ s ∈ Set.Ioc (a - ε) a, f s = f a) (low : ∃ a, f a = ⊤) (high : ∃ a, f a = ⊥) :
    AuxNs639 f := by
  obtain ⟨⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩⟩ := And.intro low high
  have hlo : ∀ a ≤ -(|a₀| + |b₀|), f a = ⊤ := fun a ha =>
    top_le_iff.1 (ha₀ ▸ anti (by linarith [neg_abs_le a₀, abs_nonneg b₀]))
  have hhi : ∀ a > |a₀| + |b₀|, f a = ⊥ := fun a ha =>
    le_bot_iff.1 (hb₀ ▸ anti (by linarith [le_abs_self b₀, abs_nonneg a₀]))
  have aux_sym_4728 := aux_sym_6440.integrable_lem_3 anti hlo hhi
  refine ⟨anti, fun a => le_antisymm (le_iInf₂ fun b hb => anti hb.le) ?_,
    top_le_iff.1 (le_iSup_of_le _ (hlo _ le_rfl).ge),
    le_bot_iff.1 (iInf_le_of_le _ (hhi _ (lt_add_one _)).le), aux_sym_4728.1, aux_sym_4728.2⟩
  obtain ⟨ε, hε, hs⟩ := left a
  exact iInf₂_le_of_le (a - ε / 2) (by simpa)
    (hs _ ⟨by linarith, by linarith⟩).le

namespace aux_sym_10033
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

section
variable {J : Type} [Fintype J]
theorem aux_iff_lem_857 (A : J → M.Sub Unit) (x : J → M.W) : x ∈ (aux_sym_3244 A).1 ↔ ∀ j, (fun _ => x j) ∈ (A j).1 := by
  unfold aux_sym_3244
  rw [aux_sym_3844.i_inf_iff_lem_3]
  refine forall_congr' fun j => Iff.of_eq ?_
  change (aux_sym_47 M.W _ x ∈ (A j).1) = _
  congr 1
  funext u
  exact (aux_sym_9294 _ x u).trans (by classical simp)
theorem sum_eq_lem_866 (A : J → M.Sub Unit) : aux_sym_3844.aux_sym_6360 (aux_sym_3244 A) = ∑ j, aux_sym_3844.aux_sym_6360 (A j) := by
  have e : aux_sym_3244 A = (AuxStruct26.Sub.aux_decl_151 A).aux_sym_254 (aux_sym_10991 K (Equiv.punitProd J)) := AuxStruct26.Sub.ext fun x => by
    rw [aux_iff_lem_857, AuxStruct26.Sub.aux_iff_lem_777, AuxStruct26.Sub.aux_sym_46]
    rfl
  rw [e, aux_sym_3844.aux_eq_lem_7229, aux_sym_3844.sum_eq_lem_443]
theorem aux_eq_lem_2707 (A B : J → M.Sub Unit) : aux_sym_3244 A ⊓ aux_sym_3244 B = aux_sym_3244 fun j => A j ⊓ B j :=
  AuxStruct26.Sub.ext fun x => by simp only [AuxStruct26.Sub.aux_eq_lem_33, Submodule.mem_inf, aux_iff_lem_857, forall_and]
theorem aux_le_lem_1151 {A B : J → M.Sub Unit} (h : ∀ j, A j ≤ B j) : aux_sym_3244 A ≤ aux_sym_3244 B :=
  AuxStruct26.Sub.aux_iff_lem_16.2 fun x hx => (aux_iff_lem_857 B x).2 fun j => h j ((aux_iff_lem_857 A x).1 hx j)
theorem aux_eq_lem_13467 : aux_sym_3244 (fun _ : J => (⊤ : M.Sub Unit)) = ⊤ :=
  AuxStruct26.Sub.ext fun x => by simp [aux_iff_lem_857]
theorem aux_eq_lem_12432 : aux_sym_3244 (fun _ : J => (⊥ : M.Sub Unit)) = ⊥ :=
  AuxStruct26.Sub.ext fun x => by simp [aux_iff_lem_857, funext_iff]
theorem aux_lem_11643 (x : J → M.F) : AuxNs639 fun a => aux_sym_3244 fun j => (x j).step a :=
  aux_sym_6440.of_sum_lem_3 (f := aux_sym_3244) (fun _ _ h => aux_le_lem_1151 h) aux_eq_lem_13467 aux_eq_lem_12432
    (fun U V _ => by simp [aux_sym_3844.aux_eq_lem_4150, sum_eq_lem_866]) x
def auxDef_11050 (x : J → M.F) : aux_sym_6440 (M.Sub J) := (aux_lem_11643 x).aux_sym_4638
private theorem aux_eq_lem_15927 (x : J → M.F) (a : ℝ) :
    (auxDef_11050 x).step a = aux_sym_3244 fun j => (x j).step a := rfl
private theorem sum_eq_lem_553 (x y : J → M.F) :
    aux_sym_6440.aux_decl_825 (auxDef_11050 x) (auxDef_11050 y) = ∑ j, aux_sym_6440.aux_decl_825 (x j) (y j) := by
  refine aux_sym_6440.eq_of_measure_lem_10 _ _ fun a b => ?_
  rw [measureReal_def, Measure.coe_finsetSum, Finset.sum_apply,
    ENNReal.toReal_sum fun j _ => measure_ne_top _ _, aux_eq_lem_15927, aux_eq_lem_15927, aux_eq_lem_2707]
  exact (Finset.sum_congr rfl fun j _ => aux_sym_6440.aux_eq_lem_1601 _ _ a b).trans (sum_eq_lem_866 _).symm
theorem sum_eq_lem_72 (x y : J → M.F) : aux_sym_6129 (auxDef_11050 x) (auxDef_11050 y) = ∑ j, aux_sym_6129 (x j) (y j) := by
  simp only [aux_sym_6440.aux_sym_4277]
  rw [sum_eq_lem_553, integral_finsetSum_measure (f := fun p : ℝ × ℝ => p.1 * p.2)
    fun j _ => (aux_sym_6440.aux_lem_11108 _ _).integrable_mul (aux_sym_6440.aux_lem_1879 _ _)]
private theorem dist_sum_eq_lem_7 (x y : J → M.F) :
    dist (auxDef_11050 x) (auxDef_11050 y) ^ 2 = ∑ j, dist (x j) (y j) ^ 2 := by
  simp only [dist_lem, ← aux_sym_2604, sum_eq_lem_72]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
theorem eq_of_nnreal_lem_24 (c : ℝ≥0) (x : J → M.F) : c • auxDef_11050 x = auxDef_11050 fun j => c • x j := by
  refine aux_sym_6440.ext (funext fun a => ?_)
  rcases eq_or_ne c 0 with rfl | hc
  · simp only [aux_sym_10020.nnreal_eq_zero_lem_2, aux_eq_lem_15927, aux_sym_6440.aux_sym_8603]
    split_ifs <;> simp [aux_eq_lem_13467, aux_eq_lem_12432]
  · simp only [aux_sym_6440.aux_sym_10291 hc, aux_eq_lem_15927]
theorem aux_eq_lem_11135 (x y : J → M.F) : auxDef_11050 x ⊞₂ auxDef_11050 y = auxDef_11050 fun j => x j ⊞₂ y j := by
  have aux_sym_9348 : ∀ {c : ℝ} (u v : J → M.F), 0 ≤ c → (∀ j, dist (u j) (v j) = c * dist (x j) (y j)) →
      dist (auxDef_11050 u) (auxDef_11050 v) = c * dist (auxDef_11050 x) (auxDef_11050 y) := fun u v hc h => by
    rw [← sq_eq_sq₀ dist_nonneg (mul_nonneg hc dist_nonneg), mul_pow, dist_sum_eq_lem_7, dist_sum_eq_lem_7,
      Finset.mul_sum]
    simp only [h, mul_pow]
  have aux_sym_8482 : (1 / 2 : ℝ≥0) • (auxDef_11050 fun j => x j ⊞₂ y j) = auxDef_11050 fun j => mid (x j) (y j) := by
    simp only [eq_of_nnreal_lem_24, nnreal_eq_lem_27]
  have e : (1 / 2 : ℝ≥0) • (auxDef_11050 fun j => x j ⊞₂ y j) = mid (auxDef_11050 x) (auxDef_11050 y) := by
    refine eq_of_dist_lem_12 (t := 1 / 2) (by norm_num) ?_ ?_ <;> rw [aux_sym_8482]
    · exact (aux_sym_9348 _ _ (by norm_num) fun j => dist_eq_lem_81 _ _ (by norm_num)).le
    · exact (aux_sym_9348 _ _ (by norm_num) fun j => dist_eq_lem_7 _ _ (by norm_num)).le
  change (2 : ℝ≥0) • mid (auxDef_11050 x) (auxDef_11050 y) = _
  rw [← e, ← mul_smul]
  norm_num
end

private theorem AuxNs2652.aux_lem_230 {z : M.F} {R : ℕ} (h : AuxNs2652 z R) : z.AuxNs381 R :=
  MeasureIntegralNs26.AuxNs5847.aux_sym_7862 h.1 h.2.1 h.2.2
private theorem aux_lem_16468 {z : M.F} {R : ℕ} (h : MeasureIntegralNs26.AuxNs5847 z) {r : ℝ}
    (hr : z.AuxNs381 r) (le : r ≤ R) : AuxNs2652 z R :=
  ⟨h, (hr.mono le).low _ le_rfl, (hr.mono le).high _ (by linarith)⟩
private theorem aux_lem_14072 (R : ℕ) (z : M.F) (a : ℝ) :
    (aux_decl_664 R z).step a = (z.aux_decl_133 R).step (⌈a⌉ : ℤ) := by
  simp [aux_decl_664]
theorem aux_lem_6400 (R : ℕ) (z : M.F) : AuxNs2652 (aux_decl_664 R z) R := by
  refine ⟨fun a => by simp [aux_lem_14072], ?_, ?_⟩
  · simp [aux_lem_14072, aux_sym_6440.aux_sym_7525, Int.ceil_neg]
  · rw [aux_lem_14072]
    exact (aux_sym_6440.of_nnreal_lem_371 z R).high _ (by simp)
theorem AuxNs2652.aux_decl_664 {z : M.F} {R : ℕ} (h : AuxNs2652 z R) : aux_decl_664 R z = z := by
  refine aux_sym_6440.ext (funext fun a => ?_)
  rw [aux_lem_14072, aux_sym_6440.AuxNs381.aux_eq_lem_10710 (by simpa using h.aux_lem_230)]
  exact (h.1 a).symm
theorem AuxNs2652.mono {z : M.F} {R R' : ℕ} (h : AuxNs2652 z R) (hR : R ≤ R') : AuxNs2652 z R' :=
  aux_lem_16468 h.1 h.aux_lem_230 (by exact_mod_cast hR)
theorem AuxNs2652.aux_sym_256 : AuxNs2652 (0 : M.F) 0 :=
  ⟨MeasureIntegralNs26.AuxNs5847.aux_sym_256, by simp [aux_sym_6440.aux_sym_8603], by simp [aux_sym_6440.aux_sym_8603]⟩
theorem AuxNs2652.box {z z' : M.F} {R R' : ℕ} (h : AuxNs2652 z R) (h' : AuxNs2652 z' R') : AuxNs2652 (z ⊞₂ z') (R + R') :=
  aux_lem_16468 (MeasureIntegralNs26.AuxNs5847.box h.1 h'.1) (MeasureIntegralNs26.aux_lem_31970 h.aux_lem_230 h'.aux_lem_230)
    (by simp)
theorem AuxNs2652.aux_lem_27740 {z z' : M.F} {R R' : ℕ} (h : AuxNs2652 z R) (h' : AuxNs2652 z' R') (c : ℤ) :
    (z ⊞₂ z').step c = ⨆ a : ℤ, z.step a ⊓ z'.step (c - a : ℤ) := by
  rw [MeasureIntegralNs26.AuxNs5847.aux_lem_27740 h.1 h'.1, Int.ceil_intCast]
theorem AuxNs2652.smul {z : M.F} {R : ℕ} (h : AuxNs2652 z R) (n : ℕ) : AuxNs2652 ((n : ℝ≥0) • z) (n * R) :=
  aux_lem_16468 (MeasureIntegralNs26.AuxNs5847.smul h.1 n) (h.aux_lem_230.smul n) (by simp)
theorem AuxNs2652.aux_sym_366 {z : M.F} {R : ℕ} (h : AuxNs2652 z R) (q : ℤ) : AuxNs2652 (z.aux_sym_366 q) (R + q.natAbs) := by
  have := abs_le.1 (le_refl |(q : ℝ)|)
  refine aux_lem_16468 (MeasureIntegralNs26.AuxNs5847.aux_sym_366 h.1 q) (r := R + |(q : ℝ)|)
    ⟨fun a ha => h.aux_lem_230.low _ (by linarith), fun a ha => h.aux_lem_230.high _ (by linarith)⟩
    (by simp)
theorem AuxNs2652.aux_sym_5814 {z : M.F} {R : ℕ} (h : AuxNs2652 z R) :
    z.aux_sym_181 + R * M.aux_sym_127 = ∑ i ∈ Finset.range (2 * R), aux_sym_3844.aux_sym_6360 (z.step (R - i)) :=
  MeasureIntegralNs26.AuxNs5847.aux_sym_5814 h.1 h.aux_lem_230
theorem AuxNs2652.aux_sym_9005 {z : M.F} {R : ℕ} (h : AuxNs2652 z R) :
    aux_sym_2804 z ^ 2 = R ^ 2 * M.aux_sym_127 + ∑ i ∈ Finset.range (2 * R), (2 * (R - i : ℝ) - 1) * aux_sym_3844.aux_sym_6360 (z.step (R - i)) :=
  MeasureIntegralNs26.AuxNs5847.aux_sym_9005 h.1 h.aux_lem_230
theorem AuxNs2652.aux_eq_lem_11018 {z : M.F} {R : ℕ} (h : AuxNs2652 z R) (S : M.Sub Unit) :
    aux_sym_6129 (aux_sym_6440.aux_sym_294 S) z + R * aux_sym_3844.aux_sym_6360 S = ∑ i ∈ Finset.range (2 * R), aux_sym_3844.aux_sym_6360 (M := M) (S ⊓ z.step (R - i)) :=
  MeasureIntegralNs26.AuxNs5847.aux_eq_lem_11018 h.1 h.aux_lem_230 S

end aux_sym_10033
end aux_sym_4249
