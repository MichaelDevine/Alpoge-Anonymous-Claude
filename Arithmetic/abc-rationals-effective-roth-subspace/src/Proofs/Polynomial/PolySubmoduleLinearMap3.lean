module

public import Proofs.Measure.MeasureIntegralPolyEq
public import Proofs.Matrix.MatrixSubmoduleLinearMap19

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
open aux_sym_10020 AuxNs355 AuxStruct26 AuxStruct26.Sub
namespace aux_sym_10033.AuxNs1315
variable {K : Type} [Field K] {M : aux_sym_3844.{0} K}

def aux_sym_212 (z : M.F) (m : ℤ) : M.Sub Unit := z.step m

theorem aux_lem_13597 (z : M.F) : Antitone (aux_sym_212 z) := fun _ _ h => z.anti (Int.cast_le.2 h)

theorem aux_eq_lem_10181 (z : M.F) {a : ℝ} {m : ℤ} (h : a = m) : z.step a = aux_sym_212 z m := by rw [h, aux_sym_212]

theorem aux_eq_lem_2535 {z : M.F} {R : ℕ} (h : AuxNs2652 z R) {m : ℤ} (hm : m ≤ -R) : aux_sym_212 z m = ⊤ :=
  top_le_iff.1 (h.2.1.ge.trans (z.anti (by exact_mod_cast hm)))

theorem aux_eq_lem_14655 {z : M.F} {R : ℕ} (h : AuxNs2652 z R) {m : ℤ} (hm : (R : ℤ) < m) : aux_sym_212 z m = ⊥ :=
  le_bot_iff.1 ((z.anti (by exact_mod_cast hm)).trans h.2.2.le)

variable (c : AuxNs66 M)

def swap : AuxNs66 M := ⟨c.z', c.z, c.R, (aux_sym_7494 _ _).trans c.aux_sym_2786, c.aux_sym_3811⟩

def aux_decl_110 (m : ℤ) : M.toAuxStruct26.subalgebraDef_25 := c.aux_lem_251.choose m

def aux_sym_297 (m : ℤ) : M.W →ₗ[K] M.W := (aux_decl_110 c m).1

theorem aux_eq_lem_2423 (m : ℤ) (w : M.W) : (aux_decl_110 c m).1 w = aux_sym_297 c m w := rfl

theorem aux_eq_lem_2514 (m : ℤ) (w : M.W) : aux_sym_297 c m (aux_sym_297 c m w) = aux_sym_297 c m w :=
  LinearMap.congr_fun (congrArg Subtype.val (c.aux_lem_251.choose_spec.1 m)) w

theorem aux_eq_zero_lem_1608 {l m : ℤ} (h : l ≠ m) (w : M.W) : aux_sym_297 c l (aux_sym_297 c m w) = 0 :=
  LinearMap.congr_fun (congrArg Subtype.val (c.aux_lem_251.choose_spec.2.1 l m h)) w

theorem sum_eq_lem_669 (w : M.W) : ∑ m ∈ Finset.Icc (-(c.R : ℤ)) c.R, aux_sym_297 c m w = w := by
  have h := LinearMap.congr_fun (congrArg Subtype.val c.aux_lem_251.choose_spec.2.2.1) w
  rw [AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply] at h
  exact h

private theorem aux_mem_lem_2320 (m : ℤ) (w : M.W) : aux_sym_297 c m w ∈ (c.z.step m ⊓ c.z'.step (-m)).aux_sym_241 := by
  rw [← c.aux_lem_251.choose_spec.2.2.2.1 m]
  exact aux_iff_lem_1848.2 ⟨w, aux_mem_lem_1218 w, rfl⟩

theorem aux_mem_lem_2020 (m : ℤ) (w : M.W) : aux_sym_297 c m w ∈ (aux_sym_212 c.z m).aux_sym_241 := (aux_mem_lem_2320 c m w).1

theorem aux_mem_lem_2584 (m : ℤ) (w : M.W) : aux_sym_297 c m w ∈ (aux_sym_212 c.z' (-m)).aux_sym_241 := by
  rw [← aux_eq_lem_10181 _ (Int.cast_neg m).symm]
  exact (aux_mem_lem_2320 c m w).2

private theorem aux_le_lem_197 {l m : ℤ} (h : l ≠ m) :
    Sub.linearMapDef_4 (c.aux_lem_251.choose m) (⊤ : M.Sub Unit) ≤ Sub.linearMapComapDef_2 (aux_decl_110 c l) ⊥ := aux_le_lem_9455 fun _ hw => by
  obtain ⟨v, -, rfl⟩ := aux_iff_lem_1848.1 hw
  exact aux_iff_lem_1065.2 (aux_sym_7702.2 (aux_eq_zero_lem_1608 c h v))

variable {c} {m : ℤ} {w : M.W}

theorem aux_iff_lem_744 : w ∈ (aux_sym_212 c.z m).aux_sym_241 ↔ ∀ l < m, aux_sym_297 c l w = 0 := by
  constructor
  · intro hw l hl
    have : aux_sym_212 c.z m ≤ Sub.linearMapComapDef_2 (aux_decl_110 c l) ⊥ :=
      (c.aux_lem_251.choose_spec.2.2.2.2.1 m).trans_le (iSup₂_le fun i hi => aux_le_lem_197 c (hl.trans_le hi).ne)
    exact aux_sym_7702.1 (aux_iff_lem_1065.1 (aux_lem_11169 this hw))
  · intro h
    rw [← sum_eq_lem_669 c w]
    refine Submodule.sum_mem _ fun l _ => (lt_or_ge l m).elim (fun hl => ?_) fun hl => ?_
    · rw [h l hl]; exact Submodule.zero_mem _
    · exact aux_lem_11169 (aux_lem_13597 _ hl) (aux_mem_lem_2020 c l w)

theorem aux_iff_lem_1702 : w ∈ (aux_sym_212 c.z' (-m)).aux_sym_241 ↔ ∀ l > m, aux_sym_297 c l w = 0 := by
  constructor
  · intro hw l hl
    have : aux_sym_212 c.z' (-m) ≤ Sub.linearMapComapDef_2 (aux_decl_110 c l) ⊥ :=
      (aux_eq_lem_10181 _ (Int.cast_neg m).symm).symm.trans_le <|
        (c.aux_lem_251.choose_spec.2.2.2.2.2.1 m).trans_le (iSup₂_le fun i hi => aux_le_lem_197 c (hi.trans_lt hl).ne')
    exact aux_sym_7702.1 (aux_iff_lem_1065.1 (aux_lem_11169 this hw))
  · intro h
    rw [← sum_eq_lem_669 c w]
    refine Submodule.sum_mem _ fun l _ => (lt_or_ge m l).elim (fun hl => ?_) fun hl => ?_
    · rw [h l hl]; exact Submodule.zero_mem _
    · exact aux_lem_11169 (aux_lem_13597 _ (neg_le_neg hl)) (aux_mem_lem_2584 c l w)

theorem aux_eq_lem_15689 {w' : M.W} (h : ∀ l, -(c.R : ℤ) ≤ l → l ≤ c.R → aux_sym_297 c l w = aux_sym_297 c l w') : w = w' := by
  rw [← sum_eq_lem_669 c w, ← sum_eq_lem_669 c w']
  exact Finset.sum_congr rfl fun l hl => h l (Finset.mem_Icc.1 hl).1 (Finset.mem_Icc.1 hl).2

theorem aux_sym_6552 (h : (c.R : ℤ) < m) (w : M.W) : aux_sym_297 c m w = 0 := by
  simpa only [aux_eq_lem_14655 c.int h, aux_sym_7702] using aux_mem_lem_2020 c m w

theorem aux_sym_8864 (h : m < -(c.R : ℤ)) (w : M.W) : aux_sym_297 c m w = 0 := by
  simpa only [aux_eq_lem_14655 c.aux_sym_3811 (lt_neg_of_lt_neg h), aux_sym_7702] using aux_mem_lem_2584 c m w

theorem aux_eq_zero_lem_322 (h : w ∈ (aux_sym_212 c.z (m + 1)).aux_sym_241) (h' : w ∈ (aux_sym_212 c.z' (-m)).aux_sym_241) : w = 0 :=
  aux_eq_lem_15689 fun l _ _ => by
    rw [map_zero]
    exact (lt_or_ge m l).elim (aux_iff_lem_1702.1 h' l) fun hl => aux_iff_lem_744.1 h l (by omega)

theorem aux_mem_lem_1949 (h : w ∈ (aux_sym_212 c.z m).aux_sym_241) : w - aux_sym_297 c m w ∈ (aux_sym_212 c.z (m + 1)).aux_sym_241 :=
  aux_iff_lem_744.2 fun l hl => by
    rcases eq_or_ne l m with rfl | aux_sym_8036
    · rw [map_sub, aux_eq_lem_2514, sub_self]
    · rw [map_sub, aux_eq_zero_lem_1608 c aux_sym_8036, aux_iff_lem_744.1 h l (by omega), sub_self]

theorem aux_mem_lem_848 (h : w ∈ (aux_sym_212 c.z' (-m)).aux_sym_241) : w - aux_sym_297 c m w ∈ (aux_sym_212 c.z' (-(m - 1))).aux_sym_241 :=
  aux_iff_lem_1702.2 fun l hl => by
    rcases eq_or_ne l m with rfl | aux_sym_8036
    · rw [map_sub, aux_eq_lem_2514, sub_self]
    · rw [map_sub, aux_eq_zero_lem_1608 c aux_sym_8036, aux_iff_lem_1702.1 h l (by omega), sub_self]

theorem aux_eq_lem_15767 (h : w ∈ (aux_sym_212 c.z m).aux_sym_241) (h' : w ∈ (aux_sym_212 c.z' (-m)).aux_sym_241) : aux_sym_297 c m w = w :=
  (sub_eq_zero.1 (aux_eq_zero_lem_322 (aux_mem_lem_1949 h) (Submodule.sub_mem _ h' (aux_mem_lem_2584 c m w)))).symm

theorem aux_iff_lem_555 {S : M.Sub Unit} : aux_sym_6440.AuxNs6352 (swap c).z (swap c).z' S ↔ aux_sym_6440.AuxNs6352 c.z c.z' S := by
  rw [aux_sym_6440.AuxNs6352, aux_sym_6440.AuxNs6352, add_comm]; rfl

theorem i_sup_eq_lem_53 (c : AuxNs66 M) (S : M.Sub Unit) :
    c.aux_decl_958 Unit S = ⨆ m : ℤ, ((S ⊓ aux_sym_212 c.z m) ⊔ aux_sym_212 c.z (m + 1)) ⊓ aux_sym_212 c.z' (-m) := by
  have one : ∀ U : M.Sub Unit, (aux_sym_3244 fun _ : Unit => U) = U := fun U =>
    Sub.ext fun x => (aux_iff_lem_857 _ x).trans ⟨fun h => h (), fun h _ => h⟩
  simp only [AuxNs66.aux_decl_958, one, aux_sym_212, Int.cast_add, Int.cast_one, Int.cast_neg]

theorem aux_mem_lem_2755 {S : M.Sub Unit} (h : w ∈ S.aux_sym_241) (h' : w ∈ (aux_sym_212 c.z m).aux_sym_241) : aux_sym_297 c m w ∈ (c.aux_decl_958 Unit S).aux_sym_241 := by
  rw [i_sup_eq_lem_53]
  refine aux_lem_11169 (le_iSup (fun m => ((S ⊓ aux_sym_212 c.z m) ⊔ aux_sym_212 c.z (m + 1)) ⊓ aux_sym_212 c.z' (-m)) m)
    (aux_iff_lem_830.2 ⟨aux_iff_lem_1491.2 ⟨w, aux_iff_lem_830.2 ⟨h, h'⟩, ?_⟩, aux_mem_lem_2584 c m w⟩)
  rw [← neg_sub]
  exact Submodule.neg_mem _ (aux_mem_lem_1949 h')

end aux_sym_10033.AuxNs1315
end aux_sym_4249
