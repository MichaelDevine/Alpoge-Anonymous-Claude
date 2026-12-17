module

public import Proofs.Measure.MeasureMatrixZmod11
public import Proofs.Submodule.SubmodulePrimeFilterDefs2
import Proofs.Measure.MeasureZmodPrimeDefs22
import Proofs.Measure.MeasureMatrixDetEq8
import Proofs.Measure.MeasurableMeasureZmodLe2
import Proofs.Measure.MeasurableMeasureZmod25
import Proofs.Measure.MeasureZmodPrimeEq51
import Proofs.Measure.MeasureFilterContinuousEq3

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829.AuxNs668
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {r n : ℕ}
  {Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)}

open Classical in
def zmodDef_113 (U : Set ℝ) (a : aux_decl_584 r) (Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)) (v₁ v₂ : OnePoint (ZMod p))
    (ℓ : OnePoint (ZMod p) → AuxNs269) (v : OnePoint (ZMod p)) : W.M.F :=
  if v = v₁ ∨ v = v₂ then zmodDef_159 S n (auxDef_280 r n (aux_sym_9676 U)) Z (ℓ v) else zmodDef_159 S n a Z (ℓ v)

private theorem aux_lem_3390 : auxDef_3059 n (0 : aux_decl_584 r) := fun _ =>
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

omit [W.IsDense] in
private theorem aux_lem_18107 : AuxNs3134 (0 : W.M.F) := ⟨∅, aux_sym_4249.aux_sym_1256.AuxNs423.aux_sym_10174 _⟩

private theorem aux_eq_zero_lem_1823 (aux_sym_5944 : AuxNs2909 Z) (v : AuxNs269) : zmodDef_159 S n (0 : aux_decl_584 r) Z v = 0 := by
  have h0 : (0 : aux_decl_584 r) = (0 : ℝ≥0) • (0 : aux_decl_584 r) := (_root_.zero_smul ℝ≥0 (0 : aux_decl_584 r)).symm
  rw [h0, eq_of_nnreal_lem_439 S aux_lem_3390 0 aux_sym_5944 v, aux_sym_10020.nnreal_eq_zero_lem_2]

private theorem aux_eq_zero_lem_1122 (b : aux_decl_584 r) : primeDef_70 p n (0 : aux_decl_584 r) b = 0 := by
  simp [primeDef_70, primeSumDef, aux_sym_9833.Cone.aux_decl_156, aux_sym_9833.aux_sym_23, integralPrimeNnrealDef]

private theorem of_nnreal_lem_437 {f : ℕ → ℝ → ℝ≥0} (hf : aux_sym_9833.AuxNs5949 n f) (k : ℕ) : aux_sym_9833.AuxNs5949 n (k • f) := by
  rw [← Nat.cast_smul_eq_nsmul ℝ≥0 k f]
  exact aux_sym_9833.MeasurableMeasureNs101.of_nnreal_lem_244 hf _

private theorem of_nnreal_lem_468 {U : Set ℝ} (hUI : U ⊆ aux_decl_165 p) {f : ℕ → ℝ → ℝ≥0} (hfU : ∀ j, ∀ μ ∉ U, f j μ = 0)
    (c : ℕ) :
    aux_sym_9833.Cone.aux_decl_156 p n (c • aux_sym_9833.Cone.auxDef_5939 n (aux_sym_9676 U)) f =
      c * ∑ j ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (f j)) (aux_sym_9833.aux_sym_23 p fun μ => μ.toNNReal) := by
  unfold aux_sym_9833.Cone.aux_decl_156
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjn : j < n := Finset.mem_range.mp hj
  unfold integralPrimeNnrealDef
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, aux_sym_9833.Cone.auxDef_5939, hjn, ↓reduceIte, aux_sym_9833.aux_sym_23, Set.indicator, aux_sym_9676]
  by_cases hμU : μ ∈ U
  · have h_step_33305 : μ ∈ aux_decl_165 p := hUI hμU
    simp only [hμU, h_step_33305, ↓reduceIte, nsmul_eq_mul]
    push_cast
    ring
  · simp only [hμU, ↓reduceIte, hfU j μ hμU, _root_.smul_zero]
    split_ifs <;> simp

open Classical in
theorem card_le_of_zmod_nnreal_lem_11 (hW : aux_sym_9833.auxDef_5356) (hn : 1 ≤ n) (aux_sym_5944 : AuxNs2909 Z) {U : Set ℝ} (hUo : IsOpen U)
    (hUI : U ⊆ aux_decl_165 p) {lam : ℝ≥0} (h_step_11736 : AuxNs149 p (aux_sym_9676 U) lam) {a : aux_decl_584 r} (ha : auxDef_3059 n a)
    (haI : auxDef_13596 p a) (h_step_30175 : nnrealDef_23 p (fun μ => μ.toNNReal) a) (haU : ∀ i j, ∀ μ ∉ U, a i j μ = 0)
    {v₁ v₂ : OnePoint (ZMod p)} (h₁₂ : v₁ ≠ v₂) {K : Finset (OnePoint (ZMod p))} (h₁ : v₁ ∉ K)
    (h₂ : v₂ ∉ K) (ℓ : OnePoint (ZMod p) → AuxNs269) (hℓ : ∀ v, (ℓ v).aux_sym_205 p = v) (s : OnePoint (ZMod p)) :
    (K.card : ℝ) * aux_sym_2804 (zmodDef_159 S n a Z (ℓ s)) ^ 2 + aux_sym_6129 (zmodDef_34 S n (aux_sym_10817 r n (aux_sym_9676 U)) Z 0) (zmodDef_159 S n a Z (ℓ s)) ≤
      aux_sym_6129 (aux_sym_312 p (insert v₁ (insert v₂ K)) (zmodDef_113 S U a Z v₁ v₂ ℓ) s) (zmodDef_159 S n a Z (ℓ s)) := by
  classical
  have h_step_14736 : MeasurableSet U := hUo.measurableSet
  have hB : aux_sym_9833.AuxNs5949 n (aux_sym_9833.Cone.auxDef_5939 n (aux_sym_9676 U)) :=
    aux_sym_9833.Cone.AuxNs6610.of_measurable_lem_11 hW h_step_14736 hUI le_rfl
  have hUT : auxDef_3059 n (auxDef_280 r n (aux_sym_9676 U)) := fun _ => of_nnreal_lem_437 hB _
  have h_step_43910 : auxDef_3059 n (aux_sym_10817 r n (aux_sym_9676 U)) := fun _ => of_nnreal_lem_437 hB _
  have h_step_22932 : AuxNs3837 p (auxDef_280 r n (aux_sym_9676 U)) := by
    intro i j μ _
    simp only [auxDef_280, Pi.smul_apply, Fin.val_castSucc, Fin.val_succ]
    exact nsmul_le_nsmul_left (by positivity) (by omega)
  let y : OnePoint (ZMod p) → aux_decl_584 r := fun v => if v = v₁ ∨ v = v₂ then auxDef_280 r n (aux_sym_9676 U) else a
  have hy : ∀ v, auxDef_3059 n (y v) := fun v => by
    dsimp only [y]; split_ifs
    · exact hUT
    · exact ha
  have aux_sym_3898 : ∀ v (i : Fin r) (l : ℕ), ∀ μ ∈ aux_decl_165 p, (∃ i' l', a i' l' μ ≠ 0) →
      y v i.castSucc l μ ≤ y v i.succ l μ + μ.toNNReal := by
    intro v i l μ hμ aux_sym_8036
    dsimp only [y]
    split_ifs
    · have hμU : μ ∈ U := by
        by_contra h
        obtain ⟨i', l', h'⟩ := aux_sym_8036
        exact h' (haU i' l' μ h)
      simp only [auxDef_280, Pi.smul_apply, Fin.val_castSucc, Fin.val_succ]
      have hb : aux_sym_9833.Cone.auxDef_5939 n (aux_sym_9676 U) l μ ≤ μ.toNNReal := by
        unfold aux_sym_9833.Cone.auxDef_5939
        split_ifs
        · simp [aux_sym_9676, hμU]
        · simp
      have hi := i.isLt
      have hr : r - (i : ℕ) = (r - ((i : ℕ) + 1)) + 1 := by omega
      rw [hr, succ_nsmul]
      exact add_le_add le_rfl hb
    · exact h_step_30175 i l μ hμ
  have h_step_36581 : ∀ v, ℓ v = none → AuxNs3837 p (y v) := fun v _ => by
    dsimp only [y]; split_ifs
    · exact h_step_22932
    · exact haI.1
  have key := sum_le_of_zmod_finset_lem_11 S hW hn aux_sym_5944 ha haI (insert v₁ (insert v₂ K)) y (fun _ => (0 : aux_decl_584 r)) hy
    (fun _ => aux_lem_3390) (fun _ _ _ _ _ => le_rfl) aux_sym_3898 ℓ ℓ hℓ hℓ h_step_36581 (fun _ => (0 : W.M.F))
    (fun _ => aux_lem_18107) (ℓ s)
  have h_step_23817 : aux_sym_312 p (insert v₁ (insert v₂ K))
      (fun v => zmodDef_159 S n (y v) Z (ℓ v) ⊞₂ zmodDef_159 S n (0 : aux_decl_584 r) Z (ℓ v) ⊞₂ (0 : W.M.F)) ((ℓ s).aux_sym_205 p) =
      aux_sym_312 p (insert v₁ (insert v₂ K)) (zmodDef_113 S U a Z v₁ v₂ ℓ) s := by
    rw [hℓ s]
    congr 1
    funext v
    simp only [aux_eq_zero_lem_1823 S aux_sym_5944, aux_sym_10020.aux_sym_4274, zmodDef_113, y]
    split_ifs <;> rfl
  refine le_trans ?_ (key.trans_eq (congrArg (fun x => aux_sym_6129 x (zmodDef_159 S n a Z (ℓ s))) h_step_23817))
  set A := zmodDef_159 S n a Z (ℓ s) with h_step_53407
  have hA : aux_sym_2804 A ^ 2 = primeSumDef p n a a := by
    rw [← aux_sym_10020.aux_sym_2604]; exact aux_eq_lem_2989 S ha ha aux_sym_5944 (ℓ s)
  have hV : aux_sym_6129 (zmodDef_34 S n (aux_sym_10817 r n (aux_sym_9676 U)) Z 0) A = primeSumDef p n (aux_sym_10817 r n (aux_sym_9676 U)) a := by
    have e : zmodDef_34 S n (aux_sym_10817 r n (aux_sym_9676 U)) Z 0 = zmodDef_159 S n (aux_sym_10817 r n (aux_sym_9676 U)) Z (ℓ s) := by
      rw [aux_eq_lem_16253 S h_step_43910 (fun _ => rfl) aux_sym_5944 (ℓ s)]
      exact aux_eq_lem_16253 S h_step_43910 (fun _ => rfl) aux_sym_5944 (some 0)
    rw [e]; exact aux_eq_lem_2989 S h_step_43910 ha aux_sym_5944 (ℓ s)
  let Dg : Fin (r + 1) → ℝ := fun i =>
    ∑ j ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (a i j)) (aux_sym_9833.aux_sym_23 p fun μ => μ.toNNReal)
  have hUg : primeSumDef p n (auxDef_280 r n (aux_sym_9676 U)) a = ∑ i : Fin (r + 1), ((r - (i : ℕ) : ℕ) : ℝ) * Dg i :=
    Finset.sum_congr rfl fun i _ => of_nnreal_lem_468 hUI (fun j μ hμ => haU i j μ hμ) _
  have h_step_7513 : primeSumDef p n (aux_sym_10817 r n (aux_sym_9676 U)) a = ∑ i : Fin (r + 1), (r : ℝ) * Dg i :=
    Finset.sum_congr rfl fun i _ => of_nnreal_lem_468 hUI (fun j μ hμ => haU i j μ hμ) _
  have aux_sym_4448 : primeFinsetSumDef_8 p n a = 2 * ∑ i, aux_sym_7793 r i * Dg i := rfl
  have h_step_50466 : 2 * ∑ i : Fin (r + 1), ((r - (i : ℕ) : ℕ) : ℝ) * Dg i - 2 * ∑ i, aux_sym_7793 r i * Dg i =
      ∑ i : Fin (r + 1), (r : ℝ) * Dg i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : (i : ℕ) ≤ r := Nat.lt_succ_iff.mp i.isLt
    rw [Nat.cast_sub hi]
    unfold aux_sym_7793
    ring
  have hm₁ : v₁ ∉ insert v₂ K := by simp [h₁₂, h₁]
  have hy1 : y v₁ = auxDef_280 r n (aux_sym_9676 U) := ite_eq_left (Or.inl rfl)
  have hy2 : y v₂ = auxDef_280 r n (aux_sym_9676 U) := ite_eq_left (Or.inr rfl)
  have h_step_15471 : ∀ v ∈ K, primeSumDef p n (y v) a + primeDef_70 p n (0 : aux_decl_584 r) a = primeSumDef p n a a := fun v aux_sym_6589 => by
    have hv1 : v ≠ v₁ := fun e => h₁ (e ▸ aux_sym_6589)
    have aux_sym_3543 : v ≠ v₂ := fun e => h₂ (e ▸ aux_sym_6589)
    have hya : y v = a := ite_eq_right (by rintro (h | h) <;> contradiction)
    rw [hya, aux_eq_zero_lem_1122, add_zero]
  show (K.card : ℝ) * aux_sym_2804 A ^ 2 + aux_sym_6129 (zmodDef_34 S n (aux_sym_10817 r n (aux_sym_9676 U)) Z 0) A ≤
    ∑ v ∈ insert v₁ (insert v₂ K), (primeSumDef p n (y v) a + primeDef_70 p n (0 : aux_decl_584 r) a) - primeFinsetSumDef_8 p n a
  rw [Finset.sum_insert hm₁, Finset.sum_insert h₂, Finset.sum_congr rfl h_step_15471, Finset.sum_const,
    nsmul_eq_mul, hy1, hy2, aux_eq_zero_lem_1122, add_zero, hA, hV, h_step_7513, hUg, aux_sym_4448]
  linarith [h_step_50466]

end aux_sym_10207.AuxNs829.AuxNs668
