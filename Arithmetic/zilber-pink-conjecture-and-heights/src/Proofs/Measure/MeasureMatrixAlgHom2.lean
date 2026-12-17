module
public import Proofs.Measure.MeasureSubgroupZmod9
public import Proofs.Measure.MeasureZmodLogLe16
public import Proofs.Metric.ZmodDistLogLe16

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {Y N' H' k : ℕ} {G : Subgroup auxDef_4947} [Fintype G]

def auxDef_11766 (hk : k ≤ H') : Fin k → (Bool × Fin H') × G :=
  fun j => ((false, ⟨j, lt_of_lt_of_le j.2 hk⟩), 1)

open Classical in
def auxDef_12044 (Y H' : ℕ) (hk : k ≤ H') (x : Fin k → (Bool × Fin H') × G) : Fin k → (Bool × Fin H') × G :=
  if Function.Injective (fun j => AuxNs5259.aux_sym_118 Y H' (x j).1) then x else auxDef_11766 hk

namespace AuxNs5018

theorem log_sqrt_le_lem_39 (Y N' : ℕ) {r : ℝ} (h : r ≤ Real.sqrt (2 * Real.log ((Y : ℝ) * N'))) :
    r ≤ Real.sqrt (2 * Real.log ((Y * N' : ℕ) : ℝ) + 2) :=
  h.trans (Real.sqrt_le_sqrt (by push_cast; linarith))

theorem aux_le_lem_3074 (Y H' : ℕ) (y : Bool × Fin H') : 1 ≤ AuxNs5259.aux_sym_118 Y H' y := by
  unfold AuxNs5259.aux_sym_118; split_ifs <;> omega

theorem aux_le_lem_867 (Y H' : ℕ) (y : Bool × Fin H') : AuxNs5259.aux_sym_118 Y H' y ≤ Y + H' := by
  have := y.2.2
  unfold AuxNs5259.aux_sym_118; split_ifs <;> omega

omit [Fintype G] in
theorem aux_injective_lem_399 (Y H' : ℕ) (hk : k ≤ H') (x : Fin k → (Bool × Fin H') × G) :
    Function.Injective (fun j => AuxNs5259.aux_sym_118 Y H' (auxDef_12044 Y H' hk x j).1) := by
  unfold auxDef_12044
  split_ifs with h
  · exact h
  · intro i j hij
    simp only [auxDef_11766, AuxNs5259.aux_sym_118, Bool.false_eq_true, ite_false] at hij
    exact Fin.ext (by omega)

theorem of_nnreal_lem_264 (Y N' : ℕ) {θ : ℝ≥0} (hθ : 0 < θ) (g : auxDef_4947) :
    (((aux_sym_1917.aux_sym_8411 ⊤ (finsetDef_12 Y N')).aux_sym_226 θ).move g.1).AuxNs392 :=
  aux_sym_10855.move (aux_sym_10855.scale (of_finset_lem_193 _) (by exact_mod_cast hθ)) g.2

end AuxNs5018

open AuxNs5018 in
def matrixLogSqrtDef (A : aux_sym_279) (Y N' H' : ℕ) (t : ℝ) (θ : ℝ≥0) (hY : 2 ≤ Y) (hN : 2 ≤ N') (h_step_47210 : H' ≤ Y)
    (hk : k ≤ H') (ht : 0 < t) (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (x : Fin k → (Bool × Fin H') × G) :
    AuxNs966 A (2 * Y) t (k * t) (Real.sqrt (2 * Real.log ((Y * N' : ℕ) : ℝ) + 2)) where
  k := k
  aux_sym_9587 j := !![1, -AuxNs5259.aux_sym_118 Y H' (auxDef_12044 Y H' hk x j).1; 0, 1]
  det_eq j := by simp [Matrix.det_fin_two]
  aux_sym_6434 i j hij := by
    intro h
    apply hij
    apply aux_injective_lem_399 Y H' hk x
    simp at h
    show AuxNs5259.aux_sym_118 Y H' (auxDef_12044 Y H' hk x i).1 = AuxNs5259.aux_sym_118 Y H' (auxDef_12044 Y H' hk x j).1
    omega
  sup_le j := by
    have h1 := aux_le_lem_3074 Y H' (auxDef_12044 Y H' hk x j).1
    have h2 := AuxNs5018.aux_le_lem_867 Y H' (auxDef_12044 Y H' hk x j).1
    have h3 : ((AuxNs5259.aux_sym_118 Y H' (auxDef_12044 Y H' hk x j).1).natAbs : ℤ) = AuxNs5259.aux_sym_118 Y H' (auxDef_12044 Y H' hk x j).1 :=
      Int.natAbs_of_nonneg (by omega)
    unfold aux_sym_109
    refine Finset.sup_le fun q _ => ?_
    rcases q with ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> simp <;> omega
  fld_2061 := rfl
  aux_sym_8746 j := aux_sym_1917.F (Setoid.ker (auxDef_13368 Y N' (AuxNs5259.aux_sym_118 Y H' (auxDef_12044 Y H' hk x j).1)))
  fld_1515 j := ((aux_sym_1917.aux_sym_8411 ⊤ (finsetDef_12 Y N')).aux_sym_226 θ).move ((auxDef_12044 Y H' hk x j).2 : auxDef_4947).1
  plus j := ⟨aux_lem_15041 (aux_lem_5531 _ _ _), of_nnreal_lem_264 Y N' hθ _⟩
  aux_sym_9458 j := by
    have hR := log_sqrt_le_lem_35 A.toAuxStruct53 hY hN
    refine ⟨log_sqrt_le_lem_39 Y N' (hR.2.1 _), ?_⟩
    have hs : ((aux_sym_1917.aux_sym_8411 ⊤ (finsetDef_12 Y N')).aux_sym_226 θ).AuxNs392 :=
      aux_sym_10855.scale (of_finset_lem_193 _) (by exact_mod_cast hθ)
    have g2 := ((auxDef_12044 Y H' hk x j).2 : auxDef_4947).2
    show aux_sym_2804 (A.F (((aux_sym_1917.aux_sym_8411 ⊤ (finsetDef_12 Y N')).aux_sym_226 θ).move ((auxDef_12044 Y H' hk x j).2 : auxDef_4947).1)) ≤ _
    rw [(AuxStruct53.aux_eq_zero_lem_665 _ (of_nnreal_lem_264 Y N' hθ _)).2, hs.norm_eq_lem_67 g2,
      (of_finset_lem_193 _).norm_eq_lem_136 (by exact_mod_cast hθ), ← (AuxStruct53.aux_eq_zero_lem_665 A.toAuxStruct53 (of_finset_lem_193 _)).2]
    have h0 : 0 ≤ aux_sym_2804 (A.F (aux_sym_1917.aux_sym_8411 ⊤ (finsetDef_12 Y N'))) := dist_nonneg
    refine log_sqrt_le_lem_39 Y N' ?_
    calc (θ : ℝ) * aux_sym_2804 (A.F (aux_sym_1917.aux_sym_8411 ⊤ (finsetDef_12 Y N')))
        ≤ 1 * aux_sym_2804 (A.F (aux_sym_1917.aux_sym_8411 ⊤ (finsetDef_12 Y N'))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hθ₁) h0
      _ = aux_sym_2804 (finsetDef_215 A.toAuxStruct53 (finsetDef_12 Y N')) := one_mul _
      _ ≤ _ := hR.2.2
  read j := by
    have := aux_le_lem_3074 Y H' (auxDef_12044 Y H' hk x j).1
    simp
    omega

private theorem alg_hom_zmod_of_nnreal_lem (A : aux_sym_279) {t : ℝ} {θ : ℝ≥0} (hY : 2 ≤ Y) (hN : 2 ≤ N') (h_step_47210 : H' ≤ Y)
    (hk : k ≤ H') (ht : 0 < t) (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (x : Fin k → (Bool × Fin H') × G) (P : Nat.Primes)
    (j : Fin k) :
    (matrixLogSqrtDef A Y N' H' t θ hY hN h_step_47210 hk ht hθ hθ₁ x).aux_sym_118 P j =
      ((algebraMap (ZMod (P : ℕ)) (aux_sym_7243 P) ((AuxNs5259.aux_sym_118 Y H' (auxDef_12044 Y H' hk x j).1 : ℤ) : ZMod (P : ℕ)) :
        aux_sym_7243 P) : OnePoint (aux_sym_7243 P)) := by
  rw [map_intCast]
  simp [matrixLogSqrtDef, AuxNs966.aux_sym_118]

private theorem zmod_iff_lem_11 {P : Nat.Primes} (h_step_28053 : Y ≤ (P : ℕ)) (h_step_43370 : (P : ℕ) ≤ Y + H')
    (h_step_26231 : 4 * H' + k ≤ (P : ℕ)) (y : Fin k → (Bool × Fin H') × G) :
    auxDef_8977 (subgroupZmodPrimeDef (P : ℕ) Y H' G) (zmodPrimeDef_18 (P : ℕ) H' k) y ↔
      Function.Injective (fun j => ((AuxNs5259.aux_sym_118 Y H' (y j).1 : ℤ) : ZMod (P : ℕ))) ∧
        ∀ j, ((AuxNs5259.aux_sym_118 Y H' (y j).1 : ℤ) : ZMod (P : ℕ)) ≠ 0 := by
  have hinj : Function.Injective (fun c : ZMod (P : ℕ) =>
      ((algebraMap (ZMod (P : ℕ)) (aux_sym_7932 (P : ℕ)) c : aux_sym_7932 (P : ℕ)) : OnePoint (aux_sym_7932 (P : ℕ)))) :=
    OnePoint.coe_injective.comp (algebraMap (ZMod (P : ℕ)) (aux_sym_7932 (P : ℕ))).injective
  unfold auxDef_8977
  refine and_congr ⟨fun h i j hij => h (by simp only [Function.comp, subgroupZmodPrimeDef, hij]), fun h => hinj.comp h⟩
    (forall_congr' fun j => ⟨?_, fun h0 => ⟨_, rfl, AuxNs5259.zmod_lem_44 h_step_28053 h_step_43370 h_step_26231 _, h0⟩⟩)
  rintro ⟨c, hcs, -, hc0⟩ h0
  exact hc0 ((hinj hcs).symm.trans h0)

theorem iff_of_nnreal_lem_6 (A : aux_sym_279) {t : ℝ} {θ : ℝ≥0} (hY : 2 ≤ Y) (hN : 2 ≤ N') (h_step_47210 : H' ≤ Y) (hk : k ≤ H')
    (ht : 0 < t) (hθ : 0 < θ) (hθ₁ : θ ≤ 1) {P : Nat.Primes} (h_step_28053 : Y ≤ (P : ℕ)) (h_step_43370 : (P : ℕ) ≤ Y + H')
    (h_step_26231 : 4 * H' + k ≤ (P : ℕ)) (x : Fin k → (Bool × Fin H') × G) :
    (matrixLogSqrtDef A Y N' H' t θ hY hN h_step_47210 hk ht hθ hθ₁ x).aux_sym_8606 P ↔
      auxDef_8977 (subgroupZmodPrimeDef (P : ℕ) Y H' G) (zmodPrimeDef_18 (P : ℕ) H' k) (auxDef_12044 Y H' hk x) := by
  rw [zmod_iff_lem_11 h_step_28053 h_step_43370 h_step_26231]
  have hinj : Function.Injective (fun c : ZMod (P : ℕ) =>
      ((algebraMap (ZMod (P : ℕ)) (aux_sym_7243 P) c : aux_sym_7243 P) : OnePoint (aux_sym_7243 P))) :=
    OnePoint.coe_injective.comp (algebraMap (ZMod (P : ℕ)) (aux_sym_7243 P)).injective
  have hf : (matrixLogSqrtDef A Y N' H' t θ hY hN h_step_47210 hk ht hθ hθ₁ x).aux_sym_118 P = fun j => (fun c : ZMod (P : ℕ) =>
      ((algebraMap (ZMod (P : ℕ)) (aux_sym_7243 P) c : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)))
        ((AuxNs5259.aux_sym_118 Y H' (auxDef_12044 Y H' hk x j).1 : ℤ) : ZMod (P : ℕ)) :=
    funext fun j => alg_hom_zmod_of_nnreal_lem A hY hN h_step_47210 hk ht hθ hθ₁ x P j
  unfold AuxNs966.aux_sym_8606
  rw [hf]
  refine and_congr (hinj.of_comp_iff _) (forall_congr' fun j => ?_)
  have h0 : ((0 : aux_sym_7243 P) : OnePoint (aux_sym_7243 P)) = (fun c : ZMod (P : ℕ) =>
      ((algebraMap (ZMod (P : ℕ)) (aux_sym_7243 P) c : aux_sym_7243 P) : OnePoint (aux_sym_7243 P))) 0 := by simp
  rw [h0]
  exact hinj.ne_iff

theorem aux_eq_lem_4521 {P : Nat.Primes} (hk : k ≤ H') {x : Fin k → (Bool × Fin H') × G}
    (hx : auxDef_8977 (subgroupZmodPrimeDef (P : ℕ) Y H' G) (zmodPrimeDef_18 (P : ℕ) H' k) x) : auxDef_12044 Y H' hk x = x := by
  unfold auxDef_12044
  rw [if_pos]
  intro i j hij
  apply hx.1
  dsimp only at hij
  simp only [Function.comp, subgroupZmodPrimeDef, hij]

open Classical in
theorem finset_card_le_lem_38 [NeZero H'] {P : Nat.Primes} (h_step_47210 : H' ≤ Y) (hk : k ≤ H') (h_step_28053 : Y ≤ (P : ℕ))
    (h_step_43370 : (P : ℕ) ≤ Y + H') (h_step_26231 : 4 * H' + k ≤ (P : ℕ)) :
    ((Finset.univ.filter fun x : Fin k → (Bool × Fin H') × G =>
        ¬ auxDef_8977 (subgroupZmodPrimeDef (P : ℕ) Y H' G) (zmodPrimeDef_18 (P : ℕ) H' k) x).card : ℝ) /
      Fintype.card (Fin k → (Bool × Fin H') × G) ≤ (k : ℝ) * (k + 1) / H' := by
  set aux_sym_9380 : (Fin k → Bool × Fin H') → Prop := fun a =>
    ¬ (Function.Injective (fun i => ((AuxNs5259.aux_sym_118 Y H' (a i) : ℤ) : ZMod (P : ℕ))) ∧
      ∀ i, ((AuxNs5259.aux_sym_118 Y H' (a i) : ℤ) : ZMod (P : ℕ)) ≠ 0) with h_step_54407
  have h_step_27863 : (Finset.univ.filter fun x : Fin k → (Bool × Fin H') × G =>
      ¬ auxDef_8977 (subgroupZmodPrimeDef (P : ℕ) Y H' G) (zmodPrimeDef_18 (P : ℕ) H' k) x) =
      Finset.univ.filter fun x : Fin k → (Bool × Fin H') × G => aux_sym_9380 (fun i => (x i).1) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, zmod_iff_lem_11 h_step_28053 h_step_43370 h_step_26231, h_step_54407]
  have hcard : (Finset.univ.filter fun x : Fin k → (Bool × Fin H') × G => aux_sym_9380 (fun i => (x i).1)).card =
      (Finset.univ.filter aux_sym_9380).card * Fintype.card (Fin k → G) := by
    rw [← Finset.card_univ (α := Fin k → G), ← Finset.card_product]
    refine Finset.card_nbij' (fun x => (fun i => (x i).1, fun i => (x i).2))
      (fun aux_sym_1303 i => (aux_sym_1303.1 i, aux_sym_1303.2 i)) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, Finset.coe_product,
        Finset.coe_univ, Set.mem_prod, Set.mem_univ, and_true] at hx ⊢
      exact hx
    · intro aux_sym_1303 hab
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, Finset.coe_product,
        Finset.coe_univ, Set.mem_prod, Set.mem_univ, and_true] at hab ⊢
      exact hab
    · intro x _
      rfl
    · intro aux_sym_1303 _
      rfl
  have h_step_13823 : Fintype.card (Fin k → (Bool × Fin H') × G) =
      Fintype.card (Fin k → Bool × Fin H') * Fintype.card (Fin k → G) := by
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, mul_pow]
  have hG : 0 < Fintype.card (Fin k → G) := Fintype.card_pos
  rw [h_step_27863, hcard, h_step_13823]
  push_cast
  rw [mul_div_mul_right _ _ (by exact_mod_cast hG.ne')]
  convert AuxNs5259.finset_card_lem_4 (H := Y) (p := (P : ℕ)) (by omega) (by omega) (by omega) k using 3

end aux_sym_9833
