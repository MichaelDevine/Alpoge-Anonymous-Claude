module

public import Proofs.Measure.MeasureZmodFilter17
public import Proofs.Measure.MeasureMatrixDet16
public import Proofs.Measure.MeasureDistNnreal4
public import Proofs.Measure.MeasureZmodDist39
public import Proofs.Metric.DistNnrealFinset19
public import Proofs.Metric.DistNnrealFinset16
public import Proofs.Measure.MeasureZmodNnrealLe
public import Proofs.Measure.MeasureFilterDistEqZero3
public import Proofs.Measure.MeasureSubgroupTendstoDefs2
public import Proofs.Measure.MeasureFilterDistEq10
public import Proofs.Topology.SubgroupFilterDistLe
public import Proofs.Measure.MeasureFilterContinuousEq3
public import Proofs.Measure.MeasureZmodPrimeEq51

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs77.AuxNs909.AuxNs3077

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

def up {κ m k : ℕ} (aux_sym_9143 : k ≤ m) (β : AuxStruct196 κ k) : AuxStruct196 κ m :=
  (β.1, ⟨β.2, Nat.lt_of_lt_of_le β.2.isLt (Nat.succ_le_succ aux_sym_9143)⟩)

section Helpers

variable {w : aux_sym_9833.AuxNs1686} {κ m k Q q' : ℕ} [NeZero Q] [NeZero q']

private def aux_decl_44 (α : AuxStruct196 κ m) (h : (α.2 : ℕ) ≤ k) : AuxStruct196 κ k := (α.1, ⟨α.2, Nat.lt_succ_of_le h⟩)

private theorem aux_injective_lem_230 (aux_sym_9143 : k ≤ m) : Function.Injective (up (κ := κ) aux_sym_9143) := by
  intro i j hij
  simp only [up, Prod.mk.injEq, Fin.mk.injEq] at hij
  exact Prod.ext hij.1 (Fin.ext hij.2)

private def auxDef_3568 (aux_sym_9143 : k ≤ m) : {α : AuxStruct196 κ m // (α.2 : ℕ) ≤ k} ≃ AuxStruct196 κ k where
  toFun a := aux_decl_44 a.1 a.2
  invFun β := ⟨up aux_sym_9143 β, Nat.lt_succ_iff.mp β.2.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem aux_lem_2270 (aux_sym_9143 : k ≤ m) {R : aux_sym_1797 → (AuxStruct196 κ m → ZMod q')} (hR : AuxNs2909 R) :
    AuxNs2909 fun o β => R o (up aux_sym_9143 β) := by
  have h := aux_lem_17925 hR ((Equiv.piEquivPiSubtypeProd (fun α : AuxStruct196 κ m => (α.2 : ℕ) ≤ k)
    fun _ => ZMod q').trans (Equiv.prodCongr (Equiv.arrowCongr (auxDef_3568 aux_sym_9143) (Equiv.refl _)) (Equiv.refl _)))
  exact aux_sym_9113 (E' := fun o (a : {α : AuxStruct196 κ m // ¬ (α.2 : ℕ) ≤ k}) => R o a.1) h

private def zmodDef_94 (n m : ℕ) (p : ZMod n × ZMod m) : ZMod n := p.1 - ((p.2.val : ℕ) : ZMod n)

private theorem aux_lem_18626 (n m : ℕ) [NeZero n] [NeZero m] : AuxNs234 (zmodDef_94 n m) := by
  intro c
  have e : {p : ZMod n × ZMod m // zmodDef_94 n m p = c} ≃ ZMod m :=
    { toFun := fun p => p.1.2
      invFun := fun x => ⟨(c + ((x.val : ℕ) : ZMod n), x), by simp [zmodDef_94]⟩
      left_inv := by
        rintro ⟨⟨a, b⟩, h⟩
        simp only [zmodDef_94] at h
        apply Subtype.ext
        apply Prod.ext
        · show c + ((b.val : ℕ) : ZMod n) = a
          rw [← h]; ring
        · rfl
      right_inv := fun x => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, ZMod.card, ZMod.card, mul_comm]

private def zmodDef_291 (n m : ℕ) : ZMod n × ZMod m ≃ ZMod n × ZMod m where
  toFun p := (p.1 - ((p.2.val : ℕ) : ZMod n), p.2)
  invFun p := (p.1 + ((p.2.val : ℕ) : ZMod n), p.2)
  left_inv p := Prod.ext (sub_add_cancel _ _) rfl
  right_inv p := Prod.ext (add_sub_cancel_right _ _) rfl

private theorem eq_of_nnreal_lem_154 {Γ : Type} (Z : aux_sym_1797 → Γ) (c : ℝ≥0) (z : w.A.M.F) : aux_decl_921 Z (c • z) = c • aux_decl_921 Z z := by
  have hp := dist_le_lem_121 (aux_lem_5172 Z).1 (aux_lem_5172 Z).2 z
  have hp1 : aux_sym_34 Z (aux_decl_921 Z z) := hp.1
  have hp2 : aux_sym_6129 z (aux_decl_921 Z z) = aux_sym_2804 (aux_decl_921 Z z) ^ 2 := hp.2.1
  have hp3 : ∀ u, aux_sym_34 Z u → aux_sym_6129 z u ≤ aux_sym_6129 (aux_decl_921 Z z) u := fun u hu => hp.2.2.1 u hu
  refine AuxNs6234.aux_eq_lem_5884 (aux_lem_5172 Z).1 (aux_lem_5172 Z).2 ((aux_lem_5172 Z).1.smul c _ hp1)
    (fun v aux_sym_6589 => ?_) ?_
  · rw [aux_sym_10020.aux_sym_1725, aux_sym_10020.aux_sym_1725]
    exact mul_le_mul_of_nonneg_left (hp3 v aux_sym_6589) (NNReal.coe_nonneg c)
  · rw [aux_sym_10020.aux_eq_lem_14871, aux_sym_10020.aux_sym_3973, hp2]
    exact le_of_eq (by ring)

private theorem aux_eq_lem_14063 {Γ Δ : Type} {L : aux_sym_1797 → Γ} {L' : aux_sym_1797 → Δ} (h_step_41376 : Indep L L')
    {x y y' : w.A.M.F} (hx : x.aux_sym_181 = 0) (hxL : aux_sym_34 L x) (hy : aux_sym_34 L' y) (hy' : aux_sym_34 L' y') :
    (x ⊞₂ y) ⊞₂ y' = x ⊞₂ (y ⊞₂ y') := by
  have i0 : AuxNs3846 (0 : w.A.M.F) := aux_lem_17726 (by rw [aux_sym_6440.aux_sym_8397])
  have h_step_29683 : AuxNs3846 (x ⊞₂ 0) := by rw [aux_sym_4274]; exact aux_lem_17726 hx
  have h := (dist_eq_lem_155 (W := w.A.toAuxStruct53) h_step_41376 (aux_lem_17726 hx) i0 h_step_29683 hxL (aux_sym_1256.AuxNs423.aux_sym_10174 L) hy hy').2.2
  simpa only [aux_sym_3680, aux_sym_4274] using h

private def zmodNnrealDef_34 (lam c' : ℝ≥0) (F : AuxStruct196 κ m → AuxStruct302 w (ZMod Q)) (G : AuxStruct196 κ k → AuxStruct302 w (ZMod q'))
    (α : AuxStruct196 κ m) : AuxStruct302 w (ZMod Q × ZMod q') :=
  if h : (α.2 : ℕ) ≤ k then
    AuxNs207.add (AuxNs207.aux_sym_254 (zmodDef_94 Q q') (aux_lem_18626 Q q') (F α))
      (AuxNs207.add (AuxNs207.aux_sym_254 Prod.snd AuxNs207.aux_lem_22134 (AuxStruct302.aux_sym_8746 lam))
        (AuxNs207.aux_sym_254 Prod.snd AuxNs207.aux_lem_22134 (AuxStruct302.smul c' (G (aux_decl_44 α h)))))
  else AuxNs207.aux_sym_254 Prod.fst AuxNs207.aux_lem_22755 (F α)

private theorem of_zmod_dist_lem_6 (aux_sym_9143 : k ≤ m) (lam c' : ℝ≥0) {F H : AuxStruct196 κ m → AuxStruct302 w (ZMod Q)}
    {G : AuxStruct196 κ k → AuxStruct302 w (ZMod q')} {e : AuxStruct196 κ m → ℝ}
    (aux_sym_8976 : ∀ (β : AuxStruct196 κ k) (Z : aux_sym_1797 → ZMod Q) (X' : aux_sym_1797 → ZMod q'), AuxNs2909 (fun o => (Z o, X' o)) →
      dist (aux_decl_921 Z (((F (up aux_sym_9143 β)).Y (fun o => Z o - ((X' o).val : ZMod Q)) ⊞₂ c' • (G β).Y X') ⊞₂
        lam • aux_sym_9505 w.A.toAuxStruct53 X')) ((H (up aux_sym_9143 β)).Y Z) ≤ e (up aux_sym_9143 β))
    (h_step_30432 : ∀ α : AuxStruct196 κ m, k < (α.2 : ℕ) → AuxNs207.aux_sym_7087 (F α) (H α) (e α)) (α : AuxStruct196 κ m) :
    AuxNs207.aux_sym_7087 (AuxNs207.push (zmodNnrealDef_34 lam c' F G α)) (H α) (e α) := by
  intro Z aux_sym_5944
  obtain ⟨X', hX', h_step_23585⟩ := aux_lem_9289 (ZMod q') aux_sym_5944.1
  have h_step_24688 : AuxNs2909 (aux_sym_352 Z X') := aux_sym_3104.2 ⟨aux_sym_5944, hX', h_step_23585.symm⟩
  rw [AuxNs207.aux_eq_lem_14559 _ Z X' h_step_24688]
  by_cases h : (α.2 : ℕ) ≤ k
  · have hL : AuxNs2909 (aux_sym_352 (fun o => Z o - ((X' o).val : ZMod Q)) X') := aux_lem_17925 h_step_24688 (zmodDef_291 Q q')
    obtain ⟨h_step_8996, -, h_step_26368⟩ := aux_sym_3104.1 hL
    have aux_sym_1515 : (zmodNnrealDef_34 lam c' F G α).Y (aux_sym_352 Z X') =
        ((F α).Y (fun o => Z o - ((X' o).val : ZMod Q)) ⊞₂ c' • (G (aux_decl_44 α h)).Y X') ⊞₂
          lam • aux_sym_9505 w.A.toAuxStruct53 X' := by
      unfold zmodNnrealDef_34
      rw [dif_pos h]
      show (F α).Y (fun o => Z o - ((X' o).val : ZMod Q)) ⊞₂
        (lam • aux_sym_9505 w.A.toAuxStruct53 X' ⊞₂ c' • (G (aux_decl_44 α h)).Y X') = _
      rw [aux_sym_7494 (lam • _) (c' • _)]
      exact (aux_eq_lem_14063 h_step_26368 ((F α).mean _ h_step_8996) ((F α).fix _ h_step_8996)
        ((AuxStruct302.smul c' (G (aux_decl_44 α h))).fix X' hX') ((AuxStruct302.aux_sym_8746 lam).fix X' hX')).symm
    rw [aux_sym_1515]
    exact aux_sym_8976 (aux_decl_44 α h) Z X' h_step_24688
  · have aux_sym_1515 : (zmodNnrealDef_34 lam c' F G α).Y (aux_sym_352 Z X') = (F α).Y Z := by
      unfold zmodNnrealDef_34
      rw [dif_neg h]
      rfl
    rw [aux_sym_1515, AuxNs4126.aux_eq_lem_10327 ((F α).fix Z aux_sym_5944)]
    exact h_step_30432 α (by omega) Z aux_sym_5944

private def aux_decl_597 (aux_sym_9143 : k ≤ m) (F : AuxStruct196 κ m → AuxStruct302 w (ZMod Q)) (X : aux_sym_1797 → AuxStruct196 κ m → ZMod Q)
    (R : aux_sym_1797 → AuxStruct196 κ m → ZMod q') (α : AuxStruct196 κ m) : w.A.M.F :=
  if (α.2 : ℕ) ≤ k then (F α).Y (fun o => X o α - (((R o α).val : ℕ) : ZMod Q)) else (F α).Y fun o => X o α

private def zmodNnrealDef_15 (aux_sym_9143 : k ≤ m) (lam c' : ℝ≥0) (G : AuxStruct196 κ k → AuxStruct302 w (ZMod q')) (R : aux_sym_1797 → AuxStruct196 κ m → ZMod q')
    (β : AuxStruct196 κ k) : w.A.M.F :=
  lam • aux_sym_9505 w.A.toAuxStruct53 (fun o => R o (up aux_sym_9143 β)) ⊞₂ c' • (G β).Y fun o => R o (up aux_sym_9143 β)

private def zmodNnrealDef_8 (aux_sym_9143 : k ≤ m) (lam c' : ℝ≥0) (G : AuxStruct196 κ k → AuxStruct302 w (ZMod q')) (R : aux_sym_1797 → AuxStruct196 κ m → ZMod q')
    (α : AuxStruct196 κ m) : w.A.M.F :=
  if h : (α.2 : ℕ) ≤ k then zmodNnrealDef_15 aux_sym_9143 lam c' G R (aux_decl_44 α h) else 0

private theorem aux_sym_2044 (aux_sym_9143 : k ≤ m) (c a b lam c' : ℝ≥0) (ha : a = c * lam) (hb : b = c * c')
    (F : AuxStruct196 κ m → AuxStruct302 w (ZMod Q)) (G : AuxStruct196 κ k → AuxStruct302 w (ZMod q'))
    (X : aux_sym_1797 → AuxStruct196 κ m → ZMod Q) (R : aux_sym_1797 → AuxStruct196 κ m → ZMod q') (hV : AuxNs2909 fun o α => (X o α, R o α))
    (hU : AuxNs2909 fun o β => R o (up aux_sym_9143 β)) :
    (AuxNs207.aux_sym_254 (zmodDef_214 (κ := κ) (m := m) (k := k) Q q') (AuxNs207.aux_lem_18682 _)
      (zmodDef_272 (AuxStruct302.smul c (AuxStruct302.aux_decl_151 F)) (AuxNs207.add (AuxStruct302.aux_sym_8746 a) (AuxStruct302.smul b (AuxStruct302.aux_decl_151 G))))).Y
        (aux_sym_352 X fun o β => R o (up aux_sym_9143 β)) =
      c • (AuxStruct302.aux_decl_151 (zmodNnrealDef_34 lam c' F G)).Y fun o α => (X o α, R o α) := by
  obtain ⟨h_step_22935, h_step_1174⟩ := (aux_iff_lem_1763 (E := fun α o => (X o α, R o α))).1 hV
  obtain ⟨h_step_4437, h_step_54534⟩ := (aux_iff_lem_1763 (E := fun β o => R o (up aux_sym_9143 β))).1 hU
  have hC := fun α : AuxStruct196 κ m => aux_lem_16178 w.A (fun o => (X o α, R o α))
  have h_step_16104 : ∀ α, AuxNs2909 fun o => R o α := fun α => aux_sym_10511 (h_step_22935 α)
  have h_step_45997 : ∀ α, AuxNs2909 fun o => X o α := fun α => aux_sym_9113 (h_step_22935 α)
  have h_step_13798 : ∀ α o, ((((auxDef_4143 (m := m) k fun β => (((R o (up aux_sym_9143 β)).val : ℕ) : ℤ)) α : ℤ)) : ZMod Q) =
      if (α.2 : ℕ) ≤ k then (((R o α).val : ℕ) : ZMod Q) else 0 := by
    intro α o
    unfold auxDef_4143
    split_ifs with h
    · exact Int.cast_natCast _
    · exact Int.cast_zero
  have hf : (fun α => (F α).Y fun o => X o α -
      ((((auxDef_4143 (m := m) k fun β => (((R o (up aux_sym_9143 β)).val : ℕ) : ℤ)) α : ℤ)) : ZMod Q)) = aux_decl_597 aux_sym_9143 F X R := by
    funext α
    unfold aux_decl_597
    split_ifs with h
    · congr 1; funext o; rw [h_step_13798, if_pos h]
    · congr 1; funext o; rw [h_step_13798, if_neg h, sub_zero]
  have h_step_47110 : ∀ α, aux_decl_597 aux_sym_9143 F X R α ∈ auxDef_11741 w.A (fun o => (X o α, R o α)) := by
    intro α
    unfold aux_decl_597
    split_ifs with h
    · have hS : AuxNs2909 fun o => zmodDef_94 Q q' (X o α, R o α) :=
        AuxNs207.aux_lem_24513 (aux_lem_18626 Q q') _ (h_step_22935 α)
      exact ⟨aux_sym_34.mono ((F α).fix _ hS) (fun ω ω' h => congrArg (zmodDef_94 Q q') h), (F α).mean _ hS⟩
    · exact ⟨aux_sym_34.mono ((F α).fix _ (h_step_45997 α)) (fun ω ω' h => congrArg Prod.fst h), (F α).mean _ (h_step_45997 α)⟩
  have h_step_11700 : ∀ α, zmodNnrealDef_8 aux_sym_9143 lam c' G R α ∈ auxDef_11741 w.A (fun o => (X o α, R o α)) := by
    intro α
    unfold zmodNnrealDef_8
    split_ifs with h
    · have h_step_39879 : aux_sym_9505 w.A.toAuxStruct53 (fun o => R o α) ∈ auxDef_11741 w.A (fun o => (X o α, R o α)) :=
        ⟨aux_sym_34.mono (aux_sym_9660 (h_step_16104 α).1) (fun ω ω' h => congrArg Prod.snd h), AuxNs207.aux_eq_zero_lem_1193 _ (h_step_16104 α).1⟩
      have hG : (G (aux_decl_44 α h)).Y (fun o => R o α) ∈ auxDef_11741 w.A (fun o => (X o α, R o α)) :=
        ⟨aux_sym_34.mono ((G _).fix _ (h_step_16104 α)) (fun ω ω' h => congrArg Prod.snd h), (G _).mean _ (h_step_16104 α)⟩
      exact (hC α).box _ ((hC α).smul lam _ h_step_39879) _ ((hC α).smul c' _ hG)
    · exact ⟨AuxNs207.aux_lem_18798 _, AuxNs207.aux_eq_zero_lem_312⟩
  have h1 : aux_sym_4518 Finset.univ (zmodNnrealDef_15 aux_sym_9143 lam c' G R) = aux_sym_4518 Finset.univ (zmodNnrealDef_8 aux_sym_9143 lam c' G R) := by
    obtain ⟨K, hK, hmem, -⟩ := aux_mem_lem_1470 h_step_1174 (x := zmodNnrealDef_8 aux_sym_9143 lam c' G R)
      fun α => ⟨aux_lem_17726 (h_step_11700 α).2, (h_step_11700 α).1⟩
    have e1 := finset_eq_lem_154 hK (zmodNnrealDef_8 aux_sym_9143 lam c' G R) hmem (up aux_sym_9143) Finset.univ
      fun i _ j _ hij => aux_injective_lem_230 aux_sym_9143 hij
    have e2 := finset_card_eq_zero_lem_2 hK (zmodNnrealDef_8 aux_sym_9143 lam c' G R) hmem _ Finset.univ (Finset.univ.image (up aux_sym_9143)) rfl
      (Finset.subset_univ _) fun α _ hα => by
        unfold zmodNnrealDef_8
        rw [dif_neg]
        intro h
        exact hα (Finset.mem_image.2 ⟨aux_decl_44 α h, Finset.mem_univ _, rfl⟩)
    rw [e2, ← e1]
    congr 1
    funext β
    unfold zmodNnrealDef_8
    rw [dif_pos (show ((up aux_sym_9143 β).2 : ℕ) ≤ k from Nat.lt_succ_iff.mp β.2.isLt)]
    rfl
  have h2 : lam • aux_sym_9505 w.A.toAuxStruct53 (fun o β => R o (up aux_sym_9143 β)) ⊞₂
      c' • aux_sym_4518 Finset.univ (fun β => (G β).Y fun o => R o (up aux_sym_9143 β)) = aux_sym_4518 Finset.univ (zmodNnrealDef_15 aux_sym_9143 lam c' G R) := by
    have h_step_54226 : aux_sym_9505 w.A.toAuxStruct53 (fun o β => R o (up aux_sym_9143 β)) =
        aux_sym_4518 Finset.univ fun β => aux_sym_9505 w.A.toAuxStruct53 fun o => R o (up aux_sym_9143 β) :=
      (finset_eq_lem_162 w.A h_step_54534 fun β => (h_step_4437 β).1).symm
    rw [h_step_54226, aux_sym_1256.aux_sym_670, aux_sym_1256.aux_sym_670]
    exact (dist_finset_eq_lem_6 w.A h_step_54534
      (fun β => (aux_lem_16178 w.A _).smul lam _ ⟨aux_sym_9660 (h_step_4437 β).1, AuxNs207.aux_eq_zero_lem_1193 _ (h_step_4437 β).1⟩)
      (fun β => (aux_lem_16178 w.A _).smul c' _ ⟨(G β).fix _ (h_step_4437 β), (G β).mean _ (h_step_4437 β)⟩)).2
  have h3 := (dist_finset_eq_lem_6 w.A h_step_1174 h_step_47110 h_step_11700).2
  have h4 : (fun α => aux_decl_597 aux_sym_9143 F X R α ⊞₂ zmodNnrealDef_8 aux_sym_9143 lam c' G R α) =
      fun α => (zmodNnrealDef_34 lam c' F G α).Y fun o => (X o α, R o α) := by
    funext α
    unfold aux_decl_597 zmodNnrealDef_8 zmodNnrealDef_34
    split_ifs with h
    · rfl
    · rw [aux_sym_4274]; rfl
  show c • aux_sym_4518 Finset.univ (fun α => (F α).Y fun o => X o α -
      ((((auxDef_4143 (m := m) k fun β => (((R o (up aux_sym_9143 β)).val : ℕ) : ℤ)) α : ℤ)) : ZMod Q)) ⊞₂
      (a • aux_sym_9505 w.A.toAuxStruct53 (fun o β => R o (up aux_sym_9143 β)) ⊞₂
        b • aux_sym_4518 Finset.univ (fun β => (G β).Y fun o => R o (up aux_sym_9143 β))) = _
  rw [hf, ha, hb, mul_smul, mul_smul, ← aux_sym_7451, ← aux_sym_7451, h2, h1, h3, h4]
  rfl

end Helpers

theorem sum_of_zmod_dist_lem_2 {w : aux_sym_9833.AuxNs1686} {κ m k Q q' : ℕ} [NeZero Q] [NeZero q'] (aux_sym_9143 : k ≤ m)
    (c a b lam c' : ℝ≥0) (ha : a = c * lam) (hb : b = c * c')
    {F H : AuxStruct196 κ m → AuxStruct302 w (ZMod Q)} {G : AuxStruct196 κ k → AuxStruct302 w (ZMod q')} {e : AuxStruct196 κ m → ℝ} (he : ∀ α, 0 ≤ e α)
    (aux_sym_8976 : ∀ (β : AuxStruct196 κ k) (Z : aux_sym_1797 → ZMod Q) (X' : aux_sym_1797 → ZMod q'), AuxNs2909 (fun o => (Z o, X' o)) →
      dist (aux_decl_921 Z (((F (up aux_sym_9143 β)).Y (fun o => Z o - ((X' o).val : ZMod Q)) ⊞₂ c' • (G β).Y X') ⊞₂
        lam • aux_sym_9505 w.A.toAuxStruct53 X')) ((H (up aux_sym_9143 β)).Y Z) ≤ e (up aux_sym_9143 β))
    (h_step_30432 : ∀ α : AuxStruct196 κ m, k < (α.2 : ℕ) → AuxNs207.aux_sym_7087 (F α) (H α) (e α)) :
    AuxNs207.aux_sym_7087 (zmodDef_78 (AuxStruct302.smul c (AuxStruct302.aux_decl_151 F)) (AuxNs207.add (AuxStruct302.aux_sym_8746 a) (AuxStruct302.smul b (AuxStruct302.aux_decl_151 G))))
      (AuxStruct302.smul c (AuxStruct302.aux_decl_151 H)) (c * √(∑ α, e α ^ 2)) := by
  have hN := AuxNs207.aux_sym_7087.smul c (AuxNs207.aux_sym_7087.aux_decl_151 fun α => of_zmod_dist_lem_6 (F := F) (H := H) (G := G) aux_sym_9143 lam c' aux_sym_8976 h_step_30432 α)
  intro X hX
  obtain ⟨R, hR, h_step_23585⟩ := aux_lem_9289 (AuxStruct196 κ m → ZMod q') hX.1
  have hXR : AuxNs2909 (aux_sym_352 X R) := aux_sym_3104.2 ⟨hX, hR, h_step_23585.symm⟩
  have hV : AuxNs2909 fun o α => (X o α, R o α) := aux_lem_17925 hXR AuxNs207.auxDef_10805
  have hU := aux_lem_2270 aux_sym_9143 hR
  have h_step_36681 : AuxNs2909 (aux_sym_352 X fun o β => R o (up aux_sym_9143 β)) :=
    aux_sym_3104.2 ⟨hX, hU, Indep.mono h_step_23585.symm (fun _ _ h => h) fun ω ω' h => by simp only [h]⟩
  have aux_sym_1515 : (zmodDef_78 (AuxStruct302.smul c (AuxStruct302.aux_decl_151 F)) (AuxNs207.add (AuxStruct302.aux_sym_8746 a) (AuxStruct302.smul b (AuxStruct302.aux_decl_151 G)))).Y X =
      ((AuxStruct302.aux_decl_151 fun α => AuxNs207.push (zmodNnrealDef_34 lam c' F G α)).smul c).Y X := by
    show (AuxNs207.push _).Y X = c • (AuxStruct302.aux_decl_151 fun α => AuxNs207.push (zmodNnrealDef_34 lam c' F G α)).Y X
    rw [AuxNs207.aux_eq_lem_14559 _ X _ h_step_36681, aux_sym_2044 aux_sym_9143 c a b lam c' ha hb F G X R hV hU, eq_of_nnreal_lem_154,
      ← AuxNs207.aux_eq_lem_6429 (zmodNnrealDef_34 lam c' F G) X hX, AuxNs207.aux_eq_lem_14559 _ X R hXR]
    rfl
  rw [aux_sym_1515]
  exact hN X hX

end aux_sym_10207.AuxNs77.AuxNs909.AuxNs3077
