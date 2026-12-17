import Proofs.General.AuxModule69

noncomputable section

namespace aux_sym_5167.AuxNs6225.Val.DerivationAlgHomNs4

open AuxNs6291
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K] [AuxNs699 k K]

def derivationDef_88 (X : Frame k K) (a : Derivation ℤ K K) (z : K) : Derivation ℤ K K :=
  a - (a z / X.D z) • X.D.restrictScalars ℤ

variable (L : AuxNs2638)
include L

theorem aux_eq_zero_lem_556 (P : aux_sym_9762 k K) {z : K} (hz : P.aux_sym_61 z = 1) (j : ℤ) : P.aux_decl_4 z j 0 = 0 := by
  have h := L.fld_1145 k K P z 0 0 j (j + 1) (fun _ => 0) hz (Or.inl rfl) (by omega)
    (by simp)
  exact h.2 j (by simp)

theorem eq_of_derivation_lem_436 (X : Frame k K) (P : aux_sym_9762 k K) {z : K} (hz : P.aux_sym_61 z = 1)
    (d : Derivation ℤ k k) (a : Derivation ℤ K K) (hl : AuxNs1031 d a) (f : K) (i : ℤ) :
    P.aux_decl_4 z i (derivationDef_88 X a z f) = d (P.aux_decl_4 z i f) := by
  have hDz := X.aux_ne_zero_lem_598 L.fld_124 L.aux_sym_4124 L.fld_949 P hz
  have h_step_18726 : derivationDef_88 X a z z = 0 := by
    simp only [derivationDef_88, Derivation.sub_apply, Derivation.smul_apply, Derivation.restrictScalars_apply,
      smul_eq_mul]
    rw [div_mul_cancel₀ _ hDz, sub_self]
  have hlift : ∀ c : k, derivationDef_88 X a z (algebraMap k K c) = algebraMap k K (d c) := by
    intro c
    simp only [derivationDef_88, Derivation.sub_apply, Derivation.smul_apply, Derivation.restrictScalars_apply,
      smul_eq_mul, Derivation.map_algebraMap, mul_zero, sub_zero]
    exact hl c
  obtain ⟨-, h⟩ := L.fld_264 k K P z (derivationDef_88 X a z) d hz hlift
  rw [h f i, h_step_18726]
  rw [Finset.sum_eq_zero fun j _ => by rw [aux_eq_zero_lem_556 L P hz, zero_mul, zero_mul], add_zero]

theorem of_derivation_lem_241 (X : Frame k K) (P : aux_sym_9762 k K) {z : K} (hz : P.aux_sym_61 z = 1)
    (d : Derivation ℤ k k) (a : Derivation ℤ K K) (hl : AuxNs1031 d a) {n : ℤ} {f : K}
    (hf : P.aux_decl_218 n f) : P.aux_decl_218 n (derivationDef_88 X a z f) := by
  by_cases h0 : derivationDef_88 X a z f = 0
  · exact Or.inl h0
  refine Or.inr ?_
  by_contra hlt
  replace hlt := not_le.mp hlt
  have aux_sym_8036 := (L.fld_1823 k K P z _ hz h0).2
  rw [eq_of_derivation_lem_436 L X P hz d a hl] at aux_sym_8036
  apply aux_sym_8036
  rcases hf with hf | hf
  · rw [hf, aux_eq_zero_lem_556 L P hz, map_zero]
  · have aux_sym_706 : f ≠ 0 := by
      rintro rfl
      exact h0 (map_zero _)
    rw [(L.fld_1823 k K P z f hz aux_sym_706).1 _ (by omega), map_zero]

theorem aux_lem_28566 (X : Frame k K) (P : aux_sym_9762 k K) (d : Derivation ℤ k k) (a : Derivation ℤ K K)
    (hl : AuxNs1031 d a) (hx : a X.x = 0) {c : k} (ht : P.aux_decl_218 (X.K P + 1) (X.x - algebraMap k K c))
    {η : K} (hη : P.aux_decl_218 (-(2 * X.K P)) η) :
    X.aux_sym_81 P (η * a P.aux_sym_350 / X.D P.aux_sym_350) = -(d c * X.aux_sym_81 P η) := by
  have hz := P.aux_eq_lem_12895 L.fld_1474
  set z := P.aux_sym_350
  set q := a z / X.D z
  have h_step_44255 : derivationDef_88 X a z (X.x - algebraMap k K c) = -algebraMap k K (d c) - q := by
    simp only [derivationDef_88, Derivation.sub_apply, Derivation.smul_apply, Derivation.restrictScalars_apply,
      smul_eq_mul, map_sub, Derivation.map_algebraMap, hx, hl c, X.hD, mul_one, q]
    ring
  have hg := of_derivation_lem_241 L X P hz d a hl ht
  rw [h_step_44255] at hg
  have aux_sym_8200 : P.aux_decl_218 (-(X.K P)) (-(η * (-algebraMap k K (d c) - q))) :=
    P.aux_sym_7075 L.aux_sym_7194 (P.aux_lem_27824 (by omega) (P.aux_sym_1014 L.aux_sym_7194 hη hg))
  have heq : η * a z / X.D z =
      -(η * (-algebraMap k K (d c) - q)) + algebraMap k K (-d c) * η := by
    simp only [q, map_neg]
    ring
  rw [heq, (L.fld_2548 k K X P _ _ 0).1, L.fld_2770 k K X P _ aux_sym_8200,
    (L.fld_2548 k K X P η η (-d c)).2]
  ring

theorem eq_zero_of_derivation_lem_23 (X : Frame k K) (P : aux_sym_9762 k K) (d : Derivation ℤ k k) (a : Derivation ℤ K K)
    (hl : AuxNs1031 d a) (hx : a X.x = 0) (hK : X.K P = -2) (h_step_26621 : P.aux_decl_218 (-1) X.x)
    {η : K} (hη : P.aux_decl_218 (-(2 * X.K P)) η) : X.aux_sym_81 P (η * a P.aux_sym_350 / X.D P.aux_sym_350) = 0 := by
  have hz := P.aux_eq_lem_12895 L.fld_1474
  set z := P.aux_sym_350
  set q := a z / X.D z
  have h_step_44255 : derivationDef_88 X a z X.x = -q := by
    simp only [derivationDef_88, Derivation.sub_apply, Derivation.smul_apply, Derivation.restrictScalars_apply,
      smul_eq_mul, hx, X.hD, mul_one, zero_sub, q]
  have hg := of_derivation_lem_241 L X P hz d a hl h_step_26621
  rw [h_step_44255] at hg
  have hq := P.aux_sym_7075 L.aux_sym_7194 hg
  rw [neg_neg] at hq
  have aux_sym_8200 : P.aux_decl_218 (-(X.K P)) (η * q) := P.aux_lem_27824 (by omega) (P.aux_sym_1014 L.aux_sym_7194 hη hq)
  rw [mul_div_assoc]
  exact L.fld_2770 k K X P _ aux_sym_8200

end aux_sym_5167.AuxNs6225.Val.DerivationAlgHomNs4

namespace aux_sym_5167.AuxNs6225.Val

open AuxNs6291
open scoped Classical

theorem aux_lem_32859 : auxDef_8366 := by
  intro L hO k K _ _ _ _ X s b hb d a hl hx η hη
  obtain ⟨aux_sym_6778, -, -, hfin, hy⟩ := hO k K X s b hb
  have h_step_3894 : ∀ P : aux_sym_9762 k K, P.aux_decl_218 (-(2 * X.K P)) η := by
    intro P
    have h := (L.aux_sym_3971 k K _ η).1 hη P
    simpa [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] using h
  have hxc : ∀ c : k, X.x - algebraMap k K c ≠ 0 := fun c h =>
    aux_sym_6778 (sub_eq_zero.mp h ▸ isAlgebraic_algebraMap c)
  have aux_sym_2202 : ∀ P : aux_sym_9762 k K, X.aux_sym_81 P (η * a P.aux_sym_350 / X.D P.aux_sym_350) =
      ∑ i, if P.aux_decl_218 1 (X.x - algebraMap k K (b i)) then -(d (b i) * X.aux_sym_81 P η) else 0 := by
    intro P
    by_cases h0 : P.aux_decl_218 0 X.x
    · have h1 : P.aux_decl_218 1 (X.x - algebraMap k K (P.val X.x)) := L.aux_sym_7926 k K P _ h0
      obtain ⟨-, -, aux_sym_5082, h_step_47719, h_step_4318⟩ := (hy P).2 _ h1
      have ht : P.aux_decl_218 (X.K P + 1) (X.x - algebraMap k K (P.val X.x)) :=
        Or.inr (by rw [aux_sym_5082]; omega)
      rw [DerivationAlgHomNs4.aux_lem_28566 L X P d a hl hx ht (h_step_3894 P)]
      by_cases hc : P.val X.x ∈ Set.range b
      · obtain ⟨i0, aux_sym_8999⟩ := hc
        rw [Finset.sum_eq_single i0]
        · simp only [aux_sym_8999, h1, ↓reduceIte]
        · intro j _ hj
          refine ite_eq_right_iff.mpr fun aux_sym_1561 => ?_
          exfalso
          have hbj : b j ≠ P.val X.x := by
            rw [← aux_sym_8999]
            exact fun h => hj (hb.inj h)
          have h_step_51736 := h_step_4318 (b j) hbj
          rcases aux_sym_1561 with h | h
          · exact hxc _ h
          · omega
        · simp
      · have hK0 := h_step_47719 hc
        have hr : X.aux_sym_81 P η = 0 := L.fld_2770 k K X P η (by simpa [hK0] using h_step_3894 P)
        rw [hr, mul_zero, neg_zero]
        refine (Finset.sum_eq_zero fun i _ => ?_).symm
        simp
    · have h_step_52772 := ((hy P).1 h0)
      have hx0 : P.aux_sym_61 X.x = -1 := by simpa using h_step_52772.2 0
      rw [DerivationAlgHomNs4.eq_zero_of_derivation_lem_23 L X P d a hl hx h_step_52772.1 (Or.inr hx0.ge) (h_step_3894 P)]
      refine (Finset.sum_eq_zero fun i _ => ?_).symm
      exact ite_eq_right_iff.mpr fun h => absurd ((hy P).2 _ h).1 h0
  have hsupp : ∀ i, (Function.support fun P : aux_sym_9762 k K =>
      if P.aux_decl_218 1 (X.x - algebraMap k K (b i)) then -(d (b i) * X.aux_sym_81 P η) else 0).Finite := by
    intro i
    refine (hfin (b i)).subset fun P hP => ?_
    by_contra h
    exact hP (ite_eq_right_iff.mpr fun h' => absurd h' h)
  unfold aux_sym_1211
  rw [finsum_congr aux_sym_2202, finsum_sum_comm _ _ fun i _ => hsupp i, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold aux_sym_4713
  simp only [finsum_eq_if]
  rw [neg_mul_eq_neg_mul, mul_finsum]
  refine finsum_congr fun P => ?_
  split_ifs <;> ring

end aux_sym_5167.AuxNs6225.Val
