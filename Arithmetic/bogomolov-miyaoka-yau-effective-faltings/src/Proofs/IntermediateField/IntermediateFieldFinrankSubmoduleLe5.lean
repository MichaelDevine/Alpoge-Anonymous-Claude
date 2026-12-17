import Proofs.Galois.GaloisIntermediateFieldValuation4
import Proofs.Submodule.SubmoduleLocalRingAlgHom

namespace aux_sym_5167.AuxNs6291.Pair.AuxNs1250

open Module

variable {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F]
  (L : IntermediateField k F) [AuxNs699 k L] [FiniteDimensional L F]

theorem aux_lem_6134 (hL : AuxNs2638) (D : AuxNs84 k F) (hD : ∀ Q, 0 ≤ D Q) :
    ∃ E₀ : AuxNs84 k L, 0 ≤ E₀.aux_sym_377 ∧
      (∀ P : aux_sym_9762 k L, ∃ Q : aux_sym_9762 k F, Q.aux_sym_277 L = P ∧ 0 < Q.aux_sym_5212 L ∧
        D Q < (Q.aux_sym_5212 L : ℤ) * (E₀ P + 1)) ∧
      (finrank L F : ℤ) * E₀.aux_sym_377 ≤ D.aux_sym_377 := by
  classical
  choose S h_step_34360 h_step_53826 using fun P : aux_sym_9762 k L => hL.fld_2777 k L F P
  have hpos : 0 < finrank L F := Module.finrank_pos
  have aux_sym_2099 : ∀ P : aux_sym_9762 k L, ∃ Q ∈ S P, 0 < Q.aux_sym_5212 L ∧
      ∀ Q' ∈ S P, 0 < Q'.aux_sym_5212 L → D Q / (Q.aux_sym_5212 L : ℤ) ≤ D Q' / (Q'.aux_sym_5212 L : ℤ) := by
    intro P
    have aux_sym_8036 : ((S P).filter fun Q => 0 < Q.aux_sym_5212 L).Nonempty := by
      obtain ⟨Q, hQ, h_step_17208⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := S P)
        (f := fun Q => Q.aux_sym_5212 L) (by rw [h_step_53826 P]; omega)
      exact ⟨Q, Finset.mem_filter.mpr ⟨hQ, Nat.pos_of_ne_zero h_step_17208⟩⟩
    obtain ⟨Q, hQ, h_step_27916⟩ := Finset.exists_min_image _ (fun Q => D Q / (Q.aux_sym_5212 L : ℤ)) aux_sym_8036
    rw [Finset.mem_filter] at hQ
    exact ⟨Q, hQ.1, hQ.2, fun Q' hQ' h' => h_step_27916 Q' (Finset.mem_filter.mpr ⟨hQ', h'⟩)⟩
  choose aux_sym_6353 h_step_10800 h_step_3124 h_step_12577 using aux_sym_2099
  set φ : aux_sym_9762 k L → ℤ := fun P => D (aux_sym_6353 P) / ((aux_sym_6353 P).aux_sym_5212 L : ℤ) with hφ
  have h_step_8382 : ∀ P, 0 ≤ φ P := fun P => Int.ediv_nonneg (hD _) (Int.natCast_nonneg _)
  have h_step_54401 : ∀ Q : aux_sym_9762 k F, (Q.aux_sym_5212 L : ℤ) * φ (Q.aux_sym_277 L) ≤ D Q := by
    intro Q
    have h_step_22712 : Q ∈ S (Q.aux_sym_277 L) := (h_step_34360 _ Q).mp rfl
    rcases Nat.eq_zero_or_pos (Q.aux_sym_5212 L) with h0 | h0
    · simp [h0, hD Q]
    · calc (Q.aux_sym_5212 L : ℤ) * φ (Q.aux_sym_277 L) ≤ (Q.aux_sym_5212 L : ℤ) * (D Q / (Q.aux_sym_5212 L : ℤ)) :=
            mul_le_mul_of_nonneg_left (h_step_12577 _ Q h_step_22712 h0) (Int.natCast_nonneg _)
        _ ≤ D Q := Int.mul_ediv_self_le (by omega)
  set B : Finset (aux_sym_9762 k L) := D.support.image fun Q => Q.aux_sym_277 L with hB
  have hsupp : ∀ P, φ P ≠ 0 → P ∈ B := by
    intro P hP
    have hQ : D (aux_sym_6353 P) ≠ 0 := fun h => hP (by simp [hφ, h])
    exact Finset.mem_image.mpr ⟨aux_sym_6353 P, Finsupp.mem_support_iff.mpr hQ, (h_step_34360 P (aux_sym_6353 P)).mpr (h_step_10800 P)⟩
  have aux_sym_8921 : AuxNs84.aux_sym_377 (Finsupp.onFinset B φ hsupp : AuxNs84 k L) = ∑ P ∈ B, φ P := by
    unfold AuxNs84.aux_sym_377
    exact Finsupp.onFinset_sum _ fun _ => rfl
  refine ⟨Finsupp.onFinset B φ hsupp, ?_, ?_, ?_⟩
  · rw [aux_sym_8921]
    exact Finset.sum_nonneg fun P _ => h_step_8382 P
  · intro P
    refine ⟨aux_sym_6353 P, (h_step_34360 P (aux_sym_6353 P)).mpr (h_step_10800 P), h_step_3124 P, ?_⟩
    rw [Finsupp.onFinset_apply, mul_comm]
    exact Int.lt_ediv_add_one_mul_self _ (by exact_mod_cast h_step_3124 P)
  · rw [aux_sym_8921, Finset.mul_sum]
    calc ∑ P ∈ B, (finrank L F : ℤ) * φ P
        = ∑ P ∈ B, ∑ Q ∈ S P, (Q.aux_sym_5212 L : ℤ) * φ P := by
          refine Finset.sum_congr rfl fun P _ => ?_
          rw [← h_step_53826 P, Nat.cast_sum, Finset.sum_mul]
      _ ≤ ∑ P ∈ B, ∑ Q ∈ S P, D Q := by
          refine Finset.sum_le_sum fun P _ => Finset.sum_le_sum fun Q hQ => ?_
          have hb : Q.aux_sym_277 L = P := (h_step_34360 P Q).mpr hQ
          exact hb ▸ h_step_54401 Q
      _ = ∑ P ∈ B, ∑ Q ∈ D.support with Q.aux_sym_277 L = P, D Q := by
          refine Finset.sum_congr rfl fun P _ => (Finset.sum_subset ?_ ?_).symm
          · intro Q hQ
            rw [Finset.mem_filter] at hQ
            exact (h_step_34360 P Q).mp hQ.2
          · intro Q h_step_22712 h_step_22423
            by_contra h
            exact h_step_22423 (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr h, (h_step_34360 P Q).mpr h_step_22712⟩)
      _ = ∑ Q ∈ D.support, D Q :=
          Finset.sum_fiberwise_of_maps_to (fun Q hQ => Finset.mem_image_of_mem _ hQ) _
      _ = D.aux_sym_377 := rfl

theorem finrank_le_of_submodule_lem_12 (hL : AuxNs2638) (D : AuxNs84 k F) (E₀ : AuxNs84 k L)
    (hE : ∀ P : aux_sym_9762 k L, ∃ Q : aux_sym_9762 k F, Q.aux_sym_277 L = P ∧ 0 < Q.aux_sym_5212 L ∧
      D Q < (Q.aux_sym_5212 L : ℤ) * (E₀ P + 1))
    (V : Submodule k F) (h_step_22745 : ∀ v ∈ V, v ∈ L) (h_step_23407 : V ≤ aux_sym_2217 k D) :
    finrank k V ≤ finrank k (aux_sym_2217 k E₀) := by
  have hmem : ∀ v (aux_sym_6589 : v ∈ V), (⟨v, h_step_22745 v aux_sym_6589⟩ : L) ∈ aux_sym_2217 k E₀ := by
    intro v aux_sym_6589
    rw [hL.aux_sym_3971 k L]
    intro P
    by_cases h0 : v = 0
    · subst h0
      exact Or.inl rfl
    obtain ⟨Q, hQP, h_step_18664, aux_sym_10487⟩ := hE P
    have h_step_49562 : (⟨v, h_step_22745 v aux_sym_6589⟩ : L) ≠ 0 := fun h => h0 (congrArg Subtype.val h)
    have h_step_26621 := hL.fld_1711 k L F Q _ h_step_49562
    have h_step_50115 := (hL.aux_sym_3971 k F D v).mp (h_step_23407 aux_sym_6589) Q
    rw [aux_sym_9762.aux_iff_lem_967 _ h0] at h_step_50115
    change Q.aux_sym_61 v = _ at h_step_26621
    rw [hQP] at h_step_26621
    refine Or.inr ?_
    have hlt : (Q.aux_sym_5212 L : ℤ) * (-(E₀ P) - 1) < (Q.aux_sym_5212 L : ℤ) * P.aux_sym_61 ⟨v, h_step_22745 v aux_sym_6589⟩ := by
      rw [← h_step_26621]; linarith
    have := lt_of_mul_lt_mul_left hlt (Int.natCast_nonneg _)
    omega
  have := hL.fld_1753 k L E₀
  let f : V →ₗ[k] aux_sym_2217 k E₀ :=
    { toFun := fun v => ⟨⟨v.1, h_step_22745 v.1 v.2⟩, hmem v.1 v.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine LinearMap.finrank_le_finrank_of_injective (f := f) fun a b h => ?_
  exact Subtype.ext (congrArg (fun x : aux_sym_2217 k E₀ => ((x : L) : F)) h)

end aux_sym_5167.AuxNs6291.Pair.AuxNs1250
