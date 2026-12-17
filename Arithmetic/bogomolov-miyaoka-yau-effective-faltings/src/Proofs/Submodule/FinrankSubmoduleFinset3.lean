import Proofs.IntermediateField.IntermediateFieldDerivationTrace
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2

namespace aux_sym_5167.AuxNs6291

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F]

private theorem aux_lem_8233 (P : aux_sym_9762 k F) (a : F) : P.aux_decl_218 (P.aux_sym_61 a) a := Or.inr le_rfl

private theorem finsupp_eq_lem_38 (P : aux_sym_9762 k F) (m : ℤ) :
    AuxNs84.aux_sym_377 (Finsupp.single P m : AuxNs84 k F) = m := by
  unfold AuxNs84.aux_sym_377
  exact Finsupp.sum_single_index rfl

private theorem finsupp_sum_eq_of_finset_lem_9 [AuxNs699 k F] (s : Finset (aux_sym_9762 k F)) (c : aux_sym_9762 k F → ℤ) :
    AuxNs84.aux_sym_377 (∑ P ∈ s, Finsupp.single P (c P) : AuxNs84 k F) = ∑ P ∈ s, c P := by
  induction s using Finset.induction_on with
  | empty => simp [AuxNs84.aux_sym_377]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, AuxNs84.aux_lem_25787, finsupp_eq_lem_38, ih]

private theorem finsupp_sum_eq_of_finset_lem (s : Finset (aux_sym_9762 k F)) (c : aux_sym_9762 k F → ℤ) (R : aux_sym_9762 k F) :
    (∑ P ∈ s, Finsupp.single P (c P) : AuxNs84 k F) R = if R ∈ s then c R else 0 := by
  rw [Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply]

private theorem ne_of_finset_lem_8 [AuxNs699 k F] (h_step_6363 : finrankDef_48) (hI : auxDef_4706) (hM : auxDef_6758)
    (hC : algHomDef_173) (Q : aux_sym_9762 k F) (S T : Finset (aux_sym_9762 k F)) (h_step_22712 : Q ∉ S) (h_step_49029 : Q ∉ T)
    (hST : Disjoint S T) (N : ℕ) (c : aux_sym_9762 k F → ℕ) :
    ∃ u : F, (∀ P ∈ S, P.aux_decl_218 N (u - 1)) ∧ (∀ P ∈ T, P.aux_decl_218 (c P) u) ∧ ∀ P, P ≠ Q → P.aux_decl_218 0 u := by
  set g : ℤ := (aux_sym_2928 k F : ℤ) with hg
  have hg0 : (0 : ℤ) ≤ g := Nat.cast_nonneg _
  set K : ℤ := (N : ℤ) * S.card with hK
  have hK0 : 0 ≤ K := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  set C : ℤ := ∑ P ∈ T, (c P : ℤ) with hC'
  have aux_sym_9176 : 0 ≤ C := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  set m : ℤ := 2 * g + K + C with hm
  set aux_sym_8132 : AuxNs84 k F := Finsupp.single Q m with h_step_49202
  set aux_sym_6401 : AuxNs84 k F := ∑ P ∈ S, Finsupp.single P (N : ℤ) with h_step_10266
  set aux_sym_5392 : AuxNs84 k F := ∑ P ∈ T, Finsupp.single P (c P : ℤ) with h_step_50840
  have h_step_36950 : ∀ R, aux_sym_8132 R = if R = Q then m else 0 := by
    intro R
    simp [aux_sym_8132, Finsupp.single_apply, eq_comm]
  have h_step_48966 : ∀ R, aux_sym_6401 R = if R ∈ S then (N : ℤ) else 0 := fun R =>
    finsupp_sum_eq_of_finset_lem S (fun _ => (N : ℤ)) R
  have h_step_24382 : ∀ R, aux_sym_5392 R = if R ∈ T then (c R : ℤ) else 0 := fun R =>
    finsupp_sum_eq_of_finset_lem T (fun P => (c P : ℤ)) R
  have h_step_39355 : ∀ R, 0 ≤ aux_sym_5392 R := fun R => by rw [h_step_24382]; split_ifs <;> simp
  have h_step_49755 : ∀ R, 0 ≤ aux_sym_6401 R := fun R => by rw [h_step_48966]; split_ifs <;> simp
  have aux_sym_10281 : aux_sym_8132.aux_sym_377 = m := finsupp_eq_lem_38 Q m
  have aux_sym_8429 : aux_sym_6401.aux_sym_377 = K := by
    rw [h_step_10266, finsupp_sum_eq_of_finset_lem_9, Finset.sum_const, nsmul_eq_mul, hK, mul_comm]
  have aux_sym_3391 : aux_sym_5392.aux_sym_377 = C := finsupp_sum_eq_of_finset_lem_9 T _
  have aux_sym_1305 := h_step_6363 k F aux_sym_8132 (by rw [aux_sym_10281]; linarith)
  have f1 := h_step_6363 k F (aux_sym_8132 - aux_sym_6401) (by rw [AuxNs84.aux_lem_22815, aux_sym_10281, aux_sym_8429]; linarith)
  have f2 := h_step_6363 k F (aux_sym_8132 - aux_sym_5392) (by rw [AuxNs84.aux_lem_22815, aux_sym_10281, aux_sym_3391]; linarith)
  have aux_sym_2616 := h_step_6363 k F (aux_sym_8132 - aux_sym_6401 - aux_sym_5392) (by rw [AuxNs84.aux_lem_22815, AuxNs84.aux_lem_22815, aux_sym_10281, aux_sym_8429, aux_sym_3391]; linarith)
  rw [aux_sym_10281] at aux_sym_1305
  rw [AuxNs84.aux_lem_22815, aux_sym_10281, aux_sym_8429] at f1
  rw [AuxNs84.aux_lem_22815, aux_sym_10281, aux_sym_3391] at f2
  rw [AuxNs84.aux_lem_22815, AuxNs84.aux_lem_22815, aux_sym_10281, aux_sym_8429, aux_sym_3391] at aux_sym_2616
  have aux_sym_781 : (0 : ℤ) < Module.finrank k (aux_sym_2217 k aux_sym_8132) := by rw [aux_sym_1305]; linarith
  have : FiniteDimensional k (aux_sym_2217 k aux_sym_8132) := Module.finite_of_finrank_pos (by exact_mod_cast aux_sym_781)
  have aux_sym_3516 : (0 : ℤ) < Module.finrank k (aux_sym_2217 k (aux_sym_8132 - aux_sym_6401)) := by rw [f1]; linarith
  have : FiniteDimensional k (aux_sym_2217 k (aux_sym_8132 - aux_sym_6401)) := Module.finite_of_finrank_pos (by exact_mod_cast aux_sym_3516)
  have pf2 : (0 : ℤ) < Module.finrank k (aux_sym_2217 k (aux_sym_8132 - aux_sym_5392)) := by rw [f2]; linarith
  have : FiniteDimensional k (aux_sym_2217 k (aux_sym_8132 - aux_sym_5392)) := Module.finite_of_finrank_pos (by exact_mod_cast pf2)
  have hinf : aux_sym_2217 k (aux_sym_8132 - aux_sym_6401) ⊓ aux_sym_2217 k (aux_sym_8132 - aux_sym_5392) = aux_sym_2217 k (aux_sym_8132 - aux_sym_6401 - aux_sym_5392) := by
    ext f
    rw [Submodule.mem_inf, hI k F, hI k F, hI k F]
    constructor
    · rintro ⟨h1, h2⟩ R
      by_cases hRS : R ∈ S
      · have hRT : R ∉ T := Finset.disjoint_left.mp hST hRS
        have e : (aux_sym_8132 - aux_sym_6401 - aux_sym_5392) R = (aux_sym_8132 - aux_sym_6401) R := by
          simp only [Finsupp.coe_sub, Pi.sub_apply, h_step_24382 R, hRT, ite_false, sub_zero]
        rw [e]
        exact h1 R
      · have e : (aux_sym_8132 - aux_sym_6401 - aux_sym_5392) R = (aux_sym_8132 - aux_sym_5392) R := by
          simp only [Finsupp.coe_sub, Pi.sub_apply, h_step_48966 R, hRS, ite_false, sub_zero]
        rw [e]
        exact h2 R
    · intro h3
      refine ⟨fun R => R.aux_lem_27824 ?_ (h3 R), fun R => R.aux_lem_27824 ?_ (h3 R)⟩
      · simp only [Finsupp.coe_sub, Pi.sub_apply]
        linarith [h_step_39355 R]
      · simp only [Finsupp.coe_sub, Pi.sub_apply]
        linarith [h_step_49755 R]
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq (aux_sym_2217 k (aux_sym_8132 - aux_sym_6401)) (aux_sym_2217 k (aux_sym_8132 - aux_sym_5392))
  rw [hinf] at hsum
  have h_step_55444 := congrArg (Nat.cast : ℕ → ℤ) hsum
  push_cast at h_step_55444
  have hle : aux_sym_2217 k (aux_sym_8132 - aux_sym_6401) ⊔ aux_sym_2217 k (aux_sym_8132 - aux_sym_5392) ≤ aux_sym_2217 k aux_sym_8132 :=
    sup_le (aux_le_lem_9854 hI fun R => by simp only [Finsupp.coe_sub, Pi.sub_apply]; linarith [h_step_49755 R])
      (aux_le_lem_9854 hI fun R => by simp only [Finsupp.coe_sub, Pi.sub_apply]; linarith [h_step_39355 R])
  have heq : aux_sym_2217 k (aux_sym_8132 - aux_sym_6401) ⊔ aux_sym_2217 k (aux_sym_8132 - aux_sym_5392) = aux_sym_2217 k aux_sym_8132 := by
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    have : (Module.finrank k (aux_sym_2217 k (aux_sym_8132 - aux_sym_6401) ⊔ aux_sym_2217 k (aux_sym_8132 - aux_sym_5392) : Submodule k F) : ℤ) =
        Module.finrank k (aux_sym_2217 k aux_sym_8132) := by linarith
    exact_mod_cast this
  have h1 : (1 : F) ∈ aux_sym_2217 k aux_sym_8132 := by
    refine aux_le_lem_9854 hI (fun R => ?_) (by simpa using alg_hom_mem_lem_73 (F := F) hI hC (1 : k))
    rw [h_step_36950]
    split_ifs
    · simp only [Finsupp.coe_zero, Pi.zero_apply]
      linarith
    · simp
  rw [← heq] at h1
  obtain ⟨a, ha, u, hu, hau⟩ := Submodule.mem_sup.mp h1
  refine ⟨u, fun P hP => ?_, fun P hP => ?_, fun P hPQ => ?_⟩
  · have hPQ : P ≠ Q := fun h => h_step_22712 (h ▸ hP)
    have hP' := (hI k F _ a).mp ha P
    have hua : u - 1 = -a := by rw [← hau]; ring
    rw [hua]
    refine P.aux_sym_7075 hM (P.aux_lem_27824 (le_of_eq ?_) hP')
    simp only [Finsupp.coe_sub, Pi.sub_apply, h_step_36950 P, h_step_48966 P, hP, hPQ, ite_true, ite_false]
    ring
  · have hPQ : P ≠ Q := fun h => h_step_49029 (h ▸ hP)
    refine P.aux_lem_27824 (le_of_eq ?_) ((hI k F _ u).mp hu P)
    simp only [Finsupp.coe_sub, Pi.sub_apply, h_step_36950 P, h_step_24382 P, hP, hPQ, ite_true, ite_false]
    ring
  · refine P.aux_lem_27824 ?_ ((hI k F _ u).mp hu P)
    simp only [Finsupp.coe_sub, Pi.sub_apply, h_step_36950 P, hPQ, ite_false]
    linarith [h_step_39355 P]

theorem aux_lem_17518 : auxDef_9554 → auxDef_11134 := by
  intro aux_sym_5944 _ h_step_6363 h_step_40153 hI _ hM hA hC _ _ k F _ _ _ _ S Q h n hQ
  obtain ⟨y, hy⟩ := h_step_40153 k F S h n
  have hfin : {P : aux_sym_9762 k F | P.aux_sym_61 y ≠ 0}.Finite := by
    by_cases hy0 : y = 0
    · simp [hy0, aux_sym_9762.aux_sym_210]
    · exact aux_sym_5944 k F y hy0
  set T := hfin.toFinset.filter (fun P => P ∉ S ∧ P ≠ Q) with hT
  have h_step_51829 : ∀ P, P ∈ T ↔ P.aux_sym_61 y ≠ 0 ∧ P ∉ S ∧ P ≠ Q := by
    intro P
    simp [T]
  set N : ℕ := ∑ P ∈ S, (n P - P.aux_sym_61 y).toNat with hN
  obtain ⟨u, h_step_35209, h_step_3958, h_step_31892⟩ := ne_of_finset_lem_8 h_step_6363 hI hM hC Q S T hQ
    (fun h_step_49029 => ((h_step_51829 Q).mp h_step_49029).2.2 rfl)
    (Finset.disjoint_right.mpr fun P hP => ((h_step_51829 P).mp hP).2.1) N
    (fun P => (-P.aux_sym_61 y).toNat)
  refine ⟨y * u, fun P hP => ?_, fun P h_step_32314 hPQ => ?_⟩
  · have h_step_208 : n P - P.aux_sym_61 y ≤ N := by
      have h1 : (n P - P.aux_sym_61 y).toNat ≤ N :=
        Finset.single_le_sum (f := fun P => (n P - P.aux_sym_61 y).toNat) (fun _ _ => Nat.zero_le _) hP
      have h2 := Int.self_le_toNat (n P - P.aux_sym_61 y)
      omega
    have e : y * u - h P = (y - h P) + y * (u - 1) := by ring
    rw [e]
    exact hA k F P (n P) _ _ (hy P hP)
      (P.aux_lem_27824 (by omega) (P.aux_sym_1014 hM (aux_lem_8233 P y) (h_step_35209 P hP)))
  · by_cases h_step_49800 : P.aux_sym_61 y < 0
    · have h_step_44540 : P ∈ T := (h_step_51829 P).mpr ⟨h_step_49800.ne, h_step_32314, hPQ⟩
      have hc : ((-P.aux_sym_61 y).toNat : ℤ) = -P.aux_sym_61 y := Int.toNat_of_nonneg (by omega)
      have := P.aux_sym_1014 hM (aux_lem_8233 P y) (h_step_3958 P h_step_44540)
      exact P.aux_lem_27824 (by simp only [hc]; omega) this
    · have := P.aux_sym_1014 hM (Or.inr (not_lt.mp h_step_49800) : P.aux_decl_218 0 y) (h_step_31892 P hPQ)
      simpa using this

end aux_sym_5167.AuxNs6291
