import Proofs.Finsupp.FinsuppMod
import Proofs.Valuation.ValuationAlgHomNnrealNeZero

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs105

open Module
open scoped NNReal Classical

theorem aux_sym_4326 (hC : AuxNs2638) {k K : Type} [Field k] [Field K] [Algebra k K] [AuxNs699 k K] (E : AuxNs84 k K)
    (hE : 2 * (aux_sym_2928 k K : ℤ) ≤ E.aux_sym_377) (P Q : aux_sym_9762 k K) :
    ∃ u ∈ aux_sym_2217 k E, u ≠ 0 ∧ P.aux_sym_61 u = -E P ∧ Q.aux_sym_61 u = -E Q := by
  have ex : ∀ R, ∃ u ∈ aux_sym_2217 k E, u ∉ aux_sym_2217 k (E - Finsupp.single R 1) := fun R => SetLike.not_le_iff_exists.mp fun h => by
    have := hC.fld_1753 k K (E - Finsupp.single R 1)
    have h1 := Submodule.finrank_mono h
    have h2 := hC.fld_2718 k K E R hE
    omega
  have aux_sym_9748 : ∀ R, ∀ u ∈ aux_sym_2217 k E, u ∉ aux_sym_2217 k (E - Finsupp.single R 1) → u ≠ 0 ∧ R.aux_sym_61 u = -E R := fun R u h1 h2 => by
    have u0 : u ≠ 0 := fun h => h2 (h ▸ zero_mem _)
    rw [hC.aux_sym_3971] at h1 h2
    refine ⟨u0, not_not.mp fun h => h2 fun T => .inr ?_⟩
    have := (h1 T).resolve_left u0
    rw [Finsupp.sub_apply, Finsupp.single_apply]
    split_ifs with e
    · subst e
      omega
    · omega
  obtain ⟨u, u1, aux_sym_8753⟩ := ex P
  obtain ⟨v, v1, v2⟩ := ex Q
  by_cases h1 : u ∈ aux_sym_2217 k (E - Finsupp.single Q 1)
  swap
  · exact ⟨u, u1, (aux_sym_9748 P u u1 aux_sym_8753).1, (aux_sym_9748 P u u1 aux_sym_8753).2, (aux_sym_9748 Q u u1 h1).2⟩
  by_cases h2 : v ∈ aux_sym_2217 k (E - Finsupp.single P 1)
  swap
  · exact ⟨v, v1, (aux_sym_9748 Q v v1 v2).1, (aux_sym_9748 P v v1 h2).2, (aux_sym_9748 Q v v1 v2).2⟩
  have h3 := aux_sym_9748 P _ (add_mem u1 v1) fun h => aux_sym_8753 ((Submodule.add_mem_iff_left _ h2).mp h)
  exact ⟨_, add_mem u1 v1, h3.1, h3.2, (aux_sym_9748 Q _ (add_mem u1 v1) fun h => v2 ((Submodule.add_mem_iff_right _ h1).mp h)).2⟩

theorem aux_lem_550 (hC : AuxNs2638) (hK : auxDef_11286) (rr : finrankSumDef_3) {L : Type} [Field L] (S : AuxNs5357 L) (conn : S.AuxNs4271)
    (α : S.aux_sym_10325) (hα : α ∉ S.aux_decl_114) (k : ℤ) (hk : 1 ≤ k) (E₀ : ∀ i, AuxNs84 L (S.K i))
    (h0 : ∀ i P, E₀ i P = if α = ⟨i, P⟩ then k else 0) : 2 * (finrank L (S.aux_sym_4509 1 E₀) : ℤ) ≤ ∑ i, S.d i + 2 * k := by
  obtain ⟨-, aux_sym_1945, ge, -, -, mem, -⟩ := hK L S
  obtain ⟨Q, aux_sym_1323, aux_sym_1492⟩ : ∃ Q : ∀ i, aux_sym_9762 L (S.K i), (∀ i, ⟨i, Q i⟩ ∉ S.aux_decl_114) ∧ Q α.1 = α.2 := by
    choose Q hQ using fun i => (S.aux_lem_29640 hC.fld_2430 i).nonempty
    refine ⟨Function.update Q α.1 α.2, fun i => ?_, Function.update_self ..⟩
    rcases eq_or_ne i α.1 with rfl | h
    · rwa [Function.update_self]
    · rw [Function.update_of_ne h]
      exact hQ i
  let E : ∀ i, AuxNs84 L (S.K i) := fun i => Finsupp.single (Q i) (if i = α.1 then k else 1)
  have aux_sym_521 : ∀ β ∈ S.aux_decl_114, β.2 ≠ Q β.1 := fun β hβ h => aux_sym_1323 β.1 (h ▸ hβ)
  have e1 : ∀ β ∈ S.aux_decl_114, E β.1 β.2 = 0 := fun β hβ => Finsupp.single_eq_of_ne (aux_sym_521 β hβ)
  have e0 : ∀ β ∈ S.aux_decl_114, E₀ β.1 β.2 = 0 := fun β hβ => (h0 _ _).trans (if_neg fun h : α = β => hα (h ▸ hβ))
  have dg : ∀ i, (E i).aux_sym_377 = if i = α.1 then k else 1 := fun i => Finsupp.sum_single_index rfl
  obtain ⟨fin, rk⟩ := rr L S 1 E ∅ e1 (fun _ h => h.elim) (fun _ _ h => h.elim) fun i _ => by
    rw [dg]
    split_ifs <;> omega
  have R : ∀ (D : ∀ i, AuxNs84 L (S.K i)) i f, f ∈ (S.X i).R 1 ((1 : ℤ) • S.aux_sym_5043 i + D i) ↔
      ∀ P : aux_sym_9762 L (S.K i), P.aux_decl_218 (-(P.aux_sym_61 (S.gen ⟨i, P⟩) + D i P)) f := fun D i f => by
    rw [Frame.R, hC.aux_sym_3971]
    exact forall_congr' fun P => by rw [(ge ⟨i, P⟩).2]; simp [add_assoc]
  let γ : ∀ i, S.K i := fun i => S.gen ⟨i, Q i⟩ * (Q i).aux_sym_350
  have aux_sym_6713 : ∀ i, γ i ≠ 0 := fun i => mul_ne_zero (ge ⟨i, Q i⟩).1 ((Q i).aux_ne_zero_lem_266 hC.fld_1474)
  have g1 : ∀ i, (Q i).aux_sym_61 (γ i) = (Q i).aux_sym_61 (S.gen ⟨i, Q i⟩) + 1 := fun i => by
    rw [hC.aux_sym_7194 _ _ _ _ _ (ge ⟨i, Q i⟩).1 ((Q i).aux_ne_zero_lem_266 hC.fld_1474), (Q i).aux_eq_lem_12895 hC.fld_1474]
  have reg : ∀ (D : ∀ i, AuxNs84 L (S.K i)) i f, f ∈ (S.X i).R 1 ((1 : ℤ) • S.aux_sym_5043 i + D i) →
      (Q i).aux_decl_218 (1 - D i (Q i)) (f * γ i) := fun D i f h => by
    convert (Q i).aux_sym_1014 hC.aux_sym_7194 ((R D i f).mp h (Q i)) (.inr (g1 i).ge) using 1
    ring
  have h_step_21608 : ∀ (j : {i // i ≠ α.1}) f, f ∈ (S.X j).R 1 ((1 : ℤ) • S.aux_sym_5043 j + E j) → (Q j).aux_decl_218 0 (f * γ j) :=
    fun j f h => by simpa [E, j.2] using reg E j f h
  let Φ : S.aux_sym_4509 1 E →ₗ[L] ({i // i ≠ α.1} → L) :=
    { toFun := fun q j => (Q j).val (q.1 j * γ j)
      map_add' := fun q q' => funext fun j => (congrArg _ (add_mul _ _ _)).trans
        ((Q j).aux_lem_530 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 (h_step_21608 j _ (((mem 1 E _ e1).mp q.2).1 j))
          (h_step_21608 j _ (((mem 1 E _ e1).mp q'.2).1 j)))
      map_smul' := fun c q => funext fun j => (congrArg _ (smul_mul_assoc _ _ _)).trans
        ((Q j).aux_lem_119 hC c (h_step_21608 j _ (((mem 1 E _ e1).mp q.2).1 j))) }
  let e : S.ι → {i // i ≠ α.1} → L := fun i j => if j.1 = i then 1 else 0
  have z : ∀ {i} (P : aux_sym_9762 L (S.K i)), P.val (0 : S.K i) = 0 := fun P =>
    (P.aux_iff_lem_8 hC (.inl rfl)).mpr (.inl rfl)
  have U : ∀ β ∈ S.aux_decl_114, ∃ (u : ∀ i, S.K i) (a : L), (∀ i, u i ∈ (S.X i).R 1 ((1 : ℤ) • S.aux_sym_5043 i + E i)) ∧
      (∀ δ ∈ S.aux_decl_114, δ.2.val (u δ.1 * S.gen δ) = if δ = β then 1 else 0) ∧ a ≠ 0 ∧
        ∀ j : {i // i ≠ α.1}, (Q j).val (u j * γ j) = a * e β.1 j := by
    rintro ⟨i, P⟩ hβ
    have ne : P ≠ Q i := aux_sym_521 _ hβ
    obtain ⟨u, u1, u0, aux_sym_8753, aux_sym_10939⟩ := aux_sym_4326 hC ((S.X i).K + Finsupp.single P 1 + Finsupp.single (Q i) 1) (by
      rw [AuxNs84.aux_lem_25787, AuxNs84.aux_lem_25787, hC.fld_1093, AuxNs84.aux_sym_377, AuxNs84.aux_sym_377, Finsupp.sum_single_index rfl,
        Finsupp.sum_single_index rfl]
      omega) P (Q i)
    have u4 := fun T => ((hC.aux_sym_3971 _ _ _ _).mp u1 T).resolve_left u0
    have aux_sym_7642 : ∀ T : aux_sym_9762 L (S.K i), T.aux_sym_61 (S.gen ⟨i, T⟩) = (S.X i).K T + if ⟨i, T⟩ ∈ S.aux_decl_114 then 1 else 0 :=
      fun T => (ge ⟨i, T⟩).2.trans (by rw [aux_sym_1945])
    have h_step_46119 := fun T : aux_sym_9762 L (S.K i) => hC.aux_sym_7194 _ _ T _ _ u0 (ge ⟨i, T⟩).1
    simp only [Finsupp.add_apply, Finsupp.single_apply, ne, ne.symm, if_true, if_false] at aux_sym_8753 aux_sym_10939 u4
    have p0 : P.aux_sym_61 (u * S.gen ⟨i, P⟩) = 0 := by rw [h_step_46119, aux_sym_7642, if_pos hβ]; omega
    have p1 := (P.aux_iff_lem_31 hC (mul_ne_zero u0 (ge ⟨i, P⟩).1) (.inr p0.ge)).mpr p0
    have aux_sym_6612 : (Q i).aux_sym_61 (u * γ i) = 0 := by rw [hC.aux_sym_7194 _ _ _ _ _ u0 (aux_sym_6713 i), g1, aux_sym_7642, if_neg (aux_sym_1323 i)]; omega
    refine ⟨Pi.single i ((P.val (u * S.gen ⟨i, P⟩))⁻¹ • u), _, fun j => ?_, ?_, mul_ne_zero (inv_ne_zero p1)
      (((Q i).aux_iff_lem_31 hC (mul_ne_zero u0 (aux_sym_6713 i)) (.inr aux_sym_6612.ge)).mpr aux_sym_6612), ?_⟩
    · rcases eq_or_ne j i with rfl | h
      swap
      · exact Pi.single_eq_of_ne (M := S.K) h _ ▸ zero_mem _
      rw [Pi.single_eq_same]
      refine Submodule.smul_mem _ _ ((R E j u).mpr fun T => .inr (le_trans ?_ (u4 T)))
      have : P = T → (⟨j, T⟩ : S.aux_sym_10325) ∈ S.aux_decl_114 := fun h => h ▸ hβ
      simp only [aux_sym_7642, E, Finsupp.single_apply]
      split_ifs <;> first | omega | tauto
    · rintro ⟨j, T⟩ hδ
      rcases eq_or_ne j i with rfl | h
      swap
      · rw [Pi.single_eq_of_ne (M := S.K) h, zero_mul, z, if_neg fun e => h (congrArg Sigma.fst e)]
      rw [Pi.single_eq_same, smul_mul_assoc]
      rcases eq_or_ne P T with rfl | h
      · rw [if_pos rfl, P.aux_lem_119 hC _ (.inr p0.ge), inv_mul_cancel₀ p1]
      · have t1 := u4 T
        have t2 := h_step_46119 T
        rw [if_neg h, if_neg (aux_sym_521 _ hδ).symm] at t1
        rw [aux_sym_7642, if_pos hδ] at t2
        rw [if_neg fun e : (⟨j, T⟩ : S.aux_sym_10325) = ⟨j, P⟩ => h (eq_of_heq (Sigma.mk.inj e).2).symm,
          T.aux_lem_119 hC _ (.inr (by omega)),
          (T.aux_iff_lem_8 hC (.inr (by omega))).mpr (.inr (by omega)), mul_zero]
    · rintro ⟨j, hj⟩
      rcases eq_or_ne j i with rfl | h
      · simp only [e, Pi.single_eq_same, if_true, mul_one, smul_mul_assoc]
        exact (Q j).aux_lem_119 hC _ (.inr aux_sym_6612.ge)
      · simp only [e, Pi.single_eq_of_ne (M := S.K) h, zero_mul, z, if_neg h, mul_zero]
  have all := conn {i | e i ∈ LinearMap.range Φ}
    ⟨α.1, 0, (map_zero Φ).trans (funext fun j => (if_neg j.2).symm)⟩ fun β h => by
      by_cases hβ : β ∈ S.aux_decl_114
      swap
      · rwa [S.aux_iff_lem_272.mp hβ]
      obtain ⟨u, a, u1, aux_sym_8753, -, aux_sym_10939⟩ := U β hβ
      obtain ⟨v, c, v1, v2, c0, v3⟩ := U _ (S.aux_sym_1375.mpr hβ)
      have aux_sym_1009 : ∀ {w : ∀ i, S.K i}, (∀ i, w i ∈ (S.X i).R 1 ((1 : ℤ) • S.aux_sym_5043 i + E i)) → ∀ δ ∈ S.aux_decl_114,
          δ.2.aux_decl_218 0 (w δ.1 * S.gen δ) := fun h δ hδ => by
        simpa [e1 δ hδ] using δ.2.aux_sym_1014 hC.aux_sym_7194 ((R E _ _).mp (h δ.1) δ.2) (.inr (le_refl (δ.2.aux_sym_61 (S.gen δ))))
      have aux_sym_4233 : ∀ δ ∈ S.aux_decl_114, δ.2.val ((u - v) δ.1 * S.gen δ ^ (1 : ℤ)) =
          (if δ = β then 1 else 0) - if δ = S.aux_sym_2786 β then 1 else 0 := fun δ hδ => by
        rw [zpow_one, Pi.sub_apply, sub_mul, δ.2.aux_lem_432 hC (aux_sym_1009 u1 δ hδ) (aux_sym_1009 v1 δ hδ), aux_sym_8753 δ hδ, v2 δ hδ]
      have m : u - v ∈ S.aux_sym_4509 1 E := (mem 1 E _ e1).mpr ⟨fun i => sub_mem (u1 i) (v1 i), fun δ hδ => by
        rw [aux_sym_4233 δ hδ, aux_sym_4233 _ (S.aux_sym_1375.mpr hδ)]
        simp [S.aux_sym_9172.eq_iff, S.aux_lem_12899.eq_iff, @eq_comm _ δ (S.aux_sym_2786 β)]⟩
      refine ((LinearMap.range Φ).smul_mem_iff (x := e (S.aux_sym_2786 β).1) c0).mp ?_
      convert sub_mem (Submodule.smul_mem _ a h) (LinearMap.mem_range_self Φ ⟨_, m⟩) using 1
      funext j
      change c * _ = a * _ - (Q j).val ((u j - v j) * γ j)
      rw [sub_mul, (Q j).aux_lem_432 hC (h_step_21608 j _ (u1 j)) (h_step_21608 j _ (v1 j)), aux_sym_10939, v3, sub_sub_cancel]
  have top : LinearMap.range Φ = ⊤ := eq_top_iff.mpr fun f _ => by
    rw [pi_eq_sum_univ' f]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    rw [show Pi.single j 1 = e j.1 from funext fun i => by simp [e, Subtype.val_inj, Pi.single_apply]]
    exact Set.eq_univ_iff_forall.mp all j.1
  have le : S.aux_sym_4509 1 E₀ ≤ (LinearMap.ker Φ).map (S.aux_sym_4509 1 E).subtype := fun q hq => by
    obtain ⟨h1, h2⟩ := (mem 1 E₀ q e0).mp hq
    have m : q ∈ S.aux_sym_4509 1 E := (mem 1 E q e1).mpr ⟨fun i => (R E i _).mpr fun P =>
      P.aux_lem_27824 ?_ ((R E₀ i _).mp (h1 i) P), h2⟩
    · refine ⟨⟨q, m⟩, funext fun j => ?_, rfl⟩
      have := reg E₀ j _ (h1 j)
      rw [h0, if_neg fun h => j.2 (congrArg Sigma.fst h).symm, sub_zero] at this
      exact ((Q j).aux_iff_lem_8 hC ((Q j).aux_lem_27824 zero_le_one this)).mpr this
    · rw [h0]
      split_ifs with h
      · subst h
        simp [E, show Q i = P from aux_sym_1492]
      · simp only [E, Finsupp.single_apply]
        split_ifs <;> omega
  have f1 := (Submodule.finrank_mono le).trans (Submodule.finrank_map_le _ _)
  have f2 := Φ.finrank_range_add_finrank_ker
  rw [top, finrank_top, finrank_fintype_fun_eq_card, Fintype.card_subtype] at f2
  simp only [dg, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite, Finset.sum_const, nsmul_one] at rk
  rw [Finset.card_eq_one.mpr ⟨α.1, by ext; simp⟩, one_smul] at rk
  simp only [ne_eq] at f2
  omega

theorem aux_lem_2777 : AuxNs2638 → AuxNs5595 → AuxNs5246 → finrankSumDef_3 → auxDef_107 → AuxNs105.finsuppDef_21 := by
  intro hC hK hF rr h_step_46992 L Ω F _ _ _ _ _ _ t hB hg X b S M hM x hx k hk
  refine ((hF L Ω F t hB hg X b S M hM).2.2.2.2 1 _ fun y hy => ?_).2 ?_
  · rwa [not_not.mp fun h => hy (Finsupp.single_eq_of_ne h)]
  have h1 := aux_lem_550 hC hK.skel rr S (h_step_46992 L Ω F t hB hg X b S M hM) _ hx k hk (M.push (Finsupp.single x k))
    fun i P => (M.aux_eq_lem_8260 _ i P).trans (Finsupp.sum_single_index (ite_self _))
  have h2 := hC.aux_sym_3234 Ω F X ((1 : ℤ) • X.K + Finsupp.single x k)
  rw [AuxNs84.aux_lem_25787, AuxNs84.aux_lem_9692, hC.fld_1093, AuxNs84.aux_sym_377, Finsupp.sum_single_index rfl] at h2
  rw [hK.degree L Ω F t hB X b S M hM.pre] at h1
  rw [Frame.R]
  omega

end aux_sym_5167.AuxNs6291.AuxNs105
