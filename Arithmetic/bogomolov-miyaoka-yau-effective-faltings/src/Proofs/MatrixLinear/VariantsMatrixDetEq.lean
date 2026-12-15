import Proofs.CoreArithmetic.CoreArithmeticNs3662CoreArithmeticStruct224
import Proofs.CombinatoricsGraph.CoreArithmeticNs3662DenseContAbsLe

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.Variants

open Module
open scoped NNReal Classical

theorem matrix_det_eq_lem_112 (hC : LinearRecurrenceNs64) {k K : Type} [Field k] [Field K] [Algebra k K] [MatrixLinearNs232 k K] (E : SchemesCurvesNs8 k K)
    (hE : 2 * (genus k K : ℤ) ≤ E.deg_ne_lem) (P Q : Place k K) :
    ∃ u ∈ matrixDef_200 k E, u ≠ 0 ∧ P.nat_deg_exists_lem u = -E P ∧ Q.nat_deg_exists_lem u = -E Q := by
  have ex : ∀ R, ∃ u ∈ matrixDef_200 k E, u ∉ matrixDef_200 k (E - Finsupp.single R 1) := fun R => SetLike.not_le_iff_exists.mp fun h => by
    have := hC.val_fld_3990 k K (E - Finsupp.single R 1)
    have h1 := Submodule.finrank_mono h
    have h2 := hC.val_fld_6142 k K E R hE
    omega
  have IsPolynomialRingsIffPred48 : ∀ R, ∀ u ∈ matrixDef_200 k E, u ∉ matrixDef_200 k (E - Finsupp.single R 1) → u ≠ 0 ∧ R.nat_deg_exists_lem u = -E R := fun R u h1 h2 => by
    have u0 : u ≠ 0 := fun h => h2 (h ▸ zero_mem _)
    rw [hC.val_fld_2362] at h1 h2
    refine ⟨u0, not_not.mp fun h => h2 fun T => .inr ?_⟩
    have := (h1 T).resolve_left u0
    rw [Finsupp.sub_apply, Finsupp.single_apply]
    split_ifs with e
    · subst e
      omega
    · omega
  obtain ⟨u, u1, core_arithmetic_eq_lem_20322⟩ := ex P
  obtain ⟨v, v1, v2⟩ := ex Q
  by_cases h1 : u ∈ matrixDef_200 k (E - Finsupp.single Q 1)
  swap
  · exact ⟨u, u1, (IsPolynomialRingsIffPred48 P u u1 core_arithmetic_eq_lem_20322).1, (IsPolynomialRingsIffPred48 P u u1 core_arithmetic_eq_lem_20322).2, (IsPolynomialRingsIffPred48 Q u u1 h1).2⟩
  by_cases h2 : v ∈ matrixDef_200 k (E - Finsupp.single P 1)
  swap
  · exact ⟨v, v1, (IsPolynomialRingsIffPred48 Q v v1 v2).1, (IsPolynomialRingsIffPred48 P v v1 h2).2, (IsPolynomialRingsIffPred48 Q v v1 v2).2⟩
  have h3 := IsPolynomialRingsIffPred48 P _ (add_mem u1 v1) fun h => core_arithmetic_eq_lem_20322 ((Submodule.add_mem_iff_left _ h2).mp h)
  exact ⟨_, add_mem u1 v1, h3.1, h3.2, (IsPolynomialRingsIffPred48 Q _ (add_mem u1 v1) fun h => v2 ((Submodule.add_mem_iff_right _ h1).mp h)).2⟩

theorem mvpoly_poly_finrank_exists_lem (hC : LinearRecurrenceNs64) (hK : CoreArithmeticStruct422) (rr : FinrankSumStruct12) {L : Type} [Field L] (S : MatrixLinearNs2202 L) (conn : S.ComplexAnalyticNs122)
    (α : S.CoreArithmeticNs3758) (hα : α ∉ S.convexMeasureDef_14) (k : ℤ) (hk : 1 ≤ k) (E₀ : ∀ i, SchemesCurvesNs8 L (S.K i))
    (h0 : ∀ i P, E₀ i P = if α = ⟨i, P⟩ then k else 0) : 2 * (finrank L (S.CoreArithmeticStepNs2 1 E₀) : ℤ) ≤ ∑ i, S.d i + 2 * k := by
  obtain ⟨-, matrix_linear_eq_lem_2250, ge, -, -, mem, -⟩ := hK L S
  obtain ⟨Q, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ : ∃ Q : ∀ i, Place L (S.K i), (∀ i, ⟨i, Q i⟩ ∉ S.convexMeasureDef_14) ∧ Q α.1 = α.2 := by
    choose Q hQ using fun i => (S.abs_prop_lem_68 hC.val_fld_5518 i).nonempty
    refine ⟨Function.update Q α.1 α.2, fun i => ?_, Function.update_self ..⟩
    rcases eq_or_ne i α.1 with rfl | h
    · rwa [Function.update_self]
    · rw [Function.update_of_ne h]
      exact hQ i
  let E : ∀ i, SchemesCurvesNs8 L (S.K i) := fun i => Finsupp.single (Q i) (if i = α.1 then k else 1)
  have artinGaloisDef_94 : ∀ β ∈ S.convexMeasureDef_14, β.2 ≠ Q β.1 := fun β hβ h => witt_subspace_eq_lem_336 β.1 (h ▸ hβ)
  have e1 : ∀ β ∈ S.convexMeasureDef_14, E β.1 β.2 = 0 := fun β hβ => Finsupp.single_eq_of_ne (artinGaloisDef_94 β hβ)
  have e0 : ∀ β ∈ S.convexMeasureDef_14, E₀ β.1 β.2 = 0 := fun β hβ => (h0 _ _).trans (if_neg fun h : α = β => hα (h ▸ hβ))
  have dg : ∀ i, (E i).deg_ne_lem = if i = α.1 then k else 1 := fun i => Finsupp.sum_single_index rfl
  obtain ⟨fin, rk⟩ := rr L S 1 E ∅ e1 (fun _ h => h.elim) (fun _ _ h => h.elim) fun i _ => by
    rw [dg]
    split_ifs <;> omega
  have R : ∀ (D : ∀ i, SchemesCurvesNs8 L (S.K i)) i f, f ∈ (S.X i).R 1 ((1 : ℤ) • S.matrixLinearDef_696 i + D i) ↔
      ∀ P : Place L (S.K i), P.suppSumProdDef (-(P.nat_deg_exists_lem (S.gen ⟨i, P⟩) + D i P)) f := fun D i f => by
    rw [Frame.R, hC.val_fld_2362]
    exact forall_congr' fun P => by rw [(ge ⟨i, P⟩).2]; simp [add_assoc]
  let γ : ∀ i, S.K i := fun i => S.gen ⟨i, Q i⟩ * (Q i).polynomial_rings_exists_lem_18
  have matrixLinearDef_936 : ∀ i, γ i ≠ 0 := fun i => mul_ne_zero (ge ⟨i, Q i⟩).1 ((Q i).matrix_linear_ne_zero_lem_230 hC.val_fld_3306)
  have g1 : ∀ i, (Q i).nat_deg_exists_lem (γ i) = (Q i).nat_deg_exists_lem (S.gen ⟨i, Q i⟩) + 1 := fun i => by
    rw [hC.val_eq_lem_308 _ _ _ _ _ (ge ⟨i, Q i⟩).1 ((Q i).matrix_linear_ne_zero_lem_230 hC.val_fld_3306), (Q i).matrix_linear_exists_lem_1188 hC.val_fld_3306]
  have reg : ∀ (D : ∀ i, SchemesCurvesNs8 L (S.K i)) i f, f ∈ (S.X i).R 1 ((1 : ℤ) • S.matrixLinearDef_696 i + D i) →
      (Q i).suppSumProdDef (1 - D i (Q i)) (f * γ i) := fun D i f h => by
    convert (Q i).matrix_linear_le_lem_176 hC.val_eq_lem_308 ((R D i f).mp h (Q i)) (.inr (g1 i).ge) using 1
    ring
  have h_step_hyp_24390 : ∀ (j : {i // i ≠ α.1}) f, f ∈ (S.X j).R 1 ((1 : ℤ) • S.matrixLinearDef_696 j + E j) → (Q j).suppSumProdDef 0 (f * γ j) :=
    fun j f h => by simpa [E, j.2] using reg E j f h
  let Φ : S.CoreArithmeticStepNs2 1 E →ₗ[L] ({i // i ≠ α.1} → L) :=
    { toFun := fun q j => (Q j).val (q.1 j * γ j)
      map_add' := fun q q' => funext fun j => (congrArg _ (add_mul _ _ _)).trans
        ((Q j).artin_galois_mem_lem_22 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 (h_step_hyp_24390 j _ (((mem 1 E _ e1).mp q.2).1 j))
          (h_step_hyp_24390 j _ (((mem 1 E _ e1).mp q'.2).1 j)))
      map_smul' := fun c q => funext fun j => (congrArg _ (smul_mul_assoc _ _ _)).trans
        ((Q j).val_eq_of_prime_spectrum_ideal_lem hC c (h_step_hyp_24390 j _ (((mem 1 E _ e1).mp q.2).1 j))) }
  let e : S.ι → {i // i ≠ α.1} → L := fun i j => if j.1 = i then 1 else 0
  have z : ∀ {i} (P : Place L (S.K i)), P.val (0 : S.K i) = 0 := fun P =>
    (P.matrix_linear_iff_lem_4 hC (.inl rfl)).mpr (.inl rfl)
  have U : ∀ β ∈ S.convexMeasureDef_14, ∃ (u : ∀ i, S.K i) (a : L), (∀ i, u i ∈ (S.X i).R 1 ((1 : ℤ) • S.matrixLinearDef_696 i + E i)) ∧
      (∀ δ ∈ S.convexMeasureDef_14, δ.2.val (u δ.1 * S.gen δ) = if δ = β then 1 else 0) ∧ a ≠ 0 ∧
        ∀ j : {i // i ≠ α.1}, (Q j).val (u j * γ j) = a * e β.1 j := by
    rintro ⟨i, P⟩ hβ
    have ne : P ≠ Q i := artinGaloisDef_94 _ hβ
    obtain ⟨u, u1, u0, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84⟩ := matrix_det_eq_lem_112 hC ((S.X i).K + Finsupp.single P 1 + Finsupp.single (Q i) 1) (by
      rw [SchemesCurvesNs8.witt_subspace_le_lem_1044, SchemesCurvesNs8.witt_subspace_le_lem_1044, hC.val_fld_2456, SchemesCurvesNs8.deg_ne_lem, SchemesCurvesNs8.deg_ne_lem, Finsupp.sum_single_index rfl,
        Finsupp.sum_single_index rfl]
      omega) P (Q i)
    have u4 := fun T => ((hC.val_fld_2362 _ _ _ _).mp u1 T).resolve_left u0
    have artinGaloisDef_1138 : ∀ T : Place L (S.K i), T.nat_deg_exists_lem (S.gen ⟨i, T⟩) = (S.X i).K T + if ⟨i, T⟩ ∈ S.convexMeasureDef_14 then 1 else 0 :=
      fun T => (ge ⟨i, T⟩).2.trans (by rw [matrix_linear_eq_lem_2250])
    have h_eq_hyp_8022 := fun T : Place L (S.K i) => hC.val_eq_lem_308 _ _ T _ _ u0 (ge ⟨i, T⟩).1
    simp only [Finsupp.add_apply, Finsupp.single_apply, ne, ne.symm, if_true, if_false] at core_arithmetic_eq_lem_20322 wittMvpolyPolyDef_84 u4
    have p0 : P.nat_deg_exists_lem (u * S.gen ⟨i, P⟩) = 0 := by rw [h_eq_hyp_8022, artinGaloisDef_1138, if_pos hβ]; omega
    have p1 := (P.core_arithmetic_iff_lem_16 hC (mul_ne_zero u0 (ge ⟨i, P⟩).1) (.inr p0.ge)).mpr p0
    have abelianHeightsDef_526 : (Q i).nat_deg_exists_lem (u * γ i) = 0 := by rw [hC.val_eq_lem_308 _ _ _ _ _ u0 (matrixLinearDef_936 i), g1, artinGaloisDef_1138, if_neg (witt_subspace_eq_lem_336 i)]; omega
    refine ⟨Pi.single i ((P.val (u * S.gen ⟨i, P⟩))⁻¹ • u), _, fun j => ?_, ?_, mul_ne_zero (inv_ne_zero p1)
      (((Q i).core_arithmetic_iff_lem_16 hC (mul_ne_zero u0 (matrixLinearDef_936 i)) (.inr abelianHeightsDef_526.ge)).mpr abelianHeightsDef_526), ?_⟩
    · rcases eq_or_ne j i with rfl | h
      swap
      · exact Pi.single_eq_of_ne (M := S.K) h _ ▸ zero_mem _
      rw [Pi.single_eq_same]
      refine Submodule.smul_mem _ _ ((R E j u).mpr fun T => .inr (le_trans ?_ (u4 T)))
      have : P = T → (⟨j, T⟩ : S.CoreArithmeticNs3758) ∈ S.convexMeasureDef_14 := fun h => h ▸ hβ
      simp only [artinGaloisDef_1138, E, Finsupp.single_apply]
      split_ifs <;> first | omega | tauto
    · rintro ⟨j, T⟩ hδ
      rcases eq_or_ne j i with rfl | h
      swap
      · rw [Pi.single_eq_of_ne (M := S.K) h, zero_mul, z, if_neg fun e => h (congrArg Sigma.fst e)]
      rw [Pi.single_eq_same, smul_mul_assoc]
      rcases eq_or_ne P T with rfl | h
      · rw [if_pos rfl, P.val_eq_of_prime_spectrum_ideal_lem hC _ (.inr p0.ge), inv_mul_cancel₀ p1]
      · have t1 := u4 T
        have t2 := h_eq_hyp_8022 T
        rw [if_neg h, if_neg (artinGaloisDef_94 _ hδ).symm] at t1
        rw [artinGaloisDef_1138, if_pos hδ] at t2
        rw [if_neg fun e : (⟨j, T⟩ : S.CoreArithmeticNs3758) = ⟨j, P⟩ => h (eq_of_heq (Sigma.mk.inj e).2).symm,
          T.val_eq_of_prime_spectrum_ideal_lem hC _ (.inr (by omega)),
          (T.matrix_linear_iff_lem_4 hC (.inr (by omega))).mpr (.inr (by omega)), mul_zero]
    · rintro ⟨j, hj⟩
      rcases eq_or_ne j i with rfl | h
      · simp only [e, Pi.single_eq_same, if_true, mul_one, smul_mul_assoc]
        exact (Q j).val_eq_of_prime_spectrum_ideal_lem hC _ (.inr abelianHeightsDef_526.ge)
      · simp only [e, Pi.single_eq_of_ne (M := S.K) h, zero_mul, z, if_neg h, mul_zero]
  have all := conn {i | e i ∈ LinearMap.range Φ}
    ⟨α.1, 0, (map_zero Φ).trans (funext fun j => (if_neg j.2).symm)⟩ fun β h => by
      by_cases hβ : β ∈ S.convexMeasureDef_14
      swap
      · rwa [S.core_arithmetic_iff_lem_156.mp hβ]
      obtain ⟨u, a, u1, core_arithmetic_eq_lem_20322, -, wittMvpolyPolyDef_84⟩ := U β hβ
      obtain ⟨v, c, v1, v2, c0, v3⟩ := U _ (S.artin_galois_ne_zero_lem_92.mpr hβ)
      have combinatoricsGraphDef_88 : ∀ {w : ∀ i, S.K i}, (∀ i, w i ∈ (S.X i).R 1 ((1 : ℤ) • S.matrixLinearDef_696 i + E i)) → ∀ δ ∈ S.convexMeasureDef_14,
          δ.2.suppSumProdDef 0 (w δ.1 * S.gen δ) := fun h δ hδ => by
        simpa [e1 δ hδ] using δ.2.matrix_linear_le_lem_176 hC.val_eq_lem_308 ((R E _ _).mp (h δ.1) δ.2) (.inr (le_refl (δ.2.nat_deg_exists_lem (S.gen δ))))
      have core_arithmetic_eq_lem_9548 : ∀ δ ∈ S.convexMeasureDef_14, δ.2.val ((u - v) δ.1 * S.gen δ ^ (1 : ℤ)) =
          (if δ = β then 1 else 0) - if δ = S.matrix_linear_eq_lem_3368 β then 1 else 0 := fun δ hδ => by
        rw [zpow_one, Pi.sub_apply, sub_mul, δ.2.artin_galois_mem_lem_14 hC (combinatoricsGraphDef_88 u1 δ hδ) (combinatoricsGraphDef_88 v1 δ hδ), core_arithmetic_eq_lem_20322 δ hδ, v2 δ hδ]
      have m : u - v ∈ S.CoreArithmeticStepNs2 1 E := (mem 1 E _ e1).mpr ⟨fun i => sub_mem (u1 i) (v1 i), fun δ hδ => by
        rw [core_arithmetic_eq_lem_9548 δ hδ, core_arithmetic_eq_lem_9548 _ (S.artin_galois_ne_zero_lem_92.mpr hδ)]
        simp [S.inj_bij_eq_lem_2.eq_iff, S.inj_eq_lem_218.eq_iff, @eq_comm _ δ (S.matrix_linear_eq_lem_3368 β)]⟩
      refine ((LinearMap.range Φ).smul_mem_iff (x := e (S.matrix_linear_eq_lem_3368 β).1) c0).mp ?_
      convert sub_mem (Submodule.smul_mem _ a h) (LinearMap.mem_range_self Φ ⟨_, m⟩) using 1
      funext j
      change c * _ = a * _ - (Q j).val ((u j - v j) * γ j)
      rw [sub_mul, (Q j).artin_galois_mem_lem_14 hC (h_step_hyp_24390 j _ (u1 j)) (h_step_hyp_24390 j _ (v1 j)), wittMvpolyPolyDef_84, v3, sub_sub_cancel]
  have top : LinearMap.range Φ = ⊤ := eq_top_iff.mpr fun f _ => by
    rw [pi_eq_sum_univ' f]
    refine Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ ?_
    rw [show Pi.single j 1 = e j.1 from funext fun i => by simp [e, Subtype.val_inj, Pi.single_apply]]
    exact Set.eq_univ_iff_forall.mp all j.1
  have le : S.CoreArithmeticStepNs2 1 E₀ ≤ (LinearMap.ker Φ).map (S.CoreArithmeticStepNs2 1 E).subtype := fun q hq => by
    obtain ⟨h1, h2⟩ := (mem 1 E₀ q e0).mp hq
    have m : q ∈ S.CoreArithmeticStepNs2 1 E := (mem 1 E q e1).mpr ⟨fun i => (R E i _).mpr fun P =>
      P.sum_mem_lem_1812 ?_ ((R E₀ i _).mp (h1 i) P), h2⟩
    · refine ⟨⟨q, m⟩, funext fun j => ?_, rfl⟩
      have := reg E₀ j _ (h1 j)
      rw [h0, if_neg fun h => j.2 (congrArg Sigma.fst h).symm, sub_zero] at this
      exact ((Q j).matrix_linear_iff_lem_4 hC ((Q j).sum_mem_lem_1812 zero_le_one this)).mpr this
    · rw [h0]
      split_ifs with h
      · subst h
        simp [E, show Q i = P from core_arithmetic_exists_lem_182]
      · simp only [E, Finsupp.single_apply]
        split_ifs <;> omega
  have f1 := (Submodule.finrank_mono le).trans (Submodule.finrank_map_le _ _)
  have f2 := Φ.finrank_range_add_finrank_ker
  rw [top, finrank_top, finrank_fintype_fun_eq_card, Fintype.card_subtype] at f2
  simp only [dg, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite, Finset.sum_const, nsmul_one] at rk
  rw [Finset.card_eq_one.mpr ⟨α.1, by ext; simp⟩, one_smul] at rk
  simp only [ne_eq] at f2
  omega

theorem matrix_linear_eq_lem_1154 : LinearRecurrenceNs64 → CoreArithmeticNs3288 → WittSubspaceWeightsNs4 → FinrankSumStruct12 → IsMvpolyPolyAbsNeZeroPred → Variants.IsCoreArithmeticExistsPred176 := by
  intro hC hK hF rr h_eq_hyp_8192 L Ω F _ _ _ _ _ _ t hB hg X b S M hM x hx k hk
  refine ((hF L Ω F t hB hg X b S M hM).2.2.2.2 1 _ fun y hy => ?_).2 ?_
  · rwa [not_not.mp fun h => hy (Finsupp.single_eq_of_ne h)]
  have h1 := mvpoly_poly_finrank_exists_lem hC hK.skel rr S (h_eq_hyp_8192 L Ω F t hB hg X b S M hM) _ hx k hk (M.push (Finsupp.single x k))
    fun i P => (M.sum_mem_lem_1014 _ i P).trans (Finsupp.sum_single_index (ite_self _))
  have h2 := hC.val_fld_1850 Ω F X ((1 : ℤ) • X.K + Finsupp.single x k)
  rw [SchemesCurvesNs8.witt_subspace_le_lem_1044, SchemesCurvesNs8.matrix_linear_le_lem_708, hC.val_fld_2456, SchemesCurvesNs8.deg_ne_lem, Finsupp.sum_single_index rfl] at h2
  rw [hK.degree L Ω F t hB X b S M hM.pre] at h1
  rw [Frame.R]
  omega

end Arithmetic2.CoreArithmeticNs3662.Variants
