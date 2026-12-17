module

public import Proofs.MvPolynomial.MvpolyPolyCard
public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly67
public import Proofs.MvPolynomial.MvpolyPolyMatrix18

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs5618.AuxNs268

open MvPolynomial aux_sym_5167.V.aux_sym_7037 Fintype aux_sym_5167.AuxNs2876 aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs5803

private theorem ideal_ring_hom_eq_of_mvpoly_lem_2 {K : Type} [Field K] [CharZero K] {ι : Type} (v : ι → K) {g : ℕ}
    (f : Fin g → MvPolynomial ι ℤ) (hf : ∀ j, f j ∈ aux_decl_31 v)
    (hgen : ∀ F ∈ aux_decl_31 v, ∃ a : ℕ, g.factorial ^ a • F ∈ Ideal.span (Set.range f)) :
    RingHom.ker (aeval (R := ℚ) v) = Ideal.span (Set.range fun j => map (Int.castRingHom ℚ) (f j)) := by
  apply le_antisymm
  · intro P hP
    obtain ⟨N, hN, Q, hQ⟩ := AuxNs523.mvpoly_alg_hom_ne_zero_lem_3 P
    have h_step_24317 : Q ∈ aux_decl_31 v := by
      rw [aux_decl_31, RingHom.mem_ker]
      have h1 : aeval (R := ℚ) v (map (algebraMap ℤ ℚ) Q) = aeval v Q := aeval_map_algebraMap ℚ v Q
      rw [← h1, hQ, map_mul, RingHom.mem_ker.mp hP, mul_zero]
    obtain ⟨a, ha⟩ := hgen Q h_step_24317
    have aux_sym_5060 : map (Int.castRingHom ℚ) (g.factorial ^ a • Q) ∈
        Ideal.span (Set.range fun j => map (Int.castRingHom ℚ) (f j)) := by
      have h2 := Ideal.mem_map_of_mem (map (Int.castRingHom ℚ)) ha
      rw [Ideal.map_span, ← Set.range_comp] at h2
      exact h2
    have heq : map (Int.castRingHom ℚ) (g.factorial ^ a • Q) =
        C ((g.factorial ^ a * N : ℕ) : ℚ) * P := by
      rw [map_nsmul, ← algebraMap_int_eq, hQ, nsmul_eq_mul, ← map_natCast (C : ℚ →+* MvPolynomial ι ℚ),
        ← map_natCast (C : ℚ →+* MvPolynomial ι ℚ) N, ← mul_assoc, ← map_mul]
      push_cast; ring_nf
    have hc : ((g.factorial ^ a * N : ℕ) : ℚ) ≠ 0 := by
      have := Nat.factorial_pos g
      positivity
    have h3 := Ideal.mul_mem_left _ (C ((g.factorial ^ a * N : ℕ) : ℚ)⁻¹) aux_sym_5060
    rwa [heq, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul] at h3
  · rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, ← algebraMap_int_eq, aeval_map_algebraMap]
    exact hf j

private theorem aeval_ne_zero_lem_28 {K σ : Type} [Field K] [CharZero K] {t : σ → K}
    (ht : AlgebraicIndependent ℚ t) {D : MvPolynomial σ ℤ} (hD : D ≠ 0) : aeval t D ≠ 0 := by
  intro h
  apply hD
  have h1 : aeval (R := ℚ) t (map (algebraMap ℤ ℚ) D) = 0 := by rw [aeval_map_algebraMap]; exact h
  have h2 : map (algebraMap ℤ ℚ) D = 0 := (injective_iff_map_eq_zero _).mp ht _ h1
  exact map_injective _ (algebraMap ℤ ℚ).injective_int (h2.trans (map_zero _).symm)

private theorem poly_lem_107 {σ : Type} {g : ℕ} {a : MvPolynomial σ ℤ} (ha : aux_sym_388 g a) :
    AuxNs4315 g (Polynomial.C a) := by
  refine ⟨by simp, fun k => ?_⟩
  rw [Polynomial.coeff_C]
  split_ifs
  · exact ha
  · exact AuxNs523.mvpoly_lem_83 g

private theorem poly_of_mvpoly_lem_4 {σ : Type} {g : ℕ} {a : MvPolynomial σ ℤ} (ha : aux_sym_388 g a) (hg : 1 ≤ g) :
    AuxNs4315 g (Polynomial.C a * Polynomial.X) := by
  refine ⟨((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le).trans hg, fun k => ?_⟩
  rw [Polynomial.coeff_C_mul_X]
  split_ifs
  · exact ha
  · exact AuxNs523.mvpoly_lem_83 g

private theorem aux_lem_15297 {σ : Type} {g g' : ℕ} {c : MvPolynomial σ ℤ}
    {P : Polynomial (MvPolynomial σ ℤ)} (hc : aux_sym_388 g c) (hP : AuxNs4315 g' P) :
    AuxNs4315 (g + g') (Polynomial.C c * P) := by
  refine ⟨(Polynomial.natDegree_C_mul_le _ _).trans (hP.1.trans (Nat.le_add_left _ _)), fun k => ?_⟩
  rw [Polynomial.coeff_C_mul]
  exact of_mvpoly_lem_243 hc (hP.2 k)

private theorem mvpoly_poly_lem_16 {σ : Type} (j : σ) :
    AuxNs4315 1 (Polynomial.X - Polynomial.C (X j : MvPolynomial σ ℤ)) := by
  refine ⟨(Polynomial.natDegree_X_sub_C_le _), fun k => ?_⟩
  rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
  have hX := AuxNs523.mvpoly_lem_226 (σ := σ) j
  have h1 : aux_sym_388 1 (1 : MvPolynomial σ ℤ) := by
    simpa using AuxNs523.mvpoly_lem_66 (σ := σ) (g := 1) 1 (by norm_num)
  have hneg : aux_sym_388 1 (-(X j : MvPolynomial σ ℤ)) := (aux_lem_31905 σ σ 1 1 (X j) 0).2.2.2.2.1 hX
  split_ifs with h₁ h₀ h₀ <;> first | omega | simpa using h1 | simpa using hneg | simpa using AuxNs523.mvpoly_lem_83 1

theorem aux_lem_26385 (h_step_46287 : AuxNs5278) (h_step_8071 : auxDef_4543)
    (h_step_47409 : mvpolyPolyCoeffDef_30) : AuxNs5618.AuxNs268 := by
  intro _ G hG hT E s ρ n ι α β L _ _ _ _ _ _ w θ u T _ hcard _ C
  classical
  have hT' := hT
  obtain ⟨⟨⟨h_step_32240, -⟩, -⟩, -, ⟨aux_sym_9300, -, -, -, -, h_step_27958⟩, -, -, -⟩ := hT
  obtain ⟨aux_sym_2965, h_step_9688, -, -, -⟩ := C.size
  obtain ⟨hwt, hlead, -⟩ := C.ne_zero
  have hn : n + 2 ≤ s := by omega
  have hs1 : 2 * s + 1 ≤ G s := by
    have h1 := hG.2 s
    have h2 : (s + 2) ^ 2 ≤ (s + 2) ^ (s + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  have it : ∀ {i j : ℕ}, i ≤ j → G^[i] s ≤ G^[j] s := fun h => hG.aux_sym_3857 h le_rfl
  let E' : AuxNs1828 := AuxNs1828.mk L (Fin (n + 2)) (auxDef_10969 C) C.indep
  let aux_sym_6643 : Option (Fin (n + 2)) → L := fun o => o.elim C.y (auxDef_10969 C)
  have h_step_16711 : C.F.eval₂ (aeval (auxDef_10969 C)).toRingHom C.y = 0 := (C.minimal C.F).mpr dvd_rfl
  have aux_sym_8175 : aux_sym_9536 (2 * s + 1) (auxDef_10969 C) C.y :=
    AuxNs523.of_mvpoly_poly_lem_77 _ C.F C.monic h_step_9688 h_step_16711
  have hw0 : E'.AuxStruct302 (G s) aux_sym_6643 := by
    refine ⟨?_, ?_, ?_⟩
    · show Fintype.card (Fin (n + 2)) ≤ G s
      simp only [Fintype.card_fin]; omega
    · simp only [Fintype.card_option, Fintype.card_fin]; omega
    · rintro (_ | j)
      · exact aux_sym_10705 hs1 aux_sym_8175
      · exact aux_sym_10705 (by omega) (aux_lem_13324 (auxDef_10969 C) j)
  obtain ⟨z, h_step_10735, hz, h_step_26873⟩ := h_step_27958 E' (G s) (Option (Fin (n + 2))) aux_sym_6643 hw0
  let aux_sym_10624 : β × α × α → L := fun q => (C.lead : L) * aux_sym_3969 ρ θ u (aux_sym_2772 T w) q
  choose aux_sym_4462 h_step_45685 h_step_8211 h_step_133 using C.integral
  have h_step_11061 : ∀ x ∈ IntermediateField.adjoin (gen (auxDef_10969 C)) {C.y}, x ∈ gen aux_sym_6643 := by
    intro x hx
    have hx' : x ∈ IntermediateField.adjoin ℚ (Set.range (auxDef_10969 C) ∪ {C.y}) := by
      rw [← IntermediateField.adjoin_adjoin_left ℚ (Set.range (auxDef_10969 C)) {C.y},
        IntermediateField.mem_restrictScalars]
      exact hx
    refine IntermediateField.adjoin_le_iff.mpr ?_ hx'
    rintro _ (⟨j, rfl⟩ | h1)
    · exact IntermediateField.subset_adjoin _ _ ⟨some j, rfl⟩
    · rw [Set.mem_singleton_iff.mp h1]
      exact IntermediateField.subset_adjoin _ _ ⟨none, rfl⟩
  have h_step_52711 : ∀ q, aux_sym_10624 q ∈ gen aux_sym_6643 := by
    intro q
    apply h_step_11061
    have hl := C.aux_sym_2013.2
    exact mul_mem (natCast_mem _ _) (mul_mem (mul_mem (mul_mem (hl _) (hl _)) (pow_mem (hl _) _)) (hl _))
  have h_step_7363 : ∀ j, auxDef_10969 C j ∈ subalgebraDef_35 aux_sym_6643 := fun j => Algebra.subset_adjoin ⟨some j, rfl⟩
  have hyR : C.y ∈ subalgebraDef_35 aux_sym_6643 := Algebra.subset_adjoin ⟨none, rfl⟩
  have h_step_4850 : ∀ (W : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)) (x : L), W.Monic →
      W.eval₂ (aeval (auxDef_10969 C)).toRingHom x = 0 → IsIntegral (subalgebraDef_35 aux_sym_6643) x := by
    intro W x h_step_52881 hWx
    let φ : MvPolynomial (Fin (n + 2)) ℤ →+* subalgebraDef_35 aux_sym_6643 :=
      (aeval fun j => (⟨auxDef_10969 C j, h_step_7363 j⟩ : subalgebraDef_35 aux_sym_6643)).toRingHom
    have hφ : (algebraMap (subalgebraDef_35 aux_sym_6643) L).comp φ = (aeval (auxDef_10969 C)).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp [φ]
      · intro i; simp [φ]
    refine ⟨W.map φ, h_step_52881.map φ, ?_⟩
    rw [Polynomial.eval₂_map, hφ]
    exact hWx
  let κ := (β × α × α) ⊕ Fin (G (G s))
  let x : κ → L := Sum.elim aux_sym_10624 z
  have hκ : Fintype.card κ ≤ G^[3] s := by
    simp only [κ, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have ha : card α ≤ G^[0] s := by simp only [Function.iterate_zero, id]; omega
    have hb : card β ≤ G^[0] s := by simp only [Function.iterate_zero, id]; omega
    have h1 : card β * card α ≤ G^[1] s := hG.aux_sym_351 hb ha
    have h2 : card β * card α * card α ≤ G^[2] s := hG.aux_sym_351 h1 (hG.up ha (by norm_num))
    exact hG.aux_sym_266 (by rw [← mul_assoc]; exact h2) le_rfl
  have h13 : G s ≤ G^[3] s := it (i := 1) (by norm_num)
  have h23 : G (G s) ≤ G^[3] s := it (i := 2) (by norm_num)
  have hx : ∀ l, x l ∈ gen (fun o : Option E'.τ => o.elim C.y E'.y) ∧
      IsIntegral (subalgebraDef_35 fun o : Option E'.τ => o.elim C.y E'.y) (x l) ∧ aux_sym_9536 (G^[3] s) E'.y (x l) := by
    rintro (q | i)
    · exact ⟨h_step_52711 q, h_step_4850 _ _ (h_step_45685 q) (h_step_133 q), aux_sym_10705 ((by omega : 2 * s + 1 ≤ G s).trans h13)
        (AuxNs523.of_mvpoly_poly_lem_77 _ _ (h_step_45685 q) (h_step_8211 q) (h_step_133 q))⟩
    · exact ⟨(hz i).1, (hz i).2, aux_sym_10705 h23 (h_step_10735.2.2 i)⟩
  obtain ⟨N, P, W, aux_sym_6804, h_step_41110, h_step_804, h_step_42658⟩ := h_step_46287 G hG hT' E' (G^[3] s) C.F C.y κ x
    (by show Fintype.card (Fin (n + 2)) ≤ _; rw [Fintype.card_fin]; exact hn.trans (hG.aux_sym_582 3 s)) hκ
    C.monic (of_mvpoly_poly_lem_116 (hG.aux_sym_582 3 s) h_step_9688) C.minimal hx
  have h_step_7633 : G^[40] (G^[3] s) = G^[43] s := (Function.iterate_add_apply G 40 3 s).symm
  rw [h_step_7633] at h_step_41110 h_step_42658
  have hP1 : ∀ l, (P l).eval₂ (aeval (auxDef_10969 C)).toRingHom C.y = (N : L) *
      aeval (auxDef_10969 C) (C.F.resultant (Polynomial.derivative C.F) C.F.natDegree (C.F.natDegree - 1)) * x l :=
    fun l => (h_step_42658 l).2.2.2.1
  have aux_sym_6200 : ∀ l, (W l).eval₂ (aeval (auxDef_10969 C)).toRingHom ((N : L) * x l) = 0 := fun l => (h_step_42658 l).2.2.2.2
  obtain ⟨h_step_53698, hdb⟩ := h_step_47409 (Fin (n + 2)) s C.wt C.F C.monic h_step_9688 C.homogeneous
  set aux_sym_8326 := C.F.resultant (Polynomial.derivative C.F) C.F.natDegree (C.F.natDegree - 1) with h_step_8879
  let D : MvPolynomial (Fin (n + 2)) ℤ := MvPolynomial.C (N : ℤ) * aux_sym_8326
  have hD0 : D ≠ 0 := mul_ne_zero (by rw [Ne, MvPolynomial.C_eq_zero]; exact_mod_cast aux_sym_6804.ne') h_step_804
  have h_step_33200 : D.IsHomogeneous D.totalDegree := by
    have hh : D.IsHomogeneous (0 + C.F.natDegree * (C.F.natDegree - 1) * C.wt) :=
      (isHomogeneous_C _ _).mul h_step_53698
    rw [zero_add] at hh
    rw [hh.totalDegree hD0]
    exact hh
  have aux_sym_6653 : C.F.natDegree ≠ 0 := by
    intro h0
    rw [Polynomial.eq_one_of_monic_natDegree_zero C.monic h0] at h_step_16711
    simp at h_step_16711
  have h_step_55850 : Polynomial.C D ∈ Ideal.span {C.F, Polynomial.derivative C.F} := by
    obtain ⟨p, q, -, -, hpq⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant C.F (Polynomial.derivative C.F)
      le_rfl (Polynomial.natDegree_derivative_le C.F) (Or.inl aux_sym_6653)
    have hmem : Polynomial.C aux_sym_8326 ∈ Ideal.span {C.F, Polynomial.derivative C.F} := by
      rw [h_step_8879, ← hpq]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
        (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
    show Polynomial.C (MvPolynomial.C (N : ℤ) * aux_sym_8326) ∈ _
    rw [Polynomial.C_mul]
    exact Ideal.mul_mem_left _ _ hmem
  have h_step_11217 : aeval (auxDef_10969 C) D = (N : L) * aeval (auxDef_10969 C) aux_sym_8326 := by simp [D]
  have h_step_31870 : aeval (auxDef_10969 C) D ≠ 0 := aeval_ne_zero_lem_28 C.indep hD0
  let aux_sym_9580 : Fin (n + 2) ⊕ Option κ → Polynomial (MvPolynomial (Fin (n + 2)) ℤ) :=
    Sum.elim (fun j => Polynomial.C (D * X j))
      (fun o => o.elim (Polynomial.C D * Polynomial.X)
        (Sum.elim (fun q => P (Sum.inl q)) (fun i => Polynomial.C (MvPolynomial.C (N : ℤ)) * P (Sum.inr i))))
  let h_step_26797 : Fin (n + 2) ⊕ Option κ → Polynomial (MvPolynomial (Fin (n + 2)) ℤ) :=
    Sum.elim (fun j => Polynomial.X - Polynomial.C (X j)) (fun o => o.elim C.F (Sum.elim aux_sym_4462 (fun i => W (Sum.inr i))))
  let h_step_30490 : Fin (n + 2) ⊕ Option κ → L :=
    Sum.elim (auxDef_10969 C) (fun o => o.elim C.y (Sum.elim aux_sym_10624 (fun i => (N : L) * z i)))
  have h_step_13826 : ∀ k, aux_sym_636 C (aux_sym_9580 k) = aeval (auxDef_10969 C) D * h_step_30490 k := by
    rintro (j | _ | q | i)
    · simp [aux_sym_636, aux_sym_9580, h_step_30490]
    · simp [aux_sym_636, aux_sym_9580, h_step_30490]
    · change (P (Sum.inl q)).eval₂ (aeval (auxDef_10969 C)).toRingHom C.y = aeval (auxDef_10969 C) D * aux_sym_10624 q
      rw [hP1, h_step_11217]
      rfl
    · change (Polynomial.C (MvPolynomial.C (N : ℤ)) * P (Sum.inr i)).eval₂ (aeval (auxDef_10969 C)).toRingHom C.y =
        aeval (auxDef_10969 C) D * ((N : L) * z i)
      rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, hP1, h_step_11217]
      have hc : (aeval (auxDef_10969 C)).toRingHom (MvPolynomial.C (N : ℤ)) = (N : L) := by simp
      rw [hc]
      change (N : L) * ((N : L) * aeval (auxDef_10969 C) aux_sym_8326 * z i) = (N : L) * aeval (auxDef_10969 C) aux_sym_8326 * ((N : L) * z i)
      ring
  have hquot : ∀ k, aux_sym_636 C (aux_sym_9580 k) / aeval (auxDef_10969 C) D = h_step_30490 k := fun k => by
    rw [h_step_13826, mul_div_cancel_left₀ _ h_step_31870]
  have aux_sym_10764 : ∀ {g : ℕ}, g ≤ G^[45] s → g ≤ G^[2000] s := fun h => h.trans (it (by norm_num))
  have h_step_16038 : aux_sym_388 (G^[43] s) (MvPolynomial.C (N : ℤ) : MvPolynomial (Fin (n + 2)) ℤ) :=
    mvpoly_lem_310 _ (by rw [Int.natAbs_natCast]; exact h_step_41110.trans Nat.lt_two_pow_self.le)
  have h_step_21241 : 8 * s ^ 2 ≤ G^[43] s := by
    have h1 : 8 ≤ G^[2] s := le_trans (by norm_num) (hG.aux_le_lem_4309 s)
    have h2 : s ^ 2 ≤ G^[2] s := by
      rw [sq]; exact hG.up (hG.aux_sym_351 (i := 0) le_rfl le_rfl) (by norm_num)
    exact hG.up (hG.aux_sym_351 h1 h2) (by norm_num)
  have h_step_46571 : aux_sym_388 (G^[44] s) D :=
    of_mvpoly_lem_82 (hG.aux_sym_266 le_rfl h_step_21241) (of_mvpoly_lem_243 h_step_16038 (of_mvpoly_lem_82 le_rfl hdb))
  have h_step_13278 : 1 ≤ G^[44] s := le_trans (by norm_num) (hG.up (hG.aux_le_lem_4309 s) (by norm_num))
  have hgb : ∀ k, AuxNs4315 (G^[45] s) (aux_sym_9580 k) ∧ AuxNs4315 (G^[45] s) (h_step_26797 k) := by
    have h_step_20334 : G^[44] s ≤ G^[45] s := it (by norm_num)
    have h_step_53731 : G^[43] s ≤ G^[45] s := it (by norm_num)
    rintro (j | _ | q | i)
    · refine ⟨poly_lem_107 (of_mvpoly_lem_82 (hG.aux_sym_266 le_rfl h_step_13278) (of_mvpoly_lem_243 h_step_46571 (AuxNs523.mvpoly_lem_226 j))),
        of_mvpoly_poly_lem_116 (h_step_13278.trans h_step_20334) (mvpoly_poly_lem_16 j)⟩
    · exact ⟨of_mvpoly_poly_lem_116 h_step_20334 (poly_of_mvpoly_lem_4 h_step_46571 h_step_13278),
        of_mvpoly_poly_lem_116 ((hG.aux_sym_582 45 s)) h_step_9688⟩
    · exact ⟨of_mvpoly_poly_lem_116 h_step_53731 (h_step_42658 _).1, of_mvpoly_poly_lem_116 (hG.aux_sym_582 45 s) (h_step_8211 q)⟩
    · exact ⟨of_mvpoly_poly_lem_116 ((hG.aux_sym_266 (i := 43) (b := s) le_rfl le_rfl).trans h_step_20334) (aux_lem_15297 h_step_16038 (h_step_42658 _).1),
        of_mvpoly_poly_lem_116 h_step_53731 (h_step_42658 _).2.1⟩
  let e := Fintype.equivFin (Fin (n + 2) ⊕ Option κ)
  let v' : Fin (Fintype.card (Fin (n + 2) ⊕ Option κ)) → L := fun k => h_step_30490 (e.symm k)
  have h_step_19654 : Fintype.card (Fin (n + 2) ⊕ Option κ) ≤ G^[5] s := by
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_option]
    have h1 : n + 2 ≤ G^[4] s := hn.trans (hG.aux_sym_582 4 s)
    have h2 : Fintype.card κ + 1 ≤ G^[4] s := hG.aux_sym_266 hκ (le_trans (by omega) (hG.aux_sym_582 3 s))
    exact hG.aux_sym_266 h1 h2
  have h_step_15700 : ∀ i, aux_sym_9536 (G^[45] s) E'.y ((N : L) * z i) := by
    intro i
    have h_step_25526 : aux_sym_9536 (G^[43] s) E'.y (z i) := aux_sym_10705 (h23.trans (it (by norm_num))) (h_step_10735.2.2 i)
    have hc := (h_step_32240 E' (G^[43] s) _ _ h_step_25526 h_step_25526).2.2.2.2.2 (N : ℤ)
      (by rw [Int.natAbs_natCast]; exact h_step_41110.trans Nat.lt_two_pow_self.le)
    have h_step_20459 := aux_sym_10705 (hG.aux_sym_117 _).le h_step_25526
    have hm := (h_step_32240 E' (G (G^[43] s)) _ _ hc h_step_20459).2.1
    rw [Int.cast_natCast] at hm
    refine aux_sym_10705 ?_ hm
    rw [← Function.iterate_succ_apply' G 43 s, ← Function.iterate_succ_apply' G 44 s]
  have aux_sym_10797 : E'.AuxStruct302 (G^[45] s) v' := by
    refine ⟨?_, ?_, ?_⟩
    · show Fintype.card (Fin (n + 2)) ≤ _
      rw [Fintype.card_fin]; exact hn.trans (hG.aux_sym_582 45 s)
    · rw [Fintype.card_fin]; exact h_step_19654.trans (it (by norm_num))
    · intro k
      show aux_sym_9536 _ (auxDef_10969 C) (h_step_30490 (e.symm k))
      generalize e.symm k = m
      have h2s : 2 * s + 1 ≤ G^[45] s := hs1.trans (it (i := 1) (by norm_num))
      rcases m with j | _ | q | i
      · exact aux_sym_10705 (by omega) (aux_lem_13324 (auxDef_10969 C) j)
      · exact aux_sym_10705 h2s aux_sym_8175
      · exact aux_sym_10705 h2s (AuxNs523.of_mvpoly_poly_lem_77 _ _ (h_step_45685 q) (h_step_8211 q) (h_step_133 q))
      · exact h_step_15700 i
  obtain ⟨f, hf, hgen⟩ := aux_sym_9300 E' (G^[45] s) _ v' aux_sym_10797
  let rel : ℕ → MvPolynomial (Fin (Fintype.card (Fin (n + 2) ⊕ Option κ))) ℤ := fun i =>
    if h : i < G (G^[45] s) then f ⟨i, h⟩ else 0
  have h_step_34469 : G (G^[45] s) ≤ G^[2000] s := (hG.aux_le_lem_6 le_rfl).trans (it (by norm_num))
  have h_step_55675 : (fun k => aux_sym_636 C (aux_sym_9580 (e.symm k)) / aeval (auxDef_10969 C) D) = v' := funext fun k => hquot _
  have h_step_21771 : ∀ l, aux_sym_6643 l ∈ subalgebraDef_35 v' := by
    rintro (_ | j)
    · exact Algebra.subset_adjoin ⟨e (Sum.inr none), by simp [v', h_step_30490, aux_sym_6643]⟩
    · exact Algebra.subset_adjoin ⟨e (Sum.inl j), by simp [v', h_step_30490, aux_sym_6643]⟩
  have h_step_38622 : ∀ k, v' k ∈ gen aux_sym_6643 ∧ IsIntegral (subalgebraDef_35 aux_sym_6643) (v' k) := by
    intro k
    show h_step_30490 (e.symm k) ∈ gen aux_sym_6643 ∧ IsIntegral (subalgebraDef_35 aux_sym_6643) (h_step_30490 (e.symm k))
    generalize e.symm k = m
    rcases m with j | _ | q | i
    · exact ⟨IntermediateField.subset_adjoin _ _ ⟨some j, rfl⟩,
        isIntegral_algebraMap (x := (⟨auxDef_10969 C j, h_step_7363 j⟩ : subalgebraDef_35 aux_sym_6643))⟩
    · exact ⟨IntermediateField.subset_adjoin _ _ ⟨none, rfl⟩, isIntegral_algebraMap (x := (⟨C.y, hyR⟩ : subalgebraDef_35 aux_sym_6643))⟩
    · exact ⟨h_step_52711 q, h_step_4850 _ _ (h_step_45685 q) (h_step_133 q)⟩
    · refine ⟨mul_mem (natCast_mem _ N) (hz i).1, ?_⟩
      have h := (isIntegral_algebraMap (R := subalgebraDef_35 aux_sym_6643) (A := L) (x := (N : subalgebraDef_35 aux_sym_6643))).mul (hz i).2
      simpa [h_step_30490] using h
  have hclosed : ∀ y ∈ gen aux_sym_6643, IsIntegral (subalgebraDef_35 aux_sym_6643) y → y ∈ subalgebraDef_35 v' := by
    intro y hy hi
    have hle : subalgebraDef_35 aux_sym_6643 ≤ subalgebraDef_35 v' := Algebra.adjoin_le (Set.range_subset_iff.mpr h_step_21771)
    have hN' : (N : L) ≠ 0 := by exact_mod_cast aux_sym_6804.ne'
    have aux_sym_6080 : ∀ i, z i ∈ subalgebraDef_35 v' := by
      intro i
      have h1 : (N : L) * z i ∈ subalgebraDef_35 v' :=
        Algebra.subset_adjoin ⟨e (Sum.inr (some (Sum.inr i))), by simp [v', h_step_30490]⟩
      have h2 : z i = ((N : ℚ)⁻¹ : ℚ) • ((N : L) * z i) := by
        rw [Rat.smul_def]; push_cast; field_simp
      rw [h2]
      exact Subalgebra.smul_mem _ h1 _
    have hmem := h_step_26873 y hy hi
    clear hy hi
    induction hmem using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨i, rfl⟩ := ha
      exact aux_sym_6080 i
    | zero => exact zero_mem _
    | add a b _ _ ha hb => exact add_mem ha hb
    | smul r a _ ha =>
      rw [Algebra.smul_def]
      exact mul_mem (hle r.2) ha
  refine ⟨D, Fintype.card (Fin (n + 2) ⊕ Option κ), fun k => aux_sym_9580 (e.symm k), fun k => h_step_26797 (e.symm k),
    fun j => e (Sum.inl j), fun q => e (Sum.inr (some (Sum.inl q))), rel,
    ⟨of_mvpoly_lem_82 (hG.up le_rfl (by norm_num : 44 ≤ 2000)) h_step_46571, aux_sym_10764 (h_step_19654.trans (it (by norm_num))),
      fun k => ⟨of_mvpoly_poly_lem_116 (aux_sym_10764 le_rfl) (hgb _).1, of_mvpoly_poly_lem_116 (aux_sym_10764 le_rfl) (hgb _).2⟩,
      fun i => ?_, fun i hi => ?_⟩, hD0, h_step_33200, h_step_55850, ?_, ?_, ?_, ?_, ?_, ?_⟩
  ·
    by_cases h : i < G (G^[45] s)
    · simp only [rel, dif_pos h]
      exact of_mvpoly_lem_82 h_step_34469 (hf _).2
    · simp only [rel, dif_neg h]
      exact AuxNs523.mvpoly_lem_83 _
  · simp only [rel, dif_neg (by omega : ¬ i < G (G^[45] s))]
  ·
    intro k
    show (h_step_26797 (e.symm k)).Monic
    generalize e.symm k = m
    rcases m with j | _ | q | i
    · exact Polynomial.monic_X_sub_C _
    · exact C.monic
    · exact h_step_45685 q
    · exact (h_step_42658 _).2.2.1
  · intro j
    simp only [Equiv.symm_apply_apply]
    exact h_step_13826 (Sum.inl j)
  · intro q
    simp only [Equiv.symm_apply_apply]
    exact h_step_13826 (Sum.inr (some (Sum.inl q)))
  ·
    intro k
    show (h_step_26797 (e.symm k)).eval₂ (aeval (auxDef_10969 C)).toRingHom (aux_sym_636 C (aux_sym_9580 (e.symm k)) / aeval (auxDef_10969 C) D) = 0
    rw [hquot]
    generalize e.symm k = m
    rcases m with j | _ | q | i
    · change (Polynomial.X - Polynomial.C (MvPolynomial.X j) : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)).eval₂ (aeval (auxDef_10969 C)).toRingHom (auxDef_10969 C j) = 0
      rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
      simp
    · exact h_step_16711
    · exact h_step_133 q
    · exact aux_sym_6200 (Sum.inr i)
  · rw [h_step_55675, ideal_ring_hom_eq_of_mvpoly_lem_2 v' f (fun j => (hf j).1) hgen]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      exact Ideal.subset_span ⟨j.1, by simp only [rel, dif_pos j.2]⟩
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      by_cases h : i < G (G^[45] s)
      · simp only [rel, dif_pos h]
        exact Ideal.subset_span ⟨_, rfl⟩
      · simp only [rel, dif_neg h, map_zero]
        exact zero_mem _
  · rw [h_step_55675]
    exact h_step_8071 L (Option (Fin (n + 2))) _ aux_sym_6643 v' h_step_21771 h_step_38622 hclosed

end aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs5618.AuxNs268
