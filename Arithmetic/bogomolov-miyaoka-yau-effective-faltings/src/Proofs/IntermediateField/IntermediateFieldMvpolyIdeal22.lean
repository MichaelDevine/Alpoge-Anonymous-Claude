module
public import Proofs.IntermediateField.IntermediateFieldMvpolyAlgHomLe4
public import Proofs.MvPolynomial.MvpolySubmoduleIdealEq14
public import Proofs.MvPolynomial.MvpolyIdealLocalizationEq3

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
namespace AuxNs5230
open MvPolynomial AuxNs3590
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : AuxNs3590 ρ}

theorem aux_lem_19632 (G : ω.AuxNs4382) (hρ : AuxNs70 ρ) {E K L : Type} [Field E] [Field K] [Field L]
    [Algebra k E] [Algebra k K] [Algebra k L] [Algebra E K] [Algebra E L] [IsScalarTower k E L] {P : G.AuxStruct13 K}
    {p : G.AuxStruct13 E} (h : P.AuxNs3351 E p) : P.AuxNs3351 E (G.map hρ (IsScalarTower.toAlgHom k E L) p) := by
  intro q e hq h0
  have hm := G.aux_lem_17408 hρ (IsScalarTower.toAlgHom k E L) (AuxStruct13.aux_lem_21389 p)
  obtain ⟨u, -, hrep⟩ := hm.aux_lem_11091 (AuxStruct13.aux_lem_21389 (G.map hρ (IsScalarTower.toAlgHom k E L) p))
  rw [hrep, AuxNs6160.aeval_eq_of_mvpoly_lem_114 hq]
  have : aeval (fun l => (IsScalarTower.toAlgHom k E L) (p.1.rep l)) q = algebraMap E L (aeval p.1.rep q) :=
    AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5 (Algebra.ofId E L) _ q
  rw [this, h q e hq h0, map_zero, mul_zero]

theorem mvpoly_alg_hom_lem_23 {E T : Type} [Field E] [Algebra k E] [CommRing T] [Algebra k T] [Algebra E T]
    [IsScalarTower k E T] (c : Fin (r + 1) → E) (t : Fin (r + 1) → T)
    (p : MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) k) :
    aeval t (aeval (Sum.elim (fun m => C (c m)) X) p : MvPolynomial (Fin (r + 1)) E) =
      aeval (Sum.elim (fun m => algebraMap E T (c m)) t) p := by
  have := AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5 ((aeval t).restrictScalars k : MvPolynomial (Fin (r + 1)) E →ₐ[k] T)
    (Sum.elim (fun m => C (c m)) X) p
  have h_step_55675 : (fun l => ((aeval t).restrictScalars k : MvPolynomial (Fin (r + 1)) E →ₐ[k] T)
      (Sum.elim (fun m => C (c m)) X l)) = Sum.elim (fun m => algebraMap E T (c m)) t := by
    funext s
    cases s <;> simp
  rw [h_step_55675, AlgHom.restrictScalars_apply] at this
  exact this.symm

theorem alg_hom_ne_zero_lem_44 {E A : Type} [Field E] [IsAlgClosed E] [CommRing A] [IsDomain A]
    [Algebra E A] [Algebra.FiniteType E A] {a : A} (ha : a ≠ 0) : ∃ φ : A →ₐ[E] E, φ a ≠ 0 := by
  have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := E)
  have hbot : (⊥ : Ideal A).jacobson = ⊥ := IsJacobsonRing.out' _ Ideal.isPrime_bot.isRadical
  have hmem : a ∉ (⊥ : Ideal A).jacobson := by rw [hbot]; exact ha
  obtain ⟨J, ⟨-, aux_sym_5952⟩, haJ⟩ : ∃ J ∈ {J : Ideal A | ⊥ ≤ J ∧ J.IsMaximal}, a ∉ J := by
    by_contra! h
    exact hmem (Ideal.mem_sInf.2 fun J aux_sym_5952 => h J aux_sym_5952)
  letI := Ideal.Quotient.field J
  haveI : Algebra.FiniteType E (A ⧸ J) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ E J) (Ideal.Quotient.mkₐ_surjective E J)
  haveI := finite_of_finite_type_of_isJacobsonRing E (A ⧸ J)
  let ψ : (A ⧸ J) →ₐ[E] E := IsAlgClosed.lift
  refine ⟨ψ.comp (Ideal.Quotient.mkₐ E J), ?_⟩
  rw [AlgHom.comp_apply, Ne, map_eq_zero_iff ψ ψ.toRingHom.injective, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.eq_zero_iff_mem]
  exact haJ

theorem aeval_ne_zero_of_mvpoly_lem_2 {E L : Type} [Field E] [Field L] [Algebra k L] [Algebra E L] {V : ω.AuxStruct13 L}
    {y y' : Fin (r + 1) → L} (hy : V.AuxNs346 y) (hy' : V.AuxNs346 y') {Q : MvPolynomial (Fin (r + 1)) E} {e : ℕ}
    (hQ : Q.IsHomogeneous e) (h : aeval y Q ≠ 0) : aeval y' Q ≠ 0 := by
  obtain ⟨u, hu, rfl⟩ := hy.aux_lem_11091 hy'
  rw [AuxNs6160.aeval_eq_of_mvpoly_lem_114 hQ]
  exact mul_ne_zero (pow_ne_zero _ hu) h

theorem aux_sym_8037 {E K : Type} [Field E] [Field K] [Algebra E K] (O : ValuationSubring K)
    (hE : ∀ c, algebraMap E K c ∈ O) {y : Fin (r + 1) → K} (hy : ∀ l, y l ∈ O) (p : MvPolynomial (Fin (r + 1)) E) :
    aeval y p ∈ O := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact hE a
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p l hp => rw [map_mul, aeval_X]; exact mul_mem hp (hy l)

end AuxNs5230

open MvPolynomial AuxNs3590

theorem aux_lem_3387 : AuxNs5230 := by
  intro k _ _ r ι ρ hρ ω G E K _ _ _ _ _ _ _ o ξ P hξ hP hgen
  classical
  obtain ⟨d, L, _, _, _, _, W, aux_sym_2422, aux_sym_4196, h_step_16388, h_step_22255, h_step_9116, hmax⟩ := AuxNs5230.aux_lem_9777 G hρ E
  obtain ⟨K₂, _, _, _, _, i, i', hi⟩ := AuxNs6160.alg_hom_exists_lem_8 k E K L
  let Z : G.AuxStruct13 K₂ := G.map hρ (i.restrictScalars k) P - G.map hρ (i'.restrictScalars k) W
  obtain ⟨h_step_41578, z, hz, h_step_11364⟩ := AuxNs3590.AuxStruct13.aux_exists_lem_557 hρ Z
  let K₀ := IntermediateField.adjoin E (Set.range z)
  let ζ : Fin (r + 1) → K₀ := fun l => ⟨z l, IntermediateField.subset_adjoin E _ ⟨l, rfl⟩⟩
  have h_step_42071 : ω.auxDef_5983 h_step_41578 ζ := ⟨hz.1, Subtype.ext hz.2.1, fun i => Subtype.val_injective
    ((AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5 (K₀.val.restrictScalars k) ζ (ρ i)).symm.trans (hz.2.2 i))⟩
  have h_step_15900 : IntermediateField.adjoin E (Set.range ζ) = ⊤ := by
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl
  refine ⟨K₀, inferInstance, inferInstance, inferInstance, inferInstance, h_step_41578, ζ, h_step_42071, h_step_15900, ?_⟩
  intro q hq
  obtain ⟨aux_sym_7115, h_step_19629, h_step_54528⟩ := mvpoly_aeval_eq_lem_117 q h_step_41578 q.totalDegree le_rfl
  set Q : MvPolynomial (Fin (r + 1)) E := X h_step_41578 * aux_sym_7115 with h_step_49587
  have hQ : Q.IsHomogeneous (1 + q.totalDegree) := (isHomogeneous_X E h_step_41578).mul h_step_19629
  have h_step_8187 : ∀ {R : Type} [Field R] [Algebra E R] (y : Fin (r + 1) → R), y h_step_41578 = 1 → aeval y Q = aeval y q := by
    intro R _ _ y hy
    rw [h_step_49587, map_mul, aeval_X, hy, one_mul, h_step_54528 R y hy]
  have h_step_17208 : ∀ {R : Type} [Field R] [Algebra E R] (y : Fin (r + 1) → R), y h_step_41578 = 0 → aeval y Q = 0 := by
    intro R _ _ y hy
    rw [h_step_49587, map_mul, aeval_X, hy, zero_mul]
  have hQs : ∀ {R : Type} [Field R] [Algebra E R] (y : Fin (r + 1) → R), y h_step_41578 ≠ 0 →
      aeval y Q = y h_step_41578 ^ (1 + q.totalDegree) * aeval ((y h_step_41578)⁻¹ • y) q := by
    intro R _ _ y hy
    rw [← h_step_8187 _ (by simp [hy]), AuxNs6160.aeval_eq_of_mvpoly_lem_114 hQ, ← mul_assoc, ← mul_pow,
      mul_inv_cancel₀ hy, one_pow, one_mul]
  have hQz : aeval z Q ≠ 0 := by
    rw [h_step_8187 z hz.2.1]
    intro h0
    have h1 : K₀.val (aeval ζ q) = 0 := (AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5 K₀.val ζ q).symm.trans h0
    exact hq (by simpa using h1)
  have h_step_698 : W.AuxNs3351 E W := fun _ _ _ h => h
  have aux_sym_5369 : ∀ (p : G.AuxStruct13 E) (x : Fin (r + 1) → E), P.AuxNs3351 E p → p.AuxNs346 x →
      ∃ (s : G.AuxStruct13 E) (c : Fin (r + 1) → E) (j : Fin G.n), W.AuxNs3351 E s ∧ s.AuxNs346 c ∧
        aeval (fun l => aeval (Sum.elim x c) (G.law j l)) Q ≠ 0 := by
    intro p x hPp hpx
    let aux_sym_1102 := G.map hρ (IsScalarTower.toAlgHom k E L) p
    have S := G.of_alg_hom_lem_202 hρ i i' hi (AuxNs5230.aux_lem_19632 G hρ (L := L) hPp) h_step_698
    obtain ⟨b, δ, x', h_step_45490, hx', h_step_53108, hxc, -⟩ := S.aux_lem_7012 hρ
    have hsub : (G.map hρ (IsScalarTower.toAlgHom k E L) p - (aux_sym_1102 - W)).AuxNs346 aux_sym_4196 := by
      rw [sub_sub_cancel]; exact h_step_22255
    have ht : Algebra.trdeg E (IntermediateField.adjoin E (Set.range δ)) ≤
        Algebra.trdeg E (IntermediateField.adjoin E (Set.range x')) :=
      (hmax K₂ Z b δ h_step_45490 h_step_53108).trans (h_step_9116.trans (AuxNs5230.intermediate_field_le_lem_4 G hρ hx' p hsub h_step_16388.2.1))
    have S' := S.of_intermediate_field_lem_3 h_step_45490 hx' h_step_53108.2.1 hxc.2.1 ht
    have h_step_20502 : aeval Z.1.rep Q ≠ 0 := AuxNs5230.aeval_ne_zero_of_mvpoly_lem_2 h_step_11364 (AuxNs3590.AuxStruct13.aux_lem_21389 Z) hQ hQz
    have hpW : aeval (aux_sym_1102 - W).1.rep Q ≠ 0 := fun h0 => h_step_20502 (S' Q _ hQ h0)
    have hxL : aux_sym_1102.AuxNs346 fun l => IsScalarTower.toAlgHom k E L (x l) := G.aux_lem_17408 hρ _ hpx
    obtain ⟨j, aux_sym_7933, hjl⟩ := G.complete L aux_sym_1102 W _ _ hxL h_step_22255
    have aux_sym_4289 := G.sound L aux_sym_1102 W _ _ hxL h_step_22255 j aux_sym_7933 hjl
    have hT : aeval (fun l => aeval (Sum.elim (fun l => IsScalarTower.toAlgHom k E L (x l)) aux_sym_4196) (G.law j l)) Q ≠ 0 :=
      AuxNs5230.aeval_ne_zero_of_mvpoly_lem_2 (AuxNs3590.AuxStruct13.aux_lem_21389 _) aux_sym_4289 hQ hpW
    let T : MvPolynomial (Fin (r + 1)) E :=
      bind₁ (fun l => (aeval (Sum.elim (fun m => C (x m)) X) (G.law j l) : MvPolynomial (Fin (r + 1)) E)) Q
    have h_step_6624 : ∀ {R : Type} [CommRing R] [Algebra k R] [Algebra E R] [IsScalarTower k E R]
        (t : Fin (r + 1) → R),
        aeval t T = aeval (fun l => aeval (Sum.elim (fun m => algebraMap E R (x m)) t) (G.law j l)) Q := by
      intro R _ _ _ _ t
      simp only [T, aeval_bind₁, AuxNs5230.mvpoly_alg_hom_lem_23]
    have hT' : aeval aux_sym_4196 T ≠ 0 := by rw [h_step_6624]; exact hT
    let A := (aeval aux_sym_4196 : MvPolynomial (Fin (r + 1)) E →ₐ[E] L).range
    let aux_sym_10926 : Fin (r + 1) → A := fun l => ⟨aux_sym_4196 l, X l, aeval_X aux_sym_4196 l⟩
    have h_step_14164 : ∀ p : MvPolynomial (Fin (r + 1)) E, ((aeval aux_sym_10926 p : A) : L) = aeval aux_sym_4196 p := fun p =>
      (AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5 A.val aux_sym_10926 p).symm
    haveI : Algebra.FiniteType E A := Algebra.FiniteType.of_surjective
      (aeval aux_sym_4196 : MvPolynomial (Fin (r + 1)) E →ₐ[E] L).rangeRestrict (AlgHom.rangeRestrict_surjective _)
    have h_step_8167 : aeval aux_sym_10926 T ≠ 0 := fun h0 => hT' (by rw [← h_step_14164, h0]; rfl)
    obtain ⟨φ, hφ⟩ := AuxNs5230.alg_hom_ne_zero_lem_44 (E := E) h_step_8167
    let c : Fin (r + 1) → E := fun l => φ (aux_sym_10926 l)
    have h_step_39044 : φ (aeval aux_sym_10926 T) = aeval c T := (AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5 φ aux_sym_10926 T).symm
    have h_step_30987 : ∀ i, aeval c (ρ i) = 0 := fun i => by
      have h1 : aeval aux_sym_10926 (ρ i) = 0 := Subtype.val_injective
        ((AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5 (A.val.restrictScalars k) aux_sym_10926 (ρ i)).symm.trans (h_step_16388.2.2 i))
      have h2 := AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5 (φ.restrictScalars k) aux_sym_10926 (ρ i)
      rw [h1, map_zero] at h2
      exact h2
    have hcb : c aux_sym_2422 = 1 := by
      have : aux_sym_10926 aux_sym_2422 = 1 := Subtype.ext h_step_16388.2.1
      simp [c, this]
    obtain ⟨s, hs⟩ := AuxNs3590.AuxStruct13.aux_sym_4080 (ω := ω) hρ h_step_30987 ⟨aux_sym_2422, h_step_16388.1, by rw [hcb]; exact one_ne_zero⟩
    have hWs : W.AuxNs3351 E s :=
      AuxNs3590.AuxStruct13.aux_sym_1130 (A.val) Subtype.val_injective φ aux_sym_10926 h_step_22255 hs
    refine ⟨s, c, j, hWs, hs, ?_⟩
    have h2 := h_step_6624 (R := E) c
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at h2
    rw [← h2, ← h_step_39044]
    exact hφ
  obtain ⟨aux_sym_899, h_step_3799, hcov⟩ := AuxNs5230.aux_lem_19667 G hρ hP (fun s => W.AuxNs3351 E s) Q hQ (by omega) aux_sym_5369
  refine ⟨aux_sym_899.length, fun j => (aux_sym_899.get j).1, fun j => ((aux_sym_899.get j).2 h_step_41578)⁻¹ • (aux_sym_899.get j).2, fun j => ?_, ?_⟩
  · obtain ⟨hWs, h_step_3908, h_step_34435⟩ := h_step_3799 _ (List.get_mem aux_sym_899 j)
    have hy0 : (aux_sym_899.get j).2 h_step_41578 ≠ 0 := fun h0 => h_step_34435 (h_step_17208 _ h0)
    have hx1 : (((aux_sym_899.get j).2 h_step_41578)⁻¹ • (aux_sym_899.get j).2) h_step_41578 = 1 := by
      rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ hy0]
    have h_step_39941 := h_step_3908.smul (inv_ne_zero hy0)
    refine ⟨h_step_39941, ?_, ?_⟩
    · have h_step_40482 : P.AuxNs3351 E P := fun _ _ _ h => h
      have aux_sym_7370 := G.of_alg_hom_lem_202 hρ i i' hi h_step_40482 (AuxNs5230.aux_lem_19632 G hρ (L := K) hWs)
      have h_step_40528 := (AuxNs3590.AuxStruct13.mvpoly_aeval_iff_lem_9 h_step_11364 h_step_39941 hz.2.1 hx1).1 aux_sym_7370
      intro q' hq'
      apply h_step_40528
      have := AuxNs6160.aeval_eq_of_mvpoly_alg_hom_lem_5 K₀.val ζ q'
      rw [hq', map_zero] at this
      exact this
    · rw [hQs _ hy0] at h_step_34435
      exact right_ne_zero_of_mul h_step_34435
  · intro O hE hint
    obtain ⟨t, ht, h_step_33697, h_step_32657⟩ := hcov O hE hint
    obtain ⟨j, rfl⟩ := List.mem_iff_get.1 ht
    refine ⟨j, ?_⟩
    obtain ⟨-, -, h_step_34435⟩ := h_step_3799 _ ht
    have hy0 : (aux_sym_899.get j).2 h_step_41578 ≠ 0 := fun h0 => h_step_34435 (h_step_17208 _ h0)
    have h_step_17184 : aeval (aux_sym_899.get j).2 Q = (aux_sym_899.get j).2 h_step_41578 * aeval (aux_sym_899.get j).2 aux_sym_7115 := by
      rw [h_step_49587, map_mul, aeval_X]
    have ha0 : aeval (aux_sym_899.get j).2 aux_sym_7115 ≠ 0 := fun h0 => h_step_34435 (by rw [h_step_17184, h0, mul_zero])
    have hinv : ((aux_sym_899.get j).2 h_step_41578)⁻¹ ∈ O := by
      have : ((aux_sym_899.get j).2 h_step_41578)⁻¹ = aeval (aux_sym_899.get j).2 aux_sym_7115 * (aeval (aux_sym_899.get j).2 Q)⁻¹ := by
        rw [h_step_17184, mul_inv, mul_left_comm, mul_inv_cancel₀ ha0, mul_one]
      rw [this]
      exact mul_mem (AuxNs5230.aux_sym_8037 O hE h_step_33697 aux_sym_7115) h_step_32657
    refine ⟨fun l => ?_, ?_⟩
    · simpa only [Pi.smul_apply, smul_eq_mul] using mul_mem hinv (h_step_33697 l)
    · have h := hQs _ hy0
      have : (aeval (((aux_sym_899.get j).2 h_step_41578)⁻¹ • (aux_sym_899.get j).2) q)⁻¹ =
          (aux_sym_899.get j).2 h_step_41578 ^ (1 + q.totalDegree) * (aeval (aux_sym_899.get j).2 Q)⁻¹ := by
        rw [h, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hy0), one_mul]
      rw [this]
      exact mul_mem (pow_mem (h_step_33697 h_step_41578) _) h_step_32657

end AuxNs3019.AuxNs3294
