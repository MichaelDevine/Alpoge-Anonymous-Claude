import Mathlib
import Proofs.Weierstrass.WeierstrassPolyRingHom
import Proofs.IntermediateField.IntermediateFieldPolyFinrankNeZero
import Proofs.Weierstrass.WeierstrassMod2
import Proofs.Weierstrass.WeierstrassValuationPolyLe2
import Proofs.Weierstrass.WeierstrassPolySubfieldEq
import Proofs.Weierstrass.WeierstrassPolyAlgHom3
import Proofs.Weierstrass.WeierstrassPolyFinsetEq
import Proofs.General.AuxLemmas176

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_8266.L.AuxNs5636

open Polynomial IntermediateField WeierstrassCurve.Affine

noncomputable section

section AuxNs6552

theorem poly_le_lem_161 (G : MvPolynomial (Fin 2) ℚ) {K : Type} [Field K] [CharZero K] (c : K) :
    (MvPolynomial.aeval ![Polynomial.C c, Polynomial.X] G).natDegree ≤ G.totalDegree := by
  conv_lhs => rw [G.as_sum]
  rw [map_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun s hs => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  refine (natDegree_mul_le).trans ?_
  have h1 : (algebraMap ℚ K[X] (G.coeff s)).natDegree = 0 := by
    rw [Polynomial.algebraMap_apply]; exact natDegree_C _
  have h2 : (Polynomial.C c ^ s 0 * X ^ s 1).natDegree ≤ s 1 := by
    rw [← C_pow]; exact (natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _)
  have h3 := MvPolynomial.le_totalDegree hs
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at h3
  omega

theorem mvpoly_poly_ne_zero_lem_33 (G : MvPolynomial (Fin 2) ℚ) (hG : G ≠ 0) {K : Type} [Field K] [CharZero K] (c : K)
    (hc : Transcendental ℚ c) : MvPolynomial.aeval ![Polynomial.C c, Polynomial.X] G ≠ 0 := by
  intro h
  apply hG
  apply MvPolynomial.funext
  intro x
  rw [map_zero]
  set g : ℚ[X] := MvPolynomial.aeval ![Polynomial.X, Polynomial.C (x 1)] G
  have e1 : Polynomial.aeval c g = MvPolynomial.aeval ![c, ((x 1 : ℚ) : K)] G := by
    rw [show Polynomial.aeval c g = (Polynomial.aeval c : ℚ[X] →ₐ[ℚ] K) g from rfl,
      MvPolynomial.comp_aeval_apply]
    have hf : (fun i => (Polynomial.aeval c : ℚ[X] →ₐ[ℚ] K) (![Polynomial.X, Polynomial.C (x 1)] i)) =
        ![c, ((x 1 : ℚ) : K)] := by
      funext i; fin_cases i <;> simp
    rw [hf]
  have e2 : MvPolynomial.aeval ![c, ((x 1 : ℚ) : K)] G =
      ((Polynomial.aeval ((x 1 : ℚ) : K)).restrictScalars ℚ : K[X] →ₐ[ℚ] K)
        (MvPolynomial.aeval ![Polynomial.C c, Polynomial.X] G) := by
    rw [MvPolynomial.comp_aeval_apply]
    have hf : (fun i => ((Polynomial.aeval ((x 1 : ℚ) : K)).restrictScalars ℚ : K[X] →ₐ[ℚ] K)
        (![Polynomial.C c, Polynomial.X] i)) = ![c, ((x 1 : ℚ) : K)] := by
      funext i; fin_cases i <;> simp
    rw [hf]
  have hg : Polynomial.aeval c g = 0 := by rw [e1, e2, h, map_zero]
  have hg0 : g = 0 := (transcendental_iff_injective.1 hc) (hg.trans (map_zero _).symm)
  have aux_sym_7858 : MvPolynomial.eval x G = (Polynomial.aeval (x 0) : ℚ[X] →ₐ[ℚ] ℚ) g := by
    rw [MvPolynomial.comp_aeval_apply]
    have hf : (fun i => (Polynomial.aeval (x 0) : ℚ[X] →ₐ[ℚ] ℚ) (![Polynomial.X, Polynomial.C (x 1)] i)) =
        x := by
      funext i; fin_cases i <;> simp
    rw [hf]; rfl
  rw [aux_sym_7858, hg0, map_zero]

variable {F E : Type} [Field F] [CharZero F] [Field E] [CharZero E] [Algebra F E]

theorem aux_lem_17907 {l : E} (hl : Transcendental F l) : Transcendental ℚ (AdjoinSimple.gen F l) := by
  intro h
  apply hl
  have h1 : IsAlgebraic ℚ l := by
    have := h.algHom (IsScalarTower.toAlgHom ℚ F⟮l⟯ E)
    simpa [AdjoinSimple.coe_gen] using this
  exact h1.tower_top F

theorem mvpoly_finrank_le_of_aeval_lem {l : E} (hl : Transcendental F l) (G : MvPolynomial (Fin 2) ℚ) (hG : G ≠ 0)
    (v : E) (aux_sym_6589 : MvPolynomial.aeval ![l, v] G = 0) :
    IsIntegral F⟮l⟯ v ∧ Module.finrank F⟮l⟯ F⟮l⟯⟮v⟯ ≤ G.totalDegree := by
  set H : F⟮l⟯[X] := MvPolynomial.aeval ![Polynomial.C (AdjoinSimple.gen F l), Polynomial.X] G
  have h_step_8519 : H ≠ 0 := mvpoly_poly_ne_zero_lem_33 G hG _ (aux_lem_17907 hl)
  have h_step_49496 : Polynomial.aeval v H = 0 := by
    have := MvPolynomial.comp_aeval_apply (![Polynomial.C (AdjoinSimple.gen F l), Polynomial.X])
      ((Polynomial.aeval v : F⟮l⟯[X] →ₐ[F⟮l⟯] E).restrictScalars ℚ) G
    have hf : (fun i => ((Polynomial.aeval v : F⟮l⟯[X] →ₐ[F⟮l⟯] E).restrictScalars ℚ)
        (![Polynomial.C (AdjoinSimple.gen F l), Polynomial.X] i)) = ![l, v] := by
      funext i; fin_cases i <;> simp [AdjoinSimple.coe_gen]
    rw [hf] at this
    rw [← aux_sym_6589, ← this]; rfl
  have hint : IsIntegral F⟮l⟯ v := (show IsAlgebraic F⟮l⟯ v from ⟨H, h_step_8519, h_step_49496⟩).isIntegral
  refine ⟨hint, ?_⟩
  rw [IntermediateField.adjoin.finrank hint]
  exact (natDegree_le_of_dvd (minpoly.dvd _ _ h_step_49496) h_step_8519).trans (poly_le_lem_161 G _)

end AuxNs6552

section Int

variable {F E : Type} [Field F] [CharZero F] [Field E] [CharZero E] [DecidableEq E] [Algebra F E]

theorem alg_hom_eq_lem_110 (V : ValuationSubring E) (hF : ∀ c : F, algebraMap F E c ∈ V) (c : F) (hc : c ≠ 0) :
    V.valuation (algebraMap F E c) = 1 := by
  have h1 := (V.valuation_le_one_iff _).2 (hF c)
  have h2 := (V.valuation_le_one_iff _).2 (hF c⁻¹)
  have hm : V.valuation (algebraMap F E c) * V.valuation (algebraMap F E c⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
  exact le_antisymm h1 (hm ▸ mul_le_of_le_one_right' h2)

theorem le_of_alg_hom_lem_84 (V : ValuationSubring E) (hF : ∀ c : F, algebraMap F E c ∈ V) {l : E} (h_step_17229 : l ≠ 0)
    (aux_sym_2961 : l ≠ 1) (T : (aux_sym_7379 l).toAffine.Point) (n : ℕ) (hn : 0 < n) (h_step_29166 : n • T = 0) (hT : T ≠ 0) :
    V.valuation (aux_sym_10735 T) ≤ max 1 (V.valuation l) := by
  have h := aux_sym_8266.C.aux_lem_7645 E V.ValueGroup V.valuation l h_step_17229 aux_sym_2961 T n hn h_step_29166 hT
  have hn1 : V.valuation (n : E) = 1 := by
    have := alg_hom_eq_lem_110 V hF (n : F) (by exact_mod_cast hn.ne')
    simpa using this
  rwa [hn1, one_pow, mul_one] at h

theorem aux_mem_lem_1597 (V : ValuationSubring E) {l : E} (h_step_54298 : l ∈ V) (T : (aux_sym_7379 l).toAffine.Point)
    (hx : aux_sym_10735 T ∈ V) : aux_sym_8266.V.aux_sym_3429 T ∈ V := by
  cases T with
  | zero => exact V.zero_mem
  | some x y h =>
    have heq := h.1
    rw [WeierstrassCurve.Affine.equation_iff] at heq
    simp only [aux_sym_7379, aux_decl_67, zero_mul, add_zero] at heq
    have hxV : x ∈ V := hx
    have hy2 : y ^ 2 ∈ V := by
      rw [heq]
      exact add_mem (add_mem (pow_mem hxV 3) (mul_mem (neg_mem (add_mem (one_mem V) h_step_54298))
        (pow_mem hxV 2))) (mul_mem h_step_54298 hxV)
    have aux_sym_6589 := (V.valuation_le_one_iff _).2 hy2
    rw [map_pow] at aux_sym_6589
    exact (V.valuation_le_one_iff _).1 (pow_le_one_iff_of_nonneg zero_le (by norm_num) |>.1 aux_sym_6589)

end Int

section Main

theorem aux_lem_12818 {G H : Type} [AddGroup G] [AddGroup H] (C : AddSubgroup G) [Finite C] (m : G →+ H) :
    Finite (C.map m) :=
  Finite.of_surjective (fun x : C => (⟨m x, AddSubgroup.mem_map_of_mem m x.2⟩ : C.map m))
    (by rintro ⟨_, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩)

theorem eq_of_card_lem_27 {Ω : Type} [Field Ω] [CharZero Ω] [DecidableEq Ω] {l1 aux_sym_1247 : Ω} (h : l1 = aux_sym_1247)
    (h_step_17229 : aux_sym_1247 ≠ 0) (aux_sym_2961 : aux_sym_1247 ≠ 1) (C1 h_step_8639 : AddSubgroup (aux_sym_7379 l1).toAffine.Point) [Finite C1]
    (aux_sym_3145 : h_step_8639 ≤ C1) (aux_sym_1183 : (aux_sym_7379 aux_sym_1247).toAffine.Point) [Finite (AddSubgroup.zmultiples aux_sym_1183)]
    (h_step_30296 : AddSubgroup (aux_sym_7379 aux_sym_1247).toAffine.Point) (h_step_32407 : h_step_30296 ≤ AddSubgroup.zmultiples aux_sym_1183)
    (h_step_26621 : aux_sym_61 l1 C1 = aux_sym_61 aux_sym_1247 (AddSubgroup.zmultiples aux_sym_1183))
    (h_step_48668 : aux_sym_2737 l1 C1 = aux_sym_2737 aux_sym_1247 (AddSubgroup.zmultiples aux_sym_1183))
    (hc : Nat.card h_step_8639 = Nat.card h_step_30296) :
    aux_sym_10647 l1 C1 = aux_sym_10647 aux_sym_1247 (AddSubgroup.zmultiples aux_sym_1183) ∧ aux_sym_10647 l1 h_step_8639 = aux_sym_10647 aux_sym_1247 h_step_30296 := by
  subst h
  have hC := aux_sym_8266.V.aux_lem_28676 Ω l1 h_step_17229 aux_sym_2961 C1 (AddSubgroup.zmultiples aux_sym_1183) h_step_26621 h_step_48668
  subst hC
  exact ⟨rfl, by rw [eq_of_card_lem_4 aux_sym_1183 h_step_8639 h_step_30296 aux_sym_3145 h_step_32407 hc]⟩

variable {F E : Type} [Field F] [CharZero F] [Field E] [CharZero E] [DecidableEq E] [Algebra F E]

theorem aux_eq_zero_lem_1353 {l : E} (h_step_17229 : l ≠ 0) : 2 • aux_sym_390 l h_step_17229 = 0 := by
  have hneg : -aux_sym_390 l h_step_17229 = aux_sym_390 l h_step_17229 := by
    rw [aux_sym_390, Point.neg_some]
    congr 1
    simp [negY, aux_sym_7379]
  rw [two_nsmul]
  nth_rewrite 1 [← hneg]
  exact neg_add_cancel _

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem le_of_intermediate_field_mvpoly_lem_3 {l : E} (hl : Transcendental F l) (T : (aux_sym_7379 l).toAffine.Point) (N M : ℕ)
    (hN : addOrderOf T = N) (aux_sym_6804 : 0 < N) (aux_sym_4786 : T ≠ 0)
    (hgen : IntermediateField.adjoin F {l, aux_sym_10735 T, aux_sym_8266.V.aux_sym_3429 T} = ⊤)
    (hG : ∀ i ∈ ({2, 3, 4} : Finset (Fin 5)), ∃ G : MvPolynomial (Fin 2) ℚ, G ≠ 0 ∧
      G.totalDegree ≤ M ∧ MvPolynomial.aeval ![l, aux_sym_2737 l (AddSubgroup.zmultiples T) i] G = 0) :
    N ≤ 16 * M ^ 9 := by
  classical
  have h_step_17229 := aux_ne_zero_lem_539 hl
  have aux_sym_2961 := aux_ne_lem_224 hl
  set C := AddSubgroup.zmultiples T with h_step_29206
  have h_step_38920 : N • T = 0 := hN ▸ addOrderOf_nsmul_eq_zero T
  haveI : Finite C :=
    (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, aux_sym_6804, h_step_38920⟩).finite_zmultiples
  have h_step_27376 : aux_sym_61 l C = N := by rw [aux_sym_61, Nat.card_zmultiples, hN]
  obtain ⟨G2, aux_sym_7803, aux_sym_5488, aux_sym_3543⟩ := hG 2 (by decide)
  obtain ⟨aux_sym_8878, aux_sym_7114, h_step_56180, h_step_38136⟩ := hG 3 (by decide)
  obtain ⟨aux_sym_2249, aux_sym_4670, h_step_44035, h_step_4784⟩ := hG 4 (by decide)
  obtain ⟨-, hf2⟩ := mvpoly_finrank_le_of_aeval_lem hl G2 aux_sym_7803 _ aux_sym_3543
  obtain ⟨-, h_step_39363⟩ := mvpoly_finrank_le_of_aeval_lem hl aux_sym_8878 aux_sym_7114 _ h_step_38136
  obtain ⟨-, h_step_56128⟩ := mvpoly_finrank_le_of_aeval_lem hl aux_sym_2249 aux_sym_4670 _ h_step_4784
  set aux_sym_1963 : IntermediateField F⟮l⟯ E := F⟮l⟯⟮aux_sym_2737 l C 2⟯ ⊔ F⟮l⟯⟮aux_sym_2737 l C 3⟯ ⊔ F⟮l⟯⟮aux_sym_2737 l C 4⟯ with h_step_9177
  have hδ : Module.finrank F⟮l⟯ aux_sym_1963 ≤ M ^ 3 := by
    refine (IntermediateField.finrank_sup_le _ _).trans ?_
    refine (Nat.mul_le_mul_right _ (IntermediateField.finrank_sup_le _ _)).trans ?_
    calc _ ≤ M * M * M := Nat.mul_le_mul (Nat.mul_le_mul (hf2.trans aux_sym_5488) (h_step_39363.trans h_step_56180)) (h_step_56128.trans h_step_44035)
      _ = M ^ 3 := by ring
  have h_step_6127 : l ∈ aux_sym_1963 := by
    have := aux_sym_1963.algebraMap_mem (AdjoinSimple.gen F l)
    simpa [AdjoinSimple.coe_gen] using this
  have h_step_46312 : ∀ i, aux_sym_2737 l C i ∈ aux_sym_1963 := by
    intro i
    fin_cases i
    · simpa [aux_sym_2737] using h_step_6127
    · simp only [aux_sym_2737, a, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      exact div_mem (one_mem _) (mul_mem (mul_mem (ofNat_mem _ 2) h_step_6127) (sub_mem h_step_6127 (one_mem _)))
    · exact (le_sup_left.trans le_sup_left : F⟮l⟯⟮aux_sym_2737 l C 2⟯ ≤ aux_sym_1963) (mem_adjoin_simple_self _ _)
    · exact (le_sup_right.trans le_sup_left : F⟮l⟯⟮aux_sym_2737 l C 3⟯ ≤ aux_sym_1963) (mem_adjoin_simple_self _ _)
    · exact (le_sup_right : F⟮l⟯⟮aux_sym_2737 l C 4⟯ ≤ aux_sym_1963) (mem_adjoin_simple_self _ _)
  have hxV : ∀ V : ValuationSubring E, (∀ c : F, algebraMap F E c ∈ V) → l ∈ V → aux_sym_10735 T ∈ V := by
    intro V hF h_step_54298
    have h := le_of_alg_hom_lem_84 V hF h_step_17229 aux_sym_2961 T N aux_sym_6804 h_step_38920 aux_sym_4786
    rw [max_eq_left ((V.valuation_le_one_iff l).2 h_step_54298)] at h
    exact (V.valuation_le_one_iff _).1 h
  have hxI : IsIntegral F⟮l⟯ (aux_sym_10735 T) := (aux_lem_19363 hxV).tower_top
  have hyI : IsIntegral F⟮l⟯ (aux_sym_8266.V.aux_sym_3429 T) :=
    (aux_lem_19363 fun V hF h_step_54298 => aux_mem_lem_1597 V h_step_54298 T (hxV V hF h_step_54298)).tower_top
  haveI hfin : FiniteDimensional F⟮l⟯ E := by
    have h1 : FiniteDimensional F⟮l⟯ (IntermediateField.adjoin F⟮l⟯ ({aux_sym_10735 T, aux_sym_8266.V.aux_sym_3429 T} : Set E)) :=
      IntermediateField.finiteDimensional_adjoin (by
        intro x hx
        rcases hx with rfl | rfl
        · exact hxI
        · exact hyI)
    have h2 : IntermediateField.adjoin F⟮l⟯ ({aux_sym_10735 T, aux_sym_8266.V.aux_sym_3429 T} : Set E) = ⊤ := by
      apply IntermediateField.restrictScalars_injective F
      rw [IntermediateField.adjoin_adjoin_left, IntermediateField.restrictScalars_top, Set.singleton_union]
      exact hgen
    rw [h2] at h1
    exact (IntermediateField.topEquiv (F := F⟮l⟯) (E := E)).toLinearEquiv.finiteDimensional
  obtain ⟨w, h_step_47251, hw, h_step_22472⟩ := aux_lem_20816 hl hfin
  obtain ⟨z, hz⟩ := aux_sym_12 (w := w) h_step_17229
  have h_step_18726 : 0 < z := by rw [hz] at h_step_22472; exact_mod_cast h_step_22472
  set wl := z.toNat
  have hwl : w l = ((wl : ℤ) : WithTop ℤ) := by rw [hz, Int.toNat_of_nonneg h_step_18726.le]
  have h_step_53748 : 0 < wl := by omega
  obtain ⟨e, he0, aux_sym_1515, π, h_step_27302, aux_sym_5293, hπ⟩ := aux_lem_1200 hw hwl h_step_53748 aux_sym_1963
  have hdesc : ∀ C0 : AddSubgroup (aux_sym_7379 l).toAffine.Point, C0 ≤ C →
      ∀ i, (aux_sym_10647 l C).coeff i ∈ aux_sym_1963 ∧ (aux_sym_10647 l C0).coeff i ∈ aux_sym_1963 := by
    intro C0 aux_sym_9176 i
    haveI : Algebra.IsAlgebraic F⟮l⟯ E := Algebra.IsAlgebraic.of_finite F⟮l⟯ E
    haveI : Algebra.IsAlgebraic F⟮l⟯ (AlgebraicClosure E) :=
      Algebra.IsAlgebraic.trans F⟮l⟯ E (AlgebraicClosure E)
    haveI : IsAlgClosure F⟮l⟯ (AlgebraicClosure E) := ⟨inferInstance, inferInstance⟩
    haveI : IsGalois F⟮l⟯ (AlgebraicClosure E) := IsAlgClosure.isGalois F⟮l⟯ (AlgebraicClosure E)
    let ι : E →+* AlgebraicClosure E := algebraMap E (AlgebraicClosure E)
    let h_step_49813 : IntermediateField F⟮l⟯ (AlgebraicClosure E) :=
      aux_sym_1963.map (IsScalarTower.toAlgHom F⟮l⟯ E (AlgebraicClosure E))
    obtain ⟨h_step_14331, h_step_18950, h_step_43316⟩ := aux_sym_8266.C.aux_lem_3361 E (AlgebraicClosure E) ι l
    haveI : Finite C0 := Finite.Set.subset (C : Set _) aux_sym_9176
    have key : ∀ p : E[X], (∀ σ : AlgebraicClosure E ≃ₐ[F⟮l⟯] AlgebraicClosure E,
        σ ∈ h_step_49813.fixingSubgroup → (p.map ι).map (σ : AlgebraicClosure E →+* AlgebraicClosure E) =
          p.map ι) → ∀ j, p.coeff j ∈ aux_sym_1963 := by
      intro p hp j
      have hmem : ι (p.coeff j) ∈ h_step_49813 := by
        rw [← InfiniteGalois.fixedField_fixingSubgroup h_step_49813, IntermediateField.mem_fixedField_iff]
        intro σ hσ
        have := congrArg (fun q => q.coeff j) (hp σ hσ)
        simpa [Polynomial.coeff_map] using this
      obtain ⟨y, hy, h_step_42552⟩ := (IntermediateField.mem_map aux_sym_1963).1 hmem
      have : y = p.coeff j := ι.injective (by simpa using h_step_42552)
      exact this ▸ hy
    have hσ : ∀ σ : AlgebraicClosure E ≃ₐ[F⟮l⟯] AlgebraicClosure E, σ ∈ h_step_49813.fixingSubgroup →
        ((aux_sym_10647 l C).map ι).map (σ : AlgebraicClosure E →+* AlgebraicClosure E) = (aux_sym_10647 l C).map ι ∧
        ((aux_sym_10647 l C0).map ι).map (σ : AlgebraicClosure E →+* AlgebraicClosure E) = (aux_sym_10647 l C0).map ι := by
      intro σ hσ
      have hfix : ∀ z ∈ aux_sym_1963, σ (ι z) = ι z := fun z hz =>
        (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ _ ((IntermediateField.mem_map aux_sym_1963).2 ⟨z, hz, rfl⟩)
      obtain ⟨h_step_28114, h_step_25961, h_step_17473⟩ := aux_sym_8266.C.aux_lem_3361 (AlgebraicClosure E) (AlgebraicClosure E)
        (σ : AlgebraicClosure E →+* AlgebraicClosure E) (ι l)
      have h_step_36291 : (σ : AlgebraicClosure E →+* AlgebraicClosure E) (ι l) = ι l := hfix l h_step_6127
      have h_step_41167 : ι l ≠ 0 := (map_ne_zero ι).2 h_step_17229
      have h_step_28702 : ι l ≠ 1 := fun h => aux_sym_2961 (ι.injective (by rw [h, map_one]))
      haveI : Finite (C.map h_step_14331) := aux_lem_12818 C h_step_14331
      haveI : Finite ((C.map h_step_14331).map h_step_28114) := aux_lem_12818 _ h_step_28114
      haveI : Finite (C0.map h_step_14331) := aux_lem_12818 C0 h_step_14331
      haveI : Finite ((C0.map h_step_14331).map h_step_28114) := aux_lem_12818 _ h_step_28114
      have h_step_9265 : C.map h_step_14331 = AddSubgroup.zmultiples (h_step_14331 T) := AddMonoidHom.map_zmultiples h_step_14331 T
      haveI : Finite (AddSubgroup.zmultiples (h_step_14331 T)) := h_step_9265 ▸ aux_lem_12818 C h_step_14331
      have h_step_26621 : aux_sym_61 ((σ : AlgebraicClosure E →+* AlgebraicClosure E) (ι l)) ((C.map h_step_14331).map h_step_28114) =
          aux_sym_61 (ι l) (AddSubgroup.zmultiples (h_step_14331 T)) := by
        rw [aux_eq_lem_12350 _ _ h_step_28114 h_step_25961, h_step_9265]
      have h_step_48668 : aux_sym_2737 ((σ : AlgebraicClosure E →+* AlgebraicClosure E) (ι l)) ((C.map h_step_14331).map h_step_28114) =
          aux_sym_2737 (ι l) (AddSubgroup.zmultiples (h_step_14331 T)) := by
        funext i
        rw [aux_eq_lem_9992 _ _ h_step_28114 h_step_17473 h_step_25961, ← h_step_9265, aux_eq_lem_9992 _ _ h_step_14331 h_step_43316 h_step_18950]
        exact hfix _ (h_step_46312 i)
      have hcard : Nat.card ((C0.map h_step_14331).map h_step_28114) = Nat.card (C0.map h_step_14331) :=
        AddSubgroup.card_map_of_injective h_step_25961
      obtain ⟨h1, h2⟩ := eq_of_card_lem_27 h_step_36291 h_step_41167 h_step_28702 ((C.map h_step_14331).map h_step_28114) ((C0.map h_step_14331).map h_step_28114)
        (AddSubgroup.map_mono (AddSubgroup.map_mono aux_sym_9176)) (h_step_14331 T) (C0.map h_step_14331)
        (h_step_9265 ▸ AddSubgroup.map_mono aux_sym_9176) h_step_26621 h_step_48668 hcard
      rw [← h_step_9265, aux_eq_lem_11903 _ _ h_step_28114 h_step_17473 h_step_25961, aux_eq_lem_11903 _ _ h_step_14331 h_step_43316 h_step_18950] at h1
      rw [aux_eq_lem_11903 _ _ h_step_28114 h_step_17473 h_step_25961, aux_eq_lem_11903 _ _ h_step_14331 h_step_43316 h_step_18950] at h2
      exact ⟨h1, h2⟩
    exact ⟨key _ (fun σ hσ' => (hσ σ hσ').1) i, key _ (fun σ hσ' => (hσ σ hσ').2) i⟩
  have h_step_7526 : w (2 * (aux_sym_61 l C : E)) = 0 := by
    have := hw.1 (2 * (N : F)) (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.2 aux_sym_6804.ne'))
    rw [map_mul, map_ofNat, map_natCast] at this
    rw [h_step_27376]; exact this
  obtain ⟨C0, aux_sym_9176, h_step_15559, hNe⟩ := aux_sym_8266.C.aux_lem_25090 E w l h_step_17229 aux_sym_2961 C aux_sym_1963.toSubfield e wl h_step_7526 hwl
    h_step_53748 h_step_6127 (fun i => (hdesc ⊥ bot_le i).1) aux_sym_1515
  have h_step_43534 : C0 ≤ C := fun T' hT' => ((aux_sym_9176 T').1 hT').1
  haveI : Finite C0 := Finite.Set.subset (C : Set _) h_step_43534
  set γ := aux_sym_8266.V.aux_sym_9676 l C0
  have h_step_1670 : γ ∈ aux_sym_1963 := aux_sym_8266.C.aux_lem_3853 E l h_step_17229 aux_sym_2961 C0 h_step_15559 aux_sym_1963.toSubfield h_step_6127
    (fun i => (hdesc C0 h_step_43534 i).2)
  have h_step_32131 : w γ = aux_sym_61 l C0 • w l := aux_sym_8266.C.aux_lem_22664 E w l h_step_17229 aux_sym_2961 C0
    (fun T' hT' => ((aux_sym_9176 T').1 hT'.1).2.resolve_left hT'.2)
  have h_step_53425 : w γ = (((aux_sym_61 l C0 * wl : ℕ) : ℤ) : WithTop ℤ) := by
    rw [h_step_32131, hwl, ← WithTop.coe_nsmul, nsmul_eq_mul]; norm_cast
  have h_step_29846 : γ ≠ 0 := by
    intro h; rw [h, AddValuation.map_zero] at h_step_53425; exact WithTop.top_ne_coe h_step_53425
  have h_step_25849 : γ = _ := aux_sym_8266.C.aux_lem_23291 E l h_step_17229 aux_sym_2961 C0 h_step_15559
  have h_step_14244 : ∀ T' ∈ auxDef_8330 l C0, T' + aux_sym_390 l h_step_17229 ≠ 0 ∧ (2 * N) • (T' + aux_sym_390 l h_step_17229) = 0 := by
    intro T' hT'
    have h_step_14382 : N • T' = 0 := by
      obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 (h_step_43534 hT'.1)
      rw [smul_comm, h_step_38920, smul_zero]
    refine ⟨fun h => h_step_15559 ?_, ?_⟩
    · rw [eq_neg_of_add_eq_zero_right h]; exact neg_mem hT'.1
    · rw [smul_add, ← smul_smul, h_step_14382, smul_zero, zero_add, mul_comm, ← smul_smul, aux_eq_zero_lem_1353, smul_zero]
  have hN2 : 0 < 2 * N := by omega
  have hint : IsIntegral (Algebra.adjoin F {l}) γ := by
    refine aux_lem_19363 fun V hF h_step_54298 => ?_
    have hxs : ∀ T' ∈ auxDef_8330 l C0, aux_sym_10735 (T' + aux_sym_390 l h_step_17229) ∈ V := by
      intro T' hT'
      have h := le_of_alg_hom_lem_84 V hF h_step_17229 aux_sym_2961 _ (2 * N) hN2 (h_step_14244 T' hT').2 (h_step_14244 T' hT').1
      rw [max_eq_left ((V.valuation_le_one_iff l).2 h_step_54298)] at h
      exact (V.valuation_le_one_iff _).1 h
    rw [h_step_25849]
    refine add_mem (mul_mem (by simpa using hF (ord l C0 : F)) h_step_54298) ?_
    refine finsum_mem_induction (· ∈ V) (zero_mem V) (fun _ _ => add_mem) fun T' hT' => ?_
    have aux_sym_2090 : aux_decl_67 l ∈ V := by simpa [aux_decl_67] using neg_mem (add_mem (one_mem V) h_step_54298)
    exact add_mem (mul_mem (mul_mem (ofNat_mem V 2) aux_sym_2090) (hxs T' hT'))
      (mul_mem (ofNat_mem V 3) (pow_mem (hxs T' hT') 2))
  have hint' : IsIntegral (Algebra.adjoin F {l⁻¹}) (l⁻¹ ^ 2 * γ) := by
    refine aux_lem_19363 fun V hF h_step_4580 => ?_
    have h_step_50135 := (V.valuation_le_one_iff _).2 h_step_4580
    have aux_sym_8200 : V.valuation l * V.valuation l⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ h_step_17229, map_one]
    have hxs : ∀ T' ∈ auxDef_8330 l C0, aux_sym_10735 (T' + aux_sym_390 l h_step_17229) * l⁻¹ ∈ V := by
      intro T' hT'
      have h := le_of_alg_hom_lem_84 V hF h_step_17229 aux_sym_2961 _ (2 * N) hN2 (h_step_14244 T' hT').2 (h_step_14244 T' hT').1
      refine (V.valuation_le_one_iff _).1 ?_
      rw [map_mul]
      calc V.valuation (aux_sym_10735 (T' + aux_sym_390 l h_step_17229)) * V.valuation l⁻¹
          ≤ max 1 (V.valuation l) * V.valuation l⁻¹ := by gcongr
        _ ≤ 1 := by
          rcases le_total 1 (V.valuation l) with h' | h'
          · rw [max_eq_right h', aux_sym_8200]
          · rw [max_eq_left h', one_mul]; exact h_step_50135
    have aux_sym_2090 : aux_decl_67 l * l⁻¹ ∈ V := by
      have : aux_decl_67 l * l⁻¹ = -(l⁻¹ + 1) := by rw [aux_decl_67]; field_simp
      rw [this]; exact neg_mem (add_mem h_step_4580 (one_mem V))
    have h_step_27840 := aux_lem_17197 l C0
    have e2 : l⁻¹ ^ 2 * γ = (aux_sym_61 l C0 : E) * l⁻¹ + ∑ᶠ T' ∈ auxDef_8330 l C0,
        (2 * (aux_decl_67 l * l⁻¹) * (aux_sym_10735 (T' + aux_sym_390 l h_step_17229) * l⁻¹) + 3 * (aux_sym_10735 (T' + aux_sym_390 l h_step_17229) * l⁻¹) ^ 2) := by
      rw [h_step_25849, mul_add, mul_finsum_mem]
      congr 1
      · field_simp
      · refine finsum_mem_congr rfl fun T' _ => ?_
        field_simp
    rw [e2]
    refine add_mem (mul_mem (by simpa using hF (ord l C0 : F)) h_step_4580) ?_
    refine finsum_mem_induction (· ∈ V) (zero_mem V) (fun _ _ => add_mem) fun T' hT' => ?_
    exact add_mem (mul_mem (mul_mem (ofNat_mem V 2) aux_sym_2090) (hxs T' hT'))
      (mul_mem (ofNat_mem V 3) (pow_mem (hxs T' hT') 2))
  have hα := aux_sym_2097 hl hw hwl h_step_53748 γ h_step_29846 hint hint' (aux_sym_61 l C0) h_step_53425
  have aux_sym_2099 : (minpoly F⟮l⟯ γ).natDegree ≤ Module.finrank F⟮l⟯ aux_sym_1963 := by
    have := minpoly.natDegree_le (A := F⟮l⟯) (B := aux_sym_1963) ⟨γ, h_step_1670⟩
    rwa [IntermediateField.minpoly_eq] at this
  have h_step_28213 := finrank_le_of_intermediate_field_lem hw hwl h_step_53748 aux_sym_1963 e he0 aux_sym_1515 π h_step_27302 aux_sym_5293 hπ
  set δ := Module.finrank F⟮l⟯ aux_sym_1963
  have hα' : aux_sym_61 l C0 ≤ 2 * δ := hα.trans (by omega)
  have h1 : N * e ≤ 16 * δ ^ 3 * e := by
    calc N * e = aux_sym_61 l C * e := by rw [h_step_27376]
      _ ≤ 4 * wl * Nat.card C0 ^ 2 :=   hNe
      _ ≤ 4 * (e * δ) * (2 * δ) ^ 2     := by
        gcongr
        exact hα'
      _ = 16 * δ ^ 3 * e := by ring
  have h2 : N ≤ 16 * δ ^ 3 := Nat.le_of_mul_le_mul_right h1 he0
  calc N ≤ 16 * δ ^ 3 := h2
    _ ≤ 16 * (M ^ 3) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hδ 3)
    _ = 16 * M ^ 9 := by ring

end Main

end

end aux_sym_8266.L.AuxNs5636
