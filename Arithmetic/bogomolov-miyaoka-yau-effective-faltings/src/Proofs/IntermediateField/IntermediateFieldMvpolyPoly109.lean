import Proofs.IntermediateField.IntermediateFieldValuationMvpolyMem7
import Proofs.IntermediateField.IntermediateFieldNumberFieldAlgHom5

noncomputable section

namespace aux_sym_5167.AuxNs4562

open aux_sym_5167.V.aux_sym_956

namespace AuxNs3747

open MvPolynomial

variable {F L K : Type} [Field F] [Field L] [Field K] [Algebra L K] [Algebra F L] [Algebra F K]
  [IsScalarTower F L K]

def aux_sym_60 (X : AuxNs400 L K) (F : Type) [Field F] [Algebra F K] : IntermediateField F K :=
  IntermediateField.adjoin F (Set.range X.x)

def aux_decl_200 (X : AuxNs400 L K) : AuxNs400 F (aux_sym_60 X F) where
  M := X.M
  x i := ⟨X.x i, IntermediateField.subset_adjoin F _ ⟨i, rfl⟩⟩
  x_zero := Subtype.ext X.x_zero
  x_ne b h := X.x_ne b (congrArg Subtype.val h)
  intermediate_field_fld_3 := by
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl

theorem aux_iff_lem_302 (X : AuxNs400 L K) (a : K) : a ∈ aux_decl_842 X F ↔ a ∈ aux_sym_60 X F := by
  rw [aux_decl_842, aux_sym_60, ← IntermediateField.mem_toSubfield, IntermediateField.adjoin_toSubfield,
    IsScalarTower.algebraMap_eq F L K]
  rfl

theorem aeval_eq_lem_38 {ι : Type} (E : IntermediateField F K) (z : ι → E) (P : MvPolynomial ι F) :
    ((aeval z P : E) : K) = aeval (fun i => (z i : K)) (map (algebraMap F L) P) := by
  rw [aeval_map_algebraMap]
  show (E.val.comp (aeval z)) P = _
  rw [MvPolynomial.comp_aeval]; rfl

theorem alg_hom_aeval_eq_of_mvpoly_lem_2 {ι : Type} (y : ι → F) (P : MvPolynomial ι F) :
    algebraMap F L (aeval y P) = aeval (algebraMap F L ∘ y) (map (algebraMap F L) P) := by
  rw [aeval_map_algebraMap]
  show ((Algebra.ofId F L).comp (aeval y)) P = _
  rw [MvPolynomial.comp_aeval]; rfl

def aux_sym_378 {ι : Type} (φ : L →ₗ[F] F) : MvPolynomial ι L →+ MvPolynomial ι F where
  toFun P := AddMonoidAlgebra.map φ.toAddMonoidHom P
  map_zero' := by ext m; exact map_zero φ
  map_add' P Q := by ext m; exact map_add φ _ _

theorem coeff_eq_of_mvpoly_linear_map_lem {ι : Type} (φ : L →ₗ[F] F) (P : MvPolynomial ι L) (d : ι →₀ ℕ) :
    (aux_sym_378 φ P).coeff d = φ (P.coeff d) := rfl

theorem eq_of_linear_map_lem_70 {ι : Type} (φ : L →ₗ[F] F) (d : ι →₀ ℕ) (c : L) :
    aux_sym_378 φ (monomial d c) = monomial d (φ c) := by
  classical
  ext m
  rw [coeff_eq_of_mvpoly_linear_map_lem, coeff_monomial, coeff_monomial]
  split_ifs <;> simp

theorem alg_hom_eq_of_mvpoly_linear_map_lem_5 {ι : Type} (φ : L →ₗ[F] F) (P : MvPolynomial ι L) (h : MvPolynomial ι F) :
    aux_sym_378 φ (P * map (algebraMap F L) h) = aux_sym_378 φ P * h := by
  induction P using MvPolynomial.induction_on' with
  | monomial d c =>
    induction h using MvPolynomial.induction_on' with
    | monomial e c' =>
      rw [map_monomial, monomial_mul_monomial, eq_of_linear_map_lem_70, eq_of_linear_map_lem_70, monomial_mul_monomial,
        mul_comm c,
        ← Algebra.smul_def, φ.map_smul, smul_eq_mul, mul_comm]
    | add p q hp hq => rw [map_add, mul_add, map_add, hp, hq, mul_add]
  | add p q hp hq => rw [add_mul, map_add, hp, hq, map_add, add_mul]

theorem aeval_eq_lem_11 {ι : Type} (φ : L →ₗ[F] F) (P : MvPolynomial ι L) (y : ι → F) :
    aeval y (aux_sym_378 φ P) = φ (aeval (algebraMap F L ∘ y) P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [eq_of_linear_map_lem_70, aeval_monomial, aeval_monomial]
    have h : (d.prod fun i k => (algebraMap F L ∘ y) i ^ k) =
        algebraMap F L (d.prod fun i k => y i ^ k) := by
      rw [map_finsuppProd]; simp
    rw [h]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    rw [mul_comm c, ← Algebra.smul_def, φ.map_smul, smul_eq_mul, mul_comm]
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]

theorem aux_lem_8277 {ι : Type} (φ : L →ₗ[F] F) {P : MvPolynomial ι L} {e : ℕ}
    (h : P.IsHomogeneous e) : (aux_sym_378 φ P).IsHomogeneous e :=
  fun {d} hd => h fun h0 => hd (by rw [coeff_eq_of_mvpoly_linear_map_lem, h0, map_zero])

theorem linear_map_ne_zero_lem {v : L} (aux_sym_6589 : v ≠ 0) : ∃ φ : L →ₗ[F] F, φ v ≠ 0 := by
  by_contra h
  push Not at h
  exact aux_sym_6589 ((Module.forall_dual_apply_eq_zero_iff F v).1 h)

theorem aux_le_lem_3732 (X : AuxNs400 L K) {n n' : ℕ} (hn : HasTrdeg2 L K n) (hn' : HasTrdeg2 F (aux_sym_60 X F) n') :
    n ≤ n' := by
  obtain ⟨s, hs⟩ := hn
  obtain ⟨s', hs'⟩ := hn'
  have : Algebra.IsAlgebraic (Algebra.adjoin L (Set.range X.x)) K := by
    constructor
    intro z
    have hz : z ∈ IntermediateField.adjoin L (Set.range X.x) := X.intermediate_field_fld_3 ▸ trivial
    obtain ⟨r, hr, t, ht, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hz
    by_cases h0 : t = 0
    · rw [h0, div_zero]
      exact isAlgebraic_zero
    · refine ⟨Polynomial.C ⟨t, ht⟩ * Polynomial.X - Polynomial.C ⟨r, hr⟩, fun h => h0 ?_, ?_⟩
      · have h1 := congrArg (Polynomial.coeff · 1) h
        simp at h1
        exact congrArg Subtype.val h1
      · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
        change t * (r / t) - r = 0
        rw [mul_div_cancel₀ _ h0, sub_self]
  obtain ⟨t, aux_sym_1270, ht⟩ := exists_isTranscendenceBasis_subset (R := L) (Set.range X.x)
  have h1 : Cardinal.mk t = n := by
    rw [ht.cardinalMk_eq_trdeg, ← hs.cardinalMk_eq_trdeg, Cardinal.mk_fin]
  have hind : AlgebraicIndependent F
      (fun u : t => (⟨u, IntermediateField.subset_adjoin F _ (aux_sym_1270 u.2)⟩ : aux_sym_60 X F)) := by
    apply AlgebraicIndependent.of_comp (aux_sym_60 X F).val
    exact ht.1.restrictScalars (algebraMap F L).injective
  have h2 := hind.cardinalMk_le_trdeg
  rw [← hs'.cardinalMk_eq_trdeg, Cardinal.mk_fin, h1] at h2
  exact_mod_cast h2

theorem of_alg_hom_lem_108 (X : AuxNs400 L K) (y : Fin (X.M + 1) → F)
    (hy : auxDef_6025 X (algebraMap F L ∘ y)) : auxDef_6025 (aux_decl_200 X (F := F)) y := by
  refine ⟨fun h => hy.1 ?_, fun G e hG h0 => ?_⟩
  · funext i
    change algebraMap F L (y i) = 0
    rw [show y i = 0 from congrFun h i, map_zero]
  · apply (algebraMap F L).injective
    rw [map_zero]
    refine (alg_hom_aeval_eq_of_mvpoly_lem_2 (L := L) (ι := Fin (X.M + 1)) y G).trans ?_
    apply hy.2 _ e (hG.map _)
    have h1 := congrArg Subtype.val h0
    rw [aeval_eq_lem_38 (L := L)] at h1
    exact h1

theorem alg_hom_eq_of_mvpoly_linear_map_lem {ι : Type} (φ : L →ₗ[F] F) (P : MvPolynomial ι L) (k : ι) (c : F) :
    aux_sym_378 φ (P * (X k - C (algebraMap F L c))) = aux_sym_378 φ P * (X k - C c) := by
  rw [show (X k - C (algebraMap F L c) : MvPolynomial ι L) = map (algebraMap F L) (X k - C c) by
    simp, alg_hom_eq_of_mvpoly_linear_map_lem_5]

theorem of_mvpoly_linear_map_lem (X : AuxNs400 L K) (y : Fin (X.M + 1) → F) {n n' : ℕ} (hle : n ≤ n')
    (hD : ∀ b (φ : L →ₗ[F] F) (G : MvPolynomial (Fin (X.M + 1)) L)
      (G' : MvPolynomial (Fin (X.M + 1)) F), (∀ d, G'.coeff d = φ (G.coeff d)) →
        aeval (fun a => X.x a / X.x b) G = 0 →
          aeval (fun a => X.x a / X.x b) (map (algebraMap F L) G') = 0)
    (hs : auxDef_169 X n (algebraMap F L ∘ y)) : auxDef_169 (aux_decl_200 X (F := F)) n' y := by
  obtain ⟨b, σ, hb, h⟩ := hs
  refine ⟨b, fun j => if hj : (j : ℕ) < n then σ ⟨j, hj⟩ else b, fun h0 => hb ?_,
    fun (i : Fin (X.M + 1)) => ?_⟩
  · change algebraMap F L (y b) = 0
    rw [h0, map_zero]
  obtain ⟨s, r, hs0, hrel⟩ := h i
  simp only [Function.comp_apply, ← map_div₀] at hs0 hrel
  have h_step_52723 : aeval (algebraMap F L ∘ fun a => y a / y b) s ≠ 0 := by
    exact hs0
  obtain ⟨φ, hφ⟩ := linear_map_ne_zero_lem (F := F) h_step_52723
  refine ⟨aux_sym_378 φ s, fun j => if hj : (j : ℕ) < n then aux_sym_378 φ (r ⟨j, hj⟩) else 0, ?_, ?_⟩
  · exact (aeval_eq_lem_11 (ι := Fin (X.M + 1)) φ s (fun a => y a / y b)).trans_ne hφ
  · have key := hD b φ _ _ (fun d => coeff_eq_of_mvpoly_linear_map_lem φ _ d) hrel
    have hP : aux_sym_378 φ (s * (MvPolynomial.X i - C (algebraMap F L (y i / y b))) -
        ∑ x, r x * (MvPolynomial.X (σ x) - C (algebraMap F L (y (σ x) / y b)))) =
        aux_sym_378 φ s * (MvPolynomial.X i - C (y i / y b)) - ∑ j : Fin n',
          (if hj : (j : ℕ) < n then aux_sym_378 φ (r ⟨j, hj⟩) else 0) *
            (MvPolynomial.X (if hj : (j : ℕ) < n then σ ⟨j, hj⟩ else b) -
              C (y (if hj : (j : ℕ) < n then σ ⟨j, hj⟩ else b) / y b)) := by
      rw [map_sub, map_sum, alg_hom_eq_of_mvpoly_linear_map_lem]
      simp only [alg_hom_eq_of_mvpoly_linear_map_lem]
      congr 1
      refine Fintype.sum_of_injective (Fin.castLE hle) (Fin.castLE_injective hle) _ _ ?_ ?_
      · intro j hj
        have hj' : ¬ (j : ℕ) < n := fun h' => hj ⟨⟨j, h'⟩, Fin.ext rfl⟩
        simp [hj']
      · intro j
        simp
    rw [hP] at key
    apply Subtype.val_injective
    rw [aeval_eq_lem_38 (L := L), ZeroMemClass.coe_zero]
    exact key

theorem mvpoly_alg_hom_ne_zero_of_linear_map_lem (X : AuxNs400 L K) (y : Fin (X.M + 1) → F)
    (hy : auxDef_6025 X (algebraMap F L ∘ y))
    (hD : ∀ (φ : L →ₗ[F] F) (G : MvPolynomial (Fin (X.M + 1)) L)
      (G' : MvPolynomial (Fin (X.M + 1)) F), (∀ d, G'.coeff d = φ (G.coeff d)) →
        aeval X.x G = 0 → aeval X.x (map (algebraMap F L) G') = 0)
    (G H : MvPolynomial (Fin (X.M + 1)) L) (e : ℕ) (hG : G.IsHomogeneous e) (hH : H.IsHomogeneous e)
    (h_step_26561 : aeval (algebraMap F L ∘ y) H ≠ 0) (hmem : aeval X.x G / aeval X.x H ∈ aux_sym_60 X F) :
    ∃ G' H' : MvPolynomial (Fin (X.M + 1)) F, G'.IsHomogeneous e ∧ H'.IsHomogeneous e ∧
      aeval y H' ≠ 0 ∧
      aeval X.x G / aeval X.x H =
        aeval X.x (map (algebraMap F L) G') / aeval X.x (map (algebraMap F L) H') ∧
      aeval (algebraMap F L ∘ y) G / aeval (algebraMap F L ∘ y) H =
        algebraMap F L (aeval y G' / aeval y H') := by
  have h_step_39941 : aeval X.x H ≠ 0 := fun h => h_step_26561 (hy.2 H e hH h)
  set a := aeval X.x G / aeval X.x H with ha
  obtain ⟨g, h, hh, hgh⟩ : ∃ g h : MvPolynomial (Fin (X.M + 1)) F,
      aeval X.x (map (algebraMap F L) h) ≠ 0 ∧
        a * aeval X.x (map (algebraMap F L) h) = aeval X.x (map (algebraMap F L) g) := by
    obtain ⟨r, hr, t, ht, aux_sym_1417⟩ := IntermediateField.mem_adjoin_iff_div.1 hmem
    rw [Algebra.adjoin_range_eq_range_aeval] at hr ht
    obtain ⟨g, rfl⟩ := hr
    obtain ⟨h, rfl⟩ := ht
    by_cases h0 : aeval X.x h = 0
    · refine ⟨0, 1, by simp, ?_⟩
      rw [aux_sym_1417]
      simp [h0]
    · refine ⟨g, h, by rwa [aeval_map_algebraMap], ?_⟩
      rw [aeval_map_algebraMap, aeval_map_algebraMap, aux_sym_1417]
      exact div_mul_cancel₀ _ h0
  obtain ⟨φ, hφ⟩ := linear_map_ne_zero_lem (F := F) h_step_26561
  have h_step_33819 : aeval y (aux_sym_378 φ H) = φ (aeval (algebraMap F L ∘ y) H) := aeval_eq_lem_11 φ H y
  have h_step_51636 : aeval (algebraMap F L ∘ y) (map (algebraMap F L) (aux_sym_378 φ H)) ≠ 0 := by
    rw [← alg_hom_aeval_eq_of_mvpoly_lem_2, h_step_33819]
    exact fun h0 => hφ ((algebraMap F L).injective (by rw [h0, map_zero]))
  have h_step_53845 : aeval X.x (map (algebraMap F L) (aux_sym_378 φ H)) ≠ 0 :=
    fun h0 => h_step_51636 (hy.2 _ e ((aux_lem_8277 φ hH).map _) h0)
  have hrel : aeval X.x (G * map (algebraMap F L) h - H * map (algebraMap F L) g) = 0 := by
    rw [map_sub, map_mul, map_mul, ← hgh, ha]
    have hGH : aeval X.x G / aeval X.x H * aeval X.x H = aeval X.x G := div_mul_cancel₀ _ h_step_39941
    linear_combination (-(aeval X.x (map (algebraMap F L) h))) * hGH
  have h_step_49645 := hD φ _ (aux_sym_378 φ (G * map (algebraMap F L) h - H * map (algebraMap F L) g))
    (fun d => coeff_eq_of_mvpoly_linear_map_lem φ _ d) hrel
  simp only [map_sub, map_mul, alg_hom_eq_of_mvpoly_linear_map_lem_5] at h_step_49645
  have h_step_31754 : a = aeval X.x (map (algebraMap F L) (aux_sym_378 φ G)) /
      aeval X.x (map (algebraMap F L) (aux_sym_378 φ H)) := by
    rw [eq_div_iff h_step_53845]
    apply mul_right_cancel₀ hh
    linear_combination (aeval X.x (map (algebraMap F L) (aux_sym_378 φ H))) * hgh - h_step_49645
  refine ⟨aux_sym_378 φ G, aux_sym_378 φ H, aux_lem_8277 φ hG, aux_lem_8277 φ hH, h_step_33819 ▸ hφ, h_step_31754, ?_⟩
  have h_step_48548 : aeval X.x G = a * aeval X.x H := by rw [ha, div_mul_cancel₀ _ h_step_39941]
  have h_step_10711 : aeval X.x (map (algebraMap F L) (aux_sym_378 φ G)) =
      a * aeval X.x (map (algebraMap F L) (aux_sym_378 φ H)) := by rw [h_step_31754, div_mul_cancel₀ _ h_step_53845]
  have aux_sym_6589 := hy.2 (G * map (algebraMap F L) (aux_sym_378 φ H) - H * map (algebraMap F L) (aux_sym_378 φ G)) (e + e)
    ((hG.mul ((aux_lem_8277 φ hH).map _)).sub (hH.mul ((aux_lem_8277 φ hG).map _))) (by
      rw [map_sub, map_mul, map_mul, h_step_48548, h_step_10711]
      ring)
  rw [map_sub, map_mul, map_mul] at aux_sym_6589
  rw [map_div₀, alg_hom_aeval_eq_of_mvpoly_lem_2, alg_hom_aeval_eq_of_mvpoly_lem_2, div_eq_div_iff h_step_26561 h_step_51636]
  linear_combination aux_sym_6589

end AuxNs3747

theorem AuxNs3747 : auxDef_9413 := by
  intro trdeg simple aux_sym_5973 definition L K _ _ _ _ X hX
  classical
  choose A hA using definition L K
  refine ⟨A _ X.x ∪ Finset.univ.biUnion (fun b => A _ (fun i => X.x i / X.x b)), ?_⟩
  intro F _ _ hF y hy
  let _ : Algebra F K := ((algebraMap L K).comp (algebraMap F L)).toAlgebra
  have : IsScalarTower F L K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : CharZero F := RingHom.charZero (algebraMap F L)
  obtain ⟨n, hn⟩ := trdeg L K ⟨X⟩
  obtain ⟨n', hn'⟩ := trdeg F (AuxNs3747.aux_sym_60 X F) ⟨AuxNs3747.aux_decl_200 X⟩
  have hle := AuxNs3747.aux_le_lem_3732 X hn hn'
  have hs := AuxNs3747.of_mvpoly_linear_map_lem X y hle
    (fun b => hA _ (fun i => X.x i / X.x b) F (fun a ha => hF a
      (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨b, Finset.mem_univ _, ha⟩))))
    (simple L K X n _ hn hX hy)
  obtain ⟨A', φ', aux_sym_1515, aux_sym_4296⟩ := aux_sym_5973 F (AuxNs3747.aux_sym_60 X F)
    (AuxNs3747.aux_decl_200 X) n' y hn' (AuxNs3747.of_alg_hom_lem_108 X y hy) hs
  let f : AuxNs3747.aux_sym_60 X F →+* K := algebraMap (AuxNs3747.aux_sym_60 X F) K
  let e := A'.equivMapOfInjective f f.injective
  have key : ∀ (a' : AuxNs3747.aux_sym_60 X F) (h : a' ∈ A') (c : K) (hc : c = f a')
      (h2 : c ∈ A'.map f), (φ'.comp e.symm.toRingHom) ⟨c, h2⟩ = φ' ⟨a', h⟩ := by
    intro a' h c hc h2
    subst hc
    have h3 : e.symm ⟨f a', h2⟩ = ⟨a', h⟩ := by
      rw [RingEquiv.symm_apply_eq]
      exact Subtype.ext rfl
    change φ' (e.symm ⟨f a', h2⟩) = _
    rw [h3]
  refine ⟨A'.map f, φ'.comp e.symm.toRingHom, ?_, ?_⟩
  · intro a ha
    rw [AuxNs3747.aux_iff_lem_302] at ha
    rcases aux_sym_1515 ⟨a, ha⟩ with h | ⟨h, h0⟩
    · exact Or.inl (Subring.mem_map.2 ⟨_, h, rfl⟩)
    · have hinv : a⁻¹ = f (⟨a, ha⟩⁻¹) := by
        rw [map_inv₀]
        rfl
      refine Or.inr ⟨hinv ▸ Subring.mem_map.2 ⟨_, h, rfl⟩, ?_⟩
      rw [key _ h _ hinv]
      exact h0
  · intro G H e' hG hH h_step_26561 hmem
    rw [AuxNs3747.aux_iff_lem_302] at hmem
    obtain ⟨G', H', hG', h_step_47210, h_step_33819, hx, hyv⟩ := AuxNs3747.mvpoly_alg_hom_ne_zero_of_linear_map_lem X y hy
      (hA _ X.x F (fun a ha => hF a (Finset.mem_union_left _ ha))) G H e' hG hH h_step_26561 hmem
    obtain ⟨h, aux_sym_6589⟩ := aux_sym_4296 G' H' e' hG' h_step_47210 h_step_33819
    have hf : MvPolynomial.aeval X.x G / MvPolynomial.aeval X.x H =
        f (MvPolynomial.aeval (AuxNs3747.aux_decl_200 X).x G' /
          MvPolynomial.aeval (AuxNs3747.aux_decl_200 X).x H') := by
      have hcoe : ∀ P : MvPolynomial (Fin (X.M + 1)) F,
          f (MvPolynomial.aeval (AuxNs3747.aux_decl_200 X).x P) =
            MvPolynomial.aeval X.x (MvPolynomial.map (algebraMap F L) P) :=
        fun P => AuxNs3747.aeval_eq_lem_38 (L := L) _ _ P
      rw [map_div₀, hcoe, hcoe, hx]
    refine ⟨hf ▸ Subring.mem_map.2 ⟨_, h, rfl⟩, ?_⟩
    rw [key _ h _ hf, aux_sym_6589]
    exact hyv.symm

end aux_sym_5167.AuxNs4562
