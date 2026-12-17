import Proofs.Scheme.IntegralSchemeIntermediateField

noncomputable section

namespace aux_sym_5167.AuxNs6225.aux_sym_3661

open Module AuxNs6291 IntermediateField NumberField AuxNs5946 AuxNs9 Polynomial
open AuxNs2369 (integralRingHomComplexDef schemeAlgHomDef AuxNs3650 numberFieldMvpolyCoeffDef)
open scoped Classical

namespace AuxNs5407

section Laws

variable {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F]

omit [AuxNs699 k F] in
theorem aux_sym_210 (P : aux_sym_9762 k F) : P.aux_sym_61 0 = 0 := by
  have h : P.localRingDef_6 0 = 0 := by
    unfold aux_sym_9762.localRingDef_6
    apply Nat.sSup_of_not_bddAbove
    rintro ⟨B, hB⟩
    have : B + 1 ∈ {n : ℕ | ∃ h : (0 : F) ∈ P.R,
        (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} :=
      ⟨P.R.zero_mem, Ideal.zero_mem _⟩
    have := hB this
    omega
  simp [aux_sym_9762.aux_sym_61, P.R.zero_mem, h]

omit [AuxNs699 k F] in
theorem aux_lem_27824 {P : aux_sym_9762 k F} {m n : ℤ} {a : F} (h : P.aux_decl_218 n a) (hmn : m ≤ n) : P.aux_decl_218 m a :=
  h.imp_right fun h => hmn.trans h

theorem aux_sym_7075 (L : AuxNs2638) {P : aux_sym_9762 k F} {n : ℤ} {a : F} (h : P.aux_decl_218 n a) : P.aux_decl_218 n (-a) := by
  by_cases ha : a = 0
  · left; simp [ha]
  rcases h with h | h
  · exact absurd h ha
  right
  have e : -a = algebraMap k F (-1) * a := by simp
  rw [e, L.aux_sym_7194 k F P _ _ (by simp) ha, L.fld_124 k F P (-1) (by norm_num)]
  simpa using h

theorem aux_sym_3675 (L : AuxNs2638) {P : aux_sym_9762 k F} {n : ℤ} {a b : F} (ha : P.aux_decl_218 n a) (hb : P.aux_decl_218 n b) :
    P.aux_decl_218 n (a - b) := by
  rw [sub_eq_add_neg]; exact L.aux_sym_3120 k F P n a (-b) ha (aux_sym_7075 L hb)

theorem aux_sym_1816 (L : AuxNs2638) (P : aux_sym_9762 k F) (c : k) : P.aux_decl_218 0 (algebraMap k F c) := by
  by_cases hc : c = 0
  · left; simp [hc]
  · right; rw [L.fld_124 k F P c hc]

theorem aux_lem_611 (L : AuxNs2638) {P : aux_sym_9762 k F} {a : F} {c : k}
    (h : P.aux_decl_218 1 (a - algebraMap k F c)) : P.val a = c := by
  have h0 : P.aux_decl_218 0 a := by
    have := L.aux_sym_3120 k F P 0 _ _ (aux_lem_27824 h (by norm_num)) (aux_sym_1816 L P c)
    simpa using this
  have h2 := aux_sym_3675 L h (L.aux_sym_7926 k F P a h0)
  by_contra aux_sym_8036
  have hd : P.val a - c ≠ 0 := sub_ne_zero.mpr aux_sym_8036
  have e : (a - algebraMap k F c) - (a - algebraMap k F (P.val a)) =
      algebraMap k F (P.val a - c) := by
    rw [map_sub]; ring
  rw [e] at h2
  rcases h2 with h2 | h2
  · exact hd ((algebraMap k F).injective (by simpa using h2))
  · rw [L.fld_124 k F P _ hd] at h2; norm_num at h2

theorem aux_eq_lem_15486 (L : AuxNs2638) (P : aux_sym_9762 k F) {a : F} (ha : a ≠ 0) : P.aux_sym_61 a⁻¹ = -P.aux_sym_61 a := by
  have h := L.aux_sym_7194 k F P a a⁻¹ ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha] at h
  have h1 : P.aux_sym_61 (1 : F) = 0 := by simpa using L.fld_124 k F P 1 one_ne_zero
  omega

theorem aux_ne_zero_lem_352 (L : AuxNs2638) (Φ : Frame k F) {t : F} (ht : ∀ c : k, t ≠ algebraMap k F c) :
    Φ.D t ≠ 0 := by
  obtain ⟨D', hD'⟩ := L.aux_sym_4124 k F t ht
  intro h0
  have e := L.fld_949 k F D' Φ.D t hD'
  rw [h0, zero_smul] at e
  have h := Φ.hD
  rw [e] at h
  simp at h

theorem alg_hom_ne_lem_7 (L : AuxNs2638) {P : aux_sym_9762 k F} {t : F} (ht : P.aux_sym_61 t = 1) :
    ∀ c : k, t ≠ algebraMap k F c := by
  rintro c rfl
  by_cases hc : c = 0
  · subst hc; simp [aux_sym_210] at ht
  · rw [L.fld_124 k F P c hc] at ht; norm_num at ht

theorem aux_eq_zero_lem_1135 (L : AuxNs2638) (P : aux_sym_9762 k F) {t : F} (ht : P.aux_sym_61 t = 1) {i : ℤ} (hi : 1 ≤ i) :
    P.aux_decl_4 t i 1 = 0 := by
  have h := (L.fld_1145 k F P t 1 0 0 (i + 1) (fun j => if j = 0 then 1 else 0) ht (Or.inl rfl)
    (by omega) ?_).2 i (by simp [Finset.mem_Ico]; omega)
  · simpa [show i ≠ 0 by omega] using h
  · simp [apply_ite (algebraMap k F), ite_mul, Finset.sum_ite_eq']
    omega

end Laws


section Key

variable {k F : Type} [Field k] [Field F] [Algebra k F] [AuxNs699 k F]

theorem aux_sym_110 (L : AuxNs2638) (Φ : Frame k F) (P : aux_sym_9762 k F) (c : k) {e : ℤ} (he : 2 ≤ e)
    (hw : P.aux_sym_61 (Φ.x - algebraMap k F c) = e) : Φ.K P ≠ 0 := by
  have : CharZero k := (inferInstance : AuxNs699 k F).fld_2218
  set w := Φ.x - algebraMap k F c with h_step_21501
  have h_step_10580 : Φ.D w = 1 := by simp [h_step_21501, Φ.hD]
  have hw0 : w ≠ 0 := by intro h; rw [h] at h_step_10580; simp at h_step_10580
  obtain ⟨t, ht⟩ := L.fld_1474 k F P
  rw [L.fld_1197 k F Φ P t ht, neg_ne_zero]
  intro h_step_21322
  have h_step_17201 := aux_ne_zero_lem_352 L Φ (alg_hom_ne_lem_7 L ht)
  have c1 := (L.fld_1823 k F P t (Φ.D t) ht h_step_17201).2
  rw [h_step_21322] at c1
  have c2 := (L.fld_1823 k F P t w ht hw0).2
  rw [hw] at c2
  have hE := (L.fld_264 k F P t (Φ.D.restrictScalars ℤ) 0 ht (by intro c; simp)).2 w (e - 1)
  simp only [Derivation.restrictScalars_apply] at hE
  rw [h_step_10580, h_step_21322, hw, aux_eq_zero_lem_1135 L P ht (by omega), show e - 1 + 1 - e = 0 by ring, Finset.Icc_self,
    Finset.sum_singleton, show e - 1 - 0 + 1 = e by ring] at hE
  have aux_sym_7719 : ((e : ℤ) : k) ≠ 0 := by exact_mod_cast (show e ≠ 0 by omega)
  simp only [Derivation.zero_apply, zero_add] at hE
  exact mul_ne_zero (mul_ne_zero c1 aux_sym_7719) c2 hE.symm

end Key

theorem aux_lem_117 (T : Finset aux_sym_7787) : ∃ m : ℤ, (m : aux_sym_7787) ∉ T := by
  have hinf : (Set.range (fun m : ℤ => (m : aux_sym_7787))).Infinite :=
    Set.infinite_range_of_injective Int.cast_injective
  obtain ⟨a, ⟨m, rfl⟩, ha⟩ := hinf.exists_notMem_finset T
  exact ⟨m, ha⟩

theorem aux_lem_437 (β : aux_sym_7787) : β ∈ ((minpoly ℚ β).aroots aux_sym_7787).toFinset := by
  have hi : IsIntegral ℚ β := (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) β).isIntegral
  rw [Multiset.mem_toFinset, Polynomial.mem_aroots]
  exact ⟨(minpoly.monic hi).ne_zero, minpoly.aeval ℚ β⟩

theorem aux_ne_zero_lem_1139 {β a : aux_sym_7787} (hβ : β ≠ 0) (ha : a ∈ ((minpoly ℚ β).aroots aux_sym_7787).toFinset) :
    a ≠ 0 := by
  have hi : IsIntegral ℚ β := (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) β).isIntegral
  rw [Multiset.mem_toFinset, Polynomial.mem_aroots] at ha
  rintro rfl
  have h0 := minpoly.coeff_zero_ne_zero hi hβ
  apply h0
  have := Polynomial.coeff_zero_eq_aeval_zero' (A := aux_sym_7787) (minpoly ℚ β)
  rw [ha.2] at this
  exact (algebraMap ℚ aux_sym_7787).injective (by simpa using this)

theorem aux_lem_12710 {β a : aux_sym_7787} (F : Type) [Field F] [Algebra F aux_sym_7787] (γ : aux_sym_7787 ≃ₐ[F] aux_sym_7787)
    (ha : a ∈ ((minpoly ℚ β).aroots aux_sym_7787).toFinset) :
    γ a ∈ ((minpoly ℚ β).aroots aux_sym_7787).toFinset := by
  rw [Multiset.mem_toFinset, Polynomial.mem_aroots] at ha ⊢
  refine ⟨ha.1, ?_⟩
  have := Polynomial.aeval_algHom_apply (γ.toRingEquiv.toRingHom.toRatAlgHom) a (minpoly ℚ β)
  rw [ha.2, map_zero] at this
  simpa using this

end AuxNs5407

theorem AuxNs5407 : auxDef_7429 := by
  intro L _ F K _ _ _ _ _ _ n C
  obtain ⟨z, aux_sym_1439, hzρ⟩ : ∃ z : K, (∀ c : aux_sym_7787, z ≠ algebraMap aux_sym_7787 K c) ∧ ∀ γ, C.ρ γ z = z := by
    by_contra hcon
    have aux_sym_3246 : ∀ i, C.z i ∈ (⊥ : IntermediateField aux_sym_7787 K) := by
      intro i
      by_contra hi
      exact hcon ⟨C.z i, fun c hc => hi (hc ▸ IntermediateField.algebraMap_mem _ c),
        fun γ => C.fix γ i⟩
    have htop : (⊤ : IntermediateField aux_sym_7787 K) ≤ ⊥ := by
      rw [← C.aux_sym_3472.1]
      exact IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact aux_sym_3246 i)
    obtain ⟨x, hx, _⟩ := (inferInstance : AuxNs699 aux_sym_7787 K).aux_sym_1031
    have hm : x ∈ (⊥ : IntermediateField aux_sym_7787 K) := htop IntermediateField.mem_top
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp hm
    rw [← hc] at hx
    exact hx (isAlgebraic_algebraMap c)
  obtain ⟨aux_sym_1531, hD0⟩ := L.aux_sym_4124 aux_sym_7787 K z aux_sym_1439
  let h_step_13866 : Frame aux_sym_7787 K := ⟨z, aux_sym_1531, hD0⟩
  obtain ⟨lam, aux_sym_6910⟩ := AuxNs5407.aux_lem_117 (h_step_13866.K.support.image fun P => P.val z)
  obtain ⟨w, h_step_21501⟩ : ∃ w : K, w = z - algebraMap aux_sym_7787 K (lam : aux_sym_7787) := ⟨_, rfl⟩
  have hw0 : w ≠ 0 := fun h => aux_sym_1439 lam (sub_eq_zero.mp (h_step_21501 ▸ h))
  have h_step_52772 : ∀ P : aux_sym_9762 aux_sym_7787 K, P.aux_decl_218 (-1) w⁻¹ := by
    intro P
    right
    rw [AuxNs5407.aux_eq_lem_15486 L P hw0]
    by_contra h
    have h2 : 2 ≤ P.aux_sym_61 w := by omega
    have hK := AuxNs5407.aux_sym_110 L h_step_13866 P (lam : aux_sym_7787) h2 (by rw [h_step_21501])
    apply aux_sym_6910
    refine Finset.mem_image.mpr
      ⟨P, Finsupp.mem_support_iff.mpr hK, AuxNs5407.aux_lem_611 L (Or.inr ?_)⟩
    rw [← h_step_21501]; omega
  have h_step_16478 : ∀ c : aux_sym_7787, w⁻¹ ≠ algebraMap aux_sym_7787 K c := by
    intro c hc
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact hw0 (inv_eq_zero.mp (by simpa using hc))
    apply aux_sym_1439 (c⁻¹ + lam)
    have e : w = algebraMap aux_sym_7787 K c⁻¹ := by rw [map_inv₀, ← hc, inv_inv]
    rw [map_add, ← e, h_step_21501]; ring
  obtain ⟨D1, hD1⟩ := L.aux_sym_4124 aux_sym_7787 K w⁻¹ h_step_16478
  let h_step_13061 : Frame aux_sym_7787 K := ⟨w⁻¹, D1, hD1⟩
  let T := h_step_13061.K.support.image fun P => P.val w⁻¹
  obtain ⟨mu, h_step_53620⟩ := AuxNs5407.aux_lem_117 (T.image Neg.neg)
  let x : K := algebraMap aux_sym_7787 K (mu : aux_sym_7787) + w⁻¹
  have h_step_14152 : D1 x = 1 := by simp [x, hD1]
  let X : Frame aux_sym_7787 K := ⟨x, D1, h_step_14152⟩
  let B := T.image fun t => (mu : aux_sym_7787) + t
  let S : Finset aux_sym_7787 := B.biUnion (fun β => ((minpoly ℚ β).aroots aux_sym_7787).toFinset) ∪ {1, 2}
  have hS0 : ∀ a ∈ S, a ≠ 0 := by
    intro a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · obtain ⟨β, hβ, h_step_36335⟩ := Finset.mem_biUnion.mp ha
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hβ
      refine AuxNs5407.aux_ne_zero_lem_1139 ?_ h_step_36335
      intro h0
      exact h_step_53620 (Finset.mem_image.mpr ⟨t, ht, by linear_combination -h0⟩)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with rfl | rfl <;> norm_num
  have h_step_29938 : ∀ γ : aux_sym_7787 ≃ₐ[F] aux_sym_7787, ∀ a ∈ S, γ a ∈ S := by
    intro γ a ha
    rcases Finset.mem_union.mp ha with ha | ha
    · obtain ⟨β, hβ, h_step_36335⟩ := Finset.mem_biUnion.mp ha
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨β, hβ, AuxNs5407.aux_lem_12710 F γ h_step_36335⟩)
    · apply Finset.mem_union_right
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
      rcases ha with rfl | rfl
      · left; exact map_one γ
      · right; exact map_ofNat γ 2
  have hS2 : 2 ≤ S.card := by
    have e : ({1, 2} : Finset aux_sym_7787).card = 2 := Finset.card_pair (by norm_num)
    rw [← e]; exact Finset.card_le_card Finset.subset_union_right
  let b : Fin S.card → aux_sym_7787 := fun i => (S.equivFin.symm i : aux_sym_7787)
  have h_step_49576 : Function.Injective b := Subtype.val_injective.comp S.equivFin.symm.injective
  have h_step_23559 : ∀ i, b i ∈ S := fun i => (S.equivFin.symm i).2
  have h_step_43592 : ∀ a ∈ S, ∃ i, b i = a := fun a ha => ⟨S.equivFin ⟨a, ha⟩, by simp [b]⟩
  refine ⟨X, S.card, aux_sym_377 X + S.card, b,
    ⟨⟨h_step_49576, hS2, ?_, ?_⟩, ⟨h_step_49576, fun i => hS0 _ (h_step_23559 i), ?_⟩, ?_, le_refl _⟩⟩
  · intro y hy h_step_15471
    refine h_step_43592 _ ?_
    have h1 : y.aux_decl_218 0 w⁻¹ := by
      have := AuxNs5407.aux_sym_3675 L hy (AuxNs5407.aux_sym_1816 L y (mu : aux_sym_7787))
      simpa [X, x] using this
    have aux_sym_6589 : y.val X.x = (mu : aux_sym_7787) + y.val w⁻¹ := by
      apply AuxNs5407.aux_lem_611 L
      have := L.aux_sym_7926 aux_sym_7787 K y w⁻¹ h1
      convert this using 1
      simp only [X, x, map_add]; ring
    have hyT : y.val w⁻¹ ∈ T := Finset.mem_image.mpr ⟨y, Finsupp.mem_support_iff.mpr h_step_15471, rfl⟩
    rw [aux_sym_6589]
    exact Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨_, Finset.mem_image.mpr ⟨_, hyT, rfl⟩, AuxNs5407.aux_lem_437 _⟩)
  · intro y
    exact L.aux_sym_3120 aux_sym_7787 K y (-1) _ _
      (AuxNs5407.aux_lem_27824 (AuxNs5407.aux_sym_1816 L y _) (by norm_num)) (h_step_52772 y)
  · intro γ i
    obtain ⟨j, hj⟩ := h_step_43592 _ (h_step_29938 γ _ (h_step_23559 i))
    exact ⟨j, hj.symm⟩
  · intro γ _
    show C.ρ γ x = x
    simp [x, h_step_21501, map_add, map_sub, map_inv₀, hzρ]

end aux_sym_5167.AuxNs6225.aux_sym_3661
