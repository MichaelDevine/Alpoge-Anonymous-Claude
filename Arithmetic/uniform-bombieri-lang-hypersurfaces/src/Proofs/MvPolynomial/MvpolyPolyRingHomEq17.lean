import Proofs.NumberField.NumberFieldMvpolyPoly28

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace AuxNs604
namespace M
open Polynomial AuxNs604.AuxStruct23
open scoped Classical

variable {K : Type} [Field K] {de : ℕ}

def mono (de k : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 k + Finsupp.single 1 (de - k)

@[simp] theorem aux_eq_lem_3262 (de k : ℕ) : mono de k 0 = k := by simp [mono]
@[simp] theorem aux_eq_lem_1788 (de k : ℕ) : mono de k 1 = de - k := by simp [mono]

theorem aux_decl_253 {F : MvPolynomial (Fin 2) K} (hF : F.IsHomogeneous de) :
    F = ∑ k : Fin (de + 1), MvPolynomial.monomial (mono de k) (F.coeff (mono de k)) := by
  ext m
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hm : m 0 + m 1 = de
  · have hk : m 0 < de + 1 := by omega
    rw [Finset.sum_eq_single ⟨m 0, hk⟩]
    · have : mono de (m 0) = m := by
        ext i; fin_cases i <;> simp <;> omega
      simp [this]
    · intro b _ hb
      rw [if_neg]
      intro h
      exact hb (Fin.ext (by simpa using congrArg (fun d => d 0) h))
    · simp
  · rw [hF.coeff_eq_zero]
    · symm
      apply Finset.sum_eq_zero
      intro b _
      rw [if_neg]
      intro h
      apply hm
      subst h
      have := b.isLt
      simp
      omega
    · rw [Finsupp.degree_eq_sum]; simpa [Fin.sum_univ_two] using hm

theorem eval₂_eq {L : Type*} [CommSemiring L] (φ : K →+* L) (v : Fin 2 → L)
    {F : MvPolynomial (Fin 2) K} (hF : F.IsHomogeneous de) :
    MvPolynomial.eval₂ φ v F =
      ∑ k : Fin (de + 1), φ (F.coeff (mono de k)) * (v 0 ^ (k : ℕ) * v 1 ^ (de - k)) := by
  conv_lhs => rw [aux_decl_253 hF]
  rw [MvPolynomial.eval₂_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [MvPolynomial.eval₂_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  simp [Fin.prod_univ_two]

theorem eval_lem_2 (v : Fin 2 → K) {F : MvPolynomial (Fin 2) K} (hF : F.IsHomogeneous de) :
    MvPolynomial.eval v F =
      ∑ k : Fin (de + 1), F.coeff (mono de k) * (v 0 ^ (k : ℕ) * v 1 ^ (de - k)) :=
  eval₂_eq (RingHom.id K) v hF

theorem eval₂_smul {L : Type*} [CommSemiring L] (φ : K →+* L) (c : L) (w : Fin 2 → L)
    {F : MvPolynomial (Fin 2) K} (hF : F.IsHomogeneous de) :
    MvPolynomial.eval₂ φ (c • w) F = c ^ de * MvPolynomial.eval₂ φ w F := by
  rw [eval₂_eq φ _ hF, eval₂_eq φ _ hF, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : (k : ℕ) + (de - k) = de := Nat.add_sub_cancel' (Nat.le_of_lt_succ k.isLt)
  have hc : c ^ de = c ^ (k : ℕ) * c ^ (de - k) := by rw [← pow_add, hk]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, hc]
  ring

theorem mvpoly_coeff_eq_of_ring_hom_lem_2 {L : Type*} [CommSemiring L] (φ : K →+* L)
    {F : MvPolynomial (Fin 2) K} (hF : F.IsHomogeneous de) :
    MvPolynomial.eval₂ φ ![1, 0] F = φ (F.coeff (mono de de)) := by
  rw [eval₂_eq φ _ hF, Finset.sum_eq_single (Fin.last de)]
  · simp
  · intro b _ hb
    have hb' : de - (b : ℕ) ≠ 0 := by
      have := b.isLt
      have : (b : ℕ) ≠ de := fun h => hb (Fin.ext (by simpa using h))
      omega
    simp [zero_pow hb']
  · simp

theorem poly_coeff_eq_of_mvpoly_lem_16 {F : MvPolynomial (Fin 2) K} (hF : F.IsHomogeneous de) :
    aux_sym_3151 F = ∑ k : Fin (de + 1), Polynomial.C (F.coeff (mono de k)) * Polynomial.X ^ (k : ℕ) := by
  rw [aux_sym_3151, MvPolynomial.aeval_def, eval₂_eq _ _ hF]
  simp [Polynomial.algebraMap_eq]

theorem coeff_eq_of_mvpoly_lem_66 {F : MvPolynomial (Fin 2) K} (hF : F.IsHomogeneous de) (k : Fin (de + 1)) :
    (aux_sym_3151 F).coeff k = F.coeff (mono de k) := by
  rw [poly_coeff_eq_of_mvpoly_lem_16 hF, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hb
    rw [if_neg]
    exact fun h => hb (Fin.ext h.symm)
  · simp

theorem coeff_eq_of_mvpoly_lem_20 {F : MvPolynomial (Fin 2) K} (hF : F.IsHomogeneous de) :
    (aux_sym_3151 F).coeff de = F.coeff (mono de de) := by
  simpa using coeff_eq_of_mvpoly_lem_66 hF (Fin.last de)

theorem poly_le_of_mvpoly_lem_7 {F : MvPolynomial (Fin 2) K} (hF : F.IsHomogeneous de) :
    (aux_sym_3151 F).natDegree ≤ de := by
  rw [poly_coeff_eq_of_mvpoly_lem_16 hF]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro k _
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ k.isLt)

theorem mvpoly_eval_eq_of_ring_hom_lem_3 {L : Type*} [CommSemiring L] (φ : K →+* L) (t : L)
    {F : MvPolynomial (Fin 2) K} (hF : F.IsHomogeneous de) :
    (aux_sym_3151 F).eval₂ φ t = MvPolynomial.eval₂ φ ![t, 1] F := by
  rw [poly_coeff_eq_of_mvpoly_lem_16 hF, eval₂_eq φ _ hF, Polynomial.eval₂_finsetSum]
  simp

theorem mvpoly_eval_eq_lem_10 (t : K) {F : MvPolynomial (Fin 2) K} (hF : F.IsHomogeneous de) :
    (aux_sym_3151 F).eval t = MvPolynomial.eval ![t, 1] F := by
  rw [← Polynomial.eval₂_id, mvpoly_eval_eq_of_ring_hom_lem_3 (RingHom.id K) t hF]
  rfl

theorem aux_ne_zero_lem_202 (t : K) : (![t, 1] : Fin 2 → K) ≠ 0 := by
  intro h
  have := congrFun h 1
  simp at this

theorem aux_lem_20854 (f : AuxNs2124 K de) : IsCoprime (aux_sym_3151 f.F) (aux_sym_3151 f.G) := by
  refine (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed K (AlgebraicClosure K)
    (aux_sym_3151 f.F) (aux_sym_3151 f.G)).2 fun a => ?_
  rw [Polynomial.aeval_def, Polynomial.aeval_def, mvpoly_eval_eq_of_ring_hom_lem_3 _ _ f.fld_1286, mvpoly_eval_eq_of_ring_hom_lem_3 _ _ f.fld_449,
    ← MvPolynomial.aeval_def, ← MvPolynomial.aeval_def]
  exact f.aux_sym_5360 _ (aux_ne_zero_lem_202 a)

theorem aux_sym_129 (f : AuxNs2124 K de) :
    f.F.coeff (mono de de) ≠ 0 ∨ f.G.coeff (mono de de) ≠ 0 := by
  have h := f.aux_sym_5360 ![1, 0] (by intro h; have := congrFun h 0; simp at this)
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, mvpoly_coeff_eq_of_ring_hom_lem_2 _ f.fld_1286,
    mvpoly_coeff_eq_of_ring_hom_lem_2 _ f.fld_449] at h
  rcases h with h | h
  · exact Or.inl fun h0 => h (by rw [h0, map_zero])
  · exact Or.inr fun h0 => h (by rw [h0, map_zero])

theorem aux_sym_693 (f : AuxNs2124 K de) {E : Type*} [Field E] (φ : K →+* E) (v : Fin 2 → E)
    (aux_sym_6589 : v ≠ 0) : MvPolynomial.eval₂ φ v f.F ≠ 0 ∨ MvPolynomial.eval₂ φ v f.G ≠ 0 := by
  by_contra hc
  simp only [not_or, ne_eq, not_not] at hc
  obtain ⟨h1, h2⟩ := hc
  by_cases hv1 : v 1 = 0
  · have aux_sym_10642 : v 0 ≠ 0 := by
      intro h0; apply aux_sym_6589; funext i; fin_cases i <;> simp [h0, hv1]
    have h_step_51869 : v = v 0 • ![1, 0] := by
      funext i; fin_cases i <;> simp [hv1]
    rw [h_step_51869, eval₂_smul φ _ _ f.fld_1286, mvpoly_coeff_eq_of_ring_hom_lem_2 φ f.fld_1286] at h1
    rw [h_step_51869, eval₂_smul φ _ _ f.fld_449, mvpoly_coeff_eq_of_ring_hom_lem_2 φ f.fld_449] at h2
    have hp : v 0 ^ de ≠ 0 := pow_ne_zero _ aux_sym_10642
    rcases aux_sym_129 f with h | h
    · exact h (φ.injective (by simpa [hp] using h1))
    · exact h (φ.injective (by simpa [hp] using h2))
  · have h_step_51869 : v = v 1 • ![v 0 / v 1, 1] := by
      funext i
      fin_cases i
      · simp
        field_simp
      · simp
    rw [h_step_51869, eval₂_smul φ _ _ f.fld_1286, ← mvpoly_eval_eq_of_ring_hom_lem_3 φ _ f.fld_1286] at h1
    rw [h_step_51869, eval₂_smul φ _ _ f.fld_449, ← mvpoly_eval_eq_of_ring_hom_lem_3 φ _ f.fld_449] at h2
    have hp : v 1 ^ de ≠ 0 := pow_ne_zero _ hv1
    have e1 : (aux_sym_3151 f.F).eval₂ φ (v 0 / v 1) = 0 := by simpa [hp] using h1
    have e2 : (aux_sym_3151 f.G).eval₂ φ (v 0 / v 1) = 0 := by simpa [hp] using h2
    obtain ⟨a, b, hab⟩ := aux_lem_20854 f
    have := congrArg (Polynomial.eval₂ φ (v 0 / v 1)) hab
    simp [Polynomial.eval₂_add, Polynomial.eval₂_mul, e1, e2] at this

theorem aux_sym_9294 (f : AuxNs2124 K de) (v : Fin 2 → K) (i : Fin 2) :
    f.aux_sym_47 v i = ∑ k : Fin (de + 1),
      coeffDef_3 de ![f.F, f.G] (i, k) * (v 0 ^ (k : ℕ) * v 1 ^ (de - k)) := by
  have h0 := eval_lem_2 v f.fld_1286
  have h1 := eval_lem_2 v f.fld_449
  fin_cases i
  · simpa [AuxNs2124.aux_sym_47, coeffDef_3, mono] using h0
  · simpa [AuxNs2124.aux_sym_47, coeffDef_3, mono] using h1

theorem aux_sym_324 (f : AuxNs2124 K de) (x : K) :
    f.aux_sym_47 ![x, 1] = ![(aux_sym_3151 f.F).eval x, (aux_sym_3151 f.G).eval x] := by
  funext i
  fin_cases i <;> simp [AuxNs2124.aux_sym_47, mvpoly_eval_eq_lem_10 x f.fld_1286, mvpoly_eval_eq_lem_10 x f.fld_449]

theorem aux_eq_lem_12521 (f : AuxNs2124 K de) (c : K) (v : Fin 2 → K) :
    f.aux_sym_47 (c • v) = c ^ de • f.aux_sym_47 v := by
  have hs : ∀ P : MvPolynomial (Fin 2) K, P.IsHomogeneous de →
      MvPolynomial.eval (c • v) P = c ^ de * MvPolynomial.eval v P :=
    fun P hP => eval₂_smul (RingHom.id K) c v hP
  funext i
  fin_cases i <;> simp [AuxNs2124.aux_sym_47, hs _ f.fld_1286, hs _ f.fld_449]

theorem aux_ne_zero_lem_153 (f : AuxNs2124 K de) (v : Fin 2 → K) (aux_sym_6589 : v ≠ 0) : f.aux_sym_47 v ≠ 0 := by
  intro h
  rcases aux_sym_693 f (RingHom.id K) v aux_sym_6589 with h' | h'
  · exact h' (by simpa [AuxNs2124.aux_sym_47] using congrFun h 0)
  · exact h' (by simpa [AuxNs2124.aux_sym_47] using congrFun h 1)

theorem aux_lem_26207 : AuxStruct23.aux_sym_67 := by
  intro K _ de f
  refine ⟨poly_le_of_mvpoly_lem_7 f.fld_1286, poly_le_of_mvpoly_lem_7 f.fld_449, aux_lem_20854 f, ?_, ?_, aux_sym_9294 f,
    aux_sym_324 f, aux_ne_zero_lem_153 f, aux_eq_lem_12521 f⟩
  · rw [coeff_eq_of_mvpoly_lem_20 f.fld_1286, coeff_eq_of_mvpoly_lem_20 f.fld_449]
    exact aux_sym_129 f
  · intro k
    exact ⟨(coeff_eq_of_mvpoly_lem_66 f.fld_1286 k).symm, (coeff_eq_of_mvpoly_lem_66 f.fld_449 k).symm⟩


theorem coeff_eq_lem_166 (f : AuxNs2124 K de) :
    f.aux_sym_47 ![1, 0] = ![f.F.coeff (mono de de), f.G.coeff (mono de de)] := by
  have h0 : MvPolynomial.eval ![1, 0] f.F = _ := mvpoly_coeff_eq_of_ring_hom_lem_2 (RingHom.id K) f.fld_1286
  have h1 : MvPolynomial.eval ![1, 0] f.G = _ := mvpoly_coeff_eq_of_ring_hom_lem_2 (RingHom.id K) f.fld_449
  funext i
  fin_cases i <;> simp [AuxNs2124.aux_sym_47, h0, h1]

theorem eq_zero_of_option_lem_9 (w : Fin 2 → K) (y : Option K) (h : auxDef_3596 w = y) :
    aux_sym_8458 y 1 * w 0 - aux_sym_8458 y 0 * w 1 = 0 := by
  subst h
  unfold auxDef_3596
  split_ifs with h1
  · simp [aux_sym_8458, h1]
  · simp [aux_sym_8458, h1]

theorem ne_zero_of_option_lem_4 (y : Option K) : aux_sym_8458 y 0 ≠ 0 ∨ aux_sym_8458 y 1 ≠ 0 := by
  cases y with
  | none => left; simp [aux_sym_8458]
  | some b => right; simp [aux_sym_8458]

theorem aux_le_lem_100 (P Q : K[X]) (hde : 1 ≤ de) (h_step_28935 : P.natDegree ≤ de) (h_step_17269 : Q.natDegree ≤ de)
    (hcop : IsCoprime P Q) (htop : P.coeff de ≠ 0 ∨ Q.coeff de ≠ 0) (aux_sym_3129 aux_sym_2778 : K)
    (hy : aux_sym_3129 ≠ 0 ∨ aux_sym_2778 ≠ 0) (T : Finset (Option K))
    (hsome : ∀ a : K, some a ∈ T → aux_sym_2778 * P.eval a - aux_sym_3129 * Q.eval a = 0)
    (hnone : none ∈ T → aux_sym_2778 * P.coeff de - aux_sym_3129 * Q.coeff de = 0) : T.card ≤ de := by
  let R : K[X] := Polynomial.C aux_sym_2778 * P - Polynomial.C aux_sym_3129 * Q
  have h_step_29834 : R.natDegree ≤ de :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le ((Polynomial.natDegree_C_mul_le _ _).trans h_step_28935)
      ((Polynomial.natDegree_C_mul_le _ _).trans h_step_17269))
  have h_step_12408 : R ≠ 0 := by
    intro h0
    have e : Polynomial.C aux_sym_2778 * P = Polynomial.C aux_sym_3129 * Q := sub_eq_zero.mp h0
    obtain ⟨a, b, hab⟩ := hcop
    have hc : P.natDegree = 0 ∧ Q.natDegree = 0 := by
      by_cases hy1 : aux_sym_2778 = 0
      · have hy0 : aux_sym_3129 ≠ 0 := hy.resolve_right (not_not.mpr hy1)
        have h_step_17208 : Q = 0 := by
          rw [hy1, map_zero, zero_mul] at e
          exact (mul_eq_zero.mp e.symm).resolve_left (Polynomial.C_ne_zero.mpr hy0)
        rw [h_step_17208, mul_zero, add_zero] at hab
        exact ⟨Polynomial.natDegree_eq_zero_of_isUnit (IsUnit.of_mul_eq_one_right a hab),
          by simp [h_step_17208]⟩
      · have hPc : P = Polynomial.C (aux_sym_2778⁻¹ * aux_sym_3129) * Q := by
          rw [map_mul, mul_assoc, ← e, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hy1, map_one, one_mul]
        have h1 : (a * Polynomial.C (aux_sym_2778⁻¹ * aux_sym_3129) + b) * Q = 1 := by rw [← hab, hPc]; ring
        have hQ : Q.natDegree = 0 :=
          Polynomial.natDegree_eq_zero_of_isUnit (IsUnit.of_mul_eq_one_right _ h1)
        refine ⟨?_, hQ⟩
        rw [hPc]
        exact Nat.le_zero.mp ((Polynomial.natDegree_C_mul_le _ _).trans hQ.le)
    obtain ⟨hc1, aux_sym_514⟩ := hc
    have hP0 : P.coeff de = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have h_step_17208 : Q.coeff de = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rcases htop with h | h <;> contradiction
  have hsub : ∀ x ∈ T, x = none ∨ ∃ a ∈ R.roots.toFinset, some a = x := by
    intro x hx
    cases x with
    | none => exact Or.inl rfl
    | some a =>
      right
      refine ⟨a, ?_, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots h_step_12408, Polynomial.IsRoot.def]
      simpa [R] using hsome a hx
  by_cases hn : none ∈ T
  · have hlt : R.natDegree < de := by
      refine lt_of_le_of_ne h_step_29834 fun heq => h_step_12408 ?_
      rw [← Polynomial.leadingCoeff_eq_zero, Polynomial.leadingCoeff, heq]
      simpa [R] using hnone hn
    have hT : T ⊆ insert none (R.roots.toFinset.image some) := by
      intro x hx
      rcases hsub x hx with h | ⟨a, ha, rfl⟩
      · simp [h]
      · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ha)
    calc T.card ≤ (insert none (R.roots.toFinset.image some)).card := Finset.card_le_card hT
      _ ≤ (R.roots.toFinset.image some).card + 1 := Finset.card_insert_le _ _
      _ ≤ R.roots.toFinset.card + 1 := by gcongr; exact Finset.card_image_le
      _ ≤ R.roots.card + 1 := by gcongr; exact Multiset.toFinset_card_le _
      _ ≤ R.natDegree + 1 := by gcongr; exact Polynomial.card_roots' _
      _ ≤ de := by omega
  · have hT : T ⊆ R.roots.toFinset.image some := by
      intro x hx
      rcases hsub x hx with h | ⟨a, ha, rfl⟩
      · subst h; exact absurd hx hn
      · exact Finset.mem_image_of_mem _ ha
    calc T.card ≤ (R.roots.toFinset.image some).card := Finset.card_le_card hT
      _ ≤ R.roots.toFinset.card := Finset.card_image_le
      _ ≤ R.roots.card := Multiset.toFinset_card_le _
      _ ≤ R.natDegree := Polynomial.card_roots' _
      _ ≤ de := h_step_29834

theorem aux_lem_2714 : AuxStruct23.finsetCardOptionDef := by
  intro K _ de f y T hde hT
  refine aux_le_lem_100 (aux_sym_3151 f.F) (aux_sym_3151 f.G) hde (poly_le_of_mvpoly_lem_7 f.fld_1286) (poly_le_of_mvpoly_lem_7 f.fld_449)
    (aux_lem_20854 f) ?_ (aux_sym_8458 y 0) (aux_sym_8458 y 1) (ne_zero_of_option_lem_4 y) T ?_ ?_
  · rw [coeff_eq_of_mvpoly_lem_20 f.fld_1286, coeff_eq_of_mvpoly_lem_20 f.fld_449]
    exact aux_sym_129 f
  · intro a ha
    have h0 : aux_sym_4418 f (some a) = y := hT (some a) ha
    have hp : aux_sym_8458 (some a) = ![a, 1] := rfl
    rw [aux_sym_4418, hp, aux_sym_324] at h0
    have h := eq_zero_of_option_lem_9 _ y h0
    simpa using h
  · intro hn
    have h0 : aux_sym_4418 f none = y := hT none hn
    have hp : aux_sym_8458 (none : Option K) = ![1, 0] := rfl
    rw [aux_sym_4418, hp, coeff_eq_lem_166] at h0
    have h := eq_zero_of_option_lem_9 _ y h0
    simpa [coeff_eq_of_mvpoly_lem_20 f.fld_1286, coeff_eq_of_mvpoly_lem_20 f.fld_449] using h

def comp {a b e : ℕ} (f : AuxNs2124 K a) (g : AuxNs2124 K b) (h : e = b * a) : AuxNs2124 K e where
  F := MvPolynomial.bind₁ ![g.F, g.G] f.F
  G := MvPolynomial.bind₁ ![g.F, g.G] f.G
  fld_1286 := by
    rw [h]
    exact f.fld_1286.aeval _ fun i => by fin_cases i <;> simp [g.fld_1286, g.fld_449]
  fld_449 := by
    rw [h]
    exact f.fld_449.aeval _ fun i => by fin_cases i <;> simp [g.fld_1286, g.fld_449]
  aux_sym_5360 v aux_sym_6589 := by
    have hw : (fun i => MvPolynomial.aeval v (![g.F, g.G] i)) =
        ![MvPolynomial.aeval v g.F, MvPolynomial.aeval v g.G] := by
      funext i; fin_cases i <;> rfl
    rw [MvPolynomial.aeval_bind₁, MvPolynomial.aeval_bind₁, hw]
    apply f.aux_sym_5360
    intro h0
    rcases g.aux_sym_5360 v aux_sym_6589 with h1 | h1
    · exact h1 (by simpa using congrFun h0 0)
    · exact h1 (by simpa using congrFun h0 1)

theorem aux_eq_lem_6352 {a b e : ℕ} (f : AuxNs2124 K a) (g : AuxNs2124 K b) (h : e = b * a)
    (v : Fin 2 → K) : (comp f g h).aux_sym_47 v = f.aux_sym_47 (g.aux_sym_47 v) := by
  have hw : (fun i => MvPolynomial.eval₂Hom (RingHom.id K) v (![g.F, g.G] i)) = g.aux_sym_47 v := by
    funext i; fin_cases i <;> rfl
  have key : ∀ P : MvPolynomial (Fin 2) K,
      MvPolynomial.eval v (MvPolynomial.bind₁ ![g.F, g.G] P) = MvPolynomial.eval (g.aux_sym_47 v) P := by
    intro P
    change MvPolynomial.eval₂Hom (RingHom.id K) v (MvPolynomial.bind₁ ![g.F, g.G] P) =
      MvPolynomial.eval₂Hom (RingHom.id K) (g.aux_sym_47 v) P
    rw [MvPolynomial.eval₂Hom_bind₁, hw]
  funext i
  fin_cases i
  · exact key f.F
  · exact key f.G

def mvpolyDef_124 (e : ℕ) (h : e = 1) : AuxNs2124 K e where
  F := MvPolynomial.X 0
  G := MvPolynomial.X 1
  fld_1286 := by rw [h]; exact MvPolynomial.isHomogeneous_X K 0
  fld_449 := by rw [h]; exact MvPolynomial.isHomogeneous_X K 1
  aux_sym_5360 v aux_sym_6589 := by
    by_contra hc
    simp only [not_or, ne_eq, not_not, MvPolynomial.aeval_X] at hc
    apply aux_sym_6589
    funext i
    fin_cases i
    · simpa using hc.1
    · simpa using hc.2

theorem aux_eq_lem_3471 (e : ℕ) (h : e = 1) (v : Fin 2 → K) : (mvpolyDef_124 (K := K) e h).aux_sym_47 v = v := by
  funext i
  fin_cases i <;> simp [AuxNs2124.aux_sym_47, mvpolyDef_124]

noncomputable def aux_decl_214 (f : AuxNs2124 K de) : (n : ℕ) → AuxNs2124 K (de ^ n)
  | 0 => mvpolyDef_124 _ (pow_zero de)
  | n + 1 => comp f (aux_decl_214 f n) (pow_succ de n)

theorem aux_eq_lem_807 (f : AuxNs2124 K de) (n : ℕ) (v : Fin 2 → K) : (aux_decl_214 f n).aux_sym_47 v = f.aux_sym_47^[n] v := by
  induction n with
  | zero => rw [aux_decl_214]; exact aux_eq_lem_3471 _ _ v
  | succ n ih => rw [aux_decl_214, aux_eq_lem_6352, ih, Function.iterate_succ_apply']

theorem aux_lem_29524 : AuxStruct23.AuxNs693 := fun _ _ _ n f => ⟨aux_decl_214 f n, aux_eq_lem_807 f n⟩

theorem aux_lem_2173 : AuxStruct23.numberFieldRingHomDef_10 := by
  intro K L _ _ _ _ s de f
  refine ⟨⟨MvPolynomial.C 1 * f.F.map s, MvPolynomial.C 1 * f.G.map s, ?_, ?_, ?_⟩, 1, one_ne_zero,
    rfl, rfl⟩
  · simpa using f.fld_1286.map s
  · simpa using f.fld_449.map s
  · intro v aux_sym_6589
    simp only [map_one, one_mul, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    exact aux_sym_693 f _ v aux_sym_6589

end M
end AuxNs604
