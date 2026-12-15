import Proofs.AbelianHeights.AbelianHeightsNs16DefsAbelianHeightsExists

set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace MatrixLinearNs184
namespace M
open Polynomial MatrixLinearNs184.AbelianHeightsNs16
open scoped Classical

variable {K : Type} [Field K] {de : ℕ}

def mono (de k : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 k + Finsupp.single 1 (de - k)

@[simp] theorem tensor_liouville_eq_zero_lem_16 (de k : ℕ) : mono de k 0 = k := by simp [mono]
@[simp] theorem mvpoly_poly_coeff_eq_lem_24 (de k : ℕ) : mono de k 1 = de - k := by simp [mono]

theorem mvpoly_poly_coeff_prop_lem {F : MvPolynomial (Fin 2) K} (hF : F.IsHomogeneous de) :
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
  conv_lhs => rw [mvpoly_poly_coeff_prop_lem hF]
  rw [MvPolynomial.eval₂_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [MvPolynomial.eval₂_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero _)]
  simp [Fin.prod_univ_two]

theorem abelian_heights_eq_lem_30 (v : Fin 2 → K) {F : MvPolynomial (Fin 2) K} (hF : F.IsHomogeneous de) :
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

theorem mvpoly_poly_coeff_eq_lem_110 {L : Type*} [CommSemiring L] (φ : K →+* L)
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

theorem poly_coeff_prop_of_mvpoly_lem_6 {F : MvPolynomial (Fin 2) K} (hF : F.IsHomogeneous de) :
    mvpolyPolyIdealDef_66 F = ∑ k : Fin (de + 1), Polynomial.C (F.coeff (mono de k)) * Polynomial.X ^ (k : ℕ) := by
  rw [mvpolyPolyIdealDef_66, MvPolynomial.aeval_def, eval₂_eq _ _ hF]
  simp [Polynomial.algebraMap_eq]

theorem coeff_eq_of_mvpoly_poly_lem_330 {F : MvPolynomial (Fin 2) K} (hF : F.IsHomogeneous de) (k : Fin (de + 1)) :
    (mvpolyPolyIdealDef_66 F).coeff k = F.coeff (mono de k) := by
  rw [poly_coeff_prop_of_mvpoly_lem_6 hF, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single k]
  · simp
  · intro b _ hb
    rw [if_neg]
    exact fun h => hb (Fin.ext h.symm)
  · simp

theorem coeff_eq_of_mvpoly_poly_lem_100 {F : MvPolynomial (Fin 2) K} (hF : F.IsHomogeneous de) :
    (mvpolyPolyIdealDef_66 F).coeff de = F.coeff (mono de de) := by
  simpa using coeff_eq_of_mvpoly_poly_lem_330 hF (Fin.last de)

theorem nat_deg_le_of_mvpoly_poly_lem_14 {F : MvPolynomial (Fin 2) K} (hF : F.IsHomogeneous de) :
    (mvpolyPolyIdealDef_66 F).natDegree ≤ de := by
  rw [poly_coeff_prop_of_mvpoly_lem_6 hF]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro k _
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (Nat.le_of_lt_succ k.isLt)

theorem mvpoly_poly_eq_lem_394 {L : Type*} [CommSemiring L] (φ : K →+* L) (t : L)
    {F : MvPolynomial (Fin 2) K} (hF : F.IsHomogeneous de) :
    (mvpolyPolyIdealDef_66 F).eval₂ φ t = MvPolynomial.eval₂ φ ![t, 1] F := by
  rw [poly_coeff_prop_of_mvpoly_lem_6 hF, eval₂_eq φ _ hF, Polynomial.eval₂_finsetSum]
  simp

theorem mvpoly_poly_eq_lem_422 (t : K) {F : MvPolynomial (Fin 2) K} (hF : F.IsHomogeneous de) :
    (mvpolyPolyIdealDef_66 F).eval t = MvPolynomial.eval ![t, 1] F := by
  rw [← Polynomial.eval₂_id, mvpoly_poly_eq_lem_394 (RingHom.id K) t hF]
  rfl

theorem combinatorics_graph_ne_zero_lem_88 (t : K) : (![t, 1] : Fin 2 → K) ≠ 0 := by
  intro h
  have := congrFun h 1
  simp at this

theorem mvpoly_poly_coprime_ne_zero_lem (f : AbelianHeightsNs180 K de) : IsCoprime (mvpolyPolyIdealDef_66 f.F) (mvpolyPolyIdealDef_66 f.G) := by
  refine (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed K (AlgebraicClosure K)
    (mvpolyPolyIdealDef_66 f.F) (mvpolyPolyIdealDef_66 f.G)).2 fun a => ?_
  rw [Polynomial.aeval_def, Polynomial.aeval_def, mvpoly_poly_eq_lem_394 _ _ f.val_fld_2882, mvpoly_poly_eq_lem_394 _ _ f.val_fld_970,
    ← MvPolynomial.aeval_def, ← MvPolynomial.aeval_def]
  exact f.matrix_linear_eq_zero_lem_812 _ (combinatorics_graph_ne_zero_lem_88 a)

theorem coeff_ne_zero_lem (f : AbelianHeightsNs180 K de) :
    f.F.coeff (mono de de) ≠ 0 ∨ f.G.coeff (mono de de) ≠ 0 := by
  have h := f.matrix_linear_eq_zero_lem_812 ![1, 0] (by intro h; have := congrFun h 0; simp at this)
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, mvpoly_poly_coeff_eq_lem_110 _ f.val_fld_2882,
    mvpoly_poly_coeff_eq_lem_110 _ f.val_fld_970] at h
  rcases h with h | h
  · exact Or.inl fun h0 => h (by rw [h0, map_zero])
  · exact Or.inr fun h0 => h (by rw [h0, map_zero])

theorem mvpoly_poly_ne_zero_lem_14 (f : AbelianHeightsNs180 K de) {E : Type*} [Field E] (φ : K →+* E) (v : Fin 2 → E)
    (core_arithmetic_eq_lem_15176 : v ≠ 0) : MvPolynomial.eval₂ φ v f.F ≠ 0 ∨ MvPolynomial.eval₂ φ v f.G ≠ 0 := by
  by_contra hc
  simp only [not_or, ne_eq, not_not] at hc
  obtain ⟨h1, h2⟩ := hc
  by_cases hv1 : v 1 = 0
  · have abs_sum_le_lem_246 : v 0 ≠ 0 := by
      intro h0; apply core_arithmetic_eq_lem_15176; funext i; fin_cases i <;> simp [h0, hv1]
    have h_eq_hyp_9068 : v = v 0 • ![1, 0] := by
      funext i; fin_cases i <;> simp [hv1]
    rw [h_eq_hyp_9068, eval₂_smul φ _ _ f.val_fld_2882, mvpoly_poly_coeff_eq_lem_110 φ f.val_fld_2882] at h1
    rw [h_eq_hyp_9068, eval₂_smul φ _ _ f.val_fld_970, mvpoly_poly_coeff_eq_lem_110 φ f.val_fld_970] at h2
    have hp : v 0 ^ de ≠ 0 := pow_ne_zero _ abs_sum_le_lem_246
    rcases coeff_ne_zero_lem f with h | h
    · exact h (φ.injective (by simpa [hp] using h1))
    · exact h (φ.injective (by simpa [hp] using h2))
  · have h_eq_hyp_9068 : v = v 1 • ![v 0 / v 1, 1] := by
      funext i
      fin_cases i
      · simp
        field_simp
      · simp
    rw [h_eq_hyp_9068, eval₂_smul φ _ _ f.val_fld_2882, ← mvpoly_poly_eq_lem_394 φ _ f.val_fld_2882] at h1
    rw [h_eq_hyp_9068, eval₂_smul φ _ _ f.val_fld_970, ← mvpoly_poly_eq_lem_394 φ _ f.val_fld_970] at h2
    have hp : v 1 ^ de ≠ 0 := pow_ne_zero _ hv1
    have e1 : (mvpolyPolyIdealDef_66 f.F).eval₂ φ (v 0 / v 1) = 0 := by simpa [hp] using h1
    have e2 : (mvpolyPolyIdealDef_66 f.G).eval₂ φ (v 0 / v 1) = 0 := by simpa [hp] using h2
    obtain ⟨a, b, hab⟩ := mvpoly_poly_coprime_ne_zero_lem f
    have := congrArg (Polynomial.eval₂ φ (v 0 / v 1)) hab
    simp [Polynomial.eval₂_add, Polynomial.eval₂_mul, e1, e2] at this

theorem matrix_sum_iff_lem_12 (f : AbelianHeightsNs180 K de) (v : Fin 2 → K) (i : Fin 2) :
    f.arithmeticAction v i = ∑ k : Fin (de + 1),
      mvpolyPolyDef_92 de ![f.F, f.G] (i, k) * (v 0 ^ (k : ℕ) * v 1 ^ (de - k)) := by
  have h0 := abelian_heights_eq_lem_30 v f.val_fld_2882
  have h1 := abelian_heights_eq_lem_30 v f.val_fld_970
  fin_cases i
  · simpa [AbelianHeightsNs180.arithmeticAction, mvpolyPolyDef_92, mono] using h0
  · simpa [AbelianHeightsNs180.arithmeticAction, mvpolyPolyDef_92, mono] using h1

theorem core_arithmetic_eq_lem_248 (f : AbelianHeightsNs180 K de) (x : K) :
    f.arithmeticAction ![x, 1] = ![(mvpolyPolyIdealDef_66 f.F).eval x, (mvpolyPolyIdealDef_66 f.G).eval x] := by
  funext i
  fin_cases i <;> simp [AbelianHeightsNs180.arithmeticAction, mvpoly_poly_eq_lem_422 x f.val_fld_2882, mvpoly_poly_eq_lem_422 x f.val_fld_970]

theorem convex_measure_eq_lem_5700 (f : AbelianHeightsNs180 K de) (c : K) (v : Fin 2 → K) :
    f.arithmeticAction (c • v) = c ^ de • f.arithmeticAction v := by
  have hs : ∀ P : MvPolynomial (Fin 2) K, P.IsHomogeneous de →
      MvPolynomial.eval (c • v) P = c ^ de * MvPolynomial.eval v P :=
    fun P hP => eval₂_smul (RingHom.id K) c v hP
  funext i
  fin_cases i <;> simp [AbelianHeightsNs180.arithmeticAction, hs _ f.val_fld_2882, hs _ f.val_fld_970]

theorem abs_ne_zero_lem_38 (f : AbelianHeightsNs180 K de) (v : Fin 2 → K) (core_arithmetic_eq_lem_15176 : v ≠ 0) : f.arithmeticAction v ≠ 0 := by
  intro h
  rcases mvpoly_poly_ne_zero_lem_14 f (RingHom.id K) v core_arithmetic_eq_lem_15176 with h' | h'
  · exact h' (by simpa [AbelianHeightsNs180.arithmeticAction] using congrFun h 0)
  · exact h' (by simpa [AbelianHeightsNs180.arithmeticAction] using congrFun h 1)

theorem coeff_eq_lem_802 : AbelianHeightsNs16.MatrixLinearNs14 := by
  intro K _ de f
  refine ⟨nat_deg_le_of_mvpoly_poly_lem_14 f.val_fld_2882, nat_deg_le_of_mvpoly_poly_lem_14 f.val_fld_970, mvpoly_poly_coprime_ne_zero_lem f, ?_, ?_, matrix_sum_iff_lem_12 f,
    core_arithmetic_eq_lem_248 f, abs_ne_zero_lem_38 f, convex_measure_eq_lem_5700 f⟩
  · rw [coeff_eq_of_mvpoly_poly_lem_100 f.val_fld_2882, coeff_eq_of_mvpoly_poly_lem_100 f.val_fld_970]
    exact coeff_ne_zero_lem f
  · intro k
    exact ⟨(coeff_eq_of_mvpoly_poly_lem_330 f.val_fld_2882 k).symm, (coeff_eq_of_mvpoly_poly_lem_330 f.val_fld_970 k).symm⟩


theorem coeff_eq_lem_852 (f : AbelianHeightsNs180 K de) :
    f.arithmeticAction ![1, 0] = ![f.F.coeff (mono de de), f.G.coeff (mono de de)] := by
  have h0 : MvPolynomial.eval ![1, 0] f.F = _ := mvpoly_poly_coeff_eq_lem_110 (RingHom.id K) f.val_fld_2882
  have h1 : MvPolynomial.eval ![1, 0] f.G = _ := mvpoly_poly_coeff_eq_lem_110 (RingHom.id K) f.val_fld_970
  funext i
  fin_cases i <;> simp [AbelianHeightsNs180.arithmeticAction, h0, h1]

theorem combinatorics_graph_eq_zero_lem_486 (w : Fin 2 → K) (y : Option K) (h : IsAbelianHeightsExistsPred68 w = y) :
    mvpolyPolyMatrixDef_112 y 1 * w 0 - mvpolyPolyMatrixDef_112 y 0 * w 1 = 0 := by
  subst h
  unfold IsAbelianHeightsExistsPred68
  split_ifs with h1
  · simp [mvpolyPolyMatrixDef_112, h1]
  · simp [mvpolyPolyMatrixDef_112, h1]

theorem coprime_coeff_nat_deg_ne_zero_lem_2 (y : Option K) : mvpolyPolyMatrixDef_112 y 0 ≠ 0 ∨ mvpolyPolyMatrixDef_112 y 1 ≠ 0 := by
  cases y with
  | none => left; simp [mvpolyPolyMatrixDef_112]
  | some b => right; simp [mvpolyPolyMatrixDef_112]

theorem matrix_linear_prop_of_poly_inj_lem (P Q : K[X]) (hde : 1 ≤ de) (h_eq_hyp_4996 : P.natDegree ≤ de) (h_step_hyp_19510 : Q.natDegree ≤ de)
    (hcop : IsCoprime P Q) (htop : P.coeff de ≠ 0 ∨ Q.coeff de ≠ 0) (sumDef_200 core_arithmetic_le_lem_1694 : K)
    (hy : sumDef_200 ≠ 0 ∨ core_arithmetic_le_lem_1694 ≠ 0) (T : Finset (Option K))
    (hsome : ∀ a : K, some a ∈ T → core_arithmetic_le_lem_1694 * P.eval a - sumDef_200 * Q.eval a = 0)
    (hnone : none ∈ T → core_arithmetic_le_lem_1694 * P.coeff de - sumDef_200 * Q.coeff de = 0) : T.card ≤ de := by
  let R : K[X] := Polynomial.C core_arithmetic_le_lem_1694 * P - Polynomial.C sumDef_200 * Q
  have h_step_hyp_33862 : R.natDegree ≤ de :=
    (Polynomial.natDegree_sub_le _ _).trans (max_le ((Polynomial.natDegree_C_mul_le _ _).trans h_eq_hyp_4996)
      ((Polynomial.natDegree_C_mul_le _ _).trans h_step_hyp_19510))
  have h_step_hyp_14068 : R ≠ 0 := by
    intro h0
    have e : Polynomial.C core_arithmetic_le_lem_1694 * P = Polynomial.C sumDef_200 * Q := sub_eq_zero.mp h0
    obtain ⟨a, b, hab⟩ := hcop
    have hc : P.natDegree = 0 ∧ Q.natDegree = 0 := by
      by_cases hy1 : core_arithmetic_le_lem_1694 = 0
      · have hy0 : sumDef_200 ≠ 0 := hy.resolve_right (not_not.mpr hy1)
        have h_ne_zero_hyp_604 : Q = 0 := by
          rw [hy1, map_zero, zero_mul] at e
          exact (mul_eq_zero.mp e.symm).resolve_left (Polynomial.C_ne_zero.mpr hy0)
        rw [h_ne_zero_hyp_604, mul_zero, add_zero] at hab
        exact ⟨Polynomial.natDegree_eq_zero_of_isUnit (IsUnit.of_mul_eq_one_right a hab),
          by simp [h_ne_zero_hyp_604]⟩
      · have hPc : P = Polynomial.C (core_arithmetic_le_lem_1694⁻¹ * sumDef_200) * Q := by
          rw [map_mul, mul_assoc, ← e, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hy1, map_one, one_mul]
        have h1 : (a * Polynomial.C (core_arithmetic_le_lem_1694⁻¹ * sumDef_200) + b) * Q = 1 := by rw [← hab, hPc]; ring
        have hQ : Q.natDegree = 0 :=
          Polynomial.natDegree_eq_zero_of_isUnit (IsUnit.of_mul_eq_one_right _ h1)
        refine ⟨?_, hQ⟩
        rw [hPc]
        exact Nat.le_zero.mp ((Polynomial.natDegree_C_mul_le _ _).trans hQ.le)
    obtain ⟨hc1, norm_le_lem_26⟩ := hc
    have hP0 : P.coeff de = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    have h_ne_zero_hyp_604 : Q.coeff de = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    rcases htop with h | h <;> contradiction
  have hsub : ∀ x ∈ T, x = none ∨ ∃ a ∈ R.roots.toFinset, some a = x := by
    intro x hx
    cases x with
    | none => exact Or.inl rfl
    | some a =>
      right
      refine ⟨a, ?_, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots h_step_hyp_14068, Polynomial.IsRoot.def]
      simpa [R] using hsome a hx
  by_cases hn : none ∈ T
  · have hlt : R.natDegree < de := by
      refine lt_of_le_of_ne h_step_hyp_33862 fun heq => h_step_hyp_14068 ?_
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
      _ ≤ de := h_step_hyp_33862

theorem combinatorics_graph_eq_lem_428 : AbelianHeightsNs16.CardStruct70 := by
  intro K _ de f y T hde hT
  refine matrix_linear_prop_of_poly_inj_lem (mvpolyPolyIdealDef_66 f.F) (mvpolyPolyIdealDef_66 f.G) hde (nat_deg_le_of_mvpoly_poly_lem_14 f.val_fld_2882) (nat_deg_le_of_mvpoly_poly_lem_14 f.val_fld_970)
    (mvpoly_poly_coprime_ne_zero_lem f) ?_ (mvpolyPolyMatrixDef_112 y 0) (mvpolyPolyMatrixDef_112 y 1) (coprime_coeff_nat_deg_ne_zero_lem_2 y) T ?_ ?_
  · rw [coeff_eq_of_mvpoly_poly_lem_100 f.val_fld_2882, coeff_eq_of_mvpoly_poly_lem_100 f.val_fld_970]
    exact coeff_ne_zero_lem f
  · intro a ha
    have h0 : IsAbsExistsPred156 f (some a) = y := hT (some a) ha
    have hp : mvpolyPolyMatrixDef_112 (some a) = ![a, 1] := rfl
    rw [IsAbsExistsPred156, hp, core_arithmetic_eq_lem_248] at h0
    have h := combinatorics_graph_eq_zero_lem_486 _ y h0
    simpa using h
  · intro hn
    have h0 : IsAbsExistsPred156 f none = y := hT none hn
    have hp : mvpolyPolyMatrixDef_112 (none : Option K) = ![1, 0] := rfl
    rw [IsAbsExistsPred156, hp, coeff_eq_lem_852] at h0
    have h := combinatorics_graph_eq_zero_lem_486 _ y h0
    simpa [coeff_eq_of_mvpoly_poly_lem_100 f.val_fld_2882, coeff_eq_of_mvpoly_poly_lem_100 f.val_fld_970] using h

def comp {a b e : ℕ} (f : AbelianHeightsNs180 K a) (g : AbelianHeightsNs180 K b) (h : e = b * a) : AbelianHeightsNs180 K e where
  F := MvPolynomial.bind₁ ![g.F, g.G] f.F
  G := MvPolynomial.bind₁ ![g.F, g.G] f.G
  val_fld_2882 := by
    rw [h]
    exact f.val_fld_2882.aeval _ fun i => by fin_cases i <;> simp [g.val_fld_2882, g.val_fld_970]
  val_fld_970 := by
    rw [h]
    exact f.val_fld_970.aeval _ fun i => by fin_cases i <;> simp [g.val_fld_2882, g.val_fld_970]
  matrix_linear_eq_zero_lem_812 v core_arithmetic_eq_lem_15176 := by
    have hw : (fun i => MvPolynomial.aeval v (![g.F, g.G] i)) =
        ![MvPolynomial.aeval v g.F, MvPolynomial.aeval v g.G] := by
      funext i; fin_cases i <;> rfl
    rw [MvPolynomial.aeval_bind₁, MvPolynomial.aeval_bind₁, hw]
    apply f.matrix_linear_eq_zero_lem_812
    intro h0
    rcases g.matrix_linear_eq_zero_lem_812 v core_arithmetic_eq_lem_15176 with h1 | h1
    · exact h1 (by simpa using congrFun h0 0)
    · exact h1 (by simpa using congrFun h0 1)

theorem matrix_linear_eq_lem_5340 {a b e : ℕ} (f : AbelianHeightsNs180 K a) (g : AbelianHeightsNs180 K b) (h : e = b * a)
    (v : Fin 2 → K) : (comp f g h).arithmeticAction v = f.arithmeticAction (g.arithmeticAction v) := by
  have hw : (fun i => MvPolynomial.eval₂Hom (RingHom.id K) v (![g.F, g.G] i)) = g.arithmeticAction v := by
    funext i; fin_cases i <;> rfl
  have key : ∀ P : MvPolynomial (Fin 2) K,
      MvPolynomial.eval v (MvPolynomial.bind₁ ![g.F, g.G] P) = MvPolynomial.eval (g.arithmeticAction v) P := by
    intro P
    change MvPolynomial.eval₂Hom (RingHom.id K) v (MvPolynomial.bind₁ ![g.F, g.G] P) =
      MvPolynomial.eval₂Hom (RingHom.id K) (g.arithmeticAction v) P
    rw [MvPolynomial.eval₂Hom_bind₁, hw]
  funext i
  fin_cases i
  · exact key f.F
  · exact key f.G

def combinatoricsGraphDef_258 (e : ℕ) (h : e = 1) : AbelianHeightsNs180 K e where
  F := MvPolynomial.X 0
  G := MvPolynomial.X 1
  val_fld_2882 := by rw [h]; exact MvPolynomial.isHomogeneous_X K 0
  val_fld_970 := by rw [h]; exact MvPolynomial.isHomogeneous_X K 1
  matrix_linear_eq_zero_lem_812 v core_arithmetic_eq_lem_15176 := by
    by_contra hc
    simp only [not_or, ne_eq, not_not, MvPolynomial.aeval_X] at hc
    apply core_arithmetic_eq_lem_15176
    funext i
    fin_cases i
    · simpa using hc.1
    · simpa using hc.2

theorem abs_lt_lem_124 (e : ℕ) (h : e = 1) (v : Fin 2 → K) : (combinatoricsGraphDef_258 (K := K) e h).arithmeticAction v = v := by
  funext i
  fin_cases i <;> simp [AbelianHeightsNs180.arithmeticAction, combinatoricsGraphDef_258]

noncomputable def abs_le_lem_10 (f : AbelianHeightsNs180 K de) : (n : ℕ) → AbelianHeightsNs180 K (de ^ n)
  | 0 => combinatoricsGraphDef_258 _ (pow_zero de)
  | n + 1 => comp f (abs_le_lem_10 f n) (pow_succ de n)

theorem abs_eq_lem_86 (f : AbelianHeightsNs180 K de) (n : ℕ) (v : Fin 2 → K) : (abs_le_lem_10 f n).arithmeticAction v = f.arithmeticAction^[n] v := by
  induction n with
  | zero => rw [abs_le_lem_10]; exact abs_lt_lem_124 _ _ v
  | succ n ih => rw [abs_le_lem_10, matrix_linear_eq_lem_5340, ih, Function.iterate_succ_apply']

theorem core_arithmetic_eq_lem_22836 : AbelianHeightsNs16.MatrixLinearNs228 := fun _ _ _ n f => ⟨abs_le_lem_10 f n, abs_eq_lem_86 f n⟩

theorem mvpoly_poly_eq_lem_164 : AbelianHeightsNs16.AbelianHeightsStruct132 := by
  intro K L _ _ _ _ s de f
  refine ⟨⟨MvPolynomial.C 1 * f.F.map s, MvPolynomial.C 1 * f.G.map s, ?_, ?_, ?_⟩, 1, one_ne_zero,
    rfl, rfl⟩
  · simpa using f.val_fld_2882.map s
  · simpa using f.val_fld_970.map s
  · intro v core_arithmetic_eq_lem_15176
    simp only [map_one, one_mul, MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    exact mvpoly_poly_ne_zero_lem_14 f _ v core_arithmetic_eq_lem_15176

end M
end MatrixLinearNs184
