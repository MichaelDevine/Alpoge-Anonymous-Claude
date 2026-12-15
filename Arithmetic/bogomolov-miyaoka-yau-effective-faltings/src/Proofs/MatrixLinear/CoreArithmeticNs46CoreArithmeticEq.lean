import Proofs.CoreArithmetic.CoreArithmeticNs46CoreArithmeticEq

noncomputable section

open scoped LaurentSeries
open MvPolynomial

namespace Arithmetic2.MilnorWood.Genus.CoreArithmeticNs46
open PolynomialRingsNs50

variable {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {g : ℕ}

private theorem core_arithmetic_eq_lem_25308 (C : CoreArithmeticNs2430 R g) (ρ : R →+* R') (σ : R' →+* R'') :
    (C.map ρ).map σ = C.map (σ.comp ρ) := by
  simp only [CoreArithmeticNs2430.map]
  congr 1

private def coreArithmeticDef_2200 (ρ : R →+* R') : R⸨X⸩ →+* R'⸨X⸩ where
  toFun y := y.map ρ
  map_one' := by
    ext n
    simp only [HahnSeries.map_coeff, HahnSeries.coeff_one]
    split_ifs <;> simp
  map_mul' _ _ := HahnSeries.map_mul ρ.toNonUnitalRingHom
  map_zero' := by ext; simp
  map_add' _ _ := HahnSeries.map_add ρ.toAddMonoidHom

private theorem coeff_eq_lem_372 (ρ : R →+* R') (y : R⸨X⸩) (n : ℤ) :
    (coreArithmeticDef_2200 ρ y).coeff n = ρ (y.coeff n) :=
  HahnSeries.map_coeff y ρ n

private theorem matrix_linear_eq_lem_9778 (ρ : R →+* R') (a : R) (y : R⸨X⸩) :
    coreArithmeticDef_2200 ρ (a • y) = ρ a • coreArithmeticDef_2200 ρ y := by
  ext n
  simp [coeff_eq_lem_372, HahnSeries.coeff_smul]

private def coeffSumDef_8 (C : CoreArithmeticNs2430 R g) (i j : ℕ) : R⸨X⸩ :=
  C.f i * C.f j - ∑ l ∈ Finset.range (i + j + 4 * g + 1), (C.f i * C.f j).coeff (-(l : ℤ)) • C.f l

private theorem matrix_linear_eq_lem_9390 (C : CoreArithmeticNs2430 R g) (ρ : R →+* R') (i j : ℕ) :
    coeffSumDef_8 (C.map ρ) i j = coreArithmeticDef_2200 ρ (coeffSumDef_8 C i j) := by
  have hf : ∀ l, (C.map ρ).f l = coreArithmeticDef_2200 ρ (C.f l) := fun _ => rfl
  simp only [coeffSumDef_8, hf, ← map_mul, map_sub, map_sum, matrix_linear_eq_lem_9778, coeff_eq_lem_372]

private theorem coeff_eq_zero_lem_338 {C : CoreArithmeticNs2430 R g} (hC : C.CoreArithmeticModelNs) (i : ℕ) {n : ℤ}
    (hn : n < -((i + 2 * g : ℕ) : ℤ)) : (C.f i).coeff n = 0 := by
  by_cases hi : i ∈ C.card_le_of_prime_lem_16
  · rw [hC.zero i hi]
    rfl
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -(m : ℤ) := ⟨n.natAbs, by omega⟩
  have hm : m ∉ C.card_le_of_prime_lem_16 := fun h => by
    have := (hC.range m h).2
    push_cast at hn
    omega
  rw [hC.mvpoly_poly_submodule_exists_lem_28 i hi m hm]
  split_ifs with h
  · push_cast at hn
    omega
  · rfl

private theorem coeff_eq_zero_lem_172 {C : CoreArithmeticNs2430 R g} (hC : C.CoreArithmeticModelNs) (i j l : ℕ)
    (hl : i + j + 4 * g < l) : (C.f i * C.f j).coeff (-(l : ℤ)) = 0 := by
  have hi : (((-((i + 2 * g : ℕ) : ℤ)) : ℤ) : WithTop ℤ) ≤ (C.f i).orderTop :=
    HahnSeries.le_orderTop_iff_forall.2 fun n hn =>
      coeff_eq_zero_lem_338 hC i (by exact_mod_cast hn)
  have hj : (((-((j + 2 * g : ℕ) : ℤ)) : ℤ) : WithTop ℤ) ≤ (C.f j).orderTop :=
    HahnSeries.le_orderTop_iff_forall.2 fun n hn =>
      coeff_eq_zero_lem_338 hC j (by exact_mod_cast hn)
  apply HahnSeries.coeff_eq_zero_of_lt_orderTop
  refine lt_of_lt_of_le ?_ (le_trans (add_le_add hi hj) HahnSeries.orderTop_add_le_mul)
  rw [← WithTop.coe_add, WithTop.coe_lt_coe]
  push_cast
  omega

private theorem sum_eq_of_submodule_lem_26 {C : CoreArithmeticNs2430 R g} (hC : C.CoreArithmeticModelNs) {y : R⸨X⸩}
    (hy : y ∈ Submodule.span R (Set.range C.f)) (K : ℕ)
    (hK : ∀ l, K ≤ l → l ∉ C.card_le_of_prime_lem_16 → y.coeff (-(l : ℤ)) = 0) :
    y = ∑ l ∈ Finset.range K, y.coeff (-(l : ℤ)) • C.f l := by
  classical
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hy
  have h_abs_hyp_36 : ∀ l : ℕ, y.coeff (-(l : ℤ)) • C.f l = c l • C.f l := by
    intro l
    by_cases hl : l ∈ C.card_le_of_prime_lem_16
    · simp [hC.zero l hl]
    congr 1
    rw [← hc, Finsupp.sum, HahnSeries.coeff_sum]
    simp only [HahnSeries.coeff_smul, smul_eq_mul]
    rw [Finset.sum_eq_single l]
    · simp [hC.mvpoly_poly_submodule_exists_lem_28 l hl l hl]
    · intro m _ hml
      by_cases hm : m ∈ C.card_le_of_prime_lem_16
      · simp [hC.zero m hm]
      · rw [hC.mvpoly_poly_submodule_exists_lem_28 m hm l hl]
        simp [Ne.symm hml]
    · intro hl'
      simp [Finsupp.notMem_support_iff.1 hl']
  calc y = ∑ l ∈ c.support, y.coeff (-(l : ℤ)) • C.f l := by
        conv_lhs => rw [← hc]
        rw [Finsupp.sum]
        exact Finset.sum_congr rfl fun l _ => (h_abs_hyp_36 l).symm
    _ = ∑ l ∈ c.support ∪ Finset.range K, y.coeff (-(l : ℤ)) • C.f l := by
        refine Finset.sum_subset Finset.subset_union_left fun l _ hl => ?_
        rw [h_abs_hyp_36, Finsupp.notMem_support_iff.1 hl, zero_smul]
    _ = ∑ l ∈ Finset.range K, y.coeff (-(l : ℤ)) • C.f l := by
        refine (Finset.sum_subset Finset.subset_union_right fun l _ hl => ?_).symm
        by_cases hg : l ∈ C.card_le_of_prime_lem_16
        · rw [hC.zero l hg, smul_zero]
        · rw [hK l (by simpa using hl) hg, zero_smul]

private theorem matrix_linear_eq_zero_lem_622 {C : CoreArithmeticNs2430 R g} (hC : C.CoreArithmeticModelNs) (i j : ℕ) :
    coeffSumDef_8 C i j = 0 := by
  rw [coeffSumDef_8, sub_eq_zero]
  exact sum_eq_of_submodule_lem_26 hC (hC.mul i j) _ fun l hl _ =>
    coeff_eq_zero_lem_172 hC i j l (by omega)

private def primePrimeDef (C : CoreArithmeticNs2430 R g) {N : ℕ} (co : Fin N → ℕ × ℤ) (v : Fin N → R) : Set R :=
  {a | (∃ i j n, a = (coeffSumDef_8 C i j).coeff n) ∨
    (∃ j i, j ∉ C.card_le_of_prime_lem_16 ∧ i ∉ C.card_le_of_prime_lem_16 ∧ a = (C.f j).coeff (-(i : ℤ)) - if i = j then 1 else 0) ∨
    ∃ k, a = C.combinatorics_graph_eq_of_finrank_lem co k - v k}

private theorem coeff_iff_lem_40 (C : CoreArithmeticNs2430 R g) {N : ℕ} (co : Fin N → ℕ × ℤ)
    (v : Fin N → R) (σ : R →+* R') :
    (∀ a ∈ primePrimeDef C co v, σ a = 0) ↔ (∀ i j, coeffSumDef_8 (C.map σ) i j = 0) ∧
      (∀ j ∉ C.card_le_of_prime_lem_16, ∀ i ∉ C.card_le_of_prime_lem_16, ((C.map σ).f j).coeff (-(i : ℤ)) = if i = j then 1 else 0) ∧
      ∀ k, (C.map σ).combinatorics_graph_eq_of_finrank_lem co k = σ (v k) := by
  have hf : ∀ j n, ((C.map σ).f j).coeff n = σ ((C.f j).coeff n) := fun j n => HahnSeries.map_coeff (C.f j) σ n
  have matrix_linear_eq_lem_10524 : ∀ k, (C.map σ).combinatorics_graph_eq_of_finrank_lem co k = σ (C.combinatorics_graph_eq_of_finrank_lem co k) := fun k => HahnSeries.map_coeff _ σ _
  constructor
  · intro h
    refine ⟨fun i j => ?_, fun j hj i hi => ?_, fun k => ?_⟩
    · ext n
      rw [matrix_linear_eq_lem_9390, coeff_eq_lem_372, h _ (Or.inl ⟨i, j, n, rfl⟩), HahnSeries.coeff_zero]
    · have := h _ (Or.inr (Or.inl ⟨j, i, hj, hi, rfl⟩))
      rw [map_sub, sub_eq_zero] at this
      rw [hf, this]
      split_ifs <;> simp
    · have := h _ (Or.inr (Or.inr ⟨k, rfl⟩))
      rw [map_sub, sub_eq_zero] at this
      rw [matrix_linear_eq_lem_10524, this]
  · rintro ⟨h₁, h₂, h₃⟩ a (⟨i, j, n, rfl⟩ | ⟨j, i, hj, hi, rfl⟩ | ⟨k, rfl⟩)
    · rw [← coeff_eq_lem_372, ← matrix_linear_eq_lem_9390, h₁, HahnSeries.coeff_zero]
    · rw [map_sub, ← hf, h₂ j hj i hi]
      split_ifs <;> simp
    · rw [map_sub, ← matrix_linear_eq_lem_10524, h₃, sub_self]

private theorem matrix_linear_prop_lem_1544 (σ : R →+* R') (ν : RingSeminorm R') (ν' : RingSeminorm R)
    (hν : ∀ a, ν' a = ν (σ a)) {s : ℕ} {y : R⸨X⸩} (h : AbelianHeightsNs314 ν' s y) : AbelianHeightsNs314 ν s (coreArithmeticDef_2200 σ y) :=
  ⟨fun n hn => by rw [coeff_eq_lem_372, h.1 n hn, map_zero],
    fun w => by rw [coeff_eq_lem_372, ← hν]; exact h.2 w⟩

private def matrixLinearDef_40 (σ : R →+* R') (ν : RingSeminorm R') : RingSeminorm R where
  toFun a := ν (σ a)
  map_zero' := by simp
  add_le' a b := by simp only [map_add]; exact map_add_le_add ν _ _
  neg' a := by simp only [map_neg]; exact map_neg_eq_map ν _
  mul_le' a b := by simp only [map_mul]; exact map_mul_le_mul ν _ _

theorem mvpoly_poly_ideal_eq_lem_62 : IsCoreArithmeticEqPred2806 := by
  intro _ core_arithmetic_eq_lem_17460 g N S co hg hS matrix_linear_eq_lem_10524
  classical
  let J : Ideal (MvPolynomial (Option (Fin N)) ℤ) :=
    Ideal.span {(small g : MvPolynomial (Option (Fin N)) ℤ) * X none - 1}
  let R₁ := MvPolynomial (Option (Fin N)) ℤ ⧸ J
  let t₁ : R₁ := Ideal.Quotient.mk J (X none)
  have ht₁ : (small g : R₁) * t₁ = 1 := by
    rw [← sub_eq_zero, ← map_natCast (Ideal.Quotient.mk J), ← map_mul, ← map_one (Ideal.Quotient.mk J),
      ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  let v : Fin N → R₁ := fun k => Ideal.Quotient.mk J (X (some k))
  let x : ℕ × ℤ → R₁ := fun p => if h : ∃ k, co k = p then v h.choose else 0
  obtain ⟨C₁, h_step_hyp_30238, mvpoly_poly_coeff_eq_lem_106, supp_coeff_le_of_mvpoly_poly_lem_80⟩ := core_arithmetic_eq_lem_17460 R₁ g S t₁ x hg hS ht₁
  let I : Ideal R₁ := Ideal.span (primePrimeDef C₁ co v)
  let π : R₁ →+* R₁ ⧸ I := Ideal.Quotient.mk I
  obtain ⟨hπ₁, hπ₂, h_step_hyp_53312⟩ := (coeff_iff_lem_40 C₁ co v π).1 fun a ha =>
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ha)
  refine ⟨R₁ ⧸ I, inferInstance, π t₁, C₁.map π, ?_, ?_, h_step_hyp_30238, ?_, ?_, ?_⟩
  · rw [← map_natCast π, ← map_mul, ht₁, map_one]
  · have h_finrank_hyp_4 := (mvpoly_poly_coeff_eq_lem_106 (R₁ ⧸ I) π).1
    refine ⟨h_step_hyp_30238 ▸ hS.1, h_step_hyp_30238 ▸ hS.2, h_finrank_hyp_4.base.1, h_finrank_hyp_4.base.2.1, hπ₂, fun i j => ?_⟩
    have h0 := hπ₁ i j
    rw [coeffSumDef_8, sub_eq_zero] at h0
    rw [h0]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  · have hcomp : (aeval (fun o : Option (Fin N) => o.elim (π t₁) ((C₁.map π).combinatorics_graph_eq_of_finrank_lem co))).toRingHom =
        π.comp (Ideal.Quotient.mk J) := by
      refine MvPolynomial.ringHom_ext (fun r => by simp) fun o => ?_
      cases o with
      | none => simp [t₁, π]
      | some k => simpa using h_step_hyp_53312 k
    intro r
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨P, congrArg (· P) hcomp⟩
  · intro L _ D h_step_hyp_47216 h_step_hyp_43102 h_exists_hyp_264 h_eq_hyp_986
    let ρ₀ : MvPolynomial (Option (Fin N)) ℤ →+* L :=
      eval₂Hom (Int.castRingHom L) fun o => o.elim (small g : L)⁻¹ (D.combinatorics_graph_eq_of_finrank_lem co)
    have matrix_eq_zero_lem_168 : ∀ a ∈ J, ρ₀ a = 0 := by
      intro a ha
      refine (Ideal.span_le (I := RingHom.ker ρ₀)).2 ?_ ha
      rintro _ rfl
      simp [ρ₀, mul_inv_cancel₀ h_step_hyp_47216]
    let ρ₁ : R₁ →+* L := Ideal.Quotient.lift J ρ₀ matrix_eq_zero_lem_168
    have hC : C₁.map ρ₁ = D := by
      refine (mvpoly_poly_coeff_eq_lem_106 L ρ₁).2 D inferInstance h_step_hyp_43102 h_exists_hyp_264 h_eq_hyp_986 fun p hp => ?_
      have h : ∃ k, co k = p := by
        rw [← Set.mem_range, matrix_linear_eq_lem_10524]
        exact hp
      have hxp : x p = v h.choose := dite_eq_left_of_eq_true (eq_true h)
      rw [hxp, Ideal.Quotient.lift_mk, eval₂Hom_X']
      show D.c p.1 p.2 = D.c (co h.choose).1 (co h.choose).2
      rw [h.choose_spec]
    have hI : ∀ a ∈ I, ρ₁ a = 0 := by
      intro a ha
      refine (Ideal.span_le (I := RingHom.ker ρ₁)).2 ?_ ha
      intro b hb
      refine (coeff_iff_lem_40 C₁ co v ρ₁).2 ⟨fun i j => ?_, fun j hj i hi => ?_, fun k => ?_⟩ b hb
      · rw [hC]
        exact matrix_linear_eq_zero_lem_622 h_step_hyp_43102 i j
      · rw [hC]
        exact h_step_hyp_43102.mvpoly_poly_submodule_exists_lem_28 j (by rw [← hC]; exact hj) i (by rw [← hC]; exact hi)
      · rw [hC, Ideal.Quotient.lift_mk, eval₂Hom_X']
        rfl
    refine ⟨Ideal.Quotient.lift I ρ₁ hI, ?_⟩
    rw [core_arithmetic_eq_lem_25308, Ideal.Quotient.lift_comp_mk, hC]
  · intro R' _ ρ ν h_le_hyp_8874 h_le_hyp_1062 h_val_hyp_252 j
    have hx : ∀ p, matrixLinearDef_40 (ρ.comp π) ν (x p) ≤ 2 := by
      intro p
      by_cases h : ∃ k, co k = p
      · have hk := h_step_hyp_53312 h.choose
        have hxp : x p = v h.choose := dite_eq_left_of_eq_true (eq_true h)
        show ν (ρ (π (x p))) ≤ 2
        rw [hxp]
        rw [← hk]
        exact h_val_hyp_252 h.choose
      · have hxp : x p = 0 := dite_eq_right_of_eq_false (eq_false h)
        show ν (ρ (π (x p))) ≤ 2
        rw [hxp, map_zero, map_zero, map_zero]
        norm_num
    have := supp_coeff_le_of_mvpoly_poly_lem_80 (matrixLinearDef_40 (ρ.comp π) ν) (by show ν (ρ (π 1)) ≤ 1; rw [map_one, map_one]; exact h_le_hyp_8874) h_le_hyp_1062 hx j
    rw [core_arithmetic_eq_lem_25308]
    exact matrix_linear_prop_lem_1544 (ρ.comp π) ν _ (fun _ => rfl) this

end Arithmetic2.MilnorWood.Genus.CoreArithmeticNs46
