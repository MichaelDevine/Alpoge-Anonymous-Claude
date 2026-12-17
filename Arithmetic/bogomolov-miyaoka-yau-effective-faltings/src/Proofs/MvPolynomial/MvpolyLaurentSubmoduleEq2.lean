import Proofs.General.AuxLemmas707

noncomputable section

open scoped LaurentSeries
open MvPolynomial

namespace aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs93
open AuxNs204

variable {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {g : ℕ}

private theorem eq_of_ring_hom_lem_452 (C : AuxStruct209 R g) (ρ : R →+* R') (σ : R' →+* R'') :
    (C.map ρ).map σ = C.map (σ.comp ρ) := by
  simp only [AuxStruct209.map]
  congr 1

private def laurentRingHomDef_3 (ρ : R →+* R') : R⸨X⸩ →+* R'⸨X⸩ where
  toFun y := y.map ρ
  map_one' := by
    ext n
    simp only [HahnSeries.map_coeff, HahnSeries.coeff_one]
    split_ifs <;> simp
  map_mul' _ _ := HahnSeries.map_mul ρ.toNonUnitalRingHom
  map_zero' := by ext; simp
  map_add' _ _ := HahnSeries.map_add ρ.toAddMonoidHom

private theorem coeff_eq_of_laurent_ring_hom_lem_4 (ρ : R →+* R') (y : R⸨X⸩) (n : ℤ) :
    (laurentRingHomDef_3 ρ y).coeff n = ρ (y.coeff n) :=
  HahnSeries.map_coeff y ρ n

private theorem eq_of_laurent_ring_hom_lem_19 (ρ : R →+* R') (a : R) (y : R⸨X⸩) :
    laurentRingHomDef_3 ρ (a • y) = ρ a • laurentRingHomDef_3 ρ y := by
  ext n
  simp [coeff_eq_of_laurent_ring_hom_lem_4, HahnSeries.coeff_smul]

private def laurentFinsetCoeffDef (C : AuxStruct209 R g) (i j : ℕ) : R⸨X⸩ :=
  C.f i * C.f j - ∑ l ∈ Finset.range (i + j + 4 * g + 1), (C.f i * C.f j).coeff (-(l : ℤ)) • C.f l

private theorem eq_of_ring_hom_lem_298 (C : AuxStruct209 R g) (ρ : R →+* R') (i j : ℕ) :
    laurentFinsetCoeffDef (C.map ρ) i j = laurentRingHomDef_3 ρ (laurentFinsetCoeffDef C i j) := by
  have hf : ∀ l, (C.map ρ).f l = laurentRingHomDef_3 ρ (C.f l) := fun _ => rfl
  simp only [laurentFinsetCoeffDef, hf, ← map_mul, map_sub, map_sum, eq_of_laurent_ring_hom_lem_19, coeff_eq_of_laurent_ring_hom_lem_4]

private theorem coeff_eq_zero_lem_63 {C : AuxStruct209 R g} (hC : C.AuxNs91) (i : ℕ) {n : ℤ}
    (hn : n < -((i + 2 * g : ℕ) : ℤ)) : (C.f i).coeff n = 0 := by
  by_cases hi : i ∈ C.aux_sym_7455
  · rw [hC.zero i hi]
    rfl
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -(m : ℤ) := ⟨n.natAbs, by omega⟩
  have hm : m ∉ C.aux_sym_7455 := fun h => by
    have := (hC.range m h).2
    push_cast at hn
    omega
  rw [hC.aux_sym_8234 i hi m hm]
  split_ifs with h
  · push_cast at hn
    omega
  · rfl

private theorem coeff_eq_zero_lem_32 {C : AuxStruct209 R g} (hC : C.AuxNs91) (i j l : ℕ)
    (hl : i + j + 4 * g < l) : (C.f i * C.f j).coeff (-(l : ℤ)) = 0 := by
  have hi : (((-((i + 2 * g : ℕ) : ℤ)) : ℤ) : WithTop ℤ) ≤ (C.f i).orderTop :=
    HahnSeries.le_orderTop_iff_forall.2 fun n hn =>
      coeff_eq_zero_lem_63 hC i (by exact_mod_cast hn)
  have hj : (((-((j + 2 * g : ℕ) : ℤ)) : ℤ) : WithTop ℤ) ≤ (C.f j).orderTop :=
    HahnSeries.le_orderTop_iff_forall.2 fun n hn =>
      coeff_eq_zero_lem_63 hC j (by exact_mod_cast hn)
  apply HahnSeries.coeff_eq_zero_of_lt_orderTop
  refine lt_of_lt_of_le ?_ (le_trans (add_le_add hi hj) HahnSeries.orderTop_add_le_mul)
  rw [← WithTop.coe_add, WithTop.coe_lt_coe]
  push_cast
  omega

private theorem sum_eq_of_submodule_lem_5 {C : AuxStruct209 R g} (hC : C.AuxNs91) {y : R⸨X⸩}
    (hy : y ∈ Submodule.span R (Set.range C.f)) (K : ℕ)
    (hK : ∀ l, K ≤ l → l ∉ C.aux_sym_7455 → y.coeff (-(l : ℤ)) = 0) :
    y = ∑ l ∈ Finset.range K, y.coeff (-(l : ℤ)) • C.f l := by
  classical
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hy
  have h_step_12338 : ∀ l : ℕ, y.coeff (-(l : ℤ)) • C.f l = c l • C.f l := by
    intro l
    by_cases hl : l ∈ C.aux_sym_7455
    · simp [hC.zero l hl]
    congr 1
    rw [← hc, Finsupp.sum, HahnSeries.coeff_sum]
    simp only [HahnSeries.coeff_smul, smul_eq_mul]
    rw [Finset.sum_eq_single l]
    · simp [hC.aux_sym_8234 l hl l hl]
    · intro m _ hml
      by_cases hm : m ∈ C.aux_sym_7455
      · simp [hC.zero m hm]
      · rw [hC.aux_sym_8234 m hm l hl]
        simp [Ne.symm hml]
    · intro hl'
      simp [Finsupp.notMem_support_iff.1 hl']
  calc y = ∑ l ∈ c.support, y.coeff (-(l : ℤ)) • C.f l := by
        conv_lhs => rw [← hc]
        rw [Finsupp.sum]
        exact Finset.sum_congr rfl fun l _ => (h_step_12338 l).symm
    _ = ∑ l ∈ c.support ∪ Finset.range K, y.coeff (-(l : ℤ)) • C.f l := by
        refine Finset.sum_subset Finset.subset_union_left fun l _ hl => ?_
        rw [h_step_12338, Finsupp.notMem_support_iff.1 hl, zero_smul]
    _ = ∑ l ∈ Finset.range K, y.coeff (-(l : ℤ)) • C.f l := by
        refine (Finset.sum_subset Finset.subset_union_right fun l _ hl => ?_).symm
        by_cases hg : l ∈ C.aux_sym_7455
        · rw [hC.zero l hg, smul_zero]
        · rw [hK l (by simpa using hl) hg, zero_smul]

private theorem aux_eq_zero_lem_804 {C : AuxStruct209 R g} (hC : C.AuxNs91) (i j : ℕ) :
    laurentFinsetCoeffDef C i j = 0 := by
  rw [laurentFinsetCoeffDef, sub_eq_zero]
  exact sum_eq_of_submodule_lem_5 hC (hC.mul i j) _ fun l hl _ =>
    coeff_eq_zero_lem_32 hC i j l (by omega)

private def aux_decl_31 (C : AuxStruct209 R g) {N : ℕ} (co : Fin N → ℕ × ℤ) (v : Fin N → R) : Set R :=
  {a | (∃ i j n, a = (laurentFinsetCoeffDef C i j).coeff n) ∨
    (∃ j i, j ∉ C.aux_sym_7455 ∧ i ∉ C.aux_sym_7455 ∧ a = (C.f j).coeff (-(i : ℤ)) - if i = j then 1 else 0) ∨
    ∃ k, a = C.aux_sym_313 co k - v k}

private theorem coeff_iff_of_ring_hom_lem (C : AuxStruct209 R g) {N : ℕ} (co : Fin N → ℕ × ℤ)
    (v : Fin N → R) (σ : R →+* R') :
    (∀ a ∈ aux_decl_31 C co v, σ a = 0) ↔ (∀ i j, laurentFinsetCoeffDef (C.map σ) i j = 0) ∧
      (∀ j ∉ C.aux_sym_7455, ∀ i ∉ C.aux_sym_7455, ((C.map σ).f j).coeff (-(i : ℤ)) = if i = j then 1 else 0) ∧
      ∀ k, (C.map σ).aux_sym_313 co k = σ (v k) := by
  have hf : ∀ j n, ((C.map σ).f j).coeff n = σ ((C.f j).coeff n) := fun j n => HahnSeries.map_coeff (C.f j) σ n
  have aux_sym_8282 : ∀ k, (C.map σ).aux_sym_313 co k = σ (C.aux_sym_313 co k) := fun k => HahnSeries.map_coeff _ σ _
  constructor
  · intro h
    refine ⟨fun i j => ?_, fun j hj i hi => ?_, fun k => ?_⟩
    · ext n
      rw [eq_of_ring_hom_lem_298, coeff_eq_of_laurent_ring_hom_lem_4, h _ (Or.inl ⟨i, j, n, rfl⟩), HahnSeries.coeff_zero]
    · have := h _ (Or.inr (Or.inl ⟨j, i, hj, hi, rfl⟩))
      rw [map_sub, sub_eq_zero] at this
      rw [hf, this]
      split_ifs <;> simp
    · have := h _ (Or.inr (Or.inr ⟨k, rfl⟩))
      rw [map_sub, sub_eq_zero] at this
      rw [aux_sym_8282, this]
  · rintro ⟨h₁, h₂, h₃⟩ a (⟨i, j, n, rfl⟩ | ⟨j, i, hj, hi, rfl⟩ | ⟨k, rfl⟩)
    · rw [← coeff_eq_of_laurent_ring_hom_lem_4, ← eq_of_ring_hom_lem_298, h₁, HahnSeries.coeff_zero]
    · rw [map_sub, ← hf, h₂ j hj i hi]
      split_ifs <;> simp
    · rw [map_sub, ← aux_sym_8282, h₃, sub_self]

private theorem aux_lem_20922 (σ : R →+* R') (ν : RingSeminorm R') (ν' : RingSeminorm R)
    (hν : ∀ a, ν' a = ν (σ a)) {s : ℕ} {y : R⸨X⸩} (h : aux_sym_5701 ν' s y) : aux_sym_5701 ν s (laurentRingHomDef_3 σ y) :=
  ⟨fun n hn => by rw [coeff_eq_of_laurent_ring_hom_lem_4, h.1 n hn, map_zero],
    fun w => by rw [coeff_eq_of_laurent_ring_hom_lem_4, ← hν]; exact h.2 w⟩

private def aux_decl_258 (σ : R →+* R') (ν : RingSeminorm R') : RingSeminorm R where
  toFun a := ν (σ a)
  map_zero' := by simp
  add_le' a b := by simp only [map_add]; exact map_add_le_add ν _ _
  neg' a := by simp only [map_neg]; exact map_neg_eq_map ν _
  mul_le' a b := by simp only [map_mul]; exact map_mul_le_mul ν _ _

theorem aux_lem_15530 : auxDef_13007 := by
  intro _ aux_sym_7519 g N S co hg hS aux_sym_8282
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
  obtain ⟨C₁, h_step_26686, aux_sym_5060, aux_sym_7917⟩ := aux_sym_7519 R₁ g S t₁ x hg hS ht₁
  let I : Ideal R₁ := Ideal.span (aux_decl_31 C₁ co v)
  let π : R₁ →+* R₁ ⧸ I := Ideal.Quotient.mk I
  obtain ⟨hπ₁, hπ₂, h_step_47208⟩ := (coeff_iff_of_ring_hom_lem C₁ co v π).1 fun a ha =>
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ha)
  refine ⟨R₁ ⧸ I, inferInstance, π t₁, C₁.map π, ?_, ?_, h_step_26686, ?_, ?_, ?_⟩
  · rw [← map_natCast π, ← map_mul, ht₁, map_one]
  · have h_step_7012 := (aux_sym_5060 (R₁ ⧸ I) π).1
    refine ⟨h_step_26686 ▸ hS.1, h_step_26686 ▸ hS.2, h_step_7012.base.1, h_step_7012.base.2.1, hπ₂, fun i j => ?_⟩
    have h0 := hπ₁ i j
    rw [laurentFinsetCoeffDef, sub_eq_zero] at h0
    rw [h0]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  · have hcomp : (aeval (fun o : Option (Fin N) => o.elim (π t₁) ((C₁.map π).aux_sym_313 co))).toRingHom =
        π.comp (Ideal.Quotient.mk J) := by
      refine MvPolynomial.ringHom_ext (fun r => by simp) fun o => ?_
      cases o with
      | none => simp [t₁, π]
      | some k => simpa using h_step_47208 k
    intro r
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨P, congrArg (· P) hcomp⟩
  · intro L _ D h_step_41736 h_step_38058 h_step_30864 h_step_5815
    let ρ₀ : MvPolynomial (Option (Fin N)) ℤ →+* L :=
      eval₂Hom (Int.castRingHom L) fun o => o.elim (small g : L)⁻¹ (D.aux_sym_313 co)
    have aux_sym_5952 : ∀ a ∈ J, ρ₀ a = 0 := by
      intro a ha
      refine (Ideal.span_le (I := RingHom.ker ρ₀)).2 ?_ ha
      rintro _ rfl
      simp [ρ₀, mul_inv_cancel₀ h_step_41736]
    let ρ₁ : R₁ →+* L := Ideal.Quotient.lift J ρ₀ aux_sym_5952
    have hC : C₁.map ρ₁ = D := by
      refine (aux_sym_5060 L ρ₁).2 D inferInstance h_step_38058 h_step_30864 h_step_5815 fun p hp => ?_
      have h : ∃ k, co k = p := by
        rw [← Set.mem_range, aux_sym_8282]
        exact hp
      have hxp : x p = v h.choose := dite_eq_left_of_eq_true (eq_true h)
      rw [hxp, Ideal.Quotient.lift_mk, eval₂Hom_X']
      show D.c p.1 p.2 = D.c (co h.choose).1 (co h.choose).2
      rw [h.choose_spec]
    have hI : ∀ a ∈ I, ρ₁ a = 0 := by
      intro a ha
      refine (Ideal.span_le (I := RingHom.ker ρ₁)).2 ?_ ha
      intro b hb
      refine (coeff_iff_of_ring_hom_lem C₁ co v ρ₁).2 ⟨fun i j => ?_, fun j hj i hi => ?_, fun k => ?_⟩ b hb
      · rw [hC]
        exact aux_eq_zero_lem_804 h_step_38058 i j
      · rw [hC]
        exact h_step_38058.aux_sym_8234 j (by rw [← hC]; exact hj) i (by rw [← hC]; exact hi)
      · rw [hC, Ideal.Quotient.lift_mk, eval₂Hom_X']
        rfl
    refine ⟨Ideal.Quotient.lift I ρ₁ hI, ?_⟩
    rw [eq_of_ring_hom_lem_452, Ideal.Quotient.lift_comp_mk, hC]
  · intro R' _ ρ ν h_step_31800 h_step_3842 h_step_41280 j
    have hx : ∀ p, aux_decl_258 (ρ.comp π) ν (x p) ≤ 2 := by
      intro p
      by_cases h : ∃ k, co k = p
      · have hk := h_step_47208 h.choose
        have hxp : x p = v h.choose := dite_eq_left_of_eq_true (eq_true h)
        show ν (ρ (π (x p))) ≤ 2
        rw [hxp]
        rw [← hk]
        exact h_step_41280 h.choose
      · have hxp : x p = 0 := dite_eq_right_of_eq_false (eq_false h)
        show ν (ρ (π (x p))) ≤ 2
        rw [hxp, map_zero, map_zero, map_zero]
        norm_num
    have := aux_sym_7917 (aux_decl_258 (ρ.comp π) ν) (by show ν (ρ (π 1)) ≤ 1; rw [map_one, map_one]; exact h_step_31800) h_step_3842 hx j
    rw [eq_of_ring_hom_lem_452]
    exact aux_lem_20922 (ρ.comp π) ν _ (fun _ => rfl) this

end aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs93
