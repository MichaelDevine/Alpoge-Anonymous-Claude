import Mathlib
import Proofs.Scheme.SchemeIntermediateFieldMvpoly
set_option autoImplicit false

open MvPolynomial

namespace aux_sym_9078.F

local notation "w702044" b => IntermediateField.adjoin ℚ (Set.range b)

private theorem intermediate_field_finrank_le_of_finset_lem_4 (s : Finset ℂ) :
    ∃ (r e : ℕ) (b : Fin r → ℂ), AlgebraicIndependent ℚ b ∧
      ∀ (d : ℕ) (L : IntermediateField (Subfield.closure (s : Set ℂ)) ℂ),
        FiniteDimensional (Subfield.closure (s : Set ℂ)) L →
        Module.finrank (Subfield.closure (s : Set ℂ)) L ≤ d → ∀ T : Set ℂ, T ⊆ L →
        FiniteDimensional (aux_sym_7932 b) (IntermediateField.adjoin (aux_sym_7932 b) T) ∧
          Module.finrank (aux_sym_7932 b) (IntermediateField.adjoin (aux_sym_7932 b) T) ≤ e * d := by
  classical
  obtain ⟨B, hB⟩ := (AlgebraicIndependent.matroid ℚ ℂ).exists_isBasis (s : Set ℂ)
  obtain ⟨hind, hBs, halg⟩ := AlgebraicIndependent.matroid_isBasis_iff.mp hB
  have h_step_19817 : B.Finite := s.finite_toSet.subset hBs
  have : Finite B := h_step_19817.to_subtype
  let φ : Fin (Nat.card B) ≃ B := (Finite.equivFin B).symm
  let b : Fin (Nat.card B) → ℂ := fun i => (φ i : ℂ)
  have h_step_18622 : AlgebraicIndependent ℚ b := hind.comp φ φ.injective
  have hrange : Set.range b = B := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      exact (φ i).2
    · intro hy
      exact ⟨φ.symm ⟨y, hy⟩, by simp only [b, Equiv.apply_symm_apply]⟩
  set F := Subfield.closure (s : Set ℂ) with hF
  set K0 := IntermediateField.adjoin ℚ (Set.range b) with hK0
  have h_step_17271 : ∀ y ∈ K0, y ∈ F := by
    intro y hy
    have hle : K0.toSubfield ≤ F := by
      rw [hK0, IntermediateField.adjoin_toSubfield]
      refine Subfield.closure_le.mpr (Set.union_subset ?_ ?_)
      · rintro _ ⟨q, rfl⟩
        exact SubfieldClass.ratCast_mem F q
      · rw [hrange]
        exact hBs.trans Subfield.subset_closure
    exact hle hy
  let ι : K0 →+* F :=
    { toFun := fun k => ⟨k.1, h_step_17271 k.1 k.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let _ : Algebra K0 F := ι.toAlgebra
  have : IsScalarTower K0 F ℂ := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  set K1 := IntermediateField.adjoin K0 (s : Set ℂ) with hK1
  have hint : ∀ y ∈ (s : Set ℂ), IsIntegral K0 y := by
    intro y hy
    have h1 : IsAlgebraic (Algebra.adjoin ℚ B) y := halg y hy
    rw [← hrange] at h1
    have h2 : IsAlgebraic K0.toSubalgebra y :=
      h1.tower_top_of_subalgebra_le (IntermediateField.algebra_adjoin_le_adjoin ℚ _)
    exact h2.isIntegral
  have : Finite (s : Set ℂ) := s.finite_toSet.to_subtype
  have h_step_627 : FiniteDimensional K0 K1 := IntermediateField.finiteDimensional_adjoin hint
  have h_step_8270 : ∀ y ∈ F, y ∈ K1 := by
    intro y hy
    have hle : F ≤ K1.toSubfield :=
      Subfield.closure_le.mpr (fun z hz => IntermediateField.subset_adjoin K0 _ hz)
    exact hle hy
  let h_step_13335 : F →ₗ[K0] K1 :=
    { toFun := fun f => ⟨f.1, h_step_8270 f.1 f.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have : FiniteDimensional K0 F :=
    FiniteDimensional.of_injective h_step_13335 (fun f g h => Subtype.ext (congrArg (fun z : K1 => (z : ℂ)) h))
  refine ⟨Nat.card B, Module.finrank K0 F, b, h_step_18622, ?_⟩
  intro d L hfd hd T hT
  have : FiniteDimensional F L := hfd
  have : FiniteDimensional K0 L := FiniteDimensional.trans K0 F L
  have h_step_43054 : ∀ y ∈ IntermediateField.adjoin K0 T, y ∈ L := by
    intro y hy
    have hle : IntermediateField.adjoin K0 T ≤ L.restrictScalars K0 :=
      IntermediateField.adjoin_le_iff.mpr (fun z hz => by
        rw [SetLike.mem_coe, IntermediateField.mem_restrictScalars]
        exact hT hz)
    have := hle hy
    rwa [IntermediateField.mem_restrictScalars] at this
  let toL : IntermediateField.adjoin K0 T →ₗ[K0] L :=
    { toFun := fun y => ⟨y.1, h_step_43054 y.1 y.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective toL := fun f g h => Subtype.ext (congrArg (fun z : L => (z : ℂ)) h)
  refine ⟨FiniteDimensional.of_injective toL hinj, ?_⟩
  calc Module.finrank K0 (IntermediateField.adjoin K0 T) ≤ Module.finrank K0 L :=
        LinearMap.finrank_le_finrank_of_injective hinj
    _ = Module.finrank K0 F * Module.finrank F L := (Module.finrank_mul_finrank K0 F L).symm
    _ ≤ Module.finrank K0 F * d := Nat.mul_le_mul_left _ hd

private theorem of_complex_lem_434 {r : ℕ} {b : Fin r → ℂ} (hb : AlgebraicIndependent ℚ b) :
    AlgebraicIndependent aux_sym_4014 b := by
  exact hb.extendScalars (algebraicClosure ℚ ℂ)

private theorem complex_eval_ne_zero_of_mvpoly_lem_6 {r : ℕ} (D : MvPolynomial (Fin r) ℂ) (hD : D ≠ 0) :
    ∃ q : Fin r → ℚ, eval (fun i => (q i : ℂ)) D ≠ 0 := by
  by_contra hq
  push Not at hq
  refine hD (funext_set (fun _ => Set.range ((↑) : ℚ → ℂ))
    (fun _ => Set.infinite_range_of_injective Rat.cast_injective) fun y hy => ?_)
  choose q hq' using fun i => hy i (Set.mem_univ i)
  have hy' : y = fun i => (q i : ℂ) := funext fun i => (hq' i).symm
  rw [hy', hq q, map_zero]

private theorem aux_lem_13370 {r : ℕ} (b : Fin r → ℂ) {ι : Type} [Fintype ι]
    (f : ι → ℂ) (hf : ∀ i, f i ∈ IntermediateField.adjoin ℚ (Set.range b)) :
    ∃ Q ∈ Algebra.adjoin ℚ (Set.range b), Q ≠ 0 ∧
      ∀ i, Q * f i ∈ Algebra.adjoin ℚ (Set.range b) := by
  classical
  have hden : ∀ i, ∃ q ∈ Algebra.adjoin ℚ (Set.range b), q ≠ 0 ∧
      q * f i ∈ Algebra.adjoin ℚ (Set.range b) := by
    intro i
    obtain ⟨u, hu, v, aux_sym_6589, he⟩ := IntermediateField.mem_adjoin_iff_div.mp (hf i)
    by_cases aux_sym_10642 : v = 0
    · refine ⟨1, Subalgebra.one_mem _, one_ne_zero, ?_⟩
      rw [he, aux_sym_10642, div_zero, mul_zero]
      exact Subalgebra.zero_mem _
    · refine ⟨v, aux_sym_6589, aux_sym_10642, ?_⟩
      have hvu : v * (u / v) = u := by field_simp
      rw [he, hvu]
      exact hu
  choose q hq aux_sym_2439 hqf using hden
  refine ⟨∏ i, q i, Subalgebra.prod_mem _ fun i _ => hq i,
    Finset.prod_ne_zero_iff.mpr fun i _ => aux_sym_2439 i, fun i => ?_⟩
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_assoc]
  exact Subalgebra.mul_mem _ (Subalgebra.prod_mem _ fun j _ => hq j) (hqf i)

private theorem complex_sum_ne_zero_of_intermediate_field_lem {r : ℕ} (b : Fin r → ℂ) {κ : Type} [Fintype κ]
    (x : κ → ℂ) (N : ℕ)
    (hfin : FiniteDimensional (aux_sym_7932 b) (IntermediateField.adjoin (aux_sym_7932 b) (Set.range x)))
    (hN : Module.finrank (aux_sym_7932 b) (IntermediateField.adjoin (aux_sym_7932 b) (Set.range x)) ≤ N) :
    ∃ (n : ℕ) (w : Fin n → ℂ) (Q : ℂ) (P : κ → Fin n → Fin n → ℂ) (U : Fin n → ℂ), n ≤ N ∧
      (∀ j, w j ∈ Algebra.adjoin ℚ (Set.range x)) ∧ Q ∈ Algebra.adjoin ℚ (Set.range b) ∧ Q ≠ 0 ∧
      (∀ c i j, P c i j ∈ Algebra.adjoin ℚ (Set.range b)) ∧
      (∀ j, U j ∈ Algebra.adjoin ℚ (Set.range b)) ∧
      (∀ c i, Q * (x c * w i) = ∑ j, P c i j * w j) ∧ Q = ∑ j, U j * w j := by
  classical
  set K0 := IntermediateField.adjoin ℚ (Set.range b) with hK0
  set E := IntermediateField.adjoin K0 (Set.range x) with hE
  set S := Algebra.adjoin ℚ (Set.range x) with hS
  have hSE : ∀ y ∈ S, y ∈ E := by
    intro y hy
    refine Algebra.adjoin_induction (fun z hz => IntermediateField.subset_adjoin _ _ hz)
      (fun q => ?_) (fun _ _ _ _ h1 h2 => E.add_mem h1 h2) (fun _ _ _ _ h1 h2 => E.mul_mem h1 h2) hy
    rw [eq_ratCast]
    exact SubfieldClass.ratCast_mem E q
  let V : Submodule K0 ℂ := Submodule.span K0 (S : Set ℂ)
  have h_step_33882 : V ≤ Subalgebra.toSubmodule E.toSubalgebra :=
    Submodule.span_le.mpr fun y hy => hSE y hy
  have hEfin : FiniteDimensional K0 (Subalgebra.toSubmodule E.toSubalgebra) := hfin
  have h_step_20280 : FiniteDimensional K0 V := Submodule.finiteDimensional_of_le h_step_33882
  have h_step_45425 : Module.finrank K0 V ≤ N :=
    (Submodule.finrank_mono h_step_33882).trans hN
  obtain ⟨t, htS, h_step_26873, hli⟩ := exists_linearIndependent K0 (S : Set ℂ)
  let g : t → V := fun y => ⟨y, Submodule.subset_span (htS y.2)⟩
  have hg : LinearIndependent K0 g := LinearIndependent.of_comp V.subtype hli
  have : Finite t := hg.finite
  let _ : Fintype t := Fintype.ofFinite t
  have hcard : Fintype.card t ≤ N := (hg.fintype_card_le_finrank).trans h_step_45425
  let enum := Fintype.equivFin t
  let w : Fin (Fintype.card t) → ℂ := fun j => (enum.symm j : ℂ)
  have hrange : Set.range w = t := by
    ext y
    constructor
    · rintro ⟨j, rfl⟩
      exact (enum.symm j).2
    · intro hy
      exact ⟨enum ⟨y, hy⟩, by simp [w]⟩
  have h_step_53232 : ∀ j, w j ∈ S := fun j => htS (enum.symm j).2
  have h_step_14838 : ∀ y ∈ S, y ∈ Submodule.span K0 (Set.range w) := by
    intro y hy
    rw [hrange, h_step_26873]
    exact Submodule.subset_span hy
  have hxS : ∀ c, x c ∈ S := fun c => Algebra.subset_adjoin ⟨c, rfl⟩
  choose a ha using fun c i => Submodule.mem_span_range_iff_exists_fun K0 |>.mp
    (h_step_14838 _ (S.mul_mem (hxS c) (h_step_53232 i)))
  obtain ⟨u, hu⟩ := Submodule.mem_span_range_iff_exists_fun K0 |>.mp (h_step_14838 1 S.one_mem)
  obtain ⟨Q, hQ, h_step_17208, hQf⟩ := aux_lem_13370 b
    (Sum.elim (fun p : κ × Fin (Fintype.card t) × Fin (Fintype.card t) => (a p.1 p.2.1 p.2.2 : ℂ))
      (fun j => (u j : ℂ))) (fun i => by cases i <;> simp)
  refine ⟨Fintype.card t, w, Q, fun c i j => Q * a c i j, fun j => Q * u j, hcard,
    fun j => h_step_53232 j, hQ, h_step_17208, fun c i j => hQf (Sum.inl (c, i, j)), fun j => hQf (Sum.inr j),
    fun c i => ?_, ?_⟩
  · rw [← ha c i, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply, mul_assoc]
  · conv_lhs => rw [← mul_one Q, ← hu, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply, mul_assoc]

private theorem subfield_complex_of_submodule_lem {κ : Type} [Fintype κ] (x : κ → ℂ) {n : ℕ} (v : Fin n → ℂ)
    (h1 : (1 : ℂ) ∈ Submodule.span (⊥ : Subfield ℂ) (Set.range v))
    (hmul : ∀ c i, x c * v i ∈ Submodule.span (⊥ : Subfield ℂ) (Set.range v)) :
    AuxNs823 (⊥ : Subfield ℂ) n x := by
  set V := Submodule.span (⊥ : Subfield ℂ) (Set.range v)
  have hxV : ∀ c, ∀ y ∈ V, x c * y ∈ V := by
    intro c y hy
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨i, rfl⟩ := hy; exact hmul c i
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add]; exact V.add_mem ha hb
    | smul r a _ ha => rw [mul_smul_comm]; exact V.smul_mem r ha
  set S := Algebra.adjoin (⊥ : Subfield ℂ) (Set.range x)
  have h_step_52900 : ∀ p ∈ S, ∀ y ∈ V, p * y ∈ V := by
    intro p hp
    induction hp using Algebra.adjoin_induction with
    | mem p hp => obtain ⟨c, rfl⟩ := hp; exact hxV c
    | algebraMap r => intro y hy; rw [← Algebra.smul_def]; exact V.smul_mem r hy
    | add p q _ _ hp hq => intro y hy; rw [add_mul]; exact V.add_mem (hp y hy) (hq y hy)
    | mul p q _ _ hp hq => intro y hy; rw [mul_assoc]; exact hp _ (hq y hy)
  have hle : Subalgebra.toSubmodule S ≤ V := by
    intro p hp
    simpa using h_step_52900 p hp 1 h1
  have : FiniteDimensional (⊥ : Subfield ℂ) V :=
    FiniteDimensional.span_of_finite _ (Set.finite_range v)
  have : FiniteDimensional (⊥ : Subfield ℂ) (Subalgebra.toSubmodule S) :=
    Submodule.finiteDimensional_of_le hle
  have hrank : Module.finrank (⊥ : Subfield ℂ) (Subalgebra.toSubmodule S) ≤ n :=
    (Submodule.finrank_mono hle).trans ((finrank_range_le_card v).trans (by simp))
  have hint : ∀ y ∈ Set.range x, IsIntegral (⊥ : Subfield ℂ) y := fun y hy =>
    IsIntegral.of_mem_of_fg S (Module.Finite.iff_fg.mp inferInstance) y
      (Algebra.subset_adjoin hy)
  refine ⟨IntermediateField.adjoin (⊥ : Subfield ℂ) (Set.range x), ?_, ?_, ?_⟩
  · exact IntermediateField.finiteDimensional_adjoin (fun y hy => hint y hy)
  · rw [← IntermediateField.finrank_eq_finrank_subalgebra,
      IntermediateField.adjoin_toSubalgebra_of_isAlgebraic (fun y hy => (hint y hy).isAlgebraic)]
    exact hrank
  · intro c₀ c
    exact div_mem (IntermediateField.subset_adjoin _ _ ⟨c, rfl⟩)
      (IntermediateField.subset_adjoin _ _ ⟨c₀, rfl⟩)

private theorem alg_hom_eq_of_coeff_lem_3 {κ : Type} (P : MvPolynomial κ ℂ)
    (hP : ∀ m, P.coeff m ∈ aux_sym_4014) : ∃ P' : MvPolynomial κ aux_sym_4014, map (algebraMap aux_sym_4014 ℂ) P' = P := by
  have : P ∈ Set.range (map (algebraMap aux_sym_4014 ℂ) : MvPolynomial κ aux_sym_4014 → MvPolynomial κ ℂ) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨m, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hc
    exact ⟨⟨P.coeff m, hP m⟩, rfl⟩
  exact this

private theorem mem_of_subalgebra_subfield_lem {K : Subfield ℂ} (R : Subalgebra K ℂ) {S : Set ℂ}
    (hS : S ⊆ R) {y : ℂ} (hy : y ∈ Algebra.adjoin ℚ S) : y ∈ R := by
  induction hy using Algebra.adjoin_induction with
  | mem y hy => exact hS hy
  | algebraMap q =>
      have hq : ((q : ℂ)) ∈ K := SubfieldClass.ratCast_mem K q
      have h := R.algebraMap_mem (⟨q, hq⟩ : K)
      convert h using 1
      rw [eq_ratCast]
      rfl
  | add _ _ _ _ h₁ h₂ => exact R.add_mem h₁ h₂
  | mul _ _ _ _ h₁ h₂ => exact R.mul_mem h₁ h₂

end aux_sym_9078.F

open aux_sym_9078.F

theorem aux_sym_9078.F.aux_lem_2894 : aux_sym_9078.F.auxDef_10148 → aux_sym_9078.F.mvpolySubfieldComplexDef := by
  intro h_step_20592 s
  obtain ⟨r, e, b, hb, hbound⟩ := intermediate_field_finrank_le_of_finset_lem_4 s
  refine ⟨e, ?_⟩
  intro κ _ x c₀ d G hx1 aux_sym_8921 hG h_step_48548
  obtain ⟨L, h_step_53480, h_step_30822, hL⟩ := aux_sym_8921
  have hxL : Set.range x ⊆ L := by
    rintro _ ⟨c, rfl⟩
    simpa [hx1] using hL c₀ c
  obtain ⟨hfin, hN⟩ := hbound d L h_step_53480 h_step_30822 _ hxL
  obtain ⟨n, w, Q, P, U, hn, hw, hQ, h_step_17208, hP, hU, hrel, aux_sym_3753⟩ :=
    complex_sum_ne_zero_of_intermediate_field_lem b x (e * d) hfin hN
  let R : Subalgebra aux_sym_4014 ℂ := Algebra.adjoin aux_sym_4014 (Set.range b ∪ Set.range x)
  have h_step_25814 : ∀ i, b i ∈ R := fun i => Algebra.subset_adjoin (Or.inl ⟨i, rfl⟩)
  have hxR : ∀ c, x c ∈ R := fun c => Algebra.subset_adjoin (Or.inr ⟨c, rfl⟩)
  have hbx : ∀ y ∈ Algebra.adjoin ℚ (Set.range b), y ∈ R := fun y hy =>
    mem_of_subalgebra_subfield_lem R (by rintro _ ⟨i, rfl⟩; exact h_step_25814 i) hy
  have hxx : ∀ y ∈ Algebra.adjoin ℚ (Set.range x), y ∈ R := fun y hy =>
    mem_of_subalgebra_subfield_lem R (by rintro _ ⟨c, rfl⟩; exact hxR c) hy
  let h_step_33566 : Fin r → R := fun i => ⟨b i, h_step_25814 i⟩
  let xR : κ → R := fun c => ⟨x c, hxR c⟩
  let _ : Algebra (MvPolynomial (Fin r) aux_sym_4014) R := (aeval h_step_33566).toRingHom.toAlgebra
  have h_step_54322 : ∀ p, (algebraMap (MvPolynomial (Fin r) aux_sym_4014) R p : ℂ) = aeval b p := fun p =>
    MvPolynomial.comp_aeval_apply h_step_33566 R.val p
  have h_step_31723 : ∀ q : aux_sym_4014, algebraMap aux_sym_4014 R q = algebraMap (MvPolynomial (Fin r) aux_sym_4014) R (C q) :=
    fun q => ((aeval h_step_33566).commutes q).symm
  have : IsScalarTower aux_sym_4014 (MvPolynomial (Fin r) aux_sym_4014) R := IsScalarTower.of_algebraMap_eq h_step_31723
  have : Algebra.FiniteType aux_sym_4014 R := by
    rw [← Subalgebra.fg_iff_finiteType]
    exact ⟨Finset.univ.image b ∪ Finset.univ.image x, by simp [R]⟩
  have : Algebra.FiniteType (MvPolynomial (Fin r) aux_sym_4014) R :=
    Algebra.FiniteType.of_restrictScalars_finiteType aux_sym_4014 _ R
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin r) aux_sym_4014) R) := by
    intro p p' hpp
    apply of_complex_lem_434 hb
    change aeval b p = aeval b p'
    rw [← h_step_54322, ← h_step_54322, hpp]
  have aux_sym_1515 : ∀ p' : MvPolynomial κ aux_sym_4014,
      ((aeval xR p' : R) : ℂ) = eval x (map (algebraMap aux_sym_4014 ℂ) p') := fun p' => by
    rw [MvPolynomial.eval_map]
    exact MvPolynomial.comp_aeval_apply xR R.val p'
  obtain ⟨G', rfl⟩ := alg_hom_eq_of_coeff_lem_3 G hG
  let aux_sym_447 : R := ⟨Q, hbx Q hQ⟩
  have hh : aeval xR G' * aux_sym_447 ≠ 0 := by
    intro h0
    have h1 := congrArg (fun y : R => (y : ℂ)) h0
    simp only [Subalgebra.coe_mul, ZeroMemClass.coe_zero, aux_sym_1515] at h1
    exact mul_ne_zero h_step_48548 h_step_17208 h1
  obtain ⟨D, hD0, hD⟩ := h_step_20592 (MvPolynomial (Fin r) aux_sym_4014) R hinj _ hh
  obtain ⟨q, hq⟩ := complex_eval_ne_zero_of_mvpoly_lem_6 (map (algebraMap aux_sym_4014 ℂ) D)
    (by simpa using (MvPolynomial.map_injective _ (algebraMap aux_sym_4014 ℂ).injective).ne hD0)
  let φ : MvPolynomial (Fin r) aux_sym_4014 →+* ℂ := eval₂Hom (algebraMap aux_sym_4014 ℂ) (fun i => (q i : ℂ))
  have h_step_11639 : φ D ≠ 0 := by
    rw [MvPolynomial.eval_map] at hq
    exact hq
  obtain ⟨ψ, h_step_31336, hψ⟩ := hD ℂ φ h_step_11639
  have h_step_4291 : ψ.comp (algebraMap aux_sym_4014 R) = algebraMap aux_sym_4014 ℂ := by
    ext a
    rw [RingHom.comp_apply, h_step_31723, hψ]
    simp [φ]
  let x' : κ → ℂ := fun c => ψ (xR c)
  have h_step_36554 : ∀ p' : MvPolynomial κ aux_sym_4014, ψ (aeval xR p') = eval x' (map (algebraMap aux_sym_4014 ℂ) p') :=
    fun p' => by
      rw [MvPolynomial.eval_map, MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left, h_step_4291]
      rfl
  have h_step_19287 : ∀ y (hy : y ∈ Algebra.adjoin ℚ (Set.range b)),
      ψ ⟨y, hbx y hy⟩ ∈ (⊥ : Subfield ℂ) := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem y hy =>
        obtain ⟨i, rfl⟩ := hy
        have e₁ : (⟨b i, hbx _ (Algebra.subset_adjoin ⟨i, rfl⟩)⟩ : R) =
            algebraMap (MvPolynomial (Fin r) aux_sym_4014) R (X i) := by
          apply Subtype.ext
          rw [h_step_54322]
          simp
        rw [e₁, hψ]
        simp [φ]
    | algebraMap a =>
        have ha : ((a : ℂ)) ∈ aux_sym_4014 := SubfieldClass.ratCast_mem aux_sym_4014 a
        have e₁ : (⟨algebraMap ℚ ℂ a, hbx _ (Subalgebra.algebraMap_mem _ a)⟩ : R) =
            algebraMap aux_sym_4014 R ⟨a, ha⟩ := Subtype.ext (by simp; rfl)
        rw [e₁, ← RingHom.comp_apply, h_step_4291]
        exact SubfieldClass.ratCast_mem (⊥ : Subfield ℂ) a
    | add y z hy hz ihy ihz =>
        have e₁ : (⟨y + z, hbx _ (Subalgebra.add_mem _ hy hz)⟩ : R) =
            ⟨y, hbx y hy⟩ + ⟨z, hbx z hz⟩ := rfl
        rw [e₁, map_add]
        exact add_mem ihy ihz
    | mul y z hy hz ihy ihz =>
        have e₁ : (⟨y * z, hbx _ (Subalgebra.mul_mem _ hy hz)⟩ : R) =
            ⟨y, hbx y hy⟩ * ⟨z, hbx z hz⟩ := rfl
        rw [e₁, map_mul]
        exact mul_mem ihy ihz
  have h_step_45871 : ψ aux_sym_447 ≠ 0 := by
    intro h0
    apply h_step_31336
    rw [map_mul, h0, mul_zero]
  let v : Fin n → ℂ := fun j => ψ ⟨w j, hxx _ (hw j)⟩
  have h_step_26873 : ∀ a : Fin n → ℂ, (∀ j, a j ∈ (⊥ : Subfield ℂ)) →
      ∑ j, a j * v j ∈ Submodule.span (⊥ : Subfield ℂ) (Set.range v) := by
    intro a ha
    refine Submodule.sum_mem _ fun j _ => ?_
    have h₁ := Submodule.smul_mem (Submodule.span (⊥ : Subfield ℂ) (Set.range v))
      (⟨a j, ha j⟩ : (⊥ : Subfield ℂ)) (Submodule.subset_span ⟨j, rfl⟩)
    simpa [Subfield.smul_def] using h₁
  have h_step_23509 : ∀ (z : ℂ) (a : Fin n → ℂ), ψ aux_sym_447 * z = ∑ j, a j * v j →
      z = ∑ j, a j / ψ aux_sym_447 * v j := by
    intro z a hz
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div, ← hz, mul_div_cancel_left₀ _ h_step_45871]
  have hmul : ∀ c i, x' c * v i ∈ Submodule.span (⊥ : Subfield ℂ) (Set.range v) := by
    intro c i
    have e₁ : aux_sym_447 * (xR c * ⟨w i, hxx _ (hw i)⟩) =
        ∑ j, (⟨P c i j, hbx _ (hP c i j)⟩ : R) * ⟨w j, hxx _ (hw j)⟩ := by
      apply Subtype.ext
      simpa using hrel c i
    have e₂ := congrArg ψ e₁
    simp only [map_mul, map_sum] at e₂
    rw [h_step_23509 _ _ e₂]
    exact h_step_26873 _ fun j => div_mem (h_step_19287 _ (hP c i j)) (h_step_19287 Q hQ)
  have h_step_12345 : (1 : ℂ) ∈ Submodule.span (⊥ : Subfield ℂ) (Set.range v) := by
    have e₁ : aux_sym_447 * 1 = ∑ j, (⟨U j, hbx _ (hU j)⟩ : R) * ⟨w j, hxx _ (hw j)⟩ := by
      apply Subtype.ext
      simpa using aux_sym_3753
    have e₂ := congrArg ψ e₁
    simp only [map_mul, map_sum, map_one] at e₂
    rw [h_step_23509 _ _ e₂]
    exact h_step_26873 _ fun j => div_mem (h_step_19287 _ (hU j)) (h_step_19287 Q hQ)
  refine ⟨x', ?_, ?_, ?_⟩
  · rw [MvPolynomial.mem_zeroLocus_iff]
    intro p hp
    have hle : mvpolyIdealComplexDef_8 aux_sym_4014 x ≤ RingHom.ker (eval x') := by
      refine Ideal.span_le.mpr ?_
      rintro p ⟨hpc, hp0⟩
      obtain ⟨p', rfl⟩ := alg_hom_eq_of_coeff_lem_3 p hpc
      rw [SetLike.mem_coe, RingHom.mem_ker, ← h_step_36554]
      have h₀ : aeval xR p' = 0 := Subtype.ext (by rw [aux_sym_1515]; exact hp0)
      rw [h₀, map_zero]
    simpa using hle hp
  · rw [← h_step_36554]
    intro h0
    apply h_step_31336
    rw [map_mul, h0, zero_mul]
  · obtain ⟨L', h₁, h₂, h₃⟩ := subfield_complex_of_submodule_lem x' v h_step_12345 hmul
    exact ⟨L', h₁, h₂.trans hn, h₃⟩
