import Proofs.MvPolynomial.MvpolyPolyFinrank14

open MvPolynomial Finsupp
noncomputable section
namespace aux_sym_5167.aux_sym_9444

section Graded

variable (K : Type) {O : Type} [Field K] [CommRing O] [Algebra K O]

private def polyLinearMapDef_8 (k : ℕ) : O →ₗ[K] Polynomial O :=
  (Polynomial.monomial k).restrictScalars K

private lemma poly_eq_lem_23 (k : ℕ) (u : O) :
    polyLinearMapDef_8 K k u = Polynomial.monomial k u := rfl

variable {K}

private lemma aux_eq_lem_14709 (a b : ℕ) (x y : O) :
    polyLinearMapDef_8 K (a + b) (x * y) = polyLinearMapDef_8 K a x * polyLinearMapDef_8 K b y := by
  simp [poly_eq_lem_23, Polynomial.monomial_mul_monomial]

private lemma eq_of_submodule_lem_36 (a b : ℕ) (P Q : Submodule K O) :
    (P * Q).map (polyLinearMapDef_8 K (a + b)) = P.map (polyLinearMapDef_8 K a) * Q.map (polyLinearMapDef_8 K b) := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap, Submodule.mul_le]
    intro x hx y hy
    rw [Submodule.mem_comap, aux_eq_lem_14709]
    exact Submodule.mul_mem_mul (Submodule.mem_map_of_mem hx) (Submodule.mem_map_of_mem hy)
  · rw [Submodule.mul_le]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [← aux_eq_lem_14709]
    exact Submodule.mem_map_of_mem (Submodule.mul_mem_mul hx hy)

private lemma eq_of_submodule_lem_47 (U : Submodule K O) (k : ℕ) :
    U.map (polyLinearMapDef_8 K 1) ^ k = (U ^ k).map (polyLinearMapDef_8 K k) := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, Submodule.one_eq_span, Submodule.one_eq_span, Submodule.map_span,
      Set.image_singleton]
    simp [poly_eq_lem_23]
  | succ k ih => rw [pow_succ, pow_succ, ih, eq_of_submodule_lem_36]

private lemma coeff_eq_zero_of_poly_submodule_lem (U : Submodule K O) (s : ℕ) {z : Polynomial O}
    (hz : z ∈ ⨆ j ≤ s, U.map (polyLinearMapDef_8 K 1) ^ j) : z.coeff (s + 1) = 0 := by
  have hle : (⨆ j ≤ s, U.map (polyLinearMapDef_8 K 1) ^ j) ≤
      LinearMap.ker ((Polynomial.lcoeff O (s + 1)).restrictScalars K) := by
    refine iSup₂_le fun j hj => ?_
    rw [eq_of_submodule_lem_47, Submodule.map_le_iff_le_comap]
    intro x _
    simp only [Submodule.mem_comap, LinearMap.mem_ker, LinearMap.restrictScalars_apply,
      Polynomial.lcoeff_apply, poly_eq_lem_23, Polynomial.coeff_monomial]
    simp [show j ≠ s + 1 by omega]
  simpa using hle hz

end Graded

theorem aux_lem_12396 : AuxNs5061 := by
  intro hP hN σ K _ _ _ J
  classical
  obtain ⟨S, hS⟩ := (IsNoetherian.noetherian J : J.FG)
  let U : Submodule K (MvPolynomial σ K) := Submodule.span K (S : Set (MvPolynomial σ K))
  let V : Submodule K (Polynomial (MvPolynomial σ K)) := U.map (polyLinearMapDef_8 K 1)
  have h_step_22893 : V.FG := (Submodule.fg_span S.finite_toSet).map _
  obtain ⟨V', s, h_step_29783, h_step_40361, -, aux_sym_5406⟩ := hN K K (Polynomial (MvPolynomial σ K))
    (Polynomial (MvPolynomial σ K)) (Fintype.card σ + 1) V 0 (hP K σ) h_step_22893 (by rw [Submodule.map_zero]; simp)
  simp only [Submodule.span_eq] at aux_sym_5406
  have hinj : Function.Injective (polyLinearMapDef_8 K 1 : MvPolynomial σ K → Polynomial (MvPolynomial σ K)) :=
    Polynomial.monomial_injective 1
  set U' := V'.comap (polyLinearMapDef_8 K 1)
  have h_step_21427 : U'.map (polyLinearMapDef_8 K 1) = V' :=
    Submodule.map_comap_eq_of_le (h_step_29783.trans (LinearMap.map_le_range (f := polyLinearMapDef_8 K 1)))
  have h_step_46941 : U' ≤ U := by
    intro x hx
    obtain ⟨y, hy, hyx⟩ := h_step_29783 (Submodule.mem_comap.mp hx)
    rwa [← hinj hyx]
  have hrank : Module.finrank K U' ≤ Fintype.card σ + 1 := by
    rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj U'), h_step_21427]
    exact h_step_40361
  have key : U ^ (s + 1) ≤ U' * U ^ s := by
    intro u hu
    have h1 : polyLinearMapDef_8 K (s + 1) u ∈ V ^ (s + 1) := by
      rw [eq_of_submodule_lem_47]; exact Submodule.mem_map_of_mem hu
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.mp (aux_sym_5406 h1)
    rw [← h_step_21427, eq_of_submodule_lem_47, ← eq_of_submodule_lem_36] at hy
    obtain ⟨w, hw, rfl⟩ := hy
    have h_step_18726 := coeff_eq_zero_of_poly_submodule_lem U s hz
    have hc : w = u := by
      have := congrArg (fun q : Polynomial (MvPolynomial σ K) => q.coeff (s + 1)) hyz
      simpa [poly_eq_lem_23, Polynomial.coeff_monomial, h_step_18726, add_comm 1 s] using this
    rw [← hc]
    exact hw
  have h_step_25556 : ∀ j, U ^ (s + j) ≤ U' ^ j * U ^ s := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      calc U ^ (s + (j + 1)) = U ^ (s + j) * U := by rw [← add_assoc, pow_succ]
        _ ≤ U' ^ j * U ^ s * U := mul_le_mul' ih le_rfl
        _ = U' ^ j * U ^ (s + 1) := by rw [mul_assoc, pow_succ]
        _ ≤ U' ^ j * (U' * U ^ s) := mul_le_mul' le_rfl key
        _ = U' ^ (j + 1) * U ^ s := by rw [pow_succ, mul_assoc]
  have : FiniteDimensional K U := FiniteDimensional.span_finset K S
  have : FiniteDimensional K U' := Submodule.finiteDimensional_of_le h_step_46941
  let b := Module.finBasis K U'
  let g : Fin (Fintype.card σ + 1) → MvPolynomial σ K := fun i =>
    if h : (i : ℕ) < Module.finrank K U' then (b ⟨i, h⟩ : MvPolynomial σ K) else 0
  have hg : ∀ i, g i ∈ U' := by
    intro i
    simp only [g]
    split_ifs
    · exact (b _).2
    · exact zero_mem _
  set I := Ideal.span (Set.range g)
  have h_step_33079 : U' ≤ I.restrictScalars K := by
    intro x hx
    have hx' : x = ∑ i, b.repr ⟨x, hx⟩ i • (b i : MvPolynomial σ K) := by
      have := congrArg U'.subtype (b.sum_repr ⟨x, hx⟩)
      rw [map_sum] at this
      simpa using this.symm
    rw [hx']
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_
    refine Ideal.subset_span ⟨⟨i, lt_of_lt_of_le i.2 hrank⟩, ?_⟩
    simp [g, i.2]
  have h_step_53209 : ∀ j, U' ^ j ≤ (I ^ j).restrictScalars K := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, pow_succ]
      exact Submodule.mul_le.mpr fun x hx y hy => Ideal.mul_mem_mul (ih hx) (h_step_33079 hy)
  have h_step_9611 : U ≤ J.restrictScalars K :=
    Submodule.span_le.mpr fun x hx => hS ▸ Ideal.subset_span hx
  have h_step_4137 : J ≤ Ideal.span (↑U : Set (MvPolynomial σ K)) := by
    rw [← hS]
    exact Ideal.span_mono (Submodule.subset_span : (S : Set (MvPolynomial σ K)) ⊆ U)
  have h_step_41093 : ∀ n, J ^ n ≤ Ideal.span (↑(U ^ n) : Set (MvPolynomial σ K)) := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero, Ideal.one_eq_top, top_le_iff, Ideal.eq_top_iff_one]
      exact Ideal.subset_span (Submodule.one_le.mp le_rfl)
    | succ n ih =>
      rw [pow_succ]
      refine (Ideal.mul_mono ih h_step_4137).trans ?_
      rw [Ideal.span_mul_span, pow_succ]
      exact Ideal.span_mono (Submodule.mul_subset_mul _ _)
  refine ⟨g, s, fun i => h_step_9611 (h_step_46941 (hg i)), fun j => (h_step_41093 (s + j)).trans (Ideal.span_le.mpr ?_)⟩
  intro x hx
  have hfin : U' ^ j * U ^ s ≤ (I ^ j).restrictScalars K :=
    Submodule.mul_le.mpr fun y hy z _ => Ideal.mul_mem_right z _ (h_step_53209 j hy)
  exact hfin (h_step_25556 j hx)

end aux_sym_5167.aux_sym_9444
