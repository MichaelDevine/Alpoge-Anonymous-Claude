import Proofs.ArtinGalois.ArtinGaloisNs3042MvpolyPolyNe
import Proofs.ArtinGalois.ArtinGaloisNs3042MatrixLinearNs384
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs3042
open MvPolynomial IntermediateField PolynomialRingsNs Pointwise Classical
noncomputable section
variable {κ Φ L σ ι : Type} [Field κ] [Field Φ] [Field L] [Algebra κ Φ]

structure CoreArithmeticOneNs [Fintype σ] [Fintype ι] (j : Φ →+* L) (π : σ → ι) (x : σ → Φ) (lam : σ → L) : Prop where
  rel : ∀ i, ∑ s with π s = i, lam s * j (x s) = 0
  gen : Subfield.closure (Set.range j ∪ Set.range lam) = ⊤
  trdeg : Algebra.trdeg j.fieldRange L + Fintype.card ι = Fintype.card σ

def IsFinrankAbsExistsPred (κ : Type) {Φ : Type} [Field κ] [Field Φ] [Algebra κ Φ] (l : List (Finset Φ)) : ℕ :=
  if Algebra.trdeg κ Φ = l.length ∧ ∀ c ∈ l, MatrixLinearNs384 c then sSup {N | ∃ (L : Type) (_ : Field L) (_ : Algebra κ L) (j : Φ →ₐ[κ] L)
    (lam : (Σ i : Fin l.length, l.get i) → L), CoreArithmeticOneNs j.toRingHom Sigma.fst (fun s => (s.2 : Φ)) lam ∧
      Module.finrank (adjoin κ (Set.range lam)) L = N} else 0

def wt (l : List (Finset Φ)) (v : Place κ Φ) : ℕ := IsFinrankAbsExistsPred κ (l.map (artinGaloisDef_974 v))

theorem matrix_linear_exists_lem_806 (v : Place κ Φ) (a : Finset Φ) : a.sup v.val ≤ WithZero.exp (artin_galois_exists_lem_16 v a) := by
  by_cases h : a.sup v.val = 0
  · rw [h]; exact zero_le
  · rw [artin_galois_exists_lem_16, WithZero.exp_log h]

theorem matrix_linear_exists_lem_1312 (v : Place κ Φ) {a : Finset Φ} (h : MatrixLinearNs384 a) :
    ∃ x ∈ a, x ≠ 0 ∧ a.sup v.val = v.val x := by
  obtain ⟨y, hy, hy0⟩ := h
  obtain ⟨x, hx, hxe⟩ := Finset.exists_mem_eq_sup a ⟨y, hy⟩ v.val
  refine ⟨x, hx, ?_, hxe⟩
  rintro rfl
  have : v.val y ≤ a.sup v.val := Finset.le_sup hy
  rw [hxe, map_zero] at this
  exact hy0 ((Valuation.zero_iff _).1 (le_antisymm this zero_le))

theorem submodule_abs_le_lem_40 (v : Place κ Φ) {a : Finset Φ} {x : Φ} (h : x ∈ Submodule.span κ (a : Set Φ)) : v.ArtinGaloisNs3068 x (-artin_galois_exists_lem_16 v a) := by
  induction h using Submodule.span_induction with
  | mem y hy =>
    show v.val y ≤ WithZero.exp (-(-artin_galois_exists_lem_16 v a))
    rw [neg_neg]
    exact le_trans (Finset.le_sup (f := v.val) hy) (matrix_linear_exists_lem_806 v a)
  | zero => exact v.matrix_linear_eq_lem_12404 _
  | add y z _ _ hy hz => exact hy.add hz
  | smul c y _ hy => exact hy.smul c

theorem matrix_linear_exists_lem_1142 (v : Place κ Φ) {a : Finset Φ} (h : MatrixLinearNs384 a) : ∃ x ∈ a, x ≠ 0 ∧ v.nat_deg_exists_lem x = -artin_galois_exists_lem_16 v a := by
  obtain ⟨x, hx, hx0, he⟩ := matrix_linear_exists_lem_1312 v h
  exact ⟨x, hx, hx0, by rw [Place.nat_deg_exists_lem, artin_galois_exists_lem_16, he]⟩

theorem matrix_linear_eq_lem_11712 (v : Place κ Φ) {a b : Finset Φ} (ha : MatrixLinearNs384 a) (hb : MatrixLinearNs384 b) :
    MatrixLinearNs384 (a * b) ∧ artin_galois_exists_lem_16 v (a * b) = artin_galois_exists_lem_16 v a + artin_galois_exists_lem_16 v b := by
  obtain ⟨x, hx, hx0, hxe⟩ := matrix_linear_exists_lem_1312 v ha
  obtain ⟨y, hy, hy0, h_step_hyp_28484⟩ := matrix_linear_exists_lem_1312 v hb
  refine ⟨⟨x * y, Finset.mul_mem_mul hx hy, mul_ne_zero hx0 hy0⟩, ?_⟩
  have hs : (a * b).sup v.val = a.sup v.val * b.sup v.val := by
    apply le_antisymm
    · apply Finset.sup_le
      intro z hz
      obtain ⟨x', hx', y', hy', rfl⟩ := Finset.mem_mul.1 hz
      rw [map_mul]
      exact mul_le_mul' (Finset.le_sup (f := v.val) hx') (Finset.le_sup (f := v.val) hy')
    · rw [hxe, h_step_hyp_28484, ← map_mul]
      exact Finset.le_sup (f := v.val) (Finset.mul_mem_mul hx hy)
  have hxv : v.val x ≠ 0 := by simpa using hx0
  have hyv : v.val y ≠ 0 := by simpa using hy0
  rw [artin_galois_exists_lem_16, artin_galois_exists_lem_16, artin_galois_exists_lem_16, hs, hxe, h_step_hyp_28484, WithZero.log_mul hxv hyv]

theorem abs_eq_lem_1486 (v : Place κ Φ) {a : Finset Φ} (ha : MatrixLinearNs384 a) (n : ℕ) : MatrixLinearNs384 (a ^ n) ∧ artin_galois_exists_lem_16 v (a ^ n) = n * artin_galois_exists_lem_16 v a := by
  induction n with
  | zero =>
    refine ⟨⟨1, by simp, one_ne_zero⟩, ?_⟩
    simp [artin_galois_exists_lem_16, ← Finset.singleton_one]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := matrix_linear_eq_lem_11712 v ih.1 ha
    rw [pow_succ]
    refine ⟨h1, ?_⟩
    rw [h2, ih.2]; push_cast; ring

theorem matrix_linear_eq_lem_370 (v : Place κ Φ) {a : Finset Φ} (ha : MatrixLinearNs384 a) : MatrixLinearNs384 (artinGaloisDef_974 v a) := by
  obtain ⟨x, hx, hx0, hxo⟩ := matrix_linear_exists_lem_1142 v ha
  have hu0 : v.deriv_norm_eventually_lem ^ artin_galois_exists_lem_16 v a ≠ 0 := zpow_ne_zero _ v.artin_galois_ne_zero_lem_320
  have hu : x * v.deriv_norm_eventually_lem ^ artin_galois_exists_lem_16 v a ≠ 0 := mul_ne_zero hx0 hu0
  have h_step_hyp_30152 : v.nat_deg_exists_lem (x * v.deriv_norm_eventually_lem ^ artin_galois_exists_lem_16 v a) = 0 := by
    rw [v.artin_galois_ne_zero_lem_4 hx0 hu0, Place.artin_galois_eq_zero_lem_668, hxo, Place.artin_galois_eq_zero_lem_734]; ring
  have zmodDef_48 : v.val (x * v.deriv_norm_eventually_lem ^ artin_galois_exists_lem_16 v a) = 1 := by
    rw [v.matrix_linear_eq_lem_226 hu, h_step_hyp_30152]; rfl
  have hinv : v.val (x * v.deriv_norm_eventually_lem ^ artin_galois_exists_lem_16 v a)⁻¹ = 1 := by rw [map_inv₀, zmodDef_48, inv_one]
  have hm : x * v.deriv_norm_eventually_lem ^ artin_galois_exists_lem_16 v a ∈ valDef_28 v := (Valuation.mem_valuationSubring_iff _ _).2 zmodDef_48.le
  have hmi : (x * v.deriv_norm_eventually_lem ^ artin_galois_exists_lem_16 v a)⁻¹ ∈ valDef_28 v := (Valuation.mem_valuationSubring_iff _ _).2 hinv.le
  refine ⟨zmodZmodDef v (x * v.deriv_norm_eventually_lem ^ artin_galois_exists_lem_16 v a), Finset.mem_image_of_mem _ hx, ?_⟩
  rw [zmodZmodDef, dif_pos hm]
  intro h0
  rw [IsLocalRing.residue_eq_zero_iff] at h0
  apply (IsLocalRing.mem_maximalIdeal _).1 h0
  exact ⟨⟨⟨_, hm⟩, ⟨_, hmi⟩, Subtype.ext (mul_inv_cancel₀ hu), Subtype.ext (inv_mul_cancel₀ hu)⟩, rfl⟩

theorem mvpoly_poly_ne_zero_lem_116 (E : Subfield L) (μ : σ → L) (x : L)
    (hx : x ∈ Subfield.closure ((E : Set L) ∪ Set.range μ)) :
    ∃ P Q : MvPolynomial σ E, aeval μ Q ≠ 0 ∧ x * aeval μ Q = aeval μ P := by
  rw [Subfield.mem_closure_iff] at hx
  obtain ⟨y, hy, z, hz, rfl⟩ := hx
  have key : ∀ w ∈ Subring.closure ((E : Set L) ∪ Set.range μ),
      ∃ P : MvPolynomial σ E, aeval μ P = w := by
    intro w hw
    have h1 : Subring.closure ((E : Set L) ∪ Set.range μ) =
        (Algebra.adjoin E (Set.range μ)).toSubring := by
      rw [Algebra.adjoin_eq_ring_closure]
      congr 2
      ext t
      constructor
      · intro ht
        exact ⟨⟨t, ht⟩, rfl⟩
      · rintro ⟨a, rfl⟩
        exact a.2
    rw [h1] at hw
    have hw' : w ∈ Algebra.adjoin E (Set.range μ) := hw
    rw [Algebra.adjoin_range_eq_range_aeval] at hw'
    obtain ⟨P, hP⟩ := hw'
    exact ⟨P, hP⟩
  obtain ⟨P, hP⟩ := key y hy
  obtain ⟨Q, hQ⟩ := key z hz
  by_cases h_step_hyp_21172 : z = 0
  · exact ⟨0, 1, by simp, by simp [h_step_hyp_21172]⟩
  · exact ⟨P, Q, by rw [hQ]; exact h_step_hyp_21172, by rw [hQ, hP, div_mul_cancel₀ _ h_step_hyp_21172]⟩

theorem mvpoly_poly_eq_lem_2348 (E : Subfield L) (μ : σ → L) (s : Finset ι) (g : ι → L)
    (hg : ∀ i ∈ s, g i ∈ Subfield.closure ((E : Set L) ∪ Set.range μ)) :
    ∃ D : MvPolynomial σ E, aeval μ D ≠ 0 ∧
      ∀ i ∈ s, ∃ P : MvPolynomial σ E, aeval μ D * g i = aeval μ P := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by simp, fun i hi => by simp at hi⟩
  | insert a s ha ih =>
    obtain ⟨D, hD, hDs⟩ := ih (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    obtain ⟨P, Q, hQ, hPQ⟩ :=
      mvpoly_poly_ne_zero_lem_116 E μ (g a) (hg a (Finset.mem_insert_self a s))
    refine ⟨D * Q, by rw [map_mul]; exact mul_ne_zero hD hQ, fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact ⟨D * P, by rw [map_mul, map_mul, ← hPQ]; ring⟩
    · obtain ⟨R, hR⟩ := hDs i hi
      exact ⟨R * Q, by rw [map_mul, map_mul, ← hR]; ring⟩

theorem matrix_linear_eq_zero_of_mvpoly_poly_lem_28 (E F : Subfield L) (h : E ≤ F) (μ : σ → L)
    (hμ : AlgebraicIndependent F μ) (f : ι → L) (hf : ∀ i, f i ∈ F)
    (hli : LinearIndependent E f) (s : Finset ι) (P : ι → MvPolynomial σ E)
    (hsum : ∑ i ∈ s, aeval μ (P i) * f i = 0) : ∀ i ∈ s, P i = 0 := by
  let φ : E →+* F := Subfield.inclusion h
  let Q : MvPolynomial σ F := ∑ i ∈ s, C (⟨f i, hf i⟩ : F) * map φ (P i)
  have hQ : aeval μ Q = 0 := by
    rw [← hsum]
    simp only [Q, map_sum, map_mul, aeval_C]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm]
    congr 1
    simp only [aeval_def, eval₂_map]
    rfl
  have h_ne_zero_hyp_604 : Q = 0 := hμ (by rw [hQ, map_zero])
  intro i hi
  refine MvPolynomial.ext _ _ fun α => ?_
  have h2 : ∑ j ∈ s, (⟨f j, hf j⟩ : F) * φ ((P j).coeff α) = 0 := by
    have := congrArg (fun q : MvPolynomial σ F => q.coeff α) h_ne_zero_hyp_604
    simpa [Q, coeff_sum, coeff_C_mul, coeff_map] using this
  have h3 := congrArg (fun t : F => (t : L)) h2
  simp only [AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, ZeroMemClass.coe_zero] at h3
  have hc : ∑ j ∈ s, ((P j).coeff α) • f j = 0 := by
    rw [← h3]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, mul_comm]
    rfl
  have := linearIndependent_iff'.mp hli s (fun j => (P j).coeff α) hc i hi
  simpa using this

theorem lin_indep_prop_lem_28 (E F : Subfield L) (h : E ≤ F) (μ : σ → L)
    (hμ : AlgebraicIndependent F μ) (f : ι → L) (hf : ∀ i, f i ∈ F)
    (hli : LinearIndependent E f) :
    LinearIndependent (Subfield.closure ((E : Set L) ∪ Set.range μ)) f := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  obtain ⟨D, hD, hDs⟩ := mvpoly_poly_eq_lem_2348 E μ s (fun j => (g j : L)) (fun j _ => (g j).2)
  choose! P hP using hDs
  have hg' : ∑ j ∈ s, (g j : L) * f j = 0 := by
    rw [← hg]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def]
    rfl
  have hsum : ∑ j ∈ s, aeval μ (P j) * f j = 0 := by
    have h1 : ∑ j ∈ s, aeval μ D * ((g j : L) * f j) = 0 := by
      rw [← Finset.mul_sum, hg', mul_zero]
    rw [← h1]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← mul_assoc, hP j hj]
  have h0 := matrix_linear_eq_zero_of_mvpoly_poly_lem_28 E F h μ hμ f hf hli s P hsum i hi
  have h4 : aeval μ D * (g i : L) = 0 := by rw [hP i hi, h0, map_zero]
  have h5 : (g i : L) = 0 := (mul_eq_zero.mp h4).resolve_left hD
  exact Subtype.ext h5

theorem matrix_linear_mem_of_submodule_lem_198 (K F : Subfield L) (μ : σ → L) (hμK : ∀ s, μ s ∈ K)
    (S : Submodule K L) (hS : FiniteDimensional K S) (h_mem_hyp_3848 : ∀ x ∈ F, x ∈ S) :
    ∀ y ∈ Subfield.closure ((F : Set L) ∪ Set.range μ), y ∈ S := by
  let A := Algebra.adjoin K (F : Set L)
  have h_step_hyp_146 : Subalgebra.toSubmodule A ≤ S := by
    rw [Algebra.adjoin_eq_span]
    have hc : (Submonoid.closure (F : Set L) : Set L) = F :=
      congrArg SetLike.coe (Submonoid.closure_eq F.toSubmonoid)
    rw [hc]
    exact Submodule.span_le.mpr h_mem_hyp_3848
  have hA : FiniteDimensional K (Subalgebra.toSubmodule A) := Submodule.finiteDimensional_of_le h_step_hyp_146
  have hA' : FiniteDimensional K A := hA
  have hinv : ∀ x ∈ A, x⁻¹ ∈ A := fun x hx => by
    have h1 : IsAlgebraic K (⟨x, hx⟩ : A) := Algebra.IsAlgebraic.isAlgebraic _
    obtain ⟨p, hp, hpx⟩ := h1
    refine A.inv_mem_of_algebraic (x := ⟨x, hx⟩) ⟨p, hp, ?_⟩
    have h2 := Polynomial.aeval_algHom_apply A.val (⟨x, hx⟩ : A) p
    rw [hpx, map_zero] at h2
    exact h2
  let artin_galois_le_lem_1810 := A.toIntermediateField hinv
  have hle : Subfield.closure ((F : Set L) ∪ Set.range μ) ≤ artin_galois_le_lem_1810.toSubfield := by
    rw [Subfield.closure_le]
    rintro x (hx | ⟨s, rfl⟩)
    · exact Algebra.subset_adjoin hx
    · exact A.algebraMap_mem (⟨μ s, hμK s⟩ : K)
  intro y hy
  exact h_step_hyp_146 (hle hy)

theorem finrank_eq_lem_28 (E F : Subfield L) (h : E ≤ F) (μ : σ → L) (hμ : AlgebraicIndependent F μ) :
    (Subfield.closure (E ∪ Set.range μ)).relfinrank (Subfield.closure (F ∪ Set.range μ)) = E.relfinrank F := by
  have h_step_hyp_9670 : E ≤ Subfield.closure ((E : Set L) ∪ Set.range μ) :=
    fun x hx => Subfield.subset_closure (Or.inl hx)
  have hKM : Subfield.closure ((E : Set L) ∪ Set.range μ) ≤
      Subfield.closure ((F : Set L) ∪ Set.range μ) :=
    Subfield.closure_mono (Set.union_subset_union_left _ (fun x hx => h hx))
  rw [Subfield.relfinrank_eq_finrank_of_le hKM, Subfield.relfinrank_eq_finrank_of_le h]
  let b := Module.Basis.ofVectorSpace E (Subfield.extendScalars h)
  let f : Module.Basis.ofVectorSpaceIndex E (Subfield.extendScalars h) → L :=
    fun i => ((b i : Subfield.extendScalars h) : L)
  have hf : ∀ i, f i ∈ F := fun i => (b i).2
  have hli : LinearIndependent E f :=
    b.linearIndependent.map' (Subfield.extendScalars h).val.toLinearMap
      (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  have h_lin_indep_hyp_2 := lin_indep_prop_lem_28 E F h μ hμ f hf hli
  let g : Module.Basis.ofVectorSpaceIndex E (Subfield.extendScalars h) →
      Subfield.extendScalars hKM :=
    fun i => ⟨f i, Subfield.subset_closure (Or.inl (hf i))⟩
  have hg : LinearIndependent (Subfield.closure ((E : Set L) ∪ Set.range μ)) g :=
    LinearIndependent.of_comp (Subfield.extendScalars hKM).val.toLinearMap h_lin_indep_hyp_2
  by_cases hfin : Finite (Module.Basis.ofVectorSpaceIndex E (Subfield.extendScalars h))
  · have := Fintype.ofFinite (Module.Basis.ofVectorSpaceIndex E (Subfield.extendScalars h))
    have hS : FiniteDimensional (Subfield.closure ((E : Set L) ∪ Set.range μ))
        (Submodule.span (Subfield.closure ((E : Set L) ∪ Set.range μ)) (Set.range f)) :=
      FiniteDimensional.span_of_finite _ (Set.finite_range f)
    have h_mem_hyp_3848 : ∀ x ∈ F, x ∈ Submodule.span (Subfield.closure ((E : Set L) ∪ Set.range μ))
        (Set.range f) := by
      intro x hx
      have hx' := b.sum_repr ⟨x, hx⟩
      have hx'' := congrArg (fun t : Subfield.extendScalars h => (t : L)) hx'
      simp only [AddSubmonoidClass.coe_finsetSum] at hx''
      rw [← hx'']
      refine Submodule.sum_mem _ fun i _ => ?_
      have hm : (((b.repr ⟨x, hx⟩ i) • b i : Subfield.extendScalars h) : L) =
          (⟨(b.repr ⟨x, hx⟩ i : L), h_step_hyp_9670 (b.repr ⟨x, hx⟩ i).2⟩ :
            Subfield.closure ((E : Set L) ∪ Set.range μ)) • f i := by
        rw [Algebra.smul_def, Algebra.smul_def]
        rfl
      rw [hm]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    have h_mem_hyp_2074 := matrix_linear_mem_of_submodule_lem_198 (Subfield.closure ((E : Set L) ∪ Set.range μ)) F μ
      (fun s => Subfield.subset_closure (Or.inr ⟨s, rfl⟩)) _ hS h_mem_hyp_3848
    have hle : Subalgebra.toSubmodule (Subfield.extendScalars hKM).toSubalgebra ≤
        Submodule.span (Subfield.closure ((E : Set L) ∪ Set.range μ)) (Set.range f) :=
      fun y hy => h_mem_hyp_2074 y hy
    have hM : FiniteDimensional (Subfield.closure ((E : Set L) ∪ Set.range μ))
        (Subalgebra.toSubmodule (Subfield.extendScalars hKM).toSubalgebra) :=
      Submodule.finiteDimensional_of_le hle
    have hM' : FiniteDimensional (Subfield.closure ((E : Set L) ∪ Set.range μ))
        (Subfield.extendScalars hKM) := hM
    apply le_antisymm
    · calc Module.finrank _ (Subfield.extendScalars hKM)
          = Module.finrank (Subfield.closure ((E : Set L) ∪ Set.range μ))
              (Subalgebra.toSubmodule (Subfield.extendScalars hKM).toSubalgebra) := rfl
        _ ≤ Module.finrank (Subfield.closure ((E : Set L) ∪ Set.range μ))
              (Submodule.span (Subfield.closure ((E : Set L) ∪ Set.range μ)) (Set.range f)) :=
            Submodule.finrank_mono hle
        _ ≤ Fintype.card (Module.Basis.ofVectorSpaceIndex E (Subfield.extendScalars h)) :=
            finrank_range_le_card f
        _ = Module.finrank E (Subfield.extendScalars h) := (Module.finrank_eq_card_basis b).symm
    · rw [Module.finrank_eq_card_basis b]
      exact hg.fintype_card_le_finrank
  · have h1 : ¬ Module.Finite E (Subfield.extendScalars h) :=
      fun hh => hfin (Module.Finite.finite_basis b)
    have h2 : ¬ Module.Finite (Subfield.closure ((E : Set L) ∪ Set.range μ))
        (Subfield.extendScalars hKM) := fun hh => hfin hg.finite
    rw [Module.finrank_of_not_finite h1, Module.finrank_of_not_finite h2]
theorem matrix_linear_eq_lem_362 {F ι Γ Γ' : Type} [Field F] [LinearOrderedCommGroupWithZero Γ]
    [LinearOrderedCommGroupWithZero Γ'] (v : Valuation F Γ) (w : Valuation F Γ') (h : v.IsEquiv w)
    (s : Finset ι) (f : ι → F) : ∃ c : F, (s.sup fun i => v (f i)) = v c ∧ (s.sup fun i => w (f i)) = w c := by
  classical
  rcases s.eq_empty_or_nonempty with hs | hs
  · refine ⟨0, ?_, ?_⟩
    · rw [hs, Finset.sup_empty, map_zero]; exact le_antisymm bot_le zero_le
    · rw [hs, Finset.sup_empty, map_zero]; exact le_antisymm bot_le zero_le
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image s (fun i => v (f i)) hs
  refine ⟨f i, le_antisymm (Finset.sup_le hmax) (Finset.le_sup (f := fun i => v (f i)) hi),
    le_antisymm (Finset.sup_le fun j hj => (h (f j) (f i)).mp (hmax j hj))
      (Finset.le_sup (f := fun i => w (f i)) hi)⟩
theorem artin_galois_eq_of_mvpoly_poly_lem_312 (O : ValuationSubring Φ) (P Q : MvPolynomial σ Φ) :
    ((P * Q).support.sup fun α => O.valuation ((P * Q).coeff α)) =
      (P.support.sup fun α => O.valuation (P.coeff α)) * Q.support.sup fun α => O.valuation (Q.coeff α) := by
  classical
  let L := FractionRing (MvPolynomial σ Φ)
  let x : σ → L := fun s => algebraMap (MvPolynomial σ Φ) L (X s)
  have hx : AlgebraicIndependent Φ x :=
    (MvPolynomial.algebraicIndependent_X _ _ : AlgebraicIndependent Φ (X : σ → MvPolynomial σ Φ)).map'
      (f := IsScalarTower.toAlgHom Φ (MvPolynomial σ Φ) L) (IsFractionRing.injective _ _)
  obtain ⟨O', hcomap, h_eq_hyp_4800⟩ := sum_eq_lem_2034 O x hx
  let w : Valuation Φ O'.ValueGroup := O'.valuation.comap (algebraMap Φ L)
  have hw : ∀ a, w a = O'.valuation (algebraMap Φ L a) := fun a => rfl
  have heq : O.valuation.IsEquiv w := by
    apply Valuation.isEquiv_of_val_le_one
    intro a
    rw [O.valuation_le_one_iff, hw, O'.valuation_le_one_iff, ← ValuationSubring.mem_comap, hcomap]
  obtain ⟨c1, h_eq_hyp_9214, h_norm_lt_hyp_72⟩ := matrix_linear_eq_lem_362 O.valuation w heq (P * Q).support (P * Q).coeff
  obtain ⟨c2, val_fld_1784, h_le_hyp_3960⟩ := matrix_linear_eq_lem_362 O.valuation w heq P.support P.coeff
  obtain ⟨matrix_linear_eq_lem_12938, h_step_hyp_49828, h_eq_hyp_3250⟩ := matrix_linear_eq_lem_362 O.valuation w heq Q.support Q.coeff
  rw [h_eq_hyp_9214, val_fld_1784, h_step_hyp_49828, ← map_mul, heq.eq_iff, map_mul, ← h_norm_lt_hyp_72, ← h_le_hyp_3960, ← h_eq_hyp_3250]
  simp only [hw]
  rw [← h_eq_hyp_4800, ← h_eq_hyp_4800, ← h_eq_hyp_4800, map_mul, map_mul]
theorem matrix_linear_eq_lem_4930 (v : Place κ Φ) (x : valDef_28 v) (h : IsLocalRing.residue (valDef_28 v) x ≠ 0) :
    v.val (x : Φ) = 1 := by
  have hx : v.val (x : Φ) ≤ 1 := x.2
  refine le_antisymm hx (not_lt.1 fun hlt => h ?_)
  rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  rintro ⟨u, rfl⟩
  have h1 : ((u : valDef_28 v) : Φ) * ((u⁻¹ : (valDef_28 v)ˣ) : valDef_28 v) = 1 := by
    rw [← Subring.coe_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]; rfl
  have h2 : v.val (((u⁻¹ : (valDef_28 v)ˣ) : valDef_28 v) : Φ) ≤ 1 := ((u⁻¹ : (valDef_28 v)ˣ) : valDef_28 v).2
  have h3 := congrArg v.val h1
  rw [map_mul, map_one] at h3
  have : v.val ((u : valDef_28 v) : Φ) * v.val (((u⁻¹ : (valDef_28 v)ˣ) : valDef_28 v) : Φ) < 1 :=
    lt_of_le_of_lt (mul_le_of_le_one_right' h2) hlt
  rw [h3] at this
  exact lt_irrefl _ this

theorem matrix_linear_eq_lem_13960 (v : Place κ Φ) {ι : Type} (x : ι → valDef_28 v)
    (hx : AlgebraicIndependent κ fun i => IsLocalRing.residue (valDef_28 v) (x i)) :
    AlgebraicIndependent κ fun o : Option ι => o.elim v.deriv_norm_eventually_lem fun i => (x i : Φ) := by
  let φ : MvPolynomial ι κ →+* valDef_28 v := eval₂Hom ((algebraMap κ Φ).codRestrict (valDef_28 v) (artin_galois_mem_lem_718 v)) x
  have hA : ∀ Q : MvPolynomial ι κ, ((φ Q : valDef_28 v) : Φ) = aeval (fun i => (x i : Φ)) Q := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C a => simp [φ]
    | add p q hp hq => rw [map_add, map_add, ← hp, ← hq]; rfl
    | mul_X p i hp =>
      rw [map_mul, map_mul, ← hp, aeval_X]
      exact congrArg₂ (· * ·) rfl (by simp [φ])
  have hB : ∀ Q : MvPolynomial ι κ, IsLocalRing.residue (valDef_28 v) (φ Q) =
      aeval (fun i => IsLocalRing.residue (valDef_28 v) (x i)) Q := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C a => simp only [φ, coe_eval₂Hom, eval₂_C, aeval_C]; rfl
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => simp only [map_mul, hp, φ, eval₂Hom_X', aeval_X]
  have hC : ∀ y ∈ Algebra.adjoin κ (Set.range fun i => (x i : Φ)), v.val y ≤ 1 ∧ (y ≠ 0 → v.val y = 1) := by
    intro y hy
    rw [Algebra.adjoin_range_eq_range_aeval] at hy
    obtain ⟨Q, rfl⟩ := hy
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [← hA Q]
    refine ⟨(φ Q).2, fun coeff_ne_zero_of_val_lem => matrix_linear_eq_lem_4930 v _ fun h0 => coeff_ne_zero_of_val_lem ?_⟩
    rw [hB] at h0
    rw [algebraicIndependent_iff.1 hx Q h0, map_zero]; rfl
  refine AlgebraicIndependent.option_iff.2 ⟨algebraicIndependent_iff.2 fun Q hQ => ?_, ?_⟩
  · apply algebraicIndependent_iff.1 hx Q
    rw [← hB, ← hA] at *
    have : φ Q = 0 := Subtype.ext hQ
    rw [this, map_zero]
  rw [transcendental_iff]
  have hu : v.val v.deriv_norm_eventually_lem < 1 := by
    rw [v.artin_galois_ne_zero_lem_228, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  have hD : ∀ p : Polynomial (Algebra.adjoin κ (Set.range fun i => (x i : Φ))),
      v.val (Polynomial.aeval v.deriv_norm_eventually_lem p) ≤ 1 := by
    intro p
    rw [Polynomial.aeval_eq_sum_range]
    refine Valuation.map_sum_le _ fun i _ => ?_
    rw [Subalgebra.smul_def, smul_eq_mul, map_mul, map_pow]
    exact mul_le_one' (hC _ (p.coeff i).2).1 (pow_le_one' hu.le _)
  have key : ∀ n, ∀ p : Polynomial (Algebra.adjoin κ (Set.range fun i => (x i : Φ))),
      p.natDegree = n → Polynomial.aeval v.deriv_norm_eventually_lem p = 0 → p = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro p hn hp
    by_contra coeff_ne_zero_of_val_lem
    have e := Polynomial.divX_mul_X_add p
    have hp' : Polynomial.aeval v.deriv_norm_eventually_lem p =
        Polynomial.aeval v.deriv_norm_eventually_lem p.divX * v.deriv_norm_eventually_lem + ((p.coeff 0 : Algebra.adjoin κ (Set.range fun i => (x i : Φ))) : Φ) := by
      conv_lhs => rw [← e]
      simp
    by_cases hc : p.coeff 0 = 0
    · have h0 : Polynomial.aeval v.deriv_norm_eventually_lem p.divX = 0 := by
        rw [hp', hc] at hp
        simpa [v.artin_galois_ne_zero_lem_320] using hp
      have IsPolyCoeffNatDegLePred6 : p.natDegree ≠ 0 := fun h =>
        coeff_ne_zero_of_val_lem (by rw [Polynomial.eq_C_of_natDegree_eq_zero h, hc, map_zero])
      have h2 := ih (p.natDegree - 1) (by omega) p.divX
        Polynomial.natDegree_divX_eq_natDegree_tsub_one h0
      apply coeff_ne_zero_of_val_lem
      rw [← e, h2, hc]
      simp
    · have h_step_hyp_11710 : ((p.coeff 0 : Algebra.adjoin κ (Set.range fun i => (x i : Φ))) : Φ) ≠ 0 :=
        fun h => hc (by exact_mod_cast h)
      have h1 := (hC _ (p.coeff 0).2).2 h_step_hyp_11710
      have hlt : v.val (Polynomial.aeval v.deriv_norm_eventually_lem p.divX * v.deriv_norm_eventually_lem) <
          v.val ((p.coeff 0 : Algebra.adjoin κ (Set.range fun i => (x i : Φ))) : Φ) := by
        rw [h1, map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' (hD _)) hu
      have h3 := congrArg v.val hp
      rw [hp', add_comm, v.val.map_add_eq_of_lt_left hlt, h1, map_zero] at h3
      exact one_ne_zero h3
  exact fun p hp => key _ p rfl hp

theorem matrix_linear_le_lem_78 (v : Place κ Φ) : Algebra.trdeg κ (TensorRestricts v) + 1 ≤ Algebra.trdeg κ Φ := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis κ (TensorRestricts v)
  have hsurj : ∀ r : TensorRestricts v, ∃ y : valDef_28 v, IsLocalRing.residue (valDef_28 v) y = r :=
    IsLocalRing.residue_surjective
  choose x hx using hsurj
  have hi : AlgebraicIndependent κ fun i : s => IsLocalRing.residue (valDef_28 v) (x i) := by
    have e : (fun i : s => IsLocalRing.residue (valDef_28 v) (x i)) = ((↑) : s → TensorRestricts v) := funext fun i => hx i
    rw [e]; exact hs.1
  have h := (matrix_linear_eq_lem_13960 v (fun i : s => x i) hi).cardinalMk_le_trdeg
  rw [Cardinal.mk_option, hs.cardinalMk_eq_trdeg] at h
  exact h

section
variable [Algebra κ L] (j : Φ →ₐ[κ] L)
theorem matrix_linear_exists_lem_632 (w : Place κ L) (a b : Φ) :
    ∃ c, w.nat_deg_exists_lem (j c) = w.nat_deg_exists_lem (j a) + w.nat_deg_exists_lem (j b) := by
  by_cases ha : a = 0
  · exact ⟨b, by simp [ha]⟩
  by_cases hb : b = 0
  · exact ⟨a, by simp [hb]⟩
  exact ⟨a * b, by rw [map_mul, w.artin_galois_ne_zero_lem_4 ((map_ne_zero j).2 ha) ((map_ne_zero j).2 hb)]⟩

theorem matrix_linear_exists_lem_1272 (w : Place κ L) (h : ∃ a, w.nat_deg_exists_lem (j a) ≠ 0) :
    ∃ e : ℕ, 0 < e ∧ (∃ b, w.nat_deg_exists_lem (j b) = e) ∧ ∀ a, (e : ℤ) ∣ w.nat_deg_exists_lem (j a) := by
  have hex : ∃ n : ℕ, 0 < n ∧ ∃ b, w.nat_deg_exists_lem (j b) = n := by
    obtain ⟨a, ha⟩ := h
    refine ⟨(w.nat_deg_exists_lem (j a)).natAbs, Int.natAbs_pos.2 ha, ?_⟩
    rcases Int.natAbs_eq (w.nat_deg_exists_lem (j a)) with h1 | h1
    · exact ⟨a, h1⟩
    · exact ⟨a⁻¹, by rw [map_inv₀, w.artin_galois_eq_lem_9850]; omega⟩
  classical
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun a => ?_⟩
  obtain ⟨b, hb⟩ := (Nat.find_spec hex).2
  have h_lt_hyp_36 : 0 < Nat.find hex := (Nat.find_spec hex).1
  obtain ⟨c, hc⟩ := matrix_linear_exists_lem_632 j w a (b ^ (-(w.nat_deg_exists_lem (j a) / (Nat.find hex : ℤ))))
  rw [map_zpow₀, w.artin_galois_eq_zero_lem_668, hb] at hc
  have hr : w.nat_deg_exists_lem (j c) = w.nat_deg_exists_lem (j a) % (Nat.find hex : ℤ) := by rw [hc, Int.emod_def]; ring
  have h0 : 0 ≤ w.nat_deg_exists_lem (j a) % (Nat.find hex : ℤ) := Int.emod_nonneg _ (by omega)
  have h1 : w.nat_deg_exists_lem (j a) % (Nat.find hex : ℤ) < Nat.find hex := Int.emod_lt_of_pos _ (by omega)
  refine Int.dvd_of_emod_eq_zero ?_
  by_contra coeff_ne_zero_of_val_lem
  have ht : ((w.nat_deg_exists_lem (j a) % (Nat.find hex : ℤ)).toNat : ℤ) = w.nat_deg_exists_lem (j a) % (Nat.find hex : ℤ) :=
    Int.toNat_of_nonneg h0
  have := Nat.find_min hex (m := (w.nat_deg_exists_lem (j a) % (Nat.find hex : ℤ)).toNat) (by omega)
  exact this ⟨by omega, c, by rw [hr, ht]⟩
theorem matrix_linear_exists_lem_390 (w : Place κ L) (h : ∃ a, w.nat_deg_exists_lem (j a) ≠ 0) : ∃ v e, IsArtinGaloisPropPred20 j w v e := by
  obtain ⟨e, he, ⟨b, hb⟩, hdvd⟩ := matrix_linear_exists_lem_1272 j w h
  have matrix_linear_eq_zero_lem_1192 : (0 : ℤ) < e := by exact_mod_cast he
  let f : Φ → WithZero (Multiplicative ℤ) := fun a => if a = 0 then 0 else WithZero.exp (-(w.nat_deg_exists_lem (j a) / e))
  have h_eq_hyp_322 : ∀ x y : Φ, x ≠ 0 → y ≠ 0 → x + y ≠ 0 →
      min (w.nat_deg_exists_lem (j x)) (w.nat_deg_exists_lem (j y)) ≤ w.nat_deg_exists_lem (j (x + y)) := by
    intro x y hx hy hxy
    have h1 : w.ArtinGaloisNs3068 (j x) (min (w.nat_deg_exists_lem (j x)) (w.nat_deg_exists_lem (j y))) := (w.artin_galois_iff_lem_220 _).mono (min_le_left _ _)
    have h2 : w.ArtinGaloisNs3068 (j y) (min (w.nat_deg_exists_lem (j x)) (w.nat_deg_exists_lem (j y))) := (w.artin_galois_iff_lem_220 _).mono (min_le_right _ _)
    have h3 := h1.add h2
    rw [← map_add, w.artin_galois_iff_lem_16 ((map_ne_zero j).2 hxy)] at h3
    exact h3
  let V : Valuation Φ (WithZero (Multiplicative ℤ)) :=
    { toFun := f
      map_zero' := by simp [f]
      map_one' := by simp [f]
      map_mul' := by
        intro x y
        by_cases hx : x = 0
        · simp [f, hx]
        by_cases hy : y = 0
        · simp [f, hy]
        simp only [f, mul_eq_zero, hx, hy, or_self, ite_false]
        rw [map_mul, w.artin_galois_ne_zero_lem_4 ((map_ne_zero j).2 hx) ((map_ne_zero j).2 hy),
          Int.add_ediv_of_dvd_left (hdvd x), neg_add, WithZero.exp_add]
      map_add_le_max' := by
        intro x y
        by_cases hxy : x + y = 0
        · simp [f, hxy]
        by_cases hx : x = 0
        · simp [f, hx]
        by_cases hy : y = 0
        · simp [f, hy]
        simp only [f, hx, hy, hxy, ite_false]
        rcases le_total (w.nat_deg_exists_lem (j x)) (w.nat_deg_exists_lem (j y)) with hle | hle
        · have := h_eq_hyp_322 x y hx hy hxy
          rw [min_eq_left hle] at this
          exact le_max_of_le_left (WithZero.exp_le_exp.2 (neg_le_neg (Int.ediv_le_ediv matrix_linear_eq_zero_lem_1192 this)))
        · have := h_eq_hyp_322 x y hx hy hxy
          rw [min_eq_right hle] at this
          exact le_max_of_le_right (WithZero.exp_le_exp.2 (neg_le_neg (Int.ediv_le_ediv matrix_linear_eq_zero_lem_1192 this))) }
  have hV : ∀ a, V a = f a := fun a => rfl
  have polynomial_rings_eq_lem_496 : b ≠ 0 := by
    rintro rfl
    simp at hb
    omega
  refine ⟨⟨V, ?_, ?_⟩, e, he, fun a => ?_⟩
  · intro n
    by_cases hn : n = 0
    · exact ⟨0, by rw [hV, hn]; simp [f]⟩
    refine ⟨b ^ (-(WithZero.log n)), ?_⟩
    rw [hV]
    simp only [f, zpow_ne_zero _ polynomial_rings_eq_lem_496, ite_false, map_zpow₀, w.artin_galois_eq_zero_lem_668, hb]
    rw [Int.mul_ediv_cancel _ (by omega), neg_neg, WithZero.exp_log hn]
  · intro c hc
    rw [hV]
    simp [f, hc]
  · by_cases ha : a = 0
    · simp [ha]
    show w.nat_deg_exists_lem (j a) = e * -WithZero.log (V a)
    rw [hV]
    simp only [f, ha, ite_false, WithZero.log_exp, neg_neg]
    rw [Int.mul_ediv_cancel' (hdvd a)]
def PolynomialRingsNs106 (μ : σ → L) (w : Place κ L) (v : Place κ Φ) (e : ℕ) (ψ : TensorRestricts v →ₐ[κ] TensorRestricts w) : Prop :=
  IsArtinGaloisPropPred20 j w v e ∧ (∀ a, ψ (zmodZmodDef v a) = zmodZmodDef w (j a)) ∧ (∀ s, w.ArtinGaloisNs3068 (μ s) 0) ∧
    AlgebraicIndependent ψ.fieldRange fun s => zmodZmodDef w (μ s)
variable {j} {μ : σ → L} (hgen : Subfield.closure (Set.range j ∪ Set.range μ) = ⊤)
include hgen
omit hgen in
theorem matrix_linear_iff_lem_652 {M : Type} [Field M] [Algebra κ M] (u : Place κ M) (x : M) :
    x ∈ valDef_28 u ↔ x = 0 ∨ 0 ≤ u.nat_deg_exists_lem x := by
  rw [Valuation.mem_valuationSubring_iff, ← u.artin_galois_iff_lem_30, u.artin_galois_iff_lem_442]

omit hgen in
theorem matrix_linear_iff_lem_30 {w : Place κ L} {v : Place κ Φ} {e : ℕ} (h : IsArtinGaloisPropPred20 j w v e) (a : Φ) :
    j a ∈ valDef_28 w ↔ a ∈ valDef_28 v := by
  have he : (0 : ℤ) < e := by exact_mod_cast h.1
  rw [matrix_linear_iff_lem_652, matrix_linear_iff_lem_652, map_eq_zero, h.2 a,
    mul_nonneg_iff_of_pos_left he]

omit hgen in
theorem matrix_linear_eq_lem_13518 {M : Type} [Field M] [Algebra κ M] (u : Place κ M) (x : valDef_28 u) :
    zmodZmodDef u x = IsLocalRing.residue (valDef_28 u) x := by
  simp [zmodZmodDef, x.2]

omit hgen in
theorem ideal_iff_lem_70 {M : Type} [Field M] [Algebra κ M] (u : Place κ M) (x : valDef_28 u) :
    x ∈ IsLocalRing.maximalIdeal (valDef_28 u) ↔ u.val x < 1 := by
  have h := (Valuation.isEquiv_valuation_valuationSubring u.val) 1 (x : M)
  rw [map_one, map_one] at h
  rw [ValuationSubring.valuation_lt_one_iff, ← not_le, ← not_le, h]

omit hgen in
theorem matrix_linear_iff_lem_354 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (f : Φ →+* L)
    (u : Valuation L Γ) (v0 : Valuation Φ (WithZero (Multiplicative ℤ))) (hle : ∀ a b, v0 a ≤ v0 b ↔ u (f a) ≤ u (f b))
    (h_exists_hyp_178 : ∀ x, ∃ b, u x = u (f b)) :
    ∃ w : Valuation L (WithZero (Multiplicative ℤ)), (∀ a, w (f a) = v0 a) ∧ ∀ x y, w x ≤ w y ↔ u x ≤ u y := by
  choose b hb using h_exists_hyp_178
  have key : ∀ x y, v0 (b x) ≤ v0 (b y) ↔ u x ≤ u y := fun x y => by rw [hle, ← hb, ← hb]
  have kf : ∀ x a, v0 (b x) = v0 a ↔ u x = u (f a) := fun x a => by
    rw [le_antisymm_iff, le_antisymm_iff, hle, hle, ← hb]
  refine ⟨{ toFun := (fun x => v0 (b x)), map_zero' := ?_, map_one' := ?_, map_mul' := ?_, map_add_le_max' := ?_ },
    ?_, ?_⟩
  · show v0 (b 0) = 0
    rw [← v0.map_zero, kf]
    simp
  · show v0 (b 1) = 1
    rw [← v0.map_one, kf]
    simp
  · intro x y
    show v0 (b (x * y)) = v0 (b x) * v0 (b y)
    rw [← v0.map_mul, kf, map_mul f, map_mul u, map_mul u, ← hb, ← hb]
  · intro x y
    show v0 (b (x + y)) ≤ max (v0 (b x)) (v0 (b y))
    rcases le_total (v0 (b x)) (v0 (b y)) with h | h
    · rw [max_eq_right h, key]
      rw [key] at h
      exact (u.map_add x y).trans (max_le h le_rfl)
    · rw [max_eq_left h, key]
      rw [key] at h
      exact (u.map_add x y).trans (max_le le_rfl h)
  · intro a
    show v0 (b (f a)) = v0 a
    rw [kf]
  · intro x y
    exact key x y

theorem mvpoly_poly_supp_eq_lem_10 (hμ : AlgebraicIndependent j.fieldRange μ) (v : Place κ Φ) :
    ∃ w : Valuation L (WithZero (Multiplicative ℤ)), (∀ a, w (j a) = v.val a) ∧
      ∀ P : MvPolynomial σ Φ, w (eval₂ j.toRingHom μ P) = P.support.sup fun α => v.val (P.coeff α) := by
  let _ : Algebra Φ L := j.toRingHom.toAlgebra
  have hμ' : AlgebraicIndependent Φ μ := by
    rw [algebraicIndependent_iff]
    intro p hp
    let e : Φ →+* j.fieldRange :=
      j.toRingHom.codRestrict j.fieldRange fun a => AlgHom.mem_fieldRange.2 ⟨a, rfl⟩
    apply map_injective e e.injective
    rw [map_zero]
    apply algebraicIndependent_iff.1 hμ
    rw [aeval_def, eval₂_map]
    exact hp
  obtain ⟨O, hO, hg⟩ := sum_eq_lem_2034 (valDef_28 v) μ hμ'
  have hg' : ∀ P : MvPolynomial σ Φ, O.valuation (eval₂ j.toRingHom μ P) =
      P.support.sup fun α => O.valuation (j (P.coeff α)) := hg
  have h1 : ∀ a, v.val a ≤ 1 ↔ O.valuation (j a) ≤ 1 := fun a => by
    rw [ValuationSubring.valuation_le_one_iff, ← Valuation.mem_valuationSubring_iff]
    change _ ↔ algebraMap Φ L a ∈ O
    rw [← ValuationSubring.mem_comap, hO]
  have hle : ∀ a b, v.val a ≤ v.val b ↔ O.valuation (j.toRingHom a) ≤ O.valuation (j.toRingHom b) :=
    fun a b => by
    change _ ↔ O.valuation (j a) ≤ O.valuation (j b)
    by_cases hb : b = 0
    · subst hb
      simp
    · have hb1 : v.val b ≠ 0 := by simpa using hb
      have hb2 : O.valuation (j b) ≠ 0 := by simpa using hb
      rw [← div_le_one₀ (zero_lt_iff.2 hb1), ← div_le_one₀ (zero_lt_iff.2 hb2), ← map_div₀ v.val,
        ← map_div₀ O.valuation, ← map_div₀ j, h1]
  have mvpoly_poly_log_height_exists_lem_14 : ∀ P : MvPolynomial σ Φ, ∃ c, O.valuation (eval₂ j.toRingHom μ P) = O.valuation (j c) :=
    fun P => by
    rcases P.support.eq_empty_or_nonempty with h | h
    · exact ⟨0, by rw [hg', h, Finset.sup_empty, map_zero, map_zero, bot_eq_zero]⟩
    · obtain ⟨α, -, hα⟩ := Finset.exists_mem_eq_sup _ h fun α => O.valuation (j (P.coeff α))
      exact ⟨_, by rw [hg', hα]⟩
  have h_exists_hyp_178 : ∀ x, ∃ c, O.valuation x = O.valuation (j.toRingHom c) := fun x => by
    have hx : x ∈ Subfield.closure (Set.range j ∪ Set.range μ) := by rw [hgen]; trivial
    obtain ⟨y, hy, z, hz, rfl⟩ := Subfield.mem_closure_iff.1 hx
    have hR : Subring.closure (Set.range j ∪ Set.range μ) ≤ (eval₂Hom j.toRingHom μ).range := by
      rw [Subring.closure_le]
      rintro _ (⟨a, rfl⟩ | ⟨s, rfl⟩)
      · exact ⟨C a, by simp⟩
      · exact ⟨X s, by simp⟩
    obtain ⟨P, rfl⟩ := hR hy
    obtain ⟨Q, rfl⟩ := hR hz
    obtain ⟨c, hc⟩ := mvpoly_poly_log_height_exists_lem_14 P
    obtain ⟨d, hd⟩ := mvpoly_poly_log_height_exists_lem_14 Q
    refine ⟨c / d, ?_⟩
    change _ = O.valuation (j (c / d))
    rw [map_div₀ O.valuation, map_div₀ j, map_div₀ O.valuation]
    exact congrArg₂ (· / ·) hc hd
  obtain ⟨w, hw1, core_arithmetic_exists_lem_718⟩ := matrix_linear_iff_lem_354 j.toRingHom O.valuation v.val hle h_exists_hyp_178
  refine ⟨w, hw1, fun P => ?_⟩
  rcases P.support.eq_empty_or_nonempty with h | h
  · rw [MvPolynomial.support_eq_empty.1 h]
    simp
  · obtain ⟨α, hα, hsup⟩ := Finset.exists_mem_eq_sup _ h fun α => O.valuation (j (P.coeff α))
    have e1 : w (eval₂ j.toRingHom μ P) = w (j.toRingHom (P.coeff α)) := by
      apply le_antisymm <;> rw [core_arithmetic_exists_lem_718, hg', hsup] <;> exact le_rfl
    rw [e1, hw1]
    symm
    apply le_antisymm (Finset.sup_le fun β hβ => ?_) (Finset.le_sup (f := fun α => v.val (P.coeff α)) hα)
    have := Finset.le_sup (f := fun α => O.valuation (j (P.coeff α))) hβ
    rw [hsup] at this
    exact (hle _ _).2 this

theorem matrix_linear_exists_lem_764 (hμ : AlgebraicIndependent j.fieldRange μ) (v : Place κ Φ) : ∃ w ψ, PolynomialRingsNs106 j μ w v 1 ψ := by
  obtain ⟨w, hw1, core_arithmetic_exists_lem_718⟩ := mvpoly_poly_supp_eq_lem_10 hgen hμ v
  have h_step_hyp_7718 : ∀ a, w (j a) = v.val a := hw1
  have hsurj : Function.Surjective w := fun γ => by
    obtain ⟨a, ha⟩ := v.surj γ
    exact ⟨j a, (h_step_hyp_7718 a).trans ha⟩
  have hconst : ∀ c : κ, c ≠ 0 → w (algebraMap κ L c) = 1 := fun c hc => by
    rw [← j.commutes c]
    exact (h_step_hyp_7718 _).trans (v.const c hc)
  obtain ⟨W, h_step_hyp_8462⟩ : ∃ W : Place κ L, ∀ x, W.val x = w x := ⟨⟨w, hsurj, hconst⟩, fun _ => rfl⟩
  have hL : IsArtinGaloisPropPred20 j W v 1 := ⟨one_pos, fun a => by simp [Place.nat_deg_exists_lem, h_step_hyp_8462, h_step_hyp_7718]⟩
  obtain ⟨ψ, hψ⟩ := artin_galois_eq_lem_8590 j hL
  have h_step_hyp_26470 : ∀ s, W.ArtinGaloisNs3068 (μ s) 0 := fun s => by
    have := core_arithmetic_exists_lem_718 (X s)
    simp [support_X] at this
    rw [Place.ArtinGaloisNs3068, h_step_hyp_8462, this]
    simp
  refine ⟨W, ψ, hL, hψ, h_step_hyp_26470, ?_⟩
  rw [algebraicIndependent_iff]
  intro Q hQ
  by_contra h_ne_zero_hyp_604
  have hμs : ∀ s, μ s ∈ valDef_28 W := fun s =>
    (Valuation.mem_valuationSubring_iff _ _).2 ((W.artin_galois_iff_lem_30).1 (h_step_hyp_26470 s))
  let artinGaloisDef_1574 : valDef_28 v →+* valDef_28 W :=
    j.toRingHom.restrict (valDef_28 v) (valDef_28 W) fun a ha => (matrix_linear_iff_lem_30 hL a).2 ha
  let m : σ → valDef_28 W := fun s => ⟨μ s, hμs s⟩
  let hh : valDef_28 v →+* ψ.fieldRange := (ψ.toRingHom.comp (IsLocalRing.residue (valDef_28 v))).codRestrict
    ψ.fieldRange fun a => AlgHom.mem_fieldRange.2 ⟨_, rfl⟩
  have h_step_hyp_8682 : Function.Surjective hh := by
    rintro ⟨c, hc⟩
    obtain ⟨r, rfl⟩ := AlgHom.mem_fieldRange.1 hc
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective r
    exact ⟨a, rfl⟩
  obtain ⟨P0, hP0⟩ := map_surjective hh h_step_hyp_8682 Q
  have hcomp : (IsLocalRing.residue (valDef_28 W)).comp artinGaloisDef_1574 = (algebraMap ψ.fieldRange (TensorRestricts W)).comp hh := by
    ext a
    show IsLocalRing.residue (valDef_28 W) (artinGaloisDef_1574 a) = ψ (IsLocalRing.residue (valDef_28 v) a)
    rw [← matrix_linear_eq_lem_13518, ← matrix_linear_eq_lem_13518, hψ]
    rfl
  have hres : IsLocalRing.residue (valDef_28 W) (eval₂Hom artinGaloisDef_1574 m P0) = 0 := by
    rw [map_eval₂Hom, hcomp, ← hQ, ← hP0, aeval_def, eval₂_map, coe_eval₂Hom]
    congr 1
    funext s
    exact (matrix_linear_eq_lem_13518 W (m s)).symm
  rw [IsLocalRing.residue_eq_zero_iff, ideal_iff_lem_70] at hres
  have zmodDef_48 : ((eval₂Hom artinGaloisDef_1574 m P0 : valDef_28 W) : L) = eval₂ j.toRingHom μ (map (valDef_28 v).subtype P0) := by
    rw [eval₂_map]
    exact map_eval₂Hom artinGaloisDef_1574 m (valDef_28 W).subtype P0
  rw [h_step_hyp_8462, zmodDef_48, core_arithmetic_exists_lem_718] at hres
  obtain ⟨α, hα⟩ := ne_zero_iff.1 h_ne_zero_hyp_604
  have hα' : hh (P0.coeff α) = Q.coeff α := by rw [← hP0, coeff_map]
  have hr : IsLocalRing.residue (valDef_28 v) (P0.coeff α) ≠ 0 := fun h0 => by
    apply hα
    rw [← hα']
    apply Subtype.ext
    show ψ (IsLocalRing.residue (valDef_28 v) (P0.coeff α)) = 0
    rw [h0, map_zero]
  have ha0 : (P0.coeff α : Φ) ≠ 0 := fun h0 => hr (by
    rw [show P0.coeff α = 0 from Subtype.ext h0, map_zero])
  have hv1 : 1 ≤ v.val (P0.coeff α) := by
    rw [Ne, IsLocalRing.residue_eq_zero_iff, ideal_iff_lem_70, not_lt] at hr
    exact hr
  have hmem : α ∈ (map (valDef_28 v).subtype P0).support := by
    rw [mem_support_iff, coeff_map]
    exact ha0
  have := Finset.le_sup (f := fun α => v.val ((map (valDef_28 v).subtype P0).coeff α)) hmem
  simp only [coeff_map] at this
  exact absurd (lt_of_le_of_lt (hv1.trans this) hres) (lt_irrefl 1)
omit hgen in
theorem matrix_linear_eq_lem_9604 {K : Type} [Field K] [Algebra κ K] (v : Place κ K) (a : K) (ha : a ∈ valDef_28 v) :
    zmodZmodDef v a = IsLocalRing.residue (valDef_28 v) ⟨a, ha⟩ := by
  simp [zmodZmodDef, ha]

omit hgen in
theorem matrix_linear_iff_lem_982 {K : Type} [Field K] [Algebra κ K] (v : Place κ K) (a : K) :
    a ∈ valDef_28 v ↔ v.ArtinGaloisNs3068 a 0 := by
  rw [Place.artin_galois_iff_lem_30]; exact Valuation.mem_valuationSubring_iff _ _

omit hgen in
theorem matrix_linear_iff_lem_704 {w : Place κ L} {v : Place κ Φ} {e : ℕ} (h : IsArtinGaloisPropPred20 j w v e) (a : Φ) (n : ℤ) :
    v.ArtinGaloisNs3068 a n ↔ w.ArtinGaloisNs3068 (j a) (e * n) := by
  by_cases ha : a = 0
  · simp [ha]
  have h_ne_hyp_46 : j a ≠ 0 := (map_ne_zero j).2 ha
  rw [v.artin_galois_iff_lem_16 ha, w.artin_galois_iff_lem_16 h_ne_hyp_46, h.2 a]
  have he : (0 : ℤ) < e := by exact_mod_cast h.1
  constructor
  · intro hn; exact mul_le_mul_of_nonneg_left hn he.le
  · intro hn; exact le_of_mul_le_mul_left hn he

omit hgen in
theorem mvpoly_poly_coeff_exists_lem_28 {w : Place κ L} {v : Place κ Φ} {e : ℕ} {ψ : TensorRestricts v →ₐ[κ] TensorRestricts w}
    (h : PolynomialRingsNs106 j μ w v e ψ) (Q : MvPolynomial σ Φ) (hQ : ∀ α, v.ArtinGaloisNs3068 (Q.coeff α) 0) :
    ∃ (AlgebraicNumbers : MvPolynomial σ (TensorRestricts v)) (hm : eval₂ j.toRingHom μ Q ∈ valDef_28 w),
      (∀ α, AlgebraicNumbers.coeff α = zmodZmodDef v (Q.coeff α)) ∧
      IsLocalRing.residue (valDef_28 w) ⟨_, hm⟩ = eval₂ ψ.toRingHom (fun s => zmodZmodDef w (μ s)) AlgebraicNumbers := by
  obtain ⟨Q', hQ'⟩ : Q ∈ Set.range (MvPolynomial.map (valDef_28 v).subtype) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨α, -, rfl⟩ := (MvPolynomial.mem_coeffs_iff).1 hc
    exact ⟨⟨_, (matrix_linear_iff_lem_982 v _).2 (hQ α)⟩, rfl⟩
  have hj : ∀ a : valDef_28 v, j a ∈ valDef_28 w := fun a => (matrix_linear_iff_lem_982 w _).2 (by
    have := (matrix_linear_iff_lem_704 h.1 a 0).1 ((matrix_linear_iff_lem_982 v _).1 a.2)
    simpa using this)
  let h_mem_hyp_1760 : valDef_28 v →+* valDef_28 w := (j.toRingHom.comp (valDef_28 v).subtype).codRestrict (valDef_28 w) hj
  let h_step_hyp_22642 : σ → valDef_28 w := fun s => ⟨μ s, (matrix_linear_iff_lem_982 w _).2 (h.2.2.1 s)⟩
  have he : eval₂ j.toRingHom μ Q = (valDef_28 w).subtype (eval₂ h_mem_hyp_1760 h_step_hyp_22642 Q') := by
    rw [MvPolynomial.eval₂_comp_left, ← hQ', MvPolynomial.eval₂_map]; rfl
  have hm : eval₂ j.toRingHom μ Q ∈ valDef_28 w := by rw [he]; exact (eval₂ h_mem_hyp_1760 h_step_hyp_22642 Q').2
  refine ⟨MvPolynomial.map (IsLocalRing.residue (valDef_28 v)) Q', hm, ?_, ?_⟩
  · intro α
    rw [MvPolynomial.coeff_map, ← hQ', MvPolynomial.coeff_map]
    exact (matrix_linear_eq_lem_9604 v _ (Q'.coeff α).2).symm
  · have h1 : (IsLocalRing.residue (valDef_28 w)).comp h_mem_hyp_1760 = ψ.toRingHom.comp (IsLocalRing.residue (valDef_28 v)) := by
      ext a
      have := h.2.1 a
      rw [matrix_linear_eq_lem_9604 v _ a.2, matrix_linear_eq_lem_9604 w _ (hj a)] at this
      exact this.symm
    have h2 : (IsLocalRing.residue (valDef_28 w)) ∘ h_step_hyp_22642 = fun s => zmodZmodDef w (μ s) := by
      funext s; exact (matrix_linear_eq_lem_9604 w _ (h_step_hyp_22642 s).2).symm
    rw [MvPolynomial.eval₂_map, ← h1, ← h2, ← MvPolynomial.eval₂_comp_left]
    congr 1
    exact Subtype.ext he

omit hgen in
theorem matrix_linear_eq_of_mvpoly_poly_lem_180 {w : Place κ L} {v : Place κ Φ} {e : ℕ} {ψ : TensorRestricts v →ₐ[κ] TensorRestricts w}
    (h : PolynomialRingsNs106 j μ w v e ψ) (Q : MvPolynomial σ Φ) (hQ : ∀ α, v.ArtinGaloisNs3068 (Q.coeff α) 0) (α₀ : σ →₀ ℕ)
    (h1 : Q.coeff α₀ = 1) : w.val (eval₂ j.toRingHom μ Q) = 1 := by
  obtain ⟨AlgebraicNumbers, hm, hc, hr⟩ := mvpoly_poly_coeff_exists_lem_28 h Q hQ
  have hQb : AlgebraicNumbers ≠ 0 := by
    intro h0
    have := hc α₀
    rw [h0, h1, matrix_linear_eq_lem_9604 v 1 (valDef_28 v).one_mem] at this
    change (0 : TensorRestricts v) = IsLocalRing.residue (valDef_28 v) 1 at this
    simp at this
  let f : TensorRestricts v →+* ψ.fieldRange :=
    (ψ.toRingHom).codRestrict ψ.fieldRange (fun x => AlgHom.mem_fieldRange.2 ⟨x, rfl⟩)
  have coeff_ne_zero_of_val_lem : eval₂ ψ.toRingHom (fun s => zmodZmodDef w (μ s)) AlgebraicNumbers ≠ 0 := by
    have hfi : Function.Injective (MvPolynomial.map (σ := σ) f) := MvPolynomial.map_injective _ f.injective
    have : eval₂ ψ.toRingHom (fun s => zmodZmodDef w (μ s)) AlgebraicNumbers = aeval (fun s => zmodZmodDef w (μ s)) (MvPolynomial.map f AlgebraicNumbers) := by
      rw [aeval_def, MvPolynomial.eval₂_map]; rfl
    rw [this]
    intro h0
    apply hQb
    apply hfi
    rw [map_zero]
    apply h.2.2.2
    rw [h0, map_zero]
  rw [← hr] at coeff_ne_zero_of_val_lem
  have hu : IsUnit (⟨_, hm⟩ : valDef_28 w) := by
    by_contra h_eq_hyp_2426
    exact coeff_ne_zero_of_val_lem ((IsLocalRing.residue_eq_zero_iff _).2 h_eq_hyp_2426)
  obtain ⟨u, hu⟩ := hu
  have a1 : w.val ((u : valDef_28 w) : L) ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).1 (u : valDef_28 w).2
  have a2 : w.val (((u⁻¹ : (valDef_28 w)ˣ) : valDef_28 w) : L) ≤ 1 :=
    (Valuation.mem_valuationSubring_iff _ _).1 ((u⁻¹ : (valDef_28 w)ˣ) : valDef_28 w).2
  have a3 : w.val ((u : valDef_28 w) : L) * w.val (((u⁻¹ : (valDef_28 w)ˣ) : valDef_28 w) : L) = 1 := by
    rw [← map_mul]
    have : ((u : valDef_28 w) : L) * (((u⁻¹ : (valDef_28 w)ˣ) : valDef_28 w) : L) = 1 :=
      congrArg (fun x : valDef_28 w => (x : L)) u.mul_inv
    rw [this, map_one]
  have : eval₂ j.toRingHom μ Q = ((u : valDef_28 w) : L) := by rw [hu]
  rw [this]
  have polynomial_rings_le_lem_1128 := mul_le_mul' (le_refl (w.val ((u : valDef_28 w) : L))) a2
  rw [a3, mul_one] at polynomial_rings_le_lem_1128
  exact le_antisymm a1 polynomial_rings_le_lem_1128

omit hgen in
theorem supp_coeff_exists_of_mvpoly_poly_lem (v : Place κ Φ) (P : MvPolynomial σ Φ) (hP : P ≠ 0) :
    ∃ α₀ ∈ P.support, (∀ α ∈ P.support, v.nat_deg_exists_lem (P.coeff α₀) ≤ v.nat_deg_exists_lem (P.coeff α)) ∧
      (∀ α, v.ArtinGaloisNs3068 ((C (P.coeff α₀)⁻¹ * P).coeff α) 0) ∧ (C (P.coeff α₀)⁻¹ * P).coeff α₀ = 1 := by
  have hs : P.support.Nonempty := Finset.nonempty_iff_ne_empty.2 (by rwa [Ne, MvPolynomial.support_eq_empty])
  obtain ⟨α₀, hα₀, artin_galois_exists_of_submodule_matrix_lem⟩ := P.support.exists_min_image (fun α => v.nat_deg_exists_lem (P.coeff α)) hs
  have hc0 : P.coeff α₀ ≠ 0 := MvPolynomial.mem_support_iff.1 hα₀
  refine ⟨α₀, hα₀, artin_galois_exists_of_submodule_matrix_lem, fun α => ?_, ?_⟩
  · rw [MvPolynomial.coeff_C_mul]
    by_cases hα : P.coeff α = 0
    · simp [hα]
    rw [v.artin_galois_iff_lem_16 (mul_ne_zero (inv_ne_zero hc0) hα), v.artin_galois_ne_zero_lem_4 (inv_ne_zero hc0) hα, Place.artin_galois_eq_lem_9850]
    have := artin_galois_exists_of_submodule_matrix_lem α (MvPolynomial.mem_support_iff.2 hα)
    omega
  · rw [MvPolynomial.coeff_C_mul, inv_mul_cancel₀ hc0]

omit hgen in
theorem supp_coeff_exists_of_mvpoly_poly_lem_10 {w : Place κ L} {v : Place κ Φ} {e : ℕ} {ψ : TensorRestricts v →ₐ[κ] TensorRestricts w}
    (h : PolynomialRingsNs106 j μ w v e ψ) (P : MvPolynomial σ Φ) (hP : P ≠ 0) :
    ∃ α₀ ∈ P.support, (∀ α ∈ P.support, v.nat_deg_exists_lem (P.coeff α₀) ≤ v.nat_deg_exists_lem (P.coeff α)) ∧
      eval₂ j.toRingHom μ P ≠ 0 ∧ w.nat_deg_exists_lem (eval₂ j.toRingHom μ P) = e * v.nat_deg_exists_lem (P.coeff α₀) := by
  obtain ⟨α₀, hα₀, artin_galois_exists_of_submodule_matrix_lem, hQ, h1⟩ := supp_coeff_exists_of_mvpoly_poly_lem v P hP
  have hc0 : P.coeff α₀ ≠ 0 := MvPolynomial.mem_support_iff.1 hα₀
  have hu := matrix_linear_eq_of_mvpoly_poly_lem_180 h _ hQ α₀ h1
  have h_le_hyp_1350 : eval₂ j.toRingHom μ (C (P.coeff α₀)⁻¹ * P) = j (P.coeff α₀)⁻¹ * eval₂ j.toRingHom μ P := by
    rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C]; rfl
  rw [h_le_hyp_1350] at hu
  have coeff_ne_zero_of_val_lem : eval₂ j.toRingHom μ P ≠ 0 := by
    intro h0; rw [h0, mul_zero, map_zero] at hu; exact zero_ne_one hu
  refine ⟨α₀, hα₀, artin_galois_exists_of_submodule_matrix_lem, coeff_ne_zero_of_val_lem, ?_⟩
  have hjc : j (P.coeff α₀)⁻¹ ≠ 0 := (map_ne_zero j).2 (inv_ne_zero hc0)
  have h0 : w.nat_deg_exists_lem (j (P.coeff α₀)⁻¹ * eval₂ j.toRingHom μ P) = 0 := by
    unfold Place.nat_deg_exists_lem; rw [hu]; simp
  rw [w.artin_galois_ne_zero_lem_4 hjc coeff_ne_zero_of_val_lem, h.1.2, Place.artin_galois_eq_lem_9850, mul_neg] at h0
  linarith

theorem mvpoly_poly_eq_lem_1974 (x : L) : ∃ P Q : MvPolynomial σ Φ,
    eval₂ j.toRingHom μ P / eval₂ j.toRingHom μ Q = x := by
  have hx : x ∈ Subfield.closure (Set.range j ∪ Set.range μ) := by rw [hgen]; trivial
  obtain ⟨y, hy, z, hz, rfl⟩ := Subfield.mem_closure_iff.1 hx
  have hle : Subring.closure (Set.range j ∪ Set.range μ) ≤ (eval₂Hom j.toRingHom μ).range := by
    rw [Subring.closure_le]
    rintro _ (⟨a, rfl⟩ | ⟨s, rfl⟩)
    · exact ⟨C a, by simp⟩
    · exact ⟨X s, by simp⟩
  obtain ⟨P, rfl⟩ := hle hy
  obtain ⟨Q, rfl⟩ := hle hz
  exact ⟨P, Q, rfl⟩

theorem matrix_linear_eq_lem_12392 {w : Place κ L} {v : Place κ Φ} {e : ℕ} {ψ : TensorRestricts v →ₐ[κ] TensorRestricts w}
    (h : PolynomialRingsNs106 j μ w v e ψ) : e = 1 := by
  have hdvd : ∀ P : MvPolynomial σ Φ, eval₂ j.toRingHom μ P ≠ 0 →
      (e : ℤ) ∣ w.nat_deg_exists_lem (eval₂ j.toRingHom μ P) := by
    intro P hP
    have hP0 : P ≠ 0 := by rintro rfl; simp at hP
    obtain ⟨α₀, -, -, -, h1⟩ := supp_coeff_exists_of_mvpoly_poly_lem_10 h P hP0
    rw [h1]; exact dvd_mul_right _ _
  obtain ⟨P, Q, hPQ⟩ := mvpoly_poly_eq_lem_1974 hgen w.deriv_norm_eventually_lem
  have hu := w.artin_galois_ne_zero_lem_320
  rw [← hPQ] at hu
  obtain ⟨hP, hQ⟩ := div_ne_zero_iff.1 hu
  have h1 : w.nat_deg_exists_lem w.deriv_norm_eventually_lem = 1 := w.artin_galois_eq_zero_lem_734
  rw [← hPQ, w.sum_prod_ne_zero_lem_10 hP hQ] at h1
  have h2 : (e : ℤ) ∣ 1 := h1 ▸ dvd_sub (hdvd P hP) (hdvd Q hQ)
  have h3 := Int.eq_one_of_dvd_one (by positivity) h2
  exact_mod_cast h3

theorem coeff_iff_of_mvpoly_poly_lem_22 {w : Place κ L} {v : Place κ Φ} {e : ℕ} {ψ : TensorRestricts v →ₐ[κ] TensorRestricts w}
    (h : PolynomialRingsNs106 j μ w v e ψ) (P : MvPolynomial σ Φ) (n : ℤ) :
    w.ArtinGaloisNs3068 (eval₂ j.toRingHom μ P) n ↔ ∀ α, v.ArtinGaloisNs3068 (P.coeff α) n := by
  have he := matrix_linear_eq_lem_12392 hgen h
  by_cases hP : P = 0
  · subst hP; simp
  obtain ⟨α₀, hα₀, artin_galois_exists_of_submodule_matrix_lem, coeff_ne_zero_of_val_lem, h_step_hyp_30152⟩ := supp_coeff_exists_of_mvpoly_poly_lem_10 h P hP
  rw [he, Nat.cast_one, one_mul] at h_step_hyp_30152
  rw [w.artin_galois_iff_lem_16 coeff_ne_zero_of_val_lem, h_step_hyp_30152]
  constructor
  · intro hn α
    by_cases hα : P.coeff α = 0
    · simp [hα]
    rw [v.artin_galois_iff_lem_16 hα]
    exact hn.trans (artin_galois_exists_of_submodule_matrix_lem α (MvPolynomial.mem_support_iff.2 hα))
  · intro core_arithmetic_eq_lem_7230
    exact (v.artin_galois_iff_lem_16 (MvPolynomial.mem_support_iff.1 hα₀)).1 (core_arithmetic_eq_lem_7230 α₀)

theorem matrix_linear_eq_lem_4320 {w w' : Place κ L} {v : Place κ Φ} {e e' : ℕ} {ψ : TensorRestricts v →ₐ[κ] TensorRestricts w}
    {ψ' : TensorRestricts v →ₐ[κ] TensorRestricts w'} (h : PolynomialRingsNs106 j μ w v e ψ) (h' : PolynomialRingsNs106 j μ w' v e' ψ') : w' = w := by
  have hP : ∀ P : MvPolynomial σ Φ, eval₂ j.toRingHom μ P ≠ 0 →
      w'.nat_deg_exists_lem (eval₂ j.toRingHom μ P) = w.nat_deg_exists_lem (eval₂ j.toRingHom μ P) := by
    intro P coeff_ne_zero_of_val_lem
    have h1 := (coeff_iff_of_mvpoly_poly_lem_22 hgen h' P (w.nat_deg_exists_lem _)).2 ((coeff_iff_of_mvpoly_poly_lem_22 hgen h P _).1 (w.artin_galois_iff_lem_220 _))
    have h2 := (coeff_iff_of_mvpoly_poly_lem_22 hgen h P (w'.nat_deg_exists_lem _)).2 ((coeff_iff_of_mvpoly_poly_lem_22 hgen h' P _).1 (w'.artin_galois_iff_lem_220 _))
    rw [w'.artin_galois_iff_lem_16 coeff_ne_zero_of_val_lem] at h1
    rw [w.artin_galois_iff_lem_16 coeff_ne_zero_of_val_lem] at h2
    omega
  apply Place.ext
  apply Valuation.ext
  intro x
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨P, Q, rfl⟩ := mvpoly_poly_eq_lem_1974 hgen x
  obtain ⟨h_mem_hyp_3346, h_nat_deg_hyp_20⟩ := div_ne_zero_iff.1 hx
  rw [w'.matrix_linear_eq_lem_226 hx, w.matrix_linear_eq_lem_226 hx, w'.sum_prod_ne_zero_lem_10 h_mem_hyp_3346 h_nat_deg_hyp_20, w.sum_prod_ne_zero_lem_10 h_mem_hyp_3346 h_nat_deg_hyp_20, hP P h_mem_hyp_3346, hP Q h_nat_deg_hyp_20]

theorem matrix_linear_eq_lem_4076 {w : Place κ L} {v : Place κ Φ} {e : ℕ} {ψ : TensorRestricts v →ₐ[κ] TensorRestricts w}
    (h : PolynomialRingsNs106 j μ w v e ψ) : Subfield.closure (Set.range ψ ∪ Set.range fun s => zmodZmodDef w (μ s)) = ⊤ := by
  rw [eq_top_iff]
  intro r _
  set F := Subfield.closure (Set.range ψ ∪ Set.range fun s => zmodZmodDef w (μ s))
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ AlgebraicNumbers : MvPolynomial σ (TensorRestricts v), eval₂ ψ.toRingHom (fun s => zmodZmodDef w (μ s)) AlgebraicNumbers ∈ F := by
    intro AlgebraicNumbers
    induction AlgebraicNumbers using MvPolynomial.induction_on with
    | C a =>
      have ha : ψ a ∈ F := Subfield.subset_closure (Or.inl ⟨a, rfl⟩)
      simpa using ha
    | add p q hp hq => simpa using F.add_mem hp hq
    | mul_X p s hp =>
      have hs : zmodZmodDef w (μ s) ∈ F := Subfield.subset_closure (Or.inr ⟨s, rfl⟩)
      simpa using F.mul_mem hp hs
  obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective r
  obtain ⟨P, Q, hPQ⟩ := mvpoly_poly_eq_lem_1974 hgen (y : L)
  by_cases hQ : Q = 0
  · have hy : y = 0 := Subtype.ext (by simpa [hQ] using hPQ.symm)
    rw [hy, map_zero]; exact F.zero_mem
  obtain ⟨α₀, -, -, h_nat_deg_hyp_20, -⟩ := supp_coeff_exists_of_mvpoly_poly_lem_10 h Q hQ
  obtain ⟨α₁, -, -, hQi, h_step_hyp_9322⟩ := supp_coeff_exists_of_mvpoly_poly_lem v Q hQ
  set c := Q.coeff α₁
  have h_step_hyp_46874 := matrix_linear_eq_of_mvpoly_poly_lem_180 h _ hQi α₁ h_step_hyp_9322
  have h_step_hyp_61088 : ∀ R : MvPolynomial σ Φ, eval₂ j.toRingHom μ (C c⁻¹ * R) = j c⁻¹ * eval₂ j.toRingHom μ R := by
    intro R; rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C]; rfl
  have h_step_hyp_38010 : eval₂ j.toRingHom μ (C c⁻¹ * P) = (y : L) * eval₂ j.toRingHom μ (C c⁻¹ * Q) := by
    rw [h_step_hyp_61088, h_step_hyp_61088, ← hPQ]; field_simp
  have h_mvpoly_poly_ne_zero_hyp_24 : eval₂ j.toRingHom μ (C c⁻¹ * Q) ≠ 0 := by
    intro h0; rw [h0, map_zero] at h_step_hyp_46874; exact zero_ne_one h_step_hyp_46874
  have hPi : ∀ α, v.ArtinGaloisNs3068 ((C c⁻¹ * P).coeff α) 0 := by
    rw [← coeff_iff_of_mvpoly_poly_lem_22 hgen h, Place.artin_galois_iff_lem_30, h_step_hyp_38010, map_mul, h_step_hyp_46874, mul_one]
    exact (Valuation.mem_valuationSubring_iff _ _).1 y.2
  obtain ⟨PolynomialRingsNs1260, h_eq_hyp_7688, -, h_poly_hyp_56⟩ := mvpoly_poly_coeff_exists_lem_28 h _ hPi
  obtain ⟨AlgebraicNumbers, h_le_hyp_11174, -, h_ne_zero_hyp_1326⟩ := mvpoly_poly_coeff_exists_lem_28 h _ hQi
  have h_step_hyp_31542 : IsLocalRing.residue (valDef_28 w) ⟨_, h_le_hyp_11174⟩ ≠ 0 := by
    have hu : IsUnit (⟨_, h_le_hyp_11174⟩ : valDef_28 w) := by
      have hmi : (eval₂ j.toRingHom μ (C c⁻¹ * Q))⁻¹ ∈ valDef_28 w := by
        rw [Valuation.mem_valuationSubring_iff, map_inv₀, h_step_hyp_46874, inv_one]
      exact isUnit_iff_exists_inv.2 ⟨⟨_, hmi⟩, Subtype.ext (mul_inv_cancel₀ h_mvpoly_poly_ne_zero_hyp_24)⟩
    exact (hu.map (IsLocalRing.residue (valDef_28 w))).ne_zero
  have hy : (⟨_, h_eq_hyp_7688⟩ : valDef_28 w) = y * ⟨_, h_le_hyp_11174⟩ := Subtype.ext h_step_hyp_38010
  have hres : IsLocalRing.residue (valDef_28 w) y =
      IsLocalRing.residue (valDef_28 w) ⟨_, h_eq_hyp_7688⟩ / IsLocalRing.residue (valDef_28 w) ⟨_, h_le_hyp_11174⟩ := by
    rw [hy, map_mul, mul_div_cancel_right₀ _ h_step_hyp_31542]
  rw [hres, h_poly_hyp_56, h_ne_zero_hyp_1326]
  exact F.div_mem (matrix_linear_eq_of_mvpoly_poly_lem_12 _) (matrix_linear_eq_of_mvpoly_poly_lem_12 _)


theorem PolynomialRingsNs106.spec {w v e ψ} (h : PolynomialRingsNs106 j μ w v e ψ) : e = 1 ∧
    Subfield.closure (Set.range ψ ∪ Set.range fun s => zmodZmodDef w (μ s)) = ⊤ ∧
    (∀ (P : MvPolynomial σ Φ) (n : ℤ), w.ArtinGaloisNs3068 (eval₂ j.toRingHom μ P) n ↔ ∀ α, v.ArtinGaloisNs3068 (P.coeff α) n) ∧
    ∀ w' e' ψ', PolynomialRingsNs106 j μ w' v e' ψ' → w' = w :=
  ⟨matrix_linear_eq_lem_12392 hgen h, matrix_linear_eq_lem_4076 hgen h, fun P n => coeff_iff_of_mvpoly_poly_lem_22 hgen h P n,
    fun _ _ _ h' => matrix_linear_eq_lem_4320 hgen h h'⟩
end

section
variable [Fintype σ] [Fintype ι] {j : Φ →+* L} {π : σ → ι} {x : σ → Φ} {lam : σ → L}
theorem card_eq_of_inj_lem_6 (b : ι → σ) (hb : Function.Injective b) :
    Fintype.card {s // s ∉ Set.range b} + Fintype.card ι = Fintype.card σ := by
  have h1 := Fintype.card_subtype_compl (fun s => s ∈ Set.range b)
  have h2 : Fintype.card {s // s ∈ Set.range b} = Fintype.card ι := Set.card_range_of_injective hb
  have h3 := Fintype.card_subtype_le (fun s => s ∈ Set.range b)
  omega

theorem matrix_linear_prop_lem_1970 (K : Subfield L) {C : Type} (μ : C → L)
    (h : Subfield.closure ((K : Set L) ∪ Set.range μ) = ⊤) :
    Algebra.IsAlgebraic (Algebra.adjoin K (Set.range μ)) L := by
  set A := Algebra.adjoin K (Set.range μ)
  let T : Subfield L :=
    { (Subalgebra.algebraicClosure A L).toSubring with
      inv_mem' := fun y hy => (IsAlgebraic.inv_iff (R := A)).mpr hy }
  have hT : Subfield.closure ((K : Set L) ∪ Set.range μ) ≤ T := by
    rw [Subfield.closure_le]
    rintro y (hy | ⟨c, rfl⟩)
    · have : y = algebraMap A L (algebraMap K A ⟨y, hy⟩) := rfl
      rw [this]
      exact isAlgebraic_algebraMap _
    · have hm : μ c ∈ A := Algebra.subset_adjoin ⟨c, rfl⟩
      have : μ c = algebraMap A L ⟨μ c, hm⟩ := rfl
      rw [this]
      exact isAlgebraic_algebraMap _
  rw [h] at hT
  exact ⟨fun y => hT (Subfield.mem_top y)⟩

theorem matrix_linear_eq_of_sum_lem_18 (j : Φ →+* L) (π : σ → ι) (x : σ → Φ) (lam : σ → L) (b : ι → σ)
    (hb : ∀ i, π (b i) = i ∧ x (b i) ≠ 0) (hrel : ∀ i, ∑ s with π s = i, lam s * j (x s) = 0) :
    Subfield.closure (Set.range j ∪ Set.range lam) =
      Subfield.closure (Set.range j ∪ Set.range fun s : {s // s ∉ Set.range b} => lam s) := by
  apply le_antisymm
  · rw [Subfield.closure_le]
    rintro y (hy | ⟨s, rfl⟩)
    · exact Subfield.subset_closure (Or.inl hy)
    · by_cases hs : s ∈ Set.range b
      · obtain ⟨i, rfl⟩ := hs
        have hsum := hrel i
        have hmem : b i ∈ Finset.univ.filter (fun s => π s = i) := by simp [(hb i).1]
        rw [← Finset.add_sum_erase _ _ hmem] at hsum
        have hx : j (x (b i)) ≠ 0 := (map_ne_zero j).mpr (hb i).2
        have heq : lam (b i) = -(∑ s ∈ (Finset.univ.filter fun s => π s = i).erase (b i),
            lam s * j (x s)) * (j (x (b i)))⁻¹ := by
          rw [eq_mul_inv_iff_mul_eq₀ hx]
          linear_combination hsum
        rw [heq]
        refine Subfield.mul_mem _ (Subfield.neg_mem _ (Subfield.sum_mem _ fun s hs => ?_))
          (Subfield.inv_mem _ (Subfield.subset_closure (Or.inl ⟨_, rfl⟩)))
        refine Subfield.mul_mem _ ?_ (Subfield.subset_closure (Or.inl ⟨_, rfl⟩))
        apply Subfield.subset_closure
        right
        refine ⟨⟨s, ?_⟩, rfl⟩
        rintro ⟨k, rfl⟩
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hs
        obtain ⟨coeff_ne_zero_of_val_lem, hpi⟩ := hs
        rw [(hb k).1] at hpi
        exact coeff_ne_zero_of_val_lem (hpi ▸ rfl)
      · exact Subfield.subset_closure (Or.inr ⟨⟨s, hs⟩, rfl⟩)
  · apply Subfield.closure_mono
    apply Set.union_subset_union_right
    rintro _ ⟨s, rfl⟩
    exact ⟨s, rfl⟩

theorem sum_iff_lem_16 (b : ι → σ) (hb : ∀ i, π (b i) = i ∧ x (b i) ≠ 0) : CoreArithmeticOneNs j π x lam ↔
    (∀ i, ∑ s with π s = i, lam s * j (x s) = 0) ∧
    AlgebraicIndependent j.fieldRange (fun s : {s // s ∉ Set.range b} => lam s) ∧
    Subfield.closure (Set.range j ∪ Set.range fun s : {s // s ∉ Set.range b} => lam s) = ⊤ := by
  have matrix_linear_eq_lem_7622 : Function.Injective b := fun i k h => by rw [← (hb i).1, ← (hb k).1, h]
  have hcard := card_eq_of_inj_lem_6 b matrix_linear_eq_lem_7622
  have hK : ((j.fieldRange : Subfield L) : Set L) = Set.range j := RingHom.coe_fieldRange j
  constructor
  · intro h
    have hg := h.gen
    rw [matrix_linear_eq_of_sum_lem_18 j π x lam b hb h.rel] at hg
    have halg := matrix_linear_prop_lem_1970 j.fieldRange (fun s : {s // s ∉ Set.range b} => lam s)
      (by rw [hK]; exact hg)
    have matrix_linear_mem_lem_1702 := h.trdeg
    obtain ⟨n, hn⟩ : ∃ n : ℕ, Algebra.trdeg j.fieldRange L = n :=
      Cardinal.lt_aleph0.mp ((self_le_add_right _ _).trans_lt (by rw [matrix_linear_mem_lem_1702]; exact Cardinal.natCast_lt_aleph0))
    rw [hn] at matrix_linear_mem_lem_1702
    have hn' : n + Fintype.card ι = Fintype.card σ := by exact_mod_cast matrix_linear_mem_lem_1702
    have hnc : n = Fintype.card {s // s ∉ Set.range b} := by omega
    refine ⟨h.rel, ?_, hg⟩
    exact (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite j.fieldRange
      (fun s : {s // s ∉ Set.range b} => lam s) (by rw [hn, Cardinal.mk_fintype, hnc])).1
  · rintro ⟨hrel, hind, hg⟩
    refine ⟨hrel, by rw [matrix_linear_eq_of_sum_lem_18 j π x lam b hb hrel]; exact hg, ?_⟩
    have hT := hind.isTranscendenceBasis_iff_isAlgebraic.mpr
      (matrix_linear_prop_lem_1970 j.fieldRange (fun s : {s // s ∉ Set.range b} => lam s) (by rw [hK]; exact hg))
    rw [← hT.cardinalMk_eq_trdeg, Cardinal.mk_fintype]
    exact_mod_cast hcard
theorem mvpoly_poly_eq_lem_1470 (T : Type) :
    AlgebraicIndependent (IsScalarTower.toAlgHom κ Φ (FractionRing (MvPolynomial T Φ))).toRingHom.fieldRange
      (fun t : T => algebraMap (MvPolynomial T Φ) (FractionRing (MvPolynomial T Φ)) (X t)) := by
  have hs : Function.Surjective (IsScalarTower.toAlgHom κ Φ (FractionRing (MvPolynomial T Φ))).toRingHom.rangeRestrictField := by
    rintro ⟨y, hy⟩
    obtain ⟨a, rfl⟩ := RingHom.mem_fieldRange.1 hy
    exact ⟨a, rfl⟩
  exact (MvPolynomial.algebraicIndependent_X T Φ).ringHom_of_comp_eq _ _ hs
    (IsFractionRing.injective (MvPolynomial T Φ) (FractionRing (MvPolynomial T Φ))) (by
      ext a
      exact IsScalarTower.algebraMap_apply Φ (MvPolynomial T Φ) (FractionRing (MvPolynomial T Φ)) a)

theorem mvpoly_poly_eq_lem_1208 (T : Type) :
    Subfield.closure (Set.range (IsScalarTower.toAlgHom κ Φ (FractionRing (MvPolynomial T Φ))).toRingHom ∪
      Set.range (fun t : T => algebraMap (MvPolynomial T Φ) (FractionRing (MvPolynomial T Φ)) (X t))) = ⊤ := by
  set S := Subfield.closure (Set.range (IsScalarTower.toAlgHom κ Φ (FractionRing (MvPolynomial T Φ))).toRingHom ∪
      Set.range (fun t : T => algebraMap (MvPolynomial T Φ) (FractionRing (MvPolynomial T Φ)) (X t)))
  have key : ∀ p : MvPolynomial T Φ, algebraMap (MvPolynomial T Φ) (FractionRing (MvPolynomial T Φ)) p ∈ S := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      apply Subfield.subset_closure
      left
      refine ⟨a, ?_⟩
      rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
      rfl
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p t hp =>
      rw [map_mul]
      exact mul_mem hp (Subfield.subset_closure (Or.inr ⟨t, rfl⟩))
  rw [eq_top_iff]
  intro z _
  obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial T Φ) z
  exact div_mem (key p) (key q)

theorem MatrixLinearStruct320 (π : σ → ι) (x : σ → Φ) (h : ∀ i, ∃ s, π s = i ∧ x s ≠ 0) : ∃ (L : Type) (_ : Field L) (_ : Algebra κ L)
    (j : Φ →ₐ[κ] L) (lam : σ → L), CoreArithmeticOneNs j.toRingHom π x lam := by
  choose b hb using h
  let T := {s // s ∉ Set.range b}
  let j := IsScalarTower.toAlgHom κ Φ (FractionRing (MvPolynomial T Φ))
  let Y : σ → FractionRing (MvPolynomial T Φ) := fun t =>
    if ht : t ∈ Set.range b then 0 else algebraMap (MvPolynomial T Φ) _ (X ⟨t, ht⟩)
  let lam : σ → FractionRing (MvPolynomial T Φ) := fun s => Y s +
    if s ∈ Set.range b then -(∑ t with π t = π s, Y t * j (x t)) / j (x s) else 0
  refine ⟨FractionRing (MvPolynomial T Φ), inferInstance, inferInstance, j, lam, ?_⟩
  have hl : (fun s : T => lam s) = fun t => algebraMap (MvPolynomial T Φ) (FractionRing (MvPolynomial T Φ)) (X t) := by
    funext s
    simp only [lam, Y, s.2, dite_false, ite_false, add_zero]
    rfl
  rw [sum_iff_lem_16 b hb, hl]
  refine ⟨?_, mvpoly_poly_eq_lem_1470 T, mvpoly_poly_eq_lem_1208 T⟩
  intro i
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  have h2 : ∑ s with π s = i, (if s ∈ Set.range b then -(∑ t with π t = π s, Y t * j (x t)) / j (x s) else 0) * j (x s) =
      -(∑ t with π t = i, Y t * j (x t)) := by
    rw [Finset.sum_eq_single_of_mem (b i) (by simp [(hb i).1])]
    · have hx : j (x (b i)) ≠ 0 := (map_ne_zero_iff _ j.toRingHom.injective).2 (hb i).2
      have hm : b i ∈ Set.range b := ⟨i, rfl⟩
      simp only [hm, ite_true, (hb i).1]
      exact div_mul_cancel₀ _ hx
    · intro s hs coeff_ne_zero_of_val_lem
      have hs' : s ∉ Set.range b := by
        rintro ⟨k, rfl⟩
        simp only [Finset.mem_filter] at hs
        rw [(hb k).1] at hs
        exact coeff_ne_zero_of_val_lem (by rw [hs.2])
      simp [hs']
  simp only [lam, add_mul, Finset.sum_add_distrib, h2]
  exact add_neg_cancel _
theorem mvpoly_poly_eq_lem_2050 {τ : Type} (j₀ : Φ →+* L) (μ : τ → L)
    (hμ : AlgebraicIndependent j₀.fieldRange μ) (hg : Subfield.closure (Set.range j₀ ∪ Set.range μ) = ⊤) :
    ∃ F : FractionRing (MvPolynomial τ Φ) ≃+* L,
      (∀ a, F (algebraMap _ _ (C a : MvPolynomial τ Φ)) = j₀ a) ∧
        ∀ t, F (algebraMap _ _ (X t : MvPolynomial τ Φ)) = μ t := by
  have hinj : Function.Injective (eval₂Hom j₀ μ) := by
    have h1 : (eval₂Hom j₀ μ : MvPolynomial τ Φ →+* L) =
        (aeval μ : MvPolynomial τ j₀.fieldRange →ₐ[j₀.fieldRange] L).toRingHom.comp
          (MvPolynomial.map j₀.rangeRestrictField) := by
      ext <;> simp
      rfl
    rw [h1, RingHom.coe_comp]
    exact (algebraicIndependent_iff_injective_aeval.mp hμ).comp
      (MvPolynomial.map_injective _ j₀.rangeRestrictField.injective)
  let G := IsFractionRing.lift (K := FractionRing (MvPolynomial τ Φ)) hinj
  have hsurj : Function.Surjective G := by
    rw [← RingHom.fieldRange_eq_top_iff, eq_top_iff, ← hg, Subfield.closure_le]
    rintro _ (⟨a, rfl⟩ | ⟨t, rfl⟩)
    · exact ⟨algebraMap _ _ (C a : MvPolynomial τ Φ), by simp only [G, IsFractionRing.lift_algebraMap]; simp⟩
    · exact ⟨algebraMap _ _ (X t : MvPolynomial τ Φ), by simp only [G, IsFractionRing.lift_algebraMap]; simp⟩
  have hbij : Function.Bijective G := ⟨G.injective, hsurj⟩
  refine ⟨RingEquiv.ofBijective G hbij, ?_, ?_⟩ <;> intro _ <;>
    simp only [RingEquiv.ofBijective_apply, G, IsFractionRing.lift_algebraMap] <;> simp
theorem CoreArithmeticOneNs.convex_measure_mem_lem_14 {L' : Type} [Field L'] {j' : Φ →+* L'} {h_step_hyp_60558 : σ → L'} (hx : ∀ i, ∃ s, π s = i ∧ x s ≠ 0)
    (h : CoreArithmeticOneNs j π x lam) (h' : CoreArithmeticOneNs j' π x h_step_hyp_60558) : ∃ e : L ≃+* L', (∀ a, e (j a) = j' a) ∧ ∀ s, e (lam s) = h_step_hyp_60558 s := by
  choose b hb using hx
  obtain ⟨hrel, hind, hgen⟩ := (sum_iff_lem_16 b hb).mp h
  obtain ⟨-, h_inj_hyp_40, h_step_hyp_46490⟩ := (sum_iff_lem_16 b hb).mp h'
  obtain ⟨F, h_step_hyp_51402, h_mem_hyp_3392⟩ := mvpoly_poly_eq_lem_2050 j _ hind hgen
  obtain ⟨F', h_step_hyp_16556, h_step_hyp_1738⟩ := mvpoly_poly_eq_lem_2050 j' _ h_inj_hyp_40 h_step_hyp_46490
  have h_sum_hyp_324 := h'.rel
  let e : L ≃+* L' := F.symm.trans F'
  have he : ∀ a, e (j a) = j' a := by
    intro a
    simp only [e, RingEquiv.trans_apply]
    rw [← h_step_hyp_51402 a, RingEquiv.symm_apply_apply, h_step_hyp_16556]
  have h_supp_mem_hyp_54 : ∀ s, s ∉ Set.range b → e (lam s) = h_step_hyp_60558 s := by
    intro s hs
    simp only [e, RingEquiv.trans_apply]
    rw [← h_mem_hyp_3392 ⟨s, hs⟩, RingEquiv.symm_apply_apply, h_step_hyp_1738 ⟨s, hs⟩]
  refine ⟨e, he, fun s => ?_⟩
  by_cases hs : s ∈ Set.range b
  swap
  · exact h_supp_mem_hyp_54 s hs
  obtain ⟨i, rfl⟩ := hs
  have hm : b i ∈ Finset.univ.filter (fun s => π s = i) := by simp [(hb i).1]
  have h1 := congrArg e (hrel i)
  have h2 := h_sum_hyp_324 i
  rw [map_sum, map_zero] at h1
  simp only [map_mul, he] at h1
  rw [← Finset.add_sum_erase _ _ hm] at h1 h2
  have hS : ∑ s ∈ (Finset.univ.filter (fun s => π s = i)).erase (b i), e (lam s) * j' (x s) =
      ∑ s ∈ (Finset.univ.filter (fun s => π s = i)).erase (b i), h_step_hyp_60558 s * j' (x s) := by
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [h_supp_mem_hyp_54 s]
    rintro ⟨i', rfl⟩
    have hs1 := Finset.mem_of_mem_erase hs
    have det_eq_lem_132 := Finset.ne_of_mem_erase hs
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, (hb i').1] at hs1
    exact det_eq_lem_132 (by rw [hs1])
  rw [hS] at h1
  have h3 : e (lam (b i)) * j' (x (b i)) = h_step_hyp_60558 (b i) * j' (x (b i)) := by
    linear_combination h1 - h2
  exact mul_right_cancel₀ ((map_ne_zero j').mpr (hb i).2) h3
theorem ideal_mem_of_mvpoly_poly_lem_6 {R τ : Type} [CommRing R] (q : MvPolynomial τ R)
    (f : MvPolynomial τ R →ₐ[R] MvPolynomial τ R) (hf : ∀ t, X t - f (X t) ∈ Ideal.span {q})
    (P : MvPolynomial τ R) : P - f P ∈ Ideal.span {q} := by
  have hc : (Ideal.Quotient.mkₐ R (Ideal.span {q})).comp f = Ideal.Quotient.mkₐ R (Ideal.span {q}) := by
    refine MvPolynomial.algHom_ext fun t => ?_
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
    exact (Ideal.Quotient.eq.mpr (hf t)).symm
  have := congrArg (fun g => g P) hc
  simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at this
  exact Ideal.Quotient.eq.mp this.symm

theorem CoreArithmeticOneNs.card_eq_lem_12 [Unique ι] (h : CoreArithmeticOneNs j π x lam) (hx : ∃ s, x s ≠ 0) (P : MvPolynomial σ Φ) :
    eval₂ j lam P = 0 ↔ (∑ s, X s * C (x s)) ∣ P := by
  obtain ⟨s0, hs0⟩ := hx
  have hr : ∑ s, lam s * j (x s) = 0 := by
    have := h.rel default
    rwa [Finset.filter_true_of_mem (fun s _ => Subsingleton.elim (π s) default)] at this
  have hl : eval₂ j lam (∑ s, X s * C (x s)) = 0 := by
    rw [eval₂_sum]; simpa [eval₂_mul, eval₂_X, eval₂_C] using hr
  constructor
  · intro hP
    set b : ι → σ := fun _ => s0 with h_step_hyp_54758
    have hb : ∀ i, π (b i) = i ∧ x (b i) ≠ 0 := fun i => ⟨Subsingleton.elim _ _, hs0⟩
    have h_lin_indep_hyp_28 := ((sum_iff_lem_16 b hb).1 h).2.1
    have hmem : ∀ s, s ∈ Set.range b ↔ s = s0 := fun s =>
      ⟨fun ⟨_, hi⟩ => hi.symm, fun hs => ⟨default, hs.symm⟩⟩
    have hind : AlgebraicIndependent j.fieldRange (fun t : {s // s ≠ s0} => lam t.1) :=
      h_lin_indep_hyp_28.comp (fun t : {s // s ≠ s0} => (⟨t.1, by rw [hmem]; exact t.2⟩ : {s // s ∉ Set.range b}))
        (fun a c hac => Subtype.ext (by simpa using congrArg Subtype.val hac))
    let r : MvPolynomial {s // s ≠ s0} Φ := -C (x s0)⁻¹ * ∑ t : {s // s ≠ s0}, X t * C (x t.1)
    let g : σ → MvPolynomial {s // s ≠ s0} Φ := fun s => if hs : s = s0 then r else X ⟨s, hs⟩
    let f : MvPolynomial σ Φ →ₐ[Φ] MvPolynomial σ Φ := (rename Subtype.val).comp (aeval g)
    have hsplit : (∑ s, X s * C (x s) : MvPolynomial σ Φ) =
        X s0 * C (x s0) + ∑ t : {s // s ≠ s0}, X t.1 * C (x t.1) :=
      Fintype.sum_eq_add_sum_subtype_ne _ s0
    have hf : ∀ s, X s - f (X s) ∈ Ideal.span {∑ s, X s * C (x s)} := by
      intro s
      by_cases hs : s = s0
      · subst hs
        rw [Ideal.mem_span_singleton']
        refine ⟨C (x s)⁻¹, ?_⟩
        have hc : C (x s)⁻¹ * (X s * C (x s)) = (X s : MvPolynomial σ Φ) := by
          rw [mul_comm, mul_assoc, ← C_mul, mul_inv_cancel₀ hs0, C_1, mul_one]
        simp only [f, g, r, AlgHom.comp_apply, aeval_X, dite_true, map_neg, map_mul, rename_C,
          map_sum, rename_X, hsplit, mul_add, hc]
        ring
      · simp [f, g, hs]
    have h1 := ideal_mem_of_mvpoly_poly_lem_6 _ f hf P
    obtain ⟨Q, hQ⟩ := Ideal.mem_span_singleton'.mp h1
    have hfP : eval₂ j lam (f P) = 0 := by
      have : f P = P - Q * ∑ s, X s * C (x s) := by rw [hQ]; ring
      rw [this, eval₂_sub, eval₂_mul, hP, hl, mul_zero, sub_zero]
    have hg0 : aeval g P = 0 := by
      have e1 : eval₂ j lam (f P) = aeval (fun t : {s // s ≠ s0} => lam t.1)
          (map j.rangeRestrictField (aeval g P)) := by
        simp only [f, AlgHom.comp_apply, eval₂_rename, aeval_def, eval₂_map]
        rfl
      rw [e1] at hfP
      have := algebraicIndependent_iff_injective_aeval.mp hind (hfP.trans (map_zero _).symm)
      exact map_injective _ j.rangeRestrictField.injective (this.trans (map_zero _).symm)
    have h_step_hyp_59970 : f P = 0 := by simp only [f, AlgHom.comp_apply, hg0, map_zero]
    rw [h_step_hyp_59970, sub_zero] at h1
    exact Ideal.mem_span_singleton.mp h1
  · rintro ⟨Q, rfl⟩
    rw [eval₂_mul, hl, zero_mul]
end

section
variable [Fintype σ] [Fintype ι] [Algebra κ L] {j : Φ →ₐ[κ] L} {π : σ → ι} {x : σ → Φ} {lam : σ → L} {l l' : List (Finset Φ)}
open scoped algebraAdjoinAdjoin in
theorem card_iff_lem_32 (y : σ → L) :
    Algebra.trdeg κ (adjoin κ (Set.range y)) ≤ Fintype.card σ ∧
      (AlgebraicIndependent κ y ↔ Algebra.trdeg κ (adjoin κ (Set.range y)) = Fintype.card σ) := by
  set A := Algebra.adjoin κ (Set.range y)
  have hK : Algebra.trdeg κ (adjoin κ (Set.range y)) = Algebra.trdeg κ A := by
    rw [← trdeg_add_eq κ A, trdeg_eq_zero (R := A), add_zero]
  let y' : σ → A := fun i => ⟨y i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have hy : (A.val ∘ y') = y := rfl
  have htop : Algebra.adjoin κ (Set.range y') = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨a, ha⟩ -
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact Algebra.subset_adjoin ⟨i, rfl⟩
    | algebraMap r => exact Subalgebra.algebraMap_mem _ r
    | add x z hx hz ihx ihz => exact Subalgebra.add_mem _ ihx ihz
    | mul x z hx hz ihx ihz => exact Subalgebra.mul_mem _ ihx ihz
  have : Algebra.IsAlgebraic (Algebra.adjoin κ (Set.range y')) A := ⟨fun a => by
    have h := isAlgebraic_algebraMap (R := Algebra.adjoin κ (Set.range y')) (A := A)
      (⟨a, htop ▸ Algebra.mem_top⟩ : Algebra.adjoin κ (Set.range y'))
    exact h⟩
  have hle : Algebra.trdeg κ A ≤ Fintype.card σ := by
    refine (Algebra.IsAlgebraic.trdeg_le_cardinalMk κ (Set.range y')).trans ?_
    rw [← Cardinal.mk_fintype]
    exact Cardinal.mk_range_le
  rw [hK]
  refine ⟨hle, fun h => le_antisymm hle ?_, fun h => ?_⟩
  · have h' : AlgebraicIndependent κ y' := AlgebraicIndependent.of_comp A.val h
    rw [← Cardinal.mk_fintype]
    exact h'.cardinalMk_le_trdeg
  · have hb := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite κ y'
      (by rw [h, Cardinal.mk_fintype])
    exact hb.1.map' (f := A.val) Subtype.val_injective
theorem CoreArithmeticOneNs.card_iff_lem_12 [Algebra.EssFiniteType κ Φ] (h : CoreArithmeticOneNs j.toRingHom π x lam) :
    Algebra.EssFiniteType (adjoin κ (Set.range lam)) L ∧ Algebra.trdeg κ L + Fintype.card ι = Algebra.trdeg κ Φ + Fintype.card σ ∧
    (AlgebraicIndependent κ lam ↔ Algebra.trdeg (adjoin κ (Set.range lam)) L + Fintype.card ι = Algebra.trdeg κ Φ) := by
  obtain ⟨-, gen, matrix_linear_mem_lem_1702⟩ := h
  have hE : Algebra.trdeg κ Φ = Algebra.trdeg κ j.fieldRange :=
    (AlgEquiv.ofInjectiveField j).trdeg_eq.trans (by rw [← AlgHom.fieldRange_toSubalgebra]; rfl)
  have h_step_hyp_2966 : Algebra.trdeg j.fieldRange L + Fintype.card ι = Fintype.card σ := matrix_linear_mem_lem_1702
  have hL : Algebra.trdeg κ L = Algebra.trdeg κ Φ + Algebra.trdeg j.fieldRange L := by
    rw [hE]; exact (trdeg_add_eq κ j.fieldRange).symm
  have h2 : Algebra.trdeg κ L + Fintype.card ι = Algebra.trdeg κ Φ + Fintype.card σ := by
    rw [hL, add_assoc, h_step_hyp_2966]
  have deriv_sum_eq_of_diff_lem_2 : Algebra.EssFiniteType κ L := by
    obtain ⟨s, hs⟩ := fg_top κ Φ
    rw [← fg_top_iff]
    refine fg_def.2 ⟨j '' s ∪ Set.range lam, (s.finite_toSet.image _).union (Set.finite_range _), ?_⟩
    rw [eq_top_iff]
    have h1 : Set.range j ⊆ adjoin κ (j '' s ∪ Set.range lam) := by
      rintro _ ⟨a, rfl⟩
      have ha : j a ∈ (adjoin κ (s : Set Φ)).map j := ⟨a, by rw [hs]; trivial, rfl⟩
      rw [adjoin_map] at ha
      exact adjoin.mono _ _ _ Set.subset_union_left ha
    have h3 : Set.range lam ⊆ adjoin κ (j '' s ∪ Set.range lam) := fun z hz => subset_adjoin _ _ (Or.inr hz)
    intro z _
    have hz : z ∈ Subfield.closure (Set.range j.toRingHom ∪ Set.range lam) := by rw [gen]; trivial
    exact (Subfield.closure_le (t := (adjoin κ (j '' s ∪ Set.range lam)).toSubfield)).2 (Set.union_subset h1 h3) hz
  refine ⟨Algebra.EssFiniteType.of_comp κ (adjoin κ (Set.range lam)) L, h2, ?_⟩
  obtain ⟨hle, hiff⟩ := card_iff_lem_32 (κ := κ) lam
  rw [hiff]
  have matrix_linear_le_lem_250 := trdeg_add_eq κ (adjoin κ (Set.range lam)) (A := L)
  have hfin : Algebra.trdeg κ L < Cardinal.aleph0 := trdeg_lt_aleph0 κ L
  obtain ⟨d, hd⟩ := Cardinal.lt_aleph0.1 hfin
  obtain ⟨a, ha⟩ := Cardinal.lt_aleph0.1 ((le_self_add).trans_lt (matrix_linear_le_lem_250 ▸ hfin))
  obtain ⟨b, hb⟩ := Cardinal.lt_aleph0.1 ((le_add_self).trans_lt (matrix_linear_le_lem_250 ▸ hfin))
  obtain ⟨c, hc⟩ := Cardinal.lt_aleph0.1 ((le_self_add).trans_lt (hL ▸ hfin))
  rw [ha, hb, hd] at matrix_linear_le_lem_250
  rw [hd, hc] at h2
  rw [ha, hb, hc]
  norm_cast at matrix_linear_le_lem_250 h2 ⊢
  omega
theorem matrix_linear_mem_of_sum_lem_4 (τ K' : Type) [Field K'] (M : Subfield K') (T : Finset τ) (s0 : τ) (hs0 : s0 ∈ T)
    (μ c : τ → K') (hc : c s0 ≠ 0) (hrel : ∑ s ∈ T, μ s * c s = 0)
    (hM : ∀ s ∈ T, s ≠ s0 → μ s ∈ M) (hcM : ∀ s ∈ T, c s ∈ M) : μ s0 ∈ M := by
  have h1 := Finset.add_sum_erase T (fun s => μ s * c s) hs0
  rw [hrel] at h1
  have h2 : μ s0 = -(∑ s ∈ T.erase s0, μ s * c s) / c s0 := by
    rw [eq_div_iff hc]
    linear_combination h1
  rw [h2]
  refine M.div_mem (M.neg_mem (M.sum_mem fun s hs => ?_)) (hcM s0 hs0)
  obtain ⟨coeff_ne_zero_of_val_lem, h_sum_hyp_338⟩ := Finset.mem_erase.mp hs
  exact M.mul_mem (hM s h_sum_hyp_338 coeff_ne_zero_of_val_lem) (hcM s h_sum_hyp_338)

theorem matrix_linear_prop_lem_246 (τ R : Type) [CommRing R] [Algebra R L] (F : Subfield L)
    (hF : ∀ y, y ∈ F ↔ ∃ r, algebraMap R L r = y) (μ : τ → L) (h : AlgebraicIndependent R μ) :
    AlgebraicIndependent F μ := by
  have := h.ringHom_of_comp_eq ((algebraMap R L).codRestrict F (fun r => (hF _).2 ⟨r, rfl⟩))
    (RingHom.id L) (fun y => by obtain ⟨r, hr⟩ := (hF y.1).1 y.2; exact ⟨r, Subtype.ext hr⟩)
    (fun a b hab => hab) (RingHom.ext fun r => rfl)
  exact this

theorem CoreArithmeticOneNs.IsInjProdExistsPred {σ' : Type} [Fintype σ'] (ρ : σ → σ') (hρ : ρ.Surjective) (π' : σ' → ι) (x' : σ' → Φ)
    (hx : ∀ i, ∃ s, π' s = i ∧ x' s ≠ 0) (h : CoreArithmeticOneNs j.toRingHom (π' ∘ ρ) (x' ∘ ρ) lam) : ∃ (L' : Type) (_ : Field L')
    (_ : Algebra κ L') (j' : Φ →ₐ[κ] L') (h_step_hyp_60558 : σ' → L'), CoreArithmeticOneNs j'.toRingHom π' x' h_step_hyp_60558 ∧
      Module.finrank (adjoin κ (Set.range h_step_hyp_60558)) L' = Module.finrank (adjoin κ (Set.range lam)) L := by
  classical
  set t : σ' → σ := Function.surjInv hρ with h_step_hyp_29808
  have ht : ∀ s', ρ (t s') = s' := Function.surjInv_eq hρ
  have h_inj_hyp_230 : Function.Injective t := fun a b hab => by rw [← ht a, ← ht b, hab]
  choose b' hb' using hx
  have h_inj_hyp_34 : Function.Injective b' := fun a b hab => by rw [← (hb' a).1, ← (hb' b).1, hab]
  let h_step_hyp_17272 : σ' → L := fun s' => ∑ s with ρ s = s', lam s
  have h_sum_hyp_192 : ∀ i, ∑ s' with π' s' = i, h_step_hyp_17272 s' * j (x' s') = 0 := by
    intro i
    have key : ∀ s' ∈ (Finset.univ.filter fun s' => π' s' = i), h_step_hyp_17272 s' * j (x' s') =
        ∑ s ∈ (Finset.univ.filter fun s => π' (ρ s) = i) with ρ s = s', lam s * j (x' (ρ s)) := by
      intro s' hs'
      simp only [h_step_hyp_17272]
      rw [Finset.sum_mul, Finset.filter_filter]
      refine Finset.sum_congr ?_ (fun s hs => ?_)
      · ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs' ⊢
        constructor
        · intro e; exact ⟨by rw [e]; exact hs', e⟩
        · exact fun e => e.2
      · rw [(Finset.mem_filter.mp hs).2.2]
    have h_step_hyp_26934 := Finset.sum_fiberwise_of_maps_to (s := Finset.univ.filter fun s => π' (ρ s) = i)
      (t := Finset.univ.filter fun s' => π' s' = i) (g := ρ) (fun s hs => by simpa using hs)
      (fun s => lam s * j (x' (ρ s)))
    have h2 : ∑ s ∈ Finset.univ.filter (fun s => π' (ρ s) = i), lam s * j (x' (ρ s)) = 0 := by
      simpa using h.rel i
    rw [Finset.sum_congr rfl key]
    refine Eq.trans ?_ h2
    convert h_step_hyp_26934 using 3
  have h_card_le_hyp_88 : Fintype.card σ' ≤ Fintype.card σ := Fintype.card_le_of_injective t h_inj_hyp_230
  have h_card_le_hyp_66 : Fintype.card ι ≤ Fintype.card σ' := Fintype.card_le_of_injective b' h_inj_hyp_34
  obtain ⟨n, hn⟩ : ∃ n : ℕ, Algebra.trdeg j.toRingHom.fieldRange L = n := by
    have h1 := h.trdeg
    have : Algebra.trdeg j.toRingHom.fieldRange L < Cardinal.aleph0 := by
      calc _ ≤ Algebra.trdeg j.toRingHom.fieldRange L + Fintype.card ι := le_self_add
        _ = Fintype.card σ := h1
        _ < _ := Cardinal.natCast_lt_aleph0
    exact Cardinal.lt_aleph0.mp this
  have hn' : n + Fintype.card ι = Fintype.card σ := by
    have h1 := h.trdeg
    rw [hn] at h1
    exact_mod_cast h1
  have hE : Fintype.card {s : σ // s ∉ Set.range t} = Fintype.card σ - Fintype.card σ' := by
    rw [Fintype.card_subtype_compl]
    congr 1
    convert Fintype.card_congr (Equiv.ofInjective t h_inj_hyp_230).symm
  have hD : Fintype.card {s' : σ' // s' ∉ Set.range b'} = Fintype.card σ' - Fintype.card ι := by
    rw [Fintype.card_subtype_compl]
    congr 1
    convert Fintype.card_congr (Equiv.ofInjective b' h_inj_hyp_34).symm
  have hle : Cardinal.mk ({s : σ // s ∉ Set.range t} ⊕ {s' : σ' // s' ∉ Set.range b'}) ≤
      Algebra.trdeg j.toRingHom.fieldRange L := by
    rw [hn, Cardinal.mk_fintype, Fintype.card_sum, hE, hD]
    exact_mod_cast (by omega : Fintype.card σ - Fintype.card σ' + (Fintype.card σ' - Fintype.card ι) ≤ n)
  have h_step_hyp_13908 : ∀ M : Subfield L, (∀ a, j a ∈ M) → (∀ d : {s' : σ' // s' ∉ Set.range b'}, h_step_hyp_17272 d.1 ∈ M) →
      ∀ s', h_step_hyp_17272 s' ∈ M := by
    intro M hj hd s'
    by_cases hs : s' ∈ Set.range b'
    · obtain ⟨i, rfl⟩ := hs
      refine matrix_linear_mem_of_sum_lem_4 σ' L M (Finset.univ.filter fun s' => π' s' = i) (b' i) (by simp [(hb' i).1])
        h_step_hyp_17272 (fun s' => j (x' s')) (by rw [Ne, map_eq_zero]; exact (hb' i).2) (h_sum_hyp_192 i) (fun s hs coeff_ne_zero_of_val_lem => ?_)
        (fun s _ => hj _)
      refine hd ⟨s, ?_⟩
      rintro ⟨k, rfl⟩
      have : k = i := by simpa [(hb' k).1] using hs
      exact coeff_ne_zero_of_val_lem (by rw [this])
    · exact hd ⟨s', hs⟩
  have h_step_hyp_52012 : ∀ M : Subfield L, (∀ s', h_step_hyp_17272 s' ∈ M) → (∀ e : {s : σ // s ∉ Set.range t}, lam e.1 ∈ M) →
      ∀ s, lam s ∈ M := by
    intro M hM he s
    by_cases hs : s ∈ Set.range t
    · obtain ⟨s', rfl⟩ := hs
      have h1 : h_step_hyp_17272 s' = lam (t s') + ∑ s ∈ (Finset.univ.filter fun s => ρ s = s').erase (t s'), lam s :=
        (Finset.add_sum_erase _ _ (by simp [ht])).symm
      have h2 : lam (t s') = h_step_hyp_17272 s' - ∑ s ∈ (Finset.univ.filter fun s => ρ s = s').erase (t s'), lam s := by
        rw [h1]; ring
      rw [h2]
      refine M.sub_mem (hM s') (M.sum_mem fun s hs => he ⟨s, ?_⟩)
      rintro ⟨s'', rfl⟩
      obtain ⟨coeff_ne_zero_of_val_lem, hs1⟩ := Finset.mem_erase.mp hs
      have : s'' = s' := by simpa [ht] using hs1
      exact coeff_ne_zero_of_val_lem (by rw [this])
    · exact he ⟨s, hs⟩
  let g : {s : σ // s ∉ Set.range t} ⊕ {s' : σ' // s' ∉ Set.range b'} → L :=
    Sum.elim (fun e => lam e.1) (fun d => h_step_hyp_17272 d.1)
  have hgen : Subfield.closure (Set.range j ∪ Set.range g) = ⊤ := by
    set M := Subfield.closure (Set.range j ∪ Set.range g) with hM
    have hj : ∀ a, j a ∈ M := fun a => Subfield.subset_closure (Or.inl ⟨a, rfl⟩)
    have hl := h_step_hyp_52012 M (h_step_hyp_13908 M hj fun d => Subfield.subset_closure (Or.inr ⟨Sum.inr d, rfl⟩))
      fun e => Subfield.subset_closure (Or.inr ⟨Sum.inl e, rfl⟩)
    refine top_unique ?_
    rw [← h.gen, Subfield.closure_le]
    rintro _ (⟨a, rfl⟩ | ⟨s, rfl⟩)
    · exact hj a
    · exact hl s
  have htop : IntermediateField.adjoin j.toRingHom.fieldRange (Set.range g) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have : y ∈ Subfield.closure (Set.range j ∪ Set.range g) := by rw [hgen]; trivial
    refine (Subfield.closure_le (t := (IntermediateField.adjoin j.toRingHom.fieldRange (Set.range g)).toSubfield)).mpr
      ?_ this
    rintro _ (⟨a, rfl⟩ | ⟨k, rfl⟩)
    · exact IntermediateField.algebraMap_mem _ (⟨j a, RingHom.mem_fieldRange.mpr ⟨a, rfl⟩⟩ : j.toRingHom.fieldRange)
    · exact IntermediateField.subset_adjoin _ _ ⟨k, rfl⟩
  have h_step_hyp_4280 : Algebra.IsAlgebraic (IntermediateField.adjoin j.toRingHom.fieldRange (Set.range g)) L := by
    refine ⟨fun y => ?_⟩
    have hy : y ∈ IntermediateField.adjoin j.toRingHom.fieldRange (Set.range g) := by rw [htop]; trivial
    exact isAlgebraic_algebraMap (⟨y, hy⟩ : IntermediateField.adjoin j.toRingHom.fieldRange (Set.range g))
  have halg : Algebra.IsAlgebraic (Algebra.adjoin j.toRingHom.fieldRange (Set.range g)) L :=
    IntermediateField.isAlgebraic_adjoin_iff_top.mp h_step_hyp_4280
  have hbasis : IsTranscendenceBasis j.toRingHom.fieldRange g :=
    Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite _ g hle
  have hind := AlgebraicIndependent.sumElim_iff.mp hbasis.1
  let K : IntermediateField κ L := IntermediateField.adjoin κ (Set.range j ∪ Set.range h_step_hyp_17272)
  have h_step_hyp_45132 : ∀ a, j a ∈ K := fun a => IntermediateField.subset_adjoin _ _ (Or.inl ⟨a, rfl⟩)
  have h_eq_hyp_1922 : ∀ s', h_step_hyp_17272 s' ∈ K := fun s' => IntermediateField.subset_adjoin _ _ (Or.inr ⟨s', rfl⟩)
  let j' : Φ →ₐ[κ] K := j.codRestrict K.toSubalgebra h_step_hyp_45132
  let h_step_hyp_60558 : σ' → K := fun s' => ⟨h_step_hyp_17272 s', h_eq_hyp_1922 s'⟩
  refine ⟨K, inferInstance, inferInstance, j', h_step_hyp_60558, ?_, ?_⟩
  · rw [sum_iff_lem_16 b' hb']
    refine ⟨fun i => ?_, ?_, ?_⟩
    · apply Subtype.val_injective
      have h_step_hyp_49478 : ∀ a, ((j.codRestrict K.toSubalgebra h_step_hyp_45132 a : K) : L) = j a := fun a => rfl
      simpa [h_step_hyp_60558, j', h_step_hyp_49478] using h_sum_hyp_192 i
    · refine AlgebraicIndependent.of_ringHom_of_comp_eq
        ((K.val.toRingHom).restrict j'.toRingHom.fieldRange j.toRingHom.fieldRange ?_) K.val hind.1 ?_ ?_
      · intro y hy
        obtain ⟨a, rfl⟩ := RingHom.mem_fieldRange.mp hy
        exact RingHom.mem_fieldRange.mpr ⟨a, rfl⟩
      · intro a b hab
        have h1 := congrArg Subtype.val hab
        apply Subtype.ext
        apply Subtype.ext
        exact h1
      · exact RingHom.ext fun y => rfl
    · set N := Subfield.closure (Set.range j'.toRingHom ∪ Set.range fun d : {s' : σ' // s' ∉ Set.range b'} => h_step_hyp_60558 d)
        with hN
      have hj' : ∀ a, j a ∈ N.map K.val.toRingHom :=
        fun a => Subfield.mem_map.mpr ⟨j' a, Subfield.subset_closure (Or.inl ⟨a, rfl⟩), rfl⟩
      have hd' : ∀ d : {s' : σ' // s' ∉ Set.range b'}, h_step_hyp_17272 d.1 ∈ N.map K.val.toRingHom :=
        fun d => Subfield.mem_map.mpr ⟨h_step_hyp_60558 d, Subfield.subset_closure (Or.inr ⟨d, rfl⟩), rfl⟩
      have core_arithmetic_eq_lem_7230 := h_step_hyp_13908 _ hj' hd'
      have h_le_hyp_2772 : K.toSubfield ≤ N.map K.val.toRingHom := by
        show Subfield.closure (Set.range (algebraMap κ L) ∪ (Set.range j ∪ Set.range h_step_hyp_17272)) ≤ _
        rw [Subfield.closure_le]
        rintro _ (⟨c, rfl⟩ | ⟨a, rfl⟩ | ⟨s', rfl⟩)
        · rw [← j.commutes c]; exact hj' _
        · exact hj' a
        · exact core_arithmetic_eq_lem_7230 s'
      refine eq_top_iff.mpr fun y _ => ?_
      obtain ⟨z, hz, hzy⟩ := Subfield.mem_map.mp (h_le_hyp_2772 y.2)
      have : z = y := Subtype.ext hzy
      rwa [this] at hz
  · have hEF : (IntermediateField.adjoin κ (Set.range h_step_hyp_17272)).toSubfield ≤ K.toSubfield := by
      intro y hy
      exact (IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨s', rfl⟩; exact h_eq_hyp_1922 s') :
        IntermediateField.adjoin κ (Set.range h_step_hyp_17272) ≤ K) hy
    set S := Set.range fun d : {s' : σ' // s' ∉ Set.range b'} => h_step_hyp_17272 d.1 with hS
    have h_step_hyp_52528 : ∀ y, y ∈ K.toSubfield ↔ ∃ r : IntermediateField.adjoin j.toRingHom.fieldRange S,
        algebraMap _ L r = y := by
      intro y
      constructor
      · intro hy
        have hle : K.toSubfield ≤ (IntermediateField.adjoin j.toRingHom.fieldRange S).toSubfield := by
          have hj0 : ∀ a, j a ∈ (IntermediateField.adjoin j.toRingHom.fieldRange S).toSubfield := fun a =>
            IntermediateField.algebraMap_mem _ (⟨j a, RingHom.mem_fieldRange.mpr ⟨a, rfl⟩⟩ : j.toRingHom.fieldRange)
          have core_arithmetic_eq_lem_7230 := h_step_hyp_13908 _ hj0 (fun d => IntermediateField.subset_adjoin _ _ ⟨d, rfl⟩)
          show Subfield.closure (Set.range (algebraMap κ L) ∪ (Set.range j ∪ Set.range h_step_hyp_17272)) ≤ _
          rw [Subfield.closure_le]
          rintro _ (⟨c, rfl⟩ | ⟨a, rfl⟩ | ⟨s', rfl⟩)
          · rw [← j.commutes c]; exact hj0 _
          · exact hj0 a
          · exact core_arithmetic_eq_lem_7230 s'
        exact ⟨⟨y, hle hy⟩, rfl⟩
      · rintro ⟨r, rfl⟩
        have hle : (IntermediateField.adjoin j.toRingHom.fieldRange S).toSubfield ≤ K.toSubfield := by
          show Subfield.closure (Set.range (algebraMap j.toRingHom.fieldRange L) ∪ S) ≤ _
          rw [Subfield.closure_le]
          rintro _ (⟨c, rfl⟩ | ⟨d, rfl⟩)
          · obtain ⟨a, ha⟩ := RingHom.mem_fieldRange.mp c.2
            show (c : L) ∈ K
            rw [← ha]; exact h_step_hyp_45132 a
          · exact h_eq_hyp_1922 d.1
        exact hle r.2
    have hμ : AlgebraicIndependent K.toSubfield (fun e : {s : σ // s ∉ Set.range t} => lam e.1) :=
      matrix_linear_prop_lem_246 _ _ K.toSubfield h_step_hyp_52528 _ (IntermediateField.algebraicIndependent_adjoin_iff.mpr hind.2)
    have key := finrank_eq_lem_28 _ _ hEF _ hμ
    have h_step_hyp_19308 : Subfield.closure ((K.toSubfield : Set L) ∪
        Set.range fun e : {s : σ // s ∉ Set.range t} => lam e.1) = ⊤ := by
      refine top_unique ?_
      rw [← h.gen, Subfield.closure_le]
      have hl := h_step_hyp_52012 (Subfield.closure ((K.toSubfield : Set L) ∪
          Set.range fun e : {s : σ // s ∉ Set.range t} => lam e.1))
        (fun s' => Subfield.subset_closure (Or.inl (h_eq_hyp_1922 s'))) (fun e => Subfield.subset_closure (Or.inr ⟨e, rfl⟩))
      rintro _ (⟨a, rfl⟩ | ⟨s, rfl⟩)
      · exact Subfield.subset_closure (Or.inl (h_step_hyp_45132 a))
      · exact hl s
    have h_step_hyp_11216 : Subfield.closure (((IntermediateField.adjoin κ (Set.range h_step_hyp_17272)).toSubfield : Set L) ∪
        Set.range fun e : {s : σ // s ∉ Set.range t} => lam e.1) = (IntermediateField.adjoin κ (Set.range lam)).toSubfield := by
      apply le_antisymm
      · rw [Subfield.closure_le]
        have hle : IntermediateField.adjoin κ (Set.range h_step_hyp_17272) ≤ IntermediateField.adjoin κ (Set.range lam) := by
          rw [IntermediateField.adjoin_le_iff]
          rintro _ ⟨s', rfl⟩
          exact sum_mem fun s _ => IntermediateField.subset_adjoin _ _ ⟨s, rfl⟩
        rintro _ (hy | ⟨e, rfl⟩)
        · exact hle hy
        · exact IntermediateField.subset_adjoin _ _ ⟨e.1, rfl⟩
      · show Subfield.closure (Set.range (algebraMap κ L) ∪ Set.range lam) ≤ _
        rw [Subfield.closure_le]
        have hl := h_step_hyp_52012 (Subfield.closure (((IntermediateField.adjoin κ (Set.range h_step_hyp_17272)).toSubfield : Set L) ∪
            Set.range fun e : {s : σ // s ∉ Set.range t} => lam e.1))
          (fun s' => Subfield.subset_closure (Or.inl (IntermediateField.subset_adjoin _ _ ⟨s', rfl⟩)))
          (fun e => Subfield.subset_closure (Or.inr ⟨e, rfl⟩))
        rintro _ (⟨c, rfl⟩ | ⟨s, rfl⟩)
        · exact Subfield.subset_closure (Or.inl (IntermediateField.algebraMap_mem _ c))
        · exact hl s
    rw [h_step_hyp_19308, h_step_hyp_11216] at key
    have e1 : Module.finrank (IntermediateField.adjoin κ (Set.range lam)) L =
        IntermediateField.relfinrank (IntermediateField.adjoin κ (Set.range h_step_hyp_17272)) K := by
      rw [← IntermediateField.relfinrank_top_right]
      unfold IntermediateField.relfinrank
      rw [IntermediateField.top_toSubfield]
      exact key
    have matrix_linear_eq_lem_9940 : (IntermediateField.adjoin κ (Set.range h_step_hyp_17272)).comap K.val =
        IntermediateField.adjoin κ (Set.range h_step_hyp_60558) := by
      have : Set.range h_step_hyp_17272 = K.val '' Set.range h_step_hyp_60558 := by rw [← Set.range_comp]; rfl
      rw [this, ← IntermediateField.adjoin_map, IntermediateField.comap_map]
    rw [e1, ← matrix_linear_eq_lem_9940, IntermediateField.finrank_comap, IntermediateField.fieldRange_val]
def IsMatrixIffPred (l : List (Finset Φ)) (π : σ → Fin l.length) (x : σ → Φ) : Prop := ∀ i, x '' {s | π s = i} = l.get i
theorem finrank_eq_lem_108 {L1 L2 τ : Type} [Field L1] [Field L2] [Algebra κ L1] [Algebra κ L2]
    (mvpolyPolyDef_950 : Φ →ₐ[κ] L1) (core_arithmetic_eq_lem_9840 : Φ →ₐ[κ] L2) (sum_eq_lem_1224 : τ → L1) (h_le_hyp_5650 : τ → L2) (e : L1 ≃+* L2)
    (hj : ∀ a, e (mvpolyPolyDef_950 a) = core_arithmetic_eq_lem_9840 a) (hl : ∀ s, e (sum_eq_lem_1224 s) = h_le_hyp_5650 s) :
    Module.finrank (adjoin κ (Set.range sum_eq_lem_1224)) L1 = Module.finrank (adjoin κ (Set.range h_le_hyp_5650)) L2 := by
  have hc : ∀ c : κ, e (algebraMap κ L1 c) = algebraMap κ L2 c := fun c => by
    rw [← mvpolyPolyDef_950.commutes c, hj, core_arithmetic_eq_lem_9840.commutes]
  let E : L1 ≃ₐ[κ] L2 := AlgEquiv.ofRingEquiv (f := e) hc
  have hm : (adjoin κ (Set.range sum_eq_lem_1224)).map (E : L1 →ₐ[κ] L2) = adjoin κ (Set.range h_le_hyp_5650) := by
    rw [IntermediateField.adjoin_map]
    congr 1
    rw [← Set.range_comp]
    congr 1
    funext s
    exact hl s
  let i := (IntermediateField.intermediateFieldMap E (adjoin κ (Set.range sum_eq_lem_1224))).trans
    (IntermediateField.equivOfEq hm)
  exact Algebra.finrank_eq_of_equiv_equiv i.toRingEquiv E.toRingEquiv (by ext y; rfl)

theorem finrank_eq_lem_30 {π : σ → Fin l.length} (hl : ∀ c ∈ l, MatrixLinearNs384 c) (ht : Algebra.trdeg κ Φ = l.length) (hx : IsMatrixIffPred l π x)
    (h : CoreArithmeticOneNs j.toRingHom π x lam) : IsFinrankAbsExistsPred κ l = Module.finrank (adjoin κ (Set.range lam)) L := by
  have hmem : ∀ s, x s ∈ l.get (π s) := fun s => by
    have := hx (π s)
    have h2 : x s ∈ x '' {t | π t = π s} := ⟨s, rfl, rfl⟩
    rw [this] at h2
    exact h2
  let ρ : σ → (Σ i : Fin l.length, l.get i) := fun s => ⟨π s, ⟨x s, hmem s⟩⟩
  have hρ : ρ.Surjective := by
    rintro ⟨i, ⟨y, hy⟩⟩
    have hy' : y ∈ x '' {t | π t = i} := by rw [hx i]; exact hy
    obtain ⟨s, hs, rfl⟩ := hy'
    subst hs
    exact ⟨s, rfl⟩
  have hnz : ∀ i : Fin l.length, ∃ s : (Σ i : Fin l.length, l.get i), s.1 = i ∧ (s.2 : Φ) ≠ 0 := by
    intro i
    obtain ⟨y, hy, hy0⟩ := hl (l.get i) (List.get_mem l i)
    exact ⟨⟨i, ⟨y, hy⟩⟩, rfl, hy0⟩
  obtain ⟨L', _, _, j', h_step_hyp_60558, hs', hf'⟩ := CoreArithmeticOneNs.IsInjProdExistsPred (j := j) ρ hρ Sigma.fst (fun s => (s.2 : Φ)) hnz h
  have hS : {N | ∃ (L2 : Type) (_ : Field L2) (_ : Algebra κ L2) (core_arithmetic_eq_lem_9840 : Φ →ₐ[κ] L2)
      (h_le_hyp_5650 : (Σ i : Fin l.length, l.get i) → L2), CoreArithmeticOneNs core_arithmetic_eq_lem_9840.toRingHom Sigma.fst (fun s => (s.2 : Φ)) h_le_hyp_5650 ∧
        Module.finrank (adjoin κ (Set.range h_le_hyp_5650)) L2 = N} = {Module.finrank (adjoin κ (Set.range lam)) L} := by
    ext N
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨L2, _, _, core_arithmetic_eq_lem_9840, h_le_hyp_5650, det_eq_lem_132, rfl⟩
      obtain ⟨e, he1, matrix_linear_eq_lem_6442⟩ := CoreArithmeticOneNs.convex_measure_mem_lem_14 hnz hs' det_eq_lem_132
      rw [← hf']
      exact (finrank_eq_lem_108 j' core_arithmetic_eq_lem_9840 h_step_hyp_60558 h_le_hyp_5650 e he1 matrix_linear_eq_lem_6442).symm
    · rintro rfl
      exact ⟨L', inferInstance, inferInstance, j', h_step_hyp_60558, hs', hf'⟩
  unfold IsFinrankAbsExistsPred
  split_ifs with hc
  · rw [hS, csSup_singleton]
  · exact absurd ⟨ht, hl⟩ hc
theorem matrix_linear_iff_lem_290 (g : Φ) (hg : g ≠ 0) (a : Finset Φ) : MatrixLinearNs384 (a.image (g * ·)) ↔ MatrixLinearNs384 a := by
  constructor
  · rintro ⟨y, hy, hy0⟩
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    exact ⟨x, hx, fun h0 => hy0 (by rw [h0, mul_zero])⟩
  · rintro ⟨x, hx, hx0⟩
    exact ⟨g * x, Finset.mem_image_of_mem _ hx, mul_ne_zero hg hx0⟩

theorem matrix_linear_iff_lem_214 (l₁ l₂ : List (Finset Φ))
    (h : List.Forall₂ (fun a b => ∃ g : Φ, g ≠ 0 ∧ b = a.image (g * ·)) l₁ l₂) :
    (∀ c ∈ l₁, MatrixLinearNs384 c) ↔ ∀ c ∈ l₂, MatrixLinearNs384 c := by
  induction h with
  | nil => simp
  | cons hab _ ih =>
    obtain ⟨g, hg, rfl⟩ := hab
    simp only [List.forall_mem_cons]
    rw [ih, matrix_linear_iff_lem_290 g hg]

theorem matrix_linear_eq_lem_8378 (h : List.Forall₂ (fun a b => ∃ g : Φ, g ≠ 0 ∧ b = a.image (g * ·)) l l') : IsFinrankAbsExistsPred κ l = IsFinrankAbsExistsPred κ l' := by
  have hlen : l.length = l'.length := h.length_eq
  have h_step_hyp_32818 := matrix_linear_iff_lem_214 l l' h
  by_cases hc : Algebra.trdeg κ Φ = l.length ∧ ∀ c ∈ l, MatrixLinearNs384 c
  swap
  · have hc' : ¬ (Algebra.trdeg κ Φ = l'.length ∧ ∀ c ∈ l', MatrixLinearNs384 c) := by rwa [← hlen, ← h_step_hyp_32818]
    unfold IsFinrankAbsExistsPred
    rw [ite_cond_eq_false _ _ (eq_false hc), ite_cond_eq_false _ _ (eq_false  hc')]
  obtain ⟨ht, hl⟩ := hc
  have hl' : ∀ c ∈ l', MatrixLinearNs384 c := h_step_hyp_32818.1 hl
  have ht' : Algebra.trdeg κ Φ = l'.length := by rw [ht, hlen]
  have hg : ∀ i : Fin l.length, ∃ g : Φ, g ≠ 0 ∧ l'.get (Fin.cast hlen i) = (l.get i).image (g * ·) := by
    intro i
    rw [List.forall₂_iff_get] at h
    exact h.2 i.1 i.2 (hlen ▸ i.2)
  choose g hg0 hgl using hg
  let x : (Σ i : Fin l.length, (l.get i)) → Φ := fun s => (s.2 : Φ)
  have coeff_ne_zero_of_val_lem : ∀ i, ∃ s : (Σ i : Fin l.length, (l.get i)), s.1 = i ∧ x s ≠ 0 := by
    intro i
    obtain ⟨y, hy, hy0⟩ := hl _ (List.get_mem l i)
    exact ⟨⟨i, y, hy⟩, rfl, hy0⟩
  obtain ⟨L, _, _, j, lam, hs⟩ := MatrixLinearStruct320 (κ := κ) Sigma.fst x coeff_ne_zero_of_val_lem
  have hL : IsMatrixIffPred l Sigma.fst x := by
    intro i
    ext y
    constructor
    · rintro ⟨⟨i₁, y₁, hy₁⟩, hi, rfl⟩
      have hi' : i₁ = i := hi
      subst hi'
      exact hy₁
    · intro hy
      exact ⟨⟨i, y, hy⟩, rfl, rfl⟩
  rw [finrank_eq_lem_30 hl ht hL hs]
  let π' : (Σ i : Fin l.length, (l.get i)) → Fin l'.length := fun s => Fin.cast hlen s.1
  let x' : (Σ i : Fin l.length, (l.get i)) → Φ := fun s => g s.1 * s.2
  have hcast : ∀ (i₁ i : Fin l.length), Fin.cast hlen i₁ = Fin.cast hlen i → i₁ = i := by
    intro i₁ i e
    exact Fin.ext (by simpa using congrArg Fin.val e)
  have hsurj : ∀ i' : Fin l'.length, ∃ i : Fin l.length, Fin.cast hlen i = i' :=
    fun i' => ⟨Fin.cast hlen.symm i', by ext; simp⟩
  have hL' : IsMatrixIffPred l' π' x' := by
    intro i'
    obtain ⟨i, rfl⟩ := hsurj i'
    rw [hgl i, Finset.coe_image]
    ext y
    constructor
    · rintro ⟨⟨i₁, y₁, hy₁⟩, hi, rfl⟩
      have hi' : i₁ = i := hcast i₁ i hi
      subst hi'
      exact ⟨y₁, hy₁, rfl⟩
    · rintro ⟨y₁, hy₁, rfl⟩
      exact ⟨⟨i, y₁, hy₁⟩, rfl, rfl⟩
  have hs' : CoreArithmeticOneNs j.toRingHom π' x' lam := by
    refine ⟨fun i' => ?_, hs.gen, ?_⟩
    · obtain ⟨i, rfl⟩ := hsurj i'
      have h0 := congrArg (j.toRingHom (g i) * ·) (hs.rel i)
      simp only [mul_zero, Finset.mul_sum] at h0
      rw [← h0]
      apply Finset.sum_congr
      · ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hcast s.1 i, fun e => by simp only [π', e]⟩
      · intro s hs1
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs1
        have det_eq_lem_132 : s.1 = i := hs1
        simp only [x', x, det_eq_lem_132, map_mul]
        ring
    · have hc : Fintype.card (Fin l'.length) = Fintype.card (Fin l.length) := by simp [hlen]
      rw [hc]
      exact hs.trdeg
  rw [finrank_eq_lem_30 hl' ht' hL' hs']
variable [CharZero κ] [Algebra.EssFiniteType κ Φ]
theorem matrix_linear_le_lem_930 {R R' A A' : Type} [Field R] [Field R'] [Field A] [Field A']
    [Algebra R A] [Algebra R' A'] (f : R ≃+* R') (e : A ≃+* A')
    (h : (algebraMap R' A').comp f.toRingHom = e.toRingHom.comp (algebraMap R A)) :
    Algebra.trdeg R A ≤ Algebra.trdeg R' A' := by
  rw [Algebra.trdeg]
  refine ciSup_le' fun i => ?_
  have hi : AlgebraicIndependent R' (e ∘ ((↑) : i.1 → A)) :=
    (algebraicIndependent_ringHom_iff_of_comp_eq f e e.injective h).2 i.2
  exact hi.cardinalMk_le_trdeg

theorem matrix_linear_eq_lem_442 {R R' A A' : Type} [Field R] [Field R'] [Field A] [Field A']
    [Algebra R A] [Algebra R' A'] (f : R ≃+* R') (e : A ≃+* A')
    (h : (algebraMap R' A').comp f.toRingHom = e.toRingHom.comp (algebraMap R A)) :
    Algebra.trdeg R A = Algebra.trdeg R' A' := by
  refine le_antisymm (matrix_linear_le_lem_930 f e h) (matrix_linear_le_lem_930 f.symm e.symm ?_)
  ext r
  apply e.injective
  have := congrArg (fun φ => φ (f.symm r)) h
  simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    RingEquiv.apply_symm_apply] at this
  simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    RingEquiv.apply_symm_apply]
  exact this.symm

theorem matrix_linear_eq_lem_14122 {M M2 : Type} [Field M] [Field M2] (g : M →+* M2) (E : Subfield M) :
    Algebra.trdeg (E.map g) M2 = Algebra.trdeg E M + Algebra.trdeg g.fieldRange M2 := by
  have hle : E.map g ≤ g.fieldRange := by
    rintro _ ⟨a, -, rfl⟩
    exact ⟨a, rfl⟩
  let _ : Algebra (E.map g) g.fieldRange := (Subfield.inclusion hle).toAlgebra
  have : IsScalarTower (E.map g) g.fieldRange M2 := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [← trdeg_add_eq (E.map g) g.fieldRange (A := M2)]
  congr 1
  symm
  let e : M ≃+* g.fieldRange := RingEquiv.ofBijective g.rangeRestrictField
    ⟨fun a b hab => g.injective (congrArg Subtype.val hab), fun ⟨_, a, rfl⟩ => ⟨a, rfl⟩⟩
  let f : E ≃+* E.map g := RingEquiv.ofBijective ((g.comp E.subtype).codRestrict (E.map g).toSubring
      (fun a => ⟨a, a.2, rfl⟩))
    ⟨fun a b hab => Subtype.ext (g.injective (congrArg Subtype.val hab)),
      fun ⟨_, a, ha, rfl⟩ => ⟨⟨a, ha⟩, rfl⟩⟩
  exact matrix_linear_eq_lem_442 f e (by ext; rfl)

theorem finrank_eq_lem_354 {A B M : Type} [Field A] [Field B] [Field M] [Algebra A M] [Algebra B M]
    (PolynomialRingsNs1186 : IntermediateField A M) (MatrixLinearNs1124 : IntermediateField B M) (h : PolynomialRingsNs1186.toSubfield = MatrixLinearNs1124.toSubfield) :
    Module.finrank PolynomialRingsNs1186 M = Module.finrank MatrixLinearNs1124 M := by
  have e1 : Module.finrank PolynomialRingsNs1186 M = Module.finrank PolynomialRingsNs1186.toSubfield M := rfl
  have e2 : Module.finrank MatrixLinearNs1124 M = Module.finrank MatrixLinearNs1124.toSubfield M := rfl
  rw [e1, e2, h]

theorem matrix_linear_eq_lem_12334 {σ₁ σ₂ : Type} (l₁ l₂ : List (Finset Φ)) (π₁ : σ₁ → Fin l₁.length) (x₁ : σ₁ → Φ)
    (π₂ : σ₂ → Fin l₂.length) (x₂ : σ₂ → Φ) (h₁ : IsMatrixIffPred l₁ π₁ x₁) (h₂ : IsMatrixIffPred l₂ π₂ x₂) :
    IsMatrixIffPred (l₁ ++ l₂) (Sum.elim (fun s => Fin.cast (List.length_append).symm (Fin.castAdd l₂.length (π₁ s)))
      (fun s => Fin.cast (List.length_append).symm (Fin.natAdd l₁.length (π₂ s)))) (Sum.elim x₁ x₂) := by
  intro i
  obtain ⟨k, rfl⟩ : ∃ k : Fin (l₁.length + l₂.length), i = Fin.cast (List.length_append).symm k :=
    ⟨Fin.cast List.length_append i, by ext; simp⟩
  refine Fin.addCases (fun k => ?_) (fun k => ?_) k
  · rw [show (l₁ ++ l₂).get (Fin.cast List.length_append.symm (Fin.castAdd l₂.length k)) = l₁.get k by
      simp [List.getElem_append_left], ← h₁ k]
    ext a
    simp only [Set.mem_image, Set.mem_ofPred_eq, Sum.exists, Sum.elim_inl, Sum.elim_inr, Fin.ext_iff,
      Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd]
    constructor
    · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
      · exact ⟨s, hs, rfl⟩
      · omega
    · rintro ⟨s, hs, rfl⟩
      exact Or.inl ⟨s, hs, rfl⟩
  · rw [show (l₁ ++ l₂).get (Fin.cast List.length_append.symm (Fin.natAdd l₁.length k)) = l₂.get k by
      simp [List.getElem_append_right], ← h₂ k]
    ext a
    simp only [Set.mem_image, Set.mem_ofPred_eq, Sum.exists, Sum.elim_inl, Sum.elim_inr, Fin.ext_iff,
      Fin.val_cast, Fin.val_castAdd, Fin.val_natAdd]
    constructor
    · rintro (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
      · omega
      · exact ⟨s, by omega, rfl⟩
    · rintro ⟨s, hs, rfl⟩
      exact Or.inr ⟨s, by omega, rfl⟩

theorem matrix_linear_eq_lem_2626 {M : Type} [Field M] (f : Φ →+* M) (l : List (Finset Φ)) :
    IsMatrixIffPred l (fun s : (Σ i : Fin (l.map (Finset.image f)).length, (l.map (Finset.image f)).get i) => Fin.cast (List.length_map _) s.1)
      (fun s => Function.invFun f (s.2 : M)) := by
  intro i
  ext a
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨k, y, hy⟩, hk, rfl⟩
    subst hk
    simp only [List.get_eq_getElem, List.getElem_map, Fin.val_cast, Finset.mem_image] at hy ⊢
    obtain ⟨b, hb, rfl⟩ := hy
    rw [Function.leftInverse_invFun f.injective b]
    exact hb
  · intro ha
    refine ⟨⟨Fin.cast (List.length_map _).symm i, f a, ?_⟩, ?_, ?_⟩
    · simp only [List.get_eq_getElem, List.getElem_map, Fin.val_cast, Finset.mem_image]
      exact ⟨a, ha, rfl⟩
    · ext; simp
    · exact Function.leftInverse_invFun f.injective a

theorem matrix_linear_eq_lem_1912 {π : σ → Fin l.length} (hl : ∀ c ∈ l, MatrixLinearNs384 c) (hl' : ∀ c ∈ l', MatrixLinearNs384 c) (hx : IsMatrixIffPred l π x)
    (ht : Algebra.trdeg κ Φ = (l'.length + l.length : ℕ)) (h : CoreArithmeticOneNs j.toRingHom π x lam) :
    IsFinrankAbsExistsPred κ (l' ++ l) = IsFinrankAbsExistsPred (adjoin κ (Set.range lam)) (l'.map (Finset.image j)) := by
  set K := adjoin κ (Set.range lam) with h_step_hyp_26958
  set l'' : List (Finset L) := l'.map (Finset.image j) with h_step_hyp_44840
  have hlen : l''.length = l'.length := List.length_map _
  have h_step_hyp_2158 : ∀ c ∈ l'', MatrixLinearNs384 c := by
    intro c hc
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hc
    obtain ⟨y, hy, hy0⟩ := hl' a ha
    exact ⟨j y, Finset.mem_image_of_mem _ hy, (map_ne_zero j).2 hy0⟩
  have hex : ∀ i : Fin l''.length, ∃ s : (Σ i : Fin l''.length, l''.get i), s.1 = i ∧ (s.2 : L) ≠ 0 := by
    intro i
    obtain ⟨y, hy, hy0⟩ := h_step_hyp_2158 _ (List.get_mem _ _)
    exact ⟨⟨i, ⟨y, hy⟩⟩, rfl, hy0⟩
  obtain ⟨L2, _, _, core_arithmetic_eq_lem_9840, h_step_hyp_60558, h'⟩ := MatrixLinearStruct320 (κ := K) (Φ := L) (σ := Σ i : Fin l''.length, l''.get i)
      (Sigma.fst) (fun s => (s.2 : L)) hex
  letI : Algebra κ L2 := ((algebraMap K L2).comp (algebraMap κ K)).toAlgebra
  haveI : IsScalarTower κ K L2 := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  set J : Φ →ₐ[κ] L2 := (core_arithmetic_eq_lem_9840.restrictScalars κ).comp j with h_log_height_sum_hyp_2
  have matrix_eq_zero_lem_168 : ∀ a, J a = core_arithmetic_eq_lem_9840 (j a) := fun _ => rfl
  set h_eq_hyp_9308 : (Σ i : Fin l''.length, l''.get i) ⊕ σ → Fin (l' ++ l).length :=
    Sum.elim (fun s => Fin.cast (List.length_append).symm (Fin.castAdd l.length (Fin.cast hlen s.1)))
      (fun s => Fin.cast (List.length_append).symm (Fin.natAdd l'.length (π s))) with h_step_hyp_26316
  set x'' : (Σ i : Fin l''.length, l''.get i) ⊕ σ → Φ :=
    Sum.elim (fun s => Function.invFun j (s.2 : L)) x with hx''
  set h_eq_hyp_9374 : (Σ i : Fin l''.length, l''.get i) ⊕ σ → L2 := Sum.elim h_step_hyp_60558 (fun s => core_arithmetic_eq_lem_9840 (lam s)) with h_step_hyp_59668
  have h_step_hyp_39078 : IsMatrixIffPred (l' ++ l) h_eq_hyp_9308 x'' :=
    matrix_linear_eq_lem_12334 l' l _ _ π x (matrix_linear_eq_lem_2626 j.toRingHom l') hx
  have hinv : ∀ s : (Σ i : Fin l''.length, l''.get i), j (Function.invFun j (s.2 : L)) = s.2 := by
    intro s
    apply Function.invFun_eq
    have hy := s.2.2
    simp only [l'', List.get_eq_getElem, List.getElem_map, Finset.mem_image] at hy
    obtain ⟨b, -, hb⟩ := hy
    exact ⟨b, hb⟩
  have core_arithmetic_eq_lem_7230 : ∀ c ∈ l' ++ l, MatrixLinearNs384 c := by
    intro c hc
    rcases List.mem_append.1 hc with hc | hc
    · exact hl' c hc
    · exact hl c hc
  have h_step_hyp_55496 : CoreArithmeticOneNs J.toRingHom h_eq_hyp_9308 x'' h_eq_hyp_9374 := by
    refine ⟨?_, ?_, ?_⟩
    · intro i
      obtain ⟨k, rfl⟩ : ∃ k : Fin (l'.length + l.length), i = Fin.cast (List.length_append).symm k :=
        ⟨Fin.cast List.length_append i, by ext; simp⟩
      rw [Finset.sum_filter, Fintype.sum_sum_type]
      refine Fin.addCases (fun k => ?_) (fun k => ?_) k
      · have e := h'.rel (Fin.cast hlen.symm k)
        rw [Finset.sum_filter] at e
        rw [Finset.sum_eq_zero (fun (s : σ) _ => ?_), add_zero]
        · refine Eq.trans ?_ e
          refine Finset.sum_congr rfl (fun s _ => ?_)
          have hc : (h_eq_hyp_9308 (Sum.inl s) = Fin.cast List.length_append.symm (Fin.castAdd l.length k)) ↔
              s.1 = Fin.cast hlen.symm k := by
            simp [h_step_hyp_26316, Fin.ext_iff]
          by_cases hs : s.1 = Fin.cast hlen.symm k
          · rw [if_pos (hc.2 hs), if_pos hs]
            simp [h_step_hyp_59668, hx'', matrix_eq_zero_lem_168, hinv]
          · rw [if_neg (fun h => hs (hc.1 h)), if_neg hs]
        · rw [if_neg]
          intro hs
          simp [h_step_hyp_26316, Fin.ext_iff] at hs
          omega
      · have e := h.rel k
        rw [Finset.sum_filter] at e
        rw [Finset.sum_eq_zero (fun (s : (Σ i : Fin l''.length, l''.get i)) _ => ?_), zero_add]
        · have e2 := congrArg core_arithmetic_eq_lem_9840 e
          rw [map_zero, map_sum] at e2
          refine Eq.trans ?_ e2
          refine Finset.sum_congr rfl (fun s _ => ?_)
          have hc : (h_eq_hyp_9308 (Sum.inr s) = Fin.cast List.length_append.symm (Fin.natAdd l'.length k)) ↔
              π s = k := by
            simp [h_step_hyp_26316, Fin.ext_iff]
          by_cases hs : π s = k
          · rw [if_pos (hc.2 hs), if_pos hs]
            simp [h_step_hyp_59668, hx'', matrix_eq_zero_lem_168]
          · rw [if_neg (fun h => hs (hc.1 h)), if_neg hs, map_zero]
        · rw [if_neg]
          intro hs
          simp [h_step_hyp_26316, Fin.ext_iff] at hs
          omega
    · have hT : ∀ y : L, core_arithmetic_eq_lem_9840 y ∈ Subfield.closure (Set.range J.toRingHom ∪ Set.range h_eq_hyp_9374) := by
        have htop : Subfield.closure (Set.range j.toRingHom ∪ Set.range lam) ≤
            (Subfield.closure (Set.range J.toRingHom ∪ Set.range h_eq_hyp_9374)).comap core_arithmetic_eq_lem_9840.toRingHom := by
          rw [Subfield.closure_le]
          rintro _ (⟨a, rfl⟩ | ⟨s, rfl⟩)
          · exact Subfield.subset_closure (Or.inl ⟨a, rfl⟩)
          · exact Subfield.subset_closure (Or.inr ⟨Sum.inr s, rfl⟩)
        rw [h.gen] at htop
        intro y
        exact htop (Subfield.mem_top y)
      rw [eq_top_iff, ← h'.gen, Subfield.closure_le]
      rintro _ (⟨y, rfl⟩ | ⟨s, rfl⟩)
      · exact hT y
      · exact Subfield.subset_closure (Or.inr ⟨Sum.inl s, rfl⟩)
    · have hF0 : J.toRingHom.fieldRange = (j.toRingHom.fieldRange).map core_arithmetic_eq_lem_9840.toRingHom := by
        rw [RingHom.map_fieldRange]
        rfl
      rw [hF0, matrix_linear_eq_lem_14122, Fintype.card_sum, Nat.cast_add, ← h.trdeg, ← h'.trdeg]
      simp only [Fintype.card_fin, List.length_append, hlen, Nat.cast_add]
      ring
  have hL := finrank_eq_lem_30 (κ := κ) (L := L2) (j := J) (l := l' ++ l) (π := h_eq_hyp_9308) (x := x'') (lam := h_eq_hyp_9374) core_arithmetic_eq_lem_7230
    (by rw [ht, List.length_append, Nat.cast_add]) h_step_hyp_39078 h_step_hyp_55496
  have hF : (adjoin κ (Set.range h_eq_hyp_9374)).toSubfield = (adjoin K (Set.range h_step_hyp_60558)).toSubfield := by
    apply le_antisymm
    · intro z hz
      have hle : adjoin κ (Set.range h_eq_hyp_9374) ≤ (adjoin K (Set.range h_step_hyp_60558)).restrictScalars κ := by
        rw [adjoin_le_iff]
        rintro _ ⟨s | s, rfl⟩
        · exact subset_adjoin K _ ⟨s, rfl⟩
        · show core_arithmetic_eq_lem_9840 (lam s) ∈ adjoin K (Set.range h_step_hyp_60558)
          have h1 : core_arithmetic_eq_lem_9840 (lam s) = algebraMap K L2 ⟨lam s, subset_adjoin κ _ ⟨s, rfl⟩⟩ := by
            rw [← core_arithmetic_eq_lem_9840.commutes]; rfl
          rw [h1]
          exact (adjoin K (Set.range h_step_hyp_60558)).algebraMap_mem _
      exact hle hz
    · rw [adjoin_toSubfield]
      refine Subfield.closure_le.2 ?_
      rintro _ (⟨c, rfl⟩ | ⟨s, rfl⟩)
      · have hK' : K ≤ (adjoin κ (Set.range h_eq_hyp_9374)).comap (core_arithmetic_eq_lem_9840.restrictScalars κ) := by
          rw [adjoin_le_iff]
          rintro _ ⟨s, rfl⟩
          exact subset_adjoin κ _ ⟨Sum.inr s, rfl⟩
        have hc : core_arithmetic_eq_lem_9840 (c : L) ∈ adjoin κ (Set.range h_eq_hyp_9374) := hK' c.2
        have h2 : algebraMap K L2 c = core_arithmetic_eq_lem_9840 (c : L) := (core_arithmetic_eq_lem_9840.commutes c).symm
        rw [h2]
        exact hc
      · exact subset_adjoin κ _ ⟨Sum.inl s, rfl⟩
  rw [hL, finrank_eq_lem_354 _ _ hF]
  by_cases hK : Algebra.trdeg K L = l''.length
  · exact (finrank_eq_lem_30 (κ := K) (Φ := L) (L := L2) (j := core_arithmetic_eq_lem_9840) (l := l'') (π := Sigma.fst) (x := fun s => (s.2 : L))
      (lam := h_step_hyp_60558) h_step_hyp_2158 hK (fun i => by ext a; simp) h').symm
  · rw [IsFinrankAbsExistsPred, ite_eq_right_of_eq_false _ _ (eq_false (fun hc => hK hc.1)), ← finrank_eq_lem_354 _ _ hF]
    by_contra coeff_ne_zero_of_val_lem
    have : FiniteDimensional (adjoin κ (Set.range h_eq_hyp_9374)) L2 :=
      Module.finite_of_finrank_pos (Nat.pos_of_ne_zero coeff_ne_zero_of_val_lem)
    have h0 : Algebra.trdeg (adjoin κ (Set.range h_eq_hyp_9374)) L2 = 0 := trdeg_eq_zero_iff.2 inferInstance
    have hind : AlgebraicIndependent κ h_eq_hyp_9374 := by
      refine ((CoreArithmeticOneNs.card_iff_lem_12 h_step_hyp_55496).2.2).2 ?_
      rw [h0, zero_add, ht, Fintype.card_fin, List.length_append]
    have h_step_hyp_21348 : AlgebraicIndependent κ lam := by
      have h4 : AlgebraicIndependent κ ((core_arithmetic_eq_lem_9840.restrictScalars κ) ∘ lam) := hind.comp Sum.inr Sum.inr_injective
      exact AlgebraicIndependent.of_comp (core_arithmetic_eq_lem_9840.restrictScalars κ) h4
    have h3 := ((CoreArithmeticOneNs.card_iff_lem_12 h).2.2).1 h_step_hyp_21348
    rw [Fintype.card_fin, ht, Nat.cast_add] at h3
    exact hK (by rw [hlen]; exact (Cardinal.add_nat_inj _).1 h3)
theorem matrix_linear_le_lem_950 (v : Place κ Φ) (u : Φ) (hu : IsAlgebraic κ u) : 0 ≤ v.nat_deg_exists_lem u := by
  by_contra hneg
  push Not at hneg
  have hint : IsIntegral κ u := hu.isIntegral
  set p := minpoly κ u with hp
  have h_step_hyp_18768 : p.Monic := minpoly.monic hint
  have hn : 0 < p.natDegree := minpoly.natDegree_pos hint
  have h0 : Polynomial.aeval u p = 0 := minpoly.aeval κ u
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, h_step_hyp_18768.coeff_natDegree, one_smul] at h0
  have h_nat_deg_hyp_74 : u ^ p.natDegree = -∑ i ∈ Finset.range p.natDegree, p.coeff i • u ^ i := by
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact h0
  have IsSumExistsPred28 : v.ArtinGaloisNs3068 (u ^ p.natDegree) (((p.natDegree - 1 : ℕ) : ℤ) * v.nat_deg_exists_lem u) := by
    rw [h_nat_deg_hyp_74]
    refine Place.ArtinGaloisNs3068.mvpoly_poly_eq_lem_14 (Place.ArtinGaloisNs3068.core_arithmetic_prop_lem_8 fun i hi => ?_)
    have hi' : i ≤ p.natDegree - 1 := by
      have := Finset.mem_range.1 hi; omega
    refine Place.ArtinGaloisNs3068.mono (((v.artin_galois_iff_lem_220 u).pow i).smul (p.coeff i)) ?_
    have : ((i : ℕ) : ℤ) ≤ ((p.natDegree - 1 : ℕ) : ℤ) := by exact_mod_cast hi'
    nlinarith
  have hu0 : u ≠ 0 := by
    rintro rfl; simp at hneg
  rw [v.artin_galois_iff_lem_16 (pow_ne_zero _ hu0), Place.artin_galois_eq_lem_18] at IsSumExistsPred28
  have : ((p.natDegree - 1 : ℕ) : ℤ) = (p.natDegree : ℤ) - 1 := by omega
  rw [this] at IsSumExistsPred28
  nlinarith

theorem finrank_eq_zero_lem_6 (ht : Algebra.trdeg κ Φ = 1) (u : Φ) (hu : IsAlgebraic κ u) : deg_ne_lem κ u = 0 := by
  unfold deg_ne_lem
  apply Module.finrank_of_not_finite
  intro hfin
  have h1 : Algebra.IsAlgebraic κ κ⟮u⟯ := IntermediateField.isAlgebraic_adjoin_simple hu.isIntegral
  have h2 : Algebra.IsAlgebraic κ⟮u⟯ Φ := Algebra.IsAlgebraic.of_finite κ⟮u⟯ Φ
  have h3 : Algebra.IsAlgebraic κ Φ := Algebra.IsAlgebraic.trans κ κ⟮u⟯ Φ
  rw [_root_.trdeg_eq_zero] at ht
  exact zero_ne_one ht

theorem matrix_linear_finite_lem_20 (ht : Algebra.trdeg κ Φ = 1) (u : Φ) (hu : Transcendental κ u) :
    FiniteDimensional κ⟮u⟯ Φ := by
  have hx : AlgebraicIndependent κ (fun _ : Unit => u) := algebraicIndependent_unique_type_iff.mpr hu
  have hB : IsTranscendenceBasis κ (fun _ : Unit => u) :=
    hx.isTranscendenceBasis_of_trdeg_le_of_finite (by rw [ht]; simp)
  have alg := hB.isAlgebraic_field
  have hr : Set.range (fun _ : Unit => u) = {u} := Set.range_const
  rw [hr] at alg
  have : Algebra.EssFiniteType κ⟮u⟯ Φ := Algebra.EssFiniteType.of_comp κ κ⟮u⟯ Φ
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic

theorem poly_nat_deg_eq_lem_32 (w : Place κ Φ) (y : Φ) (hy : w.nat_deg_exists_lem y < 0) (p : Polynomial κ) (hp : p ≠ 0) :
    w.nat_deg_exists_lem (Polynomial.aeval y p) = p.natDegree * w.nat_deg_exists_lem y := by
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hy
  have hsum : Polynomial.aeval y p = (∑ i ∈ Finset.range p.natDegree, p.coeff i • y ^ i) +
      p.coeff p.natDegree • y ^ p.natDegree := by
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ]
  have ha : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  have matrix_linear_exists_lem_1318 : p.coeff p.natDegree • y ^ p.natDegree ≠ 0 := smul_ne_zero ha (pow_ne_zero _ hy0)
  have hto : w.nat_deg_exists_lem (p.coeff p.natDegree • y ^ p.natDegree) = p.natDegree * w.nat_deg_exists_lem y := by
    rw [Algebra.smul_def, w.artin_galois_ne_zero_lem_4 ((map_ne_zero _).mpr ha) (pow_ne_zero _ hy0), w.artin_galois_ne_zero_lem_566, w.artin_galois_eq_lem_18]
    ring
  have hr : w.ArtinGaloisNs3068 (∑ i ∈ Finset.range p.natDegree, p.coeff i • y ^ i) (p.natDegree * w.nat_deg_exists_lem y + 1) := by
    apply Place.ArtinGaloisNs3068.core_arithmetic_prop_lem_8
    intro i hi
    apply Place.ArtinGaloisNs3068.smul
    rw [w.artin_galois_iff_lem_16 (pow_ne_zero _ hy0), w.artin_galois_eq_lem_18]
    have h1 : (i : ℤ) + 1 ≤ p.natDegree := by
      have := Finset.mem_range.1 hi
      omega
    nlinarith
  rw [hsum]
  have coeff_ne_zero_of_val_lem : ¬ w.ArtinGaloisNs3068 ((∑ i ∈ Finset.range p.natDegree, p.coeff i • y ^ i) + p.coeff p.natDegree • y ^ p.natDegree)
      (p.natDegree * w.nat_deg_exists_lem y + 1) := by
    intro h
    have h2 := h.core_arithmetic_prop_lem_12 hr
    rw [add_sub_cancel_left, w.artin_galois_iff_lem_16 matrix_linear_exists_lem_1318, hto] at h2
    omega
  have IsSumExistsPred28 : w.ArtinGaloisNs3068 ((∑ i ∈ Finset.range p.natDegree, p.coeff i • y ^ i) + p.coeff p.natDegree • y ^ p.natDegree)
      (p.natDegree * w.nat_deg_exists_lem y) := (hr.mono (by omega)).add ((w.artin_galois_iff_lem_16 matrix_linear_exists_lem_1318).2 hto.ge)
  have h_coeff_nat_deg_mem_hyp : (∑ i ∈ Finset.range p.natDegree, p.coeff i • y ^ i) + p.coeff p.natDegree • y ^ p.natDegree ≠ 0 := by
    intro h
    apply coeff_ne_zero_of_val_lem
    rw [h]
    exact w.matrix_linear_eq_lem_12404 _
  rw [w.artin_galois_iff_lem_16 h_coeff_nat_deg_mem_hyp] at IsSumExistsPred28 coeff_ne_zero_of_val_lem
  omega

theorem matrix_linear_prop_lem_1818 (u : Φ) (hu : Transcendental κ u) (v : Place κ (RatFunc κ))
    (core_arithmetic_eq_lem_15176 : v.val = RatFunc.inftyValuation κ) (w : Place κ Φ) (e : ℕ) (he : w.nat_deg_exists_lem u = -e) (he0 : 0 < e) :
    IsArtinGaloisPropPred20 ((IntermediateField.val κ⟮u⟯).comp (RatFunc.algEquivOfTranscendental u hu).toAlgHom) w v e := by
  refine ⟨he0, fun g => ?_⟩
  by_cases hg : g = 0
  · subst hg
    simp
  have h_step_hyp_11082 : v.nat_deg_exists_lem g = -g.intDegree := by
    simp [Place.nat_deg_exists_lem, core_arithmetic_eq_lem_15176, RatFunc.inftyValuation_apply, RatFunc.inftyValuation_of_nonzero (F := κ) hg]
  have hφ : ((IntermediateField.val κ⟮u⟯).comp (RatFunc.algEquivOfTranscendental u hu).toAlgHom) g =
      Polynomial.aeval u g.num / Polynomial.aeval u g.denom := by
    simp [RatFunc.algEquivOfTranscendental_apply]
  have hnz : ∀ q : Polynomial κ, q ≠ 0 → Polynomial.aeval u q ≠ 0 := fun q hq h => hu ⟨q, hq, h⟩
  have hn : g.num ≠ 0 := RatFunc.num_ne_zero hg
  have hd : g.denom ≠ 0 := g.denom_ne_zero
  have hu0 : w.nat_deg_exists_lem u < 0 := by omega
  rw [hφ, w.sum_prod_ne_zero_lem_10 (hnz _ hn) (hnz _ hd), poly_nat_deg_eq_lem_32 w u hu0 _ hn,
    poly_nat_deg_eq_lem_32 w u hu0 _ hd, h_step_hyp_11082, he]
  unfold RatFunc.intDegree
  ring

theorem matrix_linear_eq_zero_lem_1040 : ∃ v : Place κ (RatFunc κ), v.val = RatFunc.inftyValuation κ := by
  refine ⟨⟨RatFunc.inftyValuation κ, ?_, ?_⟩, rfl⟩
  · intro y
    by_cases hy : y = 0
    · exact ⟨0, by rw [hy, map_zero]⟩
    · refine ⟨RatFunc.X ^ (WithZero.log y), ?_⟩
      rw [RatFunc.inftyValuation.X_zpow, WithZero.exp_log hy]
  · intro c hc
    rw [RatFunc.algebraMap_eq_C]
    exact RatFunc.inftyValuation.C κ hc

theorem matrix_linear_eq_lem_2946 (v : Place κ (RatFunc κ)) (core_arithmetic_eq_lem_15176 : v.val = RatFunc.inftyValuation κ) (a : TensorRestricts v) :
    ∃ c : κ, algebraMap κ (TensorRestricts v) c = a := by
  obtain ⟨⟨g, hg⟩, rfl⟩ := IsLocalRing.residue_surjective a
  have hg' : v.val g ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).1 hg
  have matrix_linear_eq_of_mvpoly_poly_lem_444 : ∀ p : Polynomial κ, p ≠ 0 →
      v.val (algebraMap (Polynomial κ) (RatFunc κ) p) = WithZero.exp (p.natDegree : ℤ) := by
    intro p hp
    rw [core_arithmetic_eq_lem_15176, RatFunc.inftyValuation_apply, RatFunc.inftyValuation.polynomial κ hp]
  set n := g.num
  set d := g.denom
  have hd : d ≠ 0 := RatFunc.denom_ne_zero g
  have h_step_hyp_52672 : g = algebraMap (Polynomial κ) (RatFunc κ) n / algebraMap (Polynomial κ) (RatFunc κ) d :=
    (RatFunc.num_div_denom g).symm
  have h_mem_hyp_4368 : algebraMap (Polynomial κ) (RatFunc κ) d ≠ 0 := by
    simpa using hd
  let c : κ := if n.natDegree = d.natDegree then n.leadingCoeff / d.leadingCoeff else 0
  have hnd : n ≠ 0 → n.natDegree ≤ d.natDegree := by
    intro hn
    have h1 := hg'
    rw [h_step_hyp_52672, map_div₀, matrix_linear_eq_of_mvpoly_poly_lem_444 n hn, matrix_linear_eq_of_mvpoly_poly_lem_444 d hd, ← WithZero.exp_sub, ← WithZero.exp_zero,
      WithZero.exp_le_exp] at h1
    omega
  have hlt : n - Polynomial.C c * d = 0 ∨ (n - Polynomial.C c * d).natDegree < d.natDegree := by
    by_cases hn : n = 0
    · left
      have hc : c = 0 := by
        simp only [c]
        split_ifs <;> simp [hn]
      simp [hn, hc]
    by_cases IsPolyCoeffNatDegLePred6 : n.natDegree = d.natDegree
    · have hc : c = n.leadingCoeff / d.leadingCoeff := by simp [c, IsPolyCoeffNatDegLePred6]
      by_cases h0 : n - Polynomial.C c * d = 0
      · exact Or.inl h0
      right
      have h_ne_zero_hyp_144 : c ≠ 0 := by
        rw [hc]
        exact div_ne_zero (Polynomial.leadingCoeff_ne_zero.2 hn) (Polynomial.leadingCoeff_ne_zero.2 hd)
      have h_deg_hyp_12 : n.degree = (Polynomial.C c * d).degree := by
        rw [Polynomial.degree_C_mul h_ne_zero_hyp_144, Polynomial.degree_eq_natDegree hn, Polynomial.degree_eq_natDegree hd, IsPolyCoeffNatDegLePred6]
      have hlc : n.leadingCoeff = (Polynomial.C c * d).leadingCoeff := by
        rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hc,
          div_mul_cancel₀ _ (Polynomial.leadingCoeff_ne_zero.2 hd)]
      have := Polynomial.degree_sub_lt_left h_deg_hyp_12 hn hlc
      rw [← IsPolyCoeffNatDegLePred6]
      exact Polynomial.natDegree_lt_natDegree h0 this
    · have hc : c = 0 := by simp [c, IsPolyCoeffNatDegLePred6]
      right
      rw [hc, map_zero, zero_mul, sub_zero]
      exact lt_of_le_of_ne (hnd hn) IsPolyCoeffNatDegLePred6
  refine ⟨c, ?_⟩
  have hsub : g - algebraMap κ (RatFunc κ) c =
      algebraMap (Polynomial κ) (RatFunc κ) (n - Polynomial.C c * d) / algebraMap (Polynomial κ) (RatFunc κ) d := by
    rw [h_step_hyp_52672, map_sub, map_mul, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C]
    field_simp
  have zmodDef_48 : v.val (g - algebraMap κ (RatFunc κ) c) < 1 := by
    rw [hsub]
    rcases hlt with h0 | h0
    · rw [h0, map_zero, zero_div, map_zero]
      exact zero_lt_one
    · by_cases coeff_ne_zero_of_val_lem : n - Polynomial.C c * d = 0
      · rw [coeff_ne_zero_of_val_lem, map_zero, zero_div, map_zero]
        exact zero_lt_one
      rw [map_div₀, matrix_linear_eq_of_mvpoly_poly_lem_444 _ coeff_ne_zero_of_val_lem, matrix_linear_eq_of_mvpoly_poly_lem_444 d hd, ← WithZero.exp_sub, ← WithZero.exp_zero, WithZero.exp_lt_exp]
      omega
  symm
  show IsLocalRing.residue (valDef_28 v) ⟨g, hg⟩ = IsLocalRing.residue (valDef_28 v) ⟨algebraMap κ (RatFunc κ) c, artin_galois_mem_lem_718 v c⟩
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  have hE := Valuation.isEquiv_valuation_valuationSubring v.val
  refine lt_of_not_ge fun h => ?_
  have h2 := (hE 1 (g - algebraMap κ (RatFunc κ) c)).2 (by simpa using h)
  rw [map_one] at h2
  exact absurd zmodDef_48 (not_lt.2 h2)

theorem matrix_linear_eq_lem_2934 (u : Φ) (hu : Transcendental κ u) :
    ((IntermediateField.val κ⟮u⟯).comp (RatFunc.algEquivOfTranscendental u hu).toAlgHom).fieldRange = κ⟮u⟯ := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ((RatFunc.algEquivOfTranscendental u hu) y).2
  · intro hx
    refine ⟨(RatFunc.algEquivOfTranscendental u hu).symm ⟨x, hx⟩, ?_⟩
    simp

theorem finrank_eq_lem_288 {K M : Type} [Field K] [Field M] [Algebra κ K] [Algebra κ M] (ψ : K →ₐ[κ] M)
    (hK : ∀ a : K, ∃ c : κ, algebraMap κ K c = a) : artinGaloisDef_56 ψ = Module.finrank κ M := by
  have h : ψ.fieldRange = ⊥ := by
    refine le_antisymm ?_ bot_le
    rintro x ⟨y, rfl⟩
    obtain ⟨c, rfl⟩ := hK y
    change ψ (algebraMap κ K c) ∈ (⊥ : IntermediateField κ M)
    rw [AlgHom.commutes]
    exact IntermediateField.algebraMap_mem _ c
  unfold artinGaloisDef_56
  rw [h, IntermediateField.finrank_bot']

theorem finrank_prop_of_abs_sum_lem_2 (ht : Algebra.trdeg κ Φ = 1) (u : Φ) : {v : Place κ Φ | v.nat_deg_exists_lem u < 0}.Finite ∧
    (deg_ne_lem κ u : ℤ) = ∑ᶠ v : Place κ Φ, (Module.finrank κ (TensorRestricts v) : ℤ) * max 0 (-v.nat_deg_exists_lem u) := by
  by_cases hu : IsAlgebraic κ u
  · have h0 : ∀ v : Place κ Φ, 0 ≤ v.nat_deg_exists_lem u := fun v => matrix_linear_le_lem_950 v u hu
    refine ⟨?_, ?_⟩
    · convert Set.finite_empty
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact h0 v
    · rw [finrank_eq_zero_lem_6 ht u hu]
      have h1 : ∀ v : Place κ Φ, (Module.finrank κ (TensorRestricts v) : ℤ) * max 0 (-v.nat_deg_exists_lem u) = 0 := by
        intro v
        have := h0 v
        rw [max_eq_left (by omega)]
        simp
      simp [h1]
  · have hT : Transcendental κ u := hu
    set φ := (IntermediateField.val κ⟮u⟯).comp (RatFunc.algEquivOfTranscendental u hT).toAlgHom with h_step_hyp_7710
    have hfin := matrix_linear_finite_lem_20 ht u hT
    have hrange := matrix_linear_eq_lem_2934 u hT
    have hrk : artinGaloisDef_56 φ = deg_ne_lem κ u := by
      unfold artinGaloisDef_56 deg_ne_lem
      rw [hrange]
    have hpos : 0 < artinGaloisDef_56 φ := by
      rw [hrk]
      unfold deg_ne_lem
      exact Module.finrank_pos
    have : CharZero Φ := charZero_of_injective_algebraMap (algebraMap κ Φ).injective
    have : FiniteDimensional φ.fieldRange Φ := hrange ▸ hfin
    have : Algebra.IsSeparable φ.fieldRange Φ := inferInstance
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := matrix_linear_eq_zero_lem_1040 (κ := κ)
    obtain ⟨s, e, f, hs, hf, -, hsum⟩ := sum_iff_of_separable_lem φ hpos v
    have h_le_hyp_15368 : v.nat_deg_exists_lem RatFunc.X = -1 := by
      simp [Place.nat_deg_exists_lem, core_arithmetic_eq_lem_15176, RatFunc.inftyValuation.X]
    have h_step_hyp_15812 : φ RatFunc.X = u := by
      simp [h_step_hyp_7710]
    have key : ∀ w ∈ s, w.nat_deg_exists_lem u = -(e w) := by
      intro w hw
      have hl : IsArtinGaloisPropPred20 φ w v (e w) := (hs w (e w)).2 ⟨hw, rfl⟩
      have := hl.2 RatFunc.X
      rw [h_step_hyp_15812, h_le_hyp_15368] at this
      simpa using this
    have core_arithmetic_eq_of_matrix_lem_356 : ∀ w : Place κ Φ, w.nat_deg_exists_lem u < 0 → w ∈ s := by
      intro w hw
      have hl := matrix_linear_prop_lem_1818 u hT v core_arithmetic_eq_lem_15176 w (-w.nat_deg_exists_lem u).toNat (by omega) (by omega)
      exact ((hs w _).1 hl).1
    have hres : ∀ w ∈ s, (Module.finrank κ (TensorRestricts w) : ℤ) = f w := by
      intro w hw
      have hl : IsArtinGaloisPropPred20 φ w v (e w) := (hs w (e w)).2 ⟨hw, rfl⟩
      obtain ⟨ψ, hψ⟩ := artin_galois_eq_lem_8590 φ hl
      rw [← hf w hw ψ hψ, finrank_eq_lem_288 ψ (matrix_linear_eq_lem_2946 v core_arithmetic_eq_lem_15176)]
    refine ⟨s.finite_toSet.subset fun w hw => core_arithmetic_eq_of_matrix_lem_356 w hw, ?_⟩
    rw [finsum_eq_sum_of_support_subset _ (s := s) ?_]
    · rw [← hrk, ← hsum]
      push_cast
      refine Finset.sum_congr rfl fun w hw => ?_
      rw [hres w hw, key w hw]
      simp only [neg_neg]
      rw [max_eq_right (by positivity)]
      ring
    · intro w hw
      rw [Function.mem_support] at hw
      by_contra hws
      have : 0 ≤ w.nat_deg_exists_lem u := by
        by_contra h
        exact hws (core_arithmetic_eq_of_matrix_lem_356 w (by omega))
      apply hw
      rw [max_eq_left (by omega)]
      simp
def matrixLinearDef_1162 (K : IntermediateField κ L) (w : Place K L) : Place κ L where
  val := w.val
  surj := w.surj
  const c hc := by
    have h := w.const (algebraMap κ K c) (by simpa using hc)
    rwa [← IsScalarTower.algebraMap_apply κ K L] at h

def matrixLinearDef_1232 (K : IntermediateField κ L) (w : Place κ L) (h : ∀ c : K, c ≠ 0 → w.val (c : L) = 1) :
    Place K L where
  val := w.val
  surj := w.surj
  const c hc := h c hc

theorem matrix_linear_eq_lem_7544 {k F : Type} [Field k] [Field F] [Algebra k F] (v v' : Place k F)
    (h : ∀ a, v.nat_deg_exists_lem a = v'.nat_deg_exists_lem a) : v = v' := by
  apply Place.ext
  ext u
  by_cases hu : u = 0
  · simp [hu]
  · rw [v.matrix_linear_eq_lem_226 hu, v'.matrix_linear_eq_lem_226 hu, h]

theorem matrix_linear_prop_lem_622 (φ : Φ →ₐ[κ] L) {τ : Type} (μ : τ → L)
    (h : AlgebraicIndependent φ.toRingHom.fieldRange μ) : AlgebraicIndependent φ.fieldRange μ := h

theorem matrix_linear_eq_lem_7562 (g : Φ) : deg_ne_lem κ g⁻¹ = deg_ne_lem κ g := by
  unfold deg_ne_lem
  have e : κ⟮g⁻¹⟯ = κ⟮g⟯ := by
    apply le_antisymm
    · rw [adjoin_simple_le_iff]; exact inv_mem (mem_adjoin_simple_self κ g)
    · rw [adjoin_simple_le_iff]
      have := inv_mem (mem_adjoin_simple_self κ g⁻¹)
      rwa [inv_inv] at this
  rw [e]

theorem finrank_eq_zero_of_abs_sum_lem (ht : Algebra.trdeg κ Φ = 1) {g : Φ} (hg : g ≠ 0) :
    {v : Place κ Φ | v.nat_deg_exists_lem g ≠ 0}.Finite ∧ ∑ᶠ v : Place κ Φ, (Module.finrank κ (TensorRestricts v) : ℤ) * v.nat_deg_exists_lem g = 0 := by
  obtain ⟨h1, e1⟩ := finrank_prop_of_abs_sum_lem_2 ht g
  obtain ⟨h2, e2⟩ := finrank_prop_of_abs_sum_lem_2 ht g⁻¹
  simp only [Place.artin_galois_eq_lem_9850, neg_neg] at h2 e2
  rw [matrix_linear_eq_lem_7562] at e2
  have hfin : {v : Place κ Φ | v.nat_deg_exists_lem g ≠ 0} = {v | v.nat_deg_exists_lem g < 0} ∪ {v | -v.nat_deg_exists_lem g < 0} := by
    ext v; simp only [Set.mem_ofPred_eq, Set.mem_union]; omega
  refine ⟨hfin ▸ h1.union h2, ?_⟩
  have hs1 : (Function.support fun v : Place κ Φ => (Module.finrank κ (TensorRestricts v) : ℤ) * max 0 (-v.nat_deg_exists_lem g)).Finite :=
    h1.subset fun v core_arithmetic_eq_lem_15176 => by
      simp only [Function.mem_support, Set.mem_ofPred_eq] at core_arithmetic_eq_lem_15176 ⊢
      by_contra hc; apply core_arithmetic_eq_lem_15176; rw [max_eq_left (by omega)]; simp
  have det_eq_lem_132 : (Function.support fun v : Place κ Φ => (Module.finrank κ (TensorRestricts v) : ℤ) * max 0 (v.nat_deg_exists_lem g)).Finite :=
    h2.subset fun v core_arithmetic_eq_lem_15176 => by
      simp only [Function.mem_support, Set.mem_ofPred_eq] at core_arithmetic_eq_lem_15176 ⊢
      by_contra hc; apply core_arithmetic_eq_lem_15176; rw [max_eq_left (by omega)]; simp
  have key : (fun v : Place κ Φ => (Module.finrank κ (TensorRestricts v) : ℤ) * v.nat_deg_exists_lem g) = fun v =>
      (Module.finrank κ (TensorRestricts v) : ℤ) * max 0 (v.nat_deg_exists_lem g) - (Module.finrank κ (TensorRestricts v) : ℤ) * max 0 (-v.nat_deg_exists_lem g) := by
    funext v; rw [← mul_sub]; congr 1; omega
  rw [key, finsum_sub_distrib det_eq_lem_132 hs1, ← e1, ← e2, sub_self]

theorem finrank_eq_lem_226 (K : IntermediateField κ L) : CharZero K :=
  charZero_of_injective_algebraMap (algebraMap κ K).injective

theorem finrank_eq_lem_38 {τ : Type} (μ : τ → L) (u : L) :
    deg_ne_lem (adjoin κ (Set.range μ)) u = Module.finrank (adjoin κ (insert u (Set.range μ))) L := by
  unfold deg_ne_lem
  have e : (IntermediateField.adjoin (adjoin κ (Set.range μ)) ({u} : Set L)).restrictScalars κ =
      adjoin κ (insert u (Set.range μ)) := by
    rw [adjoin_adjoin_left, Set.union_singleton]
  rw [← e]
  rfl

open scoped algebraAdjoinAdjoin in
theorem card_eq_lem_200 {k E τ : Type} [Field k] [Field E] [Algebra k E] [Fintype τ] (y : τ → E)
    (hy : AlgebraicIndependent k y) : Algebra.trdeg k (adjoin k (Set.range y)) = Fintype.card τ := by
  set A := Algebra.adjoin k (Set.range y)
  have hK : Algebra.trdeg k (adjoin k (Set.range y)) = Algebra.trdeg k A := by
    rw [← trdeg_add_eq k A, trdeg_eq_zero (R := A), add_zero]
  let y' : τ → A := fun i => ⟨y i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have htop : Algebra.adjoin k (Set.range y') = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨a, ha⟩ -
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact Algebra.subset_adjoin ⟨i, rfl⟩
    | algebraMap r => exact Subalgebra.algebraMap_mem _ r
    | add x z hx hz ihx ihz => exact Subalgebra.add_mem _ ihx ihz
    | mul x z hx hz ihx ihz => exact Subalgebra.mul_mem _ ihx ihz
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range y')) A := ⟨fun a => by
    have h := isAlgebraic_algebraMap (R := Algebra.adjoin k (Set.range y')) (A := A)
      (⟨a, htop ▸ Algebra.mem_top⟩ : Algebra.adjoin k (Set.range y'))
    exact h⟩
  have hle : Algebra.trdeg k A ≤ Fintype.card τ := by
    refine (Algebra.IsAlgebraic.trdeg_le_cardinalMk k (Set.range y')).trans ?_
    rw [← Cardinal.mk_fintype]
    exact Cardinal.mk_range_le
  rw [hK]
  refine le_antisymm hle ?_
  have h' : AlgebraicIndependent k y' := AlgebraicIndependent.of_comp A.val hy
  rw [← Cardinal.mk_fintype]
  exact h'.cardinalMk_le_trdeg

theorem matrix_linear_eq_lem_4158 (ht : Algebra.trdeg κ Φ = 1) (φ : Φ →ₐ[κ] L) {τ : Type} [Fintype τ] (μ : τ → L)
    (hμ : AlgebraicIndependent φ.fieldRange μ) (hgen : Subfield.closure (Set.range φ ∪ Set.range μ) = ⊤) :
    Algebra.trdeg (adjoin κ (Set.range μ)) L = 1 := by
  set F := φ.fieldRange
  have hE : Algebra.trdeg κ Φ = Algebra.trdeg κ F :=
    (AlgEquiv.ofInjectiveField φ).trdeg_eq.trans (by rw [← AlgHom.fieldRange_toSubalgebra]; rfl)
  have h_step_hyp_25894 : adjoin F (Set.range μ) = ⊤ := by
    rw [eq_top_iff]
    have h1 : Set.range φ ⊆ adjoin F (Set.range μ) := by
      rintro _ ⟨a, rfl⟩
      exact (adjoin F (Set.range μ)).algebraMap_mem ⟨φ a, AlgHom.mem_fieldRange.2 ⟨a, rfl⟩⟩
    have h3 : Set.range μ ⊆ adjoin F (Set.range μ) := subset_adjoin _ _
    intro z _
    have hz : z ∈ Subfield.closure (Set.range φ ∪ Set.range μ) := by rw [hgen]; trivial
    exact (Subfield.closure_le (t := (adjoin F (Set.range μ)).toSubfield)).2 (Set.union_subset h1 h3) hz
  have prop_fld_480 : Algebra.trdeg F L = Fintype.card τ := by
    rw [← card_eq_lem_200 μ hμ, h_step_hyp_25894]
    exact (IntermediateField.topEquiv (F := F) (E := L)).trdeg_eq.symm
  have hL : Algebra.trdeg κ L = 1 + Fintype.card τ := by
    rw [← trdeg_add_eq κ F, ← hE, ht, prop_fld_480]
  have hK : Algebra.trdeg κ (adjoin κ (Set.range μ)) = Fintype.card τ :=
    card_eq_lem_200 μ (hμ.restrictScalars (K := F) (by exact (algebraMap κ F).injective))
  have matrix_linear_le_lem_250 := trdeg_add_eq κ (adjoin κ (Set.range μ)) (A := L)
  rw [hK, hL] at matrix_linear_le_lem_250
  have hfin : Algebra.trdeg (adjoin κ (Set.range μ)) L < Cardinal.aleph0 :=
    (le_add_self.trans_eq matrix_linear_le_lem_250).trans_lt (by
      rw [← Nat.cast_one, ← Nat.cast_add]; exact Cardinal.natCast_lt_aleph0)
  obtain ⟨b, hb⟩ := Cardinal.lt_aleph0.1 hfin
  rw [hb] at matrix_linear_le_lem_250 ⊢
  norm_cast at matrix_linear_le_lem_250 ⊢
  omega

theorem matrix_linear_finite_lem_30 (φ : Φ →ₐ[κ] L) {τ : Type} [Fintype τ] (μ : τ → L)
    (hgen : Subfield.closure (Set.range φ ∪ Set.range μ) = ⊤) :
    Algebra.EssFiniteType (adjoin κ (Set.range μ)) L := by
  have deriv_sum_eq_of_diff_lem_2 : Algebra.EssFiniteType κ L := by
    obtain ⟨s, hs⟩ := fg_top κ Φ
    rw [← fg_top_iff]
    refine fg_def.2 ⟨φ '' s ∪ Set.range μ, (s.finite_toSet.image _).union (Set.finite_range _), ?_⟩
    rw [eq_top_iff]
    have h1 : Set.range φ ⊆ adjoin κ (φ '' s ∪ Set.range μ) := by
      rintro _ ⟨a, rfl⟩
      have ha : φ a ∈ (adjoin κ (s : Set Φ)).map φ := ⟨a, by rw [hs]; trivial, rfl⟩
      rw [adjoin_map] at ha
      exact adjoin.mono _ _ _ Set.subset_union_left ha
    have h3 : Set.range μ ⊆ adjoin κ (φ '' s ∪ Set.range μ) := fun z hz => subset_adjoin _ _ (Or.inr hz)
    intro z _
    have hz : z ∈ Subfield.closure (Set.range φ ∪ Set.range μ) := by rw [hgen]; trivial
    exact (Subfield.closure_le (t := (adjoin κ (φ '' s ∪ Set.range μ)).toSubfield)).2 (Set.union_subset h1 h3) hz
  exact Algebra.EssFiniteType.of_comp κ (adjoin κ (Set.range μ)) L

theorem matrix_linear_eq_lem_12310 {k F : Type} [Field k] [Field F] [Algebra k F] (v : Place k F) (a : F)
    (h : a ∈ valDef_28 v) : zmodZmodDef v a = IsLocalRing.residue _ ⟨a, h⟩ := by
  simp only [zmodZmodDef, h, dite_true]

theorem matrix_linear_eq_lem_5320 {k F : Type} [Field k] [Field F] [Algebra k F] (v : Place k F) (a b : F)
    (ha : a ∈ valDef_28 v) (hb : b ∈ valDef_28 v) : zmodZmodDef v (a + b) = zmodZmodDef v a + zmodZmodDef v b := by
  rw [matrix_linear_eq_lem_12310 v _ (add_mem ha hb), matrix_linear_eq_lem_12310 v _ ha,
    matrix_linear_eq_lem_12310 v _ hb, ← map_add]
  rfl

theorem matrix_linear_eq_lem_11182 {k F : Type} [Field k] [Field F] [Algebra k F] (v : Place k F) (a b : F)
    (ha : a ∈ valDef_28 v) (hb : b ∈ valDef_28 v) : zmodZmodDef v (a * b) = zmodZmodDef v a * zmodZmodDef v b := by
  rw [matrix_linear_eq_lem_12310 v _ (mul_mem ha hb), matrix_linear_eq_lem_12310 v _ ha,
    matrix_linear_eq_lem_12310 v _ hb, ← map_mul]
  rfl

theorem matrix_linear_eq_of_mvpoly_poly_lem_384 {k F τ : Type} [Field k] [Field F] [Algebra k F] (v : Place k F)
    (x : τ → F) (hx : ∀ i, v.ArtinGaloisNs3068 (x i) 0) (h : MvPolynomial τ k) :
    zmodZmodDef v (aeval x h) = aeval (fun i => zmodZmodDef v (x i)) h := by
  have hm : ∀ p : MvPolynomial τ k, aeval x p ∈ valDef_28 v := fun p =>
    (Valuation.mem_valuationSubring_iff _ _).2 (v.artin_galois_iff_lem_30.1 (Place.ArtinGaloisNs3068.aeval hx p))
  induction h using MvPolynomial.induction_on with
  | C a =>
    have hc : algebraMap k F a ∈ valDef_28 v := by simpa using hm (C a)
    rw [aeval_C, aeval_C, matrix_linear_eq_lem_12310 v _ hc]
    rfl
  | add p q hp hq =>
    rw [map_add, map_add, ← hp, ← hq]
    exact matrix_linear_eq_lem_5320 v _ _ (hm p) (hm q)
  | mul_X p i hp =>
    have hxi : x i ∈ valDef_28 v := by simpa using hm (X i)
    rw [map_mul, map_mul, ← hp, aeval_X, aeval_X]
    exact matrix_linear_eq_lem_11182 v _ _ (hm p) hxi

theorem matrix_linear_iff_lem_620 {k F : Type} [Field k] [Field F] [Algebra k F] (v : Place k F) (y : F)
    (hy : v.ArtinGaloisNs3068 y 0) : zmodZmodDef v y = 0 ↔ v.val y < 1 := by
  have hm : y ∈ valDef_28 v := (Valuation.mem_valuationSubring_iff _ _).2 (v.artin_galois_iff_lem_30.1 hy)
  rw [matrix_linear_eq_lem_12310 v y hm, IsLocalRing.residue_eq_zero_iff,
    ValuationSubring.valuation_lt_one_iff]
  have e := (Valuation.isEquiv_valuation_valuationSubring v.val) 1 y
  simp only [map_one] at e
  rw [← not_le, ← not_le, e]

theorem matrix_linear_eq_lem_6574 {τ : Type} (μ : τ → L) (w : Place κ L) (h0 : ∀ s, w.ArtinGaloisNs3068 (μ s) 0)
    (hind : AlgebraicIndependent κ fun s => zmodZmodDef w (μ s)) (c : adjoin κ (Set.range μ)) (hc : c ≠ 0) :
    w.val (c : L) = 1 := by
  have key : ∀ r : MvPolynomial τ κ, r ≠ 0 → w.val (aeval μ r) = 1 := by
    intro r hr
    have IsSumExistsPred28 := Place.ArtinGaloisNs3068.aeval h0 r
    refine le_antisymm (w.artin_galois_iff_lem_30.1 IsSumExistsPred28) (not_lt.1 fun hlt => hr ?_)
    have h1 := (matrix_linear_iff_lem_620 w _ IsSumExistsPred28).2 hlt
    rw [matrix_linear_eq_of_mvpoly_poly_lem_384 w μ h0 r] at h1
    exact algebraicIndependent_iff.1 hind r h1
  obtain ⟨r, s, hrs⟩ := (mem_adjoin_range_iff κ μ (c : L)).1 c.2
  have hc' : (c : L) ≠ 0 := fun e => hc (Subtype.ext e)
  have hr : r ≠ 0 := by rintro rfl; simp [hrs] at hc'
  have hs : s ≠ 0 := by rintro rfl; simp [hrs] at hc'
  rw [hrs, map_div₀, key r hr, key s hs, div_one]

theorem finrank_eq_lem_140 {τ : Type} (μ : τ → L) (v : Place κ Φ) (polynomial_rings_lt_lem_158 : Place κ L)
    (h : ∀ c : adjoin κ (Set.range μ), c ≠ 0 → polynomial_rings_lt_lem_158.val (c : L) = 1) (ψ : TensorRestricts v →ₐ[κ] TensorRestricts polynomial_rings_lt_lem_158)
    (polynomial_rings_eq_lem_148 : Subfield.closure (Set.range ψ ∪ Set.range fun s => zmodZmodDef polynomial_rings_lt_lem_158 (μ s)) = ⊤)
    (hind : AlgebraicIndependent ψ.fieldRange fun s => zmodZmodDef polynomial_rings_lt_lem_158 (μ s)) :
    Module.finrank (adjoin κ (Set.range μ)) (TensorRestricts (matrixLinearDef_1232 (adjoin κ (Set.range μ)) polynomial_rings_lt_lem_158 h)) =
      Module.finrank κ (TensorRestricts v) := by
  set K := adjoin κ (Set.range μ) with hK
  set w := matrixLinearDef_1232 K polynomial_rings_lt_lem_158 h with hw
  let g : K →+* TensorRestricts polynomial_rings_lt_lem_158 := algebraMap K (TensorRestricts w)
  have hg : ∀ x : K, g x = zmodZmodDef polynomial_rings_lt_lem_158 (x : L) := fun x => by
    rw [matrix_linear_eq_lem_12310 polynomial_rings_lt_lem_158 (x : L) (artin_galois_mem_lem_718 w x : (x : L) ∈ valDef_28 polynomial_rings_lt_lem_158)]; rfl
  let ν : τ → TensorRestricts polynomial_rings_lt_lem_158 := fun s => zmodZmodDef polynomial_rings_lt_lem_158 (μ s)
  let E : Subfield (TensorRestricts polynomial_rings_lt_lem_158) := (algebraMap κ (TensorRestricts polynomial_rings_lt_lem_158)).fieldRange
  let F : Subfield (TensorRestricts polynomial_rings_lt_lem_158) := (ψ : TensorRestricts v →+* TensorRestricts polynomial_rings_lt_lem_158).fieldRange
  have hEF : E ≤ F := by
    rintro _ ⟨c, rfl⟩
    exact ⟨algebraMap κ (TensorRestricts v) c, ψ.commutes c⟩
  have h_step_hyp_38500 : AlgebraicIndependent F ν := hind
  have hG : g.fieldRange = Subfield.closure (E ∪ Set.range ν) := by
    apply le_antisymm
    · rintro _ ⟨⟨x, hx⟩, rfl⟩
      induction hx using IntermediateField.adjoin_induction with
      | mem y hy =>
        obtain ⟨s, rfl⟩ := hy
        exact Subfield.subset_closure (Or.inr ⟨s, by rw [hg]⟩)
      | algebraMap c => exact Subfield.subset_closure (Or.inl ⟨c, rfl⟩)
      | add y z hy hz ihy ihz =>
        have := add_mem ihy ihz
        rw [← map_add] at this
        exact this
      | inv y hy ihy =>
        have := inv_mem ihy
        rw [← map_inv₀] at this
        exact this
      | mul y z hy hz ihy ihz =>
        have := mul_mem ihy ihz
        rw [← map_mul] at this
        exact this
    · rw [Subfield.closure_le]
      rintro _ (⟨c, rfl⟩ | ⟨s, rfl⟩)
      · exact ⟨algebraMap κ K c, rfl⟩
      · exact ⟨⟨μ s, subset_adjoin κ _ ⟨s, rfl⟩⟩, hg _⟩
  have hF : Subfield.closure (F ∪ Set.range ν) = ⊤ := by
    rw [← polynomial_rings_eq_lem_148, RingHom.coe_fieldRange]
    rfl
  have h1 : Module.finrank K (TensorRestricts w) = Module.finrank g.fieldRange (TensorRestricts polynomial_rings_lt_lem_158) :=
    Algebra.finrank_eq_of_equiv_equiv g.rangeRestrictFieldEquiv (RingEquiv.refl _) (by ext x; rfl)
  have h2 : Module.finrank κ (TensorRestricts v) = Module.finrank (algebraMap κ (TensorRestricts v)).fieldRange (TensorRestricts v) :=
    Algebra.finrank_eq_of_equiv_equiv (algebraMap κ (TensorRestricts v)).rangeRestrictFieldEquiv (RingEquiv.refl _)
      (by ext x; rfl)
  have h_step_hyp_3634 : E = ((algebraMap κ (TensorRestricts v)).fieldRange).map (ψ : TensorRestricts v →+* TensorRestricts polynomial_rings_lt_lem_158) := by
    rw [RingHom.map_fieldRange, AlgHom.comp_algebraMap]
  have h_step_hyp_14124 : F = (⊤ : Subfield (TensorRestricts v)).map (ψ : TensorRestricts v →+* TensorRestricts polynomial_rings_lt_lem_158) := RingHom.fieldRange_eq_map _
  rw [h1, h2, ← Subfield.relfinrank_top_right, ← Subfield.relfinrank_top_right, hG, ← hF,
    finrank_eq_lem_28 E F hEF ν h_step_hyp_38500, h_step_hyp_3634, h_step_hyp_14124, Subfield.relfinrank_map_map]

theorem mvpoly_poly_finrank_iff_lem (ht : Algebra.trdeg κ Φ = 1) (φ : Φ →ₐ[κ] L) {τ : Type} (μ : τ → L)
    (hμ : AlgebraicIndependent φ.fieldRange μ) (hgen : Subfield.closure (Set.range φ ∪ Set.range μ) = ⊤)
    (v : Place κ Φ) : ∃ w : Place (adjoin κ (Set.range μ)) L, (∀ a, w.nat_deg_exists_lem (φ a) = v.nat_deg_exists_lem a) ∧
      Module.finrank (adjoin κ (Set.range μ)) (TensorRestricts w) = Module.finrank κ (TensorRestricts v) ∧
      ∀ (P : MvPolynomial τ Φ) (n : ℤ), w.ArtinGaloisNs3068 (eval₂ φ.toRingHom μ P) n ↔ ∀ α, v.ArtinGaloisNs3068 (P.coeff α) n := by
  obtain ⟨polynomial_rings_lt_lem_158, ψ, hG⟩ := matrix_linear_exists_lem_764 hgen hμ v
  obtain ⟨-, polynomial_rings_eq_lem_148, h_step_hyp_26470, -⟩ := PolynomialRingsNs106.spec hgen hG
  obtain ⟨⟨-, h_ideal_hyp_142⟩, -, h0, hind⟩ := hG
  have h_step_hyp_10324 : AlgebraicIndependent κ fun s => zmodZmodDef polynomial_rings_lt_lem_158 (μ s) :=
    hind.restrictScalars (algebraMap κ ψ.fieldRange).injective
  have matrixLinearDef_1304 := fun (c : adjoin κ (Set.range μ)) (hc : c ≠ 0) => matrix_linear_eq_lem_6574 μ polynomial_rings_lt_lem_158 h0 h_step_hyp_10324 c hc
  refine ⟨matrixLinearDef_1232 _ polynomial_rings_lt_lem_158 matrixLinearDef_1304, fun a => ?_, finrank_eq_lem_140 μ v polynomial_rings_lt_lem_158 matrixLinearDef_1304 ψ polynomial_rings_eq_lem_148 hind,
    fun P n => h_step_hyp_26470 P n⟩
  have := h_ideal_hyp_142 a
  simp only [Nat.cast_one, one_mul] at this
  exact this

theorem matrix_linear_exists_lem_216 (ht : Algebra.trdeg κ Φ = 1) (φ : Φ →ₐ[κ] L) {τ : Type} (μ : τ → L)
    (hμ : AlgebraicIndependent φ.fieldRange μ) (w : Place (adjoin κ (Set.range μ)) L) (v : Place κ Φ) (e : ℕ)
    (h : IsArtinGaloisPropPred20 φ (matrixLinearDef_1162 (adjoin κ (Set.range μ)) w) v e) :
    ∃ ψ, PolynomialRingsNs106 φ μ (matrixLinearDef_1162 (adjoin κ (Set.range μ)) w) v e ψ := by
  obtain ⟨ψ, hψ⟩ := artin_galois_eq_lem_8590 φ h
  have hs : ∀ s, μ s ∈ adjoin κ (Set.range μ) := fun s => subset_adjoin κ _ (Set.mem_range_self s)
  have IsSumExistsPred28 : ∀ s, (matrixLinearDef_1162 (adjoin κ (Set.range μ)) w).ArtinGaloisNs3068 (μ s) 0 := fun s => by
    have := w.artin_galois_eq_lem_1500 (⟨μ s, hs s⟩ : adjoin κ (Set.range μ))
    exact this
  refine ⟨ψ, h, hψ, IsSumExistsPred28, ?_⟩
  have h_step_hyp_45210 : AlgebraicIndependent κ μ :=
    AlgebraicIndependent.restrictScalars (K := φ.fieldRange) (algebraMap κ φ.fieldRange).injective hμ
  have hμK : AlgebraicIndependent κ (fun s => (⟨μ s, hs s⟩ : adjoin κ (Set.range μ))) :=
    AlgebraicIndependent.of_comp (adjoin κ (Set.range μ)).val h_step_hyp_45210
  let f : adjoin κ (Set.range μ) →ₐ[κ] TensorRestricts (matrixLinearDef_1162 (adjoin κ (Set.range μ)) w) :=
    { toRingHom := algebraMap (adjoin κ (Set.range μ)) (TensorRestricts w)
      commutes' := fun c => by
        show IsLocalRing.residue _ _ = IsLocalRing.residue _ _
        congr 1 }
  have hf : Function.Injective f := (algebraMap (adjoin κ (Set.range μ)) (TensorRestricts w)).injective
  have h_step_hyp_26672 : (fun s => zmodZmodDef (matrixLinearDef_1162 (adjoin κ (Set.range μ)) w) (μ s)) =
      f ∘ fun s => (⟨μ s, hs s⟩ : adjoin κ (Set.range μ)) := by
    funext s
    have hm : μ s ∈ valDef_28 (matrixLinearDef_1162 (adjoin κ (Set.range μ)) w) := IsSumExistsPred28 s
    simp only [zmodZmodDef, hm, ↓reduceDIte]
    rfl
  have hind : AlgebraicIndependent κ (fun s => zmodZmodDef (matrixLinearDef_1162 (adjoin κ (Set.range μ)) w) (μ s)) := by
    rw [h_step_hyp_26672]; exact hμK.map' hf
  have h0 : Algebra.trdeg κ (TensorRestricts v) = 0 := by
    have := matrix_linear_le_lem_78 v
    rw [ht] at this
    by_contra coeff_ne_zero_of_val_lem
    have h1 : (1 : Cardinal) ≤ Algebra.trdeg κ (TensorRestricts v) := Cardinal.one_le_iff_ne_zero.mpr coeff_ne_zero_of_val_lem
    have h2 : (1 : Cardinal) + 1 ≤ Algebra.trdeg κ (TensorRestricts v) + 1 := by gcongr
    have h3 := le_trans h2 this
    norm_num at h3
  have : Algebra.IsAlgebraic κ (TensorRestricts v) := trdeg_eq_zero_iff.mp h0
  have : Algebra.IsAlgebraic κ ψ.fieldRange := (AlgEquiv.ofInjectiveField ψ).isAlgebraic
  exact hind.extendScalars ψ.fieldRange

theorem matrix_linear_eq_lem_3464 (ht : Algebra.trdeg κ Φ = 1) (φ : Φ →ₐ[κ] L) {τ : Type} (μ : τ → L)
    (hμ : AlgebraicIndependent φ.fieldRange μ) (hgen : Subfield.closure (Set.range φ ∪ Set.range μ) = ⊤)
    (w : Place (adjoin κ (Set.range μ)) L) : (∀ a, w.nat_deg_exists_lem (φ a) = 0) ∨ ∃ v : Place κ Φ, ∀ a, w.nat_deg_exists_lem (φ a) = v.nat_deg_exists_lem a := by
  by_cases h0 : ∀ a, w.nat_deg_exists_lem (φ a) = 0
  · exact Or.inl h0
  · right
    obtain ⟨v, e, hL⟩ := matrix_linear_exists_lem_390 φ (matrixLinearDef_1162 _ w) (not_forall.mp h0)
    obtain ⟨ψ, hG⟩ := matrix_linear_exists_lem_216 ht φ μ hμ w v e hL
    have he := (PolynomialRingsNs106.spec hgen hG).1
    subst he
    refine ⟨v, fun a => ?_⟩
    have := hL.2 a
    rw [Nat.cast_one, one_mul] at this
    exact this

theorem matrix_linear_eq_lem_2830 (ht : Algebra.trdeg κ Φ = 1) (φ : Φ →ₐ[κ] L) {τ : Type} (μ : τ → L)
    (hμ : AlgebraicIndependent φ.fieldRange μ) (hgen : Subfield.closure (Set.range φ ∪ Set.range μ) = ⊤)
    (v : Place κ Φ) (w w' : Place (adjoin κ (Set.range μ)) L) (h : ∀ a, w.nat_deg_exists_lem (φ a) = v.nat_deg_exists_lem a)
    (h' : ∀ a, w'.nat_deg_exists_lem (φ a) = v.nat_deg_exists_lem a) : w = w' := by
  have hL : IsArtinGaloisPropPred20 φ (matrixLinearDef_1162 _ w) v 1 := ⟨one_pos, fun a => by rw [Nat.cast_one, one_mul]; exact h a⟩
  have hL' : IsArtinGaloisPropPred20 φ (matrixLinearDef_1162 _ w') v 1 := ⟨one_pos, fun a => by rw [Nat.cast_one, one_mul]; exact h' a⟩
  obtain ⟨ψ, hG⟩ := matrix_linear_exists_lem_216 ht φ μ hμ w v 1 hL
  obtain ⟨ψ', hG'⟩ := matrix_linear_exists_lem_216 ht φ μ hμ w' v 1 hL'
  have := (PolynomialRingsNs106.spec hgen hG).2.2.2 _ _ _ hG'
  exact Place.ext (congrArg Place.val this).symm

theorem sum_iff_of_mvpoly_poly_lem_6 (φ : Φ →ₐ[κ] L) {τ : Type} [Fintype τ] (μ : τ → L) {K : IntermediateField κ L}
    (v : Place κ Φ) (w : Place K L)
    (hP : ∀ (P : MvPolynomial τ Φ) (n : ℤ), w.ArtinGaloisNs3068 (eval₂ φ.toRingHom μ P) n ↔ ∀ α, v.ArtinGaloisNs3068 (P.coeff α) n)
    (y : τ → Φ) (n : ℤ) : w.ArtinGaloisNs3068 (∑ s, μ s * φ (y s)) n ↔ ∀ s, v.ArtinGaloisNs3068 (y s) n := by
  have he : eval₂ φ.toRingHom μ (∑ s, monomial (Finsupp.single s 1) (y s)) = ∑ s, μ s * φ (y s) := by
    rw [eval₂_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [eval₂_monomial, Finsupp.prod_single_index (by simp)]
    simp [mul_comm]
  rw [← he, hP]
  constructor
  · intro h s
    have h1 := h (Finsupp.single s 1)
    rwa [coeff_sum, Finset.sum_eq_single s (fun s' _ hs' => by
      rw [coeff_monomial, if_neg]
      intro e
      exact hs' ((Finsupp.single_left_inj one_ne_zero).1 e)) (by simp), coeff_monomial, if_pos rfl] at h1
  · intro h α
    rw [coeff_sum]
    refine Place.ArtinGaloisNs3068.core_arithmetic_prop_lem_8 fun s _ => ?_
    rw [coeff_monomial]
    split_ifs
    · exact h s
    · exact v.matrix_linear_eq_lem_12404 n

theorem matrix_linear_eq_of_mvpoly_poly_lem_126 (φ : Φ →ₐ[κ] L) {τ : Type} [Fintype τ] (μ : τ → L) {K : IntermediateField κ L}
    (v : Place κ Φ) (w : Place K L) (hw : ∀ a, w.nat_deg_exists_lem (φ a) = v.nat_deg_exists_lem a)
    (hP : ∀ (P : MvPolynomial τ Φ) (n : ℤ), w.ArtinGaloisNs3068 (eval₂ φ.toRingHom μ P) n ↔ ∀ α, v.ArtinGaloisNs3068 (P.coeff α) n)
    {a : Finset Φ} (x0 : Φ) (y : τ → Φ) (hx0 : x0 ≠ 0) (ha0 : x0 ∈ a) (hy : ∀ s, y s ∈ a)
    (hay : ∀ z ∈ a, z = x0 ∨ ∃ s, y s = z) (u : L) (hu : u * φ x0 + ∑ s, μ s * φ (y s) = 0) :
    max 0 (-w.nat_deg_exists_lem u) = artin_galois_exists_lem_16 v a + v.nat_deg_exists_lem x0 := by
  set S := ∑ s, μ s * φ (y s) with h_step_hyp_43226
  have hS := sum_iff_of_mvpoly_poly_lem_6 φ μ v w hP y
  have IsSumExistsPred28 : ∀ z ∈ a, v.ArtinGaloisNs3068 z (-artin_galois_exists_lem_16 v a) := fun z hz => submodule_abs_le_lem_40 v (Submodule.subset_span hz)
  obtain ⟨z, hza, h_step_hyp_21172, h_coeff_ne_hyp⟩ := matrix_linear_exists_lem_1142 v ⟨x0, ha0, hx0⟩
  have h_le_hyp_2982 : -artin_galois_exists_lem_16 v a ≤ v.nat_deg_exists_lem x0 := (v.artin_galois_iff_lem_16 hx0).1 (IsSumExistsPred28 x0 ha0)
  have h_ne_zero_hyp_34 : φ x0 ≠ 0 := fun e => hx0 (φ.toRingHom.injective (by simpa using e))
  have hmul : φ x0 * u = -S := by rw [mul_comm]; exact eq_neg_of_add_eq_zero_left hu
  have h_step_hyp_57186 : w.ArtinGaloisNs3068 S (-artin_galois_exists_lem_16 v a) := (hS _).2 fun s => IsSumExistsPred28 _ (hy s)
  rcases eq_or_lt_of_le h_le_hyp_2982 with h | h
  · have hu0 : w.ArtinGaloisNs3068 u 0 := by
      refine Place.ArtinGaloisNs3068.polynomial_rings_eq_lem_18 (u := φ x0) (m := -artin_galois_exists_lem_16 v a) ?_ ?_
      · rw [hmul, add_zero]; exact h_step_hyp_57186.mvpoly_poly_eq_lem_14
      · rw [w.artin_galois_iff_lem_16 h_ne_zero_hyp_34, hw]; omega
    rcases w.artin_galois_iff_lem_442.1 hu0 with e | e
    · rw [e]; simp; omega
    · omega
  · have hzx : z ≠ x0 := fun e => by rw [e] at h_coeff_ne_hyp; omega
    obtain ⟨s, rfl⟩ := (hay z hza).resolve_left hzx
    have hn : ¬ w.ArtinGaloisNs3068 S (-artin_galois_exists_lem_16 v a + 1) := fun hc => by
      have := (hS _).1 hc s
      rw [v.artin_galois_iff_lem_16 h_step_hyp_21172] at this; omega
    have hS0 : S ≠ 0 := fun e => hn (by rw [e]; exact w.matrix_linear_eq_lem_12404 _)
    have hSo : w.nat_deg_exists_lem S = -artin_galois_exists_lem_16 v a := by
      have h1 := (w.artin_galois_iff_lem_16 hS0).1 h_step_hyp_57186
      have h2 : ¬ (-artin_galois_exists_lem_16 v a + 1 ≤ w.nat_deg_exists_lem S) := fun hc => hn ((w.artin_galois_iff_lem_16 hS0).2 hc)
      omega
    have hu0 : u ≠ 0 := fun e => hS0 (by rw [e, mul_zero] at hmul; exact neg_eq_zero.1 hmul.symm)
    have ho := w.artin_galois_ne_zero_lem_4 h_ne_zero_hyp_34 hu0
    rw [hmul, w.artin_galois_eq_lem_102, hSo, hw] at ho
    omega

theorem matrix_linear_eq_zero_of_sum_lem_14 (φ : Φ →ₐ[κ] L) {τ : Type} [Fintype τ] (μ : τ → L) (K : IntermediateField κ L)
    (hμK : ∀ s, μ s ∈ K) (w : Place K L) (hw : ∀ a, w.nat_deg_exists_lem (φ a) = 0) (x0 : Φ) (y : τ → Φ) (hx0 : x0 ≠ 0)
    (u : L) (hu : u * φ x0 + ∑ s, μ s * φ (y s) = 0) : max 0 (-w.nat_deg_exists_lem u) = 0 := by
  have h_ne_zero_hyp_34 : φ x0 ≠ 0 := fun e => hx0 (φ.toRingHom.injective (by simpa using e))
  have hmul : φ x0 * u = -∑ s, μ s * φ (y s) := by rw [mul_comm]; exact eq_neg_of_add_eq_zero_left hu
  have hS : w.ArtinGaloisNs3068 (∑ s, μ s * φ (y s)) 0 := by
    refine Place.ArtinGaloisNs3068.core_arithmetic_prop_lem_8 fun s _ => ?_
    have h1 : w.ArtinGaloisNs3068 (μ s) 0 := by
      have := w.artin_galois_eq_lem_1500 (⟨μ s, hμK s⟩ : K)
      simpa using this
    have h2 : w.ArtinGaloisNs3068 (φ (y s)) 0 := w.artin_galois_iff_lem_442.2 (by rw [hw]; exact Or.inr le_rfl)
    simpa using h1.mul h2
  have hu0 : w.ArtinGaloisNs3068 u 0 := by
    refine Place.ArtinGaloisNs3068.polynomial_rings_eq_lem_18 (u := φ x0) (m := 0) ?_ ?_
    · rw [hmul, add_zero]; exact hS.mvpoly_poly_eq_lem_14
    · rw [w.artin_galois_iff_lem_16 h_ne_zero_hyp_34, hw]; omega
  rcases w.artin_galois_iff_lem_442.1 hu0 with e | e
  · rw [e]; simp
  · omega

theorem finrank_prop_of_abs_sum_lem (ht : Algebra.trdeg κ Φ = 1) {a : Finset Φ} (ha : MatrixLinearNs384 a) : {v : Place κ Φ | artin_galois_exists_lem_16 v a ≠ 0}.Finite ∧
    (IsFinrankAbsExistsPred κ [a] : ℤ) = ∑ᶠ v : Place κ Φ, (Module.finrank κ (TensorRestricts v) : ℤ) * artin_galois_exists_lem_16 v a := by
  obtain ⟨x0, h_step_hyp_53820, hx0⟩ := ha
  let s0 : a := ⟨x0, h_step_hyp_53820⟩
  have hF : ∀ i i' : Fin [a].length, i = i' := fun i i' => Fin.ext (by
    have h1 := i.2
    have h2 := i'.2
    simp only [List.length_singleton] at h1 h2
    omega)
  let h_eq_hyp_8246 : a → Fin [a].length := fun _ => 0
  let xa : a → Φ := fun s => (s : Φ)
  have h_step_hyp_39078 : IsMatrixIffPred [a] h_eq_hyp_8246 xa := by
    intro i
    have hi : i = 0 := hF _ _
    subst hi
    ext z
    simp [h_eq_hyp_8246, xa]
  obtain ⟨L', _, _, j', h_step_hyp_60558, hS⟩ := MatrixLinearStruct320 (κ := κ) h_eq_hyp_8246 xa (fun i => ⟨s0, hF _ _, hx0⟩)
  have hI := finrank_eq_lem_30 (fun c hc => by simp at hc; subst hc; exact ⟨x0, h_step_hyp_53820, hx0⟩) (by simpa using ht) h_step_hyp_39078 hS
  let b : Fin [a].length → a := fun _ => s0
  obtain ⟨hrel, hind, hgen⟩ := (sum_iff_lem_16 b (fun i => ⟨hF _ _, hx0⟩)).1 hS
  let μ : {s : a // s ∉ Set.range b} → L' := fun s => h_step_hyp_60558 s
  have hμ : AlgebraicIndependent j'.fieldRange μ := matrix_linear_prop_lem_622 j' μ hind
  have h_step_hyp_46490 : Subfield.closure (Set.range j' ∪ Set.range μ) = ⊤ := hgen
  let y : {s : a // s ∉ Set.range b} → Φ := fun s => (s.1 : Φ)
  have hy : ∀ s, y s ∈ a := fun s => s.1.2
  have hmem : ∀ s : a, s ∉ Set.range b ↔ s ≠ s0 := by
    intro s
    simp [b, eq_comm]
  have hay : ∀ z ∈ a, z = x0 ∨ ∃ s, y s = z := by
    intro z hz
    by_cases h : z = x0
    · exact Or.inl h
    · refine Or.inr ⟨⟨⟨z, hz⟩, (hmem _).2 fun e => h (congrArg Subtype.val e)⟩, rfl⟩
  have hu : h_step_hyp_60558 s0 * j' x0 + ∑ s, μ s * j' (y s) = 0 := by
    have h0 : ∑ s : a, h_step_hyp_60558 s * j' (xa s) = 0 := by
      have h1 := hrel 0
      first
        | rwa [Finset.filter_true_of_mem (fun s _ => hF (h_eq_hyp_8246 s) 0)] at h1
        | (convert h1 using 1; apply Finset.sum_congr _ (fun _ _ => rfl); ext s; simp [hF (h_eq_hyp_8246 s) 0])
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s0)] at h0
    rw [Finset.sum_subtype (Finset.univ.erase s0) (p := fun s => s ∉ Set.range b)
      (fun s => by
        show s ∈ Finset.univ.erase s0 ↔ s ∉ Set.range b
        rw [hmem s, Finset.mem_erase]
        simp)] at h0
    exact h0
  have hrange : Set.range h_step_hyp_60558 = insert (h_step_hyp_60558 s0) (Set.range μ) := by
    ext z
    constructor
    · rintro ⟨s, rfl⟩
      by_cases h : s = s0
      · subst h; exact Or.inl rfl
      · exact Or.inr ⟨⟨s, (hmem s).2 h⟩, rfl⟩
    · rintro (rfl | ⟨s, rfl⟩)
      · exact ⟨s0, rfl⟩
      · exact ⟨s.1, rfl⟩
  have : CharZero (adjoin κ (Set.range μ)) := finrank_eq_lem_226 _
  have : Algebra.EssFiniteType (adjoin κ (Set.range μ)) L' := matrix_linear_finite_lem_30 j' μ h_step_hyp_46490
  obtain ⟨h_eq_hyp_4376, IsPolyCoeffNatDegLePred6⟩ := finrank_prop_of_abs_sum_lem_2 (matrix_linear_eq_lem_4158 ht j' μ hμ h_step_hyp_46490) (h_step_hyp_60558 s0)
  have h_finrank_le_hyp_42 : (IsFinrankAbsExistsPred κ [a] : ℤ) = ∑ᶠ w : Place (adjoin κ (Set.range μ)) L',
      (Module.finrank (adjoin κ (Set.range μ)) (TensorRestricts w) : ℤ) * max 0 (-w.nat_deg_exists_lem (h_step_hyp_60558 s0)) := by
    rw [hI, hrange, ← finrank_eq_lem_38]
    exact IsPolyCoeffNatDegLePred6
  choose G h_step_hyp_38818 hGf h_eq_hyp_2758 using mvpoly_poly_finrank_iff_lem ht j' μ hμ h_step_hyp_46490
  have h_inj_hyp_232 : Function.Injective G := by
    intro v v' h
    apply matrix_linear_eq_lem_7544
    intro z
    rw [← h_step_hyp_38818 v z, ← h_step_hyp_38818 v' z, h]
  have h_step_hyp_51140 : ∀ v, max 0 (-(G v).nat_deg_exists_lem (h_step_hyp_60558 s0)) = artin_galois_exists_lem_16 v a + v.nat_deg_exists_lem x0 := fun v =>
    matrix_linear_eq_of_mvpoly_poly_lem_126 j' μ v (G v) (h_step_hyp_38818 v) (h_eq_hyp_2758 v) x0 y hx0 h_step_hyp_53820 hy hay _ hu
  have hsupp : ∀ w : Place (adjoin κ (Set.range μ)) L', max 0 (-w.nat_deg_exists_lem (h_step_hyp_60558 s0)) ≠ 0 → w ∈ Set.range G := by
    intro w hw
    rcases matrix_linear_eq_lem_3464 ht j' μ hμ h_step_hyp_46490 w with h0 | ⟨v, core_arithmetic_eq_lem_15176⟩
    · exact absurd (matrix_linear_eq_zero_of_sum_lem_14 j' μ _ (fun s => (subset_adjoin κ (Set.range μ) ⟨s, rfl⟩ : μ s ∈ adjoin κ (Set.range μ))) w h0 x0 y hx0 _ hu) hw
    · exact ⟨v, matrix_linear_eq_lem_2830 ht j' μ hμ h_step_hyp_46490 v _ _ (h_step_hyp_38818 v) core_arithmetic_eq_lem_15176⟩
  obtain ⟨h_step_hyp_31564, mvpoly_poly_tot_deg_le_lem_206⟩ := finrank_eq_zero_of_abs_sum_lem ht hx0
  have h_finite_hyp_10 : {v : Place κ Φ | artin_galois_exists_lem_16 v a ≠ 0}.Finite := by
    refine ((h_eq_hyp_4376.preimage h_inj_hyp_232.injOn).union h_step_hyp_31564).subset ?_
    intro v core_arithmetic_eq_lem_15176
    by_contra hc
    simp only [Set.mem_union, Set.mem_preimage, Set.mem_ofPred_eq, not_or, not_lt, not_not] at hc
    apply core_arithmetic_eq_lem_15176
    have h1 := h_step_hyp_51140 v
    rw [max_eq_left (by omega)] at h1
    omega
  refine ⟨h_finite_hyp_10, ?_⟩
  have hsub : Function.support (fun w : Place (adjoin κ (Set.range μ)) L' =>
      (Module.finrank (adjoin κ (Set.range μ)) (TensorRestricts w) : ℤ) * max 0 (-w.nat_deg_exists_lem (h_step_hyp_60558 s0))) ⊆ Set.range G := by
    intro w hw
    exact hsupp w (right_ne_zero_of_mul hw)
  have key : ∀ F : Place (adjoin κ (Set.range μ)) L' → ℤ, Function.support F ⊆ Set.range G →
      ∑ᶠ w, F w = ∑ᶠ v, F (G v) := by
    intro F h
    rw [← finsum_mem_range h_inj_hyp_232, ← finsum_mem_inter_support, Set.inter_eq_right.2 h, ← finsum_mem_univ,
      ← finsum_mem_inter_support, Set.univ_inter]
  rw [h_finrank_le_hyp_42, key _ hsub]
  simp_rw [hGf, h_step_hyp_51140, mul_add]
  rw [finsum_add_distrib, mvpoly_poly_tot_deg_le_lem_206, add_zero]
  · exact h_finite_hyp_10.subset fun v core_arithmetic_eq_lem_15176 => right_ne_zero_of_mul core_arithmetic_eq_lem_15176
  · exact h_step_hyp_31564.subset fun v core_arithmetic_eq_lem_15176 => right_ne_zero_of_mul core_arithmetic_eq_lem_15176
theorem matrix_linear_eq_lem_6904 {k K : Type} [Field k] [Field K] [Algebra k K] (v : Place k K) (a : K)
    (h : a ∈ valDef_28 v) : zmodZmodDef v a = IsLocalRing.residue _ ⟨a, h⟩ := by
  simp only [zmodZmodDef, h, dite_true]

theorem matrix_linear_eq_lem_3024 {k K : Type} [Field k] [Field K] [Algebra k K] (v : Place k K) (a b : K)
    (ha : a ∈ valDef_28 v) (hb : b ∈ valDef_28 v) : zmodZmodDef v (a + b) = zmodZmodDef v a + zmodZmodDef v b := by
  rw [matrix_linear_eq_lem_6904 v _ (add_mem ha hb), matrix_linear_eq_lem_6904 v _ ha,
    matrix_linear_eq_lem_6904 v _ hb, ← map_add]
  rfl

theorem matrix_linear_eq_lem_13174 {k K : Type} [Field k] [Field K] [Algebra k K] (v : Place k K) (a b : K)
    (ha : a ∈ valDef_28 v) (hb : b ∈ valDef_28 v) : zmodZmodDef v (a * b) = zmodZmodDef v a * zmodZmodDef v b := by
  rw [matrix_linear_eq_lem_6904 v _ (mul_mem ha hb), matrix_linear_eq_lem_6904 v _ ha,
    matrix_linear_eq_lem_6904 v _ hb, ← map_mul]
  rfl

theorem matrix_linear_eq_of_mvpoly_poly_lem_106 {k K σ : Type} [Field k] [Field K] [Algebra k K] (v : Place k K)
    (x : σ → K) (hx : ∀ i, v.ArtinGaloisNs3068 (x i) 0) (h : MvPolynomial σ k) :
    zmodZmodDef v (aeval x h) = aeval (fun i => zmodZmodDef v (x i)) h := by
  have hm : ∀ p : MvPolynomial σ k, aeval x p ∈ valDef_28 v := fun p =>
    (Valuation.mem_valuationSubring_iff _ _).2 (v.artin_galois_iff_lem_30.1 (Place.ArtinGaloisNs3068.aeval hx p))
  induction h using MvPolynomial.induction_on with
  | C a =>
    have hc : algebraMap k K a ∈ valDef_28 v := by simpa using hm (C a)
    rw [aeval_C, aeval_C, matrix_linear_eq_lem_6904 v _ hc]
    rfl
  | add p q hp hq =>
    rw [map_add, map_add, ← hp, ← hq]
    exact matrix_linear_eq_lem_3024 v _ _ (hm p) (hm q)
  | mul_X p i hp =>
    have hxi : x i ∈ valDef_28 v := by simpa using hm (X i)
    rw [map_mul, map_mul, ← hp, aeval_X, aeval_X]
    exact matrix_linear_eq_lem_13174 v _ _ (hm p) hxi

theorem matrix_linear_iff_lem_1102 {k K : Type} [Field k] [Field K] [Algebra k K] (v : Place k K) (y : K)
    (hy : v.ArtinGaloisNs3068 y 0) : zmodZmodDef v y = 0 ↔ v.val y < 1 := by
  have hm : y ∈ valDef_28 v := (Valuation.mem_valuationSubring_iff _ _).2 (v.artin_galois_iff_lem_30.1 hy)
  rw [matrix_linear_eq_lem_6904 v y hm, IsLocalRing.residue_eq_zero_iff,
    ValuationSubring.valuation_lt_one_iff]
  have e := (Valuation.isEquiv_valuation_valuationSubring v.val) 1 y
  simp only [map_one] at e
  rw [← not_le, ← not_le, e]

theorem matrix_linear_eq_of_mvpoly_poly_lem_334 {κ L σ : Type} [Field κ] [Field L] [Algebra κ L] (w : Place κ L)
    (lam : σ → L) (h0 : ∀ s, w.ArtinGaloisNs3068 (lam s) 0) (hi : AlgebraicIndependent κ fun s => zmodZmodDef w (lam s))
    (P : MvPolynomial σ κ) (hP : P ≠ 0) : w.val (aeval lam P) = 1 := by
  have IsSumExistsPred28 : w.ArtinGaloisNs3068 (aeval lam P) 0 := Place.ArtinGaloisNs3068.aeval h0 P
  have h_step_hyp_26672 : zmodZmodDef w (aeval lam P) ≠ 0 := by
    rw [matrix_linear_eq_of_mvpoly_poly_lem_106 w lam h0 P]
    intro hz
    exact hP ((algebraicIndependent_iff.1 hi) P hz)
  rw [Ne, matrix_linear_iff_lem_1102 w _ IsSumExistsPred28, not_lt] at h_step_hyp_26672
  exact le_antisymm (w.artin_galois_iff_lem_30.1 IsSumExistsPred28) h_step_hyp_26672

theorem matrix_linear_ne_zero_lem_724 {κ L σ : Type} [Field κ] [Field L] [Algebra κ L] (w : Place κ L) (lam : σ → L)
    (h0 : ∀ s, w.ArtinGaloisNs3068 (lam s) 0) (hi : AlgebraicIndependent κ fun s => zmodZmodDef w (lam s)) :
    AlgebraicIndependent κ lam ∧ ∀ q ∈ adjoin κ (Set.range lam), q ≠ 0 → w.val q = 1 := by
  refine ⟨algebraicIndependent_iff.2 fun P hP => ?_, fun q hq polynomial_rings_eq_lem_1442 => ?_⟩
  · by_contra coeff_ne_zero_of_val_lem
    have := matrix_linear_eq_of_mvpoly_poly_lem_334 w lam h0 hi P coeff_ne_zero_of_val_lem
    rw [hP, map_zero] at this
    exact zero_ne_one this
  · obtain ⟨r, hr, s, hs, rfl⟩ := mem_adjoin_iff_div.1 hq
    rw [Algebra.adjoin_range_eq_range_aeval] at hr hs
    obtain ⟨P, rfl⟩ := hr
    obtain ⟨Q, rfl⟩ := hs
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hq polynomial_rings_eq_lem_1442 ⊢
    have hQ : (aeval lam) Q ≠ 0 := fun h => polynomial_rings_eq_lem_1442 (by rw [h, div_zero])
    have hP : (aeval lam) P ≠ 0 := fun h => polynomial_rings_eq_lem_1442 (by rw [h, zero_div])
    have hP' : P ≠ 0 := fun h => hP (by rw [h, map_zero])
    have hQ' : Q ≠ 0 := fun h => hQ (by rw [h, map_zero])
    rw [map_div₀, matrix_linear_eq_of_mvpoly_poly_lem_334 w lam h0 hi P hP', matrix_linear_eq_of_mvpoly_poly_lem_334 w lam h0 hi Q hQ',
      div_one]

theorem matrix_linear_eq_lem_3372 {k K : Type} [Field k] [Field K] [Algebra k K] (v : Place k K) (a b : K)
    (ha : a ∈ valDef_28 v) (hb : v.val b = 1) : zmodZmodDef v (a / b) = zmodZmodDef v a / zmodZmodDef v b := by
  have polynomial_rings_eq_lem_496 : b ≠ 0 := fun h => by rw [h, map_zero] at hb; exact zero_ne_one hb
  have artin_galois_exists_lem_376 : b ∈ valDef_28 v := (Valuation.mem_valuationSubring_iff _ _).2 hb.le
  have hab : a / b ∈ valDef_28 v := by
    rw [Valuation.mem_valuationSubring_iff, map_div₀, hb, div_one]
    exact (Valuation.mem_valuationSubring_iff _ _).1 ha
  have core_arithmetic_eq_lem_22782 : zmodZmodDef v b ≠ 0 := by
    rw [Ne, matrix_linear_iff_lem_1102 v b (v.artin_galois_iff_lem_30.2 hb.le), hb]
    exact lt_irrefl 1
  have e : zmodZmodDef v a = zmodZmodDef v (a / b) * zmodZmodDef v b := by
    rw [← matrix_linear_eq_lem_13174 v _ _ hab artin_galois_exists_lem_376, div_mul_cancel₀ a polynomial_rings_eq_lem_496]
  rw [e, mul_div_cancel_right₀ _ core_arithmetic_eq_lem_22782]

theorem finrank_eq_lem_84 {κ L σ : Type} [Field κ] [Field L] [Algebra κ L] (w : Place κ L) (lam : σ → L)
    (h0 : ∀ s, w.ArtinGaloisNs3068 (lam s) 0) (hi : AlgebraicIndependent κ fun s => zmodZmodDef w (lam s)) :
    ∃ w' : Place (adjoin κ (Set.range lam)) L, w'.val = w.val ∧
      Module.finrank (adjoin κ (Set.range lam)) (TensorRestricts w') =
        Module.finrank (adjoin κ (Set.range fun s => zmodZmodDef w (lam s))) (TensorRestricts w) := by
  obtain ⟨-, zmodDef_48⟩ := matrix_linear_ne_zero_lem_724 w lam h0 hi
  let w' : Place (adjoin κ (Set.range lam)) L := ⟨w.val, w.surj, fun c hc => zmodDef_48 c.1 c.2 (by
    intro h; exact hc (Subtype.ext h))⟩
  refine ⟨w', rfl, ?_⟩
  have hmem : ∀ q : adjoin κ (Set.range lam), (q : L) ∈ valDef_28 w := fun q => by
    by_cases h : (q : L) = 0
    · rw [h]; exact zero_mem _
    · exact (Valuation.mem_valuationSubring_iff _ _).2 (zmodDef_48 q.1 q.2 h).le
  let g : adjoin κ (Set.range lam) →+* TensorRestricts w := algebraMap (adjoin κ (Set.range lam)) (TensorRestricts w')
  have hφ : ∀ q : adjoin κ (Set.range lam), g q = zmodZmodDef w (q : L) := fun q => by
    rw [matrix_linear_eq_lem_6904 w _ (hmem q)]; rfl
  have mvpoly_poly_log_height_exists_lem_14 : ∀ P : MvPolynomial σ κ, zmodZmodDef w (aeval lam P) ∈ adjoin κ (Set.range fun s => zmodZmodDef w (lam s)) := by
    intro P
    rw [matrix_linear_eq_of_mvpoly_poly_lem_106 w lam h0 P]
    apply IntermediateField.algebra_adjoin_le_adjoin
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact (AlgHom.mem_range _).2 ⟨P, rfl⟩
  have h_step_hyp_23134 : ∀ q : adjoin κ (Set.range lam), zmodZmodDef w (q : L) ∈ adjoin κ (Set.range fun s => zmodZmodDef w (lam s)) := by
    intro q
    obtain ⟨r, hr, s, hs, hq⟩ := mem_adjoin_iff_div.1 q.2
    rw [Algebra.adjoin_range_eq_range_aeval] at hr hs
    obtain ⟨P, rfl⟩ := hr
    obtain ⟨Q, rfl⟩ := hs
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hq
    rw [hq]
    by_cases hQ : Q = 0
    · rw [hQ, map_zero, div_zero, matrix_linear_eq_lem_6904 w 0 (zero_mem _)]
      exact (map_zero (IsLocalRing.residue (valDef_28 w)) : _) ▸ zero_mem _
    · rw [matrix_linear_eq_lem_3372 w _ _ ((Valuation.mem_valuationSubring_iff _ _).2
        (w.artin_galois_iff_lem_30.1 (Place.ArtinGaloisNs3068.aeval h0 P))) (matrix_linear_eq_of_mvpoly_poly_lem_334 w lam h0 hi Q hQ)]
      exact div_mem (mvpoly_poly_log_height_exists_lem_14 P) (mvpoly_poly_log_height_exists_lem_14 Q)
  have hsurj : ∀ e ∈ adjoin κ (Set.range fun s => zmodZmodDef w (lam s)), ∃ q : adjoin κ (Set.range lam),
      zmodZmodDef w (q : L) = e := by
    intro e he
    have hle : Subfield.closure (Set.range (algebraMap κ (TensorRestricts w)) ∪ Set.range fun s => zmodZmodDef w (lam s)) ≤
        g.fieldRange := by
      rw [Subfield.closure_le]
      refine Set.union_subset ?_ ?_
      · rintro _ ⟨c, rfl⟩
        refine RingHom.mem_fieldRange.2 ⟨algebraMap κ _ c, ?_⟩
        rw [hφ, IntermediateField.coe_algebraMap_apply, matrix_linear_eq_lem_6904 w _ (artin_galois_mem_lem_718 w c)]
        rfl
      · rintro _ ⟨s, rfl⟩
        exact RingHom.mem_fieldRange.2 ⟨⟨lam s, subset_adjoin κ _ ⟨s, rfl⟩⟩, hφ _⟩
    have matrix_linear_eq_zero_lem_1192 : e ∈ (adjoin κ (Set.range fun s => zmodZmodDef w (lam s))).toSubfield := he
    rw [adjoin_toSubfield] at matrix_linear_eq_zero_lem_1192
    obtain ⟨q, hq⟩ := RingHom.mem_fieldRange.1 (hle matrix_linear_eq_zero_lem_1192)
    exact ⟨q, by rw [← hφ]; exact hq⟩
  let f : adjoin κ (Set.range lam) →+* adjoin κ (Set.range fun s => zmodZmodDef w (lam s)) :=
    g.codRestrict _ (fun q => by rw [hφ]; exact h_step_hyp_23134 q)
  have hf : Function.Bijective f := by
    refine ⟨fun a b hab => g.injective (congrArg Subtype.val hab), fun e => ?_⟩
    obtain ⟨q, hq⟩ := hsurj e e.2
    exact ⟨q, Subtype.ext (by rw [← hq, ← hφ]; rfl)⟩
  exact Algebra.finrank_eq_of_equiv_equiv (RingEquiv.ofBijective f hf) (RingEquiv.refl (TensorRestricts w))
    (RingHom.ext fun q => rfl)

theorem matrix_linear_prop_lem_884 {κ A R σ τ : Type} [Field κ] [Field A] [Field R] [Algebra κ A] [Algebra κ R]
    [Finite σ] (ψ : A →ₐ[κ] R) (μ : τ → R) (hμ : AlgebraicIndependent ψ.fieldRange μ) (lam : σ → R)
    (hfin : FiniteDimensional (adjoin κ (Set.range lam)) R)
    (hcard : Cardinal.mk σ ≤ Algebra.trdeg κ A + Cardinal.mk τ) : AlgebraicIndependent κ lam := by
  let f : A →ₐ[κ] ψ.fieldRange := ψ.codRestrict ψ.fieldRange.toSubalgebra (fun x => ψ.mem_fieldRange_self x)
  have hf : Function.Injective f := by
    intro a b h
    apply ψ.injective
    have := congrArg Subtype.val h
    exact this
  have h1 : Algebra.trdeg κ A ≤ Algebra.trdeg κ ψ.fieldRange := trdeg_le_of_injective f hf
  have h2 : Cardinal.mk τ ≤ Algebra.trdeg ψ.fieldRange R := hμ.cardinalMk_le_trdeg
  have h3 : Algebra.trdeg κ ψ.fieldRange + Algebra.trdeg ψ.fieldRange R ≤ Algebra.trdeg κ R :=
    trdeg_add_le
  have hle : Cardinal.mk σ ≤ Algebra.trdeg κ R :=
    hcard.trans ((add_le_add h1 h2).trans h3)
  have : Algebra.IsAlgebraic (adjoin κ (Set.range lam)) R := Algebra.IsAlgebraic.of_finite _ _
  have : Algebra.IsAlgebraic (Algebra.adjoin κ (Set.range lam)) R :=
    (IntermediateField.isAlgebraic_adjoin_iff_top).mp inferInstance
  exact (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite κ lam hle).1
theorem matrix_linear_mem_lem_888 {k K : Type} [Field k] [Field K] [Algebra k K] (v : Place k K) {a : K}
    (h : v.ArtinGaloisNs3068 a 0) : a ∈ valDef_28 v :=
  (Valuation.mem_valuationSubring_iff _ _).2 (v.artin_galois_iff_lem_30.1 h)

theorem matrix_linear_eq_lem_9272 {k K : Type} [Field k] [Field K] [Algebra k K] (v : Place k K) (a : K)
    (h : a ∈ valDef_28 v) : zmodZmodDef v a = IsLocalRing.residue _ ⟨a, h⟩ := by
  simp only [zmodZmodDef, h, dite_true]

theorem matrix_linear_eq_lem_3898 {k K : Type} [Field k] [Field K] [Algebra k K] (v : Place k K) (a b : K)
    (ha : v.ArtinGaloisNs3068 a 0) (hb : v.ArtinGaloisNs3068 b 0) : zmodZmodDef v (a + b) = zmodZmodDef v a + zmodZmodDef v b := by
  rw [matrix_linear_eq_lem_9272 v _ (add_mem (matrix_linear_mem_lem_888 v ha) (matrix_linear_mem_lem_888 v hb)),
    matrix_linear_eq_lem_9272 v _ (matrix_linear_mem_lem_888 v ha), matrix_linear_eq_lem_9272 v _ (matrix_linear_mem_lem_888 v hb),
    ← map_add]
  rfl

theorem matrix_linear_eq_lem_3036 {k K : Type} [Field k] [Field K] [Algebra k K] (v : Place k K) (a b : K)
    (ha : v.ArtinGaloisNs3068 a 0) (hb : v.ArtinGaloisNs3068 b 0) : zmodZmodDef v (a * b) = zmodZmodDef v a * zmodZmodDef v b := by
  rw [matrix_linear_eq_lem_9272 v _ (mul_mem (matrix_linear_mem_lem_888 v ha) (matrix_linear_mem_lem_888 v hb)),
    matrix_linear_eq_lem_9272 v _ (matrix_linear_mem_lem_888 v ha), matrix_linear_eq_lem_9272 v _ (matrix_linear_mem_lem_888 v hb),
    ← map_mul]
  rfl

theorem matrix_linear_eq_zero_lem_124 {k K : Type} [Field k] [Field K] [Algebra k K] (v : Place k K) :
    zmodZmodDef v 0 = 0 := by
  rw [matrix_linear_eq_lem_9272 v 0 (zero_mem _)]
  exact map_zero _

theorem sum_mem_lem_1992 {k K α : Type} [Field k] [Field K] [Algebra k K] (v : Place k K)
    (s : Finset α) (f : α → K) (hf : ∀ a ∈ s, v.ArtinGaloisNs3068 (f a) 0) : zmodZmodDef v (∑ a ∈ s, f a) = ∑ a ∈ s, zmodZmodDef v (f a) := by
  induction s using Finset.induction_on with
  | empty => simpa using matrix_linear_eq_zero_lem_124 v
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      matrix_linear_eq_lem_3898 v _ _ (hf a (by simp)) (Place.ArtinGaloisNs3068.core_arithmetic_prop_lem_8 fun b hb => hf b (by simp [hb])),
      ih fun b hb => hf b (by simp [hb])]

theorem matrix_linear_ne_zero_lem_774 {k K : Type} [Field k] [Field K] [Algebra k K] (v : Place k K) (y : K)
    (hy : y ≠ 0) (ho : v.nat_deg_exists_lem y = 0) : zmodZmodDef v y ≠ 0 := by
  have hy0 : v.ArtinGaloisNs3068 y 0 := (v.artin_galois_iff_lem_16 hy).2 ho.ge
  rw [matrix_linear_eq_lem_9272 v y (matrix_linear_mem_lem_888 v hy0), Ne, IsLocalRing.residue_eq_zero_iff,
    ValuationSubring.valuation_lt_one_iff]
  have e := (Valuation.isEquiv_valuation_valuationSubring v.val) 1 y
  simp only [map_one] at e
  rw [← not_le, not_not, ← e, v.matrix_linear_eq_lem_226 hy, ho]
  simp

theorem CoreArithmeticOneNs.matrix_linear_dvd_of_ideal_prime_lem {π : σ → Fin l.length} (hl : ∀ c ∈ l, MatrixLinearNs384 c) (hx : IsMatrixIffPred l π x) (h : CoreArithmeticOneNs j.toRingHom π x lam)
    (v : Place κ Φ) (core_arithmetic_eq_lem_15176 : wt l v ≠ 0) : AlgebraicIndependent κ lam ∧ ∃ w : Place (adjoin κ (Set.range lam)) L,
      (∀ a, w.nat_deg_exists_lem (j a) = v.nat_deg_exists_lem a) ∧ Module.finrank (adjoin κ (Set.range lam)) (TensorRestricts w) = wt l v := by
  classical
  have hT : ∀ i : Fin l.length, MatrixLinearNs384 (l.get i) := fun i => hl _ (List.get_mem l i)
  have hmem : ∀ s, x s ∈ l.get (π s) := by
    intro s
    have : x s ∈ x '' {t | π t = π s} := ⟨s, rfl, rfl⟩
    rw [hx (π s)] at this
    exact_mod_cast this
  have polynomial_rings_eq_lem_496 : ∀ i, ∃ s, π s = i ∧ x s ≠ 0 ∧ v.nat_deg_exists_lem (x s) = -artin_galois_exists_lem_16 v (l.get i) := by
    intro i
    obtain ⟨y, hy, hy0, hyo⟩ := matrix_linear_exists_lem_1142 v (hT i)
    have hy' : y ∈ x '' {s | π s = i} := by rw [hx i]; exact_mod_cast hy
    obtain ⟨s, hs, rfl⟩ := hy'
    exact ⟨s, hs, hy0, hyo⟩
  choose b h_ne_zero_hyp_788 hbx hbo using polynomial_rings_eq_lem_496
  obtain ⟨p, h_step_hyp_13888⟩ : ∃ p : σ → ℤ, p = fun s => artin_galois_exists_lem_16 v (l.get (π s)) := ⟨_, rfl⟩
  have hp : ∀ s, p s = artin_galois_exists_lem_16 v (l.get (π s)) := fun s => by rw [h_step_hyp_13888]
  have IsSumExistsPred28 : ∀ s, v.ArtinGaloisNs3068 (x s) (-p s) := fun s => by rw [hp]; exact submodule_abs_le_lem_40 v (Submodule.subset_span (hmem s))
  have hu : ∀ m : ℤ, v.ArtinGaloisNs3068 (v.deriv_norm_eventually_lem ^ m) m := fun m => by
    rw [v.artin_galois_iff_lem_16 (zpow_ne_zero _ v.artin_galois_ne_zero_lem_320), Place.artin_galois_eq_zero_lem_668, Place.artin_galois_eq_zero_lem_734, mul_one]
  have h_step_hyp_61424 : ∀ s, v.ArtinGaloisNs3068 (x s * v.deriv_norm_eventually_lem ^ p s) 0 := fun s => by
    simpa using (IsSumExistsPred28 s).mul (hu (p s))
  have h_le_hyp_11880 : ∀ i, v.nat_deg_exists_lem (x (b i) * v.deriv_norm_eventually_lem ^ p (b i)) = 0 ∧ x (b i) * v.deriv_norm_eventually_lem ^ p (b i) ≠ 0 := by
    intro i
    have coeff_ne_zero_of_val_lem : v.deriv_norm_eventually_lem ^ p (b i) ≠ 0 := zpow_ne_zero _ v.artin_galois_ne_zero_lem_320
    refine ⟨?_, mul_ne_zero (hbx i) coeff_ne_zero_of_val_lem⟩
    rw [v.artin_galois_ne_zero_lem_4 (hbx i) coeff_ne_zero_of_val_lem, Place.artin_galois_eq_zero_lem_668, Place.artin_galois_eq_zero_lem_734, hbo i, hp, h_ne_zero_hyp_788 i]
    ring
  have h_sum_mem_hyp_86 := h.rel
  obtain ⟨hrel, hind, hgen⟩ := (sum_iff_lem_16 (j := j.toRingHom) b fun i => ⟨h_ne_zero_hyp_788 i, hbx i⟩).1 h
  have h_step_hyp_46490 : Subfield.closure (Set.range j ∪ Set.range fun s : {s // s ∉ Set.range b} => lam s) = ⊤ := hgen
  have h_inj_hyp_40 : AlgebraicIndependent j.fieldRange fun s : {s // s ∉ Set.range b} => lam s := by
    exact hind
  obtain ⟨w₀, ψ, G⟩ := matrix_linear_exists_lem_764 h_step_hyp_46490 h_inj_hyp_40 v
  have IsMvpolyPolySubmoduleIffPred6 := PolynomialRingsNs106.spec h_step_hyp_46490 G
  have h_ideal_hyp_142 : ∀ a, w₀.nat_deg_exists_lem (j a) = v.nat_deg_exists_lem a := fun a => by simpa using G.1.2 a
  have h_step_hyp_26470 : ∀ a n, w₀.ArtinGaloisNs3068 (j a) n ↔ v.ArtinGaloisNs3068 a n := fun a n => by
    rw [w₀.artin_galois_iff_lem_442, v.artin_galois_iff_lem_442, h_ideal_hyp_142, map_eq_zero]
  obtain ⟨Y, h_step_hyp_54166⟩ : ∃ Y : σ → L, Y = fun s => j (x s * v.deriv_norm_eventually_lem ^ p s) := ⟨_, rfl⟩
  have h_diff_on_diff_hyp_14 : ∀ s, Y s = j (x s * v.deriv_norm_eventually_lem ^ p s) := fun s => by rw [h_step_hyp_54166]
  have hY : ∀ s, w₀.ArtinGaloisNs3068 (Y s) 0 := fun s => by rw [h_diff_on_diff_hyp_14]; exact (h_step_hyp_26470 _ _).2 (h_step_hyp_61424 s)
  have h_finrank_hyp_56 : ∀ i, ∑ s with π s = i, lam s * j (x s) = 0 := fun i => by
    convert hrel i using 3
  have h_sum_hyp_324 : ∀ i, ∑ t with π t = i, lam t * Y t = 0 := by
    intro i
    have e : ∀ t ∈ Finset.univ.filter (fun t => π t = i),
        lam t * Y t = (lam t * j (x t)) * j (v.deriv_norm_eventually_lem ^ artin_galois_exists_lem_16 v (l.get i)) := by
      intro t ht
      rw [Finset.mem_filter] at ht
      rw [h_diff_on_diff_hyp_14, hp, ht.2, map_mul]
      ring
    rw [Finset.sum_congr rfl e, ← Finset.sum_mul, h_finrank_hyp_56 i, zero_mul]
  have hnb : ∀ i t, π t = i → t ≠ b i → t ∉ Set.range b := by
    rintro i t hti val_prod_le_lem_4 ⟨i', rfl⟩
    exact val_prod_le_lem_4 (by rw [← hti, h_ne_zero_hyp_788 i'])
  have h_le_hyp_11608 : ∀ s, w₀.ArtinGaloisNs3068 (lam s) 0 := by
    intro s
    by_cases hs : s ∈ Set.range b
    swap
    · exact G.2.2.1 ⟨s, hs⟩
    obtain ⟨i, rfl⟩ := hs
    have hsplit := h_sum_hyp_324 i
    rw [← Finset.add_sum_erase (Finset.univ.filter fun t => π t = i) (fun t => lam t * Y t)
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, h_ne_zero_hyp_788 i⟩)] at hsplit
    have h_prod_mem_hyp_4 : w₀.ArtinGaloisNs3068 (∑ t ∈ (Finset.univ.filter fun t => π t = i).erase (b i), lam t * Y t) 0 := by
      refine Place.ArtinGaloisNs3068.core_arithmetic_prop_lem_8 fun t ht => ?_
      obtain ⟨val_prod_le_lem_4, ht'⟩ := Finset.mem_erase.1 ht
      have hti := (Finset.mem_filter.1 ht').2
      simpa using (G.2.2.1 ⟨t, hnb i t hti val_prod_le_lem_4⟩).mul (hY t)
    have mvpoly_poly_tot_deg_le_lem_206 : w₀.ArtinGaloisNs3068 (Y (b i) * lam (b i)) (0 + 0) := by
      rw [mul_comm, eq_neg_of_add_eq_zero_left hsplit]
      simpa using h_prod_mem_hyp_4.mvpoly_poly_eq_lem_14
    refine mvpoly_poly_tot_deg_le_lem_206.polynomial_rings_eq_lem_18 ?_
    have h_step_hyp_36436 : Y (b i) ≠ 0 := by rw [h_diff_on_diff_hyp_14]; exact (map_ne_zero j).2 (h_le_hyp_11880 i).2
    rw [w₀.artin_galois_iff_lem_16 h_step_hyp_36436, h_diff_on_diff_hyp_14, h_ideal_hyp_142, (h_le_hyp_11880 i).1]
    norm_num
  have hlen : (l.map (artinGaloisDef_974 v)).length = l.length := List.length_map _
  obtain ⟨π', hπ'⟩ : ∃ π' : σ → Fin (l.map (artinGaloisDef_974 v)).length, π' = fun s => Fin.cast hlen.symm (π s) := ⟨_, rfl⟩
  obtain ⟨b', hb'⟩ : ∃ b' : Fin (l.map (artinGaloisDef_974 v)).length → σ, b' = fun i => b (Fin.cast hlen i) := ⟨_, rfl⟩
  have h_step_hyp_5466 : ∀ s i, π' s = i ↔ π s = Fin.cast hlen i := by
    intro s i
    rw [hπ', Fin.ext_iff, Fin.ext_iff]
    simp
  have hrange : Set.range b' = Set.range b := by
    ext y
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨_, by rw [hb']⟩
    · rintro ⟨i, rfl⟩
      exact ⟨Fin.cast hlen.symm i, by rw [hb']; simp⟩
  have hres : ∀ s, ψ (zmodZmodDef v (x s * v.deriv_norm_eventually_lem ^ p s)) = zmodZmodDef w₀ (Y s) := fun s => by rw [h_diff_on_diff_hyp_14]; exact G.2.1 _
  have h_sum_hyp_372 : ∀ i, ∑ t with π' t = i, zmodZmodDef w₀ (lam t) * ψ (zmodZmodDef v (x t * v.deriv_norm_eventually_lem ^ p t)) = 0 := by
    intro i
    have hf : (Finset.univ.filter fun t => π' t = i) = Finset.univ.filter fun t => π t = Fin.cast hlen i := by
      ext t
      simp [h_step_hyp_5466]
    rw [hf]
    have e : ∀ t ∈ Finset.univ.filter (fun t => π t = Fin.cast hlen i),
        zmodZmodDef w₀ (lam t) * ψ (zmodZmodDef v (x t * v.deriv_norm_eventually_lem ^ p t)) = zmodZmodDef w₀ (lam t * Y t) := by
      intro t _
      rw [hres, matrix_linear_eq_lem_3036 w₀ _ _ (h_le_hyp_11608 t) (hY t)]
    rw [Finset.sum_congr rfl e, ← sum_mem_lem_1992 w₀ _ _ fun t _ => (h_le_hyp_11608 t).mul (hY t) |>.mono (by norm_num),
      h_sum_hyp_324 (Fin.cast hlen i), matrix_linear_eq_zero_lem_124]
  have h_ne_zero_hyp_1932 : ∀ i, π' (b' i) = i ∧ zmodZmodDef v (x (b' i) * v.deriv_norm_eventually_lem ^ p (b' i)) ≠ 0 := by
    intro i
    refine ⟨?_, ?_⟩
    · rw [h_step_hyp_5466, hb']
      exact h_ne_zero_hyp_788 _
    · rw [hb']
      exact matrix_linear_ne_zero_lem_774 v _ (h_le_hyp_11880 _).2 (h_le_hyp_11880 _).1
  have h_step_hyp_55496 : CoreArithmeticOneNs ψ.toRingHom π' (fun s => zmodZmodDef v (x s * v.deriv_norm_eventually_lem ^ p s)) (fun s => zmodZmodDef w₀ (lam s)) := by
    refine (sum_iff_lem_16 b' h_ne_zero_hyp_1932).2 ⟨fun i => ?_, ?_, ?_⟩
    · convert h_sum_hyp_372 i using 3
    · rw [hrange]
      exact G.2.2.2
    · rw [hrange]
      exact IsMvpolyPolySubmoduleIffPred6.2.1
  have h_step_hyp_39078 : IsMatrixIffPred (l.map (artinGaloisDef_974 v)) π' (fun s => zmodZmodDef v (x s * v.deriv_norm_eventually_lem ^ p s)) := by
    intro i
    have e1 : (l.map (artinGaloisDef_974 v)).get i = artinGaloisDef_974 v (l.get (Fin.cast hlen i)) := by
      simp [List.get_eq_getElem]
    rw [e1, artinGaloisDef_974, Finset.coe_image, ← hx (Fin.cast hlen i), Set.image_image]
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨s, hs, rfl⟩
      have hs' := (h_step_hyp_5466 s i).1 hs
      exact ⟨s, hs', by rw [hp, hs']⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨s, (h_step_hyp_5466 s i).2 hs, by rw [hp, hs]⟩
  have hl' : ∀ c ∈ l.map (artinGaloisDef_974 v), MatrixLinearNs384 c := by
    intro c hc
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hc
    exact matrix_linear_eq_lem_370 v (hl a ha)
  have ht : Algebra.trdeg κ (TensorRestricts v) = ((l.map (artinGaloisDef_974 v)).length : Cardinal) := by
    have hv' := core_arithmetic_eq_lem_15176
    unfold wt IsFinrankAbsExistsPred at hv'
    split_ifs at hv' with hc
    · exact hc.1
    · exact absurd rfl hv'
  have hwt : wt l v = Module.finrank (adjoin κ (Set.range fun s => zmodZmodDef w₀ (lam s))) (TensorRestricts w₀) :=
    finrank_eq_lem_30 (j := ψ) hl' ht h_step_hyp_39078 h_step_hyp_55496
  have hfin : FiniteDimensional (adjoin κ (Set.range fun s => zmodZmodDef w₀ (lam s))) (TensorRestricts w₀) :=
    Module.finite_of_finrank_pos (by rw [← hwt]; exact Nat.pos_of_ne_zero core_arithmetic_eq_lem_15176)
  have hcard : Cardinal.mk σ ≤ Algebra.trdeg κ (TensorRestricts v) + Cardinal.mk {s // s ∉ Set.range b} := by
    rw [ht, ← Cardinal.mk_sum_compl (Set.range b)]
    refine add_le_add ?_ le_rfl
    refine Cardinal.mk_range_le.trans ?_
    simp [hlen]
  have h_eq_hyp_668 := matrix_linear_prop_lem_884 ψ (fun s : {s // s ∉ Set.range b} => zmodZmodDef w₀ (lam s)) G.2.2.2
    (fun s => zmodZmodDef w₀ (lam s)) hfin hcard
  obtain ⟨w, h_step_hyp_35812, h_step_hyp_53754⟩ := finrank_eq_lem_84 w₀ lam h_le_hyp_11608 h_eq_hyp_668
  refine ⟨(matrix_linear_ne_zero_lem_724 w₀ lam h_le_hyp_11608 h_eq_hyp_668).1, w, fun a => ?_, ?_⟩
  · have := h_ideal_hyp_142 a
    simp only [Place.nat_deg_exists_lem] at this ⊢
    rw [h_step_hyp_35812]
    exact this
  · rw [h_step_hyp_53754, hwt]
def matrixLinearDef_1082 {E : IntermediateField κ L} (w : Place E L) : Place κ L :=
  ⟨w.val, w.surj, fun c hc => by
    have h1 : algebraMap κ E c ≠ 0 := by simpa using hc
    simpa using w.const (algebraMap κ E c) h1⟩

theorem matrix_linear_iff_lem_958 {E M : Type} [Field E] [Field M] [Algebra E M] (v : Place E M) (a : M) :
    a ∈ valDef_28 v ↔ v.ArtinGaloisNs3068 a 0 := by
  rw [v.artin_galois_iff_lem_30]; exact Iff.rfl

theorem matrix_linear_eq_lem_8900 {E M : Type} [Field E] [Field M] [Algebra E M] (v : Place E M) {a : M}
    (h : v.ArtinGaloisNs3068 a 0) : zmodZmodDef v a = IsLocalRing.residue (valDef_28 v) ⟨a, (matrix_linear_iff_lem_958 v a).2 h⟩ := by
  simp [zmodZmodDef, (matrix_linear_iff_lem_958 v a).2 h]

theorem matrix_linear_eq_lem_2446 {E M : Type} [Field E] [Field M] [Algebra E M] (v : Place E M) {a b : M}
    (ha : v.ArtinGaloisNs3068 a 0) (hb : v.ArtinGaloisNs3068 b 0) : zmodZmodDef v (a + b) = zmodZmodDef v a + zmodZmodDef v b := by
  rw [matrix_linear_eq_lem_8900 v ha, matrix_linear_eq_lem_8900 v hb, matrix_linear_eq_lem_8900 v (ha.add hb), ← map_add]
  rfl

theorem matrix_linear_eq_lem_8492 {E M : Type} [Field E] [Field M] [Algebra E M] (v : Place E M) {a b : M}
    (ha : v.ArtinGaloisNs3068 a 0) (hb : v.ArtinGaloisNs3068 b 0) : zmodZmodDef v (a * b) = zmodZmodDef v a * zmodZmodDef v b := by
  have hab : v.ArtinGaloisNs3068 (a * b) 0 := by simpa using ha.mul hb
  rw [matrix_linear_eq_lem_8900 v ha, matrix_linear_eq_lem_8900 v hb, matrix_linear_eq_lem_8900 v hab, ← map_mul]
  rfl

theorem matrix_linear_eq_zero_lem_1090 {E M : Type} [Field E] [Field M] [Algebra E M] (v : Place E M) :
    zmodZmodDef v (0 : M) = 0 := by
  rw [matrix_linear_eq_lem_8900 v (v.matrix_linear_eq_lem_12404 0)]; exact map_zero _

theorem matrix_linear_eq_lem_3876 {E M : Type} [Field E] [Field M] [Algebra E M] (v : Place E M) :
    zmodZmodDef v (1 : M) = 1 := by
  rw [matrix_linear_eq_lem_8900 v v.matrix_linear_eq_lem_7612]; exact map_one _

theorem sum_mem_lem_1896 {E M τ : Type} [Field E] [Field M] [Algebra E M] (v : Place E M) (s : Finset τ)
    (f : τ → M) (hf : ∀ i ∈ s, v.ArtinGaloisNs3068 (f i) 0) : zmodZmodDef v (∑ i ∈ s, f i) = ∑ i ∈ s, zmodZmodDef v (f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using matrix_linear_eq_zero_lem_1090 v
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, matrix_linear_eq_lem_2446 v (hf i (by simp))
      (Place.ArtinGaloisNs3068.core_arithmetic_prop_lem_8 fun k hk => hf k (by simp [hk])), ih fun k hk => hf k (by simp [hk])]

theorem matrix_linear_eq_lem_4846 {E M : Type} [Field E] [Field M] [Algebra E M] (v : Place E M) (c : E) :
    zmodZmodDef v (algebraMap E M c) = algebraMap E (TensorRestricts v) c := by
  rw [matrix_linear_eq_lem_8900 v (v.artin_galois_eq_lem_1500 c)]; rfl

theorem matrix_linear_iff_lem_284 {E M : Type} [Field E] [Field M] [Algebra E M] (v : Place E M) {a : M}
    (ha : v.ArtinGaloisNs3068 a 0) : zmodZmodDef v a = 0 ↔ v.ArtinGaloisNs3068 a 1 := by
  rw [matrix_linear_eq_lem_8900 v ha, IsLocalRing.residue_eq_zero_iff, v.artin_galois_iff_lem_208, IsLocalRing.mem_maximalIdeal,
    mem_nonunits_iff]
  constructor
  · intro hu
    by_contra hlt
    have h1 : v.val a = 1 := le_antisymm ((v.artin_galois_iff_lem_30).1 ha) (not_lt.1 hlt)
    have ha0 : a ≠ 0 := fun e => by simp [e] at h1
    apply hu
    refine ⟨⟨⟨a, (matrix_linear_iff_lem_958 v a).2 ha⟩, ⟨a⁻¹, ?_⟩, ?_, ?_⟩, rfl⟩
    · change v.val a⁻¹ ≤ 1
      rw [map_inv₀, h1, inv_one]
    · exact Subtype.ext (mul_inv_cancel₀ ha0)
    · exact Subtype.ext (inv_mul_cancel₀ ha0)
  · intro hlt hu
    obtain ⟨u, hu'⟩ := hu
    have h2 : ((u⁻¹ : (valDef_28 v)ˣ) : valDef_28 v).1 * a = 1 := by
      have e1 : a = ((u : valDef_28 v)).1 := by rw [hu']
      rw [e1]; exact congrArg Subtype.val u.inv_mul
    have h3 : v.val (((u⁻¹ : (valDef_28 v)ˣ) : valDef_28 v).1) ≤ 1 := (((u⁻¹ : (valDef_28 v)ˣ) : valDef_28 v)).2
    have h4 := congrArg v.val h2
    rw [map_mul, map_one] at h4
    have : v.val (((u⁻¹ : (valDef_28 v)ˣ) : valDef_28 v).1) * v.val a < 1 := by
      calc _ ≤ v.val a := mul_le_of_le_one_left' h3
        _ < 1 := hlt
    exact absurd h4 (ne_of_lt this)

theorem matrix_linear_prop_lem_1666 {E : IntermediateField κ L} (w : Place E L) {k : L} (hk : k ∈ E) :
    (matrixLinearDef_1082 w).ArtinGaloisNs3068 k 0 := by
  by_cases h0 : k = 0
  · simp [h0]
  rw [Place.artin_galois_iff_lem_30]
  exact le_of_eq (w.const ⟨k, hk⟩ fun e => h0 (congrArg Subtype.val e))

theorem matrix_linear_eq_lem_13396 {E : IntermediateField κ L} (w : Place E L) {k : L} (hk : k ∈ E) (h0 : k ≠ 0) :
    (matrixLinearDef_1082 w).val k = 1 :=
  w.const ⟨k, hk⟩ fun e => h0 (congrArg Subtype.val e)

def matrixLinearDef_732 {E : IntermediateField κ L} (w : Place E L) : E →ₐ[κ] TensorRestricts (matrixLinearDef_1082 w) where
  toFun k := zmodZmodDef (matrixLinearDef_1082 w) k
  map_one' := matrix_linear_eq_lem_3876 _
  map_mul' a b := matrix_linear_eq_lem_8492 _ (matrix_linear_prop_lem_1666 w a.2) (matrix_linear_prop_lem_1666 w b.2)
  map_zero' := matrix_linear_eq_zero_lem_1090 _
  map_add' a b := matrix_linear_eq_lem_2446 _ (matrix_linear_prop_lem_1666 w a.2) (matrix_linear_prop_lem_1666 w b.2)
  commutes' c := matrix_linear_eq_lem_4846 _ c

theorem matrix_linear_eq_lem_11286 {E : IntermediateField κ L} (w : Place E L) (k : E) :
    matrixLinearDef_732 w k = zmodZmodDef (matrixLinearDef_1082 w) k := rfl

theorem matrix_linear_eq_lem_3334 (lam : σ → L) (w : Place (adjoin κ (Set.range lam)) L)
    (hi : AlgebraicIndependent κ lam) : AlgebraicIndependent κ fun s => zmodZmodDef (matrixLinearDef_1082 w) (lam s) := by
  have h1 : AlgebraicIndependent κ
      (fun s => (⟨lam s, subset_adjoin _ _ ⟨s, rfl⟩⟩ : adjoin κ (Set.range lam))) := by
    apply AlgebraicIndependent.of_comp (adjoin κ (Set.range lam)).val
    exact hi
  have h2 := h1.map' (f := matrixLinearDef_732 w) (RingHom.injective _)
  have e : (⇑(matrixLinearDef_732 w) ∘ fun s => (⟨lam s, subset_adjoin _ _ ⟨s, rfl⟩⟩ : adjoin κ (Set.range lam))) =
      fun s => zmodZmodDef (matrixLinearDef_1082 w) (lam s) := by
    funext s
    exact matrix_linear_eq_lem_11286 w _
  rw [e] at h2
  exact h2

theorem matrix_linear_mem_lem_2356 (lam : σ → L) (w : Place (adjoin κ (Set.range lam)) L) {k : L}
    (hk : k ∈ adjoin κ (Set.range lam)) :
    zmodZmodDef (matrixLinearDef_1082 w) k ∈ adjoin κ (Set.range fun s => zmodZmodDef (matrixLinearDef_1082 w) (lam s)) := by
  induction hk using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨s, rfl⟩ := hx
    exact subset_adjoin _ _ ⟨s, rfl⟩
  | algebraMap c =>
    rw [matrix_linear_eq_lem_4846]
    exact IntermediateField.algebraMap_mem _ _
  | add x y hx hy ihx ihy =>
    rw [matrix_linear_eq_lem_2446 _ (matrix_linear_prop_lem_1666 w hx) (matrix_linear_prop_lem_1666 w hy)]
    exact add_mem ihx ihy
  | inv x hx ih =>
    by_cases h0 : x = 0
    · rw [h0, inv_zero, matrix_linear_eq_zero_lem_1090]
      exact zero_mem _
    have hxi : x⁻¹ ∈ adjoin κ (Set.range lam) := inv_mem hx
    have e1 := matrix_linear_eq_lem_8492 (matrixLinearDef_1082 w) (matrix_linear_prop_lem_1666 w hx)
      (matrix_linear_prop_lem_1666 w hxi)
    rw [mul_inv_cancel₀ h0, matrix_linear_eq_lem_3876] at e1
    rw [eq_inv_of_mul_eq_one_right e1.symm]
    exact inv_mem ih
  | mul x y hx hy ihx ihy =>
    rw [matrix_linear_eq_lem_8492 _ (matrix_linear_prop_lem_1666 w hx) (matrix_linear_prop_lem_1666 w hy)]
    exact mul_mem ihx ihy

theorem matrix_linear_eq_lem_5758 (lam : σ → L) (w : Place (adjoin κ (Set.range lam)) L)
    (hfin : Module.Finite (adjoin κ (Set.range lam)) (TensorRestricts w)) :
    FiniteDimensional (adjoin κ (Set.range fun s => zmodZmodDef (matrixLinearDef_1082 w) (lam s)))
      (TensorRestricts (matrixLinearDef_1082 w)) := by
  set S := adjoin κ (Set.range fun s => zmodZmodDef (matrixLinearDef_1082 w) (lam s))
  have hmem : ∀ k : adjoin κ (Set.range lam),
      (algebraMap (adjoin κ (Set.range lam)) (TensorRestricts w) k : TensorRestricts (matrixLinearDef_1082 w)) ∈ S := by
    intro k
    have e1 : (algebraMap (adjoin κ (Set.range lam)) (TensorRestricts w) k : TensorRestricts (matrixLinearDef_1082 w)) =
        zmodZmodDef (matrixLinearDef_1082 w) (k : L) := (matrix_linear_eq_lem_4846 w k).symm
    rw [e1]
    exact matrix_linear_mem_lem_2356 lam w k.2
  obtain ⟨s, hs⟩ := hfin.fg_top
  refine ⟨⟨s, ?_⟩⟩
  rw [eq_top_iff]
  rintro m -
  have hm : m ∈ Submodule.span (adjoin κ (Set.range lam)) (s : Set (TensorRestricts w)) := by rw [hs]; trivial
  induction hm using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul k x _ hx =>
    convert Submodule.smul_mem _ (⟨_, hmem k⟩ : S) hx using 1
    exact Algebra.smul_def (A := TensorRestricts w) k x

theorem matrix_linear_eq_lem_1088 {F M τ : Type} [Field F] [Field M] [Algebra F M] (μ : τ → M) :
    Algebra.IsAlgebraic (Algebra.adjoin F (Set.range fun i => (⟨μ i, subset_adjoin F _ ⟨i, rfl⟩⟩ :
      IntermediateField.adjoin F (Set.range μ)))) (IntermediateField.adjoin F (Set.range μ)) := by
  set E := IntermediateField.adjoin F (Set.range μ)
  set μ' : τ → E := fun i => ⟨μ i, subset_adjoin F _ ⟨i, rfl⟩⟩
  have htop : IntermediateField.adjoin F (Set.range μ') = ⊤ := by
    rw [eq_top_iff]
    intro e _
    have h1 : (e : M) ∈ (IntermediateField.adjoin F (Set.range μ')).map E.val := by
      rw [IntermediateField.adjoin_map, ← Set.range_comp]
      exact e.2
    obtain ⟨e', matrix_linear_eq_zero_lem_1192, hee⟩ := h1
    have : e' = e := Subtype.ext hee
    rw [← this]; exact matrix_linear_eq_zero_lem_1192
  rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
  refine ⟨fun e => ?_⟩
  have he : e ∈ IntermediateField.adjoin F (Set.range μ') := by rw [htop]; trivial
  exact (isAlgebraic_algebraMap (⟨e, he⟩ : IntermediateField.adjoin F (Set.range μ')))

theorem matrix_linear_eq_lem_12802 {M τ ρ : Type} [Field M] [Algebra κ M] [Finite τ] [Finite ρ]
    (F : IntermediateField κ M) (μ : τ → M) (lm : ρ → M) (hlm : AlgebraicIndependent κ lm)
    (hmem : ∀ s, lm s ∈ IntermediateField.adjoin F (Set.range μ))
    (hcard : Algebra.trdeg κ F + Cardinal.mk τ ≤ Cardinal.mk ρ) :
    AlgebraicIndependent F μ ∧ Algebra.trdeg κ F + Cardinal.mk τ = Cardinal.mk ρ := by
  set E := IntermediateField.adjoin F (Set.range μ)
  set μ' : τ → E := fun i => ⟨μ i, subset_adjoin F _ ⟨i, rfl⟩⟩
  have := matrix_linear_eq_lem_1088 (F := F) μ
  have : FaithfulSMul F E := (faithfulSMul_iff_algebraMap_injective F E).2 (algebraMap F E).injective
  have h1 : Algebra.trdeg F E ≤ Cardinal.mk τ :=
    (Algebra.IsAlgebraic.trdeg_le_cardinalMk F (Set.range μ')).trans Cardinal.mk_range_le
  set h_step_hyp_27040 : ρ → E := fun s => ⟨lm s, hmem s⟩
  have h_step_hyp_5274 : AlgebraicIndependent κ h_step_hyp_27040 := by
    have : lm = (E.val.restrictScalars κ) ∘ h_step_hyp_27040 := rfl
    rw [this] at hlm
    exact hlm.of_comp
  have h2 : Cardinal.mk ρ ≤ Algebra.trdeg κ E := h_step_hyp_5274.cardinalMk_le_trdeg
  have h3 : Algebra.trdeg κ F + Algebra.trdeg F E = Algebra.trdeg κ E := by
    have : FaithfulSMul κ F := (faithfulSMul_iff_algebraMap_injective κ F).2 (algebraMap κ F).injective
    have : FaithfulSMul F E := (faithfulSMul_iff_algebraMap_injective F E).2 (algebraMap F E).injective
    exact trdeg_add_eq κ F (A := E)
  obtain ⟨r, hr⟩ := Cardinal.lt_aleph0.1 (Cardinal.mk_lt_aleph0 (α := ρ))
  obtain ⟨t, ht⟩ := Cardinal.lt_aleph0.1 (Cardinal.mk_lt_aleph0 (α := τ))
  have hF : Algebra.trdeg κ F < Cardinal.aleph0 :=
    lt_of_le_of_lt (le_self_add.trans hcard) (Cardinal.mk_lt_aleph0)
  have hE : Algebra.trdeg F E < Cardinal.aleph0 := lt_of_le_of_lt h1 Cardinal.mk_lt_aleph0
  obtain ⟨f, hf⟩ := Cardinal.lt_aleph0.1 hF
  obtain ⟨e, he⟩ := Cardinal.lt_aleph0.1 hE
  rw [hr, ht, hf] at hcard
  rw [he, ht] at h1
  rw [hr, ← h3, hf, he] at h2
  norm_cast at hcard h1 h2
  have het : e = t := by omega
  refine ⟨?_, by rw [hr, ht, hf]; norm_cast; omega⟩
  have hle : Cardinal.mk τ ≤ Algebra.trdeg F E := by rw [ht, he, het]
  have hB := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite F μ' hle
  have : FaithfulSMul F E := (faithfulSMul_iff_algebraMap_injective F E).2 (algebraMap F E).injective
  exact hB.1.map' (f := E.val) Subtype.val_injective

theorem matrix_linear_eq_lem_12308 {A M τ : Type} [Field A] [Field M] [Finite τ] (f : A →+* M) (μ : τ → M)
    (hμ : AlgebraicIndependent f.fieldRange μ) (hgen : Subfield.closure (Set.range f ∪ Set.range μ) = ⊤) :
    Algebra.trdeg f.fieldRange M = Cardinal.mk τ := by
  set F := f.fieldRange
  have htop : IntermediateField.adjoin F (Set.range μ) = ⊤ := by
    rw [eq_top_iff]
    intro e _
    have h : Subfield.closure (Set.range f ∪ Set.range μ) ≤ (IntermediateField.adjoin F (Set.range μ)).toSubfield := by
      rw [Subfield.closure_le]
      rintro y (⟨a, rfl⟩ | ⟨i, rfl⟩)
      · exact (IntermediateField.adjoin F (Set.range μ)).algebraMap_mem ⟨f a, ⟨a, rfl⟩⟩
      · exact IntermediateField.subset_adjoin F _ ⟨i, rfl⟩
    exact h (by rw [hgen]; trivial)
  have halg : Algebra.IsAlgebraic (Algebra.adjoin F (Set.range μ)) M := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
    refine ⟨fun e => ?_⟩
    have he : e ∈ IntermediateField.adjoin F (Set.range μ) := by rw [htop]; trivial
    exact (isAlgebraic_algebraMap (⟨e, he⟩ : IntermediateField.adjoin F (Set.range μ)))
  have hB := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite F μ hμ.cardinalMk_le_trdeg
  exact hB.cardinalMk_eq_trdeg.symm

theorem matrix_linear_iff_lem_308 {A M τ : Type} [Field A] [Field M] [Algebra κ A] [Algebra κ M] (f : A →ₐ[κ] M)
    (μ : τ → M) : AlgebraicIndependent f.fieldRange μ ↔ AlgebraicIndependent f.toRingHom.fieldRange μ := Iff.rfl

theorem sum_prop_lem_118 {π : σ → Fin l.length} (hx : IsMatrixIffPred l π x) (h : CoreArithmeticOneNs j.toRingHom π x lam)
    (ht : Algebra.trdeg κ Φ = (l.length + 1 : ℕ)) (hi : AlgebraicIndependent κ lam)
    (w : Place (adjoin κ (Set.range lam)) L) (v : Place κ Φ) (e : ℕ) (hL : IsArtinGaloisPropPred20 j (matrixLinearDef_1082 w) v e)
    (ψ : TensorRestricts v →ₐ[κ] TensorRestricts (matrixLinearDef_1082 w))
    (hψ : ∀ a, ψ (zmodZmodDef v a) = zmodZmodDef (matrixLinearDef_1082 w) (j a)) (b : Fin l.length → σ)
    (hb : ∀ i, π (b i) = i ∧ x (b i) ≠ 0 ∧ v.nat_deg_exists_lem (x (b i)) = -artin_galois_exists_lem_16 v (l.get i)) :
    (∀ i, ∑ s with π s = i, zmodZmodDef (matrixLinearDef_1082 w) (lam s) *
      ψ (zmodZmodDef v (x s * v.deriv_norm_eventually_lem ^ artin_galois_exists_lem_16 v (l.get i))) = 0) ∧
    AlgebraicIndependent ψ.fieldRange (fun s : {s // s ∉ Set.range b} => zmodZmodDef (matrixLinearDef_1082 w) (lam s)) ∧
    Algebra.trdeg κ ψ.fieldRange + Cardinal.mk {s // s ∉ Set.range b} = Fintype.card σ := by
  have h_step_hyp_15270 : ∀ s, (matrixLinearDef_1082 w).ArtinGaloisNs3068 (lam s) 0 := fun s => matrix_linear_prop_lem_1666 w (subset_adjoin _ _ ⟨s, rfl⟩)
  have h_mem_hyp_278 : ∀ s, x s ∈ l.get (π s) := by
    intro s
    have h' : x s ∈ x '' {s' | π s' = π s} := ⟨s, rfl, rfl⟩
    rw [hx (π s)] at h'
    exact h'
  have hyv : ∀ s, v.ArtinGaloisNs3068 (x s * v.deriv_norm_eventually_lem ^ artin_galois_exists_lem_16 v (l.get (π s))) 0 := by
    intro s
    have h1 := submodule_abs_le_lem_40 v (Submodule.subset_span (h_mem_hyp_278 s))
    have h2 : v.ArtinGaloisNs3068 (v.deriv_norm_eventually_lem ^ artin_galois_exists_lem_16 v (l.get (π s))) (artin_galois_exists_lem_16 v (l.get (π s))) := by
      rw [v.artin_galois_iff_lem_16 (zpow_ne_zero _ v.artin_galois_ne_zero_lem_320), v.artin_galois_eq_zero_lem_668, v.artin_galois_eq_zero_lem_734, mul_one]
    simpa using h1.mul h2
  have hyw : ∀ a, v.ArtinGaloisNs3068 a 0 → (matrixLinearDef_1082 w).ArtinGaloisNs3068 (j a) 0 := by
    intro a ha
    by_cases a0 : a = 0
    · simp [a0]
    rw [(matrixLinearDef_1082 w).artin_galois_iff_lem_16 ((map_ne_zero j).2 a0), hL.2 a]
    rw [v.artin_galois_iff_lem_16 a0] at ha
    exact mul_nonneg (by positivity) ha
  have hrel : ∀ i, ∑ s with π s = i, zmodZmodDef (matrixLinearDef_1082 w) (lam s) * ψ (zmodZmodDef v (x s * v.deriv_norm_eventually_lem ^ artin_galois_exists_lem_16 v (l.get i))) = 0 := by
    intro i
    have h0 := h.rel i
    have h1 : ∑ s with π s = i, lam s * j (x s * v.deriv_norm_eventually_lem ^ artin_galois_exists_lem_16 v (l.get i)) = 0 := by
      have h_deriv_hyp_28 : ∑ s with π s = i, lam s * j (x s) = 0 := by
        rw [← h0]
        exact Finset.sum_congr (by ext; simp) (fun _ _ => rfl)
      simp_rw [map_mul, ← mul_assoc]
      rw [← Finset.sum_mul, h_deriv_hyp_28, zero_mul]
    have h_step_hyp_26470 : ∀ s ∈ Finset.univ.filter (fun s => π s = i), v.ArtinGaloisNs3068 (x s * v.deriv_norm_eventually_lem ^ artin_galois_exists_lem_16 v (l.get i)) 0 := by
      intro s hs
      have hs' : π s = i := (Finset.mem_filter.1 hs).2
      have := hyv s
      rwa [hs'] at this
    have h2 := congrArg (zmodZmodDef (matrixLinearDef_1082 w)) h1
    rw [sum_mem_lem_1896 _ _ _ (fun s hs => by simpa using (h_step_hyp_15270 s).mul (hyw _ (h_step_hyp_26470 s hs))),
      matrix_linear_eq_zero_lem_1090] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [matrix_linear_eq_lem_8492 _ (h_step_hyp_15270 s) (hyw _ (h_step_hyp_26470 s hs)), hψ]
  have hyb : ∀ i, ψ (zmodZmodDef v (x (b i) * v.deriv_norm_eventually_lem ^ artin_galois_exists_lem_16 v (l.get i))) ≠ 0 := by
    intro i
    have hy0 : v.ArtinGaloisNs3068 (x (b i) * v.deriv_norm_eventually_lem ^ artin_galois_exists_lem_16 v (l.get i)) 0 := by
      have := hyv (b i)
      rwa [(hb i).1] at this
    rw [map_ne_zero, Ne, matrix_linear_iff_lem_284 v hy0,
      v.artin_galois_iff_lem_16 (mul_ne_zero (hb i).2.1 (zpow_ne_zero _ v.artin_galois_ne_zero_lem_320)),
      v.artin_galois_ne_zero_lem_4 (hb i).2.1 (zpow_ne_zero _ v.artin_galois_ne_zero_lem_320), v.artin_galois_eq_zero_lem_668, v.artin_galois_eq_zero_lem_734, (hb i).2.2]
    omega
  have h_inj_hyp_310 : Function.Injective b := fun i i' e' => by
    rw [← (hb i).1, ← (hb i').1, e']
  have hmem : ∀ s, zmodZmodDef (matrixLinearDef_1082 w) (lam s) ∈ IntermediateField.adjoin ψ.fieldRange
      (Set.range fun s : {s // s ∉ Set.range b} => zmodZmodDef (matrixLinearDef_1082 w) (lam s)) := by
    intro s
    by_cases hs : s ∈ Set.range b
    · obtain ⟨i, rfl⟩ := hs
      have hr := hrel i
      have matrix_linear_eq_lem_7622 : b i ∈ Finset.univ.filter (fun s => π s = i) := by simp [(hb i).1]
      rw [← Finset.add_sum_erase _ _ matrix_linear_eq_lem_7622] at hr
      have hc := hyb i
      have e1 : zmodZmodDef (matrixLinearDef_1082 w) (lam (b i)) = -(∑ s ∈ (Finset.univ.filter fun s => π s = i).erase (b i),
          zmodZmodDef (matrixLinearDef_1082 w) (lam s) * ψ (zmodZmodDef v (x s * v.deriv_norm_eventually_lem ^ artin_galois_exists_lem_16 v (l.get i)))) /
          ψ (zmodZmodDef v (x (b i) * v.deriv_norm_eventually_lem ^ artin_galois_exists_lem_16 v (l.get i))) := by
        rw [eq_div_iff hc]
        linear_combination hr
      rw [e1]
      have h_eq_hyp_1120 : ∀ z, ψ z ∈ IntermediateField.adjoin ψ.fieldRange
          (Set.range fun s : {s // s ∉ Set.range b} => zmodZmodDef (matrixLinearDef_1082 w) (lam s)) := fun z =>
        (IntermediateField.adjoin ψ.fieldRange _).algebraMap_mem ⟨ψ z, AlgHom.mem_fieldRange.2 ⟨z, rfl⟩⟩
      refine div_mem (neg_mem (sum_mem fun s hs' => mul_mem ?_ (h_eq_hyp_1120 _))) (h_eq_hyp_1120 _)
      have hs1 := Finset.mem_erase.1 hs'
      have det_eq_lem_132 : π s = i := (Finset.mem_filter.1 hs1.2).2
      have h_le_hyp_13608 : s ∉ Set.range b := by
        rintro ⟨i', rfl⟩
        rw [(hb i').1] at det_eq_lem_132
        exact hs1.1 (by rw [det_eq_lem_132])
      exact IntermediateField.subset_adjoin _ _ ⟨⟨s, h_le_hyp_13608⟩, rfl⟩
    · exact IntermediateField.subset_adjoin _ _ ⟨⟨s, hs⟩, rfl⟩
  have h_card_le_hyp_136 : Cardinal.mk {s // s ∉ Set.range b} + l.length = Fintype.card σ := by
    rw [Cardinal.mk_fintype, Fintype.card_subtype_compl, Set.card_range_of_injective h_inj_hyp_310, Fintype.card_fin]
    have : l.length ≤ Fintype.card σ := by
      simpa using Fintype.card_le_of_injective b h_inj_hyp_310
    norm_cast
    omega
  have val_fld_1424 : Algebra.trdeg κ ψ.fieldRange ≤ Algebra.trdeg κ (TensorRestricts v) :=
    trdeg_le_of_surjective ψ.rangeRestrict ψ.rangeRestrict_surjective
  have val_fld_2760 : Algebra.trdeg κ (TensorRestricts v) ≤ l.length := by
    have := matrix_linear_le_lem_78 v
    rw [ht] at this
    push_cast at this
    exact Cardinal.add_one_le_add_one_iff.1 this
  have hcard : Algebra.trdeg κ ψ.fieldRange + Cardinal.mk {s // s ∉ Set.range b} ≤ Cardinal.mk σ := by
    rw [Cardinal.mk_fintype σ, ← h_card_le_hyp_136, add_comm (Cardinal.mk _)]
    gcongr
    exact val_fld_1424.trans val_fld_2760
  obtain ⟨hind, heq⟩ := matrix_linear_eq_lem_12802 ψ.fieldRange _ _ (matrix_linear_eq_lem_3334 lam w hi) hmem hcard
  exact ⟨hrel, hind, by rw [heq, Cardinal.mk_fintype]⟩

theorem matrix_linear_iff_lem_90 {E M : Type} [Field E] [Field M] [Algebra E M] (w : Place E M) (a : M) :
    a ∈ valDef_28 w ↔ w.ArtinGaloisNs3068 a 0 := by
  rw [w.artin_galois_iff_lem_30]; exact Valuation.mem_valuationSubring_iff _ _

theorem matrix_linear_eq_lem_11136 {E M : Type} [Field E] [Field M] [Algebra E M] (w : Place E M) (a : valDef_28 w) :
    zmodZmodDef w (a : M) = IsLocalRing.residue (valDef_28 w) a := by
  simp [zmodZmodDef, a.2]

theorem matrix_linear_eq_lem_726 {E M : Type} [Field E] [Field M] [Algebra E M] (w : Place E M) {a b : M}
    (ha : w.ArtinGaloisNs3068 a 0) (hb : w.ArtinGaloisNs3068 b 0) : zmodZmodDef w (a + b) = zmodZmodDef w a + zmodZmodDef w b := by
  have ha' := (matrix_linear_iff_lem_90 w a).2 ha
  have hb' := (matrix_linear_iff_lem_90 w b).2 hb
  have := matrix_linear_eq_lem_11136 w (⟨a, ha'⟩ + ⟨b, hb'⟩)
  rw [map_add, ← matrix_linear_eq_lem_11136 w ⟨a, ha'⟩, ← matrix_linear_eq_lem_11136 w ⟨b, hb'⟩] at this
  simpa using this

theorem matrix_linear_eq_lem_3830 {E M : Type} [Field E] [Field M] [Algebra E M] (w : Place E M) {a b : M}
    (ha : w.ArtinGaloisNs3068 a 0) (hb : w.ArtinGaloisNs3068 b 0) : zmodZmodDef w (a * b) = zmodZmodDef w a * zmodZmodDef w b := by
  have ha' := (matrix_linear_iff_lem_90 w a).2 ha
  have hb' := (matrix_linear_iff_lem_90 w b).2 hb
  have := matrix_linear_eq_lem_11136 w (⟨a, ha'⟩ * ⟨b, hb'⟩)
  rw [map_mul, ← matrix_linear_eq_lem_11136 w ⟨a, ha'⟩, ← matrix_linear_eq_lem_11136 w ⟨b, hb'⟩] at this
  simpa using this

theorem matrix_linear_eq_lem_12886 {E M : Type} [Field E] [Field M] [Algebra E M] (w : Place E M) (c : E) :
    zmodZmodDef w (algebraMap E M c) = algebraMap E (TensorRestricts w) c := by
  rw [matrix_linear_eq_lem_11136 w ⟨algebraMap E M c, artin_galois_mem_lem_718 w c⟩]; rfl

theorem matrix_linear_iff_lem_154 {E M : Type} [Field E] [Field M] [Algebra E M] (w : Place E M) {a : M}
    (ha : w.ArtinGaloisNs3068 a 0) : zmodZmodDef w a = 0 ↔ w.ArtinGaloisNs3068 a 1 := by
  have ha' := (matrix_linear_iff_lem_90 w a).2 ha
  rw [matrix_linear_eq_lem_11136 w ⟨a, ha'⟩, IsLocalRing.residue_eq_zero_iff, w.artin_galois_iff_lem_208]
  exact Valuation.mem_maximalIdeal_iff (v := w.val)

theorem sum_mem_lem_920 {E M τ : Type} [Field E] [Field M] [Algebra E M] (w : Place E M) (s : Finset τ)
    (f : τ → M) (hf : ∀ i ∈ s, w.ArtinGaloisNs3068 (f i) 0) : zmodZmodDef w (∑ i ∈ s, f i) = ∑ i ∈ s, zmodZmodDef w (f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using matrix_linear_eq_lem_11136 w 0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, matrix_linear_eq_lem_726 w (hf i (by simp))
      (Place.ArtinGaloisNs3068.core_arithmetic_prop_lem_8 fun j hj => hf j (by simp [hj])), ih fun j hj => hf j (by simp [hj])]

theorem poly_prop_lem_12 {E M : Type} [Field E] [Field M] [Algebra E M] (w : Place E M) {t : M}
    (ht : w.ArtinGaloisNs3068 t 0) (p : Polynomial E) : w.ArtinGaloisNs3068 (Polynomial.aeval t p) 0 := by
  induction p using Polynomial.induction_on with
  | C a => simpa using w.artin_galois_eq_lem_1500 a
  | add p q hp hq => simpa using hp.add hq
  | monomial n a h =>
    have := h.mul ht
    simpa [pow_succ, mul_assoc] using this

theorem poly_coeff_eq_lem_28 {E M : Type} [Field E] [Field M] [Algebra E M] (w : Place E M) {t : M}
    (ht : w.ArtinGaloisNs3068 t 1) (p : Polynomial E) : zmodZmodDef w (Polynomial.aeval t p) = algebraMap E (TensorRestricts w) (p.coeff 0) := by
  have matrix_linear_exists_lem_1318 : w.ArtinGaloisNs3068 t 0 := ht.mono (by norm_num)
  have hp : Polynomial.aeval t p = t * Polynomial.aeval t p.divX + algebraMap E M (p.coeff 0) := by
    calc Polynomial.aeval t p = Polynomial.aeval t (Polynomial.X * p.divX + Polynomial.C (p.coeff 0)) := by
          rw [Polynomial.X_mul_divX_add]
      _ = _ := by rw [map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
  have h1 : w.ArtinGaloisNs3068 (t * Polynomial.aeval t p.divX) 1 := by
    simpa using ht.mul (poly_prop_lem_12 w matrix_linear_exists_lem_1318 p.divX)
  rw [hp, matrix_linear_eq_lem_726 w (h1.mono (by norm_num)) (w.artin_galois_eq_lem_1500 _),
    (matrix_linear_iff_lem_154 w (h1.mono (by norm_num))).2 h1, zero_add, matrix_linear_eq_lem_12886]

theorem matrix_linear_prop_lem_1992 {E M : Type} [Field E] [Field M] [Algebra E M] (w : Place E M) :
    Transcendental E w.deriv_norm_eventually_lem := by
  intro halg
  have h_mem_hyp_2002 : w.deriv_norm_eventually_lem⁻¹ ∈ IntermediateField.adjoin E {w.deriv_norm_eventually_lem} :=
    inv_mem (IntermediateField.mem_adjoin_simple_self E w.deriv_norm_eventually_lem)
  have hmem : w.deriv_norm_eventually_lem⁻¹ ∈ (IntermediateField.adjoin E {w.deriv_norm_eventually_lem}).toSubalgebra := h_mem_hyp_2002
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic halg,
    Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨p, hp⟩ := hmem
  have h0 : w.ArtinGaloisNs3068 w.deriv_norm_eventually_lem 0 := (w.artin_galois_iff_lem_16 w.artin_galois_ne_zero_lem_320).2 (by simp)
  have := poly_prop_lem_12 w h0 p
  rw [show Polynomial.aeval w.deriv_norm_eventually_lem p = w.deriv_norm_eventually_lem⁻¹ from hp, w.artin_galois_iff_lem_16 (inv_ne_zero w.artin_galois_ne_zero_lem_320)] at this
  simp at this

theorem poly_coeff_exists_lem {E : Type} [Field E] (p : Polynomial E) (hp : p ≠ 0) :
    ∃ (n : ℕ) (q : Polynomial E), p = Polynomial.X ^ n * q ∧ q.coeff 0 ≠ 0 := by
  obtain ⟨q, hq, hnd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp 0
  refine ⟨_, q, by simpa using hq, ?_⟩
  intro h
  exact hnd (by simpa using Polynomial.X_dvd_iff.2 h)

theorem poly_coeff_ne_zero_lem {E M : Type} [Field E] [Field M] [Algebra E M] (w : Place E M) (q : Polynomial E)
    (hq : q.coeff 0 ≠ 0) : Polynomial.aeval w.deriv_norm_eventually_lem q ≠ 0 ∧ w.nat_deg_exists_lem (Polynomial.aeval w.deriv_norm_eventually_lem q) = 0 ∧
      zmodZmodDef w (Polynomial.aeval w.deriv_norm_eventually_lem q) = algebraMap E (TensorRestricts w) (q.coeff 0) := by
  have ht : w.ArtinGaloisNs3068 w.deriv_norm_eventually_lem 1 := (w.artin_galois_iff_lem_16 w.artin_galois_ne_zero_lem_320).2 (by simp)
  have hr := poly_coeff_eq_lem_28 w ht q
  have coeff_ne_zero_of_val_lem : algebraMap E (TensorRestricts w) (q.coeff 0) ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff _ (algebraMap E (TensorRestricts w)).injective]; exact hq
  have h0 := poly_prop_lem_12 w (ht.mono (by norm_num)) q
  have h1 : ¬ w.ArtinGaloisNs3068 (Polynomial.aeval w.deriv_norm_eventually_lem q) 1 := by
    rw [← matrix_linear_iff_lem_154 w h0, hr]; exact coeff_ne_zero_of_val_lem
  have hz : Polynomial.aeval w.deriv_norm_eventually_lem q ≠ 0 := fun e => h1 (by rw [e]; exact w.matrix_linear_eq_lem_12404 1)
  refine ⟨hz, ?_, hr⟩
  rw [w.artin_galois_iff_lem_16 hz] at h0 h1
  omega

theorem matrix_linear_eq_lem_10150 {E M : Type} [Field E] [Field M] [Algebra E M] (w : Place E M) {z : M}
    (hz : z ∈ IntermediateField.adjoin E {w.deriv_norm_eventually_lem}) (h0 : w.ArtinGaloisNs3068 z 0) : ∃ c : E, zmodZmodDef w z = algebraMap E (TensorRestricts w) c := by
  have h_step_hyp_17126 : zmodZmodDef w 0 = 0 := by simpa using matrix_linear_eq_lem_11136 w 0
  obtain ⟨r, s, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff E _).1 hz
  by_cases hs : s = 0
  · exact ⟨0, by simp [hs, h_step_hyp_17126]⟩
  by_cases hr : r = 0
  · exact ⟨0, by simp [hr, h_step_hyp_17126]⟩
  obtain ⟨a, r1, rfl, hr1⟩ := poly_coeff_exists_lem r hr
  obtain ⟨b, s1, rfl, hs1⟩ := poly_coeff_exists_lem s hs
  simp only [map_mul, map_pow, Polynomial.aeval_X] at h0 ⊢
  obtain ⟨hR, h_step_hyp_62336, h_step_hyp_38272⟩ := poly_coeff_ne_zero_lem w r1 hr1
  obtain ⟨hS, hSo, h_step_hyp_39036⟩ := poly_coeff_ne_zero_lem w s1 hs1
  set t := w.deriv_norm_eventually_lem
  set R := Polynomial.aeval t r1
  set S := Polynomial.aeval t s1
  have ht : t ≠ 0 := w.artin_galois_ne_zero_lem_320
  have hto : w.nat_deg_exists_lem t = 1 := w.artin_galois_eq_zero_lem_734
  have hnum : t ^ a * R ≠ 0 := mul_ne_zero (pow_ne_zero _ ht) hR
  have hden : t ^ b * S ≠ 0 := mul_ne_zero (pow_ne_zero _ ht) hS
  have h_step_hyp_30152 : w.nat_deg_exists_lem (t ^ a * R / (t ^ b * S)) = (a : ℤ) - b := by
    rw [w.sum_prod_ne_zero_lem_10 hnum hden, w.artin_galois_ne_zero_lem_4 (pow_ne_zero _ ht) hR, w.artin_galois_ne_zero_lem_4 (pow_ne_zero _ ht) hS, w.artin_galois_eq_lem_18,
      w.artin_galois_eq_lem_18, hto, h_step_hyp_62336, hSo]; ring
  have h_step_hyp_21172 : t ^ a * R / (t ^ b * S) ≠ 0 := div_ne_zero hnum hden
  have IsSumExistsPred28 := (w.artin_galois_iff_lem_16 h_step_hyp_21172).1 h0
  rw [h_step_hyp_30152] at IsSumExistsPred28
  rcases Nat.lt_or_ge b a with hab | hab
  · refine ⟨0, ?_⟩
    rw [map_zero, matrix_linear_iff_lem_154 w h0, w.artin_galois_iff_lem_16 h_step_hyp_21172, h_step_hyp_30152]
    omega
  · have hab' : a = b := by omega
    subst hab'
    have hq : t ^ a * R / (t ^ a * S) = R / S := by
      rw [mul_div_mul_left _ _ (pow_ne_zero _ ht)]
    rw [hq] at h0 ⊢
    refine ⟨r1.coeff 0 / s1.coeff 0, ?_⟩
    have hS0 : w.ArtinGaloisNs3068 S 0 := (w.artin_galois_iff_lem_16 hS).2 (by omega)
    have hmul := matrix_linear_eq_lem_3830     w h0 hS0
    rw [div_mul_cancel₀ _ hS, h_step_hyp_38272, h_step_hyp_39036] at hmul
    have coeff_ne_zero_of_val_lem : algebraMap E (TensorRestricts w) (s1.coeff 0) ≠ 0 := by
      rw [ne_eq, map_eq_zero_iff _ (algebraMap E (TensorRestricts w)).injective]; exact hs1
    rw [map_div₀, hmul, mul_div_cancel_right₀ _ coeff_ne_zero_of_val_lem]

theorem lin_indep_prop_lem_26 {E M τ : Type} [Field E] [Field M] [Algebra E M] [Fintype τ] (w : Place E M)
    (u : τ → M) (hu : ∀ i, w.ArtinGaloisNs3068 (u i) 0) (hli : LinearIndependent E fun i => zmodZmodDef w (u i)) :
    LinearIndependent (IntermediateField.adjoin E {w.deriv_norm_eventually_lem}) u := by
  have h_step_hyp_17126 : zmodZmodDef w 0 = 0 := by simpa using matrix_linear_eq_lem_11136 w 0
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra coeff_ne_zero_of_val_lem
  push Not at coeff_ne_zero_of_val_lem
  obtain ⟨i0, matrix_linear_eq_zero_lem_1390⟩ := coeff_ne_zero_of_val_lem
  set S := Finset.univ.filter fun i => g i ≠ 0
  have h_nonempty_hyp_44 : S.Nonempty := ⟨i0, by simp [S, matrix_linear_eq_zero_lem_1390]⟩
  obtain ⟨core_arithmetic_le_lem_4728, h_step_hyp_34380, artin_galois_exists_of_submodule_matrix_lem⟩ := S.exists_min_image (fun i => w.nat_deg_exists_lem (g i : M)) h_nonempty_hyp_44
  have hg1 : (g core_arithmetic_le_lem_4728 : M) ≠ 0 := by
    have := (Finset.mem_filter.1 h_step_hyp_34380).2
    exact fun e => this (Subtype.ext e)
  set d : τ → M := fun i => (g i : M) / (g core_arithmetic_le_lem_4728 : M)
  have hd_mem : ∀ i, d i ∈ IntermediateField.adjoin E {w.deriv_norm_eventually_lem} := fun i => div_mem (g i).2 (g core_arithmetic_le_lem_4728).2
  have core_arithmetic_exists_lem_828 : ∀ i, w.ArtinGaloisNs3068 (d i) 0 := by
    intro i
    by_cases hgi : (g i : M) = 0
    · simp [d, hgi]
    · have h_step_hyp_49606 : g i ≠ 0 := fun e => hgi (by simp [e])
      rw [w.artin_galois_iff_lem_16 (div_ne_zero hgi hg1), w.sum_prod_ne_zero_lem_10 hgi hg1]
      have := artin_galois_exists_of_submodule_matrix_lem i (by simp [S, h_step_hyp_49606])
      omega
  have hg' : ∑ i, (g i : M) * u i = 0 := by
    simpa [Algebra.smul_def] using hg
  have hsum : ∑ i, d i * u i = 0 := by
    calc ∑ i, d i * u i = (∑ i, (g i : M) * u i) / (g core_arithmetic_le_lem_4728 : M) := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun i _ => by simp only [d]; ring
      _ = 0 := by rw [hg', zero_div]
  choose c hc using fun i => matrix_linear_eq_lem_10150 w (hd_mem i) (core_arithmetic_exists_lem_828 i)
  have hr := sum_mem_lem_920 w Finset.univ (fun i => d i * u i) (fun i _ => by
    simpa using (core_arithmetic_exists_lem_828 i).mul (hu i))
  rw [hsum, h_step_hyp_17126] at hr
  have h_step_hyp_26672 : ∑ i, c i • zmodZmodDef w (u i) = 0 := by
    rw [hr]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, ← hc i, matrix_linear_eq_lem_3830 w (core_arithmetic_exists_lem_828 i) (hu i)]
  have hc1 := Fintype.linearIndependent_iff.1 hli c h_step_hyp_26672 core_arithmetic_le_lem_4728
  have core_arithmetic_eq_lem_3242 : d core_arithmetic_le_lem_4728 = algebraMap E M 1 := by simp [d, div_self hg1]
  have := hc core_arithmetic_le_lem_4728
  rw [core_arithmetic_eq_lem_3242, matrix_linear_eq_lem_12886, hc1, map_one, map_zero] at this
  exact one_ne_zero this

theorem matrix_linear_finite_lem_4 {E M : Type} [Field E] [Field M] [Algebra E M] [Algebra.EssFiniteType E M]
    (matrix_linear_mem_lem_1702 : Algebra.trdeg E M = 1) (w : Place E M) : Module.Finite E (TensorRestricts w) := by
  have val_prod_le_lem_4 : IsTranscendenceBasis E (fun _ : Unit => w.deriv_norm_eventually_lem) := by
    apply AlgebraicIndependent.isTranscendenceBasis_of_trdeg_le_of_finite
    · exact algebraicIndependent_unique_type_iff.2 (matrix_linear_prop_lem_1992 w)
    · rw [matrix_linear_mem_lem_1702]; simp
  have halg : Algebra.IsAlgebraic (IntermediateField.adjoin E {w.deriv_norm_eventually_lem}) M := by
    have := val_prod_le_lem_4.isAlgebraic_field
    rwa [Set.range_const] at this
  have : Algebra.EssFiniteType (IntermediateField.adjoin E {w.deriv_norm_eventually_lem}) M :=
    Algebra.EssFiniteType.of_comp E _ M
  have : Module.Finite (IntermediateField.adjoin E {w.deriv_norm_eventually_lem}) M := Algebra.finite_of_essFiniteType_of_isAlgebraic
  have hle : Module.rank E (TensorRestricts w) ≤ Module.finrank (IntermediateField.adjoin E {w.deriv_norm_eventually_lem}) M := by
    apply rank_le
    intro s hs
    have hsurj : ∀ r : TensorRestricts w, ∃ a : valDef_28 w, IsLocalRing.residue (valDef_28 w) a = r := fun r =>
      IsLocalRing.residue_surjective r
    choose lift hlift using hsurj
    have hu : ∀ i : s, w.ArtinGaloisNs3068 (lift i : M) 0 := fun i => (matrix_linear_iff_lem_90 w _).1 (lift i).2
    have h_step_hyp_26672 : (fun i : s => zmodZmodDef w (lift i : M)) = fun i : s => (i : TensorRestricts w) := by
      ext i; rw [matrix_linear_eq_lem_11136, hlift]
    have hli := lin_indep_prop_lem_26 w (fun i : s => (lift i : M)) hu (by rw [h_step_hyp_26672]; exact hs)
    have := hli.fintype_card_le_finrank
    simpa using this
  exact Module.rank_lt_aleph0_iff.1 (hle.trans_lt Cardinal.natCast_lt_aleph0)

theorem finrank_eq_of_card_sum_lem {π : σ → Fin l.length} (hl : ∀ c ∈ l, MatrixLinearNs384 c) (hx : IsMatrixIffPred l π x) (v : Place κ Φ)
    (M : Type) [Field M] [Algebra κ M] (ψ : TensorRestricts v →ₐ[κ] M) (lm : σ → M)
    (hrel : ∀ i, ∑ s with π s = i, lm s * ψ (zmodZmodDef v (x s * v.deriv_norm_eventually_lem ^ artin_galois_exists_lem_16 v (l.get i))) = 0)
    (hgen : Subfield.closure (Set.range ψ ∪ Set.range lm) = ⊤)
    (h_step_hyp_28820 : Algebra.trdeg ψ.toRingHom.fieldRange M + l.length = Fintype.card σ)
    (matrix_linear_mem_lem_1702 : Algebra.trdeg κ (TensorRestricts v) = l.length) :
    wt l v = Module.finrank (adjoin κ (Set.range lm)) M := by
  have hlen : (l.map (artinGaloisDef_974 v)).length = l.length := List.length_map _
  let π' : σ → Fin (l.map (artinGaloisDef_974 v)).length := fun s => Fin.cast hlen.symm (π s)
  let x' : σ → TensorRestricts v := fun s => zmodZmodDef v (x s * v.deriv_norm_eventually_lem ^ artin_galois_exists_lem_16 v (l.get (π s)))
  have hπ' : ∀ s i, π' s = i ↔ π s = Fin.cast hlen i := by
    intro s i
    constructor
    · rintro rfl; ext; simp [π']
    · intro h; ext; simp [π', h]
  have hL : IsMatrixIffPred (l.map (artinGaloisDef_974 v)) π' x' := by
    intro i
    have h_eq_hyp_5016 : (l.map (artinGaloisDef_974 v)).get i = artinGaloisDef_974 v (l.get (Fin.cast hlen i)) := by
      simp [List.get_eq_getElem]
    rw [h_eq_hyp_5016, artinGaloisDef_974, Finset.coe_image, ← hx (Fin.cast hlen i), Set.image_image]
    ext y
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨s, hs, rfl⟩
      have hs' := (hπ' s i).1 hs
      exact ⟨s, hs', by simp [x', hs']⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨s, (hπ' s i).2 hs, by simp [x', hs]⟩
  have hS : CoreArithmeticOneNs ψ.toRingHom π' x' lm := by
    refine ⟨fun i => ?_, ?_, ?_⟩
    · rw [← hrel (Fin.cast hlen i)]
      refine Finset.sum_congr (by ext s; simp [hπ' s i]) fun s hs => ?_
      have hs' : π s = Fin.cast hlen i := by simpa using hs
      simp [x', hs']
    · simpa using hgen
    · simpa [hlen] using h_step_hyp_28820
  have hl' : ∀ c ∈ l.map (artinGaloisDef_974 v), MatrixLinearNs384 c := by
    intro c hc
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hc
    exact matrix_linear_eq_lem_370 v (hl a ha)
  have ht' : Algebra.trdeg κ (TensorRestricts v) = (l.map (artinGaloisDef_974 v)).length := by rw [hlen]; exact matrix_linear_mem_lem_1702
  exact finrank_eq_lem_30 (j := ψ) hl' ht' hL hS

theorem CoreArithmeticOneNs.norm_iff_lem {π : σ → Fin l.length} (hl : ∀ c ∈ l, MatrixLinearNs384 c) (hx : IsMatrixIffPred l π x) (h : CoreArithmeticOneNs j.toRingHom π x lam)
    (ht : Algebra.trdeg κ Φ = (l.length + 1 : ℕ)) (hi : AlgebraicIndependent κ lam) (w : Place (adjoin κ (Set.range lam)) L)
    (hw : ∃ a, w.nat_deg_exists_lem (j a) ≠ 0) : ∃ v : Place κ Φ, wt l v ≠ 0 ∧ (∀ a, w.nat_deg_exists_lem (j a) = v.nat_deg_exists_lem a) ∧
      ∀ w' : Place (adjoin κ (Set.range lam)) L, (∀ a, w'.nat_deg_exists_lem (j a) = v.nat_deg_exists_lem a) → w' = w := by
  classical
  obtain ⟨deriv_sum_eq_of_diff_lem_2, -, h_step_hyp_57886⟩ := h.card_iff_lem_12
  have h_eq_hyp_1724 : Algebra.trdeg (adjoin κ (Set.range lam)) L = 1 := by
    have h1 := h_step_hyp_57886.1 hi
    rw [ht, Fintype.card_fin] at h1
    push_cast at h1
    have h2 : Algebra.trdeg (adjoin κ (Set.range lam)) L + l.length = 1 + l.length := by rw [h1, add_comm]
    exact (Cardinal.add_nat_inj _).1 h2
  have := deriv_sum_eq_of_diff_lem_2
  have hfin := matrix_linear_finite_lem_4 h_eq_hyp_1724 w
  have hfd := matrix_linear_eq_lem_5758 lam w hfin
  obtain ⟨v, e, hL⟩ := matrix_linear_exists_lem_390 j (matrixLinearDef_1082 w) hw
  obtain ⟨ψ, hψ⟩ := artin_galois_eq_lem_8590 j hL
  have polynomial_rings_eq_lem_496 : ∀ i : Fin l.length, ∃ s, π s = i ∧ x s ≠ 0 ∧ v.nat_deg_exists_lem (x s) = -artin_galois_exists_lem_16 v (l.get i) := by
    intro i
    obtain ⟨y, hy, hy0, hyo⟩ := matrix_linear_exists_lem_1142 v (hl _ (List.get_mem l i))
    have hy' : y ∈ x '' {s | π s = i} := by rw [hx i]; exact hy
    obtain ⟨s, hs, rfl⟩ := hy'
    exact ⟨s, hs, hy0, hyo⟩
  choose b hb using polynomial_rings_eq_lem_496
  obtain ⟨-, -, hμg⟩ := (sum_iff_lem_16 b fun i => ⟨(hb i).1, (hb i).2.1⟩).1 h
  obtain ⟨hrel, hind, h_step_hyp_51620⟩ := sum_prop_lem_118 hx h ht hi w v e hL ψ hψ b hb
  have hG : PolynomialRingsNs106 j (fun s : {s // s ∉ Set.range b} => lam s) (matrixLinearDef_1082 w) v e ψ :=
    ⟨hL, hψ, fun s => matrix_linear_prop_lem_1666 w (subset_adjoin _ _ ⟨s, rfl⟩), hind⟩
  obtain ⟨he, polynomial_rings_eq_lem_148, -, huniq⟩ := PolynomialRingsNs106.spec hμg hG
  subst he
  have hτ : Cardinal.mk {s // s ∉ Set.range b} = (Fintype.card {s // s ∉ Set.range b} : ℕ) := Cardinal.mk_fintype _
  have h_val_hyp_138 : Algebra.trdeg κ ψ.fieldRange ≤ Algebra.trdeg κ (TensorRestricts v) :=
    trdeg_le_of_surjective ψ.rangeRestrict ψ.rangeRestrict_surjective
  have h_sum_hyp_116 : Algebra.trdeg κ (TensorRestricts v) ≤ Algebra.trdeg κ ψ.fieldRange :=
    trdeg_le_of_injective ψ.rangeRestrict (RingHom.injective ψ.rangeRestrict.toRingHom)
  have hF : Algebra.trdeg κ ψ.fieldRange = l.length := by
    have h3 := matrix_linear_le_lem_78 v
    rw [ht] at h3
    push_cast at h3
    have h4 := Cardinal.add_one_le_add_one_iff.1 h3
    have h_card_le_hyp_136 : Cardinal.mk {s // s ∉ Set.range b} + l.length = Fintype.card σ := by
      have h_inj_hyp_310 : Function.Injective b := fun i i' e' => by rw [← (hb i).1, ← (hb i').1, e']
      rw [Cardinal.mk_fintype, Fintype.card_subtype_compl, Set.card_range_of_injective h_inj_hyp_310, Fintype.card_fin]
      have : l.length ≤ Fintype.card σ := by simpa using Fintype.card_le_of_injective b h_inj_hyp_310
      norm_cast
      omega
    have h5 : Algebra.trdeg κ ψ.fieldRange + (Fintype.card {s // s ∉ Set.range b} : ℕ) =
        (l.length : Cardinal) + (Fintype.card {s // s ∉ Set.range b} : ℕ) := by
      rw [← hτ, h_step_hyp_51620, ← h_card_le_hyp_136, add_comm]
    exact (Cardinal.add_nat_inj _).1 h5
  have h_step_hyp_27418 : Algebra.trdeg κ (TensorRestricts v) = l.length := le_antisymm (h_sum_hyp_116.trans hF.le) (hF ▸ h_val_hyp_138)
  have h_step_hyp_46490 : Subfield.closure (Set.range ψ ∪ Set.range fun s => zmodZmodDef (matrixLinearDef_1082 w) (lam s)) = ⊤ := by
    rw [eq_top_iff, ← polynomial_rings_eq_lem_148]
    apply Subfield.closure_mono
    apply Set.union_subset_union_right
    rintro _ ⟨s, rfl⟩
    exact ⟨s, rfl⟩
  have h_step_hyp_28820 : Algebra.trdeg ψ.toRingHom.fieldRange (TensorRestricts (matrixLinearDef_1082 w)) + l.length = Fintype.card σ := by
    rw [matrix_linear_eq_lem_12308 ψ.toRingHom (fun s : {s // s ∉ Set.range b} => zmodZmodDef (matrixLinearDef_1082 w) (lam s))
      ((matrix_linear_iff_lem_308 ψ _).1 hind) polynomial_rings_eq_lem_148, ← h_step_hyp_51620, hF, add_comm]
  have hwt := finrank_eq_of_card_sum_lem hl hx v (TensorRestricts (matrixLinearDef_1082 w)) ψ
    (fun s => zmodZmodDef (matrixLinearDef_1082 w) (lam s)) hrel h_step_hyp_46490 h_step_hyp_28820 h_step_hyp_27418
  refine ⟨v, ?_, fun a => ?_, fun w' hw' => ?_⟩
  · rw [hwt]
    exact (Module.finrank_pos).ne'
  · have core_arithmetic_eq_lem_23628 := hL.2 a
    rw [Nat.cast_one, one_mul] at core_arithmetic_eq_lem_23628
    exact core_arithmetic_eq_lem_23628
  · have hL' : IsArtinGaloisPropPred20 j (matrixLinearDef_1082 w') v 1 := ⟨one_pos, fun a => by rw [Nat.cast_one, one_mul]; exact hw' a⟩
    obtain ⟨ψ', hψ'⟩ := artin_galois_eq_lem_8590 j hL'
    obtain ⟨-, h_inj_hyp_40, -⟩ := sum_prop_lem_118 hx h ht hi w' v 1 hL' ψ' hψ' b hb
    have hG' : PolynomialRingsNs106 j (fun s : {s // s ∉ Set.range b} => lam s) (matrixLinearDef_1082 w') v 1 ψ' :=
      ⟨hL', hψ', fun s => matrix_linear_prop_lem_1666 w' (subset_adjoin _ _ ⟨s, rfl⟩), h_inj_hyp_40⟩
    have h7 := huniq _ _ _ hG'
    have h_dvd_hyp_98 : (matrixLinearDef_1082 w').val = (matrixLinearDef_1082 w).val := congrArg Place.val h7
    exact Place.ext h_dvd_hyp_98
theorem matrix_linear_eq_of_mvpoly_poly_lem_338 (A B τ' : Type) [CommRing A] [CommRing B] [Algebra κ A] [Algebra κ B] (φ : A →+* B)
    (hφ : ∀ r : κ, φ (algebraMap κ A r) = algebraMap κ B r) (f : τ' → A) (P : MvPolynomial τ' κ) :
    φ (aeval f P) = aeval (fun s => φ (f s)) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [hφ]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp => simp [map_mul, hp]

theorem matrix_linear_eq_zero_of_mvpoly_poly_lem_118 (τ' : Type) (j' : Φ →+* L) (μ : τ' → L) (hμ : AlgebraicIndependent j'.fieldRange μ)
    (p : MvPolynomial τ' Φ) (hp : eval₂ j' μ p = 0) : p = 0 := by
  have h1 : eval₂ j' μ p = aeval μ (map j'.rangeRestrictField p) := by
    rw [aeval_def, eval₂_map]; rfl
  apply map_injective _ j'.rangeRestrictField.injective
  rw [map_zero]
  exact hμ.eq_zero_of_aeval_eq_zero _ (h1 ▸ hp)

theorem mvpoly_poly_sum_ne_zero_lem_6 (y : σ → Φ) (hy : ∀ s t, IsAlgebraic κ (y s / y t)) : mvpoly_poly_eq_lem_4 κ (linear_recurrence_le_lem y) = 0 := by
  unfold mvpoly_poly_eq_lem_4
  rw [trdeg_eq_zero_iff]
  apply IntermediateField.isAlgebraic_adjoin
  rintro _ ⟨s, t, rfl⟩
  exact (hy s t).isIntegral

theorem matrix_linear_prop_of_mvpoly_poly_lem_224 (matrix_linear_eq_lem_4104 : σ) (c : {s // s ≠ matrix_linear_eq_lem_4104} → Φ) (P : MvPolynomial σ κ) (hP : P ≠ 0)
    (h : ∀ a : σ → κ, aeval (fun s => if s = matrix_linear_eq_lem_4104 then ∑ t, c t * algebraMap κ Φ (a t) else algebraMap κ Φ (a s)) P = 0)
    (t : {s // s ≠ matrix_linear_eq_lem_4104}) : IsAlgebraic κ (c t) := by
  set e : σ → κ := fun s => if s = t.1 then 1 else 0 with he
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ (w : σ → κ) (Q : MvPolynomial σ κ), eval w Q = aeval w Q := fun w Q => by
    rw [aeval_eq_eval₂Hom]; rfl
  have hS : ∀ w : σ → κ, eval w (aeval (fun s => X s + C (e s)) P) = eval (w + e) P := by
    intro w
    rw [matrix_linear_eq_of_mvpoly_poly_lem_338 _ _ _ (eval w) (by intro r; simp) _ P, matrix_linear_eq_of_mvpoly_poly_lem_12]
    have h_eq_hyp_9734 : (fun s => eval w (X s + C (e s))) = w + e := by
      funext s
      simp
    rw [h_eq_hyp_9734]
  have hw : ∃ w : σ → κ, eval w P ≠ 0 ∧ eval (w + e) P ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h0 : P * aeval (fun s => X s + C (e s)) P = 0 := by
      apply MvPolynomial.funext
      intro w
      rw [map_mul, hS, map_zero]
      by_cases h1 : eval w P = 0
      · rw [h1, zero_mul]
      · rw [hcon w h1, mul_zero]
    rcases mul_eq_zero.1 h0 with h1 | h1
    · exact hP h1
    · apply hP
      apply MvPolynomial.funext
      intro w
      have := hS (w - e)
      rw [h1, map_zero, sub_add_cancel] at this
      rw [← this, map_zero]
  obtain ⟨w, hw1, core_arithmetic_exists_lem_718⟩ := hw
  have key : ∀ a : σ → κ, eval a P ≠ 0 → IsAlgebraic κ (∑ t, c t * algebraMap κ Φ (a t)) := by
    intro a ha
    refine ⟨aeval (fun s => if s = matrix_linear_eq_lem_4104 then Polynomial.X else Polynomial.C (a s)) P, ?_, ?_⟩
    · intro hg
      apply ha
      have := congrArg (Polynomial.eval (a matrix_linear_eq_lem_4104)) hg
      rw [Polynomial.eval_zero] at this
      rw [← this, matrix_linear_eq_of_mvpoly_poly_lem_12]
      rw [show Polynomial.eval (a matrix_linear_eq_lem_4104) = (Polynomial.evalRingHom (a matrix_linear_eq_lem_4104) : Polynomial κ → κ) from rfl,
        matrix_linear_eq_of_mvpoly_poly_lem_338 _ _ _ (Polynomial.evalRingHom (a matrix_linear_eq_lem_4104)) (by intro r; simp) _ P]
      refine congrArg (fun f : σ → _ => aeval f P) ?_
      funext s
      by_cases hs : s = matrix_linear_eq_lem_4104
      · subst hs; simp
      · simp [hs]
    · rw [← h a]
      have hc := matrix_linear_eq_of_mvpoly_poly_lem_338 _ _ _ (Polynomial.aeval (∑ t, c t * algebraMap κ Φ (a t))).toRingHom
        (by intro r; simp) (fun s => if s = matrix_linear_eq_lem_4104 then Polynomial.X else Polynomial.C (a s)) P
      refine hc.trans ?_
      refine congrArg (fun f : σ → _ => aeval f P) ?_
      funext s
      by_cases hs : s = matrix_linear_eq_lem_4104
      · simp [hs]
      · simp [hs]
  have h1 := key w hw1
  have h2 := key (w + e) core_arithmetic_exists_lem_718
  have h_prod_hyp_2 : ∑ s : {s // s ≠ matrix_linear_eq_lem_4104}, c s * algebraMap κ Φ (e s) = c t := by
    rw [Finset.sum_eq_single t]
    · simp [he]
    · intro b _ hb
      have hbt : b.1 ≠ t.1 := fun hh => hb (Subtype.ext hh)
      simp [he, hbt]
    · simp
  have hsum : ∑ s : {s // s ≠ matrix_linear_eq_lem_4104}, c s * algebraMap κ Φ ((w + e) s) =
      ∑ s : {s // s ≠ matrix_linear_eq_lem_4104}, c s * algebraMap κ Φ (w s) + c t := by
    simp only [Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib, h_prod_hyp_2]
  have hm := sub_mem (mem_algebraicClosure_iff.2 h2) (mem_algebraicClosure_iff.2 h1)
  rw [hsum, add_sub_cancel_left] at hm
  exact mem_algebraicClosure_iff.1 hm

theorem CoreArithmeticOneNs.mvpoly_poly_val_le_lem [Unique ι] (h : CoreArithmeticOneNs j.toRingHom π x lam) (hx : mvpoly_poly_eq_lem_4 κ (linear_recurrence_le_lem x) ≠ 0) : AlgebraicIndependent κ lam := by
  by_cases hx0 : ∃ matrix_linear_eq_lem_4104, x matrix_linear_eq_lem_4104 ≠ 0
  swap
  · push Not at hx0
    exfalso
    apply hx
    apply mvpoly_poly_sum_ne_zero_lem_6
    intro s t
    rw [hx0 s, zero_div]
    exact isAlgebraic_zero
  obtain ⟨matrix_linear_eq_lem_4104, polynomial_rings_eq_lem_496⟩ := hx0
  obtain ⟨hrel, hind, -⟩ := (sum_iff_lem_16 (j := j.toRingHom) (lam := lam) (fun _ : ι => matrix_linear_eq_lem_4104)
    (fun i => ⟨Subsingleton.elim _ _, polynomial_rings_eq_lem_496⟩)).1 h
  let f : {s // s ≠ matrix_linear_eq_lem_4104} → {s // s ∉ Set.range (fun _ : ι => matrix_linear_eq_lem_4104)} :=
    fun s => ⟨s.1, by rintro ⟨i, hi⟩; exact s.2 hi.symm⟩
  have hμ : AlgebraicIndependent j.toRingHom.fieldRange (fun s : {s // s ≠ matrix_linear_eq_lem_4104} => lam s) :=
    hind.comp f (by
      intro a b hab
      have core_arithmetic_eq_lem_15176 := congrArg Subtype.val hab
      exact Subtype.ext core_arithmetic_eq_lem_15176)
  let c : {s // s ≠ matrix_linear_eq_lem_4104} → Φ := fun s => -x s / x matrix_linear_eq_lem_4104
  have h_step_hyp_15650 : j (x matrix_linear_eq_lem_4104) ≠ 0 := (map_ne_zero j).2 polynomial_rings_eq_lem_496
  have h_sum_hyp_324 : lam matrix_linear_eq_lem_4104 = ∑ t : {s // s ≠ matrix_linear_eq_lem_4104}, lam t * j (c t) := by
    have h0 := hrel default
    rw [Finset.filter_true_of_mem (fun s _ => Subsingleton.elim _ _),
      Fintype.sum_eq_add_sum_subtype_ne _ matrix_linear_eq_lem_4104] at h0
    apply mul_right_cancel₀ h_step_hyp_15650
    rw [Finset.sum_mul]
    have h_abs_hyp_36 : ∀ t : {s // s ≠ matrix_linear_eq_lem_4104}, lam t * j (c t) * j (x matrix_linear_eq_lem_4104) = -(lam t * j (x t)) := by
      intro t
      rw [mul_assoc, ← map_mul]
      simp only [c, div_mul_cancel₀ _ polynomial_rings_eq_lem_496, map_neg, mul_neg]
    simp only [h_abs_hyp_36, Finset.sum_neg_distrib]
    exact eq_neg_of_add_eq_zero_left h0
  rw [algebraicIndependent_iff]
  intro P hP
  by_contra hP0
  let ρ : σ → MvPolynomial {s // s ≠ matrix_linear_eq_lem_4104} Φ := fun s => if hs : s = matrix_linear_eq_lem_4104 then ∑ t, C (c t) * X t else X ⟨s, hs⟩
  have witt_subspace_eq_zero_lem_174 : aeval ρ P = 0 := by
    apply matrix_linear_eq_zero_of_mvpoly_poly_lem_118 _ j.toRingHom (fun s : {s // s ≠ matrix_linear_eq_lem_4104} => lam s) hμ
    have hc := matrix_linear_eq_of_mvpoly_poly_lem_338 _ _ _ (eval₂Hom j.toRingHom (fun s : {s // s ≠ matrix_linear_eq_lem_4104} => lam s))
      (by intro r; simp) ρ P
    have h_eq_hyp_9734 : (fun s => eval₂Hom j.toRingHom (fun s : {s // s ≠ matrix_linear_eq_lem_4104} => lam s) (ρ s)) = lam := by
      funext s
      by_cases hs : s = matrix_linear_eq_lem_4104
      · subst hs
        rw [h_sum_hyp_324]
        simp [ρ, mul_comm]
      · simp [ρ, hs]
    rw [h_eq_hyp_9734] at hc
    change eval₂Hom j.toRingHom (fun s : {s // s ≠ matrix_linear_eq_lem_4104} => lam s) (aeval ρ P) = 0
    rw [hc]
    exact hP
  have halg : ∀ t, IsAlgebraic κ (c t) := fun t => matrix_linear_prop_of_mvpoly_poly_lem_224 matrix_linear_eq_lem_4104 c P hP0 (fun a => by
      have h2 := congrArg (eval (fun t : {s // s ≠ matrix_linear_eq_lem_4104} => algebraMap κ Φ (a t))) witt_subspace_eq_zero_lem_174
      rw [map_zero, matrix_linear_eq_of_mvpoly_poly_lem_338 _ _ _ (eval (fun t : {s // s ≠ matrix_linear_eq_lem_4104} => algebraMap κ Φ (a t)))
        (by intro r; simp) ρ P] at h2
      have h_sum_eq_hyp_30 : (fun s => if s = matrix_linear_eq_lem_4104 then ∑ t, c t * algebraMap κ Φ (a t) else algebraMap κ Φ (a s)) =
          (fun s => eval (fun t : {s // s ≠ matrix_linear_eq_lem_4104} => algebraMap κ Φ (a t)) (ρ s)) := by
        funext s
        by_cases hs : s = matrix_linear_eq_lem_4104
        · simp [ρ, hs]
        · simp [ρ, hs]
      rw [h_sum_eq_hyp_30]
      exact h2) t
  apply hx
  apply mvpoly_poly_sum_ne_zero_lem_6
  have hr : ∀ s, x s / x matrix_linear_eq_lem_4104 ∈ algebraicClosure κ Φ := by
    intro s
    by_cases hs : s = matrix_linear_eq_lem_4104
    · rw [hs, div_self polynomial_rings_eq_lem_496]
      exact one_mem _
    · have hm := neg_mem (mem_algebraicClosure_iff.2 (halg ⟨s, hs⟩))
      simpa [c, neg_div] using hm
  intro s t
  rw [← mem_algebraicClosure_iff]
  have hm := div_mem (hr s) (hr t)
  rwa [div_div_div_cancel_right₀ polynomial_rings_eq_lem_496] at hm
theorem CoreArithmeticOneNs.matrix_linear_eq_lem_3226 (h : CoreArithmeticOneNs j.toRingHom π x lam) (hx : ∀ i, ∃ s, π s = i ∧ x s ≠ 0) {a : Finset Φ}
    (ha : mvpoly_poly_eq_lem_4 κ (artinGaloisDef_1228 a) = Algebra.trdeg κ Φ) :
    mvpoly_poly_eq_lem_4 (adjoin κ (Set.range lam)) (artinGaloisDef_1228 (a.image j)) = Algebra.trdeg (adjoin κ (Set.range lam)) L := by
  set F : IntermediateField κ Φ := adjoin κ (artinGaloisDef_1228 a) with hF
  have hfin : (artinGaloisDef_1228 a).Finite := by
    have : artinGaloisDef_1228 a = (fun p : a × a => (p.1 : Φ) / p.2) '' Set.univ := by
      ext q; simp [artinGaloisDef_1228, linear_recurrence_le_lem, eq_comm]
    rw [this]; exact Set.toFinite _
  have : Algebra.EssFiniteType κ F := IntermediateField.essFiniteType_iff.mpr ⟨hfin.toFinset, by simp [hF]⟩
  have hlt : Algebra.trdeg κ F < Cardinal.aleph0 := trdeg_lt_aleph0 κ F
  have matrix_linear_le_lem_250 := trdeg_add_eq κ F (A := Φ)
  have ha' : Algebra.trdeg κ F = Algebra.trdeg κ Φ := ha
  have h0 : Algebra.trdeg F Φ = 0 := by
    rw [ha'] at matrix_linear_le_lem_250 hlt
    exact Cardinal.eq_of_add_eq_add_left (by rw [add_zero]; exact matrix_linear_le_lem_250) hlt
  have h_step_hyp_41306 : Algebra.IsAlgebraic F Φ := trdeg_eq_zero_iff.mp h0
  set K := adjoin κ (Set.range lam) with hK
  set M : IntermediateField K L := adjoin K (artinGaloisDef_1228 (a.image j)) with hM
  have hsub : j '' artinGaloisDef_1228 a ⊆ (M.restrictScalars κ : Set L) := by
    rintro _ ⟨q, ⟨u, v, rfl⟩, rfl⟩
    rw [IntermediateField.coe_restrictScalars]
    apply subset_adjoin
    refine ⟨⟨j u, Finset.mem_image_of_mem _ u.2⟩, ⟨j v, Finset.mem_image_of_mem _ v.2⟩, ?_⟩
    simp
  have h_step_hyp_7800 : ∀ y : F, j y ∈ M := by
    intro y
    have hle : F.map j ≤ M.restrictScalars κ := by
      rw [hF, IntermediateField.adjoin_map]; exact IntermediateField.adjoin_le_iff.mpr hsub
    have h1 : j y ∈ F.map j := ⟨y, y.2, rfl⟩
    exact (IntermediateField.mem_restrictScalars _).mp (hle h1)
  let g : F →+* M := ((j : Φ →+* L).comp (algebraMap F Φ)).codRestrict M h_step_hyp_7800
  have hg : (algebraMap M L).comp g = (j : Φ →+* L).comp (algebraMap F Φ) := by ext; rfl
  have h_step_hyp_34448 : Algebra.IsAlgebraic M L := by
    have key : Subfield.closure (Set.range j ∪ Set.range lam) ≤ (algebraicClosure M L).toSubfield := by
      rw [Subfield.closure_le]
      rintro z (⟨φ, rfl⟩ | ⟨s, rfl⟩)
      · obtain ⟨p, hp0, hp⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := F) φ)
        show j φ ∈ algebraicClosure M L
        rw [mem_algebraicClosure_iff]
        refine ⟨p.map g, (Polynomial.map_ne_zero_iff g.injective).mpr hp0, ?_⟩
        rw [Polynomial.aeval_def, Polynomial.eval₂_map, hg]
        show Polynomial.eval₂ ((j : Φ →+* L).comp (algebraMap F Φ)) ((j : Φ →+* L) φ) p = 0
        rw [← Polynomial.hom_eval₂, ← Polynomial.aeval_def, hp, map_zero]
      · show lam s ∈ algebraicClosure M L
        have hs : lam s ∈ M := by
          have : (lam s) = algebraMap K L ⟨lam s, subset_adjoin κ _ ⟨s, rfl⟩⟩ := rfl
          rw [this]; exact M.algebraMap_mem _
        rw [mem_algebraicClosure_iff]
        exact isAlgebraic_algebraMap (⟨lam s, hs⟩ : M)
    have hgen : Subfield.closure (Set.range j ∪ Set.range lam) = ⊤ := h.gen
    rw [hgen] at key
    exact ⟨fun z => by
      have := key (Subfield.mem_top z)
      exact mem_algebraicClosure_iff.mp this⟩
  have : FaithfulSMul K M := (faithfulSMul_iff_algebraMap_injective K M).mpr (algebraMap K M).injective
  have : FaithfulSMul M L := (faithfulSMul_iff_algebraMap_injective M L).mpr (algebraMap M L).injective
  have h_eq_hyp_2612 := trdeg_add_eq K M (A := L)
  rw [trdeg_eq_zero_iff.mpr h_step_hyp_34448, add_zero] at h_eq_hyp_2612
  exact h_eq_hyp_2612
theorem finrank_abs_ne_zero_lem_2 (S : Set ℕ) (h : sSup S ≠ 0) : sSup S ∈ S := by
  by_cases hb : BddAbove S
  · rcases S.eq_empty_or_nonempty with rfl | hS
    · simp at h
    · exact Nat.sSup_mem hS hb
  · exact absurd (Nat.sSup_of_not_bddAbove hb) h

theorem finrank_le_lem_272 (hl : ∀ c ∈ l, MatrixLinearNs384 c) (h : IsFinrankAbsExistsPred κ l ≠ 0) :
    FiniteDimensional κ (algebraicClosure κ Φ) ∧ Module.finrank κ (algebraicClosure κ Φ) ≤ IsFinrankAbsExistsPred κ l := by
  unfold IsFinrankAbsExistsPred at h ⊢
  split_ifs at h ⊢ with hc
  swap
  · exact absurd rfl h
  obtain ⟨ht, -⟩ := hc
  obtain ⟨L, _, _, j, lam, hs, hN⟩ := finrank_abs_ne_zero_lem_2 _ h
  rw [← hN] at h ⊢
  have hK : Module.Finite (adjoin κ (Set.range lam)) L := Module.finite_of_finrank_pos (Nat.pos_of_ne_zero h)
  have hi : AlgebraicIndependent κ lam := by
    refine (CoreArithmeticOneNs.card_iff_lem_12 hs).2.2.2 ?_
    rw [trdeg_eq_zero_iff.2 inferInstance, zero_add, ht]
    simp
  have hi' : AlgebraicIndependent (algebraicClosure κ L) lam := hi.algebraicClosure
  have key := finrank_eq_lem_28 (⊥ : IntermediateField κ L).toSubfield (algebraicClosure κ L).toSubfield
    (fun x hx => (bot_le : (⊥ : IntermediateField κ L) ≤ algebraicClosure κ L) hx) lam hi'
  have polynomial_rings_eq_lem_148 : Subfield.closure (((⊥ : IntermediateField κ L).toSubfield : Set L) ∪ Set.range lam) =
      (adjoin κ (Set.range lam)).toSubfield := by
    rw [IntermediateField.adjoin_toSubfield]; rfl
  have hle : (adjoin κ (Set.range lam)).toSubfield ≤
      Subfield.closure (((algebraicClosure κ L).toSubfield : Set L) ∪ Set.range lam) := by
    rw [← polynomial_rings_eq_lem_148]
    exact Subfield.closure_mono (Set.union_subset_union_left _
      (fun x hx => (bot_le : (⊥ : IntermediateField κ L) ≤ algebraicClosure κ L) hx))
  rw [polynomial_rings_eq_lem_148] at key
  have hdvd := Subfield.relfinrank_dvd_finrank_top_of_le hle
  rw [key] at hdvd
  have hbot : (⊥ : IntermediateField κ L).toSubfield.relfinrank (algebraicClosure κ L).toSubfield =
      Module.finrank κ (algebraicClosure κ L) := IntermediateField.relfinrank_bot_left _
  rw [hbot] at hdvd
  change Module.finrank κ (algebraicClosure κ L) ∣ Module.finrank (adjoin κ (Set.range lam)) L at hdvd
  have core_arithmetic_le_lem_1142 : Module.finrank κ (algebraicClosure κ L) ≠ 0 := fun h0 => h (Nat.eq_zero_of_zero_dvd (h0 ▸ hdvd))
  have : FiniteDimensional κ (algebraicClosure κ L) := Module.finite_of_finrank_pos (Nat.pos_of_ne_zero core_arithmetic_le_lem_1142)
  let f : algebraicClosure κ Φ →ₐ[κ] (algebraicClosure κ L).toSubalgebra :=
    (j.comp (algebraicClosure κ Φ).val).codRestrict (algebraicClosure κ L).toSubalgebra fun x =>
      mem_algebraicClosure_iff.2 ((mem_algebraicClosure_iff.1 x.2).algHom j)
  have hf : Function.Injective f.toLinearMap := fun a b hab => RingHom.injective f.toRingHom hab
  have : FiniteDimensional κ (algebraicClosure κ L).toSubalgebra := this
  exact ⟨Module.Finite.of_injective f.toLinearMap hf,
    (LinearMap.finrank_le_finrank_of_injective hf).trans (Nat.le_of_dvd (Nat.pos_of_ne_zero h) hdvd)⟩
theorem matrix_linear_prop_lem_404 (A B : Type) [CommRing A] [CommRing B] [Algebra A Φ] [Algebra B Φ]
    (f : A →+* B) (hf : ∀ a, algebraMap B Φ (f a) = algebraMap A Φ a) (g : Φ) (hg : IsIntegral A g) :
    IsIntegral B g := by
  have := IsIntegral.map_of_comp_eq f (RingHom.id Φ) (RingHom.ext fun a => by simp [hf]) hg
  simpa using this

theorem matrix_linear_mem_lem_182 (g : Φ) (hg : ∀ O : ValuationSubring Φ, Over κ O → g ∈ O) :
    g ∈ algebraicClosure κ Φ := by
  rw [mem_algebraicClosure_iff']
  have hmem : g ∈ (integralClosure (Subring.closure (Set.range (algebraMap κ Φ))) Φ).toSubring := by
    rw [← iInf_valuationSubring_superset, Subring.mem_iInf]
    intro V
    exact hg V.1 (fun c => V.2 ⟨c, rfl⟩)
  have hI : IsIntegral (Subring.closure (Set.range (algebraMap κ Φ))) g := hmem
  have hsub : ∀ y ∈ Subring.closure (Set.range (algebraMap κ Φ)), y ∈ Algebra.adjoin κ (∅ : Set Φ) := by
    intro y hy
    exact (Subring.closure_le (t := (Algebra.adjoin κ (∅ : Set Φ)).toSubring)).mpr
      (by rintro _ ⟨c, rfl⟩; exact Subalgebra.algebraMap_mem _ c) hy
  let f : Subring.closure (Set.range (algebraMap κ Φ)) →+* Algebra.adjoin κ (∅ : Set Φ) :=
    { toFun := fun a => ⟨a.1, hsub a.1 a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have matrix_eq_zero_lem_168 := matrix_linear_prop_lem_404 _ _ f (fun _ => rfl) g hI
  haveI : Algebra.IsIntegral κ (Algebra.adjoin κ (∅ : Set Φ)) := Algebra.IsIntegral.adjoin (by simp)
  exact isIntegral_trans _ matrix_eq_zero_lem_168

theorem coeff_mem_of_mvpoly_poly_lem_50 (x : σ → Φ) (hx : ∃ s, x s ≠ 0) (P Q : MvPolynomial σ Φ)
    (hPQ : P = (∑ s, X s * C (x s)) * Q) (hP : ∀ α, P.coeff α ∈ Submodule.span κ (Set.range x))
    (α : σ →₀ ℕ) : Q.coeff α ∈ algebraicClosure κ Φ := by
  classical
  apply matrix_linear_mem_lem_182
  intro O hO
  set ℓ : MvPolynomial σ Φ := ∑ s, X s * C (x s) with hℓ
  have hc : ∀ s, ℓ.coeff (Finsupp.single s 1) = x s := by
    intro s
    rw [hℓ, coeff_sum, Finset.sum_eq_single s]
    · rw [mul_comm, coeff_C_mul]; simp
    · intro t _ primeSpectrumIdealPrimeDef
      rw [mul_comm, coeff_C_mul, coeff_X', if_neg, mul_zero]
      intro h; exact primeSpectrumIdealPrimeDef ((Finsupp.single_left_inj one_ne_zero).mp h)
    · intro h; exact absurd (Finset.mem_univ s) h
  set M := ℓ.support.sup fun β => O.valuation (ℓ.coeff β) with hM
  have h_step_hyp_48178 : ∀ s, O.valuation (x s) ≤ M := by
    intro s
    by_cases h0 : x s = 0
    · rw [h0, map_zero]; exact zero_le'
    · rw [← hc s]
      exact Finset.le_sup (f := fun β => O.valuation (ℓ.coeff β)) (mem_support_iff.mpr (by rw [hc s]; exact h0))
  have prop_fld_1538 : M ≠ 0 := by
    obtain ⟨s, hs⟩ := hx
    intro h
    have := h_step_hyp_48178 s
    rw [h, le_zero_iff, Valuation.zero_iff] at this
    exact hs this
  have h_mem_hyp_2074 : ∀ y ∈ Submodule.span κ (Set.range x), O.valuation y ≤ M := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨s, rfl⟩ := hy; exact h_step_hyp_48178 s
    | zero => rw [map_zero]; exact zero_le'
    | add y z _ _ hy hz => exact O.valuation.map_add_le hy hz
    | smul c y _ hy =>
      rw [Algebra.smul_def, map_mul]
      calc O.valuation (algebraMap κ Φ c) * O.valuation y ≤ 1 * M :=
            mul_le_mul' ((O.valuation_le_one_iff _).mpr (hO c)) hy
        _ = M := one_mul M
  have h_eq_hyp_5400 : (P.support.sup fun β => O.valuation (P.coeff β)) ≤ M :=
    Finset.sup_le fun β _ => h_mem_hyp_2074 _ (hP β)
  have hg := artin_galois_eq_of_mvpoly_poly_lem_312 O ℓ Q
  rw [← hPQ] at hg
  rw [hg] at h_eq_hyp_5400
  have h_step_hyp_9322 : (Q.support.sup fun β => O.valuation (Q.coeff β)) ≤ 1 := by
    have : M * (Q.support.sup fun β => O.valuation (Q.coeff β)) ≤ M * 1 := by rw [mul_one]; exact h_eq_hyp_5400
    calc (Q.support.sup fun β => O.valuation (Q.coeff β))
          = M⁻¹ * (M * Q.support.sup fun β => O.valuation (Q.coeff β)) := (inv_mul_cancel_left₀ prop_fld_1538 _).symm
      _ ≤ M⁻¹ * (M * 1) := by gcongr
      _ = 1 := inv_mul_cancel_left₀ prop_fld_1538 1
  rw [← O.valuation_le_one_iff]
  by_cases hα : α ∈ Q.support
  · exact (Finset.le_sup (f := fun β => O.valuation (Q.coeff β)) hα).trans h_step_hyp_9322
  · rw [show Q.coeff α = 0 from by simpa [mem_support_iff] using hα, map_zero]; exact zero_le'

theorem submodule_mem_lem_138 (j : Φ →ₐ[κ] L) (x : σ → Φ) (lam : σ → L) (y : Φ)
    (hy : y ∈ Submodule.span κ (Set.range x)) :
    j y ∈ Submodule.span (adjoin κ (Set.range lam)) (Set.range (j ∘ x)) := by
  induction hy using Submodule.span_induction with
  | mem y hy => obtain ⟨s, rfl⟩ := hy; exact Submodule.subset_span ⟨s, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact Submodule.add_mem _ hy hz
  | smul c y _ hy =>
    rw [map_smul, ← algebraMap_smul (adjoin κ (Set.range lam)) c (j y)]
    exact Submodule.smul_mem _ _ hy

theorem matrix_linear_eq_zero_of_mvpoly_poly_lem_88 {n : ℕ} (b : Fin n → Φ) (hb : LinearIndependent κ b)
    (r : Fin n → MvPolynomial σ κ) (h : ∑ i, C (b i) * map (algebraMap κ Φ) (r i) = 0) (i : Fin n) :
    r i = 0 := by
  refine MvPolynomial.ext _ _ fun α => ?_
  have h1 := congrArg (fun P => P.coeff α) h
  simp only [coeff_sum, coeff_C_mul, coeff_map] at h1
  have h_eq_hyp_8490 : ∑ x, b x * algebraMap κ Φ ((r x).coeff α) = 0 := by rw [h1]; simp
  have h2 : ∑ i, (r i).coeff α • b i = 0 := by
    rw [← h_eq_hyp_8490]
    exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def, mul_comm]
  simpa using Fintype.linearIndependent_iff.mp hb _ h2 i

theorem matrix_linear_eq_of_mvpoly_poly_lem_554 (lam : σ → L) (μ : σ → adjoin κ (Set.range lam))
    (hμ : ∀ s, (μ s : L) = lam s) (p : MvPolynomial σ κ) :
    ((aeval μ p : adjoin κ (Set.range lam)) : L) = aeval lam p := by
  have h1 := congrArg (fun φ : MvPolynomial σ κ →ₐ[κ] L => φ p) (comp_aeval μ (adjoin κ (Set.range lam)).val)
  simp only [AlgHom.comp_apply] at h1
  rw [show (fun i => (adjoin κ (Set.range lam)).val (μ i)) = lam from funext hμ] at h1
  exact h1

theorem mvpoly_poly_eq_lem_1100 (lam : σ → L) {n : ℕ} (c : Fin n → adjoin κ (Set.range lam)) :
    ∃ β : adjoin κ (Set.range lam), β ≠ 0 ∧ ∃ p : Fin n → MvPolynomial σ κ,
      ∀ i, ((β * c i : adjoin κ (Set.range lam)) : L) = aeval lam (p i) := by
  classical
  have h1 : ∀ i, ∃ r s : MvPolynomial σ κ, aeval lam s ≠ 0 ∧ (c i : L) * aeval lam s = aeval lam r := by
    intro i
    obtain ⟨r, s, hrs⟩ := (mem_adjoin_range_iff κ lam (c i : L)).mp (c i).2
    by_cases hs : aeval lam s = 0
    · refine ⟨0, 1, by simp, ?_⟩
      rw [hrs, hs, div_zero, zero_mul, map_zero]
    · exact ⟨r, s, hs, by rw [hrs, div_mul_cancel₀ _ hs]⟩
  choose r s hs hrs using h1
  let h_step_hyp_10390 : σ → adjoin κ (Set.range lam) := fun t => ⟨lam t, subset_adjoin κ _ ⟨t, rfl⟩⟩
  have e1 : ∀ p, ((aeval h_step_hyp_10390 p : adjoin κ (Set.range lam)) : L) = aeval lam p :=
    matrix_linear_eq_of_mvpoly_poly_lem_554 lam h_step_hyp_10390 (fun _ => rfl)
  refine ⟨∏ i, aeval h_step_hyp_10390 (s i), ?_, fun i => r i * ∏ i' ∈ Finset.univ.erase i, s i', ?_⟩
  · rw [Finset.prod_ne_zero_iff]
    intro i _ h
    apply hs i
    rw [← e1, h]; rfl
  · intro i
    simp only [IntermediateField.coe_mul, IntermediateField.coe_prod, e1, map_mul, map_prod]
    rw [← Finset.mul_prod_erase Finset.univ (fun i' => aeval lam (s i')) (Finset.mem_univ i), ← hrs i]
    ring

theorem finrank_le_of_mvpoly_poly_lem_4 [Unique ι] (h : CoreArithmeticOneNs j.toRingHom π x lam) (hx : ∃ s, x s ≠ 0)
    [FiniteDimensional κ (algebraicClosure κ Φ)] {n : ℕ} (b : Fin n → Φ) (hb : LinearIndependent κ b)
    (hbx : ∀ i, b i ∈ Submodule.span κ (Set.range x)) {m : ℕ} (p : Fin m → Fin n → MvPolynomial σ κ)
    (hc : ∀ g : Fin m → MvPolynomial σ κ, (∀ i, ∑ k, g k * p k i = 0) → ∀ k, g k = 0)
    (hf : ∀ k, ∑ i, aeval lam (p k i) * j (b i) = 0) : m ≤ Module.finrank κ (algebraicClosure κ Φ) := by
  classical
  by_contra hm
  push_neg at hm
  set d := Module.finrank κ (algebraicClosure κ Φ) with hd
  let e := Module.finBasis κ (algebraicClosure κ Φ)
  set ℓ : MvPolynomial σ Φ := ∑ s, X s * C (x s) with hℓ
  let P : Fin m → MvPolynomial σ Φ := fun k => ∑ i, C (b i) * map (algebraMap κ Φ) (p k i)
  have hPe : ∀ k, eval₂ j.toRingHom lam (P k) = 0 := by
    intro k
    simp only [P, eval₂_sum, eval₂_mul, eval₂_C, eval₂_map]
    have hj : j.toRingHom.comp (algebraMap κ Φ) = algebraMap κ L := j.comp_algebraMap
    rw [hj]
    simp only [← aeval_def]
    rw [← hf k]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have log_height_le_lem_26 : ∀ k, ℓ ∣ P k := fun k => (h.card_eq_lem_12 hx (P k)).mp (hPe k)
  choose Q hQ using log_height_le_lem_26
  have h_step_hyp_24792 : ∀ k α, (P k).coeff α ∈ Submodule.span κ (Set.range x) := by
    intro k α
    simp only [P, coeff_sum, coeff_C_mul, coeff_map]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [mul_comm, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (hbx i)
  have h_step_hyp_53610 : ∀ k α, (Q k).coeff α ∈ algebraicClosure κ Φ := fun k α =>
    coeff_mem_of_mvpoly_poly_lem_50 x hx (P k) (Q k) (hQ k) (h_step_hyp_24792 k) α
  let q : Fin m → Fin d → MvPolynomial σ κ := fun k t =>
    ∑ α ∈ (Q k).support, monomial α (e.repr ⟨(Q k).coeff α, h_step_hyp_53610 k α⟩ t)
  have h_step_hyp_29930 : ∀ k, Q k = ∑ t, C ((e t : Φ)) * map (algebraMap κ Φ) (q k t) := by
    intro k
    conv_lhs => rw [(Q k).as_sum]
    simp only [q, map_sum, map_monomial, Finset.mul_sum, C_mul_monomial]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← map_sum (monomial α)]
    congr 1
    have h1 := congrArg (fun y : algebraicClosure κ Φ => (y : Φ)) (e.sum_repr ⟨(Q k).coeff α, h_step_hyp_53610 k α⟩)
    simp only [IntermediateField.coe_sum, IntermediateField.coe_smul, Algebra.smul_def] at h1
    exact h1.symm.trans (Finset.sum_congr rfl fun t _ => mul_comm _ _)
  have hnot : ¬ LinearIndependent (MvPolynomial σ κ) (fun k => (q k : Fin d → MvPolynomial σ κ)) := by
    intro hl
    have := hl.fintype_card_le_finrank
    simp only [Fintype.card_fin, Module.finrank_fin_fun] at this
    omega
  obtain ⟨g, hg, linear_recurrence_eq_lem_476, core_arithmetic_exists_lem_758⟩ := Fintype.not_linearIndependent_iff.mp hnot
  have hgt : ∀ t, ∑ k, g k * q k t = 0 := by
    intro t
    have := congrFun hg t
    simpa [Finset.sum_apply] using this
  have h_step_hyp_18892 : ∑ k, map (algebraMap κ Φ) (g k) * Q k = 0 := by
    have h1 : ∑ k, map (algebraMap κ Φ) (g k) * Q k =
        ∑ t, C ((e t : Φ)) * map (algebraMap κ Φ) (∑ k, g k * q k t) := by
      simp only [h_step_hyp_29930, Finset.mul_sum, map_sum, map_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun k _ => by ring
    rw [h1]
    simp [hgt]
  have h_step_hyp_13988 : ∑ i, C (b i) * map (algebraMap κ Φ) (∑ k, g k * p k i) = 0 := by
    have h1 : ∑ i, C (b i) * map (algebraMap κ Φ) (∑ k, g k * p k i) =
        ∑ k, map (algebraMap κ Φ) (g k) * P k := by
      simp only [P, Finset.mul_sum, map_sum, map_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
    rw [h1]
    have h2 : ∀ k, map (algebraMap κ Φ) (g k) * P k = ℓ * (map (algebraMap κ Φ) (g k) * Q k) := by
      intro k; rw [hQ k]; ring
    simp only [h2, ← Finset.mul_sum, h_step_hyp_18892, mul_zero]
  exact core_arithmetic_exists_lem_758 (hc g (fun i => matrix_linear_eq_zero_of_mvpoly_poly_lem_88 b hb _ h_step_hyp_13988 i) linear_recurrence_eq_lem_476)

theorem finrank_le_of_lin_indep_submodule_lem_2 [Unique ι] (h : CoreArithmeticOneNs j.toRingHom π x lam) (hi : AlgebraicIndependent κ lam)
    (hx : ∃ s, x s ≠ 0) [FiniteDimensional κ (algebraicClosure κ Φ)] {n : ℕ} (b : Fin n → Φ)
    (hb : LinearIndependent κ b) (hbx : ∀ i, b i ∈ Submodule.span κ (Set.range x)) {m : ℕ}
    (c : Fin m → Fin n → adjoin κ (Set.range lam)) (hc : LinearIndependent (adjoin κ (Set.range lam)) c)
    (hf : ∀ k, ∑ i, (c k i : L) * j (b i) = 0) : m ≤ Module.finrank κ (algebraicClosure κ Φ) := by
  classical
  have hden := fun k => mvpoly_poly_eq_lem_1100 lam (c k)
  choose β hβ p hp using hden
  let h_step_hyp_10390 : σ → adjoin κ (Set.range lam) := fun t => ⟨lam t, subset_adjoin κ _ ⟨t, rfl⟩⟩
  have e1 : ∀ r, ((aeval h_step_hyp_10390 r : adjoin κ (Set.range lam)) : L) = aeval lam r :=
    matrix_linear_eq_of_mvpoly_poly_lem_554 lam h_step_hyp_10390 (fun _ => rfl)
  have hc' : LinearIndependent (adjoin κ (Set.range lam)) (fun k i => β k * c k i) := by
    have := hc.units_smul (fun k => Units.mk0 (β k) (hβ k))
    convert this using 1
    funext k i
    simp [Units.smul_def]
  refine finrank_le_of_mvpoly_poly_lem_4 h hx b hb hbx p ?_ ?_
  · intro g hg k
    have hsum : ∑ k, aeval h_step_hyp_10390 (g k) • (fun i => β k * c k i) = 0 := by
      funext i
      apply Subtype.val_injective
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      simp only [IntermediateField.coe_sum, IntermediateField.coe_mul, IntermediateField.coe_zero]
      have h3 : ∀ k, ((aeval h_step_hyp_10390 (g k) : adjoin κ (Set.range lam)) : L) * (β k * c k i : adjoin κ (Set.range lam)) =
          aeval lam (g k * p k i) := by
        intro k; rw [e1, map_mul, ← hp k i]
      simp only [IntermediateField.coe_mul] at h3
      simp only [h3, ← map_sum, hg i, map_zero]
    have h4 := Fintype.linearIndependent_iff.mp hc' _ hsum k
    have h5 : (aeval lam : MvPolynomial σ κ →ₐ[κ] L) (g k) = aeval lam (0 : MvPolynomial σ κ) := by rw [map_zero, ← e1, h4]; rfl
    exact hi h5
  · intro k
    have hk : ∑ i, ((β k * c k i : adjoin κ (Set.range lam)) : L) * j (b i) = 0 := by
      simp only [IntermediateField.coe_mul, mul_assoc, ← Finset.mul_sum, hf k, mul_zero]
    simpa [hp] using hk

theorem CoreArithmeticOneNs.finrank_le_lem [Unique ι] [FiniteDimensional κ (algebraicClosure κ Φ)] (h : CoreArithmeticOneNs j.toRingHom π x lam)
    (hi : AlgebraicIndependent κ lam) (hx : ∃ s, x s ≠ 0) : Module.finrank κ (Submodule.span κ (Set.range x)) ≤
      Module.finrank (adjoin κ (Set.range lam)) (Submodule.span (adjoin κ (Set.range lam)) (Set.range (j ∘ x))) +
        Module.finrank κ (algebraicClosure κ Φ) := by
  classical
  haveI : FiniteDimensional κ (Submodule.span κ (Set.range x)) :=
    FiniteDimensional.span_of_finite κ (Set.finite_range x)
  set n := Module.finrank κ (Submodule.span κ (Set.range x)) with hn
  let bV := Module.finBasis κ (Submodule.span κ (Set.range x))
  let b : Fin n → Φ := fun i => (bV i : Φ)
  have hb : LinearIndependent κ b :=
    bV.linearIndependent.map' (Submodule.span κ (Set.range x)).subtype (Submodule.ker_subtype _)
  let f : (Fin n → adjoin κ (Set.range lam)) →ₗ[adjoin κ (Set.range lam)] L :=
    Fintype.linearCombination (adjoin κ (Set.range lam)) (fun i => j (b i))
  have hrange : LinearMap.range f ≤ Submodule.span (adjoin κ (Set.range lam)) (Set.range (j ∘ x)) := by
    rw [Fintype.range_linearCombination, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact submodule_mem_lem_138 j x lam _ (bV i).2
  have det_exists_lem_30 : Module.finrank (adjoin κ (Set.range lam)) (LinearMap.ker f) ≤
      Module.finrank κ (algebraicClosure κ Φ) := by
    let B := Module.finBasis (adjoin κ (Set.range lam)) (LinearMap.ker f)
    have hB : LinearIndependent (adjoin κ (Set.range lam)) (fun k => (B k : Fin n → adjoin κ (Set.range lam))) :=
      B.linearIndependent.map' (LinearMap.ker f).subtype (Submodule.ker_subtype _)
    have hbx : ∀ i, b i ∈ Submodule.span κ (Set.range x) := fun i => (bV i).2
    have hf : ∀ k, ∑ i, ((B k : Fin n → adjoin κ (Set.range lam)) i : L) * j (b i) = 0 := by
      intro k
      have h1 := (B k).2
      rw [LinearMap.mem_ker, Fintype.linearCombination_apply] at h1
      rw [← h1]
      exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def]; rfl
    exact finrank_le_of_lin_indep_submodule_lem_2 h hi hx b hb hbx (fun k => (B k : Fin n → adjoin κ (Set.range lam))) hB hf
  haveI : FiniteDimensional (adjoin κ (Set.range lam))
      (Submodule.span (adjoin κ (Set.range lam)) (Set.range (j ∘ x))) :=
    FiniteDimensional.span_of_finite _ (Set.finite_range _)
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  have h2 := Submodule.finrank_mono hrange
  rw [Module.finrank_fin_fun] at h1
  omega

open IntermediateField.algebraAdjoinAdjoin in
theorem finrank_card_le_of_lin_indep_submodule_lem {ι' : Type} [Fintype ι'] (U : Submodule (adjoin κ (Set.range lam)) L)
    [FiniteDimensional (adjoin κ (Set.range lam)) U] (v : ι' → L)
    (core_arithmetic_eq_lem_15176 : LinearIndependent (Algebra.adjoin κ (Set.range lam)) v) (hU : ∀ i, v i ∈ U) :
    Fintype.card ι' ≤ Module.finrank (adjoin κ (Set.range lam)) U := by
  have hK : LinearIndependent (adjoin κ (Set.range lam)) v :=
    (LinearIndependent.iff_fractionRing (Algebra.adjoin κ (Set.range lam)) (adjoin κ (Set.range lam))).mp core_arithmetic_eq_lem_15176
  rw [← finrank_span_eq_card hK]
  exact Submodule.finrank_mono (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hU i))

theorem submodule_mem_of_mvpoly_poly_lem (hrel : ∑ s, lam s * j (x s) = 0) (V : Finset Φ) (b : σ) (o : ℕ)
    (R : MvPolynomial σ Φ) (hR : ∀ α, ((∑ s, X s * C (x s)) ^ o * R).coeff α ∈ Submodule.span κ (V : Set Φ)) :
    j (x b) ^ o * eval₂ j.toRingHom lam R ∈ Submodule.span (adjoin κ (Set.range lam)) (V.image j : Set L) := by
  set K := adjoin κ (Set.range lam)
  set U := Submodule.span K (V.image j : Set L)
  let θ : MvPolynomial σ Φ →+* Polynomial L :=
    eval₂Hom (Polynomial.C.comp j.toRingHom) (fun s => Polynomial.C (lam s) + if s = b then Polynomial.X else 0)
  have e1 : ∀ s, (Polynomial.C (lam s) + (if s = b then Polynomial.X else 0)) * Polynomial.C (j (x s)) =
      Polynomial.C (lam s * j (x s)) + if s = b then Polynomial.C (j (x b)) * Polynomial.X else 0 := by
    intro s
    split_ifs with hs
    · subst hs; rw [Polynomial.C_mul]; ring
    · simp [Polynomial.C_mul]
  have h_eq_hyp_5564 : θ (∑ s, X s * C (x s)) = Polynomial.C (j (x b)) * Polynomial.X := by
    simp only [θ, map_sum, map_mul, eval₂Hom_X', eval₂Hom_C, RingHom.coe_comp, Function.comp_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [Finset.sum_congr rfl (fun s _ => e1 s), Finset.sum_add_distrib, Finset.sum_ite_eq',
      ← map_sum, hrel, map_zero, zero_add]
    simp only [Finset.mem_univ, ↓reduceIte]
  have h_ne_zero_hyp_2022 : ∀ R, (θ R).coeff 0 = eval₂ j.toRingHom lam R := by
    intro R
    rw [Polynomial.coeff_zero_eq_eval_zero]
    show (Polynomial.evalRingHom 0).comp θ R = eval₂Hom j.toRingHom lam R
    congr 1
    apply MvPolynomial.ringHom_ext
    · intro a; simp [θ]
    · intro s; simp [θ]; split_ifs <;> simp
  have h_step_hyp_40776 : ∀ P : MvPolynomial σ Φ, (∀ α, P.coeff α ∈ Submodule.span κ (V : Set Φ)) → ∀ n, (θ P).coeff n ∈ U := by
    intro P hP n
    rw [P.as_sum]
    rw [map_sum, Polynomial.finsetSum_coeff]
    refine Submodule.sum_mem _ fun α _ => ?_
    have hm : θ (monomial α (P.coeff α)) = Polynomial.C (j (P.coeff α)) * θ (monomial α 1) := by
      simp only [θ, coe_eval₂Hom, eval₂_monomial, RingHom.coe_comp, Function.comp_apply, map_one, one_mul,
        AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [hm, Polynomial.coeff_C_mul]
    have hl : θ (monomial α 1) ∈ Polynomial.lifts (algebraMap K L) := by
      simp only [θ, coe_eval₂Hom, eval₂_monomial, map_one, one_mul, RingHom.coe_comp, Function.comp_apply]
      refine Subsemiring.prod_mem _ fun s _ => pow_mem (add_mem ?_ ?_) _
      · exact Polynomial.C_mem_lifts (algebraMap K L) ⟨lam s, subset_adjoin _ _ ⟨s, rfl⟩⟩
      · split_ifs
        · exact Polynomial.X_mem_lifts _
        · exact zero_mem _
    obtain ⟨k, hk⟩ := (Polynomial.lifts_iff_coeff_lifts _).mp hl n
    rw [← hk, mul_comm, ← Algebra.smul_def]
    have h1 : j (P.coeff α) ∈ Submodule.span κ (V.image j : Set L) := by
      rw [Finset.coe_image]
      exact Submodule.apply_mem_span_image_of_mem_span j.toLinearMap (hP α)
    exact U.smul_mem k (Submodule.span_le_restrictScalars κ K _ h1)
  have hP := h_step_hyp_40776 _ hR o
  rw [map_mul, map_pow, h_eq_hyp_5564, mul_pow, ← Polynomial.C_pow, mul_assoc, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_pow_mul'] at hP
  simpa only [le_refl, ↓reduceIte, Nat.sub_self, h_ne_zero_hyp_2022] using hP

theorem CoreArithmeticOneNs.mvpoly_poly_ne_zero_of_finrank_lem_2 [Unique ι] (h : CoreArithmeticOneNs j.toRingHom π x lam) (hi : AlgebraicIndependent κ lam) (hx : ∃ s, x s ≠ 0)
    (V : Finset Φ) (m : ℕ) (hm : m * Module.finrank (adjoin κ (Set.range lam))
      (Submodule.span (adjoin κ (Set.range lam)) (V.image j : Set L)) < Module.finrank κ (Submodule.span κ (V : Set Φ))) :
    ∃ P : MvPolynomial σ Φ, P ≠ 0 ∧ ∀ α, ((∑ s, X s * C (x s)) ^ m * P).coeff α ∈ Submodule.span κ (V : Set Φ) := by
  obtain ⟨b, hb⟩ := hx
  have hx' : ∃ s, x s ≠ 0 := ⟨b, hb⟩
  have hrel : ∑ s, lam s * j (x s) = 0 := by
    have := h.rel default
    rw [Finset.filter_true_of_mem (fun s _ => Subsingleton.elim (π s) default)] at this
    simpa using this
  set ℓ : MvPolynomial σ Φ := ∑ s, X s * C (x s) with hℓ
  set W := Submodule.span κ (V : Set Φ) with hW
  set K := adjoin κ (Set.range lam) with hK
  set U := Submodule.span K (V.image j : Set L) with hU
  set r := Module.finrank K U with hr
  set A' := Algebra.adjoin κ (Set.range lam) with hA'
  set e := hi.aevalEquiv with he
  let φ : A' →+* MvPolynomial σ Φ := (MvPolynomial.map (algebraMap κ Φ)).comp (e.symm : A' →+* MvPolynomial σ κ)
  let _ : Module A' (MvPolynomial σ Φ) := Module.compHom _ φ
  have supp_deg_mem_lem : ∀ (a : A') (R : MvPolynomial σ Φ), a • R = φ a * R := fun _ _ => rfl
  have heval : ∀ a : A', eval₂ j.toRingHom lam (φ a) = (a : L) := by
    intro a
    simp only [φ, RingHom.coe_comp, Function.comp_apply, eval₂_map]
    have : j.toRingHom.comp (algebraMap κ Φ) = algebraMap κ L := by
      ext c; simp
    rw [this, ← aeval_def, ← AlgebraicIndependent.algebraMap_aevalEquiv hi]
    simp [e]
  let CoreArithmeticNs2062 : ℕ → Submodule A' (MvPolynomial σ Φ) := fun o =>
    { carrier := {R | ∀ α, (ℓ ^ o * R).coeff α ∈ W}
      add_mem' := by
        intro a c ha hc α
        simpa [mul_add] using add_mem (ha α) (hc α)
      zero_mem' := by intro α; simp
      smul_mem' := by
        intro a R hR α
        rw [supp_deg_mem_lem, mul_left_comm, coeff_mul]
        refine Submodule.sum_mem _ fun p _ => ?_
        simp only [φ, RingHom.coe_comp, Function.comp_apply, coeff_map]
        rw [← Algebra.smul_def]
        exact W.smul_mem _ (hR p.2) }
  have h_step_hyp_568 : ∀ o R, R ∈ CoreArithmeticNs2062 o ↔ ∀ α, (ℓ ^ o * R).coeff α ∈ W := fun _ _ => Iff.rfl
  let ev : MvPolynomial σ Φ →ₗ[A'] L :=
    { toFun := fun R => eval₂ j.toRingHom lam R
      map_add' := fun _ _ => eval₂_add _ _
      map_smul' := fun a R => by
        simp only [RingHom.id_apply]
        rw [supp_deg_mem_lem, eval₂_mul, heval]
        rfl }
  have step : ∀ o, Module.rank A' (CoreArithmeticNs2062 o) ≤ Module.rank A' (CoreArithmeticNs2062 (o + 1)) + r := by
    intro o
    let f := ev ∘ₗ (CoreArithmeticNs2062 o).subtype
    let g : CoreArithmeticNs2062 (o + 1) →ₗ[A'] CoreArithmeticNs2062 o :=
      { toFun := fun R => ⟨ℓ * R.1, by
          rw [h_step_hyp_568]; intro α; rw [← mul_assoc, ← pow_succ]; exact (h_step_hyp_568 _ _).mp R.2 α⟩
        map_add' := fun R S => by ext1; simp [mul_add]
        map_smul' := fun a R => by ext1; simp only [SetLike.val_smul, RingHom.id_apply, supp_deg_mem_lem]; ring }
    have det_exists_lem_30 : LinearMap.ker f ≤ LinearMap.range g := by
      intro R hR
      have h0 : eval₂ j.toRingHom lam R.1 = 0 := hR
      obtain ⟨R', hR'⟩ := (h.card_eq_lem_12 hx' R.1).mp h0
      have hm : R' ∈ CoreArithmeticNs2062 (o + 1) := by
        rw [h_step_hyp_568]; intro α; rw [pow_succ, mul_assoc, ← hR']; exact (h_step_hyp_568 _ _).mp R.2 α
      exact ⟨⟨R', hm⟩, Subtype.ext hR'.symm⟩
    have hrange : Module.rank A' (LinearMap.range f) ≤ r := by
      apply rank_le
      intro s hs
      have hc : j (x b) ^ o ≠ 0 := pow_ne_zero _ ((map_ne_zero j).mpr hb)
      have hinj : LinearMap.ker (LinearMap.mulLeft A' (j (x b) ^ o) ∘ₗ (LinearMap.range f).subtype) = ⊥ := by
        rw [LinearMap.ker_eq_bot]
        exact (mul_right_injective₀ hc).comp Subtype.val_injective
      have core_arithmetic_eq_lem_15176 := hs.map' _ hinj
      rw [← Fintype.card_coe]
      refine finrank_card_le_of_lin_indep_submodule_lem U _ core_arithmetic_eq_lem_15176 ?_
      intro i
      obtain ⟨R, h_poly_hyp_88⟩ := (i : LinearMap.range f).2
      simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype, LinearMap.mulLeft_apply]
      rw [← h_poly_hyp_88]
      exact submodule_mem_of_mvpoly_poly_lem hrel V b o R.1 ((h_step_hyp_568 _ _).mp R.2)
    rw [← LinearMap.rank_range_add_rank_ker f, add_comm]
    exact add_le_add ((Submodule.rank_mono det_exists_lem_30).trans (rank_range_le g)) hrange
  have chain : ∀ n : ℕ, Module.rank A' (CoreArithmeticNs2062 0) ≤ Module.rank A' (CoreArithmeticNs2062 n) + ((n * r : ℕ) : Cardinal) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      calc _ ≤ Module.rank A' (CoreArithmeticNs2062 n) + ((n * r : ℕ) : Cardinal) := ih
        _ ≤ (Module.rank A' (CoreArithmeticNs2062 (n + 1)) + r) + ((n * r : ℕ) : Cardinal) := add_le_add (step n) le_rfl
        _ = _ := by push_cast; ring
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ((Module.finrank κ W : ℕ) : Cardinal) ≤ Module.rank A' (CoreArithmeticNs2062 0) := by
    let combinatoricsGraphDef_180 := Module.finBasis κ W
    have h_eq_hyp_1432 : LinearIndependent κ (fun i => (combinatoricsGraphDef_180 i : Φ)) :=
      combinatoricsGraphDef_180.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
    let v : Fin (Module.finrank κ W) → CoreArithmeticNs2062 0 := fun i => ⟨C (combinatoricsGraphDef_180 i : Φ), by
      rw [h_step_hyp_568]; intro α; rw [pow_zero, one_mul, coeff_C]; split_ifs
      · exact (combinatoricsGraphDef_180 i).2
      · exact zero_mem _⟩
    have core_arithmetic_eq_lem_15176 : LinearIndependent A' v := by
      rw [linearIndependent_iff']
      intro s g hg i hi'
      have hg' : ∑ i ∈ s, φ (g i) * C (combinatoricsGraphDef_180 i : Φ) = 0 := by
        have := congrArg Subtype.val hg
        simpa only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero, v, supp_deg_mem_lem] using this
      have matrix_linear_eq_lem_10524 : ∀ α, ∀ i ∈ s, (e.symm (g i)).coeff α = 0 := by
        intro α
        have h3 : ∑ i ∈ s, (e.symm (g i)).coeff α • (combinatoricsGraphDef_180 i : Φ) = 0 := by
          have h2 := congrArg (fun p => p.coeff α) hg'
          simp only [coeff_sum] at h2
          rw [show (0 : MvPolynomial σ Φ).coeff α = 0 from rfl] at h2
          rw [← h2]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [mul_comm, coeff_C_mul, Algebra.smul_def, mul_comm]
          simp [φ, coeff_map]
        exact linearIndependent_iff'.mp h_eq_hyp_1432 s (fun i => (e.symm (g i)).coeff α) h3
      have : e.symm (g i) = 0 := by ext α; exact matrix_linear_eq_lem_10524 α i hi'
      simpa using this
    simpa using core_arithmetic_eq_lem_15176.cardinal_le_rank
  have hbot : CoreArithmeticNs2062 m ≠ ⊥ := by
    intro polynomial_rings_eq_lem_496
    have h1 := polynomial_rings_le_of_mvpoly_poly_lem_152.trans (chain m)
    rw [polynomial_rings_eq_lem_496, rank_bot, zero_add, Nat.cast_le] at h1
    omega
  obtain ⟨R, hR, h_step_hyp_14068⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  exact ⟨R, h_step_hyp_14068, hR⟩
end

end
end ArtinGaloisNs3042
