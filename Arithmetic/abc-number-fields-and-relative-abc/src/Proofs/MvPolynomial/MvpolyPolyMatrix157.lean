import Proofs.MvPolynomial.MvpolyPolyFinrank22

open MvPolynomial Finsupp
noncomputable section
namespace aux_sym_5167.aux_sym_9444

section Box

variable {φ B : Type} [Fintype φ] [CommRing B] (a : φ → ℕ)

private def finsuppDef_20 (i : (v : φ) → Fin (a v)) : φ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun v => (i v : ℕ)

private lemma aux_eq_lem_7642 (i : (v : φ) → Fin (a v)) (v : φ) : finsuppDef_20 a i v = i v := by
  simp [finsuppDef_20]

private lemma aux_injective_lem_324 : Function.Injective (finsuppDef_20 a) := fun i j h =>
  funext fun v => Fin.ext <| by rw [← aux_eq_lem_7642 a i v, ← aux_eq_lem_7642 a j v, h]

private lemma coeff_sum_eq_lem_40 [DecidableEq φ] (c : ((v : φ) → Fin (a v)) → B)
    (j : (v : φ) → Fin (a v)) :
    (∑ i, monomial (finsuppDef_20 a i) (c i)).coeff (finsuppDef_20 a j) = c j := by
  rw [coeff_sum]
  simp only [coeff_monomial, (aux_injective_lem_324 a).eq_iff]
  simp

private lemma coeff_sum_eq_zero_lem_3 [DecidableEq φ] (c : ((v : φ) → Fin (a v)) → B) {m : φ →₀ ℕ}
    (hm : ¬ ∀ v, m v < a v) : (∑ i, monomial (finsuppDef_20 a i) (c i)).coeff m = 0 := by
  rw [coeff_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [coeff_monomial, ite_eq_right_iff]
  rintro rfl
  exact absurd (fun v => by rw [aux_eq_lem_7642]; exact (i v).isLt) hm

private lemma coeff_sum_eq_of_mvpoly_lem_13 [DecidableEq φ] {R : MvPolynomial φ B}
    (hR : ∀ β ∈ R.support, ∀ v, β v < a v) :
    ∑ i, monomial (finsuppDef_20 a i) (R.coeff (finsuppDef_20 a i)) = R := by
  ext m
  by_cases hm : ∀ v, m v < a v
  · have : m = finsuppDef_20 a fun v => ⟨m v, hm v⟩ := by ext v; rw [aux_eq_lem_7642]
    rw [this, coeff_sum_eq_lem_40]
  · rw [coeff_sum_eq_zero_lem_3 a _ hm]
    exact (MvPolynomial.notMem_support_iff.mp fun h => hm (hR m h)).symm

variable (G : φ → MvPolynomial φ B)

private def mvpolyIdealDef_21 : Prop :=
  ∀ F : MvPolynomial φ B, ∃! R : MvPolynomial φ B,
    (∀ β ∈ R.support, ∀ v, β v < a v) ∧ F - R ∈ Ideal.span (Set.range G)

private lemma ideal_sum_lem [DecidableEq φ] (c : ((v : φ) → Fin (a v)) → B) :
    Fintype.linearCombination B
        (fun i => Ideal.Quotient.mk (Ideal.span (Set.range G)) (monomial (finsuppDef_20 a i) (1 : B))) c =
      Ideal.Quotient.mk _ (∑ i, monomial (finsuppDef_20 a i) (c i)) := by
  rw [Fintype.linearCombination_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, ← Ideal.Quotient.mk_algebraMap, ← map_mul, algebraMap_eq, C_mul_monomial,
      mul_one]

private def auxDef_9489 [DecidableEq φ] (hG : mvpolyIdealDef_21 a G) :
    (((v : φ) → Fin (a v)) → B) ≃ₗ[B] MvPolynomial φ B ⧸ Ideal.span (Set.range G) :=
  LinearEquiv.ofBijective
    (Fintype.linearCombination B fun i => Ideal.Quotient.mk _ (monomial (finsuppDef_20 a i) (1 : B))) <| by
    refine ⟨(injective_iff_map_eq_zero _).mpr fun c hc => ?_, fun y => ?_⟩
    · rw [ideal_sum_lem, Ideal.Quotient.eq_zero_iff_mem] at hc
      have aux_sym_903 : ∀ β ∈ (∑ i, monomial (finsuppDef_20 a i) (c i)).support, ∀ v, β v < a v := fun β hβ => by
        by_contra h
        exact (MvPolynomial.mem_support_iff.mp hβ) (coeff_sum_eq_zero_lem_3 a c h)
      have hP : ∑ i, monomial (finsuppDef_20 a i) (c i) = 0 :=
        (hG _).unique ⟨aux_sym_903, by rw [sub_self]; exact zero_mem _⟩
            ⟨fun β hβ => by simp at hβ, by rwa [sub_zero]⟩
      funext i
      rw [← coeff_sum_eq_lem_40 a c i, hP, Pi.zero_apply]
      rfl
    · obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨R, ⟨hR, h_step_41516⟩, -⟩ := hG F
      exact ⟨fun i => R.coeff (finsuppDef_20 a i), by
        rw [ideal_sum_lem, coeff_sum_eq_of_mvpoly_lem_13 a hR]; exact (Ideal.Quotient.eq.mpr h_step_41516).symm⟩

private lemma ideal_sum_eq_lem [DecidableEq φ] (hG : mvpolyIdealDef_21 a G)
    (c : ((v : φ) → Fin (a v)) → B) :
    auxDef_9489 a G hG c = Ideal.Quotient.mk _ (∑ i, monomial (finsuppDef_20 a i) (c i)) :=
  ideal_sum_lem a G c

private def mvpolyIdealDef_30 [DecidableEq φ] (hG : mvpolyIdealDef_21 a G) :
    Module.Basis ((v : φ) → Fin (a v)) B (MvPolynomial φ B ⧸ Ideal.span (Set.range G)) :=
  Module.Basis.ofEquivFun (auxDef_9489 a G hG).symm

private lemma ideal_eq_lem_46 [DecidableEq φ] (hG : mvpolyIdealDef_21 a G)
    (i : (v : φ) → Fin (a v)) :
    mvpolyIdealDef_30 a G hG i = Ideal.Quotient.mk _ (monomial (finsuppDef_20 a i) (1 : B)) := by
  simp only [mvpolyIdealDef_30, Module.Basis.coe_ofEquivFun, LinearEquiv.symm_symm]
  rw [ideal_sum_eq_lem]
  congr 1
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, map_zero]) (by simp),
      Pi.single_eq_same]

private lemma ideal_coeff_of_mvpoly_lem [DecidableEq φ] (hG : mvpolyIdealDef_21 a G) {F R : MvPolynomial φ B}
    (hR : ∀ β ∈ R.support, ∀ v, β v < a v) (h_step_41516 : F - R ∈ Ideal.span (Set.range G))
    (i : (v : φ) → Fin (a v)) :
    (mvpolyIdealDef_30 a G hG).repr (Ideal.Quotient.mk (Ideal.span (Set.range G)) F) i =
        R.coeff (finsuppDef_20 a i) := by
  have : Ideal.Quotient.mk (Ideal.span (Set.range G)) F =
      auxDef_9489 a G hG (fun i : (v : φ) → Fin (a v) => R.coeff (finsuppDef_20 a i)) := by
    rw [ideal_sum_eq_lem, coeff_sum_eq_of_mvpoly_lem_13 a hR]
    exact Ideal.Quotient.eq.mpr h_step_41516
  rw [mvpolyIdealDef_30, Module.Basis.ofEquivFun_repr_apply, this, LinearEquiv.symm_apply_apply]

end Box

section Weight

variable {σ K : Type} [Field K] (w : σ → ℕ)

private def AuxNs6781 (c y : ℕ) (P : Polynomial (MvPolynomial σ K)) : Prop :=
  ∀ i, ∀ m ∈ (P.coeff i).support, weight w m + c ≤ y

private lemma AuxNs6781.aux_sym_256 (c y : ℕ) :
    AuxNs6781 w c y (0 : Polynomial (MvPolynomial σ K)) := by
  intro i m hm
  simp at hm

private lemma AuxNs6781.aux_sym_62 : AuxNs6781 w 0 0 (1 : Polynomial (MvPolynomial σ K)) := by
  intro i m hm
  rw [Polynomial.coeff_one] at hm
  split_ifs at hm <;> simp_all

variable {w}

private lemma AuxNs6781.add {c y : ℕ} {P Q : Polynomial (MvPolynomial σ K)}
    (hP : AuxNs6781 w c y P)
    (hQ : AuxNs6781 w c y Q) : AuxNs6781 w c y (P + Q) := by
  classical
  intro i m hm
  rw [Polynomial.coeff_add] at hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  exacts [hP i m h, hQ i m h]

private lemma AuxNs6781.mul {c₁ c₂ y₁ y₂ : ℕ} {P Q : Polynomial (MvPolynomial σ K)}
    (hP : AuxNs6781 w c₁ y₁ P) (hQ : AuxNs6781 w c₂ y₂ Q) :
        AuxNs6781 w (c₁ + c₂) (y₁ + y₂) (P * Q) := by
  classical
  intro i m hm
  rw [Polynomial.coeff_mul] at hm
  obtain ⟨x, -, hx⟩ := Finset.mem_biUnion.mp (support_sum hm)
  obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Finset.mem_add.mp (support_mul _ _ hx)
  have h₁ := hP x.1 m₁ hm₁
  have h₂ := hQ x.2 m₂ hm₂
  rw [map_add]
  omega

private lemma AuxNs6781.aux_lem_349 {c y : ℕ} {P : Polynomial (MvPolynomial σ K)} (s : ℤˣ)
    (hP : AuxNs6781 w c y P) : AuxNs6781 w c y (s • P) := by
  intro i m hm
  rw [Units.smul_def, Polynomial.coeff_smul] at hm
  exact hP i m (MvPolynomial.support_smul hm)

private lemma AuxNs6781.aux_sym_39 {ι : Type} (s : Finset ι) {c y : ℕ}
    {P : ι → Polynomial (MvPolynomial σ K)}
    (h : ∀ j ∈ s, AuxNs6781 w c y (P j)) : AuxNs6781 w c y (∑ j ∈ s, P j) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact AuxNs6781.aux_sym_256 w c y
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j s)).add (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

private lemma AuxNs6781.aux_decl_100 {ι : Type} (s : Finset ι) {c y : ι → ℕ}
    {P : ι → Polynomial (MvPolynomial σ K)}
    (h : ∀ j ∈ s, AuxNs6781 w (c j) (y j) (P j)) :
    AuxNs6781 w (∑ j ∈ s, c j) (∑ j ∈ s, y j) (∏ j ∈ s, P j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using AuxNs6781.aux_sym_62 w
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, Finset.prod_insert hj]
    exact (h j (Finset.mem_insert_self j s)).mul (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

end Weight

section Shift

variable {σ φ K : Type} [Field K]

private lemma poly_coeff_eq_of_mvpoly_lem_14 (τ : MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial σ K))
    (Q : MvPolynomial σ K)
    (β : φ →₀ ℕ) : (aux_sym_4232 τ Q).coeff β = Polynomial.C ((τ Q).coeff β) * Polynomial.X := by
  rw [aux_sym_4232, coeff_C_mul, coeff_map, mul_comm]

private lemma coeff_mem_of_mvpoly_alg_hom_lem {τ : MvPolynomial σ K →ₐ[K] MvPolynomial φ (MvPolynomial σ K)}
    {Q : MvPolynomial σ K} {β : φ →₀ ℕ} {i : ℕ} {m : σ →₀ ℕ}
    (hm : m ∈ (((aux_sym_4232 τ Q).coeff β).coeff i).support) : m ∈ ((τ Q).coeff β).support := by
  rw [poly_coeff_eq_of_mvpoly_lem_14, Polynomial.coeff_C_mul_X] at hm
  split_ifs at hm
  · exact hm
  · simp at hm

end Shift

theorem aux_lem_22369 : auxDef_3495 := by
  intro hU hW hD hM σ φ K _ _ _ _ w f τ U a γ g δ J hF hδ aux_sym_5952
  classical
  obtain ⟨f₀, hf₀, h, M, hh, hlc, h_step_12019, h_step_19325⟩ := hM σ φ K w f τ U a γ g hF
  let G : φ → MvPolynomial φ (Polynomial (MvPolynomial σ K)) := fun v => X v ^ a v + aux_sym_4232 τ (h v)
  have hwt : ∀ Q ∈ U, ∀ β i, ∀ m ∈ (((aux_sym_4232 τ Q).coeff β).coeff i).support,
      weight w m + weight (w ∘ f) β ≤ γ :=
    fun Q hQ β i m hm => hF.shift.total Q γ (hF.aux_sym_4555 Q hQ) β m (coeff_mem_of_mvpoly_alg_hom_lem hm)
  have h_step_17762 : mvpolyDef_264 (w ∘ f) a g G := by
    refine ⟨(Nat.zero_le γ).trans_lt hF.lt, fun v => ⟨hF.box v, fun β hβ => ?_⟩⟩
    have aux_sym_8036 : (aux_sym_4232 τ (h v)).coeff β ≠ 0 := by
      simpa only [G, add_sub_cancel_left, MvPolynomial.mem_support_iff] using hβ
    obtain ⟨i, hi⟩ : ∃ i, ((aux_sym_4232 τ (h v)).coeff β).coeff i ≠ 0 := by
      by_contra hc
      exact aux_sym_8036 (Polynomial.ext fun n => by rw [not_exists_not.mp hc n, Polynomial.coeff_zero])
    obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp hi
    have := hwt _ (hh v) β i m (MvPolynomial.mem_support_iff.mpr hm)
    exact (le_add_self.trans this).trans_lt hF.lt
  have h_step_4985 : ∀ v, mvpolyPolyCoeffDef_19 w (w ∘ f) (G v) g := by
    intro v β i m hm
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Polynomial.coeff_add] at hm
    rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with hX | hX
    · rw [coeff_X_pow] at hX
      split_ifs at hX with hβ
      · subst hβ
        rw [Polynomial.coeff_one] at hX
        split_ifs at hX
        · rw [MvPolynomial.support_one, Finset.mem_singleton] at hX
          rw [hX, map_zero, zero_add, weight_single, smul_eq_mul, Function.comp_apply, hF.box v]
        · simp at hX
      · simp at hX
    · exact (hwt _ (hh v) β i m hX).trans hF.lt.le
  have hG : mvpolyIdealDef_21 a G := hU φ _ (w ∘ f) a g G h_step_17762
  let g₀ := aux_sym_4232 τ f₀
  have h_step_9403 : ∀ i : (v : φ) → Fin (a v), mvpolyPolyCoeffDef_19 w (w ∘ f) (g₀ * monomial (finsuppDef_20 a i) 1)
      (γ + weight (w ∘ f) (finsuppDef_20 a i)) := by
    intro i β j m hm
    rw [coeff_mul_monomial'] at hm
    split_ifs at hm with hle
    · rw [mul_one] at hm
      have h₁ := hwt f₀ hf₀ _ j m hm
      have h₂ : weight (w ∘ f) β = weight (w ∘ f) (β - finsuppDef_20 a i) + weight (w ∘ f)
          (finsuppDef_20 a i) := by
        rw [← map_add, tsub_add_cancel_of_le hle]
      omega
    · simp at hm
  choose R h_step_46937 h_step_26250 h_step_38055 using fun i : (v : φ) → Fin (a v) =>
    hW σ φ K w (w ∘ f) a g _ G (g₀ * monomial (finsuppDef_20 a i) 1) h_step_17762 h_step_4985 (h_step_9403 i)
  let N := Algebra.norm (Polynomial (MvPolynomial σ K))
      (Ideal.Quotient.mk (Ideal.span (Set.range G)) g₀)
  have hentry : ∀ i' i, Algebra.leftMulMatrix (mvpolyIdealDef_30 a G hG) (Ideal.Quotient.mk _ g₀) i' i =
      (R i).coeff (finsuppDef_20 a i') := by
    intro i' i
    rw [Algebra.leftMulMatrix_eq_repr_mul, ideal_eq_lem_46, ← map_mul,
        ideal_coeff_of_mvpoly_lem a G hG (h_step_46937 i) (h_step_26250 i)]
  have aux_sym_6395 : N = ∑ π : Equiv.Perm ((v : φ) → Fin (a v)),
      Equiv.Perm.sign π • ∏ i, (R i).coeff (finsuppDef_20 a (π i)) := by
    simp only [N, Algebra.norm_eq_matrix_det (mvpolyIdealDef_30 a G hG), Matrix.det_apply, hentry]
  obtain ⟨q, z, hz, h_step_35176⟩ := Ideal.mem_span_insert.mp h_step_19325
  have aux_sym_5406 : M ^ Fintype.card ((v : φ) → Fin (a v)) =
      Algebra.norm (Polynomial (MvPolynomial σ K))
          (Ideal.Quotient.mk (Ideal.span (Set.range G)) q) * N := by
    rw [← Algebra.norm_algebraMap_of_basis (mvpolyIdealDef_30 a G hG), ← map_mul]
    congr 1
    rw [IsScalarTower.algebraMap_apply _ (MvPolynomial φ (Polynomial (MvPolynomial σ K))) _,
      Ideal.Quotient.algebraMap_eq, MvPolynomial.algebraMap_eq, h_step_35176, map_add, map_mul,
      Ideal.Quotient.eq_zero_iff_mem.mpr hz, add_zero]
  have h_step_14077 : M.leadingCoeff ^ Fintype.card ((v : φ) → Fin (a v)) =
      (Algebra.norm (Polynomial (MvPolynomial σ K))
          (Ideal.Quotient.mk (Ideal.span (Set.range G)) q)).leadingCoeff *
        N.leadingCoeff := by
    rw [← Polynomial.leadingCoeff_pow, aux_sym_5406, Polynomial.leadingCoeff_mul]
  have aux_sym_8036 : M.leadingCoeff ^ Fintype.card ((v : φ) → Fin (a v)) ≠ 0 := pow_ne_zero _ hlc
  have h_step_12408 : N.leadingCoeff ≠ 0 := fun h0 => aux_sym_8036 (by rw [h_step_14077, h0, mul_zero])
  have hRS : N.leadingCoeff ∈ supported K (Set.range f)ᶜ :=
    hD σ K _ _ _ aux_sym_8036 (Subalgebra.pow_mem _ h_step_12019 _) (Dvd.intro_left _ h_step_14077.symm)
  let J' : Ideal (Polynomial (MvPolynomial σ K)) := J.map Polynomial.C
  let I : Ideal (MvPolynomial φ (Polynomial (MvPolynomial σ K))) :=
    { carrier := {F | ∀ β, weight (w ∘ f) β ≤ δ → F.coeff β ∈ J'}
      add_mem' := fun hF hG β hβ => by rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; exact
                                         J'.add_mem (hF β hβ) (hG β hβ)
      zero_mem' := fun β _ => by simp
      smul_mem' := fun c F hF β hβ => by
        rw [smul_eq_mul, coeff_mul]
        refine J'.sum_mem fun x hx => J'.mul_mem_left _ (hF _ ?_)
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        calc weight (w ∘ f) x.2 ≤ weight (w ∘ f) x.1 + weight (w ∘ f) x.2 := Nat.le_add_left _ _
          _ = weight (w ∘ f) β := by rw [← map_add, hx]
          _ ≤ δ := hβ }
  have h_step_1344 : ∀ Q ∈ U, aux_sym_4232 τ Q ∈ I := fun Q hQ β hβ => by
    rw [poly_coeff_eq_of_mvpoly_lem_14]
    exact J'.mul_mem_right _ (Ideal.mem_map_of_mem _ (aux_sym_5952 Q hQ β hβ))
  have h_step_37741 : ∀ v, G v ∈ I := fun v β hβ => by
    have aux_sym_8036 : Finsupp.single v (a v) ≠ β := by
      rintro rfl
      rw [weight_single, smul_eq_mul, Function.comp_apply, hF.box v] at hβ
      omega
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X_pow]
    simp only [aux_sym_8036, ite_false, zero_add]
    exact h_step_1344 _ (hh v) β hβ
  have h_step_26873 : Ideal.span (Set.range G) ≤ I := Ideal.span_le.mpr (by rintro _ ⟨v, rfl⟩; exact h_step_37741 v)
  have aux_sym_8976 : ∀ i' i, weight (w ∘ f) (finsuppDef_20 a i') ≤ δ → (R i).coeff (finsuppDef_20 a i') ∈ J' := by
    intro i' i hi'
    have h₁ : g₀ * monomial (finsuppDef_20 a i) 1 ∈ I := I.mul_mem_right _ (h_step_1344 f₀ hf₀)
    have h₂ := I.sub_mem h₁ (h_step_26873 (h_step_26250 i))
    rw [sub_sub_cancel] at h₂
    exact h₂ _ hi'
  let L := Finset.univ.filter fun i : (v : φ) → Fin (a v) => weight (w ∘ f) (finsuppDef_20 a i) ≤ δ
  have h_step_18732 : N ∈ J' ^ L.card := by
    rw [aux_sym_6395]
    refine Ideal.sum_mem _ fun π _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
    refine Ideal.mul_mem_left _ _ ?_
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ fun i =>
        weight (w ∘ f) (finsuppDef_20 a (π i)) ≤ δ]
    refine Ideal.mul_mem_right _ _ ?_
    have hc : (Finset.univ.filter fun i => weight (w ∘ f) (finsuppDef_20 a (π i)) ≤ δ).card = L.card :=
      Finset.card_bij (fun i _ => π i) (by simp [L]) (fun _ _ _ _ h => π.injective h)
        (fun j hj => ⟨π.symm j, by simpa [L] using hj, by simp⟩)
    rw [← hc, ← Finset.prod_const]
    exact Ideal.prod_mem_prod fun i hi => aux_sym_8976 _ _ (Finset.mem_filter.mp hi).2
  have h_step_45480 : N.leadingCoeff ∈ J ^ L.card := by
    have : N ∈ (J ^ L.card).map Polynomial.C := by rw [Ideal.map_pow]; exact h_step_18732
    exact Ideal.mem_map_C_iff.mp this _
  have hρ : {β : φ →₀ ℕ | weight (w ∘ f) β ≤ δ}.ncard = L.card := by
    rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ (aux_injective_lem_324 a)]
    congr 1
    ext β
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.coe_filter, Finset.mem_univ, true_and, L]
    constructor
    · intro hβ
      have hlt : ∀ v, β v < a v := fun v => by
        have h₁ : β v * w (f v) ≤ weight (w ∘ f) β := by
          have := Finset.single_le_sum (f := fun v => β v • (w ∘ f) v) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ v)
          simpa [weight_eq_sum] using this
        have h₂ := hF.box v
        by_contra hc
        have := Nat.mul_le_mul_right (w (f v)) (not_lt.mp hc)
        linarith
      refine ⟨fun v => ⟨β v, hlt v⟩, ?_, ?_⟩
      · have : (finsuppDef_20 a fun v => ⟨β v, hlt v⟩) = β := by ext v; rw [aux_eq_lem_7642]
        rwa [this]
      · ext v; rw [aux_eq_lem_7642]
    · rintro ⟨i, hi, rfl⟩
      exact hi
  have h_step_12667 : AuxNs6781 w (∑ i, weight (w ∘ f) (finsuppDef_20 a i))
      (Fintype.card ((v : φ) → Fin (a v)) * γ + ∑ i, weight (w ∘ f) (finsuppDef_20 a i)) N := by
    rw [aux_sym_6395]
    refine AuxNs6781.aux_sym_39 _ fun π _ => AuxNs6781.aux_lem_349 _ ?_
    have := AuxNs6781.aux_decl_100 Finset.univ (c := fun i => weight (w ∘ f) (finsuppDef_20 a (π i)))
      (y := fun i => γ + weight (w ∘ f) (finsuppDef_20 a i)) fun i _ => fun j m hm => h_step_38055 i _ j m hm
    rwa [Equiv.sum_comp π (fun i => weight (w ∘ f) (finsuppDef_20 a i)), Finset.sum_add_distrib,
        Finset.sum_const,
      Finset.card_univ, smul_eq_mul] at this
  have hcard : Fintype.card ((v : φ) → Fin (a v)) = ∏ v, a v := by simp [Fintype.card_pi]
  refine ⟨N.leadingCoeff, h_step_12408, hRS, by rw [hρ]; exact h_step_45480, fun m hm => ?_⟩
  have := Nat.le_of_add_le_add_right (h_step_12667 N.natDegree m hm)
  rwa [hcard, mul_comm] at this

end aux_sym_5167.aux_sym_9444
