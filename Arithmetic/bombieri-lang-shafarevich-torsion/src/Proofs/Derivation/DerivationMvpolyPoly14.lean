module
public import Proofs.Measure.MeasureDerivationMatrixEq
public import Proofs.Matrix.MatrixComplexTendstoNeZero
import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open Matrix Complex

variable {g : ℕ}

open aux_sym_5167.AuxStruct51 aux_sym_5167.AuxNs256

open scoped ContDiff

private def complexDef_160 (i : optionDef_54 g) (r : ℂ) (x : optionDef_54 g → ℂ) : optionDef_54 g → ℂ :=
  fun k => (if k = i then r else 1) * x k

private theorem complex_lem_284 (i : optionDef_54 g) (r : ℂ) : ContDiff ℂ ∞ (complexDef_160 i r) := by
  refine contDiff_pi.2 fun k => ?_
  unfold complexDef_160
  fun_prop

private theorem of_complex_lem_39 {i : optionDef_54 g} (hi : ∀ p, i ≠ .inl (some p)) (r : ℂ) :
    Set.MapsTo (complexDef_160 i r) (complexDef_120 g) (complexDef_120 g) := by
  intro x hx
  have h : matrixDef_67 (fun s => complexDef_160 i r x (.inl s)) = matrixDef_67 fun s => x (.inl s) := by
    simp only [matrixDef_67, complexDef_160]
    congr 1
    funext p
    rw [ite_eq_right_of_eq_false _ _ (eq_false (hi p).symm), one_mul]
  show AuxNs1421 (matrixDef_67 _)
  rw [h]
  exact hx

private def algHomComplexDef_15 (i : optionDef_54 g) (hi : ∀ p, i ≠ .inl (some p)) (r : ℂ) :
    auxDef_10433 g →ₐ[ℂ] auxDef_10433 g :=
  AuxNs6910.aux_decl_258 (complexDef_160 i r) (complex_lem_284 i r).contDiffOn (of_complex_lem_39 hi r)

private theorem eq_of_complex_lem_672 (i : optionDef_54 g) {r : ℂ} (hr : r ≠ 0) (x : optionDef_54 g → ℂ) :
    complexDef_160 i r (complexDef_160 i r⁻¹ x) = x := by
  funext k
  simp only [complexDef_160]
  split_ifs
  · exact mul_inv_cancel_left₀ hr (x k)
  · rw [one_mul, one_mul]

private theorem injective_of_complex_lem_9 {i : optionDef_54 g} (hi : ∀ p, i ≠ .inl (some p)) {r : ℂ} (hr : r ≠ 0) :
    Function.Injective (algHomComplexDef_15 i hi r) := by
  intro f f' h
  refine Subtype.ext (funext fun x => ?_)
  have h1 : f.1 ⟨complexDef_160 i r (complexDef_160 i r⁻¹ x), of_complex_lem_39 hi r (of_complex_lem_39 hi r⁻¹ x.2)⟩ =
      f'.1 ⟨complexDef_160 i r (complexDef_160 i r⁻¹ x), of_complex_lem_39 hi r (of_complex_lem_39 hi r⁻¹ x.2)⟩ :=
    congrArg (fun f : auxDef_10433 g => f.1 ⟨complexDef_160 i r⁻¹ x, of_complex_lem_39 hi r⁻¹ x.2⟩) h
  have hx : (⟨complexDef_160 i r (complexDef_160 i r⁻¹ x), of_complex_lem_39 hi r (of_complex_lem_39 hi r⁻¹ x.2)⟩ :
      complexDef_120 g) = x := Subtype.ext (eq_of_complex_lem_672 i hr x)
  rwa [hx] at h1

private def auxDef_548 (φ : auxDef_10433 g →+* auxDef_10433 g) (hφ : Function.Injective φ) :
    auxDef_9557 g →+* auxDef_9557 g :=
  IsFractionRing.lift (g := (algebraMap (auxDef_10433 g) (auxDef_9557 g)).comp φ)
    ((IsFractionRing.injective _ _).comp hφ)

private theorem alg_hom_lem_204 (φ : auxDef_10433 g →+* auxDef_10433 g) (hφ : Function.Injective φ)
    (f : auxDef_10433 g) : auxDef_548 φ hφ (algebraMap _ _ f) = algebraMap _ _ (φ f) :=
  IsFractionRing.lift_algebraMap _ _

private theorem alg_hom_eq_lem_39 (F : aux_sym_765 g) :
    algHomComplexDef_19 g F = algebraMap (auxDef_10433 g) (auxDef_9557 g) (algHomComplexDef_21 g F) := rfl

private theorem alg_hom_eq_lem_377 (F : aux_sym_765 g) :
    localizationRingHomDef_4 g (algebraMap _ _ F) = algHomComplexDef_19 g F :=
  IsFractionRing.lift_algebraMap _ _

private theorem eq_of_localization_ring_hom_lem (φ : auxDef_10433 g →+* auxDef_10433 g) (hφ : Function.Injective φ)
    (h : ∀ F, φ (algHomComplexDef_21 g F) = algHomComplexDef_21 g F) (x : FractionRing (aux_sym_765 g)) :
    auxDef_548 φ hφ (localizationRingHomDef_4 g x) = localizationRingHomDef_4 g x := by
  have : (auxDef_548 φ hφ).comp (localizationRingHomDef_4 g) = localizationRingHomDef_4 g :=
    IsFractionRing.ringHom_ext (A := aux_sym_765 g) fun F => by
      rw [RingHom.comp_apply, alg_hom_eq_lem_377, alg_hom_eq_lem_39, alg_hom_lem_204, h]
  exact congrArg (fun ψ : FractionRing (aux_sym_765 g) →+* auxDef_9557 g => ψ x) this

private theorem eq_of_derivation_ring_hom_lem_9 {K : Type} [Field K] [Algebra ℂ K] (D : Derivation ℂ K K) (σ : K →+* K)
    {A B : K} (hB : B ≠ 0) (hA : σ (D A) = D (σ A)) (hB' : σ (D B) = D (σ B)) :
    σ (D (A / B)) = D (σ (A / B)) := by
  have key : ∀ {A B : K}, B ≠ 0 → D (A / B) * B = D A - A / B * D B := by
    intro A B hB
    have h1 : D (A / B * B) = A / B * D B + B * D (A / B) := D.leibniz (A / B) B
    rw [div_mul_cancel₀ _ hB] at h1
    rw [h1]
    ring
  have h_step_31218 : σ B ≠ 0 := (map_ne_zero σ).2 hB
  apply mul_right_cancel₀ h_step_31218
  rw [map_div₀ σ A B, key h_step_31218, ← map_mul σ, key hB, map_sub, map_mul, map_div₀ σ A B, hA, hB']

private theorem eq_of_ring_hom_lem_310 (φ : auxDef_10433 g →+* auxDef_10433 g) (hφ : Function.Injective φ)
    (j : Fin g) (h : ∀ f, φ (aux_sym_7453 j f) = aux_sym_7453 j (φ f)) (x : auxDef_9557 g) :
    auxDef_548 φ hφ (derivationComplexDef_9 j x) = derivationComplexDef_9 j (auxDef_548 φ hφ x) := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := auxDef_10433 g) x
  have hD : ∀ f, derivationComplexDef_9 j (algebraMap (auxDef_10433 g) (auxDef_9557 g) f) =
      algebraMap _ _ (aux_sym_7453 j f) := alg_hom_lem_183 j
  have hc : ∀ f, auxDef_548 φ hφ (derivationComplexDef_9 j (algebraMap (auxDef_10433 g) (auxDef_9557 g) f)) =
      derivationComplexDef_9 j (auxDef_548 φ hφ (algebraMap _ _ f)) := by
    intro f
    rw [hD, alg_hom_lem_204, alg_hom_lem_204, h, hD]
  exact eq_of_derivation_ring_hom_lem_9 _ _ (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb) (hc a) (hc b)

private theorem eq_of_complex_lem_1020 (hi : ∀ p, (.inr none : optionDef_54 g) ≠ .inl (some p)) (r : ℂ)
    (F : aux_sym_765 g) : algHomComplexDef_15 (.inr none) hi r (algHomComplexDef_21 g F) = algHomComplexDef_21 g F := by
  refine Subtype.ext (funext fun x => ?_)
  show F.1 ⟨_, _⟩ = F.1 ⟨_, _⟩
  refine congrArg F.1 (Subtype.ext (funext fun s => ?_))
  show complexDef_160 (.inr none) r x.1 (.inl s) = x.1 (.inl s)
  simp [complexDef_160]

private theorem alg_hom_complex_eq_lem_3 (hi : ∀ p, (.inr none : optionDef_54 g) ≠ .inl (some p))
    (r : ℂ) (M : ℕ) (c : aux_sym_10374 g M) :
    algHomComplexDef_15 (.inr none) hi r (auxDef_6720 M c) = algebraMap ℂ _ r * auxDef_6720 M c := by
  refine Subtype.ext (funext fun x => ?_)
  show complexDef_160 (.inr none) r x.1 (.inr none) *
      matrixComplexMultisetDef_6 0 M (matrixDef_67 fun s => complexDef_160 (.inr none) r x.1 (.inl s))
        ((1 : ℂ) • fun j => complexDef_160 (.inr none) r x.1 (.inr (some j))) c =
    r * (x.1 (.inr none) * matrixComplexMultisetDef_6 0 M (matrixDef_67 fun s => x.1 (.inl s))
        ((1 : ℂ) • fun j => x.1 (.inr (some j))) c)
  simp only [complexDef_160]
  simp
  ring

private theorem eq_of_complex_lem_69 (hi : ∀ p, (.inl none : optionDef_54 g) ≠ .inl (some p))
    (r : ℂ) (M : ℕ) (c : aux_sym_10374 g M) :
    algHomComplexDef_15 (.inl none) hi r (auxDef_6720 M c) = auxDef_6720 M c := by
  refine Subtype.ext (funext fun x => ?_)
  show complexDef_160 (.inl none) r x.1 (.inr none) *
      matrixComplexMultisetDef_6 0 M (matrixDef_67 fun s => complexDef_160 (.inl none) r x.1 (.inl s))
        ((1 : ℂ) • fun j => complexDef_160 (.inl none) r x.1 (.inr (some j))) c =
    x.1 (.inr none) * matrixComplexMultisetDef_6 0 M (matrixDef_67 fun s => x.1 (.inl s))
        ((1 : ℂ) • fun j => x.1 (.inr (some j))) c
  simp [complexDef_160, matrixDef_67]

private theorem alg_hom_complex_eq_lem_17 (hi : ∀ p, (.inl none : optionDef_54 g) ≠ .inl (some p)) (r : ℂ)
    {d : ℕ} {F : aux_sym_765 g} (hF : AuxNs6355 d F) :
    algHomComplexDef_15 (.inl none) hi r (algHomComplexDef_21 g F) = algebraMap ℂ _ (r ^ d) * algHomComplexDef_21 g F := by
  obtain ⟨f, hf⟩ := hF
  refine Subtype.ext (funext fun x => ?_)
  show F.1 ⟨fun s => complexDef_160 (.inl none) r x.1 (.inl s), _⟩ = r ^ d * F.1 ⟨fun s => x.1 (.inl s), x.2⟩
  rw [hf, hf]
  simp [complexDef_160, matrixDef_67, mul_pow]
  ring

private theorem eq_of_complex_lem_178 (hi : ∀ p, (.inl none : optionDef_54 g) ≠ .inl (some p))
    (r : ℂ) (j : Fin g) (f : auxDef_10433 g) :
    algHomComplexDef_15 (.inl none) hi r (aux_sym_7453 j f) = aux_sym_7453 j (algHomComplexDef_15 (.inl none) hi r f) := by
  refine Subtype.ext (funext fun x => ?_)
  set v : optionDef_54 g → ℂ := Pi.single (.inr (some j)) 1 with aux_sym_6589
  have aux_sym_8385 : ∀ u : ℂ, complexDef_160 (.inl none) r (x.1 + u • v) = complexDef_160 (.inl none) r x.1 + u • v := by
    intro u
    funext k
    simp only [complexDef_160, Pi.add_apply, Pi.smul_apply, smul_eq_mul, aux_sym_6589]
    split_ifs with hk
    · subst hk
      simp
    · ring
  have hm := of_complex_lem_39 hi r x.2
  have hd : (AuxNs6910.derivation_aux_2 (complexDef_120 g) v (algHomComplexDef_15 (.inl none) hi r f)).1 x =
      (AuxNs6910.derivation_aux_2 (complexDef_120 g) v f).1 ⟨complexDef_160 (.inl none) r x.1, hm⟩ := by
    refine AuxNs6910.eq_of_complex_deriv_lem_18 _ _
      (F := fun y => AuxNs6910.aux_sym_383 f (complexDef_160 (.inl none) r y))
      (fun y => (AuxNs6910.aux_eq_lem_12587 f _).symm) x ?_
    rw [AuxNs6910.aux_eq_lem_3718]
    simp only [aux_sym_8385]
    have hl : HasDerivAt (fun u : ℂ => complexDef_160 (.inl none) r x.1 + u • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add (complexDef_160 (.inl none) r x.1)
    have hF : HasFDerivAt (AuxNs6910.aux_sym_383 f) (fderiv ℂ (AuxNs6910.aux_sym_383 f) (complexDef_160 (.inl none) r x.1))
        (complexDef_160 (.inl none) r x.1 + (0 : ℂ) • v) := by
      simpa using (AuxNs6910.complex_deriv_lem_153 f hm).hasFDerivAt
    exact hF.comp_hasDerivAt (0 : ℂ) hl
  show (2 * Real.pi * I : ℂ)⁻¹ * (AuxNs6910.derivation_aux_2 (complexDef_120 g) v f).1 ⟨_, hm⟩ =
    (2 * Real.pi * I : ℂ)⁻¹ * (AuxNs6910.derivation_aux_2 (complexDef_120 g) v (algHomComplexDef_15 (.inl none) hi r f)).1 x
  rw [hd]


private theorem aeval_lem_22 {ι R S : Type} [CommRing R] [CommRing S] [Algebra R S]
    {H : MvPolynomial ι R} {m : ℕ} (hH : H.IsHomogeneous m) (c : S) (y : ι → S) :
    MvPolynomial.aeval (fun a => c * y a) H = c ^ m * MvPolynomial.aeval y H := by
  conv_lhs => rw [H.as_sum]
  conv_rhs => rw [H.as_sum]
  simp only [map_sum, Finset.mul_sum, MvPolynomial.aeval_monomial]
  refine Finset.sum_congr rfl fun d hd => ?_
  have aux_sym_8921 : (∑ i ∈ d.support, d i) = m := by
    have h := hH (MvPolynomial.mem_support_iff.1 hd)
    simpa [Finsupp.weight_apply, Finsupp.sum] using h
  simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, aux_sym_8921]
  ring

theorem AuxNs4417.aux_lem_5652 {M c : ℕ} {B : Type} [CommRing B] [Algebra B (auxDef_9557 g)] (T : AuxNs4417 g M c B) :
    mvpolyAevalDef_39 B (algHomDef_256 (g := g) M) := by
  classical
  intro G hG m
  have hi : ∀ p, (.inr none : optionDef_54 g) ≠ .inl (some p) := fun p h => by cases h
  set y := algHomDef_256 (g := g) M with hy
  set N := G.totalDegree
  have aux_sym_3318 : ∀ t : ℂ, t ≠ 0 → ∑ n ∈ Finset.range (N + 1),
      MvPolynomial.aeval y (MvPolynomial.homogeneousComponent n G) * algebraMap ℂ (auxDef_9557 g) t ^ n = 0 := by
    intro t ht
    set σ := auxDef_548 (algHomComplexDef_15 (.inr none) hi t).toRingHom (injective_of_complex_lem_9 hi ht)
    have h_step_31218 : ∀ b : B, σ (algebraMap B (auxDef_9557 g) b) = algebraMap B (auxDef_9557 g) b := by
      intro b
      obtain ⟨x, hx⟩ := T.mem_range b
      rw [← hx]
      exact eq_of_localization_ring_hom_lem _ _ (eq_of_complex_lem_1020 hi t) x
    let h_step_47585 : auxDef_9557 g →ₐ[B] auxDef_9557 g := { σ with commutes' := h_step_31218 }
    have h_step_10138 : ∀ a, h_step_47585 (y a) = algebraMap ℂ (auxDef_9557 g) t * y a := by
      intro a
      show σ (algebraMap _ _ (auxDef_6720 M a)) = _
      rw [alg_hom_lem_204]
      show algebraMap _ _ (algHomComplexDef_15 (.inr none) hi t (auxDef_6720 M a)) = _
      rw [alg_hom_complex_eq_lem_3, map_mul, ← IsScalarTower.algebraMap_apply]
      rfl
    have h1 : h_step_47585 (MvPolynomial.aeval y G) = MvPolynomial.aeval (fun a => algebraMap ℂ (auxDef_9557 g) t * y a) G := by
      rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
      simp only [h_step_10138]
    rw [hG, map_zero] at h1
    have h2 : MvPolynomial.aeval (fun a => algebraMap ℂ (auxDef_9557 g) t * y a) G = ∑ n ∈ Finset.range (N + 1),
        MvPolynomial.aeval y (MvPolynomial.homogeneousComponent n G) * algebraMap ℂ (auxDef_9557 g) t ^ n := by
      conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent G]
      rw [map_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [aeval_lem_22 (MvPolynomial.homogeneousComponent_isHomogeneous n G), mul_comm]
    exact h2.symm.trans h1.symm
  set P : Polynomial (auxDef_9557 g) := ∑ n ∈ Finset.range (N + 1),
    Polynomial.monomial n (MvPolynomial.aeval y (MvPolynomial.homogeneousComponent n G)) with hP
  have aux_sym_5102 : (algebraMap ℂ (auxDef_9557 g)) '' {t | t ≠ 0} ⊆ {x | P.IsRoot x} := by
    rintro _ ⟨t, ht, rfl⟩
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, hP, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
    exact aux_sym_3318 t ht
  have hinf : ((algebraMap ℂ (auxDef_9557 g)) '' {t : ℂ | t ≠ 0}).Infinite :=
    Set.Infinite.image (fun _ _ _ _ h => (algebraMap ℂ (auxDef_9557 g)).injective h)
      (Set.finite_singleton (0 : ℂ)).infinite_compl
  have hP0 : P = 0 := Polynomial.eq_zero_of_infinite_isRoot P (hinf.mono aux_sym_5102)
  by_cases hm : m ≤ N
  · have h := congrArg (fun p : Polynomial (auxDef_9557 g) => p.coeff m) hP0
    simpa [hP, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Nat.lt_succ_of_le hm] using h
  · rw [MvPolynomial.homogeneousComponent_eq_zero (φ := G) (n := m) (by omega), map_zero]

private def aux_sym_728 (α : Fin g → ℝ) (β : Fin g → ℂ) (x : optionDef_95 g → ℂ) : optionDef_54 g → ℂ :=
  Sum.elim x fun o => o.elim (x none * aux_sym_8395 (matrixDef_67 x) β α)
    fun j => (matrixDef_67 x *ᵥ fun k => (α k : ℂ)) j + β j

private theorem complex_lem_65 (α : Fin g → ℝ) (β : Fin g → ℂ) : ContDiff ℂ ∞ (aux_sym_728 α β) := by
  refine contDiff_pi.2 fun k => ?_
  rcases k with s | _ | j
  · exact contDiff_apply ℂ ℂ s
  · have h : (fun x : optionDef_95 g → ℂ => aux_sym_728 α β x (.inr none)) = fun x => x none *
        exp (Real.pi * I * ∑ p, x (some p) * (2 * ((α p.1.1 : ℂ) * α p.1.2)) +
          2 * Real.pi * I * ((fun j => (α j : ℂ)) ⬝ᵥ β)) := by
      funext x
      simp only [aux_sym_728, Sum.elim_inr, Option.elim, aux_sym_8395, matrixDef_67, sum_eq_of_complex_lem_82]
    rw [h]
    fun_prop
  · have h : (fun x : optionDef_95 g → ℂ => aux_sym_728 α β x (.inr (some j))) = fun x =>
        ∑ k, (∑ p, x (some p) * matrixComplexDef_129 p j k) * (α k : ℂ) + β j := by
      funext x
      simp [aux_sym_728, matrixDef_67, matrixComplexSumDef_14, Matrix.mulVec, dotProduct, Matrix.sum_apply]
    rw [h]
    fun_prop

private theorem of_complex_lem_691 (α : Fin g → ℝ) (β : Fin g → ℂ) :
    Set.MapsTo (aux_sym_728 α β) (aux_sym_1936 g) (complexDef_120 g) := fun _ hx => hx

private def algHomComplexDef_9 (α : Fin g → ℝ) (β : Fin g → ℂ) : auxDef_10433 g →ₐ[ℂ] aux_sym_765 g :=
  AuxNs6910.aux_decl_258 (aux_sym_728 α β) (complex_lem_65 α β).contDiffOn (of_complex_lem_691 α β)

private theorem eq_of_complex_lem_345 (α : Fin g → ℝ) (β : Fin g → ℂ) (F : aux_sym_765 g) :
    algHomComplexDef_9 α β (algHomComplexDef_21 g F) = F := rfl

private theorem complex_exp_of_matrix_lem_6 {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ.IsSymm) (A α : Fin g → ℝ)
    (β w : Fin g → ℂ) :
    aux_sym_8395 τ β α * matrixComplexMultisetDef_5 0 τ A (fun j => (τ *ᵥ fun k => (α k : ℂ)) j + β j + w j) =
      exp (-(2 * Real.pi * I * ((fun j => (α j : ℂ)) ⬝ᵥ w))) * matrixComplexMultisetDef_5 0 τ (A + α) (fun j => β j + w j) := by
  have h1 := complex_eq_of_matrix_lem_45 hτ A α (fun j => β j + w j)
  have h2 := complex_exp_of_matrix_lem_31 τ β w 1 α
  rw [one_smul, mul_one] at h2
  have h_step_21392 : (fun j => β j + w j) + τ *ᵥ (fun j => (α j : ℂ)) =
      fun j => (τ *ᵥ fun k => (α k : ℂ)) j + β j + w j := by
    funext j
    simp only [Pi.add_apply]
    ring
  have hw : (fun j => β j + w j) = β + w := rfl
  rw [h1, h_step_21392, hw, h2, mul_comm (aux_sym_8395 τ β α) (cexp _), ← mul_assoc, ← mul_assoc, ← Complex.exp_add,
    neg_add_cancel, Complex.exp_zero, one_mul]

private theorem exp_eq_lem_56 {M : ℕ} (hM : 0 < M) (q : ℤ) :
    ∃ n : ℕ, exp (2 * Real.pi * I * q / (8 * M ^ 2)) = auxDef_11426 M ^ n := by
  have hm : (0 : ℤ) < 8 * M ^ 2 := by positivity
  refine ⟨(q % (8 * M ^ 2)).toNat, ?_⟩
  have hq : (q : ℂ) = (((q % (8 * M ^ 2)).toNat : ℕ) : ℂ) + 8 * M ^ 2 * ((q / (8 * M ^ 2) : ℤ) : ℂ) := by
    have h0 : (((q % (8 * M ^ 2)).toNat : ℕ) : ℂ) = ((q % (8 * M ^ 2) : ℤ) : ℂ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg q hm.ne')]
    rw [h0]
    have h := Int.emod_add_mul_ediv q (8 * M ^ 2)
    exact_mod_cast h.symm
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [auxDef_11426, ← Complex.exp_nat_mul, hq]
  have he : 2 * Real.pi * I * ((((q % (8 * M ^ 2)).toNat : ℕ) : ℂ) + 8 * M ^ 2 * ((q / (8 * M ^ 2) : ℤ) : ℂ)) /
      (8 * M ^ 2) = (((q % (8 * M ^ 2)).toNat : ℕ) : ℂ) * (2 * Real.pi * I / (8 * M ^ 2)) +
        ((q / (8 * M ^ 2) : ℤ) : ℂ) * (2 * Real.pi * I) := by
    field_simp
  rw [he, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private theorem alg_hom_complex_exists_lem_3 {M : ℕ} (hM : 0 < M) (a' b' : Fin g → ℤ)
    (a : aux_sym_10374 g M) : ∃ (c : aux_sym_10374 g M) (n : ℕ),
      (∀ j, ((c.1 j : ℕ) : ℤ) ≡ ((a.1 j : ℕ) : ℤ) + a' j [ZMOD M] ∧
        ((c.2 j : ℕ) : ℤ) ≡ ((a.2 j : ℕ) : ℤ) + b' j [ZMOD M]) ∧
      algHomComplexDef_9 (fun j => (a' j : ℝ) / M) (fun j => (b' j : ℂ) / M) (auxDef_6720 M a) =
        algebraMap ℂ (aux_sym_765 g) (auxDef_11426 M ^ n) * aux_sym_3115 M c := by
  obtain ⟨c, k, hc, hθ⟩ := matrix_complex_exists_lem_7 hM (fun j => ((a.1 j : ℕ) : ℤ) + a' j)
    (fun j => ((a.2 j : ℕ) : ℤ) + b' j)
  set S : ℤ := ∑ j, a' j * ((a.2 j : ℕ) : ℤ) with hS
  obtain ⟨n, hn⟩ := exp_eq_lem_56 hM (8 * M * k - 8 * S)
  refine ⟨c, n, hc, Subtype.ext (funext fun x => ?_)⟩
  set α : Fin g → ℝ := fun j => (a' j : ℝ) / M with hα
  set β : Fin g → ℂ := fun j => (b' j : ℂ) / M with hβ
  set τ := matrixDef_67 x.1 with h_step_20118
  have hτ : τ.IsSymm := x.2.1
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  show x.1 none * aux_sym_8395 τ β α *
      matrixComplexMultisetDef_6 0 M τ ((1 : ℂ) • fun j => (τ *ᵥ fun k => (α k : ℂ)) j + β j) a =
    auxDef_11426 M ^ n * (x.1 none * matrixComplexMultisetDef_6 0 M τ 0 c)
  rw [one_smul]
  show x.1 none * aux_sym_8395 τ β α * matrixComplexMultisetDef_5 0 τ (fun j => ((a.1 j : ℕ) : ℝ) / M)
      (fun j => (τ *ᵥ fun k => (α k : ℂ)) j + β j + ((a.2 j : ℕ) : ℂ) / M) = _
  rw [mul_assoc, complex_exp_of_matrix_lem_6 hτ]
  have hA : (fun j => ((a.1 j : ℕ) : ℝ) / M) + α = fun j => ((((a.1 j : ℕ) : ℤ) + a' j : ℤ) : ℝ) / M := by
    funext j
    simp only [Pi.add_apply, hα]
    push_cast
    ring
  have hB : (fun j => β j + ((a.2 j : ℕ) : ℂ) / M) =
      fun j => (0 : Fin g → ℂ) j + ((((a.2 j : ℕ) : ℤ) + b' j : ℤ) : ℂ) / M := by
    funext j
    simp only [hβ, Pi.zero_apply]
    push_cast
    ring
  have h_step_23956 := hθ 0 τ 0
  beta_reduce at h_step_23956
  rw [hA, hB, h_step_23956, matrixComplexMultisetDef_6]
  have hX : (fun j => (α j : ℂ)) ⬝ᵥ (fun j => ((a.2 j : ℕ) : ℂ) / M) = (S : ℂ) / M ^ 2 := by
    simp only [dotProduct, hα, hS]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    field_simp
  have hζ : exp (-(2 * Real.pi * I * ((fun j => (α j : ℂ)) ⬝ᵥ (fun j => ((a.2 j : ℕ) : ℂ) / M)))) *
      exp (2 * Real.pi * I / M) ^ k = exp (2 * Real.pi * I * ((8 * M * k - 8 * S : ℤ) : ℂ) / (8 * M ^ 2)) := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_add, hX]
    congr 1
    push_cast
    field_simp
    ring
  rw [← hn, ← hζ]
  ring

private theorem aux_lem_13370 {ι B : Type} [CommRing B] [Algebra B (auxDef_9557 g)]
    (hB : ∀ b : B, algebraMap B (auxDef_9557 g) b ∈ (localizationRingHomDef_4 g).range) (G : MvPolynomial ι B) :
    ∃ q : aux_sym_765 g, q ≠ 0 ∧ ∃ H : MvPolynomial ι (aux_sym_765 g), ∀ w : ι → auxDef_10433 g,
      algHomComplexDef_19 g q * MvPolynomial.aeval (fun a => algebraMap (auxDef_10433 g) (auxDef_9557 g) (w a)) G =
        algebraMap (auxDef_10433 g) (auxDef_9557 g) (MvPolynomial.eval₂ (algHomComplexDef_21 g).toRingHom w H) := by
  classical
  choose x hx using hB
  obtain ⟨q, hq⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (aux_sym_765 g)) G.support
    (fun d => x (G.coeff d))
  have hq' : ∀ d ∈ G.support, ∃ r : aux_sym_765 g,
      algebraMap (aux_sym_765 g) (FractionRing (aux_sym_765 g)) r =
        algebraMap (aux_sym_765 g) (FractionRing (aux_sym_765 g)) q * x (G.coeff d) := by
    intro d hd
    obtain ⟨r, hr⟩ := RingHom.mem_rangeS.1 (hq d hd)
    exact ⟨r, hr.trans (Algebra.smul_def _ _)⟩
  choose p hp using hq'
  refine ⟨q, nonZeroDivisors.ne_zero q.2,
    ∑ d ∈ G.support.attach, MvPolynomial.monomial d.1 (p d.1 d.2), fun w => ?_⟩
  have hcoeff : ∀ d (hd : d ∈ G.support), algHomComplexDef_19 g q * algebraMap B (auxDef_9557 g) (G.coeff d) =
      algebraMap (auxDef_10433 g) (auxDef_9557 g) (algHomComplexDef_21 g (p d hd)) := by
    intro d hd
    rw [← hx, ← alg_hom_eq_lem_39, ← alg_hom_eq_lem_377, ← alg_hom_eq_lem_377, ← map_mul,
      hp d hd]
  conv_lhs => rw [G.as_sum]
  rw [map_sum, Finset.mul_sum, MvPolynomial.eval₂_sum, map_sum, ← Finset.sum_attach]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.eval₂_monomial, ← mul_assoc, hcoeff d.1 d.2, map_mul,
    map_finsuppProd]
  simp only [map_pow]
  rfl

private theorem aeval_eq_zero_of_mvpoly_lem_45 {ι B : Type} [CommRing B] [Algebra B (auxDef_9557 g)]
    (hinj : Function.Injective (algebraMap B (auxDef_9557 g)))
    (hB : ∀ b : B, algebraMap B (auxDef_9557 g) b ∈ (localizationRingHomDef_4 g).range)
    (ψ : auxDef_10433 g →+* aux_sym_765 g) (hψ : ∀ F, ψ (algHomComplexDef_21 g F) = F) (v : ι → auxDef_10433 g) (y : ι → B)
    (hy : ∀ a, algebraMap B (auxDef_9557 g) (y a) = algHomComplexDef_19 g (ψ (v a))) (G : MvPolynomial ι B)
    (hG : MvPolynomial.aeval (fun a => algebraMap (auxDef_10433 g) (auxDef_9557 g) (v a)) G = 0) :
    MvPolynomial.aeval y G = 0 := by
  obtain ⟨q, hq, H, hH⟩ := aux_lem_13370 hB G
  have h1 : MvPolynomial.eval₂ (algHomComplexDef_21 g).toRingHom v H = 0 := by
    apply IsFractionRing.injective (auxDef_10433 g) (auxDef_9557 g)
    rw [← hH, hG, mul_zero, map_zero]
  have hc : ψ.comp (algHomComplexDef_21 g).toRingHom = RingHom.id _ := RingHom.ext hψ
  have h2 : MvPolynomial.eval₂ (RingHom.id _) (fun a => ψ (v a)) H = 0 := by
    have h := MvPolynomial.eval₂_comp_left ψ (algHomComplexDef_21 g).toRingHom v H
    rw [h1, map_zero, hc] at h
    exact h.symm
  have h3 := hH fun a => algHomComplexDef_21 g (ψ (v a))
  have h4 : MvPolynomial.eval₂ (algHomComplexDef_21 g).toRingHom (fun a => algHomComplexDef_21 g (ψ (v a))) H = 0 := by
    have h := MvPolynomial.eval₂_comp_left (algHomComplexDef_21 g).toRingHom (RingHom.id _) (fun a => ψ (v a)) H
    rw [h2, map_zero, RingHom.comp_id] at h
    exact h.symm
  rw [h4, map_zero] at h3
  apply hinj
  show Algebra.ofId B (auxDef_9557 g) (MvPolynomial.aeval y G) = algebraMap B (auxDef_9557 g) 0
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval, map_zero]
  have hy' : (fun a => Algebra.ofId B (auxDef_9557 g) (y a)) =
      fun a => algebraMap (auxDef_10433 g) (auxDef_9557 g) (algHomComplexDef_21 g (ψ (v a))) := funext hy
  rw [hy']
  exact (mul_eq_zero.1 h3).resolve_left ((map_ne_zero_iff _ (aux_injective_lem_72 (g := g))).2 hq)

private theorem aux_eq_lem_16208 {M : ℕ} {c t : aux_sym_10374 g M}
    (h : ∀ j, ((c.1 j : ℕ) : ℤ) ≡ ((t.1 j : ℕ) : ℤ) [ZMOD M] ∧ ((c.2 j : ℕ) : ℤ) ≡ ((t.2 j : ℕ) : ℤ) [ZMOD M]) :
    c = t := by
  have key : ∀ u v : Fin M, ((u : ℕ) : ℤ) ≡ ((v : ℕ) : ℤ) [ZMOD M] → u = v := fun u v huv =>
    Fin.ext (Nat.ModEq.eq_of_lt_of_lt (Int.natCast_modEq_iff.1 huv) u.2 v.2)
  exact Prod.ext (funext fun j => key _ _ (h j).1) (funext fun j => key _ _ (h j).2)

private theorem aux_eq_lem_8380 (M : ℕ) (hM : 0 < M) : auxDef_11426 M ^ (8 * M ^ 2) = 1 := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [auxDef_11426, ← Complex.exp_nat_mul]
  push_cast
  rw [show (8 * (M : ℂ) ^ 2) * (2 * Real.pi * I / (8 * M ^ 2)) = 2 * Real.pi * I by field_simp]
  exact Complex.exp_two_pi_mul_I

theorem AuxNs4417.aux_sym_8354 {M c : ℕ} {B : Type} [CommRing B] [Algebra B (auxDef_9557 g)] (hM : 0 < M) (T : AuxNs4417 g M c B)
    (a₀ t : aux_sym_10374 g M) :
    ∃ (s : Algebra.adjoin B (Set.range (algHomDef_256 (g := g) M)) →ₐ[B] B) (u : Bˣ),
      s ⟨algHomDef_256 M a₀, Algebra.subset_adjoin ⟨a₀, rfl⟩⟩ = u * T.null t := by
  classical
  set a' : Fin g → ℤ := fun j => ((t.1 j : ℕ) : ℤ) - ((a₀.1 j : ℕ) : ℤ) with ha'
  set b' : Fin g → ℤ := fun j => ((t.2 j : ℕ) : ℤ) - ((a₀.2 j : ℕ) : ℤ) with hb'
  choose e n he hψ using fun a => alg_hom_complex_exists_lem_3 (g := g) hM a' b' a
  set ψ := algHomComplexDef_9 (g := g) (fun j => (a' j : ℝ) / M) (fun j => (b' j : ℂ) / M) with h_step_40154
  set y' : aux_sym_10374 g M → B := fun a => T.root ^ n a * T.null (e a) with hy'
  have aux_sym_1515 : ∀ a, algebraMap B (auxDef_9557 g) (y' a) = algHomComplexDef_19 g (ψ.toRingHom (auxDef_6720 M a)) := by
    intro a
    simp only [hy', map_mul, map_pow, T.alg_hom_complex_fld, T.alg_hom_fld_14]
    show _ = algHomComplexDef_19 g (ψ (auxDef_6720 M a))
    rw [hψ a, map_mul, AlgHom.commutes, map_pow]
  set f := MvPolynomial.aeval (R := B) (algHomDef_256 (g := g) M) with hf
  have aux_sym_5181 : ∀ G ∈ RingHom.ker f, MvPolynomial.aeval y' G = 0 := fun G hG =>
    aeval_eq_zero_of_mvpoly_lem_45 T.injective T.mem_range ψ.toRingHom (fun F => rfl) (auxDef_6720 M) y' aux_sym_1515 G
      (RingHom.mem_ker.1 hG)
  have aux_sym_5102 : IsUnit T.root := by
    refine IsUnit.of_pow_eq_one (n := 8 * M ^ 2) (T.injective ?_) (by positivity)
    rw [map_pow, T.alg_hom_complex_fld, ← map_pow, aux_eq_lem_8380 M hM, map_one, map_one]
  refine ⟨(Ideal.Quotient.liftₐ (RingHom.ker f) (MvPolynomial.aeval y') aux_sym_5181).comp
    ((Ideal.quotientKerEquivRange f).symm.toAlgHom.comp
      (Subalgebra.equivOfEq _ _ (Algebra.adjoin_range_eq_range_aeval B _)).toAlgHom),
    (aux_sym_5102.pow (n a₀)).unit, ?_⟩
  have ht : e a₀ = t := by
    refine aux_eq_lem_16208 fun j => ⟨?_, ?_⟩
    · have h := (he a₀ j).1
      rwa [ha', add_sub_cancel] at h
    · have h := (he a₀ j).2
      rwa [hb', add_sub_cancel] at h
  have hsymm : (Ideal.quotientKerEquivRange f).symm ⟨algHomDef_256 M a₀, ⟨MvPolynomial.X a₀, by simp [hf]⟩⟩ =
      Ideal.Quotient.mk _ (MvPolynomial.X a₀) := by
    rw [AlgEquiv.symm_apply_eq]
    refine Subtype.ext ?_
    simp [Ideal.quotientKerEquivRange, hf]
  simp only [AlgHom.comp_apply]
  have hr : (Subalgebra.equivOfEq _ _ (Algebra.adjoin_range_eq_range_aeval B (algHomDef_256 (g := g) M))).toAlgHom
      ⟨algHomDef_256 M a₀, Algebra.subset_adjoin ⟨a₀, rfl⟩⟩ =
        ⟨algHomDef_256 M a₀, ⟨MvPolynomial.X a₀, by simp⟩⟩ := rfl
  rw [hr]
  erw [hsymm]
  show MvPolynomial.aeval y' (MvPolynomial.X a₀) = _
  rw [MvPolynomial.aeval_X]
  simp [hy', ht]

theorem aux_lem_4866 (g : ℕ) : ∃ σ : auxDef_9557 g →+* auxDef_9557 g,
    (∀ (M : ℕ) (a : aux_sym_10374 g M), σ (algHomDef_256 M a) = algHomDef_256 M a) ∧
    (∀ (j : Fin g) (f : auxDef_9557 g), σ (derivationComplexDef_9 j f) = derivationComplexDef_9 j (σ f)) ∧
    ∀ (d : ℕ) (F : aux_sym_765 g), AuxNs6355 d F → σ (algHomComplexDef_19 g F) = 2 ^ d * algHomComplexDef_19 g F := by
  have hi : ∀ p, (.inl none : optionDef_54 g) ≠ .inl (some p) := fun p h => by cases h
  have hinj := injective_of_complex_lem_9 hi (two_ne_zero (α := ℂ))
  refine ⟨auxDef_548 (algHomComplexDef_15 (.inl none) hi 2).toRingHom hinj, fun M a => ?_, fun j f => ?_,
    fun d F hF => ?_⟩
  · show auxDef_548 _ _ (algebraMap (auxDef_10433 g) (auxDef_9557 g) (auxDef_6720 M a)) =
      algebraMap (auxDef_10433 g) (auxDef_9557 g) (auxDef_6720 M a)
    rw [alg_hom_lem_204]
    exact congrArg _ (eq_of_complex_lem_69 hi 2 M a)
  · exact eq_of_ring_hom_lem_310 _ _ j (eq_of_complex_lem_178 hi 2 j) f
  · rw [alg_hom_eq_lem_39, alg_hom_lem_204]
    show algebraMap (auxDef_10433 g) (auxDef_9557 g) (algHomComplexDef_15 (.inl none) hi 2 (algHomComplexDef_21 g F)) = _
    rw [alg_hom_complex_eq_lem_17 hi 2 hF, map_mul, ← IsScalarTower.algebraMap_apply, map_pow, map_ofNat]

end aux_sym_5167.aux_sym_6953
