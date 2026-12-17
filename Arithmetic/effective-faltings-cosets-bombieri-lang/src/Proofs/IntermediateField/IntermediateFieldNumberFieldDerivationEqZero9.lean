module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace22

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_6479.aux_sym_340.IntermediateFieldNumberFieldNs18
open NumberField Module TrivSqZeroExt

theorem derivation_lem_4 {K : Type} [Field K] [CharZero K] (κ : IntermediateField ℚ K)
    {ι : Type} {x : ι → K} (hx : IsTranscendenceBasis κ x) (v : ι → K) :
    ∃ D : Derivation ℚ K K, (∀ c ∈ κ, D c = 0) ∧ ∀ i, D (x i) = v i := by
  classical
  let h_step_6593 : MvPolynomial ι κ →ₐ[κ] TrivSqZeroExt K K := MvPolynomial.aeval fun i => inl (x i) + inr (v i)
  have h0 : (fstHom κ K K).comp h_step_6593 = MvPolynomial.aeval x :=
    MvPolynomial.algHom_ext fun i => by
      show (h_step_6593 (MvPolynomial.X i)).fst = MvPolynomial.aeval x (MvPolynomial.X i)
      simp only [h_step_6593, MvPolynomial.aeval_X, fst_add, fst_inl, fst_inr, add_zero]
  have h_step_51736 : ∀ p, (h_step_6593 p).fst = MvPolynomial.aeval x p := fun p => by
    rw [← h0]; rfl
  have hunit : ∀ y : nonZeroDivisors (MvPolynomial ι κ), IsUnit (h_step_6593 y) := by
    intro y
    rw [isUnit_iff_isUnit_fst, h_step_51736, isUnit_iff_ne_zero]
    intro h
    exact nonZeroDivisors.coe_ne_zero y (hx.1 (by rw [h, map_zero]))
  let σ1 : FractionRing (MvPolynomial ι κ) →+* TrivSqZeroExt K K :=
    IsLocalization.lift (M := nonZeroDivisors (MvPolynomial ι κ)) (g := h_step_6593.toRingHom) hunit
  have hσ1 : ∀ p, σ1 (algebraMap (MvPolynomial ι κ) (FractionRing (MvPolynomial ι κ)) p) = h_step_6593 p :=
    fun p => IsLocalization.lift_eq _ _
  let : Algebra κ (FractionRing (MvPolynomial ι κ)) := OreLocalization.instAlgebra
  let e : FractionRing (MvPolynomial ι κ) ≃+* IntermediateField.adjoin κ (Set.range x) :=
    hx.1.aevalEquivField.toRingEquiv
  have he : ∀ p, (e (algebraMap (MvPolynomial ι κ) (FractionRing (MvPolynomial ι κ)) p) : K) =
      MvPolynomial.aeval x p := hx.1.aevalEquivField_algebraMap_apply_coe
  let L := IntermediateField.adjoin κ (Set.range x)
  let h_step_36836 : L →+* TrivSqZeroExt K K := σ1.comp e.symm.toRingHom
  have hfst : ∀ l : L, (h_step_36836 l).fst = l := by
    intro l
    obtain ⟨a, rfl⟩ := e.surjective l
    have key : (fstHom ℚ K K).toRingHom.comp σ1 = L.val.toRingHom.comp e.toRingHom := by
      refine IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial ι κ)) (RingHom.ext fun p => ?_)
      show (σ1 (algebraMap _ _ p)).fst = ((e (algebraMap _ _ p) : L) : K)
      rw [hσ1, h_step_51736, he]
    show (σ1 (e.symm (e a))).fst = ((e a : L) : K)
    rw [RingEquiv.symm_apply_apply]
    exact RingHom.congr_fun key a
  have aux_sym_1515 : ∀ (p : MvPolynomial ι κ) (y : K) (hy : y ∈ L), MvPolynomial.aeval x p = y →
      h_step_36836 ⟨y, hy⟩ = h_step_6593 p := by
    intro p y hy hpy
    have : e.symm ⟨y, hy⟩ = algebraMap (MvPolynomial ι κ) (FractionRing (MvPolynomial ι κ)) p := by
      rw [RingEquiv.symm_apply_eq]
      exact Subtype.ext ((he p).trans hpy).symm
    show σ1 (e.symm _) = _
    rw [this, hσ1]
  have : Algebra.IsAlgebraic L K := hx.isAlgebraic_field
  have : Algebra.IsSeparable L K := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Algebra.FormallyEtale L K := Algebra.FormallyEtale.of_isSeparable L K
  let : Algebra L (TrivSqZeroExt K K) := h_step_36836.toAlgebra
  let π : TrivSqZeroExt K K →ₐ[L] K :=
    { (fstHom ℚ K K).toRingHom with commutes' := fun l => hfst l }
  have hπ : Function.Surjective π := fun y => ⟨inl y, rfl⟩
  have aux_sym_5181 : IsNilpotent (RingHom.ker π) := by
    refine ⟨2, ?_⟩
    rw [pow_two, Ideal.zero_eq_bot, eq_bot_iff, Ideal.mul_le]
    intro a ha b hb
    rw [RingHom.mem_ker] at ha hb
    change a.fst = 0 at ha
    change b.fst = 0 at hb
    rw [Ideal.mem_bot]
    ext <;> simp [ha, hb]
  let σ : K →ₐ[L] TrivSqZeroExt K K := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id L K) π hπ aux_sym_5181
  have hσ : ∀ y, (σ y).fst = y := fun y => Algebra.FormallySmooth.liftOfSurjective_apply _ π hπ aux_sym_5181 y
  have h_step_29290 : ∀ (y : K) (hy : y ∈ L), σ y = h_step_36836 ⟨y, hy⟩ := fun y hy => σ.commutes ⟨y, hy⟩
  let f : K →+ K :=
    { toFun := fun y => (σ y).snd
      map_zero' := by simp
      map_add' := fun a b => by simp }
  refine ⟨Derivation.mk' f.toRatLinearMap fun a b => ?_, fun c hc => ?_, fun i => ?_⟩
  · simp [f, snd_mul, hσ, smul_eq_mul]
    ring
  · have aux_sym_10160 : c ∈ L := L.algebraMap_mem ⟨c, hc⟩
    show (σ c).snd = 0
    rw [h_step_29290 c aux_sym_10160, aux_sym_1515 (MvPolynomial.C ⟨c, hc⟩) c aux_sym_10160 (MvPolynomial.aeval_C _ _)]
    simp only [h_step_6593, MvPolynomial.aeval_C]
    rfl
  · have hxL : x i ∈ L := IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
    show (σ (x i)).snd = v i
    rw [h_step_29290 (x i) hxL, aux_sym_1515 (MvPolynomial.X i) (x i) hxL (MvPolynomial.aeval_X _ _)]
    simp only [h_step_6593, MvPolynomial.aeval_X, snd_add, snd_inl, snd_inr, zero_add]

theorem aux_lem_21500 {M L ι : Type} [Field M] [Field L] [CharZero M] [CharZero L] (g : M →+* L)
    (κ' : IntermediateField ℚ M) (κ : IntermediateField ℚ L) (aux_sym_5060 : ∀ c ∈ κ', g c ∈ κ)
    (h_step_1037 : ∀ c ∈ κ, ∃ c' ∈ κ', g c' = c) {T : ι → M} (hT : AlgebraicIndependent κ' T) :
    AlgebraicIndependent κ (g ∘ T) := by
  let r : κ' →+* κ :=
    { toFun := fun c => ⟨g (c : M), aux_sym_5060 (c : M) c.2⟩
      map_one' := Subtype.ext (map_one g)
      map_mul' := fun a b => Subtype.ext (map_mul g (a : M) (b : M))
      map_zero' := Subtype.ext (map_zero g)
      map_add' := fun a b => Subtype.ext (map_add g (a : M) (b : M)) }
  have hr : Function.Bijective r :=
    ⟨fun a b h => Subtype.ext (g.injective (congrArg Subtype.val h)), fun c =>
      let ⟨c', hc', h⟩ := h_step_1037 c c.2
      ⟨⟨c', hc'⟩, Subtype.ext h⟩⟩
  let f : κ →+* κ' := (RingEquiv.ofBijective r hr).symm.toRingHom
  have hf : ∀ c, g (f c : M) = (c : L) := fun c =>
    congrArg Subtype.val ((RingEquiv.ofBijective r hr).apply_symm_apply c)
  rw [algebraicIndependent_iff] at hT ⊢
  intro p hp
  have h1 : MvPolynomial.aeval T (p.map f) = 0 := by
    apply g.injective
    rw [map_zero, ← hp]
    simp only [MvPolynomial.aeval_def]
    rw [MvPolynomial.eval₂_map, MvPolynomial.eval₂_comp_left]
    congr 1
    exact RingHom.ext hf
  exact MvPolynomial.map_injective f f.injective (by rw [hT _ h1, map_zero])

theorem aux_lem_477 {K K₀ L : Type} [Field K] [Field K₀] [Field L] (J : K₀ →+* L) (ι : K →+* L)
    (h : ∀ p, ∃ q, J q = ι p) : ∃ ι' : K →+* K₀, ∀ p, J (ι' p) = ι p := by
  choose f hf using h
  exact ⟨
    { toFun := f
      map_one' := J.injective (by rw [hf, map_one, map_one])
      map_mul' := fun a b => J.injective (by rw [hf, map_mul, map_mul, hf, hf])
      map_zero' := J.injective (by rw [hf, map_zero, map_zero])
      map_add' := fun a b => J.injective (by rw [hf, map_add, map_add, hf, hf]) }, hf⟩

def aux_sym_9060 {K₀ K F : Type} [Field K₀] [Field K] [Field F] (J : K₀ →+* K) (z : AuxStruct13 K F) : AuxStruct13 K₀ F where
  A := z.A.comap J
  φ := z.φ.comp (J.restrict (z.A.comap J) z.A fun _ hx => hx)

theorem eq_of_ring_hom_lem_305 {K₀ K F : Type} [Field K₀] [Field K] [Field F] (J : K₀ →+* K) (z : AuxStruct13 K F) (y : K₀) :
    (aux_sym_9060 J z).val y = z.val (J y) := by
  unfold AuxStruct13.val
  by_cases h : J y ∈ z.A
  · rw [dif_pos (show y ∈ (aux_sym_9060 J z).A from h), dif_pos h]
    rfl
  · rw [dif_neg (show y ∉ (aux_sym_9060 J z).A from h), dif_neg h]

theorem aux_sym_290 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) : z.val 0 = 0 := by
  unfold AuxStruct13.val
  rw [dif_pos z.A.zero_mem]
  exact map_zero z.φ

theorem aux_lem_253 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) {x : K} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A)
    (h0 : x ≠ 0) : z.val x ≠ 0 := by
  intro h
  have h1 : z.φ ⟨x, hx⟩ * z.φ ⟨x⁻¹, hx'⟩ = 1 := by
    rw [← map_mul]
    convert map_one z.φ
    exact Subtype.ext (mul_inv_cancel₀ h0)
  unfold AuxStruct13.val at h
  rw [dif_pos hx] at h
  rw [h, zero_mul] at h1
  exact zero_ne_one h1

section AuxNs4363
variable {K₀ K₁ : Type} [Field K₀] [CharZero K₀] [Field K₁] [CharZero K₁] [Algebra K₀ K₁]

def derivationDef_46 (D : Derivation ℚ K₁ K₁) : Derivation ℚ K₀ K₁ where
  toFun y := D (algebraMap K₀ K₁ y)
  map_add' a b := show D (algebraMap K₀ K₁ (a + b)) = D (algebraMap K₀ K₁ a) + D (algebraMap K₀ K₁ b) by
    rw [map_add, map_add]
  map_smul' q y := show D (algebraMap K₀ K₁ (q • y)) = q • D (algebraMap K₀ K₁ y) by
    rw [map_rat_smul, D.map_smul]
  map_one_eq_zero' := show D (algebraMap K₀ K₁ 1) = 0 by rw [map_one, D.map_one_eq_zero]
  leibniz' a b := show D (algebraMap K₀ K₁ (a * b)) =
      a • D (algebraMap K₀ K₁ b) + b • D (algebraMap K₀ K₁ a) by
    rw [map_mul, D.leibniz, smul_eq_mul, smul_eq_mul, Algebra.smul_def a, Algebra.smul_def b]

def derivationAlgHomDef_30 (D₀ : Derivation ℚ K₀ K₀) : Derivation ℚ K₀ K₁ where
  toFun y := algebraMap K₀ K₁ (D₀ y)
  map_add' a b := show algebraMap K₀ K₁ (D₀ (a + b)) = algebraMap K₀ K₁ (D₀ a) + algebraMap K₀ K₁ (D₀ b) by
    rw [map_add, map_add]
  map_smul' q y := show algebraMap K₀ K₁ (D₀ (q • y)) = q • algebraMap K₀ K₁ (D₀ y) by
    rw [D₀.map_smul, map_rat_smul]
  map_one_eq_zero' := show algebraMap K₀ K₁ (D₀ 1) = 0 by rw [D₀.map_one_eq_zero, map_zero]
  leibniz' a b := show algebraMap K₀ K₁ (D₀ (a * b)) =
      a • algebraMap K₀ K₁ (D₀ b) + b • algebraMap K₀ K₁ (D₀ a) by
    rw [D₀.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, Algebra.smul_def a, Algebra.smul_def b]

def aux_sym_5974 {ι : Type} [Fintype ι] (E : Derivation ℚ K₀ K₁) (c : ι → K₁) (F : ι → Derivation ℚ K₀ K₁) :
    Derivation ℚ K₀ K₁ where
  toFun y := E y - ∑ i, c i * F i y
  map_add' a b := show E (a + b) - ∑ i, c i * F i (a + b) =
      (E a - ∑ i, c i * F i a) + (E b - ∑ i, c i * F i b) by
    simp only [map_add, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' q y := show E (q • y) - ∑ i, c i * F i (q • y) = q • (E y - ∑ i, c i * F i y) by
    simp only [Derivation.map_smul, smul_sub, Finset.smul_sum, mul_smul_comm]
  map_one_eq_zero' := show E 1 - ∑ i, c i * F i 1 = 0 by simp
  leibniz' a b := show E (a * b) - ∑ i, c i * F i (a * b) =
      a • (E b - ∑ i, c i * F i b) + b • (E a - ∑ i, c i * F i a) by
    simp only [Derivation.leibniz, mul_add, Finset.sum_add_distrib, smul_sub, Finset.smul_sum, mul_smul_comm]
    abel

end AuxNs4363

theorem sum_eq_of_derivation_lem_19 (ext : AuxNs5957.intermediateFieldDerivationDef_13) {K₀ K₁ : Type} [Field K₀] [CharZero K₀] [Field K₁] [CharZero K₁]
    (J : K₀ →+* K₁) (aux_sym_6518 : IntermediateField ℚ K₀) {s : ℕ} (T₀ : Fin s → K₀) (hT : IsTranscendenceBasis aux_sym_6518 T₀)
    (D₀ : Fin s → Derivation ℚ K₀ K₀) (aux_sym_6589 : ∀ l, ∀ c ∈ aux_sym_6518, D₀ l c = 0)
    (hd : ∀ l m, D₀ l (T₀ m) = if l = m then 1 else 0) (D : Derivation ℚ K₁ K₁) (hD : ∀ c ∈ aux_sym_6518, D (J c) = 0)
    (y : K₀) : D (J y) = ∑ l, D (J (T₀ l)) * J (D₀ l y) := by
  letI := J.toAlgebra
  let Δ : Derivation ℚ K₀ K₁ :=
    aux_sym_5974 (derivationDef_46 D) (fun l => D (J (T₀ l))) fun l => derivationAlgHomDef_30 (D₀ l)
  have hκ : ∀ c ∈ aux_sym_6518, Δ c = 0 := fun c hc => show D (J c) - ∑ l, D (J (T₀ l)) * J (D₀ l c) = 0 by
    simp [hD c hc, aux_sym_6589 _ c hc]
  have hb : ∀ m, Δ (T₀ m) = 0 := fun m => show D (J (T₀ m)) - ∑ l, D (J (T₀ l)) * J (D₀ l (T₀ m)) = 0 by
    simp [hd]
  have h := ext K₀ aux_sym_6518 K₁ (Fin s) T₀ hT Δ hκ hb
  have hy : D (J y) - ∑ l, D (J (T₀ l)) * J (D₀ l y) = 0 := congrArg (fun d : Derivation ℚ K₀ K₁ => d y) h
  exact sub_eq_zero.mp hy

theorem sum_eq_lem_189 {K₁ ι : Type} [Field K₁] [Fintype ι] (c f g : ι → K₁) (a b : K₁) :
    ∑ i, c i * (a * f i + b * g i) = a * ∑ i, c i * f i + b * ∑ i, c i * g i := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem alg_hom_sum_eq_of_derivation_lem (ext : AuxNs5957.intermediateFieldDerivationDef_13) {K K₁ : Type} [Field K] [CharZero K] [Field K₁] [CharZero K₁]
    [Algebra K K₁] {s : ℕ} (𝒯 : AuxStruct14 K K₁ s) (E : Derivation ℚ K₁ K₁)
    (hE : ∀ c ∈ 𝒯.κ, E (algebraMap K K₁ c) = 0) (y : K₁) :
    E y = ∑ a, E (algebraMap K K₁ (𝒯.T a)) * 𝒯.D a y := by
  set c : Fin s → K₁ := fun a => E (algebraMap K K₁ (𝒯.T a))
  let Δ : Derivation ℚ K K₁ := aux_sym_5974 (derivationDef_46 E) c fun a => derivationDef_46 (𝒯.D a)
  have hκ : ∀ x ∈ 𝒯.κ, Δ x = 0 := fun x hx =>
    show E (algebraMap K K₁ x) - ∑ a, c a * 𝒯.D a (algebraMap K K₁ x) = 0 by
      simp [hE x hx, 𝒯.vertical _ x hx]
  have hb : ∀ b, Δ (𝒯.T b) = 0 := fun b =>
    show E (algebraMap K K₁ (𝒯.T b)) - ∑ a, c a * 𝒯.D a (algebraMap K K₁ (𝒯.T b)) = 0 by
      simp [𝒯.dual, c]
  have h := ext K 𝒯.κ K₁ (Fin s) 𝒯.T 𝒯.basis Δ hκ hb
  have h1 : ∀ k : K, E (algebraMap K K₁ k) - ∑ a, c a * 𝒯.D a (algebraMap K K₁ k) = 0 := fun k =>
    congrArg (fun d : Derivation ℚ K K₁ => d k) h
  haveI := 𝒯.aux_sym_4310
  have : Algebra.IsSeparable K K₁ := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Algebra.FormallyEtale K K₁ := Algebra.FormallyEtale.of_isSeparable K K₁
  let Δ' : Derivation K K₁ K₁ :=
    { toFun := fun y => E y - ∑ a, c a * 𝒯.D a y
      map_add' := fun a b => show E (a + b) - ∑ i, c i * 𝒯.D i (a + b) =
          (E a - ∑ i, c i * 𝒯.D i a) + (E b - ∑ i, c i * 𝒯.D i b) by
        simp only [map_add, mul_add, Finset.sum_add_distrib]
        ring
      map_smul' := fun k y => show E (k • y) - ∑ i, c i * 𝒯.D i (k • y) = k • (E y - ∑ i, c i * 𝒯.D i y) by
        have e1 : ∑ i, c i * 𝒯.D i (algebraMap K K₁ k * y) = algebraMap K K₁ k * ∑ i, c i * 𝒯.D i y +
            y * ∑ i, c i * 𝒯.D i (algebraMap K K₁ k) := by
          simp only [Derivation.leibniz, smul_eq_mul]
          exact sum_eq_lem_189 _ _ _ _ _
        rw [Algebra.smul_def, Algebra.smul_def, e1, E.leibniz, smul_eq_mul, smul_eq_mul]
        linear_combination y * h1 k
      map_one_eq_zero' := show E 1 - ∑ i, c i * 𝒯.D i 1 = 0 by simp
      leibniz' := fun a b => show E (a * b) - ∑ i, c i * 𝒯.D i (a * b) =
          a • (E b - ∑ i, c i * 𝒯.D i b) + b • (E a - ∑ i, c i * 𝒯.D i a) by
        simp only [Derivation.leibniz, smul_eq_mul, sum_eq_lem_189]
        ring }
  have hsub : Subsingleton (Derivation K K₁ K₁) :=
    (KaehlerDifferential.linearMapEquivDerivation K K₁).symm.injective.subsingleton
  have hy : E y - ∑ a, c a * 𝒯.D a y = 0 :=
    congrArg (fun d : Derivation K K₁ K₁ => d y) (Subsingleton.elim Δ' 0)
  exact sub_eq_zero.mp hy

theorem lin_indep_lem_37 (ext : AuxNs5957.intermediateFieldDerivationDef_13) {K K₁ : Type} [Field K] [CharZero K] [Field K₁]
    [CharZero K₁] [Algebra K K₁] {s : ℕ} (𝒯 : AuxStruct14 K K₁ s) {n : ℕ} (t : Fin n → K₁)
    (ht : AlgebraicIndependent (𝒯.κ.map (algebraMap K K₁).toRatAlgHom) t) :
    LinearIndependent K₁ (fun k a => 𝒯.D a (t k)) := by
  classical
  obtain ⟨U, hU, hbasis⟩ := exists_isTranscendenceBasis_superset
    (R := 𝒯.κ.map (algebraMap K K₁).toRatAlgHom) (s := Set.range t) ht.to_subtype_range
  rw [Fintype.linearIndependent_iff]
  intro g hg m
  obtain ⟨E, h_step_4308, h_step_54047⟩ := derivation_lem_4 _ hbasis
    fun u => if (u : K₁) = t m then 1 else 0
  have h_step_31211 : ∀ k, E (t k) = if k = m then 1 else 0 := by
    intro k
    rw [h_step_54047 ⟨t k, hU ⟨k, rfl⟩⟩]
    simp [ht.injective.eq_iff]
  have hcol : ∀ a, ∑ k, g k * 𝒯.D a (t k) = 0 := fun a => by
    simpa [Finset.sum_apply] using congrFun hg a
  have h_step_13631 : ∀ c ∈ 𝒯.κ, E (algebraMap K K₁ c) = 0 := fun c hc =>
    h_step_4308 _ ⟨c, hc, rfl⟩
  calc g m = ∑ k, g k * E (t k) := by simp [h_step_31211]
    _ = ∑ k, g k * ∑ a, E (algebraMap K K₁ (𝒯.T a)) * 𝒯.D a (t k) :=
      Finset.sum_congr rfl fun k _ => by rw [alg_hom_sum_eq_of_derivation_lem ext 𝒯 E h_step_13631 (t k)]
    _ = ∑ a, E (algebraMap K K₁ (𝒯.T a)) * ∑ k, g k * 𝒯.D a (t k) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => by ring
    _ = 0 := by simp [hcol]

end aux_sym_5167.V.aux_sym_6479.aux_sym_340.IntermediateFieldNumberFieldNs18

namespace aux_sym_5167.V.aux_sym_6479.aux_sym_340
open aux_sym_4157 IntermediateFieldNumberFieldNs18

theorem aux_lem_2121 : AuxNs3406 := by
  intro dual ext constants contraction compare P 𝒰 K K₁ _ _ _ _ _ s 𝒯 ι
  classical
  let κ₁ : IntermediateField ℚ K₁ := 𝒯.κ.map (algebraMap K K₁).toRatAlgHom
  let M : Subfield K₁ := Subfield.closure ((κ₁ : Set K₁) ∪ Set.range (ι ∘ P.x))
  haveI : CharZero M := M.subtype.charZero
  let κ' : IntermediateField ℚ M := κ₁.comap M.subtype.toRatAlgHom
  have h_step_45821 : ∀ i, ι (P.x i) ∈ M := fun i => Subfield.subset_closure (Or.inr ⟨i, rfl⟩)
  let aux_sym_2748 : Fin (P.M + 1) → M := fun i => ⟨ι (P.x i), h_step_45821 i⟩
  let y' : Finset M := Finset.univ.image aux_sym_2748
  have hs : IntermediateField.adjoin κ' (y' : Set M) = ⊤ := by
    rw [eq_top_iff]
    intro k _
    have hle : M ≤ (IntermediateField.adjoin κ' (y' : Set M)).toSubfield.map M.subtype := by
      show Subfield.closure _ ≤ _
      rw [Subfield.closure_le]
      intro a ha
      rcases ha with ha | ⟨i, rfl⟩
      · exact Subfield.mem_map.mpr ⟨⟨a, Subfield.subset_closure (Or.inl ha)⟩,
          (IntermediateField.adjoin κ' (y' : Set M)).algebraMap_mem
            (⟨⟨a, Subfield.subset_closure (Or.inl ha)⟩, ha⟩ : κ'), rfl⟩
      · exact Subfield.mem_map.mpr ⟨aux_sym_2748 i, IntermediateField.subset_adjoin κ' _ (by simp [y']), rfl⟩
    obtain ⟨b, hb, h_step_2843⟩ := Subfield.mem_map.mp (hle k.2)
    exact (Subtype.ext h_step_2843 : b = k) ▸ hb
  haveI : Algebra.IsAlgebraic (Algebra.adjoin κ' (y' : Set M)) M := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, hs, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
  obtain ⟨aux_sym_569, htS, h_step_695⟩ := exists_isTranscendenceBasis_subset (R := κ') (y' : Set M)
  haveI : Finite aux_sym_569 := ((y'.finite_toSet).subset htS).to_subtype
  let s' := Nat.card aux_sym_569
  let T : Fin s' → M := Subtype.val ∘ (Finite.equivFin aux_sym_569).symm
  have hT : IsTranscendenceBasis κ' T := h_step_695.comp_equiv (Finite.equivFin aux_sym_569).symm
  have h_step_4636 : ∀ k, ∃ i, aux_sym_2748 i = T k := fun k => by
    have := htS ((Finite.equivFin aux_sym_569).symm k).2
    simp only [y', Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at this
    exact this
  choose aux_sym_10075 h_step_14040 using h_step_4636
  obtain ⟨K₀, _, _, j, aux_sym_6518, T₀, y₀, h_step_30784, hfg, h_step_22130, h_step_23378, h_step_22707, h_step_3687⟩ :=
    constants M κ' s' T (Fin (P.M + 1)) aux_sym_2748 hT
  obtain ⟨D₀, hv₀, hd₀⟩ := dual K₀ aux_sym_6518 s' T₀ h_step_22130
  let J : K₀ →+* K₁ := M.subtype.comp j
  have h_step_46582 : ∀ c ∈ aux_sym_6518, ∃ c₀ ∈ 𝒯.κ, algebraMap K K₁ c₀ = J c := fun c hc => by
    obtain ⟨c₀, hc₀, h⟩ := (h_step_3687 c hc : J c ∈ κ₁)
    exact ⟨c₀, hc₀, h⟩
  have h_step_27626 : ∀ a, ∀ c ∈ aux_sym_6518, 𝒯.D a (J c) = 0 := fun a c hc => by
    obtain ⟨c₀, hc₀, h⟩ := h_step_46582 c hc
    rw [← h]
    exact 𝒯.vertical a c₀ hc₀
  have h_step_51342 : ∀ i, J (y₀ i) = ι (P.x i) := fun i => congrArg M.subtype (congrFun h_step_22707 i)
  have hrange : ∀ p : P.K, ∃ q, J q = ι p := by
    have hle : IntermediateField.adjoin ℚ (Set.range P.x) ≤
        J.toRatAlgHom.fieldRange.comap ι.toRatAlgHom := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      show ∃ q, J q = ι (P.x i)
      exact ⟨y₀ i, h_step_51342 i⟩
    intro p
    have hp : p ∈ IntermediateField.adjoin ℚ (Set.range P.x) := by
      rw [P.intermediate_field_fld_3]
      exact IntermediateField.mem_top
    exact hle hp
  obtain ⟨ι', hι'⟩ := aux_lem_477 J ι hrange
  have h_step_48559 : (⊤ : IntermediateField ℚ P.K).FG :=
    ⟨Finset.univ.image P.x, by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, P.intermediate_field_fld_3]⟩
  have h_step_1663 : T₀ = ι' ∘ (P.x ∘ aux_sym_10075) := funext fun k => J.injective (by
    show M.subtype (j (T₀ k)) = J (ι' (P.x (aux_sym_10075 k)))
    rw [hι']
    exact congrArg M.subtype ((congrFun h_step_23378 k).trans (h_step_14040 k).symm))
  have aux_sym_5417 : ∀ u : Fin P.n → P.K, aux_sym_7846 P.aux_sym_1508 u = P.aux_sym_10671 u := fun u => by
    unfold aux_sym_7846 Pair.aux_sym_10671
    rw [← Matrix.det_transpose]
    rfl
  obtain ⟨ψ, S, G, N, h_step_8165, -, -, hC⟩ : ∃ (ψ : K₀) (S G : Finset K₀) (N : ℕ), (∀ c ∈ S, c ∈ aux_sym_6518) ∧ S ⊆ G ∧ ψ ∈ G ∧
      ∀ (F : Type) [Field F] (z : AuxStruct13 K₀ F), (∀ g ∈ G, g ∈ z.A) → z.val ψ ≠ 0 ∧
        ∀ (w : AbsoluteValue F ℝ) (μ : ℝ), 1 ≤ μ → (∀ c ∈ S, w (z.val c) ≤ μ) → ∀ a, ∃ e : Fin s' → Fin P.n,
          z.val (aux_sym_7846 D₀ (ι' ∘ 𝒰.u a ∘ e)) ≠ 0 ∧
          w (z.val ψ * z.val (ι' (aux_sym_7846 P.aux_sym_1508 (𝒰.u a)))) ≤ N * μ * w (z.val (aux_sym_7846 D₀ (ι' ∘ 𝒰.u a ∘ e))) ∧
          (IsNonarchimedean w →
            w (z.val ψ * z.val (ι' (aux_sym_7846 P.aux_sym_1508 (𝒰.u a)))) ≤ μ * w (z.val (aux_sym_7846 D₀ (ι' ∘ 𝒰.u a ∘ e)))) :=
    contraction ⟨K₀, aux_sym_6518, h_step_30784, hfg, s', T₀, h_step_22130, D₀, hv₀, hd₀⟩ P.K h_step_48559 ι' P.n P.aux_sym_1508 (P.x ∘ aux_sym_10075) h_step_1663 𝒰.B 𝒰.u
      𝒰.ne_zero fun a => by rw [aux_sym_5417]; exact 𝒰.aux_sym_3190 a
  let t : Fin s' → K₁ := fun k => J (T₀ k)
  let B' := {p : 𝒰.B × (Fin s' → Fin P.n) // aux_sym_7846 D₀ (ι' ∘ 𝒰.u p.1 ∘ p.2) ≠ 0}
  let v : B' → Fin s' → K₀ := fun p k => ι' (𝒰.u p.1.1 (p.1.2 k))
  let aux_sym_2267 : B' → Fin s' → K₁ := fun p k => ι (𝒰.u p.1.1 (p.1.2 k))
  let A : B' → Matrix (Fin s') (Fin s') K₁ := fun p => J.mapMatrix (Matrix.of fun l k => D₀ l (v p k) / v p k)
  let pre : K₀ → K := fun c => if h : ∃ c₀ ∈ 𝒯.κ, algebraMap K K₁ c₀ = J c then h.choose else 0
  let h_step_41867 : Finset K := S.image pre
  let aux_sym_5986 : Finset K₁ := G.image J ∪ (Finset.univ.image fun β => ι (P.aux_sym_10671 (𝒰.u β))) ∪
    (Finset.univ.image fun β => (ι (P.aux_sym_10671 (𝒰.u β)))⁻¹) ∪
    (Finset.univ.image fun q : 𝒰.B × Fin P.n => ι (𝒰.u q.1 q.2)) ∪
    (Finset.univ.image fun q : 𝒰.B × Fin P.n => (ι (𝒰.u q.1 q.2))⁻¹)
  refine ⟨s', B', inferInstance, t, aux_sym_2267, A, h_step_41867, aux_sym_5986, N, ?_, ?_, ?_, ?_⟩
  ·
    apply lin_indep_lem_37 ext 𝒯 t
    have h := aux_lem_21500 M.subtype κ' κ₁ (fun c hc => hc)
      (fun c hc => ⟨⟨c, Subfield.subset_closure (Or.inl hc)⟩, hc, rfl⟩) hT.1
    have ht : t = M.subtype ∘ T := funext fun k => congrArg M.subtype (congrFun h_step_23378 k)
    rw [ht]
    exact h
  ·
    intro β
    refine ⟨?_, fun k => ⟨(map_ne_zero ι).mpr (𝒰.ne_zero _ _), fun a => ?_⟩⟩
    · show (J.mapMatrix _).det ≠ 0
      rw [← RingHom.map_det]
      exact (map_ne_zero J).mpr β.2
    · have hu : aux_sym_2267 β k = J (v β k) := (hι' _).symm
      rw [hu, sum_eq_of_derivation_lem_19 ext J aux_sym_6518 T₀ h_step_22130 D₀ hv₀ hd₀ (𝒯.D a) (h_step_27626 a) (v β k), Finset.sum_div]
      refine Finset.sum_congr rfl fun l _ => ?_
      show _ = 𝒯.D a (J (T₀ l)) * J (D₀ l (v β k) / v β k)
      rw [map_div₀, mul_div_assoc]
  ·
    intro c hc
    obtain ⟨c', -, rfl⟩ := Finset.mem_image.mp hc
    simp only [pre]
    split_ifs with h
    · exact h.choose_spec.1
    · exact 𝒯.κ.zero_mem
  ·
    intro F _ _ z hz a b
    have h_step_19002 : ∀ g ∈ G, g ∈ (aux_sym_9060 J z).A := fun g hg => hz _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem J hg)))))
    obtain ⟨hψ, h_step_7688⟩ := hC F (aux_sym_9060 J z) h_step_19002
    have aux_sym_1515 : ∀ y, (aux_sym_9060 J z).val y = z.val (J y) := eq_of_ring_hom_lem_305 J z
    have hj : ∀ β, z.val (ι (P.aux_sym_10671 (𝒰.u β))) ≠ 0 := fun β =>
      aux_lem_253 z (hz _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ β)))))))
        (hz _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ β))))))
        ((map_ne_zero ι).mpr (𝒰.aux_sym_3190 β))
    have hu : ∀ β i, z.val (ι (𝒰.u β i)) ≠ 0 := fun β i =>
      aux_lem_253 z (hz _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (β, i))))))
        (hz _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (β, i)))))
        ((map_ne_zero ι).mpr (𝒰.ne_zero β i))
    have hpre : ∀ c ∈ S, algebraMap K K₁ (pre c) = J c := fun c hc => by
      have h : ∃ c₀ ∈ 𝒯.κ, algebraMap K K₁ c₀ = J c := h_step_46582 c (h_step_8165 c hc)
      simp only [pre, dif_pos h]
      exact h.choose_spec.2
    obtain ⟨a', b', hab⟩ := compare F 𝒰.B B' (Fin P.n) (Fin s') h_step_41867
      (fun β => z.val (ι (P.aux_sym_10671 (𝒰.u β)))) (fun β i => z.val (ι (𝒰.u β i)))
      (fun β => z.val (A β).det) (fun β k => z.val (aux_sym_2267 β k)) (fun c : h_step_41867 => z.val (algebraMap K K₁ (c : K)))
      ((aux_sym_9060 J z).val ψ) N hψ hj hu (by
        intro w μ hμ hy β
        have hS : ∀ c ∈ S, w ((aux_sym_9060 J z).val c) ≤ μ := fun c hc => by
          rw [aux_sym_1515, ← hpre c hc]
          exact hy ⟨pre c, Finset.mem_image_of_mem pre hc⟩
        obtain ⟨e, he0, he1, aux_sym_5187⟩ := h_step_7688 w μ hμ hS β
        have aux_sym_8036 : aux_sym_7846 D₀ (ι' ∘ 𝒰.u β ∘ e) ≠ 0 := fun h0 => he0 (by rw [h0, aux_sym_290])
        have h_step_4656 : (aux_sym_9060 J z).val (ι' (aux_sym_7846 P.aux_sym_1508 (𝒰.u β))) = z.val (ι (P.aux_sym_10671 (𝒰.u β))) := by
          rw [aux_sym_1515, hι', aux_sym_5417]
        have aux_sym_6395 : (aux_sym_9060 J z).val (aux_sym_7846 D₀ (ι' ∘ 𝒰.u β ∘ e)) = z.val (A ⟨(β, e), aux_sym_8036⟩).det := by
          rw [aux_sym_1515]
          exact congrArg z.val (RingHom.map_det J _)
        refine ⟨⟨(β, e), aux_sym_8036⟩, fun i' => ⟨e i', rfl⟩, ?_, fun hw => ?_⟩
        · have h1 := he1
          rw [h_step_4656, aux_sym_6395] at h1
          exact h1
        · have h2 := aux_sym_5187 hw
          rw [h_step_4656, aux_sym_6395] at h2
          exact h2) a b
    refine ⟨a', b', hab.trans_eq ?_⟩
    rw [Finset.sum_coe_sort h_step_41867 fun c => ht (z.val (algebraMap K K₁ c))]

end aux_sym_5167.V.aux_sym_6479.aux_sym_340
