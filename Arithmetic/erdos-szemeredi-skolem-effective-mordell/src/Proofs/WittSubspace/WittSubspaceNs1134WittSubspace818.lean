module
public import Proofs.WittSubspace.WittSubspaceNs66DefsPrime202

@[expose] public section

noncomputable section
namespace Arithmetic2.V.WittSubspaceNs66.WittSubspaceNs1134
open MvPolynomial WittJetPolynomials PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 Arithmetic2.WittSubspaceWeightNs10.IsValidWittAuxiliaryPolynomial Arithmetic2.WittSubspaceWeightNs10.WittSubspaceWeightsNs4 Arithmetic2.V.EffectiveForm
open Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 (MatrixLinearNs166 wittMvpolyPolyDef_6)
open Arithmetic2.WittSubspaceWeightNs10.Core (PolynomialRingsNs1582)

variable {p : ℕ} [Fact p.Prime] {m : ℕ}

def wittSubspaceDef_818 (p m : ℕ) {κ : Type} (a : CombinatoricsGraphNs4 fun _ : κ => m + 1) : ℕ :=
  Finsupp.weight (fun v : ConvexMeasureNs106 fun _ : κ => m + 1 => primeDef_202 p m v.1.2) a

def polynomialRingsDef_872 (p m : ℕ) {μ ν : Type} (a : CombinatoricsGraphNs4 fun _ : μ ⊕ ν => m + 1) : ℕ :=
  Finsupp.weight
    (fun v : ConvexMeasureNs106 fun _ : μ ⊕ ν => m + 1 => Sum.elim (fun _ => 0) (fun _ => p ^ v.1.2) v.1.1) a

def idealDef_182 (p m : ℕ) (μ ν Ω : Type) [Field Ω] (t d : ℕ) :
    Ideal (CoreArithmeticNs16 Ω fun _ : μ ⊕ ν => m + 1) where
  carrier := {P | ∀ a ∈ P.support, d ≤ polynomialRingsDef_872 p m a ∨ t ≤ wittSubspaceDef_818 p m a}
  zero_mem' := by simp
  add_mem' := by
    classical
    intro P Q hP hQ a ha
    rcases Finset.mem_union.1 (support_add ha) with h | h
    · exact hP a h
    · exact hQ a h
  smul_mem' := by
    classical
    intro c P hP a ha
    rw [smul_eq_mul] at ha
    obtain ⟨b, -, a', ha', rfl⟩ := Finset.mem_add.1 (support_mul c P ha)
    rcases hP a' ha' with h | h
    · left
      exact h.trans (by unfold polynomialRingsDef_872; rw [map_add]; exact Nat.le_add_left _ _)
    · right
      exact h.trans (by unfold wittSubspaceDef_818; rw [map_add]; exact Nat.le_add_left _ _)

def idealDef_272 (p m : ℕ) (κ S : Type) [CommRing S] (t : ℕ) : Ideal (CoreArithmeticNs16 S fun _ : κ => m + 1) where
  carrier := {P | WittSubspaceWeightNs2 p m t P}
  zero_mem' := by simp [WittSubspaceWeightNs2]
  add_mem' := by
    classical
    intro P Q hP hQ a ha
    rcases Finset.mem_union.1 (support_add ha) with h | h
    · exact hP a h
    · exact hQ a h
  smul_mem' := by
    classical
    intro c P hP a ha
    rw [smul_eq_mul] at ha
    obtain ⟨b, -, a', ha', rfl⟩ := Finset.mem_add.1 (support_mul c P ha)
    exact (hP a' ha').trans (by rw [map_add]; exact Nat.le_add_left _ _)

def polyDef_122 {μ ν : Type} (v : ConvexMeasureNs106 fun _ : μ => m + 1) : ConvexMeasureNs106 fun _ : μ ⊕ ν => m + 1 :=
  ⟨(.inl v.1.1, v.1.2), v.2⟩

def polyDef_120 (p m : ℕ) (μ ν Ω : Type) [Field Ω] :
    (CoreArithmeticNs16 Ω fun _ : μ ⊕ ν => m + 1) →ₐ[Ω] Polynomial (CoreArithmeticNs16 Ω fun _ : μ ⊕ ν => m + 1) :=
  aeval fun v =>
    Polynomial.X ^ Sum.elim (fun _ => 0) (fun _ => p ^ v.1.2) v.1.1 * Polynomial.C (X v)

def wittMvpolyPolyDef_22 {K Ω σ ν : Type} [Field K] [Field Ω] [Algebra K Ω]
    (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) :
    σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p Ω) :=
  Sum.elim 0 fun i => (ρ i).map (WittVector.map (algebraMap K Ω))


omit [Fact p.Prime] in
theorem supp_iff_lem_34 {μ ν Ω : Type} [Field Ω] {t d : ℕ}
    {P : CoreArithmeticNs16 Ω fun _ : μ ⊕ ν => m + 1} :
    P ∈ idealDef_182 p m μ ν Ω t d ↔ ∀ a ∈ P.support, d ≤ polynomialRingsDef_872 p m a ∨ t ≤ wittSubspaceDef_818 p m a :=
  Iff.rfl

omit [Fact p.Prime] in
theorem witt_subspace_mem_lem_454 {μ ν Ω : Type} [Field Ω] {t d e : ℕ} {P P' : CoreArithmeticNs16 Ω fun _ : μ ⊕ ν => m + 1}
    (hP : P ∈ idealDef_182 p m μ ν Ω t d) (hP' : P' ∈ idealDef_182 p m μ ν Ω t e) :
    P * P' ∈ idealDef_182 p m μ ν Ω t (d + e) := by
  classical
  rw [supp_iff_lem_34] at hP hP' ⊢
  intro a ha
  obtain ⟨b, hb, c, hc, rfl⟩ := Finset.mem_add.mp (support_mul P P' ha)
  have hr : polynomialRingsDef_872 p m (b + c) = polynomialRingsDef_872 p m b + polynomialRingsDef_872 p m c := by
    simp only [polynomialRingsDef_872, map_add]
  have hl : wittSubspaceDef_818 p m (b + c) = wittSubspaceDef_818 p m b + wittSubspaceDef_818 p m c := by
    simp only [wittSubspaceDef_818, map_add]
  rcases hP b hb with h1 | h1 <;> rcases hP' c hc with h2 | h2 <;>
    first | (left; omega) | (right; omega)

omit [Fact p.Prime] in
theorem witt_subspace_mem_lem_434 {μ ν Ω : Type} [Field Ω] {t : ℕ} (P : CoreArithmeticNs16 Ω fun _ : μ ⊕ ν => m + 1) :
    P ∈ idealDef_182 p m μ ν Ω t 0 :=
  supp_iff_lem_34.mpr fun _ _ => Or.inl (Nat.zero_le _)

omit [Fact p.Prime] in
theorem witt_subspace_le_lem_1022 {μ ν Ω : Type} [Field Ω] {t d d' : ℕ} (h : d' ≤ d) :
    idealDef_182 p m μ ν Ω t d ≤ idealDef_182 p m μ ν Ω t d' := by
  intro P hP
  rw [supp_iff_lem_34] at hP ⊢
  intro a ha
  rcases hP a ha with h1 | h1
  · exact Or.inl (h.trans h1)
  · exact Or.inr h1

omit [Fact p.Prime] in
theorem sum_eq_lem_2140 {μ ν : Type} [Fintype ν] [DecidableEq μ] [DecidableEq ν]
    (a : CombinatoricsGraphNs4 fun _ : μ ⊕ ν => m + 1) : polynomialRingsDef_872 p m a = ∑ k, absDef_436 p a (.inr k) := by
  simp only [polynomialRingsDef_872, absDef_436, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  rcases v with ⟨⟨l | k, j⟩, hj⟩
  · simp
  · simp

omit [Fact p.Prime] in
theorem witt_subspace_mem_lem_68 {μ ν Ω : Type} [Field Ω] {t d : ℕ} {P : CoreArithmeticNs16 Ω fun _ : μ ⊕ ν => m + 1}
    (h : P ∈ idealDef_182 p m μ ν Ω t d) (e : ℕ) : P ^ e ∈ idealDef_182 p m μ ν Ω t (e * d) := by
  induction e with
  | zero => simpa using witt_subspace_mem_lem_434 (p := p) (t := t) (1 : CoreArithmeticNs16 Ω fun _ : μ ⊕ ν => m + 1)
  | succ n ih => rw [pow_succ, Nat.succ_mul]; exact witt_subspace_mem_lem_454 ih h

omit [Fact p.Prime] in
theorem witt_subspace_mem_lem_148 {μ ν ν' Ω : Type} [Field Ω] {t : ℕ}
    (g : (ConvexMeasureNs106 fun _ : ν' => m + 1) → CoreArithmeticNs16 Ω fun _ : μ ⊕ ν => m + 1)
    (hg : ∀ u, g u ∈ idealDef_182 p m μ ν Ω t (p ^ u.1.2)) (a : CombinatoricsGraphNs4 fun _ : ν' => m + 1) :
    a.prod (fun u e => g u ^ e) ∈ idealDef_182 p m μ ν Ω t (a.sum fun u e => e * p ^ u.1.2) := by
  classical
  unfold Finsupp.prod Finsupp.sum
  induction a.support using Finset.induction_on with
  | empty => simpa using witt_subspace_mem_lem_434 (p := p) (t := t) (1 : CoreArithmeticNs16 Ω fun _ : μ ⊕ ν => m + 1)
  | insert u s hu ih =>
    rw [Finset.prod_insert hu, Finset.sum_insert hu]
    exact witt_subspace_mem_lem_454 (witt_subspace_mem_lem_68 (hg u) _) ih

theorem witt_subspace_mem_lem_528 {K μ ν ν' Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {t θ : ℕ}
    (g : (ConvexMeasureNs106 fun _ : ν' => m + 1) → CoreArithmeticNs16 Ω fun _ : μ ⊕ ν => m + 1)
    (hg : ∀ u, g u ∈ idealDef_182 p m μ ν Ω t (p ^ u.1.2))
    {P : CoreArithmeticNs16 K fun _ : ν' => m + 1} (hP : P ∈ IsSubmoduleAbsLePred4 p (fun _ : ν' => m + 1) K 1 θ) :
    aeval g P ∈ idealDef_182 p m μ ν Ω t (θ * p ^ m) := by
  classical
  unfold IsSubmoduleAbsLePred4 at hP
  rw [mem_restrictSupport_iff] at hP
  rw [P.as_sum, map_sum]
  refine Ideal.sum_mem _ fun a ha => ?_
  rw [aeval_monomial]
  refine Ideal.mul_mem_left _ _ (witt_subspace_le_lem_1022 ?_ (witt_subspace_mem_lem_148 g hg a))
  have IsPolyCoeffNatDegLePred6 : (θ : ℝ) ≤ deg_ne_lem p (1 : ν' → ℝ) a := hP (Finset.mem_coe.2 ha)
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have key : deg_ne_lem p (1 : ν' → ℝ) a * (p : ℝ) ^ m = ((a.sum fun u e => e * p ^ u.1.2 : ℕ) : ℝ) := by
    simp only [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum, Finset.sum_mul, Nat.cast_sum, Nat.cast_mul,
      Nat.cast_pow, val_iff_lem_160, Pi.one_apply, one_mul, nsmul_eq_mul]
    refine Finset.sum_congr rfl fun u _ => ?_
    field_simp
    ring
  have h2 : (θ : ℝ) * (p : ℝ) ^ m ≤ ((a.sum fun u e => e * p ^ u.1.2 : ℕ) : ℝ) := by
    rw [← key]; exact mul_le_mul_of_nonneg_right IsPolyCoeffNatDegLePred6 (by positivity)
  exact_mod_cast h2


theorem witt_subspace_mem_of_mvpoly_poly_lem_136 {A B ι : Type} [CommRing A] [CommRing B] (c : A →+* B) (a h : ι → B)
    (I : Ideal B) (hh : ∀ l, h l ∈ I) (f : MvPolynomial ι A) :
    eval₂ c (a + h) f - eval₂ c a f ∈ I := by
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add f g hf hg =>
    have : eval₂ c (a + h) (f + g) - eval₂ c a (f + g) =
        (eval₂ c (a + h) f - eval₂ c a f) + (eval₂ c (a + h) g - eval₂ c a g) := by
      simp only [eval₂_add]; ring
    rw [this]
    exact I.add_mem hf hg
  | mul_X f n hf =>
    have : eval₂ c (a + h) (f * X n) - eval₂ c a (f * X n) =
        (eval₂ c (a + h) f - eval₂ c a f) * a n + eval₂ c (a + h) f * h n := by
      simp only [eval₂_mul, eval₂_X, Pi.add_apply]; ring
    rw [this]
    exact I.add_mem (I.mul_mem_right _ hf) (I.mul_mem_left _ (hh n))

theorem coeff_eq_of_witt_lem {S : Type} [CommRing S] (a b : WittVector p S) (j : ℕ)
    (h : ∀ r ≤ j, a.coeff r = 0) : (a + b).coeff j = b.coeff j := by
  have ha : WittVector.truncate (j + 1) a = 0 := by
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, TruncatedWittVector.coeff_zero]
    exact h i (Nat.lt_succ_iff.mp i.2)
  have := congrArg (TruncatedWittVector.coeff (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1)))
    (map_add (WittVector.truncate (p := p) (R := S) (j + 1)) a b)
  rw [ha, zero_add, WittVector.coeff_truncate, WittVector.coeff_truncate] at this
  exact this

theorem coeff_eq_of_witt_mvpoly_lem {A S ι : Type} [CommRing A] [CommRing S] (c : A →+* WittVector p S)
    (x y : ArtinGaloisNs1088 p ι S) (f : MvPolynomial ι A) (j : ℕ)
    (h : ∀ l, ∀ r ≤ j, (x l).coeff r = (y l).coeff r) :
    (eval₂ c x f).coeff j = (eval₂ c y f).coeff j := by
  have hxy : (⇑(WittVector.truncate (p := p) (R := S) (j + 1)) ∘ x) =
      ⇑(WittVector.truncate (p := p) (R := S) (j + 1)) ∘ y := by
    funext l
    refine TruncatedWittVector.ext fun i => ?_
    simp only [Function.comp_apply, WittVector.coeff_truncate]
    exact h l i (Nat.lt_succ_iff.mp i.2)
  have key : WittVector.truncate (j + 1) (eval₂ c x f) =
      WittVector.truncate (j + 1) (eval₂ c y f) := by
    rw [eval₂_comp_left, eval₂_comp_left, hxy]
  have := congrArg (TruncatedWittVector.coeff (⟨j, Nat.lt_succ_self j⟩ : Fin (j + 1))) key
  simpa only [WittVector.coeff_truncate] using this

theorem coeff_eq_of_witt_mvpoly_lem_4 {K ι S : Type} [Field K] [CommRing S] [Algebra K S]
    (x : ArtinGaloisNs1088 p ι S) (f : MvPolynomial ι (WittVector p K)) {j : ℕ} (hj : j ≤ m) :
    ev K (fun _ : ι => m + 1) x ((wittMvpolyPolyDef_6 p K (threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K) f).coeff j) =
      (wittMvpolyPolyDef_6 p K x f).coeff j := by
  set φ := PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.ev (p := p) K (fun _ : ι => m + 1) x with hφ
  have mvpoly_poly_coeff_eq_lem_106 : (WittVector.map (p := p) φ.toRingHom).comp
      (WittVector.map (algebraMap K (CoreArithmeticNs16 K fun _ : ι => m + 1))) =
        WittVector.map (p := p) (algebraMap K S) := by
    refine RingHom.ext fun a => WittVector.ext fun n => ?_
    simp [WittVector.map_coeff]
  have h1 :
      φ ((wittMvpolyPolyDef_6 p K (PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K) f).coeff j) =
      (WittVector.map (p := p) φ.toRingHom
        (wittMvpolyPolyDef_6 p K (PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.threeSiteGhzOrWittVar p (fun _ : ι => m + 1) K) f)).coeff j := by
    rw [WittVector.map_coeff]; rfl
  rw [h1]
  simp only [Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42.wittMvpolyPolyDef_6, coe_eval₂Hom]
  rw [eval₂_comp_left, mvpoly_poly_coeff_eq_lem_106]
  refine coeff_eq_of_witt_mvpoly_lem _ _ _ f j fun l r hr => ?_
  simp only [Function.comp_apply, WittVector.map_coeff, PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.threeSiteGhzOrWittVar,
    WittVector.coeff_mk]
  split
  · rw [hφ, PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048.ev]
    exact MvPolynomial.aeval_X _ _
  · omega


omit [Fact p.Prime] in
theorem inj_eq_lem_58 {μ ν : Type} : Function.Injective (polyDef_122 (m := m) (μ := μ) (ν := ν)) := by
  intro a b h
  have h' := congrArg Subtype.val h
  simp only [polyDef_122, Prod.mk.injEq, Sum.inl.injEq] at h'
  exact Subtype.ext (Prod.ext h'.1 h'.2)

omit [Fact p.Prime] in
theorem witt_subspace_prop_lem_956 {μ ν S : Type} [CommRing S] {t : ℕ} {P : CoreArithmeticNs16 S fun _ : μ => m + 1}
    (h : WittSubspaceWeightNs2 p m t P) : WittSubspaceWeightNs2 p m t (rename (polyDef_122 (m := m) (ν := ν)) P) := by
  classical
  intro a ha
  rw [support_rename_of_injective inj_eq_lem_58, Finset.mem_image] at ha
  obtain ⟨b, hb, rfl⟩ := ha
  have := h b hb
  rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by intros; simp [add_mul])]
  simpa [Finsupp.weight_apply, polyDef_122] using this

theorem witt_eq_lem_222 {ι μ ν S : Type} [CommRing S] [Fintype μ] [Fintype ν] (x : ArtinGaloisNs1088 p ι S)
    (J : ι → μ → S) (x₀ : ArtinGaloisNs1088 p ι (CoreArithmeticNs16 S fun _ : μ => m + 1)) (h : PolynomialRingsNs100 p m x J x₀) :
    PolynomialRingsNs100 p m x (fun l => Sum.elim (J l) (0 : ν → S))
      fun l => WittVector.map (rename (polyDef_122 (m := m) (ν := ν))).toRingHom (x₀ l) := by
  intro v
  have core_arithmetic_eq_lem_15176 := witt_subspace_prop_lem_956 (ν := ν) (h v)
  have hC : WittVector.map (C : S →+* CoreArithmeticNs16 S fun _ : μ ⊕ ν => m + 1) (x v.1.1) =
      WittVector.map (rename (polyDef_122 (m := m) (ν := ν))).toRingHom
        (WittVector.map C (x v.1.1)) := by
    ext n; simp [WittVector.map_coeff]
  rw [hC, ← map_sub, WittVector.map_coeff]
  convert core_arithmetic_eq_lem_15176 using 1
  rw [map_sub]
  congr 1
  simp only [matrix_linear_prop_of_mvpoly_poly_lem_16, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, C_0,
    zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), zero_mul, Finset.sum_const_zero,
    add_zero, aeval_eq_bind₁, bind₁_X_right, map_sum, map_mul, map_pow, algHom_C, algebraMap_eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  exact (rename_X (R := S) (polyDef_122 (m := m) (ν := ν))
    (⟨(k, v.1.2), v.2⟩ : ConvexMeasureNs106 fun _ : μ => m + 1)).symm

omit [Fact p.Prime] in
theorem sum_eq_lem_2014 {ι κ S : Type} [Fintype κ] [CommRing S] (J : ι → κ → S) (v : ConvexMeasureNs106 fun _ : ι => m + 1) :
    matrix_linear_prop_of_mvpoly_poly_lem_16 p m J (X v) = ∑ k, C (J v.1.1 k ^ p ^ v.1.2) * X ⟨(k, v.1.2), v.2⟩ := by
  unfold matrix_linear_prop_of_mvpoly_poly_lem_16
  exact aeval_X _ _

theorem witt_subspace_prop_lem_464 (h_finrank_le_hyp_46 : IsWittTeichmullerMvpolyEqPred) {ι κ S : Type} [CommRing S] [CharP S p] [Finite ι]
    [Fintype κ] (x : ArtinGaloisNs1088 p ι S) (J₀ J₁ : ι → κ → S) (x₁ y : ArtinGaloisNs1088 p ι (CoreArithmeticNs16 S fun _ : κ => m + 1))
    (h₁ : PolynomialRingsNs100 p m x J₀ x₁) (h₂ : PolynomialRingsNs100 p m 0 J₁ y) : PolynomialRingsNs100 p m x (J₀ + J₁) (x₁ + y) := by
  classical
  have := Fintype.ofFinite ι
  have hz : PolynomialRingsNs100 p m (Sum.elim x 0) (Sum.elim J₀ J₁) (Sum.elim x₁ y) := by
    rintro ⟨⟨l | l, j⟩, hj⟩
    · have := h₁ ⟨(l, j), hj⟩
      erw [sum_eq_lem_2014] at this ⊢
      simpa using this
    · have := h₂ ⟨(l, j), hj⟩
      erw [sum_eq_lem_2014] at this ⊢
      simpa using this
  have h := (h_finrank_le_hyp_46 p m S (ι ⊕ ι) κ (Sum.elim x 0) (Sum.elim J₀ J₁)).2 _ hz ι
    (fun l => X (.inl l) + X (.inr l))
  have e1 : (fun i => eval (Sum.elim x 0)
      (X (.inl i) + X (.inr i) : MvPolynomial (ι ⊕ ι) (WittVector p S))) = x := by
    funext i; simp
  have e2 : (fun i k => ∑ l, (eval (Sum.elim x 0) (pderiv l
      (X (.inl i) + X (.inr i) : MvPolynomial (ι ⊕ ι) (WittVector p S)))).coeff 0 *
        Sum.elim J₀ J₁ l k) = J₀ + J₁ := by
    funext i k
    have hc : ∀ a : ι,
        (if i = a then (1 : WittVector p S) else 0).coeff 0 = if i = a then 1 else 0 :=
      fun a => by split_ifs <;> simp
    simp [pderiv_X, Pi.single_apply, Fintype.sum_sum_type, hc]
  have matrix_linear_eq_lem_9940 : (fun i => eval₂ (WittVector.map C) (Sum.elim x₁ y)
      (X (.inl i) + X (.inr i) : MvPolynomial (ι ⊕ ι) (WittVector p S))) = x₁ + y := by
    funext i; simp
  rw [e1, e2, matrix_linear_eq_lem_9940] at h
  exact h

theorem coeff_eq_of_witt_mvpoly_lem_26 {K ι κ Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [Fintype κ]
    (x : ArtinGaloisNs1088 p ι Ω) (J : ι → κ → Ω) (x' : ArtinGaloisNs1088 p ι (CoreArithmeticNs16 Ω fun _ : κ => m + 1)) (h : PolynomialRingsNs100 p m x J x')
    (f : MvPolynomial ι (WittVector p K)) :
    constantCoeff ((wittMvpolyPolyDef_6 p K x' f).coeff 0) = (wittMvpolyPolyDef_6 p K x f).coeff 0 := by
  have h0 : ∀ l, constantCoeff ((x' l).coeff 0) = (x l).coeff 0 := by
    intro l
    have hA := h ⟨(l, 0), Nat.succ_pos m⟩
    have hc : constantCoeff ((x' l - WittVector.map C (x l)).coeff 0 -
        matrix_linear_prop_of_mvpoly_poly_lem_16 p m J (X ⟨(l, 0), Nat.succ_pos m⟩)) = 0 := by
      by_contra coeff_ne_zero_of_val_lem
      have := hA 0 (by rw [mem_support_iff, ← constantCoeff_eq]; exact coeff_ne_zero_of_val_lem)
      simp at this
    have hs : ∀ a b : WittVector p (CoreArithmeticNs16 Ω fun _ : κ => m + 1),
        (a - b).coeff 0 = a.coeff 0 - b.coeff 0 := fun a b => by
      simpa [WittVector.constantCoeff_apply] using map_sub WittVector.constantCoeff a b
    erw [sum_eq_lem_2014] at hc
    rw [hs] at hc
    simp only [WittVector.map_coeff, pow_zero, pow_one, map_sub, constantCoeff_C, map_sum,
      map_mul] at hc
    rw [Finset.sum_eq_zero (fun k _ => by erw [constantCoeff_X]; exact mul_zero _)] at hc
    rw [sub_zero] at hc
    exact sub_eq_zero.mp hc
  have mvpoly_poly_coeff_eq_lem_106 : (WittVector.map (p := p) (constantCoeff : (CoreArithmeticNs16 Ω fun _ : κ => m + 1) →+* Ω)).comp
      (WittVector.map (algebraMap K (CoreArithmeticNs16 Ω fun _ : κ => m + 1))) =
        WittVector.map (p := p) (algebraMap K Ω) := by
    ext a n
    simp [WittVector.map_coeff]
  calc constantCoeff ((wittMvpolyPolyDef_6 p K x' f).coeff 0)
      = (WittVector.map (p := p) (constantCoeff : (CoreArithmeticNs16 Ω fun _ : κ => m + 1) →+* Ω)
          (wittMvpolyPolyDef_6 p K x' f)).coeff 0 := by
        rw [WittVector.map_coeff]
    _ = (eval₂ (WittVector.map (algebraMap K Ω))
          (fun l => WittVector.map constantCoeff (x' l)) f).coeff 0 := by
        simp only [wittMvpolyPolyDef_6, coe_eval₂Hom]
        rw [eval₂_comp_left, mvpoly_poly_coeff_eq_lem_106]
        rfl
    _ = (wittMvpolyPolyDef_6 p K x f).coeff 0 := by
        simp only [wittMvpolyPolyDef_6, coe_eval₂Hom]
        refine coeff_eq_of_witt_mvpoly_lem _ _ _ _ 0 fun l r hr => ?_
        obtain rfl := Nat.le_zero.mp hr
        rw [WittVector.map_coeff, h0]

end Arithmetic2.V.WittSubspaceNs66.WittSubspaceNs1134
