module
public import Proofs.PolynomialRings.AbelianHeightsSumMemMvpoly
public import Proofs.LinearRecurrence.AbelianHeightsLinearRecurrenceMem
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.RingTheory.Regular.RegularSequence

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial Arithmetic2.PolynomialRingsNs260 Arithmetic2.MatrixLinearNs88 TensorProduct

section h_step_hyp_58532

variable {k A : Type} [CommRing k] [CommRing A] [Algebra k A] (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜]
  (J : Ideal A)

abbrev idealSubmoduleDef_2 (d : ℕ) : Submodule k (A ⧸ J) := (𝒜 d).map (Ideal.Quotient.mkₐ k J).toLinearMap

def idealDef_214 : A →+ DirectSum ℕ fun d => idealSubmoduleDef_2 𝒜 J d :=
  (DirectSum.map fun d => ((Ideal.Quotient.mkₐ k J).toLinearMap.submoduleMap (𝒜 d)).toAddMonoidHom).comp
    (DirectSum.decomposeAddEquiv 𝒜).toAddMonoidHom

variable {𝒜 J}

theorem ideal_eq_lem_450 (a : A) (d : ℕ) :
    (idealDef_214 𝒜 J a d : A ⧸ J) = Ideal.Quotient.mk J (DirectSum.decompose 𝒜 a d) := by
  rfl

theorem witt_subspace_eq_zero_lem_236 (matrix_eq_zero_lem_168 : J.IsHomogeneous 𝒜) {a : A} (ha : a ∈ J) :
    idealDef_214 𝒜 J a = 0 := by
  ext d
  rw [ideal_eq_lem_450]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (matrix_eq_zero_lem_168 d ha)

theorem witt_subspace_eq_of_ideal_lem_16 (matrix_eq_zero_lem_168 : J.IsHomogeneous 𝒜) {a b : A}
    (h : Ideal.Quotient.mk J a = Ideal.Quotient.mk J b) :
    idealDef_214 𝒜 J a = idealDef_214 𝒜 J b := by
  rw [← sub_eq_zero, ← map_sub]
  exact witt_subspace_eq_zero_lem_236 matrix_eq_zero_lem_168 (Ideal.Quotient.eq.mp h)

theorem ideal_eq_lem_228 (a : A) :
    DirectSum.coeAddMonoidHom (idealSubmoduleDef_2 𝒜 J) (idealDef_214 𝒜 J a) = Ideal.Quotient.mk J a := by
  have key : ∀ x : DirectSum ℕ fun d => 𝒜 d, DirectSum.coeAddMonoidHom (idealSubmoduleDef_2 𝒜 J)
      (DirectSum.map (fun d => ((Ideal.Quotient.mkₐ k J).toLinearMap.submoduleMap (𝒜 d)).toAddMonoidHom) x) =
      Ideal.Quotient.mk J (DirectSum.coeAddMonoidHom 𝒜 x) := by
    intro x
    induction x using DirectSum.induction_on with
    | zero => rw [map_zero, map_zero, map_zero, map_zero]
    | of d y => rw [DirectSum.map_of, DirectSum.coeAddMonoidHom_of, DirectSum.coeAddMonoidHom_of]; rfl
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  change DirectSum.coeAddMonoidHom _ (DirectSum.map _ (DirectSum.decompose 𝒜 a)) = _
  rw [key]
  congr 1
  exact (DirectSum.decompose 𝒜).symm_apply_apply a

variable (𝒜 J) in
abbrev wittSubspaceDef_962 (matrix_eq_zero_lem_168 : J.IsHomogeneous 𝒜) : DirectSum.Decomposition (idealSubmoduleDef_2 𝒜 J) where
  decompose' y := idealDef_214 𝒜 J (Function.surjInv Ideal.Quotient.mk_surjective y)
  left_inv y := by
    rw [ideal_eq_lem_228]
    exact Function.surjInv_eq _ y
  right_inv z := by
    have artin_galois_eq_lem_782 : ∀ a : A, idealDef_214 𝒜 J (Function.surjInv Ideal.Quotient.mk_surjective
        (Ideal.Quotient.mk J a)) = idealDef_214 𝒜 J a :=
      fun a => witt_subspace_eq_of_ideal_lem_16 matrix_eq_zero_lem_168 (Function.surjInv_eq _ _)
    induction z using DirectSum.induction_on with
    | zero =>
      beta_reduce
      rw [map_zero, ← map_zero (Ideal.Quotient.mk J), artin_galois_eq_lem_782, map_zero]
    | of d y =>
      obtain ⟨y, hy⟩ := y
      obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.mp hy
      rw [DirectSum.coeAddMonoidHom_of]
      change idealDef_214 𝒜 J (Function.surjInv Ideal.Quotient.mk_surjective
        (Ideal.Quotient.mk J x)) = _
      rw [artin_galois_eq_lem_782, idealDef_214, AddMonoidHom.comp_apply]
      change DirectSum.map _ (DirectSum.decompose 𝒜 x) = _
      rw [DirectSum.decompose_of_mem 𝒜 hx, DirectSum.map_of]
      rfl
    | add x y hx hy =>
      obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (DirectSum.coeAddMonoidHom (idealSubmoduleDef_2 𝒜 J) x)
      obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (DirectSum.coeAddMonoidHom (idealSubmoduleDef_2 𝒜 J) y)
      beta_reduce at hx hy ⊢
      rw [map_add, ← ha, ← hb, ← map_add, artin_galois_eq_lem_782, map_add, ← artin_galois_eq_lem_782 a, ← artin_galois_eq_lem_782 b, ha, hb, hx, hy]

variable (𝒜 J) in
abbrev wittSubspaceDef_316 (matrix_eq_zero_lem_168 : J.IsHomogeneous 𝒜) : GradedAlgebra (idealSubmoduleDef_2 𝒜 J) :=
  { wittSubspaceDef_962 𝒜 J matrix_eq_zero_lem_168 with
    one_mem := by
      rw [← map_one (Ideal.Quotient.mkₐ k J)]
      exact Submodule.mem_map_of_mem SetLike.GradedOne.one_mem
    mul_mem := by
      rintro i j - - ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
      change Ideal.Quotient.mk J x * Ideal.Quotient.mk J y ∈ _
      rw [← map_mul]
      exact Submodule.mem_map_of_mem (f := (Ideal.Quotient.mkₐ k J).toLinearMap) (SetLike.GradedMul.mul_mem hx hy) }

end h_step_hyp_58532

section Helpers

theorem witt_subspace_prop_lem_518 {Q L : Type} [CommRing Q] [Field L] [Algebra Q L]
    (hs : ∀ x : L, ∃ a b : Q, algebraMap Q L b ≠ 0 ∧ x * algebraMap Q L b = algebraMap Q L a)
    (hk : ∀ z : Q, algebraMap Q L z = 0 → ∃ s : Q, algebraMap Q L s ≠ 0 ∧ s * z = 0) :
    IsLocalization ((nonZeroDivisors L).comap (algebraMap Q L)) L := by
  refine (isLocalization_iff _ _).mpr ⟨fun s => ?_, fun x => ?_, fun {x y} h => ?_⟩
  · exact Ne.isUnit (mem_nonZeroDivisors_iff_ne_zero.mp (Submonoid.mem_comap.mp s.2))
  · obtain ⟨a, b, hb, h⟩ := hs x
    exact ⟨(a, ⟨b, Submonoid.mem_comap.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr hb)⟩), h⟩
  · obtain ⟨s, hs0, hs⟩ := hk (x - y) (by rw [map_sub, h, sub_self])
    refine ⟨⟨s, Submonoid.mem_comap.mpr (mem_nonZeroDivisors_iff_ne_zero.mpr hs0)⟩, ?_⟩
    rw [← sub_eq_zero, ← mul_sub]
    exact hs

theorem witt_subspace_dvd_lem_20 {A : Type} [CommRing A] [IsDomain A] {a b u v : A} (ha : a ≠ 0)
    (hb : IsSMulRegular (QuotSMulTop a A) b) (core_arithmetic_eq_lem_15176 : v ≠ 0) {m n : ℕ} (h₁ : v ∣ a ^ m * u)
    (h₂ : v ∣ b ^ n * u) : v ∣ u := by
  have step : ∀ x y : A, b * x = a * y → a ∣ x := by
    intro x y h
    have h0 : (Submodule.Quotient.mk x : QuotSMulTop a A) = 0 := by
      apply hb
      change b • Submodule.Quotient.mk x = b • (0 : QuotSMulTop a A)
      rw [smul_zero, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul, h]
      exact Submodule.smul_mem_pointwise_smul y a ⊤ Submodule.mem_top
    rw [Submodule.Quotient.mk_eq_zero] at h0
    obtain ⟨z, -, hz⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp h0
    exact ⟨z, hz.symm⟩
  have h_step_hyp_2902 : ∀ (m : ℕ) (x y : A), b * x = a ^ m * y → a ^ m ∣ x := by
    intro m
    induction m with
    | zero => intro x y _; exact ⟨x, by rw [pow_zero, one_mul]⟩
    | succ m ih =>
      intro x y h
      obtain ⟨x', rfl⟩ := step x (a ^ m * y) (by rw [h, pow_succ']; ring)
      have h' : b * x' = a ^ m * y := mul_left_cancel₀ ha (by rw [pow_succ'] at h; linear_combination h)
      obtain ⟨t, rfl⟩ := ih x' y h'
      exact ⟨t, by ring⟩
  have h_step_hyp_12072 : ∀ (n : ℕ) (x y : A), b ^ n * x = a ^ m * y → a ^ m ∣ x := by
    intro n
    induction n with
    | zero => intro x y h; exact ⟨y, by rw [pow_zero, one_mul] at h; exact h⟩
    | succ n ih =>
      intro x y h
      obtain ⟨t, ht⟩ := ih (b * x) y (by rw [← h]; ring)
      exact h_step_hyp_2902 m x t ht
  obtain ⟨w₁, hw₁⟩ := h₁
  obtain ⟨w₂, hw₂⟩ := h₂
  have h : b ^ n * w₁ = a ^ m * w₂ := mul_left_cancel₀ core_arithmetic_eq_lem_15176 (by linear_combination (-b ^ n) * hw₁ + a ^ m * hw₂)
  obtain ⟨t, rfl⟩ := h_step_hyp_12072 n w₁ w₂ h
  exact ⟨t, mul_left_cancel₀ (pow_ne_zero m ha) (by linear_combination hw₁)⟩

theorem witt_subspace_exists_lem_126 {R K : Type} [CommRing R] [Field K] [Algebra R K] {h : R}
    (hh : algebraMap R K h ≠ 0) {x : K} (hx : x ∈ matrixLinearDef_4 K h) :
    ∃ (m : ℕ) (r : R), algebraMap R K h ^ m * x = algebraMap R K r := by
  unfold matrixLinearDef_4 at hx
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact ⟨1, 1, by rw [pow_one, mul_inv_cancel₀ hh, map_one]⟩
  | algebraMap r => exact ⟨0, r, by rw [pow_zero, one_mul]⟩
  | add x y _ _ hx hy =>
    obtain ⟨m, r, hr⟩ := hx
    obtain ⟨n, s, hs⟩ := hy
    exact ⟨m + n, r * h ^ n + s * h ^ m, by
      rw [map_add, map_mul, map_mul, map_pow, map_pow, ← hr, ← hs]; ring⟩
  | mul x y _ _ hx hy =>
    obtain ⟨m, r, hr⟩ := hx
    obtain ⟨n, s, hs⟩ := hy
    exact ⟨m + n, r * s, by rw [map_mul, ← hr, ← hs]; ring⟩

theorem witt_subspace_mem_lem_350 {k R B : Type} [CommRing k] [CommRing R] [CommRing B] (f : R →+* B)
    (h : R) (hB : ∀ b : B, ∃ (m : ℕ) (r : R), f h ^ m * b = f r) (S : Subring (k ⊗[ℤ] B))
    (hS : ∀ a r, a ⊗ₜ[ℤ] f r ∈ S) (z : k ⊗[ℤ] B) : ∃ m : ℕ, ((1 : k) ⊗ₜ[ℤ] f h) ^ m * z ∈ S := by
  have deriv_coeff_nat_deg_le_lem_6 : ∀ m : ℕ, ((1 : k) ⊗ₜ[ℤ] f h) ^ m ∈ S := fun m => S.pow_mem (hS 1 h) m
  induction z using TensorProduct.inductionOn with
  | tmul a b =>
    obtain ⟨m, r, hr⟩ := hB b
    refine ⟨m, ?_⟩
    rw [Algebra.TensorProduct.tmul_pow, one_pow, Algebra.TensorProduct.tmul_mul_tmul, one_mul, hr]
    exact hS a r
  | add x y hx hy =>
    obtain ⟨m, hm⟩ := hx
    obtain ⟨n, hn⟩ := hy
    refine ⟨m + n, ?_⟩
    have e : ((1 : k) ⊗ₜ[ℤ] f h) ^ (m + n) * (x + y) =
        ((1 : k) ⊗ₜ[ℤ] f h) ^ n * (((1 : k) ⊗ₜ[ℤ] f h) ^ m * x) +
          ((1 : k) ⊗ₜ[ℤ] f h) ^ m * (((1 : k) ⊗ₜ[ℤ] f h) ^ n * y) := by ring
    rw [e]
    exact S.add_mem (S.mul_mem (deriv_coeff_nat_deg_le_lem_6 n) hm) (S.mul_mem (deriv_coeff_nat_deg_le_lem_6 m) hn)

theorem WittSubspaceStruct164 {R K ι : Type} [CommRing R] [Field K] [Algebra R K] [hR : Algebra.FiniteType ℤ R]
    [Finite ι] (h : R) (y : ι → K) (c : ι) : Algebra.FiniteType ℤ (artin_galois_eq_lem_7100 (matrixLinearDef_4 K h) y c) := by
  have h₁ : Algebra.FiniteType R (matrixLinearDef_4 K h) := by
    constructor
    rw [Subalgebra.fg_top]
    exact ⟨{(algebraMap R K h)⁻¹}, by simp [matrixLinearDef_4]⟩
  have h₂ : Algebra.FiniteType ℤ (matrixLinearDef_4 K h) := Algebra.FiniteType.trans (S := R) inferInstance h₁
  exact Algebra.FiniteType.trans (S := matrixLinearDef_4 K h) h₂ inferInstance

theorem WittSubspaceStruct280 {R K ι : Type} [CommRing R] [Field K] [CharZero K]
    [Algebra R K] [hR : Algebra.FiniteType ℤ R] [Finite ι] (h : R) {y : ι → K} (hy : ∀ a, y a ≠ 0) (a c : ι) :
    ∃ N : ℕ, 0 < N ∧ ∀ (k L : Type) [Field k] [CommRing L] [Algebra (k ⊗[ℤ] matrixLinearDef_4 K h) L] [Algebra (matrixLinearDef_4 K h) L]
      (S : Submonoid (k ⊗[ℤ] matrixLinearDef_4 K h)) [IsLocalization S L], (N : k) ≠ 0 →
      (∀ b : matrixLinearDef_4 K h, algebraMap (matrixLinearDef_4 K h) L b = algebraMap (k ⊗[ℤ] matrixLinearDef_4 K h) L (1 ⊗ₜ b)) →
        (1 : L) ⊗ₜ[matrixLinearDef_4 K h] (⟨y a / y c, submodule_abs_mem_lem_46 y a c⟩ : artin_galois_eq_lem_7100 (matrixLinearDef_4 K h) y c) ∈
          nonZeroDivisors (L ⊗[matrixLinearDef_4 K h] artin_galois_eq_lem_7100 (matrixLinearDef_4 K h) y c) :=
  haveI := WittSubspaceStruct164 h y c
  LinearRecurrenceStruct6 fun e =>
    div_ne_zero (hy a) (hy c) (congrArg Subtype.val e)

theorem poly_ne_zero_of_separable_lem {k : Type} [Field k] {q : Polynomial k} (hq : q.Separable) {ω : k}
    (hω : q.IsRoot ω) : (q /ₘ (Polynomial.X - Polynomial.C ω)).eval ω ≠ 0 := by
  intro h
  have h₁ := Polynomial.mul_divByMonic_eq_iff_isRoot.mpr hω
  have h₂ := Polynomial.mul_divByMonic_eq_iff_isRoot.mpr (Polynomial.IsRoot.def.mpr h)
  refine Polynomial.not_isUnit_X_sub_C ω (hq.squarefree _ ⟨(q /ₘ (Polynomial.X - Polynomial.C ω)) /ₘ
    (Polynomial.X - Polynomial.C ω), ?_⟩)
  calc q = (Polynomial.X - Polynomial.C ω) * (q /ₘ (Polynomial.X - Polynomial.C ω)) := h₁.symm
    _ = (Polynomial.X - Polynomial.C ω) * ((Polynomial.X - Polynomial.C ω) *
        ((q /ₘ (Polynomial.X - Polynomial.C ω)) /ₘ (Polynomial.X - Polynomial.C ω))) := by rw [h₂]
    _ = _ := by ring

end Helpers

theorem mvpoly_poly_weighted_homog_prop_lem_4 {σ R S : Type} [CommSemiring R] [CommSemiring S] (f : R →+* S) {w : σ → ℕ}
    {d : ℕ} {G : MvPolynomial σ R} (hG : G.IsWeightedHomogeneous w d) :
    (MvPolynomial.map f G).IsWeightedHomogeneous w d := by
  intro e he
  rw [coeff_map] at he
  exact hG fun h => he (by rw [h, map_zero])

namespace Cone

variable (𝒞 : Cone) {k : Type} [Field k] (u : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) (ω : k)

def mvpolyPolyMvpolyDef_118 : 𝒞.MvpolyPolyStruct298 →+* MvPolynomial (𝒞.θ ⊕ 𝒞.η) k ⧸ 𝒞.mvpolyPolyIdealDef_128 u ω :=
  Ideal.Quotient.lift 𝒞.I ((Ideal.Quotient.mk _).comp (MvPolynomial.map (Int.castRingHom k))) fun _ hG =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hG))

theorem mvpoly_poly_ideal_eq_lem_134 (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    𝒞.mvpolyPolyMvpolyDef_118 u ω (𝒞.zmodDef_152 G) = Ideal.Quotient.mk _ (MvPolynomial.map (Int.castRingHom k) G) := rfl

theorem mvpoly_poly_ideal_eq_lem_96 (N : ℕ) (G : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) :
    𝒞.mvpolyPolyMvpolyDef_118 u ω (𝒞.zmodDef_152 (C (N : ℤ) * G)) =
      algebraMap k _ (N : k) * Ideal.Quotient.mk _ (MvPolynomial.map (Int.castRingHom k) G) := by
  rw [mvpoly_poly_ideal_eq_lem_134, map_mul, map_mul, map_C, ← MvPolynomial.algebraMap_eq, Ideal.Quotient.mk_algebraMap,
    map_natCast]

attribute [local instance] MvPolynomial.weightedGradedAlgebra in
theorem submodule_prop_of_mvpoly_poly_lem_2 {u : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ} (hu : u.IsWeightedHomogeneous 𝒞.mvpolyPolyIdealDef 0) :
    (𝒞.mvpolyPolyIdealDef_128 u ω).IsHomogeneous (weightedHomogeneousSubmodule k 𝒞.mvpolyPolyIdealDef) := by
  classical
  set H : Set (MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) := {G | G ∈ 𝒞.I ∧ ∃ d, G.IsWeightedHomogeneous 𝒞.mvpolyPolyIdealDef d}
  have mvpoly_poly_coeff_eq_lem_106 : 𝒞.I.map (MvPolynomial.map (Int.castRingHom k)) =
      Ideal.span (MvPolynomial.map (Int.castRingHom k) '' H) := by
    refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_mono (Set.image_mono fun G hG => hG.1))
    rintro _ ⟨G, hG, rfl⟩
    rw [← DirectSum.sum_support_decompose (weightedHomogeneousSubmodule ℤ 𝒞.mvpolyPolyIdealDef) G, map_sum]
    refine Ideal.sum_mem _ fun i _ => Ideal.subset_span ⟨_, ⟨?_, i, ?_⟩, rfl⟩
    · change ((weightedDecomposition ℤ 𝒞.mvpolyPolyIdealDef).decompose' G i : MvPolynomial _ ℤ) ∈ 𝒞.I
      rw [weightedDecomposition.decompose'_apply]
      exact 𝒞.IsMatrixLinearIffPred80 G hG i
    · exact (mem_weightedHomogeneousSubmodule _ _ _ _).mp (DirectSum.decompose _ G i).2
  have hS : 𝒞.mvpolyPolyIdealDef_128 u ω = Ideal.span (MvPolynomial.map (Int.castRingHom k) '' H ∪
      {MvPolynomial.map (Int.castRingHom k) u - C ω}) := by
    rw [Ideal.span_union, ← mvpoly_poly_coeff_eq_lem_106]
    rfl
  rw [hS]
  apply Ideal.homogeneous_span
  rintro x (⟨G, ⟨-, d, hG⟩, rfl⟩ | hx)
  · exact ⟨d, (mem_weightedHomogeneousSubmodule _ _ _ _).mpr (mvpoly_poly_weighted_homog_prop_lem_4 _ hG)⟩
  · rw [Set.mem_singleton_iff.mp hx]
    refine ⟨0, Submodule.sub_mem _ ?_ ?_⟩
    · exact (mem_weightedHomogeneousSubmodule _ _ _ _).mpr (mvpoly_poly_weighted_homog_prop_lem_4 _ hu)
    · exact (mem_weightedHomogeneousSubmodule _ _ _ _).mpr (isWeightedHomogeneous_C _ _)

end Cone

namespace Cone

variable (𝒞 : Cone) {k : Type} [Field k] {u : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ} {ω : k}

theorem mvpoly_poly_ne_zero_of_prime_lem_10 [(𝒞.mvpolyPolyIdealDef_128 u ω).IsPrime] {Φ : Polynomial ℤ} (hΦ : Polynomial.aeval u Φ ∈ 𝒞.I)
    (hsep : (Φ.map (Int.castRingHom k)).Separable) (hω : (Φ.map (Int.castRingHom k)).IsRoot ω) :
    ∃ e : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k, Ideal.Quotient.mk (𝒞.mvpolyPolyIdealDef_128 u ω) e ≠ 0 ∧
      ∀ G ∈ 𝒞.mvpolyPolyIdealDef_128 u ω, e * G ∈ 𝒞.I.map (MvPolynomial.map (Int.castRingHom k)) := by
  set q := Φ.map (Int.castRingHom k)
  set v := MvPolynomial.map (Int.castRingHom k) u
  set Ψ := q /ₘ (Polynomial.X - Polynomial.C ω)
  refine ⟨Polynomial.aeval v Ψ, fun h => ?_, fun G hG => ?_⟩
  · have core_arithmetic_eq_lem_15176 : Ideal.Quotient.mk (𝒞.mvpolyPolyIdealDef_128 u ω) v = algebraMap k _ ω := by
      rw [← Ideal.Quotient.mk_algebraMap, MvPolynomial.algebraMap_eq]
      exact Ideal.Quotient.eq.mpr (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
    have e : Ideal.Quotient.mk (𝒞.mvpolyPolyIdealDef_128 u ω) (Polynomial.aeval v Ψ) =
        Polynomial.aeval (Ideal.Quotient.mk (𝒞.mvpolyPolyIdealDef_128 u ω) v) Ψ :=
      (Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ k (𝒞.mvpolyPolyIdealDef_128 u ω)) v Ψ).symm
    rw [e, core_arithmetic_eq_lem_15176, Polynomial.aeval_algebraMap_apply, Polynomial.coe_aeval_eq_eval] at h
    exact poly_ne_zero_of_separable_lem hsep hω ((map_eq_zero_iff _ (algebraMap k _).injective).mp h)
  · have key : Polynomial.aeval v Ψ * (v - C ω) ∈ 𝒞.I.map (MvPolynomial.map (Int.castRingHom k)) := by
      have h₁ : Polynomial.aeval v Ψ * (v - C ω) = Polynomial.aeval v q := by
        conv_rhs => rw [← Polynomial.mul_divByMonic_eq_iff_isRoot.mpr hω]
        rw [map_mul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, MvPolynomial.algebraMap_eq, mul_comm]
      have h₂ : Polynomial.aeval v q = MvPolynomial.map (Int.castRingHom k) (Polynomial.aeval u Φ) := by
        show Polynomial.aeval v (Φ.map (Int.castRingHom k)) = _
        rw [← algebraMap_int_eq, Polynomial.aeval_map_algebraMap, algebraMap_int_eq]
        exact Polynomial.aeval_algHom_apply (MvPolynomial.map (Int.castRingHom k)).toIntAlgHom u Φ
      rw [h₁, h₂]
      exact Ideal.mem_map_of_mem _ hΦ
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hG
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hz
    rw [mul_add, show Polynomial.aeval v Ψ * (c * (v - C ω)) = c * (Polynomial.aeval v Ψ * (v - C ω)) by ring]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hy) (Ideal.mul_mem_left _ _ key)

theorem witt_subspace_prop_of_mvpoly_poly_lem_150 [(𝒞.mvpolyPolyIdealDef_128 u ω).IsPrime] {e : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k}
    (he : Ideal.Quotient.mk (𝒞.mvpolyPolyIdealDef_128 u ω) e ≠ 0)
    (h_step_hyp_14332 : ∀ G ∈ 𝒞.mvpolyPolyIdealDef_128 u ω, e * G ∈ 𝒞.I.map (MvPolynomial.map (Int.castRingHom k)))
    {B : Type} [CommRing B] [Algebra 𝒞.MvpolyPolyStruct298 B] (h : 𝒞.MvpolyPolyStruct298)
    (hB : ∀ b : B, ∃ (m : ℕ) (r : 𝒞.MvpolyPolyStruct298),
      algebraMap 𝒞.MvpolyPolyStruct298 B h ^ m * b = algebraMap 𝒞.MvpolyPolyStruct298 B r)
    (hh : 𝒞.mvpolyPolyMvpolyDef_118 u ω h ≠ 0) (L : Type) [Field L]
    [Algebra (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k ⧸ 𝒞.mvpolyPolyIdealDef_128 u ω) L]
    [IsFractionRing (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k ⧸ 𝒞.mvpolyPolyIdealDef_128 u ω) L] [Algebra B L]
    (hL : ∀ r, algebraMap B L (algebraMap 𝒞.MvpolyPolyStruct298 B r) =
      algebraMap (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k ⧸ 𝒞.mvpolyPolyIdealDef_128 u ω) L (𝒞.mvpolyPolyMvpolyDef_118 u ω r)) :
    ∃ (_ : Algebra (k ⊗[ℤ] B) L) (S : Submonoid (k ⊗[ℤ] B)), IsLocalization S L ∧
      ∀ b : B, algebraMap B L b = algebraMap (k ⊗[ℤ] B) L (1 ⊗ₜ b) := by
  let φ : k ⊗[ℤ] B →ₐ[ℤ] L := Algebra.TensorProduct.productMap
    ((algebraMap (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k ⧸ 𝒞.mvpolyPolyIdealDef_128 u ω) L).comp (algebraMap k _)).toIntAlgHom
    (algebraMap B L).toIntAlgHom
  have hφ : ∀ a b, φ (a ⊗ₜ b) = algebraMap (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k ⧸ 𝒞.mvpolyPolyIdealDef_128 u ω) L
      (algebraMap k _ a) * algebraMap B L b := fun a b => Algebra.TensorProduct.productMap_apply_tmul _ _ _ _
  let μ : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k →ₐ[k] k ⊗[ℤ] B :=
    aeval fun v => (1 : k) ⊗ₜ[ℤ] algebraMap 𝒞.MvpolyPolyStruct298 B (𝒞.zmodDef_152 (X v))
  have hμ : ∀ G, μ (MvPolynomial.map (Int.castRingHom k) G) =
      (1 : k) ⊗ₜ[ℤ] algebraMap 𝒞.MvpolyPolyStruct298 B (𝒞.zmodDef_152 G) := by
    intro G
    have : μ.toRingHom.comp (MvPolynomial.map (Int.castRingHom k)) =
        (Algebra.TensorProduct.includeRight (R := ℤ) (A := k) (B := B)).toRingHom.comp
          ((algebraMap 𝒞.MvpolyPolyStruct298 B).comp (Ideal.Quotient.mk 𝒞.I)) := by
      apply MvPolynomial.ringHom_ext'
      · exact RingHom.ext_int _ _
      · intro v
        simp [μ]
    exact RingHom.congr_fun this G
  have h_le_hyp_3188 : ∀ G, φ (μ G) = algebraMap (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k ⧸ 𝒞.mvpolyPolyIdealDef_128 u ω) L
      (Ideal.Quotient.mk _ G) := by
    intro G
    have : φ.toRingHom.comp μ.toRingHom =
        (algebraMap (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k ⧸ 𝒞.mvpolyPolyIdealDef_128 u ω) L).comp (Ideal.Quotient.mk _) := by
      apply MvPolynomial.ringHom_ext
      · intro a
        change φ (μ (C a)) = _
        rw [MvPolynomial.aeval_C, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
          RingHom.id_apply, hφ, map_one, mul_one, RingHom.comp_apply, ← MvPolynomial.algebraMap_eq,
          Ideal.Quotient.mk_algebraMap]
      · intro v
        change φ (μ (X v)) = _
        rw [MvPolynomial.aeval_X, hφ, map_one, map_one, one_mul, hL, mvpoly_poly_ideal_eq_lem_134, MvPolynomial.map_X]
        rfl
    exact RingHom.congr_fun this G
  have hrange : ∀ a r, a ⊗ₜ[ℤ] algebraMap 𝒞.MvpolyPolyStruct298 B r ∈ μ.range.toSubring := by
    intro a r
    obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective r
    refine ⟨C a * MvPolynomial.map (Int.castRingHom k) G, ?_⟩
    change μ (C a * _) = _
    rw [map_mul, hμ, MvPolynomial.aeval_C, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
      RingHom.id_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have h_step_hyp_37714 : 𝒞.I.map (MvPolynomial.map (Int.castRingHom k)) ≤ RingHom.ker μ :=
    Ideal.map_le_iff_le_comap.mpr fun G hG => by
      have h_ne_zero_hyp_1506 : 𝒞.zmodDef_152 G = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hG
      rw [Ideal.mem_comap, RingHom.mem_ker, hμ, h_ne_zero_hyp_1506, map_zero,
        TensorProduct.tmul_zero]
  have hinj := IsFractionRing.injective (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k ⧸ 𝒞.mvpolyPolyIdealDef_128 u ω) L
  let _ : Algebra (k ⊗[ℤ] B) L := φ.toRingHom.toAlgebra
  refine ⟨inferInstance, _, witt_subspace_prop_lem_518 (fun x => ?_) (fun z hz => ?_), fun b => ?_⟩
  · obtain ⟨⟨p, q⟩, hpq⟩ := IsLocalization.surj (nonZeroDivisors (MvPolynomial (𝒞.θ ⊕ 𝒞.η) k ⧸ 𝒞.mvpolyPolyIdealDef_128 u ω)) x
    obtain ⟨ga, rfl⟩ := Ideal.Quotient.mk_surjective p
    obtain ⟨gb, hgb⟩ := Ideal.Quotient.mk_surjective (q : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k ⧸ 𝒞.mvpolyPolyIdealDef_128 u ω)
    refine ⟨μ ga, μ gb, ?_, ?_⟩
    · change φ (μ gb) ≠ 0
      rw [h_le_hyp_3188, hgb]
      exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors q.2
    · change x * φ (μ gb) = φ (μ ga)
      rw [h_le_hyp_3188, h_le_hyp_3188, hgb]
      exact hpq
  · change φ z = 0 at hz
    obtain ⟨m, hm⟩ := witt_subspace_mem_lem_350 (algebraMap 𝒞.MvpolyPolyStruct298 B) h hB μ.range.toSubring hrange z
    obtain ⟨g, hg⟩ := hm
    replace hg : μ g = _ := hg
    have hg0 : Ideal.Quotient.mk (𝒞.mvpolyPolyIdealDef_128 u ω) g = 0 := by
      apply hinj
      rw [map_zero, ← h_le_hyp_3188, hg, map_mul, hz, mul_zero]
    refine ⟨μ e * ((1 : k) ⊗ₜ[ℤ] algebraMap 𝒞.MvpolyPolyStruct298 B h) ^ m, ?_, ?_⟩
    · change φ (μ e * _) ≠ 0
      rw [map_mul, map_pow, h_le_hyp_3188, hφ, map_one, map_one, one_mul, hL]
      exact mul_ne_zero ((map_ne_zero_iff _ hinj).mpr he) (pow_ne_zero _ ((map_ne_zero_iff _ hinj).mpr hh))
    · rw [mul_assoc, ← hg, ← map_mul]
      exact RingHom.mem_ker.mp (h_step_hyp_37714 (h_step_hyp_14332 g (Ideal.Quotient.eq_zero_iff_mem.mp hg0)))
  · change algebraMap B L b = φ (1 ⊗ₜ b)
    rw [hφ, map_one, map_one, one_mul]

end Cone

namespace Cone

variable (𝒞 : Cone) {k : Type} [Field k] {u : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ} {ω : k}

theorem weighted_homog_ideal_exists_of_mvpoly_poly_lem {d : ℕ} {c : MvPolynomial (𝒞.θ ⊕ 𝒞.η) k ⧸ 𝒞.mvpolyPolyIdealDef_128 u ω}
    (hc : c ∈ idealSubmoduleDef_2 (weightedHomogeneousSubmodule k 𝒞.mvpolyPolyIdealDef) (𝒞.mvpolyPolyIdealDef_128 u ω) d) :
    ∃ G, G.IsWeightedHomogeneous 𝒞.mvpolyPolyIdealDef d ∧ Ideal.Quotient.mkₐ k (𝒞.mvpolyPolyIdealDef_128 u ω) G = c := by
  obtain ⟨G, hG, h_cont_hyp_150⟩ := Submodule.mem_map.mp hc
  exact ⟨G, hG, h_cont_hyp_150⟩

end Cone

variable {g M : ℕ}

namespace PolynomialRingsNs1592

variable (T : PolynomialRingsNs1592 g M)

theorem core_arithmetic_exists_of_prime_lem_12 {N : ℕ} (hN : 0 < N) (hN₀ : T.N₀ ∣ N) {F : MatrixLinearNs1642 T.cone.MvpolyPolyStruct298 (CoreArithmeticStruct348 g) g}
    (hF : T.ComplexAnalyticStruct8 N F) : ∃ p₀ : ℕ, ∀ p : ℕ, p.Prime → p₀ < p → ∀ (k : Type) [Field k] [CharP k p] (ω : k),
      Polynomial.aeval ω T.Φ = 0 → ∃ (ρ : F.MatrixLinearNs112 k) (π : MvPolynomial (T.cone.θ ⊕ T.cone.η) k →ₐ[k] ρ.Red),
        Function.Surjective π ∧ RingHom.ker π = T.cone.mvpolyPolyIdealDef_128 T.root ω ∧
        (∀ G, ρ.red (T.cone.zmodDef_152 G) = π (map (Int.castRingHom k) G)) ∧
        ∀ d, ∀ c ∈ ρ.grade d, ∃ G, G.IsWeightedHomogeneous T.cone.mvpolyPolyIdealDef d ∧ π G = c := by
  classical
  have key := fun (i : F.Open) (a c : F.val_fld_466) =>
    WittSubspaceStruct280 (K := CoreArithmeticStruct348 g) (F.den i) F.witt_subspace_ne_zero_lem_272 a c
      (hR := by convert (inferInstance : Algebra.FiniteType ℤ T.cone.MvpolyPolyStruct298); exact Subsingleton.elim _ _)
  choose n core_arithmetic_le_lem_1142 hn using key
  refine ⟨N * F.schemes_curves_prop_lem_1272 * ∏ i, ∏ a, ∏ c, n i a c, fun p hp hpp k _ _ ω hω => ?_⟩
  have hpos : 0 < N * F.schemes_curves_prop_lem_1272 * ∏ i, ∏ a, ∏ c, n i a c :=
    Nat.mul_pos (Nat.mul_pos hN hF.val_fld_5708) (Finset.prod_pos fun i _ => Finset.prod_pos fun a _ =>
      Finset.prod_pos fun c _ => core_arithmetic_le_lem_1142 i a c)
  have hcast : ((N * F.schemes_curves_prop_lem_1272 * ∏ i, ∏ a, ∏ c, n i a c : ℕ) : k) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff k p]
    exact Nat.not_dvd_of_pos_of_lt hpos hpp
  simp only [Nat.cast_mul, Nat.cast_prod, ne_eq, mul_eq_zero, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and,
    not_or, not_exists] at hcast
  obtain ⟨⟨h_le_hyp_9864, h_step_hyp_23802⟩, hnk⟩ := hcast
  have h_dvd_hyp_192 : ¬p ∣ T.N₀ := fun h => h_le_hyp_9864 ((CharP.cast_eq_zero_iff k p N).mpr (h.trans hN₀))
  obtain ⟨hprime, hch, hW, -, hreg⟩ := T.fibre p hp h_dvd_hyp_192 k ω hω
  have hsep : (T.Φ.map (Int.castRingHom k)).Separable := by
    have h := (T.prime_separable_dvd_fld p hp h_dvd_hyp_192).map (f := ZMod.castHom (dvd_refl p) k)
    rwa [Polynomial.map_map, RingHom.ext_int ((ZMod.castHom (dvd_refl p) k).comp (Int.castRingHom (ZMod p)))
      (Int.castRingHom k)] at h
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : (T.Φ.map (Int.castRingHom k)).IsRoot ω := by
    rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← algebraMap_int_eq, ← Polynomial.aeval_def]
    exact hω
  obtain ⟨e, he, h_step_hyp_14332⟩ := T.cone.mvpoly_poly_ne_zero_of_prime_lem_10 T.poly_mem_fld hsep witt_subspace_prop_of_mvpoly_poly_lem_138
  let _ : GradedAlgebra (weightedHomogeneousSubmodule k T.cone.mvpolyPolyIdealDef) := weightedGradedAlgebra k T.cone.mvpolyPolyIdealDef
  have matrix_eq_zero_lem_168 := T.cone.submodule_prop_of_mvpoly_poly_lem_2 ω T.weighted_homog_fld_4
  have hden : ∀ i, T.cone.mvpolyPolyMvpolyDef_118 T.root ω (F.den i) ≠ 0 := by
    intro i
    rw [hF.den_eq, PolynomialRingsNs1592.mvpolyPolyDerivDef_4, Cone.mvpoly_poly_ideal_eq_lem_96]
    exact mul_ne_zero ((map_ne_zero_iff _ (algebraMap k _).injective).mpr h_le_hyp_9864)
      fun h => hch _ (T.prop_fld_1976 _) (Ideal.Quotient.eq_zero_iff_mem.mp h)
  refine ⟨{
    Red := MvPolynomial (T.cone.θ ⊕ T.cone.η) k ⧸ T.cone.mvpolyPolyIdealDef_128 T.root ω
    red := T.cone.mvpolyPolyMvpolyDef_118 T.root ω
    grade := idealSubmoduleDef_2 (weightedHomogeneousSubmodule k T.cone.mvpolyPolyIdealDef) (T.cone.mvpolyPolyIdealDef_128 T.root ω)
    IsMatrixLinearIffPred80 := wittSubspaceDef_316 _ _ matrix_eq_zero_lem_168
    prop_fld_456 := ?adjoin
    prop_fld_2044 := ?h_step_hyp_51724
    val_fld_2800 := h_step_hyp_23802
    prop_fld_1772 := hden
    prop_fld_944 := ?jacobian
    matrix_linear_mem_of_val_lem := ?matrix_linear_mem_of_val_lem
    regular := ?regular }, Ideal.Quotient.mkₐ k _, Ideal.Quotient.mkₐ_surjective k _, Ideal.Quotient.mkₐ_ker k _,
    fun G => rfl, fun d c hc => T.cone.weighted_homog_ideal_exists_of_mvpoly_poly_lem hc⟩
  case adjoin =>
    rw [eq_top_iff]
    rintro y -
    obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective y
    induction G using MvPolynomial.induction_on with
    | C a =>
      rw [← MvPolynomial.algebraMap_eq, Ideal.Quotient.mk_algebraMap]
      exact Subalgebra.algebraMap_mem _ a
    | add p q hp hq =>
      rw [map_add]
      exact Subalgebra.add_mem _ hp hq
    | mul_X p v hp =>
      rw [map_mul]
      exact Subalgebra.mul_mem _ hp (Algebra.subset_adjoin ⟨T.cone.zmodDef_152 (X v), by
        rw [Cone.mvpoly_poly_ideal_eq_lem_134, MvPolynomial.map_X]⟩)
  case h_step_hyp_51724 =>
    intro d r hr
    obtain ⟨G, hG, rfl⟩ := T.mvpoly_poly_weighted_homog_eq_lem hF.prop_fld_1128 hr
    exact Submodule.mem_map_of_mem (f := (Ideal.Quotient.mkₐ k _).toLinearMap)
      ((mem_weightedHomogeneousSubmodule _ _ _ _).mpr (mvpoly_poly_weighted_homog_prop_lem_4 _ hG))
  case jacobian =>
    intro f
    rw [hF.deriv_eq_lem_320, Cone.mvpoly_poly_ideal_eq_lem_134]
    exact fun h => hW _ (hF.artinGaloisDef_1556 f).2 (Ideal.Quotient.eq_zero_iff_mem.mp h)
  case matrix_linear_mem_of_val_lem =>
    intro x y hy hxy
    have hunit : IsUnit (algebraMap k (MvPolynomial (T.cone.θ ⊕ T.cone.η) k ⧸ T.cone.mvpolyPolyIdealDef_128 T.root ω)
        (N : k)) := (IsUnit.mk0 _ h_le_hyp_9864).map _
    obtain ⟨a, ha⟩ := hxy (hF.val_fld_904.symm T.k₁)
    obtain ⟨b, hb⟩ := hxy (hF.val_fld_904.symm T.k₂)
    rw [hF.den_eq, Equiv.apply_symm_apply, PolynomialRingsNs1592.mvpolyPolyDerivDef_4, Cone.mvpoly_poly_ideal_eq_lem_96, mul_pow,
      mul_assoc] at ha hb
    have h_eq_hyp_8586 := (RingTheory.Sequence.isWeaklyRegular_cons_iff _ _ _).mp hreg.toIsWeaklyRegular
    have h_eq_hyp_7840 := ((RingTheory.Sequence.isWeaklyRegular_cons_iff _ _ _).mp h_eq_hyp_8586.2).1
    exact witt_subspace_dvd_lem_20 (fun h => hch T.k₁ (T.prop_fld_1976 _) (Ideal.Quotient.eq_zero_iff_mem.mp h)) h_eq_hyp_7840 hy
      ((hunit.pow a).dvd_mul_left.mp ha) ((hunit.pow b).dvd_mul_left.mp hb)
  case regular =>
    intro i L _ _ _ _ hL a c
    have hB : ∀ b : matrixLinearDef_4 (CoreArithmeticStruct348 g) (F.den i), ∃ (m : ℕ) (r : T.cone.MvpolyPolyStruct298),
        algebraMap T.cone.MvpolyPolyStruct298 _ (F.den i) ^ m * b = algebraMap T.cone.MvpolyPolyStruct298 _ r := by
      intro b
      obtain ⟨m, r, hr⟩ := witt_subspace_exists_lem_126
        ((map_ne_zero_iff _ F.injective).mpr (F.den_ne_zero i)) b.2
      exact ⟨m, r, Subtype.ext hr⟩
    obtain ⟨_, S, hS, hcomp⟩ := T.cone.witt_subspace_prop_of_mvpoly_poly_lem_150 he h_step_hyp_14332 (F.den i) hB (hden i) L hL
    exact hn i a c k L S (hnk i a c) hcomp

end PolynomialRingsNs1592

end Arithmetic2.AbelianHeights
