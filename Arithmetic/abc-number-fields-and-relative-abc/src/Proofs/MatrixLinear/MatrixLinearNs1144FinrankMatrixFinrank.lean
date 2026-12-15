import Proofs.WittSubspace.AllDegreesFormLinIndepEqPart2

noncomputable section
namespace Arithmetic2.AllDegreesForm.MatrixLinearNs1144
open NumberField Module

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {K : Type} [Field K]

def finrankMatrixFinrankDef (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)) (c : 𝓞 𝔽) :
    Matrix (Fin (finrank ℚ 𝔽)) (Fin (finrank ℚ 𝔽)) K :=
  (Algebra.leftMulMatrix ω c).map (Int.cast : ℤ → K)

def finrankMatrixFinrankDef_2 (P : ℕ) (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)) (τ : 𝓞 𝔽 →+* K) (f : ℕ) :
    Matrix (Fin f) (Fin (finrank ℚ 𝔽)) K :=
  Matrix.of fun i j => τ (ω j) ^ P ^ (i : ℕ)

variable (P : ℕ) [Fact P.Prime] [CharP K P]

include P in
private theorem artin_galois_ne_lem_104 (τ : 𝓞 𝔽 →+* K) : RingHom.ker τ ≠ ⊥ := by
  intro h
  have hP : ((P : ℕ) : 𝓞 𝔽) ∈ RingHom.ker τ := by
    rw [RingHom.mem_ker, map_natCast, CharP.cast_eq_zero]
  rw [h, Ideal.mem_bot] at hP
  exact (Fact.out : P.Prime).ne_zero (by exact_mod_cast hP)

private theorem artin_galois_eq_lem_926 {τ : 𝓞 𝔽 →+* K} (hτ : RingHom.ker τ ≠ ⊥) :
    (RingHom.ker τ).IsMaximal :=
  have := RingHom.ker_isPrime τ
  Ring.HasFiniteQuotients.maximalOfPrime hτ

private theorem prime_eq_lem_276 {τ : 𝓞 𝔽 →+* K} (hτ : RingHom.ker τ ≠ ⊥) :
    Finite (𝓞 𝔽 ⧸ RingHom.ker τ) :=
  Ring.HasFiniteQuotients.finiteQuotient hτ

omit [NumberField 𝔽] [Fact P.Prime] in
private theorem artin_galois_prop_lem_1566 (τ : 𝓞 𝔽 →+* K) : CharP (𝓞 𝔽 ⧸ RingHom.ker τ) P where
  cast_eq_zero_iff x := by
    rw [← map_eq_zero_iff _ (RingHom.kerLift_injective τ), map_natCast, CharP.cast_eq_zero_iff K P]

theorem card_lt_lem_16 (τ : 𝓞 𝔽 →+* K) : ∃ f : ℕ, 0 < f ∧ Nat.card (𝓞 𝔽 ⧸ RingHom.ker τ) =
    P ^ f := by
  have := artin_galois_eq_lem_926 (artin_galois_ne_lem_104 P τ)
  let := Ideal.Quotient.field (RingHom.ker τ)
  have := prime_eq_lem_276 (artin_galois_ne_lem_104 P τ)
  have := artin_galois_prop_lem_1566 P τ
  let := Fintype.ofFinite (𝓞 𝔽 ⧸ RingHom.ker τ)
  obtain ⟨n, -, hn⟩ := FiniteField.card (𝓞 𝔽 ⧸ RingHom.ker τ) P
  exact ⟨n, n.pos, by rw [Nat.card_eq_fintype_card, hn]⟩

theorem artin_galois_exists_of_card_lem_2 (τ : 𝓞 𝔽 →+* K) {f : ℕ} (hf : Nat.card (𝓞 𝔽 ⧸ RingHom.ker τ) = P ^ f)
    {i j : ℕ}
    (hi : i < f) (hj : j < f) (hij : i ≠ j) : ∃ c, τ c ^ P ^ i ≠ τ c ^ P ^ j := by
  by_contra! h
  wlog hlt : i < j generalizing i j
  · exact this hj hi hij.symm (fun c => (h c).symm) (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
  have := artin_galois_eq_lem_926 (artin_galois_ne_lem_104 P τ)
  let := Ideal.Quotient.field (RingHom.ker τ)
  have := prime_eq_lem_276 (artin_galois_ne_lem_104 P τ)
  have := artin_galois_prop_lem_1566 P τ
  have : ExpChar (𝓞 𝔽 ⧸ RingHom.ker τ) P := ExpChar.prime Fact.out
  let := Fintype.ofFinite (𝓞 𝔽 ⧸ RingHom.ker τ)
  have hR : ∀ x : 𝓞 𝔽 ⧸ RingHom.ker τ, x ^ P ^ (j - i) = x := by
    intro x
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective x
    apply (iterateFrobenius (𝓞 𝔽 ⧸ RingHom.ker τ) P i).injective
    apply RingHom.kerLift_injective τ
    rw [iterateFrobenius_def, iterateFrobenius_def, ← pow_mul, ← pow_add, Nat.sub_add_cancel hlt.le,
      map_pow, map_pow, RingHom.kerLift_mk]
    exact (h c).symm
  have hP : 1 < P := (Fact.out : P.Prime).one_lt
  have coeff_ne_zero_of_val_lem := FiniteField.X_pow_card_pow_sub_X_ne_zero (𝓞 𝔽 ⧸ RingHom.ker τ)
      (Nat.sub_ne_zero_of_lt hlt) hP
  have hle := Polynomial.card_le_degree_of_subset_roots (Z := Finset.univ)
    (p := (Polynomial.X ^ P ^ (j - i) - Polynomial.X : Polynomial (𝓞 𝔽 ⧸ RingHom.ker τ)))
    (fun x _ => (Polynomial.mem_roots coeff_ne_zero_of_val_lem).2 (by simp [hR x]))
  rw [FiniteField.X_pow_card_pow_sub_X_natDegree_eq _ (Nat.sub_ne_zero_of_lt hlt) hP,
      Finset.card_univ,
    ← Nat.card_eq_fintype_card, hf] at hle
  exact absurd hle (not_le.mpr (Nat.pow_lt_pow_right hP (by omega)))

end Arithmetic2.AllDegreesForm.MatrixLinearNs1144

end

namespace Arithmetic2.AllDegreesForm.MatrixLinearNs1144
open NumberField Module

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {K : Type} [Field K] (P : ℕ) [Fact P.Prime]
  [CharP K P]

private theorem ideal_norm_ideal_dvd_lem {J : Ideal (𝓞 𝔽)} (h_lt_hyp_1466 : J ≠ ⊥)
    (matrix_eq_zero_lem_168 : J ⊔ Ideal.span {(P : 𝓞 𝔽)} = ⊤) : ¬ P ∣ Ideal.absNorm J := by
  intro hdvd
  have coeff_ne_zero_of_val_lem : Nat.card (𝓞 𝔽 ⧸ J) ≠ 0 := by
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
    exact fun h => h_lt_hyp_1466 (Ideal.absNorm_eq_zero_iff.mp h)
  have : Finite (𝓞 𝔽 ⧸ J) := Nat.finite_of_card_ne_zero coeff_ne_zero_of_val_lem
  let : Fintype (𝓞 𝔽 ⧸ J) := Fintype.ofFinite _
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card] at hdvd
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card P hdvd
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  have h_step_hyp_38010 : (P : 𝓞 𝔽) * y ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_natCast, ← nsmul_eq_mul, ← hx,
        addOrderOf_nsmul_eq_zero]
  have h1 : (1 : 𝓞 𝔽) ∈ J ⊔ Ideal.span {(P : 𝓞 𝔽)} := matrix_eq_zero_lem_168 ▸ Submodule.mem_top
  obtain ⟨j, hj, z, hz, h_step_hyp_16642⟩ := Submodule.mem_sup.mp h1
  obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  have hy : y ∈ J := by
    have : y = y * j + (P * y) * w := by
      calc y = y * (j + w * P) := by rw [h_step_hyp_16642, mul_one]
        _ = y * j + (P * y) * w := by ring
    rw [this]
    exact J.add_mem (J.mul_mem_left y hj) (J.mul_mem_right w h_step_hyp_38010)
  have h0 : Ideal.Quotient.mk J y = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hy
  rw [h0, addOrderOf_zero] at hx
  exact (Fact.out : P.Prime).one_lt.ne hx

omit [Fact P.Prime] in
private theorem ideal_norm_ideal_finrank_eq_lem_16 :
    Ideal.absNorm (Ideal.span {(P : 𝓞 𝔽)}) = P ^ finrank ℚ 𝔽 := by
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank]

private theorem ideal_ne_lem_26 :
    Ideal.span {(P : 𝓞 𝔽)} ≠ ⊥ ∧ Ideal.span {(P : 𝓞 𝔽)} ≠ ⊤ := by
  have hd : 0 < finrank ℚ 𝔽 := finrank_pos
  have hP1 := (Fact.out : P.Prime).one_lt
  constructor
  · intro h
    have := ideal_norm_ideal_finrank_eq_lem_16 (𝔽 := 𝔽) P
    rw [h, Ideal.absNorm_bot] at this
    exact (pow_ne_zero _ (by omega : P ≠ 0)) this.symm
  · intro h
    have := ideal_norm_ideal_finrank_eq_lem_16 (𝔽 := 𝔽) P
    rw [h, Ideal.absNorm_top] at this
    exact (Nat.one_lt_pow hd.ne' hP1).ne this

private theorem padic_val_ideal_norm_ideal_exists_lem {I : Ideal (𝓞 𝔽)} (hI : I ≠ ⊥) :
    ∃ x ∈ I, x ≠ 0 ∧
      padicValNat P (Ideal.absNorm (Ideal.span {x})) = padicValNat P (Ideal.absNorm I) := by
  obtain ⟨hPb, h_step_hyp_29500⟩ := ideal_ne_lem_26 (𝔽 := 𝔽) P
  have hIP : I * Ideal.span {(P : 𝓞 𝔽)} ≠ 0 := mul_ne_zero hI hPb
  obtain ⟨x, hx⟩ := IsDedekindDomain.exists_sup_span_eq Ideal.mul_le_left hIP
  have hxI : Ideal.span {x} ≤ I := hx ▸ le_sup_right
  obtain ⟨L, hL⟩ := Ideal.dvd_iff_le.mpr hxI
  have hcop : Ideal.span {(P : 𝓞 𝔽)} ⊔ L = ⊤ := by
    apply mul_left_cancel₀ hI
    rw [Ideal.mul_sup, ← hL, hx, Ideal.mul_top]
  have hx0 : x ≠ 0 := by
    rintro rfl
    have h_le_hyp_4022 : L = ⊥ := by
      rw [Set.singleton_zero, Ideal.span_zero] at hL
      exact (mul_eq_zero.mp hL.symm).resolve_left hI
    rw [h_le_hyp_4022, sup_bot_eq] at hcop
    exact h_step_hyp_29500 hcop
  have h_le_hyp_4022 : L ≠ ⊥ := by
    rintro rfl
    rw [Ideal.mul_bot, Ideal.span_singleton_eq_bot] at hL
    exact hx0 hL
  refine ⟨x, hxI (Ideal.mem_span_singleton_self x), hx0, ?_⟩
  have hnI : Ideal.absNorm I ≠ 0 := fun h => hI (Ideal.absNorm_eq_zero_iff.mp h)
  have prop_fld_1452 : Ideal.absNorm L ≠ 0 := fun h => h_le_hyp_4022 (Ideal.absNorm_eq_zero_iff.mp h)
  have hnd : ¬ P ∣ Ideal.absNorm L :=
    ideal_norm_ideal_dvd_lem P h_le_hyp_4022 (by rw [sup_comm]; exact hcop)
  rw [hL, map_mul, padicValNat.mul hnI prop_fld_1452, padicValNat.eq_zero_of_not_dvd hnd, add_zero]

theorem padic_val_ideal_ne_zero_of_card_lem (τ : 𝓞 𝔽 →+* K) {f : ℕ} (hf : Nat.card (𝓞 𝔽 ⧸ RingHom.ker τ) = P ^ f)
    (hP : (P : 𝓞 𝔽) ∉ RingHom.ker τ ^ 2) :
    ∃ a b : 𝓞 𝔽, a ≠ 0 ∧ b ≠ 0 ∧ τ a = 0 ∧ padicValInt P (Algebra.norm ℤ a) ≤ f ∧
      padicValInt P (Algebra.norm ℤ b) + f ≤ finrank ℚ 𝔽 ∧
      ∀ c ∈ RingHom.ker τ, b * c ∈ Ideal.span {(P : 𝓞 𝔽)} := by
  obtain ⟨hPb, -⟩ := ideal_ne_lem_26 (𝔽 := 𝔽) P
  have h_mem_hyp_1020 : (P : 𝓞 𝔽) ∈ RingHom.ker τ := by
    rw [RingHom.mem_ker, map_natCast, CharP.cast_eq_zero]
  have hle : Ideal.span {(P : 𝓞 𝔽)} ≤ RingHom.ker τ := (Ideal.span_singleton_le_iff_mem _).mpr h_mem_hyp_1020
  have h_ne_hyp_294 : RingHom.ker τ ≠ ⊥ := fun h => hPb (le_bot_iff.mp (h ▸ hle))
  have hnorm : Ideal.absNorm (RingHom.ker τ) = P ^ f := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, hf]
  have core_arithmetic_eq_lem_15176 : ∀ x : 𝓞 𝔽, padicValInt P (Algebra.norm ℤ x) =
      padicValNat P (Ideal.absNorm (Ideal.span {x})) := by
    intro x
    rw [Ideal.absNorm_span_singleton]
    rfl
  obtain ⟨a, ha, ha0, hav⟩ := padic_val_ideal_norm_ideal_exists_lem P h_ne_hyp_294
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := Ideal.dvd_iff_le.mpr hle
  have h_lt_hyp_1466 : J ≠ ⊥ := by
    rintro rfl
    rw [Ideal.mul_bot] at matrix_eq_zero_lem_168
    exact hPb matrix_eq_zero_lem_168
  obtain ⟨b, hb, polynomial_rings_eq_lem_496, hbv⟩ := padic_val_ideal_norm_ideal_exists_lem P h_lt_hyp_1466
  refine ⟨a, b, ha0, polynomial_rings_eq_lem_496, (RingHom.mem_ker).mp ha, ?_, ?_, ?_⟩
  · rw [core_arithmetic_eq_lem_15176, hav, hnorm, padicValNat.prime_pow]
  · have h_mem_hyp_1250 : Ideal.absNorm J ≠ 0 := fun h => h_lt_hyp_1466 (Ideal.absNorm_eq_zero_iff.mp h)
    have h_le_hyp_7034 := congrArg (padicValNat P) (ideal_norm_ideal_finrank_eq_lem_16 (𝔽 := 𝔽) P)
    rw [matrix_eq_zero_lem_168, map_mul, hnorm, padicValNat.mul (pow_ne_zero _ (Fact.out : P.Prime).ne_zero) h_mem_hyp_1250,
      padicValNat.prime_pow, padicValNat.prime_pow] at h_le_hyp_7034
    rw [core_arithmetic_eq_lem_15176, hbv]
    omega
  · intro c hc
    rw [matrix_eq_zero_lem_168, mul_comm b c]
    exact Ideal.mul_mem_mul hc hb

end Arithmetic2.AllDegreesForm.MatrixLinearNs1144

namespace Arithmetic2.AllDegreesForm.MatrixLinearNs1144
open NumberField Module

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {K : Type} [Field K] (P : ℕ) [Fact P.Prime]
  [CharP K P]

theorem finrank_matrix_eq_of_ideal_lem (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)) (τ : 𝓞 𝔽 →+* K) {f : ℕ}
    (hf : Nat.card (𝓞 𝔽 ⧸ RingHom.ker τ) = P ^ f) {b : 𝓞 𝔽}
    (hb : ∀ c ∈ RingHom.ker τ, b * c ∈ Ideal.span {(P : 𝓞 𝔽)}) :
    ∃ C : Matrix (Fin (finrank ℚ 𝔽)) (Fin f) K, finrankMatrixFinrankDef ω b = C * finrankMatrixFinrankDef_2 P ω τ f := by
  classical
  let I : Ideal (𝓞 𝔽) := RingHom.ker τ
  let TensorLiouvilleStruct34 : 𝓞 𝔽 ⧸ I →+* K := RingHom.kerLift τ
  have h_eq_hyp_8288 : Function.Injective TensorLiouvilleStruct34 := RingHom.kerLift_injective τ
  have : CharP (𝓞 𝔽 ⧸ I) P := ⟨fun x => by
    rw [← map_eq_zero_iff TensorLiouvilleStruct34 h_eq_hyp_8288, map_natCast, CharP.cast_eq_zero_iff K P]⟩
  have hP : 1 < P := (Fact.out : P.Prime).one_lt
  have : Finite (𝓞 𝔽 ⧸ I) := Nat.finite_of_card_ne_zero (by rw [hf]; positivity)
  let : Fintype (𝓞 𝔽 ⧸ I) := Fintype.ofFinite _
  let : Algebra (ZMod P) (𝓞 𝔽 ⧸ I) := ZMod.algebra _ P
  let : Algebra (ZMod P) K := ZMod.algebra _ P
  have hdim : Module.finrank (ZMod P) (𝓞 𝔽 ⧸ I) = f := by
    have h := Module.card_eq_pow_finrank (K := ZMod P) (V := 𝓞 𝔽 ⧸ I)
    rw [ZMod.card, ← Nat.card_eq_fintype_card, hf] at h
    exact (Nat.pow_right_injective hP h).symm
  let e := (Module.finBasis (ZMod P) (𝓞 𝔽 ⧸ I)).constr K (M' := K)
  have : FiniteDimensional K ((𝓞 𝔽 ⧸ I) →ₗ[ZMod P] K) := LinearEquiv.finiteDimensional e
  have hrank : Module.finrank K ((𝓞 𝔽 ⧸ I) →ₗ[ZMod P] K) = f := by
    rw [← e.finrank_eq, Module.finrank_fin_fun, hdim]
  let ψ : Fin f → (𝓞 𝔽 ⧸ I →+* K) := fun k => (iterateFrobenius K P k).comp TensorLiouvilleStruct34
  let χ : Fin f → ((𝓞 𝔽 ⧸ I) →ₗ[ZMod P] K) := fun k => (ψ k).toAddMonoidHom.toZModLinearMap P
  have hψ : ∀ k (c : 𝓞 𝔽), ψ k (Ideal.Quotient.mk I c) = τ c ^ P ^ (k : ℕ) := fun k c => by
    simp only [ψ, RingHom.comp_apply, iterateFrobenius_def]
    rfl
  have hinj : Function.Injective fun k => ((ψ k : 𝓞 𝔽 ⧸ I →+* K) : 𝓞 𝔽 ⧸ I →* K) := by
    intro i j hij
    by_contra coeff_ne_zero_of_val_lem
    obtain ⟨c, hc⟩ := artin_galois_exists_of_card_lem_2 P τ hf i.isLt j.isLt (fun h => coeff_ne_zero_of_val_lem (Fin.ext h))
    have := DFunLike.congr_fun hij (Ideal.Quotient.mk I c)
    change ψ i (Ideal.Quotient.mk I c) = ψ j (Ideal.Quotient.mk I c) at this
    rw [hψ, hψ] at this
    exact hc this
  have hind : LinearIndependent K χ := by
    have h1 := (linearIndependent_monoidHom (𝓞 𝔽 ⧸ I) K).comp _ hinj
    refine LinearIndependent.of_comp (LinearMap.ltoFun (ZMod P) (𝓞 𝔽 ⧸ I) K K) ?_
    convert h1 using 1
    ext k x
    rfl
  have htop := hind.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, hrank])
  let g : Fin (finrank ℚ 𝔽) → (𝓞 𝔽 →ₗ[ℤ] K) := fun i =>
    ((Int.castAddHom K).comp ((Finsupp.applyAddHom i).comp
      (ω.repr.toAddMonoidHom.comp (AddMonoidHom.mulLeft b)))).toIntLinearMap
  have hg : ∀ i c, g i c = ((ω.repr (b * c) i : ℤ) : K) := fun i c => rfl
  have det_exists_lem_30 : ∀ i, I.restrictScalars ℤ ≤ LinearMap.ker (g i) := by
    intro i c hc
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp (hb c hc)
    rw [LinearMap.mem_ker, hg, ← ha, mul_comm, ← nsmul_eq_mul, map_nsmul, Finsupp.smul_apply,
      nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, CharP.cast_eq_zero, zero_mul]
  let row : Fin (finrank ℚ 𝔽) → ((𝓞 𝔽 ⧸ I) →ₗ[ZMod P] K) := fun i =>
    (((I.restrictScalars ℤ).liftQ (g i) (det_exists_lem_30 i)).comp
      (Submodule.Quotient.restrictScalarsEquiv ℤ
          I).symm.toLinearMap).toAddMonoidHom.toZModLinearMap P
  have artin_galois_le_lem_3434 : ∀ i c, row i (Ideal.Quotient.mk I c) = ((ω.repr (b * c) i : ℤ) : K) := fun i c => rfl
  have hmem : ∀ i, ∃ C : Fin f → K, ∑ k, C k • χ k = row i := fun i =>
    (Submodule.mem_span_range_iff_exists_fun K).mp (htop ▸ Submodule.mem_top)
  choose C hC using hmem
  refine ⟨Matrix.of C, ?_⟩
  ext i j
  have h := LinearMap.congr_fun (hC i) (Ideal.Quotient.mk I (ω j))
  rw [artin_galois_le_lem_3434, LinearMap.sum_apply] at h
  simp only [finrankMatrixFinrankDef, finrankMatrixFinrankDef_2, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul,
      Matrix.mul_apply,
    Matrix.of_apply, ← h, LinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← hψ]
  rfl

end Arithmetic2.AllDegreesForm.MatrixLinearNs1144

section

open scoped Kronecker
noncomputable section
namespace Arithmetic2.AllDegreesForm.MatrixLinearNs1144
open PlacedTensorLiouville Matrix

variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {ι n : Type} [Fintype ι] [Fintype n] [DecidableEq ι]

def matrixDef_320 (ι : Type) [DecidableEq ι] (v : n → K) : Matrix ι (ι × n) K :=
  Matrix.of fun k i => if k = i.1 then v i.2 else 0

def CoreArithmeticNs50 (X : M.Sub (ι × n)) (T : Matrix n n K) : Prop :=
  X.map ((1 : Matrix ι ι K) ⊗ₖ T) ≤ X

theorem matrix_sum_le_lem {κ μ : Type} [Fintype κ] [Fintype μ] (t t' : Matrix κ μ K) (X : M.Sub μ) :
    X.map (t + t') ≤ X.map t ⊔ X.map t' := by
  rintro _ ⟨x, hx, rfl⟩
  rw [matrix_eq_zero_lem_80]
  exact Submodule.add_mem_sup ⟨x, hx, rfl⟩ ⟨x, hx, rfl⟩

theorem core_arithmetic_le_lem_4274 {κ μ : Type} [Fintype κ] [Fintype μ] (s : K) (t : Matrix κ μ K) (X : M.Sub μ) :
    X.map (s • t) ≤ X.map t := by
  rintro _ ⟨x, hx, rfl⟩
  rw [convex_measure_eq_lem_5700]
  exact Submodule.smul_mem _ s ⟨x, hx, rfl⟩

theorem matrix_eq_lem_150 [DecidableEq n] (X : M.Sub (ι × n)) : CoreArithmeticNs50 X 1 := by
  rw [CoreArithmeticNs50, one_kronecker_one, CoreArithmeticNs170.Sub.matrix_eq_lem]

theorem CoreArithmeticNs50.add {X : M.Sub (ι × n)} {T T' : Matrix n n K} (h : CoreArithmeticNs50 X T) (h' : CoreArithmeticNs50 X T') :
    CoreArithmeticNs50 X (T + T') := by
  rw [CoreArithmeticNs50, kronecker_add]
  exact (matrix_sum_le_lem _ _ X).trans (sup_le h h')

theorem CoreArithmeticNs50.smul {X : M.Sub (ι × n)} {T : Matrix n n K} (h : CoreArithmeticNs50 X T) (s : K) :
    CoreArithmeticNs50 X (s • T) := by
  rw [CoreArithmeticNs50, kronecker_smul]
  exact (core_arithmetic_le_lem_4274 s _ X).trans h

theorem matrix_eq_lem_1774 {a b c : Type} [Fintype b] (T : Matrix a b K) (T' : Matrix b c K) :
    (1 : Matrix ι ι K) ⊗ₖ (T * T') = ((1 : Matrix ι ι K) ⊗ₖ T) * ((1 : Matrix ι ι K) ⊗ₖ T') := by
  rw [← mul_kronecker_mul, Matrix.one_mul]

theorem CoreArithmeticNs50.mul {X : M.Sub (ι × n)} {T T' : Matrix n n K} (h : CoreArithmeticNs50 X T) (h' : CoreArithmeticNs50 X T') :
    CoreArithmeticNs50 X (T * T') := by
  rw [CoreArithmeticNs50, matrix_eq_lem_1774, ← CoreArithmeticNs170.Sub.matrix_eq_lem_46]
  exact (CoreArithmeticNs170.Sub.matrix_le_lem_6 _ h').trans h

section FinrankLinIndepSubmoduleStruct2
variable {f : ℕ} (V : Matrix (Fin f) n K)

theorem matrix_eq_lem_1522 [DecidableEq n] : V * (1 : Matrix n n K) =
    diagonal (fun _ : Fin f => (1 : K)) * V := by
  rw [Matrix.mul_one, diagonal_one, Matrix.one_mul]

theorem matrix_linear_eq_of_matrix_lem_1406 {A B : Matrix n n K} {a b : Fin f → K} (hA : V * A = diagonal a * V)
    (hB : V * B = diagonal b * V) : V * (A * B) = diagonal (fun k => a k * b k) * V := by
  rw [← Matrix.mul_assoc, hA, Matrix.mul_assoc, hB, ← Matrix.mul_assoc, diagonal_mul_diagonal]

theorem matrix_linear_eq_of_matrix_lem_1068 {A B : Matrix n n K} {a b : Fin f → K} (hA : V * A = diagonal a * V)
    (hB : V * B = diagonal b * V) : V * (A + B) = diagonal (fun k => a k + b k) * V := by
  rw [Matrix.mul_add, hA, hB, ← Matrix.add_mul, diagonal_add]

theorem matrix_linear_eq_of_matrix_lem_1424 (s : K) {A : Matrix n n K} {a : Fin f → K} (hA : V * A = diagonal a * V) :
    V * (s • A) = diagonal (fun k => s * a k) * V := by
  rw [Matrix.mul_smul, hA, ← Matrix.smul_mul]
  congr 1
  ext i j
  by_cases h : i = j <;> simp [h]

end FinrankLinIndepSubmoduleStruct2

variable {R : Type} (ρ : R → Matrix n n K) {f : ℕ} (V : Matrix (Fin f) n K) (χ : Fin f → R → K)
  (c : Fin f → Fin f → R)

theorem card_norm_ne_lem [DecidableEq n] (X : M.Sub (ι × n)) (hX : ∀ r, CoreArithmeticNs50 X (ρ r))
    (hχ : ∀ r, V * ρ r = diagonal (fun i => χ i r) * V)
    (hc : ∀ i j, i ≠ j → χ i (c i j) ≠ χ j (c i j))
    (i : Fin f) : ∃ D, CoreArithmeticNs50 X D ∧ V * D = diagonal (Pi.single i (1 : K)) * V := by
  classical
  let g : Fin f → Fin f → K := fun j k =>
      (χ i (c i j) - χ j (c i j))⁻¹ * (χ k (c i j) + -χ j (c i j) * 1)
  have key : ∀ s : Finset (Fin f), ∃ D, CoreArithmeticNs50 X D ∧ V * D =
      diagonal (fun k => ∏ j ∈ s, g j k) * V := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, matrix_eq_lem_150 X, by simp⟩
    | insert j s hj ih =>
      obtain ⟨D, hD, h_step_hyp_26468⟩ := ih
      have h1 := matrix_linear_eq_of_matrix_lem_1068 V (hχ (c i j)) (matrix_linear_eq_of_matrix_lem_1424 V (-χ j (c i j)) (matrix_eq_lem_1522 V))
      have h2 := matrix_linear_eq_of_matrix_lem_1406 V (matrix_linear_eq_of_matrix_lem_1424 V (χ i (c i j) - χ j (c i j))⁻¹ h1) h_step_hyp_26468
      refine ⟨_, (((hX _).add ((matrix_eq_lem_150 X).smul _)).smul _).mul hD, h2.trans ?_⟩
      congr 2
      funext k
      rw [Finset.prod_insert hj]
  obtain ⟨D, hD, h_step_hyp_26468⟩ := key (Finset.univ.erase i)
  refine ⟨D, hD, h_step_hyp_26468.trans ?_⟩
  congr 2
  funext k
  by_cases hk : k = i
  · subst hk
    rw [Pi.single_eq_same]
    refine Finset.prod_eq_one fun j hj => ?_
    have coeff_ne_zero_of_val_lem := sub_ne_zero.2 (hc k j (Finset.ne_of_mem_erase hj).symm)
    simp only [g, mul_one, ← sub_eq_add_neg]
    exact inv_mul_cancel₀ coeff_ne_zero_of_val_lem
  · rw [Pi.single_eq_of_ne hk]
    exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hk, Finset.mem_univ _⟩) (by simp [g])

theorem matrix_eq_lem_702 (x : ι × n → M.W) (k : ι) (i : Fin f) :
    arithmeticAction M.W ((1 : Matrix ι ι K) ⊗ₖ V) x (k, i) = arithmeticAction M.W (matrixDef_320 ι (V i)) x k := by
  simp only [matrix_sum_iff_lem_12, kroneckerMap_apply, matrixDef_320, of_apply, one_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs <;> simp

omit [Fintype ι] [Fintype n] in
theorem matrix_ne_lem_18 (s : K) (v : n → K) : matrixDef_320 ι (fun l => s * v l) = s • matrixDef_320 ι v := by
  ext k p
  simp only [matrixDef_320, of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem matrix_eq_lem_1162 [DecidableEq n] (X : M.Sub (ι × n)) (hX : ∀ r, CoreArithmeticNs50 X (ρ r))
    (hχ : ∀ r, V * ρ r = diagonal (fun i => χ i r) * V)
    (hc : ∀ i j, i ≠ j → χ i (c i j) ≠ χ j (c i j)) :
    X.map ((1 : Matrix ι ι K) ⊗ₖ V) = CoreArithmeticNs170.Sub.coreArithmeticDef_34 fun i => X.map (matrixDef_320 ι (V i)) := by
  classical
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    refine CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6.2 fun i => ⟨x, hx, ?_⟩
    funext k
    exact (matrix_eq_lem_702 V x k i).symm
  · intro z hz
    have hz' := fun i => CoreArithmeticNs170.Sub.matrix_linear_iff_lem_6.1 hz i
    choose y hy hyz using hz'
    choose D hD h_step_hyp_26468 using card_norm_ne_lem ρ V χ c X hX hχ hc
    refine ⟨∑ i, arithmeticAction M.W ((1 : Matrix ι ι K) ⊗ₖ D i) (y i),
      Submodule.sum_mem _ fun i _ => hD i ⟨y i, hy i, rfl⟩, ?_⟩
    funext ⟨k, j⟩
    rw [map_sum, Finset.sum_apply]
    have e : ∀ i, arithmeticAction M.W ((1 : Matrix ι ι K) ⊗ₖ V) (arithmeticAction M.W ((1 : Matrix ι ι K) ⊗ₖ D i) (y i))
        (k, j) =
        (Pi.single i (1 : K) : Fin f → K) j • arithmeticAction M.W (matrixDef_320 ι (V j)) (y i) k := by
      intro i
      have row : (diagonal (Pi.single i (1 : K)) * V) j = fun l =>
          (Pi.single i (1 : K) : Fin f → K) j * V j l :=
        funext fun l => diagonal_mul _ _ _ _
      rw [← core_arithmetic_eq_lem_24950, ← matrix_eq_lem_1774, h_step_hyp_26468 i, matrix_eq_lem_702, row, matrix_ne_lem_18, convex_measure_eq_lem_5700,
          Pi.smul_apply]
    simp only [e]
    rw [Finset.sum_eq_single j (fun i _ hi => by rw [Pi.single_eq_of_ne' hi, zero_smul]) (by simp),
      Pi.single_eq_same, one_smul, hyz j]

theorem matrix_sum_eq_lem_62 [DecidableEq n] (X : M.Sub (ι × n)) (hX : ∀ r, CoreArithmeticNs50 X (ρ r))
    (hχ : ∀ r, V * ρ r = diagonal (fun i => χ i r) * V)
    (hc : ∀ i j, i ≠ j → χ i (c i j) ≠ χ j (c i j)) :
    ConvexMeasureNs826.matrixLinearDef_900 (X.map ((1 : Matrix ι ι K) ⊗ₖ V)) = ∑ i, ConvexMeasureNs826.matrixLinearDef_900 (X.map (matrixDef_320 ι (V i))) := by
  rw [matrix_eq_lem_1162 ρ V χ c X hX hχ hc, ConvexMeasureNs826.card_sum_eq_lem_26]

theorem matrix_le_lem_134 (X : M.Sub (ι × n)) {A : Matrix n n K} (hA : V * A = 0)
    (h_log_hyp_334 : CoreArithmeticNs50 X A) :
    ConvexMeasureNs826.matrixLinearDef_900 (X.map ((1 : Matrix ι ι K) ⊗ₖ V)) + ConvexMeasureNs826.matrixLinearDef_900 (X.map ((1 : Matrix ι ι K) ⊗ₖ A)) ≤
        ConvexMeasureNs826.matrixLinearDef_900 X := by
  have h := ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 ((1 : Matrix ι ι K) ⊗ₖ V) X
  have hle : X.map ((1 : Matrix ι ι K) ⊗ₖ A) ≤ X ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 ((1 : Matrix ι ι K) ⊗ₖ V) ⊥ := by
    refine le_inf h_log_hyp_334 (CoreArithmeticNs170.Sub.matrix_iff_lem_18.1 ?_)
    rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46, ← matrix_eq_lem_1774, hA, kronecker_zero, CoreArithmeticNs170.Sub.matrix_abs_lt_lem_54]
  linarith [ConvexMeasureNs826.tendsto_mono_exists_lem_2.monotone hle]

theorem matrix_le_lem_38 {κ : Type} [Fintype κ] (X : M.Sub (ι × n)) {B : Matrix n n K}
    (C : Matrix n κ K)
    (W : Matrix κ n K) (hB : B = C * W) :
    ConvexMeasureNs826.matrixLinearDef_900 (X.map ((1 : Matrix ι ι K) ⊗ₖ B)) ≤ ConvexMeasureNs826.matrixLinearDef_900 (X.map ((1 : Matrix ι ι K) ⊗ₖ W)) := by
  rw [hB, matrix_eq_lem_1774, ← CoreArithmeticNs170.Sub.matrix_eq_lem_46]
  exact ConvexMeasureNs826.matrix_le_lem_96 _ _

end Arithmetic2.AllDegreesForm.MatrixLinearNs1144

end

end
