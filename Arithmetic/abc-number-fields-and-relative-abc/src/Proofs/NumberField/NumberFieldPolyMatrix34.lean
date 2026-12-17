import Proofs.NumberField.NumberFieldMatrixFinrank42

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs2956
open NumberField Module

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {K : Type} [Field K]

def matrixFinrankDef_2 (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)) (c : 𝓞 𝔽) :
    Matrix (Fin (finrank ℚ 𝔽)) (Fin (finrank ℚ 𝔽)) K :=
  (Algebra.leftMulMatrix ω c).map (Int.cast : ℤ → K)

def matrixFinrankRingHomDef_2 (P : ℕ) (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)) (τ : 𝓞 𝔽 →+* K) (f : ℕ) :
    Matrix (Fin f) (Fin (finrank ℚ 𝔽)) K :=
  Matrix.of fun i j => τ (ω j) ^ P ^ (i : ℕ)

variable (P : ℕ) [Fact P.Prime] [CharP K P]

include P in
private theorem ring_hom_ne_lem (τ : 𝓞 𝔽 →+* K) : RingHom.ker τ ≠ ⊥ := by
  intro h
  have hP : ((P : ℕ) : 𝓞 𝔽) ∈ RingHom.ker τ := by
    rw [RingHom.mem_ker, map_natCast, CharP.cast_eq_zero]
  rw [h, Ideal.mem_bot] at hP
  exact (Fact.out : P.Prime).ne_zero (by exact_mod_cast hP)

private theorem ring_hom_lem_3 {τ : 𝓞 𝔽 →+* K} (hτ : RingHom.ker τ ≠ ⊥) :
    (RingHom.ker τ).IsMaximal :=
  have := RingHom.ker_isPrime τ
  Ring.HasFiniteQuotients.maximalOfPrime hτ

private theorem ring_hom_lem_25 {τ : 𝓞 𝔽 →+* K} (hτ : RingHom.ker τ ≠ ⊥) :
    Finite (𝓞 𝔽 ⧸ RingHom.ker τ) :=
  Ring.HasFiniteQuotients.finiteQuotient hτ

omit [NumberField 𝔽] [Fact P.Prime] in
private theorem ring_hom_lem_14 (τ : 𝓞 𝔽 →+* K) : CharP (𝓞 𝔽 ⧸ RingHom.ker τ) P where
  cast_eq_zero_iff x := by
    rw [← map_eq_zero_iff _ (RingHom.kerLift_injective τ), map_natCast, CharP.cast_eq_zero_iff K P]

theorem ring_hom_card_lt_lem (τ : 𝓞 𝔽 →+* K) : ∃ f : ℕ, 0 < f ∧ Nat.card (𝓞 𝔽 ⧸ RingHom.ker τ) =
    P ^ f := by
  have := ring_hom_lem_3 (ring_hom_ne_lem P τ)
  let := Ideal.Quotient.field (RingHom.ker τ)
  have := ring_hom_lem_25 (ring_hom_ne_lem P τ)
  have := ring_hom_lem_14 P τ
  let := Fintype.ofFinite (𝓞 𝔽 ⧸ RingHom.ker τ)
  obtain ⟨n, -, hn⟩ := FiniteField.card (𝓞 𝔽 ⧸ RingHom.ker τ) P
  exact ⟨n, n.pos, by rw [Nat.card_eq_fintype_card, hn]⟩

theorem ne_of_ring_hom_card_lem (τ : 𝓞 𝔽 →+* K) {f : ℕ} (hf : Nat.card (𝓞 𝔽 ⧸ RingHom.ker τ) = P ^ f)
    {i j : ℕ}
    (hi : i < f) (hj : j < f) (hij : i ≠ j) : ∃ c, τ c ^ P ^ i ≠ τ c ^ P ^ j := by
  by_contra! h
  wlog hlt : i < j generalizing i j
  · exact this hj hi hij.symm (fun c => (h c).symm) (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
  have := ring_hom_lem_3 (ring_hom_ne_lem P τ)
  let := Ideal.Quotient.field (RingHom.ker τ)
  have := ring_hom_lem_25 (ring_hom_ne_lem P τ)
  have := ring_hom_lem_14 P τ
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
  have aux_sym_8036 := FiniteField.X_pow_card_pow_sub_X_ne_zero (𝓞 𝔽 ⧸ RingHom.ker τ)
      (Nat.sub_ne_zero_of_lt hlt) hP
  have hle := Polynomial.card_le_degree_of_subset_roots (Z := Finset.univ)
    (p := (Polynomial.X ^ P ^ (j - i) - Polynomial.X : Polynomial (𝓞 𝔽 ⧸ RingHom.ker τ)))
    (fun x _ => (Polynomial.mem_roots aux_sym_8036).2 (by simp [hR x]))
  rw [FiniteField.X_pow_card_pow_sub_X_natDegree_eq _ (Nat.sub_ne_zero_of_lt hlt) hP,
      Finset.card_univ,
    ← Nat.card_eq_fintype_card, hf] at hle
  exact absurd hle (not_le.mpr (Nat.pow_lt_pow_right hP (by omega)))

end aux_sym_5167.aux_sym_10058.AuxNs2956

end

namespace aux_sym_5167.aux_sym_10058.AuxNs2956
open NumberField Module

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {K : Type} [Field K] (P : ℕ) [Fact P.Prime]
  [CharP K P]

private theorem ideal_lem_17 {J : Ideal (𝓞 𝔽)} (h_step_35628 : J ≠ ⊥)
    (aux_sym_5952 : J ⊔ Ideal.span {(P : 𝓞 𝔽)} = ⊤) : ¬ P ∣ Ideal.absNorm J := by
  intro hdvd
  have aux_sym_8036 : Nat.card (𝓞 𝔽 ⧸ J) ≠ 0 := by
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply]
    exact fun h => h_step_35628 (Ideal.absNorm_eq_zero_iff.mp h)
  have : Finite (𝓞 𝔽 ⧸ J) := Nat.finite_of_card_ne_zero aux_sym_8036
  let : Fintype (𝓞 𝔽 ⧸ J) := Fintype.ofFinite _
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card] at hdvd
  obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card P hdvd
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  have h_step_33559 : (P : 𝓞 𝔽) * y ∈ J := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, map_natCast, ← nsmul_eq_mul, ← hx,
        addOrderOf_nsmul_eq_zero]
  have h1 : (1 : 𝓞 𝔽) ∈ J ⊔ Ideal.span {(P : 𝓞 𝔽)} := aux_sym_5952 ▸ Submodule.mem_top
  obtain ⟨j, hj, z, hz, h_step_14654⟩ := Submodule.mem_sup.mp h1
  obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton'.mp hz
  have hy : y ∈ J := by
    have : y = y * j + (P * y) * w := by
      calc y = y * (j + w * P) := by rw [h_step_14654, mul_one]
        _ = y * j + (P * y) * w := by ring
    rw [this]
    exact J.add_mem (J.mul_mem_left y hj) (J.mul_mem_right w h_step_33559)
  have h0 : Ideal.Quotient.mk J y = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hy
  rw [h0, addOrderOf_zero] at hx
  exact (Fact.out : P.Prime).one_lt.ne hx

omit [Fact P.Prime] in
private theorem finrank_ideal_eq_lem_9 :
    Ideal.absNorm (Ideal.span {(P : 𝓞 𝔽)}) = P ^ finrank ℚ 𝔽 := by
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank]

private theorem ideal_ne_lem_9 :
    Ideal.span {(P : 𝓞 𝔽)} ≠ ⊥ ∧ Ideal.span {(P : 𝓞 𝔽)} ≠ ⊤ := by
  have hd : 0 < finrank ℚ 𝔽 := finrank_pos
  have hP1 := (Fact.out : P.Prime).one_lt
  constructor
  · intro h
    have := finrank_ideal_eq_lem_9 (𝔽 := 𝔽) P
    rw [h, Ideal.absNorm_bot] at this
    exact (pow_ne_zero _ (by omega : P ≠ 0)) this.symm
  · intro h
    have := finrank_ideal_eq_lem_9 (𝔽 := 𝔽) P
    rw [h, Ideal.absNorm_top] at this
    exact (Nat.one_lt_pow hd.ne' hP1).ne this

private theorem ideal_ne_zero_lem_3 {I : Ideal (𝓞 𝔽)} (hI : I ≠ ⊥) :
    ∃ x ∈ I, x ≠ 0 ∧
      padicValNat P (Ideal.absNorm (Ideal.span {x})) = padicValNat P (Ideal.absNorm I) := by
  obtain ⟨hPb, h_step_26073⟩ := ideal_ne_lem_9 (𝔽 := 𝔽) P
  have hIP : I * Ideal.span {(P : 𝓞 𝔽)} ≠ 0 := mul_ne_zero hI hPb
  obtain ⟨x, hx⟩ := IsDedekindDomain.exists_sup_span_eq Ideal.mul_le_left hIP
  have hxI : Ideal.span {x} ≤ I := hx ▸ le_sup_right
  obtain ⟨L, hL⟩ := Ideal.dvd_iff_le.mpr hxI
  have hcop : Ideal.span {(P : 𝓞 𝔽)} ⊔ L = ⊤ := by
    apply mul_left_cancel₀ hI
    rw [Ideal.mul_sup, ← hL, hx, Ideal.mul_top]
  have hx0 : x ≠ 0 := by
    rintro rfl
    have h_step_14704 : L = ⊥ := by
      rw [Set.singleton_zero, Ideal.span_zero] at hL
      exact (mul_eq_zero.mp hL.symm).resolve_left hI
    rw [h_step_14704, sup_bot_eq] at hcop
    exact h_step_26073 hcop
  have h_step_14704 : L ≠ ⊥ := by
    rintro rfl
    rw [Ideal.mul_bot, Ideal.span_singleton_eq_bot] at hL
    exact hx0 hL
  refine ⟨x, hxI (Ideal.mem_span_singleton_self x), hx0, ?_⟩
  have hnI : Ideal.absNorm I ≠ 0 := fun h => hI (Ideal.absNorm_eq_zero_iff.mp h)
  have aux_sym_6924 : Ideal.absNorm L ≠ 0 := fun h => h_step_14704 (Ideal.absNorm_eq_zero_iff.mp h)
  have hnd : ¬ P ∣ Ideal.absNorm L :=
    ideal_lem_17 P h_step_14704 (by rw [sup_comm]; exact hcop)
  rw [hL, map_mul, padicValNat.mul hnI aux_sym_6924, padicValNat.eq_zero_of_not_dvd hnd, add_zero]

theorem finrank_ideal_ne_zero_of_card_lem (τ : 𝓞 𝔽 →+* K) {f : ℕ} (hf : Nat.card (𝓞 𝔽 ⧸ RingHom.ker τ) = P ^ f)
    (hP : (P : 𝓞 𝔽) ∉ RingHom.ker τ ^ 2) :
    ∃ a b : 𝓞 𝔽, a ≠ 0 ∧ b ≠ 0 ∧ τ a = 0 ∧ padicValInt P (Algebra.norm ℤ a) ≤ f ∧
      padicValInt P (Algebra.norm ℤ b) + f ≤ finrank ℚ 𝔽 ∧
      ∀ c ∈ RingHom.ker τ, b * c ∈ Ideal.span {(P : 𝓞 𝔽)} := by
  obtain ⟨hPb, -⟩ := ideal_ne_lem_9 (𝔽 := 𝔽) P
  have h_step_12561 : (P : 𝓞 𝔽) ∈ RingHom.ker τ := by
    rw [RingHom.mem_ker, map_natCast, CharP.cast_eq_zero]
  have hle : Ideal.span {(P : 𝓞 𝔽)} ≤ RingHom.ker τ := (Ideal.span_singleton_le_iff_mem _).mpr h_step_12561
  have h_step_35981 : RingHom.ker τ ≠ ⊥ := fun h => hPb (le_bot_iff.mp (h ▸ hle))
  have hnorm : Ideal.absNorm (RingHom.ker τ) = P ^ f := by
    rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, hf]
  have aux_sym_6589 : ∀ x : 𝓞 𝔽, padicValInt P (Algebra.norm ℤ x) =
      padicValNat P (Ideal.absNorm (Ideal.span {x})) := by
    intro x
    rw [Ideal.absNorm_span_singleton]
    rfl
  obtain ⟨a, ha, ha0, hav⟩ := ideal_ne_zero_lem_3 P h_step_35981
  obtain ⟨J, aux_sym_5952⟩ := Ideal.dvd_iff_le.mpr hle
  have h_step_35628 : J ≠ ⊥ := by
    rintro rfl
    rw [Ideal.mul_bot] at aux_sym_5952
    exact hPb aux_sym_5952
  obtain ⟨b, hb, aux_sym_989, hbv⟩ := ideal_ne_zero_lem_3 P h_step_35628
  refine ⟨a, b, ha0, aux_sym_989, (RingHom.mem_ker).mp ha, ?_, ?_, ?_⟩
  · rw [aux_sym_6589, hav, hnorm, padicValNat.prime_pow]
  · have h_step_15334 : Ideal.absNorm J ≠ 0 := fun h => h_step_35628 (Ideal.absNorm_eq_zero_iff.mp h)
    have h_step_25190 := congrArg (padicValNat P) (finrank_ideal_eq_lem_9 (𝔽 := 𝔽) P)
    rw [aux_sym_5952, map_mul, hnorm, padicValNat.mul (pow_ne_zero _ (Fact.out : P.Prime).ne_zero) h_step_15334,
      padicValNat.prime_pow, padicValNat.prime_pow] at h_step_25190
    rw [aux_sym_6589, hbv]
    omega
  · intro c hc
    rw [aux_sym_5952, mul_comm b c]
    exact Ideal.mul_mem_mul hc hb

end aux_sym_5167.aux_sym_10058.AuxNs2956

namespace aux_sym_5167.aux_sym_10058.AuxNs2956
open NumberField Module

variable {𝔽 : Type} [Field 𝔽] [NumberField 𝔽] {K : Type} [Field K] (P : ℕ) [Fact P.Prime]
  [CharP K P]

theorem matrix_finrank_eq_of_ideal_lem (ω : Basis (Fin (finrank ℚ 𝔽)) ℤ (𝓞 𝔽)) (τ : 𝓞 𝔽 →+* K) {f : ℕ}
    (hf : Nat.card (𝓞 𝔽 ⧸ RingHom.ker τ) = P ^ f) {b : 𝓞 𝔽}
    (hb : ∀ c ∈ RingHom.ker τ, b * c ∈ Ideal.span {(P : 𝓞 𝔽)}) :
    ∃ C : Matrix (Fin (finrank ℚ 𝔽)) (Fin f) K, matrixFinrankDef_2 ω b = C * matrixFinrankRingHomDef_2 P ω τ f := by
  classical
  let I : Ideal (𝓞 𝔽) := RingHom.ker τ
  let aux_sym_7745 : 𝓞 𝔽 ⧸ I →+* K := RingHom.kerLift τ
  have h_step_47604 : Function.Injective aux_sym_7745 := RingHom.kerLift_injective τ
  have : CharP (𝓞 𝔽 ⧸ I) P := ⟨fun x => by
    rw [← map_eq_zero_iff aux_sym_7745 h_step_47604, map_natCast, CharP.cast_eq_zero_iff K P]⟩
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
  let ψ : Fin f → (𝓞 𝔽 ⧸ I →+* K) := fun k => (iterateFrobenius K P k).comp aux_sym_7745
  let χ : Fin f → ((𝓞 𝔽 ⧸ I) →ₗ[ZMod P] K) := fun k => (ψ k).toAddMonoidHom.toZModLinearMap P
  have hψ : ∀ k (c : 𝓞 𝔽), ψ k (Ideal.Quotient.mk I c) = τ c ^ P ^ (k : ℕ) := fun k c => by
    simp only [ψ, RingHom.comp_apply, iterateFrobenius_def]
    rfl
  have hinj : Function.Injective fun k => ((ψ k : 𝓞 𝔽 ⧸ I →+* K) : 𝓞 𝔽 ⧸ I →* K) := by
    intro i j hij
    by_contra aux_sym_8036
    obtain ⟨c, hc⟩ := ne_of_ring_hom_card_lem P τ hf i.isLt j.isLt (fun h => aux_sym_8036 (Fin.ext h))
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
  have aux_sym_5181 : ∀ i, I.restrictScalars ℤ ≤ LinearMap.ker (g i) := by
    intro i c hc
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp (hb c hc)
    rw [LinearMap.mem_ker, hg, ← ha, mul_comm, ← nsmul_eq_mul, map_nsmul, Finsupp.smul_apply,
      nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, CharP.cast_eq_zero, zero_mul]
  let row : Fin (finrank ℚ 𝔽) → ((𝓞 𝔽 ⧸ I) →ₗ[ZMod P] K) := fun i =>
    (((I.restrictScalars ℤ).liftQ (g i) (aux_sym_5181 i)).comp
      (Submodule.Quotient.restrictScalarsEquiv ℤ
          I).symm.toLinearMap).toAddMonoidHom.toZModLinearMap P
  have aux_sym_10077 : ∀ i c, row i (Ideal.Quotient.mk I c) = ((ω.repr (b * c) i : ℤ) : K) := fun i c => rfl
  have hmem : ∀ i, ∃ C : Fin f → K, ∑ k, C k • χ k = row i := fun i =>
    (Submodule.mem_span_range_iff_exists_fun K).mp (htop ▸ Submodule.mem_top)
  choose C hC using hmem
  refine ⟨Matrix.of C, ?_⟩
  ext i j
  have h := LinearMap.congr_fun (hC i) (Ideal.Quotient.mk I (ω j))
  rw [aux_sym_10077, LinearMap.sum_apply] at h
  simp only [matrixFinrankDef_2, matrixFinrankRingHomDef_2, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul,
      Matrix.mul_apply,
    Matrix.of_apply, ← h, LinearMap.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← hψ]
  rfl

end aux_sym_5167.aux_sym_10058.AuxNs2956

section

open scoped Kronecker
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs2956
open aux_sym_4249 Matrix

variable {K : Type} [Field K] {M : aux_sym_3844.{0} K} {ι n : Type} [Fintype ι] [Fintype n] [DecidableEq ι]

def matrixDef_116 (ι : Type) [DecidableEq ι] (v : n → K) : Matrix ι (ι × n) K :=
  Matrix.of fun k i => if k = i.1 then v i.2 else 0

def AuxNs99 (X : M.Sub (ι × n)) (T : Matrix n n K) : Prop :=
  X.map ((1 : Matrix ι ι K) ⊗ₖ T) ≤ X

theorem le_of_matrix_lem {κ μ : Type} [Fintype κ] [Fintype μ] (t t' : Matrix κ μ K) (X : M.Sub μ) :
    X.map (t + t') ≤ X.map t ⊔ X.map t' := by
  rintro _ ⟨x, hx, rfl⟩
  rw [aux_eq_lem_4112]
  exact Submodule.add_mem_sup ⟨x, hx, rfl⟩ ⟨x, hx, rfl⟩

theorem aux_le_lem_6595 {κ μ : Type} [Fintype κ] [Fintype μ] (s : K) (t : Matrix κ μ K) (X : M.Sub μ) :
    X.map (s • t) ≤ X.map t := by
  rintro _ ⟨x, hx, rfl⟩
  rw [aux_eq_lem_12521]
  exact Submodule.smul_mem _ s ⟨x, hx, rfl⟩

theorem aux_lem_1283 [DecidableEq n] (X : M.Sub (ι × n)) : AuxNs99 X 1 := by
  rw [AuxNs99, one_kronecker_one, AuxStruct26.Sub.aux_lem_78]

theorem AuxNs99.add {X : M.Sub (ι × n)} {T T' : Matrix n n K} (h : AuxNs99 X T) (h' : AuxNs99 X T') :
    AuxNs99 X (T + T') := by
  rw [AuxNs99, kronecker_add]
  exact (le_of_matrix_lem _ _ X).trans (sup_le h h')

theorem AuxNs99.smul {X : M.Sub (ι × n)} {T : Matrix n n K} (h : AuxNs99 X T) (s : K) :
    AuxNs99 X (s • T) := by
  rw [AuxNs99, kronecker_smul]
  exact (aux_le_lem_6595 s _ X).trans h

theorem matrix_eq_lem_200 {a b c : Type} [Fintype b] (T : Matrix a b K) (T' : Matrix b c K) :
    (1 : Matrix ι ι K) ⊗ₖ (T * T') = ((1 : Matrix ι ι K) ⊗ₖ T) * ((1 : Matrix ι ι K) ⊗ₖ T') := by
  rw [← mul_kronecker_mul, Matrix.one_mul]

theorem AuxNs99.mul {X : M.Sub (ι × n)} {T T' : Matrix n n K} (h : AuxNs99 X T) (h' : AuxNs99 X T') :
    AuxNs99 X (T * T') := by
  rw [AuxNs99, matrix_eq_lem_200, ← AuxStruct26.Sub.aux_eq_lem_195]
  exact (AuxStruct26.Sub.aux_lem_91 _ h').trans h

section finrankSubmoduleLinIndepDef_2
variable {f : ℕ} (V : Matrix (Fin f) n K)

theorem matrix_lem_69 [DecidableEq n] : V * (1 : Matrix n n K) =
    diagonal (fun _ : Fin f => (1 : K)) * V := by
  rw [Matrix.mul_one, diagonal_one, Matrix.one_mul]

theorem eq_of_matrix_lem_928 {A B : Matrix n n K} {a b : Fin f → K} (hA : V * A = diagonal a * V)
    (hB : V * B = diagonal b * V) : V * (A * B) = diagonal (fun k => a k * b k) * V := by
  rw [← Matrix.mul_assoc, hA, Matrix.mul_assoc, hB, ← Matrix.mul_assoc, diagonal_mul_diagonal]

theorem eq_of_matrix_lem_691 {A B : Matrix n n K} {a b : Fin f → K} (hA : V * A = diagonal a * V)
    (hB : V * B = diagonal b * V) : V * (A + B) = diagonal (fun k => a k + b k) * V := by
  rw [Matrix.mul_add, hA, hB, ← Matrix.add_mul, diagonal_add]

theorem eq_of_matrix_lem_938 (s : K) {A : Matrix n n K} {a : Fin f → K} (hA : V * A = diagonal a * V) :
    V * (s • A) = diagonal (fun k => s * a k) * V := by
  rw [Matrix.mul_smul, hA, ← Matrix.smul_mul]
  congr 1
  ext i j
  by_cases h : i = j <;> simp [h]

end finrankSubmoduleLinIndepDef_2

variable {R : Type} (ρ : R → Matrix n n K) {f : ℕ} (V : Matrix (Fin f) n K) (χ : Fin f → R → K)
  (c : Fin f → Fin f → R)

theorem aux_lem_31664 [DecidableEq n] (X : M.Sub (ι × n)) (hX : ∀ r, AuxNs99 X (ρ r))
    (hχ : ∀ r, V * ρ r = diagonal (fun i => χ i r) * V)
    (hc : ∀ i j, i ≠ j → χ i (c i j) ≠ χ j (c i j))
    (i : Fin f) : ∃ D, AuxNs99 X D ∧ V * D = diagonal (Pi.single i (1 : K)) * V := by
  classical
  let g : Fin f → Fin f → K := fun j k =>
      (χ i (c i j) - χ j (c i j))⁻¹ * (χ k (c i j) + -χ j (c i j) * 1)
  have key : ∀ s : Finset (Fin f), ∃ D, AuxNs99 X D ∧ V * D =
      diagonal (fun k => ∏ j ∈ s, g j k) * V := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, aux_lem_1283 X, by simp⟩
    | insert j s hj ih =>
      obtain ⟨D, hD, h_step_23407⟩ := ih
      have h1 := eq_of_matrix_lem_691 V (hχ (c i j)) (eq_of_matrix_lem_938 V (-χ j (c i j)) (matrix_lem_69 V))
      have h2 := eq_of_matrix_lem_928 V (eq_of_matrix_lem_938 V (χ i (c i j) - χ j (c i j))⁻¹ h1) h_step_23407
      refine ⟨_, (((hX _).add ((aux_lem_1283 X).smul _)).smul _).mul hD, h2.trans ?_⟩
      congr 2
      funext k
      rw [Finset.prod_insert hj]
  obtain ⟨D, hD, h_step_23407⟩ := key (Finset.univ.erase i)
  refine ⟨D, hD, h_step_23407.trans ?_⟩
  congr 2
  funext k
  by_cases hk : k = i
  · subst hk
    rw [Pi.single_eq_same]
    refine Finset.prod_eq_one fun j hj => ?_
    have aux_sym_8036 := sub_ne_zero.2 (hc k j (Finset.ne_of_mem_erase hj).symm)
    simp only [g, mul_one, ← sub_eq_add_neg]
    exact inv_mul_cancel₀ aux_sym_8036
  · rw [Pi.single_eq_of_ne hk]
    exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hk, Finset.mem_univ _⟩) (by simp [g])

theorem matrix_eq_lem_80 (x : ι × n → M.W) (k : ι) (i : Fin f) :
    aux_sym_47 M.W ((1 : Matrix ι ι K) ⊗ₖ V) x (k, i) = aux_sym_47 M.W (matrixDef_116 ι (V i)) x k := by
  simp only [aux_sym_9294, kroneckerMap_apply, matrixDef_116, of_apply, one_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs <;> simp

omit [Fintype ι] [Fintype n] in
theorem aux_eq_lem_10594 (s : K) (v : n → K) : matrixDef_116 ι (fun l => s * v l) = s • matrixDef_116 ι v := by
  ext k p
  simp only [matrixDef_116, of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem matrix_eq_lem_131 [DecidableEq n] (X : M.Sub (ι × n)) (hX : ∀ r, AuxNs99 X (ρ r))
    (hχ : ∀ r, V * ρ r = diagonal (fun i => χ i r) * V)
    (hc : ∀ i j, i ≠ j → χ i (c i j) ≠ χ j (c i j)) :
    X.map ((1 : Matrix ι ι K) ⊗ₖ V) = AuxStruct26.Sub.aux_decl_151 fun i => X.map (matrixDef_116 ι (V i)) := by
  classical
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    refine AuxStruct26.Sub.aux_sym_46.2 fun i => ⟨x, hx, ?_⟩
    funext k
    exact (matrix_eq_lem_80 V x k i).symm
  · intro z hz
    have hz' := fun i => AuxStruct26.Sub.aux_sym_46.1 hz i
    choose y hy hyz using hz'
    choose D hD h_step_23407 using aux_lem_31664 ρ V χ c X hX hχ hc
    refine ⟨∑ i, aux_sym_47 M.W ((1 : Matrix ι ι K) ⊗ₖ D i) (y i),
      Submodule.sum_mem _ fun i _ => hD i ⟨y i, hy i, rfl⟩, ?_⟩
    funext ⟨k, j⟩
    rw [map_sum, Finset.sum_apply]
    have e : ∀ i, aux_sym_47 M.W ((1 : Matrix ι ι K) ⊗ₖ V) (aux_sym_47 M.W ((1 : Matrix ι ι K) ⊗ₖ D i) (y i))
        (k, j) =
        (Pi.single i (1 : K) : Fin f → K) j • aux_sym_47 M.W (matrixDef_116 ι (V j)) (y i) k := by
      intro i
      have row : (diagonal (Pi.single i (1 : K)) * V) j = fun l =>
          (Pi.single i (1 : K) : Fin f → K) j * V j l :=
        funext fun l => diagonal_mul _ _ _ _
      rw [← aux_sym_10662, ← matrix_eq_lem_200, h_step_23407 i, matrix_eq_lem_80, row, aux_eq_lem_10594, aux_eq_lem_12521,
          Pi.smul_apply]
    simp only [e]
    rw [Finset.sum_eq_single j (fun i _ hi => by rw [Pi.single_eq_of_ne' hi, zero_smul]) (by simp),
      Pi.single_eq_same, one_smul, hyz j]

theorem matrix_sum_eq_lem_8 [DecidableEq n] (X : M.Sub (ι × n)) (hX : ∀ r, AuxNs99 X (ρ r))
    (hχ : ∀ r, V * ρ r = diagonal (fun i => χ i r) * V)
    (hc : ∀ i j, i ≠ j → χ i (c i j) ≠ χ j (c i j)) :
    aux_sym_3844.aux_sym_6360 (X.map ((1 : Matrix ι ι K) ⊗ₖ V)) = ∑ i, aux_sym_3844.aux_sym_6360 (X.map (matrixDef_116 ι (V i))) := by
  rw [matrix_eq_lem_131 ρ V χ c X hX hχ hc, aux_sym_3844.sum_eq_lem_443]

theorem matrix_le_lem_30 (X : M.Sub (ι × n)) {A : Matrix n n K} (hA : V * A = 0)
    (h_step_34477 : AuxNs99 X A) :
    aux_sym_3844.aux_sym_6360 (X.map ((1 : Matrix ι ι K) ⊗ₖ V)) + aux_sym_3844.aux_sym_6360 (X.map ((1 : Matrix ι ι K) ⊗ₖ A)) ≤
        aux_sym_3844.aux_sym_6360 X := by
  have h := aux_sym_3844.eq_of_matrix_lem_354 ((1 : Matrix ι ι K) ⊗ₖ V) X
  have hle : X.map ((1 : Matrix ι ι K) ⊗ₖ A) ≤ X ⊓ AuxStruct26.Sub.aux_sym_254 ((1 : Matrix ι ι K) ⊗ₖ V) ⊥ := by
    refine le_inf h_step_34477 (AuxStruct26.Sub.iff_of_matrix_lem_7.1 ?_)
    rw [AuxStruct26.Sub.aux_eq_lem_195, ← matrix_eq_lem_200, hA, kronecker_zero, AuxStruct26.Sub.matrix_eq_lem_244]
  linarith [aux_sym_3844.aux_sym_4351.monotone hle]

theorem matrix_le_lem_9 {κ : Type} [Fintype κ] (X : M.Sub (ι × n)) {B : Matrix n n K}
    (C : Matrix n κ K)
    (W : Matrix κ n K) (hB : B = C * W) :
    aux_sym_3844.aux_sym_6360 (X.map ((1 : Matrix ι ι K) ⊗ₖ B)) ≤ aux_sym_3844.aux_sym_6360 (X.map ((1 : Matrix ι ι K) ⊗ₖ W)) := by
  rw [hB, matrix_eq_lem_200, ← AuxStruct26.Sub.aux_eq_lem_195]
  exact aux_sym_3844.le_of_matrix_lem_64 _ _

end aux_sym_5167.aux_sym_10058.AuxNs2956

end

end
