import Mathlib
import Proofs.ArtinGalois.CombinatoricsGraphNs948MvpolyPolyStruct30

set_option autoImplicit false
noncomputable section
namespace PureShimura.CombinatoricsGraphNs948
open MvPolynomial

section h_step_hyp_60674
variable {σ K : Type}

theorem matrix_linear_eq_of_inj_lem_8 (q : ℕ) (hq : 0 < q) (ν : σ →₀ ℕ) : Function.Injective fun μ : σ →₀ ℕ => ν + q • μ := by
  intro μ μ' h
  have h' : q • μ = q • μ' := add_left_cancel h
  ext i
  have := congrArg (fun f : σ →₀ ℕ => f i) h'
  simp only [Finsupp.smul_apply, smul_eq_mul] at this
  exact Nat.eq_of_mul_eq_mul_left hq this

variable [CommRing K]

def IsMvpolyPolyCoeffLtPred12 (q : ℕ) (hq : 0 < q) (ν : σ →₀ ℕ) (G : MvPolynomial σ K) : MvPolynomial σ K :=
  AddMonoidAlgebra.ofCoeff (Finsupp.comapDomain (fun μ : σ →₀ ℕ => ν + q • μ) G.coeff (matrix_linear_eq_of_inj_lem_8 q hq ν).injOn)

theorem coeff_eq_of_mvpoly_poly_lem_410 (q : ℕ) (hq : 0 < q) (ν μ : σ →₀ ℕ) (G : MvPolynomial σ K) :
    (IsMvpolyPolyCoeffLtPred12 q hq ν G).coeff μ = G.coeff (ν + q • μ) := rfl

def mvpolyPolyDef_480 (q : ℕ) (hq : 0 < q) (ν : σ →₀ ℕ) : MvPolynomial σ K →ₗ[K] MvPolynomial σ K where
  toFun := IsMvpolyPolyCoeffLtPred12 q hq ν
  map_add' G G' := by ext μ; simp [coeff_eq_of_mvpoly_poly_lem_410, AddMonoidAlgebra.coeff_add]
  map_smul' c G := by ext μ; simp [coeff_eq_of_mvpoly_poly_lem_410, MvPolynomial.coeff_smul]

theorem coeff_eq_of_mvpoly_poly_lem_380 (q : ℕ) (hq : 0 < q) (ν μ : σ →₀ ℕ) (G : MvPolynomial σ K) :
    (mvpolyPolyDef_480 q hq ν G).coeff μ = G.coeff (ν + q • μ) := rfl

theorem matrix_linear_eq_of_mvpoly_poly_lem_264 [DecidableEq σ] (q : ℕ) (hq : 0 < q) (ν : σ →₀ ℕ) (hν : ∀ i, ν i < q) (i : σ)
    (G : MvPolynomial σ K) : mvpolyPolyDef_480 q hq ν (X i ^ q * G) = X i * mvpolyPolyDef_480 q hq ν G := by
  ext μ
  rw [coeff_eq_of_mvpoly_poly_lem_380, X_pow_eq_monomial, coeff_monomial_mul',
    show (X i : MvPolynomial σ K) = monomial (Finsupp.single i 1) 1 from rfl, coeff_monomial_mul']
  have key : Finsupp.single i q ≤ ν + q • μ ↔ Finsupp.single i 1 ≤ μ := by
    rw [Finsupp.single_le_iff, Finsupp.single_le_iff]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
    have := hν i
    constructor
    · intro h
      by_contra h0
      have h1 : μ i = 0 := by omega
      rw [h1] at h
      omega
    · intro h
      nlinarith
  by_cases h : Finsupp.single i 1 ≤ μ
  · rw [if_pos (key.2 h), if_pos h, one_mul, one_mul, coeff_eq_of_mvpoly_poly_lem_380]
    congr 1
    rw [Finsupp.single_le_iff] at h
    ext j
    simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
    split_ifs with hij
    · subst hij
      rw [Nat.mul_sub, mul_one]
      have : q ≤ q * μ i := by nlinarith
      omega
    · simp
  · rw [if_neg (fun h' => h (key.1 h')), if_neg h]

theorem matrix_linear_eq_zero_of_mvpoly_poly_lem_108 [DecidableEq σ] [Fintype σ] (q : ℕ) (hq : 0 < q) (ν : σ →₀ ℕ) (hν : ∀ i, ν i < q)
    (a : σ → K) (G : MvPolynomial σ K) (hG : G ∈ Ideal.span (Set.range fun i => X i ^ q - C (a i))) :
    eval a (mvpolyPolyDef_480 q hq ν G) = 0 := by
  obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hG
  rw [map_sum, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [mul_sub, map_sub, show c i * X i ^ q = X i ^ q * c i from mul_comm _ _, matrix_linear_eq_of_mvpoly_poly_lem_264 q hq ν hν,
    show c i * C (a i) = C (a i) * c i from mul_comm _ _, ← smul_eq_C_mul, map_smul, smul_eq_C_mul]
  simp only [map_sub, map_mul, eval_X, eval_C, sub_self]

theorem mvpoly_poly_ideal_eq_lem_52 {R : Type} [CommRing R] [Fintype σ] (a : σ → R) :
    RingHom.ker (eval a : MvPolynomial σ R →+* R) = Ideal.span (Set.range fun i => X i - C (a i)) := by
  apply le_antisymm
  · intro p hp
    have key : ∀ p : MvPolynomial σ R, p - C (eval a p) ∈ Ideal.span (Set.range fun i => X i - C (a i)) := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C c => simp
      | add p q hp hq =>
        have : p + q - C (eval a (p + q)) = (p - C (eval a p)) + (q - C (eval a q)) := by
          rw [map_add, map_add]; ring
        rw [this]
        exact add_mem hp hq
      | mul_X p i hp =>
        have : p * X i - C (eval a (p * X i)) = (p - C (eval a p)) * X i + C (eval a p) * (X i - C (a i)) := by
          rw [map_mul, eval_X, map_mul]; ring
        rw [this]
        exact add_mem (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩))
    have h0 : eval a p = 0 := hp
    simpa [h0] using key p
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    simp [RingHom.mem_ker]

theorem ideal_sum_le_lem_2 {R : Type} [CommRing R] [Fintype σ] [DecidableEq σ] (y : σ → R) :
    ∀ (k : ℕ) (e : σ → ℕ), ∑ i, e i = k →
      Ideal.span (Set.range y) ^ (k + 1) ≤ Ideal.span (Set.range fun i => y i ^ (e i + 1)) := by
  intro k
  induction k with
  | zero =>
    intro e he
    have h0 : ∀ i, e i = 0 := fun i => by
      have := Finset.single_le_sum (f := e) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    rw [zero_add, pow_one, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact Ideal.subset_span ⟨i, by simp [h0 i]⟩
  | succ k ih =>
    intro e he
    rw [pow_succ', Ideal.mul_le]
    intro r hr s hs
    obtain ⟨c, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hr
    rw [Finset.sum_mul]
    refine Ideal.sum_mem _ fun j _ => ?_
    rw [mul_assoc]
    refine Ideal.mul_mem_left _ _ ?_
    by_cases hj : e j = 0
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨j, by simp [hj]⟩)
    · have hsum : ∑ i, Function.update e j (e j - 1) i = k := by
        rw [Finset.sum_update_of_mem (Finset.mem_univ j)]
        have h2 := Finset.sum_update_of_mem (Finset.mem_univ j) e (e j)
        rw [Function.update_eq_self] at h2
        omega
      have hs' := ih _ hsum hs
      obtain ⟨d, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hs'
      rw [Finset.mul_sum]
      refine Ideal.sum_mem _ fun i _ => ?_
      by_cases hij : i = j
      · subst hij
        have : y i * (d i * y i ^ (Function.update e i (e i - 1) i + 1)) = d i * y i ^ (e i + 1) := by
          rw [Function.update_self, show e i - 1 + 1 = e i by omega]
          ring
        rw [this]
        exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩)
      · rw [Function.update_of_ne hij]
        exact Ideal.mul_mem_left _ _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, rfl⟩))

theorem mvpoly_poly_card_ne_zero_lem_6 {F : Type} [Field F] [Fintype F] [Fintype σ] [DecidableEq σ] (t : ℕ)
    {ι : Type} (pt : ι → σ → F) (G : MvPolynomial σ F) (M : ℕ) (hG : G ≠ 0)
    (hS : ∀ j, G ∈ RingHom.ker (eval (pt j)) ^ M) (hM : Fintype.card σ * (Fintype.card F ^ t - 1) < M) :
    ∃ H : MvPolynomial σ F, H ≠ 0 ∧ Fintype.card F ^ t * H.totalDegree ≤ G.totalDegree ∧
      ∀ j, eval (pt j) H = 0 := by
  obtain ⟨q, h_step_hyp_4582⟩ : ∃ q, q = Fintype.card F ^ t := ⟨_, rfl⟩
  rw [← h_step_hyp_4582] at hM ⊢
  have hq : 0 < q := h_step_hyp_4582 ▸ pow_pos Fintype.card_pos t
  obtain ⟨p, hchar, n, hp, hcard⟩ := FiniteField.card' F
  have := hchar
  have : Fact p.Prime := ⟨hp⟩
  have h_coeff_sum_eq_hyp_2 : ∀ (c : F) (i : σ), (X i - C c : MvPolynomial σ F) ^ q = X i ^ q - C c := by
    intro c i
    have e1 : q = p ^ ((n : ℕ) * t) := by rw [h_step_hyp_4582, hcard, pow_mul]
    have e2 : c ^ q = c := by rw [h_step_hyp_4582]; exact FiniteField.pow_card_pow t c
    rw [e1, sub_pow_char_pow, ← map_pow, ← e1, e2]
  have core_arithmetic_prop_lem_2620 : ∀ j, G ∈ Ideal.span (Set.range fun i => X i ^ q - C (pt j i)) := by
    intro j
    have h1 := hS j
    generalize pt j = a at h1 ⊢
    rw [mvpoly_poly_ideal_eq_lem_52] at h1
    have h2 := ideal_sum_le_lem_2 (fun i => (X i - C (a i) : MvPolynomial σ F)) (Fintype.card σ * (q - 1))
      (fun _ => q - 1) (by simp [Finset.sum_const, Finset.card_univ])
    have h3 : Ideal.span (Set.range fun i => (X i - C (a i) : MvPolynomial σ F)) ^ M ≤
        Ideal.span (Set.range fun i => (X i - C (a i) : MvPolynomial σ F)) ^ (Fintype.card σ * (q - 1) + 1) :=
      Ideal.pow_le_pow_right (by omega)
    have h4 := h2 (h3 h1)
    simpa only [show q - 1 + 1 = q by omega, h_coeff_sum_eq_hyp_2] using h4
  obtain ⟨μ₀, hμ₀⟩ := exists_coeff_ne_zero hG
  let ν : σ →₀ ℕ := Finsupp.mapRange (· % q) (Nat.zero_mod q) μ₀
  let μ : σ →₀ ℕ := Finsupp.mapRange (· / q) (Nat.zero_div q) μ₀
  have hνμ : ν + q • μ = μ₀ := by
    ext i
    simp only [ν, μ, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Finsupp.mapRange_apply]
    exact Nat.mod_add_div _ _
  have hν : ∀ i, ν i < q := fun i => by
    simp only [ν, Finsupp.mapRange_apply]
    exact Nat.mod_lt _ hq
  refine ⟨mvpolyPolyDef_480 q hq ν G, ?_, ?_, fun j => matrix_linear_eq_zero_of_mvpoly_poly_lem_108 q hq ν hν (pt j) G (core_arithmetic_prop_lem_2620 j)⟩
  · intro h0
    apply hμ₀
    have := congrArg (fun p : MvPolynomial σ F => p.coeff μ) h0
    simp only [coeff_eq_of_mvpoly_poly_lem_380, hνμ] at this
    simpa using this
  · have e1 : ∀ f : σ →₀ ℕ, (f.sum fun _ e => e) = Finsupp.degree f := fun f => by
      rw [Finsupp.degree_apply]; rfl
    have IsPolyCoeffNatDegLePred6 : (mvpolyPolyDef_480 q hq ν G).totalDegree ≤ G.totalDegree / q := by
      apply Finset.sup_le
      intro κ hκ
      rw [Nat.le_div_iff_mul_le hq]
      have hk : (mvpolyPolyDef_480 q hq ν G).coeff κ ≠ 0 := mem_support_iff.1 hκ
      rw [coeff_eq_of_mvpoly_poly_lem_380] at hk
      have h1 := le_totalDegree (mem_support_iff.2 hk)
      rw [e1, map_add, map_nsmul, smul_eq_mul] at h1
      rw [e1]
      nlinarith
    calc q * (mvpolyPolyDef_480 q hq ν G).totalDegree ≤ q * (G.totalDegree / q) := Nat.mul_le_mul_left _ IsPolyCoeffNatDegLePred6
      _ ≤ G.totalDegree := Nat.mul_div_le _ _

end h_step_hyp_60674

section h_step_hyp_8138

theorem ideal_eq_lem_154 : IsJacobsonRing ℤ := by
  rw [isJacobsonRing_iff_prime_eq]
  intro P hP
  by_cases h : P = ⊥
  · subst h
    refine le_antisymm ?_ Ideal.le_jacobson
    intro x hx
    rw [Ideal.mem_bot]
    obtain ⟨p, hp1, hp2⟩ := Nat.exists_infinite_primes (x.natAbs + 1)
    have hmax : (Ideal.span {(p : ℤ)}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.1 hp2).irreducible
    have hx' : x ∈ Ideal.span {(p : ℤ)} := by
      rw [Ideal.jacobson, Ideal.mem_sInf] at hx
      exact hx ⟨bot_le, hmax⟩
    rw [Ideal.mem_span_singleton] at hx'
    exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hx' (by simp; omega)
  · have := IsPrime.to_maximal_ideal h
    exact Ideal.jacobson_eq_self_of_isMaximal

theorem matrix_linear_eq_lem_9842 (F : Type) [Field F] [Module.Finite ℤ F] : Finite F := by
  have hint : (algebraMap ℤ F).IsIntegral := fun x => IsIntegral.of_finite ℤ x
  have hmax : ((⊥ : Ideal F).comap (algebraMap ℤ F)).IsMaximal :=
    Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (algebraMap ℤ F) hint ⊥
  have coeff_ne_zero_of_val_lem : (⊥ : Ideal F).comap (algebraMap ℤ F) ≠ ⊥ := by
    intro h0
    rw [h0] at hmax
    have h_ideal_hyp_34 : Ideal.span {(2 : ℤ)} ≠ ⊤ := by
      rw [Ne, Ideal.span_singleton_eq_top]
      decide
    have := hmax.eq_of_le h_ideal_hyp_34 bot_le
    have h2 : (2 : ℤ) ∈ (⊥ : Ideal ℤ) := this ▸ Ideal.subset_span rfl
    simp at h2
  obtain ⟨n, hn, core_arithmetic_le_lem_1142⟩ := Submodule.exists_mem_ne_zero_of_ne_bot coeff_ne_zero_of_val_lem
  have hn' : (n : F) = 0 := by
    rw [Ideal.mem_comap, Ideal.mem_bot] at hn
    simpa using hn
  have hp0 : ringChar F ≠ 0 := by
    intro h0
    have := (CharP.intCast_eq_zero_iff F (ringChar F) n).1 hn'
    rw [h0, Nat.cast_zero, zero_dvd_iff] at this
    exact core_arithmetic_le_lem_1142 this
  have hp : (ringChar F).Prime := (CharP.char_is_prime_or_zero F (ringChar F)).resolve_right hp0
  have : Fact (ringChar F).Prime := ⟨hp⟩
  letI := ZMod.algebra F (ringChar F)
  have : Module.Finite (ZMod (ringChar F)) F := Module.Finite.of_restrictScalars_finite ℤ _ F
  exact Module.finite_of_finite (ZMod (ringChar F))

theorem matrix_linear_exists_lem_1296 (T : Finset ℂ) : ∃ (A : Subring ℂ) (F : Type) (_ : Field F) (_ : Fintype F) (_ : A →+* F),
    ∀ z ∈ T, z ∈ A := by
  classical
  let ψ : MvPolynomial T ℤ →+* ℂ := MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (fun t : T => (t : ℂ))
  obtain ⟨𝔪, h_step_hyp_60104, hle⟩ := Ideal.exists_le_maximal (RingHom.ker ψ) (RingHom.ker_ne_top ψ)
  letI : Field (MvPolynomial T ℤ ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  have : IsJacobsonRing ℤ := ideal_eq_lem_154
  have : Module.Finite ℤ (MvPolynomial T ℤ ⧸ 𝔪) := finite_of_finite_type_of_isJacobsonRing ℤ _
  have : Finite (MvPolynomial T ℤ ⧸ 𝔪) := matrix_linear_eq_lem_9842 _
  refine ⟨ψ.range, MvPolynomial T ℤ ⧸ 𝔪, inferInstance, Fintype.ofFinite _,
    (Ideal.Quotient.factor hle).comp (RingHom.quotientKerEquivRange ψ).symm.toRingHom, ?_⟩
  intro z hz
  exact ⟨X ⟨z, hz⟩, by simp [ψ]⟩

end h_step_hyp_8138

section h_step_hyp_19928
variable {σ : Type}

def mvpolyPolyDef_676 {R : Type} [CommRing R] (a : σ → R) : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  aeval fun i => X i + C (a i)

theorem matrix_linear_eq_of_mvpoly_poly_lem_224 {R : Type} [CommRing R] (a : σ → R) (p : MvPolynomial σ R) :
    mvpolyPolyDef_676 (-a) (mvpolyPolyDef_676 a p) = p := by
  have h : (mvpolyPolyDef_676 (-a)).comp (mvpolyPolyDef_676 a) = AlgHom.id R _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, mvpolyPolyDef_676, aeval_X, map_add, aeval_C, algebraMap_eq, Pi.neg_apply,
      map_neg, AlgHom.id_apply]
    ring
  exact AlgHom.congr_fun h p

theorem ideal_mem_of_mvpoly_poly_lem_4 {R : Type} [CommRing R] (a b : σ → R) (m : ℕ) (p : MvPolynomial σ R)
    (hp : p ∈ Ideal.span (Set.range fun i => X i - C (a i)) ^ m) :
    mvpolyPolyDef_676 b p ∈ Ideal.span (Set.range fun i => X i + C (b i) - C (a i)) ^ m := by
  have h1 := Ideal.mem_map_of_mem (mvpolyPolyDef_676 b) hp
  rw [Ideal.map_pow, Ideal.map_span, ← Set.range_comp] at h1
  convert h1 using 4
  funext i
  simp [mvpolyPolyDef_676]

theorem matrix_linear_eq_of_mvpoly_poly_lem_158 {R R' : Type} [CommRing R] [CommRing R'] (k : R →+* R') (a : σ → R)
    (p : MvPolynomial σ R) : map k (mvpolyPolyDef_676 a p) = mvpolyPolyDef_676 (k ∘ a) (map k p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [mvpolyPolyDef_676]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, map_mul, map_X]
    simp [mvpolyPolyDef_676]

theorem matrix_linear_eq_of_mvpoly_poly_lem_532 {R R' : Type} [CommRing R] [CommRing R'] (k : R →+* R') (g : σ → R)
    (p : MvPolynomial σ R) : k (eval g p) = eval (k ∘ g) (map k p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp [hp]

end h_step_hyp_19928

section h_step_hyp_23110

def MvpolyPolyCardStruct60 : Prop := ∀ (σ : Type) [Fintype σ] (S : Finset (σ → ℂ)) (Φ : MvPolynomial σ ℂ) (m r : ℕ), Φ ≠ 0 →
  (∀ a ∈ S, Φ ∈ RingHom.ker (eval a) ^ m) → Fintype.card σ * Φ.totalDegree < (r + 1) * m →
  ∃ Ψ : MvPolynomial σ ℂ, Ψ ≠ 0 ∧ Ψ.totalDegree ≤ r ∧ ∀ a ∈ S, eval a Ψ = 0

theorem mvpoly_poly_card_exists_lem_2 (t : ℕ) : t < 2 ^ t := by
  induction t with
  | zero => simp
  | succ t ih => rw [pow_succ]; omega

theorem mvpoly_poly_tot_deg_ne_zero_lem_2 {σ F ι : Type} [Fintype σ] [DecidableEq σ] [Field F] [Fintype F] (pt : ι → σ → F)
    (G : MvPolynomial σ F) (m r D : ℕ) (hG : G ≠ 0) (hD : G.totalDegree ≤ D)
    (core_arithmetic_eq_lem_15176 : ∀ j, G ∈ RingHom.ker (eval (pt j)) ^ m) (IsPolyCoeffNatDegLePred6 : Fintype.card σ * D < (r + 1) * m) :
    ∃ H : MvPolynomial σ F, H ≠ 0 ∧ H.totalDegree ≤ r ∧ ∀ j, eval (pt j) H = 0 := by
  obtain ⟨n, hn⟩ : ∃ n, n = Fintype.card σ := ⟨_, rfl⟩
  rw [← hn] at IsPolyCoeffNatDegLePred6
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h, mul_zero] at IsPolyCoeffNatDegLePred6; omega
    · exact h
  have hc : 2 ≤ Fintype.card F := Fintype.one_lt_card
  obtain ⟨t, ht⟩ : ∃ t, t = D * m + 1 := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q, q = Fintype.card F ^ t := ⟨_, rfl⟩
  have hqt : t < q := hq ▸ lt_of_lt_of_le (mvpoly_poly_card_exists_lem_2 t) (Nat.pow_le_pow_left hc t)
  obtain ⟨b, hb⟩ : ∃ b, b = n * q / m + 1 := ⟨_, rfl⟩
  have hb1 : n * q < b * m := by
    have := Nat.lt_div_mul_add (a := n * q) hm
    rw [hb, add_mul, one_mul]; exact this
  have hb2 : n * q / m * m ≤ n * q := Nat.div_mul_le_self _ _
  have hM : Fintype.card σ * (Fintype.card F ^ t - 1) < m * b := by
    rw [← hn, ← hq]
    have : n * (q - 1) ≤ n * q := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    rw [mul_comm m b]; omega
  obtain ⟨H, h_ne_zero_hyp_280, h_tot_deg_hyp_2, h_step_hyp_55882⟩ := mvpoly_poly_card_ne_zero_lem_6 t pt (G ^ b) (m * b) (pow_ne_zero _ hG)
    (fun j => by rw [pow_mul]; exact Ideal.pow_mem_pow (core_arithmetic_eq_lem_15176 j) b) hM
  rw [← hq] at h_tot_deg_hyp_2
  refine ⟨H, h_ne_zero_hyp_280, ?_, h_step_hyp_55882⟩
  have h1 : (G ^ b).totalDegree ≤ b * D := (totalDegree_pow G b).trans (Nat.mul_le_mul_left _ hD)
  by_contra hcon
  push Not at hcon
  have h2 : q * (r + 1) ≤ b * D := le_trans (Nat.mul_le_mul_left _ hcon) (h_tot_deg_hyp_2.trans h1)
  have h3 := Nat.mul_le_mul_right m h2
  have h4 : b * m ≤ n * q + m := by rw [hb, add_mul, one_mul]; omega
  have h_eq_hyp_1048 := Nat.mul_le_mul_right D h4
  have h5 : q * (n * D + 1) ≤ q * ((r + 1) * m) := Nat.mul_le_mul_left _ IsPolyCoeffNatDegLePred6
  have core_arithmetic_eq_lem_23628 : D * m < q := by omega
  nlinarith

theorem matrix_linear_eq_lem_434 : MvpolyPolyCardStruct60 := by
  intro σ _ S Φ m r hΦ h_mem_hyp_1406 IsPolyCoeffNatDegLePred6
  classical
  by_contra hno
  push Not at hno
  let V := restrictTotalDegree σ ℂ r
  let E : V →ₗ[ℂ] (S → ℂ) :=
    { toFun := fun p a => eval (a : σ → ℂ) (p : MvPolynomial σ ℂ)
      map_add' := fun p p' => by funext a; simp
      map_smul' := fun c p => by funext a; simp }
  have hE : LinearMap.ker E = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro p hp
    by_contra coeff_ne_zero_of_val_lem
    have hp0 : (p : MvPolynomial σ ℂ) ≠ 0 := fun h => coeff_ne_zero_of_val_lem (Subtype.ext h)
    obtain ⟨a, ha, hne'⟩ := hno p hp0 ((mem_restrictTotalDegree σ r (p : MvPolynomial σ ℂ)).1 p.2)
    exact hne' (congrFun hp ⟨a, ha⟩)
  obtain ⟨L, hL⟩ := E.exists_leftInverse_of_injective hE
  let ℓ : S → MvPolynomial σ ℂ := fun a => ((L (Pi.single a 1) : V) : MvPolynomial σ ℂ)
  have coreArithmeticDef_2274 : ∀ p : MvPolynomial σ ℂ, p.totalDegree ≤ r → p = ∑ a : S, C (eval (a : σ → ℂ) p) * ℓ a := by
    intro p hp
    have hpV : p ∈ V := (mem_restrictTotalDegree σ r p).2 hp
    have h1 : L (E ⟨p, hpV⟩) = ⟨p, hpV⟩ := LinearMap.congr_fun hL ⟨p, hpV⟩
    have h2 : E ⟨p, hpV⟩ = ∑ a : S, eval (a : σ → ℂ) p • (Pi.single a (1 : ℂ) : S → ℂ) := by
      funext b
      simp [E, Finset.sum_apply, Pi.single_apply]
    calc p = ((⟨p, hpV⟩ : V) : MvPolynomial σ ℂ) := rfl
      _ = ((L (E ⟨p, hpV⟩) : V) : MvPolynomial σ ℂ) := by rw [h1]
      _ = ∑ a : S, C (eval (a : σ → ℂ) p) * ℓ a := by
        rw [h2, map_sum, Submodule.coe_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [map_smul, Submodule.coe_smul, smul_eq_C_mul]
  obtain ⟨μ₀, hμ₀⟩ := exists_coeff_ne_zero hΦ
  let T : Finset ℂ := (S.biUnion fun a => Finset.univ.image a) ∪ Φ.coeffs ∪
    (Finset.univ.biUnion fun a : S => (ℓ a).coeffs) ∪ {(Φ.coeff μ₀)⁻¹}
  obtain ⟨A, F, _, _, θ, hT⟩ := matrix_linear_exists_lem_1296 T
  have hA1 : ∀ a ∈ S, ∀ i, a i ∈ A := fun a ha i => hT _ (by
    simp only [T, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
    exact Or.inl (Or.inl (Or.inl ⟨a, ha, i, rfl⟩)))
  have hA2 : ∀ z ∈ Φ.coeffs, z ∈ A := fun z hz => hT z (by
    simp only [T, Finset.mem_union]
    exact Or.inl (Or.inl (Or.inr hz)))
  have val_fld_2980 : ∀ a : S, ∀ z ∈ (ℓ a).coeffs, z ∈ A := fun a z hz => hT z (by
    simp only [T, Finset.mem_union]
    exact Or.inl (Or.inr (Finset.mem_biUnion.2 ⟨a, Finset.mem_univ _, hz⟩)))
  have val_fld_5760 : (Φ.coeff μ₀)⁻¹ ∈ A := hT _ (by simp [T])
  have hlift : ∀ p : MvPolynomial σ ℂ, (∀ z ∈ p.coeffs, z ∈ A) →
      ∃ polynomial_rings_eq_lem_1446 : MvPolynomial σ A, map A.subtype polynomial_rings_eq_lem_1446 = p := by
    intro p hp
    have : p ∈ Set.range (map A.subtype : MvPolynomial σ A →+* MvPolynomial σ ℂ) := by
      rw [mem_range_map_iff_coeffs_subset]
      intro z hz
      exact ⟨⟨z, hp z hz⟩, rfl⟩
    obtain ⟨polynomial_rings_eq_lem_1446, h⟩ := this
    exact ⟨polynomial_rings_eq_lem_1446, h⟩
  obtain ⟨h_step_hyp_48, h_step_hyp_29028⟩ := hlift Φ hA2
  choose h_step_hyp_53860 h_le_hyp_7590 using fun a : S => hlift (ℓ a) (val_fld_2980 a)
  let combinatorics_graph_le_lem_1364 : S → σ → A := fun a i => ⟨(a : σ → ℂ) i, hA1 a a.2 i⟩
  have h_le_hyp_12114 : ∀ a : S, A.subtype ∘ combinatorics_graph_le_lem_1364 a = (a : σ → ℂ) := fun a => funext fun i => rfl
  let matrixLinearDef_184 : S → σ → F := fun a => θ ∘ combinatorics_graph_le_lem_1364 a
  let h_mvpoly_poly_hyp_164 : S → MvPolynomial σ F := fun a => map θ (h_step_hyp_53860 a)
  let h_mvpoly_poly_hyp_62 : MvPolynomial σ F := map θ h_step_hyp_48
  have h_step_hyp_5476 : ∀ μ : σ →₀ ℕ, (μ.sum fun _ e => e) ≤ r →
      (monomial μ (1 : F)) = ∑ a : S, C (eval (matrixLinearDef_184 a) (monomial μ 1)) * h_mvpoly_poly_hyp_164 a := by
    intro μ hμ
    have hA : (monomial μ (1 : A)) = ∑ a : S, C (eval (combinatorics_graph_le_lem_1364 a) (monomial μ 1)) * h_step_hyp_53860 a := by
      apply map_injective A.subtype Subtype.val_injective
      rw [map_monomial, map_one A.subtype, map_sum]
      refine (coreArithmeticDef_2274 (monomial μ 1) ((totalDegree_monomial_le μ 1).trans hμ)).trans
        (Finset.sum_congr rfl fun a _ => ?_)
      rw [map_mul, map_C, h_le_hyp_7590 a, matrix_linear_eq_of_mvpoly_poly_lem_532 A.subtype, map_monomial, map_one A.subtype, h_le_hyp_12114 a]
    have h := congrArg (map θ) hA
    rw [map_monomial, map_one θ, map_sum] at h
    refine h.trans (Finset.sum_congr rfl fun a _ => ?_)
    rw [map_mul, map_C, matrix_linear_eq_of_mvpoly_poly_lem_532 θ, map_monomial, map_one θ]
  have witt_subspace_eq_zero_lem_174 : ∀ Ψ : MvPolynomial σ F, Ψ.totalDegree ≤ r → (∀ a : S, eval (matrixLinearDef_184 a) Ψ = 0) → Ψ = 0 := by
    intro Ψ hΨ core_arithmetic_eq_lem_15176
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ a : S, eval (matrixLinearDef_184 a) Ψ = ∑ μ ∈ Ψ.support, eval (matrixLinearDef_184 a) (monomial μ (Ψ.coeff μ)) := by
      intro a
      conv_lhs => rw [Ψ.as_sum]
      rw [map_sum]
    have key : Ψ = ∑ a : S, C (eval (matrixLinearDef_184 a) Ψ) * h_mvpoly_poly_hyp_164 a := by
      conv_lhs => rw [Ψ.as_sum]
      simp only [matrix_linear_eq_of_mvpoly_poly_lem_12, map_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ hμ => ?_
      have h1 := h_step_hyp_5476 μ ((le_totalDegree hμ).trans hΨ)
      calc monomial μ (Ψ.coeff μ) = C (Ψ.coeff μ) * monomial μ 1 := by rw [C_mul_monomial, mul_one]
        _ = ∑ a : S, C (eval (matrixLinearDef_184 a) (monomial μ (Ψ.coeff μ))) * h_mvpoly_poly_hyp_164 a := by
          rw [h1, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← mul_assoc, ← map_mul, eval_monomial, eval_monomial, one_mul]
    rw [key]
    simp [core_arithmetic_eq_lem_15176]
  have h_step_hyp_31844 : ∀ a : S, h_mvpoly_poly_hyp_62 ∈ RingHom.ker (eval (matrixLinearDef_184 a)) ^ m := by
    intro a
    have h1 := ideal_mem_of_mvpoly_poly_lem_4 (a : σ → ℂ) a m Φ (by rw [← mvpoly_poly_ideal_eq_lem_52]; exact h_mem_hyp_1406 a a.2)
    simp only [add_sub_cancel_right] at h1
    have h_eq_hyp_8490 := (mem_pow_idealOfVars_iff' (σ := σ) (R := ℂ) m _).1 h1
    have h2 : ∀ μ : σ →₀ ℕ, Finsupp.degree μ < m → (mvpolyPolyDef_676 (combinatorics_graph_le_lem_1364 a) h_step_hyp_48).coeff μ = 0 := by
      intro μ hμ
      have := h_eq_hyp_8490 μ hμ
      rw [← h_step_hyp_29028, ← h_le_hyp_12114 a, ← matrix_linear_eq_of_mvpoly_poly_lem_158, coeff_map] at this
      exact Subtype.ext (by simpa using this)
    have h3 : mvpolyPolyDef_676 (matrixLinearDef_184 a) h_mvpoly_poly_hyp_62 ∈ idealOfVars σ F ^ m := by
      rw [mem_pow_idealOfVars_iff']
      intro μ hμ
      rw [show matrixLinearDef_184 a = θ ∘ combinatorics_graph_le_lem_1364 a from rfl, ← matrix_linear_eq_of_mvpoly_poly_lem_158, coeff_map, h2 μ hμ, map_zero]
    have e0 : (Set.range fun i => (X i - C ((0 : σ → F) i) : MvPolynomial σ F)) = Set.range X := by
      simp
    have h4 := ideal_mem_of_mvpoly_poly_lem_4 (0 : σ → F) (-(matrixLinearDef_184 a)) m _ (by rw [e0]; exact h3)
    rw [matrix_linear_eq_of_mvpoly_poly_lem_224] at h4
    have e1 : (Set.range fun i => (X i + C ((-(matrixLinearDef_184 a)) i) - C ((0 : σ → F) i) : MvPolynomial σ F)) =
        Set.range fun i => X i - C (matrixLinearDef_184 a i) := by
      congr 1
      funext i
      simp [sub_eq_add_neg]
    rw [e1] at h4
    rw [mvpoly_poly_ideal_eq_lem_52]
    exact h4
  have h_ne_zero_hyp_964 : h_mvpoly_poly_hyp_62 ≠ 0 := by
    intro h0
    have hc : ((h_step_hyp_48.coeff μ₀ : A) : ℂ) = Φ.coeff μ₀ := by rw [← h_step_hyp_29028, coeff_map]; rfl
    have hu : h_step_hyp_48.coeff μ₀ * ⟨(Φ.coeff μ₀)⁻¹, val_fld_5760⟩ = 1 := Subtype.ext (by
      rw [Subring.coe_mul, hc]
      exact mul_inv_cancel₀ hμ₀)
    have h := congrArg θ hu
    rw [map_mul, map_one] at h
    have h_deriv_hyp_28 : θ (h_step_hyp_48.coeff μ₀) = 0 := by
      have := congrArg (fun p : MvPolynomial σ F => p.coeff μ₀) h0
      simpa [h_mvpoly_poly_hyp_62, coeff_map] using this
    rw [h_deriv_hyp_28, zero_mul] at h
    exact zero_ne_one h
  have h_tot_deg_le_hyp_48 : h_mvpoly_poly_hyp_62.totalDegree ≤ Φ.totalDegree := by
    rw [← h_step_hyp_29028]
    unfold totalDegree
    rw [support_map_of_injective h_step_hyp_48 (f := A.subtype) Subtype.val_injective]
    exact Finset.sup_mono (support_map_subset ..)
  obtain ⟨H, h_ne_zero_hyp_280, h_ne_zero_hyp_174, h_step_hyp_55882⟩ := mvpoly_poly_tot_deg_ne_zero_lem_2 matrixLinearDef_184 h_mvpoly_poly_hyp_62 m r Φ.totalDegree h_ne_zero_hyp_964 h_tot_deg_le_hyp_48 h_step_hyp_31844 IsPolyCoeffNatDegLePred6
  exact h_ne_zero_hyp_280 (witt_subspace_eq_zero_lem_174 H h_ne_zero_hyp_174 h_step_hyp_55882)

end h_step_hyp_23110

theorem matrix_linear_eq_lem_2012 : MvpolyPolyCardStruct78 := matrix_linear_eq_lem_434

end PureShimura.CombinatoricsGraphNs948
