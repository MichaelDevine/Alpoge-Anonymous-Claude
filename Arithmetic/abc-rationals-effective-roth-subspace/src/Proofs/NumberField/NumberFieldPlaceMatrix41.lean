import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace98

section

noncomputable section
namespace aux_sym_4781.aux_sym_2335
open aux_sym_5167 aux_sym_5167.V aux_sym_5167.V.AuxNs5038
namespace AuxNs5893
open _root_.NumberField Matrix Function

theorem aux_lem_1010 (q : Nat.Primes) (x : ℚ) : AuxNs2616.aux_sym_5179 (some q) x =
    ((padicNorm (q : ℕ) x : ℚ) : ℝ) := rfl

theorem eq_of_option_lem_23 (aux_sym_8186 : AuxNs2616.aux_sym_66.AuxNs1230) (w : Option Nat.Primes) (x y : ℚ) :
    AuxNs2616.aux_sym_5179 w (x * y) = AuxNs2616.aux_sym_5179 w x * AuxNs2616.aux_sym_5179 w y := by
  rw [← aux_sym_8186.1, ← aux_sym_8186.1, ← aux_sym_8186.1, map_mul]

theorem lt_of_option_lem_10 (aux_sym_8186 : AuxNs2616.aux_sym_66.AuxNs1230) (w : Option Nat.Primes) {x : ℚ} (hx : x ≠
    0) :
    0 < AuxNs2616.aux_sym_5179 w x := by
  rw [← aux_sym_8186.1]
  exact AbsoluteValue.pos _ hx

theorem log_lem_31 (aux_sym_8186 : AuxNs2616.aux_sym_66.AuxNs1230) {x : ℚ} (hx : x ≠ 0) :
    (support fun q : Nat.Primes => Real.log (AuxNs2616.aux_sym_5179 (some q) x)).Finite :=
  (aux_sym_8186.2.2 x hx).1.preimage (Option.some_injective _).injOn

theorem log_lem_24 (aux_sym_8186 : AuxNs2616.aux_sym_66.AuxNs1230) {B : Type} [Finite B] (h : B
    → ℚ)
    (J : Nat.Primes → B) : (support fun q : Nat.Primes => Real.log
        (AuxNs2616.aux_sym_5179 (some q) (h (J q)))).Finite := by
  have hβ : ∀ β : B, (support
      fun q : Nat.Primes => Real.log (AuxNs2616.aux_sym_5179 (some q) (h β))).Finite := by
    intro β
    by_cases h0 : h β = 0
    · convert Set.finite_empty
      ext q
      simp [h0, aux_lem_1010]
    · exact log_lem_31 aux_sym_8186 h0
  refine (Set.finite_iUnion hβ).subset fun q hq => Set.mem_iUnion.2 ⟨J q, hq⟩

theorem log_sum_eq_lem_22 (aux_sym_8186 : AuxNs2616.aux_sym_66.AuxNs1230) {x : ℚ} (hx : x ≠ 0) :
    ∑ᶠ q : Nat.Primes, Real.log (AuxNs2616.aux_sym_5179 (some q) x) = -Real.log |(x : ℝ)| := by
  have h := (aux_sym_8186.2.2 x hx).2.1
  rw [finsum_option (f :=
      fun w => Real.log (AuxNs2616.aux_sym_5179 w x)) (log_lem_31 aux_sym_8186 hx)] at h
  have h0 : AuxNs2616.aux_sym_5179 none x = |(x : ℝ)| := rfl
  rw [h0] at h
  linarith

open Classical in
def logDef_143 {B τ : Type} (j : B → ℚ) (u : B → τ → ℚ) (J : Nat.Primes → B) (q : Nat.Primes) : ℝ :=
  Real.log (AuxNs2616.aux_sym_5179 (some q) (j (J q))) - if ∃ k, AuxNs2616.aux_sym_5179 (some q) (u (J q) k)
      ≠ 1 then Real.log
      (q : ℕ) else 0

theorem log_sum_eq_of_place_lem_3 {B τ : Type} (e : FinitePlace ℚ ≃ Nat.Primes)
    (he : ∀ w : FinitePlace ℚ, Ideal.absNorm w.maximalIdeal.asIdeal = (e w : ℕ) ∧ ∀ x : ℚ,
        w x = AuxNs2616.aux_sym_5179 (some (e w)) x)
    (j : B → ℚ) (u : B → τ → ℚ) (I : B) (J : Nat.Primes → B) :
    aux_sym_5167.V.aux_sym_5267 j u (fun _ => I) (fun w => J (e w)) = Real.log |(j I : ℝ)| + ∑ᶠ q,
        logDef_143 j u J q := by
  classical
  unfold aux_sym_5167.V.aux_sym_5267 logDef_143
  congr 1
  · simp [Rat.infinitePlace_apply]
  · rw [← finsum_comp_equiv e]
    refine finsum_congr fun w => ?_
    simp only [(he w).1, (he w).2]

open Classical in
def finsetDef_160 (M : ℕ) (x : ℚ) : Finset ℕ :=
  (Finset.range (x.num.natAbs * x.den + 1)).filter fun q => q.Prime ∧ ¬ q ∣ M ∧ padicNorm q x ≠ 1

def prodDef_18 (M : ℕ) (x : ℚ) : ℕ := ∏ q ∈ finsetDef_160 M x, q

theorem prime_ne_lem {M : ℕ} {x : ℚ} {q : ℕ} (h : q ∈ finsetDef_160 M x) :
    q.Prime ∧ ¬ q ∣ M ∧ padicNorm q x ≠ 1 := (Finset.mem_filter.1 h).2

theorem aux_mem_lem_1267 {M : ℕ} {x : ℚ} (hx : x ≠ 0) {q : ℕ} (hq : q.Prime) (hM : ¬ q ∣ M)
    (hn : padicNorm q x ≠ 1) : q ∈ finsetDef_160 M x := by
  have := Fact.mk hq
  refine Finset.mem_filter.2 ⟨Finset.mem_range.2
      (Nat.lt_succ_of_le (Nat.le_of_dvd ?_ ?_)), hq, hM, hn⟩
  · exact Nat.mul_pos (Int.natAbs_pos.2 (Rat.num_ne_zero.2 hx)) x.den_pos
  · by_contra hd
    apply hn
    rw [hq.dvd_mul, not_or] at hd
    have h1 : padicNorm q (x.num : ℚ) = 1 :=
        (padicNorm.int_eq_one_iff _).2 (fun h => hd.1 (Int.natCast_dvd.1 h))
    have h2 : padicNorm q (x.den : ℚ) = 1 := (padicNorm.nat_eq_one_iff _).2 hd.2
    rw [← Rat.num_div_den x, padicNorm.div, h1, h2, div_one]

theorem aux_lt_lem_903 (M : ℕ) (x : ℚ) : 0 < prodDef_18 M x :=
  Finset.prod_pos fun _ hq => (prime_ne_lem hq).1.pos

theorem aux_mem_lem_5 {M : ℕ} {x : ℚ} {q : ℕ} (hq : q.Prime) (h : q ∣ prodDef_18 M x) :
    q ∈ finsetDef_160 M x := by
  obtain ⟨p, hp, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).1 h
  rwa [(Nat.prime_dvd_prime_iff_eq hq (prime_ne_lem hp).1).1 hqp]

theorem aux_eq_lem_10672 {M : ℕ} {x : ℚ} {q : ℕ} (h : q ∈ finsetDef_160 M x) :
    padicNorm q (prodDef_18 M x : ℚ) = (q : ℚ)⁻¹ := by
  have hq := (prime_ne_lem h).1
  have := Fact.mk hq
  have hnd : ¬ q ∣ ∏ p ∈ (finsetDef_160 M x).erase q, p := by
    intro hd
    obtain ⟨p, hp, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).1 hd
    exact Finset.ne_of_mem_erase hp ((Nat.prime_dvd_prime_iff_eq hq
      (prime_ne_lem (Finset.mem_of_mem_erase hp)).1).1 hqp).symm
  rw [prodDef_18, ← Finset.mul_prod_erase _ _ h, Nat.cast_mul, padicNorm.mul,
      padicNorm.padicNorm_p_of_prime,
    (padicNorm.nat_eq_one_iff _).2 hnd, mul_one]

theorem le_of_prime_lem_14 {M : ℕ} {x : ℚ} {q : ℕ} (hq : q.Prime) (t : ℤ) :
    padicNorm q ((t : ℚ) / prodDef_18 M x) ≤ if q ∣ M ∨ padicNorm q x = 1 then 1
        else (q : ℚ) := by
  have := Fact.mk hq
  have ht : padicNorm q (t : ℚ) ≤ 1 := padicNorm.of_int t
  rw [padicNorm.div]
  by_cases hS : q ∈ finsetDef_160 M x
  · have h := prime_ne_lem hS
    rw [aux_eq_lem_10672 hS, if_neg (by tauto), div_inv_eq_mul]
    calc padicNorm q (t : ℚ) * q ≤ 1 * q := by gcongr
      _ = q := one_mul _
  · have hnd : ¬ q ∣ prodDef_18 M x := fun h => hS (aux_mem_lem_5 hq h)
    rw [(padicNorm.nat_eq_one_iff _).2 hnd, div_one]
    split_ifs
    · exact ht
    · exact ht.trans (by exact_mod_cast hq.one_lt.le)

theorem le_of_prime_lem_38 {q P : ℕ} (hq : q.Prime) (h : q ∣ P) : padicNorm q (P : ℚ) ≤
    (q : ℚ)⁻¹ := by
  have := Fact.mk hq
  have := (padicNorm.dvd_iff_norm_le (p := q) (n := 1) (z := (P : ℤ))).1
      (by simpa using Int.natCast_dvd_natCast.2 h)
  simpa using this

theorem aux_ne_zero_lem_150 {s : ℕ} {Φ : Type} (μ : Φ → Fin s → ℚ) (h : ∀ I, aux_sym_14 μ I = 0) :
    ∃ v₀ : Fin s → ℚ, v₀ ≠ 0 ∧ ∀ φ, v₀ ⬝ᵥ μ φ = 0 := by
  classical
  have h_step_26873 : Submodule.span ℚ (Set.range μ) ≠ ⊤ := by
    intro htop
    obtain ⟨t, aux_sym_1270, h_step_45951, hli⟩ := exists_linearIndependent ℚ (Set.range μ)
    let b : Module.Basis t ℚ (Fin s → ℚ) :=
        Module.Basis.mk hli (by rw [Subtype.range_coe, h_step_45951, htop])
    let e : Fin s ≃ t := (Pi.basisFun ℚ (Fin s)).indexEquiv b
    have hmem : ∀ k, ∃ φ, μ φ = ((e k : t) : Fin s → ℚ) := fun k => aux_sym_1270 (e k).2
    choose I hI using hmem
    have h_step_21558 : LinearIndependent ℚ (Matrix.of fun a k => μ (I k) a).col := by
      have heq : (Matrix.of fun a k => μ (I k) a).col = fun k => ((e k : t) : Fin s → ℚ) := by
        ext k a
        simp [Matrix.col, hI]
      rw [heq]
      exact hli.comp e e.injective
    have hd := (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_cols_iff_isUnit.1 h_step_21558)
    exact hd.ne_zero (h I)
  obtain ⟨g, hg0, hg⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 h_step_26873)
  have key : ∀ x, (fun a => g fun j => if a = j then 1 else 0) ⬝ᵥ x = g x := by
    intro x
    rw [LinearMap.pi_apply_eq_sum_univ g x]
    simp [dotProduct, mul_comm]
  refine ⟨fun a => g fun j => if a = j then 1 else 0, fun h0 => hg0
      (LinearMap.ext fun x => ?_), fun φ => ?_⟩
  · rw [← key x, h0, zero_dotProduct, LinearMap.zero_apply]
  · rw [key]
    exact LinearMap.mem_ker.1 (hg (Submodule.subset_span ⟨φ, rfl⟩))


theorem aux_le_lem_5917 {s : ℕ} {Φ : Type} (f : Φ → ℚ)
    (μ : Φ → Fin s → ℚ) (M ρ C : ℕ)
    (aux_sym_3630 : (Fin s → ℚ) → Fin C) (h : ∀ I, aux_sym_14 μ I = 0) :
    ∃ v v', v ≠ v' ∧ aux_sym_3630 v = aux_sym_3630 v' ∧ (∀ φ, |v ⬝ᵥ μ φ| ≤ s * ρ ∧ |v' ⬝ᵥ μ φ| ≤ s * ρ) ∧
      auxDef_4627 M f μ (v - v') := by
  obtain ⟨v₀, hv₀, h_step_42585⟩ := aux_ne_zero_lem_150 μ h
  obtain ⟨t, t', h_step_36891, hcol⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun t : Fin (C + 1) => aux_sym_3630 (((t : ℕ) : ℚ) • v₀)) (by simp)
  refine ⟨((t : ℕ) : ℚ) • v₀, ((t' : ℕ) : ℚ) • v₀, fun heq => h_step_36891 (Fin.ext ?_), hcol, fun φ => ?_,
    fun φ q _ => ?_⟩
  · exact_mod_cast smul_left_injective ℚ hv₀ heq
  · simp only [smul_dotProduct, h_step_42585, smul_zero, abs_zero, and_self]
    positivity
  · simp only [sub_dotProduct, smul_dotProduct, h_step_42585, smul_zero, sub_self, padicNorm.zero]
    split_ifs <;> positivity


def matrixDef_338 {s : ℕ} {Φ : Type} (μ : Φ → Fin s → ℚ) (I : Fin s → Φ) : Matrix (Fin s) (Fin s) ℚ :=
  Matrix.of fun a k => μ (I k) a

theorem det_eq_lem_76 {s : ℕ} {Φ : Type} (μ : Φ → Fin s → ℚ) (I : Fin s → Φ) :
    (matrixDef_338 μ I).det = aux_sym_14 μ I := rfl

theorem aux_le_lem_10562 {s : ℕ} {Φ : Type} (μ : Φ → Fin s → ℚ) {I₀ : Fin s → Φ} (hm : aux_sym_14 μ I₀ ≠ 0)
    (hmax : ∀ I, |aux_sym_14 μ I| ≤ |aux_sym_14 μ I₀|) (φ : Φ) (k : Fin s) :
    |((matrixDef_338 μ I₀)⁻¹ *ᵥ μ φ) k| ≤ 1 := by
  have hc : (matrixDef_338 μ I₀).updateCol k (μ φ) = matrixDef_338 μ (Function.update I₀ k φ) := by
    ext a k'
    by_cases hk : k' = k
    · subst hk
      simp [matrixDef_338]
    · simp [matrixDef_338, Matrix.updateCol_ne hk, Function.update_of_ne hk]
  have h1 : ((matrixDef_338 μ I₀)⁻¹ *ᵥ μ φ) k = aux_sym_14 μ (Function.update I₀ k φ) / aux_sym_14 μ I₀ := by
    rw [Matrix.inv_def, Matrix.smul_mulVec, ← Matrix.cramer_eq_adjugate_mulVec,
        Pi.smul_apply, smul_eq_mul,
      Matrix.cramer_apply, hc, Ring.inverse_eq_inv, det_eq_lem_76, det_eq_lem_76,
          div_eq_inv_mul]
  rw [h1, abs_div]
  exact (div_le_one (abs_pos.2 hm)).2 (hmax _)

theorem aux_eq_lem_719 {s : ℕ} {Φ : Type} (μ : Φ → Fin s → ℚ) {I₀ : Fin s → Φ}
    (hm : aux_sym_14 μ I₀ ≠ 0) (k : Fin s) :
    (matrixDef_338 μ I₀)⁻¹ *ᵥ μ (I₀ k) = Pi.single k 1 := by
  have h1 : μ (I₀ k) = matrixDef_338 μ I₀ *ᵥ Pi.single k 1 := by
    rw [Matrix.mulVec_single_one]
    ext a
    simp [matrixDef_338, Matrix.col]
  rw [h1, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul (matrixDef_338 μ I₀)
    (by rw [det_eq_lem_76]; exact isUnit_iff_ne_zero.2 hm), Matrix.one_mulVec]

theorem prod_lem_4 {s : ℕ} {Φ : Type} (μ : Φ → Fin s → ℚ) (I₀ : Fin s → Φ) (r : Φ → ℚ)
    (J : Fin s → Φ) :
    aux_sym_14 (fun φ a => r φ * ((matrixDef_338 μ I₀)⁻¹ *ᵥ μ φ) a) J =
      (∏ k, r (J k)) * ((aux_sym_14 μ I₀)⁻¹ * aux_sym_14 μ J) := by
  have aux_sym_5952 : (Matrix.of fun a k => ((matrixDef_338 μ I₀)⁻¹ *ᵥ μ (J k)) a) =
      (matrixDef_338 μ I₀)⁻¹ * matrixDef_338 μ J := by
    ext a k
    simp [matrixDef_338, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have h1 := Matrix.det_mul_row (fun k => r (J k))
      (Matrix.of fun a k => ((matrixDef_338 μ I₀)⁻¹ *ᵥ μ (J k)) a)
  simp only [Matrix.of_apply] at h1
  rw [aux_sym_14, h1, aux_sym_5952, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv, det_eq_lem_76,
    det_eq_lem_76]


theorem log_le_of_prod_lem (aux_sym_8186 : AuxNs2616.aux_sym_66.AuxNs1230) {s : ℕ} {Φ : Type} (f : Φ → ℚ)
    (hf : ∀ φ, f φ ≠ 0)
    (μ ν : Φ → Fin s → ℚ) {M D : ℕ} (hM : 0 < M) (hD : 0 < D) (I₀ : Fin s → Φ) (hm : aux_sym_14 μ I₀ ≠ 0)
    (hν : ∀ J, aux_sym_14 ν J = (∏ k, ((prodDef_18 M (f (J k)) : ℚ) / D)) *
        ((aux_sym_14 μ I₀)⁻¹ * aux_sym_14 μ J))
    (J : Nat.Primes → Fin s → Φ) (aux_sym_5952 : ∀ q, aux_sym_14 ν (J q) ≠ 0) (h_step_18341 : ∀ q, aux_sym_14 μ (J q) ≠ 0)
        (q : Nat.Primes) :
    Real.log (AuxNs2616.aux_sym_5179 (some q) (aux_sym_14 ν (J q))) ≤
      logDef_143 (aux_sym_14 μ) (fun I k => f (I k)) J q + -Real.log
          (AuxNs2616.aux_sym_5179 (some q) ((M : ℚ) * (D : ℚ) ^ s * aux_sym_14 μ I₀)) := by
  have hq : (q : ℕ).Prime := q.2
  have hD0 : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have h_step_54353 : (M : ℚ) * (D : ℚ) ^ s * aux_sym_14 μ I₀ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by exact_mod_cast hM.ne') (pow_ne_zero _ hD0)) hm
  have h_step_5230 : 0 < M * ∏ k, prodDef_18 M (f (J q k)) :=
    Nat.mul_pos hM (Finset.prod_pos fun k _ => aux_lt_lem_903 _ _)
  have hP0 : ((M * ∏ k, prodDef_18 M (f (J q k)) : ℕ) : ℚ) ≠ 0 := by exact_mod_cast h_step_5230.ne'
  have aux_sym_8526 : aux_sym_14 ν (J q) * ((M : ℚ) * (D : ℚ) ^ s * aux_sym_14 μ I₀) =
      ((M * ∏ k, prodDef_18 M (f (J q k)) : ℕ) : ℚ) * aux_sym_14 μ (J q) := by
    rw [hν, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast
    field_simp
  have habs := congrArg (AuxNs2616.aux_sym_5179 (some q)) aux_sym_8526
  rw [eq_of_option_lem_23 aux_sym_8186 (some q) (aux_sym_14 ν (J q)), eq_of_option_lem_23 aux_sym_8186 (some q) _ (aux_sym_14 μ (J q))] at habs
  have ha := lt_of_option_lem_10 aux_sym_8186 (some q) (aux_sym_5952 q)
  have hx := lt_of_option_lem_10 aux_sym_8186 (some q) h_step_54353
  have hb := lt_of_option_lem_10 aux_sym_8186 (some q) (h_step_18341 q)
  have hp := lt_of_option_lem_10 aux_sym_8186 (some q) hP0
  have aux_sym_5417 := congrArg Real.log habs
  rw [Real.log_mul ha.ne' hx.ne', Real.log_mul hp.ne' hb.ne'] at aux_sym_5417
  have h_step_660 : Real.log (AuxNs2616.aux_sym_5179 (some q) ((M * ∏ k, prodDef_18 M (f (J q k)) : ℕ) :
      ℚ)) +
      Real.log (AuxNs2616.aux_sym_5179 (some q) (aux_sym_14 μ (J q))) ≤ logDef_143 (aux_sym_14 μ)
          (fun I k => f (I k)) J q := by
    unfold logDef_143
    split_ifs with hk
    · obtain ⟨k, hk⟩ := hk
      beta_reduce at hk
      have hdvd : (q : ℕ) ∣ M * ∏ k, prodDef_18 M (f (J q k)) := by
        by_cases h_step_44009 : (q : ℕ) ∣ M
        · exact h_step_44009.mul_right _
        · have hmem : (q : ℕ) ∈ finsetDef_160 M (f (J q k)) :=
            aux_mem_lem_1267 (hf _) hq h_step_44009 (fun h1 => hk (by rw [aux_lem_1010, h1, Rat.cast_one]))
          have h1 : (q : ℕ) ∣ prodDef_18 M (f (J q k)) :=
              Finset.dvd_prod_of_mem (fun p : ℕ => p) hmem
          exact Dvd.dvd.mul_left
              (h1.trans (Finset.dvd_prod_of_mem (fun k => prodDef_18 M (f (J q k)))
            (Finset.mem_univ k))) _
      have h2 := le_of_prime_lem_38 hq hdvd
      have h3 : Real.log (AuxNs2616.aux_sym_5179 (some q) ((M * ∏ k, prodDef_18 M (f (J q k)) : ℕ) :
          ℚ)) ≤
          -Real.log (q : ℕ) := by
        rw [← Real.log_inv]
        refine Real.log_le_log hp ?_
        rw [aux_lem_1010]
        have h4 := (Rat.cast_le (K := ℝ)).2 h2
        rwa [Rat.cast_inv, Rat.cast_natCast] at h4
      linarith
    · have h3 : Real.log (AuxNs2616.aux_sym_5179 (some q)
        ((M * ∏ k, prodDef_18 M (f (J q k)) : ℕ) : ℚ)) ≤ 0 := by
        refine Real.log_nonpos hp.le ?_
        rw [aux_lem_1010]
        have := Fact.mk hq
        exact ((Rat.cast_le (K := ℝ)).2 (padicNorm.of_nat _)).trans_eq Rat.cast_one
      linarith
  linarith


theorem log_sum_le_of_place_lem_3 (aux_sym_8186 : AuxNs2616.aux_sym_66.AuxNs1230) (e : FinitePlace ℚ ≃ Nat.Primes)
    (he : ∀ w : FinitePlace ℚ, Ideal.absNorm w.maximalIdeal.asIdeal = (e w : ℕ) ∧ ∀ x : ℚ,
        w x = AuxNs2616.aux_sym_5179 (some (e w)) x)
    {s : ℕ} {Φ : Type} [Fintype Φ] (f : Φ → ℚ) (hf : ∀ φ, f φ ≠ 0) (μ ν : Φ → Fin s → ℚ)
        {M D : ℕ} (hM : 0 < M)
    (hD : 0 < D) (I₀ : Fin s → Φ) (hm : aux_sym_14 μ I₀ ≠ 0)
    (hν : ∀ J, aux_sym_14 ν J = (∏ k, ((prodDef_18 M (f (J k)) : ℚ) / D)) *
        ((aux_sym_14 μ I₀)⁻¹ * aux_sym_14 μ J))
    {V : ℝ} (hV : auxDef_4412 f μ V) (J : Nat.Primes → Fin s → Φ) (aux_sym_5952 : ∀ q, aux_sym_14 ν (J q) ≠ 0) :
    ∑ᶠ q, Real.log (AuxNs2616.aux_sym_5179 (some q) (aux_sym_14 ν (J q))) ≤ V + Real.log M + Real.log ((D :
        ℝ) ^ s) := by
  have h_step_18341 : ∀ q, aux_sym_14 μ (J q) ≠ 0 := fun q h0 => aux_sym_5952 q (by rw [hν, h0, mul_zero, mul_zero])
  have hD0 : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have h_step_54353 : (M : ℚ) * (D : ℚ) ^ s * aux_sym_14 μ I₀ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by exact_mod_cast hM.ne') (pow_ne_zero _ hD0)) hm
  have hframe := (log_sum_eq_of_place_lem_3 e he (aux_sym_14 μ) (fun I k => f (I k)) I₀ J).symm.trans_le
    (hV _ _ (fun _ => hm) fun w => h_step_18341 (e w))
  have h_step_31306 : (support fun q => logDef_143 (aux_sym_14 μ) (fun I k => f (I k)) J q).Finite := by
    have hind : ∀ k : Fin s, (support fun q : Nat.Primes =>
        Real.log (AuxNs2616.aux_sym_5179 (some q) ((fun β : Fin s → Φ => f (β k)) (J q)))).Finite :=
      fun k => log_lem_24 aux_sym_8186 (fun β => f (β k)) J
    refine ((log_lem_24 aux_sym_8186 (aux_sym_14 μ) J).union (Set.finite_iUnion hind)).subset ?_
    intro q hq
    rw [mem_support] at hq
    by_contra hno
    simp only [Set.mem_union, Set.mem_iUnion, mem_support, not_or, not_exists, not_not] at hno
    have hk : ¬ ∃ k, AuxNs2616.aux_sym_5179 (some q) (f (J q k)) ≠ 1 := by
      push_neg
      exact fun k => Real.eq_one_of_pos_of_log_eq_zero (lt_of_option_lem_10 aux_sym_8186 _ (hf _)) (hno.2 k)
    exact hq (by simp only [logDef_143, if_neg hk, hno.1, sub_zero])
  have h_step_33962 : (support fun q : Nat.Primes => -Real.log
      (AuxNs2616.aux_sym_5179 (some q) ((M : ℚ) * (D : ℚ) ^ s * aux_sym_14 μ I₀))).Finite :=
    (log_lem_31 aux_sym_8186 h_step_54353).subset fun q hq => by simpa [mem_support] using hq
  have h_step_19400 : Real.log |(((M : ℚ) * (D : ℚ) ^ s * aux_sym_14 μ I₀ : ℚ) : ℝ)| =
      Real.log M + Real.log ((D : ℝ) ^ s) + Real.log |(aux_sym_14 μ I₀ : ℝ)| := by
    have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
    have hD' : (D : ℝ) ^ s ≠ 0 := pow_ne_zero _ (by exact_mod_cast hD.ne')
    have h1 : |(((M : ℚ) * (D : ℚ) ^ s * aux_sym_14 μ I₀ : ℚ) : ℝ)| = (M : ℝ) *
        (D : ℝ) ^ s * |(aux_sym_14 μ I₀ : ℝ)| := by
      push_cast
      rw [abs_mul, abs_mul, abs_pow, Nat.abs_cast, Nat.abs_cast]
    rw [h1, Real.log_mul (mul_ne_zero hM' hD') (abs_ne_zero.2 (Rat.cast_ne_zero.2 hm)),
        Real.log_mul hM' hD']
  calc ∑ᶠ q, Real.log (AuxNs2616.aux_sym_5179 (some q) (aux_sym_14 ν (J q)))
      ≤ ∑ᶠ q, (logDef_143 (aux_sym_14 μ) (fun I k => f (I k)) J q +
          -Real.log (AuxNs2616.aux_sym_5179 (some q) ((M : ℚ) * (D : ℚ) ^ s * aux_sym_14 μ I₀))) := by
        refine finsum_le_finsum ?_ ?_ fun q => log_le_of_prod_lem aux_sym_8186 f hf μ ν hM hD I₀ hm hν J aux_sym_5952 h_step_18341 q
        · exact log_lem_24 aux_sym_8186 (aux_sym_14 ν) J
        · exact (h_step_31306.union h_step_33962).subset (support_add _ _)
    _ = ∑ᶠ q, logDef_143 (aux_sym_14 μ) (fun I k => f (I k)) J q +
          ∑ᶠ q, -Real.log (AuxNs2616.aux_sym_5179 (some q) ((M : ℚ) * (D : ℚ) ^ s * aux_sym_14 μ I₀)) := by
        apply finsum_add_distrib
        · exact h_step_31306
        · exact h_step_33962
    _ = ∑ᶠ q, logDef_143 (aux_sym_14 μ) (fun I k => f (I k)) J q +
          Real.log |(((M : ℚ) * (D : ℚ) ^ s * aux_sym_14 μ I₀ : ℚ) : ℝ)| := by
        rw [finsum_neg_distrib, log_sum_eq_lem_22 aux_sym_8186 h_step_54353, neg_neg]
    _ ≤ V + Real.log M + Real.log ((D : ℝ) ^ s) := by
        rw [h_step_19400]
        linarith

end aux_sym_4781.aux_sym_2335.AuxNs5893

namespace aux_sym_4781.aux_sym_2335
open aux_sym_5167 aux_sym_5167.V aux_sym_5167.V.AuxNs5038
open Matrix AuxNs5893

theorem aux_lem_17161 : AuxNs5893 := by
  classical
  intro aux_sym_5528 aux_sym_8186 dual s Φ _ f μ V M ρ C aux_sym_3630 hf hM hV hC
  by_cases aux_sym_8921 : ∀ I, aux_sym_14 μ I = 0
  · exact aux_le_lem_5917 f μ M ρ C aux_sym_3630 aux_sym_8921
  push_neg at aux_sym_8921
  obtain ⟨I₁, hI₁⟩ := aux_sym_8921
  have : Nonempty (Fin s → Φ) := ⟨I₁⟩
  obtain ⟨I₀, hI₀⟩ := Finite.exists_max fun I : Fin s → Φ => |aux_sym_14 μ I|
  have hm : aux_sym_14 μ I₀ ≠ 0 := fun h0 =>
    hI₁ (abs_eq_zero.1 (le_antisymm (by simpa [h0] using hI₀ I₁) (abs_nonneg _)))
  obtain ⟨e, he⟩ := aux_sym_5528
  set D : ℕ := ∏ φ, prodDef_18 M (f φ) with hD
  have h_step_19598 : 0 < D := Finset.prod_pos fun φ _ => aux_lt_lem_903 _ _
  have hD0 : (D : ℚ) ≠ 0 := by exact_mod_cast h_step_19598.ne'
  set ν : Φ → Fin s → ℚ := fun φ a => (prodDef_18 M (f φ) : ℚ) / D *
      ((matrixDef_338 μ I₀)⁻¹ *ᵥ μ φ) a with hν
  have h_step_18455 : ∀ J, aux_sym_14 ν J = (∏ k, ((prodDef_18 M (f (J k)) : ℚ) / D)) *
      ((aux_sym_14 μ I₀)⁻¹ * aux_sym_14 μ J) :=
    fun J => prod_lem_4 μ I₀ (fun φ => (prodDef_18 M (f φ) : ℚ) / D) J
  have h_step_26873 : ∀ a, Pi.single a 1 ∈ Submodule.span ℤ (Set.range ν) := by
    intro a
    have hc0 : (prodDef_18 M (f (I₀ a)) : ℚ) ≠ 0 :=
        by exact_mod_cast (aux_lt_lem_903 _ _).ne'
    have hdvd : prodDef_18 M (f (I₀ a)) ∣ D :=
      Finset.dvd_prod_of_mem (fun φ => prodDef_18 M (f φ)) (Finset.mem_univ _)
    have h1 : (Pi.single a 1 : Fin s → ℚ) =
        ((D / prodDef_18 M (f (I₀ a)) : ℕ) : ℤ) • ν (I₀ a) := by
      ext b
      simp only [hν, aux_eq_lem_719 μ hm, Pi.smul_apply, zsmul_eq_mul, Int.cast_natCast,
          Nat.cast_div hdvd hc0]
      rw [← mul_assoc, div_mul_div_comm, mul_comm (D : ℚ) _, div_self
          (mul_ne_zero hc0 hD0), one_mul]
    rw [h1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨I₀ a, rfl⟩)
  obtain ⟨C', cl, hC', aux_sym_446⟩ := dual s Φ ν (V + Real.log M + Real.log ((D : ℝ) ^ s)) h_step_26873
    fun J aux_sym_5952 => log_sum_le_of_place_lem_3 aux_sym_8186 e he f hf μ ν hM h_step_19598 I₀ hm h_step_18455 hV J aux_sym_5952
  obtain ⟨w, hw⟩ : ∃ w : (Fin s → Fin (ρ * D)) → Fin s → ℚ, ∀ y k, w y k = ((y k : ℕ) : ℚ) / D :=
    ⟨_, fun _ _ => rfl⟩
  have h_step_55998 : ∀ y φ, (w y ᵥ* (matrixDef_338 μ I₀)⁻¹) ⬝ᵥ μ φ = w y ⬝ᵥ ((matrixDef_338 μ I₀)⁻¹ *ᵥ μ φ) :=
    fun y φ => (Matrix.dotProduct_mulVec _ _ _).symm
  have hcard : Fintype.card (Fin C' × Fin C) < Fintype.card (Fin s → Fin (ρ * D)) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun]
    have hMr : (0 : ℝ) < M := by exact_mod_cast hM
    have h_step_21353 : (0 : ℝ) < (D : ℝ) ^ s := pow_pos (by exact_mod_cast h_step_19598) s
    have hE : Real.exp (V + Real.log M + Real.log ((D : ℝ) ^ s)) = M * Real.exp V *
        (D : ℝ) ^ s := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log hMr, Real.exp_log h_step_21353]
      ring
    have h1 : (C' : ℝ) * C < ((ρ * D : ℕ) : ℝ) ^ s :=
      calc (C' : ℝ) * C ≤ Real.exp (V + Real.log M + Real.log ((D : ℝ) ^ s)) * C := by gcongr
        _ = (C * M * Real.exp V) * (D : ℝ) ^ s := by rw [hE]; ring
        _ < (ρ : ℝ) ^ s * (D : ℝ) ^ s := mul_lt_mul_of_pos_right hC h_step_21353
        _ = ((ρ * D : ℕ) : ℝ) ^ s := by push_cast; ring
    exact_mod_cast h1
  obtain ⟨y, y', h_step_17688, hF⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun y => (cl fun a => ((y a : ℕ) : ℤ), aux_sym_3630 (w y ᵥ* (matrixDef_338 μ I₀)⁻¹))) hcard
  have h_step_42591 : cl (fun a => ((y a : ℕ) : ℤ)) = cl fun a => ((y' a : ℕ) : ℤ) := congrArg Prod.fst hF
  have h_step_25186 : aux_sym_3630 (w y ᵥ* (matrixDef_338 μ I₀)⁻¹) = aux_sym_3630 (w y' ᵥ* (matrixDef_338 μ I₀)⁻¹) :=
    congrArg Prod.snd hF
  have aux_sym_6294 : ∀ y k, (w y ᵥ* (matrixDef_338 μ I₀)⁻¹) ⬝ᵥ μ (I₀ k) = w y k := by
    intro y k
    rw [h_step_55998, aux_eq_lem_719 μ hm, dotProduct_single, mul_one]
  have aux_sym_7917 : ∀ y φ, |(w y ᵥ* (matrixDef_338 μ I₀)⁻¹) ⬝ᵥ μ φ| ≤ s * ρ := by
    intro y φ
    rw [h_step_55998, dotProduct]
    calc |∑ k, w y k * ((matrixDef_338 μ I₀)⁻¹ *ᵥ μ φ) k| ≤ ∑ k, |w y k *
          ((matrixDef_338 μ I₀)⁻¹ *ᵥ μ φ) k| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin s, (ρ : ℚ) := Finset.sum_le_sum fun k _ => by
          rw [abs_mul]
          have h1 : |w y k| ≤ ρ := by
            rw [hw, abs_of_nonneg (by positivity), div_le_iff₀ (by exact_mod_cast h_step_19598)]
            exact_mod_cast (y k).isLt.le
          calc |w y k| * |((matrixDef_338 μ I₀)⁻¹ *ᵥ μ φ) k| ≤ ρ * 1 :=
                mul_le_mul h1 (aux_le_lem_10562 μ hm hI₀ φ k) (abs_nonneg _) (by positivity)
            _ = ρ := mul_one _
      _ = s * ρ := by simp
  refine ⟨w y ᵥ* (matrixDef_338 μ I₀)⁻¹, w y' ᵥ* (matrixDef_338 μ I₀)⁻¹,
    fun heq => h_step_17688 (funext fun k => Fin.ext ?_), h_step_25186, fun φ => ⟨aux_sym_7917 y φ, aux_sym_7917 y' φ⟩,
        fun φ q hq => ?_⟩
  · have h1 := congrArg (· ⬝ᵥ μ (I₀ k)) heq
    simp only [aux_sym_6294, hw] at h1
    exact_mod_cast (div_left_inj' hD0).1 h1
  · obtain ⟨t, ht⟩ := aux_sym_446 _ _ h_step_42591 φ
    have hc0 : (prodDef_18 M (f φ) : ℚ) ≠ 0 := by exact_mod_cast (aux_lt_lem_903 _ _).ne'
    have heq : (w y ᵥ* (matrixDef_338 μ I₀)⁻¹ - w y' ᵥ* (matrixDef_338 μ I₀)⁻¹) ⬝ᵥ μ φ =
        (t : ℚ) / prodDef_18 M (f φ) := by
      rw [eq_div_iff hc0, sub_dotProduct, h_step_55998, h_step_55998, ← ht]
      simp only [dotProduct, hν, hw]
      rw [← Finset.sum_sub_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      push_cast
      ring
    rw [heq, Nat.cast_ite, Nat.cast_one]
    exact le_of_prime_lem_14 hq t

end aux_sym_4781.aux_sym_2335
