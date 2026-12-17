import Proofs.General.AuxLemmas941

noncomputable section

open Set Topology Polynomial

namespace aux_sym_5167.aux_sym_7962.aux_sym_279

open aux_sym_5167.AuxNs5459 (AuxStruct22 aux_sym_280 AuxNs5296 auxDef_7241 aux_sym_636 aux_sym_4501)

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

private def ringHomDef_45 (ξ : Fin n → K) (t : K) : Polynomial (MvPolynomial (Fin n) k) →+* K :=
  eval₂RingHom (MvPolynomial.aeval ξ : MvPolynomial (Fin n) k →ₐ[k] K).toRingHom t

private lemma eq_of_mvpoly_lem_279 (ξ : Fin n → K) (t : K) (S : Polynomial (MvPolynomial (Fin n) k)) :
    auxDef_7241 ξ t S = ringHomDef_45 ξ t S := rfl

private lemma aeval_eq_of_mvpoly_lem_172 (ξ : Fin n → K) (t : K) (c : MvPolynomial (Fin n) k) :
    ringHomDef_45 ξ t (C c) = MvPolynomial.aeval ξ c := by
  simp [ringHomDef_45]

variable [Algebra k ℂ]

private def mvpolyRingHomAlgHomDef_9 (p : AuxStruct22 n × ℂ) : Polynomial (MvPolynomial (Fin n) k) →+* ℂ :=
  eval₂RingHom (MvPolynomial.aeval p.1 : MvPolynomial (Fin n) k →ₐ[k] ℂ).toRingHom p.2

private lemma mvpoly_alg_hom_eq_lem_57 (p : AuxStruct22 n × ℂ) (c : MvPolynomial (Fin n) k) :
    mvpolyRingHomAlgHomDef_9 p (C c) = MvPolynomial.eval p.1 (MvPolynomial.map (algebraMap k ℂ) c) := by
  simp [mvpolyRingHomAlgHomDef_9, MvPolynomial.eval_map, MvPolynomial.aeval_def]

private lemma eq_of_mvpoly_poly_lem_6 (S : Polynomial (MvPolynomial (Fin n) k)) (p : AuxStruct22 n × ℂ) :
    aux_sym_636 (aux_sym_4501 S) p = mvpolyRingHomAlgHomDef_9 p S := by
  simp only [aux_sym_636, aux_sym_4501, mvpolyRingHomAlgHomDef_9, coe_eval₂RingHom, eval₂_map]
  refine congrArg (fun f => eval₂ f p.2 S) (RingHom.ext fun c => ?_)
  simp [MvPolynomial.eval_map, MvPolynomial.aeval_def]

private lemma continuous_of_mvpoly_lem_4 (T : Polynomial (MvPolynomial (Fin n) ℂ)) : Continuous (aux_sym_636 T) := by
  unfold aux_sym_636
  simp only [eval₂_eq_sum_range]
  exact continuous_finsetSum _ fun i _ =>
    ((MvPolynomial.continuous_eval _).comp continuous_fst).mul (continuous_snd.pow i)

private lemma complex_continuous_of_mvpoly_lem_4 (S : Polynomial (MvPolynomial (Fin n) k)) :
    Continuous fun p : AuxStruct22 n × ℂ => mvpolyRingHomAlgHomDef_9 p S := by
  exact (continuous_of_mvpoly_lem_4 (aux_sym_4501 S)).congr fun p => eq_of_mvpoly_poly_lem_6 S p

section Points

variable {R : Subalgebra k K}

private def aux_sym_7939.algHomComplexDef (φ : aux_sym_7939 R) : R →ₐ[k] ℂ := φ

private lemma aux_sym_7939.aux_sym_6400 (φ : aux_sym_7939 R) {s : K} (h : s ∈ R) : φ.val s = φ.algHomComplexDef ⟨s, h⟩ := by
  simp only [aux_sym_7939.val, h, ↓reduceDIte]
  rfl

private lemma aux_sym_7939.aux_eq_zero_lem_42 (φ : aux_sym_7939 R) {s : K} (h : s ∉ R) : φ.val s = 0 := by
  simp only [aux_sym_7939.val, h, ↓reduceDIte]

private lemma aux_sym_7939.aux_lem_530 (φ : aux_sym_7939 R) {s s' : K} (hs : s ∈ R) (hs' : s' ∈ R) :
    φ.val (s + s') = φ.val s + φ.val s' := by
  rw [φ.aux_sym_6400 hs, φ.aux_sym_6400 hs', φ.aux_sym_6400 (add_mem hs hs'), ← map_add]
  rfl

private lemma aux_sym_7939.aux_lem_585 (φ : aux_sym_7939 R) {s s' : K} (hs : s ∈ R) (hs' : s' ∈ R) :
    φ.val (s * s') = φ.val s * φ.val s' := by
  rw [φ.aux_sym_6400 hs, φ.aux_sym_6400 hs', φ.aux_sym_6400 (mul_mem hs hs'), ← map_mul]
  rfl

private lemma aux_sym_7939.aux_lem_531 (φ : aux_sym_7939 R) {s : K} (hs : s ∈ R) (m : ℕ) : φ.val (s ^ m) = φ.val s ^ m := by
  rw [φ.aux_sym_6400 hs, φ.aux_sym_6400 (pow_mem hs m), ← map_pow]
  rfl

private lemma aux_sym_7939.alg_hom_eq_lem_4 (φ : aux_sym_7939 R) (c : k) : φ.val (algebraMap k K c) = algebraMap k ℂ c := by
  rw [φ.aux_sym_6400 (R.algebraMap_mem c), ← φ.algHomComplexDef.commutes c]
  rfl

private lemma aux_sym_7939.aux_lem_319 (φ : aux_sym_7939 R) : φ.val (1 : K) = 1 := by
  simpa using φ.alg_hom_eq_lem_4 1

private lemma aux_sym_7939.aux_sym_290 (φ : aux_sym_7939 R) : φ.val (0 : K) = 0 := by
  simpa using φ.alg_hom_eq_lem_4 0

omit [Algebra k ℂ] in
private lemma aux_sym_8037 {ξ : Fin n → K} (hξ : ∀ i, ξ i ∈ R) (c : MvPolynomial (Fin n) k) :
    MvPolynomial.aeval ξ c ∈ R := by
  have h : MvPolynomial.aeval ξ c ∈ Algebra.adjoin k (range ξ) := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨c, rfl⟩
  exact Algebra.adjoin_le (range_subset_iff.2 hξ) h

private lemma aux_sym_7939.aux_sym_10227 (φ : aux_sym_7939 R) {ξ : Fin n → K} (hξ : ∀ i, ξ i ∈ R) (c : MvPolynomial (Fin n) k) :
    φ.val (MvPolynomial.aeval ξ c) = MvPolynomial.aeval (φ.aux_sym_317 ξ) c := by
  induction c using MvPolynomial.induction_on with
  | C a => simpa using φ.alg_hom_eq_lem_4 a
  | add p q hp hq => rw [map_add, φ.aux_lem_530 (aux_sym_8037 hξ p) (aux_sym_8037 hξ q), hp, hq, map_add]
  | mul_X p i hp =>
    rw [map_mul, φ.aux_lem_585 (aux_sym_8037 hξ p) (aux_sym_8037 hξ _), hp, map_mul, MvPolynomial.aeval_X,
      MvPolynomial.aeval_X]
    rfl

omit [Algebra k ℂ] in
private lemma mem_of_mvpoly_poly_lem_10 {ξ : Fin n → K} {t : K} (hξ : ∀ i, ξ i ∈ R) (ht : t ∈ R)
    (S : Polynomial (MvPolynomial (Fin n) k)) : ringHomDef_45 ξ t S ∈ R := by
  induction S using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial m a =>
    simp only [ringHomDef_45, coe_eval₂RingHom, eval₂_monomial, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact mul_mem (aux_sym_8037 hξ a) (pow_mem ht m)

private lemma aux_sym_7939.eq_of_mvpoly_poly_lem_51 (φ : aux_sym_7939 R) {ξ : Fin n → K} {t : K} (hξ : ∀ i, ξ i ∈ R) (ht : t ∈ R)
    (S : Polynomial (MvPolynomial (Fin n) k)) : φ.val (ringHomDef_45 ξ t S) = mvpolyRingHomAlgHomDef_9 (φ.aux_sym_317 ξ, φ.val t) S := by
  induction S using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, φ.aux_lem_530 (mem_of_mvpoly_poly_lem_10 hξ ht p) (mem_of_mvpoly_poly_lem_10 hξ ht q), hp, hq, map_add]
  | monomial m a =>
    simp only [ringHomDef_45, mvpolyRingHomAlgHomDef_9, coe_eval₂RingHom, eval₂_monomial, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [φ.aux_lem_585 (aux_sym_8037 hξ a) (pow_mem ht m), φ.aux_lem_531 ht, φ.aux_sym_10227 hξ]

end Points

section Cover

variable {ξ : Fin n → K} {t : K} {Δ : MvPolynomial (Fin n) k}

omit [Algebra k ℂ] in
private lemma aux_mem_lem_1839 (i : Fin n) : ξ i ∈ mvpolySubalgebraAevalDef_3 ξ t Δ :=
  Algebra.subset_adjoin (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_range_self i)))

omit [Algebra k ℂ] in
private lemma aux_mem_lem_1609 : t ∈ mvpolySubalgebraAevalDef_3 ξ t Δ := Algebra.subset_adjoin (mem_insert _ _)

omit [Algebra k ℂ] in
private lemma mvpoly_aeval_mem_lem_8 : (MvPolynomial.aeval ξ Δ)⁻¹ ∈ mvpolySubalgebraAevalDef_3 ξ t Δ :=
  Algebra.subset_adjoin (mem_insert_of_mem _ (mem_insert _ _))

variable {Z : aux_sym_280 n}

private lemma aeval_ne_zero_lem_27 (aux_sym_5944 : AuxNs5296 ξ t Δ Z) : MvPolynomial.aeval ξ Δ ≠ 0 := by
  obtain ⟨hdisc, ⟨P, hP, -, aux_sym_5181⟩, -⟩ := aux_sym_5944
  intro h0
  have hdvd : P ∣ C Δ := (aux_sym_5181 _).1 (by rw [eq_of_mvpoly_lem_279, aeval_eq_of_mvpoly_lem_172, h0])
  have h1 : Z.eqn ∣ C Z.aux_sym_8326 := by
    rw [hP, hdisc, ← Polynomial.map_C]
    exact Polynomial.map_dvd _ hdvd
  have h2 := Polynomial.natDegree_le_of_dvd h1 (Polynomial.C_ne_zero.2 Z.aux_sym_2307)
  rw [Polynomial.natDegree_C] at h2
  exact absurd Z.degree_pos (by omega)

private lemma mvpoly_poly_eq_lem_45 (aux_sym_5944 : AuxNs5296 ξ t Δ Z) {s : K} (hs : s ∈ mvpolySubalgebraAevalDef_3 ξ t Δ) :
    ∃ r : ℕ × Polynomial (MvPolynomial (Fin n) k), ringHomDef_45 ξ t r.2 = MvPolynomial.aeval ξ Δ ^ r.1 * s := by
  have hδ := aeval_ne_zero_lem_27 aux_sym_5944
  induction hs using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | rfl | ⟨i, rfl⟩
    · exact ⟨(0, X), by simp [ringHomDef_45]⟩
    · exact ⟨(1, 1), by simp [hδ]⟩
    · exact ⟨(0, C (MvPolynomial.X i)), by simp [ringHomDef_45]⟩
  | algebraMap c => exact ⟨(0, C (MvPolynomial.C c)), by simp [ringHomDef_45]⟩
  | add x y _ _ hx hy =>
    obtain ⟨⟨e, S⟩, hS⟩ := hx
    obtain ⟨⟨e', S'⟩, hS'⟩ := hy
    refine ⟨(e + e', C Δ ^ e' * S + C Δ ^ e * S'), ?_⟩
    simp only [map_add, map_mul, map_pow, aeval_eq_of_mvpoly_lem_172] at hS hS' ⊢
    rw [hS, hS']
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨⟨e, S⟩, hS⟩ := hx
    obtain ⟨⟨e', S'⟩, hS'⟩ := hy
    refine ⟨(e + e', S * S'), ?_⟩
    simp only [map_mul] at hS hS' ⊢
    rw [hS, hS']
    ring

private lemma mvpoly_poly_eq_lem_86 (aux_sym_5944 : AuxNs5296 ξ t Δ Z) {s : K} (hs : s ∈ mvpolySubalgebraAevalDef_3 ξ t Δ) :
    ∀ᶠ e : ℕ in Filter.atTop, ∃ S : Polynomial (MvPolynomial (Fin n) k),
      auxDef_7241 ξ t S = MvPolynomial.aeval ξ Δ ^ e * s := by
  obtain ⟨⟨e₀, S⟩, hS⟩ := mvpoly_poly_eq_lem_45 aux_sym_5944 hs
  refine Filter.eventually_atTop.2 ⟨e₀, fun e he => ⟨C Δ ^ (e - e₀) * S, ?_⟩⟩
  rw [eq_of_mvpoly_lem_279, map_mul, map_pow, aeval_eq_of_mvpoly_lem_172, hS, ← mul_assoc, ← pow_add, Nat.sub_add_cancel he]

end Cover

section Lift

variable {ξ : Fin n → K} {t : K} {Δ : MvPolynomial (Fin n) k} {Z : aux_sym_280 n}

open Classical in
private def aux_sym_2469 (aux_sym_5944 : AuxNs5296 ξ t Δ Z) (q : AuxStruct22 n × ℂ) (s : K) : ℂ :=
  if h : s ∈ mvpolySubalgebraAevalDef_3 ξ t Δ then
    mvpolyRingHomAlgHomDef_9 q (Classical.choose (mvpoly_poly_eq_lem_45 aux_sym_5944 h)).2 / mvpolyRingHomAlgHomDef_9 q (C Δ) ^ (Classical.choose (mvpoly_poly_eq_lem_45 aux_sym_5944 h)).1
  else 0

omit [Algebra k ℂ] in
private lemma eq_zero_of_mvpoly_poly_lem_18 {s : K} {e e' : ℕ} {S S' : Polynomial (MvPolynomial (Fin n) k)}
    (h : ringHomDef_45 ξ t S = MvPolynomial.aeval ξ Δ ^ e * s) (h' : ringHomDef_45 ξ t S' = MvPolynomial.aeval ξ Δ ^ e' * s) :
    ringHomDef_45 ξ t (S * C Δ ^ e' - S' * C Δ ^ e) = 0 := by
  rw [map_sub, map_mul, map_mul, map_pow, map_pow, aeval_eq_of_mvpoly_lem_172, h, h']
  ring

private lemma eq_of_mvpoly_poly_lem_57 (aux_sym_5944 : AuxNs5296 ξ t Δ Z) {q : AuxStruct22 n × ℂ}
    (aux_sym_5181 : ∀ S : Polynomial (MvPolynomial (Fin n) k), ringHomDef_45 ξ t S = 0 → mvpolyRingHomAlgHomDef_9 q S = 0) (hd : mvpolyRingHomAlgHomDef_9 q (C Δ) ≠ 0) {s : K}
    (hs : s ∈ mvpolySubalgebraAevalDef_3 ξ t Δ) {e : ℕ} {S : Polynomial (MvPolynomial (Fin n) k)}
    (h : ringHomDef_45 ξ t S = MvPolynomial.aeval ξ Δ ^ e * s) :
    aux_sym_2469 aux_sym_5944 q s = mvpolyRingHomAlgHomDef_9 q S / mvpolyRingHomAlgHomDef_9 q (C Δ) ^ e := by
  have hc := Classical.choose_spec (mvpoly_poly_eq_lem_45 aux_sym_5944 hs)
  simp only [aux_sym_2469, hs, ↓reduceDIte]
  rw [div_eq_div_iff (pow_ne_zero _ hd) (pow_ne_zero _ hd), ← sub_eq_zero]
  have := aux_sym_5181 _ (eq_zero_of_mvpoly_poly_lem_18 hc h)
  rwa [map_sub, map_mul, map_mul, map_pow, map_pow] at this

private def aux_sym_8918 (aux_sym_5944 : AuxNs5296 ξ t Δ Z) (q : AuxStruct22 n × ℂ)
    (aux_sym_5181 : ∀ S : Polynomial (MvPolynomial (Fin n) k), ringHomDef_45 ξ t S = 0 → mvpolyRingHomAlgHomDef_9 q S = 0) (hd : mvpolyRingHomAlgHomDef_9 q (C Δ) ≠ 0) :
    mvpolySubalgebraAevalDef_3 ξ t Δ →ₐ[k] ℂ where
  toFun r := aux_sym_2469 aux_sym_5944 q r
  map_one' := by
    rw [eq_of_mvpoly_poly_lem_57 aux_sym_5944 aux_sym_5181 hd (1 : mvpolySubalgebraAevalDef_3 ξ t Δ).2 (e := 0) (S := 1) (by simp)]
    simp
  map_mul' r r' := by
    obtain ⟨⟨e, S⟩, h⟩ := mvpoly_poly_eq_lem_45 aux_sym_5944 r.2
    obtain ⟨⟨e', S'⟩, h'⟩ := mvpoly_poly_eq_lem_45 aux_sym_5944 r'.2
    rw [eq_of_mvpoly_poly_lem_57 aux_sym_5944 aux_sym_5181 hd r.2 h, eq_of_mvpoly_poly_lem_57 aux_sym_5944 aux_sym_5181 hd r'.2 h',
      eq_of_mvpoly_poly_lem_57 aux_sym_5944 aux_sym_5181 hd (r * r').2 (e := e + e') (S := S * S')
        (by simp only [map_mul, Subalgebra.coe_mul, h, h']; ring)]
    rw [map_mul, pow_add, mul_div_mul_comm]
  map_zero' := by
    rw [eq_of_mvpoly_poly_lem_57 aux_sym_5944 aux_sym_5181 hd (0 : mvpolySubalgebraAevalDef_3 ξ t Δ).2 (e := 0) (S := 0) (by simp)]
    simp
  map_add' r r' := by
    obtain ⟨⟨e, S⟩, h⟩ := mvpoly_poly_eq_lem_45 aux_sym_5944 r.2
    obtain ⟨⟨e', S'⟩, h'⟩ := mvpoly_poly_eq_lem_45 aux_sym_5944 r'.2
    rw [eq_of_mvpoly_poly_lem_57 aux_sym_5944 aux_sym_5181 hd r.2 h, eq_of_mvpoly_poly_lem_57 aux_sym_5944 aux_sym_5181 hd r'.2 h',
      eq_of_mvpoly_poly_lem_57 aux_sym_5944 aux_sym_5181 hd (r + r').2 (e := e + e') (S := C Δ ^ e' * S + C Δ ^ e * S')
        (by simp only [map_add, map_mul, map_pow, aeval_eq_of_mvpoly_lem_172, Subalgebra.coe_add, h, h']; ring)]
    rw [map_add, map_mul, map_mul, map_pow, map_pow]
    field_simp
    ring
  commutes' c := by
    rw [eq_of_mvpoly_poly_lem_57 aux_sym_5944 aux_sym_5181 hd (algebraMap k (mvpolySubalgebraAevalDef_3 ξ t Δ) c).2 (e := 0) (S := C (MvPolynomial.C c))
      (by simp [ringHomDef_45])]
    simp [mvpolyRingHomAlgHomDef_9]

end Lift

section Embedding

variable {ξ : Fin n → K} {t : K} {Δ : MvPolynomial (Fin n) k} {Z : aux_sym_280 n}

private lemma aux_sym_7939.eq_of_mvpoly_poly_lem_50 (φ : aux_sym_7939 (mvpolySubalgebraAevalDef_3 ξ t Δ)) (S : Polynomial (MvPolynomial (Fin n) k)) :
    φ.val (ringHomDef_45 ξ t S) = mvpolyRingHomAlgHomDef_9 (φ.aux_sym_317 ξ, φ.val t) S :=
  φ.eq_of_mvpoly_poly_lem_51 aux_mem_lem_1839 aux_mem_lem_1609 S

private lemma aux_sym_7939.mvpoly_aeval_eq_lem_18 (φ : aux_sym_7939 (mvpolySubalgebraAevalDef_3 ξ t Δ)) :
    φ.val (MvPolynomial.aeval ξ Δ) = mvpolyRingHomAlgHomDef_9 (φ.aux_sym_317 ξ, φ.val t) (C Δ) := by
  rw [← φ.eq_of_mvpoly_poly_lem_50, aeval_eq_of_mvpoly_lem_172]

private lemma aux_sym_7939.aux_ne_zero_lem_427 (aux_sym_5944 : AuxNs5296 ξ t Δ Z) (φ : aux_sym_7939 (mvpolySubalgebraAevalDef_3 ξ t Δ)) :
    mvpolyRingHomAlgHomDef_9 (φ.aux_sym_317 ξ, φ.val t) (C Δ) ≠ 0 := by
  have hm : MvPolynomial.aeval ξ Δ ∈ mvpolySubalgebraAevalDef_3 ξ t Δ := aux_sym_8037 aux_mem_lem_1839 Δ
  have h := φ.aux_lem_585 hm mvpoly_aeval_mem_lem_8
  rw [mul_inv_cancel₀ (aeval_ne_zero_lem_27 aux_sym_5944), φ.aux_lem_319, φ.mvpoly_aeval_eq_lem_18] at h
  exact left_ne_zero_of_mul_eq_one h.symm

private lemma aux_sym_7939.eq_zero_of_mvpoly_poly_lem_10 (φ : aux_sym_7939 (mvpolySubalgebraAevalDef_3 ξ t Δ)) {S : Polynomial (MvPolynomial (Fin n) k)}
    (hS : ringHomDef_45 ξ t S = 0) : mvpolyRingHomAlgHomDef_9 (φ.aux_sym_317 ξ, φ.val t) S = 0 := by
  rw [← φ.eq_of_mvpoly_poly_lem_50, hS, φ.aux_sym_290]

private lemma aux_sym_7939.aux_eq_lem_3466 (aux_sym_5944 : AuxNs5296 ξ t Δ Z) (φ : aux_sym_7939 (mvpolySubalgebraAevalDef_3 ξ t Δ)) (s : K) :
    φ.val s = aux_sym_2469 aux_sym_5944 (φ.aux_sym_317 ξ, φ.val t) s := by
  by_cases hs : s ∈ mvpolySubalgebraAevalDef_3 ξ t Δ
  · obtain ⟨⟨e, S⟩, h⟩ := mvpoly_poly_eq_lem_45 aux_sym_5944 hs
    have hd := φ.aux_ne_zero_lem_427 aux_sym_5944
    rw [eq_of_mvpoly_poly_lem_57 aux_sym_5944 (fun _ => φ.eq_zero_of_mvpoly_poly_lem_10) hd hs h, eq_div_iff (pow_ne_zero _ hd)]
    have h' := congrArg φ.val h
    rw [φ.eq_of_mvpoly_poly_lem_50, φ.aux_lem_585 (pow_mem (aux_sym_8037 aux_mem_lem_1839 Δ) _) hs,
      φ.aux_lem_531 (aux_sym_8037 aux_mem_lem_1839 Δ), φ.mvpoly_aeval_eq_lem_18] at h'
    rw [h', mul_comm]
  · simp [aux_sym_2469, hs, φ.aux_eq_zero_lem_42 hs]

private lemma aux_lem_31248 (aux_sym_5944 : AuxNs5296 ξ t Δ Z) :
    IsEmbedding fun φ : aux_sym_7939 (mvpolySubalgebraAevalDef_3 ξ t Δ) => (φ.aux_sym_317 ξ, φ.val t) := by
  let D : Set (AuxStruct22 n × ℂ) := {q | mvpolyRingHomAlgHomDef_9 q (C Δ) ≠ 0}
  let F : aux_sym_7939 (mvpolySubalgebraAevalDef_3 ξ t Δ) → D := fun φ => ⟨(φ.aux_sym_317 ξ, φ.val t), φ.aux_ne_zero_lem_427 aux_sym_5944⟩
  let H : D → K → ℂ := fun q s => aux_sym_2469 aux_sym_5944 q.1 s
  have hG : (fun φ : aux_sym_7939 (mvpolySubalgebraAevalDef_3 ξ t Δ) => fun s => φ.val s) = H ∘ F :=
    funext fun φ => funext fun s => φ.aux_eq_lem_3466 aux_sym_5944 s
  have hind : IsInducing fun φ : aux_sym_7939 (mvpolySubalgebraAevalDef_3 ξ t Δ) => fun s => φ.val s := ⟨rfl⟩
  have hF : Continuous F := Continuous.subtype_mk
    ((continuous_pi fun i => (continuous_apply (ξ i)).comp hind.continuous).prodMk
      ((continuous_apply t).comp hind.continuous)) _
  have hH : Continuous H := continuous_pi fun s => by
    by_cases h : s ∈ mvpolySubalgebraAevalDef_3 ξ t Δ
    · simp only [H, aux_sym_2469, h, ↓reduceDIte]
      exact ((complex_continuous_of_mvpoly_lem_4 _).comp continuous_subtype_val).div
        (((complex_continuous_of_mvpoly_lem_4 _).comp continuous_subtype_val).pow _) fun q => pow_ne_zero _ q.2
    · simp only [H, aux_sym_2469, h, ↓reduceDIte]
      exact continuous_const
  refine ⟨IsInducing.subtypeVal.comp (IsInducing.of_comp hF hH (hG ▸ hind)), fun φ φ' h => ?_⟩
  have aux_sym_6589 : ∀ s, φ.val s = φ'.val s := fun s => by
    have := congrFun (congrArg H (Subtype.ext h : F φ = F φ')) s
    rwa [← Function.comp_apply (f := H), ← hG, ← Function.comp_apply (f := H) (g := F), ← hG] at this
  exact AlgHom.ext fun r => by
    have := aux_sym_6589 r
    rwa [φ.aux_sym_6400 r.2, φ'.aux_sym_6400 r.2] at this

end Embedding

section Range

variable {ξ : Fin n → K} {t : K} {Δ : MvPolynomial (Fin n) k} {Z : aux_sym_280 n}

private lemma aux_eq_lem_6520 (aux_sym_5944 : AuxNs5296 ξ t Δ Z) :
    range (fun φ : aux_sym_7939 (mvpolySubalgebraAevalDef_3 ξ t Δ) => (φ.aux_sym_317 ξ, φ.val t)) = Z.aux_sym_8060 := by
  obtain ⟨hdisc, ⟨P, hP, -, aux_sym_5181⟩, -⟩ := id aux_sym_5944
  have h_step_49406 : ∀ q : AuxStruct22 n × ℂ, MvPolynomial.eval q.1 Z.aux_sym_8326 = mvpolyRingHomAlgHomDef_9 q (C Δ) := fun q => by
    rw [hdisc, mvpoly_alg_hom_eq_lem_57]
  ext q
  constructor
  · rintro ⟨φ, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [hP, eq_of_mvpoly_poly_lem_6]
      exact φ.eq_zero_of_mvpoly_poly_lem_10 ((aux_sym_5181 P).2 dvd_rfl)
    · rw [h_step_49406]
      exact φ.aux_ne_zero_lem_427 aux_sym_5944
  · rintro ⟨h0, hd⟩
    rw [h_step_49406] at hd
    have h_step_43778 : ∀ S : Polynomial (MvPolynomial (Fin n) k), ringHomDef_45 ξ t S = 0 → mvpolyRingHomAlgHomDef_9 q S = 0 :=
      fun S hS => by
        obtain ⟨Q, rfl⟩ := (aux_sym_5181 S).1 hS
        rw [map_mul, ← eq_of_mvpoly_poly_lem_6, ← hP, h0, zero_mul]
    let φ : aux_sym_7939 (mvpolySubalgebraAevalDef_3 ξ t Δ) := aux_sym_8918 aux_sym_5944 q h_step_43778 hd
    refine ⟨φ, Prod.ext (funext fun i => ?_) ?_⟩
    · change φ.val (ξ i) = q.1 i
      rw [φ.aux_sym_6400 (aux_mem_lem_1839 i)]
      change aux_sym_2469 aux_sym_5944 q (ξ i) = q.1 i
      rw [eq_of_mvpoly_poly_lem_57 aux_sym_5944 h_step_43778 hd (aux_mem_lem_1839 i) (e := 0) (S := C (MvPolynomial.X i)) (by simp [ringHomDef_45])]
      simp [mvpolyRingHomAlgHomDef_9]
    · change φ.val t = q.2
      rw [φ.aux_sym_6400 aux_mem_lem_1609]
      change aux_sym_2469 aux_sym_5944 q t = q.2
      rw [eq_of_mvpoly_poly_lem_57 aux_sym_5944 h_step_43778 hd aux_mem_lem_1609 (e := 0) (S := X) (by simp [ringHomDef_45])]
      simp [mvpolyRingHomAlgHomDef_9]

end Range

theorem aux_lem_1690 : auxDef_419 := by
  intro k K _ _ _ _ n ξ t Δ Z aux_sym_5944
  refine ⟨aux_lem_31248 aux_sym_5944, aux_eq_lem_6520 aux_sym_5944, aeval_ne_zero_lem_27 aux_sym_5944,
    fun S => ⟨mem_of_mvpoly_poly_lem_10 aux_mem_lem_1839 aux_mem_lem_1609 S, fun φ => ?_⟩,
    fun s hs => mvpoly_poly_eq_lem_86 aux_sym_5944 hs⟩
  rw [eq_of_mvpoly_poly_lem_6]
  exact φ.eq_of_mvpoly_poly_lem_50 S

end aux_sym_5167.aux_sym_7962.aux_sym_279
