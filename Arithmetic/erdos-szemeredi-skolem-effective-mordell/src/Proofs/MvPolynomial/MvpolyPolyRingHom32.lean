module
public import Proofs.WittVector.WittIntermediateFieldNumberField5
public import Proofs.WittVector.WittMvpolyPoly10

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 AuxNs1303

variable {𝒞 : Cone} {d₀ d' : ℕ}

section Universal

variable (𝒞 d₀ d') (K : Type) [CommRing K]

abbrev mvpolyDef_285 : Type := MvPolynomial (aux_sym_384 (aux_sym_7386 𝒞 d₀ d') ⊕ Bool) K

variable {𝒞 d₀ d'}

def auxDef_2550 (t : AuxNs1303 𝒞 d₀ d') (l : ℕ) (hl : l < 2) : mvpolyDef_285 𝒞 d₀ d' K :=
  X (Sum.inl ⟨(t, l), hl⟩)

def auxDef_12636 : mvpolyDef_285 𝒞 d₀ d' K := X (Sum.inr false)

def auxDef_9712 : mvpolyDef_285 𝒞 d₀ d' K := X (Sum.inr true)

def auxDef_12710 (t : AuxNs1303 𝒞 d₀ d') : mvpolyDef_285 𝒞 d₀ d' K :=
  auxDef_2550 K t 0 (by norm_num) * auxDef_9712 K

def auxDef_14072 (p : ℕ) (c : Bool) (t : AuxNs1303 𝒞 d₀ d') : mvpolyDef_285 𝒞 d₀ d' K :=
  auxDef_2550 K t 1 (by norm_num) * auxDef_9712 K ^ p -
    auxDef_2550 K t 0 (by norm_num) ^ p * auxDef_2550 K (den c) 1 (by norm_num) * auxDef_9712 K ^ (2 * p)

def ringHomEvalDef (c : Bool) : mvpolyDef_152 𝒞 d₀ d' →+* mvpolyDef_285 𝒞 d₀ d' K :=
  eval₂Hom (Int.castRingHom _) fun t => if aux_sym_8554 c t then auxDef_12710 K t else 0

def algHomPrimeCoeffDef {p : ℕ} [Fact p.Prime] {S : Type} [Field S] [Algebra K S] (c : Bool)
    (x : aux_sym_3628 p (AuxNs1303 𝒞 d₀ d') S) (r : S) : mvpolyDef_285 𝒞 d₀ d' K →ₐ[K] S :=
  aeval (Sum.elim (fun v => (x v.1.1).coeff v.1.2)
    fun u => if u then ((x (den c)).coeff 0)⁻¹ else r)

def evalDef_24 (c : Bool) : mvpolyDef_285 𝒞 d₀ d' K :=
  ((polyDef_29 c).map (ringHomEvalDef K c)).eval (auxDef_12636 K)

def polyEvalDef_21 (c : Bool) : mvpolyDef_285 𝒞 d₀ d' K :=
  ((Polynomial.derivative (polySumDef_16 c)).map (ringHomEvalDef K c)).eval (evalDef_24 K c)

def polySumDef_11 (c : Bool) (a : 𝒞.θ) : Polynomial (mvpolyDef_152 𝒞 d₀ d') :=
  ∑ k : Fin d₀, Polynomial.C (X (auxDef_8474 c a k)) * Polynomial.X ^ (k : ℕ)

def mvpolyPrimeDef_3 (p : ℕ) [Fact p.Prime] (d : ℕ) :
    MvPolynomial ((Fin (d + 1) ⊕ Fin (d + 1)) ⊕ Unit) ℤ :=
  Classical.choose (aux_lem_14088 d p)

def auxDef_2830 (c : Bool) (k : Fin (d₀ + 1)) : mvpolyDef_285 𝒞 d₀ d' K :=
  if h : (k : ℕ) < d₀ then auxDef_12710 K (auxDef_10853 c ⟨k, h⟩) else 1

def auxDef_10642 (p : ℕ) (c : Bool) (k : Fin (d₀ + 1)) : mvpolyDef_285 𝒞 d₀ d' K :=
  if h : (k : ℕ) < d₀ then auxDef_14072 K p c (auxDef_10853 c ⟨k, h⟩) else 0

def auxDef_1619 (c : Bool) (a : 𝒞.θ) (k : Fin (d₀ + 1)) : mvpolyDef_285 𝒞 d₀ d' K :=
  if h : (k : ℕ) < d₀ then auxDef_12710 K (auxDef_8474 c a ⟨k, h⟩) else 0

def auxDef_8705 (p : ℕ) (c : Bool) (a : 𝒞.θ) (k : Fin (d₀ + 1)) : mvpolyDef_285 𝒞 d₀ d' K :=
  if h : (k : ℕ) < d₀ then auxDef_14072 K p c (auxDef_8474 c a ⟨k, h⟩) else 0

def primeEvalDef_6 (p : ℕ) [Fact p.Prime] (c : Bool) : mvpolyDef_285 𝒞 d₀ d' K :=
  eval₂Hom (Int.castRingHom _)
    (Sum.elim (Sum.elim (auxDef_2830 K c) (auxDef_10642 K p c)) fun _ => evalDef_24 K c) (mvpolyPrimeDef_3 p d₀)

def primeEvalDef_5 (p : ℕ) [Fact p.Prime] (c : Bool) (a : 𝒞.θ) : mvpolyDef_285 𝒞 d₀ d' K :=
  eval₂Hom (Int.castRingHom _)
    (Sum.elim (Sum.elim (auxDef_1619 K c a) (auxDef_8705 K p c a)) fun _ => evalDef_24 K c)
    (mvpolyPrimeDef_3 p d₀)

def evalDef_11 (c : Bool) (a : 𝒞.θ) : mvpolyDef_285 𝒞 d₀ d' K :=
  ((polySumDef_11 c a).map (ringHomEvalDef K c)).eval (evalDef_24 K c)

def polyPrimeEvalDef_16 (p : ℕ) [Fact p.Prime] (c : Bool) (a : 𝒞.θ) : mvpolyDef_285 𝒞 d₀ d' K :=
  (((Polynomial.derivative (polySumDef_11 c a)).map (ringHomEvalDef K c)).eval (evalDef_24 K c)) ^ p *
      -primeEvalDef_6 K p c + polyEvalDef_21 K c ^ p * primeEvalDef_5 K p c a

def evalDef_6 (c : Bool) (j : 𝒞.η) : mvpolyDef_285 𝒞 d₀ d' K :=
  ((polySumDef_26 fun k => X (auxDef_10725 c j k)).map (ringHomEvalDef K c)).eval (auxDef_12636 K)

def evalDef_31 (c : Bool) (f : 𝒞.Φ) : mvpolyDef_285 𝒞 d₀ d' K :=
  ((polyDef_56 c f).map (ringHomEvalDef K c)).eval (auxDef_12636 K)

def sumDef_105 {ι : Type} {dep : ι → ℕ} (m : aux_sym_384 dep →₀ ℕ) : ℕ :=
  m.sum fun v k => v.1.2 * k

def mvpolyCoeffFinsuppDef_13 {ι : Type} {dep : ι → ℕ} (g : ℕ) (P : AuxStruct4 K dep) :
    MvPolynomial (aux_sym_384 dep ⊕ Unit) K :=
  ∑ m ∈ P.support,
    monomial (m.mapDomain Sum.inl + Finsupp.single (Sum.inr ()) (g - sumDef_105 m))
      (P.coeff m)

def primeDef_97 (p : ℕ) [Fact p.Prime] (c : Bool) :
    aux_sym_384 𝒞.depth ⊕ Unit → mvpolyDef_285 𝒞 d₀ d' K :=
  Sum.elim (fun v => Sum.elim (fun a => if v.1.2 = 0 then evalDef_11 K c a else polyPrimeEvalDef_16 K p c a)
    (fun j => evalDef_6 K c j) v.1.1) fun _ => polyEvalDef_21 K c ^ p

def auxDef_4955 (p : ℕ) [Fact p.Prime] (g a b : ℕ) (a₀ : 𝒞.θ) (c : Bool)
    (P : 𝒞.Φ → AuxStruct4 K 𝒞.depth) : mvpolyDef_285 𝒞 d₀ d' K :=
  (∑ f, evalDef_31 K c f ^ p * aeval (primeDef_97 K p c) (mvpolyCoeffFinsuppDef_13 K g (P f))) ^ a *
    evalDef_11 K c a₀ ^ (p - a * b)

end Universal

section h_step_9171

variable (K : Type) [CommRing K]

def auxDef_3468 (c : Bool) : Set (aux_sym_384 (aux_sym_7386 𝒞 d₀ d') ⊕ Bool) :=
  {w | ∀ v, w = Sum.inl v → aux_sym_107 c v.1.1}

private theorem aux_lem_14429 {c : Bool} {t : AuxNs1303 𝒞 d₀ d'}
    (h : aux_sym_8554 c t) : aux_sym_107 c t := by
  rcases t with ⟨c', _ | _⟩ | _ <;> simp_all [aux_sym_8554, aux_sym_107]

private theorem aux_lem_31790 (c : Bool) : aux_sym_107 c (den c : AuxNs1303 𝒞 d₀ d') := by
  simp [aux_sym_107, den]

private theorem aux_mem_lem_1112 {c : Bool} {w : aux_sym_384 (aux_sym_7386 𝒞 d₀ d') ⊕ Bool}
    (hw : w ∈ auxDef_3468 c) :
    (X w : mvpolyDef_285 𝒞 d₀ d' K) ∈ supported K (auxDef_3468 c) := by
  rw [supported_eq_adjoin_X]
  exact Algebra.subset_adjoin ⟨w, hw, rfl⟩

private theorem aux_mem_lem_2542 {c : Bool} {t : AuxNs1303 𝒞 d₀ d'} (ht : aux_sym_107 c t) (l : ℕ)
    (hl : l < 2) :
    auxDef_2550 K t l hl ∈ supported K (auxDef_3468 c) := by
  refine aux_mem_lem_1112 K ?_
  intro v aux_sym_6589
  cases aux_sym_6589
  exact ht

private theorem aux_lem_29962 (c : Bool) (u : Bool) :
    (X (Sum.inr u) : mvpolyDef_285 𝒞 d₀ d' K) ∈ supported K (auxDef_3468 c) := by
  refine aux_mem_lem_1112 K ?_
  intro v aux_sym_6589
  cases aux_sym_6589

private theorem aux_mem_lem_1945 {c : Bool} {t : AuxNs1303 𝒞 d₀ d'} (ht : aux_sym_107 c t) :
    auxDef_12710 K t ∈ supported K (auxDef_3468 c) :=
  Subalgebra.mul_mem _ (aux_mem_lem_2542 K ht _ _) (aux_lem_29962 K c true)

private theorem aux_mem_lem_1813 (p : ℕ) {c : Bool} {t : AuxNs1303 𝒞 d₀ d'} (ht : aux_sym_107 c t) :
    auxDef_14072 K p c t ∈ supported K (auxDef_3468 c) := by
  unfold auxDef_14072
  refine Subalgebra.sub_mem _ (Subalgebra.mul_mem _ (aux_mem_lem_2542 K ht _ _)
    (Subalgebra.pow_mem _ (aux_lem_29962 K c true) _)) (Subalgebra.mul_mem _
      (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (aux_mem_lem_2542 K ht _ _) _)
        (aux_mem_lem_2542 K (aux_lem_31790 c) _ _)) (Subalgebra.pow_mem _ (aux_lem_29962 K c true) _))

private theorem eval_mem_of_mvpoly_lem {σ : Type} {c : Bool} (F : MvPolynomial σ ℤ)
    (v : σ → mvpolyDef_285 𝒞 d₀ d' K)
    (aux_sym_6589 : ∀ i, v i ∈ supported K (auxDef_3468 c)) :
    eval₂Hom (Int.castRingHom _) v F ∈ supported K (auxDef_3468 c) := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    rw [coe_eval₂Hom, eval₂_C]
    exact Subalgebra.intCast_mem _ a
  | add f g hf hg => rw [map_add]; exact Subalgebra.add_mem _ hf hg
  | mul_X f i hf => rw [map_mul, coe_eval₂Hom, eval₂_X]; exact Subalgebra.mul_mem _ hf (aux_sym_6589 i)

private theorem aeval_mem_lem_28 {σ : Type} {c : Bool} (F : MvPolynomial σ K)
    (v : σ → mvpolyDef_285 𝒞 d₀ d' K) (aux_sym_6589 : ∀ i, v i ∈ supported K (auxDef_3468 c)) :
    aeval v F ∈ supported K (auxDef_3468 c) := by
  have h : aeval v F ∈ (aeval v).range := ⟨F, rfl⟩
  rw [aeval_range] at h
  exact Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact aux_sym_6589 i) h

private theorem aux_mem_lem_1711 (c : Bool) (q : mvpolyDef_152 𝒞 d₀ d') :
    ringHomEvalDef K c q ∈ supported K (auxDef_3468 c) := by
  unfold ringHomEvalDef
  refine eval_mem_of_mvpoly_lem K q _ fun t => ?_
  split_ifs with h
  · exact aux_mem_lem_1945 K (aux_lem_14429 h)
  · exact Subalgebra.zero_mem _

private theorem eval_mem_of_poly_coeff_lem {c : Bool} (q : Polynomial (mvpolyDef_285 𝒞 d₀ d' K))
    (hq : ∀ n, q.coeff n ∈ supported K (auxDef_3468 c)) {z : mvpolyDef_285 𝒞 d₀ d' K}
    (hz : z ∈ supported K (auxDef_3468 c)) : q.eval z ∈ supported K (auxDef_3468 c) := by
  rw [Polynomial.eval_eq_sum_range]
  exact Subalgebra.sum_mem _ fun n _ => Subalgebra.mul_mem _ (hq n) (Subalgebra.pow_mem _ hz _)

private theorem eval_mem_of_poly_lem_2 (c : Bool) (q : Polynomial (mvpolyDef_152 𝒞 d₀ d'))
    {z : mvpolyDef_285 𝒞 d₀ d' K} (hz : z ∈ supported K (auxDef_3468 c)) :
    (q.map (ringHomEvalDef K c)).eval z ∈ supported K (auxDef_3468 c) :=
  eval_mem_of_poly_coeff_lem K _ (fun n => by rw [Polynomial.coeff_map]; exact aux_mem_lem_1711 K c _) hz

private theorem aux_mem_lem_2165 (c : Bool) : evalDef_24 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') K c ∈
    supported K (auxDef_3468 c) :=
  eval_mem_of_poly_lem_2 K c _ (aux_lem_29962 K c false)

private theorem aux_mem_lem_951 (c : Bool) :
    polyEvalDef_21 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') K c ∈ supported K (auxDef_3468 c) :=
  eval_mem_of_poly_lem_2 K c _ (aux_mem_lem_2165 K c)

private theorem mem_of_prime_lem_10 (p : ℕ) [Fact p.Prime] (c : Bool) :
    primeEvalDef_6 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') K p c ∈ supported K (auxDef_3468 c) := by
  refine eval_mem_of_mvpoly_lem K _ _ fun i => ?_
  rcases i with (k | k) | _
  · simp only [Sum.elim_inl, auxDef_2830]
    split_ifs
    · exact aux_mem_lem_1945 K (by simp [aux_sym_107, auxDef_10853])
    · exact Subalgebra.one_mem _
  · simp only [Sum.elim_inl, Sum.elim_inr, auxDef_10642]
    split_ifs
    · exact aux_mem_lem_1813 K p (by simp [aux_sym_107, auxDef_10853])
    · exact Subalgebra.zero_mem _
  · exact aux_mem_lem_2165 K c

private theorem mem_of_prime_lem_66 (p : ℕ) [Fact p.Prime] (c : Bool) (a : 𝒞.θ) :
    primeEvalDef_5 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') K p c a ∈ supported K (auxDef_3468 c) := by
  refine eval_mem_of_mvpoly_lem K _ _ fun i => ?_
  rcases i with (k | k) | _
  · simp only [Sum.elim_inl, auxDef_1619]
    split_ifs
    · exact aux_mem_lem_1945 K (by simp [aux_sym_107, auxDef_8474])
    · exact Subalgebra.zero_mem _
  · simp only [Sum.elim_inl, Sum.elim_inr, auxDef_8705]
    split_ifs
    · exact aux_mem_lem_1813 K p (by simp [aux_sym_107, auxDef_8474])
    · exact Subalgebra.zero_mem _
  · exact aux_mem_lem_2165 K c

private theorem mem_of_prime_lem_11 (p : ℕ) [Fact p.Prime] (c : Bool) (w : aux_sym_384 𝒞.depth ⊕ Unit) :
    primeDef_97 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') K p c w ∈ supported K (auxDef_3468 c) := by
  rcases w with ⟨⟨a | j, l⟩, hl⟩ | _
  · show (if l = 0 then evalDef_11 K c a else polyPrimeEvalDef_16 K p c a) ∈ _
    split_ifs
    · exact eval_mem_of_poly_lem_2 K c _ (aux_mem_lem_2165 K c)
    · exact Subalgebra.add_mem _ (Subalgebra.mul_mem _
        (Subalgebra.pow_mem _ (eval_mem_of_poly_lem_2 K c _ (aux_mem_lem_2165 K c)) _)
        (Subalgebra.neg_mem _ (mem_of_prime_lem_10 K p c)))
        (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (aux_mem_lem_951 K c) _) (mem_of_prime_lem_66 K p c a))
  · exact eval_mem_of_poly_lem_2 K c _ (aux_lem_29962 K c false)
  · exact Subalgebra.pow_mem _ (aux_mem_lem_951 K c) _

private theorem mem_of_prime_lem_47 {p : ℕ} [Fact p.Prime] (g a b : ℕ) (a₀ : 𝒞.θ) (c : Bool)
    (P : 𝒞.Φ → AuxStruct4 K 𝒞.depth) :
    auxDef_4955 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') K p g a b a₀ c P ∈
      supported K (auxDef_3468 c) := by
  unfold auxDef_4955
  refine Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (Subalgebra.sum_mem _ fun f _ => ?_) _)
    (Subalgebra.pow_mem _ (eval_mem_of_poly_lem_2 K c _ (aux_mem_lem_2165 K c)) _)
  exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (eval_mem_of_poly_lem_2 K c _ (aux_lem_29962 K c false)) _)
    (aeval_mem_lem_28 K _ _ (mem_of_prime_lem_11 K p c))

end h_step_9171

section h_step_4113

variable (K : Type) [CommRing K]

def auxDef_13662 (c : Bool) : aux_sym_384 (aux_sym_7386 𝒞 d₀ d') := ⟨(den c, 0), by simp [aux_sym_7386]⟩

def polyAlgHomAevalDef_14 :
    mvpolyDef_285 𝒞 d₀ d' K →ₐ[K] Polynomial (Polynomial (AuxStruct4 K (aux_sym_7386 𝒞 d₀ d'))) :=
  aeval (Sum.elim (fun v => Polynomial.C (Polynomial.C (X v)))
    fun u => if u then Polynomial.X else Polynomial.C Polynomial.X)

private theorem poly_eq_lem_27 (m : (aux_sym_384 (aux_sym_7386 𝒞 d₀ d') ⊕ Bool) →₀ ℕ)
    (a : K) :
    polyAlgHomAevalDef_14 K (monomial m a) = Polynomial.monomial (m (Sum.inr true))
      (Polynomial.monomial (m (Sum.inr false))
        (monomial (m.comapDomain Sum.inl Sum.inl_injective.injOn) a)) := by
  conv_lhs => rw [← Finsupp.comapDomain_sumElim_comapDomain m]
  rw [polyAlgHomAevalDef_14, aeval_monomial, Finsupp.prod_sumElim,
    Finsupp.prod_fintype (Finsupp.comapDomain Sum.inr m Sum.inr_injective.injOn) _ (by simp),
    Fintype.prod_bool]
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, Finsupp.comapDomain_apply,
    Bool.false_eq_true, ite_true, ite_false, ← Polynomial.C_mul_X_pow_eq_monomial, monomial_eq,
    map_mul, map_finsuppProd, map_pow, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
  ring

private theorem poly_coeff_eq_lem_18 (E : mvpolyDef_285 𝒞 d₀ d' K) (k : ℕ) :
    (polyAlgHomAevalDef_14 K E).coeff k = ∑ m ∈ E.support, if m (Sum.inr true) = k then
      Polynomial.monomial (m (Sum.inr false))
        (monomial (m.comapDomain Sum.inl Sum.inl_injective.injOn) (E.coeff m)) else 0 := by
  conv_lhs => rw [E.as_sum]
  rw [map_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [poly_eq_lem_27, Polynomial.coeff_monomial]

end h_step_4113

theorem eq_of_prime_lem_88 {p : ℕ} [Fact p.Prime] {g a b : ℕ} {a₀ : 𝒞.θ} {c : Bool}
    {P : 𝒞.Φ → AuxStruct4 (aux_sym_1256.aux_sym_7932 p) 𝒞.depth} :
    ∀ w ∈ (auxDef_4955 (𝒞 := 𝒞) (d₀ := d₀) (d' := d')
      (aux_sym_1256.aux_sym_7932 p) p g a b a₀ c P).vars,
      ∀ v, w = Sum.inl v → aux_sym_107 c v.1.1 := by
  intro w hw v aux_sym_6589
  exact (mem_supported.mp (mem_of_prime_lem_47 _ g a b a₀ c P)) hw v aux_sym_6589

theorem poly_prime_ne_zero_lem_2 {K : Type} [Field K] (c : Bool) (D : ℕ) (E : mvpolyDef_285 𝒞 d₀ d' K)
    (hE : ∀ u : Bool, degreeOf (Sum.inr u) E ≤ D)
    (aux_sym_6589 : ∀ w ∈ E.vars, ∀ v, w = Sum.inl v → aux_sym_107 c v.1.1) :
    ∃ H : Polynomial (AuxStruct4 K (aux_sym_7386 𝒞 d₀ d')), H.natDegree ≤ D ∧
      (∀ k, ∀ v ∈ (H.coeff k).vars, aux_sym_107 c v.1.1) ∧
      ∀ {p : ℕ} [Fact p.Prime] {S : Type} [Field S] [Algebra K S]
        (x : aux_sym_3628 p (AuxNs1303 𝒞 d₀ d') S) (r : S), (x (den c)).coeff 0 ≠ 0 →
        (H.map (ev K (aux_sym_7386 𝒞 d₀ d') x).toRingHom).eval r =
          (x (den c)).coeff 0 ^ D * algHomPrimeCoeffDef K c x r E := by
  classical
  set n : AuxStruct4 K (aux_sym_7386 𝒞 d₀ d') := X (auxDef_13662 c) with hn
  set Q := polyAlgHomAevalDef_14 K E with hQ
  have h_step_45452 : ∀ k, D < k → Q.coeff k = 0 := by
    intro k hk
    rw [hQ, poly_coeff_eq_lem_18]
    refine Finset.sum_eq_zero fun m hm => ?_
    have h1 := monomial_le_degreeOf (Sum.inr true) hm
    have h2 := hE true
    rw [ite_eq_right (by omega)]
  have h_step_21559 : ∀ k, (Q.coeff k).natDegree ≤ D := by
    intro k
    rw [hQ, poly_coeff_eq_lem_18]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
    split_ifs
    · have h1 := monomial_le_degreeOf (Sum.inr false) hm
      have h2 := hE false
      exact (Polynomial.natDegree_monomial_le _).trans (by omega)
    · simp
  have h_step_43578 : ∀ k j, ∀ v ∈ ((Q.coeff k).coeff j).vars, aux_sym_107 c v.1.1 := by
    intro k j v h_step_41411
    rw [hQ, poly_coeff_eq_lem_18, Polynomial.finsetSum_coeff] at h_step_41411
    obtain ⟨m, hm, h_step_41411⟩ := Finset.mem_biUnion.mp (vars_sum_subset _ _ h_step_41411)
    split_ifs at h_step_41411 with h1
    · rw [Polynomial.coeff_monomial] at h_step_41411
      split_ifs at h_step_41411 with h2
      · obtain ⟨d, hd, h_step_35170⟩ := (mem_vars_iff_mem_support v).mp h_step_41411
        have hds := support_monomial_subset hd
        rw [Finset.mem_singleton] at hds
        subst hds
        rw [Finsupp.mem_support_iff, Finsupp.comapDomain_apply] at h_step_35170
        have hw : Sum.inl v ∈ E.vars :=
          (mem_vars_iff_mem_support _).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr h_step_35170⟩
        exact aux_sym_6589 (Sum.inl v) hw v rfl
      · simp at h_step_41411
    · simp at h_step_41411
  refine ⟨∑ k ∈ Finset.range (D + 1), Q.coeff k * Polynomial.C (n ^ (D - k)), ?_, ?_, ?_⟩
  · exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ =>
      (Polynomial.natDegree_mul_C_le _ _).trans (h_step_21559 k)
  · intro j v aux_sym_6589
    rw [Polynomial.finsetSum_coeff] at aux_sym_6589
    obtain ⟨k, _, aux_sym_6589⟩ := Finset.mem_biUnion.mp (vars_sum_subset _ _ aux_sym_6589)
    rw [Polynomial.coeff_mul_C] at aux_sym_6589
    rcases Finset.mem_union.mp (vars_mul _ _ aux_sym_6589) with aux_sym_6589 | aux_sym_6589
    · exact h_step_43578 k j v aux_sym_6589
    · have aux_sym_3543 := vars_pow _ _ aux_sym_6589
      rw [hn, vars_X, Finset.mem_singleton] at aux_sym_3543
      subst aux_sym_3543
      exact aux_lem_31790 c
  · intro p _ S _ _ x r aux_sym_1930
    set φ := (ev K (aux_sym_7386 𝒞 d₀ d') x).toRingHom with hφ
    have hsplit : (algHomPrimeCoeffDef K c x r).toRingHom =
        (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom φ r) ((x (den c)).coeff 0)⁻¹).comp
          (polyAlgHomAevalDef_14 K).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp [polyAlgHomAevalDef_14, algHomPrimeCoeffDef, hφ, ev, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
      · rintro (v | u)
        · simp [polyAlgHomAevalDef_14, algHomPrimeCoeffDef, hφ, ev]
        · cases u <;> simp [polyAlgHomAevalDef_14, algHomPrimeCoeffDef, hφ, ev]
    have h_step_42058 : algHomPrimeCoeffDef K c x r E = Polynomial.eval₂ (Polynomial.eval₂RingHom φ r)
        ((x (den c)).coeff 0)⁻¹ Q := by
      have := congrArg (fun h => h E) hsplit
      simpa using this
    have h_step_25609 : Q.natDegree < D + 1 :=
      Nat.lt_succ_of_le (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr h_step_45452)
    rw [h_step_42058, Polynomial.eval₂_eq_sum_range' _ h_step_25609, Polynomial.map_sum,
      Polynomial.eval_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have h_step_19852 : k ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h_step_27410 : φ n = (x (den c)).coeff 0 := by
      simp only [hφ, hn, ev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
      rfl
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_map, map_pow, h_step_27410, pow_sub₀ _ aux_sym_1930 h_step_19852, Polynomial.coe_eval₂RingHom,
      inv_pow]
    ring

end aux_sym_5167.aux_sym_6953
