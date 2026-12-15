module
public import Proofs.WittSubspace.AbelianHeightsSystemWittSubspace858
public import Proofs.WittSubspace.AbelianHeightsSum176

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 SharpForm

variable {𝒞 : Cone} {d₀ d' : ℕ}

section Universal

variable (𝒞 d₀ d') (K : Type) [CommRing K]

abbrev MvpolyPolyStruct352 : Type := MvPolynomial (ConvexMeasureNs106 (primeDef_182 𝒞 d₀ d') ⊕ Bool) K

variable {𝒞 d₀ d'}

def polynomialRingsDef_234 (t : SharpForm 𝒞 d₀ d') (l : ℕ) (hl : l < 2) : MvpolyPolyStruct352 𝒞 d₀ d' K :=
  X (Sum.inl ⟨(t, l), hl⟩)

def mvpolyPolyDef_1296 : MvpolyPolyStruct352 𝒞 d₀ d' K := X (Sum.inr false)

def polynomialRingsDef_870 : MvpolyPolyStruct352 𝒞 d₀ d' K := X (Sum.inr true)

def polynomialRingsDef_1132 (t : SharpForm 𝒞 d₀ d') : MvpolyPolyStruct352 𝒞 d₀ d' K :=
  polynomialRingsDef_234 K t 0 (by norm_num) * polynomialRingsDef_870 K

def polynomialRingsDef_1230 (p : ℕ) (c : Bool) (t : SharpForm 𝒞 d₀ d') : MvpolyPolyStruct352 𝒞 d₀ d' K :=
  polynomialRingsDef_234 K t 1 (by norm_num) * polynomialRingsDef_870 K ^ p -
    polynomialRingsDef_234 K t 0 (by norm_num) ^ p * polynomialRingsDef_234 K (den c) 1 (by norm_num) * polynomialRingsDef_870 K ^ (2 * p)

def primeDef_8 (c : Bool) : mvpolyPolyDef_678 𝒞 d₀ d' →+* MvpolyPolyStruct352 𝒞 d₀ d' K :=
  eval₂Hom (Int.castRingHom _) fun t => if absDef_458 c t then polynomialRingsDef_1132 K t else 0

def primeDef_208 {p : ℕ} [Fact p.Prime] {S : Type} [Field S] [Algebra K S] (c : Bool)
    (x : ArtinGaloisNs1088 p (SharpForm 𝒞 d₀ d') S) (r : S) : MvpolyPolyStruct352 𝒞 d₀ d' K →ₐ[K] S :=
  aeval (Sum.elim (fun v => (x v.1.1).coeff v.1.2)
    fun u => if u then ((x (den c)).coeff 0)⁻¹ else r)

def polynomialRingsDef_910 (c : Bool) : MvpolyPolyStruct352 𝒞 d₀ d' K :=
  ((polyDef_12 c).map (primeDef_8 K c)).eval (mvpolyPolyDef_1296 K)

def polyDerivDef_2 (c : Bool) : MvpolyPolyStruct352 𝒞 d₀ d' K :=
  ((Polynomial.derivative (polySumDef_8 c)).map (primeDef_8 K c)).eval (polynomialRingsDef_910 K c)

def mvpolyPolyPrimeDef_10 (c : Bool) (a : 𝒞.θ) : Polynomial (mvpolyPolyDef_678 𝒞 d₀ d') :=
  ∑ k : Fin d₀, Polynomial.C (X (wittSubspaceDef_644 c a k)) * Polynomial.X ^ (k : ℕ)

def mvpolyPolyPrimeDef_6 (p : ℕ) [Fact p.Prime] (d : ℕ) :
    MvPolynomial ((Fin (d + 1) ⊕ Fin (d + 1)) ⊕ Unit) ℤ :=
  Classical.choose (witt_subspace_eq_lem_1488 d p)

def IsPolynomialRingsLtPred36 (c : Bool) (k : Fin (d₀ + 1)) : MvpolyPolyStruct352 𝒞 d₀ d' K :=
  if h : (k : ℕ) < d₀ then polynomialRingsDef_1132 K (coeffFinrankDef c ⟨k, h⟩) else 1

def IsPolynomialRingsLtPred124 (p : ℕ) (c : Bool) (k : Fin (d₀ + 1)) : MvpolyPolyStruct352 𝒞 d₀ d' K :=
  if h : (k : ℕ) < d₀ then polynomialRingsDef_1230 K p c (coeffFinrankDef c ⟨k, h⟩) else 0

def IsPolynomialRingsLtPred20 (c : Bool) (a : 𝒞.θ) (k : Fin (d₀ + 1)) : MvpolyPolyStruct352 𝒞 d₀ d' K :=
  if h : (k : ℕ) < d₀ then polynomialRingsDef_1132 K (wittSubspaceDef_644 c a ⟨k, h⟩) else 0

def IsPrimeLtPred6 (p : ℕ) (c : Bool) (a : 𝒞.θ) (k : Fin (d₀ + 1)) : MvpolyPolyStruct352 𝒞 d₀ d' K :=
  if h : (k : ℕ) < d₀ then polynomialRingsDef_1230 K p c (wittSubspaceDef_644 c a ⟨k, h⟩) else 0

def primePrimeDef_40 (p : ℕ) [Fact p.Prime] (c : Bool) : MvpolyPolyStruct352 𝒞 d₀ d' K :=
  eval₂Hom (Int.castRingHom _)
    (Sum.elim (Sum.elim (IsPolynomialRingsLtPred36 K c) (IsPolynomialRingsLtPred124 K p c)) fun _ => polynomialRingsDef_910 K c) (mvpolyPolyPrimeDef_6 p d₀)

def primeDef_162 (p : ℕ) [Fact p.Prime] (c : Bool) (a : 𝒞.θ) : MvpolyPolyStruct352 𝒞 d₀ d' K :=
  eval₂Hom (Int.castRingHom _)
    (Sum.elim (Sum.elim (IsPolynomialRingsLtPred20 K c a) (IsPrimeLtPred6 K p c a)) fun _ => polynomialRingsDef_910 K c)
    (mvpolyPolyPrimeDef_6 p d₀)

def primeDef_98 (c : Bool) (a : 𝒞.θ) : MvpolyPolyStruct352 𝒞 d₀ d' K :=
  ((mvpolyPolyPrimeDef_10 c a).map (primeDef_8 K c)).eval (polynomialRingsDef_910 K c)

def polyDerivPrimeDef (p : ℕ) [Fact p.Prime] (c : Bool) (a : 𝒞.θ) : MvpolyPolyStruct352 𝒞 d₀ d' K :=
  (((Polynomial.derivative (mvpolyPolyPrimeDef_10 c a)).map (primeDef_8 K c)).eval (polynomialRingsDef_910 K c)) ^ p *
      -primePrimeDef_40 K p c + polyDerivDef_2 K c ^ p * primeDef_162 K p c a

def polynomialRingsDef_240 (c : Bool) (j : 𝒞.η) : MvpolyPolyStruct352 𝒞 d₀ d' K :=
  ((polySumDef_16 fun k => X (wittSubspaceDef_802 c j k)).map (primeDef_8 K c)).eval (mvpolyPolyDef_1296 K)

def polynomialRingsDef_1088 (c : Bool) (f : 𝒞.Φ) : MvpolyPolyStruct352 𝒞 d₀ d' K :=
  ((polyDef_36 c f).map (primeDef_8 K c)).eval (mvpolyPolyDef_1296 K)

def mvpolyPolyDef_612 {ι : Type} {dep : ι → ℕ} (m : ConvexMeasureNs106 dep →₀ ℕ) : ℕ :=
  m.sum fun v k => v.1.2 * k

def mvpolyPolyDef_1222 {ι : Type} {dep : ι → ℕ} (g : ℕ) (P : CoreArithmeticNs16 K dep) :
    MvPolynomial (ConvexMeasureNs106 dep ⊕ Unit) K :=
  ∑ m ∈ P.support,
    monomial (m.mapDomain Sum.inl + Finsupp.single (Sum.inr ()) (g - mvpolyPolyDef_612 m))
      (P.coeff m)

def primeDef_148 (p : ℕ) [Fact p.Prime] (c : Bool) :
    ConvexMeasureNs106 𝒞.depth ⊕ Unit → MvpolyPolyStruct352 𝒞 d₀ d' K :=
  Sum.elim (fun v => Sum.elim (fun a => if v.1.2 = 0 then primeDef_98 K c a else polyDerivPrimeDef K p c a)
    (fun j => polynomialRingsDef_240 K c j) v.1.1) fun _ => polyDerivDef_2 K c ^ p

def mvpolyPolyProdDef_22 (p : ℕ) [Fact p.Prime] (g a b : ℕ) (a₀ : 𝒞.θ) (c : Bool)
    (P : 𝒞.Φ → CoreArithmeticNs16 K 𝒞.depth) : MvpolyPolyStruct352 𝒞 d₀ d' K :=
  (∑ f, polynomialRingsDef_1088 K c f ^ p * aeval (primeDef_148 K p c) (mvpolyPolyDef_1222 K g (P f))) ^ a *
    primeDef_98 K c a₀ ^ (p - a * b)

end Universal

section h_step_hyp_10426

variable (K : Type) [CommRing K]

def IsAbsEqPred16 (c : Bool) : Set (ConvexMeasureNs106 (primeDef_182 𝒞 d₀ d') ⊕ Bool) :=
  {w | ∀ v, w = Sum.inl v → absDef_4 c v.1.1}

private theorem polynomial_rings_prop_lem_914 {c : Bool} {t : SharpForm 𝒞 d₀ d'}
    (h : absDef_458 c t) : absDef_4 c t := by
  rcases t with ⟨c', _ | _⟩ | _ <;> simp_all [absDef_458, absDef_4]

private theorem supp_mem_lem_92 (c : Bool) : absDef_4 c (den c : SharpForm 𝒞 d₀ d') := by
  simp [absDef_4, den]

private theorem supp_mem_lem_38 {c : Bool} {w : ConvexMeasureNs106 (primeDef_182 𝒞 d₀ d') ⊕ Bool}
    (hw : w ∈ IsAbsEqPred16 c) :
    (X w : MvpolyPolyStruct352 𝒞 d₀ d' K) ∈ supported K (IsAbsEqPred16 c) := by
  rw [supported_eq_adjoin_X]
  exact Algebra.subset_adjoin ⟨w, hw, rfl⟩

private theorem supp_mem_lem_86 {c : Bool} {t : SharpForm 𝒞 d₀ d'} (ht : absDef_4 c t) (l : ℕ)
    (hl : l < 2) :
    polynomialRingsDef_234 K t l hl ∈ supported K (IsAbsEqPred16 c) := by
  refine supp_mem_lem_38 K ?_
  intro v core_arithmetic_eq_lem_15176
  cases core_arithmetic_eq_lem_15176
  exact ht

private theorem abelian_heights_iff_lem_178 (c : Bool) (u : Bool) :
    (X (Sum.inr u) : MvpolyPolyStruct352 𝒞 d₀ d' K) ∈ supported K (IsAbsEqPred16 c) := by
  refine supp_mem_lem_38 K ?_
  intro v core_arithmetic_eq_lem_15176
  cases core_arithmetic_eq_lem_15176

private theorem supp_mem_lem_72 {c : Bool} {t : SharpForm 𝒞 d₀ d'} (ht : absDef_4 c t) :
    polynomialRingsDef_1132 K t ∈ supported K (IsAbsEqPred16 c) :=
  Subalgebra.mul_mem _ (supp_mem_lem_86 K ht _ _) (abelian_heights_iff_lem_178 K c true)

private theorem supp_mem_lem_66 (p : ℕ) {c : Bool} {t : SharpForm 𝒞 d₀ d'} (ht : absDef_4 c t) :
    polynomialRingsDef_1230 K p c t ∈ supported K (IsAbsEqPred16 c) := by
  unfold polynomialRingsDef_1230
  refine Subalgebra.sub_mem _ (Subalgebra.mul_mem _ (supp_mem_lem_86 K ht _ _)
    (Subalgebra.pow_mem _ (abelian_heights_iff_lem_178 K c true) _)) (Subalgebra.mul_mem _
      (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (supp_mem_lem_86 K ht _ _) _)
        (supp_mem_lem_86 K (supp_mem_lem_92 c) _ _)) (Subalgebra.pow_mem _ (abelian_heights_iff_lem_178 K c true) _))

private theorem supp_mem_of_mvpoly_poly_lem {σ : Type} {c : Bool} (F : MvPolynomial σ ℤ)
    (v : σ → MvpolyPolyStruct352 𝒞 d₀ d' K)
    (core_arithmetic_eq_lem_15176 : ∀ i, v i ∈ supported K (IsAbsEqPred16 c)) :
    eval₂Hom (Int.castRingHom _) v F ∈ supported K (IsAbsEqPred16 c) := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    rw [coe_eval₂Hom, eval₂_C]
    exact Subalgebra.intCast_mem _ a
  | add f g hf hg => rw [map_add]; exact Subalgebra.add_mem _ hf hg
  | mul_X f i hf => rw [map_mul, coe_eval₂Hom, eval₂_X]; exact Subalgebra.mul_mem _ hf (core_arithmetic_eq_lem_15176 i)

private theorem mvpoly_poly_supp_mem_lem_118 {σ : Type} {c : Bool} (F : MvPolynomial σ K)
    (v : σ → MvpolyPolyStruct352 𝒞 d₀ d' K) (core_arithmetic_eq_lem_15176 : ∀ i, v i ∈ supported K (IsAbsEqPred16 c)) :
    aeval v F ∈ supported K (IsAbsEqPred16 c) := by
  have h : aeval v F ∈ (aeval v).range := ⟨F, rfl⟩
  rw [aeval_range] at h
  exact Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact core_arithmetic_eq_lem_15176 i) h

private theorem supp_mem_lem_58 (c : Bool) (q : mvpolyPolyDef_678 𝒞 d₀ d') :
    primeDef_8 K c q ∈ supported K (IsAbsEqPred16 c) := by
  unfold primeDef_8
  refine supp_mem_of_mvpoly_poly_lem K q _ fun t => ?_
  split_ifs with h
  · exact supp_mem_lem_72 K (polynomial_rings_prop_lem_914 h)
  · exact Subalgebra.zero_mem _

private theorem supp_mem_of_poly_lem {c : Bool} (q : Polynomial (MvpolyPolyStruct352 𝒞 d₀ d' K))
    (hq : ∀ n, q.coeff n ∈ supported K (IsAbsEqPred16 c)) {z : MvpolyPolyStruct352 𝒞 d₀ d' K}
    (hz : z ∈ supported K (IsAbsEqPred16 c)) : q.eval z ∈ supported K (IsAbsEqPred16 c) := by
  rw [Polynomial.eval_eq_sum_range]
  exact Subalgebra.sum_mem _ fun n _ => Subalgebra.mul_mem _ (hq n) (Subalgebra.pow_mem _ hz _)

private theorem supp_mem_of_poly_lem_4 (c : Bool) (q : Polynomial (mvpolyPolyDef_678 𝒞 d₀ d'))
    {z : MvpolyPolyStruct352 𝒞 d₀ d' K} (hz : z ∈ supported K (IsAbsEqPred16 c)) :
    (q.map (primeDef_8 K c)).eval z ∈ supported K (IsAbsEqPred16 c) :=
  supp_mem_of_poly_lem K _ (fun n => by rw [Polynomial.coeff_map]; exact supp_mem_lem_58 K c _) hz

private theorem supp_mem_lem_80 (c : Bool) : polynomialRingsDef_910 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') K c ∈
    supported K (IsAbsEqPred16 c) :=
  supp_mem_of_poly_lem_4 K c _ (abelian_heights_iff_lem_178 K c false)

private theorem polynomial_rings_prop_lem_712 (c : Bool) :
    polyDerivDef_2 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') K c ∈ supported K (IsAbsEqPred16 c) :=
  supp_mem_of_poly_lem_4 K c _ (supp_mem_lem_80 K c)

private theorem polynomial_rings_prop_of_prime_lem_10 (p : ℕ) [Fact p.Prime] (c : Bool) :
    primePrimeDef_40 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') K p c ∈ supported K (IsAbsEqPred16 c) := by
  refine supp_mem_of_mvpoly_poly_lem K _ _ fun i => ?_
  rcases i with (k | k) | _
  · simp only [Sum.elim_inl, IsPolynomialRingsLtPred36]
    split_ifs
    · exact supp_mem_lem_72 K (by simp [absDef_4, coeffFinrankDef])
    · exact Subalgebra.one_mem _
  · simp only [Sum.elim_inl, Sum.elim_inr, IsPolynomialRingsLtPred124]
    split_ifs
    · exact supp_mem_lem_66 K p (by simp [absDef_4, coeffFinrankDef])
    · exact Subalgebra.zero_mem _
  · exact supp_mem_lem_80 K c

private theorem polynomial_rings_prop_of_prime_lem_54 (p : ℕ) [Fact p.Prime] (c : Bool) (a : 𝒞.θ) :
    primeDef_162 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') K p c a ∈ supported K (IsAbsEqPred16 c) := by
  refine supp_mem_of_mvpoly_poly_lem K _ _ fun i => ?_
  rcases i with (k | k) | _
  · simp only [Sum.elim_inl, IsPolynomialRingsLtPred20]
    split_ifs
    · exact supp_mem_lem_72 K (by simp [absDef_4, wittSubspaceDef_644])
    · exact Subalgebra.zero_mem _
  · simp only [Sum.elim_inl, Sum.elim_inr, IsPrimeLtPred6]
    split_ifs
    · exact supp_mem_lem_66 K p (by simp [absDef_4, wittSubspaceDef_644])
    · exact Subalgebra.zero_mem _
  · exact supp_mem_lem_80 K c

private theorem polynomial_rings_prop_of_prime_lem_12 (p : ℕ) [Fact p.Prime] (c : Bool) (w : ConvexMeasureNs106 𝒞.depth ⊕ Unit) :
    primeDef_148 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') K p c w ∈ supported K (IsAbsEqPred16 c) := by
  rcases w with ⟨⟨a | j, l⟩, hl⟩ | _
  · show (if l = 0 then primeDef_98 K c a else polyDerivPrimeDef K p c a) ∈ _
    split_ifs
    · exact supp_mem_of_poly_lem_4 K c _ (supp_mem_lem_80 K c)
    · exact Subalgebra.add_mem _ (Subalgebra.mul_mem _
        (Subalgebra.pow_mem _ (supp_mem_of_poly_lem_4 K c _ (supp_mem_lem_80 K c)) _)
        (Subalgebra.neg_mem _ (polynomial_rings_prop_of_prime_lem_10 K p c)))
        (Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (polynomial_rings_prop_lem_712 K c) _) (polynomial_rings_prop_of_prime_lem_54 K p c a))
  · exact supp_mem_of_poly_lem_4 K c _ (abelian_heights_iff_lem_178 K c false)
  · exact Subalgebra.pow_mem _ (polynomial_rings_prop_lem_712 K c) _

private theorem polynomial_rings_prop_of_prime_lem_42 {p : ℕ} [Fact p.Prime] (g a b : ℕ) (a₀ : 𝒞.θ) (c : Bool)
    (P : 𝒞.Φ → CoreArithmeticNs16 K 𝒞.depth) :
    mvpolyPolyProdDef_22 (𝒞 := 𝒞) (d₀ := d₀) (d' := d') K p g a b a₀ c P ∈
      supported K (IsAbsEqPred16 c) := by
  unfold mvpolyPolyProdDef_22
  refine Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (Subalgebra.sum_mem _ fun f _ => ?_) _)
    (Subalgebra.pow_mem _ (supp_mem_of_poly_lem_4 K c _ (supp_mem_lem_80 K c)) _)
  exact Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (supp_mem_of_poly_lem_4 K c _ (abelian_heights_iff_lem_178 K c false)) _)
    (mvpoly_poly_supp_mem_lem_118 K _ _ (polynomial_rings_prop_of_prime_lem_12 K p c))

end h_step_hyp_10426

section h_step_hyp_4684

variable (K : Type) [CommRing K]

def polyDef_132 (c : Bool) : ConvexMeasureNs106 (primeDef_182 𝒞 d₀ d') := ⟨(den c, 0), by simp [primeDef_182]⟩

def polyDef_106 :
    MvpolyPolyStruct352 𝒞 d₀ d' K →ₐ[K] Polynomial (Polynomial (CoreArithmeticNs16 K (primeDef_182 𝒞 d₀ d'))) :=
  aeval (Sum.elim (fun v => Polynomial.C (Polynomial.C (X v)))
    fun u => if u then Polynomial.X else Polynomial.C Polynomial.X)

private theorem poly_eq_lem_36 (m : (ConvexMeasureNs106 (primeDef_182 𝒞 d₀ d') ⊕ Bool) →₀ ℕ)
    (a : K) :
    polyDef_106 K (monomial m a) = Polynomial.monomial (m (Sum.inr true))
      (Polynomial.monomial (m (Sum.inr false))
        (monomial (m.comapDomain Sum.inl Sum.inl_injective.injOn) a)) := by
  conv_lhs => rw [← Finsupp.comapDomain_sumElim_comapDomain m]
  rw [polyDef_106, aeval_monomial, Finsupp.prod_sumElim,
    Finsupp.prod_fintype (Finsupp.comapDomain Sum.inr m Sum.inr_injective.injOn) _ (by simp),
    Fintype.prod_bool]
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, Finsupp.comapDomain_apply,
    Bool.false_eq_true, ite_true, ite_false, ← Polynomial.C_mul_X_pow_eq_monomial, monomial_eq,
    map_mul, map_finsuppProd, map_pow, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
  ring

private theorem poly_supp_coeff_mem_lem_6 (E : MvpolyPolyStruct352 𝒞 d₀ d' K) (k : ℕ) :
    (polyDef_106 K E).coeff k = ∑ m ∈ E.support, if m (Sum.inr true) = k then
      Polynomial.monomial (m (Sum.inr false))
        (monomial (m.comapDomain Sum.inl Sum.inl_injective.injOn) (E.coeff m)) else 0 := by
  conv_lhs => rw [E.as_sum]
  rw [map_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [poly_eq_lem_36, Polynomial.coeff_monomial]

end h_step_hyp_4684

theorem polynomial_rings_mem_of_prime_lem_16 {p : ℕ} [Fact p.Prime] {g a b : ℕ} {a₀ : 𝒞.θ} {c : Bool}
    {P : 𝒞.Φ → CoreArithmeticNs16 (MatrixLinearNs370.AlgClosureLoc6 p) 𝒞.depth} :
    ∀ w ∈ (mvpolyPolyProdDef_22 (𝒞 := 𝒞) (d₀ := d₀) (d' := d')
      (MatrixLinearNs370.AlgClosureLoc6 p) p g a b a₀ c P).vars,
      ∀ v, w = Sum.inl v → absDef_4 c v.1.1 := by
  intro w hw v core_arithmetic_eq_lem_15176
  exact (mem_supported.mp (polynomial_rings_prop_of_prime_lem_42 _ g a b a₀ c P)) hw v core_arithmetic_eq_lem_15176

theorem poly_prime_ne_zero_of_deg_lem {K : Type} [Field K] (c : Bool) (D : ℕ) (E : MvpolyPolyStruct352 𝒞 d₀ d' K)
    (hE : ∀ u : Bool, degreeOf (Sum.inr u) E ≤ D)
    (core_arithmetic_eq_lem_15176 : ∀ w ∈ E.vars, ∀ v, w = Sum.inl v → absDef_4 c v.1.1) :
    ∃ H : Polynomial (CoreArithmeticNs16 K (primeDef_182 𝒞 d₀ d')), H.natDegree ≤ D ∧
      (∀ k, ∀ v ∈ (H.coeff k).vars, absDef_4 c v.1.1) ∧
      ∀ {p : ℕ} [Fact p.Prime] {S : Type} [Field S] [Algebra K S]
        (x : ArtinGaloisNs1088 p (SharpForm 𝒞 d₀ d') S) (r : S), (x (den c)).coeff 0 ≠ 0 →
        (H.map (ev K (primeDef_182 𝒞 d₀ d') x).toRingHom).eval r =
          (x (den c)).coeff 0 ^ D * primeDef_208 K c x r E := by
  classical
  set n : CoreArithmeticNs16 K (primeDef_182 𝒞 d₀ d') := X (polyDef_132 c) with hn
  set Q := polyDef_106 K E with hQ
  have h_coeff_lt_hyp_10 : ∀ k, D < k → Q.coeff k = 0 := by
    intro k hk
    rw [hQ, poly_supp_coeff_mem_lem_6]
    refine Finset.sum_eq_zero fun m hm => ?_
    have h1 := monomial_le_degreeOf (Sum.inr true) hm
    have h2 := hE true
    rw [ite_eq_right (by omega)]
  have h_step_hyp_24324 : ∀ k, (Q.coeff k).natDegree ≤ D := by
    intro k
    rw [hQ, poly_supp_coeff_mem_lem_6]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
    split_ifs
    · have h1 := monomial_le_degreeOf (Sum.inr false) hm
      have h2 := hE false
      exact (Polynomial.natDegree_monomial_le _).trans (by omega)
    · simp
  have h_mem_hyp_3348 : ∀ k j, ∀ v ∈ ((Q.coeff k).coeff j).vars, absDef_4 c v.1.1 := by
    intro k j v h_step_hyp_46874
    rw [hQ, poly_supp_coeff_mem_lem_6, Polynomial.finsetSum_coeff] at h_step_hyp_46874
    obtain ⟨m, hm, h_step_hyp_46874⟩ := Finset.mem_biUnion.mp (vars_sum_subset _ _ h_step_hyp_46874)
    split_ifs at h_step_hyp_46874 with h1
    · rw [Polynomial.coeff_monomial] at h_step_hyp_46874
      split_ifs at h_step_hyp_46874 with h2
      · obtain ⟨d, hd, h_eq_hyp_6104⟩ := (mem_vars_iff_mem_support v).mp h_step_hyp_46874
        have hds := support_monomial_subset hd
        rw [Finset.mem_singleton] at hds
        subst hds
        rw [Finsupp.mem_support_iff, Finsupp.comapDomain_apply] at h_eq_hyp_6104
        have hw : Sum.inl v ∈ E.vars :=
          (mem_vars_iff_mem_support _).mpr ⟨m, hm, Finsupp.mem_support_iff.mpr h_eq_hyp_6104⟩
        exact core_arithmetic_eq_lem_15176 (Sum.inl v) hw v rfl
      · simp at h_step_hyp_46874
    · simp at h_step_hyp_46874
  refine ⟨∑ k ∈ Finset.range (D + 1), Q.coeff k * Polynomial.C (n ^ (D - k)), ?_, ?_, ?_⟩
  · exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ =>
      (Polynomial.natDegree_mul_C_le _ _).trans (h_step_hyp_24324 k)
  · intro j v core_arithmetic_eq_lem_15176
    rw [Polynomial.finsetSum_coeff] at core_arithmetic_eq_lem_15176
    obtain ⟨k, _, core_arithmetic_eq_lem_15176⟩ := Finset.mem_biUnion.mp (vars_sum_subset _ _ core_arithmetic_eq_lem_15176)
    rw [Polynomial.coeff_mul_C] at core_arithmetic_eq_lem_15176
    rcases Finset.mem_union.mp (vars_mul _ _ core_arithmetic_eq_lem_15176) with core_arithmetic_eq_lem_15176 | core_arithmetic_eq_lem_15176
    · exact h_mem_hyp_3348 k j v core_arithmetic_eq_lem_15176
    · have matrix_linear_eq_lem_4296 := vars_pow _ _ core_arithmetic_eq_lem_15176
      rw [hn, vars_X, Finset.mem_singleton] at matrix_linear_eq_lem_4296
      subst matrix_linear_eq_lem_4296
      exact supp_mem_lem_92 c
  · intro p _ S _ _ x r core_arithmetic_le_lem_1142
    set φ := (ev K (primeDef_182 𝒞 d₀ d') x).toRingHom with hφ
    have hsplit : (primeDef_208 K c x r).toRingHom =
        (Polynomial.eval₂RingHom (Polynomial.eval₂RingHom φ r) ((x (den c)).coeff 0)⁻¹).comp
          (polyDef_106 K).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp [polyDef_106, primeDef_208, hφ, ev, Polynomial.algebraMap_apply, MvPolynomial.algebraMap_eq]
      · rintro (v | u)
        · simp [polyDef_106, primeDef_208, hφ, ev]
        · cases u <;> simp [polyDef_106, primeDef_208, hφ, ev]
    have h_exp_le_hyp_114 : primeDef_208 K c x r E = Polynomial.eval₂ (Polynomial.eval₂RingHom φ r)
        ((x (den c)).coeff 0)⁻¹ Q := by
      have := congrArg (fun h => h E) hsplit
      simpa using this
    have h_nat_deg_lt_hyp_18 : Q.natDegree < D + 1 :=
      Nat.lt_succ_of_le (Polynomial.natDegree_le_iff_coeff_eq_zero.mpr h_coeff_lt_hyp_10)
    rw [h_exp_le_hyp_114, Polynomial.eval₂_eq_sum_range' _ h_nat_deg_lt_hyp_18, Polynomial.map_sum,
      Polynomial.eval_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have h_le_hyp_5516 : k ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have h_step_hyp_31066 : φ n = (x (den c)).coeff 0 := by
      simp only [hφ, hn, ev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X]
      rfl
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_map, map_pow, h_step_hyp_31066, pow_sub₀ _ core_arithmetic_le_lem_1142 h_le_hyp_5516, Polynomial.coe_eval₂RingHom,
      inv_pow]
    ring

end Arithmetic2.AbelianHeights
