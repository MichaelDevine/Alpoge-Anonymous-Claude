import Mathlib
import Proofs.Derivation.DerivationMatrixDet49

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.AuxNs64
open MvPolynomial aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157

theorem complex_eq_of_prime_lem_18 (p N : ℕ) (hp : p.Prime) (hN : ¬ p ∣ N) (V : ValuationSubring ℂ)
    (hV : V.valuation (p : ℂ) < 1) : V.valuation (N : ℂ) = 1 := by
  have hcop : IsCoprime (p : ℤ) (N : ℤ) :=
    Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hN)
  obtain ⟨a, b, hab⟩ := hcop
  have hab' : (a : ℂ) * p + b * N = 1 := by exact_mod_cast hab
  have hint : ∀ z : ℤ, V.valuation (z : ℂ) ≤ 1 := fun z =>
    (V.valuation_le_one_iff _).2 (intCast_mem V z)
  refine le_antisymm ((V.valuation_le_one_iff _).2 (natCast_mem V N)) (not_lt.1 fun hlt => ?_)
  have h1 : V.valuation ((a : ℂ) * p) < 1 := by
    rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' (hint a)) hV
  have h2 : V.valuation ((b : ℂ) * N) < 1 := by
    rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' (hint b)) hlt
  have h3 := Valuation.map_add_lt _ h1 h2
  rw [hab', map_one] at h3
  exact lt_irrefl _ h3

theorem prime_complex_lt_lem_2 (β : ℂ) (hβ : β ∈ algebraicClosure ℚ ℂ) : ∃ N : ℕ, 0 < N ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ N →
    ∀ V : ValuationSubring ℂ, V.valuation (p : ℂ) < 1 → β ∈ V := by
  have h1 : IsAlgebraic ℚ β := mem_algebraicClosure_iff.1 hβ
  have h2 : IsAlgebraic ℤ β := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 h1
  obtain ⟨y, hy0, hy⟩ := h2.exists_integral_multiple
  refine ⟨y.natAbs, Int.natAbs_pos.2 hy0, fun p hp h_step_13302 V hV => ?_⟩
  have hy' : IsIntegral ℤ ((y : ℂ) * β) := by rwa [Algebra.smul_def, eq_intCast] at hy
  have hyV : (y : ℂ) * β ∈ V := by
    have hi : IsIntegral V ((y : ℂ) * β) := hy'.tower_top
    obtain ⟨b, hb⟩ := IsIntegrallyClosed.isIntegral_iff.1 hi
    rw [← hb]; exact b.2
  have aux_sym_1515 : V.valuation (y : ℂ) = 1 := by
    have h := complex_eq_of_prime_lem_18 p y.natAbs hp h_step_13302 V hV
    rcases Int.natAbs_eq y with e | e
    · rw [e, Int.cast_natCast]; exact h
    · rw [e, Int.cast_neg, Int.cast_natCast, Valuation.map_neg]; exact h
  rw [← V.valuation_le_one_iff]
  have h3 : V.valuation ((y : ℂ) * β) ≤ 1 := (V.valuation_le_one_iff _).2 hyV
  rwa [map_mul, aux_sym_1515, one_mul] at h3

theorem prime_complex_lt_lem {ι : Type} [Fintype ι] (β : ι → ℂ) (hβ : ∀ i, β i ∈ algebraicClosure ℚ ℂ) :
    ∃ N : ℕ, 0 < N ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ N → ∀ V : ValuationSubring ℂ, V.valuation (p : ℂ) < 1 →
      ∀ i, β i ∈ V := by
  choose N hN h using fun i => prime_complex_lt_lem_2 (β i) (hβ i)
  exact ⟨∏ i, N i, Finset.prod_pos fun i _ => hN i, fun p hp h_step_13302 V hV i =>
    h i p hp (fun hd => h_step_13302 (dvd_trans hd (Finset.dvd_prod_of_mem N (Finset.mem_univ i)))) V hV⟩

theorem eq_of_complex_lem_113 (V : ValuationSubring ℂ) (β : ℂ) (h0 : β ≠ 0) (h1 : β ∈ V) (h2 : β⁻¹ ∈ V) :
    V.valuation β = 1 := by
  have hle : V.valuation β ≤ 1 := (V.valuation_le_one_iff β).2 h1
  have hle' : V.valuation β⁻¹ ≤ 1 := (V.valuation_le_one_iff _).2 h2
  have hm : V.valuation β * V.valuation β⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ h0, map_one]
  refine le_antisymm hle (not_lt.1 fun hlt => ?_)
  have h3 : V.valuation β * V.valuation β⁻¹ < 1 := lt_of_le_of_lt (mul_le_of_le_one_right' hle') hlt
  exact absurd hm (ne_of_lt h3)

variable {T : aux_sym_6157}

theorem aux_lem_11107 {a b : ℕ} {f g : T.R} (hf : T.aux_sym_235 a f) (hg : T.aux_sym_235 b g) : T.aux_sym_235 (a + b) (f * g) := by
  intro s x
  have h1 : T.ev (s • x) f = s.1 ^ a * T.ev x f := hf s x
  have h2 : T.ev (s • x) g = s.1 ^ b * T.ev x g := hg s x
  show T.ev (s • x) (f * g) = s.1 ^ (a + b) * T.ev x (f * g)
  rw [map_mul, map_mul, h1, h2, pow_add]; ring

theorem aux_lem_18000 {a : ℕ} {f g : T.R} (hf : T.aux_sym_235 a f) (hg : T.aux_sym_235 a g) : T.aux_sym_235 a (f + g) := by
  intro s x
  have h1 : T.ev (s • x) f = s.1 ^ a * T.ev x f := hf s x
  have h2 : T.ev (s • x) g = s.1 ^ a * T.ev x g := hg s x
  show T.ev (s • x) (f + g) = s.1 ^ a * T.ev x (f + g)
  rw [map_add, map_add, h1, h2]; ring

theorem aux_lem_19664 (a : ℕ) : T.aux_sym_235 a (0 : T.R) := by
  intro s x
  show T.ev (s • x) 0 = s.1 ^ a * T.ev x 0
  simp

theorem alg_hom_lem_126 (c : aux_sym_4014) : T.aux_sym_235 0 (algebraMap aux_sym_4014 T.R c) := by
  intro s x
  show T.ev (s • x) (algebraMap aux_sym_4014 T.R c) = s.1 ^ 0 * T.ev x (algebraMap aux_sym_4014 T.R c)
  rw [AlgHom.commutes, AlgHom.commutes, pow_zero, one_mul]

theorem aux_lem_5148 : T.aux_sym_235 0 (1 : T.R) := by
  intro s x
  show T.ev (s • x) 1 = s.1 ^ 0 * T.ev x 1
  simp

theorem aux_lem_24175 {a : ℕ} {f : T.R} (hf : T.aux_sym_235 a f) (n : ℕ) : T.aux_sym_235 (a * n) (f ^ n) := by
  induction n with
  | zero => rw [Nat.mul_zero, pow_zero]; exact aux_lem_5148
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact aux_lem_11107 ih hf

theorem sum_mem_of_finset_lem_70 {ι : Type} (s : Finset ι) (F : ι → T.R) (a : ℕ) (h : ∀ i ∈ s, T.aux_sym_235 a (F i)) :
    T.aux_sym_235 a (∑ i ∈ s, F i) :=
  Finset.sum_induction F (T.aux_sym_235 a) (fun _ _ => aux_lem_18000) (aux_lem_19664 a) h

theorem sum_prod_mem_of_finset_lem_37 (m : T.aux_sym_6412) (s : Finset m.κ) (e : m.κ → ℕ) :
    T.aux_sym_235 (∑ i ∈ s, e i) (∏ i ∈ s, m.z i ^ e i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · rw [Finset.sum_empty, Finset.prod_empty]; exact aux_lem_5148
  · intro i s hi ih
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have h := aux_lem_24175 (m.aux_sym_7014 i) (e i)
    rw [one_mul] at h
    exact aux_lem_11107 h ih

theorem prod_lem_75 (m : T.aux_sym_6412) (μ : m.κ →₀ ℕ) : T.aux_sym_235 μ.degree (μ.prod fun i k => m.z i ^ k) := by
  rw [Finsupp.degree_apply]
  exact sum_prod_mem_of_finset_lem_37 m μ.support μ

theorem aux_sym_6171 (m : T.aux_sym_6412) (P : MvPolynomial m.κ aux_sym_4014) (n : ℕ) :
    T.aux_sym_235 n (aeval m.z (homogeneousComponent n P)) := by
  classical
  rw [homogeneousComponent_apply, map_sum]
  refine sum_mem_of_finset_lem_70 _ _ n fun μ hμ => ?_
  rw [aeval_monomial]
  have hd : μ.degree = n := (Finset.mem_filter.1 hμ).2
  have h := aux_lem_11107 (alg_hom_lem_126 (T := T) (P.coeff μ)) (prod_lem_75 m μ)
  rwa [zero_add, hd] at h

theorem aux_eq_zero_lem_2114 (T : aux_sym_6157) (f : T.R) (h : ∀ x, T.ev x f = 0) : f = 0 := by
  by_contra hf
  have h1 : LinearIndepOn aux_sym_4014 id ({f} : Set T.R) := (linearIndepOn_singleton_iff aux_sym_4014).2 hf
  have h2 := (T.ind _ h1).ne_zero (Set.mem_singleton f)
  exact h2 (funext h)

theorem aeval_eq_of_mvpoly_lem_48 (m : T.aux_sym_6412) (d : ℕ) (P : MvPolynomial m.κ aux_sym_4014) (h : T.aux_sym_235 d (aeval m.z P)) :
    aeval m.z P = aeval m.z (homogeneousComponent d P) := by
  rw [← sub_eq_zero]
  apply aux_eq_zero_lem_2114 T
  intro x
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℂ, ∀ j, c j = T.ev x (aeval m.z (homogeneousComponent j P)) :=
    ⟨_, fun _ => rfl⟩
  have hsum : ∀ y, T.ev y (aeval m.z P) = ∑ j ∈ Finset.range (P.totalDegree + 1),
      T.ev y (aeval m.z (homogeneousComponent j P)) := by
    intro y
    conv_lhs => rw [← sum_homogeneousComponent P]
    rw [map_sum, map_sum]
  have aux_sym_8159 : (∑ j ∈ Finset.range (P.totalDegree + 1), Polynomial.C (c j) * Polynomial.X ^ j) =
      Polynomial.C (∑ j ∈ Finset.range (P.totalDegree + 1), c j) * Polynomial.X ^ d := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine Set.Infinite.mono ?_ (Set.finite_singleton (0 : ℂ)).infinite_compl
    intro s hs
    have hs0 : s ≠ 0 := hs
    have e1 : T.ev (Units.mk0 s hs0 • x) (aeval m.z P) = s ^ d * T.ev x (aeval m.z P) :=
      h (Units.mk0 s hs0) x
    have e2 : ∀ j, T.ev (Units.mk0 s hs0 • x) (aeval m.z (homogeneousComponent j P)) = s ^ j * c j := by
      intro j; rw [hc j]; exact aux_sym_6171 m P j (Units.mk0 s hs0) x
    have key : ∑ j ∈ Finset.range (P.totalDegree + 1), c j * s ^ j =
        (∑ j ∈ Finset.range (P.totalDegree + 1), c j) * s ^ d := by
      calc ∑ j ∈ Finset.range (P.totalDegree + 1), c j * s ^ j
          = ∑ j ∈ Finset.range (P.totalDegree + 1),
              T.ev (Units.mk0 s hs0 • x) (aeval m.z (homogeneousComponent j P)) := by
            refine Finset.sum_congr rfl fun j _ => ?_; rw [e2 j]; ring
        _ = T.ev (Units.mk0 s hs0 • x) (aeval m.z P) := (hsum _).symm
        _ = s ^ d * T.ev x (aeval m.z P) := e1
        _ = (∑ j ∈ Finset.range (P.totalDegree + 1), c j) * s ^ d := by
            rw [hsum x, mul_comm]
            exact congrArg (· * s ^ d) (Finset.sum_congr rfl fun j _ => (hc j).symm)
    show Polynomial.eval s _ = Polynomial.eval s _
    simpa only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X] using key
  have h_step_36023 : ∀ j ∈ Finset.range (P.totalDegree + 1), j ≠ d → c j = 0 := by
    intro j hj h_step_4516
    have h2 := congrArg (fun p => Polynomial.coeff p j) aux_sym_8159
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow] at h2
    rw [Finset.sum_eq_single j (fun b _ hb => if_neg (Ne.symm hb)) (fun h' => absurd hj h'), if_pos rfl,
      if_neg h_step_4516] at h2
    exact h2
  rw [map_sub, hsum x, Finset.sum_eq_single d, sub_self]
  · intro b hb aux_sym_7917; rw [← hc b]; exact h_step_36023 b hb aux_sym_7917
  · intro hd'
    rw [homogeneousComponent_eq_zero, map_zero, map_zero]
    simp only [Finset.mem_range, not_lt] at hd'
    omega

def finsetProdDef_12 (m : T.aux_sym_6412) (d : ℕ) : Finset T.R := by
  classical exact (Finset.finsuppAntidiag Finset.univ d).image fun μ => μ.prod fun i k => m.z i ^ k

def submoduleDef_19 (m : T.aux_sym_6412) (d : ℕ) : Submodule aux_sym_4014 T.R := Submodule.span aux_sym_4014 (finsetProdDef_12 m d : Set T.R)

instance h_step_53359 (m : T.aux_sym_6412) (d : ℕ) : FiniteDimensional aux_sym_4014 (submoduleDef_19 m d) := by
  unfold submoduleDef_19; infer_instance

theorem aeval_mem_of_mvpoly_lem_31 (m : T.aux_sym_6412) (d : ℕ) (P : MvPolynomial m.κ aux_sym_4014) :
    aeval m.z (homogeneousComponent d P) ∈ submoduleDef_19 m d := by
  classical
  rw [homogeneousComponent_apply, map_sum]
  refine Submodule.sum_mem _ fun μ hμ => ?_
  rw [aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  have hd : μ.degree = d := (Finset.mem_filter.1 hμ).2
  unfold finsetProdDef_12
  rw [Finset.coe_image]
  exact Set.mem_image_of_mem _ (Finset.mem_coe.2 (Finset.mem_finsuppAntidiag.2
    ⟨(Finsupp.degree_eq_sum μ).symm.trans hd, Finset.subset_univ _⟩))

theorem aux_mem_lem_1089 (m : T.aux_sym_6412) (d : ℕ) (f : T.R) (hf : f ∈ submoduleDef_19 m d) :
    f ∈ Algebra.adjoin aux_sym_4014 (Set.range m.z) ∧ T.aux_sym_235 d f := by
  classical
  induction hf using Submodule.span_induction with
  | mem x hx =>
    simp only [finsetProdDef_12, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_finsuppAntidiag] at hx
    obtain ⟨μ, ⟨hμ, -⟩, rfl⟩ := hx
    refine ⟨?_, ?_⟩
    · show (∏ i ∈ μ.support, m.z i ^ μ i) ∈ _
      exact prod_mem fun i _ => pow_mem (Algebra.subset_adjoin (Set.mem_range_self i)) _
    · have aux_sym_8921 : μ.degree = d := (Finsupp.degree_eq_sum μ).trans hμ
      rw [← aux_sym_8921]; exact prod_lem_75 m μ
  | zero => exact ⟨Subalgebra.zero_mem _, aux_lem_19664 d⟩
  | add x y _ _ hx hy => exact ⟨Subalgebra.add_mem _ hx.1 hy.1, aux_lem_18000 hx.2 hy.2⟩
  | smul c x _ hx =>
    refine ⟨Subalgebra.smul_mem _ hx.1 c, ?_⟩
    rw [Algebra.smul_def]
    have h := aux_lem_11107 (alg_hom_lem_126 (T := T) c) hx.2
    rwa [zero_add] at h

theorem mem_of_intermediate_field_complex_lem (m : T.aux_sym_6412) (V : ValuationSubring ℂ) (K : IntermediateField ℚ ℂ) (f : T.R)
    (hf : f ∈ m.A V K) : f ∈ Algebra.adjoin aux_sym_4014 (Set.range m.z) := by
  have hle : m.A V K ≤ (Algebra.adjoin aux_sym_4014 (Set.range m.z)).toSubring := by
    refine Subring.closure_le.2 ?_
    rintro y (hy | ⟨i, rfl⟩)
    · obtain ⟨b, -, rfl⟩ := Subring.mem_map.1 hy
      exact Subalgebra.algebraMap_mem _ b
    · exact Algebra.subset_adjoin ⟨i, rfl⟩
  exact hle hf

theorem complex_eq_lem_239 (m : T.aux_sym_6412) (x : T.X) (hx : m.AuxNs243 aux_sym_4014 x) (f : T.R)
    (hf : f ∈ Algebra.adjoin aux_sym_4014 (Set.range m.z)) : ∃ c : aux_sym_4014, (c : ℂ) = T.ev x f := by
  induction hf using Algebra.adjoin_induction with
  | mem y hy => obtain ⟨i, rfl⟩ := hy; exact ⟨⟨_, hx i⟩, rfl⟩
  | algebraMap r => exact ⟨r, by rw [AlgHom.commutes]; rfl⟩
  | add y z _ _ hy hz =>
    obtain ⟨c1, h1⟩ := hy; obtain ⟨c2, h2⟩ := hz
    exact ⟨c1 + c2, by rw [map_add, ← h1, ← h2]; rfl⟩
  | mul y z _ _ hy hz =>
    obtain ⟨c1, h1⟩ := hy; obtain ⟨c2, h2⟩ := hz
    exact ⟨c1 * c2, by rw [map_mul, ← h1, ← h2]; rfl⟩

theorem aux_mem_lem_190 (m : T.aux_sym_6412) (x : T.X) (hx : m.AuxNs243 aux_sym_4014 x) (f : T.R)
    (hf : f ∈ Algebra.adjoin aux_sym_4014 (Set.range m.z)) : T.ev x f ∈ aux_sym_4014 := by
  obtain ⟨c, hc⟩ := complex_eq_lem_239 m x hx f hf
  rw [← hc]; exact c.2

theorem aux_mem_lem_1174 (m : T.aux_sym_6412) (d : ℕ) (f : T.R) (hf : f ∈ Algebra.adjoin aux_sym_4014 (Set.range m.z))
    (hd : T.aux_sym_235 d f) : f ∈ submoduleDef_19 m d := by
  rw [Algebra.adjoin_range_eq_range_aeval] at hf
  obtain ⟨P, rfl⟩ := (AlgHom.mem_range _).1 hf
  rw [aeval_eq_of_mvpoly_lem_48 m d P hd]
  exact aeval_mem_of_mvpoly_lem_31 m d P

theorem mem_of_complex_lem_13 (m : T.aux_sym_6412) (d : ℕ) (V : ValuationSubring ℂ) (g : T.R) (hg : g ∈ finsetProdDef_12 m d) :
    g ∈ m.A V ⊤ := by
  classical
  unfold finsetProdDef_12 at hg
  obtain ⟨μ, -, rfl⟩ := Finset.mem_image.1 hg
  show (∏ i ∈ μ.support, m.z i ^ μ i) ∈ m.A V ⊤
  exact prod_mem fun i _ => pow_mem (show m.z i ∈ m.A V ⊤ from
    Subring.subset_closure (Set.mem_union_right _ (Set.mem_range_self i))) _

theorem mem_of_complex_finset_lem_9 (m : T.aux_sym_6412) (V : ValuationSubring ℂ) (G : Finset T.R) (hG : ∀ g ∈ G, g ∈ m.A V ⊤)
    (c : T.R → aux_sym_4014) (hc : ∀ g ∈ G, V.valuation (c g : ℂ) < 1) (a : m.A V ⊤)
    (ha : a.1 = ∑ g ∈ G, c g • g) : a ∈ m.aux_sym_251 V ⊤ := by
  have hk : ∀ g ∈ G, algebraMap aux_sym_4014 T.R (c g) ∈ m.A V ⊤ := fun g hg =>
    Subring.subset_closure (Or.inl (Subring.mem_map.2 ⟨c g, Subring.mem_comap.2 (Subring.mem_inf.2
      ⟨(V.valuation_le_one_iff _).1 (le_of_lt (hc g hg)), by simp⟩), rfl⟩))
  have e : a = ∑ g ∈ G.attach, (⟨algebraMap aux_sym_4014 T.R (c g), hk g.1 g.2⟩ : m.A V ⊤) * ⟨g.1, hG g.1 g.2⟩ := by
    apply Subtype.ext
    rw [ha, AddSubmonoidClass.coe_finsetSum, ← Finset.sum_attach G (fun g => c g • g)]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Algebra.smul_def]; rfl
  rw [e]
  exact Ideal.sum_mem _ fun g _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨c g.1, hc g.1 g.2, rfl⟩)

def linearMapComplexDef_40 (m : T.aux_sym_6412) (d : ℕ) (y : T.X) : submoduleDef_19 m d →ₗ[aux_sym_4014] ℂ :=
  (T.ev y).toLinearMap ∘ₗ (submoduleDef_19 m d).subtype

def submoduleLinearMapFinsetDef_3 (m : T.aux_sym_6412) (d : ℕ) (F : Finset T.X) : Submodule aux_sym_4014 (submoduleDef_19 m d) :=
  ⨅ y : F, LinearMap.ker (linearMapComplexDef_40 m d y.1)

theorem finset_eq_lem_130 (m : T.aux_sym_6412) (d : ℕ) (S : Set T.X)
    (hinj : ∀ f ∈ T.aux_sym_35 m.Γ, T.aux_sym_235 d f → (∀ x ∈ S, T.ev x f = 0) → f = 0) :
    ∃ F : Finset T.X, (↑F : Set T.X) ⊆ S ∧ submoduleLinearMapFinsetDef_3 m d F = ⊥ := by
  classical
  obtain ⟨K0, ⟨F, h_step_49295, rfl⟩, aux_sym_2099⟩ := IsArtinian.set_has_minimal
    {K | ∃ F : Finset T.X, (↑F : Set T.X) ⊆ S ∧ submoduleLinearMapFinsetDef_3 m d F = K} ⟨_, ∅, by simp, rfl⟩
  refine ⟨F, h_step_49295, (Submodule.eq_bot_iff _).2 fun u hu => ?_⟩
  have aux_sym_3246 : ∀ x ∈ S, T.ev x u.1 = 0 := by
    intro x hx
    have hle : submoduleLinearMapFinsetDef_3 m d (insert x F) ≤ submoduleLinearMapFinsetDef_3 m d F :=
      le_iInf fun y => iInf_le_of_le ⟨y.1, Finset.mem_insert_of_mem y.2⟩ le_rfl
    have heq : submoduleLinearMapFinsetDef_3 m d (insert x F) = submoduleLinearMapFinsetDef_3 m d F := by
      by_contra aux_sym_8036
      exact aux_sym_2099 _ ⟨insert x F, by rw [Finset.coe_insert]; exact Set.insert_subset hx h_step_49295, rfl⟩
        (lt_of_le_of_ne hle aux_sym_8036)
    have hu' : u ∈ submoduleLinearMapFinsetDef_3 m d (insert x F) := heq ▸ hu
    have h2 := LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 hu' ⟨x, Finset.mem_insert_self x F⟩)
    exact h2
  have h_step_25699 := aux_mem_lem_1089 m d u.1 u.2
  exact (Submodule.coe_eq_zero).1 (hinj u.1 ((m.full u.1).2 h_step_25699.1) h_step_25699.2 aux_sym_3246)

theorem aux_mem_lem_323 (m : T.aux_sym_6412) (c : m.κ →₀ ℕ) : m.aux_sym_176 c ∈ Algebra.adjoin aux_sym_4014 (Set.range m.z) := by
  show (∏ i ∈ c.support, m.z i ^ c i) ∈ _
  exact prod_mem fun i _ => pow_mem (Algebra.subset_adjoin (Set.mem_range_self i)) _

theorem aux_lem_22453 : auxDef_3881 := by
  classical
  intro T m d S hS hinj
  obtain ⟨F, h_step_49295, hK⟩ := finset_eq_lem_130 m d S hinj
  set E : submoduleDef_19 m d →ₗ[aux_sym_4014] (F → ℂ) := LinearMap.pi fun y : F => linearMapComplexDef_40 m d y.1 with hE
  have aux_sym_5181 : LinearMap.ker E = ⊥ := by rw [hE, LinearMap.ker_pi]; exact hK
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective E aux_sym_5181
  have h_step_26873 : ∀ j : F, ∃ c : T.R → aux_sym_4014, ∑ g ∈ finsetProdDef_12 m d, c g • g = ((L (Pi.single j 1) : submoduleDef_19 m d) : T.R) := by
    intro j
    obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.1 (L (Pi.single j 1)).2
    exact ⟨c, hc⟩
  choose cf hcf using h_step_26873
  have aux_sym_2202 : ∀ x : F, ∃ c ∈ m.χ, ∀ i ∈ c.support, T.ev x.1 (m.z i) ≠ 0 := fun x =>
    ((m.aux_sym_8060 fun i => T.ev x.1 (m.z i)).1 ⟨x.1, rfl⟩).1
  choose aux_sym_822 h_step_36405 h_step_1563 using aux_sym_2202
  have aux_sym_8036 : ∀ x : F, T.ev x.1 (m.aux_sym_176 (aux_sym_822 x)) ≠ 0 := by
    intro x
    show T.ev x.1 (∏ i ∈ (aux_sym_822 x).support, m.z i ^ (aux_sym_822 x) i) ≠ 0
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun i hi => by rw [map_pow]; exact pow_ne_zero _ (h_step_1563 x i hi)
  have hQ : ∀ x : F, T.ev x.1 (m.aux_sym_176 (aux_sym_822 x)) ∈ aux_sym_4014 := fun x =>
    aux_mem_lem_190 m x.1 (hS x.1 (h_step_49295 x.2)) _ (aux_mem_lem_323 m (aux_sym_822 x))
  obtain ⟨aux_sym_10678, hN1, h1⟩ := prime_complex_lt_lem (fun q : F × m.κ => T.ev q.1.1 (m.z q.2)) (fun q => hS q.1.1 (h_step_49295 q.1.2) q.2)
  obtain ⟨N2, hN2, h2⟩ := prime_complex_lt_lem (fun x : F => T.ev x.1 (m.aux_sym_176 (aux_sym_822 x))) hQ
  obtain ⟨aux_sym_5246, aux_sym_4271, h3⟩ := prime_complex_lt_lem (fun x : F => (T.ev x.1 (m.aux_sym_176 (aux_sym_822 x)))⁻¹) (fun x => inv_mem (hQ x))
  obtain ⟨aux_sym_7669, aux_sym_9796, h4⟩ := prime_complex_lt_lem (fun q : F × finsetProdDef_12 m d => ((cf q.1 q.2.1 : aux_sym_4014) : ℂ)) (fun q => (cf q.1 q.2.1).2)
  refine ⟨↑F, h_step_49295, F.finite_toSet, aux_sym_10678 * N2 * aux_sym_5246 * aux_sym_7669, by positivity, fun p hp h_step_13302 V hV => ?_⟩
  have d1 : ¬ p ∣ aux_sym_10678 := fun h => h_step_13302 (((h.mul_right N2).mul_right aux_sym_5246).mul_right aux_sym_7669)
  have d2 : ¬ p ∣ N2 := fun h => h_step_13302 (((h.mul_left aux_sym_10678).mul_right aux_sym_5246).mul_right aux_sym_7669)
  have d3 : ¬ p ∣ aux_sym_5246 := fun h => h_step_13302 ((h.mul_left (aux_sym_10678 * N2)).mul_right aux_sym_7669)
  have aux_sym_5663 : ¬ p ∣ aux_sym_7669 := fun h => h_step_13302 (h.mul_left (aux_sym_10678 * N2 * aux_sym_5246))
  have g1 := h1 p hp d1 V hV
  have g2 := h2 p hp d2 V hV
  have aux_sym_8244 := h3 p hp d3 V hV
  have aux_sym_10718 := h4 p hp aux_sym_5663 V hV
  refine ⟨?_, ?_⟩
  · intro a ha h_step_41736
    have hadj := mem_of_intermediate_field_complex_lem m V ⊤ a.1 a.2
    have haU : a.1 ∈ submoduleDef_19 m d := aux_mem_lem_1174 m d a.1 hadj ha
    have hq : ∀ y : F, ∃ q : aux_sym_4014, (q : ℂ) = T.ev y.1 a.1 := fun y => complex_eq_lem_239 m y.1 (hS y.1 (h_step_49295 y.2)) a.1 hadj
    choose q hq using hq
    have h_step_50981 : E ⟨a.1, haU⟩ = ∑ j : F, q j • Pi.single j (1 : ℂ) := by
      funext k
      have hk : E ⟨a.1, haU⟩ k = T.ev k.1 a.1 := rfl
      rw [hk, ← hq k, Finset.sum_apply, Finset.sum_eq_single k]
      · rw [Pi.smul_apply, Pi.single_eq_same, Algebra.smul_def, mul_one]; rfl
      · intro b _ hb; rw [Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hb), smul_zero]
      · intro h; exact absurd (Finset.mem_univ k) h
    have hu : (⟨a.1, haU⟩ : submoduleDef_19 m d) = ∑ j : F, q j • L (Pi.single j 1) := by
      have h := LinearMap.congr_fun hL ⟨a.1, haU⟩
      rw [LinearMap.comp_apply, LinearMap.id_apply] at h
      rw [← h, h_step_50981, map_sum]
      simp only [map_smul]
    have ha' : a.1 = ∑ g ∈ finsetProdDef_12 m d, (∑ j : F, q j * cf j g) • g := by
      calc a.1 = ((⟨a.1, haU⟩ : submoduleDef_19 m d) : T.R) := rfl
        _ = ∑ j : F, q j • ((L (Pi.single j 1) : submoduleDef_19 m d) : T.R) := by
          rw [hu, Submodule.coe_sum]; simp only [Submodule.coe_smul]
        _ = ∑ j : F, q j • ∑ g ∈ finsetProdDef_12 m d, cf j g • g := by simp only [← hcf]
        _ = ∑ g ∈ finsetProdDef_12 m d, (∑ j : F, q j * cf j g) • g := by
          simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]; exact Finset.sum_comm
    refine mem_of_complex_finset_lem_9 m V (finsetProdDef_12 m d) (mem_of_complex_lem_13 m d V) (fun g => ∑ j : F, q j * cf j g) ?_ a ha'
    intro g hg
    push_cast
    refine (V.valuation).map_sum_lt one_ne_zero fun j _ => ?_
    rw [map_mul]
    have h_step_12684 : V.valuation (q j : ℂ) < 1 := by rw [hq j]; exact h_step_41736 j.1 j.2
    have hcj : V.valuation (cf j g : ℂ) ≤ 1 := (V.valuation_le_one_iff _).2 (aux_sym_10718 (j, ⟨g, hg⟩))
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hcj) h_step_12684
  · intro x hx
    exact ⟨fun i => g1 (⟨x, hx⟩, i), aux_sym_822 ⟨x, hx⟩, h_step_36405 ⟨x, hx⟩,
      eq_of_complex_lem_113 V _ (aux_sym_8036 ⟨x, hx⟩) (g2 ⟨x, hx⟩) (aux_sym_8244 ⟨x, hx⟩)⟩

end aux_sym_6671.AuxNs64
