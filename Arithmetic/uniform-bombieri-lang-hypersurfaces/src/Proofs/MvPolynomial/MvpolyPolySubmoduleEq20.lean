import Mathlib
set_option autoImplicit false

open MvPolynomial
noncomputable section
namespace AuxNs5378.K.AuxNs620
variable {k K σ κ τ : Type} [Field k] [Field K] [Algebra k K]

theorem aeval_of_mvpoly_option_lem_5 {B : Type} [CommRing B] [Algebra k B] (a : B) (w : κ → B) (H : MvPolynomial (Option κ) k) :
    (optionEquivLeft k κ H).eval₂ (aeval w : MvPolynomial κ k →ₐ[k] B).toRingHom a = aeval (fun o : Option κ => o.elim a w) H := by
  induction H using MvPolynomial.induction_on with
  | C c => simp [optionEquivLeft_C]
  | add p q hp hq => rw [map_add, map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p o hp =>
    rw [map_mul, map_mul, Polynomial.eval₂_mul, hp]
    cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]

def aux_sym (l : σ) : Option κ → κ ⊕ σ := fun o => o.elim (.inr l) .inl
theorem aux_injective_lem_272 (l : σ) : (aux_sym (κ := κ) l).Injective := by
  rintro (_ | _) (_ | _) h <;> simp_all [aux_sym]
theorem option_aeval_eq_of_mvpoly_lem_5 {B : Type} [CommRing B] [Algebra k B] (z : κ ⊕ σ → B) (l : σ) (H : MvPolynomial (Option κ) k) :
    aeval z (rename (aux_sym l) H) = aeval (fun o : Option κ => o.elim (z (.inr l)) (z ∘ .inl)) H := by
  rw [aeval_rename, show z ∘ aux_sym l = fun o : Option κ => o.elim (z (.inr l)) (z ∘ .inl) from funext (by rintro (_ | _) <;> rfl)]

theorem min {z : κ ⊕ σ → K} (i : AlgebraicIndependent k (z ∘ .inl)) {H : σ → MvPolynomial (Option κ) k} (H0 : ∀ l, H l ≠ 0)
    (p : Ideal (MvPolynomial (κ ⊕ σ) k)) [p.IsPrime] (hH : ∀ l, rename (aux_sym l) (H l) ∈ p) (le : ∀ f ∈ p, aeval z f = 0) :
    ∀ f, aeval z f = 0 → f ∈ p := fun f e => by_contra fun n => by
  let π := Ideal.Quotient.mkₐ k p
  have ev : ∀ f, aeval (fun i => π (X i)) f = π f := fun f => by rw [← h_step_22838 π f]
  let _ : Algebra (MvPolynomial κ k) (MvPolynomial (κ ⊕ σ) k ⧸ p) := (aeval ((fun i => π (X i)) ∘ .inl)).toRingHom.toAlgebra
  have am : ∀ a, algebraMap (MvPolynomial κ k) _ a = π (rename .inl a) := fun a => by rw [← ev, aeval_rename]; rfl
  have al : ∀ f, IsAlgebraic (MvPolynomial κ k) (π f) := fun f => by
    induction f using MvPolynomial.induction_on with
    | C c => rw [← rename_C .inl, ← am]; exact isAlgebraic_algebraMap _
    | add p q hp hq => rw [map_add]; exact hp.add hq
    | mul_X p o hp =>
      rw [map_mul]
      refine hp.mul ?_
      obtain t | l := o
      · rw [← rename_X, ← am]; exact isAlgebraic_algebraMap _
      · exact ⟨optionEquivLeft k κ (H l), by simpa using H0 l, (aeval_of_mvpoly_option_lem_5 _ _ _).trans
          ((option_aeval_eq_of_mvpoly_lem_5 (fun i => π (X i)) l _).symm.trans ((ev _).trans (Ideal.Quotient.eq_zero_iff_mem.2 (hH l))))⟩
  obtain ⟨r, aux_sym_6612, c, hc⟩ := (al f).exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero (mt Ideal.Quotient.eq_zero_iff_mem.1 n))
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mkₐ_surjective k p c
  have := le _ (Ideal.Quotient.eq.1 ((am r).symm.trans (hc.trans (map_mul π f c).symm)))
  rw [map_sub, map_mul, e, zero_mul, sub_zero, aeval_rename] at this
  exact aux_sym_6612 (i.eq_zero_of_aeval_eq_zero r this)
where h_step_22838 {B : Type} [CommRing B] [Algebra k B] (π : MvPolynomial (κ ⊕ σ) k →ₐ[k] B) (f : MvPolynomial (κ ⊕ σ) k) :
    aeval (fun i => π (X i)) f = π f := (DFunLike.congr_fun (aeval_unique π) f).symm

def aux_decl_406 (μ : K →ₗ[k] k) (f : MvPolynomial τ K) : MvPolynomial τ k := ∑ m ∈ f.support, monomial m (μ (f.coeff m))
variable (μ : K →ₗ[k] k) (f f' : MvPolynomial τ K)
theorem coeff_eq_lem_113 (m : τ →₀ ℕ) : (aux_decl_406 μ f).coeff m = μ (f.coeff m) := by
  classical
  rw [aux_decl_406, coeff_sum]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, map_zero]
theorem mvpoly_le_lem_41 : (aux_decl_406 μ f).totalDegree ≤ f.totalDegree := aux_sym_7261 fun m h =>
    mem_support_iff.2 fun z => mem_support_iff.1 h (by rw [coeff_eq_lem_113, z, map_zero])
where aux_sym_7261 (h : (aux_decl_406 μ f).support ⊆ f.support) : (aux_decl_406 μ f).totalDegree ≤ f.totalDegree := Finset.sup_mono h
theorem aux_eq_lem_10812 : aux_decl_406 μ (f + f') = aux_decl_406 μ f + aux_decl_406 μ f' := by ext m; simp [coeff_eq_lem_113]
theorem mvpoly_eq_lem_86 (a : K) : aux_decl_406 μ (C a : MvPolynomial τ K) = C (μ a) := by
  classical
  ext m; simp only [coeff_eq_lem_113, coeff_C]; split_ifs <;> simp
theorem aux_eq_lem_3449 (i : τ) : aux_decl_406 μ (f * X i) = aux_decl_406 μ f * X i := by
  classical
  ext m; simp only [coeff_eq_lem_113, coeff_mul_X']; split_ifs <;> simp
theorem aux_lem_31598 (a : K) : aux_decl_406 μ (C a * f) = aux_decl_406 (μ ∘ₗ LinearMap.mulLeft k a) f := by ext m; simp [coeff_eq_lem_113]
theorem alg_hom_aeval_eq_lem_7 (c : τ → k) : aeval c (aux_decl_406 μ f) = μ (aeval (algebraMap k K ∘ c) f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [mvpoly_eq_lem_86]
  | add p q hp hq => simp only [aux_eq_lem_10812, map_add, hp, hq]
  | mul_X p i hp => rw [aux_eq_lem_3449, map_mul, map_mul, hp, aeval_X, aeval_X, mul_comm, mul_comm _ (Function.comp _ _ _), Function.comp_apply,
      ← Algebra.smul_def, map_smul, smul_eq_mul]

theorem aux_decl_44 (N : Ideal (MvPolynomial τ k)) {s : Set (MvPolynomial τ K)} (h : ∀ f ∈ s, ∀ μ : K →ₗ[k] k, aux_decl_406 μ f ∈ N) {P : MvPolynomial τ k}
    (m : map (algebraMap k K) P ∈ Ideal.span s) : P ∈ N := by
  have : ∀ f ∈ Ideal.span s, ∀ μ : K →ₗ[k] k, aux_decl_406 μ f ∈ N := fun f m => by
    induction m using Submodule.span_induction with
    | mem f m => exact h f m
    | zero => exact fun μ => by simp [aux_decl_406]
    | add a b _ _ ha hb => exact fun μ => aux_eq_lem_10812 μ a b ▸ add_mem (ha μ) (hb μ)
    | smul a b _ hb =>
      intro μ
      rw [smul_eq_mul]
      induction a using MvPolynomial.induction_on with
      | C a => exact aux_lem_31598 μ b a ▸ hb _
      | add p q hp hq => rw [add_mul, aux_eq_lem_10812]; exact add_mem hp hq
      | mul_X p i hp => rw [mul_right_comm, aux_eq_lem_3449]; exact N.mul_mem_right _ hp
  obtain ⟨μ, e⟩ := (Algebra.linearMap k K).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap k K).injective)
  convert this _ m μ
  ext m
  rw [coeff_eq_lem_113, coeff_map]
  exact (LinearMap.congr_fun e _).symm

variable (K) in
theorem lift [IsAlgClosed k] [Finite τ] (H : σ → MvPolynomial τ k) (p : Ideal (MvPolynomial τ k)) [hp : p.IsPrime] (hH : ∀ l, H l ∈ p)
    (aux_sym_3 : ∀ p' : Ideal (MvPolynomial τ k), p'.IsPrime → (∀ l, H l ∈ p') → p' ≤ p → p ≤ p') :
    ∃ q ∈ (vanishingIdeal K {x : τ → K | ∀ l, aeval x (H l) = 0}).minimalPrimes, (∀ P ∈ p, map (algebraMap k K) P ∈ q) ∧
      ∀ f ∈ q, ∀ μ : K →ₗ[k] k, aux_decl_406 μ f ∈ p := by
  have nu : ∀ P, P ∈ p ↔ ∀ c ∈ zeroLocus k p, aeval c P = 0 := fun P => by
    rw [← mem_vanishingIdeal_iff, IsPrime.vanishingIdeal_zeroLocus]
  let q₀ := vanishingIdeal K ((fun c : τ → k => algebraMap k K ∘ c) '' zeroLocus k p)
  have m : ∀ f, f ∈ q₀ ↔ ∀ μ : K →ₗ[k] k, aux_decl_406 μ f ∈ p := fun f => by
    simp only [q₀, mem_vanishingIdeal_iff, Set.forall_mem_image, nu, alg_hom_aeval_eq_lem_7]
    exact ⟨fun h μ c hc => by rw [h hc, map_zero], fun h c hc => (Module.forall_dual_apply_eq_zero_iff k _).1 fun μ => h μ c hc⟩
  have cm : ∀ P, map (algebraMap k K) P ∈ q₀ → P ∈ p := fun P h => aux_decl_44 p (s := q₀) (fun f u => (m f).1 u) (Ideal.subset_span h)
  have : q₀.IsPrime := ⟨fun e => hp.ne_top ((Ideal.eq_top_iff_one _).2 (cm 1 (e.ge trivial))), fun {a b} h => by
    simp only [m, or_iff_not_imp_left, not_forall]
    rintro ⟨μ, n⟩ ν
    refine (hp.mem_or_mem ((nu _).2 fun c hc => ?_)).resolve_left n
    have := mem_vanishingIdeal_iff.1 h _ ⟨c, hc, rfl⟩
    rw [map_mul] at this ⊢
    rw [alg_hom_aeval_eq_lem_7, alg_hom_aeval_eq_lem_7]
    rcases mul_eq_zero.1 this with e | e <;> rw [e] <;> simp⟩
  obtain ⟨q, hq, le⟩ := Ideal.exists_minimalPrimes_le (I := vanishingIdeal K {x : τ → K | ∀ l, aeval x (H l) = 0}) (J := q₀)
    (vanishingIdeal_anti_mono (by
      rintro _ ⟨c, hc, rfl⟩ l
      exact (aeval_algebraMap_apply K c (H l)).trans (by rw [(nu _).1 (hH l) c hc, map_zero])))
  have := hq.1.1
  exact ⟨q, hq, aux_sym_3 (q.comap (map (algebraMap k K))) inferInstance (fun l => hq.1.2 fun x hx => (aeval_map_algebraMap K x _).trans (hx l))
    fun P h => cm P (le h), fun f h => (m f).1 (le h)⟩

theorem card_le_of_mvpoly_lem_16 [Fintype τ] {g : ℕ} {H : MvPolynomial τ k} (h : H.totalDegree ≤ g) : H.support.card ≤ (g + 1) ^ Fintype.card τ := by
  classical
  have := Finset.card_le_card_of_injOn (s := H.support) (t := Fintype.piFinset fun _ : τ => Finset.range (g + 1)) (fun m => ⇑m)
    (fun m hm => Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun o => Finset.mem_range.2 (Nat.lt_succ_of_le
      ((monomial_le_degreeOf o hm).trans ((degreeOf_le_totalDegree H o).trans h))))) DFunLike.coe_injective.injOn
  simpa using this

def gen (H : σ → MvPolynomial τ k) (l : σ) : MvPolynomial ((Σ l, (H l).support) ⊕ τ) k :=
  ∑ m : (H l).support, X (.inl ⟨l, m⟩) * rename .inr (monomial m.1 1)
theorem alg_hom_coeff_eq_of_mvpoly_lem_2 (H : σ → MvPolynomial τ k) (l : σ) (x : τ → K) :
    aeval (Sum.elim (fun u : Σ l, (H l).support => algebraMap k K ((H u.1).coeff u.2)) x) (gen H l) = aeval x (H l) := by
  conv_rhs => rw [(H l).as_sum, ← Finset.sum_coe_sort]
  simp only [gen, map_sum, map_mul, aeval_X, aeval_rename, Sum.elim_inl, Sum.elim_comp_inr, aeval_monomial, map_one, one_mul]

end AuxNs5378.K.AuxNs620
