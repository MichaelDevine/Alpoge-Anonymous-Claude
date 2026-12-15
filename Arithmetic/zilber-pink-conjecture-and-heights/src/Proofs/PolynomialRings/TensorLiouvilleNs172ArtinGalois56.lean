import Mathlib

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.M.TensorLiouvilleNs172
open MvPolynomial Set Function
variable {k κ : Type} [Field k] [Algebra k ℂ] {w y : κ → ℂ}

variable (k) in
def artinGaloisDef_56 (w : κ → ℂ) : ℕ∞ := (AlgebraicIndependent.matroid k ℂ).eRk (range w)
variable (k) in
def MatrixLinearNs466 (w y : κ → ℂ) : Prop := ∀ h : MvPolynomial κ k, aeval w h = 0 → aeval y h = 0
theorem finrank_le_lem_280 [Fintype κ] (w : κ → ℂ) : artinGaloisDef_56 k w ≤ Fintype.card κ :=
  (Matroid.eRk_le_encard _ _).trans (by rw [← image_univ]; exact (encard_image_le _ _).trans (by simp))
theorem polynomial_rings_le_lem_1342 (h : ∀ i, IsAlgebraic (Algebra.adjoin k (range y)) (w i)) : artinGaloisDef_56 k w ≤ artinGaloisDef_56 k y := by
  rw [artinGaloisDef_56, artinGaloisDef_56, ← Matroid.eRk_closure_eq _ (range y)]
  refine Matroid.eRk_mono _ ?_
  rw [AlgebraicIndependent.matroid_closure_eq]
  rintro _ ⟨i, rfl⟩
  exact h i
theorem polynomial_rings_eq_lem_2858 [Finite κ] (h : MatrixLinearNs466 k w y) (l : artinGaloisDef_56 k w ≤ artinGaloisDef_56 k y) : MatrixLinearNs466 k y w := fun P z => by_contra fun n => by
  obtain ⟨I, b⟩ := (AlgebraicIndependent.matroid k ℂ).exists_isBasis (range y)
  choose s hs using fun i : I => b.subset i.2
  have f : Finite I := (finite_range y).subset b.subset
  have core_arithmetic_le_lem_4728 : AlgebraicIndependent k (y ∘ s) := (funext hs : y ∘ s = fun i : I => id i.1) ▸ b.indep
  have core_arithmetic_le_lem_2850 : AlgebraicIndependent k (w ∘ s) := algebraicIndependent_iff.2 fun p e => algebraicIndependent_iff.1 core_arithmetic_le_lem_4728 p (by
    rw [← aeval_rename] at e ⊢; exact h _ e)
  have core_arithmetic_le_lem_3670 : (AlgebraicIndependent.matroid k ℂ).Indep (range (w ∘ s)) := (algebraicIndependent_subtype_range core_arithmetic_le_lem_2850.injective).2 core_arithmetic_le_lem_2850
  have polynomial_rings_eq_lem_4406 := core_arithmetic_le_lem_3670.isBasis_of_eRk_ge (finite_range _) (range_comp_subset_range s w) (l.trans (by
    rw [artinGaloisDef_56, b.eRk_eq_encard, core_arithmetic_le_lem_3670.eRk_eq_encard]; exact core_arithmetic_le_lem_2850.injective.encard_range.ge))
  have al : IsAlgebraic (Algebra.adjoin k (range (w ∘ s))) (aeval w P) :=
    (AlgebraicIndependent.isAlgebraic_adjoin_iff_of_matroid_isBasis polynomial_rings_eq_lem_4406).2 (isAlgebraic_algebraMap
      (⟨_, (Algebra.adjoin_range_eq_range_aeval k w).ge ⟨P, rfl⟩⟩ : Algebra.adjoin k (range w)))
  obtain ⟨q, q0, e⟩ := al.exists_nonzero_coeff_and_aeval_eq_zero (mem_nonZeroDivisors_of_ne_zero n)
  choose Q hQ using fun j => (Algebra.adjoin_range_eq_range_aeval k (w ∘ s)).le (q.coeff j).2
  replace hQ : ∀ j, aeval (w ∘ s) (Q j) = (q.coeff j).1 := hQ
  have := h (∑ j ∈ Finset.range (q.natDegree + 1), rename s (Q j) * P ^ j) (by
    rw [Polynomial.aeval_eq_sum_range] at e
    simp only [map_sum, map_mul, map_pow, aeval_rename, hQ]
    exact e)
  simp only [map_sum, map_mul, map_pow, aeval_rename, z, Finset.sum_range_succ', pow_succ, mul_zero, Finset.sum_const_zero, zero_add,
    pow_zero, mul_one, map_add] at this
  exact q0 (Subtype.ext ((hQ 0).symm.trans (by rw [algebraicIndependent_iff.1 core_arithmetic_le_lem_4728 _ this, map_zero]; rfl)))
theorem gen [Countable k] [Finite κ] (q : Ideal (MvPolynomial κ k)) [q.IsPrime] : ∃ w : κ → ℂ, ∀ h, aeval w h = 0 ↔ h ∈ q := by
  obtain ⟨s, g, i, f⟩ := exists_integral_inj_algHom_of_fg k (MvPolynomial κ k ⧸ q)
  obtain ⟨T, t⟩ := exists_isTranscendenceBasis k ℂ
  have : Infinite T := not_finite_iff_infinite.1 fun _ => ((IsAlgClosed.cardinal_le_max_transcendence_basis' _ t).trans
    (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl)).not_gt (Cardinal.mk_complex ▸ Cardinal.aleph0_lt_continuum)
  have u := t.1.comp _ ((Infinite.natEmbedding T).injective.comp (Fin.val_injective (n := s)))
  let := g.toRingHom.toAlgebra
  let := (aeval (Subtype.val ∘ Infinite.natEmbedding T ∘ Fin.val (n := s)) : _ →ₐ[k] ℂ).toRingHom.toAlgebra
  have : Algebra.IsIntegral (MvPolynomial (Fin s) k) (MvPolynomial κ k ⧸ q) := ⟨f⟩
  have := (faithfulSMul_iff_algebraMap_injective _ (MvPolynomial κ k ⧸ q)).2 i
  have := (faithfulSMul_iff_algebraMap_injective _ ℂ).2 u
  let φ : (MvPolynomial κ k ⧸ q) →ₐ[MvPolynomial (Fin s) k] ℂ := IsAlgClosed.lift
  have j := (RingHom.injective_iff_ker_eq_bot φ.toRingHom).2 (Ideal.eq_bot_of_under_eq_bot (R := MvPolynomial (Fin s) k)
    (eq_bot_iff.2 fun x h => u (((φ.commutes x).symm.trans h).trans (map_zero _).symm)))
  let ψ : (MvPolynomial κ k ⧸ q) →ₐ[k] ℂ := ⟨φ, fun c => (congrArg φ (g.commutes c).symm).trans ((φ.commutes _).trans (algHom_C _ c))⟩
  refine ⟨(ψ.comp (Ideal.Quotient.mkₐ k q)) ∘ X, fun h => ?_⟩
  rw [← aeval_unique]
  exact (map_eq_zero_iff φ.toRingHom j).trans Ideal.Quotient.eq_zero_iff_mem
theorem artin_galois_exists_of_submodule_lem {α : Type} {f : ℕ → Set α} {c : ℕ} (a : ∀ i, f (i + 1) ⊆ f i) (b : (f 0).Finite) (l : (f 0).ncard ≤ c) :
    ∃ i ≤ c, f i ⊆ f (i + 1) := by
  by_contra! n
  have : ∀ i ≤ c + 1, (f i).Finite ∧ (f i).ncard + i ≤ c := fun i => i.rec (fun _ => ⟨b, l⟩) fun i h u =>
    have := h (by omega)
    ⟨this.1.subset (a i), by have := ncard_lt_ncard ⟨a i, n i (by omega)⟩ this.1; show (f (i + 1)).ncard + (i + 1) ≤ c; omega⟩
  have := (this _ le_rfl).2
  omega
theorem sum_eq_zero_lem_152 {ι : Type} (s : Finset ι) (c m : ι → ℂ) (h : ∀ φ : ℂ →ₗ[k] k, ∑ i ∈ s, φ (c i) • m i = 0) : ∑ i ∈ s, c i * m i = 0 := by
  classical
  let e := Module.Basis.ofVectorSpace k ℂ
  have : ∀ i ∈ s, c i * m i = ∑ j ∈ s.biUnion fun i => (e.repr (c i)).support, e j * (e.coord j (c i) • m i) := fun i u => by
    conv_lhs => rw [← e.linearCombination_repr (c i), Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _
      (Finset.subset_biUnion_of_mem (fun i => (e.repr (c i)).support) u) (fun j a => a • e j) fun _ _ => zero_smul _ _, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [smul_mul_assoc, mul_smul_comm]; rfl
  rw [Finset.sum_congr rfl this, Finset.sum_comm]
  exact Finset.sum_eq_zero fun j _ => by rw [← Finset.mul_sum, h, mul_zero]
theorem artin_galois_exists_lem_598 {S : Set (κ → ℂ)} {δ : ℕ} (a : ∀ b ∈ S, ∃ b' : κ → k, b = algebraMap k ℂ ∘ b')
    (h : ∀ P : MvPolynomial κ k, P.totalDegree ≤ δ → (∀ b ∈ S, aeval b P = 0) → aeval w P = 0) (P : MvPolynomial κ ℂ)
    (d : P.totalDegree ≤ δ) (z : ∀ b ∈ S, aeval b P = 0) : aeval w P = 0 := by
  have e : ∀ u : κ → ℂ, aeval u P = ∑ μ ∈ P.support, P.coeff μ * μ.prod fun i j => u i ^ j := fun u => by
    conv_lhs => rw [P.as_sum, map_sum]
    exact Finset.sum_congr rfl fun _ _ => aeval_monomial ..
  rw [e]
  refine sum_eq_zero_lem_152 (k := k) _ _ _ fun φ => ?_
  have e' : ∀ u : κ → ℂ, aeval u (∑ μ ∈ P.support, monomial μ (φ (P.coeff μ))) = ∑ μ ∈ P.support, φ (P.coeff μ) • μ.prod fun i j => u i ^ j :=
    fun u => by simp only [map_sum, aeval_monomial, Algebra.smul_def]
  rw [← e']
  refine h _ (totalDegree_finsetSum_le fun μ u => (totalDegree_monomial_le _ _).trans ((le_totalDegree u).trans d)) fun b u => ?_
  obtain ⟨b', rfl⟩ := a b u
  have := congrArg (fun t => algebraMap k ℂ (φ t)) ((e _).symm.trans (z _ u))
  simp only [map_sum, map_zero] at this
  rw [e', ← this]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [show (μ.prod fun i j => (algebraMap k ℂ ∘ b') i ^ j) = algebraMap k ℂ (μ.prod fun i j => b' i ^ j) by simp [Finsupp.prod],
    mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, map_mul, Algebra.smul_def, mul_comm]

variable (k) (C : (κ → ℂ) → (κ → ℂ) → Prop)
def core_arithmetic_eq_lem_154 (S : Set (κ → ℂ)) : Set (κ → ℂ) := {y | C y y ∧ ∀ Q : MvPolynomial κ k, (∀ w ∈ S, aeval w Q = 0) → aeval y Q = 0}
structure MatrixLinearNs510 : Prop where
  mvpoly_poly_le_of_submodule_lem : ∀ {w y}, C w y → C y y
  rk : ∀ {w y}, C w y → artinGaloisDef_56 k w ≤ artinGaloisDef_56 k y
  loc : ∀ {w y}, C y y → MatrixLinearNs466 k w y → (∀ h : MvPolynomial κ k, (∀ u, C u u → aeval u h = 0) → aeval w h = 0) → C w w
  tac_step_4 : ∀ (S : Set (κ → ℂ)) {y y'} (h : MvPolynomial κ k), y ∈ core_arithmetic_eq_lem_154 k C S → (∀ w ∈ S, C w w) → C y y' →
    (∀ w ∈ S, ∀ w', C w w' → aeval w' h = 0) → aeval y' h = 0
def MatrixLinearNs1998 (V : Set (κ → ℂ)) : Prop := (∀ w ∈ V, C w w) ∧ core_arithmetic_eq_lem_154 k C V ⊆ V
def SchemesCurvesNs116 (V : Set (κ → ℂ)) : Set (κ → ℂ) := {w | C w w ∧ ∀ y, C w y → y ∈ V}
def CoreArithmeticNs1670 (S : Set (κ → ℂ)) (δ : ℕ) : Set (κ → ℂ) :=
  {w | C w w ∧ ∀ P : MvPolynomial κ k, P.totalDegree ≤ δ → (∀ b ∈ S, aeval b P = 0) → aeval w P = 0}
variable {k C} {V S : Set (κ → ℂ)} {m : ℕ∞} {δ c : ℕ}
theorem polynomial_rings_subset_lem_36 : MatrixLinearNs1998 k C (CoreArithmeticNs1670 k C S δ) := ⟨fun _ h => h.1, fun _ h => ⟨h.1, fun P d z => h.2 P fun _ u => u.2 P d z⟩⟩
theorem artin_galois_le_lem_1308 (i : ℕ) : (SchemesCurvesNs116 C)^[i + 1] V ⊆ (SchemesCurvesNs116 C)^[i] V := by rw [iterate_succ_apply']; exact fun w h => h.2 w h.1
theorem polynomial_rings_iff_lem_210 (i : ℕ) : (SchemesCurvesNs116 C)^[i] V ⊆ V := i.rec subset_rfl fun i h => (artin_galois_le_lem_1308 i).trans h
theorem tot_deg_exists_lem (v : ∀ w ∈ V, C w w) (r : MatrixLinearNs510 k C) (i : ℕ) : ∀ w, w ∈ (SchemesCurvesNs116 C)^[i] V ↔ C w w ∧ ∀ p : Fin (i + 1) → κ → ℂ, p 0 = w →
    (∀ j : Fin i, C (p j.castSucc) (p j.succ)) → p (Fin.last i) ∈ V := by
  induction i with
  | zero => exact fun w => ⟨fun h => ⟨v w h, fun p e _ => by subst e; exact h⟩, fun h => h.2 (fun _ => w) rfl (Fin.elim0 ·)⟩
  | succ i h =>
    rw [iterate_succ_apply']
    refine fun w => and_congr_right fun _ => ⟨fun u p e t => ((h _).1 (u _ (e ▸ t 0))).2 (fun j => p j.succ) rfl fun j => t j.succ,
      fun u y a => (h y).2 ⟨r.mvpoly_poly_le_of_submodule_lem a, fun p e t => u (Fin.cons w p) rfl (Fin.cases (by subst e; exact a) t)⟩⟩
theorem mvpolyPolySumDef_62 (h : w ∈ V) : ∃ q ∈ (vanishingIdeal ℂ V).minimalPrimes, ∀ f ∈ q, aeval w f = 0 :=
  have := RingHom.ker_isPrime (aeval w : MvPolynomial κ ℂ →ₐ[ℂ] ℂ)
  Ideal.exists_minimalPrimes_le (J := RingHom.ker (aeval w : MvPolynomial κ ℂ →ₐ[ℂ] ℂ)) fun _ u => u w h
variable (r : MatrixLinearNs510 k C)
include r
theorem ideal_prime_eq_zero_lem_4 (v : MatrixLinearNs1998 k C V) (i : ℕ) : MatrixLinearNs1998 k C ((SchemesCurvesNs116 C)^[i] V) := i.rec v fun i h => by
  rw [iterate_succ_apply']
  exact ⟨fun _ u => u.1, fun y u => ⟨u.1, fun y' a => h.2 ⟨r.mvpoly_poly_le_of_submodule_lem a, fun Q z => r.tac_step_4 _ Q u (fun _ t => t.1) a fun w t w' b => z _ (t.2 _ b)⟩⟩⟩
variable [Countable k] [Finite κ] (v : MatrixLinearNs1998 k C V) (d : ∀ w ∈ V, artinGaloisDef_56 k w ≤ m)
include v d
theorem top {q} (h : q ∈ (vanishingIdeal ℂ V).minimalPrimes) (u : C w w) (z : ∀ f ∈ q, aeval w f = 0) (l : m ≤ artinGaloisDef_56 k w) :
    w ∈ V ∧ ∀ y, (∀ f ∈ q, aeval y f = 0) → MatrixLinearNs466 k w y := by
  have := h.1.1
  obtain ⟨w₀, g⟩ := gen (q.comap (map (algebraMap k ℂ)))
  have a : ∀ Q : MvPolynomial κ k, (∀ w ∈ V, aeval w Q = 0) → aeval w₀ Q = 0 := fun Q t =>
    (g Q).2 (h.1.2 fun x s => (aeval_map_algebraMap ℂ x Q).trans (t x s))
  have b : ∀ y, (∀ f ∈ q, aeval y f = 0) → MatrixLinearNs466 k w₀ y := fun y t Q s => (aeval_map_algebraMap ℂ y Q).symm.trans (t _ ((g Q).1 s))
  exact ⟨v.2 ⟨u, fun Q t => b w z Q (a Q t)⟩, fun y t Q s => b y t Q (polynomial_rings_eq_lem_2858 (b w z)
    ((d _ (v.2 ⟨r.loc u (b w z) fun Q t => a Q fun x s => t x (v.1 x s), a⟩)).trans l) Q s)⟩
theorem stop (n : (vanishingIdeal ℂ V).minimalPrimes.ncard ≤ c) : ∃ i ≤ c, ∀ w ∈ (SchemesCurvesNs116 C)^[i] V, m ≤ artinGaloisDef_56 k w → w ∈ (SchemesCurvesNs116 C)^[i + 1] V := by
  have f := (vanishingIdeal ℂ V).finite_minimalPrimes_of_isNoetherianRing
  obtain ⟨i, l, h⟩ := artin_galois_exists_of_submodule_lem (f := fun i => {q ∈ (vanishingIdeal ℂ V).minimalPrimes | ∃ w ∈ (SchemesCurvesNs116 C)^[i] V, m ≤ artinGaloisDef_56 k w ∧ ∀ f ∈ q, aeval w f = 0})
    (fun i q u => ⟨u.1, u.2.imp fun _ t => ⟨artin_galois_le_lem_1308 i t.1, t.2⟩⟩) (f.subset (sep_subset _ _)) ((ncard_le_ncard (sep_subset _ _) f).trans n)
  refine ⟨i, l, fun w u t => ?_⟩
  obtain ⟨q, a, b⟩ := mvpolyPolySumDef_62 (polynomial_rings_iff_lem_210 i u)
  obtain ⟨-, w', u', t', b'⟩ := h ⟨a, w, u, t, b⟩
  exact (ideal_prime_eq_zero_lem_4 r v _).2 ⟨v.1 _ (polynomial_rings_iff_lem_210 i u), fun Q z => (top r v d a (v.1 _ (polynomial_rings_iff_lem_210 _ u')) b' t').2 w b Q (z _ u')⟩
theorem drop (st : ∀ w ∈ V, m ≤ artinGaloisDef_56 k w → w ∈ SchemesCurvesNs116 C V) (s : S ⊆ V) (a : ∀ b ∈ S, ∃ b' : κ → k, b = algebraMap k ℂ ∘ b')
    (n : (vanishingIdeal ℂ V).minimalPrimes.ncard ≤ c)
    (g : ∀ q ∈ (vanishingIdeal ℂ V).minimalPrimes, q = Ideal.span {f ∈ q | f.totalDegree ≤ c}) (l : c * c ≤ δ) :
    (∃ Y ⊆ V, (∀ y ∈ Y, ∀ y', C y y' → y' ∈ Y) ∧ ∃ b ∈ S, b ∈ Y) ∨ ∀ w ∈ CoreArithmeticNs1670 k C S δ, artinGaloisDef_56 k w < m := by
  refine or_iff_not_imp_left.2 fun o w u => not_le.1 fun t => o ⟨core_arithmetic_eq_lem_154 k C {w ∈ V | m ≤ artinGaloisDef_56 k w}, fun y h => v.2 ⟨h.1, fun Q z => h.2 Q
    fun x e => z x e.1⟩, fun y h y' e => ⟨r.mvpoly_poly_le_of_submodule_lem e, fun Q z => r.tac_step_4 _ Q h (fun x e => v.1 x e.1) e fun x e x' e' =>
      z x' ⟨(st x e.1 e.2).2 _ e', e.2.trans (r.rk e')⟩⟩, by_contra fun o => ?_⟩
  have f := (vanishingIdeal ℂ V).finite_minimalPrimes_of_isNoetherianRing
  have : ∀ q ∈ f.toFinset, ∃ p : MvPolynomial κ ℂ, p.totalDegree ≤ c ∧ aeval w p ≠ 0 ∧ ∀ b ∈ S, (∀ f ∈ q, aeval b f = 0) → aeval b p = 0 :=
    fun q h => by
      replace h := f.mem_toFinset.1 h
      by_cases z : ∀ f ∈ q, aeval w f = 0
      · have := top r v d h u.1 z t
        exact ⟨1, by simp, by simp, fun b e j => (o ⟨b, e, v.1 _ (s e), fun Q x => this.2 b j Q (x w ⟨this.1, t⟩)⟩).elim⟩
      by_contra! x
      refine z fun p e => (Ideal.span_le (I := RingHom.ker (aeval w : MvPolynomial κ ℂ →ₐ[ℂ] ℂ))).2 (fun p e => by_contra fun j => ?_) ((g q h).le e)
      obtain ⟨b, -, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := x p e.2 j
      exact polynomial_rings_eq_lem_4406 (mvpoly_poly_eq_lem_1986 p e.1)
  choose! p p1 p2 core_arithmetic_ne_zero_lem_70 using this
  refine Finset.prod_ne_zero_iff.2 p2 ((map_prod _ _ _).symm.trans (artin_galois_exists_lem_598 a u.2 _ ((totalDegree_finsetProd _ _).trans
    ((Finset.sum_le_card_nsmul _ _ _ p1).trans ((Nat.mul_le_mul_right c ((ncard_eq_toFinset_card _ f).ge.trans n)).trans l))) fun b e => ?_))
  obtain ⟨q, h, j⟩ := mvpolyPolySumDef_62 (s e)
  exact (map_prod _ _ _).trans (Finset.prod_eq_zero (f.mem_toFinset.2 h) (core_arithmetic_ne_zero_lem_70 q (f.mem_toFinset.2 h) b e j))

end PureShimuraBounds.M.TensorLiouvilleNs172
