import Proofs.IntermediateField.IntermediateFieldValuationDerivation18
import Proofs.Galois.GaloisIntermediateFieldPlaceNeZero
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_10583
open MvPolynomial AuxNs IntermediateField
noncomputable section
variable {k K ι : Type} [Field k] [CharZero k] [Field K] [Algebra k K] {τ t : ℕ}

def AuxNs5301 (v : aux_sym_9762 k K) (D : ι → Derivation k K K) : Prop := ∀ a g, v.aux_sym_10637 g 0 → v.aux_sym_10637 (D a g) 0
theorem AuxNs5301.aux_sym_6549 {v : aux_sym_9762 k K} {D : ι → Derivation k K K} (h : AuxNs5301 v D) {g : K} (hg : v.aux_sym_10637 g 0) : aux_sym_644 v D 0 0 g := by
  intro l
  have hl : v.aux_sym_10637 (aux_sym_1508 D l g) 0 := by
    induction l with
    | nil => simpa [aux_sym_1508] using hg
    | cons a l ih => exact h a _ ih
  rcases v.aux_sym_6017.1 hl with h0 | h0
  · exact Or.inl h0
  · right
    have h1 : (0 : ℝ) ≤ (v.aux_sym_61 (aux_sym_1508 D l g) : ℝ) := by exact_mod_cast h0
    simpa using h1
structure aux_sym_2504 (v : aux_sym_9762 k K) (u : K) (p : Fin t → K) (D : Fin (t + 1) → Derivation k K K) : Prop where
  ord : v.aux_sym_61 u = 1
  ge : ∀ a, v.aux_sym_10637 (p a) 0
  ind : AlgebraicIndependent k fun a => aux_sym_27 v (p a)
  dual : ∀ a b, D a ((Fin.cons u p : Fin (t + 1) → K) b) = if a = b then 1 else 0
theorem local_ring_eq_lem_21 (v : aux_sym_9762 k K) (x : K) (hx : x ∈ aux_sym_8634 v) : aux_sym_27 v x = IsLocalRing.residue _ ⟨x, hx⟩ := by
  unfold aux_sym_27
  split_ifs
  rfl

theorem aux_eq_lem_718 (v : aux_sym_9762 k K) (x y : K) (hx : x ∈ aux_sym_8634 v) (hy : y ∈ aux_sym_8634 v) :
    aux_sym_27 v (x + y) = aux_sym_27 v x + aux_sym_27 v y := by
  rw [local_ring_eq_lem_21 v x hx, local_ring_eq_lem_21 v y hy, local_ring_eq_lem_21 v _ (add_mem hx hy), ← map_add]
  rfl

theorem aux_eq_lem_13836 (v : aux_sym_9762 k K) (x y : K) (hx : x ∈ aux_sym_8634 v) (hy : y ∈ aux_sym_8634 v) :
    aux_sym_27 v (x * y) = aux_sym_27 v x * aux_sym_27 v y := by
  rw [local_ring_eq_lem_21 v x hx, local_ring_eq_lem_21 v y hy, local_ring_eq_lem_21 v _ (mul_mem hx hy), ← map_mul]
  rfl

theorem aux_ne_zero_lem_1025 (v : aux_sym_9762 k K) (x : K) (hx : v.aux_sym_10637 x 0) (h : aux_sym_27 v x ≠ 0) : x ≠ 0 ∧ v.aux_sym_61 x = 0 := by
  have hm : x ∈ aux_sym_8634 v := (v.aux_iff_lem_68).1 hx
  rw [local_ring_eq_lem_21 v x hm] at h
  have hu : IsUnit (⟨x, hm⟩ : aux_sym_8634 v) := by
    by_contra hn
    exact h ((IsLocalRing.residue_eq_zero_iff _).2 ((IsLocalRing.mem_maximalIdeal _).2 hn))
  obtain ⟨w, hw⟩ := hu
  have hwx : ((w : aux_sym_8634 v) : K) = x := by rw [hw]
  have h1 : x * (((w⁻¹ : (aux_sym_8634 v)ˣ) : aux_sym_8634 v) : K) = 1 := by
    rw [← hwx]; exact congrArg Subtype.val w.mul_inv
  have hy : v.val (((w⁻¹ : (aux_sym_8634 v)ˣ) : aux_sym_8634 v) : K) ≤ 1 := (((w⁻¹ : (aux_sym_8634 v)ˣ) : aux_sym_8634 v)).2
  have hx1 : v.val x ≤ 1 := hm
  have aux_sym_1515 : v.val x * v.val (((w⁻¹ : (aux_sym_8634 v)ˣ) : aux_sym_8634 v) : K) = 1 := by rw [← map_mul, h1, map_one]
  have hv1 : v.val x = 1 := by
    apply le_antisymm hx1
    calc (1 : _) = v.val x * v.val (((w⁻¹ : (aux_sym_8634 v)ˣ) : aux_sym_8634 v) : K) := aux_sym_1515.symm
      _ ≤ v.val x * 1 := by gcongr
      _ = v.val x := mul_one _
  refine ⟨fun e => by rw [e, map_zero] at hv1; exact zero_ne_one hv1, ?_⟩
  simp [aux_sym_9762.aux_sym_61, hv1]

theorem aeval_eq_of_mvpoly_lem_16 (v : aux_sym_9762 k K) (p : Fin t → K) (hp : ∀ a, v.aux_sym_10637 (p a) 0) (F : MvPolynomial (Fin t) k) :
    aeval p F ∈ aux_sym_8634 v ∧ aux_sym_27 v (aeval p F) = aeval (fun a => aux_sym_27 v (p a)) F := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    refine ⟨by simpa using aux_sym_5914 v c, ?_⟩
    rw [aeval_C, aeval_C, local_ring_eq_lem_21 v _ (aux_sym_5914 v c)]; rfl
  | add f g hf hg =>
    simp only [map_add]
    exact ⟨add_mem hf.1 hg.1, by rw [aux_eq_lem_718 v _ _ hf.1 hg.1, hf.2, hg.2]⟩
  | mul_X f a hf =>
    have hpa : p a ∈ aux_sym_8634 v := (v.aux_iff_lem_68).1 (hp a)
    simp only [map_mul, aeval_X]
    exact ⟨mul_mem hf.1 hpa, by rw [aux_eq_lem_13836 v _ _ hf.1 hpa, hf.2]⟩

theorem poly_aeval_eq_of_mvpoly_lem_3 (u : K) (p : Fin t → K) (F : MvPolynomial (Fin (t + 1)) k) :
    aeval (Fin.cons u p : Fin (t + 1) → K) F = Polynomial.eval₂ (aeval p).toRingHom u (finSuccEquiv k t F) := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    rw [aeval_C, ← MvPolynomial.algebraMap_eq, (finSuccEquiv k t).commutes, Polynomial.algebraMap_apply,
      Polynomial.eval₂_C]
    simp
  | add f g hf hg => simp only [map_add, Polynomial.eval₂_add, hf, hg]
  | mul_X f i hf =>
    rw [map_mul, map_mul, Polynomial.eval₂_mul, hf, aeval_X]
    congr 1
    induction i using Fin.cases with
    | zero => rw [finSuccEquiv_X_zero, Polynomial.eval₂_X]; rfl
    | succ j => rw [finSuccEquiv_X_succ, Polynomial.eval₂_C]; simp

theorem sum_ne_zero_of_finset_lem (v : aux_sym_9762 k K) (u : K) (hu : v.aux_sym_61 u ≠ 0) (s : Finset ℕ) (hs : s.Nonempty) (a : ℕ → K)
    (ha : ∀ j ∈ s, a j ≠ 0 ∧ v.aux_sym_61 (a j) = 0) : ∑ j ∈ s, a j * u ^ j ≠ 0 := by
  have hu0 : u ≠ 0 := fun e => hu (by rw [e]; simp)
  have aux_sym_1515 : ∀ j ∈ s, v.val (a j * u ^ j) = WithZero.exp (-((j : ℤ) * v.aux_sym_61 u)) := by
    intro j hj
    rw [v.aux_lem_611 (mul_ne_zero (ha j hj).1 (pow_ne_zero _ hu0)), v.aux_lem_136 (ha j hj).1 (pow_ne_zero _ hu0),
      (ha j hj).2, aux_sym_9762.aux_lem_108, zero_add]
  obtain ⟨m, hm, aux_sym_2099⟩ := Finset.exists_min_image s (fun j : ℕ => (j : ℤ) * v.aux_sym_61 u) hs
  have hlt : ∀ j ∈ s.erase m, v.val (a j * u ^ j) < v.val (a m * u ^ m) := by
    intro j hj
    obtain ⟨hjm, hjs⟩ := Finset.mem_erase.1 hj
    rw [aux_sym_1515 j hjs, aux_sym_1515 m hm, WithZero.exp_lt_exp]
    have h1 := aux_sym_2099 j hjs
    have h2 : (m : ℤ) * v.aux_sym_61 u ≠ (j : ℤ) * v.aux_sym_61 u := by
      intro e
      exact hjm (by exact_mod_cast (mul_right_cancel₀ hu e).symm)
    omega
  have aux_sym_8036 : v.val (a m * u ^ m) ≠ 0 := by rw [aux_sym_1515 m hm]; exact WithZero.exp_ne_zero
  rw [← Finset.add_sum_erase s _ hm]
  intro e
  have := Valuation.map_add_eq_of_lt_left v.val (Valuation.map_sum_lt v.val aux_sym_8036 hlt)
  rw [e, map_zero] at this
  exact aux_sym_8036 this.symm

theorem aux_lem_30879 (ht : Algebra.trdeg k K = (t + 1 : ℕ)) {v : aux_sym_9762 k K} {u : K} {p : Fin t → K} (hu : v.aux_sym_61 u ≠ 0)
    (hp : ∀ a, v.aux_sym_10637 (p a) 0) (hi : AlgebraicIndependent k fun a => aux_sym_27 v (p a)) :
    IsTranscendenceBasis k (Fin.cons u p : Fin (t + 1) → K) := by
  have hind : AlgebraicIndependent k (Fin.cons u p : Fin (t + 1) → K) := by
    rw [algebraicIndependent_iff]
    intro F hF
    by_contra aux_sym_8036
    have hG : finSuccEquiv k t F ≠ 0 := by
      intro e; exact aux_sym_8036 ((finSuccEquiv k t).injective (by rw [e, map_zero]))
    rw [poly_aeval_eq_of_mvpoly_lem_3 u p F, Polynomial.eval₂_eq_sum, Polynomial.sum_def] at hF
    refine sum_ne_zero_of_finset_lem v u hu _ (Polynomial.support_nonempty.2 hG) _ (fun j hj => ?_) hF
    have hc : (finSuccEquiv k t F).coeff j ≠ 0 := Polynomial.mem_support_iff.1 hj
    obtain ⟨hm, hr⟩ := aeval_eq_of_mvpoly_lem_16 v p hp ((finSuccEquiv k t F).coeff j)
    refine aux_ne_zero_lem_1025 v _ ((v.aux_iff_lem_68).2 hm) ?_
    show aux_sym_27 v (aeval p ((finSuccEquiv k t F).coeff j)) ≠ 0
    rw [hr]
    intro e
    exact hc ((algebraicIndependent_iff.1 hi) _ e)
  refine hind.isTranscendenceBasis_of_trdeg_le (by rw [ht]; exact Cardinal.natCast_lt_aleph0) ?_
  rw [ht]; simp
theorem eval_sum_eq_of_derivation_lem_2 (D : Derivation k K K) (f : Polynomial K) (x : K) :
    D (f.eval x) = (f.sum fun i a => x ^ i * D a) + f.derivative.eval x * D x := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    rw [Polynomial.eval_add, map_add, hf, hg, Polynomial.sum_add_index _ _ _ (fun i => by simp)
      (fun i a b => by rw [map_add, mul_add]), Polynomial.derivative_add, Polynomial.eval_add]
    ring
  | monomial n a =>
    rw [Polynomial.eval_monomial, Polynomial.sum_monomial_index _ _ (by simp), Polynomial.derivative_monomial,
      Polynomial.eval_monomial, Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul]
    ring

theorem of_derivation_lem_223 (v : aux_sym_9762 k K) (u : K) (p : Fin t → K) (D : Fin (t + 1) → Derivation k K K)
    (h : aux_sym_2504 v u p D) (x : K) (hx : x ∈ Algebra.adjoin k (Set.range (Fin.cons u p : Fin (t + 1) → K))) :
    v.aux_sym_10637 x 0 ∧ ∀ a, v.aux_sym_10637 (D a x) 0 := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨b, rfl⟩ := hx
    refine ⟨?_, fun a => ?_⟩
    · cases b using Fin.cases with
      | zero => exact v.aux_sym_6017.2 (Or.inr (by rw [Fin.cons_zero, h.ord]; norm_num))
      | succ i => rw [Fin.cons_succ]; exact h.ge i
    · rw [h.dual a b]
      split_ifs
      · exact v.aux_sym_6020
      · exact v.aux_sym_9741 0
  | algebraMap r => exact ⟨v.aux_sym_1816 r, fun a => by rw [Derivation.map_algebraMap]; exact v.aux_sym_9741 0⟩
  | add x y _ _ hx hy => exact ⟨hx.1.add hy.1, fun a => by rw [map_add]; exact (hx.2 a).add (hy.2 a)⟩
  | mul x y _ _ hx hy =>
    refine ⟨by simpa using hx.1.mul hy.1, fun a => ?_⟩
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact (by simpa using hx.1.mul (hy.2 a) : v.aux_sym_10637 (x * D a y) 0).add (by simpa using hy.1.mul (hx.2 a))

theorem local_ring_iff_lem_2 (v : aux_sym_9762 k K) (y : K) (hy : y ∈ aux_sym_8634 v) :
    IsLocalRing.residue (aux_sym_8634 v) ⟨y, hy⟩ = 0 ↔ v.val y < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  exact ((Valuation.isEquiv_valuation_valuationSubring v.val).lt_one_iff_lt_one).symm

theorem aux_mem_lem_1833 (v : aux_sym_9762 k K) (y : K) (hy : v.aux_sym_10637 y 0) : y ∈ aux_sym_8634 v :=
  (Valuation.mem_valuationSubring_iff _ _).2 (v.aux_iff_lem_68.1 hy)

theorem aux_eq_lem_16102 (v : aux_sym_9762 k K) (a b : K) (ha : v.aux_sym_10637 a 0) (hb : v.aux_sym_10637 b 0) :
    aux_sym_27 v (a + b) = aux_sym_27 v a + aux_sym_27 v b := by
  have ha' := aux_mem_lem_1833 v a ha
  have hb' := aux_mem_lem_1833 v b hb
  simp only [aux_sym_27, ha', hb', add_mem ha' hb', ↓reduceDIte]
  rw [← map_add]; rfl

theorem aux_eq_lem_13600 (v : aux_sym_9762 k K) (a b : K) (ha : v.aux_sym_10637 a 0) (hb : v.aux_sym_10637 b 0) :
    aux_sym_27 v (a * b) = aux_sym_27 v a * aux_sym_27 v b := by
  have ha' := aux_mem_lem_1833 v a ha
  have hb' := aux_mem_lem_1833 v b hb
  simp only [aux_sym_27, ha', hb', mul_mem ha' hb', ↓reduceDIte]
  rw [← map_mul]; rfl

theorem alg_hom_eq_lem_344 (v : aux_sym_9762 k K) (c : k) : aux_sym_27 v (algebraMap k K c) = algebraMap k (AuxNs451 v) c := by
  simp only [aux_sym_27, aux_sym_5914 v c, ↓reduceDIte]; rfl

theorem mvpoly_aeval_eq_lem_116 (v : aux_sym_9762 k K) (p : Fin t → K) (hp : ∀ a, v.aux_sym_10637 (p a) 0)
    (c : MvPolynomial (Fin t) k) :
    v.aux_sym_10637 (MvPolynomial.aeval p c) 0 ∧ aux_sym_27 v (MvPolynomial.aeval p c) = MvPolynomial.aeval (fun a => aux_sym_27 v (p a)) c := by
  induction c using MvPolynomial.induction_on with
  | C a => exact ⟨by simpa using v.aux_sym_1816 a, by simpa using alg_hom_eq_lem_344 v a⟩
  | add f g hf hg =>
    refine ⟨by simpa using hf.1.add hg.1, ?_⟩
    simp only [map_add]
    rw [aux_eq_lem_16102 v _ _ hf.1 hg.1, hf.2, hg.2]
  | mul_X f i hf =>
    refine ⟨by simpa using hf.1.mul (hp i), ?_⟩
    simp only [map_mul, MvPolynomial.aeval_X]
    rw [aux_eq_lem_13600 v _ _ hf.1 (hp i), hf.2]

theorem aux_iff_lem_974 (v : aux_sym_9762 k K) (y : K) (hy : v.aux_sym_10637 y 0) : v.aux_sym_10637 y 1 ↔ aux_sym_27 v y = 0 := by
  have hy' := aux_mem_lem_1833 v y hy
  rw [v.aux_iff_lem_631]
  simp only [aux_sym_27, hy', ↓reduceDIte]
  rw [local_ring_iff_lem_2]

theorem mvpoly_aeval_of_poly_lem_6 (v : aux_sym_9762 k K) (p : Fin t → K) (hp : ∀ a, v.aux_sym_10637 (p a) 0)
    (G : Polynomial (MvPolynomial (Fin t) k)) (x : K) (hx : v.aux_sym_10637 x 0) :
    v.aux_sym_10637 ((G.map (MvPolynomial.aeval p).toRingHom).eval x) 0 ∧
      aux_sym_27 v ((G.map (MvPolynomial.aeval p).toRingHom).eval x) =
        G.eval₂ (MvPolynomial.aeval fun a => aux_sym_27 v (p a)).toRingHom (aux_sym_27 v x) := by
  induction G using Polynomial.induction_on' with
  | add f g hf hg =>
    simp only [Polynomial.map_add, Polynomial.eval_add, Polynomial.eval₂_add]
    refine ⟨hf.1.add hg.1, ?_⟩
    rw [aux_eq_lem_16102 v _ _ hf.1 hg.1, hf.2, hg.2]
  | monomial n c =>
    have hc := mvpoly_aeval_eq_lem_116 v p hp c
    simp only [Polynomial.map_monomial, Polynomial.eval_monomial, Polynomial.eval₂_monomial]
    have hxn : v.aux_sym_10637 (x ^ n) 0 := by simpa using hx.pow n
    refine ⟨by simpa using hc.1.mul hxn, ?_⟩
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [aux_eq_lem_13600 v _ _ hc.1 hxn]
    rw [hc.2]
    congr 1
    induction n with
    | zero => simpa using (alg_hom_eq_lem_344 v 1)
    | succ m ih =>
      have hm : v.aux_sym_10637 (x ^ m) 0 := by simpa using hx.pow m
      rw [pow_succ, aux_eq_lem_13600 v _ _ hm hx, ih hm, pow_succ]

theorem poly_eval_ne_zero_of_ring_hom_lem_2 {A L : Type} [CommRing A] [IsDomain A] [CharZero A] [Field L] (ψ : A →+* L)
    (hψ : Function.Injective ψ) (y : L) (G : Polynomial A) (hG : G ≠ 0) (h0 : G.eval₂ ψ y = 0) :
    ∃ G' : Polynomial A, G'.eval₂ ψ y = 0 ∧ G'.derivative.eval₂ ψ y ≠ 0 := by
  classical
  have hex : ∃ n, ∃ F : Polynomial A, F ≠ 0 ∧ F.eval₂ ψ y = 0 ∧ F.natDegree = n := ⟨_, G, hG, h0, rfl⟩
  obtain ⟨F, hF0, h_step_16711, hFn⟩ := Nat.find_spec hex
  refine ⟨F, h_step_16711, fun hd => ?_⟩
  by_cases hn : F.natDegree = 0
  · rw [Polynomial.eq_C_of_natDegree_eq_zero hn, Polynomial.eval₂_C] at h_step_16711
    apply hF0
    rw [Polynomial.eq_C_of_natDegree_eq_zero hn, hψ (h_step_16711.trans (map_zero ψ).symm), map_zero]
  · have aux_sym_6653 : Polynomial.derivative F ≠ 0 := fun e => hn (Polynomial.derivative_eq_zero.1 e)
    have hlt := Polynomial.natDegree_derivative_lt hn
    have := Nat.find_min' hex ⟨_, aux_sym_6653, hd, rfl⟩
    omega

theorem aux_eq_lem_318 {L : Type} [Field L] [Algebra k L] (y : Fin t → L) (hy : AlgebraicIndependent k y) :
    Algebra.trdeg k (adjoin k (Set.range y)) = t := by
  rw [← hy.aevalEquivField.trdeg_eq]
  rw [← trdeg_add_eq k (MvPolynomial (Fin t) k) (A := FractionRing (MvPolynomial (Fin t) k))]
  have : Algebra.IsAlgebraic (MvPolynomial (Fin t) k) (FractionRing (MvPolynomial (Fin t) k)) :=
    IsLocalization.isAlgebraic (S := FractionRing (MvPolynomial (Fin t) k)) (nonZeroDivisors _)
  rw [trdeg_eq_zero (R := MvPolynomial (Fin t) k) (A := FractionRing (MvPolynomial (Fin t) k))]
  simp

theorem aux_lem_23325 [Fintype ι] [Algebra.EssFiniteType k K] (x : ι → K) (hx : IsTranscendenceBasis k x) :
    FiniteDimensional (adjoin k (Set.range x)) K := by
  set E := adjoin k (Set.range x)
  have halg : Algebra.IsAlgebraic E K := hx.isAlgebraic_field
  obtain ⟨S, hS⟩ := IntermediateField.fg_top k K
  have hfin : FiniteDimensional E (IntermediateField.adjoin E (S : Set K)) :=
    IntermediateField.finiteDimensional_adjoin fun y _ => (Algebra.IsAlgebraic.isAlgebraic y).isIntegral
  have htop : IntermediateField.adjoin E (S : Set K) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hy : y ∈ (⊤ : IntermediateField k K) := trivial
    rw [← hS] at hy
    have hle : IntermediateField.adjoin k (S : Set K) ≤
        (IntermediateField.adjoin E (S : Set K)).restrictScalars k := by
      rw [IntermediateField.adjoin_le_iff]
      intro z hz
      exact IntermediateField.subset_adjoin E _ hz
    exact hle hy
  have h2 : FiniteDimensional E (⊤ : IntermediateField E K) := htop ▸ hfin
  exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional

theorem of_derivation_lem_210 (ht : Algebra.trdeg k K = (t + 1 : ℕ)) (v : aux_sym_9762 k K) (u : K) (p : Fin t → K)
    (D : Fin (t + 1) → Derivation k K K) (h : aux_sym_2504 v u p D) : auxDef_10997 (Fin.cons u p : Fin (t + 1) → K) v := by
  have hu0 : v.aux_sym_10637 u 0 := v.aux_sym_6017.2 (Or.inr (by rw [h.ord]; norm_num))
  have hu1 : v.aux_sym_10637 u 1 := v.aux_sym_6017.2 (Or.inr (by rw [h.ord]))
  have h_step_23599 : aux_sym_27 v u = 0 := (aux_iff_lem_974 v u hu0).1 hu1
  refine ⟨?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun a => ?_) i
    · simpa using hu0
    · simpa using h.ge a
  · have hrange : Set.range (fun i => aux_sym_27 v ((Fin.cons u p : Fin (t + 1) → K) i)) =
        insert 0 (Set.range fun a => aux_sym_27 v (p a)) := by
      ext z
      simp [Fin.exists_fin_succ, h_step_23599, eq_comm]
    have hadj : adjoin k (insert (0 : AuxNs451 v) (Set.range fun a => aux_sym_27 v (p a))) =
        adjoin k (Set.range fun a => aux_sym_27 v (p a)) := by
      apply le_antisymm
      · rw [adjoin_le_iff]
        intro z hz
        rcases hz with rfl | hz
        · exact zero_mem _
        · exact subset_adjoin _ _ hz
      · exact adjoin.mono _ _ _ (Set.subset_insert _ _)
    unfold aux_sym_79
    rw [hrange, hadj, aux_eq_lem_318 _ h.ind, ht]
    norm_cast

theorem exists_of_derivation_lem_3 [Algebra.EssFiniteType k K] (ht : Algebra.trdeg k K = (t + 1 : ℕ)) (v : aux_sym_9762 k K)
    (u : K) (p : Fin t → K) (D : Fin (t + 1) → Derivation k K K) (h : aux_sym_2504 v u p D) :
    ∃ c : ℕ, ∀ a g, v.aux_sym_10637 g 0 → v.aux_sym_10637 (D a g) (-(c : ℤ)) := by
  have hb := aux_lem_30879 ht (v := v) (by rw [h.ord]; exact one_ne_zero) h.ge h.ind
  have := aux_lem_23325 (Fin.cons u p : Fin (t + 1) → K) hb
  have hH := of_derivation_lem_210 ht v u p D h
  obtain ⟨Z, aux_sym_5944⟩ := submodule_finset_iff_lem (k := k) (Fin.cons u p : Fin (t + 1) → K)
  set c : ℕ := Z.sup fun z => (v.aux_sym_61 z).natAbs + Finset.univ.sup fun a => (v.aux_sym_61 (D a z)).natAbs with h_step_47321
  have hz : ∀ z ∈ Z, v.aux_sym_10637 z (-(c : ℤ)) ∧ ∀ a, v.aux_sym_10637 (D a z) (-(c : ℤ)) := by
    intro z h_step_1294
    have h1 : (v.aux_sym_61 z).natAbs + (Finset.univ.sup fun a => (v.aux_sym_61 (D a z)).natAbs) ≤ c :=
      Finset.le_sup (f := fun z => (v.aux_sym_61 z).natAbs + Finset.univ.sup fun a => (v.aux_sym_61 (D a z)).natAbs) h_step_1294
    refine ⟨(v.aux_lem_9524 z).mono ?_, fun a => (v.aux_lem_9524 (D a z)).mono ?_⟩
    · have := @Int.le_natAbs (-(v.aux_sym_61 z)); rw [Int.natAbs_neg] at this
      omega
    · have h2 : (v.aux_sym_61 (D a z)).natAbs ≤ Finset.univ.sup fun a => (v.aux_sym_61 (D a z)).natAbs :=
        Finset.le_sup (f := fun a => (v.aux_sym_61 (D a z)).natAbs) (Finset.mem_univ a)
      have := @Int.le_natAbs (-(v.aux_sym_61 (D a z))); rw [Int.natAbs_neg] at this
      omega
  have hint : ∀ g, IsIntegral (Algebra.adjoin k (Set.range (Fin.cons u p : Fin (t + 1) → K))) g →
      ∀ a, v.aux_sym_10637 (D a g) (-(c : ℤ)) := by
    intro g hg a
    obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.1 ((aux_sym_5944 g).1 hg)
    rw [← hf, map_sum]
    refine aux_sym_9762.aux_sym_10637.aux_sym_39 fun z h_step_1294 => ?_
    have hr := of_derivation_lem_223 v u p D h (f z : K) (f z).2
    rw [Subalgebra.smul_def, smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have e1 := hr.1.mul ((hz z h_step_1294).2 a)
    have e2 := (hz z h_step_1294).1.mul (hr.2 a)
    simp only [zero_add, add_zero] at e1 e2
    exact e1.add e2
  refine ⟨c, fun a g hg => ?_⟩
  obtain ⟨s, hs1, hsi, h_step_2042⟩ := aux_eq_lem_3036 (Fin.cons u p : Fin (t + 1) → K) hH hg
  have hs0 : s ≠ 0 := by
    intro e; rw [e, map_zero] at hs1; exact zero_ne_one hs1
  have hsg := hint _ h_step_2042 a
  have h_step_33768 := hint _ hsi a
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hsg
  have aux_sym_7858 : v.aux_sym_10637 (s * D a g) (0 + -(c : ℤ)) := by
    have : s * D a g = (s * D a g + g * D a s) - g * D a s := by ring
    rw [this, zero_add]
    have aux_sym_755 := hg.mul h_step_33768
    rw [zero_add] at aux_sym_755
    exact hsg.aux_sym_60 aux_sym_755
  refine aux_sym_9762.aux_sym_10637.aux_lem_43 aux_sym_7858 ?_
  rw [zero_add, v.aux_iff_lem_631, hs1]
  exact lt_irrefl 1

theorem aux_mem_lem_1311 (v : aux_sym_9762 k K) (x : K) (hx : v.aux_sym_10637 x 0) : x ∈ aux_sym_8634 v := by
  rw [aux_sym_9762.aux_iff_lem_68] at hx
  exact (Valuation.mem_valuationSubring_iff _ _).2 hx

theorem local_ring_eq_lem_25 (v : aux_sym_9762 k K) (x : K) (hx : x ∈ aux_sym_8634 v) :
    aux_sym_27 v x = IsLocalRing.residue (aux_sym_8634 v) ⟨x, hx⟩ := by
  simp [aux_sym_27, hx]

theorem mvpoly_poly_ne_zero_of_derivation_lem_2 [Algebra.EssFiniteType k K] (ht : Algebra.trdeg k K = (t + 1 : ℕ)) (v : aux_sym_9762 k K)
    (u : K) (p : Fin t → K) (D : Fin (t + 1) → Derivation k K K) (h : aux_sym_2504 v u p D) (x : K) (hx : v.aux_sym_10637 x 0) :
    ∃ G : Polynomial (MvPolynomial (Fin t) k), G ≠ 0 ∧
      G.eval₂ (MvPolynomial.aeval fun a => aux_sym_27 v (p a)).toRingHom (aux_sym_27 v x) = 0 := by
  set T : Fin (t + 1) → K := Fin.cons u p with hT
  have hu1 : v.aux_sym_10637 u 1 := (v.aux_sym_6017.2 (Or.inr (by rw [h.ord])))
  have hb : IsTranscendenceBasis k T := aux_lem_30879 ht (by rw [h.ord]; exact one_ne_zero) h.ge h.ind
  have := aux_lem_23325 T hb
  have hH := of_derivation_lem_210 ht v u p D h
  set ψ : MvPolynomial (Fin t) k →ₐ[k] AuxNs451 v := MvPolynomial.aeval fun a => aux_sym_27 v (p a) with hψ
  have hinj : Function.Injective ψ := (algebraicIndependent_iff_injective_aeval).1 h.ind
  set A := Algebra.adjoin k (Set.range T) with hA
  have h_step_3252 : ∀ a ∈ A, v.aux_sym_10637 a 0 := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [hT] using hu1.mono (by norm_num)
      · simpa [hT] using h.ge j
    | algebraMap c => exact v.aux_sym_1816 c
    | add a b _ _ ha hb => exact ha.add hb
    | mul a b _ _ ha hb => simpa using ha.mul hb

  have hmem : ∀ a : A, (a : K) ∈ aux_sym_8634 v := fun a => aux_mem_lem_1311 v a (h_step_3252 a a.2)
  let f : A →+* aux_sym_8634 v := (A.val.toRingHom).codRestrict (aux_sym_8634 v) hmem
  let ρ : A →+* AuxNs451 v := (IsLocalRing.residue (aux_sym_8634 v)).comp f
  have hρ : ∀ a : A, ρ a = aux_sym_27 v a := fun a => (local_ring_eq_lem_25 v a (hmem a)).symm
  have hrange : ∀ a : A, ρ a ∈ ψ.range := by
    rintro ⟨a, ha⟩
    rw [hρ]
    induction ha using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      refine Fin.cases ?_ (fun j => ?_) i
      · have : aux_sym_27 v u = 0 := (aux_iff_lem_974 v u (hu1.mono (by norm_num))).1 hu1
        simp [hT, this]
      · exact ⟨MvPolynomial.X j, by simp [hψ, hT]⟩
    | algebraMap c =>
      refine ⟨MvPolynomial.C c, ?_⟩
      rw [local_ring_eq_lem_25 v _ (aux_sym_5914 v c)]
      simp [hψ]
      rfl
    | add a b ha' hb' ha hb =>
      have e : aux_sym_27 v (a + b) = aux_sym_27 v a + aux_sym_27 v b := by
        rw [local_ring_eq_lem_25 v _ (aux_mem_lem_1311 v _ (h_step_3252 _ (A.add_mem ha' hb'))),
          local_ring_eq_lem_25 v a (aux_mem_lem_1311 v _ (h_step_3252 _ ha')),
          local_ring_eq_lem_25 v b (aux_mem_lem_1311 v _ (h_step_3252 _ hb')), ← map_add]
        rfl
      rw [e]; exact ψ.range.add_mem ha hb
    | mul a b ha' hb' ha hb =>
      have e : aux_sym_27 v (a * b) = aux_sym_27 v a * aux_sym_27 v b := by
        rw [local_ring_eq_lem_25 v _ (aux_mem_lem_1311 v _ (h_step_3252 _ (A.mul_mem ha' hb'))),
          local_ring_eq_lem_25 v a (aux_mem_lem_1311 v _ (h_step_3252 _ ha')),
          local_ring_eq_lem_25 v b (aux_mem_lem_1311 v _ (h_step_3252 _ hb')), ← map_mul]
        rfl
      rw [e]; exact ψ.range.mul_mem ha hb

  let ρ' : A →+* ψ.range := ρ.codRestrict ψ.range hrange
  have hint : ∀ z, v.aux_sym_10637 z 0 → IsIntegral A z → IsIntegral ψ.range (aux_sym_27 v z) := by
    intro z hz ⟨P, h_step_1237, hP⟩
    have h_step_9658 := aux_mem_lem_1311 v z hz
    refine ⟨P.map ρ', h_step_1237.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have e1 : (algebraMap ψ.range (AuxNs451 v)).comp ρ' = (IsLocalRing.residue (aux_sym_8634 v)).comp f := by
      ext a; rfl
    have e2 : P.eval₂ f ⟨z, h_step_9658⟩ = 0 := by
      apply Subtype.ext
      have := Polynomial.hom_eval₂ P f (SubringClass.subtype (aux_sym_8634 v)) ⟨z, h_step_9658⟩
      simp only [SubringClass.coe_subtype] at this
      have aux_sym_7858 : (SubringClass.subtype (aux_sym_8634 v)).comp f = algebraMap A K := by ext a; rfl
      rw [this, aux_sym_7858, hP]
      rfl
    rw [e1, local_ring_eq_lem_25 v z h_step_9658, ← Polynomial.hom_eval₂, e2, map_zero]
  obtain ⟨s, hs1, hsi, h_step_16878⟩ := aux_eq_lem_3036 T hH hx
  have hs0 : v.aux_sym_10637 s 0 := v.aux_iff_lem_68.2 (le_of_eq hs1)
  have h_step_5776 : v.aux_sym_10637 (s * x) 0 := by simpa using hs0.mul hx
  have hrs : aux_sym_27 v s ≠ 0 := by
    intro e
    have h1 := (aux_iff_lem_974 v s hs0).2 e
    rw [v.aux_iff_lem_631, hs1] at h1
    exact lt_irrefl _ h1
  have hmul : aux_sym_27 v (s * x) = aux_sym_27 v s * aux_sym_27 v x := by
    rw [local_ring_eq_lem_25 v _ (aux_mem_lem_1311 v _ h_step_5776), local_ring_eq_lem_25 v s (aux_mem_lem_1311 v _ hs0),
      local_ring_eq_lem_25 v x (aux_mem_lem_1311 v _ hx), ← map_mul]
    rfl
  have halg : IsAlgebraic ψ.range (aux_sym_27 v x) :=
    IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero hrs) (hint s hs0 hsi).isAlgebraic
      (hmul ▸ (hint _ h_step_5776 h_step_16878).isAlgebraic)
  obtain ⟨G, h_step_41509, h_step_23409⟩ := halg
  let e := AlgEquiv.ofInjective ψ hinj
  refine ⟨G.map e.symm.toAlgHom.toRingHom, (Polynomial.map_ne_zero_iff e.symm.injective).2 h_step_41509, ?_⟩
  rw [Polynomial.eval₂_map]
  have aux_sym_755 : ψ.toRingHom.comp e.symm.toAlgHom.toRingHom = algebraMap ψ.range (AuxNs451 v) := by
    ext w
    show ψ (e.symm w) = (w : AuxNs451 v)
    rw [← AlgEquiv.ofInjective_apply ψ hinj, AlgEquiv.apply_symm_apply]
  rw [aux_sym_755, ← Polynomial.aeval_def, h_step_23409]

theorem poly_coeff_mem_of_derivation_lem [Algebra.EssFiniteType k K] (ht : Algebra.trdeg k K = (t + 1 : ℕ)) (v : aux_sym_9762 k K)
    (u : K) (p : Fin t → K) (D : Fin (t + 1) → Derivation k K K) (h : aux_sym_2504 v u p D) (x : K) (hx : v.aux_sym_10637 x 0) :
    ∃ f : Polynomial K, (∀ i, f.coeff i ∈ Algebra.adjoin k (Set.range p)) ∧ v.aux_sym_10637 (f.eval x) 1 ∧
      ¬ v.aux_sym_10637 (f.derivative.eval x) 1 := by
  obtain ⟨G, hG, h_step_41509⟩ := mvpoly_poly_ne_zero_of_derivation_lem_2 ht v u p D h x hx
  have hinj : Function.Injective (MvPolynomial.aeval fun a => aux_sym_27 v (p a) : MvPolynomial (Fin t) k →ₐ[k] AuxNs451 v) :=
    algebraicIndependent_iff_injective_aeval.1 h.ind
  obtain ⟨G', h1, h2⟩ := poly_eval_ne_zero_of_ring_hom_lem_2 (MvPolynomial.aeval fun a => aux_sym_27 v (p a)).toRingHom hinj _ G hG h_step_41509
  refine ⟨G'.map (MvPolynomial.aeval p).toRingHom, fun i => ?_, ?_, ?_⟩
  · rw [Polynomial.coeff_map, Algebra.adjoin_range_eq_range_aeval]
    exact ⟨_, rfl⟩
  · obtain ⟨e1, e2⟩ := mvpoly_aeval_of_poly_lem_6 v p h.ge G' x hx
    exact (aux_iff_lem_974 v _ e1).2 (e2.trans h1)
  · rw [Polynomial.derivative_map]
    obtain ⟨e1, e2⟩ := mvpoly_aeval_of_poly_lem_6 v p h.ge (Polynomial.derivative G') x hx
    rw [aux_iff_lem_974 v _ e1, e2]
    exact h2

theorem aux_sym_2408 (v : aux_sym_9762 k K) (u : K) (p : Fin t → K) (D : Fin (t + 1) → Derivation k K K)
    (h : aux_sym_2504 v u p D) (hres : ∀ x, v.aux_sym_10637 x 0 → ∃ f : Polynomial K, (∀ i, f.coeff i ∈ Algebra.adjoin k (Set.range p)) ∧
      v.aux_sym_10637 (f.eval x) 1 ∧ ¬ v.aux_sym_10637 (f.derivative.eval x) 1) (c : ℕ)
    (hc : ∀ a g, v.aux_sym_10637 g 0 → v.aux_sym_10637 (D a g) (-((c + 1 : ℕ) : ℤ))) : ∀ a g, v.aux_sym_10637 g 0 → v.aux_sym_10637 (D a g) (-(c : ℤ)) := by
  intro a x hx
  obtain ⟨f, h_step_36023, h1, h2⟩ := hres x hx
  have hu0 : u ≠ 0 := fun e => by have := h.ord; rw [e, v.aux_sym_210] at this; exact zero_ne_one this
  have h_step_23452 : ∀ i, v.aux_sym_10637 (D a (f.coeff i)) 0 := fun i =>
    (of_derivation_lem_223 v u p D h _ (Algebra.adjoin_mono (by
      rintro _ ⟨j, rfl⟩; exact ⟨j.succ, Fin.cons_succ _ _ _⟩) (h_step_36023 i))).2 a
  set y := f.eval x / u with hy
  have hfy : f.eval x = u * y := by rw [hy, mul_div_cancel₀ _ hu0]
  have hy0 : v.aux_sym_10637 y 0 := by
    refine aux_sym_9762.aux_sym_10637.aux_lem_43 (m := 1) (n := 0) (by rw [← hfy]; simpa using h1) ?_
    rw [v.aux_iff_lem_29 hu0, h.ord]; norm_num
  have hS : v.aux_sym_10637 (f.sum fun i b => x ^ i * D a b) 0 := by
    refine aux_sym_9762.aux_sym_10637.aux_sym_39 fun i _ => ?_
    simpa using (by simpa using hx.pow i : v.aux_sym_10637 (x ^ i) 0).mul (h_step_23452 i)
  have h_step_32482 : v.aux_sym_10637 (D a u) 0 := by
    have := h.dual a 0
    rw [Fin.cons_zero] at this
    rw [this]; split_ifs
    · exact v.aux_sym_6020
    · exact v.aux_sym_9741 0
  have hDf : v.aux_sym_10637 (D a (f.eval x)) (-(c : ℤ)) := by
    rw [hfy, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    refine aux_sym_9762.aux_sym_10637.add ?_ ((by simpa using hy0.mul h_step_32482 : v.aux_sym_10637 (y * D a u) 0).mono (by omega))
    have := (v.aux_lem_9524 u).mul (hc a y hy0)
    rw [h.ord] at this
    exact this.mono (by push_cast; omega)
  have aux_sym_8200 : v.aux_sym_10637 (f.derivative.eval x * D a x) (0 + -(c : ℤ)) := by
    have e : f.derivative.eval x * D a x = D a (f.eval x) - f.sum fun i b => x ^ i * D a b := by
      rw [eval_sum_eq_of_derivation_lem_2]; ring
    rw [e, zero_add]
    exact hDf.aux_sym_60 (hS.mono (by omega))
  exact aux_sym_9762.aux_sym_10637.aux_lem_43 aux_sym_8200 (by simpa using h2)

theorem aux_sym_2504.aux_sym_10934 [Algebra.EssFiniteType k K] (ht : Algebra.trdeg k K = (t + 1 : ℕ)) {v : aux_sym_9762 k K} {u : K}
    {p : Fin t → K} {D} (h : aux_sym_2504 v u p D) : AuxNs5301 v D := by
  obtain ⟨c, hc⟩ := exists_of_derivation_lem_3 ht v u p D h
  have hres := poly_coeff_mem_of_derivation_lem ht v u p D h
  have key : ∀ n : ℕ, (∀ a g, v.aux_sym_10637 g 0 → v.aux_sym_10637 (D a g) (-(n : ℤ))) → AuxNs5301 v D := by
    intro n
    induction n with
    | zero => intro hn a g hg; simpa using hn a g hg
    | succ n ih => intro hn; exact ih (aux_sym_2408 v u p D h hres n hn)
  exact key c hc
theorem eq_of_derivation_lem_362 (V : Derivation k K K) (u : K) (hu : u ≠ 0) (h_step_22935 : V u = 1) (n : ℤ) :
    V (u ^ n) = (n : K) * u ^ (n - 1) := by
  cases n with
  | ofNat m =>
    cases m with
    | zero => simp
    | succ m =>
      rw [Int.ofNat_eq_natCast, zpow_natCast, Derivation.leibniz_pow, h_step_22935]
      have : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℕ) := by omega
      rw [this, zpow_natCast]
      simp [nsmul_eq_mul]
  | negSucc m =>
    have : Int.negSucc m - 1 = Int.negSucc (m + 1) := by omega
    rw [this, zpow_negSucc, zpow_negSucc, Derivation.leibniz_inv, Derivation.leibniz_pow, h_step_22935]
    simp only [smul_eq_mul, nsmul_eq_mul, mul_one, Int.cast_negSucc]
    have hm : u ^ (m + 1) ≠ 0 := pow_ne_zero _ hu
    field_simp
    push_cast
    ring

theorem aux_ne_zero_lem_294 (v : aux_sym_9762 k K) (a b : K) (ha : a ≠ 0) (ha0 : v.aux_sym_61 a = 0) (hb : v.aux_sym_10637 b 1) :
    a + b ≠ 0 ∧ v.aux_sym_61 (a + b) = 0 := by
  have h1 : ¬ v.aux_sym_10637 (a + b) 1 := by
    intro h
    have := h.aux_sym_60 hb
    rw [add_sub_cancel_right, v.aux_iff_lem_29 ha] at this
    omega
  have aux_sym_8036 : a + b ≠ 0 := fun e => h1 (by rw [e]; exact v.aux_sym_9741 1)
  have h0 : v.aux_sym_10637 (a + b) 0 := ((v.aux_iff_lem_29 ha).2 (by omega)).add (hb.mono (by omega))
  refine ⟨aux_sym_8036, ?_⟩
  rw [v.aux_iff_lem_29 aux_sym_8036] at h0 h1
  omega
theorem ne_zero_of_derivation_lem_6 {v : aux_sym_9762 k K} {V : Derivation k K K} (hV : ∀ g, v.aux_sym_10637 g 0 → v.aux_sym_10637 (V g) 0) {u g : K} (hu : v.aux_sym_61 u = 1)
    (h_step_22935 : V u = 1) (hg : v.aux_sym_61 g ≠ 0) : V g ≠ 0 ∧ v.aux_sym_61 (V g) = v.aux_sym_61 g - 1 := by
  have : CharZero K := (RingHom.charZero_iff (algebraMap k K).injective).1 inferInstance
  have hu0 : u ≠ 0 := fun e => by rw [e, v.aux_sym_210] at hu; exact absurd hu (by norm_num)
  have hg0 : g ≠ 0 := fun e => hg (by rw [e, v.aux_sym_210])
  set n := v.aux_sym_61 g with hn
  have h_step_51652 : u ^ n ≠ 0 := zpow_ne_zero _ hu0
  set w := g / u ^ n with hw
  have hw0 : w ≠ 0 := div_ne_zero hg0 h_step_51652
  have hwo : v.aux_sym_61 w = 0 := by
    rw [hw, v.aux_eq_lem_10546 hg0 h_step_51652, v.aux_eq_lem_11419, hu]; ring
  have h_step_41195 : g = u ^ n * w := by rw [hw]; field_simp
  have h_step_7513 : V g = u ^ (n - 1) * (n * w + u * V w) := by
    rw [h_step_41195, Derivation.leibniz, eq_of_derivation_lem_362 V u hu0 h_step_22935 n, smul_eq_mul, smul_eq_mul]
    have : u ^ n = u ^ (n - 1) * u := by
      rw [← zpow_add_one₀ hu0]; ring_nf
    rw [this]; ring
  have h_step_53006 : (n : K) ≠ 0 := Int.cast_ne_zero.2 hg
  have h_step_5669 : (n : K) * w ≠ 0 := mul_ne_zero h_step_53006 hw0
  have h_step_36821 : v.aux_sym_61 ((n : K) * w) = 0 := by
    rw [v.aux_lem_136 h_step_53006 hw0, hwo]
    have : (n : K) = algebraMap k K (n : k) := by simp
    rw [this, v.alg_hom_eq_zero_lem_20]; simp
  have hb : v.aux_sym_10637 (u * V w) 1 := by
    have h1 : v.aux_sym_10637 u 1 := by have := v.aux_lem_9524 u; rwa [hu] at this
    have h2 : v.aux_sym_10637 (V w) 0 := hV w ((v.aux_iff_lem_29 hw0).2 (by omega))
    simpa using h1.mul h2
  obtain ⟨hc0, aux_sym_8282⟩ := aux_ne_zero_lem_294 v _ _ h_step_5669 h_step_36821 hb
  have hp : u ^ (n - 1) ≠ 0 := zpow_ne_zero _ hu0
  refine ⟨by rw [h_step_7513]; exact mul_ne_zero hp hc0, ?_⟩
  rw [h_step_7513, v.aux_lem_136 hp hc0, aux_sym_8282, v.aux_eq_lem_11419, hu]; ring
theorem eq_of_derivation_sum_lem_4 {D D' : Fin τ → Derivation k K K} {s : Fin τ → K} (h : ∀ a x, D a x = ∑ b, D a (s b) * D' b x)
    (y : Fin τ → K) : aux_sym_211 D y = aux_sym_211 D s * aux_sym_211 D' y := by
  unfold aux_sym_211
  rw [← Matrix.det_mul]
  congr 1
  ext a b
  simp only [Matrix.of_apply, Matrix.mul_apply, h a (y b)]
open Polynomial in
theorem aeval_eq_of_derivation_poly_lem (A : Subalgebra k K) (E : Derivation k K K) (hE : ∀ a : A, E (a : K) = 0) (x : K)
    (p : A[X]) : E (aeval x p) = aeval x (derivative p) * E x := by
  induction p using Polynomial.induction_on with
  | C a => simp [hE]
  | add p q hp hq => simp [hp, hq, add_mul]
  | monomial n a h =>
    have e1 : aeval x (Polynomial.C a * Polynomial.X ^ (n + 1)) = (a : K) * x ^ (n + 1) := by simp
    rw [e1, Derivation.leibniz, Derivation.leibniz_pow, hE]
    simp [derivative_C_mul_X_pow]
    ring

open Polynomial in
theorem eq_zero_of_derivation_subalgebra_lem (A : Subalgebra k K) (E : Derivation k K K) (hE : ∀ a : A, E (a : K) = 0) {x : K}
    (hx : IsAlgebraic A x) : E x = 0 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨p, hp0, hpx⟩ := hx
  suffices H : ∀ n, ∀ q : A[X], q.natDegree = n → q ≠ 0 → aeval x q = 0 → E x = 0 from H _ p rfl hp0 hpx
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro q aux_sym_5980 aux_sym_2439 h_step_14307
    by_cases hd : aeval x (derivative q) = 0
    · by_cases hq' : derivative q = 0
      · exfalso
        have h0 : q.natDegree = 0 := Polynomial.derivative_eq_zero.mp hq'
        rw [Polynomial.eq_C_of_natDegree_eq_zero h0] at h_step_14307 aux_sym_2439
        simp only [Polynomial.aeval_C] at h_step_14307
        apply aux_sym_2439
        have hc : q.coeff 0 = 0 := (FaithfulSMul.algebraMap_injective A K) (by rw [h_step_14307, map_zero])
        rw [hc, Polynomial.C_0]
      · have hlt : (derivative q).natDegree < n := by
          rw [← aux_sym_5980]
          apply natDegree_derivative_lt
          intro h0
          exact hq' (derivative_of_natDegree_zero h0)
        exact ih _ hlt _ rfl hq' hd
    · have := aeval_eq_of_derivation_poly_lem A E hE x q
      rw [h_step_14307, map_zero] at this
      exact (mul_eq_zero.mp this.symm).resolve_left hd
theorem aux_sym_1054 {D : Fin τ → Derivation k K K} {s s' : Fin τ → K} (h : ∀ a b, D a (s b) = if a = b then 1 else 0)
    (hs' : IsTranscendenceBasis k s') : aux_sym_211 D s' ≠ 0 := by
  classical
  intro h0
  unfold aux_sym_211 at h0
  obtain ⟨c, hc0, hc⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h0
  have hE : ∀ x, (∑ a, c a • D a) x = ∑ a, c a * D a x := by
    intro x
    have key : ∀ S : Finset (Fin τ), (∑ a ∈ S, c a • D a) x = ∑ a ∈ S, c a * D a x := by
      intro S
      induction S using Finset.induction_on with
      | empty => simp
      | insert i S hi ih =>
        rw [Finset.sum_insert hi, Finset.sum_insert hi, Derivation.add_apply, Derivation.smul_apply, ih, smul_eq_mul]
    exact key Finset.univ
  have h_step_644 : ∀ b, (∑ a, c a • D a) (s' b) = 0 := by
    intro b
    rw [hE]
    have := congrFun hc b
    simpa [Matrix.vecMul, dotProduct] using this
  have hA : ∀ a : Algebra.adjoin k (Set.range s'), (∑ a, c a • D a) (a : K) = 0 := by
    intro a
    have := Derivation.eqOn_adjoin (D1 := ∑ a, c a • D a) (D2 := 0) (s := Set.range s')
      (by rintro _ ⟨b, rfl⟩; simp only [Derivation.zero_apply]; exact h_step_644 b) a.2
    simpa using this
  have halg := hs'.isAlgebraic
  apply hc0
  funext b
  have := eq_zero_of_derivation_subalgebra_lem _ _ hA (halg.isAlgebraic (s b))
  rw [hE] at this
  simpa [h] using this
theorem aux_sym_2504.aux_eq_lem_13848 {v : aux_sym_9762 k K} {u : K} {p : Fin t → K} {D} (h : aux_sym_2504 v u p D) (x : K) :
    aux_sym_211 D (Fin.cons x p) = D 0 x := by
  have h0 : ∀ j : Fin t, D 0 (p j) = 0 := by
    intro j
    have hd := h.dual 0 j.succ
    simpa [(Fin.succ_ne_zero j).symm] using hd
  have aux_sym_8526 : (Matrix.of fun a b => D a ((Fin.cons x p : Fin (t + 1) → K) b)).submatrix Fin.succ
      (Fin.succAbove 0) = 1 := by
    ext a b
    have hd := h.dual a.succ b.succ
    simp only [Fin.cons_succ, Fin.succ_inj] at hd
    simp [Matrix.one_apply, hd]
  unfold aux_sym_211
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, aux_sym_8526]
  simp [h0]
theorem det_of_matrix_lem {v : aux_sym_9762 k K} {n : ℕ} (M : Matrix (Fin n) (Fin n) K)
    (hM : ∀ a b, v.aux_sym_10637 (M a b) 0) : v.aux_sym_10637 M.det 0 := by
  let M' : Matrix (Fin n) (Fin n) (aux_sym_8634 v) := fun a b =>
    ⟨M a b, (Valuation.mem_valuationSubring_iff _ _).2 (v.aux_iff_lem_68.1 (hM a b))⟩
  have h1 : ((aux_sym_8634 v).subtype).mapMatrix M' = M := by
    ext a b; rfl
  have h2 := RingHom.map_det (aux_sym_8634 v).subtype M'
  rw [h1] at h2
  rw [v.aux_iff_lem_68, ← h2]
  exact (Valuation.mem_valuationSubring_iff _ _).1 (M'.det).2
theorem aux_sym_2504.aux_ne_zero_lem_210 [Algebra.EssFiniteType k K] (ht : Algebra.trdeg k K = (t + 1 : ℕ)) {v : aux_sym_9762 k K} {u u' : K}
    {p p' : Fin t → K} {D} (h : aux_sym_2504 v u p D) (hu : v.aux_sym_61 u' ≠ 0) (hp : ∀ a, v.aux_sym_10637 (p' a) 0)
    (hi : AlgebraicIndependent k fun a => aux_sym_27 v (p' a)) :
    aux_sym_211 D (Fin.cons u' p') ≠ 0 ∧ v.aux_sym_61 (aux_sym_211 D (Fin.cons u' p')) = v.aux_sym_61 u' - 1 := by
  classical
  have hu1 : v.aux_sym_61 u ≠ 0 := by rw [h.ord]; norm_num
  have hs' : IsTranscendenceBasis k (Fin.cons u p' : Fin (t + 1) → K) := aux_lem_30879 ht hu1 hp hi
  have hs : IsTranscendenceBasis k (Fin.cons u p : Fin (t + 1) → K) := aux_lem_30879 ht hu1 h.ge h.ind
  obtain ⟨D', hD'⟩ := aux_lem_11435 hs'
  have h' : aux_sym_2504 v u p' D' := ⟨h.ord, hp, hi, hD'⟩
  have hK : AuxNs5301 v D := aux_sym_2504.aux_sym_10934 ht h
  have hK' : AuxNs5301 v D' := aux_sym_2504.aux_sym_10934 ht h'
  have e1 : aux_sym_211 D (Fin.cons u' p') = aux_sym_211 D (Fin.cons u p') * D' 0 u' := by
    rw [← aux_sym_2504.aux_eq_lem_13848 h' u']
    exact eq_of_derivation_sum_lem_4 (fun a x => (derivation_sum_eq_lem_6 hs' hD').2 (D a) x) _
  have e2 : aux_sym_211 D' (Fin.cons u p') = aux_sym_211 D' (Fin.cons u p) * aux_sym_211 D (Fin.cons u p') :=
    eq_of_derivation_sum_lem_4 (fun a x => (derivation_sum_eq_lem_6 hs h.dual).2 (D' a) x) _
  have aux_sym_7858 : aux_sym_211 D' (Fin.cons u p') = 1 := by
    rw [aux_sym_2504.aux_eq_lem_13848 h' u]; simpa using hD' 0 0
  have hu0 : v.aux_sym_10637 u 0 := v.aux_sym_6017.2 (Or.inr (by rw [h.ord]; norm_num))
  have hy : ∀ b, v.aux_sym_10637 ((Fin.cons u p' : Fin (t + 1) → K) b) 0 := fun b => by
    refine Fin.cases ?_ ?_ b <;> simp [hu0, hp]
  have hy2 : ∀ b, v.aux_sym_10637 ((Fin.cons u p : Fin (t + 1) → K) b) 0 := fun b => by
    refine Fin.cases ?_ ?_ b <;> simp [hu0, h.ge]
  have g1 : v.aux_sym_10637 (aux_sym_211 D (Fin.cons u p')) 0 := by
    unfold aux_sym_211
    exact det_of_matrix_lem _ fun a b => by simpa using hK a _ (hy b)
  have g2 : v.aux_sym_10637 (aux_sym_211 D' (Fin.cons u p)) 0 := by
    unfold aux_sym_211
    exact det_of_matrix_lem _ fun a b => by simpa using hK' a _ (hy2 b)
  have aux_sym_755 : aux_sym_211 D' (Fin.cons u p) * aux_sym_211 D (Fin.cons u p') = 1 := e2.symm.trans aux_sym_7858
  have hm0 : aux_sym_211 D (Fin.cons u p') ≠ 0 := right_ne_zero_of_mul_eq_one aux_sym_755
  have h_step_54061 : aux_sym_211 D' (Fin.cons u p) ≠ 0 := left_ne_zero_of_mul_eq_one aux_sym_755
  have aux_sym_9003 := congrArg v.aux_sym_61 aux_sym_755
  rw [v.aux_lem_136 h_step_54061 hm0, v.aux_lem_603] at aux_sym_9003
  have aux_sym_6212 := (v.aux_iff_lem_29 hm0).1 g1
  have aux_sym_2337 := (v.aux_iff_lem_29 h_step_54061).1 g2
  have hm : v.aux_sym_61 (aux_sym_211 D (Fin.cons u p')) = 0 := by omega
  have hd := ne_zero_of_derivation_lem_6 (V := D' 0) (fun g hg => hK' 0 g hg) h.ord (by simpa using hD' 0 0) hu
  refine ⟨?_, ?_⟩
  · rw [e1]; exact mul_ne_zero hm0 hd.1
  · rw [e1, v.aux_lem_136 hm0 hd.1, hm, hd.2]; ring
theorem mem_of_intermediate_field_derivation_lem_7 (E : IntermediateField k K) (s : Set K) (hs : s ⊆ E)
    (V : Derivation k K K) (hV : ∀ x ∈ s, V x ∈ E) (y : K) (hy : y ∈ adjoin k s) :
    y ∈ E ∧ V y ∈ E := by
  induction hy using IntermediateField.adjoin_induction with
  | mem x hx => exact ⟨hs hx, hV x hx⟩
  | algebraMap c => exact ⟨E.algebraMap_mem c, by rw [V.map_algebraMap]; exact zero_mem _⟩
  | add x y _ _ h1 h2 => exact ⟨add_mem h1.1 h2.1, by rw [map_add]; exact add_mem h1.2 h2.2⟩
  | inv x _ h1 =>
    refine ⟨inv_mem h1.1, ?_⟩
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (inv_mem h1.1) 2)) h1.2
  | mul x y _ _ h1 h2 =>
    refine ⟨mul_mem h1.1 h2.1, ?_⟩
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem h1.1 h2.2) (mul_mem h2.1 h1.2)

theorem poly_aeval_mem_of_intermediate_field_lem_5 (E : IntermediateField k K) (s : Set K) (hs : s ⊆ E)
    (V : Derivation k K K) (hV : ∀ x ∈ s, V x ∈ E) (x : K) (hx : x ∈ E)
    (q : Polynomial (adjoin k s)) :
    Polynomial.aeval x q ∈ E ∧
      V (Polynomial.aeval x q) - Polynomial.aeval x (Polynomial.derivative q) * V x ∈ E := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    refine ⟨by rw [map_add]; exact add_mem hp.1 hq.1, ?_⟩
    have : V (Polynomial.aeval x (p + q)) - Polynomial.aeval x (Polynomial.derivative (p + q)) * V x
        = (V (Polynomial.aeval x p) - Polynomial.aeval x (Polynomial.derivative p) * V x)
          + (V (Polynomial.aeval x q) - Polynomial.aeval x (Polynomial.derivative q) * V x) := by
      simp only [map_add]; ring
    rw [this]; exact add_mem hp.2 hq.2
  | monomial n a =>
    have ha := mem_of_intermediate_field_derivation_lem_7 E s hs V hV (a : K) a.2
    have e1 : Polynomial.aeval x (Polynomial.monomial n a) = (a : K) * x ^ n := by
      rw [Polynomial.aeval_monomial]; rfl
    have e2 : Polynomial.aeval x (Polynomial.derivative (Polynomial.monomial n a))
        = (a : K) * (n : K) * x ^ (n - 1) := by
      rw [Polynomial.derivative_monomial, Polynomial.aeval_monomial, map_mul, map_natCast]; rfl
    refine ⟨by rw [e1]; exact mul_mem ha.1 (pow_mem hx n), ?_⟩
    have aux_sym_7858 : V (Polynomial.aeval x (Polynomial.monomial n a))
        - Polynomial.aeval x (Polynomial.derivative (Polynomial.monomial n a)) * V x
        = x ^ n * V (a : K) := by
      rw [e1, e2, Derivation.leibniz, Derivation.leibniz_pow]
      simp only [smul_eq_mul, nsmul_eq_mul]; ring
    rw [aux_sym_7858]; exact mul_mem (pow_mem hx n) ha.2

theorem mem_of_intermediate_field_derivation_lem_16 (E : IntermediateField k K) (s : Set K) (hs : s ⊆ E)
    (hE : ∀ x ∈ E, IsAlgebraic (adjoin k s) x)
    (V : Derivation k K K) (hV : ∀ x ∈ s, V x ∈ E) (x : K) (hx : x ∈ E) : V x ∈ E := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have : CharZero (adjoin k s) := charZero_of_injective_algebraMap (algebraMap k (adjoin k s)).injective
  have hint : IsIntegral (adjoin k s) x := (hE x hx).isIntegral
  set p := minpoly (adjoin k s) x
  have hsep : p.Separable := (minpoly.irreducible hint).separable
  have h0 : Polynomial.aeval x p = 0 := minpoly.aeval _ _
  have hd := hsep.aeval_derivative_ne_zero h0
  have hP := poly_aeval_mem_of_intermediate_field_lem_5 E s hs V hV x hx p
  have hQ := (poly_aeval_mem_of_intermediate_field_lem_5 E s hs V hV x hx (Polynomial.derivative p)).1
  rw [h0, V.map_zero, zero_sub] at hP
  have : V x = -(-(Polynomial.aeval x (Polynomial.derivative p) * V x)) / Polynomial.aeval x (Polynomial.derivative p) := by
    field_simp
  rw [this]
  exact div_mem (neg_mem hP.2) hQ

theorem aux_lem_17797 (E : IntermediateField k K) (s : Set K) (hs : s ⊆ E) (hE : ∀ x ∈ E, IsAlgebraic (adjoin k s) x)
    (V : Derivation k K K) (hV : ∀ x ∈ s, V x ∈ E) : ∃ V' : Derivation k E E, ∀ x, (V' x : K) = V x := by
  have key : ∀ x : E, V x ∈ E := fun x => mem_of_intermediate_field_derivation_lem_16 E s hs hE V hV x x.2
  refine ⟨{
      toFun := fun x => ⟨V x, key x⟩
      map_add' := fun x y => by ext; simp
      map_smul' := fun c x => by ext; simp
      map_one_eq_zero' := by ext; simp
      leibniz' := fun a b => by ext; simp [Derivation.leibniz] }, fun x => rfl⟩
theorem eq_zero_of_derivation_lem_39 (s : Set K) (V : Derivation k K K) (hV : ∀ x ∈ s, V x = 0) {y : K}
    (hy : y ∈ adjoin k s) : V y = 0 := by
  induction hy using IntermediateField.adjoin_induction with
  | mem x hx => exact hV x hx
  | algebraMap x => exact V.map_algebraMap x
  | add x y _ _ h1 h2 => rw [map_add, h1, h2, add_zero]
  | inv x _ h => rw [Derivation.leibniz_inv, h, smul_zero]
  | mul x y _ _ h1 h2 => rw [Derivation.leibniz, h1, h2, smul_zero, smul_zero, add_zero]

theorem poly_aeval_eq_of_intermediate_field_lem_2 (F : IntermediateField k K) (V : Derivation k K K) (hF : ∀ y ∈ F, V y = 0)
    (x : K) (q : Polynomial F) :
    V (Polynomial.aeval x q) = Polynomial.aeval x (Polynomial.derivative q) * V x := by
  induction q using Polynomial.induction_on' with
  | add p q h1 h2 => simp only [map_add, h1, h2, add_mul]
  | monomial n a =>
    have ha : V (algebraMap F K a) = 0 := hF _ a.2
    rw [Polynomial.derivative_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial,
      Derivation.leibniz, Derivation.leibniz_pow, ha, smul_zero, add_zero]
    simp only [IntermediateField.algebraMap_apply, smul_eq_mul, nsmul_eq_mul, map_mul, map_natCast]
    ring

theorem eq_zero_of_derivation_lem_85 (s : Set K) (V : Derivation k K K) (hV : ∀ x ∈ s, V x = 0) {x : K} (hx : IsAlgebraic (adjoin k s) x) :
    V x = 0 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  set F := adjoin k s
  have hF : ∀ y ∈ F, V y = 0 := fun y hy => eq_zero_of_derivation_lem_39 s V hV hy
  have hint : IsIntegral F x := hx.isIntegral
  have hsep : (minpoly F x).Separable := (minpoly.irreducible hint).separable
  have h0 : Polynomial.aeval x (minpoly F x) = 0 := minpoly.aeval F x
  have hd := hsep.aeval_derivative_ne_zero h0
  have := poly_aeval_eq_of_intermediate_field_lem_2 F V hF x (minpoly F x)
  rw [h0, map_zero] at this
  exact (mul_eq_zero.mp this.symm).resolve_left hd
theorem eq_of_derivation_lem_63 (D : Derivation k K K) (Δ x : K) (m : ℕ) :
    Δ ^ (m + 2) * D x = Δ * (Δ * D (Δ ^ m * x)) - (m : K) * (Δ * D Δ) * (Δ ^ m * x) := by
  rw [Derivation.leibniz, Derivation.leibniz_pow]
  rcases m with _ | m
  · simp
    ring
  · simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
    push_cast
    ring

theorem mem_of_derivation_subalgebra_lem_5 (B : Subalgebra k K) (D : ι → Derivation k K K) {Δ : K} (hΔ : Δ ∈ B) (h : ∀ a, ∀ g ∈ B, Δ * D a g ∈ B)
    (l : List ι) {g : K} (hg : g ∈ B) : Δ ^ (2 * l.length) * aux_sym_1508 D l g ∈ B := by
  induction l with
  | nil => simpa [aux_sym_1508] using hg
  | cons a l ih =>
    have e : aux_sym_1508 D (a :: l) g = D a (aux_sym_1508 D l g) := rfl
    rw [e, List.length_cons, show 2 * (l.length + 1) = 2 * l.length + 2 by ring, eq_of_derivation_lem_63]
    exact B.sub_mem (B.mul_mem hΔ (h a _ ih)) (B.mul_mem (B.mul_mem (Subalgebra.natCast_mem B _) (h a Δ hΔ)) ih)
theorem submodule_eq_of_derivation_sum_lem {i : ℕ} (D : Fin t → Derivation k K K) (V : Set K) (h : ∀ a : (Fin t →₀ ℕ) →₀ K,
    (∀ α ∈ a.support, α.degree ≤ i) → (∀ g ∈ V, (a.sum fun α r => r * aux_sym_1508 D α.toMultiset.toList g) = 0) → a = 0) :
    Submodule.span K ((fun g : K => fun α : aux_sym_6957 t i => aux_sym_1508 D α.1.toMultiset.toList g) '' V) = ⊤ := by
  classical
  set Φ : K → aux_sym_6957 t i → K := fun g α => aux_sym_1508 D α.1.toMultiset.toList g with hΦ
  by_contra aux_sym_8036
  obtain ⟨x, hx⟩ : ∃ x : aux_sym_6957 t i → K, x ∉ Submodule.span K (Φ '' V) := by
    by_contra hc
    push Not at hc
    exact aux_sym_8036 (Submodule.eq_top_iff'.2 hc)
  obtain ⟨f, hfx, hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  set c : aux_sym_6957 t i → K := fun α => f (Pi.single α 1) with hc
  have hfc : ∀ y : aux_sym_6957 t i → K, f y = ∑ α, c α * y α := by
    intro y
    rw [LinearMap.pi_apply_eq_sum_univ f y]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [smul_eq_mul, mul_comm, hc]
    congr 2
    ext β
    simp [Pi.single_apply, eq_comm]
  let e : aux_sym_6957 t i → (Fin t →₀ ℕ) := fun α => α.1
  have he : Function.Injective e := fun α β hαβ => Subtype.ext hαβ
  let c' : aux_sym_6957 t i →₀ K := Finsupp.equivFunOnFinite.symm c
  have hc' : ∀ α, c' α = c α := fun α => rfl
  set a : (Fin t →₀ ℕ) →₀ K := Finsupp.mapDomain e c' with ha
  have hsum : ∀ g, (a.sum fun α r => r * aux_sym_1508 D α.toMultiset.toList g) = f (Φ g) := by
    intro g
    rw [ha, Finsupp.sum_mapDomain_index_inj he, Finsupp.sum_fintype _ _ (by simp), hfc]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [hc']
  have hsupp : ∀ α ∈ a.support, α.degree ≤ i := by
    intro α hα
    have := Finsupp.mapDomain_support hα
    simp only [Finset.mem_image] at this
    obtain ⟨β, -, rfl⟩ := this
    exact β.2
  have hV : ∀ g ∈ V, (a.sum fun α r => r * aux_sym_1508 D α.toMultiset.toList g) = 0 := by
    intro g hg
    rw [hsum]
    have : f (Φ g) ∈ Submodule.map f (Submodule.span K (Φ '' V)) :=
      Submodule.mem_map_of_mem (Submodule.subset_span ⟨g, hg, rfl⟩)
    rw [hf] at this
    exact (Submodule.mem_bot K).1 this
  have h0 := h a hsupp hV
  have hc0 : c = 0 := by
    have h1 : c' = 0 := by
      apply Finsupp.mapDomain_injective he
      rw [← ha, h0, Finsupp.mapDomain_zero]
    funext α
    rw [← hc', h1]
    rfl
  apply hfx
  rw [hfc]
  simp [hc0]

theorem ne_zero_of_derivation_sum_lem {i : ℕ} (D : Fin t → Derivation k K K) (V : Set K) (h : ∀ a : (Fin t →₀ ℕ) →₀ K,
    (∀ α ∈ a.support, α.degree ≤ i) → (∀ g ∈ V, (a.sum fun α r => r * aux_sym_1508 D α.toMultiset.toList g) = 0) → a = 0) :
    ∃ g : aux_sym_6957 t i → K, (∀ β, g β ∈ V) ∧ aux_sym_10449 D g ≠ 0 := by
  classical
  have h_step_26873 := submodule_eq_of_derivation_sum_lem D V h
  set Φ : K → aux_sym_6957 t i → K := fun g α => aux_sym_1508 D α.1.toMultiset.toList g with hΦ
  obtain ⟨b, hbs, h_step_47815, hli⟩ := exists_linearIndependent K (Φ '' V)
  have htop : ⊤ ≤ Submodule.span K (Set.range ((↑) : b → aux_sym_6957 t i → K)) := by
    rw [Subtype.range_coe, h_step_47815, h_step_26873]
  let B := Module.Basis.mk hli htop
  let e : b ≃ aux_sym_6957 t i := B.indexEquiv (Pi.basisFun K (aux_sym_6957 t i))
  have hmem : ∀ β : aux_sym_6957 t i, ∃ g ∈ V, Φ g = (e.symm β).1 := fun β => hbs (e.symm β).2
  choose g hgV h_step_55593 using hmem
  refine ⟨g, hgV, ?_⟩
  have hcols : LinearIndependent K fun β => Φ (g β) := by
    have : (fun β => Φ (g β)) = (fun w : b => (w : aux_sym_6957 t i → K)) ∘ e.symm := by
      funext β
      exact h_step_55593 β
    rw [this]
    exact hli.comp _ e.symm.injective
  unfold aux_sym_10449
  have hu : IsUnit (Matrix.of fun α β : aux_sym_6957 t i => aux_sym_1508 D α.1.toMultiset.toList (g β)) := by
    rw [← Matrix.linearIndependent_cols_iff_isUnit]
    convert hcols using 1
    funext β α
    rfl
  exact ((Matrix.isUnit_iff_isUnit_det _).1 hu).ne_zero

end
end aux_sym_10583
