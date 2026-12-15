import Proofs.CombinatoricsGraph.ArtinGaloisNs3042ConvexMeasureNs1104
import Proofs.ArtinGalois.ArtinGaloisNs3042MvpolyPolyNe
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs3042
open MvPolynomial PolynomialRingsNs IntermediateField
noncomputable section
variable {k K ι : Type} [Field k] [CharZero k] [Field K] [Algebra k K] {τ t : ℕ}

def WittSubspacePointsNs4 (v : Place k K) (D : ι → Derivation k K K) : Prop := ∀ a g, v.ArtinGaloisNs3068 g 0 → v.ArtinGaloisNs3068 (D a g) 0
theorem WittSubspacePointsNs4.sum_mem_of_ideal_lem_10 {v : Place k K} {D : ι → Derivation k K K} (h : WittSubspacePointsNs4 v D) {g : K} (hg : v.ArtinGaloisNs3068 g 0) : CombinatoricsGraphNs72 v D 0 0 g := by
  intro l
  have hl : v.ArtinGaloisNs3068 (deriv_sum_eq_of_coeff_lem D l g) 0 := by
    induction l with
    | nil => simpa [deriv_sum_eq_of_coeff_lem] using hg
    | cons a l ih => exact h a _ ih
  rcases v.artin_galois_iff_lem_442.1 hl with h0 | h0
  · exact Or.inl h0
  · right
    have h1 : (0 : ℝ) ≤ (v.nat_deg_exists_lem (deriv_sum_eq_of_coeff_lem D l g) : ℝ) := by exact_mod_cast h0
    simpa using h1
structure MatrixLinearNs718 (v : Place k K) (u : K) (p : Fin t → K) (D : Fin (t + 1) → Derivation k K K) : Prop where
  ord : v.nat_deg_exists_lem u = 1
  ge : ∀ a, v.ArtinGaloisNs3068 (p a) 0
  ind : AlgebraicIndependent k fun a => zmodZmodDef v (p a)
  dual : ∀ a b, D a ((Fin.cons u p : Fin (t + 1) → K) b) = if a = b then 1 else 0
theorem matrix_linear_mem_lem_2318 (v : Place k K) (x : K) (hx : x ∈ valDef_28 v) : zmodZmodDef v x = IsLocalRing.residue _ ⟨x, hx⟩ := by
  unfold zmodZmodDef
  split_ifs
  rfl

theorem matrix_linear_eq_lem_572 (v : Place k K) (x y : K) (hx : x ∈ valDef_28 v) (hy : y ∈ valDef_28 v) :
    zmodZmodDef v (x + y) = zmodZmodDef v x + zmodZmodDef v y := by
  rw [matrix_linear_mem_lem_2318 v x hx, matrix_linear_mem_lem_2318 v y hy, matrix_linear_mem_lem_2318 v _ (add_mem hx hy), ← map_add]
  rfl

theorem matrix_linear_eq_lem_11706 (v : Place k K) (x y : K) (hx : x ∈ valDef_28 v) (hy : y ∈ valDef_28 v) :
    zmodZmodDef v (x * y) = zmodZmodDef v x * zmodZmodDef v y := by
  rw [matrix_linear_mem_lem_2318 v x hx, matrix_linear_mem_lem_2318 v y hy, matrix_linear_mem_lem_2318 v _ (mul_mem hx hy), ← map_mul]
  rfl

theorem matrix_linear_ne_zero_lem_752 (v : Place k K) (x : K) (hx : v.ArtinGaloisNs3068 x 0) (h : zmodZmodDef v x ≠ 0) : x ≠ 0 ∧ v.nat_deg_exists_lem x = 0 := by
  have hm : x ∈ valDef_28 v := (v.artin_galois_iff_lem_30).1 hx
  rw [matrix_linear_mem_lem_2318 v x hm] at h
  have hu : IsUnit (⟨x, hm⟩ : valDef_28 v) := by
    by_contra hn
    exact h ((IsLocalRing.residue_eq_zero_iff _).2 ((IsLocalRing.mem_maximalIdeal _).2 hn))
  obtain ⟨w, hw⟩ := hu
  have hwx : ((w : valDef_28 v) : K) = x := by rw [hw]
  have h1 : x * (((w⁻¹ : (valDef_28 v)ˣ) : valDef_28 v) : K) = 1 := by
    rw [← hwx]; exact congrArg Subtype.val w.mul_inv
  have hy : v.val (((w⁻¹ : (valDef_28 v)ˣ) : valDef_28 v) : K) ≤ 1 := (((w⁻¹ : (valDef_28 v)ˣ) : valDef_28 v)).2
  have hx1 : v.val x ≤ 1 := hm
  have zmodDef_48 : v.val x * v.val (((w⁻¹ : (valDef_28 v)ˣ) : valDef_28 v) : K) = 1 := by rw [← map_mul, h1, map_one]
  have hv1 : v.val x = 1 := by
    apply le_antisymm hx1
    calc (1 : _) = v.val x * v.val (((w⁻¹ : (valDef_28 v)ˣ) : valDef_28 v) : K) := zmodDef_48.symm
      _ ≤ v.val x * 1 := by gcongr
      _ = v.val x := mul_one _
  refine ⟨fun e => by rw [e, map_zero] at hv1; exact zero_ne_one hv1, ?_⟩
  simp [Place.nat_deg_exists_lem, hv1]

theorem matrix_linear_mem_of_mvpoly_poly_lem_10 (v : Place k K) (p : Fin t → K) (hp : ∀ a, v.ArtinGaloisNs3068 (p a) 0) (F : MvPolynomial (Fin t) k) :
    aeval p F ∈ valDef_28 v ∧ zmodZmodDef v (aeval p F) = aeval (fun a => zmodZmodDef v (p a)) F := by
  induction F using MvPolynomial.induction_on with
  | C c =>
    refine ⟨by simpa using artin_galois_mem_lem_718 v c, ?_⟩
    rw [aeval_C, aeval_C, matrix_linear_mem_lem_2318 v _ (artin_galois_mem_lem_718 v c)]; rfl
  | add f g hf hg =>
    simp only [map_add]
    exact ⟨add_mem hf.1 hg.1, by rw [matrix_linear_eq_lem_572 v _ _ hf.1 hg.1, hf.2, hg.2]⟩
  | mul_X f a hf =>
    have hpa : p a ∈ valDef_28 v := (v.artin_galois_iff_lem_30).1 (hp a)
    simp only [map_mul, aeval_X]
    exact ⟨mul_mem hf.1 hpa, by rw [matrix_linear_eq_lem_11706 v _ _ hf.1 hpa, hf.2]⟩

theorem poly_eq_of_mvpoly_lem_8 (u : K) (p : Fin t → K) (F : MvPolynomial (Fin (t + 1)) k) :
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

theorem sum_ne_zero_lem_40 (v : Place k K) (u : K) (hu : v.nat_deg_exists_lem u ≠ 0) (s : Finset ℕ) (hs : s.Nonempty) (a : ℕ → K)
    (ha : ∀ j ∈ s, a j ≠ 0 ∧ v.nat_deg_exists_lem (a j) = 0) : ∑ j ∈ s, a j * u ^ j ≠ 0 := by
  have hu0 : u ≠ 0 := fun e => hu (by rw [e]; simp)
  have zmodDef_48 : ∀ j ∈ s, v.val (a j * u ^ j) = WithZero.exp (-((j : ℤ) * v.nat_deg_exists_lem u)) := by
    intro j hj
    rw [v.matrix_linear_eq_lem_226 (mul_ne_zero (ha j hj).1 (pow_ne_zero _ hu0)), v.artin_galois_ne_zero_lem_4 (ha j hj).1 (pow_ne_zero _ hu0),
      (ha j hj).2, Place.artin_galois_eq_lem_18, zero_add]
  obtain ⟨m, hm, artin_galois_exists_of_submodule_matrix_lem⟩ := Finset.exists_min_image s (fun j : ℕ => (j : ℤ) * v.nat_deg_exists_lem u) hs
  have hlt : ∀ j ∈ s.erase m, v.val (a j * u ^ j) < v.val (a m * u ^ m) := by
    intro j hj
    obtain ⟨hjm, hjs⟩ := Finset.mem_erase.1 hj
    rw [zmodDef_48 j hjs, zmodDef_48 m hm, WithZero.exp_lt_exp]
    have h1 := artin_galois_exists_of_submodule_matrix_lem j hjs
    have h2 : (m : ℤ) * v.nat_deg_exists_lem u ≠ (j : ℤ) * v.nat_deg_exists_lem u := by
      intro e
      exact hjm (by exact_mod_cast (mul_right_cancel₀ hu e).symm)
    omega
  have coeff_ne_zero_of_val_lem : v.val (a m * u ^ m) ≠ 0 := by rw [zmodDef_48 m hm]; exact WithZero.exp_ne_zero
  rw [← Finset.add_sum_erase s _ hm]
  intro e
  have := Valuation.map_add_eq_of_lt_left v.val (Valuation.map_sum_lt v.val coeff_ne_zero_of_val_lem hlt)
  rw [e, map_zero] at this
  exact coeff_ne_zero_of_val_lem this.symm

theorem matrix_linear_prop_lem_2386 (ht : Algebra.trdeg k K = (t + 1 : ℕ)) {v : Place k K} {u : K} {p : Fin t → K} (hu : v.nat_deg_exists_lem u ≠ 0)
    (hp : ∀ a, v.ArtinGaloisNs3068 (p a) 0) (hi : AlgebraicIndependent k fun a => zmodZmodDef v (p a)) :
    IsTranscendenceBasis k (Fin.cons u p : Fin (t + 1) → K) := by
  have hind : AlgebraicIndependent k (Fin.cons u p : Fin (t + 1) → K) := by
    rw [algebraicIndependent_iff]
    intro F hF
    by_contra coeff_ne_zero_of_val_lem
    have hG : finSuccEquiv k t F ≠ 0 := by
      intro e; exact coeff_ne_zero_of_val_lem ((finSuccEquiv k t).injective (by rw [e, map_zero]))
    rw [poly_eq_of_mvpoly_lem_8 u p F, Polynomial.eval₂_eq_sum, Polynomial.sum_def] at hF
    refine sum_ne_zero_lem_40 v u hu _ (Polynomial.support_nonempty.2 hG) _ (fun j hj => ?_) hF
    have hc : (finSuccEquiv k t F).coeff j ≠ 0 := Polynomial.mem_support_iff.1 hj
    obtain ⟨hm, hr⟩ := matrix_linear_mem_of_mvpoly_poly_lem_10 v p hp ((finSuccEquiv k t F).coeff j)
    refine matrix_linear_ne_zero_lem_752 v _ ((v.artin_galois_iff_lem_30).2 hm) ?_
    show zmodZmodDef v (aeval p ((finSuccEquiv k t F).coeff j)) ≠ 0
    rw [hr]
    intro e
    exact hc ((algebraicIndependent_iff.1 hi) _ e)
  refine hind.isTranscendenceBasis_of_trdeg_le (by rw [ht]; exact Cardinal.natCast_lt_aleph0) ?_
  rw [ht]; simp
theorem deriv_eq_of_poly_lem_6 (D : Derivation k K K) (f : Polynomial K) (x : K) :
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

theorem matrix_linear_prop_lem_1888 (v : Place k K) (u : K) (p : Fin t → K) (D : Fin (t + 1) → Derivation k K K)
    (h : MatrixLinearNs718 v u p D) (x : K) (hx : x ∈ Algebra.adjoin k (Set.range (Fin.cons u p : Fin (t + 1) → K))) :
    v.ArtinGaloisNs3068 x 0 ∧ ∀ a, v.ArtinGaloisNs3068 (D a x) 0 := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨b, rfl⟩ := hx
    refine ⟨?_, fun a => ?_⟩
    · cases b using Fin.cases with
      | zero => exact v.artin_galois_iff_lem_442.2 (Or.inr (by rw [Fin.cons_zero, h.ord]; norm_num))
      | succ i => rw [Fin.cons_succ]; exact h.ge i
    · rw [h.dual a b]
      split_ifs
      · exact v.matrix_linear_eq_lem_7612
      · exact v.matrix_linear_eq_lem_12404 0
  | algebraMap r => exact ⟨v.artin_galois_eq_lem_1500 r, fun a => by rw [Derivation.map_algebraMap]; exact v.matrix_linear_eq_lem_12404 0⟩
  | add x y _ _ hx hy => exact ⟨hx.1.add hy.1, fun a => by rw [map_add]; exact (hx.2 a).add (hy.2 a)⟩
  | mul x y _ _ hx hy =>
    refine ⟨by simpa using hx.1.mul hy.1, fun a => ?_⟩
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact (by simpa using hx.1.mul (hy.2 a) : v.ArtinGaloisNs3068 (x * D a y) 0).add (by simpa using hy.1.mul (hx.2 a))

theorem matrix_linear_iff_lem_58 (v : Place k K) (y : K) (hy : y ∈ valDef_28 v) :
    IsLocalRing.residue (valDef_28 v) ⟨y, hy⟩ = 0 ↔ v.val y < 1 := by
  rw [IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  exact ((Valuation.isEquiv_valuation_valuationSubring v.val).lt_one_iff_lt_one).symm

theorem val_mem_lem_52 (v : Place k K) (y : K) (hy : v.ArtinGaloisNs3068 y 0) : y ∈ valDef_28 v :=
  (Valuation.mem_valuationSubring_iff _ _).2 (v.artin_galois_iff_lem_30.1 hy)

theorem matrix_linear_eq_lem_13604 (v : Place k K) (a b : K) (ha : v.ArtinGaloisNs3068 a 0) (hb : v.ArtinGaloisNs3068 b 0) :
    zmodZmodDef v (a + b) = zmodZmodDef v a + zmodZmodDef v b := by
  have ha' := val_mem_lem_52 v a ha
  have hb' := val_mem_lem_52 v b hb
  simp only [zmodZmodDef, ha', hb', add_mem ha' hb', ↓reduceDIte]
  rw [← map_add]; rfl

theorem matrix_linear_eq_lem_11518 (v : Place k K) (a b : K) (ha : v.ArtinGaloisNs3068 a 0) (hb : v.ArtinGaloisNs3068 b 0) :
    zmodZmodDef v (a * b) = zmodZmodDef v a * zmodZmodDef v b := by
  have ha' := val_mem_lem_52 v a ha
  have hb' := val_mem_lem_52 v b hb
  simp only [zmodZmodDef, ha', hb', mul_mem ha' hb', ↓reduceDIte]
  rw [← map_mul]; rfl

theorem mvpoly_poly_eq_lem_2240 (v : Place k K) (c : k) : zmodZmodDef v (algebraMap k K c) = algebraMap k (TensorRestricts v) c := by
  simp only [zmodZmodDef, artin_galois_mem_lem_718 v c, ↓reduceDIte]; rfl

theorem mvpoly_poly_eq_lem_2172 (v : Place k K) (p : Fin t → K) (hp : ∀ a, v.ArtinGaloisNs3068 (p a) 0)
    (c : MvPolynomial (Fin t) k) :
    v.ArtinGaloisNs3068 (MvPolynomial.aeval p c) 0 ∧ zmodZmodDef v (MvPolynomial.aeval p c) = MvPolynomial.aeval (fun a => zmodZmodDef v (p a)) c := by
  induction c using MvPolynomial.induction_on with
  | C a => exact ⟨by simpa using v.artin_galois_eq_lem_1500 a, by simpa using mvpoly_poly_eq_lem_2240 v a⟩
  | add f g hf hg =>
    refine ⟨by simpa using hf.1.add hg.1, ?_⟩
    simp only [map_add]
    rw [matrix_linear_eq_lem_13604 v _ _ hf.1 hg.1, hf.2, hg.2]
  | mul_X f i hf =>
    refine ⟨by simpa using hf.1.mul (hp i), ?_⟩
    simp only [map_mul, MvPolynomial.aeval_X]
    rw [matrix_linear_eq_lem_11518 v _ _ hf.1 (hp i), hf.2]

theorem matrix_linear_iff_lem_582 (v : Place k K) (y : K) (hy : v.ArtinGaloisNs3068 y 0) : v.ArtinGaloisNs3068 y 1 ↔ zmodZmodDef v y = 0 := by
  have hy' := val_mem_lem_52 v y hy
  rw [v.artin_galois_iff_lem_208]
  simp only [zmodZmodDef, hy', ↓reduceDIte]
  rw [matrix_linear_iff_lem_58]

theorem mvpoly_poly_eq_lem_2636 (v : Place k K) (p : Fin t → K) (hp : ∀ a, v.ArtinGaloisNs3068 (p a) 0)
    (G : Polynomial (MvPolynomial (Fin t) k)) (x : K) (hx : v.ArtinGaloisNs3068 x 0) :
    v.ArtinGaloisNs3068 ((G.map (MvPolynomial.aeval p).toRingHom).eval x) 0 ∧
      zmodZmodDef v ((G.map (MvPolynomial.aeval p).toRingHom).eval x) =
        G.eval₂ (MvPolynomial.aeval fun a => zmodZmodDef v (p a)).toRingHom (zmodZmodDef v x) := by
  induction G using Polynomial.induction_on' with
  | add f g hf hg =>
    simp only [Polynomial.map_add, Polynomial.eval_add, Polynomial.eval₂_add]
    refine ⟨hf.1.add hg.1, ?_⟩
    rw [matrix_linear_eq_lem_13604 v _ _ hf.1 hg.1, hf.2, hg.2]
  | monomial n c =>
    have hc := mvpoly_poly_eq_lem_2172 v p hp c
    simp only [Polynomial.map_monomial, Polynomial.eval_monomial, Polynomial.eval₂_monomial]
    have hxn : v.ArtinGaloisNs3068 (x ^ n) 0 := by simpa using hx.pow n
    refine ⟨by simpa using hc.1.mul hxn, ?_⟩
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [matrix_linear_eq_lem_11518 v _ _ hc.1 hxn]
    rw [hc.2]
    congr 1
    induction n with
    | zero => simpa using (mvpoly_poly_eq_lem_2240 v 1)
    | succ m ih =>
      have hm : v.ArtinGaloisNs3068 (x ^ m) 0 := by simpa using hx.pow m
      rw [pow_succ, matrix_linear_eq_lem_11518 v _ _ hm hx, ih hm, pow_succ]

theorem poly_deriv_ne_zero_of_inj_lem {A L : Type} [CommRing A] [IsDomain A] [CharZero A] [Field L] (ψ : A →+* L)
    (hψ : Function.Injective ψ) (y : L) (G : Polynomial A) (hG : G ≠ 0) (h0 : G.eval₂ ψ y = 0) :
    ∃ G' : Polynomial A, G'.eval₂ ψ y = 0 ∧ G'.derivative.eval₂ ψ y ≠ 0 := by
  classical
  have hex : ∃ n, ∃ F : Polynomial A, F ≠ 0 ∧ F.eval₂ ψ y = 0 ∧ F.natDegree = n := ⟨_, G, hG, h0, rfl⟩
  obtain ⟨F, hF0, h_lt_hyp_644, hFn⟩ := Nat.find_spec hex
  refine ⟨F, h_lt_hyp_644, fun hd => ?_⟩
  by_cases hn : F.natDegree = 0
  · rw [Polynomial.eq_C_of_natDegree_eq_zero hn, Polynomial.eval₂_C] at h_lt_hyp_644
    apply hF0
    rw [Polynomial.eq_C_of_natDegree_eq_zero hn, hψ (h_lt_hyp_644.trans (map_zero ψ).symm), map_zero]
  · have core_arithmetic_exists_lem_828 : Polynomial.derivative F ≠ 0 := fun e => hn (Polynomial.derivative_eq_zero.1 e)
    have hlt := Polynomial.natDegree_derivative_lt hn
    have := Nat.find_min' hex ⟨_, core_arithmetic_exists_lem_828, hd, rfl⟩
    omega

theorem matrix_linear_eq_lem_254 {L : Type} [Field L] [Algebra k L] (y : Fin t → L) (hy : AlgebraicIndependent k y) :
    Algebra.trdeg k (adjoin k (Set.range y)) = t := by
  rw [← hy.aevalEquivField.trdeg_eq]
  rw [← trdeg_add_eq k (MvPolynomial (Fin t) k) (A := FractionRing (MvPolynomial (Fin t) k))]
  have : Algebra.IsAlgebraic (MvPolynomial (Fin t) k) (FractionRing (MvPolynomial (Fin t) k)) :=
    IsLocalization.isAlgebraic (S := FractionRing (MvPolynomial (Fin t) k)) (nonZeroDivisors _)
  rw [trdeg_eq_zero (R := MvPolynomial (Fin t) k) (A := FractionRing (MvPolynomial (Fin t) k))]
  simp

theorem matrix_linear_finite_lem_18 [Fintype ι] [Algebra.EssFiniteType k K] (x : ι → K) (hx : IsTranscendenceBasis k x) :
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

theorem matrix_linear_prop_lem_1722 (ht : Algebra.trdeg k K = (t + 1 : ℕ)) (v : Place k K) (u : K) (p : Fin t → K)
    (D : Fin (t + 1) → Derivation k K K) (h : MatrixLinearNs718 v u p D) : IsArtinGaloisMemPred50 (Fin.cons u p : Fin (t + 1) → K) v := by
  have hu0 : v.ArtinGaloisNs3068 u 0 := v.artin_galois_iff_lem_442.2 (Or.inr (by rw [h.ord]; norm_num))
  have hu1 : v.ArtinGaloisNs3068 u 1 := v.artin_galois_iff_lem_442.2 (Or.inr (by rw [h.ord]))
  have h_step_hyp_26672 : zmodZmodDef v u = 0 := (matrix_linear_iff_lem_582 v u hu0).1 hu1
  refine ⟨?_, ?_⟩
  · intro i
    refine Fin.cases ?_ (fun a => ?_) i
    · simpa using hu0
    · simpa using h.ge a
  · have hrange : Set.range (fun i => zmodZmodDef v ((Fin.cons u p : Fin (t + 1) → K) i)) =
        insert 0 (Set.range fun a => zmodZmodDef v (p a)) := by
      ext z
      simp [Fin.exists_fin_succ, h_step_hyp_26672, eq_comm]
    have hadj : adjoin k (insert (0 : TensorRestricts v) (Set.range fun a => zmodZmodDef v (p a))) =
        adjoin k (Set.range fun a => zmodZmodDef v (p a)) := by
      apply le_antisymm
      · rw [adjoin_le_iff]
        intro z hz
        rcases hz with rfl | hz
        · exact zero_mem _
        · exact subset_adjoin _ _ hz
      · exact adjoin.mono _ _ _ (Set.subset_insert _ _)
    unfold mvpoly_poly_eq_lem_4
    rw [hrange, hadj, matrix_linear_eq_lem_254 _ h.ind, ht]
    norm_cast

theorem matrix_linear_prop_lem_624 [Algebra.EssFiniteType k K] (ht : Algebra.trdeg k K = (t + 1 : ℕ)) (v : Place k K)
    (u : K) (p : Fin t → K) (D : Fin (t + 1) → Derivation k K K) (h : MatrixLinearNs718 v u p D) :
    ∃ c : ℕ, ∀ a g, v.ArtinGaloisNs3068 g 0 → v.ArtinGaloisNs3068 (D a g) (-(c : ℤ)) := by
  have hb := matrix_linear_prop_lem_2386 ht (v := v) (by rw [h.ord]; exact one_ne_zero) h.ge h.ind
  have := matrix_linear_finite_lem_18 (Fin.cons u p : Fin (t + 1) → K) hb
  have hH := matrix_linear_prop_lem_1722 ht v u p D h
  obtain ⟨Z, IsConvexMeasureExistsPred82⟩ := submodule_iff_of_separable_lem (k := k) (Fin.cons u p : Fin (t + 1) → K)
  set c : ℕ := Z.sup fun z => (v.nat_deg_exists_lem z).natAbs + Finset.univ.sup fun a => (v.nat_deg_exists_lem (D a z)).natAbs with h_step_hyp_53444
  have hz : ∀ z ∈ Z, v.ArtinGaloisNs3068 z (-(c : ℤ)) ∧ ∀ a, v.ArtinGaloisNs3068 (D a z) (-(c : ℤ)) := by
    intro z h_eq_hyp_194
    have h1 : (v.nat_deg_exists_lem z).natAbs + (Finset.univ.sup fun a => (v.nat_deg_exists_lem (D a z)).natAbs) ≤ c :=
      Finset.le_sup (f := fun z => (v.nat_deg_exists_lem z).natAbs + Finset.univ.sup fun a => (v.nat_deg_exists_lem (D a z)).natAbs) h_eq_hyp_194
    refine ⟨(v.artin_galois_iff_lem_220 z).mono ?_, fun a => (v.artin_galois_iff_lem_220 (D a z)).mono ?_⟩
    · have := @Int.le_natAbs (-(v.nat_deg_exists_lem z)); rw [Int.natAbs_neg] at this
      omega
    · have h2 : (v.nat_deg_exists_lem (D a z)).natAbs ≤ Finset.univ.sup fun a => (v.nat_deg_exists_lem (D a z)).natAbs :=
        Finset.le_sup (f := fun a => (v.nat_deg_exists_lem (D a z)).natAbs) (Finset.mem_univ a)
      have := @Int.le_natAbs (-(v.nat_deg_exists_lem (D a z))); rw [Int.natAbs_neg] at this
      omega
  have hint : ∀ g, IsIntegral (Algebra.adjoin k (Set.range (Fin.cons u p : Fin (t + 1) → K))) g →
      ∀ a, v.ArtinGaloisNs3068 (D a g) (-(c : ℤ)) := by
    intro g hg a
    obtain ⟨f, -, hf⟩ := Submodule.mem_span_finset.1 ((IsConvexMeasureExistsPred82 g).1 hg)
    rw [← hf, map_sum]
    refine Place.ArtinGaloisNs3068.core_arithmetic_prop_lem_8 fun z h_eq_hyp_194 => ?_
    have hr := matrix_linear_prop_lem_1888 v u p D h (f z : K) (f z).2
    rw [Subalgebra.smul_def, smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    have e1 := hr.1.mul ((hz z h_eq_hyp_194).2 a)
    have e2 := (hz z h_eq_hyp_194).1.mul (hr.2 a)
    simp only [zero_add, add_zero] at e1 e2
    exact e1.add e2
  refine ⟨c, fun a g hg => ?_⟩
  obtain ⟨s, hs1, hsi, h_step_hyp_2384⟩ := artin_galois_exists_lem_176 (Fin.cons u p : Fin (t + 1) → K) hH hg
  have hs0 : s ≠ 0 := by
    intro e; rw [e, map_zero] at hs1; exact zero_ne_one hs1
  have hsg := hint _ h_step_hyp_2384 a
  have h_eq_hyp_5872 := hint _ hsi a
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at hsg
  have matrix_linear_eq_lem_9940 : v.ArtinGaloisNs3068 (s * D a g) (0 + -(c : ℤ)) := by
    have : s * D a g = (s * D a g + g * D a s) - g * D a s := by ring
    rw [this, zero_add]
    have matrix_linear_eq_lem_662 := hg.mul h_eq_hyp_5872
    rw [zero_add] at matrix_linear_eq_lem_662
    exact hsg.core_arithmetic_prop_lem_12 matrix_linear_eq_lem_662
  refine Place.ArtinGaloisNs3068.polynomial_rings_eq_lem_18 matrix_linear_eq_lem_9940 ?_
  rw [zero_add, v.artin_galois_iff_lem_208, hs1]
  exact lt_irrefl 1

theorem val_mem_lem_32 (v : Place k K) (x : K) (hx : v.ArtinGaloisNs3068 x 0) : x ∈ valDef_28 v := by
  rw [Place.artin_galois_iff_lem_30] at hx
  exact (Valuation.mem_valuationSubring_iff _ _).2 hx

theorem matrix_linear_eq_lem_13272 (v : Place k K) (x : K) (hx : x ∈ valDef_28 v) :
    zmodZmodDef v x = IsLocalRing.residue (valDef_28 v) ⟨x, hx⟩ := by
  simp [zmodZmodDef, hx]

theorem mvpoly_poly_ne_zero_lem_200 [Algebra.EssFiniteType k K] (ht : Algebra.trdeg k K = (t + 1 : ℕ)) (v : Place k K)
    (u : K) (p : Fin t → K) (D : Fin (t + 1) → Derivation k K K) (h : MatrixLinearNs718 v u p D) (x : K) (hx : v.ArtinGaloisNs3068 x 0) :
    ∃ G : Polynomial (MvPolynomial (Fin t) k), G ≠ 0 ∧
      G.eval₂ (MvPolynomial.aeval fun a => zmodZmodDef v (p a)).toRingHom (zmodZmodDef v x) = 0 := by
  set T : Fin (t + 1) → K := Fin.cons u p with hT
  have hu1 : v.ArtinGaloisNs3068 u 1 := (v.artin_galois_iff_lem_442.2 (Or.inr (by rw [h.ord])))
  have hb : IsTranscendenceBasis k T := matrix_linear_prop_lem_2386 ht (by rw [h.ord]; exact one_ne_zero) h.ge h.ind
  have := matrix_linear_finite_lem_18 T hb
  have hH := matrix_linear_prop_lem_1722 ht v u p D h
  set ψ : MvPolynomial (Fin t) k →ₐ[k] TensorRestricts v := MvPolynomial.aeval fun a => zmodZmodDef v (p a) with hψ
  have hinj : Function.Injective ψ := (algebraicIndependent_iff_injective_aeval).1 h.ind
  set A := Algebra.adjoin k (Set.range T) with hA
  have h_mem_hyp_292 : ∀ a ∈ A, v.ArtinGaloisNs3068 a 0 := by
    intro a ha
    induction ha using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [hT] using hu1.mono (by norm_num)
      · simpa [hT] using h.ge j
    | algebraMap c => exact v.artin_galois_eq_lem_1500 c
    | add a b _ _ ha hb => exact ha.add hb
    | mul a b _ _ ha hb => simpa using ha.mul hb

  have hmem : ∀ a : A, (a : K) ∈ valDef_28 v := fun a => val_mem_lem_32 v a (h_mem_hyp_292 a a.2)
  let f : A →+* valDef_28 v := (A.val.toRingHom).codRestrict (valDef_28 v) hmem
  let ρ : A →+* TensorRestricts v := (IsLocalRing.residue (valDef_28 v)).comp f
  have hρ : ∀ a : A, ρ a = zmodZmodDef v a := fun a => (matrix_linear_eq_lem_13272 v a (hmem a)).symm
  have hrange : ∀ a : A, ρ a ∈ ψ.range := by
    rintro ⟨a, ha⟩
    rw [hρ]
    induction ha using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      refine Fin.cases ?_ (fun j => ?_) i
      · have : zmodZmodDef v u = 0 := (matrix_linear_iff_lem_582 v u (hu1.mono (by norm_num))).1 hu1
        simp [hT, this]
      · exact ⟨MvPolynomial.X j, by simp [hψ, hT]⟩
    | algebraMap c =>
      refine ⟨MvPolynomial.C c, ?_⟩
      rw [matrix_linear_eq_lem_13272 v _ (artin_galois_mem_lem_718 v c)]
      simp [hψ]
      rfl
    | add a b ha' hb' ha hb =>
      have e : zmodZmodDef v (a + b) = zmodZmodDef v a + zmodZmodDef v b := by
        rw [matrix_linear_eq_lem_13272 v _ (val_mem_lem_32 v _ (h_mem_hyp_292 _ (A.add_mem ha' hb'))),
          matrix_linear_eq_lem_13272 v a (val_mem_lem_32 v _ (h_mem_hyp_292 _ ha')),
          matrix_linear_eq_lem_13272 v b (val_mem_lem_32 v _ (h_mem_hyp_292 _ hb')), ← map_add]
        rfl
      rw [e]; exact ψ.range.add_mem ha hb
    | mul a b ha' hb' ha hb =>
      have e : zmodZmodDef v (a * b) = zmodZmodDef v a * zmodZmodDef v b := by
        rw [matrix_linear_eq_lem_13272 v _ (val_mem_lem_32 v _ (h_mem_hyp_292 _ (A.mul_mem ha' hb'))),
          matrix_linear_eq_lem_13272 v a (val_mem_lem_32 v _ (h_mem_hyp_292 _ ha')),
          matrix_linear_eq_lem_13272 v b (val_mem_lem_32 v _ (h_mem_hyp_292 _ hb')), ← map_mul]
        rfl
      rw [e]; exact ψ.range.mul_mem ha hb

  let ρ' : A →+* ψ.range := ρ.codRestrict ψ.range hrange
  have hint : ∀ z, v.ArtinGaloisNs3068 z 0 → IsIntegral A z → IsIntegral ψ.range (zmodZmodDef v z) := by
    intro z hz ⟨P, h_step_hyp_1450, hP⟩
    have h_norm_sum_le_hyp_2 := val_mem_lem_32 v z hz
    refine ⟨P.map ρ', h_step_hyp_1450.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have e1 : (algebraMap ψ.range (TensorRestricts v)).comp ρ' = (IsLocalRing.residue (valDef_28 v)).comp f := by
      ext a; rfl
    have e2 : P.eval₂ f ⟨z, h_norm_sum_le_hyp_2⟩ = 0 := by
      apply Subtype.ext
      have := Polynomial.hom_eval₂ P f (SubringClass.subtype (valDef_28 v)) ⟨z, h_norm_sum_le_hyp_2⟩
      simp only [SubringClass.coe_subtype] at this
      have matrix_linear_eq_lem_9940 : (SubringClass.subtype (valDef_28 v)).comp f = algebraMap A K := by ext a; rfl
      rw [this, matrix_linear_eq_lem_9940, hP]
      rfl
    rw [e1, matrix_linear_eq_lem_13272 v z h_norm_sum_le_hyp_2, ← Polynomial.hom_eval₂, e2, map_zero]
  obtain ⟨s, hs1, hsi, h_step_hyp_19078⟩ := artin_galois_exists_lem_176 T hH hx
  have hs0 : v.ArtinGaloisNs3068 s 0 := v.artin_galois_iff_lem_30.2 (le_of_eq hs1)
  have h_step_hyp_6616 : v.ArtinGaloisNs3068 (s * x) 0 := by simpa using hs0.mul hx
  have hrs : zmodZmodDef v s ≠ 0 := by
    intro e
    have h1 := (matrix_linear_iff_lem_582 v s hs0).2 e
    rw [v.artin_galois_iff_lem_208, hs1] at h1
    exact lt_irrefl _ h1
  have hmul : zmodZmodDef v (s * x) = zmodZmodDef v s * zmodZmodDef v x := by
    rw [matrix_linear_eq_lem_13272 v _ (val_mem_lem_32 v _ h_step_hyp_6616), matrix_linear_eq_lem_13272 v s (val_mem_lem_32 v _ hs0),
      matrix_linear_eq_lem_13272 v x (val_mem_lem_32 v _ hx), ← map_mul]
    rfl
  have halg : IsAlgebraic ψ.range (zmodZmodDef v x) :=
    IsAlgebraic.of_mul (mem_nonZeroDivisors_of_ne_zero hrs) (hint s hs0 hsi).isAlgebraic
      (hmul ▸ (hint _ h_step_hyp_6616 h_step_hyp_19078).isAlgebraic)
  obtain ⟨G, h_ne_zero_hyp_1506, h_step_hyp_26470⟩ := halg
  let e := AlgEquiv.ofInjective ψ hinj
  refine ⟨G.map e.symm.toAlgHom.toRingHom, (Polynomial.map_ne_zero_iff e.symm.injective).2 h_ne_zero_hyp_1506, ?_⟩
  rw [Polynomial.eval₂_map]
  have matrix_linear_eq_lem_662 : ψ.toRingHom.comp e.symm.toAlgHom.toRingHom = algebraMap ψ.range (TensorRestricts v) := by
    ext w
    show ψ (e.symm w) = (w : TensorRestricts v)
    rw [← AlgEquiv.ofInjective_apply ψ hinj, AlgEquiv.apply_symm_apply]
  rw [matrix_linear_eq_lem_662, ← Polynomial.aeval_def, h_step_hyp_26470]

theorem poly_deriv_coeff_mem_lem_2 [Algebra.EssFiniteType k K] (ht : Algebra.trdeg k K = (t + 1 : ℕ)) (v : Place k K)
    (u : K) (p : Fin t → K) (D : Fin (t + 1) → Derivation k K K) (h : MatrixLinearNs718 v u p D) (x : K) (hx : v.ArtinGaloisNs3068 x 0) :
    ∃ f : Polynomial K, (∀ i, f.coeff i ∈ Algebra.adjoin k (Set.range p)) ∧ v.ArtinGaloisNs3068 (f.eval x) 1 ∧
      ¬ v.ArtinGaloisNs3068 (f.derivative.eval x) 1 := by
  obtain ⟨G, hG, h_ne_zero_hyp_1506⟩ := mvpoly_poly_ne_zero_lem_200 ht v u p D h x hx
  have hinj : Function.Injective (MvPolynomial.aeval fun a => zmodZmodDef v (p a) : MvPolynomial (Fin t) k →ₐ[k] TensorRestricts v) :=
    algebraicIndependent_iff_injective_aeval.1 h.ind
  obtain ⟨G', h1, h2⟩ := poly_deriv_ne_zero_of_inj_lem (MvPolynomial.aeval fun a => zmodZmodDef v (p a)).toRingHom hinj _ G hG h_ne_zero_hyp_1506
  refine ⟨G'.map (MvPolynomial.aeval p).toRingHom, fun i => ?_, ?_, ?_⟩
  · rw [Polynomial.coeff_map, Algebra.adjoin_range_eq_range_aeval]
    exact ⟨_, rfl⟩
  · obtain ⟨e1, e2⟩ := mvpoly_poly_eq_lem_2636 v p h.ge G' x hx
    exact (matrix_linear_iff_lem_582 v _ e1).2 (e2.trans h1)
  · rw [Polynomial.derivative_map]
    obtain ⟨e1, e2⟩ := mvpoly_poly_eq_lem_2636 v p h.ge (Polynomial.derivative G') x hx
    rw [matrix_linear_iff_lem_582 v _ e1, e2]
    exact h2

theorem matrix_linear_prop_of_poly_deriv_lem (v : Place k K) (u : K) (p : Fin t → K) (D : Fin (t + 1) → Derivation k K K)
    (h : MatrixLinearNs718 v u p D) (hres : ∀ x, v.ArtinGaloisNs3068 x 0 → ∃ f : Polynomial K, (∀ i, f.coeff i ∈ Algebra.adjoin k (Set.range p)) ∧
      v.ArtinGaloisNs3068 (f.eval x) 1 ∧ ¬ v.ArtinGaloisNs3068 (f.derivative.eval x) 1) (c : ℕ)
    (hc : ∀ a g, v.ArtinGaloisNs3068 g 0 → v.ArtinGaloisNs3068 (D a g) (-((c + 1 : ℕ) : ℤ))) : ∀ a g, v.ArtinGaloisNs3068 g 0 → v.ArtinGaloisNs3068 (D a g) (-(c : ℤ)) := by
  intro a x hx
  obtain ⟨f, h_step_hyp_40776, h1, h2⟩ := hres x hx
  have hu0 : u ≠ 0 := fun e => by have := h.ord; rw [e, v.artin_galois_eq_zero_lem_4] at this; exact zero_ne_one this
  have h_step_hyp_26520 : ∀ i, v.ArtinGaloisNs3068 (D a (f.coeff i)) 0 := fun i =>
    (matrix_linear_prop_lem_1888 v u p D h _ (Algebra.adjoin_mono (by
      rintro _ ⟨j, rfl⟩; exact ⟨j.succ, Fin.cons_succ _ _ _⟩) (h_step_hyp_40776 i))).2 a
  set y := f.eval x / u with hy
  have hfy : f.eval x = u * y := by rw [hy, mul_div_cancel₀ _ hu0]
  have hy0 : v.ArtinGaloisNs3068 y 0 := by
    refine Place.ArtinGaloisNs3068.polynomial_rings_eq_lem_18 (m := 1) (n := 0) (by rw [← hfy]; simpa using h1) ?_
    rw [v.artin_galois_iff_lem_16 hu0, h.ord]; norm_num
  have hS : v.ArtinGaloisNs3068 (f.sum fun i b => x ^ i * D a b) 0 := by
    refine Place.ArtinGaloisNs3068.core_arithmetic_prop_lem_8 fun i _ => ?_
    simpa using (by simpa using hx.pow i : v.ArtinGaloisNs3068 (x ^ i) 0).mul (h_step_hyp_26520 i)
  have h_step_hyp_36800 : v.ArtinGaloisNs3068 (D a u) 0 := by
    have := h.dual a 0
    rw [Fin.cons_zero] at this
    rw [this]; split_ifs
    · exact v.matrix_linear_eq_lem_7612
    · exact v.matrix_linear_eq_lem_12404 0
  have hDf : v.ArtinGaloisNs3068 (D a (f.eval x)) (-(c : ℤ)) := by
    rw [hfy, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    refine Place.ArtinGaloisNs3068.add ?_ ((by simpa using hy0.mul h_step_hyp_36800 : v.ArtinGaloisNs3068 (y * D a u) 0).mono (by omega))
    have := (v.artin_galois_iff_lem_220 u).mul (hc a y hy0)
    rw [h.ord] at this
    exact this.mono (by push_cast; omega)
  have mvpoly_poly_tot_deg_le_lem_206 : v.ArtinGaloisNs3068 (f.derivative.eval x * D a x) (0 + -(c : ℤ)) := by
    have e : f.derivative.eval x * D a x = D a (f.eval x) - f.sum fun i b => x ^ i * D a b := by
      rw [deriv_eq_of_poly_lem_6]; ring
    rw [e, zero_add]
    exact hDf.core_arithmetic_prop_lem_12 (hS.mono (by omega))
  exact Place.ArtinGaloisNs3068.polynomial_rings_eq_lem_18 mvpoly_poly_tot_deg_le_lem_206 (by simpa using h2)

theorem MatrixLinearNs718.polynomial_rings_prop_lem_2038 [Algebra.EssFiniteType k K] (ht : Algebra.trdeg k K = (t + 1 : ℕ)) {v : Place k K} {u : K}
    {p : Fin t → K} {D} (h : MatrixLinearNs718 v u p D) : WittSubspacePointsNs4 v D := by
  obtain ⟨c, hc⟩ := matrix_linear_prop_lem_624 ht v u p D h
  have hres := poly_deriv_coeff_mem_lem_2 ht v u p D h
  have key : ∀ n : ℕ, (∀ a g, v.ArtinGaloisNs3068 g 0 → v.ArtinGaloisNs3068 (D a g) (-(n : ℤ))) → WittSubspacePointsNs4 v D := by
    intro n
    induction n with
    | zero => intro hn a g hg; simpa using hn a g hg
    | succ n ih => intro hn; exact ih (matrix_linear_prop_of_poly_deriv_lem v u p D h hres n hn)
  exact key c hc
theorem matrix_linear_eq_lem_6972 (V : Derivation k K K) (u : K) (hu : u ≠ 0) (h_le_hyp_6386 : V u = 1) (n : ℤ) :
    V (u ^ n) = (n : K) * u ^ (n - 1) := by
  cases n with
  | ofNat m =>
    cases m with
    | zero => simp
    | succ m =>
      rw [Int.ofNat_eq_natCast, zpow_natCast, Derivation.leibniz_pow, h_le_hyp_6386]
      have : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℕ) := by omega
      rw [this, zpow_natCast]
      simp [nsmul_eq_mul]
  | negSucc m =>
    have : Int.negSucc m - 1 = Int.negSucc (m + 1) := by omega
    rw [this, zpow_negSucc, zpow_negSucc, Derivation.leibniz_inv, Derivation.leibniz_pow, h_le_hyp_6386]
    simp only [smul_eq_mul, nsmul_eq_mul, mul_one, Int.cast_negSucc]
    have hm : u ^ (m + 1) ≠ 0 := pow_ne_zero _ hu
    field_simp
    push_cast
    ring

theorem matrix_linear_ne_zero_lem_262 (v : Place k K) (a b : K) (ha : a ≠ 0) (ha0 : v.nat_deg_exists_lem a = 0) (hb : v.ArtinGaloisNs3068 b 1) :
    a + b ≠ 0 ∧ v.nat_deg_exists_lem (a + b) = 0 := by
  have h1 : ¬ v.ArtinGaloisNs3068 (a + b) 1 := by
    intro h
    have := h.core_arithmetic_prop_lem_12 hb
    rw [add_sub_cancel_right, v.artin_galois_iff_lem_16 ha] at this
    omega
  have coeff_ne_zero_of_val_lem : a + b ≠ 0 := fun e => h1 (by rw [e]; exact v.matrix_linear_eq_lem_12404 1)
  have h0 : v.ArtinGaloisNs3068 (a + b) 0 := ((v.artin_galois_iff_lem_16 ha).2 (by omega)).add (hb.mono (by omega))
  refine ⟨coeff_ne_zero_of_val_lem, ?_⟩
  rw [v.artin_galois_iff_lem_16 coeff_ne_zero_of_val_lem] at h0 h1
  omega
theorem matrix_linear_ne_zero_lem_136 {v : Place k K} {V : Derivation k K K} (hV : ∀ g, v.ArtinGaloisNs3068 g 0 → v.ArtinGaloisNs3068 (V g) 0) {u g : K} (hu : v.nat_deg_exists_lem u = 1)
    (h_le_hyp_6386 : V u = 1) (hg : v.nat_deg_exists_lem g ≠ 0) : V g ≠ 0 ∧ v.nat_deg_exists_lem (V g) = v.nat_deg_exists_lem g - 1 := by
  have : CharZero K := (RingHom.charZero_iff (algebraMap k K).injective).1 inferInstance
  have hu0 : u ≠ 0 := fun e => by rw [e, v.artin_galois_eq_zero_lem_4] at hu; exact absurd hu (by norm_num)
  have hg0 : g ≠ 0 := fun e => hg (by rw [e, v.artin_galois_eq_zero_lem_4])
  set n := v.nat_deg_exists_lem g with hn
  have h_nat_deg_hyp_74 : u ^ n ≠ 0 := zpow_ne_zero _ hu0
  set w := g / u ^ n with hw
  have hw0 : w ≠ 0 := div_ne_zero hg0 h_nat_deg_hyp_74
  have hwo : v.nat_deg_exists_lem w = 0 := by
    rw [hw, v.sum_prod_ne_zero_lem_10 hg0 h_nat_deg_hyp_74, v.artin_galois_eq_zero_lem_668, hu]; ring
  have h_step_hyp_46626 : g = u ^ n * w := by rw [hw]; field_simp
  have h_step_hyp_8528 : V g = u ^ (n - 1) * (n * w + u * V w) := by
    rw [h_step_hyp_46626, Derivation.leibniz, matrix_linear_eq_lem_6972 V u hu0 h_le_hyp_6386 n, smul_eq_mul, smul_eq_mul]
    have : u ^ n = u ^ (n - 1) * u := by
      rw [← zpow_add_one₀ hu0]; ring_nf
    rw [this]; ring
  have h_ne_zero_hyp_1976 : (n : K) ≠ 0 := Int.cast_ne_zero.2 hg
  have h_ne_zero_hyp_188 : (n : K) * w ≠ 0 := mul_ne_zero h_ne_zero_hyp_1976 hw0
  have h_step_hyp_41738 : v.nat_deg_exists_lem ((n : K) * w) = 0 := by
    rw [v.artin_galois_ne_zero_lem_4 h_ne_zero_hyp_1976 hw0, hwo]
    have : (n : K) = algebraMap k K (n : k) := by simp
    rw [this, v.artin_galois_ne_zero_lem_566]; simp
  have hb : v.ArtinGaloisNs3068 (u * V w) 1 := by
    have h1 : v.ArtinGaloisNs3068 u 1 := by have := v.artin_galois_iff_lem_220 u; rwa [hu] at this
    have h2 : v.ArtinGaloisNs3068 (V w) 0 := hV w ((v.artin_galois_iff_lem_16 hw0).2 (by omega))
    simpa using h1.mul h2
  obtain ⟨hc0, matrix_linear_eq_lem_10524⟩ := matrix_linear_ne_zero_lem_262 v _ _ h_ne_zero_hyp_188 h_step_hyp_41738 hb
  have hp : u ^ (n - 1) ≠ 0 := zpow_ne_zero _ hu0
  refine ⟨by rw [h_step_hyp_8528]; exact mul_ne_zero hp hc0, ?_⟩
  rw [h_step_hyp_8528, v.artin_galois_ne_zero_lem_4 hp hc0, matrix_linear_eq_lem_10524, v.artin_galois_eq_zero_lem_668, hu]; ring
theorem matrix_linear_eq_of_sum_lem_46 {D D' : Fin τ → Derivation k K K} {s : Fin τ → K} (h : ∀ a x, D a x = ∑ b, D a (s b) * D' b x)
    (y : Fin τ → K) : matrix_linear_eq_lem_128 D y = matrix_linear_eq_lem_128 D s * matrix_linear_eq_lem_128 D' y := by
  unfold matrix_linear_eq_lem_128
  rw [← Matrix.det_mul]
  congr 1
  ext a b
  simp only [Matrix.of_apply, Matrix.mul_apply, h a (y b)]
open Polynomial in
theorem deriv_eq_lem_34 (A : Subalgebra k K) (E : Derivation k K K) (hE : ∀ a : A, E (a : K) = 0) (x : K)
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
theorem matrix_linear_eq_zero_lem_746 (A : Subalgebra k K) (E : Derivation k K K) (hE : ∀ a : A, E (a : K) = 0) {x : K}
    (hx : IsAlgebraic A x) : E x = 0 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨p, hp0, hpx⟩ := hx
  suffices H : ∀ n, ∀ q : A[X], q.natDegree = n → q ≠ 0 → aeval x q = 0 → E x = 0 from H _ p rfl hp0 hpx
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro q matrix_linear_lt_lem_254 polynomial_rings_eq_lem_1442 h_ideal_hyp_46
    by_cases hd : aeval x (derivative q) = 0
    · by_cases hq' : derivative q = 0
      · exfalso
        have h0 : q.natDegree = 0 := Polynomial.derivative_eq_zero.mp hq'
        rw [Polynomial.eq_C_of_natDegree_eq_zero h0] at h_ideal_hyp_46 polynomial_rings_eq_lem_1442
        simp only [Polynomial.aeval_C] at h_ideal_hyp_46
        apply polynomial_rings_eq_lem_1442
        have hc : q.coeff 0 = 0 := (FaithfulSMul.algebraMap_injective A K) (by rw [h_ideal_hyp_46, map_zero])
        rw [hc, Polynomial.C_0]
      · have hlt : (derivative q).natDegree < n := by
          rw [← matrix_linear_lt_lem_254]
          apply natDegree_derivative_lt
          intro h0
          exact hq' (derivative_of_natDegree_zero h0)
        exact ih _ hlt _ rfl hq' hd
    · have := deriv_eq_lem_34 A E hE x q
      rw [h_ideal_hyp_46, map_zero] at this
      exact (mul_eq_zero.mp this.symm).resolve_left hd
theorem matrix_det_ne_zero_lem_10 {D : Fin τ → Derivation k K K} {s s' : Fin τ → K} (h : ∀ a b, D a (s b) = if a = b then 1 else 0)
    (hs' : IsTranscendenceBasis k s') : matrix_linear_eq_lem_128 D s' ≠ 0 := by
  classical
  intro h0
  unfold matrix_linear_eq_lem_128 at h0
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
  have h_step_hyp_778 : ∀ b, (∑ a, c a • D a) (s' b) = 0 := by
    intro b
    rw [hE]
    have := congrFun hc b
    simpa [Matrix.vecMul, dotProduct] using this
  have hA : ∀ a : Algebra.adjoin k (Set.range s'), (∑ a, c a • D a) (a : K) = 0 := by
    intro a
    have := Derivation.eqOn_adjoin (D1 := ∑ a, c a • D a) (D2 := 0) (s := Set.range s')
      (by rintro _ ⟨b, rfl⟩; simp only [Derivation.zero_apply]; exact h_step_hyp_778 b) a.2
    simpa using this
  have halg := hs'.isAlgebraic
  apply hc0
  funext b
  have := matrix_linear_eq_zero_lem_746 _ _ hA (halg.isAlgebraic (s b))
  rw [hE] at this
  simpa [h] using this
theorem MatrixLinearNs718.matrix_linear_eq_lem_11718 {v : Place k K} {u : K} {p : Fin t → K} {D} (h : MatrixLinearNs718 v u p D) (x : K) :
    matrix_linear_eq_lem_128 D (Fin.cons x p) = D 0 x := by
  have h0 : ∀ j : Fin t, D 0 (p j) = 0 := by
    intro j
    have hd := h.dual 0 j.succ
    simpa [(Fin.succ_ne_zero j).symm] using hd
  have coreArithmeticDef_2274 : (Matrix.of fun a b => D a ((Fin.cons x p : Fin (t + 1) → K) b)).submatrix Fin.succ
      (Fin.succAbove 0) = 1 := by
    ext a b
    have hd := h.dual a.succ b.succ
    simp only [Fin.cons_succ, Fin.succ_inj] at hd
    simp [Matrix.one_apply, hd]
  unfold matrix_linear_eq_lem_128
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, coreArithmeticDef_2274]
  simp [h0]
theorem det_prop_of_matrix_lem_4 {v : Place k K} {n : ℕ} (M : Matrix (Fin n) (Fin n) K)
    (hM : ∀ a b, v.ArtinGaloisNs3068 (M a b) 0) : v.ArtinGaloisNs3068 M.det 0 := by
  let M' : Matrix (Fin n) (Fin n) (valDef_28 v) := fun a b =>
    ⟨M a b, (Valuation.mem_valuationSubring_iff _ _).2 (v.artin_galois_iff_lem_30.1 (hM a b))⟩
  have h1 : ((valDef_28 v).subtype).mapMatrix M' = M := by
    ext a b; rfl
  have h2 := RingHom.map_det (valDef_28 v).subtype M'
  rw [h1] at h2
  rw [v.artin_galois_iff_lem_30, ← h2]
  exact (Valuation.mem_valuationSubring_iff _ _).1 (M'.det).2
theorem MatrixLinearNs718.matrix_linear_ne_zero_lem_170 [Algebra.EssFiniteType k K] (ht : Algebra.trdeg k K = (t + 1 : ℕ)) {v : Place k K} {u u' : K}
    {p p' : Fin t → K} {D} (h : MatrixLinearNs718 v u p D) (hu : v.nat_deg_exists_lem u' ≠ 0) (hp : ∀ a, v.ArtinGaloisNs3068 (p' a) 0)
    (hi : AlgebraicIndependent k fun a => zmodZmodDef v (p' a)) :
    matrix_linear_eq_lem_128 D (Fin.cons u' p') ≠ 0 ∧ v.nat_deg_exists_lem (matrix_linear_eq_lem_128 D (Fin.cons u' p')) = v.nat_deg_exists_lem u' - 1 := by
  classical
  have hu1 : v.nat_deg_exists_lem u ≠ 0 := by rw [h.ord]; norm_num
  have hs' : IsTranscendenceBasis k (Fin.cons u p' : Fin (t + 1) → K) := matrix_linear_prop_lem_2386 ht hu1 hp hi
  have hs : IsTranscendenceBasis k (Fin.cons u p : Fin (t + 1) → K) := matrix_linear_prop_lem_2386 ht hu1 h.ge h.ind
  obtain ⟨D', hD'⟩ := polynomial_rings_eq_lem_2502 hs'
  have h' : MatrixLinearNs718 v u p' D' := ⟨h.ord, hp, hi, hD'⟩
  have hK : WittSubspacePointsNs4 v D := MatrixLinearNs718.polynomial_rings_prop_lem_2038 ht h
  have hK' : WittSubspacePointsNs4 v D' := MatrixLinearNs718.polynomial_rings_prop_lem_2038 ht h'
  have e1 : matrix_linear_eq_lem_128 D (Fin.cons u' p') = matrix_linear_eq_lem_128 D (Fin.cons u p') * D' 0 u' := by
    rw [← MatrixLinearNs718.matrix_linear_eq_lem_11718 h' u']
    exact matrix_linear_eq_of_sum_lem_46 (fun a x => (sum_eq_lem_1048 hs' hD').2 (D a) x) _
  have e2 : matrix_linear_eq_lem_128 D' (Fin.cons u p') = matrix_linear_eq_lem_128 D' (Fin.cons u p) * matrix_linear_eq_lem_128 D (Fin.cons u p') :=
    matrix_linear_eq_of_sum_lem_46 (fun a x => (sum_eq_lem_1048 hs h.dual).2 (D' a) x) _
  have matrix_linear_eq_lem_9940 : matrix_linear_eq_lem_128 D' (Fin.cons u p') = 1 := by
    rw [MatrixLinearNs718.matrix_linear_eq_lem_11718 h' u]; simpa using hD' 0 0
  have hu0 : v.ArtinGaloisNs3068 u 0 := v.artin_galois_iff_lem_442.2 (Or.inr (by rw [h.ord]; norm_num))
  have hy : ∀ b, v.ArtinGaloisNs3068 ((Fin.cons u p' : Fin (t + 1) → K) b) 0 := fun b => by
    refine Fin.cases ?_ ?_ b <;> simp [hu0, hp]
  have hy2 : ∀ b, v.ArtinGaloisNs3068 ((Fin.cons u p : Fin (t + 1) → K) b) 0 := fun b => by
    refine Fin.cases ?_ ?_ b <;> simp [hu0, h.ge]
  have g1 : v.ArtinGaloisNs3068 (matrix_linear_eq_lem_128 D (Fin.cons u p')) 0 := by
    unfold matrix_linear_eq_lem_128
    exact det_prop_of_matrix_lem_4 _ fun a b => by simpa using hK a _ (hy b)
  have g2 : v.ArtinGaloisNs3068 (matrix_linear_eq_lem_128 D' (Fin.cons u p)) 0 := by
    unfold matrix_linear_eq_lem_128
    exact det_prop_of_matrix_lem_4 _ fun a b => by simpa using hK' a _ (hy2 b)
  have matrix_linear_eq_lem_662 : matrix_linear_eq_lem_128 D' (Fin.cons u p) * matrix_linear_eq_lem_128 D (Fin.cons u p') = 1 := e2.symm.trans matrix_linear_eq_lem_9940
  have hm0 : matrix_linear_eq_lem_128 D (Fin.cons u p') ≠ 0 := right_ne_zero_of_mul_eq_one matrix_linear_eq_lem_662
  have h_ne_zero_hyp_2012 : matrix_linear_eq_lem_128 D' (Fin.cons u p) ≠ 0 := left_ne_zero_of_mul_eq_one matrix_linear_eq_lem_662
  have matrix_linear_le_lem_2040 := congrArg v.nat_deg_exists_lem matrix_linear_eq_lem_662
  rw [v.artin_galois_ne_zero_lem_4 h_ne_zero_hyp_2012 hm0, v.artin_galois_eq_zero_lem_10] at matrix_linear_le_lem_2040
  have polynomial_rings_le_lem_1078 := (v.artin_galois_iff_lem_16 hm0).1 g1
  have core_arithmetic_le_lem_1400 := (v.artin_galois_iff_lem_16 h_ne_zero_hyp_2012).1 g2
  have hm : v.nat_deg_exists_lem (matrix_linear_eq_lem_128 D (Fin.cons u p')) = 0 := by omega
  have hd := matrix_linear_ne_zero_lem_136 (V := D' 0) (fun g hg => hK' 0 g hg) h.ord (by simpa using hD' 0 0) hu
  refine ⟨?_, ?_⟩
  · rw [e1]; exact mul_ne_zero hm0 hd.1
  · rw [e1, v.artin_galois_ne_zero_lem_4 hm0 hd.1, hm, hd.2]; ring
theorem matrix_linear_mem_lem_1090 (E : IntermediateField k K) (s : Set K) (hs : s ⊆ E)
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

theorem poly_deriv_mem_lem_10 (E : IntermediateField k K) (s : Set K) (hs : s ⊆ E)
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
    have ha := matrix_linear_mem_lem_1090 E s hs V hV (a : K) a.2
    have e1 : Polynomial.aeval x (Polynomial.monomial n a) = (a : K) * x ^ n := by
      rw [Polynomial.aeval_monomial]; rfl
    have e2 : Polynomial.aeval x (Polynomial.derivative (Polynomial.monomial n a))
        = (a : K) * (n : K) * x ^ (n - 1) := by
      rw [Polynomial.derivative_monomial, Polynomial.aeval_monomial, map_mul, map_natCast]; rfl
    refine ⟨by rw [e1]; exact mul_mem ha.1 (pow_mem hx n), ?_⟩
    have matrix_linear_eq_lem_9940 : V (Polynomial.aeval x (Polynomial.monomial n a))
        - Polynomial.aeval x (Polynomial.derivative (Polynomial.monomial n a)) * V x
        = x ^ n * V (a : K) := by
      rw [e1, e2, Derivation.leibniz, Derivation.leibniz_pow]
      simp only [smul_eq_mul, nsmul_eq_mul]; ring
    rw [matrix_linear_eq_lem_9940]; exact mul_mem (pow_mem hx n) ha.2

theorem matrix_linear_mem_lem_2816 (E : IntermediateField k K) (s : Set K) (hs : s ⊆ E)
    (hE : ∀ x ∈ E, IsAlgebraic (adjoin k s) x)
    (V : Derivation k K K) (hV : ∀ x ∈ s, V x ∈ E) (x : K) (hx : x ∈ E) : V x ∈ E := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have : CharZero (adjoin k s) := charZero_of_injective_algebraMap (algebraMap k (adjoin k s)).injective
  have hint : IsIntegral (adjoin k s) x := (hE x hx).isIntegral
  set p := minpoly (adjoin k s) x
  have hsep : p.Separable := (minpoly.irreducible hint).separable
  have h0 : Polynomial.aeval x p = 0 := minpoly.aeval _ _
  have hd := hsep.aeval_derivative_ne_zero h0
  have hP := poly_deriv_mem_lem_10 E s hs V hV x hx p
  have hQ := (poly_deriv_mem_lem_10 E s hs V hV x hx (Polynomial.derivative p)).1
  rw [h0, V.map_zero, zero_sub] at hP
  have : V x = -(-(Polynomial.aeval x (Polynomial.derivative p) * V x)) / Polynomial.aeval x (Polynomial.derivative p) := by
    field_simp
  rw [this]
  exact div_mem (neg_mem hP.2) hQ

theorem core_arithmetic_eq_of_inj_lem_68 (E : IntermediateField k K) (s : Set K) (hs : s ⊆ E) (hE : ∀ x ∈ E, IsAlgebraic (adjoin k s) x)
    (V : Derivation k K K) (hV : ∀ x ∈ s, V x ∈ E) : ∃ V' : Derivation k E E, ∀ x, (V' x : K) = V x := by
  have key : ∀ x : E, V x ∈ E := fun x => matrix_linear_mem_lem_2816 E s hs hE V hV x x.2
  refine ⟨{
      toFun := fun x => ⟨V x, key x⟩
      map_add' := fun x y => by ext; simp
      map_smul' := fun c x => by ext; simp
      map_one_eq_zero' := by ext; simp
      leibniz' := fun a b => by ext; simp [Derivation.leibniz] }, fun x => rfl⟩
theorem matrix_linear_eq_zero_lem_496 (s : Set K) (V : Derivation k K K) (hV : ∀ x ∈ s, V x = 0) {y : K}
    (hy : y ∈ adjoin k s) : V y = 0 := by
  induction hy using IntermediateField.adjoin_induction with
  | mem x hx => exact hV x hx
  | algebraMap x => exact V.map_algebraMap x
  | add x y _ _ h1 h2 => rw [map_add, h1, h2, add_zero]
  | inv x _ h => rw [Derivation.leibniz_inv, h, smul_zero]
  | mul x y _ _ h1 h2 => rw [Derivation.leibniz, h1, h2, smul_zero, smul_zero, add_zero]

theorem poly_deriv_eq_lem_50 (F : IntermediateField k K) (V : Derivation k K K) (hF : ∀ y ∈ F, V y = 0)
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

theorem matrix_linear_eq_zero_lem_1274 (s : Set K) (V : Derivation k K K) (hV : ∀ x ∈ s, V x = 0) {x : K} (hx : IsAlgebraic (adjoin k s) x) :
    V x = 0 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  set F := adjoin k s
  have hF : ∀ y ∈ F, V y = 0 := fun y hy => matrix_linear_eq_zero_lem_496 s V hV hy
  have hint : IsIntegral F x := hx.isIntegral
  have hsep : (minpoly F x).Separable := (minpoly.irreducible hint).separable
  have h0 : Polynomial.aeval x (minpoly F x) = 0 := minpoly.aeval F x
  have hd := hsep.aeval_derivative_ne_zero h0
  have := poly_deriv_eq_lem_50 F V hF x (minpoly F x)
  rw [h0, map_zero] at this
  exact (mul_eq_zero.mp this.symm).resolve_left hd
theorem matrix_linear_eq_lem_1106 (D : Derivation k K K) (Δ x : K) (m : ℕ) :
    Δ ^ (m + 2) * D x = Δ * (Δ * D (Δ ^ m * x)) - (m : K) * (Δ * D Δ) * (Δ ^ m * x) := by
  rw [Derivation.leibniz, Derivation.leibniz_pow]
  rcases m with _ | m
  · simp
    ring
  · simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
    push_cast
    ring

theorem matrix_linear_mem_lem_2052 (B : Subalgebra k K) (D : ι → Derivation k K K) {Δ : K} (hΔ : Δ ∈ B) (h : ∀ a, ∀ g ∈ B, Δ * D a g ∈ B)
    (l : List ι) {g : K} (hg : g ∈ B) : Δ ^ (2 * l.length) * deriv_sum_eq_of_coeff_lem D l g ∈ B := by
  induction l with
  | nil => simpa [deriv_sum_eq_of_coeff_lem] using hg
  | cons a l ih =>
    have e : deriv_sum_eq_of_coeff_lem D (a :: l) g = D a (deriv_sum_eq_of_coeff_lem D l g) := rfl
    rw [e, List.length_cons, show 2 * (l.length + 1) = 2 * l.length + 2 by ring, matrix_linear_eq_lem_1106]
    exact B.sub_mem (B.mul_mem hΔ (h a _ ih)) (B.mul_mem (B.mul_mem (Subalgebra.natCast_mem B _) (h a Δ hΔ)) ih)
theorem submodule_eq_of_supp_deg_lem {i : ℕ} (D : Fin t → Derivation k K K) (V : Set K) (h : ∀ a : (Fin t →₀ ℕ) →₀ K,
    (∀ α ∈ a.support, α.degree ≤ i) → (∀ g ∈ V, (a.sum fun α r => r * deriv_sum_eq_of_coeff_lem D α.toMultiset.toList g) = 0) → a = 0) :
    Submodule.span K ((fun g : K => fun α : MatrixLinearNs1768 t i => deriv_sum_eq_of_coeff_lem D α.1.toMultiset.toList g) '' V) = ⊤ := by
  classical
  set Φ : K → MatrixLinearNs1768 t i → K := fun g α => deriv_sum_eq_of_coeff_lem D α.1.toMultiset.toList g with hΦ
  by_contra coeff_ne_zero_of_val_lem
  obtain ⟨x, hx⟩ : ∃ x : MatrixLinearNs1768 t i → K, x ∉ Submodule.span K (Φ '' V) := by
    by_contra hc
    push Not at hc
    exact coeff_ne_zero_of_val_lem (Submodule.eq_top_iff'.2 hc)
  obtain ⟨f, hfx, hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  set c : MatrixLinearNs1768 t i → K := fun α => f (Pi.single α 1) with hc
  have hfc : ∀ y : MatrixLinearNs1768 t i → K, f y = ∑ α, c α * y α := by
    intro y
    rw [LinearMap.pi_apply_eq_sum_univ f y]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [smul_eq_mul, mul_comm, hc]
    congr 2
    ext β
    simp [Pi.single_apply, eq_comm]
  let e : MatrixLinearNs1768 t i → (Fin t →₀ ℕ) := fun α => α.1
  have he : Function.Injective e := fun α β hαβ => Subtype.ext hαβ
  let c' : MatrixLinearNs1768 t i →₀ K := Finsupp.equivFunOnFinite.symm c
  have hc' : ∀ α, c' α = c α := fun α => rfl
  set a : (Fin t →₀ ℕ) →₀ K := Finsupp.mapDomain e c' with ha
  have hsum : ∀ g, (a.sum fun α r => r * deriv_sum_eq_of_coeff_lem D α.toMultiset.toList g) = f (Φ g) := by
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
  have hV : ∀ g ∈ V, (a.sum fun α r => r * deriv_sum_eq_of_coeff_lem D α.toMultiset.toList g) = 0 := by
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

theorem matrix_linear_ne_zero_of_supp_deg_lem {i : ℕ} (D : Fin t → Derivation k K K) (V : Set K) (h : ∀ a : (Fin t →₀ ℕ) →₀ K,
    (∀ α ∈ a.support, α.degree ≤ i) → (∀ g ∈ V, (a.sum fun α r => r * deriv_sum_eq_of_coeff_lem D α.toMultiset.toList g) = 0) → a = 0) :
    ∃ g : MatrixLinearNs1768 t i → K, (∀ β, g β ∈ V) ∧ convexMeasureDef_860 D g ≠ 0 := by
  classical
  have h_mem_hyp_2074 := submodule_eq_of_supp_deg_lem D V h
  set Φ : K → MatrixLinearNs1768 t i → K := fun g α => deriv_sum_eq_of_coeff_lem D α.1.toMultiset.toList g with hΦ
  obtain ⟨b, hbs, h_eq_hyp_8328, hli⟩ := exists_linearIndependent K (Φ '' V)
  have htop : ⊤ ≤ Submodule.span K (Set.range ((↑) : b → MatrixLinearNs1768 t i → K)) := by
    rw [Subtype.range_coe, h_eq_hyp_8328, h_mem_hyp_2074]
  let B := Module.Basis.mk hli htop
  let e : b ≃ MatrixLinearNs1768 t i := B.indexEquiv (Pi.basisFun K (MatrixLinearNs1768 t i))
  have hmem : ∀ β : MatrixLinearNs1768 t i, ∃ g ∈ V, Φ g = (e.symm β).1 := fun β => hbs (e.symm β).2
  choose g hgV h_ne_zero_hyp_2060 using hmem
  refine ⟨g, hgV, ?_⟩
  have hcols : LinearIndependent K fun β => Φ (g β) := by
    have : (fun β => Φ (g β)) = (fun w : b => (w : MatrixLinearNs1768 t i → K)) ∘ e.symm := by
      funext β
      exact h_ne_zero_hyp_2060 β
    rw [this]
    exact hli.comp _ e.symm.injective
  unfold convexMeasureDef_860
  have hu : IsUnit (Matrix.of fun α β : MatrixLinearNs1768 t i => deriv_sum_eq_of_coeff_lem D α.1.toMultiset.toList (g β)) := by
    rw [← Matrix.linearIndependent_cols_iff_isUnit]
    convert hcols using 1
    funext β α
    rfl
  exact ((Matrix.isUnit_iff_isUnit_det _).1 hu).ne_zero

end
end ArtinGaloisNs3042
