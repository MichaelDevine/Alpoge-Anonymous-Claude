import Proofs.Valuation.ValuationDerivationMatrixEq7
import Proofs.IntermediateField.IntermediateFieldDerivationPoly29
import Proofs.MvPolynomial.MvpolyLinIndepLinearMap

noncomputable section

namespace aux_sym_5167.AuxNs1180

open IntermediateField MvPolynomial AuxNs228 AuxNs4873

variable {M r : ℕ} (X : AuxNs2966 M) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ)

open Classical in
def aux_sym_199 (O : ValuationSubring X.K) : ℕ :=
  if (∀ q : ℚ, algebraMap ℚ X.K q ∈ O) → ∃ b, auxDef_5983 X O b ∧ aux_sym_10349 X B O b then 1 else 0

theorem eq_of_alg_hom_lem_204 {O : ValuationSubring X.K}
    (h : (∀ q : ℚ, algebraMap ℚ X.K q ∈ O) → ∃ b, auxDef_5983 X O b ∧ aux_sym_10349 X B O b) : aux_sym_199 X B O = 1 := by
  unfold aux_sym_199
  split_ifs
  rfl

theorem eq_zero_of_alg_hom_lem_22 {O : ValuationSubring X.K}
    (h : ¬((∀ q : ℚ, algebraMap ℚ X.K q ∈ O) → ∃ b, auxDef_5983 X O b ∧ aux_sym_10349 X B O b)) : aux_sym_199 X B O = 0 := by
  unfold aux_sym_199
  split_ifs
  rfl

theorem matrix_det_eq_lem_62 {O : ValuationSubring X.K} (w : Fin X.n → O) :
    (Matrix.of fun i j => aux_sym_10484 X i (w j : X.K)).det = aux_sym_211 (fun j => X.D j) fun l => (w l : X.K) := by
  rw [← Matrix.det_transpose]
  rfl

theorem aux_eq_lem_16319 {K : Type} [Field K] {O : ValuationSubring K} {y : K} (hy : y ≠ 0)
    (h₁ : y ∈ O) (h₂ : y⁻¹ ∈ O) : O.valuation y = 1 := by
  have aux_sym_8036 : O.valuation y ≠ 0 := (Valuation.ne_zero_iff _).2 hy
  have h₂' := (O.valuation_le_one_iff _).2 h₂
  rw [map_inv₀] at h₂'
  exact le_antisymm ((O.valuation_le_one_iff _).2 h₁) ((inv_le_one₀ (zero_lt_iff.2 aux_sym_8036)).1 h₂')

theorem aux_lem_7012 {O : ValuationSubring X.K} (hO : ∀ q : ℚ, algebraMap ℚ X.K q ∈ O) :
    ∃ b, auxDef_5983 X O b := by
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ (fun i => O.valuation (X.x i))
    Finset.univ_nonempty
  have aux_sym_989 : O.valuation (X.x b) ≠ 0 := by
    intro h0
    have h1 := hb 0 (Finset.mem_univ _)
    rw [h0, X.one, map_one] at h1
    exact absurd h1 (not_le.2 zero_lt_one)
  refine ⟨b, hO, fun h => aux_sym_989 (by rw [h, map_zero]), fun i => ?_⟩
  rw [← O.valuation_le_one_iff, map_div₀]
  exact (div_le_one₀ (zero_lt_iff.2 aux_sym_989)).2 (hb i (Finset.mem_univ _))

theorem aux_lem_23319 {m : ℕ} {f : X.K} (hf : ∀ O b, auxDef_5983 X O b → ∃ u : Fin X.n → X.K,
    (∀ l, u l ≠ 0) ∧ O.valuation f ≤ O.valuation (X.aux_sym_219 u) ^ m ∧ (aux_sym_10349 X B O b → ∀ l, O.valuation (u l) = 1)) :
    AuxNs60 (aux_sym_10484 X) (aux_sym_199 X B) m f := by
  classical
  intro O _ hk π hπ
  have hO : ∀ q : ℚ, algebraMap ℚ X.K q ∈ O := fun q => by simpa using mem_of_alg_hom_lem_2 X hk q
  by_cases hμ : (∀ q : ℚ, algebraMap ℚ X.K q ∈ O) → ∃ b, auxDef_5983 X O b ∧ aux_sym_10349 X B O b
  · obtain ⟨b, aux_sym_7472, hoff⟩ := hμ hO
    obtain ⟨u, -, hfu, hU⟩ := hf O b aux_sym_7472
    have aux_sym_6589 : O.valuation (X.aux_sym_219 u) = O.valuation (aux_sym_211 (fun j => X.D j) u) :=
      aux_eq_lem_937 O _ (hU hoff)
    refine ⟨fun l => ⟨u l, (O.valuation_le_one_iff _).1 (hU hoff l).le⟩, ?_⟩
    rw [matrix_det_eq_lem_62, eq_of_alg_hom_lem_204 X B hμ, ceilDiv_one, Nat.sub_self, pow_zero, mul_one, ← aux_sym_6589]
    exact hfu
  · obtain ⟨b, aux_sym_7472⟩ := aux_lem_7012 X hO
    obtain ⟨u, hu0, hfu, -⟩ := hf O b aux_sym_7472
    obtain ⟨w, hw, hwv⟩ := aux_le_lem_4643 O (fun j => X.D j) hπ hu0
    refine ⟨fun l => ⟨w l, hw l⟩, ?_⟩
    rw [matrix_det_eq_lem_62, eq_zero_of_alg_hom_lem_22 X B hμ, ceilDiv_zero, Nat.sub_zero, map_mul, map_pow]
    calc O.valuation f * O.valuation (π : X.K) ^ m ≤ O.valuation (X.aux_sym_219 u) ^ m * O.valuation (π : X.K) ^ m :=
          mul_le_mul_left hfu _
      _ = (O.valuation (π : X.K) * O.valuation (X.aux_sym_219 u)) ^ m := by rw [mul_pow, mul_comm]
      _ ≤ _ := pow_le_pow_left' hwv m

theorem aux_lem_2548 (hn : 0 < X.n) {m : ℕ} (hm : 0 < m) {g : X.K} (hg : g ≠ 0)
    (h : AuxNs60 (aux_sym_10484 X) (aux_sym_199 X B) m g) : X.AuxNs6166 B m 0 g := by
  classical
  intro O b hO hb hi
  have h_step_14422 := aux_lem_13536 X hn hO
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  have aux_sym_5293 : (π : X.K) ≠ 0 := fun h0 => hπ.ne_zero (Subtype.ext h0)
  have hq : ∀ q : ℚ, algebraMap ℚ X.K q ∈ O := hO.1
  obtain ⟨w, hw⟩ := h O h_step_14422 (alg_hom_mem_lem_19 X hq) π hπ
  rw [matrix_det_eq_lem_62] at hw
  have aux_sym_5952 : aux_sym_211 (fun j => X.D j) (fun l => (w l : X.K)) ≠ 0 := by
    intro h0
    rw [h0, map_zero, zero_pow hm.ne'] at hw
    apply hg
    have h1 : g * (π : X.K) ^ (m - m ⌈/⌉ aux_sym_199 X B O) = 0 := (Valuation.zero_iff _).1 (le_antisymm hw zero_le)
    exact (mul_eq_zero.1 h1).resolve_right (pow_ne_zero _ aux_sym_5293)
  by_cases hμ : (∀ q : ℚ, algebraMap ℚ X.K q ∈ O) → ∃ b, auxDef_5983 X O b ∧ aux_sym_10349 X B O b
  · rw [eq_of_alg_hom_lem_204 X B hμ, ceilDiv_one, Nat.sub_self, pow_zero, mul_one] at hw
    have hunit : ∀ l, IsUnit (if IsUnit (w l) then w l else w l + 1) := by
      intro l
      split_ifs with h
      · exact h
      · have h1 := IsLocalRing.isUnit_or_isUnit_one_sub_self (-w l)
        rw [IsUnit.neg_iff, sub_neg_eq_add, add_comm] at h1
        exact h1.resolve_left h
    let w' : Fin X.n → O := fun l => if IsUnit (w l) then w l else w l + 1
    have hv1 : ∀ l, O.valuation (w' l : X.K) = 1 := fun l => (O.valuation_eq_one_iff _).1 (hunit l)
    have h_step_4656 : aux_sym_211 (fun j => X.D j) (fun l => (w' l : X.K)) = aux_sym_211 (fun j => X.D j) fun l => (w l : X.K) := by
      unfold aux_sym_211
      congr 1
      ext i j
      by_cases h : IsUnit (w i) <;> simp [w', h]
    have hvol : O.valuation (X.aux_sym_219 fun l => (w' l : X.K)) =
        O.valuation (aux_sym_211 (fun j => X.D j) fun l => (w l : X.K)) := by
      rw [← h_step_4656]
      exact aux_eq_lem_937 O _ hv1
    have h_step_1897 : X.aux_sym_219 (fun l => (w' l : X.K)) ≠ 0 := fun h0 => aux_sym_5952 (by
      rw [h0, map_zero, eq_comm, Valuation.zero_iff] at hvol
      exact hvol)
    refine ⟨fun l => (w' l : X.K), h_step_1897, ?_, fun _ l => hv1 l⟩
    rw [pow_zero, one_mul, ← O.valuation_le_one_iff, map_div₀, map_pow, hvol]
    exact (div_le_one₀ (zero_lt_iff.2 (pow_ne_zero _ ((Valuation.ne_zero_iff _).2 aux_sym_5952)))).2 hw
  · rw [eq_zero_of_alg_hom_lem_22 X B hμ, ceilDiv_zero, Nat.sub_zero, map_mul, map_pow] at hw
    obtain ⟨u, hu, hle⟩ := ne_zero_of_alg_hom_lem_16 O (fun j => X.D j) hq hO.2.1 X.basis hπ (fun l => (w l).2) aux_sym_5952
    refine ⟨u, hu, ?_, fun hoff => ((not_imp.1 hμ).2 ⟨b, ⟨hq, hb, hi⟩, hoff⟩).elim⟩
    have h_step_13236 : 0 < O.valuation (π : X.K) ^ m := zero_lt_iff.2 (pow_ne_zero _ ((Valuation.ne_zero_iff _).2 aux_sym_5293))
    have hvu : O.valuation (aux_sym_10069 (fun j => X.D j) u) ≠ 0 := (Valuation.ne_zero_iff _).2 hu
    rw [pow_zero, one_mul, ← O.valuation_le_one_iff, map_div₀, map_pow]
    refine (div_le_one₀ (zero_lt_iff.2 (pow_ne_zero _ hvu))).2 ((mul_le_mul_iff_left₀ h_step_13236).1 ?_)
    calc O.valuation g * O.valuation (π : X.K) ^ m ≤ O.valuation (aux_sym_211 (fun j => X.D j) fun l => (w l : X.K)) ^ m := hw
      _ ≤ (O.valuation (π : X.K) * O.valuation (aux_sym_10069 (fun j => X.D j) u)) ^ m := pow_le_pow_left' hle m
      _ = O.valuation (X.aux_sym_219 u) ^ m * O.valuation (π : X.K) ^ m := by rw [mul_pow, mul_comm]; rfl

theorem aux_lem_8113 {k K : Type} [Field k] [Field K] [Algebra k K] {L₁ L₂ : IntermediateField k K}
    (hle : L₁ ≤ L₂) [Algebra.IsAlgebraic L₁ K] : Algebra.IsAlgebraic L₂ K := by
  let : Algebra L₁ L₂ := (IntermediateField.inclusion hle).toAlgebra
  have : IsScalarTower L₁ L₂ K := .of_algebraMap_eq fun _ => rfl
  exact ⟨fun a => (Algebra.IsAlgebraic.isAlgebraic (R := L₁) a).extendScalars
    (IntermediateField.inclusion_injective hle)⟩

theorem aux_exists_lem_64 (hL : mvpolyDef_62 X B) : ∃ l, Algebra.IsAlgebraic (aux_sym_6290 (aux_sym_10484 X) (aux_sym_199 X B) l) X.K := by
  obtain ⟨m, f, hind, hf⟩ := hL
  have h_step_6366 : ∀ i, AuxNs60 (aux_sym_10484 X) (aux_sym_199 X B) m (f i) := fun i => aux_lem_23319 X B (hf i)
  set z : Fin X.n → X.K := fun i => f i.succ / f 0
  have hz : IsTranscendenceBasis ℚ z :=
    hind.isTranscendenceBasis_of_trdeg_le_of_finite X.basis.cardinalMk_eq_trdeg.symm.le
  have aux_sym_6646 := aux_lem_4837 X hz
  have hle : adjoin (aux_sym_1599 X) (Set.range z) ≤ aux_sym_6290 (aux_sym_10484 X) (aux_sym_199 X B) m := by
    rw [adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact subset_adjoin _ _ ⟨f i.succ, f 0, h_step_6366 _, h_step_6366 _, rfl⟩
  have : Algebra.IsAlgebraic (adjoin (aux_sym_1599 X) (Set.range z)) X.K := aux_sym_6646.isAlgebraic_field
  exact ⟨m, aux_lem_8113 hle⟩

theorem aux_eq_lem_176 {j : Fin r} (hj : aeval X.x (B j) ≠ 0) (O : ValuationSubring X.K)
    (hO : ∀ t ∈ insert (aeval X.x (B j))⁻¹ (Set.range X.x), t ∈ O) : aux_sym_199 X B O = 1 := by
  refine eq_of_alg_hom_lem_204 X B fun hq => ⟨0, ⟨hq, by rw [X.one]; exact one_ne_zero, fun i => ?_⟩, j, ?_⟩
  · rw [X.one, div_one]
    exact hO _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  · simp only [X.one, div_one]
    have hmem : aeval X.x (B j) ∈ O := by
      have hx : ∀ i, X.x i ∈ O := fun i => hO _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
      induction B j using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simpa using add_mem hp hq
      | mul_X p i hp => simpa using mul_mem hp (hx i)
    exact aux_eq_lem_16319 hj hmem (hO _ (Set.mem_insert _ _))

theorem aux_exists_lem_383 {m : ℕ} (h : adjoin (aux_sym_1599 X) {a | ∃ g g', AuxNs60 (aux_sym_10484 X) (aux_sym_199 X B) m g ∧
    AuxNs60 (aux_sym_10484 X) (aux_sym_199 X B) m g' ∧ a = g / g'} = ⊤) :
    ∃ g g' : Fin X.n → X.K, (∀ i, AuxNs60 (aux_sym_10484 X) (aux_sym_199 X B) m (g i)) ∧
      (∀ i, AuxNs60 (aux_sym_10484 X) (aux_sym_199 X B) m (g' i)) ∧ AlgebraicIndependent ℚ fun i => g i / g' i := by
  set S := {a | ∃ g g', AuxNs60 (aux_sym_10484 X) (aux_sym_199 X B) m g ∧ AuxNs60 (aux_sym_10484 X) (aux_sym_199 X B) m g' ∧ a = g / g'}
  have halg : Algebra.IsAlgebraic (Algebra.adjoin (aux_sym_1599 X) S) X.K := by
    refine ⟨fun y => ?_⟩
    have hy : y ∈ adjoin (aux_sym_1599 X) S := h ▸ mem_top
    obtain ⟨r, hr, s, hs, rfl⟩ := mem_adjoin_iff_div.1 hy
    by_cases hs0 : s = 0
    · rw [hs0, div_zero]
      exact isAlgebraic_zero
    refine ⟨Polynomial.C ⟨s, hs⟩ * Polynomial.X - Polynomial.C ⟨r, hr⟩, fun h0 => hs0 ?_, ?_⟩
    · have := congrArg (fun p => Polynomial.coeff p 1) h0
      simpa using congrArg Subtype.val this
    · simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      change s * (r / s) - r = 0
      field_simp
      ring
  obtain ⟨t, aux_sym_1270, ht⟩ := exists_isTranscendenceBasis_subset (R := aux_sym_1599 X) S
  obtain ⟨e⟩ := Cardinal.eq.1 (ht.cardinalMk_eq (aux_lem_4837 X X.basis))
  have hind : AlgebraicIndependent ℚ fun i => ((e.symm i : t) : X.K) :=
    (ht.1.comp _ e.symm.injective).restrictScalars (FaithfulSMul.algebraMap_injective ℚ (aux_sym_1599 X))
  have hS : ∀ i, ((e.symm i : t) : X.K) ∈ S := fun i => aux_sym_1270 (e.symm i).2
  choose g g' hg hg' hgg' using hS
  refine ⟨g, g', hg, hg', ?_⟩
  have : (fun i => g i / g' i) = fun i => ((e.symm i : t) : X.K) := funext fun i => (hgg' i).symm
  rw [this]
  exact hind


theorem aux_lem_10843 : auxDef_7329 := by
  classical
  intro m₀ hm₀ hP M r X B e hn _ hB hL
  obtain ⟨j, hj⟩ := hB
  have hgen := hP X.n (aux_sym_1599 X) X.K (X.x ∘ X.T) (aux_sym_10484 X) (intermediate_field_lem_51 X) (intermediate_field_mem_lem_3 X)
    (aux_lem_4837 X X.basis) (matrix_eq_lem_78 X) (aux_sym_199 X B)
    (insert (aeval X.x (B j))⁻¹ (Finset.univ.image X.x))
    (fun O hO => aux_eq_lem_176 X B hj O fun t ht => hO t (by simpa using ht)) (aux_exists_lem_64 X B hL)
  obtain ⟨g, g', hg, hg', hind⟩ := aux_exists_lem_383 X B hgen
  have aux_sym_8036 : ∀ i, g i ≠ 0 ∧ g' i ≠ 0 := fun i => by
    have := hind.transcendental i
    constructor <;> intro h0 <;> exact this (by simp [h0, isAlgebraic_zero])
  have hr : ∀ i, X.AuxNs6166 B (m₀ X.n) 0 (g i) := fun i =>
    aux_lem_2548 X B hn (hm₀ _) (aux_sym_8036 i).1 (hg i)
  have hr' : ∀ i, X.AuxNs6166 B (m₀ X.n) 0 (g' i) := fun i =>
    aux_lem_2548 X B hn (hm₀ _) (aux_sym_8036 i).2 (hg' i)
  have key : ∀ a : Fin X.n → X.K, (∀ j, X.AuxNs6166 B (m₀ X.n) 0 (a j)) →
      X.AuxNs6166 B (X.n * m₀ X.n) 0 (∏ j, a j) := fun a ha => by
    simpa using AuxNs6166.aux_decl_100 (ha ⟨0, hn⟩) Finset.univ ha
  let f : Fin (X.n + 1) → X.K := Fin.cons (∏ j, g' j) fun i => ∏ j, if j = i then g j else g' j
  refine ⟨f, fun i => ?_, ?_⟩
  · cases i using Fin.cases with
    | zero => exact key _ hr'
    | succ i => exact key _ fun j => by split_ifs; exacts [hr j, hr' j]
  · have : (fun i : Fin X.n => f i.succ / f 0) = fun i => g i / g' i := by
      funext i
      simp only [f, Fin.cons_succ, Fin.cons_zero]
      rw [← Finset.prod_div_distrib, Finset.prod_eq_single i]
      · simp
      · intro j _ hj
        simp [hj, (aux_sym_8036 j).2]
      · simp
    rw [this]
    exact hind

end aux_sym_5167.AuxNs1180
