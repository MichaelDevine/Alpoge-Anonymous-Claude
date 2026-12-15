import Proofs.WittSubspace.WittSubspaceNs696InfPlaceFin
section

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696.WittSubspaceNs172
open _root_.NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def IsAbsSumExistsPred14 (x : Fin n → Fin n → K) (k : ℕ) : Set (Fin n → K) :=
  {z | ∃ t : Fin n → K, (∀ i, IsIntegral ℤ (t i)) ∧
    (∀ i : Fin n, k ≤ i.val → t i = 0) ∧ z = ∑ i, t i • x i}

omit [NumberField K] in
theorem witt_subspace_mem_lem_312 (x : Fin n → Fin n → K) (k : ℕ) :
    (0 : Fin n → K) ∈ IsAbsSumExistsPred14 x k :=
  ⟨0, fun _ => isIntegral_zero, fun _ _ => rfl, by simp⟩

omit [NumberField K] in
theorem witt_subspace_mem_lem_244 {x : Fin n → Fin n → K} {k : ℕ} {y z : Fin n → K}
    (hy : y ∈ IsAbsSumExistsPred14 x k) (hz : z ∈ IsAbsSumExistsPred14 x k) : y + z ∈ IsAbsSumExistsPred14 x k := by
  obtain ⟨t, ht, matrix_linear_exists_lem_1318, rfl⟩ := hy
  obtain ⟨u, hu, hu0, rfl⟩ := hz
  refine ⟨t + u, fun i => (ht i).add (hu i), fun i hi => by simp [matrix_linear_exists_lem_1318 i hi, hu0 i hi], ?_⟩
  simp [add_smul, Finset.sum_add_distrib]

omit [NumberField K] in
theorem witt_subspace_mem_lem_380 {x : Fin n → Fin n → K} {k : ℕ} {c : K} (hc : IsIntegral ℤ c)
    {z : Fin n → K} (hz : z ∈ IsAbsSumExistsPred14 x k) : c • z ∈ IsAbsSumExistsPred14 x k := by
  obtain ⟨t, ht, matrix_linear_exists_lem_1318, rfl⟩ := hz
  refine ⟨c • t, fun i => hc.mul (ht i), fun i hi => by simp [matrix_linear_exists_lem_1318 i hi], ?_⟩
  simp [Finset.smul_sum, smul_smul]

omit [NumberField K] in
theorem sum_mem_lem_1890 {x : Fin n → Fin n → K} {k : ℕ} {ι : Type} (s : Finset ι)
    (f : ι → Fin n → K) (h : ∀ i ∈ s, f i ∈ IsAbsSumExistsPred14 x k) : ∑ i ∈ s, f i ∈ IsAbsSumExistsPred14 x k :=
  Finset.sum_induction f (· ∈ IsAbsSumExistsPred14 x k) (fun _ _ => witt_subspace_mem_lem_244)
    (witt_subspace_mem_lem_312 x k) h

omit [NumberField K] in
theorem witt_subspace_subset_lem_6 {x : Fin n → Fin n → K} {k k' : ℕ} (h : k ≤ k') :
    IsAbsSumExistsPred14 x k ⊆ IsAbsSumExistsPred14 x k' := by
  rintro z ⟨t, ht, matrix_linear_exists_lem_1318, rfl⟩
  exact ⟨t, ht, fun i hi => matrix_linear_exists_lem_1318 i (h.trans hi), rfl⟩

omit [NumberField K] in
theorem witt_subspace_ne_lem_44 (x : Fin n → Fin n → K) (l : Fin n) :
    x l ∈ IsAbsSumExistsPred14 x (l.val + 1) := by
  refine ⟨Pi.single l 1, fun i => ?_, fun i hi => ?_, ?_⟩
  · by_cases h : i = l
    · subst h; simpa using isIntegral_one
    · simpa [Pi.single_apply, h] using isIntegral_zero
  · have : i ≠ l := by rintro rfl; omega
    simp [this]
  · simp [Pi.single_apply, ite_smul]

theorem prime_spectrum_fin_place_ideal_le_lem (v : FinitePlace K) (c : K) : 0 ≤ v c := by
  rw [← FinitePlace.mk_maximalIdeal v, FinitePlace.mk_apply]; exact norm_nonneg _

theorem witt_subspace_le_of_fin_place_lem_64 (v : FinitePlace K) {c : K} (hc : IsIntegral ℤ c) :
    v c ≤ 1 := by
  obtain ⟨r, rfl⟩ : ∃ r : 𝓞 K, (r : K) = c := ⟨⟨c, hc⟩, rfl⟩
  rw [← FinitePlace.mk_maximalIdeal v, FinitePlace.mk_apply]
  exact FinitePlace.norm_le_one K v.maximalIdeal r

theorem fin_place_mem_lem_4 (A : WittSubspaceNs1120 K n) (a : FinitePlace K → Fin n → ℕ) :
    (0 : Fin n → K) ∈ polynomial_rings_ne_zero_of_matrix_abs_lem A a := by
  refine ⟨fun _ => isIntegral_zero, fun v _ i => ?_⟩
  simp only [mulVec_zero, Pi.zero_apply, map_zero]
  exact zpow_nonneg (Nat.cast_nonneg _) _

theorem witt_subspace_mem_of_fin_place_lem {A : WittSubspaceNs1120 K n} {a : FinitePlace K → Fin n → ℕ} {y z : Fin n → K}
    (hy : y ∈ polynomial_rings_ne_zero_of_matrix_abs_lem A a) (hz : z ∈ polynomial_rings_ne_zero_of_matrix_abs_lem A a) : y + z ∈ polynomial_rings_ne_zero_of_matrix_abs_lem A a := by
  refine ⟨fun j => (hy.1 j).add (hz.1 j), fun v core_arithmetic_eq_lem_15176 i => ?_⟩
  rw [mulVec_add, Pi.add_apply]
  exact (FinitePlace.add_le v _ _).trans (max_le (hy.2 v core_arithmetic_eq_lem_15176 i) (hz.2 v core_arithmetic_eq_lem_15176 i))

theorem matrix_linear_mem_lem_158 {A : WittSubspaceNs1120 K n} {a : FinitePlace K → Fin n → ℕ} {c : K}
    (hc : IsIntegral ℤ c) {z : Fin n → K} (hz : z ∈ polynomial_rings_ne_zero_of_matrix_abs_lem A a) : c • z ∈ polynomial_rings_ne_zero_of_matrix_abs_lem A a := by
  refine ⟨fun j => hc.mul (hz.1 j), fun v core_arithmetic_eq_lem_15176 i => ?_⟩
  rw [mulVec_smul, Pi.smul_apply, smul_eq_mul, map_mul]
  calc v c * v ((A.fin v *ᵥ z) i) ≤ 1 * v ((A.fin v *ᵥ z) i) :=
        mul_le_mul_of_nonneg_right (witt_subspace_le_of_fin_place_lem_64 v hc)
          (prime_spectrum_fin_place_ideal_le_lem v _)
    _ ≤ _ := by rw [one_mul]; exact hz.2 v core_arithmetic_eq_lem_15176 i

theorem sum_mem_of_fin_place_lem_6 {A : WittSubspaceNs1120 K n} {a : FinitePlace K → Fin n → ℕ} {ι : Type} (s : Finset ι)
    (f : ι → Fin n → K) (h : ∀ i ∈ s, f i ∈ polynomial_rings_ne_zero_of_matrix_abs_lem A a) : ∑ i ∈ s, f i ∈ polynomial_rings_ne_zero_of_matrix_abs_lem A a :=
  Finset.sum_induction f (· ∈ polynomial_rings_ne_zero_of_matrix_abs_lem A a) (fun _ _ => witt_subspace_mem_of_fin_place_lem) (fin_place_mem_lem_4 A a) h

def IsSubmoduleAbsLePred18 (X : Fin n → Fin n → ℂ) (k : ℕ) : Submodule ℂ (Fin n → ℂ) :=
  Submodule.span ℂ (X '' {i | i.val < k})

theorem witt_subspace_le_lem_196 (X : Fin n → Fin n → ℂ) {k k' : ℕ} (h : k ≤ k') :
    IsSubmoduleAbsLePred18 X k ≤ IsSubmoduleAbsLePred18 X k' :=
  Submodule.span_mono (Set.image_mono fun i (hi : i.val < k) => lt_of_lt_of_le hi h)

theorem submodule_sum_eq_zero_lem (X : Fin n → Fin n → ℂ) (l : Fin n) :
    X l ∈ IsSubmoduleAbsLePred18 X (l.val + 1) :=
  Submodule.subset_span ⟨l, Nat.lt_succ_self _, rfl⟩

theorem sum_mem_lem_448 (X : Fin n → Fin n → ℂ) {k : ℕ} (c : Fin n → ℂ)
    (hc : ∀ i : Fin n, k ≤ i.val → c i = 0) : ∑ i, c i • X i ∈ IsSubmoduleAbsLePred18 X k := by
  refine Submodule.sum_mem _ fun i _ => ?_
  by_cases h : i.val < k
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, h, rfl⟩)
  · rw [hc i (not_lt.mp h), zero_smul]; exact Submodule.zero_mem _

theorem sum_eq_zero_lem_150 {X : Fin n → Fin n → ℂ} {k : ℕ} {u : Fin n → ℂ}
    (hu : u ∈ IsSubmoduleAbsLePred18 X k) :
    ∃ c : Fin n → ℂ, (∀ i : Fin n, k ≤ i.val → c i = 0) ∧ u = ∑ i, c i • X i := by
  obtain ⟨l, hl, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination ℂ).mp hu
  refine ⟨l, fun i hi => (Finsupp.mem_supported' ℂ l).mp hl i (by simp; omega), ?_⟩
  rw [Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (by simp)]

theorem witt_subspace_le_lem_188 (X Y : Fin n → Fin n → ℂ)
    (h : ∀ l : Fin n, Y l - X l ∈ IsSubmoduleAbsLePred18 X l.val) (k : ℕ) :
    IsSubmoduleAbsLePred18 X k ≤ IsSubmoduleAbsLePred18 Y k := by
  have key : ∀ m, ∀ l : Fin n, l.val = m → X l ∈ IsSubmoduleAbsLePred18 Y (l.val + 1) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro l hl
      have hsub : IsSubmoduleAbsLePred18 X l.val ≤ IsSubmoduleAbsLePred18 Y (l.val + 1) := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨i, hi, rfl⟩
        have hi' : i.val < l.val := hi
        exact witt_subspace_le_lem_196 Y (by omega) (ih i.val (by omega) i rfl)
      have hXY : X l = Y l - (Y l - X l) := by abel
      rw [hXY]
      exact Submodule.sub_mem _ (submodule_sum_eq_zero_lem Y l) (hsub (h l))
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i, hi, rfl⟩
  have hi' : i.val < k := hi
  exact witt_subspace_le_lem_196 Y (by omega) (key _ i rfl)

def matrixDef_350 (A : WittSubspaceNs1120 K n) (b : InfinitePlace K → Fin n → ℝ) (w : InfinitePlace K) :
    Matrix (Fin n) (Fin n) ℂ :=
  diagonal (fun i => (Real.exp (-b w i) : ℂ)) * (A.inf w).map w.embedding

def infPlaceExpNormDef (w : InfinitePlace K) (z : Fin n → K) : Fin n → ℂ := fun k => w.embedding (z k)

theorem exp_norm_eq_of_inf_place_lem (A : WittSubspaceNs1120 K n) (b : InfinitePlace K → Fin n → ℝ)
    (w : InfinitePlace K) (z : Fin n → K) (i : Fin n) :
    ‖(matrixDef_350 A b w *ᵥ infPlaceExpNormDef w z) i‖ = Real.exp (-b w i) * w ((A.inf w *ᵥ z) i) := by
  have hz : infPlaceExpNormDef w z = w.embedding ∘ z := rfl
  rw [matrixDef_350, ← mulVec_mulVec, mulVec_diagonal, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, hz, ← RingHom.map_mulVec,
    InfinitePlace.norm_embedding_eq]

theorem witt_subspace_eq_of_inf_place_lem_28 (w : InfinitePlace K) (y z : Fin n → K) :
    infPlaceExpNormDef w (y + z) = infPlaceExpNormDef w y + infPlaceExpNormDef w z := by
  funext k; simp [infPlaceExpNormDef]

theorem witt_subspace_eq_of_inf_place_lem_14 (w : InfinitePlace K) (y z : Fin n → K) :
    infPlaceExpNormDef w (y - z) = infPlaceExpNormDef w y - infPlaceExpNormDef w z := by
  funext k; simp [infPlaceExpNormDef]

theorem sum_eq_of_inf_place_lem (w : InfinitePlace K) (t : Fin n → K) (x : Fin n → Fin n → K) :
    infPlaceExpNormDef w (∑ i, t i • x i) = ∑ i, w.embedding (t i) • infPlaceExpNormDef w (x i) := by
  funext k; simp [infPlaceExpNormDef, Finset.sum_apply, map_sum]

omit [NumberField K] in
theorem witt_subspace_eq_zero_of_inf_place_lem_12 {w : InfinitePlace K} (hw : w.IsReal) (c : K) :
    (w.embedding c).im = 0 := by
  rw [← InfinitePlace.embedding_of_isReal_apply hw]; exact Complex.ofReal_im _

theorem witt_subspace_eq_zero_of_inf_place_lem_8 (A : WittSubspaceNs1120 K n) (b : InfinitePlace K → Fin n → ℝ)
    {w : InfinitePlace K} (hw : w.IsReal) (r k : Fin n) : (matrixDef_350 A b w r k).im = 0 := by
  rw [matrixDef_350, diagonal_mul, Matrix.map_apply, Complex.mul_im, Complex.ofReal_im,
    witt_subspace_eq_zero_of_inf_place_lem_12 hw]
  simp

theorem witt_subspace_prop_of_inf_place_lem_6 (A : WittSubspaceNs1120 K n) (b : InfinitePlace K → Fin n → ℝ)
    (w : InfinitePlace K) (hA : IsUnit (A.inf w)) : IsUnit (matrixDef_350 A b w) := by
  refine IsUnit.mul ?_ (hA.map w.embedding.mapMatrix)
  rw [isUnit_diagonal, Pi.isUnit_iff]
  intro i
  exact isUnit_iff_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')

omit [NumberField K] in
theorem lin_indep_eq_of_inf_place_lem {x : Fin n → Fin n → K} (hx : LinearIndependent K x)
    (w : InfinitePlace K) : LinearIndependent ℂ fun l => infPlaceExpNormDef w (x l) := by
  have h1 : IsUnit (Matrix.of x) := Matrix.linearIndependent_rows_iff_isUnit.mp hx
  exact Matrix.linearIndependent_rows_iff_isUnit.mpr (h1.map w.embedding.mapMatrix)

def WittSubspaceNs966 (M : Matrix (Fin n) (Fin n) ℂ) (X : Fin n → Fin n → ℂ)
    (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ (k : ℕ) (t : Fin n → ℂ), (∀ i : Fin n, k ≤ i.val → t i = 0) →
    ∀ j : Fin n, k ≤ j.val → ‖(M *ᵥ ∑ i, t i • X i) (π j)‖ ≤
      2 ^ (j.val - k) *
        ∑ i : Fin n, if i.val < k then ‖(M *ᵥ ∑ l, t l • X l) (π i)‖ else 0

theorem WittSubspaceNs966.core_arithmetic_le_lem_64 {M : Matrix (Fin n) (Fin n) ℂ} {X : Fin n → Fin n → ℂ}
    {π : Equiv.Perm (Fin n)} (h : WittSubspaceNs966 M X π) {k : ℕ} {u : Fin n → ℂ}
    (hu : u ∈ IsSubmoduleAbsLePred18 X k) (j : Fin n) (hj : k ≤ j.val) :
    ‖(M *ᵥ u) (π j)‖ ≤
      2 ^ (j.val - k) * ∑ i : Fin n, if i.val < k then ‖(M *ᵥ u) (π i)‖ else 0 := by
  obtain ⟨c, hc, rfl⟩ := sum_eq_zero_lem_150 hu
  exact h k c hc j hj

theorem sum_eq_lem_276 {M : Matrix (Fin n) (Fin n) ℂ} {X : Fin n → Fin n → ℂ}
    {π : Equiv.Perm (Fin n)} (hM : IsUnit M) (hX : LinearIndependent ℂ X)
    (hπ : WittSubspaceNs966 M X π) (J : Fin n) {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ : ∀ r, ‖(M *ᵥ X J) r‖ ≤ μ) :
    ∃ u ∈ IsSubmoduleAbsLePred18 X J.val, (∀ i : Fin n, i.val < J.val → (M *ᵥ (X J + u)) (π i) = 0) ∧
      ∀ i : Fin n, ‖(M *ᵥ (X J + u)) (π i)‖ ≤ (1 + 2 ^ n * n) * μ := by
  have hj : J.val ≤ n := J.isLt.le
  let e : Fin J.val → Fin n := Fin.castLE hj
  let Q : Matrix (Fin J.val) (Fin J.val) ℂ := fun i l => (M *ᵥ X (e l)) (π (e i))
  have hQ : ∀ (c : Fin J.val → ℂ) (i : Fin J.val),
      (Q *ᵥ c) i = (M *ᵥ ∑ l, c l • X (e l)) (π (e i)) := by
    intro c i
    show ∑ l, Q i l * c l = _
    rw [Matrix.mulVec_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hmem : ∀ c : Fin J.val → ℂ, ∑ l, c l • X (e l) ∈ IsSubmoduleAbsLePred18 X J.val := fun c =>
    Submodule.sum_mem _ fun l _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨e l, l.isLt, rfl⟩)
  have hz : ∀ c : Fin J.val → ℂ, Q *ᵥ c = 0 → c = 0 := by
    intro c hc
    set u := ∑ l, c l • X (e l)
    have h0 : ∀ i : Fin n, i.val < J.val → (M *ᵥ u) (π i) = 0 := by
      intro i hi
      have coreArithmeticDef_1336 : e ⟨i.val, hi⟩ = i := Fin.ext rfl
      rw [← coreArithmeticDef_1336, ← hQ, hc, Pi.zero_apply]
    have h1 : ∀ i : Fin n, (M *ᵥ u) (π i) = 0 := by
      intro i
      by_cases hi : i.val < J.val
      · exact h0 i hi
      · have hle := hπ.core_arithmetic_le_lem_64 (hmem c) i (not_lt.mp hi)
        have hs : (∑ i' : Fin n, if i'.val < J.val then ‖(M *ᵥ u) (π i')‖ else 0) = 0 :=
          Finset.sum_eq_zero fun i' _ => by by_cases h : i'.val < J.val <;> simp [h, h0]
        rw [hs, mul_zero] at hle
        exact norm_le_zero_iff.mp hle
    have h2 : M *ᵥ u = 0 := by
      funext r
      rw [← π.apply_symm_apply r]
      exact h1 _
    have h3 : u = 0 := (Matrix.mulVec_injective_iff_isUnit.mpr hM) (by rw [h2, mulVec_zero])
    funext i
    exact Fintype.linearIndependent_iff.mp (hX.comp e (Fin.castLE_injective hj)) c h3 i
  have hinj : Function.Injective Q.mulVec := fun c c' h =>
    sub_eq_zero.mp (hz _ (by rw [mulVec_sub, h, sub_self]))
  obtain ⟨c, hc⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr
    (Matrix.mulVec_injective_iff_isUnit.mp hinj)) (fun i => -(M *ᵥ X J) (π (e i)))
  set u := ∑ l, c l • X (e l)
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : ∀ i : Fin n, i.val < J.val → (M *ᵥ (X J + u)) (π i) = 0 := by
    intro i hi
    have coreArithmeticDef_1336 : e ⟨i.val, hi⟩ = i := Fin.ext rfl
    have h := congr_fun hc ⟨i.val, hi⟩
    rw [hQ, coreArithmeticDef_1336] at h
    rw [mulVec_add, Pi.add_apply, h, add_neg_cancel]
  refine ⟨u, hmem c, polynomial_rings_le_of_mvpoly_poly_lem_152, fun i => ?_⟩
  have hC : 0 ≤ (1 + 2 ^ n * n : ℝ) * μ := by positivity
  by_cases hi : i.val < J.val
  · rw [polynomial_rings_le_of_mvpoly_poly_lem_152 i hi, norm_zero]; exact hC
  have hs :
      (∑ i' : Fin n, if i'.val < J.val then ‖(M *ᵥ u) (π i')‖ else 0) ≤ n * μ := by
    calc (∑ i' : Fin n, if i'.val < J.val then ‖(M *ᵥ u) (π i')‖ else 0)
        ≤ ∑ _i' : Fin n, μ := by
          refine Finset.sum_le_sum fun i' _ => ?_
          split_ifs with h
          · have h' := polynomial_rings_le_of_mvpoly_poly_lem_152 i' h
            rw [mulVec_add, Pi.add_apply, add_eq_zero_iff_neg_eq] at h'
            rw [← h', norm_neg]; exact hμ _
          · exact hμ0
      _ = n * μ := by simp
  have hp : (2 : ℝ) ^ (i.val - J.val) ≤ 2 ^ n :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hu' := hπ.core_arithmetic_le_lem_64 (hmem c) i (not_lt.mp hi)
  rw [mulVec_add, Pi.add_apply]
  calc ‖(M *ᵥ X J) (π i) + (M *ᵥ u) (π i)‖ ≤ μ + 2 ^ n * (n * μ) := by
        refine (norm_add_le _ _).trans (add_le_add (hμ _) (hu'.trans ?_))
        exact mul_le_mul hp hs (Finset.sum_nonneg fun _ _ => by split_ifs <;> simp)
          (by positivity)
    _ = (1 + 2 ^ n * n) * μ := by ring

theorem sum_eq_of_matrix_lem_294 {M : Matrix (Fin n) (Fin n) ℂ} {Y : Fin n → ℂ}
    {V : Fin n → Fin n → ℂ} (τ : Fin n → ℂ) (hM : ∀ r k, (M r k).im = 0)
    (hY : ∀ k, (Y k).im = 0) (hV : ∀ l k, (V l k).im = 0) (r : Fin n) :
    (M *ᵥ (Y + ∑ l, ((τ l).re : ℂ) • V l)) r =
      (((M *ᵥ (Y + ∑ l, τ l • V l)) r).re : ℂ) := by
  apply Complex.ext <;>
    simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Complex.mul_re, Complex.mul_im, hM, hY,
      hV, Complex.re_sum, Complex.im_sum]

end ExplicitBounds.WittSubspaceNs696.WittSubspaceNs172
