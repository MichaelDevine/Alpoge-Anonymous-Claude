import Proofs.CoreArithmetic.OptimalSubvarietiesPolynomialRingsStruct232

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties
open Matrix Complex MatrixLinearNs2372 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

theorem ConvexMeasureNs412.core_arithmetic_eq_lem_264 {P Q : ℕ → Prop} (h : ConvexMeasureNs412 P) (h' : ConvexMeasureNs412 Q) : ConvexMeasureNs412 fun M => P M ∧ Q M :=
  let ⟨a, ha, h₁⟩ := h
  let ⟨b, hb, h₂⟩ := h'
  ⟨a * b, Nat.mul_pos ha hb, fun M h0 hd => ⟨h₁ M h0 ((dvd_mul_right a b).trans hd), h₂ M h0 ((dvd_mul_left b a).trans hd)⟩⟩
theorem ConvexMeasureNs412.mono {P Q : ℕ → Prop} (h : ConvexMeasureNs412 P) (h' : ∀ M, 0 < M → P M → Q M) : ConvexMeasureNs412 Q :=
  let ⟨a, ha, h₁⟩ := h
  ⟨a, ha, fun M h0 hd => h' M h0 (h₁ M h0 hd)⟩
theorem artin_galois_eventually_lem_126 {α : Type} {𝒰 : Ultrafilter ℕ} {P : α → Prop} {Q : ℕ → α → Prop}
    (h : ∀ᶠ m in (𝒰 : Filter ℕ), ∃ x, P x ∧ Q m x) : ∃ a : ℕ → α, (∀ m, P (a m)) ∧ ∀ᶠ m in (𝒰 : Filter ℕ), Q m (a m) := by
  classical
  obtain ⟨m₀, x₀, h₀, -⟩ := h.exists
  refine ⟨fun m => if h : ∃ x, P x ∧ Q m x then h.choose else x₀, fun m => ?_, h.mono fun m hm => ?_⟩
  · by_cases hm : ∃ x, P x ∧ Q m x
    · simp only [dif_pos hm]; exact hm.choose_spec.1
    · simp only [dif_neg hm]; exact h₀
  · simp only [dif_pos hm]; exact hm.choose_spec.2

theorem artin_galois_eq_zero_of_mvpoly_poly_lem_26 {κ : Type} {P : MvPolynomial κ ℂ} {k : ℕ} (h : P.IsHomogeneous k) (s : ℂ) (x : κ → ℂ) :
    eval (s • x) P = s ^ k * eval x P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have : m.degree = k := by
    by_contra hn
    exact (mem_support_iff.1 hm) (h.coeff_eq_zero hn)
  have e : ∑ i ∈ m.support, m i = k := this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, e]
  ring
theorem convex_measure_eq_zero_lem_1000 {A κ : Type} {θ : A → κ → ℂ} {K : Set ℂ} {f : A → ℂ} (hf : f ∈ F.IsMvpolyPolyCoeffExistsPred32 θ K) {a b : A}
    (h : ConvexMeasureNs1122 (θ a) (θ b)) : f b = 0 ↔ f a = 0 := by
  obtain ⟨k, P, hP, -, rfl⟩ := hf
  obtain ⟨s, hs, e⟩ := h
  simp only [e, artin_galois_eq_zero_of_mvpoly_poly_lem_26 hP, mul_eq_zero, pow_eq_zero_iff', hs, false_and, false_or]
theorem artin_galois_eq_lem_7520 {A κ : Type} {X : Set A} {θ : A → κ → ℂ} (K : Set ℂ) {a b : A} (h : ConvexMeasureNs1122 (θ a) (θ b)) :
    F.core_arithmetic_eq_lem_236 X θ K b = F.core_arithmetic_eq_lem_236 X θ K a := by
  ext t
  exact and_congr_right fun _ => forall₂_congr fun f hf => by rw [convex_measure_eq_zero_lem_1000 hf h]
theorem artin_galois_mem_lem_1320 {A κ : Type} {X : Set A} (θ : A → κ → ℂ) (K : Set ℂ) {a : A} (h : a ∈ X) : a ∈ F.core_arithmetic_eq_lem_236 X θ K a :=
  ⟨h, fun _ _ h => h⟩
theorem core_arithmetic_mem_lem_608 {A κ : Type} (X : Set A) (θ : A → κ → ℂ) (K : Set ℂ) (a : A) :
    F.Closed2 X (F.IsMvpolyPolyCoeffExistsPred32 θ K) (F.core_arithmetic_eq_lem_236 X θ K a) :=
  ⟨{f ∈ F.IsMvpolyPolyCoeffExistsPred32 θ K | f a = 0}, fun _ h => h.1, by
    ext t; exact and_congr_right fun _ => ⟨fun h f hf => h f hf.1 hf.2, fun h f hf h0 => h f ⟨hf, h0⟩⟩⟩
theorem abs_eq_lem_836 {A κ : Type} {X : Set A} {θ : A → κ → ℂ} {K : Set ℂ} {a : A} {V : Set A}
    (hV : F.Closed2 X (F.IsMvpolyPolyCoeffExistsPred32 θ K) V) (h : a ∈ V) : F.core_arithmetic_eq_lem_236 X θ K a ⊆ V := by
  obtain ⟨T, hT, rfl⟩ := hV
  exact fun t ht => ⟨ht.1, fun f hf => ht.2 f (hT hf) (h.2 f hf)⟩
theorem artin_galois_subset_lem_62 {A κ : Type} (θ : A → κ → ℂ) {K K' : Set ℂ} (h : K ⊆ K') : F.IsMvpolyPolyCoeffExistsPred32 θ K ⊆ F.IsMvpolyPolyCoeffExistsPred32 θ K' :=
  fun _ ⟨k, P, a, b, c⟩ => ⟨k, P, a, fun m => h (b m), c⟩
theorem polynomial_rings_prop_lem_1004 {A κ : Type} {X : Set A} {θ : A → κ → ℂ} {K K' : Set ℂ} (h : K ⊆ K') {V : Set A}
    (hV : F.Closed2 X (F.IsMvpolyPolyCoeffExistsPred32 θ K) V) : F.Closed2 X (F.IsMvpolyPolyCoeffExistsPred32 θ K') V :=
  let ⟨T, a, b⟩ := hV
  ⟨T, a.trans (artin_galois_subset_lem_62 θ h), b⟩

theorem artin_galois_iff_lem_484 {x : ℂ} : x ∈ F.AlgebraicNumbers ↔ IsAlgebraic ℚ x := mem_algebraicClosure_iff
instance : IsAlgClosed F.AlgebraicNumbers := (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed
theorem artin_galois_eq_lem_2002 : (F.AlgebraicNumbers : Set ℂ).Countable := (Algebraic.countable ℚ ℂ).mono fun _ h => artin_galois_iff_lem_484.1 h
instance : Countable F.AlgebraicNumbers := artin_galois_eq_lem_2002.to_subtype
theorem artin_galois_mem_lem_1392 {K : Subfield ℂ} [IsAlgClosed K] {x : ℂ} (h : IsAlgebraic K x) : x ∈ K := by
  have := minpoly.mem_range_of_degree_eq_one K x (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible h.isIntegral))
  obtain ⟨y, rfl⟩ := this
  exact y.2
theorem artin_galois_le_lem_1196 (E : Subfield ℂ) {x : ℂ} (h : x ∈ F.AlgebraicNumbers) : IsAlgebraic E x := (artin_galois_iff_lem_484.1 h).tower_top E
theorem artin_galois_le_lem_1376 (K : Subfield ℂ) [IsAlgClosed K] : F.AlgebraicNumbers ≤ K := fun _ h => artin_galois_mem_lem_1392 (artin_galois_le_lem_1196 K h)
theorem artin_galois_exists_lem_114 (σ : ℂ ≃+* ℂ) {x : ℂ} (h : x ∈ F.AlgebraicNumbers) : σ x ∈ F.AlgebraicNumbers :=
  artin_galois_iff_lem_484.2 ((artin_galois_iff_lem_484.1 h).algHom σ.toRingHom.toRatAlgHom)
theorem artin_galois_le_lem_1054 {t : Set ℂ} (ht : t.Finite) (h : t ⊆ F.AlgebraicNumbers) :
    ∃ E : Subfield ℂ, FiniteDimensional ℚ E ∧ t ⊆ E ∧ E ≤ F.AlgebraicNumbers := by
  have := ht.to_subtype
  have hf : FiniteDimensional ℚ (IntermediateField.adjoin ℚ t) :=
    IntermediateField.finiteDimensional_adjoin fun x hx => (artin_galois_iff_lem_484.1 (h hx)).isIntegral
  refine ⟨(IntermediateField.adjoin ℚ t).toSubfield, hf, IntermediateField.subset_adjoin ℚ t, ?_⟩
  exact (IntermediateField.adjoin_le_iff (T := algebraicClosure ℚ ℂ)).2 h
theorem artin_galois_mem_lem_34 {M : ℕ} (hM : 0 < M) : ex (1 / (2 * M ^ 2)) ∈ F.AlgebraicNumbers := by
  refine artin_galois_iff_lem_484.2 (IsAlgebraic.of_pow (n := 2 * M ^ 2) (by positivity) ?_)
  have h0 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have : ex (1 / (2 * M ^ 2)) ^ (2 * M ^ 2) = 1 := by
    rw [ex, ← Complex.exp_nat_mul]
    convert Complex.exp_two_pi_mul_I using 2
    push_cast; field_simp
  rw [this]; exact isAlgebraic_one

theorem schemes_curves_iff_lem {σ : Type} {K : Subfield ℂ} {P : MvPolynomial σ ℂ} :
    Over K P ↔ ∃ Q : MvPolynomial σ K, map K.subtype Q = P := by
  constructor
  · intro h
    refine ⟨∑ m ∈ P.support, monomial m ⟨P.coeff m, h m⟩, ?_⟩
    rw [map_sum]; simp only [map_monomial]; exact P.as_sum.symm
  · rintro ⟨Q, rfl⟩ m
    rw [coeff_map]; exact (Q.coeff m).2
theorem artin_galois_prop_of_mvpoly_poly_lem_398 {σ τ : Type} {K : Subfield ℂ} {P : MvPolynomial σ ℂ} (h : Over K P) (f : σ → MvPolynomial τ ℂ)
    (hf : ∀ i, Over K (f i)) : Over K (bind₁ f P) := by
  obtain ⟨Q, rfl⟩ := schemes_curves_iff_lem.1 h
  choose f' hf' using fun i => schemes_curves_iff_lem.1 (hf i)
  exact schemes_curves_iff_lem.2 ⟨bind₁ f' Q, by rw [map_bind₁]; simp only [hf']⟩
theorem mvpoly_poly_mem_lem_214 {σ : Type} (K : Subfield ℂ) (i : σ) : Over K (X i : MvPolynomial σ ℂ) := schemes_curves_iff_lem.2 ⟨X i, map_X _ _⟩
theorem mvpoly_poly_eq_lem_490 {σ : Type} {K : Subfield ℂ} {c : ℂ} (h : c ∈ K) : Over K (C c : MvPolynomial σ ℂ) :=
  schemes_curves_iff_lem.2 ⟨C ⟨c, h⟩, map_C _ _⟩
theorem Over.mul {σ : Type} {K : Subfield ℂ} {P Q : MvPolynomial σ ℂ} (h : Over K P) (h' : Over K Q) : Over K (P * Q) := by
  obtain ⟨P, rfl⟩ := schemes_curves_iff_lem.1 h
  obtain ⟨Q, rfl⟩ := schemes_curves_iff_lem.1 h'
  exact schemes_curves_iff_lem.2 ⟨P * Q, map_mul _ _ _⟩
theorem matrix_linear_eq_lem_13820 {σ τ : Type} (x : τ → ℂ) (f : σ → MvPolynomial τ ℂ) (P : MvPolynomial σ ℂ) :
    eval x (bind₁ f P) = eval (fun i => eval x (f i)) P := eval₂Hom_bind₁ _ _ _ _
theorem ArtinGaloisNs3122.polynomial_rings_eq_lem_4 {σ τ : Type} {K : Subfield ℂ} {𝒰 : Ultrafilter ℕ} {x : ℕ → τ → ℂ} {ξ : τ → ℂ} (h : ArtinGaloisNs3122 K 𝒰 x ξ)
    (f : σ → MvPolynomial τ ℂ) (hf : ∀ i, Over K (f i)) :
    ArtinGaloisNs3122 K 𝒰 (fun m i => eval (x m) (f i)) (fun i => eval ξ (f i)) := fun P hP => by
  simpa only [matrix_linear_eq_lem_13820] using h _ (artin_galois_prop_of_mvpoly_poly_lem_398 hP f hf)
theorem ArtinGaloisNs3122.comp {σ τ : Type} {K : Subfield ℂ} {𝒰 : Ultrafilter ℕ} {x : ℕ → τ → ℂ} {ξ : τ → ℂ} (h : ArtinGaloisNs3122 K 𝒰 x ξ)
    (e : σ → τ) : ArtinGaloisNs3122 K 𝒰 (fun m i => x m (e i)) (fun i => ξ (e i)) := by
  simpa only [eval_X] using h.polynomial_rings_eq_lem_4 (fun i => X (e i)) fun i => mvpoly_poly_mem_lem_214 K _
theorem IsMvpolyPolySuppLePred16 {κ : Type} {K : Subfield ℂ} {P : MvPolynomial κ ℂ} (h : Over K P) (c₀ : κ) : ∃ (n : ℕ) (Q : MvPolynomial κ ℂ),
    Q.IsHomogeneous n ∧ Over K Q ∧ ∀ x : κ → ℂ, x c₀ ≠ 0 → eval x Q = x c₀ ^ n * eval (fun c => x c / x c₀) P := by
  refine ⟨P.totalDegree, ∑ k ∈ Finset.range (P.totalDegree + 1), X c₀ ^ (P.totalDegree - k) * homogeneousComponent k P,
    IsHomogeneous.sum _ _ _ fun k hk => ?_, fun m => ?_, fun x hx => ?_⟩
  · have := (isHomogeneous_X_pow (R := ℂ) c₀ (P.totalDegree - k)).mul (homogeneousComponent_isHomogeneous k P)
    rwa [Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))] at this
  · rw [coeff_sum]
    refine K.sum_mem fun k _ => Over.mul (schemes_curves_iff_lem.2 ⟨X c₀ ^ (P.totalDegree - k), by simp⟩) (fun m' => ?_) m
    rw [coeff_homogeneousComponent]; split_ifs
    exacts [h m', K.zero_mem]
  · conv_rhs => rw [← sum_homogeneousComponent P]
    rw [sum_homogeneousComponent P, map_sum]
    conv_rhs => rw [show eval (fun c => x c / x c₀) P = ∑ k ∈ Finset.range (P.totalDegree + 1),
      eval (fun c => x c / x c₀) (homogeneousComponent k P) by rw [← map_sum, sum_homogeneousComponent]]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have e : x = x c₀ • fun c => x c / x c₀ := by ext c; simp [mul_div_cancel₀, hx]
    have e2 := artin_galois_eq_zero_of_mvpoly_poly_lem_26 (homogeneousComponent_isHomogeneous k P) (x c₀) fun c => x c / x c₀
    rw [← e] at e2
    rw [map_mul, map_pow, eval_X, e2, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))]
theorem artin_galois_le_lem_1860 (hR : IsFinrankSubmoduleAbsLePred) {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ} {K : Subfield ℂ} {a b : A}
    (ha : θ a ≠ 0) (h : a ∈ F.core_arithmetic_eq_lem_236 X θ K b) : artinGaloisDef_56 K (θ a) ≤ artinGaloisDef_56 K (θ b) := by
  obtain ⟨c₀, hc⟩ := Function.ne_iff.1 ha
  have hb : θ b c₀ ≠ 0 := fun h0 => hc (by
    simpa using h.2 _ ⟨1, MvPolynomial.X c₀, isHomogeneous_X _ _, mvpoly_poly_mem_lem_214 K c₀, rfl⟩ (by simpa using h0))
  have hb' : θ b ≠ 0 := fun h0 => hb (by rw [h0]; rfl)
  obtain ⟨j, hj⟩ := ((hR κ κ K _ _ ha ha).1 c₀ hc _).1 le_rfl
  refine ((hR κ κ K _ _ hb' hb').1 c₀ hb _).2 ⟨j, algebraicIndependent_iff.2 fun P hP => algebraicIndependent_iff.1 hj P ?_⟩
  obtain ⟨n, Q, h1, h2, h3⟩ := IsMvpolyPolySuppLePred16 (schemes_curves_iff_lem.2 ⟨rename j P, rfl⟩) c₀
  have key : ∀ x : κ → ℂ, eval x (map K.subtype (rename j P)) = aeval (fun i => x (j i)) P := fun x => by
    rw [eval_map, eval₂_rename]; rfl
  have := h.2 _ ⟨n, Q, h1, h2, rfl⟩ (by simp only [h3 _ hb, key, hP, mul_zero])
  simp only [h3 _ hc, key] at this
  exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ hc)
theorem artin_galois_iff_lem_814 (hR : IsFinrankSubmoduleAbsLePred) {κ : Type} [Fintype κ] {K : Subfield ℂ} [IsAlgClosed K] {x : κ → ℂ} (hx : x ≠ 0) :
    artinGaloisDef_56 K x = 0 ↔ ∀ c₀ i, x i / x c₀ ∈ K := by
  constructor
  · intro h c₀ i
    by_cases hc : x c₀ = 0
    · rw [hc, div_zero]; exact K.zero_mem
    by_contra hn
    have : 1 ≤ artinGaloisDef_56 K x := ((hR κ κ K _ _ hx hx).1 c₀ hc 1).2
      ⟨fun _ => i, algebraicIndependent_unique_type_iff.2 fun ha => hn (artin_galois_mem_lem_1392 ha)⟩
    omega
  · intro h
    obtain ⟨c₀, hc⟩ := Function.ne_iff.1 hx
    by_contra hn
    obtain ⟨j, hj⟩ := ((hR κ κ K _ _ hx hx).1 c₀ hc 1).1 (by omega)
    exact hj.transcendental 0 (isAlgebraic_algebraMap (⟨_, h c₀ (j 0)⟩ : K))
theorem artin_galois_le_lem_2340 (hR : IsFinrankSubmoduleAbsLePred) {κ κ' : Type} [Fintype κ] [Fintype κ'] {K : Subfield ℂ} {x : κ → ℂ} {y : κ' → ℂ}
    (hx : x ≠ 0) (hy : y ≠ 0) (h : IsComplexAnalyticEqPred292 K x y) : artinGaloisDef_56 K y ≤ artinGaloisDef_56 K x := by
  obtain ⟨-, a, b, -⟩ := hR κ κ' K x y hx hy
  have := b.1 h
  omega

theorem linear_recurrence_iff_lem_90 {G : ℕ} {𝔩 h_step_hyp_27536 : Lie G} (h : 𝔩 ≤ h_step_hyp_27536) : core_arithmetic_le_lem 𝔩 ≤ core_arithmetic_le_lem h_step_hyp_27536 := Submodule.span_mono (Set.image_mono h)
theorem finrank_submodule_le_lem_6 {G : ℕ} {𝔩 h_step_hyp_27536 : Lie G} (h : 𝔩 ≤ h_step_hyp_27536) (T : ArtinGaloisNs1088 G) : finrankDef_12 𝔩 T ≤ finrankDef_12 h_step_hyp_27536 T :=
  Submodule.finrank_mono (Submodule.span_mono (Set.image_mono h))
theorem submodule_exists_lem_20 {𝔩 h_step_hyp_27536 : Lie (g + r)} (h : 𝔩 ≤ h_step_hyp_27536) (T : ArtinGaloisNs1088 (g + r)) : submoduleAbsDef 𝔩 T ⊆ submoduleAbsDef h_step_hyp_27536 T := fun _ a => ⟨a.1, linear_recurrence_iff_lem_90 h a.2⟩
theorem matrix_linear_mem_lem_1500 (𝔩 : Lie (g + r)) {T : ArtinGaloisNs1088 (g + r)} (h : T ∈ absDef_574 g r) : T ∈ submoduleAbsDef 𝔩 T := ⟨h, by simp⟩
theorem ConvexMeasureNs1540.artin_galois_iff_lem_678 {𝔥 : Lie (g + r)} {T₀ T : ArtinGaloisNs1088 (g + r)} (h : ConvexMeasureNs1540 𝔥 T₀) : T ∈ submoduleAbsDef 𝔥 T₀ ↔ ConvexMeasureNs1540 𝔥 T :=
  ⟨fun a => ⟨a.1, h.2.1, by simpa using (core_arithmetic_le_lem 𝔥).add_mem a.2 h.2.2⟩, fun a => ⟨a.1, (core_arithmetic_le_lem 𝔥).sub_mem a.2.2 h.2.2⟩⟩
theorem ConvexMeasureNs1540.closed_eq_lem_28 {𝔥 : Lie (g + r)} {T₀ T : ArtinGaloisNs1088 (g + r)} (h : ConvexMeasureNs1540 𝔥 T₀) (h' : ConvexMeasureNs1540 𝔥 T) : submoduleAbsDef 𝔥 T = submoduleAbsDef 𝔥 T₀ := by
  ext x; rw [h.artin_galois_iff_lem_678, h'.artin_galois_iff_lem_678]
theorem ConvexMeasureNs1540.up {𝔥 h_step_hyp_41076 : Lie (g + r)} {T : ArtinGaloisNs1088 (g + r)} (h : ConvexMeasureNs1540 𝔥 T) (hl : 𝔥 ≤ h_step_hyp_41076) (hp : ∀ A ∈ h_step_hyp_41076, IsTensorLiouvilleExistsPred10 A) : ConvexMeasureNs1540 h_step_hyp_41076 T :=
  ⟨h.1, hp, linear_recurrence_iff_lem_90 hl h.2.2⟩
theorem core_arithmetic_eq_lem_248 {G : ℕ} (T : ArtinGaloisNs1088 G) : arithmeticAction (1 : IsMultiplicativeSpectrumPoint G).1 T = T := by
  have : ((1 : IsMultiplicativeSpectrumPoint G).1.map (Int.cast : ℤ → ℂ)) = fromBlocks 1 0 0 1 := by
    rw [fromBlocks_one]; exact Matrix.map_one _ Int.cast_zero Int.cast_one
  simp only [arithmeticAction, den, this, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
  simp
theorem artin_galois_mem_lem_1248 {G : ℕ} (Γ : Subgroup (IsMultiplicativeSpectrumPoint G)) {X : Set (ArtinGaloisNs1088 G)} {T : ArtinGaloisNs1088 G} (h : T ∈ X) : T ∈ abelian_heights_le_lem_94 Γ X :=
  ⟨1, Γ.one_mem, T, h, (core_arithmetic_eq_lem_248 T).symm⟩
theorem matrix_linear_subset_lem_24 {G : ℕ} (Γ : Subgroup (IsMultiplicativeSpectrumPoint G)) {X Y : Set (ArtinGaloisNs1088 G)} (h : X ⊆ Y) : abelian_heights_le_lem_94 Γ X ⊆ abelian_heights_le_lem_94 Γ Y :=
  fun _ ⟨γ, a, T, b, c⟩ => ⟨γ, a, T, h b, c⟩
theorem convex_measure_eventually_lem_94 {𝔩 : Lie (g + r)} {N N' : ℕ} (h : MatrixLinearNs466 𝔩 N) (hN : N ≤ N') : MatrixLinearNs466 𝔩 N' :=
  let ⟨γ, a, b⟩ := h
  ⟨γ, a, b.trans (Submodule.span_mono fun _ ⟨c, B, d, e⟩ => ⟨c, B, fun i j => (d i j).trans (by exact_mod_cast hN), e⟩)⟩
theorem matrix_eq_lem_772 {G : ℕ} (γ δ : IsMultiplicativeSpectrumPoint G) : combinatoricsGraphDef_32 (γ * δ).1 = combinatoricsGraphDef_32 γ.1 * combinatoricsGraphDef_32 δ.1 := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem matrix_mem_lem_264 {G : ℕ} (γ : IsMultiplicativeSpectrumPoint G) : combinatoricsGraphDef_32 γ⁻¹.1 = (combinatoricsGraphDef_32 γ.1)⁻¹ := by
  refine (Matrix.inv_eq_left_inv ?_).symm
  rw [← matrix_eq_lem_772, inv_mul_cancel]; exact Matrix.map_one _ Int.cast_zero Int.cast_one
theorem artin_galois_eq_lem_822 {G : ℕ} (γ : IsMultiplicativeSpectrumPoint G) {𝔩 h_step_hyp_27536 : Lie G} (h : CoreArithmeticNs3204 (combinatoricsGraphDef_32 γ.1) 𝔩 h_step_hyp_27536) : CoreArithmeticNs3204 (combinatoricsGraphDef_32 γ⁻¹.1) h_step_hyp_27536 𝔩 := fun A => by
  have e : combinatoricsGraphDef_32 γ.1 * combinatoricsGraphDef_32 γ⁻¹.1 = 1 := by
    rw [← matrix_eq_lem_772, mul_inv_cancel]; exact Matrix.map_one _ Int.cast_zero Int.cast_one
  rw [h, ← matrix_mem_lem_264, ← matrix_mem_lem_264, inv_inv]
  simp only [← Matrix.mul_assoc, e, Matrix.one_mul]
  rw [Matrix.mul_assoc, e, Matrix.mul_one]

theorem artin_galois_eq_lem_9284 (h5 : IsMatrixLinearIffPred6) (h_eq_hyp_32 : IsMatrixLinearIffPred28) : IsFinrankLePred76 := by
  intro g r 𝔮 𝔟 val_fld_1926 𝔲 val_fld_1400 a a' s hu ha hw ha'
  obtain ⟨⟨l1, sqrtNormIntegralDef, core_arithmetic_le_lem_1308, core_arithmetic_le_lem_2090⟩, ex⟩ := s
  have pb : ∀ A ∈ 𝔟, IsTensorLiouvilleExistsPred10 A := fun A h => ha.2.1 A (l1 h)
  have f := (h5 g r).2.2
  have nb : ∀ T, ConvexMeasureNs1540 𝔮 T → ArtinGaloisNs1668 𝔟 T := fun T h => ((f T h.1).2.2.2.1 𝔟 pb).2 (((f T h.1).2.1 𝔮 h.2.2).trans sqrtNormIntegralDef)
  have matrix_linear_prop_lem_2132 : ∀ 𝔥 T, ConvexMeasureNs1540 𝔥 T → ArtinGaloisNs1668 𝔥 T := fun 𝔥 T h => ((f T h.1).2.2.1 𝔥 h).1
  have artin_galois_le_lem_2152 : ConvexMeasureNs1540 𝔮 a' := ha'.up core_arithmetic_le_lem_1308 ha.2.1
  obtain ⟨tac_step, IsFinrankHasSumSumExistsPred, coreArithmeticDef_2492⟩ := (h_eq_hyp_32 g r 𝔟 a (nb a ha)).2.1 a' hw
  obtain ⟨a'', w'', h'', m''⟩ := ex a ha
  have n'' := (h_eq_hyp_32 g r val_fld_1926 a'' (matrix_linear_prop_lem_2132 _ _ h'')).2.2.2.1 𝔟 (nb _ (h''.up core_arithmetic_le_lem_1308 ha.2.1))
  have m' : finrankDef_12 (val_fld_1926 ⊓ 𝔟) a' = Module.finrank ℚ val_fld_1400 := by
    rw [← m'']
    refine ((h_eq_hyp_32 g r _ a'' n''.1).2.1 a' ?_).2.2
    rw [n''.2.1, ((h_eq_hyp_32 g r 𝔟 a (nb a ha)).2.1 a'' w'').2.1]
    exact ⟨h''.artin_galois_iff_lem_678.2 ha', hw⟩
  have IsMatrixSumEqPred2 : ∀ S ∈ val_fld_1400, S.IsSymm := fun S hS => by
    have := (pb _ ((core_arithmetic_le_lem_2090.trans inf_le_right) (LieSubalgebra.subset_lieSpan ⟨S, hS, rfl⟩))).1
    simp only [PolynomialRingsNs660, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add] at this
    ext i j
    have e := congrFun (congrFun this (.inr (finSumFinEquiv (.inr i)))) (.inr (finSumFinEquiv (.inr j)))
    simp at e
    simp only [transpose_apply]
    linarith
  obtain ⟨-, nu, mu, -⟩ := (f a' artin_galois_le_lem_2152.1).2.2.2.2.2 val_fld_1400 IsMatrixSumEqPred2
  have artin_galois_le_lem_818 : ∀ T 𝔥, ConvexMeasureNs1540 𝔥 T → submoduleDef_14 T ≤ 𝔥 := fun T 𝔥 h => (f T h.1).2.1 𝔥 h.2.2
  have u1 : tensorLiouvilleDef_70 𝔲 a ≤ 𝔮 := sup_le (artin_galois_le_lem_818 _ _ ha) (hu.trans l1)
  have core_arithmetic_eq_lem_20322 : tensorLiouvilleDef_70 val_fld_1400 a' ≤ val_fld_1926 := sup_le (artin_galois_le_lem_818 _ _ ha') (core_arithmetic_le_lem_2090.trans inf_le_left)
  have A1 : ConvexMeasureNs1540 (tensorLiouvilleDef_70 𝔲 a) a := (f a ha.1).1.up le_sup_left fun A h => ha.2.1 A (u1 h)
  have A2 : ConvexMeasureNs1540 (tensorLiouvilleDef_70 val_fld_1400 a') a' := (f a' artin_galois_le_lem_2152.1).1.up le_sup_left fun A h => ha'.2.1 A (core_arithmetic_eq_lem_20322 h)
  have s1 := ((h_eq_hyp_32 g r 𝔟 a (nb a ha)).2.2.2.1 _ (matrix_linear_prop_lem_2132 _ _ A1)).2.2.2.2 (u1.trans sqrtNormIntegralDef)
  have s2 := ((h_eq_hyp_32 g r 𝔟 a' tac_step).2.2.2.1 _ (matrix_linear_prop_lem_2132 _ _ A2)).2.2.2.2 (core_arithmetic_eq_lem_20322.trans (core_arithmetic_le_lem_1308.trans sqrtNormIntegralDef))
  have WittSubspaceNs1172 : ConvexMeasureNs1540 (𝔟 ⊔ tensorLiouvilleDef_70 𝔲 a) a := A1.up le_sup_right s1.1.2.1
  have SchemesCurvesNs650 : ConvexMeasureNs1540 (𝔟 ⊔ tensorLiouvilleDef_70 val_fld_1400 a') a' := A2.up le_sup_right s2.1.2.1
  have h_step_hyp_36096 : ConvexMeasureNs1540 (𝔟 ⊔ tensorLiouvilleDef_70 𝔲 a) a' := WittSubspaceNs1172.artin_galois_iff_lem_678.1 (submodule_exists_lem_20 le_sup_left _ hw)
  have PolynomialRingsStruct56 : ConvexMeasureNs1540 (𝔟 ⊔ tensorLiouvilleDef_70 val_fld_1400 a') a := SchemesCurvesNs650.artin_galois_iff_lem_678.1 (submodule_exists_lem_20 le_sup_left _ (IsFinrankHasSumSumExistsPred ▸ matrix_linear_mem_lem_1500 𝔟 ha.1))
  have e : 𝔟 ⊔ tensorLiouvilleDef_70 val_fld_1400 a' = 𝔟 ⊔ tensorLiouvilleDef_70 𝔲 a :=
    le_antisymm (sup_le le_sup_left (sup_le (artin_galois_le_lem_818 _ _ h_step_hyp_36096) ((core_arithmetic_le_lem_2090.trans inf_le_right).trans le_sup_left)))
      (sup_le le_sup_left (sup_le (artin_galois_le_lem_818 _ _ PolynomialRingsStruct56) (hu.trans le_sup_left)))
  have e1 := ((h_eq_hyp_32 g r _ a s1.1).2.1 a' (WittSubspaceNs1172.artin_galois_iff_lem_678.2 h_step_hyp_36096)).2.2
  have e2 : finrankDef_12 (𝔟 ⊓ tensorLiouvilleDef_70 val_fld_1400 a') a' = Module.finrank ℚ val_fld_1400 :=
    le_antisymm (m' ▸ finrank_submodule_le_lem_6 (le_inf (inf_le_right.trans core_arithmetic_eq_lem_20322) inf_le_left) _)
      (mu ▸ finrank_submodule_le_lem_6 (le_inf (core_arithmetic_le_lem_2090.trans inf_le_right) le_sup_right) _)
  have t := (h_eq_hyp_32 g r 𝔟 a' tac_step).2.2.2.1 _ (matrix_linear_prop_lem_2132 _ _ ha')
  have witt_subspace_eq_lem_2272 := t.2.2.2.2 (core_arithmetic_le_lem_1308.trans sqrtNormIntegralDef)
  have matrix_linear_eq_lem_9940 : finrankDef_12 𝔮 a' ≤ finrankDef_12 (𝔟 ⊔ val_fld_1926) a' := by
    refine le_trans (((h_eq_hyp_32 g r 𝔮 a' (matrix_linear_prop_lem_2132 _ _ artin_galois_le_lem_2152)).2.2.2.1 _ witt_subspace_eq_lem_2272.1).2.2.2.1.1 fun T hT => ?_) (finrank_submodule_le_lem_6 inf_le_right _)
    have hT' := artin_galois_le_lem_2152.artin_galois_iff_lem_678.1 hT
    obtain ⟨T', abelianHeightsDef_260, complexAnalyticDef_38, -⟩ := ex T hT'
    refine (ha'.up le_sup_right witt_subspace_eq_lem_2272.1.2.1).artin_galois_iff_lem_678.2 ⟨hT.1, witt_subspace_eq_lem_2272.1.2.1, ?_⟩
    simpa using (core_arithmetic_le_lem (𝔟 ⊔ val_fld_1926)).sub_mem (linear_recurrence_iff_lem_90 le_sup_right complexAnalyticDef_38.2.2) (linear_recurrence_iff_lem_90 le_sup_left abelianHeightsDef_260.2)
  have matrix_linear_eq_lem_662 := finrank_submodule_le_lem_6 (sup_le l1 core_arithmetic_le_lem_1308) a'
  have matrix_linear_eq_lem_8308 := ((h_eq_hyp_32 g r 𝔮 a (matrix_linear_prop_lem_2132 _ _ ha)).2.1 a' (ha.artin_galois_iff_lem_678.2 artin_galois_le_lem_2152)).2.2
  have s1' := s1.2
  have s2' := s2.2
  have h_le_hyp_6438 := witt_subspace_eq_lem_2272.2
  rw [e] at s2'
  rw [inf_comm] at m' core_arithmetic_le_lem_2090
  refine ⟨by omega, by omega, ?_⟩
  rw [← IsFinrankHasSumSumExistsPred, ← t.2.1]
  refine Set.Subset.antisymm (((h_eq_hyp_32 g r _ a' t.1).2.2.2.1 _ nu).2.2.2.1.2 ?_) (submodule_exists_lem_20 core_arithmetic_le_lem_2090 _)
  rw [m', ← mu]; exact finrank_submodule_le_lem_6 (le_inf core_arithmetic_le_lem_2090 le_rfl) _
end OptimalSubvarieties
