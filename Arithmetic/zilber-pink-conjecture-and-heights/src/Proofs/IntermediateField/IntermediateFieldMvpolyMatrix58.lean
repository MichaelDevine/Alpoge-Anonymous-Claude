import Proofs.Matrix.MatrixComplexFilterDefs3

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832
open Matrix Complex aux_sym_9078 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

theorem AuxNs1460.aux_decl_400 {P Q : ℕ → Prop} (h : AuxNs1460 P) (h' : AuxNs1460 Q) : AuxNs1460 fun M => P M ∧ Q M :=
  let ⟨a, ha, h₁⟩ := h
  let ⟨b, hb, h₂⟩ := h'
  ⟨a * b, Nat.mul_pos ha hb, fun M h0 hd => ⟨h₁ M h0 ((dvd_mul_right a b).trans hd), h₂ M h0 ((dvd_mul_left b a).trans hd)⟩⟩
theorem AuxNs1460.mono {P Q : ℕ → Prop} (h : AuxNs1460 P) (h' : ∀ M, 0 < M → P M → Q M) : AuxNs1460 Q :=
  let ⟨a, ha, h₁⟩ := h
  ⟨a, ha, fun M h0 hd => h' M h0 (h₁ M h0 hd)⟩
theorem eventually_filter_exists_lem_3 {α : Type} {𝒰 : Ultrafilter ℕ} {P : α → Prop} {Q : ℕ → α → Prop}
    (h : ∀ᶠ m in (𝒰 : Filter ℕ), ∃ x, P x ∧ Q m x) : ∃ a : ℕ → α, (∀ m, P (a m)) ∧ ∀ᶠ m in (𝒰 : Filter ℕ), Q m (a m) := by
  classical
  obtain ⟨m₀, x₀, h₀, -⟩ := h.exists
  refine ⟨fun m => if h : ∃ x, P x ∧ Q m x then h.choose else x₀, fun m => ?_, h.mono fun m hm => ?_⟩
  · by_cases hm : ∃ x, P x ∧ Q m x
    · simp only [dif_pos hm]; exact hm.choose_spec.1
    · simp only [dif_neg hm]; exact h₀
  · simp only [dif_pos hm]; exact hm.choose_spec.2

theorem aux_lem_5346 {κ : Type} {P : MvPolynomial κ ℂ} {k : ℕ} (h : P.IsHomogeneous k) (s : ℂ) (x : κ → ℂ) :
    eval (s • x) P = s ^ k * eval x P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have : m.degree = k := by
    by_contra hn
    exact (mem_support_iff.1 hm) (h.coeff_eq_zero hn)
  have e : ∑ i ∈ m.support, m i = k := this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, e]
  ring
theorem aux_lem_28813 {A κ : Type} {θ : A → κ → ℂ} {K : Set ℂ} {f : A → ℂ} (hf : f ∈ F.mvpolyComplexCoeffDef_14 θ K) {a b : A}
    (h : aux_sym_5591 (θ a) (θ b)) : f b = 0 ↔ f a = 0 := by
  obtain ⟨k, P, hP, -, rfl⟩ := hf
  obtain ⟨s, hs, e⟩ := h
  simp only [e, aux_lem_5346 hP, mul_eq_zero, pow_eq_zero_iff', hs, false_and, false_or]
theorem eq_of_complex_lem_786 {A κ : Type} {X : Set A} {θ : A → κ → ℂ} (K : Set ℂ) {a b : A} (h : aux_sym_5591 (θ a) (θ b)) :
    F.aux_decl_367 X θ K b = F.aux_decl_367 X θ K a := by
  ext t
  exact and_congr_right fun _ => forall₂_congr fun f hf => by rw [aux_lem_28813 hf h]
theorem mem_of_complex_lem_189 {A κ : Type} {X : Set A} (θ : A → κ → ℂ) (K : Set ℂ) {a : A} (h : a ∈ X) : a ∈ F.aux_decl_367 X θ K a :=
  ⟨h, fun _ _ h => h⟩
theorem aux_lem_14958 {A κ : Type} (X : Set A) (θ : A → κ → ℂ) (K : Set ℂ) (a : A) :
    F.aux_sym_223 X (F.mvpolyComplexCoeffDef_14 θ K) (F.aux_decl_367 X θ K a) :=
  ⟨{f ∈ F.mvpolyComplexCoeffDef_14 θ K | f a = 0}, fun _ h => h.1, by
    ext t; exact and_congr_right fun _ => ⟨fun h f hf => h f hf.1 hf.2, fun h f hf h0 => h f ⟨hf, h0⟩⟩⟩
theorem aux_lem_18486 {A κ : Type} {X : Set A} {θ : A → κ → ℂ} {K : Set ℂ} {a : A} {V : Set A}
    (hV : F.aux_sym_223 X (F.mvpolyComplexCoeffDef_14 θ K) V) (h : a ∈ V) : F.aux_decl_367 X θ K a ⊆ V := by
  obtain ⟨T, hT, rfl⟩ := hV
  exact fun t ht => ⟨ht.1, fun f hf => ht.2 f (hT hf) (h.2 f hf)⟩
theorem aux_sym_10542 {A κ : Type} (θ : A → κ → ℂ) {K K' : Set ℂ} (h : K ⊆ K') : F.mvpolyComplexCoeffDef_14 θ K ⊆ F.mvpolyComplexCoeffDef_14 θ K' :=
  fun _ ⟨k, P, a, b, c⟩ => ⟨k, P, a, fun m => h (b m), c⟩
theorem of_complex_lem_416 {A κ : Type} {X : Set A} {θ : A → κ → ℂ} {K K' : Set ℂ} (h : K ⊆ K') {V : Set A}
    (hV : F.aux_sym_223 X (F.mvpolyComplexCoeffDef_14 θ K) V) : F.aux_sym_223 X (F.mvpolyComplexCoeffDef_14 θ K') V :=
  let ⟨T, a, b⟩ := hV
  ⟨T, a.trans (aux_sym_10542 θ h), b⟩

theorem iff_of_complex_lem_70 {x : ℂ} : x ∈ F.aux_sym_4014 ↔ IsAlgebraic ℚ x := mem_algebraicClosure_iff
instance : IsAlgClosed F.aux_sym_4014 := (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed
theorem complex_lem_71 : (F.aux_sym_4014 : Set ℂ).Countable := (Algebraic.countable ℚ ℂ).mono fun _ h => iff_of_complex_lem_70.1 h
instance : Countable F.aux_sym_4014 := complex_lem_71.to_subtype
theorem mem_of_subfield_complex_lem_15 {K : Subfield ℂ} [IsAlgClosed K] {x : ℂ} (h : IsAlgebraic K x) : x ∈ K := by
  have := minpoly.mem_range_of_degree_eq_one K x (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible h.isIntegral))
  obtain ⟨y, rfl⟩ := this
  exact y.2
theorem of_subfield_complex_lem_7 (E : Subfield ℂ) {x : ℂ} (h : x ∈ F.aux_sym_4014) : IsAlgebraic E x := (iff_of_complex_lem_70.1 h).tower_top E
theorem le_of_complex_lem_46 (K : Subfield ℂ) [IsAlgClosed K] : F.aux_sym_4014 ≤ K := fun _ h => mem_of_subfield_complex_lem_15 (of_subfield_complex_lem_7 K h)
theorem mem_of_ring_hom_complex_lem_4 (σ : ℂ ≃+* ℂ) {x : ℂ} (h : x ∈ F.aux_sym_4014) : σ x ∈ F.aux_sym_4014 :=
  iff_of_complex_lem_70.2 ((iff_of_complex_lem_70.1 h).algHom σ.toRingHom.toRatAlgHom)
theorem subfield_complex_le_lem {t : Set ℂ} (ht : t.Finite) (h : t ⊆ F.aux_sym_4014) :
    ∃ E : Subfield ℂ, FiniteDimensional ℚ E ∧ t ⊆ E ∧ E ≤ F.aux_sym_4014 := by
  have := ht.to_subtype
  have hf : FiniteDimensional ℚ (IntermediateField.adjoin ℚ t) :=
    IntermediateField.finiteDimensional_adjoin fun x hx => (iff_of_complex_lem_70.1 (h hx)).isIntegral
  refine ⟨(IntermediateField.adjoin ℚ t).toSubfield, hf, IntermediateField.subset_adjoin ℚ t, ?_⟩
  exact (IntermediateField.adjoin_le_iff (T := algebraicClosure ℚ ℂ)).2 h
theorem aux_mem_lem_50 {M : ℕ} (hM : 0 < M) : ex (1 / (2 * M ^ 2)) ∈ F.aux_sym_4014 := by
  refine iff_of_complex_lem_70.2 (IsAlgebraic.of_pow (n := 2 * M ^ 2) (by positivity) ?_)
  have h0 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have : ex (1 / (2 * M ^ 2)) ^ (2 * M ^ 2) = 1 := by
    rw [ex, ← Complex.exp_nat_mul]
    convert Complex.exp_two_pi_mul_I using 2
    push_cast; field_simp
  rw [this]; exact isAlgebraic_one

theorem aux_iff_lem_10 {σ : Type} {K : Subfield ℂ} {P : MvPolynomial σ ℂ} :
    Over K P ↔ ∃ Q : MvPolynomial σ K, map K.subtype Q = P := by
  constructor
  · intro h
    refine ⟨∑ m ∈ P.support, monomial m ⟨P.coeff m, h m⟩, ?_⟩
    rw [map_sum]; simp only [map_monomial]; exact P.as_sum.symm
  · rintro ⟨Q, rfl⟩ m
    rw [coeff_map]; exact (Q.coeff m).2
theorem of_mvpoly_subfield_lem_8 {σ τ : Type} {K : Subfield ℂ} {P : MvPolynomial σ ℂ} (h : Over K P) (f : σ → MvPolynomial τ ℂ)
    (hf : ∀ i, Over K (f i)) : Over K (bind₁ f P) := by
  obtain ⟨Q, rfl⟩ := aux_iff_lem_10.1 h
  choose f' hf' using fun i => aux_iff_lem_10.1 (hf i)
  exact aux_iff_lem_10.2 ⟨bind₁ f' Q, by rw [map_bind₁]; simp only [hf']⟩
theorem mvpoly_complex_of_subfield_lem_2 {σ : Type} (K : Subfield ℂ) (i : σ) : Over K (X i : MvPolynomial σ ℂ) := aux_iff_lem_10.2 ⟨X i, map_X _ _⟩
theorem mvpoly_complex_of_subfield_lem {σ : Type} {K : Subfield ℂ} {c : ℂ} (h : c ∈ K) : Over K (C c : MvPolynomial σ ℂ) :=
  aux_iff_lem_10.2 ⟨C ⟨c, h⟩, map_C _ _⟩
theorem Over.mul {σ : Type} {K : Subfield ℂ} {P Q : MvPolynomial σ ℂ} (h : Over K P) (h' : Over K Q) : Over K (P * Q) := by
  obtain ⟨P, rfl⟩ := aux_iff_lem_10.1 h
  obtain ⟨Q, rfl⟩ := aux_iff_lem_10.1 h'
  exact aux_iff_lem_10.2 ⟨P * Q, map_mul _ _ _⟩
theorem eval_eq_lem_132 {σ τ : Type} (x : τ → ℂ) (f : σ → MvPolynomial τ ℂ) (P : MvPolynomial σ ℂ) :
    eval x (bind₁ f P) = eval (fun i => eval x (f i)) P := eval₂Hom_bind₁ _ _ _ _
theorem AuxNs6773.aux_decl_5 {σ τ : Type} {K : Subfield ℂ} {𝒰 : Ultrafilter ℕ} {x : ℕ → τ → ℂ} {ξ : τ → ℂ} (h : AuxNs6773 K 𝒰 x ξ)
    (f : σ → MvPolynomial τ ℂ) (hf : ∀ i, Over K (f i)) :
    AuxNs6773 K 𝒰 (fun m i => eval (x m) (f i)) (fun i => eval ξ (f i)) := fun P hP => by
  simpa only [eval_eq_lem_132] using h _ (of_mvpoly_subfield_lem_8 hP f hf)
theorem AuxNs6773.comp {σ τ : Type} {K : Subfield ℂ} {𝒰 : Ultrafilter ℕ} {x : ℕ → τ → ℂ} {ξ : τ → ℂ} (h : AuxNs6773 K 𝒰 x ξ)
    (e : σ → τ) : AuxNs6773 K 𝒰 (fun m i => x m (e i)) (fun i => ξ (e i)) := by
  simpa only [eval_X] using h.aux_decl_5 (fun i => X (e i)) fun i => mvpoly_complex_of_subfield_lem_2 K _
theorem aux_sym_5556 {κ : Type} {K : Subfield ℂ} {P : MvPolynomial κ ℂ} (h : Over K P) (c₀ : κ) : ∃ (n : ℕ) (Q : MvPolynomial κ ℂ),
    Q.IsHomogeneous n ∧ Over K Q ∧ ∀ x : κ → ℂ, x c₀ ≠ 0 → eval x Q = x c₀ ^ n * eval (fun c => x c / x c₀) P := by
  refine ⟨P.totalDegree, ∑ k ∈ Finset.range (P.totalDegree + 1), X c₀ ^ (P.totalDegree - k) * homogeneousComponent k P,
    IsHomogeneous.sum _ _ _ fun k hk => ?_, fun m => ?_, fun x hx => ?_⟩
  · have := (isHomogeneous_X_pow (R := ℂ) c₀ (P.totalDegree - k)).mul (homogeneousComponent_isHomogeneous k P)
    rwa [Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))] at this
  · rw [coeff_sum]
    refine K.sum_mem fun k _ => Over.mul (aux_iff_lem_10.2 ⟨X c₀ ^ (P.totalDegree - k), by simp⟩) (fun m' => ?_) m
    rw [coeff_homogeneousComponent]; split_ifs
    exacts [h m', K.zero_mem]
  · conv_rhs => rw [← sum_homogeneousComponent P]
    rw [sum_homogeneousComponent P, map_sum]
    conv_rhs => rw [show eval (fun c => x c / x c₀) P = ∑ k ∈ Finset.range (P.totalDegree + 1),
      eval (fun c => x c / x c₀) (homogeneousComponent k P) by rw [← map_sum, sum_homogeneousComponent]]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have e : x = x c₀ • fun c => x c / x c₀ := by ext c; simp [mul_div_cancel₀, hx]
    have e2 := aux_lem_5346 (homogeneousComponent_isHomogeneous k P) (x c₀) fun c => x c / x c₀
    rw [← e] at e2
    rw [map_mul, map_pow, eval_X, e2, ← mul_assoc, ← pow_add, Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))]
theorem le_of_subfield_complex_lem_3 (hR : aux_sym_8642) {A κ : Type} [Fintype κ] {X : Set A} {θ : A → κ → ℂ} {K : Subfield ℂ} {a b : A}
    (ha : θ a ≠ 0) (h : a ∈ F.aux_decl_367 X θ K b) : aux_sym_332 K (θ a) ≤ aux_sym_332 K (θ b) := by
  obtain ⟨c₀, hc⟩ := Function.ne_iff.1 ha
  have hb : θ b c₀ ≠ 0 := fun h0 => hc (by
    simpa using h.2 _ ⟨1, MvPolynomial.X c₀, isHomogeneous_X _ _, mvpoly_complex_of_subfield_lem_2 K c₀, rfl⟩ (by simpa using h0))
  have hb' : θ b ≠ 0 := fun h0 => hb (by rw [h0]; rfl)
  obtain ⟨j, hj⟩ := ((hR κ κ K _ _ ha ha).1 c₀ hc _).1 le_rfl
  refine ((hR κ κ K _ _ hb' hb').1 c₀ hb _).2 ⟨j, algebraicIndependent_iff.2 fun P hP => algebraicIndependent_iff.1 hj P ?_⟩
  obtain ⟨n, Q, h1, h2, h3⟩ := aux_sym_5556 (aux_iff_lem_10.2 ⟨rename j P, rfl⟩) c₀
  have key : ∀ x : κ → ℂ, eval x (map K.subtype (rename j P)) = aeval (fun i => x (j i)) P := fun x => by
    rw [eval_map, eval₂_rename]; rfl
  have := h.2 _ ⟨n, Q, h1, h2, rfl⟩ (by simp only [h3 _ hb, key, hP, mul_zero])
  simp only [h3 _ hc, key] at this
  exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ hc)
theorem iff_of_subfield_complex_lem_3 (hR : aux_sym_8642) {κ : Type} [Fintype κ] {K : Subfield ℂ} [IsAlgClosed K] {x : κ → ℂ} (hx : x ≠ 0) :
    aux_sym_332 K x = 0 ↔ ∀ c₀ i, x i / x c₀ ∈ K := by
  constructor
  · intro h c₀ i
    by_cases hc : x c₀ = 0
    · rw [hc, div_zero]; exact K.zero_mem
    by_contra hn
    have : 1 ≤ aux_sym_332 K x := ((hR κ κ K _ _ hx hx).1 c₀ hc 1).2
      ⟨fun _ => i, algebraicIndependent_unique_type_iff.2 fun ha => hn (mem_of_subfield_complex_lem_15 ha)⟩
    omega
  · intro h
    obtain ⟨c₀, hc⟩ := Function.ne_iff.1 hx
    by_contra hn
    obtain ⟨j, hj⟩ := ((hR κ κ K _ _ hx hx).1 c₀ hc 1).1 (by omega)
    exact hj.transcendental 0 (isAlgebraic_algebraMap (⟨_, h c₀ (j 0)⟩ : K))
theorem aux_le_lem_6591 (hR : aux_sym_8642) {κ κ' : Type} [Fintype κ] [Fintype κ'] {K : Subfield ℂ} {x : κ → ℂ} {y : κ' → ℂ}
    (hx : x ≠ 0) (hy : y ≠ 0) (h : subfieldComplexDef_11 K x y) : aux_sym_332 K y ≤ aux_sym_332 K x := by
  obtain ⟨-, a, b, -⟩ := hR κ κ' K x y hx hy
  have := b.1 h
  omega

theorem aux_lem_27600 {G : ℕ} {𝔩 h_step_24355 : Lie G} (h : 𝔩 ≤ h_step_24355) : aux_sym_13 𝔩 ≤ aux_sym_13 h_step_24355 := Submodule.span_mono (Set.image_mono h)
theorem aux_le_lem_2017 {G : ℕ} {𝔩 h_step_24355 : Lie G} (h : 𝔩 ≤ h_step_24355) (T : aux_sym_3628 G) : aux_sym_5355 𝔩 T ≤ aux_sym_5355 h_step_24355 T :=
  Submodule.finrank_mono (Submodule.span_mono (Set.image_mono h))
theorem aux_subset_lem_45 {𝔩 h_step_24355 : Lie (g + r)} (h : 𝔩 ≤ h_step_24355) (T : aux_sym_3628 (g + r)) : aux_sym_179 𝔩 T ⊆ aux_sym_179 h_step_24355 T := fun _ a => ⟨a.1, aux_lem_27600 h a.2⟩
theorem aux_mem_lem_1481 (𝔩 : Lie (g + r)) {T : aux_sym_3628 (g + r)} (h : T ∈ aux_sym_10858 g r) : T ∈ aux_sym_179 𝔩 T := ⟨h, by simp⟩
theorem aux_sym_7570.aux_lem_26489 {𝔥 : Lie (g + r)} {T₀ T : aux_sym_3628 (g + r)} (h : aux_sym_7570 𝔥 T₀) : T ∈ aux_sym_179 𝔥 T₀ ↔ aux_sym_7570 𝔥 T :=
  ⟨fun a => ⟨a.1, h.2.1, by simpa using (aux_sym_13 𝔥).add_mem a.2 h.2.2⟩, fun a => ⟨a.1, (aux_sym_13 𝔥).sub_mem a.2.2 h.2.2⟩⟩
theorem aux_sym_7570.aux_eq_lem_15017 {𝔥 : Lie (g + r)} {T₀ T : aux_sym_3628 (g + r)} (h : aux_sym_7570 𝔥 T₀) (h' : aux_sym_7570 𝔥 T) : aux_sym_179 𝔥 T = aux_sym_179 𝔥 T₀ := by
  ext x; rw [h.aux_lem_26489, h'.aux_lem_26489]
theorem aux_sym_7570.up {𝔥 h_step_36266 : Lie (g + r)} {T : aux_sym_3628 (g + r)} (h : aux_sym_7570 𝔥 T) (hl : 𝔥 ≤ h_step_36266) (hp : ∀ A ∈ h_step_36266, auxDef_2505 A) : aux_sym_7570 h_step_36266 T :=
  ⟨h.1, hp, aux_lem_27600 hl h.2.2⟩
theorem aux_sym_324 {G : ℕ} (T : aux_sym_3628 G) : aux_sym_47 (1 : aux_sym_5458 G).1 T = T := by
  have : ((1 : aux_sym_5458 G).1.map (Int.cast : ℤ → ℂ)) = fromBlocks 1 0 0 1 := by
    rw [fromBlocks_one]; exact Matrix.map_one _ Int.cast_zero Int.cast_one
  simp only [aux_sym_47, den, this, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
  simp
theorem aux_mem_lem_2483 {G : ℕ} (Γ : Subgroup (aux_sym_5458 G)) {X : Set (aux_sym_3628 G)} {T : aux_sym_3628 G} (h : T ∈ X) : T ∈ aux_sym_1032 Γ X :=
  ⟨1, Γ.one_mem, T, h, (aux_sym_324 T).symm⟩
theorem aux_subset_lem_64 {G : ℕ} (Γ : Subgroup (aux_sym_5458 G)) {X Y : Set (aux_sym_3628 G)} (h : X ⊆ Y) : aux_sym_1032 Γ X ⊆ aux_sym_1032 Γ Y :=
  fun _ ⟨γ, a, T, b, c⟩ => ⟨γ, a, T, h b, c⟩
theorem aux_lem_21235 {𝔩 : Lie (g + r)} {N N' : ℕ} (h : aux_sym_1601 𝔩 N) (hN : N ≤ N') : aux_sym_1601 𝔩 N' :=
  let ⟨γ, a, b⟩ := h
  ⟨γ, a, b.trans (Submodule.span_mono fun _ ⟨c, B, d, e⟩ => ⟨c, B, fun i j => (d i j).trans (by exact_mod_cast hN), e⟩)⟩
theorem aux_sym_2869 {G : ℕ} (γ δ : aux_sym_5458 G) : aux_sym_345 (γ * δ).1 = aux_sym_345 γ.1 * aux_sym_345 δ.1 := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem aux_eq_lem_16242 {G : ℕ} (γ : aux_sym_5458 G) : aux_sym_345 γ⁻¹.1 = (aux_sym_345 γ.1)⁻¹ := by
  refine (Matrix.inv_eq_left_inv ?_).symm
  rw [← aux_sym_2869, inv_mul_cancel]; exact Matrix.map_one _ Int.cast_zero Int.cast_one
theorem aux_lem_2776 {G : ℕ} (γ : aux_sym_5458 G) {𝔩 h_step_24355 : Lie G} (h : aux_sym_8668 (aux_sym_345 γ.1) 𝔩 h_step_24355) : aux_sym_8668 (aux_sym_345 γ⁻¹.1) h_step_24355 𝔩 := fun A => by
  have e : aux_sym_345 γ.1 * aux_sym_345 γ⁻¹.1 = 1 := by
    rw [← aux_sym_2869, mul_inv_cancel]; exact Matrix.map_one _ Int.cast_zero Int.cast_one
  rw [h, ← aux_eq_lem_16242, ← aux_eq_lem_16242, inv_inv]
  simp only [← Matrix.mul_assoc, e, Matrix.one_mul]
  rw [Matrix.mul_assoc, e, Matrix.mul_one]

theorem aux_lem_29377 (h5 : finrankComplexIInfDef) (h_step_256 : auxDef_2417) : auxDef_12682 := by
  intro g r 𝔮 𝔟 h_step_15204 𝔲 aux_sym_2540 a a' s hu ha hw ha'
  obtain ⟨⟨l1, aux_sym_1247, aux_sym_2187, aux_sym_3490⟩, ex⟩ := s
  have pb : ∀ A ∈ 𝔟, auxDef_2505 A := fun A h => ha.2.1 A (l1 h)
  have f := (h5 g r).2.2
  have nb : ∀ T, aux_sym_7570 𝔮 T → aux_sym_5787 𝔟 T := fun T h => ((f T h.1).2.2.2.1 𝔟 pb).2 (((f T h.1).2.1 𝔮 h.2.2).trans aux_sym_1247)
  have aux_sym_9307 : ∀ 𝔥 T, aux_sym_7570 𝔥 T → aux_sym_5787 𝔥 T := fun 𝔥 T h => ((f T h.1).2.2.1 𝔥 h).1
  have aux_sym_6480 : aux_sym_7570 𝔮 a' := ha'.up aux_sym_2187 ha.2.1
  obtain ⟨h_step_654, aux_sym_9191, aux_sym_9404⟩ := (h_step_256 g r 𝔟 a (nb a ha)).2.1 a' hw
  obtain ⟨a'', w'', h'', m''⟩ := ex a ha
  have n'' := (h_step_256 g r h_step_15204 a'' (aux_sym_9307 _ _ h'')).2.2.2.1 𝔟 (nb _ (h''.up aux_sym_2187 ha.2.1))
  have m' : aux_sym_5355 (h_step_15204 ⊓ 𝔟) a' = Module.finrank ℚ aux_sym_2540 := by
    rw [← m'']
    refine ((h_step_256 g r _ a'' n''.1).2.1 a' ?_).2.2
    rw [n''.2.1, ((h_step_256 g r 𝔟 a (nb a ha)).2.1 a'' w'').2.1]
    exact ⟨h''.aux_lem_26489.2 ha', hw⟩
  have aux_sym_4960 : ∀ S ∈ aux_sym_2540, S.IsSymm := fun S hS => by
    have := (pb _ ((aux_sym_3490.trans inf_le_right) (LieSubalgebra.subset_lieSpan ⟨S, hS, rfl⟩))).1
    simp only [aux_sym_2941, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add] at this
    ext i j
    have e := congrFun (congrFun this (.inr (finSumFinEquiv (.inr i)))) (.inr (finSumFinEquiv (.inr j)))
    simp at e
    simp only [transpose_apply]
    linarith
  obtain ⟨-, nu, mu, -⟩ := (f a' aux_sym_6480.1).2.2.2.2.2 aux_sym_2540 aux_sym_4960
  have aux_sym_2765 : ∀ T 𝔥, aux_sym_7570 𝔥 T → aux_decl_364 T ≤ 𝔥 := fun T 𝔥 h => (f T h.1).2.1 𝔥 h.2.2
  have u1 : aux_sym_2974 𝔲 a ≤ 𝔮 := sup_le (aux_sym_2765 _ _ ha) (hu.trans l1)
  have aux_sym_8753 : aux_sym_2974 aux_sym_2540 a' ≤ h_step_15204 := sup_le (aux_sym_2765 _ _ ha') (aux_sym_3490.trans inf_le_left)
  have A1 : aux_sym_7570 (aux_sym_2974 𝔲 a) a := (f a ha.1).1.up le_sup_left fun A h => ha.2.1 A (u1 h)
  have A2 : aux_sym_7570 (aux_sym_2974 aux_sym_2540 a') a' := (f a' aux_sym_6480.1).1.up le_sup_left fun A h => ha'.2.1 A (aux_sym_8753 h)
  have s1 := ((h_step_256 g r 𝔟 a (nb a ha)).2.2.2.1 _ (aux_sym_9307 _ _ A1)).2.2.2.2 (u1.trans aux_sym_1247)
  have s2 := ((h_step_256 g r 𝔟 a' h_step_654).2.2.2.1 _ (aux_sym_9307 _ _ A2)).2.2.2.2 (aux_sym_8753.trans (aux_sym_2187.trans aux_sym_1247))
  have aux_sym_10729 : aux_sym_7570 (𝔟 ⊔ aux_sym_2974 𝔲 a) a := A1.up le_sup_right s1.1.2.1
  have aux_sym_7296 : aux_sym_7570 (𝔟 ⊔ aux_sym_2974 aux_sym_2540 a') a' := A2.up le_sup_right s2.1.2.1
  have h_step_31841 : aux_sym_7570 (𝔟 ⊔ aux_sym_2974 𝔲 a) a' := aux_sym_10729.aux_lem_26489.1 (aux_subset_lem_45 le_sup_left _ hw)
  have aux_sym_1229 : aux_sym_7570 (𝔟 ⊔ aux_sym_2974 aux_sym_2540 a') a := aux_sym_7296.aux_lem_26489.1 (aux_subset_lem_45 le_sup_left _ (aux_sym_9191 ▸ aux_mem_lem_1481 𝔟 ha.1))
  have e : 𝔟 ⊔ aux_sym_2974 aux_sym_2540 a' = 𝔟 ⊔ aux_sym_2974 𝔲 a :=
    le_antisymm (sup_le le_sup_left (sup_le (aux_sym_2765 _ _ h_step_31841) ((aux_sym_3490.trans inf_le_right).trans le_sup_left)))
      (sup_le le_sup_left (sup_le (aux_sym_2765 _ _ aux_sym_1229) (hu.trans le_sup_left)))
  have e1 := ((h_step_256 g r _ a s1.1).2.1 a' (aux_sym_10729.aux_lem_26489.2 h_step_31841)).2.2
  have e2 : aux_sym_5355 (𝔟 ⊓ aux_sym_2974 aux_sym_2540 a') a' = Module.finrank ℚ aux_sym_2540 :=
    le_antisymm (m' ▸ aux_le_lem_2017 (le_inf (inf_le_right.trans aux_sym_8753) inf_le_left) _)
      (mu ▸ aux_le_lem_2017 (le_inf (aux_sym_3490.trans inf_le_right) le_sup_right) _)
  have t := (h_step_256 g r 𝔟 a' h_step_654).2.2.2.1 _ (aux_sym_9307 _ _ ha')
  have aux_sym_7098 := t.2.2.2.2 (aux_sym_2187.trans aux_sym_1247)
  have aux_sym_7858 : aux_sym_5355 𝔮 a' ≤ aux_sym_5355 (𝔟 ⊔ h_step_15204) a' := by
    refine le_trans (((h_step_256 g r 𝔮 a' (aux_sym_9307 _ _ aux_sym_6480)).2.2.2.1 _ aux_sym_7098.1).2.2.2.1.1 fun T hT => ?_) (aux_le_lem_2017 inf_le_right _)
    have hT' := aux_sym_6480.aux_lem_26489.1 hT
    obtain ⟨T', aux_sym_3055, aux_sym_2416, -⟩ := ex T hT'
    refine (ha'.up le_sup_right aux_sym_7098.1.2.1).aux_lem_26489.2 ⟨hT.1, aux_sym_7098.1.2.1, ?_⟩
    simpa using (aux_sym_13 (𝔟 ⊔ h_step_15204)).sub_mem (aux_lem_27600 le_sup_right aux_sym_2416.2.2) (aux_lem_27600 le_sup_left aux_sym_3055.2)
  have aux_sym_755 := aux_le_lem_2017 (sup_le l1 aux_sym_2187) a'
  have aux_sym_6595 := ((h_step_256 g r 𝔮 a (aux_sym_9307 _ _ ha)).2.1 a' (ha.aux_lem_26489.2 aux_sym_6480)).2.2
  have s1' := s1.2
  have s2' := s2.2
  have h_step_23127 := aux_sym_7098.2
  rw [e] at s2'
  rw [inf_comm] at m' aux_sym_3490
  refine ⟨by omega, by omega, ?_⟩
  rw [← aux_sym_9191, ← t.2.1]
  refine Set.Subset.antisymm (((h_step_256 g r _ a' t.1).2.2.2.1 _ nu).2.2.2.1.2 ?_) (aux_subset_lem_45 aux_sym_3490 _)
  rw [m', ← mu]; exact aux_le_lem_2017 (le_inf aux_sym_3490 le_rfl) _
end aux_sym_2832
