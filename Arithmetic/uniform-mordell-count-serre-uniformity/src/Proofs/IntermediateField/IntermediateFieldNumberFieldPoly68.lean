module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly97
public import Proofs.IntermediateField.IntermediateFieldDerivationPolyNeZero5

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255.IntermediateFieldNumberFieldNs33
open NumberField Module Polynomial IntermediateField aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_4157 AuxNs3019.aux_sym_2892

section h_step_11173
variable {F K : Type} [Field F] [Field K] [Algebra F K]

private def AuxNs3329 (F : Type) [Field F] [Algebra F K] (t y : K) (n d : ℕ) (f : K) : Prop :=
  ∃ (A : F[X][X]) (B : F[X]), B ≠ 0 ∧ auxDef_682 A n ∧ B.natDegree ≤ d ∧
    aeval t B * f = A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y

private theorem AuxNs3329.mono {t y f : K} {n d n' d' : ℕ} (h : AuxNs3329 F t y n d f) (hn : n ≤ n') (hd
    : d ≤ d') :
    AuxNs3329 F t y n' d' f := by
  obtain ⟨A, B, hB, hA, h_step_14542, he⟩ := h
  exact ⟨A, B, hB, ⟨hA.1.trans hn, fun i => (hA.2 i).trans hn⟩, h_step_14542.trans hd, he⟩

private theorem of_number_field_lem_32 [NumberField F] {t y f : K} {g : ℕ} {H : ℝ} (h : aux_sym_96 F t y g H f) :
    AuxNs3329 F t y g g f := by
  obtain ⟨A, B, hB, hA, h_step_14542, -, -, he⟩ := h
  exact ⟨A, B, hB, hA, h_step_14542, he⟩

private theorem aux_le_lem_3525 [NumberField F] (x : F) : 0 ≤ ht x := by
  unfold ht
  exact div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem aux_eq_zero_lem_2071 [NumberField F] : ht (0 : F) = 0 := by
  simp [ht, Height.logHeight₁_zero]

private theorem aux_lem_93 [NumberField F] {t y f : K} {g : ℕ} (h : AuxNs3329 F t y g g f) : ∃ H : ℝ,
    aux_sym_96 F t y g H f := by
  classical
  obtain ⟨A, B, hB, hA, h_step_14542, he⟩ := h
  set H : ℝ := (∑ i ∈ A.support, ∑ j ∈ (A.coeff i).support, ht ((A.coeff i).coeff j)) +
    ∑ j ∈ B.support, ht (B.coeff j)
  have h1 : 0 ≤ ∑ i ∈ A.support, ∑ j ∈ (A.coeff i).support, ht ((A.coeff i).coeff j) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => aux_le_lem_3525 _
  have h2 : 0 ≤ ∑ j ∈ B.support, ht (B.coeff j) := Finset.sum_nonneg fun j _ => aux_le_lem_3525 _
  refine ⟨H, A, B, hB, hA, h_step_14542, fun i j => ?_, fun j => ?_, he⟩
  · by_cases hij : (A.coeff i).coeff j = 0
    · rw [hij, aux_eq_zero_lem_2071]; linarith
    · have hi : i ∈ A.support := by
        rw [Polynomial.mem_support_iff]; intro h0; rw [h0] at hij; exact hij (coeff_zero j)
      have hj : j ∈ (A.coeff i).support := Polynomial.mem_support_iff.mpr hij
      have := (Finset.single_le_sum (fun j _ => aux_le_lem_3525 ((A.coeff i).coeff j)) hj).trans
        (Finset.single_le_sum (f := fun i => ∑ j ∈ (A.coeff i).support, ht ((A.coeff i).coeff j))
          (fun i _ => Finset.sum_nonneg fun j _ => aux_le_lem_3525 _) hi)
      linarith
  · by_cases hj : B.coeff j = 0
    · rw [hj, aux_eq_zero_lem_2071]; linarith
    · have := Finset.single_le_sum (fun j _ => aux_le_lem_3525 (B.coeff j))
          (Polynomial.mem_support_iff.mpr hj)
      linarith

private theorem aux_lem_2603 (t y : K) (n d : ℕ) : AuxNs3329 F t y n d 0 :=
  ⟨0, 1, one_ne_zero, ⟨by simp, fun i => by simp⟩, by simp, by simp⟩

private theorem AuxNs3329.add {t y a b : K} {n n₁ n₂ d₁ d₂ : ℕ} (ha : AuxNs3329 F t y n₁ d₁ a)
    (hb : AuxNs3329 F t y n₂ d₂ b) (h₁ : n₁ + d₂ ≤ n) (h₂ : n₂ + d₁ ≤ n) :
    AuxNs3329 F t y n (d₁ + d₂) (a + b) := by
  obtain ⟨A₁, B₁, hB₁, hA₁, hd₁, he₁⟩ := ha
  obtain ⟨A₂, B₂, hB₂, hA₂, hd₂, he₂⟩ := hb
  refine ⟨C B₂ * A₁ + C B₁ * A₂, B₁ * B₂, mul_ne_zero hB₁ hB₂, ⟨?_, fun i => ?_⟩, ?_, ?_⟩
  · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact (natDegree_C_mul_le _ _).trans (hA₁.1.trans (by omega))
    · exact (natDegree_C_mul_le _ _).trans (hA₂.1.trans (by omega))
  · rw [coeff_add, coeff_C_mul, coeff_C_mul]
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact natDegree_mul_le.trans (by have := hA₁.2 i; omega)
    · exact natDegree_mul_le.trans (by have := hA₂.2 i; omega)
  · exact natDegree_mul_le.trans (by omega)
  · simp only [eval₂_add, eval₂_mul, eval₂_C, map_mul, AlgHom.toRingHom_eq_coe,
        AlgHom.coe_toRingHom] at he₁ he₂ ⊢
    linear_combination (aeval t B₂) * he₁ + (aeval t B₁) * he₂

private theorem AuxNs3329.alg_hom_lem_30 {t y f : K} {n d : ℕ} (h : AuxNs3329 F t y n d f) (c : F) (j : ℕ)
    :
    AuxNs3329 F t y (n + j) d (algebraMap F K c * t ^ j * f) := by
  obtain ⟨A, B, hB, hA, h_step_14542, he⟩ := h
  refine ⟨C (C c * X ^ j) * A, B, hB, ⟨?_, fun i => ?_⟩, h_step_14542, ?_⟩
  · exact (natDegree_C_mul_le _ _).trans (hA.1.trans (by omega))
  · rw [coeff_C_mul]
    exact natDegree_mul_le.trans (by have := hA.2 i; have := natDegree_C_mul_X_pow_le c j; omega)
  · simp only [eval₂_mul, eval₂_C, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] at he ⊢
    simp only [map_mul, map_pow, aeval_C, aeval_X]
    linear_combination (algebraMap F K c * t ^ j) * he

private theorem card_sum_mem_of_finset_lem_7 {ι : Type} (s : Finset ι) (t y : K) (f : ι → K) {n₀ d₀ : ℕ}
    (h : ∀ i ∈ s, AuxNs3329 F t y n₀ d₀ (f i)) :
    AuxNs3329 F t y (n₀ + s.card * d₀) (s.card * d₀) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aux_lem_2603 (F := F) t y n₀ 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have := AuxNs3329.add h1 h2 (n := n₀ + (s.card + 1) * d₀) (by nlinarith) (by nlinarith)
    convert this using 1
    ring

private theorem i_union_sum_le_of_finset_lem_7 {ι α : Type} (s : Finset ι) (A : ι → Set α) :
    (⋃ i ∈ s, A i).encard ≤ ∑ i ∈ s, (A i).encard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (Set.encard_union_le _ _).trans (add_le_add le_rfl ih)

private theorem eq_of_number_field_lem_50 [NumberField F] (h_step_22745 : AuxNs1781) (O : aux_decl_252 F K) {a b : K} (ha :
    a ∈ O.1) (hb : b ∈ O.1) :
    aux_sym_42 O (a + b) = aux_sym_42 O a + aux_sym_42 O b := by
  obtain ⟨φ, hφ, -, -⟩ := (h_step_22745 F K).1 O
  rw [← hφ ⟨a + b, add_mem ha hb⟩, ← hφ ⟨a, ha⟩, ← hφ ⟨b, hb⟩, ← map_add]
  rfl

private theorem aux_eq_lem_7298 [NumberField F] (h_step_22745 : AuxNs1781) (O : aux_decl_252 F K) {a b : K} (ha :
    a ∈ O.1) (hb : b ∈ O.1) :
    aux_sym_42 O (a * b) = aux_sym_42 O a * aux_sym_42 O b := by
  obtain ⟨φ, hφ, -, -⟩ := (h_step_22745 F K).1 O
  rw [← hφ ⟨a * b, mul_mem ha hb⟩, ← hφ ⟨a, ha⟩, ← hφ ⟨b, hb⟩, ← map_mul]
  rfl

private theorem alg_hom_sum_eq_of_number_field_lem_4 [NumberField F] (h_step_22745 : AuxNs1781) (O : aux_decl_252 F K) {ι : Type} (s :
    Finset ι) (c : ι → F)
    (f : ι → K) (hf : ∀ i ∈ s, f i ∈ O.1) :
    aux_sym_42 O (∑ i ∈ s, algebraMap F K (c i) * f i) = ∑ i ∈ s, c i * aux_sym_42 O (f i) := by
  classical
  have hc : ∀ c : F, algebraMap F K c ∈ O.1 := O.2.1
  induction s using Finset.induction_on with
  | empty =>
    simpa using (h_step_22745 F K).1 O |>.elim fun φ h => h.2.1 0
  | insert a s ha ih =>
    have hs : ∀ i ∈ s, f i ∈ O.1 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, eq_of_number_field_lem_50 h_step_22745 O
      (mul_mem (hc _) (hf a (Finset.mem_insert_self a s)))
      (Subring.sum_mem _ fun i hi => mul_mem (hc _) (hs i hi)), ih hs,
      aux_eq_lem_7298 h_step_22745 O (hc _) (hf a (Finset.mem_insert_self a s))]
    obtain ⟨φ, -, aux_sym_6589, -⟩ := (h_step_22745 F K).1 O
    rw [aux_sym_6589]

private theorem alg_hom_sum_eq_zero_of_number_field_lem [NumberField F] (h_step_49295 : kaehlerSubmoduleLinIndepDef_2) {G : ℕ → ℕ} (h_step_10557 : auxDef_8623 G)
    {𝓑 : AuxNs143 F K} {P₁ : F[X][X]} {y : K} {g₂ : ℕ} {H₁ : ℝ} (hS : AuxNs302 𝓑 P₁ y g₂ H₁)
    (c : 𝓑.AuxNs73 → F) (hc : c ≠ 0) :
    {O : aux_decl_252 F K | aux_sym_42 O (∑ b, algebraMap F K (c b) * 𝓑.s b) = 0}.encard ≤ G ((g₂ + 2) ^ 2) :=
        by
  classical
  set f := ∑ b, algebraMap F K (c b) * 𝓑.s b
  have aux_sym_706 : f ≠ 0 := by
    intro h0
    apply hc
    have hli := (h_step_49295 F K 𝓑).1
    rw [Fintype.linearIndependent_iff] at hli
    funext b
    refine hli c ?_ b
    simpa [f, Algebra.smul_def] using h0
  have h_step_12338 : ∀ b ∈ (Finset.univ : Finset 𝓑.AuxNs73),
      AuxNs3329 F 𝓑.t y (2 * g₂) g₂ (algebraMap F K (c b) * 𝓑.s b) := by
    intro b _
    have h := (of_number_field_lem_32 (hS.basis b.1).2).alg_hom_lem_30 (c b) (b.2 : ℕ)
    have hj : (b.2 : ℕ) ≤ g₂ := by have := b.2.2; have := hS.aux_sym_1636 b.1; omega
    have h' := h.mono (n' := 2 * g₂) (d' := g₂) (by omega) le_rfl
    simpa [AuxNs143.s, mul_assoc] using h'
  have hsum := card_sum_mem_of_finset_lem_7 Finset.univ 𝓑.t y _ h_step_12338
  have hcard : (Finset.univ : Finset 𝓑.AuxNs73).card ≤ g₂ := hS.card_le
  have hR := hsum.mono (n' := (g₂ + 2) ^ 2) (d' := (g₂ + 2) ^ 2) (by nlinarith) (by nlinarith)
  obtain ⟨aux_sym_9083, h_step_13707⟩ := aux_lem_93 hR
  set H' := max H₁ aux_sym_9083
  have h_step_50592 : aux_sym_96 F 𝓑.t y ((g₂ + 2) ^ 2) H' f := by
    obtain ⟨A, B, hB, hA, h_step_14542, h_step_17840, h_step_4549, he⟩ := h_step_13707
    exact ⟨A, B, hB, hA, h_step_14542, fun i j => (h_step_17840 i j).trans (le_max_right _ _),
      fun j => (h_step_4549 j).trans (le_max_right _ _), he⟩
  have aux_sym_8921 : auxDef_682 P₁ ((g₂ + 2) ^ 2) :=
    ⟨hS.degree.1.trans (by nlinarith), fun i => (hS.degree.2 i).trans (by nlinarith)⟩
  have hL := ((h_step_10557 F K P₁ 𝓑.t y 𝓑.D ((g₂ + 2) ^ 2) H' hS.model 𝓑.fld_969 aux_sym_8921
    (hS.height_le.trans (le_max_left _ _))).2 f f h_step_50592 h_step_50592).2.1 aux_sym_706
  exact (Set.encard_le_encard fun O hO => Or.inl hO).trans hL

end h_step_11173

section Points
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]


private theorem aux_eq_zero_lem_98 : ht (1 : F) = 0 := by
  simp [ht, Height.logHeight₁_one]

private theorem aux_le_lem_986 (P : F[X][X]) : 0 ≤ aux_decl_136 P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => aux_le_lem_3525 _

private theorem aux_eq_zero_lem_731 (h_step_22745 : AuxNs1781) (O : aux_decl_252 F K) : aux_sym_42 O 0 = 0 := by
  obtain ⟨φ, hφ, -, -⟩ := (h_step_22745 F K).1 O
  have := hφ 0
  simpa using this.symm

omit [NumberField F] in
private theorem aux_mem_lem_1080 {O : aux_decl_252 F K} {f : K} (h : aux_sym_42 O f ≠ 0) : f ∈ O.1 := by
  by_contra hf
  exact h (by simp [aux_sym_42, hf])

private theorem i_union_le_lem_2 {ι α : Type} (s : Finset ι) (A : ι → Set α) (c : ℕ∞)
    (h : ∀ i ∈ s, (A i).encard ≤ c) : (⋃ i ∈ s, A i).encard ≤ s.card * c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem ha]
    refine (Set.encard_union_le _ _).trans ?_
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    refine (add_le_add h1 h2).trans (le_of_eq ?_)
    push_cast
    ring

private theorem aux_le_lem_4982 {α : Type} {s t : Set α} {a b : ℕ∞} (hs : s.encard ≤ a)
    (ht : t.encard ≤ b) : (s ∪ t).encard ≤ a + b :=
  (Set.encard_union_le s t).trans (add_le_add hs ht)

omit [NumberField F] [Field K] [Algebra F K] in
private theorem poly_det_le_of_matrix_lem_10 {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n F[X]) {b :
    ℕ}
    (h : ∀ i j, (A i j).natDegree ≤ b) : A.det.natDegree ≤ Fintype.card n * b := by
  rw [Matrix.det_apply']
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  refine natDegree_mul_le.trans ?_
  rw [natDegree_intCast, zero_add]
  refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
  calc ∑ i, (A (σ i) i).natDegree ≤ ∑ _i : n, b := Finset.sum_le_sum fun i _ => h _ _
    _ = Fintype.card n * b := by simp

omit [NumberField F] in
private theorem trace_aeval_lem_2 (𝓑 : AuxNs143 F K) (l l' : Fin (𝓑.m + 1)) :
    Algebra.trace F⟮𝓑.t⟯ K (𝓑.ω l * 𝓑.ω l') =
      ((𝓑.m + 1 : ℕ) : F⟮𝓑.t⟯) * aeval (AdjoinSimple.gen F 𝓑.t) (𝓑.table l l' 0) := by
  have hgen : ∀ p : F[X], algebraMap F⟮𝓑.t⟯ K (aeval (AdjoinSimple.gen F 𝓑.t) p) = aeval 𝓑.t p :=
    fun p => by rw [← aeval_algebraMap_apply, AdjoinSimple.algebraMap_gen]
  rw [𝓑.mul_eq, map_sum, Finset.sum_eq_single 0]
  · rw [𝓑.fld_2087, mul_one, ← hgen, Algebra.trace_algebraMap, finrank_eq_card_basis 𝓑.ω,
        Fintype.card_fin,
      nsmul_eq_mul]
  · intro a _ ha
    rw [← hgen, ← Algebra.smul_def, LinearMap.map_smul, 𝓑.aux_sym_4869 a ha, smul_zero]
  · simp

private theorem matrix_det_ne_zero_lem_34 (𝓑 : AuxNs143 F K) :
    (Matrix.of fun l l' => 𝓑.table l l' 0).det ≠ 0 := by
  intro h
  have : FiniteDimensional F⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
  have : Algebra.IsSeparable F⟮𝓑.t⟯ K := Algebra.IsAlgebraic.isSeparable_of_perfectField
  apply Algebra.discr_not_zero_of_basis F⟮𝓑.t⟯ 𝓑.ω
  set ψ := (aeval (AdjoinSimple.gen F 𝓑.t) : F[X] →ₐ[F] F⟮𝓑.t⟯).toRingHom
  have hM : Algebra.traceMatrix F⟮𝓑.t⟯ 𝓑.ω =
      ((𝓑.m + 1 : ℕ) : F⟮𝓑.t⟯) • (Matrix.of fun l l' => 𝓑.table l l' 0).map ψ := by
    ext l l'
    rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply, trace_aeval_lem_2]
    simp [ψ, Matrix.smul_apply]
  rw [Algebra.discr_def, hM, Matrix.det_smul, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h,
      map_zero,
    mul_zero]

def AuxNs5212 (𝓑 : AuxNs143 F K) (y t₀ y₀ : K) (A H₁ : ℝ) (O : aux_decl_252 F K) : Prop :=
  (∀ f ∈ O.1, 𝓑.D f ∈ O.1) ∧
  (Matrix.of fun l l' => 𝓑.table l l' 0).det.eval (aux_sym_42 O 𝓑.t) ≠ 0 ∧
  (∀ e ≤ Fintype.card 𝓑.AuxNs73, aux_sym_42 O 𝓑.t ≠ (e : ℕ)) ∧
  (∀ f, f = 𝓑.t ∨ f = y ∨ f ∈ Set.range 𝓑.ω ∨ f ∈ Set.range 𝓑.dual → f ∈ O.1) ∧
  ht (aux_sym_42 O y) ≤ A * (1 + H₁ + ht (aux_sym_42 O 𝓑.t)) ∧
  (∀ l, ht (aux_sym_42 O (𝓑.ω l)) ≤ A * (1 + H₁ + ht (aux_sym_42 O 𝓑.t) + ht (aux_sym_42 O y)) ∧
    ht (aux_sym_42 O (𝓑.dual l)) ≤ A * (1 + H₁ + ht (aux_sym_42 O 𝓑.t) + ht (aux_sym_42 O y))) ∧
  ht (aux_sym_42 O 𝓑.t) ≤ A * (1 + H₁ + ht (aux_sym_42 O t₀)) ∧
  ht (aux_sym_42 O t₀) ≤ A * (1 + H₁ + ht (aux_sym_42 O 𝓑.t) + ht (aux_sym_42 O y)) ∧
  ht (aux_sym_42 O y₀) ≤ A * (1 + H₁ + ht (aux_sym_42 O 𝓑.t) + ht (aux_sym_42 O y))

theorem le_of_poly_lem_7 (h_step_22745 : AuxNs1781) {G : ℕ → ℕ} (h_step_10557 : auxDef_8623 G)
    (hC : AuxNs699 F K) {𝓑 : AuxNs143 F K} {P₁ : F[X][X]} {y t₀ y₀ : K} {g₂ : ℕ} {H₁ : ℝ}
    (hS : AuxNs302 𝓑 P₁ y g₂ H₁) (ht₀ : aux_sym_96 F 𝓑.t y g₂ H₁ t₀) (hy₀ : aux_sym_96 F 𝓑.t y g₂ H₁ y₀)
    (aux_sym_6778 : Transcendental F t₀) (hG : 1 ≤ G g₂) :
    ∃ aux_sym_9380 : Set (aux_decl_252 F K), aux_sym_9380.encard ≤ ((8 * g₂ ^ 3 + 8) * G g₂ : ℕ) ∧
      ∀ O ∉ aux_sym_9380, AuxNs5212 𝓑 y t₀ y₀ (G g₂) H₁ O := by
  classical
  have hfd : FiniteDimensional F⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
  have hrank : finrank F⟮𝓑.t⟯ K = 𝓑.m + 1 := by
    rw [finrank_eq_card_basis 𝓑.ω, Fintype.card_fin]
  have hm : 𝓑.m + 1 ≤ g₂ := by
    rw [← hrank, ← hS.model.natDegree_eq]; exact hS.degree.1
  have hH₁ : 0 ≤ H₁ := (aux_le_lem_986 P₁).trans hS.height_le
  have aux_sym_3145 : ∀ x : F, x = 0 ∨ x = 1 → ht x ≤ H₁ := by
    rintro x (rfl | rfl)
    · rw [aux_eq_zero_lem_2071]; exact hH₁
    · rw [aux_eq_zero_lem_98]; exact hH₁
  have h_step_17170 : aux_sym_96 F 𝓑.t y g₂ H₁ 𝓑.t := by
    refine ⟨C X, 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp, fun i j => aux_sym_3145 _ ?_, fun j => aux_sym_3145
        _ ?_, by simp⟩
    · rw [coeff_C]; split_ifs <;> simp; omega
    · rw [coeff_C]; split_ifs
      · rw [coeff_X]; split_ifs <;> simp
      · simp
    · rw [coeff_one]; split_ifs <;> simp
  have h_step_9160 : aux_sym_96 F 𝓑.t y g₂ H₁ y := by
    refine ⟨X, 1, one_ne_zero, ⟨by simp; omega, fun i => ?_⟩, by simp, fun i j => aux_sym_3145 _ ?_, fun j
        => aux_sym_3145 _ ?_, by simp⟩
    · rw [coeff_X]; split_ifs <;> simp
    · rw [coeff_X]; split_ifs
      · rw [coeff_one]; split_ifs <;> simp
      · simp
    · rw [coeff_one]; split_ifs <;> simp
  obtain ⟨h_step_30082, h_step_53332⟩ := h_step_10557 F K P₁ 𝓑.t y 𝓑.D g₂ H₁ hS.model 𝓑.fld_969 hS.degree hS.height_le
  have aux_sym_6691 : ∀ a, aux_sym_96 F 𝓑.t y g₂ H₁ a → a ≠ 0 → ∃ S : Set (aux_decl_252 F K), S.encard ≤ G g₂ ∧ ∀ O ∉ S,
      aux_sym_42 O a ≠ 0 ∧ ht (aux_sym_42 O a) ≤ G g₂ * (1 + H₁ + ht (aux_sym_42 O 𝓑.t) + ht (aux_sym_42 O y)) := by
    intro a ha ha0
    refine ⟨_, (h_step_53332 a a ha ha).2.1 ha0, fun O hO => ?_⟩
    simpa only [Set.mem_ofPred_eq, not_or, not_lt] using hO
  have aux_sym_5404 : ∀ a b, aux_sym_96 F 𝓑.t y g₂ H₁ a → aux_sym_96 F 𝓑.t y g₂ H₁ b → 𝓑.D a ≠ 0 → ∃ S : Set (aux_decl_252 F K),
      S.encard ≤ G g₂ ∧ ∀ O ∉ S, ht (aux_sym_42 O b) ≤ G g₂ * (1 + H₁ + ht (aux_sym_42 O a)) := by
    intro a b ha hb h_step_47264
    refine ⟨_, (h_step_53332 a b ha hb).2.2 h_step_47264, fun O hO => ?_⟩
    simpa only [Set.mem_ofPred_eq, not_lt] using hO
  have h_step_23817 : ∀ c : F, {O : aux_decl_252 F K | aux_sym_42 O 𝓑.t = c}.encard ≤ ((2 * g₂ : ℕ) : ℕ∞) := fun c =>
    ((h_step_22745 F K).2 𝓑.t 𝓑.transcendental hfd c).trans (by rw [hrank]; exact_mod_cast (by omega))
  have h_step_49624 : 𝓑.D t₀ ≠ 0 := by
    intro h
    obtain ⟨c, hc⟩ := AuxNs3357.alg_hom_mem_lem_16 hC 𝓑 h
    exact aux_sym_6778 (hc ▸ isAlgebraic_algebraMap c)
  have h_step_21500 : t₀ ≠ 0 := by
    rintro rfl; exact aux_sym_6778 isAlgebraic_zero
  obtain ⟨h_step_31477, h_step_27521, h_step_45782⟩ := aux_sym_5404 _ _ h_step_17170 h_step_9160 (by rw [𝓑.fld_969]; exact one_ne_zero)
  obtain ⟨h_step_16271, h_step_49818, h_step_9215⟩ := aux_sym_5404 _ _ ht₀ h_step_17170 h_step_49624
  obtain ⟨h_step_9329, h_step_36066, h_step_49524⟩ := aux_sym_6691 _ ht₀ h_step_21500
  obtain ⟨h_step_36127, h_step_13389, h_step_45156⟩ : ∃ S : Set (aux_decl_252 F K), S.encard ≤ G g₂ ∧ ∀ O ∉ S,
      ht (aux_sym_42 O y₀) ≤ G g₂ * (1 + H₁ + ht (aux_sym_42 O 𝓑.t) + ht (aux_sym_42 O y)) := by
    by_cases hy0 : y₀ = 0
    · refine ⟨∅, by simp, fun O _ => ?_⟩
      rw [hy0, aux_eq_zero_lem_731 h_step_22745, aux_eq_zero_lem_2071]
      exact mul_nonneg (Nat.cast_nonneg _)
        (by linarith [aux_le_lem_3525 (aux_sym_42 O 𝓑.t), aux_le_lem_3525 (aux_sym_42 O y)])
    · obtain ⟨S, h1, h2⟩ := aux_sym_6691 y₀ hy₀ hy0
      exact ⟨S, h1, fun O hO => (h2 O hO).2⟩
  have hω : ∀ l, ∃ S : Set (aux_decl_252 F K), S.encard ≤ G g₂ ∧ ∀ O ∉ S, aux_sym_42 O (𝓑.ω l) ≠ 0 ∧
      ht (aux_sym_42 O (𝓑.ω l)) ≤ G g₂ * (1 + H₁ + ht (aux_sym_42 O 𝓑.t) + ht (aux_sym_42 O y)) :=
    fun l => aux_sym_6691 _ (hS.basis l).1 (𝓑.ω.ne_zero l)
  have hd : ∀ l, ∃ S : Set (aux_decl_252 F K), S.encard ≤ G g₂ ∧ ∀ O ∉ S, aux_sym_42 O (𝓑.dual l) ≠ 0 ∧
      ht (aux_sym_42 O (𝓑.dual l)) ≤ G g₂ * (1 + H₁ + ht (aux_sym_42 O 𝓑.t) + ht (aux_sym_42 O y)) := by
    intro l
    refine aux_sym_6691 _ (hS.basis l).2 fun h => ?_
    have := 𝓑.aux_sym_1202 l l
    simp [h] at this
  choose h_step_50594 h_step_40545 h_step_13630 using hω
  choose aux_sym_2788 hSd h_step_9084 using hd
  set p := (Matrix.of fun l l' => 𝓑.table l l' 0).det with h_step_493
  have hp : p ≠ 0 := matrix_det_ne_zero_lem_34 𝓑
  have hpdeg : p.natDegree ≤ (𝓑.m + 1) * (2 * g₂) := by
    refine (poly_det_le_of_matrix_lem_10 _ fun l l' => ?_).trans (by rw [Fintype.card_fin])
    simp only [Matrix.of_apply]
    by_cases h : 𝓑.table l l' 0 = 0
    · simp [h]
    · have := 𝓑.poly_fld_10 l l' 0 h
      have := hS.aux_sym_1636 l
      have := hS.aux_sym_1636 l'
      omega
  set h_step_12604 := ⋃ c ∈ p.roots.toFinset, {O : aux_decl_252 F K | aux_sym_42 O 𝓑.t = c}
  set h_step_8474 := ⋃ e ∈ Finset.range (Fintype.card 𝓑.AuxNs73 + 1), {O : aux_decl_252 F K | aux_sym_42 O 𝓑.t = ((e :
      ℕ) : F)}
  set S0 := {O : aux_decl_252 F K | ¬ (𝓑.t ∈ O.1 ∧ y ∈ O.1 ∧ ∀ f ∈ O.1, 𝓑.D f ∈ O.1)}
  refine ⟨S0 ∪ h_step_31477 ∪ (⋃ l ∈ Finset.univ, h_step_50594 l) ∪ (⋃ l ∈ Finset.univ, aux_sym_2788 l) ∪ h_step_16271 ∪ h_step_9329 ∪ h_step_36127 ∪ h_step_12604
      ∪ h_step_8474,
    ?_, fun O hO => ?_⟩
  · have h_step_19653 : Fintype.card 𝓑.AuxNs73 ≤ g₂ := hS.card_le
    have hroots : p.roots.toFinset.card ≤ (𝓑.m + 1) * (2 * g₂) :=
      (Multiset.toFinset_card_le _).trans ((card_roots' p).trans hpdeg)
    have e1 := i_union_le_lem_2 Finset.univ h_step_50594 _ fun l _ => h_step_40545 l
    have e2 := i_union_le_lem_2 Finset.univ aux_sym_2788 _ fun l _ => hSd l
    have aux_sym_7858 := i_union_le_lem_2 p.roots.toFinset (fun c => {O : aux_decl_252 F K | aux_sym_42 O 𝓑.t = c})
        _
      fun c _ => h_step_23817 c
    have aux_sym_755 := i_union_le_lem_2 (Finset.range (Fintype.card 𝓑.AuxNs73 + 1))
      (fun e => {O : aux_decl_252 F K | aux_sym_42 O 𝓑.t = ((e : ℕ) : F)}) _ fun e _ => h_step_23817 _
    simp only [Finset.card_univ, Fintype.card_fin, Finset.card_range] at e1 e2 aux_sym_755
    have aux_sym_3246 := aux_le_lem_4982 (aux_le_lem_4982 (aux_le_lem_4982 (aux_le_lem_4982
      (aux_le_lem_4982 (aux_le_lem_4982 (aux_le_lem_4982 (aux_le_lem_4982 h_step_30082
          h_step_27521) e1) e2)
        h_step_49818) h_step_36066) h_step_13389) aux_sym_7858) aux_sym_755
    refine aux_sym_3246.trans ?_
    have aux_sym_1276 : G g₂ + G g₂ + (𝓑.m + 1) * G g₂ + (𝓑.m + 1) * G g₂ + G g₂ + G g₂ + G g₂ +
        p.roots.toFinset.card * (2 * g₂) + (Fintype.card 𝓑.AuxNs73 + 1) * (2 * g₂) ≤ (8 * g₂ ^ 3 + 8)
            * G g₂ := by
      have h1 : p.roots.toFinset.card * (2 * g₂) ≤ (𝓑.m + 1) * (2 * g₂) * (2 * g₂) :=
        Nat.mul_le_mul_right _ hroots
      have h2 : (𝓑.m + 1) * (2 * g₂) * (2 * g₂) ≤ 4 * g₂ ^ 3 := by
        have := Nat.mul_le_mul_right (4 * g₂ * g₂) hm
        nlinarith
      have h3 : (Fintype.card 𝓑.AuxNs73 + 1) * (2 * g₂) ≤ (g₂ + 1) * (2 * g₂) := Nat.mul_le_mul_right
          _ (by omega)
      have h4 : (𝓑.m + 1) * G g₂ ≤ g₂ * G g₂ := Nat.mul_le_mul_right _ hm
      have hg1 : 1 ≤ g₂ := by omega
      have h5 : g₂ ≤ g₂ ^ 3 := by nlinarith
      have h_step_19117 : 4 * g₂ ^ 3 + (g₂ + 1) * (2 * g₂) ≤ 6 * g₂ ^ 3 + 3 := by
        rcases Nat.lt_or_ge g₂ 2 with h | h
        · interval_cases g₂; norm_num
        · have h' : g₂ + 1 ≤ g₂ * g₂ := by nlinarith
          have h'' : (g₂ + 1) * g₂ ≤ g₂ * g₂ * g₂ := Nat.mul_le_mul_right _ h'
          nlinarith
      have aux_sym_10106 : 4 * g₂ ^ 3 + (g₂ + 1) * (2 * g₂) ≤ (6 * g₂ ^ 3 + 3) * G g₂ :=
        h_step_19117.trans (Nat.le_mul_of_pos_right _ hG)
      have h7 : g₂ * G g₂ ≤ g₂ ^ 3 * G g₂ := Nat.mul_le_mul_right _ h5
      nlinarith
    calc _ = (((G g₂ + G g₂ + (𝓑.m + 1) * G g₂ + (𝓑.m + 1) * G g₂ + G g₂ + G g₂ + G g₂ +
        p.roots.toFinset.card * (2 * g₂) + (Fintype.card 𝓑.AuxNs73 + 1) * (2 * g₂) : ℕ)) : ℕ∞) := by
            push_cast; ring
      _ ≤ _ := by exact_mod_cast aux_sym_1276
  · simp only [Set.mem_union, not_or] at hO
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨h0, hy⟩, h_step_22505⟩, hd'⟩, hτ⟩, aux_sym_9449⟩, hy0⟩, aux_sym_6395⟩, hint⟩ := hO
    have h_step_12298 : ∀ l, O ∉ h_step_50594 l := fun l h => h_step_22505 (Set.mem_iUnion₂.mpr ⟨l, Finset.mem_univ l, h⟩)
    have h_step_47154 : ∀ l, O ∉ aux_sym_2788 l := fun l h => hd' (Set.mem_iUnion₂.mpr ⟨l, Finset.mem_univ l, h⟩)
    have h_step_51736 : 𝓑.t ∈ O.1 ∧ y ∈ O.1 ∧ ∀ f ∈ O.1, 𝓑.D f ∈ O.1 := by
      by_contra h; exact h0 h
    refine ⟨h_step_51736.2.2, fun h => aux_sym_6395 (Set.mem_iUnion₂.mpr ⟨aux_sym_42 O 𝓑.t, ?_, rfl⟩), fun e he h => hint
      (Set.mem_iUnion₂.mpr ⟨e, Finset.mem_range.mpr (by omega), h⟩), ?_, h_step_45782 O hy, fun l =>
      ⟨(h_step_13630 l O (h_step_12298 l)).2, (h_step_9084 l O (h_step_47154 l)).2⟩, h_step_9215 O hτ, (h_step_49524 O aux_sym_9449).2, h_step_45156 O hy0⟩
    · exact Multiset.mem_toFinset.mpr ((mem_roots hp).mpr h)
    · rintro f (rfl | rfl | ⟨l, rfl⟩ | ⟨l, rfl⟩)
      · exact h_step_51736.1
      · exact h_step_51736.2.1
      · exact aux_mem_lem_1080 (h_step_13630 l O (h_step_12298 l)).1
      · exact aux_mem_lem_1080 (h_step_9084 l O (h_step_47154 l)).1

theorem mem_of_poly_card_lem (h_step_22745 : AuxNs1781) (h_step_49295 : kaehlerSubmoduleLinIndepDef_2) {G : ℕ → ℕ} (h_step_10557 : auxDef_8623 G)
    {𝓑 : AuxNs143 F K} {P₁ : F[X][X]} {y : K} {g₂ : ℕ} {H₁ : ℝ} (hS : AuxNs302 𝓑 P₁ y g₂ H₁)
    (T : Set (aux_decl_252 F K))
    (hmem : ∀ O ∈ T, ∀ f, f = 𝓑.t ∨ f = y ∨ f ∈ Set.range 𝓑.ω ∨ f ∈ Set.range 𝓑.dual → f ∈ O.1)
    (h_step_37850 : ∀ O ∈ T, ∀ e ≤ Fintype.card 𝓑.AuxNs73, aux_sym_42 O 𝓑.t ≠ (e : ℕ))
    (hcard : ((2 * g₂ * G ((g₂ + 2) ^ 2) : ℕ) : ℕ∞) < T.encard) :
    ∃ q : 𝓑.AuxNs73 → aux_decl_252 F K, (∀ j, q j ∈ T) ∧ AuxNs2745 𝓑 q := by
  classical
  have h_step_23817 : ∀ c : F, {O : aux_decl_252 F K | aux_sym_42 O 𝓑.t = c}.encard ≤ ((2 * g₂ : ℕ) : ℕ∞) := by
    intro c
    have hfin : FiniteDimensional F⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
    have hr : finrank F⟮𝓑.t⟯ K ≤ g₂ := by rw [← hS.model.natDegree_eq]; exact hS.degree.1
    exact ((h_step_22745 F K).2 𝓑.t 𝓑.transcendental hfin c).trans (Nat.cast_le.mpr (by omega))
  set h_step_55101 : aux_decl_252 F K → F := fun O => aux_sym_42 O 𝓑.t with h_step_28715
  have hW : ((G ((g₂ + 2) ^ 2) : ℕ) : ℕ∞) < (h_step_55101 '' T).encard := by
    by_contra hle
    replace hle := not_lt.mp hle
    have h_step_47003 : (h_step_55101 '' T).Finite := Set.finite_of_encard_le_coe hle
    have hsub : T ⊆ ⋃ c ∈ h_step_47003.toFinset, {O : aux_decl_252 F K | aux_sym_42 O 𝓑.t = c} := by
      intro O hO
      simp only [Set.mem_iUnion, Set.Finite.mem_toFinset]
      exact ⟨h_step_55101 O, ⟨O, hO, rfl⟩, rfl⟩
    have h1 := (Set.encard_le_encard hsub).trans (i_union_sum_le_of_finset_lem_7 _ _)
    have h2 : ∑ c ∈ h_step_47003.toFinset, {O : aux_decl_252 F K | aux_sym_42 O 𝓑.t = c}.encard ≤
        h_step_47003.toFinset.card • ((2 * g₂ : ℕ) : ℕ∞) := Finset.sum_le_card_nsmul _ _ _ fun c _ => h_step_23817
            c
    have h3 : (h_step_47003.toFinset.card : ℕ∞) ≤ (G ((g₂ + 2) ^ 2) : ℕ) := by
      rw [← h_step_47003.encard_eq_coe_toFinset_card]; exact hle
    have h4 : h_step_47003.toFinset.card * (2 * g₂) ≤ 2 * g₂ * G ((g₂ + 2) ^ 2) := by
      rw [mul_comm]; exact Nat.mul_le_mul_left _ (by exact_mod_cast h3)
    have h5 : T.encard ≤ ((2 * g₂ * G ((g₂ + 2) ^ 2) : ℕ) : ℕ∞) := by
      refine (h1.trans h2).trans ?_
      rw [nsmul_eq_mul]
      exact_mod_cast h4
    exact absurd (hcard.trans_le h5) (lt_irrefl _)
  obtain ⟨W', h_step_30984, h_step_3667⟩ := Set.exists_subset_encard_eq
    (k := ((G ((g₂ + 2) ^ 2) + 1 : ℕ) : ℕ∞)) (by push_cast; exact Order.add_one_le_of_lt hW)
  have h_step_54077 : W'.Finite := Set.finite_of_encard_eq_coe h_step_3667
  have : Nonempty (aux_decl_252 F K) := by
    obtain ⟨O, -⟩ := Set.nonempty_of_encard_ne_zero (pos_of_gt hcard).ne'
    exact ⟨O⟩
  set σ : F → aux_decl_252 F K := Function.invFunOn h_step_55101 T
  have hσ : ∀ c ∈ W', σ c ∈ T ∧ aux_sym_42 (σ c) 𝓑.t = c := by
    intro c hc
    obtain ⟨O, hO, h_step_54569⟩ := h_step_30984 hc
    exact ⟨Function.invFunOn_mem ⟨O, hO, h_step_54569⟩, Function.invFunOn_eq ⟨O, hO, h_step_54569⟩⟩
  have h_step_48857 : ∀ O ∈ T, ∀ b, 𝓑.s b ∈ O.1 := by
    intro O hO b
    exact mul_mem (pow_mem (hmem O hO _ (Or.inl rfl)) _)
      (hmem O hO _ (Or.inr (Or.inr (Or.inr ⟨b.1, rfl⟩))))
  set r : W' → (𝓑.AuxNs73 → F) := fun c b => aux_sym_42 (σ c.1) (𝓑.s b)
  have h_step_26873 : Submodule.span F (Set.range r) = ⊤ := by
    by_contra aux_sym_8036
    obtain ⟨φ, h_step_1004, hle⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 aux_sym_8036)
    set c : 𝓑.AuxNs73 → F := fun b => φ (fun j => if b = j then 1 else 0)
    have hφ : ∀ v, φ v = ∑ b, c b * v b := by
      intro v
      rw [LinearMap.pi_apply_eq_sum_univ]
      simp [c, smul_eq_mul, mul_comm]
    have hc : c ≠ 0 := by
      intro h0
      apply h_step_1004
      ext v
      simp [hφ, h0]
    have hz : σ '' W' ⊆ {O : aux_decl_252 F K | aux_sym_42 O (∑ b, algebraMap F K (c b) * 𝓑.s b) = 0} := by
      rintro _ ⟨w, hw, rfl⟩
      have h0 : φ (r ⟨w, hw⟩) = 0 := hle (Submodule.subset_span ⟨⟨w, hw⟩, rfl⟩)
      rw [hφ] at h0
      change aux_sym_42 (σ w) (∑ b, algebraMap F K (c b) * 𝓑.s b) = 0
      rw [alg_hom_sum_eq_of_number_field_lem_4 h_step_22745 _ _ _ _ fun b _ => h_step_48857 _ (hσ w hw).1 b]
      exact h0
    have hinj : Set.InjOn σ W' := by
      intro a ha b hb hab
      rw [← (hσ a ha).2, ← (hσ b hb).2, hab]
    have h1 := (Set.encard_le_encard hz).trans (alg_hom_sum_eq_zero_of_number_field_lem h_step_49295 h_step_10557 hS c hc)
    rw [hinj.encard_image, h_step_3667] at h1
    have : G ((g₂ + 2) ^ 2) + 1 ≤ G ((g₂ + 2) ^ 2) := by exact_mod_cast h1
    omega
  obtain ⟨κ, a, ha, h_step_9659, hli⟩ := exists_linearIndependent' F r
  have : Finite W' := h_step_54077.to_subtype
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  let h_step_17378 := Module.Basis.mk hli (by rw [h_step_9659, h_step_26873])
  have h_step_46564 : Fintype.card κ = Fintype.card 𝓑.AuxNs73 := by
    rw [← Module.finrank_eq_card_basis h_step_17378, Module.finrank_fintype_fun_eq_card]
  let e : κ ≃ 𝓑.AuxNs73 := Fintype.equivOfCardEq h_step_46564
  refine ⟨fun j => σ (a (e.symm j)).1, fun j => (hσ _ (a (e.symm j)).2).1, ?_, fun j => h_step_37850 _
      (hσ _ (a (e.symm j)).2).1, ?_⟩
  · intro i j hij
    simp only at hij
    rw [(hσ _ (a (e.symm i)).2).2, (hσ _ (a (e.symm j)).2).2] at hij
    exact e.symm.injective (ha (Subtype.ext hij))
  · have hrows : LinearIndependent F (Matrix.of fun j b => aux_sym_42 (σ (a (e.symm j)).1) (𝓑.s b)).row
        :=
      hli.comp e.symm e.symm.injective
    exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp
        hrows)).ne_zero

end Points

end AuxNs3019.AuxNs6255.IntermediateFieldNumberFieldNs33
