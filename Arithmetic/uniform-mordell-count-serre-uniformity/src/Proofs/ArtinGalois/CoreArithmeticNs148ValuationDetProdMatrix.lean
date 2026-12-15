module
public import Proofs.ArtinGalois.CoreArithmeticNs144DefsLePred10

@[expose] public section

noncomputable section
namespace Arithmetic2.V.CoreArithmeticNs144.CoreArithmeticNs148
open MatrixLinearNs2526 Matrix Filter

theorem det_prod_prop_of_matrix_lem_4 {n m R : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
    [CommRing R] (X : Matrix n m R) (C : Matrix m n R) :
    (X * C).det = ∑ B : n → m, (∏ a, X a (B a)) * (C.submatrix B id).det := by
  simp only [det_apply', mul_apply, submatrix_apply, id, Finset.prod_univ_sum, Fintype.piFinset_univ,
    Finset.mul_sum, Finset.prod_mul_distrib]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  refine Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl m)) _ _ fun p => ?_
  have h := (Equiv.prod_comp σ (fun a => X a (p (σ.symm a)))).symm
  simp only [Equiv.symm_apply_apply] at h
  simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, id_eq, Equiv.symm_apply_apply, h]
  ring

theorem polynomial_rings_eq_lem_6312 {K : Type} [Field K] (σ : ArtinGaloisDefsNs6 K) {f g : K} (hf : f ∈ σ.z.A) (hg : g ∈ σ.z.A) :
    σ.size (f * g) = σ.size f * σ.size g := by
  simp only [ArtinGaloisDefsNs6.size, CoreArithmeticNs62.val, dif_pos hf, dif_pos hg, dif_pos (σ.z.A.mul_mem hf hg)]
  rw [← map_mul σ.w, ← map_mul σ.z.φ]
  rfl

theorem convex_measure_le_lem_356 {K : Type} [Field K] (σ : ArtinGaloisDefsNs6 K) (g : K) : 0 ≤ σ.size g :=
  σ.w.nonneg _

theorem artin_galois_eq_lem_7592 {K : Type} [Field K] (σ : ArtinGaloisDefsNs6 K) {g : K} (hg : g ∈ σ.z.A) (hg' : g⁻¹ ∈ σ.z.A)
    (h0 : g ≠ 0) : σ.size g * σ.size g⁻¹ = 1 := by
  rw [← polynomial_rings_eq_lem_6312 σ hg hg', mul_inv_cancel₀ h0]
  simp only [ArtinGaloisDefsNs6.size, CoreArithmeticNs62.val, dif_pos σ.z.A.one_mem]
  rw [show (⟨1, σ.z.A.one_mem⟩ : σ.z.A) = 1 from rfl, map_one, map_one]

theorem artin_galois_le_lem_1398 {K : Type} [Field K] (σ : ArtinGaloisDefsNs6 K) {g : K} (hg : g ∈ σ.z.A) (hg' : g⁻¹ ∈ σ.z.A)
    (h0 : g ≠ 0) {n₀ n : ℕ} (hle : σ.size g⁻¹ ≤ σ.μ ^ n₀) (hn : n₀ ≤ n) : 1 ≤ σ.μ ^ n * σ.size g := by
  have hs := convex_measure_le_lem_356 σ g
  calc (1 : ℝ) = σ.size g * σ.size g⁻¹ := (artin_galois_eq_lem_7592 σ hg hg' h0).symm
    _ ≤ σ.size g * σ.μ ^ n₀ := mul_le_mul_of_nonneg_left hle hs
    _ ≤ σ.size g * σ.μ ^ n := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ σ.one_le hn) hs
    _ = σ.μ ^ n * σ.size g := mul_comm _ _

section Valuation
variable {M Γ : Type*} [Field M] [LinearOrderedCommGroupWithZero Γ]

theorem artin_galois_ne_zero_lem_508 (v : Valuation M Γ) {x : M} (h : 1 ≤ v x) : v x⁻¹ ≤ 1 := by
  have hx : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at h
    exact not_le.2 zero_lt_one h
  have hm : v x * v x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hx, map_one]
  by_contra hc
  have : (1 : Γ) < v x * v x⁻¹ :=
    calc (1 : Γ) < v x⁻¹ := not_le.1 hc
      _ = 1 * v x⁻¹ := (one_mul _).symm
      _ ≤ v x * v x⁻¹ := by gcongr
  exact this.ne' hm

theorem artin_galois_ne_zero_lem_782 (v : Valuation M Γ) {x : M} (h : 1 < v x) : v x⁻¹ < 1 := by
  have hx : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at h
    exact not_lt.2 zero_le' h
  have hm : v x * v x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hx, map_one]
  by_contra hc
  have : (1 : Γ) < v x * v x⁻¹ :=
    calc (1 : Γ) < v x := h
      _ = v x * 1 := (mul_one _).symm
      _ ≤ v x * v x⁻¹ := by gcongr; exact not_lt.1 hc
  exact this.ne' hm

theorem artin_galois_exists_of_sum_lem_12 (v : Valuation M Γ) {ι : Type*} (s : Finset ι) (p c : ι → M)
    (hp : ∀ i, v (p i) ≤ 1) (h : ∑ i ∈ s, p i * c i = 1) : ∃ i, 1 ≤ v (c i) := by
  by_contra hc
  have hlt : v (∑ i ∈ s, p i * c i) < 1 := v.map_sum_lt one_ne_zero fun i _ => by
    rw [map_mul]
    exact (mul_le_of_le_one_left' (hp i)).trans_lt (not_le.1 fun h' => hc ⟨i, h'⟩)
  rw [h, map_one] at hlt
  exact lt_irrefl _ hlt

theorem artin_galois_exists_of_sum_lem_8 (v : Valuation M Γ) {ι : Type*} (s : Finset ι) (p c : ι → M)
    (hp : ∀ i, v (p i) < 1) (h : ∑ i ∈ s, p i * c i = 1) : ∃ i, 1 < v (c i) := by
  by_contra hc
  have hlt : v (∑ i ∈ s, p i * c i) < 1 := v.map_sum_lt one_ne_zero fun i _ => by
    rw [map_mul]
    exact (mul_le_of_le_one_right' (not_lt.1 fun h' => hc ⟨i, h'⟩)).trans_lt (hp i)
  rw [h, map_one] at hlt
  exact lt_irrefl _ hlt

end Valuation

end Arithmetic2.V.CoreArithmeticNs144.CoreArithmeticNs148

namespace Arithmetic2.V.CoreArithmeticNs144
open MatrixLinearNs2526 Matrix Filter Arithmetic2.V.CoreArithmeticNs144.CoreArithmeticNs148

theorem artin_galois_exists_lem_968 : IsArtinGaloisEqPred1058 := by
  intro dual ext lift limit matrix_linear_mem_of_val_lem_10 top K _ _ κ s t ξ E T hξ hE hT
  classical
  by_contra coeff_ne_zero_of_val_lem
  have hce : ∀ q : Finset (Fin t → K) × Finset K × Finset K × ℕ, ∃ σ : ArtinGaloisDefsNs6 K,
      σ.MatrixLinearNs364 q.2.2.1 (q.2.1.filter (· ∈ (⊥ : IntermediateField ℚ K))) ∧ ∀ τ ∈ q.1,
      (∀ a, τ a ∈ artinGaloisDef_1028 κ T) → ∀ B : Fin t → Fin s,
      ¬ (1 ≤ σ.μ ^ q.2.2.2 * σ.size (abelianHeightsDef_608 (E ∘ B) τ) ∧ (σ.μ = 1 → (∀ j, σ.size (ξ j) = 1) →
        1 < σ.size (abelianHeightsDef_608 (E ∘ B) τ) ∨ ∀ a, σ.size (τ a) = 1)) := by
    intro q
    by_contra h
    refine coeff_ne_zero_of_val_lem ⟨q.1.filter (fun τ => ∀ a, τ a ∈ artinGaloisDef_1028 κ T), q.2.1.filter (· ∈ (⊥ : IntermediateField ℚ K)),
      q.2.2.1, q.2.2.2, fun τ hτ => (Finset.mem_filter.1 hτ).2, fun c hc => (Finset.mem_filter.1 hc).2,
      fun σ hσ => ?_⟩
    by_contra h'
    exact h ⟨σ, hσ, fun τ hτ h_step_hyp_60502 B hB => h' ⟨τ, Finset.mem_filter.2 ⟨hτ, h_step_hyp_60502⟩, B, hB⟩⟩
  choose σ h_eq_hyp_5914 h_step_hyp_23802 using hce
  let U : Ultrafilter (Finset (Fin t → K) × Finset K × Finset K × ℕ) := Ultrafilter.of atTop
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ (h_step_hyp_48706 : Finset (Fin t → K)) (S₀ G₀ : Finset K) (n₀ : ℕ),
      ∀ᶠ q in U.toFilter, h_step_hyp_48706 ⊆ q.1 ∧ S₀ ⊆ q.2.1 ∧ G₀ ⊆ q.2.2.1 ∧ n₀ ≤ q.2.2.2 := by
    intro h_step_hyp_48706 S₀ G₀ n₀
    refine (show ∀ᶠ q in U.toFilter, (h_step_hyp_48706, S₀, G₀, n₀) ≤ q from
      Ultrafilter.of_le atTop (eventually_ge_atTop (h_step_hyp_48706, S₀, G₀, n₀))).mono fun q hq => ?_
    rw [Prod.le_def, Prod.le_def, Prod.le_def] at hq
    exact ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2⟩
  have hA : ∀ g : K, ∀ᶠ q in U.toFilter, g ∈ (σ q).z.A := fun g =>
    (matrix_linear_eq_of_mvpoly_poly_lem_12 ∅ ∅ {g} 0).mono fun q hq => (h_eq_hyp_5914 q).1 g (hq.2.2.1 (Finset.mem_singleton_self g))
  obtain ⟨O, hO⟩ := limit K _ U σ hA
  let M := AlgebraicClosure K
  have hQ : ∀ r : ℚ, (r : M) ∈ O := by
    intro r
    rw [← map_ratCast (algebraMap K M) r, (hO (r : K)).1]
    refine ⟨1, (matrix_linear_eq_of_mvpoly_poly_lem_12 ∅ {(r : K)} ∅ 0).mono fun q hq => ?_⟩
    rw [pow_one]
    exact (h_eq_hyp_5914 q).2 _ (Finset.mem_filter.2 ⟨hq.2.1 (Finset.mem_singleton_self _),
      IntermediateField.mem_bot.2 ⟨r, eq_ratCast _ r⟩⟩)
  obtain ⟨bs, hsub, hbs⟩ := exists_isTranscendenceBasis_superset (hT.to_subtype_range)
  obtain ⟨D₀, h_eq_hyp_3386⟩ := dual K κ bs ((↑) : bs → K) hbs
  let IsSchemesCurvesEqPred226 : Fin t → Derivation ℚ K K := fun a => D₀ ⟨T a, hsub ⟨a, rfl⟩⟩
  have h_mem_hyp_164 : ∀ a, ∀ y ∈ κ, IsSchemesCurvesEqPred226 a y = 0 := fun a => h_eq_hyp_3386.1 _
  have h_step_hyp_6692 : ∀ a b, IsSchemesCurvesEqPred226 a (T b) = if a = b then 1 else 0 := by
    intro a b
    refine (h_eq_hyp_3386.2 ⟨T a, hsub ⟨a, rfl⟩⟩ ⟨T b, hsub ⟨b, rfl⟩⟩).trans ?_
    by_cases h : a = b
    · subst h; simp
    · rw [if_neg h, if_neg]
      intro h'
      exact h (hT.injective (congrArg Subtype.val h'))
  choose AbelianHeightsNs490 h_step_hyp_4742 using fun a => lift K (IsSchemesCurvesEqPred226 a)
  have h_eq_hyp_8532 : ∀ a (g : K), AbelianHeightsNs490 a (algebraMap K M g) = algebraMap K M (IsSchemesCurvesEqPred226 a g) := h_step_hyp_4742
  have val_fld_2864 : ∀ b, T b ≠ 0 := hT.ne_zero
  let K₀ : IntermediateField ℚ M := (artinGaloisDef_1028 κ T).map (IsScalarTower.toAlgHom ℚ K M)
  have hK₀ : ∀ y ∈ artinGaloisDef_1028 κ T, algebraMap K M y ∈ K₀ := fun y hy => (IntermediateField.mem_map _).2 ⟨y, hy, rfl⟩
  have h_mem_hyp_2444 : ∀ b, T b ∈ artinGaloisDef_1028 κ T := fun b =>
    (le_sup_right : IntermediateField.adjoin ℚ (Set.range T) ≤ artinGaloisDef_1028 κ T)
      (IntermediateField.subset_adjoin ℚ _ ⟨b, rfl⟩)
  have h_mem_hyp_1186 : ∀ y ∈ κ, y ∈ artinGaloisDef_1028 κ T := fun y hy => (le_sup_left : κ ≤ artinGaloisDef_1028 κ T) hy
  obtain ⟨h_step_hyp_29174, h_mem_hyp_4072, h_step_hyp_56734⟩ := top M O hQ K₀ (Finset.univ.image fun j => algebraMap K M (ξ j))
    fun g _ => IntermediateField.mem_top
  have hJ₀ : abelianHeightsDef_608 AbelianHeightsNs490 (fun a => algebraMap K M (T a)) ≠ 0 := by
    have h_eq_hyp_8270 : abelianHeightsDef_608 AbelianHeightsNs490 (fun a => algebraMap K M (T a)) = ∏ i, (algebraMap K M (T i))⁻¹ := by
      rw [← Matrix.det_diagonal]
      simp only [abelianHeightsDef_608]
      congr 1
      ext a i
      simp only [Matrix.of_apply, h_eq_hyp_8532, h_step_hyp_6692, Matrix.diagonal_apply]
      split_ifs with h <;> simp [h]
    rw [h_eq_hyp_8270]
    exact Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero ((map_ne_zero _).2 (val_fld_2864 i))
  obtain ⟨τ, D', h_mem_hyp_3484, h_mem_hyp_3202, hD', h_log_hyp_276⟩ := matrix_linear_mem_of_val_lem_10 M O t AbelianHeightsNs490 (h_step_hyp_29174 ∪ Finset.univ.image fun a => algebraMap K M (T a)) _
    (fun a => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))) hJ₀
  have h_mem_hyp_3024 : ∀ a, τ a ∈ K₀ := by
    intro a
    rcases Finset.mem_union.1 (h_mem_hyp_3484 a) with h | h
    · exact h_mem_hyp_4072 _ h
    · obtain ⟨b, -, hb⟩ := Finset.mem_image.1 h
      rw [← hb]
      exact hK₀ _ (h_mem_hyp_2444 b)
  have hpre : ∀ a, ∃ y ∈ artinGaloisDef_1028 κ T, algebraMap K M y = τ a := fun a => by
    obtain ⟨y, hy, h⟩ := (IntermediateField.mem_map _).1 (h_mem_hyp_3024 a)
    exact ⟨y, hy, h⟩
  choose h_step_hyp_50132 h_step_hyp_12700 h_mem_hyp_3770 using hpre
  have h_le_hyp_8702 : ∀ i, τ i ≠ 0 := by
    intro i h
    apply h_mem_hyp_3202
    simp only [abelianHeightsDef_608]
    exact Matrix.det_eq_zero_of_column_eq_zero i fun a => by simp [h]
  have h_ne_zero_hyp_2004 : ∀ a, h_step_hyp_50132 a ≠ 0 := fun a h => h_le_hyp_8702 a (by rw [← h_mem_hyp_3770, h, map_zero])
  have h_step_hyp_25004 : ∀ a i, D' a (τ i) = if a = i then τ i else 0 := by
    intro a i
    have h := hD' a (τ i)
    by_cases hai : a = i
    · subst hai
      rw [Function.update_eq_self, div_self h_mem_hyp_3202] at h
      rw [if_pos rfl]
      exact (div_eq_one_iff_eq (h_le_hyp_8702 a)).1 h
    · have hz : abelianHeightsDef_608 AbelianHeightsNs490 (Function.update τ a (τ i)) = 0 := by
        simp only [abelianHeightsDef_608]
        exact Matrix.det_zero_of_column_eq hai fun k => by simp [Function.update_apply]
      rw [hz, zero_div, div_eq_zero_iff] at h
      rw [if_neg hai]
      exact h.resolve_right (h_le_hyp_8702 i)
  have h_mem_hyp_4202 : ∀ a, ∀ y ∈ κ, D' a (algebraMap K M y) = 0 := by
    intro a y hy
    by_cases hy0 : y = 0
    · rw [hy0, map_zero, map_zero]
    have h := hD' a (algebraMap K M y)
    have hz : abelianHeightsDef_608 AbelianHeightsNs490 (Function.update τ a (algebraMap K M y)) = 0 := by
      simp only [abelianHeightsDef_608]
      exact Matrix.det_eq_zero_of_column_eq_zero a fun k => by simp [h_eq_hyp_8532, h_mem_hyp_164 k y hy]
    rw [hz, zero_div, div_eq_zero_iff] at h
    exact h.resolve_right ((map_ne_zero _).2 hy0)
  choose D'' h_step_hyp_32402 h_step_hyp_10100 using fun a =>
    h_step_hyp_56734 (O.valuation (τ a) ≠ 1) (D' a) fun g hg => h_log_hyp_276 a g (Finset.mem_union_left _ hg)
  let x : Fin t → Fin s → M := fun a j => D'' a (algebraMap K M (ξ j)) / algebraMap K M (ξ j)
  have hxB : ∀ a j, IsValLePred10 O (O.valuation (τ a) ≠ 1) (D'' a) (algebraMap K M (ξ j)) :=
    fun a j => h_step_hyp_10100 a _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  have h_ne_zero_hyp_416 : ∀ j, ξ j ≠ 0 := hξ.1.ne_zero
  have h_step_hyp_15298 : ∀ j k, E j (ξ k) = if j = k then ξ k else 0 := by
    intro j k
    have h := hE.2 j k
    split_ifs at h ⊢ with hjk
    · exact (div_eq_one_iff_eq (h_ne_zero_hyp_416 k)).1 h
    · exact (div_eq_zero_iff.1 h).resolve_right (h_ne_zero_hyp_416 k)
  have h_step_hyp_394 : ∀ (f : Fin s → Derivation ℚ K M) (y : K), (∑ j, f j) y = ∑ j, f j y := fun f y => by
    rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
    rfl
  have matrix_linear_eq_lem_5150 : ∀ a (y : K), D'' a (algebraMap K M y) = ∑ j, x a j * algebraMap K M (E j y) := by
    intro a
    have happ : ∀ y, (Derivation.compAlgebraMap K (D'' a) -
        ∑ j, x a j • (Algebra.linearMap K M).compDer (E j)) y =
        D'' a (algebraMap K M y) - ∑ j, x a j * algebraMap K M (E j y) := fun y => by
      rw [Derivation.sub_apply, h_step_hyp_394]
      rfl
    have h0 := ext K κ M (Fin s) ξ hξ
      (Derivation.compAlgebraMap K (D'' a) - ∑ j, x a j • (Algebra.linearMap K M).compDer (E j)) ?_ ?_
    · intro y
      have := happ y
      rw [h0, Derivation.zero_apply] at this
      exact (sub_eq_zero.1 this.symm)
    · intro y hy
      rw [happ, h_step_hyp_32402 a _ (hK₀ _ (h_mem_hyp_1186 y hy)), h_mem_hyp_4202 a y hy]
      simp [hE.1 _ y hy]
    · intro k
      rw [happ]
      simp only [h_step_hyp_15298, apply_ite, map_zero, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, x]
      rw [div_mul_cancel₀ _ ((map_ne_zero _).2 (h_ne_zero_hyp_416 k)), sub_self]
  let C : Matrix (Fin s) (Fin t) M := Matrix.of fun j i => algebraMap K M (E j (h_step_hyp_50132 i) / h_step_hyp_50132 i)
  have hXC : Matrix.of x * C = 1 := by
    ext a i
    rw [Matrix.mul_apply, Matrix.one_apply]
    have h1 := matrix_linear_eq_lem_5150 a (h_step_hyp_50132 i)
    rw [h_mem_hyp_3770, h_step_hyp_32402 a _ (h_mem_hyp_3024 i), h_step_hyp_25004] at h1
    simp only [Matrix.of_apply, C, map_div₀, h_mem_hyp_3770]
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div, ← h1]
    split_ifs with h
    · subst h; exact div_self (h_le_hyp_8702 _)
    · exact zero_div _
  have h_step_hyp_22058 : ∀ B : Fin t → Fin s, (C.submatrix B id).det = algebraMap K M (abelianHeightsDef_608 (E ∘ B) h_step_hyp_50132) := by
    intro B
    simp only [abelianHeightsDef_608]
    rw [RingHom.map_det]
    congr 1
  have hsum : ∑ B : Fin t → Fin s, (∏ a, x a (B a)) * algebraMap K M (abelianHeightsDef_608 (E ∘ B) h_step_hyp_50132) = 1 := by
    calc _ = ∑ B : Fin t → Fin s, (∏ a, Matrix.of x a (B a)) * (C.submatrix B id).det := by
          simp only [h_step_hyp_22058, Matrix.of_apply]
      _ = 1 := by rw [← det_prod_prop_of_matrix_lem_4, hXC, Matrix.det_one]
  have hx1 : ∀ a j, O.valuation (x a j) ≤ 1 := fun a j => (hxB a j).1
  obtain ⟨B₁, hB₁⟩ := artin_galois_exists_of_sum_lem_12 O.valuation Finset.univ _ _
    (fun B => by rw [map_prod]; exact Finset.prod_le_one' fun a _ => hx1 a (B a)) hsum
  have hc₁ : abelianHeightsDef_608 (E ∘ B₁) h_step_hyp_50132 ≠ 0 := by
    intro h
    rw [h, map_zero, map_zero] at hB₁
    exact not_le.2 zero_lt_one hB₁
  have h_step_hyp_54154 : algebraMap K M (abelianHeightsDef_608 (E ∘ B₁) h_step_hyp_50132)⁻¹ ∈ O := by
    rw [map_inv₀]
    exact (O.valuation_le_one_iff _).1 (by rw [map_inv₀]; exact artin_galois_ne_zero_lem_508 _ hB₁)
  obtain ⟨n₀, hn₀⟩ := ((hO _).1).1 h_step_hyp_54154
  have h_eq_hyp_6070 : ∀ᶠ q in U.toFilter, (σ q).μ = 1 ∧ (∀ j, (σ q).size (ξ j) = 1) ∧
      ∃ a, (σ q).size (h_step_hyp_50132 a) ≠ 1 := by
    filter_upwards [matrix_linear_eq_of_mvpoly_poly_lem_12 {h_step_hyp_50132} ∅ ∅ n₀, hA (abelianHeightsDef_608 (E ∘ B₁) h_step_hyp_50132), hA (abelianHeightsDef_608 (E ∘ B₁) h_step_hyp_50132)⁻¹, hn₀]
      with q hq h1 h2 h3
    have h := h_step_hyp_23802 q h_step_hyp_50132 (hq.1 (Finset.mem_singleton_self _)) h_step_hyp_12700 B₁
    have hle := artin_galois_le_lem_1398 (σ q) h1 h2 hc₁ h3 hq.2.2.2
    by_contra hn
    exact h ⟨hle, fun hμ h_eq_hyp_4992 => Or.inr fun a => by
      by_contra ha
      exact hn ⟨hμ, h_eq_hyp_4992, a, ha⟩⟩
  have hμ1 : ∀ᶠ q in U.toFilter, (σ q).μ = 1 := h_eq_hyp_6070.mono fun q h => h.1
  have h_val_hyp_14 : ∀ j, O.valuation (algebraMap K M (ξ j)) = 1 := by
    intro j
    have hle : O.valuation (algebraMap K M (ξ j)) ≤ 1 := (O.valuation_le_one_iff _).2
      ((hO _).1.2 ⟨0, h_eq_hyp_6070.mono fun q h => (h.2.1 j).le.trans (pow_zero _).ge⟩)
    refine le_antisymm hle (not_lt.1 fun hlt => ?_)
    obtain ⟨q, h1, h2⟩ := (((hO _).2.1 hlt 0).and h_eq_hyp_6070).exists
    rw [pow_zero, one_mul, h2.2.1 j] at h1
    exact lt_irrefl _ h1
  obtain ⟨a₀, ha₀⟩ : ∃ a, ∀ᶠ q in U.toFilter, (σ q).size (h_step_hyp_50132 a) ≠ 1 := by
    by_contra hno
    have core_arithmetic_eq_lem_7230 : ∀ᶠ q in U.toFilter, ∀ a, (σ q).size (h_step_hyp_50132 a) = 1 := by
      rw [Filter.eventually_all]
      intro a
      exact (Ultrafilter.eventually_not.2 fun h => hno ⟨a, h⟩).mono fun q hq => not_not.1 hq
    obtain ⟨q, h1, h2⟩ := (h_eq_hyp_6070.and core_arithmetic_eq_lem_7230).exists
    obtain ⟨a, ha⟩ := h1.2.2
    exact ha (h2 a)
  have h_val_hyp_104 : O.valuation (τ a₀) ≠ 1 := by
    intro h1
    rw [← h_mem_hyp_3770] at h1
    have hm : algebraMap K M (h_step_hyp_50132 a₀) ∈ O := (O.valuation_le_one_iff _).1 h1.le
    have hm' : algebraMap K M (h_step_hyp_50132 a₀)⁻¹ ∈ O := by
      rw [map_inv₀]
      exact (O.valuation_le_one_iff _).1 (by rw [map_inv₀, h1, inv_one])
    obtain ⟨n₁, hn₁⟩ := (hO _).1.1 hm
    obtain ⟨n₂, hn₂⟩ := (hO _).1.1 hm'
    obtain ⟨q, hμ, h2, h3, h4, h5, core_arithmetic_eq_lem_23628⟩ :=
      (hμ1.and (hn₁.and (hn₂.and ((hA (h_step_hyp_50132 a₀)).and ((hA (h_step_hyp_50132 a₀)⁻¹).and ha₀))))).exists
    rw [hμ, one_pow] at h2 h3
    have hp := artin_galois_eq_lem_7592 (σ q) h4 h5 (h_ne_zero_hyp_2004 a₀)
    have hs := convex_measure_le_lem_356 (σ q) (h_step_hyp_50132 a₀)
    have hs' := convex_measure_le_lem_356 (σ q) (h_step_hyp_50132 a₀)⁻¹
    exact core_arithmetic_eq_lem_23628 (le_antisymm h2 (by nlinarith))
  have artin_galois_le_lem_3434 : ∀ j, O.valuation (x a₀ j) < 1 := fun j => (hxB a₀ j).2 h_val_hyp_104 (h_val_hyp_14 j)
  obtain ⟨B₂, hB₂⟩ := artin_galois_exists_of_sum_lem_8 O.valuation Finset.univ _ _
    (fun B => by
      rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a₀)]
      exact (mul_le_of_le_one_right' (Finset.prod_le_one' fun a _ => hx1 a (B a))).trans_lt (artin_galois_le_lem_3434 _)) hsum
  have hc₂ : abelianHeightsDef_608 (E ∘ B₂) h_step_hyp_50132 ≠ 0 := by
    intro h
    rw [h, map_zero, map_zero] at hB₂
    exact not_lt.2 zero_le' hB₂
  have h_val_hyp_44 : O.valuation (algebraMap K M (abelianHeightsDef_608 (E ∘ B₂) h_step_hyp_50132)⁻¹) < 1 := by
    rw [map_inv₀]
    exact artin_galois_ne_zero_lem_782 _ hB₂
  obtain ⟨q, h1, h2, h3, h4, h5⟩ := (((hO _).2.1 h_val_hyp_44 0).and (hμ1.and ((hA (abelianHeightsDef_608 (E ∘ B₂) h_step_hyp_50132)).and
    ((hA (abelianHeightsDef_608 (E ∘ B₂) h_step_hyp_50132)⁻¹).and (matrix_linear_eq_of_mvpoly_poly_lem_12 {h_step_hyp_50132} ∅ ∅ 0))))).exists
  rw [pow_zero, one_mul] at h1
  have hp := artin_galois_eq_lem_7592 (σ q) h3 h4 hc₂
  have hs := convex_measure_le_lem_356 (σ q) (abelianHeightsDef_608 (E ∘ B₂) h_step_hyp_50132)
  have hs' := convex_measure_le_lem_356 (σ q) (abelianHeightsDef_608 (E ∘ B₂) h_step_hyp_50132)⁻¹
  have hgt : 1 < (σ q).size (abelianHeightsDef_608 (E ∘ B₂) h_step_hyp_50132) := by nlinarith
  exact h_step_hyp_23802 q h_step_hyp_50132 (h5.1 (Finset.mem_singleton_self _)) h_step_hyp_12700 B₂
    ⟨by rw [h2, one_pow, one_mul]; exact hgt.le, fun _ _ => Or.inl hgt⟩

end Arithmetic2.V.CoreArithmeticNs144
