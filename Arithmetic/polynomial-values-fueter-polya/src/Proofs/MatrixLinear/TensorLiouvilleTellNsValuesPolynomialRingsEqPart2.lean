module
public import Proofs.WittSubspace.TensorLiouvilleTellNsFinrankCoeffStruct
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
public import Proofs.PolynomialRings.PolynomialRingsNs10MvpolyPolySuppPart5
public import Proofs.WittSubspace.CorollariesFinrankLt70

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs768.TensorLiouvilleTellNs
open AbcStatement NumberField Module Matrix Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.Field Arithmetic2.V.MatrixLinearNs1664.TensorLiouvilleTellNs Arithmetic2.V.MatrixLinearNs768.HeightTransfer
open Fintype (card)

section Values
variable {K L : Type} [Field K] [Field L] (z : CoreArithmeticNs62 K L)

private theorem polynomial_rings_eq_lem_4206 {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by
  simp [CoreArithmeticNs62.val, h]

private theorem artin_galois_mem_lem_24 {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a * b) = z.val a * z.val b := by
  rw [polynomial_rings_eq_lem_4206 z (z.A.mul_mem ha hb), polynomial_rings_eq_lem_4206 z ha, polynomial_rings_eq_lem_4206 z hb, ← map_mul]
  rfl

private theorem artin_galois_mem_lem_22 {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a + b) = z.val a + z.val b := by
  rw [polynomial_rings_eq_lem_4206 z (z.A.add_mem ha hb), polynomial_rings_eq_lem_4206 z ha, polynomial_rings_eq_lem_4206 z hb, ← map_add]
  rfl

private theorem sum_mem_lem_4 {ι : Type} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, f i ∈ z.A) :
    z.val (∑ i ∈ s, f i) = ∑ i ∈ s, z.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, polynomial_rings_eq_lem_4206 z z.A.zero_mem]
    exact map_zero z.φ
  | insert a s ha ih =>
    have hs : ∑ i ∈ s, f i ∈ z.A := z.A.sum_mem fun i hi => h i (Finset.mem_insert_of_mem hi)
    have matrix_eq_lem_2288 : f a ∈ z.A := h a (Finset.mem_insert_self a s)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, artin_galois_mem_lem_22 z matrix_eq_lem_2288 hs, ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

private theorem det_mem_of_matrix_lem_30 {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n K) (h : ∀ i j, M i j ∈ z.A) :
    z.val M.det = (M.map z.val).det := by
  let M' : Matrix n n z.A := fun i j => ⟨M i j, h i j⟩
  have diff_det_eq_of_matrix_lem_6 : M.det = ((M'.det : z.A) : K) := by
    rw [show ((M'.det : z.A) : K) = z.A.subtype M'.det from rfl, RingHom.map_det]
    rfl
  have hmem : M.det ∈ z.A := diff_det_eq_of_matrix_lem_6 ▸ SetLike.coe_mem _
  rw [polynomial_rings_eq_lem_4206 z hmem, show (⟨M.det, hmem⟩ : z.A) = M'.det from Subtype.ext diff_det_eq_of_matrix_lem_6, RingHom.map_det]
  congr 1
  ext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.map_apply, polynomial_rings_eq_lem_4206 z (h i j)]

private theorem polynomial_rings_ne_zero_lem_4 {a : K} (h0 : a ≠ 0) (ha : a ∈ z.A) (hi : a⁻¹ ∈ z.A) : z.val a ≠ 0 := by
  intro h
  have h1 := artin_galois_mem_lem_24 z ha hi
  rw [mul_inv_cancel₀ h0, h, zero_mul, polynomial_rings_eq_lem_4206 z z.A.one_mem] at h1
  exact one_ne_zero ((map_one z.φ).symm.trans h1)

end Values

section ConvexMeasureNs2232

private theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {e e' : ℕ} (h : e ≤ e')
    (hx : AlgOfSize e y x) : AlgOfSize e' y x := by
  obtain ⟨H, hH, ⟨h1, h2⟩, h3⟩ := hx
  exact ⟨H, hH, ⟨h1.trans h, h2.trans (Nat.pow_le_pow_right two_pos h)⟩, h3⟩

private theorem artin_galois_eq_lem_8608 {A B τ : Type} [CommRing A] [CommRing B] (f : A →+* B) {e : ℕ} {y : τ → A} {x : A}
    (h : AlgOfSize e y x) : AlgOfSize e (f ∘ y) (f x) := by
  obtain ⟨H, hH, hb, he⟩ := h
  refine ⟨H, hH, hb, ?_⟩
  have h_eq_hyp_9734 : (fun o : Option τ => o.elim (f x) (f ∘ y)) = fun o => f.toIntAlgHom (o.elim x y) := by
    funext o; cases o <;> rfl
  rw [h_eq_hyp_9734, ← MvPolynomial.comp_aeval_apply, he, map_zero]

private theorem matrix_linear_prop_lem_46 {τ K : Type} [Field K] (y : τ → K) {a : K} (ha : a = 0 ∨ a = 1) :
    AlgOfSize 1 y a := by
  rcases ha with rfl | rfl
  · simpa using (PolynomialRingsNs10.polynomial_rings_eq_lem_2866 y 0 0).2.2 0 (by simp)
  · simpa using (PolynomialRingsNs10.polynomial_rings_eq_lem_2866 y 0 0).2.2 1 (by simp)

private theorem matrix_linear_eq_lem_1858 (E : ArtinGaloisNs758) (D : Derivation ℚ E.K E.K) {e : ℕ} (he : 1 ≤ e) (hc : card E.τ ≤ e)
    (hD : ∀ i, D (E.y i) = 0 ∨ D (E.y i) = 1) : E.ConvexMeasureNs1988 e fun i => D (E.y i) :=
  ⟨hc, hc, fun i => artin_galois_prop_lem_3028 he (matrix_linear_prop_lem_46 E.y (hD i))⟩

end ConvexMeasureNs2232

section Linear

private theorem matrix_linear_prop_of_sum_lem_38 {F Φ σ τ : Type} [Field F] [Fintype Φ] [Fintype σ] {ℓ : σ → F} {m : Φ → σ → F}
    {Q : Φ → F → Prop} (h : IsSumExistsPred144 ℓ m Q) (E : τ → σ → F) {val_fld_2370 : τ → F} {m' : Φ → τ → F}
    (hℓ : ∀ a, val_fld_2370 a = ∑ b, E a b * ℓ b) (hm : ∀ φ a, m' φ a = ∑ b, E a b * m φ b) : IsSumExistsPred144 val_fld_2370 m' Q := by
  obtain ⟨γ, hγ, hQ⟩ := h
  refine ⟨γ, fun a => ?_, hQ⟩
  simp only [hℓ, hγ, hm, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem matrix_linear_prop_of_sum_lem_30 {F Φ σ τ : Type} [Field F] [NumberField F] [Fintype Φ] [Fintype σ] {N : ℕ} {x : F}
    {ℓ : σ → F} {f : Φ → F} {m : Φ → σ → F} (h : ArtinGaloisNs134 N x ℓ f m) (E : τ → σ → F) {val_fld_2370 : τ → F}
    {m' : Φ → τ → F} (hℓ : ∀ a, val_fld_2370 a = ∑ b, E a b * ℓ b) (hm : ∀ φ a, m' φ a = ∑ b, E a b * m φ b) :
    ArtinGaloisNs134 N x val_fld_2370 f m' :=
  ⟨fun v => matrix_linear_prop_of_sum_lem_38 (h.1 v) E hℓ hm, fun w => matrix_linear_prop_of_sum_lem_38 (h.2 w) E hℓ hm⟩

private theorem polynomial_rings_eq_of_prime_lem_42 {Φ σ τ : Type} {E : Finset Nat.Primes} {Λ : ℝ} {f : Φ → ℚ} {m : Φ → σ → ℚ}
    (h : IsPadicNormPadicValExpExistsPred E Λ f m) (I : τ → σ) : IsPadicNormPadicValExpExistsPred E Λ f fun φ a => m φ (I a) := by
  refine ⟨fun φ a => h.1 φ (I a), fun q => ?_⟩
  obtain ⟨ρ, hρ, h_le_hyp_2926, hm⟩ := h.2 q
  exact ⟨ρ ∘ I, fun hq => by rw [hρ hq]; rfl, fun a => h_le_hyp_2926 (I a), fun φ a => hm φ (I a)⟩

private theorem det_ne_zero_of_lin_indep_matrix_lem_2 {L : Type} [Field L] {s n : ℕ} (M : Matrix (Fin s) (Fin n) L)
    (hM : ∀ g, M *ᵥ g = 0 → g = 0) : ∃ I : Fin n → Fin s, (M.submatrix I id).det ≠ 0 := by
  classical
  have hcols : LinearIndependent L M.col := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have witt_subspace_eq_zero_lem_174 : M *ᵥ g = 0 := by
      rw [← hg]
      ext b
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Matrix.col, mul_comm]
    exact congrFun (hM g witt_subspace_eq_zero_lem_174)
  have hrank : M.rank = n := by
    rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hcols, Fintype.card_fin]
  obtain ⟨κ, a, ha, h_mem_hyp_2074, hind⟩ := exists_linearIndependent' L M.row
  have : Finite κ := Finite.of_injective a ha
  let := Fintype.ofFinite κ
  have hcard : Fintype.card κ = n := by
    rw [← finrank_span_eq_card hind, h_mem_hyp_2074, ← Matrix.rank_eq_finrank_span_row, hrank]
  let σ : Fin n ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨a ∘ σ, ?_⟩
  have hli : LinearIndependent L (M.submatrix (a ∘ σ) id).row := hind.comp σ σ.injective
  rw [Matrix.linearIndependent_rows_iff_isUnit, Matrix.isUnit_iff_isUnit_det] at hli
  exact hli.ne_zero

private theorem matrix_linear_eq_zero_of_matrix_det_lem_12 {L : Type} [Field L] {s n : ℕ} {M : Matrix (Fin s) (Fin n) L}
    {I : Fin n → Fin s} (hI : (M.submatrix I id).det ≠ 0) (g : Fin n → L) (hg : M *ᵥ g = 0) : g = 0 := by
  refine Matrix.eq_zero_of_mulVec_eq_zero hI ?_
  ext a
  have := congrFun hg (I a)
  simpa [Matrix.mulVec, dotProduct] using this

private theorem matrix_linear_eq_zero_of_lin_indep_matrix_lem_2 {L : Type} [Field L] {s n : ℕ} {M : Matrix (Fin s) (Fin n) L}
    (h : LinearIndependent L fun l b => M b l) (g : Fin n → L) (hg : M *ᵥ g = 0) : g = 0 := by
  rw [Fintype.linearIndependent_iff] at h
  funext l
  refine h g ?_ l
  rw [← hg]
  ext b
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

end Linear

section CoreArithmeticNs2644

private theorem matrix_linear_le_lem_234 {F : Type} [Field F] [NumberField F] (q : ℚ) : ht (q : F) ≤ 2 * ht q := by
  have hq : (q : F) = (q.num : F) * ((q.den : ℤ) : F)⁻¹ := by
    rw [Int.cast_natCast, ← div_eq_mul_inv, Rat.cast_def]
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr finrank_pos
  have h1 : ht (q : F) ≤ ht (q.num : F) + ht ((q.den : ℤ) : F) := by
    simp only [ht]
    rw [hq, ← add_div]
    refine div_le_div_of_nonneg_right ((Height.logHeight₁_mul_le _ _).trans ?_) hd.le
    rw [Height.logHeight₁_inv]
  rw [Corollaries.log_abs_le_lem_132, Corollaries.log_abs_le_lem_132] at h1
  have hq' : ht q = Real.log ((max q.num.natAbs q.den : ℕ) : ℝ) := by
    simp only [ht, Module.finrank_self, Nat.cast_one, div_one]
    exact Rat.logHeight₁_eq_log_max q
  have hden : (1 : ℝ) ≤ q.den := by exact_mod_cast q.pos
  have habs : |(q.num : ℝ)| = (q.num.natAbs : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  have hmax : ((max q.num.natAbs q.den : ℕ) : ℝ) = max (q.num.natAbs : ℝ) (q.den : ℝ) := Nat.cast_max _ _
  have hA : Real.log (max |(q.num : ℝ)| 1) ≤ ht q := by
    rw [hq', hmax, habs]
    exact Real.log_le_log (lt_max_of_lt_right one_pos) (max_le_max le_rfl hden)
  have hB : Real.log (max |((q.den : ℤ) : ℝ)| 1) ≤ ht q := by
    rw [hq', hmax, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), max_eq_left hden]
    exact Real.log_le_log (by linarith) (le_max_right _ _)
  linarith

private def IsPadicValLogPrimeLtPred (N : ℕ) : Finset Nat.Primes := (Finset.range (N + 1)).subtype Nat.Prime

private theorem matrix_linear_le_of_prime_lem_16 {N : ℕ} (hN : 0 < N) (q : Nat.Primes) (hq : (q : ℕ) ∣ N) : q ∈ IsPadicValLogPrimeLtPred N :=
  Finset.mem_subtype.2 (Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_dvd hN hq)))

private theorem log_le_lem_1268 (N : ℕ) : mass_2 (IsPadicValLogPrimeLtPred N) ≤ ((N + 1) * N : ℕ) := by
  unfold mass_2
  have hq : ∀ q ∈ IsPadicValLogPrimeLtPred N, Real.log (q : ℕ) ≤ N := fun q hq => by
    have h1 : (q : ℕ) ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_subtype.1 hq))
    have h2 : (0 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.pos
    have h3 : ((q : ℕ) : ℝ) ≤ N := by exact_mod_cast h1
    linarith [Real.log_le_sub_one_of_pos h2]
  have hc : (IsPadicValLogPrimeLtPred N).card ≤ N + 1 := by
    exact (Finset.card_subtype Nat.Prime (Finset.range (N + 1))).trans_le
      ((Finset.card_filter_le _ _).trans (Finset.card_range _).le)
  calc ∑ q ∈ IsPadicValLogPrimeLtPred N, Real.log (q : ℕ) ≤ ∑ _q ∈ IsPadicValLogPrimeLtPred N, (N : ℝ) := Finset.sum_le_sum hq
    _ = (IsPadicValLogPrimeLtPred N).card * N := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((N + 1) * N : ℕ) := by
      push_cast
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (Nat.cast_nonneg _)

end CoreArithmeticNs2644

section WittSubspaceNs1084

private def core_arithmetic_le_lem_3196 (X : ComplexAnalyticNs64) {g : ℕ} (hX : X.PolynomialRingsNs10 g) : ArtinGaloisNs758 :=
  { K := X.K, τ := Fin X.m ⊕ Fin X.s, y := X.y, indep := Field.Sized2.indep hX }

private def matrixLinearDef_172 (X : ComplexAnalyticNs64) {g : ℕ} (hX : X.PolynomialRingsNs10 g) (K₁ : Type) [Field K₁] [CharZero K₁] [Algebra X.K K₁] :
    ArtinGaloisNs758 :=
  { K := K₁, τ := Fin X.m ⊕ Fin X.s, y := algebraMap X.K K₁ ∘ X.y,
    indep := (Field.Sized2.indep hX).map' (f := (algebraMap X.K K₁).toRatAlgHom) (algebraMap X.K K₁).injective }

private theorem matrix_linear_mem_lem_932 (X : ComplexAnalyticNs64) {g : ℕ} (hX : X.PolynomialRingsNs10 g) (k : X.γ) : X.c k ∈ X.κ := by
  rw [Field.Sized2.base hX]
  exact IntermediateField.subset_adjoin ℚ _ ⟨k, rfl⟩

private theorem matrix_linear_eq_zero_lem_354 (X : ComplexAnalyticNs64) {g : ℕ} (hX : X.PolynomialRingsNs10 g) (a : Fin X.s) (i : Fin X.m ⊕ Fin X.s) :
    X.D a (X.y i) = 0 ∨ X.D a (X.y i) = 1 := by
  rcases i with i | i
  · exact Or.inl (X.vertical a _ (matrix_linear_mem_lem_932 X hX (X.j i)))
  · change X.D a (X.T i) = 0 ∨ X.D a (X.T i) = 1
    rw [X.dual]
    split_ifs <;> simp

private theorem matrix_linear_eq_zero_lem_1412 (X : ComplexAnalyticNs64) {g : ℕ} (hX : X.PolynomialRingsNs10 g) {K₁ : Type} [Field K₁] [CharZero K₁]
    [Algebra X.K K₁] (𝒯 : TowerConstants X.K K₁ X.s) (hO : IsPolynomialRingsEqPred4 X 𝒯) (a : Fin X.s) (i : Fin X.m ⊕ Fin X.s) :
    𝒯.D a (algebraMap X.K K₁ (X.y i)) = 0 ∨ 𝒯.D a (algebraMap X.K K₁ (X.y i)) = 1 := by
  rcases i with i | i
  · exact Or.inl (𝒯.vertical a _ (hO.1 ▸ matrix_linear_mem_lem_932 X hX (X.j i)))
  · change 𝒯.D a (algebraMap X.K K₁ (X.T i)) = 0 ∨ 𝒯.D a (algebraMap X.K K₁ (X.T i)) = 1
    rw [← hO.2, 𝒯.dual]
    split_ifs <;> simp

end WittSubspaceNs1084

section Bounds

private theorem prime_exists_lem {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {g n N c γ : ℕ} (hn : n ≤ g) (hN : N ≤ G g) (hc : c ≤ G g)
    (hγ : γ ≤ g) : 4 * n * (g + 1) ≤ G^[4] g ∧
      4 * (g + 1) * (n * ((N + 1) * N) + G (n + N + c) + G g) ≤ G^[99] g ∧ 8 * (g + 1) * (G g * γ) ≤ G^[99] g := by
  have convexMeasureDef_642 : n ≤ G^[0] g := hn
  have g1 : g + 1 ≤ G^[1] g := hG.core_arithmetic_le_lem_36 g
  have matrix_eq_zero_lem_78 : 8 ≤ G^[2] g := le_trans (by norm_num) (hG.core_arithmetic_le_lem_2840 g)
  have hN1 : N ≤ G^[1] g := hN
  have hc1 : c ≤ G^[1] g := hc
  have val_fld_2938 : G g ≤ G^[1] g := le_rfl
  have core_arithmetic_eq_lem_7168 : 1 ≤ G^[1] g := by omega
  refine ⟨?_, ?_, ?_⟩
  · have h1 : 4 * n ≤ G^[3] g := hG.tensor_liouville_le_lem_8 (by omega : 4 ≤ G^[2] g) (hG.up convexMeasureDef_642 (by norm_num))
    exact hG.tensor_liouville_le_lem_8 h1 (hG.up g1 (by norm_num))
  · have a1 : N + 1 ≤ G^[2] g := hG.log_le_lem_14 hN1 core_arithmetic_eq_lem_7168
    have a2 : (N + 1) * N ≤ G^[3] g := hG.tensor_liouville_le_lem_8 a1 (hG.up hN1 (by norm_num))
    have a3 : n * ((N + 1) * N) ≤ G^[4] g := hG.tensor_liouville_le_lem_8 (hG.up convexMeasureDef_642 (by norm_num)) a2
    have mvpoly_poly_eq_lem_1986 : n + N ≤ G^[2] g := hG.log_le_lem_14 (hG.up convexMeasureDef_642 (by norm_num)) hN1
    have polynomial_rings_eq_lem_4406 : n + N + c ≤ G^[3] g := hG.log_le_lem_14 mvpoly_poly_eq_lem_1986 (hG.up hc1 (by norm_num))
    have s1 : n * ((N + 1) * N) + G (n + N + c) ≤ G^[5] g := hG.log_le_lem_14 a3 (hG.abelian_heights_le_lem_2 polynomial_rings_eq_lem_4406)
    have s2 : n * ((N + 1) * N) + G (n + N + c) + G g ≤ G^[6] g := hG.log_le_lem_14 s1 (hG.up val_fld_2938 (by norm_num))
    have f1 : 4 * (g + 1) ≤ G^[3] g := hG.tensor_liouville_le_lem_8 (by omega) (hG.up g1 (by norm_num))
    exact hG.up (hG.tensor_liouville_le_lem_8 (hG.up f1 (by norm_num)) s2) (by norm_num)
  · have e1 : 8 * (g + 1) ≤ G^[3] g := hG.tensor_liouville_le_lem_8 matrix_eq_zero_lem_78 (hG.up g1 (by norm_num))
    have e2 : G g * γ ≤ G^[2] g := hG.tensor_liouville_le_lem_8 val_fld_2938 (hG.up (hγ.trans (le_refl (G^[0] g))) (by norm_num))
    exact hG.up (hG.tensor_liouville_le_lem_8 e1 (hG.up e2 (by norm_num))) (by norm_num)

private theorem witt_subspace_le_lem_306 {g n N γ L Gg MatrixLinearNs1840 W : ℕ} {J m S : ℝ} (hn : 4 * n * (g + 1) ≤ L)
    (hc : 4 * (g + 1) * (n * ((N + 1) * N) + MatrixLinearNs1840 + Gg) ≤ W) (hγ : 8 * (g + 1) * (Gg * γ) ≤ W) (h_le_hyp_8676 : (W : ℝ) ≤ J)
    (hW : 0 < W) (hm : m ≤ ((N + 1) * N : ℕ)) (hS : W * S ≤ γ * (2 * J)) :
    n * (m + J / (L + 1)) + MatrixLinearNs1840 + Gg * (1 + S) ≤ J / (g + 1) := by
  have matrix_eq_zero_lem_168 : (0 : ℝ) ≤ J := le_trans (Nat.cast_nonneg _) h_le_hyp_8676
  have hg : (0 : ℝ) < g + 1 := by positivity
  have hL : (0 : ℝ) < L + 1 := by positivity
  have hW' : (0 : ℝ) < W := by exact_mod_cast hW
  rw [le_div_iff₀ hg]
  have hn' : (4 * n * (g + 1) : ℝ) ≤ L + 1 := by
    have : ((4 * n * (g + 1) : ℕ) : ℝ) ≤ L := by exact_mod_cast hn
    push_cast at this
    linarith
  have linear_recurrence_eq_lem_486 : n * (J / (L + 1)) * (g + 1) ≤ J / 4 := by
    have hx : 0 ≤ J / (L + 1) := div_nonneg matrix_eq_zero_lem_168 hL.le
    have hxL : J / (L + 1) * (L + 1) = J := div_mul_cancel₀ J hL.ne'
    nlinarith [mul_le_mul_of_nonneg_left hn' hx]
  have hc' : (4 * (g + 1) * (n * ((N + 1) * N) + MatrixLinearNs1840 + Gg) : ℝ) ≤ W := by exact_mod_cast hc
  have hm' : n * m ≤ n * ((N + 1) * N : ℝ) := by
    have := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) n)
    push_cast at this
    exact this
  have linear_recurrence_eq_lem_500 : (n * m + MatrixLinearNs1840 + Gg) * (g + 1) ≤ J / 4 := by nlinarith
  have hγ' : (8 * (g + 1) * (Gg * γ) : ℝ) ≤ W := by exact_mod_cast hγ
  have linear_recurrence_eq_lem_320 : Gg * S * (g + 1) ≤ J / 4 := by
    have h1 : W * (Gg * S * (g + 1)) ≤ W * (J / 4) := by
      have h2 : W * (Gg * S * (g + 1)) ≤ (Gg : ℝ) * (g + 1) * (γ * (2 * J)) := by
        have := mul_le_mul_of_nonneg_left hS (by positivity : (0 : ℝ) ≤ Gg * (g + 1))
        linarith
      nlinarith [mul_le_mul_of_nonneg_right hγ' matrix_eq_zero_lem_168]
    exact le_of_mul_le_mul_left h1 hW'
  nlinarith

end Bounds

theorem core_arithmetic_le_lem_2924 : PolynomialRingsNs336 := by
  classical
  intro h_step_hyp_44440 G G' hL hS hV hC hE hF hSB X g J K₁ _ _ _ 𝒯 K₀ μ _ _ _ ι x n deriv_sum_eq_of_coeff_lem B _ u h_eq_hyp_3882 hO hD hgen hcard hx hu hlj
    F _ _ z hz h_eq_hyp_6500 a b
  have hG : CoreArithmeticNs3170 G := hL.1
  obtain ⟨hX, -, g', hg', h_step_hyp_30148, -⟩ := id h_eq_hyp_3882
  have h_subset_hyp_160 := Field.Sized2.card_le hX
  have deep : ∀ k ≤ 96, X.IsMatrixLinearPropPred40 G (G^[k] g) J := fun k hk =>
    h_step_hyp_44440 G G' X g _ k J hG (hG.core_arithmetic_le_lem_262 k g) le_rfl (fun b _ => hL.le le_rfl (by omega)) h_eq_hyp_3882
  have h_le_hyp_13138 : g ≤ G g := (hG.core_arithmetic_le_lem_36 g).le
  have h_step_hyp_40434 : ∀ {k : ℕ}, 1 ≤ k → G g ≤ G^[k] g := fun hk => hG.core_arithmetic_le_lem_2330 (i := 1) hk le_rfl
  set Y := algebraMap X.K K₁ ∘ X.y with hY
  let E₁ := matrixLinearDef_172 X hX K₁
  obtain ⟨h_mem_hyp_2498, h_step_hyp_56674, -, -, -, -, -, h_step_hyp_12012, -⟩ := hS
  have h_step_hyp_6552 : ∀ {k : ℕ} (y : K₁), k ≤ 4 → AlgOfSize (G^[k] g) Y y → y ∈ z.A := fun y hk hy =>
    hz y (artin_galois_prop_lem_3028 (hL.le le_rfl (by omega)) hy)
  have h_step_hyp_484 : IsWittSubspaceMemPred14 (G g) Y z := fun y hy => hz y (artin_galois_prop_lem_3028 (hL.le (i := 1) le_rfl (by norm_num)) hy)
  have h_step_hyp_60190 : ∀ c, E₁.ConvexMeasureNs1988 (G g) fun i => 𝒯.D c (E₁.y i) := fun c =>
    matrix_linear_eq_lem_1858 E₁ (𝒯.D c) (by have := hG.core_arithmetic_le_lem_36 g; omega) (by simp only [E₁, matrixLinearDef_172]; omega) (matrix_linear_eq_zero_lem_1412 X hX 𝒯 hO c)
  have h_step_hyp_40540 : ∀ c y, AlgOfSize (G g) Y y → AlgOfSize (G^[2] g) Y (𝒯.D c y) := fun c y hy =>
    h_step_hyp_12012 E₁ (G g) (𝒯.D c) y (h_step_hyp_60190 c) hy
  obtain ⟨n', B', _, t, u', A, hn', hli, hA, hfr⟩ := hC X g K₁ 𝒯 K₀ μ ι x n deriv_sum_eq_of_coeff_lem B u hX hO hgen hcard hx hu hlj
  have h_le_hyp_3234 : n' ≤ g := by omega
  obtain ⟨Φ, N, val_fld_4070, h_dvd_hyp_186, h_step_hyp_39190, h_step_hyp_7622, matrix_linear_eq_lem_5150⟩ := hE X g K₁ 𝒯 hX hO
  obtain ⟨e, he, h_step_hyp_59630⟩ := hF X (IsPadicValLogPrimeLtPred N) Φ (G^[4] g) J (deep 4 (by norm_num))
    ⟨h_step_hyp_39190.1.trans (h_step_hyp_40434 (by norm_num)), fun f hf => artin_galois_prop_lem_3028 (h_step_hyp_40434 (by norm_num)) (h_step_hyp_39190.2 f hf)⟩ h_step_hyp_7622
  let E₀ := core_arithmetic_le_lem_3196 X hX
  have matrix_linear_le_lem_1950 : X.SchemesCurvesNs180 (G^[4] g) (G^[4] g) J := (hV X _ J).1 (deep 4 (by norm_num))
  have matrix_linear_le_lem_238 : X.SchemesCurvesNs180 (G^[3] g) (G (G^[3] g)) J :=
    ⟨(deep 3 (by norm_num)).1, (deep 3 (by norm_num)).2.1, by
      rw [← Function.iterate_succ_apply' G 3 g]; exact matrix_linear_le_lem_1950.2.2.1, by
      rw [← Function.iterate_succ_apply' G 3 g]; exact matrix_linear_le_lem_1950.2.2.2⟩
  have h_step_hyp_5730 : ∀ c, E₀.ConvexMeasureNs1988 (G g) fun i => X.D c (E₀.y i) := fun c =>
    matrix_linear_eq_lem_1858 E₀ (X.D c) (by have := hG.core_arithmetic_le_lem_36 g; omega) (by simp only [E₀, core_arithmetic_le_lem_3196]; omega) (matrix_linear_eq_zero_lem_354 X hX c)
  have h_mem_hyp_3068 : ∀ f ∈ Φ, ∀ c, AlgOfSize (G^[3] g) X.y (X.D c f / f) := fun f hf c => by
    have h1 : AlgOfSize (G g) E₀.y f := h_step_hyp_39190.2 f hf
    have h2 := h_step_hyp_12012 E₀ (G g) (X.D c) f (h_step_hyp_5730 c) h1
    have h3 := (h_mem_hyp_2498 E₀ (G g) f f h1 h1).2.2.2.1
    rw [div_eq_mul_inv]
    exact (h_mem_hyp_2498 E₀ (G (G g)) _ _ h2 h3).2.1
  have matrix_linear_mem_lem_2454 : ∀ f ∈ Φ, f ∈ X.z.A := fun f hf =>
    matrix_linear_le_lem_1950.2.2.2 f (artin_galois_prop_lem_3028 (h_step_hyp_40434 (by norm_num)) (h_step_hyp_39190.2 f hf))
  have h_mem_hyp_1402 : ∀ f ∈ Φ, ∀ c, X.D c f / f ∈ X.z.A := fun f hf c =>
    matrix_linear_le_lem_1950.2.2.2 _ (artin_galois_prop_lem_3028 (hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl) (h_mem_hyp_3068 f hf c))
  have core_arithmetic_eq_zero_lem_46 : ∀ φ : Φ, X.z.val φ ≠ 0 := fun φ =>
    ((hV X _ J).2 matrix_linear_le_lem_238 φ (artin_galois_prop_lem_3028 (h_step_hyp_40434 (by norm_num)) (h_step_hyp_39190.2 φ φ.2))).1 (h_step_hyp_7622 φ φ.2)
  have hzf : ∀ f ∈ Φ, z.val (algebraMap X.K K₁ f) = (X.z.val f : F) := fun f hf => h_eq_hyp_6500 f (matrix_linear_mem_lem_2454 f hf)
  have h_norm_sum_le_hyp_2 : ∀ f ∈ Φ, ∀ c, z.val (𝒯.D c (algebraMap X.K K₁ f) / algebraMap X.K K₁ f) =
      (X.z.val (X.D c f / f) : F) := fun f hf c => by
    rw [hD, ← map_div₀]
    exact h_eq_hyp_6500 _ (h_mem_hyp_1402 f hf c)
  have h_step_hyp_16400 : ∀ β k, AlgOfSize (G g) Y (u' β k) := fun β k => artin_galois_prop_lem_3028 h_le_hyp_13138 ((hA β).2 k).2.1
  have h_step_hyp_40904 : ∀ β k, AlgOfSize (G g) Y (u' β k)⁻¹ := fun β k =>
    (h_mem_hyp_2498 E₁ g _ _ ((hA β).2 k).2.1 ((hA β).2 k).2.1).2.2.2.1
  have h_step_hyp_12108 : ∀ β l k, AlgOfSize (G g) Y (A β l k) := fun β l k => ((hA β).2 k).2.2.1 l
  have h_sum_le_hyp_20 : ∀ β, AlgOfSize (G^[2] g) Y (A β).det := fun β =>
    (h_step_hyp_56674 E₁ (G g) (Fin n')).2 (A β) (by rw [Fintype.card_fin]; omega) fun l k => h_step_hyp_12108 β l k
  have h_step_hyp_42706 : ∀ β, AlgOfSize (G^[3] g) Y (A β).det⁻¹ := fun β => (h_mem_hyp_2498 E₁ _ _ _ (h_sum_le_hyp_20 β) (h_sum_le_hyp_20 β)).2.2.2.1
  let PolynomialRingsNs280 : Matrix (Fin X.s) (Fin n') K₁ := fun c l => 𝒯.D c (ι (x (t l)))
  have h_step_hyp_24056 : ∀ c l, AlgOfSize (G^[2] g) Y (PolynomialRingsNs280 c l) := fun c l => h_step_hyp_40540 c _ (artin_galois_prop_lem_3028 h_le_hyp_13138 (hx (t l)))
  obtain ⟨I₀, hI₀⟩ := det_ne_zero_of_lin_indep_matrix_lem_2 PolynomialRingsNs280 (matrix_linear_eq_zero_of_lin_indep_matrix_lem_2 hli)
  have hδ : AlgOfSize (G^[3] g) Y (PolynomialRingsNs280.submatrix I₀ id).det :=
    (h_step_hyp_56674 E₁ (G^[2] g) (Fin n')).2 _ (by rw [Fintype.card_fin]; have := hG.core_arithmetic_le_lem_262 2 g; omega)
      fun i j => h_step_hyp_24056 _ _
  have h_step_hyp_21936 : AlgOfSize (G^[4] g) Y (PolynomialRingsNs280.submatrix I₀ id).det⁻¹ := (h_mem_hyp_2498 E₁ _ _ _ hδ hδ).2.2.2.1
  have h_iff_hyp_24 : ∀ β l k, A β l k ∈ z.A := fun β l k => h_step_hyp_6552 (k := 1) _ (by norm_num) (h_step_hyp_12108 β l k)
  have h_mem_hyp_2570 : ∀ c l, PolynomialRingsNs280 c l ∈ z.A := fun c l => h_step_hyp_6552 _ (by norm_num) (h_step_hyp_24056 c l)
  let CombinatoricsGraphNs140 : Matrix (Fin X.s) (Fin n') F := PolynomialRingsNs280.map z.val
  have hDz : (CombinatoricsGraphNs140.submatrix I₀ id).det ≠ 0 := by
    have h := det_mem_of_matrix_lem_30 z (PolynomialRingsNs280.submatrix I₀ id) fun i j => h_mem_hyp_2570 _ _
    rw [show CombinatoricsGraphNs140.submatrix I₀ id = (PolynomialRingsNs280.submatrix I₀ id).map z.val from rfl, ← h]
    exact polynomial_rings_ne_zero_lem_4 z hI₀ (h_step_hyp_6552 _ (by norm_num) hδ) (h_step_hyp_6552 _ le_rfl h_step_hyp_21936)
  let IsArtinGaloisLtPred82 : Matrix (Fin X.s) (Fin X.s) F := (Rat.castHom F).mapMatrix e
  have heF : IsArtinGaloisLtPred82.det ≠ 0 := by
    rw [← RingHom.map_det]
    exact (map_ne_zero _).2 he
  let M := IsArtinGaloisLtPred82 * CombinatoricsGraphNs140
  have hM : ∀ v, M *ᵥ v = 0 → v = 0 := fun v core_arithmetic_eq_lem_15176 =>
    matrix_linear_eq_zero_of_matrix_det_lem_12 hDz v
      (Matrix.eq_zero_of_mulVec_eq_zero heF (by rw [Matrix.mulVec_mulVec]; exact core_arithmetic_eq_lem_15176))
  obtain ⟨I, hI⟩ := det_ne_zero_of_lin_indep_matrix_lem_2 M hM
  let ℓ : B' → Matrix (Fin n') (Fin n') F := fun β i k => ∑ c, IsArtinGaloisLtPred82 (I i) c * z.val (𝒯.D c (u' β k) / u' β k)
  have hℓ : ∀ β, ℓ β = M.submatrix I id * (A β).map z.val := by
    intro β
    ext i k
    have core_arithmetic_eq_lem_15176 : ∀ c, z.val (𝒯.D c (u' β k) / u' β k) = ∑ l, CombinatoricsGraphNs140 c l * z.val (A β l k) := by
      intro c
      rw [((hA β).2 k).2.2.2 c, sum_mem_lem_4 z _ _ fun l _ => z.A.mul_mem (h_mem_hyp_2570 c l) (h_iff_hyp_24 β l k)]
      exact Finset.sum_congr rfl fun l _ => artin_galois_mem_lem_24 z (h_mem_hyp_2570 c l) (h_iff_hyp_24 β l k)
    simp only [ℓ, M, core_arithmetic_eq_lem_15176, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.map_apply, id, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun c _ => by ring
  have h_step_hyp_59400 : ∀ β, (ℓ β).det = (M.submatrix I id).det * z.val (A β).det := fun β => by
    rw [hℓ, Matrix.det_mul, det_mem_of_matrix_lem_30 z (A β) (h_iff_hyp_24 β)]
  have h_le_hyp_1510 : ∀ β k, ArtinGaloisNs134 N (z.val (u' β k)) (fun i => ℓ β i k) (fun φ : Φ => ((X.z.val φ : ℚ) : F))
      fun (φ : Φ) i => (((e *ᵥ X.row X.D φ) (I i) : ℚ) : F) := by
    intro β k
    have hx' := matrix_linear_eq_lem_5150 F z h_step_hyp_484 (u' β k) ((hA β).2 k).2.1
    have hf : (fun φ : Φ => z.val (algebraMap X.K K₁ φ)) = fun φ : Φ => ((X.z.val φ : ℚ) : F) :=
      funext fun φ => hzf φ φ.2
    have hm : (fun (φ : Φ) c => z.val (𝒯.D c (algebraMap X.K K₁ φ) / algebraMap X.K K₁ φ)) =
        fun (φ : Φ) c => ((X.z.val (X.D c φ / φ) : ℚ) : F) := funext fun φ => funext fun c => h_norm_sum_le_hyp_2 φ φ.2 c
    rw [hf, hm] at hx'
    refine matrix_linear_prop_of_sum_lem_30 hx' (fun i c => IsArtinGaloisLtPred82 (I i) c) (fun i => rfl) fun φ i => ?_
    simp only [Matrix.mulVec, dotProduct, ComplexAnalyticNs64.row, IsArtinGaloisLtPred82, RingHom.mapMatrix_apply, Matrix.map_apply, Rat.cast_sum,
      Rat.cast_mul, Rat.coe_castHom]
  obtain ⟨a', b', h1⟩ := hfr F z h_step_hyp_484 a b
  have hsum := hSB n' N F B' Φ (fun β => z.val (A β).det) (fun β k => z.val (u' β k)) ℓ (M.submatrix I id).det
    (fun φ => X.z.val φ) (fun φ i => (e *ᵥ X.row X.D φ) (I i)) (IsPadicValLogPrimeLtPred N)
    (mass_2 (IsPadicValLogPrimeLtPred N) + J / ((G^[4] g : ℕ) + 1)) val_fld_4070 hI
    (fun β => ⟨polynomial_rings_ne_zero_lem_4 z (hA β).1 (h_step_hyp_6552 _ (by norm_num) (h_sum_le_hyp_20 β)) (h_step_hyp_6552 _ (by norm_num) (h_step_hyp_42706 β)),
      fun k => polynomial_rings_ne_zero_lem_4 z ((hA β).2 k).1 (h_step_hyp_6552 (k := 1) _ (by norm_num) (h_step_hyp_16400 β k))
        (h_step_hyp_6552 (k := 1) _ (by norm_num) (h_step_hyp_40904 β k)), (h_step_hyp_59400 β).symm⟩)
    core_arithmetic_eq_zero_lem_46 (matrix_linear_le_of_prime_lem_16 val_fld_4070) (polynomial_rings_eq_of_prime_lem_42 h_step_hyp_59630 I) h_le_hyp_1510 a' b'
  rw [Fintype.card_coe] at hsum
  have hS' : (G' g' : ℝ) * ∑ k, ht (z.val (algebraMap X.K K₁ (X.c k))) ≤ card X.γ * (2 * J) := by
    rw [Finset.mul_sum]
    calc ∑ k, (G' g' : ℝ) * ht (z.val (algebraMap X.K K₁ (X.c k))) ≤ ∑ _k : X.γ, 2 * J :=
          Finset.sum_le_sum fun k _ => by
            rw [h_eq_hyp_6500 _ (X.mem.1 k)]
            have := h_step_hyp_30148.2 k
            nlinarith [matrix_linear_le_lem_234 (F := F) (X.z.val (X.c k)), (Nat.cast_nonneg (α := ℝ) (G' g'))]
      _ = card X.γ * (2 * J) := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  obtain ⟨matrix_linear_iff_lem_902, h_step_hyp_16296, norm_abs_le_lem_8⟩ := prime_exists_lem hG h_le_hyp_3234 h_dvd_hyp_186 h_step_hyp_39190.1 (show card X.γ ≤ g by omega)
  have hW : G^[99] g ≤ G' g' := (hG.core_arithmetic_le_lem_2330 le_rfl hg').trans (hL.2 g')
  have h_eq_hyp_5340 : 0 < G' g' := by have := hG.artin_galois_le_lem_3310 99 g; omega
  have key := witt_subspace_le_lem_306 matrix_linear_iff_lem_902 (h_step_hyp_16296.trans hW) (norm_abs_le_lem_8.trans hW) h_step_hyp_30148.1 h_eq_hyp_5340 (log_le_lem_1268 N) hS'
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have linear_recurrence_eq_lem_486 := mul_le_mul_of_nonneg_left key hd
  have linear_recurrence_eq_lem_500 : (finrank ℚ F : ℝ) * (n' * (mass_2 (IsPadicValLogPrimeLtPred N) + J / ((G^[4] g : ℕ) + 1)) + G (n' + N + Φ.card)) +
      finrank ℚ F * (G g * (1 + ∑ k, ht (z.val (algebraMap X.K K₁ (X.c k))))) =
      finrank ℚ F * (n' * (mass_2 (IsPadicValLogPrimeLtPred N) + J / ((G^[4] g : ℕ) + 1)) + G (n' + N + Φ.card) +
        G g * (1 + ∑ k, ht (z.val (algebraMap X.K K₁ (X.c k))))) := by ring
  linarith

end Arithmetic2.V.MatrixLinearNs768.TensorLiouvilleTellNs
