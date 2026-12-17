module
public import Proofs.NumberField.NumberFieldPlaceDerivation
public import Proofs.General.AuxLeLemmas21
public import Proofs.MvPolynomial.MvpolyFinsetCoeff19
public import Proofs.NumberField.NumberFieldPlaceFinrankLt5

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1934.aux_sym_340
open aux_sym_4157 NumberField Module Matrix aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.Field aux_sym_5167.V.aux_sym_6479.aux_sym_340 aux_sym_5167.V.AuxNs1934.AuxNs228
open Fintype (card)

section Values
variable {K L : Type} [Field K] [Field L] (z : AuxStruct13 K L)

private theorem aux_sym_6400 {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by
  simp [AuxStruct13.val, h]

private theorem aux_lem_585 {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a * b) = z.val a * z.val b := by
  rw [aux_sym_6400 z (z.A.mul_mem ha hb), aux_sym_6400 z ha, aux_sym_6400 z hb, ← map_mul]
  rfl

private theorem aux_lem_530 {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a + b) = z.val a + z.val b := by
  rw [aux_sym_6400 z (z.A.add_mem ha hb), aux_sym_6400 z ha, aux_sym_6400 z hb, ← map_add]
  rfl

private theorem sum_lem_4 {ι : Type} (s : Finset ι) (f : ι → K) (h : ∀ i ∈ s, f i ∈ z.A) :
    z.val (∑ i ∈ s, f i) = ∑ i ∈ s, z.val (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, aux_sym_6400 z z.A.zero_mem]
    exact map_zero z.φ
  | insert a s ha ih =>
    have hs : ∑ i ∈ s, f i ∈ z.A := z.A.sum_mem fun i hi => h i (Finset.mem_insert_of_mem hi)
    have aux_sym_8343 : f a ∈ z.A := h a (Finset.mem_insert_self a s)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, aux_lem_530 z aux_sym_8343 hs, ih fun i hi => h i (Finset.mem_insert_of_mem hi)]

private theorem det_eq_of_matrix_lem_29 {n : Type} [Fintype n] [DecidableEq n] (M : Matrix n n K) (h : ∀ i j, M i j ∈ z.A) :
    z.val M.det = (M.map z.val).det := by
  let M' : Matrix n n z.A := fun i j => ⟨M i j, h i j⟩
  have aux_sym_6395 : M.det = ((M'.det : z.A) : K) := by
    rw [show ((M'.det : z.A) : K) = z.A.subtype M'.det from rfl, RingHom.map_det]
    rfl
  have hmem : M.det ∈ z.A := aux_sym_6395 ▸ SetLike.coe_mem _
  rw [aux_sym_6400 z hmem, show (⟨M.det, hmem⟩ : z.A) = M'.det from Subtype.ext aux_sym_6395, RingHom.map_det]
  congr 1
  ext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.map_apply, aux_sym_6400 z (h i j)]

private theorem aux_lem_253 {a : K} (h0 : a ≠ 0) (ha : a ∈ z.A) (hi : a⁻¹ ∈ z.A) : z.val a ≠ 0 := by
  intro h
  have h1 := aux_lem_585 z ha hi
  rw [mul_inv_cancel₀ h0, h, zero_mul, aux_sym_6400 z z.A.one_mem] at h1
  exact one_ne_zero ((map_one z.φ).symm.trans h1)

end Values

section AuxNs6858

private theorem aux_sym_10705 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {e e' : ℕ} (h : e ≤ e')
    (hx : aux_sym_9536 e y x) : aux_sym_9536 e' y x := by
  obtain ⟨H, hH, ⟨h1, h2⟩, h3⟩ := hx
  exact ⟨H, hH, ⟨h1.trans h, h2.trans (Nat.pow_le_pow_right two_pos h)⟩, h3⟩

private theorem aux_lem_27106 {A B τ : Type} [CommRing A] [CommRing B] (f : A →+* B) {e : ℕ} {y : τ → A} {x : A}
    (h : aux_sym_9536 e y x) : aux_sym_9536 e (f ∘ y) (f x) := by
  obtain ⟨H, hH, hb, he⟩ := h
  refine ⟨H, hH, hb, ?_⟩
  have h_step_55675 : (fun o : Option τ => o.elim (f x) (f ∘ y)) = fun o => f.toIntAlgHom (o.elim x y) := by
    funext o; cases o <;> rfl
  rw [h_step_55675, ← MvPolynomial.comp_aeval_apply, he, map_zero]

private theorem aux_lem_670 {τ K : Type} [Field K] (y : τ → K) {a : K} (ha : a = 0 ∨ a = 1) :
    aux_sym_9536 1 y a := by
  rcases ha with rfl | rfl
  · simpa using (AuxNs32.aux_lem_12957 y 0 0).2.2 0 (by simp)
  · simpa using (AuxNs32.aux_lem_12957 y 0 0).2.2 1 (by simp)

private theorem of_derivation_card_lem (E : AuxNs1828) (D : Derivation ℚ E.K E.K) {e : ℕ} (he : 1 ≤ e) (hc : card E.τ ≤ e)
    (hD : ∀ i, D (E.y i) = 0 ∨ D (E.y i) = 1) : E.AuxStruct302 e fun i => D (E.y i) :=
  ⟨hc, hc, fun i => aux_sym_10705 he (aux_lem_670 E.y (hD i))⟩

end AuxNs6858

section Linear

private theorem of_sum_lem_17 {F Φ σ τ : Type} [Field F] [Fintype Φ] [Fintype σ] {ℓ : σ → F} {m : Φ → σ → F}
    {Q : Φ → F → Prop} (h : sumDef_226 ℓ m Q) (E : τ → σ → F) {aux_sym_3989 : τ → F} {m' : Φ → τ → F}
    (hℓ : ∀ a, aux_sym_3989 a = ∑ b, E a b * ℓ b) (hm : ∀ φ a, m' φ a = ∑ b, E a b * m φ b) : sumDef_226 aux_sym_3989 m' Q := by
  obtain ⟨γ, hγ, hQ⟩ := h
  refine ⟨γ, fun a => ?_, hQ⟩
  simp only [hℓ, hγ, hm, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

private theorem of_number_field_sum_lem {F Φ σ τ : Type} [Field F] [NumberField F] [Fintype Φ] [Fintype σ] {N : ℕ} {x : F}
    {ℓ : σ → F} {f : Φ → F} {m : Φ → σ → F} (h : AuxNs562 N x ℓ f m) (E : τ → σ → F) {aux_sym_3989 : τ → F}
    {m' : Φ → τ → F} (hℓ : ∀ a, aux_sym_3989 a = ∑ b, E a b * ℓ b) (hm : ∀ φ a, m' φ a = ∑ b, E a b * m φ b) :
    AuxNs562 N x aux_sym_3989 f m' :=
  ⟨fun v => of_sum_lem_17 (h.1 v) E hℓ hm, fun w => of_sum_lem_17 (h.2 w) E hℓ hm⟩

private theorem of_finset_lem_274 {Φ σ τ : Type} {E : Finset Nat.Primes} {Λ : ℝ} {f : Φ → ℚ} {m : Φ → σ → ℚ}
    (h : auxDef_7966 E Λ f m) (I : τ → σ) : auxDef_7966 E Λ f fun φ a => m φ (I a) := by
  refine ⟨fun φ a => h.1 φ (I a), fun q => ?_⟩
  obtain ⟨ρ, hρ, h_step_10759, hm⟩ := h.2 q
  exact ⟨ρ ∘ I, fun hq => by rw [hρ hq]; rfl, fun a => h_step_10759 (I a), fun φ a => hm φ (I a)⟩

private theorem det_ne_zero_of_matrix_lem_3 {L : Type} [Field L] {s n : ℕ} (M : Matrix (Fin s) (Fin n) L)
    (hM : ∀ g, M *ᵥ g = 0 → g = 0) : ∃ I : Fin n → Fin s, (M.submatrix I id).det ≠ 0 := by
  classical
  have hcols : LinearIndependent L M.col := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have aux_sym_6647 : M *ᵥ g = 0 := by
      rw [← hg]
      ext b
      simp [Matrix.mulVec, dotProduct, Finset.sum_apply, Matrix.col, mul_comm]
    exact congrFun (hM g aux_sym_6647)
  have hrank : M.rank = n := by
    rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hcols, Fintype.card_fin]
  obtain ⟨κ, a, ha, h_step_26873, hind⟩ := exists_linearIndependent' L M.row
  have : Finite κ := Finite.of_injective a ha
  let := Fintype.ofFinite κ
  have hcard : Fintype.card κ = n := by
    rw [← finrank_span_eq_card hind, h_step_26873, ← Matrix.rank_eq_finrank_span_row, hrank]
  let σ : Fin n ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨a ∘ σ, ?_⟩
  have hli : LinearIndependent L (M.submatrix (a ∘ σ) id).row := hind.comp σ σ.injective
  rw [Matrix.linearIndependent_rows_iff_isUnit, Matrix.isUnit_iff_isUnit_det] at hli
  exact hli.ne_zero

private theorem eq_zero_of_matrix_det_lem_14 {L : Type} [Field L] {s n : ℕ} {M : Matrix (Fin s) (Fin n) L}
    {I : Fin n → Fin s} (hI : (M.submatrix I id).det ≠ 0) (g : Fin n → L) (hg : M *ᵥ g = 0) : g = 0 := by
  refine Matrix.eq_zero_of_mulVec_eq_zero hI ?_
  ext a
  have := congrFun hg (I a)
  simpa [Matrix.mulVec, dotProduct] using this

private theorem eq_zero_of_matrix_lin_indep_lem {L : Type} [Field L] {s n : ℕ} {M : Matrix (Fin s) (Fin n) L}
    (h : LinearIndependent L fun l b => M b l) (g : Fin n → L) (hg : M *ᵥ g = 0) : g = 0 := by
  rw [Fintype.linearIndependent_iff] at h
  funext l
  refine h g ?_ l
  rw [← hg]
  ext b
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

end Linear

section AuxNs4519

private theorem aux_le_lem_967 {F : Type} [Field F] [NumberField F] (q : ℚ) : ht (q : F) ≤ 2 * ht q := by
  have hq : (q : F) = (q.num : F) * ((q.den : ℤ) : F)⁻¹ := by
    rw [Int.cast_natCast, ← div_eq_mul_inv, Rat.cast_def]
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr finrank_pos
  have h1 : ht (q : F) ≤ ht (q.num : F) + ht ((q.den : ℤ) : F) := by
    simp only [ht]
    rw [hq, ← add_div]
    refine div_le_div_of_nonneg_right ((Height.logHeight₁_mul_le _ _).trans ?_) hd.le
    rw [Height.logHeight₁_inv]
  rw [AuxNs3019.log_lem_44, AuxNs3019.log_lem_44] at h1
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

private def primeFinsetDef_19 (N : ℕ) : Finset Nat.Primes := (Finset.range (N + 1)).subtype Nat.Prime

private theorem aux_mem_lem_866 {N : ℕ} (hN : 0 < N) (q : Nat.Primes) (hq : (q : ℕ) ∣ N) : q ∈ primeFinsetDef_19 N :=
  Finset.mem_subtype.2 (Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_of_dvd hN hq)))

private theorem aux_le_lem_8215 (N : ℕ) : aux_sym_127 (primeFinsetDef_19 N) ≤ ((N + 1) * N : ℕ) := by
  unfold aux_sym_127
  have hq : ∀ q ∈ primeFinsetDef_19 N, Real.log (q : ℕ) ≤ N := fun q hq => by
    have h1 : (q : ℕ) ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_subtype.1 hq))
    have h2 : (0 : ℝ) < (q : ℕ) := by exact_mod_cast q.2.pos
    have h3 : ((q : ℕ) : ℝ) ≤ N := by exact_mod_cast h1
    linarith [Real.log_le_sub_one_of_pos h2]
  have hc : (primeFinsetDef_19 N).card ≤ N + 1 := by
    exact (Finset.card_subtype Nat.Prime (Finset.range (N + 1))).trans_le
      ((Finset.card_filter_le _ _).trans (Finset.card_range _).le)
  calc ∑ q ∈ primeFinsetDef_19 N, Real.log (q : ℕ) ≤ ∑ _q ∈ primeFinsetDef_19 N, (N : ℝ) := Finset.sum_le_sum hq
    _ = (primeFinsetDef_19 N).card * N := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((N + 1) * N : ℕ) := by
      push_cast
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (Nat.cast_nonneg _)

end AuxNs4519

section AuxNs6103

private def aux_decl_698 (X : AuxStruct121) {g : ℕ} (hX : X.AuxNs32 g) : AuxNs1828 :=
  { K := X.K, τ := Fin X.m ⊕ Fin X.s, y := X.y, indep := Field.AuxNs302.indep hX }

private def algHomDef_31 (X : AuxStruct121) {g : ℕ} (hX : X.AuxNs32 g) (K₁ : Type) [Field K₁] [CharZero K₁] [Algebra X.K K₁] :
    AuxNs1828 :=
  { K := K₁, τ := Fin X.m ⊕ Fin X.s, y := algebraMap X.K K₁ ∘ X.y,
    indep := (Field.AuxNs302.indep hX).map' (f := (algebraMap X.K K₁).toRatAlgHom) (algebraMap X.K K₁).injective }

private theorem aux_sym_3826 (X : AuxStruct121) {g : ℕ} (hX : X.AuxNs32 g) (k : X.γ) : X.c k ∈ X.κ := by
  rw [Field.AuxNs302.base hX]
  exact IntermediateField.subset_adjoin ℚ _ ⟨k, rfl⟩

private theorem aux_eq_zero_lem_517 (X : AuxStruct121) {g : ℕ} (hX : X.AuxNs32 g) (a : Fin X.s) (i : Fin X.m ⊕ Fin X.s) :
    X.D a (X.y i) = 0 ∨ X.D a (X.y i) = 1 := by
  rcases i with i | i
  · exact Or.inl (X.vertical a _ (aux_sym_3826 X hX (X.j i)))
  · change X.D a (X.T i) = 0 ∨ X.D a (X.T i) = 1
    rw [X.dual]
    split_ifs <;> simp

private theorem alg_hom_eq_zero_lem_30 (X : AuxStruct121) {g : ℕ} (hX : X.AuxNs32 g) {K₁ : Type} [Field K₁] [CharZero K₁]
    [Algebra X.K K₁] (𝒯 : AuxStruct14 X.K K₁ X.s) (hO : aux_decl_277 X 𝒯) (a : Fin X.s) (i : Fin X.m ⊕ Fin X.s) :
    𝒯.D a (algebraMap X.K K₁ (X.y i)) = 0 ∨ 𝒯.D a (algebraMap X.K K₁ (X.y i)) = 1 := by
  rcases i with i | i
  · exact Or.inl (𝒯.vertical a _ (hO.1 ▸ aux_sym_3826 X hX (X.j i)))
  · change 𝒯.D a (algebraMap X.K K₁ (X.T i)) = 0 ∨ 𝒯.D a (algebraMap X.K K₁ (X.T i)) = 1
    rw [← hO.2, 𝒯.dual]
    split_ifs <;> simp

end AuxNs6103

section Bounds

private theorem aux_lem_11 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {g n N c γ : ℕ} (hn : n ≤ g) (hN : N ≤ G g) (hc : c ≤ G g)
    (hγ : γ ≤ g) : 4 * n * (g + 1) ≤ G^[4] g ∧
      4 * (g + 1) * (n * ((N + 1) * N) + G (n + N + c) + G g) ≤ G^[99] g ∧ 8 * (g + 1) * (G g * γ) ≤ G^[99] g := by
  have aux_sym_7933 : n ≤ G^[0] g := hn
  have g1 : g + 1 ≤ G^[1] g := hG.aux_sym_117 g
  have aux_sym_2761 : 8 ≤ G^[2] g := le_trans (by norm_num) (hG.aux_le_lem_4309 g)
  have hN1 : N ≤ G^[1] g := hN
  have hc1 : c ≤ G^[1] g := hc
  have aux_sym_4939 : G g ≤ G^[1] g := le_rfl
  have aux_sym_3211 : 1 ≤ G^[1] g := by omega
  refine ⟨?_, ?_, ?_⟩
  · have h1 : 4 * n ≤ G^[3] g := hG.aux_sym_351 (by omega : 4 ≤ G^[2] g) (hG.up aux_sym_7933 (by norm_num))
    exact hG.aux_sym_351 h1 (hG.up g1 (by norm_num))
  · have a1 : N + 1 ≤ G^[2] g := hG.aux_sym_266 hN1 aux_sym_3211
    have a2 : (N + 1) * N ≤ G^[3] g := hG.aux_sym_351 a1 (hG.up hN1 (by norm_num))
    have a3 : n * ((N + 1) * N) ≤ G^[4] g := hG.aux_sym_351 (hG.up aux_sym_7933 (by norm_num)) a2
    have aux_sym_8407 : n + N ≤ G^[2] g := hG.aux_sym_266 (hG.up aux_sym_7933 (by norm_num)) hN1
    have aux_sym_6691 : n + N + c ≤ G^[3] g := hG.aux_sym_266 aux_sym_8407 (hG.up hc1 (by norm_num))
    have s1 : n * ((N + 1) * N) + G (n + N + c) ≤ G^[5] g := hG.aux_sym_266 a3 (hG.aux_le_lem_6 aux_sym_6691)
    have s2 : n * ((N + 1) * N) + G (n + N + c) + G g ≤ G^[6] g := hG.aux_sym_266 s1 (hG.up aux_sym_4939 (by norm_num))
    have f1 : 4 * (g + 1) ≤ G^[3] g := hG.aux_sym_351 (by omega) (hG.up g1 (by norm_num))
    exact hG.up (hG.aux_sym_351 (hG.up f1 (by norm_num)) s2) (by norm_num)
  · have e1 : 8 * (g + 1) ≤ G^[3] g := hG.aux_sym_351 aux_sym_2761 (hG.up g1 (by norm_num))
    have e2 : G g * γ ≤ G^[2] g := hG.aux_sym_351 aux_sym_4939 (hG.up (hγ.trans (le_refl (G^[0] g))) (by norm_num))
    exact hG.up (hG.aux_sym_351 e1 (hG.up e2 (by norm_num))) (by norm_num)

private theorem aux_sym_2842 {g n N γ L Gg aux_sym_7279 W : ℕ} {J m S : ℝ} (hn : 4 * n * (g + 1) ≤ L)
    (hc : 4 * (g + 1) * (n * ((N + 1) * N) + aux_sym_7279 + Gg) ≤ W) (hγ : 8 * (g + 1) * (Gg * γ) ≤ W) (h_step_31047 : (W : ℝ) ≤ J)
    (hW : 0 < W) (hm : m ≤ ((N + 1) * N : ℕ)) (hS : W * S ≤ γ * (2 * J)) :
    n * (m + J / (L + 1)) + aux_sym_7279 + Gg * (1 + S) ≤ J / (g + 1) := by
  have aux_sym_5952 : (0 : ℝ) ≤ J := le_trans (Nat.cast_nonneg _) h_step_31047
  have hg : (0 : ℝ) < g + 1 := by positivity
  have hL : (0 : ℝ) < L + 1 := by positivity
  have hW' : (0 : ℝ) < W := by exact_mod_cast hW
  rw [le_div_iff₀ hg]
  have hn' : (4 * n * (g + 1) : ℝ) ≤ L + 1 := by
    have : ((4 * n * (g + 1) : ℕ) : ℝ) ≤ L := by exact_mod_cast hn
    push_cast at this
    linarith
  have aux_sym_5336 : n * (J / (L + 1)) * (g + 1) ≤ J / 4 := by
    have hx : 0 ≤ J / (L + 1) := div_nonneg aux_sym_5952 hL.le
    have hxL : J / (L + 1) * (L + 1) = J := div_mul_cancel₀ J hL.ne'
    nlinarith [mul_le_mul_of_nonneg_left hn' hx]
  have hc' : (4 * (g + 1) * (n * ((N + 1) * N) + aux_sym_7279 + Gg) : ℝ) ≤ W := by exact_mod_cast hc
  have hm' : n * m ≤ n * ((N + 1) * N : ℝ) := by
    have := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) n)
    push_cast at this
    exact this
  have aux_sym_5555 : (n * m + aux_sym_7279 + Gg) * (g + 1) ≤ J / 4 := by nlinarith
  have hγ' : (8 * (g + 1) * (Gg * γ) : ℝ) ≤ W := by exact_mod_cast hγ
  have aux_sym_3657 : Gg * S * (g + 1) ≤ J / 4 := by
    have h1 : W * (Gg * S * (g + 1)) ≤ W * (J / 4) := by
      have h2 : W * (Gg * S * (g + 1)) ≤ (Gg : ℝ) * (g + 1) * (γ * (2 * J)) := by
        have := mul_le_mul_of_nonneg_left hS (by positivity : (0 : ℝ) ≤ Gg * (g + 1))
        linarith
      nlinarith [mul_le_mul_of_nonneg_right hγ' aux_sym_5952]
    exact le_of_mul_le_mul_left h1 hW'
  nlinarith

end Bounds

theorem aux_sym_4853 : AuxNs1088 := by
  classical
  intro h_step_39252 G G' hL hS hV hC hE hF hSB X g J K₁ _ _ _ 𝒯 K₀ μ _ _ _ ι x n aux_sym_1508 B _ u h_step_21980 hO hD hgen hcard hx hu hlj
    F _ _ z hz h_step_37400 a b
  have hG : aux_sym_8606 G := hL.1
  obtain ⟨hX, -, g', hg', h_step_26619, -⟩ := id h_step_21980
  have h_step_31711 := Field.AuxNs302.card_le hX
  have deep : ∀ k ≤ 96, X.aux_decl_607 G (G^[k] g) J := fun k hk =>
    h_step_39252 G G' X g _ k J hG (hG.aux_sym_582 k g) le_rfl (fun b _ => hL.le le_rfl (by omega)) h_step_21980
  have h_step_47354 : g ≤ G g := (hG.aux_sym_117 g).le
  have h_step_35702 : ∀ {k : ℕ}, 1 ≤ k → G g ≤ G^[k] g := fun hk => hG.aux_sym_3857 (i := 1) hk le_rfl
  set Y := algebraMap X.K K₁ ∘ X.y with hY
  let E₁ := algHomDef_31 X hX K₁
  obtain ⟨h_step_32240, h_step_50180, -, -, -, -, -, h_step_10585, -⟩ := hS
  have h_step_5719 : ∀ {k : ℕ} (y : K₁), k ≤ 4 → aux_sym_9536 (G^[k] g) Y y → y ∈ z.A := fun y hk hy =>
    hz y (aux_sym_10705 (hL.le le_rfl (by omega)) hy)
  have h_step_391 : auxDef_12161 (G g) Y z := fun y hy => hz y (aux_sym_10705 (hL.le (i := 1) le_rfl (by norm_num)) hy)
  have h_step_53281 : ∀ c, E₁.AuxStruct302 (G g) fun i => 𝒯.D c (E₁.y i) := fun c =>
    of_derivation_card_lem E₁ (𝒯.D c) (by have := hG.aux_sym_117 g; omega) (by simp only [E₁, algHomDef_31]; omega) (alg_hom_eq_zero_lem_30 X hX 𝒯 hO c)
  have h_step_35805 : ∀ c y, aux_sym_9536 (G g) Y y → aux_sym_9536 (G^[2] g) Y (𝒯.D c y) := fun c y hy =>
    h_step_10585 E₁ (G g) (𝒯.D c) y (h_step_53281 c) hy
  obtain ⟨n', B', _, t, u', A, hn', hli, hA, hfr⟩ := hC X g K₁ 𝒯 K₀ μ ι x n aux_sym_1508 B u hX hO hgen hcard hx hu hlj
  have h_step_11833 : n' ≤ g := by omega
  obtain ⟨Φ, N, aux_sym_6804, h_step_41074, h_step_34634, h_step_6692, aux_sym_4200⟩ := hE X g K₁ 𝒯 hX hO
  obtain ⟨e, he, h_step_52772⟩ := hF X (primeFinsetDef_19 N) Φ (G^[4] g) J (deep 4 (by norm_num))
    ⟨h_step_34634.1.trans (h_step_35702 (by norm_num)), fun f hf => aux_sym_10705 (h_step_35702 (by norm_num)) (h_step_34634.2 f hf)⟩ h_step_6692
  let E₀ := aux_decl_698 X hX
  have aux_sym_8663 : X.AuxNs1374 (G^[4] g) (G^[4] g) J := (hV X _ J).1 (deep 4 (by norm_num))
  have aux_sym_1252 : X.AuxNs1374 (G^[3] g) (G (G^[3] g)) J :=
    ⟨(deep 3 (by norm_num)).1, (deep 3 (by norm_num)).2.1, by
      rw [← Function.iterate_succ_apply' G 3 g]; exact aux_sym_8663.2.2.1, by
      rw [← Function.iterate_succ_apply' G 3 g]; exact aux_sym_8663.2.2.2⟩
  have h_step_5020 : ∀ c, E₀.AuxStruct302 (G g) fun i => X.D c (E₀.y i) := fun c =>
    of_derivation_card_lem E₀ (X.D c) (by have := hG.aux_sym_117 g; omega) (by simp only [E₀, aux_decl_698]; omega) (aux_eq_zero_lem_517 X hX c)
  have h_step_39575 : ∀ f ∈ Φ, ∀ c, aux_sym_9536 (G^[3] g) X.y (X.D c f / f) := fun f hf c => by
    have h1 : aux_sym_9536 (G g) E₀.y f := h_step_34634.2 f hf
    have h2 := h_step_10585 E₀ (G g) (X.D c) f (h_step_5020 c) h1
    have h3 := (h_step_32240 E₀ (G g) f f h1 h1).2.2.2.1
    rw [div_eq_mul_inv]
    exact (h_step_32240 E₀ (G (G g)) _ _ h2 h3).2.1
  have aux_sym_9606 : ∀ f ∈ Φ, f ∈ X.z.A := fun f hf =>
    aux_sym_8663.2.2.2 f (aux_sym_10705 (h_step_35702 (by norm_num)) (h_step_34634.2 f hf))
  have h_step_17153 : ∀ f ∈ Φ, ∀ c, X.D c f / f ∈ X.z.A := fun f hf c =>
    aux_sym_8663.2.2.2 _ (aux_sym_10705 (hG.aux_sym_3857 (by norm_num) le_rfl) (h_step_39575 f hf c))
  have aux_sym_706 : ∀ φ : Φ, X.z.val φ ≠ 0 := fun φ =>
    ((hV X _ J).2 aux_sym_1252 φ (aux_sym_10705 (h_step_35702 (by norm_num)) (h_step_34634.2 φ φ.2))).1 (h_step_6692 φ φ.2)
  have hzf : ∀ f ∈ Φ, z.val (algebraMap X.K K₁ f) = (X.z.val f : F) := fun f hf => h_step_37400 f (aux_sym_9606 f hf)
  have h_step_9658 : ∀ f ∈ Φ, ∀ c, z.val (𝒯.D c (algebraMap X.K K₁ f) / algebraMap X.K K₁ f) =
      (X.z.val (X.D c f / f) : F) := fun f hf c => by
    rw [hD, ← map_div₀]
    exact h_step_37400 _ (h_step_17153 f hf c)
  have h_step_14437 : ∀ β k, aux_sym_9536 (G g) Y (u' β k) := fun β k => aux_sym_10705 h_step_47354 ((hA β).2 k).2.1
  have h_step_36131 : ∀ β k, aux_sym_9536 (G g) Y (u' β k)⁻¹ := fun β k =>
    (h_step_32240 E₁ g _ _ ((hA β).2 k).2.1 ((hA β).2 k).2.1).2.2.2.1
  have h_step_10671 : ∀ β l k, aux_sym_9536 (G g) Y (A β l k) := fun β l k => ((hA β).2 k).2.2.1 l
  have h_step_8017 : ∀ β, aux_sym_9536 (G^[2] g) Y (A β).det := fun β =>
    (h_step_50180 E₁ (G g) (Fin n')).2 (A β) (by rw [Fintype.card_fin]; omega) fun l k => h_step_10671 β l k
  have h_step_37714 : ∀ β, aux_sym_9536 (G^[3] g) Y (A β).det⁻¹ := fun β => (h_step_32240 E₁ _ _ _ (h_step_8017 β) (h_step_8017 β)).2.2.2.1
  let AuxStruct54 : Matrix (Fin X.s) (Fin n') K₁ := fun c l => 𝒯.D c (ι (x (t l)))
  have h_step_21322 : ∀ c l, aux_sym_9536 (G^[2] g) Y (AuxStruct54 c l) := fun c l => h_step_35805 c _ (aux_sym_10705 h_step_47354 (hx (t l)))
  obtain ⟨I₀, hI₀⟩ := det_ne_zero_of_matrix_lem_3 AuxStruct54 (eq_zero_of_matrix_lin_indep_lem hli)
  have hδ : aux_sym_9536 (G^[3] g) Y (AuxStruct54.submatrix I₀ id).det :=
    (h_step_50180 E₁ (G^[2] g) (Fin n')).2 _ (by rw [Fintype.card_fin]; have := hG.aux_sym_582 2 g; omega)
      fun i j => h_step_21322 _ _
  have h_step_19398 : aux_sym_9536 (G^[4] g) Y (AuxStruct54.submatrix I₀ id).det⁻¹ := (h_step_32240 E₁ _ _ _ hδ hδ).2.2.2.1
  have h_step_11608 : ∀ β l k, A β l k ∈ z.A := fun β l k => h_step_5719 (k := 1) _ (by norm_num) (h_step_10671 β l k)
  have h_step_33193 : ∀ c l, AuxStruct54 c l ∈ z.A := fun c l => h_step_5719 _ (by norm_num) (h_step_21322 c l)
  let aux_sym_1382 : Matrix (Fin X.s) (Fin n') F := AuxStruct54.map z.val
  have hDz : (aux_sym_1382.submatrix I₀ id).det ≠ 0 := by
    have h := det_eq_of_matrix_lem_29 z (AuxStruct54.submatrix I₀ id) fun i j => h_step_33193 _ _
    rw [show aux_sym_1382.submatrix I₀ id = (AuxStruct54.submatrix I₀ id).map z.val from rfl, ← h]
    exact aux_lem_253 z hI₀ (h_step_5719 _ (by norm_num) hδ) (h_step_5719 _ le_rfl h_step_19398)
  let aux_sym_8653 : Matrix (Fin X.s) (Fin X.s) F := (Rat.castHom F).mapMatrix e
  have heF : aux_sym_8653.det ≠ 0 := by
    rw [← RingHom.map_det]
    exact (map_ne_zero _).2 he
  let M := aux_sym_8653 * aux_sym_1382
  have hM : ∀ v, M *ᵥ v = 0 → v = 0 := fun v aux_sym_6589 =>
    eq_zero_of_matrix_det_lem_14 hDz v
      (Matrix.eq_zero_of_mulVec_eq_zero heF (by rw [Matrix.mulVec_mulVec]; exact aux_sym_6589))
  obtain ⟨I, hI⟩ := det_ne_zero_of_matrix_lem_3 M hM
  let ℓ : B' → Matrix (Fin n') (Fin n') F := fun β i k => ∑ c, aux_sym_8653 (I i) c * z.val (𝒯.D c (u' β k) / u' β k)
  have hℓ : ∀ β, ℓ β = M.submatrix I id * (A β).map z.val := by
    intro β
    ext i k
    have aux_sym_6589 : ∀ c, z.val (𝒯.D c (u' β k) / u' β k) = ∑ l, aux_sym_1382 c l * z.val (A β l k) := by
      intro c
      rw [((hA β).2 k).2.2.2 c, sum_lem_4 z _ _ fun l _ => z.A.mul_mem (h_step_33193 c l) (h_step_11608 β l k)]
      exact Finset.sum_congr rfl fun l _ => aux_lem_585 z (h_step_33193 c l) (h_step_11608 β l k)
    simp only [ℓ, M, aux_sym_6589, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.map_apply, id, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun c _ => by ring
  have h_step_52556 : ∀ β, (ℓ β).det = (M.submatrix I id).det * z.val (A β).det := fun β => by
    rw [hℓ, Matrix.det_mul, det_eq_of_matrix_lem_29 z (A β) (h_step_11608 β)]
  have h_step_5570 : ∀ β k, AuxNs562 N (z.val (u' β k)) (fun i => ℓ β i k) (fun φ : Φ => ((X.z.val φ : ℚ) : F))
      fun (φ : Φ) i => (((e *ᵥ X.row X.D φ) (I i) : ℚ) : F) := by
    intro β k
    have hx' := aux_sym_4200 F z h_step_391 (u' β k) ((hA β).2 k).2.1
    have hf : (fun φ : Φ => z.val (algebraMap X.K K₁ φ)) = fun φ : Φ => ((X.z.val φ : ℚ) : F) :=
      funext fun φ => hzf φ φ.2
    have hm : (fun (φ : Φ) c => z.val (𝒯.D c (algebraMap X.K K₁ φ) / algebraMap X.K K₁ φ)) =
        fun (φ : Φ) c => ((X.z.val (X.D c φ / φ) : ℚ) : F) := funext fun φ => funext fun c => h_step_9658 φ φ.2 c
    rw [hf, hm] at hx'
    refine of_number_field_sum_lem hx' (fun i c => aux_sym_8653 (I i) c) (fun i => rfl) fun φ i => ?_
    simp only [Matrix.mulVec, dotProduct, AuxStruct121.row, aux_sym_8653, RingHom.mapMatrix_apply, Matrix.map_apply, Rat.cast_sum,
      Rat.cast_mul, Rat.coe_castHom]
  obtain ⟨a', b', h1⟩ := hfr F z h_step_391 a b
  have hsum := hSB n' N F B' Φ (fun β => z.val (A β).det) (fun β k => z.val (u' β k)) ℓ (M.submatrix I id).det
    (fun φ => X.z.val φ) (fun φ i => (e *ᵥ X.row X.D φ) (I i)) (primeFinsetDef_19 N)
    (aux_sym_127 (primeFinsetDef_19 N) + J / ((G^[4] g : ℕ) + 1)) aux_sym_6804 hI
    (fun β => ⟨aux_lem_253 z (hA β).1 (h_step_5719 _ (by norm_num) (h_step_8017 β)) (h_step_5719 _ (by norm_num) (h_step_37714 β)),
      fun k => aux_lem_253 z ((hA β).2 k).1 (h_step_5719 (k := 1) _ (by norm_num) (h_step_14437 β k))
        (h_step_5719 (k := 1) _ (by norm_num) (h_step_36131 β k)), (h_step_52556 β).symm⟩)
    aux_sym_706 (aux_mem_lem_866 aux_sym_6804) (of_finset_lem_274 h_step_52772 I) h_step_5570 a' b'
  rw [Fintype.card_coe] at hsum
  have hS' : (G' g' : ℝ) * ∑ k, ht (z.val (algebraMap X.K K₁ (X.c k))) ≤ card X.γ * (2 * J) := by
    rw [Finset.mul_sum]
    calc ∑ k, (G' g' : ℝ) * ht (z.val (algebraMap X.K K₁ (X.c k))) ≤ ∑ _k : X.γ, 2 * J :=
          Finset.sum_le_sum fun k _ => by
            rw [h_step_37400 _ (X.mem.1 k)]
            have := h_step_26619.2 k
            nlinarith [aux_le_lem_967 (F := F) (X.z.val (X.c k)), (Nat.cast_nonneg (α := ℝ) (G' g'))]
      _ = card X.γ * (2 * J) := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  obtain ⟨aux_sym_7466, h_step_14353, aux_sym_862⟩ := aux_lem_11 hG h_step_11833 h_step_41074 h_step_34634.1 (show card X.γ ≤ g by omega)
  have hW : G^[99] g ≤ G' g' := (hG.aux_sym_3857 le_rfl hg').trans (hL.2 g')
  have h_step_30767 : 0 < G' g' := by have := hG.aux_le_lem_9459 99 g; omega
  have key := aux_sym_2842 aux_sym_7466 (h_step_14353.trans hW) (aux_sym_862.trans hW) h_step_26619.1 h_step_30767 (aux_le_lem_8215 N) hS'
  have hd : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
  have aux_sym_5336 := mul_le_mul_of_nonneg_left key hd
  have aux_sym_5555 : (finrank ℚ F : ℝ) * (n' * (aux_sym_127 (primeFinsetDef_19 N) + J / ((G^[4] g : ℕ) + 1)) + G (n' + N + Φ.card)) +
      finrank ℚ F * (G g * (1 + ∑ k, ht (z.val (algebraMap X.K K₁ (X.c k))))) =
      finrank ℚ F * (n' * (aux_sym_127 (primeFinsetDef_19 N) + J / ((G^[4] g : ℕ) + 1)) + G (n' + N + Φ.card) +
        G g * (1 + ∑ k, ht (z.val (algebraMap X.K K₁ (X.c k))))) := by ring
  linarith

end aux_sym_5167.V.AuxNs1934.aux_sym_340
