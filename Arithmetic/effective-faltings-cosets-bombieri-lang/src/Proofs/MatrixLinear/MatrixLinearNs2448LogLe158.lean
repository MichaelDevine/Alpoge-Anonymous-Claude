module
public import Proofs.WittSubspace.TensorLiouvilleTellNsPolyFinrankTendsto
public import Proofs.WittSubspace.Subspace2ExtensionInfPlaceProd

@[expose] public section

noncomputable section

namespace Arithmetic2.V.MatrixLinearNs1664.TensorLiouvilleTellNs.MatrixLinearNs2448
open NumberField Module AbcStatement Filter Matrix Height

theorem log_le_lem_158 {F : Type} [Field F] [NumberField F] (q : ℚ) : ht (q : F) = ht q := by
  have abelianHeightsDef_556 : (fun k => algebraMap ℚ F (![q, 1] k)) = ![(q : F), 1] := by
    funext k
    fin_cases k <;> simp
  have hmul : mulHeight₁ (q : F) = mulHeight₁ q ^ finrank ℚ F := by
    rw [mulHeight₁_eq_mulHeight, mulHeight₁_eq_mulHeight, ← abelianHeightsDef_556, Arithmetic2.Roth.Subspace2.finrank_eq_lem_234]
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr finrank_pos
  simp only [ht, logHeight₁_eq_log_mulHeight₁, hmul, Real.log_pow, finrank_self, Nat.cast_one, div_one]
  field_simp

theorem matrix_linear_prop_of_sum_lem_38 {F Φ σ τ : Type} [Field F] [Fintype Φ] [Fintype σ] {ℓ : σ → F} {m : Φ → σ → F}
    {Q : Φ → F → Prop} (h : IsSumExistsPred144 ℓ m Q) (E : τ → σ → F) {val_fld_2370 : τ → F} {m' : Φ → τ → F}
    (hℓ : ∀ a, val_fld_2370 a = ∑ b, E a b * ℓ b) (hm : ∀ φ a, m' φ a = ∑ b, E a b * m φ b) : IsSumExistsPred144 val_fld_2370 m' Q := by
  obtain ⟨γ, hγ, hQ⟩ := h
  refine ⟨γ, fun a => ?_, hQ⟩
  simp only [hℓ, hγ, hm, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem matrix_linear_prop_of_sum_lem_30 {F Φ σ τ : Type} [Field F] [NumberField F] [Fintype Φ] [Fintype σ] {N : ℕ} {x : F}
    {ℓ : σ → F} {f : Φ → F} {m : Φ → σ → F} (h : ArtinGaloisNs134 N x ℓ f m) (E : τ → σ → F) {val_fld_2370 : τ → F}
    {m' : Φ → τ → F} (hℓ : ∀ a, val_fld_2370 a = ∑ b, E a b * ℓ b) (hm : ∀ φ a, m' φ a = ∑ b, E a b * m φ b) :
    ArtinGaloisNs134 N x val_fld_2370 f m' :=
  ⟨fun v => matrix_linear_prop_of_sum_lem_38 (h.1 v) E hℓ hm, fun w => matrix_linear_prop_of_sum_lem_38 (h.2 w) E hℓ hm⟩

theorem polynomial_rings_eq_of_prime_lem_42 {Φ σ τ : Type} {E : Finset Nat.Primes} {Λ : ℝ} {f : Φ → ℚ} {m : Φ → σ → ℚ}
    (h : IsPadicNormPadicValExpExistsPred E Λ f m) (I : τ → σ) : IsPadicNormPadicValExpExistsPred E Λ f fun φ a => m φ (I a) := by
  refine ⟨fun φ a => h.1 φ (I a), fun q => ?_⟩
  obtain ⟨ρ, hρ, h_le_hyp_2926, hm⟩ := h.2 q
  exact ⟨ρ ∘ I, fun hq => by rw [hρ hq]; rfl, fun a => h_le_hyp_2926 (I a), fun φ a => hm φ (I a)⟩

theorem det_ne_zero_of_lin_indep_matrix_lem_2 {L : Type} [Field L] {s n : ℕ} (M : Matrix (Fin s) (Fin n) L)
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

theorem matrix_linear_eq_zero_of_matrix_det_lem_12 {L : Type} [Field L] {s n : ℕ} {M : Matrix (Fin s) (Fin n) L}
    {I : Fin n → Fin s} (hI : (M.submatrix I id).det ≠ 0) (g : Fin n → L) (hg : M *ᵥ g = 0) : g = 0 := by
  refine Matrix.eq_zero_of_mulVec_eq_zero hI ?_
  ext a
  have := congrFun hg (I a)
  simpa [Matrix.mulVec, dotProduct] using this

theorem matrix_linear_eq_zero_of_lin_indep_matrix_lem_2 {L : Type} [Field L] {s n : ℕ} {M : Matrix (Fin s) (Fin n) L}
    (h : LinearIndependent L fun l b => M b l) (g : Fin n → L) (hg : M *ᵥ g = 0) : g = 0 := by
  rw [Fintype.linearIndependent_iff] at h
  funext l
  refine h g ?_ l
  rw [← hg]
  ext b
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

theorem sum_eventually_lem_14 (values : WittSubspaceNs58.SchemesCurvesNs258) {U : Ultrafilter ℕ} {J : ℕ → ℝ} {F : ℕ → Type}
    [∀ i, Field (F i)] [∀ i, NumberField (F i)] (𝔸 : MatrixLinearNs2800 U J F) {σ : Type} [Fintype σ] (x y : σ → 𝔸.L) :
    ∀ᶠ i in U, 𝔸.val i (∑ b, x b * y b) = ∑ b, 𝔸.val i (x b) * 𝔸.val i (y b) := by
  have hs := ((values U J F 𝔸).2.2.2.2.2.1 σ Finset.univ fun b => x b * y b)
  have hm : ∀ᶠ i in U, ∀ b, 𝔸.val i (x b * y b) = 𝔸.val i (x b) * 𝔸.val i (y b) :=
    eventually_all.2 fun b => 𝔸.val_mul (x b) (y b)
  filter_upwards [hs, hm] with i hi hmi
  rw [hi.1]
  exact Finset.sum_congr rfl fun b _ => hmi b

end Arithmetic2.V.MatrixLinearNs1664.TensorLiouvilleTellNs.MatrixLinearNs2448

namespace Arithmetic2.V.MatrixLinearNs1664.TensorLiouvilleTellNs
open NumberField Module AbcStatement Filter Matrix MatrixLinearNs2448

set_option maxHeartbeats 1000000 in
theorem matrix_linear_eq_lem_13486 : MatrixLinearNs2448 := by
  classical
  intro schemeDef_56 values points core_arithmetic_prop_lem_1492 tower val_fld_1488 expansion free sum P 𝒰 d ε hε
  refine ⟨fun V => ?_⟩
  obtain ⟨h_step_hyp_10182⟩ := schemeDef_56 V.U V.J (fun _ => ℚ) V.tendsto
  let 𝒮 : MatrixLinearNs708 := ⟨V.U, V.J, V.tendsto, h_step_hyp_10182, fun _ => ∅, 0, by simp⟩
  obtain ⟨j, hj, halg⟩ := core_arithmetic_prop_lem_1492 V.U V.J V.F d h_step_hyp_10182 V.𝔸 V.tendsto V.degree
  have hfg : (⊤ : IntermediateField ℚ P.K).FG :=
    ⟨Finset.univ.image P.x, by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; exact P.adjoin_x⟩
  obtain ⟨X, K₁, _, _, _, 𝒯, ι₀, ι₁, hκ, hι, hj₁, hD⟩ := tower 𝒮 V.𝔸.L j P.K V.ι hfg halg
  obtain ⟨n, B, _, t, u, A, S, G₁, N₁, hli, hA, hS, hbound⟩ := val_fld_1488 P 𝒰 X.K K₁ X.s 𝒯 ι₀
  obtain ⟨Φ, G₂, N₂, hN₂, hΦ, matrix_linear_eq_lem_5150⟩ :=
    expansion X.K K₁ X.s 𝒯 (Finset.univ.image fun p : B × Fin n => u p.1 p.2)
  obtain ⟨C, hC⟩ := sum n N₂ Φ.card hN₂
  set η : ℝ := ε / (8 * ((d : ℝ) + 1) * ((n : ℝ) + 1)) with h_step_hyp_5492
  have hη : 0 < η := by positivity
  have h_le_hyp_13510 : η * (8 * ((d : ℝ) + 1) * ((n : ℝ) + 1)) = ε := by rw [h_step_hyp_5492]; field_simp
  set ε' : ℝ := ε / (4 * ((d : ℝ) + 1) * ((S.card : ℝ) + 1)) with h_step_hyp_53416
  have hε' : 0 < ε' := by positivity
  have h_step_hyp_32300 : ε' * (4 * ((d : ℝ) + 1) * ((S.card : ℝ) + 1)) = ε := by rw [h_step_hyp_53416]; field_simp
  set M₀ : ℝ := 2 * ((d : ℝ) * |C| + d * N₁) / ε + 1 with h_step_hyp_46004
  have h_le_hyp_12150 : 0 ≤ M₀ := by positivity
  let E : Finset Nat.Primes := N₂.primeFactors.subtype Nat.Prime
  have hE : ∀ q : Nat.Primes, (q : ℕ) ∣ N₂ → q ∈ E := fun q hq =>
    Finset.mem_subtype.2 (Nat.mem_primeFactors.2 ⟨q.2, hq, hN₂.ne'⟩)
  have h_sum_hyp_258 : ∀ᶠ i in 𝒮.U, ∑ q ∈ E, Real.log (q : ℕ) ≤ η * 𝒮.J i := by
    show ∀ᶠ i in (V.U : Filter ℕ), ∑ q ∈ E, Real.log (q : ℕ) ≤ η * V.J i
    filter_upwards [V.tendsto.eventually_ge_atTop ((∑ q ∈ E, Real.log (q : ℕ)) / η)] with i hi
    rw [div_le_iff₀ hη] at hi
    linarith
  obtain ⟨e, he, h_step_hyp_59630⟩ := free 𝒮 X Φ (fun _ => E) η hΦ hη h_sum_hyp_258
  let h_matrix_hyp_38 : Matrix (Fin X.s) (Fin n) K₁ := fun b l => 𝒯.D b (t l)
  obtain ⟨I₀, hI₀⟩ := det_ne_zero_of_lin_indep_matrix_lem_2 h_matrix_hyp_38 (matrix_linear_eq_zero_of_lin_indep_matrix_lem_2 hli)
  let M : Matrix (Fin X.s) (Fin n) V.𝔸.L := e.map j * h_matrix_hyp_38.map ι₁
  have hM : ∀ g, M *ᵥ g = 0 → g = 0 := by
    intro g hg
    have matrix_linear_eq_zero_lem_1192 : (e.map j).det ≠ 0 := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact (map_ne_zero j).2 he
    have h1 : h_matrix_hyp_38.map ι₁ *ᵥ g = 0 :=
      Matrix.eq_zero_of_mulVec_eq_zero matrix_linear_eq_zero_lem_1192 (by rw [Matrix.mulVec_mulVec]; exact hg)
    refine matrix_linear_eq_zero_of_matrix_det_lem_12 (I := I₀) ?_ g h1
    rw [Matrix.submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (map_ne_zero ι₁).2 hI₀
  obtain ⟨I, hI⟩ := det_ne_zero_of_lin_indep_matrix_lem_2 M hM
  set c : V.𝔸.L := (M.submatrix I id).det with h_step_hyp_13634
  let h_matrix_hyp_4 : B → Matrix (Fin n) (Fin n) V.𝔸.L := fun β => M.submatrix I id * (A β).map ι₁
  have h_le_hyp_7132 : ∀ β a k, h_matrix_hyp_4 β a k = ∑ b, j (e (I a) b) * ι₁ (𝒯.D b (u β k) / u β k) := by
    intro β a k
    simp only [h_matrix_hyp_4, M, h_matrix_hyp_38, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.map_apply, id, ((hA β).2 k).2,
      map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  have diff_det_eq_of_matrix_lem_6 : ∀ β, (h_matrix_hyp_4 β).det = c * ι₁ (A β).det := fun β => by
    rw [RingHom.map_det, RingHom.mapMatrix_apply]
    exact Matrix.det_mul _ _
  have h_step_hyp_22510 : ∀ y : X.K, j (X.ι y) = ι₁ (algebraMap X.K K₁ y) := fun y => (RingHom.congr_fun hj₁ y).symm
  have h_log_supp_eq_hyp_4 : ∀ (φ : X.K) (b' : Fin X.s), j ((e *ᵥ X.primeDef_174 X.D φ) b') =
      ∑ b, j (e b' b) * ι₁ (𝒯.D b (algebraMap X.K K₁ φ) / algebraMap X.K K₁ φ) := by
    intro φ b'
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, MatrixLinearNs598.primeDef_174, h_step_hyp_22510, map_div₀, hD]
  let h_mem_hyp_4352 : Finset K₁ := G₁ ∪ G₂ ∪ (Finset.univ.image fun β => ι₀ (P.matrixDetDef_90 (𝒰.u β))) ∪
    (Finset.univ.image fun p : 𝒰.B × Fin P.n => ι₀ (𝒰.u p.1 p.2)) ∪ (Finset.univ.image fun β => (A β).det) ∪
    (Finset.univ.image fun p : B × Fin n => u p.1 p.2) ∪
    (Finset.univ.image fun p : B × Fin n × Fin X.s => 𝒯.D p.2.2 (u p.1 p.2.1) / u p.1 p.2.1) ∪
    (Φ.image (algebraMap X.K K₁)) ∪
    (Finset.univ.image fun p : Φ × Fin X.s => 𝒯.D p.2 (algebraMap X.K K₁ p.1) / algebraMap X.K K₁ p.1) ∪
    S.image (algebraMap X.K K₁)
  have core_arithmetic_prop_lem_2620 : ∀ g, (g ∈ G₁ ∨ g ∈ G₂ ∨ g ∈ (Finset.univ.image fun β => ι₀ (P.matrixDetDef_90 (𝒰.u β))) ∨
      g ∈ (Finset.univ.image fun p : 𝒰.B × Fin P.n => ι₀ (𝒰.u p.1 p.2)) ∨
      g ∈ (Finset.univ.image fun β => (A β).det) ∨ g ∈ (Finset.univ.image fun p : B × Fin n => u p.1 p.2) ∨
      g ∈ (Finset.univ.image fun p : B × Fin n × Fin X.s => 𝒯.D p.2.2 (u p.1 p.2.1) / u p.1 p.2.1) ∨
      g ∈ (Φ.image (algebraMap X.K K₁)) ∨
      g ∈ (Finset.univ.image fun p : Φ × Fin X.s => 𝒯.D p.2 (algebraMap X.K K₁ p.1) / algebraMap X.K K₁ p.1) ∨
      g ∈ S.image (algebraMap X.K K₁)) → g ∈ h_mem_hyp_4352 := by
    intro g hg
    simp only [h_mem_hyp_4352, Finset.mem_union, or_assoc]
    exact hg
  have polynomial_rings_eq_lem_1228 := values V.U V.J V.F V.𝔸
  have h_eq_hyp_6630 := values V.U V.J (fun _ => ℚ) h_step_hyp_10182
  have e0 := points V.U V.J V.F V.𝔸 K₁ ι₁ h_mem_hyp_4352
  have e2 : ∀ᶠ i in V.U, V.𝔸.val i c ≠ 0 := polynomial_rings_eq_lem_1228.2.2.2.1 c hI
  have matrix_linear_eq_lem_9940 : ∀ᶠ i in V.U, ∀ β, V.𝔸.val i (ι₁ (A β).det) ≠ 0 ∧ ∀ k, V.𝔸.val i (ι₁ (u β k)) ≠ 0 :=
    eventually_all.2 fun β => (polynomial_rings_eq_lem_1228.2.2.2.1 _ ((map_ne_zero ι₁).2 (hA β).1)).and
      (eventually_all.2 fun k => polynomial_rings_eq_lem_1228.2.2.2.1 _ ((map_ne_zero ι₁).2 ((hA β).2 k).1))
  have matrix_linear_eq_lem_662 : ∀ᶠ i in V.U, ∀ β, V.𝔸.val i (h_matrix_hyp_4 β).det = ((h_matrix_hyp_4 β).map (V.𝔸.val i)).det ∧
      V.𝔸.val i (c * ι₁ (A β).det) = V.𝔸.val i c * V.𝔸.val i (ι₁ (A β).det) :=
    eventually_all.2 fun β => (polynomial_rings_eq_lem_1228.2.2.2.2.2.2.2 (Fin n) (h_matrix_hyp_4 β)).and (V.𝔸.val_mul _ _)
  have matrix_linear_eq_lem_8308 : ∀ᶠ i in V.U, ∀ φ : Φ, h_step_hyp_10182.val i (X.ι φ) ≠ 0 ∧
      ((h_step_hyp_10182.val i (X.ι φ) : ℚ) : V.F i) = V.𝔸.val i (ι₁ (algebraMap X.K K₁ φ)) :=
    eventually_all.2 fun φ => (h_eq_hyp_6630.2.2.2.1 _ ((map_ne_zero X.ι).2 (hΦ φ φ.2))).and
      ((hj (X.ι φ)).mono fun i hi => by rw [← hi, h_step_hyp_22510])
  have h_eq_hyp_5750 : ∀ᶠ i in V.U, ∀ β a k, V.𝔸.val i (h_matrix_hyp_4 β a k) =
      ∑ b, V.𝔸.val i (j (e (I a) b)) * V.𝔸.val i (ι₁ (𝒯.D b (u β k) / u β k)) :=
    eventually_all.2 fun β => eventually_all.2 fun a => eventually_all.2 fun k => by
      rw [h_le_hyp_7132]
      exact sum_eventually_lem_14 values V.𝔸 (fun b => j (e (I a) b)) fun b => ι₁ (𝒯.D b (u β k) / u β k)
  have witt_subspace_eq_lem_2668 : ∀ᶠ i in V.U, ∀ (φ : Φ) a, ((h_step_hyp_10182.val i ((e *ᵥ X.primeDef_174 X.D (φ : X.K)) (I a)) : ℚ) : V.F i) =
      ∑ b, V.𝔸.val i (j (e (I a) b)) *
        V.𝔸.val i (ι₁ (𝒯.D b (algebraMap X.K K₁ φ) / algebraMap X.K K₁ φ)) :=
    eventually_all.2 fun φ => eventually_all.2 fun a => by
      filter_upwards [hj ((e *ᵥ X.primeDef_174 X.D (φ : X.K)) (I a)), sum_eventually_lem_14 values V.𝔸
        (fun b => j (e (I a) b)) fun b => ι₁ (𝒯.D b (algebraMap X.K K₁ φ) / algebraMap X.K K₁ φ)] with i h1 h2
      rw [← h1, h_log_supp_eq_hyp_4, h2]
  have core_arithmetic_eq_lem_2660 : ∀ᶠ i in V.U, ∀ c ∈ S, ht (h_step_hyp_10182.val i (X.ι c)) ≤ ε' * V.J i ∧
      ((h_step_hyp_10182.val i (X.ι c) : ℚ) : V.F i) = V.𝔸.val i (ι₁ (algebraMap X.K K₁ c)) :=
    (eventually_all_finset S).2 fun c hc =>
      (((X.mem_iff c).1 (by rw [← hκ]; exact hS c hc)) ε' hε').and
        ((hj (X.ι c)).mono fun i hi => by rw [← hi, h_step_hyp_22510])
  have artin_galois_ne_zero_lem_828 : ∀ᶠ i in V.U, M₀ ≤ V.J i := V.tendsto.eventually_ge_atTop M₀
  obtain ⟨i, ⟨z, hz⟩, ⟨a, b, h_eq_hyp_6426⟩, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, h7, h_dvd_hyp_98, h_eq_hyp_32, h_step_hyp_48100⟩ :=
    (e0.and (V.abs_le_lem_2164.and (e2.and (matrix_linear_eq_lem_9940.and (matrix_linear_eq_lem_662.and (matrix_linear_eq_lem_8308.and (h_step_hyp_59630.and (h_eq_hyp_5750.and (witt_subspace_eq_lem_2668.and (core_arithmetic_eq_lem_2660.and artin_galois_ne_zero_lem_828)))))))))).exists
  have hG : ∀ g ∈ h_mem_hyp_4352, z.val g = V.𝔸.val i (ι₁ g) := fun g hg => (hz g hg).2
  have h_cont_hyp_40 : infPlaceFinPlaceDef_4 (fun β => V.𝔸.val i (V.ι (P.matrixDetDef_90 (𝒰.u β))))
      (fun β k => V.𝔸.val i (V.ι (𝒰.u β k))) a b =
      infPlaceFinPlaceDef_4 (fun β => z.val (ι₀ (P.matrixDetDef_90 (𝒰.u β)))) (fun β k => z.val (ι₀ (𝒰.u β k))) a b := by
    congr 1
    · funext β
      rw [hG _ (core_arithmetic_prop_lem_2620 _ (.inr <| .inr <| .inl <|
        Finset.mem_image_of_mem (fun β => ι₀ (P.matrixDetDef_90 (𝒰.u β))) (Finset.mem_univ β))), ← hι,
        RingHom.comp_apply]
    · funext β k
      rw [hG _ (core_arithmetic_prop_lem_2620 _ (.inr <| .inr <| .inr <| .inl <|
        Finset.mem_image_of_mem (fun p : 𝒰.B × Fin P.n => ι₀ (𝒰.u p.1 p.2)) (Finset.mem_univ (β, k)))), ← hι,
        RingHom.comp_apply]
  obtain ⟨a', b', matrix_eq_lem_1888⟩ := hbound (V.F i) z
    (fun g hg => (hz g (core_arithmetic_prop_lem_2620 g (.inl hg))).1) a b
  have hu : ∀ β k, u β k ∈ h_mem_hyp_4352 := fun β k => core_arithmetic_prop_lem_2620 _ (.inr <| .inr <| .inr <| .inr <| .inr <| .inl <|
    Finset.mem_image_of_mem (fun p : B × Fin n => u p.1 p.2) (Finset.mem_univ (β, k)))
  have hβ : ∀ β, z.val (A β).det ≠ 0 ∧ (∀ k, z.val (u β k) ≠ 0) ∧
      V.𝔸.val i c * z.val (A β).det = ((h_matrix_hyp_4 β).map (V.𝔸.val i)).det := fun β => by
    have h_sum_le_hyp_20 : z.val (A β).det = V.𝔸.val i (ι₁ (A β).det) := hG _ (core_arithmetic_prop_lem_2620 _ (.inr <| .inr <| .inr <| .inr <| .inl <|
      Finset.mem_image_of_mem (fun β => (A β).det) (Finset.mem_univ β)))
    refine ⟨by rw [h_sum_le_hyp_20]; exact (h3 β).1, fun k => by rw [hG _ (hu β k)]; exact (h3 β).2 k, ?_⟩
    rw [h_sum_le_hyp_20, ← (h4 β).2, ← diff_det_eq_of_matrix_lem_6, (h4 β).1]
  have h_le_hyp_1510 : ∀ β k, ArtinGaloisNs134 N₂ (z.val (u β k)) (fun a => (h_matrix_hyp_4 β).map (V.𝔸.val i) a k)
      (fun φ : Φ => ((h_step_hyp_10182.val i (X.ι φ) : ℚ) : V.F i))
      (fun φ a => ((h_step_hyp_10182.val i ((e *ᵥ X.primeDef_174 X.D (φ : X.K)) (I a)) : ℚ) : V.F i)) := by
    intro β k
    have hx := matrix_linear_eq_lem_5150 (V.F i) z (fun g hg => (hz g (core_arithmetic_prop_lem_2620 g (.inr <| .inl hg))).1) (u β k)
      (Finset.mem_image_of_mem (fun p : B × Fin n => u p.1 p.2) (Finset.mem_univ (β, k)))
    have hf : (fun φ : Φ => z.val (algebraMap X.K K₁ φ)) = fun φ : Φ => ((h_step_hyp_10182.val i (X.ι φ) : ℚ) : V.F i) := by
      funext φ
      rw [(h5 φ).2, hG _ (core_arithmetic_prop_lem_2620 _ (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl <|
        Finset.mem_image_of_mem (algebraMap X.K K₁) φ.2))]
    rw [hf] at hx
    refine matrix_linear_prop_of_sum_lem_30 hx (fun a b => V.𝔸.val i (j (e (I a) b))) (fun a => ?_) (fun φ a => ?_)
    · rw [Matrix.map_apply, h7 β a k]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hG _ (core_arithmetic_prop_lem_2620 _ (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl <|
        Finset.mem_image_of_mem (fun p : B × Fin n × Fin X.s => 𝒯.D p.2.2 (u p.1 p.2.1) / u p.1 p.2.1)
          (Finset.mem_univ (β, k, b))))]
    · rw [h_dvd_hyp_98 φ a]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hG _ (core_arithmetic_prop_lem_2620 _ (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl <|
        Finset.mem_image_of_mem (fun p : Φ × Fin X.s => 𝒯.D p.2 (algebraMap X.K K₁ p.1) / algebraMap X.K K₁ p.1)
          (Finset.mem_univ (φ, b))))]
  have hsum := hC (V.F i) B Φ (fun β => z.val (A β).det) (fun β k => z.val (u β k))
    (fun β => (h_matrix_hyp_4 β).map (V.𝔸.val i)) (V.𝔸.val i c) (fun φ => h_step_hyp_10182.val i (X.ι φ))
    (fun φ a => h_step_hyp_10182.val i ((e *ᵥ X.primeDef_174 X.D (φ : X.K)) (I a))) E (2 * η * V.J i) (by simp) h2 hβ
    (fun φ => (h5 φ).1) hE (polynomial_rings_eq_of_prime_lem_42 core_arithmetic_eq_lem_23628 I) h_le_hyp_1510 a' b'
  have h_eq_hyp_7622 : ∑ c ∈ S, ht (z.val (algebraMap X.K K₁ c)) ≤ S.card * (ε' * V.J i) := by
    calc ∑ c ∈ S, ht (z.val (algebraMap X.K K₁ c)) ≤ ∑ _c ∈ S, ε' * V.J i := by
          refine Finset.sum_le_sum fun c hc => ?_
          rw [hG _ (core_arithmetic_prop_lem_2620 _ (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <|
            Finset.mem_image_of_mem (algebraMap X.K K₁) hc)), ← (h_eq_hyp_32 c hc).2, log_le_lem_158]
          exact (h_eq_hyp_32 c hc).1
      _ = S.card * (ε' * V.J i) := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [h_cont_hyp_40] at h_eq_hyp_6426
  rw [V.degree i] at matrix_eq_lem_1888 hsum
  have h_lt_hyp_1466 : 0 ≤ V.J i := h_le_hyp_12150.trans h_step_hyp_48100
  have linear_recurrence_eq_lem_486 : (d : ℝ) * (n * (2 * η * V.J i)) ≤ ε / 4 * V.J i := by
    have h := mul_nonneg (mul_nonneg hη.le (by positivity : (0 : ℝ) ≤ d + n + 1)) h_lt_hyp_1466
    have h' : η * (8 * ((d : ℝ) + 1) * ((n : ℝ) + 1)) * V.J i = ε * V.J i := by rw [h_le_hyp_13510]
    linarith
  have linear_recurrence_eq_lem_500 : (d : ℝ) * (S.card * (ε' * V.J i)) ≤ ε / 4 * V.J i := by
    have h := mul_nonneg (mul_nonneg hε'.le (by positivity : (0 : ℝ) ≤ d + S.card + 1)) h_lt_hyp_1466
    have h' : ε' * (4 * ((d : ℝ) + 1) * ((S.card : ℝ) + 1)) * V.J i = ε * V.J i := by rw [h_step_hyp_32300]
    linarith
  have h_step_hyp_8892 : ε / 2 * M₀ = d * |C| + d * N₁ + ε / 2 := by
    rw [h_step_hyp_46004]
    field_simp
  have linear_recurrence_eq_lem_320 : ε / 2 * M₀ ≤ ε / 2 * V.J i := mul_le_mul_of_nonneg_left h_step_hyp_48100 (by positivity)
  have h_mvpoly_poly_hyp_58 : (d : ℝ) * C ≤ d * |C| := mul_le_mul_of_nonneg_left (le_abs_self C) (Nat.cast_nonneg d)
  have h_step_hyp_20084 := mul_le_mul_of_nonneg_left h_eq_hyp_7622 (Nat.cast_nonneg (α := ℝ) d)
  linarith [h_eq_hyp_6426, matrix_eq_lem_1888, hsum, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, h_step_hyp_8892, linear_recurrence_eq_lem_320, h_mvpoly_poly_hyp_58, h_step_hyp_20084]

end Arithmetic2.V.MatrixLinearNs1664.TensorLiouvilleTellNs
