module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace22
public import Proofs.NumberField.NumberFieldPlaceFinrankEq12

@[expose] public section

noncomputable section

namespace aux_sym_5167.V.aux_sym_6479.aux_sym_340.AuxNs5819
open NumberField Module aux_sym_4157 Filter Matrix Height

theorem aux_lem_3285 {F : Type} [Field F] [NumberField F] (q : ℚ) : ht (q : F) = ht q := by
  have aux_sym_7047 : (fun k => algebraMap ℚ F (![q, 1] k)) = ![(q : F), 1] := by
    funext k
    fin_cases k <;> simp
  have hmul : mulHeight₁ (q : F) = mulHeight₁ q ^ finrank ℚ F := by
    rw [mulHeight₁_eq_mulHeight, mulHeight₁_eq_mulHeight, ← aux_sym_7047, aux_sym_5167.AuxNs191.AuxNs380.finrank_alg_hom_eq_lem_13]
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.mpr finrank_pos
  simp only [ht, logHeight₁_eq_log_mulHeight₁, hmul, Real.log_pow, finrank_self, Nat.cast_one, div_one]
  field_simp

theorem of_sum_lem_17 {F Φ σ τ : Type} [Field F] [Fintype Φ] [Fintype σ] {ℓ : σ → F} {m : Φ → σ → F}
    {Q : Φ → F → Prop} (h : sumDef_226 ℓ m Q) (E : τ → σ → F) {aux_sym_3989 : τ → F} {m' : Φ → τ → F}
    (hℓ : ∀ a, aux_sym_3989 a = ∑ b, E a b * ℓ b) (hm : ∀ φ a, m' φ a = ∑ b, E a b * m φ b) : sumDef_226 aux_sym_3989 m' Q := by
  obtain ⟨γ, hγ, hQ⟩ := h
  refine ⟨γ, fun a => ?_, hQ⟩
  simp only [hℓ, hγ, hm, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem of_number_field_sum_lem {F Φ σ τ : Type} [Field F] [NumberField F] [Fintype Φ] [Fintype σ] {N : ℕ} {x : F}
    {ℓ : σ → F} {f : Φ → F} {m : Φ → σ → F} (h : AuxNs562 N x ℓ f m) (E : τ → σ → F) {aux_sym_3989 : τ → F}
    {m' : Φ → τ → F} (hℓ : ∀ a, aux_sym_3989 a = ∑ b, E a b * ℓ b) (hm : ∀ φ a, m' φ a = ∑ b, E a b * m φ b) :
    AuxNs562 N x aux_sym_3989 f m' :=
  ⟨fun v => of_sum_lem_17 (h.1 v) E hℓ hm, fun w => of_sum_lem_17 (h.2 w) E hℓ hm⟩

theorem of_finset_lem_274 {Φ σ τ : Type} {E : Finset Nat.Primes} {Λ : ℝ} {f : Φ → ℚ} {m : Φ → σ → ℚ}
    (h : auxDef_7966 E Λ f m) (I : τ → σ) : auxDef_7966 E Λ f fun φ a => m φ (I a) := by
  refine ⟨fun φ a => h.1 φ (I a), fun q => ?_⟩
  obtain ⟨ρ, hρ, h_step_10759, hm⟩ := h.2 q
  exact ⟨ρ ∘ I, fun hq => by rw [hρ hq]; rfl, fun a => h_step_10759 (I a), fun φ a => hm φ (I a)⟩

theorem det_ne_zero_of_matrix_lem_3 {L : Type} [Field L] {s n : ℕ} (M : Matrix (Fin s) (Fin n) L)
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

theorem eq_zero_of_matrix_det_lem_14 {L : Type} [Field L] {s n : ℕ} {M : Matrix (Fin s) (Fin n) L}
    {I : Fin n → Fin s} (hI : (M.submatrix I id).det ≠ 0) (g : Fin n → L) (hg : M *ᵥ g = 0) : g = 0 := by
  refine Matrix.eq_zero_of_mulVec_eq_zero hI ?_
  ext a
  have := congrFun hg (I a)
  simpa [Matrix.mulVec, dotProduct] using this

theorem eq_zero_of_matrix_lin_indep_lem {L : Type} [Field L] {s n : ℕ} {M : Matrix (Fin s) (Fin n) L}
    (h : LinearIndependent L fun l b => M b l) (g : Fin n → L) (hg : M *ᵥ g = 0) : g = 0 := by
  rw [Fintype.linearIndependent_iff] at h
  funext l
  refine h g ?_ l
  rw [← hg]
  ext b
  simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

theorem eventually_sum_eq_of_number_field_lem (values : AuxNs370.AuxNs1781) {U : Ultrafilter ℕ} {J : ℕ → ℝ} {F : ℕ → Type}
    [∀ i, Field (F i)] [∀ i, NumberField (F i)] (𝔸 : AuxNs6563 U J F) {σ : Type} [Fintype σ] (x y : σ → 𝔸.L) :
    ∀ᶠ i in U, 𝔸.val i (∑ b, x b * y b) = ∑ b, 𝔸.val i (x b) * 𝔸.val i (y b) := by
  have hs := ((values U J F 𝔸).2.2.2.2.2.1 σ Finset.univ fun b => x b * y b)
  have hm : ∀ᶠ i in U, ∀ b, 𝔸.val i (x b * y b) = 𝔸.val i (x b) * 𝔸.val i (y b) :=
    eventually_all.2 fun b => 𝔸.val_mul (x b) (y b)
  filter_upwards [hs, hm] with i hi hmi
  rw [hi.1]
  exact Finset.sum_congr rfl fun b _ => hmi b

end aux_sym_5167.V.aux_sym_6479.aux_sym_340.AuxNs5819

namespace aux_sym_5167.V.aux_sym_6479.aux_sym_340
open NumberField Module aux_sym_4157 Filter Matrix AuxNs5819

set_option maxHeartbeats 1000000 in
theorem aux_lem_32109 : AuxNs5819 := by
  classical
  intro aux_sym_2645 values points aux_sym_4310 aux_sym_8097 aux_sym_2661 expansion free sum P 𝒰 d ε hε
  refine ⟨fun V => ?_⟩
  obtain ⟨h_step_8963⟩ := aux_sym_2645 V.U V.J (fun _ => ℚ) V.tendsto
  let 𝒮 : AuxNs1802 := ⟨V.U, V.J, V.tendsto, h_step_8963, fun _ => ∅, 0, by simp⟩
  obtain ⟨j, hj, halg⟩ := aux_sym_4310 V.U V.J V.F d h_step_8963 V.𝔸 V.tendsto V.degree
  have hfg : (⊤ : IntermediateField ℚ P.K).FG :=
    ⟨Finset.univ.image P.x, by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]; exact P.intermediate_field_fld_3⟩
  obtain ⟨X, K₁, _, _, _, 𝒯, ι₀, ι₁, hκ, hι, hj₁, hD⟩ := aux_sym_8097 𝒮 V.𝔸.L j P.K V.ι hfg halg
  obtain ⟨n, B, _, t, u, A, S, G₁, N₁, hli, hA, hS, hbound⟩ := aux_sym_2661 P 𝒰 X.K K₁ X.s 𝒯 ι₀
  obtain ⟨Φ, G₂, N₂, hN₂, hΦ, aux_sym_4200⟩ :=
    expansion X.K K₁ X.s 𝒯 (Finset.univ.image fun p : B × Fin n => u p.1 p.2)
  obtain ⟨C, hC⟩ := sum n N₂ Φ.card hN₂
  set η : ℝ := ε / (8 * ((d : ℝ) + 1) * ((n : ℝ) + 1)) with h_step_4823
  have hη : 0 < η := by positivity
  have h_step_48699 : η * (8 * ((d : ℝ) + 1) * ((n : ℝ) + 1)) = ε := by rw [h_step_4823]; field_simp
  set ε' : ℝ := ε / (4 * ((d : ℝ) + 1) * ((S.card : ℝ) + 1)) with h_step_47300
  have hε' : 0 < ε' := by positivity
  have h_step_28476 : ε' * (4 * ((d : ℝ) + 1) * ((S.card : ℝ) + 1)) = ε := by rw [h_step_47300]; field_simp
  set M₀ : ℝ := 2 * ((d : ℝ) * |C| + d * N₁) / ε + 1 with h_step_40612
  have h_step_43671 : 0 ≤ M₀ := by positivity
  let E : Finset Nat.Primes := N₂.primeFactors.subtype Nat.Prime
  have hE : ∀ q : Nat.Primes, (q : ℕ) ∣ N₂ → q ∈ E := fun q hq =>
    Finset.mem_subtype.2 (Nat.mem_primeFactors.2 ⟨q.2, hq, hN₂.ne'⟩)
  have h_step_42243 : ∀ᶠ i in 𝒮.U, ∑ q ∈ E, Real.log (q : ℕ) ≤ η * 𝒮.J i := by
    show ∀ᶠ i in (V.U : Filter ℕ), ∑ q ∈ E, Real.log (q : ℕ) ≤ η * V.J i
    filter_upwards [V.tendsto.eventually_ge_atTop ((∑ q ∈ E, Real.log (q : ℕ)) / η)] with i hi
    rw [div_le_iff₀ hη] at hi
    linarith
  obtain ⟨e, he, h_step_52772⟩ := free 𝒮 X Φ (fun _ => E) η hΦ hη h_step_42243
  let h_step_29635 : Matrix (Fin X.s) (Fin n) K₁ := fun b l => 𝒯.D b (t l)
  obtain ⟨I₀, hI₀⟩ := det_ne_zero_of_matrix_lem_3 h_step_29635 (eq_zero_of_matrix_lin_indep_lem hli)
  let M : Matrix (Fin X.s) (Fin n) V.𝔸.L := e.map j * h_step_29635.map ι₁
  have hM : ∀ g, M *ᵥ g = 0 → g = 0 := by
    intro g hg
    have aux_sym_7719 : (e.map j).det ≠ 0 := by
      rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
      exact (map_ne_zero j).2 he
    have h1 : h_step_29635.map ι₁ *ᵥ g = 0 :=
      Matrix.eq_zero_of_mulVec_eq_zero aux_sym_7719 (by rw [Matrix.mulVec_mulVec]; exact hg)
    refine eq_zero_of_matrix_det_lem_14 (I := I₀) ?_ g h1
    rw [Matrix.submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (map_ne_zero ι₁).2 hI₀
  obtain ⟨I, hI⟩ := det_ne_zero_of_matrix_lem_3 M hM
  set c : V.𝔸.L := (M.submatrix I id).det with h_step_12036
  let h_step_14644 : B → Matrix (Fin n) (Fin n) V.𝔸.L := fun β => M.submatrix I id * (A β).map ι₁
  have h_step_25557 : ∀ β a k, h_step_14644 β a k = ∑ b, j (e (I a) b) * ι₁ (𝒯.D b (u β k) / u β k) := by
    intro β a k
    simp only [h_step_14644, M, h_step_29635, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.map_apply, id, ((hA β).2 k).2,
      map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  have aux_sym_6395 : ∀ β, (h_step_14644 β).det = c * ι₁ (A β).det := fun β => by
    rw [RingHom.map_det, RingHom.mapMatrix_apply]
    exact Matrix.det_mul _ _
  have h_step_19895 : ∀ y : X.K, j (X.ι y) = ι₁ (algebraMap X.K K₁ y) := fun y => (RingHom.congr_fun hj₁ y).symm
  have h_step_49257 : ∀ (φ : X.K) (b' : Fin X.s), j ((e *ᵥ X.aux_sym_7139 X.D φ) b') =
      ∑ b, j (e b' b) * ι₁ (𝒯.D b (algebraMap X.K K₁ φ) / algebraMap X.K K₁ φ) := by
    intro φ b'
    simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, AuxNs1544.aux_sym_7139, h_step_19895, map_div₀, hD]
  let h_step_55752 : Finset K₁ := G₁ ∪ G₂ ∪ (Finset.univ.image fun β => ι₀ (P.aux_sym_10671 (𝒰.u β))) ∪
    (Finset.univ.image fun p : 𝒰.B × Fin P.n => ι₀ (𝒰.u p.1 p.2)) ∪ (Finset.univ.image fun β => (A β).det) ∪
    (Finset.univ.image fun p : B × Fin n => u p.1 p.2) ∪
    (Finset.univ.image fun p : B × Fin n × Fin X.s => 𝒯.D p.2.2 (u p.1 p.2.1) / u p.1 p.2.1) ∪
    (Φ.image (algebraMap X.K K₁)) ∪
    (Finset.univ.image fun p : Φ × Fin X.s => 𝒯.D p.2 (algebraMap X.K K₁ p.1) / algebraMap X.K K₁ p.1) ∪
    S.image (algebraMap X.K K₁)
  have aux_sym_7472 : ∀ g, (g ∈ G₁ ∨ g ∈ G₂ ∨ g ∈ (Finset.univ.image fun β => ι₀ (P.aux_sym_10671 (𝒰.u β))) ∨
      g ∈ (Finset.univ.image fun p : 𝒰.B × Fin P.n => ι₀ (𝒰.u p.1 p.2)) ∨
      g ∈ (Finset.univ.image fun β => (A β).det) ∨ g ∈ (Finset.univ.image fun p : B × Fin n => u p.1 p.2) ∨
      g ∈ (Finset.univ.image fun p : B × Fin n × Fin X.s => 𝒯.D p.2.2 (u p.1 p.2.1) / u p.1 p.2.1) ∨
      g ∈ (Φ.image (algebraMap X.K K₁)) ∨
      g ∈ (Finset.univ.image fun p : Φ × Fin X.s => 𝒯.D p.2 (algebraMap X.K K₁ p.1) / algebraMap X.K K₁ p.1) ∨
      g ∈ S.image (algebraMap X.K K₁)) → g ∈ h_step_55752 := by
    intro g hg
    simp only [h_step_55752, Finset.mem_union, or_assoc]
    exact hg
  have aux_sym_2124 := values V.U V.J V.F V.𝔸
  have h_step_38069 := values V.U V.J (fun _ => ℚ) h_step_8963
  have e0 := points V.U V.J V.F V.𝔸 K₁ ι₁ h_step_55752
  have e2 : ∀ᶠ i in V.U, V.𝔸.val i c ≠ 0 := aux_sym_2124.2.2.2.1 c hI
  have aux_sym_7858 : ∀ᶠ i in V.U, ∀ β, V.𝔸.val i (ι₁ (A β).det) ≠ 0 ∧ ∀ k, V.𝔸.val i (ι₁ (u β k)) ≠ 0 :=
    eventually_all.2 fun β => (aux_sym_2124.2.2.2.1 _ ((map_ne_zero ι₁).2 (hA β).1)).and
      (eventually_all.2 fun k => aux_sym_2124.2.2.2.1 _ ((map_ne_zero ι₁).2 ((hA β).2 k).1))
  have aux_sym_755 : ∀ᶠ i in V.U, ∀ β, V.𝔸.val i (h_step_14644 β).det = ((h_step_14644 β).map (V.𝔸.val i)).det ∧
      V.𝔸.val i (c * ι₁ (A β).det) = V.𝔸.val i c * V.𝔸.val i (ι₁ (A β).det) :=
    eventually_all.2 fun β => (aux_sym_2124.2.2.2.2.2.2.2 (Fin n) (h_step_14644 β)).and (V.𝔸.val_mul _ _)
  have aux_sym_6595 : ∀ᶠ i in V.U, ∀ φ : Φ, h_step_8963.val i (X.ι φ) ≠ 0 ∧
      ((h_step_8963.val i (X.ι φ) : ℚ) : V.F i) = V.𝔸.val i (ι₁ (algebraMap X.K K₁ φ)) :=
    eventually_all.2 fun φ => (h_step_38069.2.2.2.1 _ ((map_ne_zero X.ι).2 (hΦ φ φ.2))).and
      ((hj (X.ι φ)).mono fun i hi => by rw [← hi, h_step_19895])
  have h_step_33036 : ∀ᶠ i in V.U, ∀ β a k, V.𝔸.val i (h_step_14644 β a k) =
      ∑ b, V.𝔸.val i (j (e (I a) b)) * V.𝔸.val i (ι₁ (𝒯.D b (u β k) / u β k)) :=
    eventually_all.2 fun β => eventually_all.2 fun a => eventually_all.2 fun k => by
      rw [h_step_25557]
      exact eventually_sum_eq_of_number_field_lem values V.𝔸 (fun b => j (e (I a) b)) fun b => ι₁ (𝒯.D b (u β k) / u β k)
  have aux_sym_8291 : ∀ᶠ i in V.U, ∀ (φ : Φ) a, ((h_step_8963.val i ((e *ᵥ X.aux_sym_7139 X.D (φ : X.K)) (I a)) : ℚ) : V.F i) =
      ∑ b, V.𝔸.val i (j (e (I a) b)) *
        V.𝔸.val i (ι₁ (𝒯.D b (algebraMap X.K K₁ φ) / algebraMap X.K K₁ φ)) :=
    eventually_all.2 fun φ => eventually_all.2 fun a => by
      filter_upwards [hj ((e *ᵥ X.aux_sym_7139 X.D (φ : X.K)) (I a)), eventually_sum_eq_of_number_field_lem values V.𝔸
        (fun b => j (e (I a) b)) fun b => ι₁ (𝒯.D b (algebraMap X.K K₁ φ) / algebraMap X.K K₁ φ)] with i h1 h2
      rw [← h1, h_step_49257, h2]
  have aux_sym_1340 : ∀ᶠ i in V.U, ∀ c ∈ S, ht (h_step_8963.val i (X.ι c)) ≤ ε' * V.J i ∧
      ((h_step_8963.val i (X.ι c) : ℚ) : V.F i) = V.𝔸.val i (ι₁ (algebraMap X.K K₁ c)) :=
    (eventually_all_finset S).2 fun c hc =>
      (((X.mem_iff c).1 (by rw [← hκ]; exact hS c hc)) ε' hε').and
        ((hj (X.ι c)).mono fun i hi => by rw [← hi, h_step_19895])
  have aux_sym_10327 : ∀ᶠ i in V.U, M₀ ≤ V.J i := V.tendsto.eventually_ge_atTop M₀
  obtain ⟨i, ⟨z, hz⟩, ⟨a, b, h_step_37040⟩, h2, h3, h4, h5, aux_sym_10106, h7, h_step_21241, h_step_256, h_step_42554⟩ :=
    (e0.and (V.aux_sym_9646.and (e2.and (aux_sym_7858.and (aux_sym_755.and (aux_sym_6595.and (h_step_52772.and (h_step_33036.and (aux_sym_8291.and (aux_sym_1340.and aux_sym_10327)))))))))).exists
  have hG : ∀ g ∈ h_step_55752, z.val g = V.𝔸.val i (ι₁ g) := fun g hg => (hz g hg).2
  have h_step_6581 : aux_sym_5267 (fun β => V.𝔸.val i (V.ι (P.aux_sym_10671 (𝒰.u β))))
      (fun β k => V.𝔸.val i (V.ι (𝒰.u β k))) a b =
      aux_sym_5267 (fun β => z.val (ι₀ (P.aux_sym_10671 (𝒰.u β)))) (fun β k => z.val (ι₀ (𝒰.u β k))) a b := by
    congr 1
    · funext β
      rw [hG _ (aux_sym_7472 _ (.inr <| .inr <| .inl <|
        Finset.mem_image_of_mem (fun β => ι₀ (P.aux_sym_10671 (𝒰.u β))) (Finset.mem_univ β))), ← hι,
        RingHom.comp_apply]
    · funext β k
      rw [hG _ (aux_sym_7472 _ (.inr <| .inr <| .inr <| .inl <|
        Finset.mem_image_of_mem (fun p : 𝒰.B × Fin P.n => ι₀ (𝒰.u p.1 p.2)) (Finset.mem_univ (β, k)))), ← hι,
        RingHom.comp_apply]
  obtain ⟨a', b', aux_sym_6822⟩ := hbound (V.F i) z
    (fun g hg => (hz g (aux_sym_7472 g (.inl hg))).1) a b
  have hu : ∀ β k, u β k ∈ h_step_55752 := fun β k => aux_sym_7472 _ (.inr <| .inr <| .inr <| .inr <| .inr <| .inl <|
    Finset.mem_image_of_mem (fun p : B × Fin n => u p.1 p.2) (Finset.mem_univ (β, k)))
  have hβ : ∀ β, z.val (A β).det ≠ 0 ∧ (∀ k, z.val (u β k) ≠ 0) ∧
      V.𝔸.val i c * z.val (A β).det = ((h_step_14644 β).map (V.𝔸.val i)).det := fun β => by
    have h_step_8017 : z.val (A β).det = V.𝔸.val i (ι₁ (A β).det) := hG _ (aux_sym_7472 _ (.inr <| .inr <| .inr <| .inr <| .inl <|
      Finset.mem_image_of_mem (fun β => (A β).det) (Finset.mem_univ β)))
    refine ⟨by rw [h_step_8017]; exact (h3 β).1, fun k => by rw [hG _ (hu β k)]; exact (h3 β).2 k, ?_⟩
    rw [h_step_8017, ← (h4 β).2, ← aux_sym_6395, (h4 β).1]
  have h_step_5570 : ∀ β k, AuxNs562 N₂ (z.val (u β k)) (fun a => (h_step_14644 β).map (V.𝔸.val i) a k)
      (fun φ : Φ => ((h_step_8963.val i (X.ι φ) : ℚ) : V.F i))
      (fun φ a => ((h_step_8963.val i ((e *ᵥ X.aux_sym_7139 X.D (φ : X.K)) (I a)) : ℚ) : V.F i)) := by
    intro β k
    have hx := aux_sym_4200 (V.F i) z (fun g hg => (hz g (aux_sym_7472 g (.inr <| .inl hg))).1) (u β k)
      (Finset.mem_image_of_mem (fun p : B × Fin n => u p.1 p.2) (Finset.mem_univ (β, k)))
    have hf : (fun φ : Φ => z.val (algebraMap X.K K₁ φ)) = fun φ : Φ => ((h_step_8963.val i (X.ι φ) : ℚ) : V.F i) := by
      funext φ
      rw [(h5 φ).2, hG _ (aux_sym_7472 _ (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl <|
        Finset.mem_image_of_mem (algebraMap X.K K₁) φ.2))]
    rw [hf] at hx
    refine of_number_field_sum_lem hx (fun a b => V.𝔸.val i (j (e (I a) b))) (fun a => ?_) (fun φ a => ?_)
    · rw [Matrix.map_apply, h7 β a k]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hG _ (aux_sym_7472 _ (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl <|
        Finset.mem_image_of_mem (fun p : B × Fin n × Fin X.s => 𝒯.D p.2.2 (u p.1 p.2.1) / u p.1 p.2.1)
          (Finset.mem_univ (β, k, b))))]
    · rw [h_step_21241 φ a]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hG _ (aux_sym_7472 _ (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inl <|
        Finset.mem_image_of_mem (fun p : Φ × Fin X.s => 𝒯.D p.2 (algebraMap X.K K₁ p.1) / algebraMap X.K K₁ p.1)
          (Finset.mem_univ (φ, b))))]
  have hsum := hC (V.F i) B Φ (fun β => z.val (A β).det) (fun β k => z.val (u β k))
    (fun β => (h_step_14644 β).map (V.𝔸.val i)) (V.𝔸.val i c) (fun φ => h_step_8963.val i (X.ι φ))
    (fun φ a => h_step_8963.val i ((e *ᵥ X.aux_sym_7139 X.D (φ : X.K)) (I a))) E (2 * η * V.J i) (by simp) h2 hβ
    (fun φ => (h5 φ).1) hE (of_finset_lem_274 aux_sym_10106 I) h_step_5570 a' b'
  have h_step_43670 : ∑ c ∈ S, ht (z.val (algebraMap X.K K₁ c)) ≤ S.card * (ε' * V.J i) := by
    calc ∑ c ∈ S, ht (z.val (algebraMap X.K K₁ c)) ≤ ∑ _c ∈ S, ε' * V.J i := by
          refine Finset.sum_le_sum fun c hc => ?_
          rw [hG _ (aux_sym_7472 _ (.inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <| .inr <|
            Finset.mem_image_of_mem (algebraMap X.K K₁) hc)), ← (h_step_256 c hc).2, aux_lem_3285]
          exact (h_step_256 c hc).1
      _ = S.card * (ε' * V.J i) := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [h_step_6581] at h_step_37040
  rw [V.degree i] at aux_sym_6822 hsum
  have h_step_35628 : 0 ≤ V.J i := h_step_43671.trans h_step_42554
  have aux_sym_5336 : (d : ℝ) * (n * (2 * η * V.J i)) ≤ ε / 4 * V.J i := by
    have h := mul_nonneg (mul_nonneg hη.le (by positivity : (0 : ℝ) ≤ d + n + 1)) h_step_35628
    have h' : η * (8 * ((d : ℝ) + 1) * ((n : ℝ) + 1)) * V.J i = ε * V.J i := by rw [h_step_48699]
    linarith
  have aux_sym_5555 : (d : ℝ) * (S.card * (ε' * V.J i)) ≤ ε / 4 * V.J i := by
    have h := mul_nonneg (mul_nonneg hε'.le (by positivity : (0 : ℝ) ≤ d + S.card + 1)) h_step_35628
    have h' : ε' * (4 * ((d : ℝ) + 1) * ((S.card : ℝ) + 1)) * V.J i = ε * V.J i := by rw [h_step_28476]
    linarith
  have h_step_7816 : ε / 2 * M₀ = d * |C| + d * N₁ + ε / 2 := by
    rw [h_step_40612]
    field_simp
  have aux_sym_3657 : ε / 2 * M₀ ≤ ε / 2 * V.J i := mul_le_mul_of_nonneg_left h_step_42554 (by positivity)
  have h_step_21744 : (d : ℝ) * C ≤ d * |C| := mul_le_mul_of_nonneg_left (le_abs_self C) (Nat.cast_nonneg d)
  have h_step_17771 := mul_le_mul_of_nonneg_left h_step_43670 (Nat.cast_nonneg (α := ℝ) d)
  linarith [h_step_37040, aux_sym_6822, hsum, aux_sym_5336, aux_sym_5555, h_step_7816, aux_sym_3657, h_step_21744, h_step_17771]

end aux_sym_5167.V.aux_sym_6479.aux_sym_340
