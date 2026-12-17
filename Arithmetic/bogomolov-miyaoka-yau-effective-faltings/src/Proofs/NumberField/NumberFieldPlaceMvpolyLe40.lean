module
public import Proofs.NumberField.NumberFieldPlaceMvpoly71
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlaceEqZero2
public import Proofs.NumberField.NumberFieldPlaceIdealNeZero2
public import Proofs.NumberField.NumberFieldPlaceMvpolyLe47

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294
open NumberField Height Module MvPolynomial IsDedekindDomain aux_sym_5167.V AuxNs5603 AuxNs3048

private theorem le_of_mvpoly_lem_116 {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    (ω : AuxNs3590 ρ) (R : ℕ) : 1 ≤ auxDef_8181 ω R := by
  unfold auxDef_8181
  have : (0 : ℝ) ≤ 2 * ω.g * (∑ p : Fin ω.g × Fin (r + 1) × Fin (r + 1),
      (ω.c p.1 p.2.1 p.2.2).support.card) * (R : ℝ) ^ 2 := by positivity
  linarith

private theorem aux_lem_19674 {h_step_22620 h_step_1432 X Y Z aux_sym_10091 hP hξ C₁ C₀ ε L : ℝ} (hcmp : h_step_22620 ≤ h_step_1432 + X + Y + Z)
    (h_step_41594 : h_step_1432 ≤ ε * hP + C₁ * (1 + L)) (aux_sym_7917 : Z ≤ aux_sym_10091) (hH : hP ≤ hξ + C₀) (hε : 0 < ε) (hL : 1 ≤ 1 + L) :
    h_step_22620 ≤ ε * hξ + 1 * aux_sym_10091 + (|C₁| + ε * |C₀| + |X| + |Y|) * (1 + L) := by
  have gen : ∀ x : ℝ, x ≤ |x| * (1 + L) := fun x =>
    (le_abs_self x).trans (le_mul_of_one_le_right (abs_nonneg x) hL)
  have e1 : C₁ * (1 + L) ≤ |C₁| * (1 + L) := mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
  have e2 : ε * C₀ ≤ ε * |C₀| * (1 + L) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (gen _) hε.le
  have aux_sym_7858 := gen X
  have aux_sym_755 := gen Y
  have h_step_5167 := mul_le_mul_of_nonneg_left hH hε.le
  rw [mul_add] at h_step_5167
  rw [add_mul, add_mul, add_mul]
  linarith

set_option maxHeartbeats 1000000 in
theorem aux_lem_15018 : AuxNs5603 := by
  intro h_step_36822 k _ _ r ι ρ hρ ω K _ _ o ξ Φ B _ u i hu
  classical
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have := Fintype.ofFinite B
  obtain ⟨lam, aux_sym_6910⟩ := aux_lem_11435 Φ.e Φ.independent
  have h_step_52872 : ξ o = 1 := Φ.aux_sym_9201.2.1
  have h_step_6787 : ω.Λ o = ∅ := Φ.aux_sym_9201.1
  set P := intermediateFieldDerivationMvpolyDef_9 ξ o h_step_52872 Φ.adjoin Φ.D with hP
  have hPJ : ∀ y : Fin Φ.n → K, P.aux_sym_10671 y = matrixDetDef_17 Φ y := fun y =>
    matrix_det_eq_lem_82 ξ o h_step_52872 Φ.adjoin Φ.D y
  have hu0 : ∀ β, u β ≠ 0 := fun β h => hu β (by rw [h, map_zero])
  set U : Finset K := Finset.univ.image (fun p : Fin (r + 1) × (Fin (r + 1) → Bool) × Fin (r + 1) =>
    aux_sym_2394 ξ p.1 p.2.1 p.2.2) ∪ Finset.univ.image u with hU
  have h_step_40779 : ∀ b β l, aux_sym_2394 ξ b β l ∈ U := fun b β l => by
    rw [hU]; exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨(b, β, l), Finset.mem_univ _, rfl⟩)
  have h_step_4437 : ∀ β, u β ∈ U := fun β => by
    rw [hU]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem u (Finset.mem_univ β))
  have h_step_50480 : ∀ b β (x : K), x ∈ U → ∀ t : Fin (r + 2), aux_sym_2772 ξ b β x t ∈ U := by
    intro b β x hx t
    refine Fin.cases ?_ (fun l => ?_) t
    · simpa [aux_sym_2772] using hx
    · simpa [aux_sym_2772] using h_step_40779 b β l
  haveI : Fintype (AuxNs100 P U) := AuxNs3048.instFintypeAuxNs100 P U
  set aux_sym_6147 : AuxNs100 P U → Fin P.n → P.K := fun f m => ((f.1 m).1 : K) with huF
  have h_step_2073 : ∀ y : Fin Φ.n → K, (∀ m, y m ∈ U) → matrixDetDef_17 Φ y ≠ 0 →
      ∃ f : AuxNs100 P U, ∀ m, ((f.1 m).1 : K) = y m := fun y hy aux_sym_5952 => by
    have hJ' : P.aux_sym_10671 y ≠ 0 := by rw [hPJ]; exact aux_sym_5952
    exact ⟨⟨fun m => ⟨y m, hy m⟩, aux_ne_zero_lem_829 P hJ', hJ'⟩, fun _ => rfl⟩
  set h_step_46250 : Fin (r + 1) → (Fin (r + 1) → Bool) → K := fun b β => aux_sym_2394 ξ b β o with h_step_28530
  set aux_sym_2608 : B → Fin Φ.n → Fin (Φ.n + 1) := fun β m => if m = i β then 0 else m.succ with h_step_18954
  have h_step_53882 : AuxNs1237 Φ lam 1 h_step_46250 Fin.succ := fun b β hb hβ =>
    matrix_det_eq_lem_66 hρ Φ lam aux_sym_6910 hb β hβ (aux_sym_2394 ξ b β o)
  have h_step_4078 : ∀ β, AuxNs1237 Φ lam (Φ.D (i β) (u β) / u β) (fun _ _ => u β) (aux_sym_2608 β) :=
    fun β b β' hb hβ' => sum_eq_lem_391 hρ Φ lam aux_sym_6910 hb β' hβ' (u β) (i β)
  set h_step_32604 : Finset K := Finset.univ.image (fun p : Fin (r + 1) × (Fin (r + 1) → Bool) × (Fin Φ.n → Fin (r + 2)) =>
      matrixDetDef_17 Φ fun m => aux_sym_2772 ξ p.1 p.2.1 (h_step_46250 p.1 p.2.1) (p.2.2 m)) ∪
    Finset.univ.image (fun p : B × Fin (r + 1) × (Fin (r + 1) → Bool) × (Fin Φ.n → Fin (r + 2)) =>
      matrixDetDef_17 Φ fun m => aux_sym_2772 ξ p.2.1 p.2.2.1 (u p.1) (p.2.2.2 m)) with h_step_18984
  set G₂ : Finset K := auxDef_9138 ω lam ξ ∪ U ∪ U.image (·⁻¹) ∪ h_step_32604 ∪
    Finset.univ.image (fun β => Φ.D (i β) (u β) / u β) with hG₂
  obtain ⟨R, hR, h_step_44942⟩ := number_field_place_le_of_finset_lem_3 (finsetCoeffIUnionDef ω lam)
  obtain ⟨G₀, C₀, hC₀⟩ := number_field_finrank_le_lem_36 ξ o h_step_52872 Φ.adjoin Φ.D
  set intermediateFieldDef_6 : ℝ := (((r : ℝ) + 2) * auxDef_8181 ω R) ^ Φ.n with h_step_29338
  have h_step_25472 : 1 ≤ intermediateFieldDef_6 := by
    have h1 : 1 ≤ auxDef_8181 ω R := le_of_mvpoly_lem_116 ω R
    exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by have := (r.cast_nonneg : (0 : ℝ) ≤ r); linarith) h1)
  refine ⟨1, fun ε hε => ?_⟩
  obtain ⟨G₁, hG₁⟩ := h_step_36822 P (AuxNs100 P U) aux_sym_6147 (fun f m => f.2.1 m) (fun f => f.2.2) ε hε
  refine ⟨G₁ ∪ G₀ ∪ G₂, fun d => ?_⟩
  obtain ⟨C₁, hC₁⟩ := hG₁ d trivial
  refine ⟨|C₁| + ε * |C₀ d| + |d * Real.log intermediateFieldDef_6| + |2 * Φ.n * (d * Real.log R)|, ?_⟩
  intro F _ _ hd z h_step_21571 aux_sym_6646 t ⟨a, b, ht⟩
  subst ht hd
  have hA₁ : ∀ g ∈ G₁, g ∈ z.A := fun g hg => h_step_21571 g (Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl hg))))
  have hA₀ : ∀ g ∈ G₀, g ∈ z.A := fun g hg => h_step_21571 g (Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inr hg))))
  have hA₂ : ∀ g ∈ G₂, g ∈ z.A := fun g hg => h_step_21571 g (Finset.mem_union.2 (Or.inr hg))
  have h_step_32086 : ∀ g ∈ auxDef_9138 ω lam ξ, g ∈ z.A := fun g hg => hA₂ g (by
    rw [hG₂]; exact Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl
      (Finset.mem_union.2 (Or.inl hg))))))))
  have h_step_43301 : ∀ x ∈ U, x ∈ z.A := fun x hx => hA₂ x (by
    rw [hG₂]; exact Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl
      (Finset.mem_union.2 (Or.inr hx))))))))
  have h_step_28565 : ∀ x ∈ U, x⁻¹ ∈ z.A := fun x hx => hA₂ _ (by
    rw [hG₂]; exact Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inr
      (Finset.mem_image_of_mem _ hx)))))))
  have h_step_24902 : ∀ (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (τ : Fin Φ.n → Fin (r + 2)),
      matrixDetDef_17 Φ (fun m => aux_sym_2772 ξ b β (h_step_46250 b β) (τ m)) ∈ z.A := fun b β τ => hA₂ _ (by
    rw [hG₂]; refine Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inr ?_)))
    rw [h_step_18984]; exact Finset.mem_union.2 (Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ (b, β, τ)))))
  have h_step_17738 : ∀ β (b : Fin (r + 1)) (β' : Fin (r + 1) → Bool) (τ : Fin Φ.n → Fin (r + 2)),
      matrixDetDef_17 Φ (fun m => aux_sym_2772 ξ b β' ((fun _ _ => u β) b β') (τ m)) ∈ z.A := fun β b β' τ => hA₂ _ (by
    rw [hG₂]; refine Finset.mem_union.2 (Or.inl (Finset.mem_union.2 (Or.inr ?_)))
    rw [h_step_18984]; exact Finset.mem_union.2 (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ (β, b, β', τ)))))
  have h_step_290 : ∀ β, Φ.D (i β) (u β) / u β ∈ z.A := fun β => hA₂ _ (by
    rw [hG₂]; exact Finset.mem_union.2 (Or.inr (Finset.mem_image_of_mem _ (Finset.mem_univ β))))
  have hUne : ∀ x ∈ U, x ≠ 0 → z.val x ≠ 0 := fun x hx h0 => aux_lem_253 z (h_step_43301 x hx) (h_step_28565 x hx) h0
  have hQ : ∀ q : ℚ, ((q : ℚ) : K) ∈ z.A := fun q => by simpa using aux_sym_6646 (q : k)
  have h_step_20973 : ∀ c ∈ finsetCoeffIUnionDef ω lam, ∀ w : FinitePlace F, w ((R : F) * aux_sym_10811 z aux_sym_6646 c) ≤ 1 :=
    fun c hc => (h_step_44942 F (aux_sym_10811 z aux_sym_6646) c hc).1
  have h_step_27389 : ∀ c ∈ finsetCoeffIUnionDef ω lam, ∀ v : InfinitePlace F, v (aux_sym_10811 z aux_sym_6646 c) ≤ R :=
    fun c hc => (h_step_44942 F (aux_sym_10811 z aux_sym_6646) c hc).2
  have h_step_49849 : z.val (ξ o) = 1 := by rw [h_step_52872, aux_lem_319]
  set aux_sym_4775 : Option B → F := fun β => β.elim 1 fun β => z.val (Φ.D (i β) (u β) / u β) with h_step_34372
  set aux_sym_10153 : Option B → Unit → F := fun β _ => β.elim 1 fun β => z.val (u β) with h_step_22072
  have h_step_53496 : ∀ v : InfinitePlace F, ∃ f : AuxNs100 P U,
      Real.log (v (aux_sym_4775 (a v))) ≤ Real.log intermediateFieldDef_6 + Real.log (v (z.val (P.aux_sym_10671 (aux_sym_6147 f)))) := by
    intro v
    have key : ∀ (q : K) (u₀ : Fin (r + 1) → (Fin (r + 1) → Bool) → K) (J : Fin Φ.n → Fin (Φ.n + 1)),
        AuxNs1237 Φ lam q u₀ J → q ∈ z.A → (∀ b β, u₀ b β ∈ U) →
        (∀ (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (τ : Fin Φ.n → Fin (r + 2)),
          matrixDetDef_17 Φ (fun m => aux_sym_2772 ξ b β (u₀ b β) (τ m)) ∈ z.A) →
        z.val q ≠ 0 → ∃ f : AuxNs100 P U, v (z.val q) ≤ intermediateFieldDef_6 * v (z.val (P.aux_sym_10671 (aux_sym_6147 f))) := by
      intro q u₀ J hq h_step_26342 h_step_22970 h_step_46070 aux_sym_2439
      obtain ⟨b', β', τ, hle⟩ := of_number_field_place_lem_14 hρ Φ lam z aux_sym_6646 h_step_32086 R h_step_27389 q u₀ J hq h_step_26342 h_step_46070 v
      have aux_sym_5952 : matrixDetDef_17 Φ (fun m => aux_sym_2772 ξ b' β' (u₀ b' β') (τ m)) ≠ 0 := by
        intro h
        rw [h, aux_sym_290, map_zero, mul_zero] at hle
        exact (not_le.2 (InfinitePlace.pos_iff.2 aux_sym_2439)) hle
      obtain ⟨f, hf⟩ := h_step_2073 _ (fun m => h_step_50480 b' β' _ (h_step_22970 b' β') (τ m)) aux_sym_5952
      refine ⟨f, ?_⟩
      have hfe : aux_sym_6147 f = fun m => aux_sym_2772 ξ b' β' (u₀ b' β') (τ m) := funext hf
      rw [hfe, hPJ]
      exact hle
    have h_step_51460 : ∀ x y : ℝ, 0 < x → 0 ≤ y → x ≤ intermediateFieldDef_6 * y → Real.log x ≤ Real.log intermediateFieldDef_6 + Real.log y := by
      intro x y hx hy h
      have hy' : 0 < y := by
        rcases hy.lt_or_eq with hy' | hy'
        · exact hy'
        · rw [← hy', mul_zero] at h; linarith
      rw [← Real.log_mul (by linarith) hy'.ne']
      exact Real.log_le_log hx h
    by_cases hc : ∃ β, a v = some β ∧ z.val (Φ.D (i β) (u β) / u β) ≠ 0
    · obtain ⟨β, hβ, aux_sym_8036⟩ := hc
      obtain ⟨f, hf⟩ := key _ _ _ (h_step_4078 β) (h_step_290 β) (fun _ _ => h_step_4437 β) (h_step_17738 β) aux_sym_8036
      refine ⟨f, ?_⟩
      rw [h_step_34372, hβ]
      exact h_step_51460 _ _ (InfinitePlace.pos_iff.2 aux_sym_8036) (apply_nonneg v _) hf
    · have h_step_46413 : Real.log (v (aux_sym_4775 (a v))) = 0 := by
        rcases hav : a v with _ | β
        · simp [h_step_34372]
        · have h0 : z.val (Φ.D (i β) (u β) / u β) = 0 := by
            by_contra h
            exact hc ⟨β, hav, h⟩
          simp [h_step_34372, h0]
      obtain ⟨f, hf⟩ := key 1 h_step_46250 Fin.succ h_step_53882 (one_mem _) (fun b β => h_step_40779 b β o) h_step_24902
        (by rw [aux_lem_319]; exact one_ne_zero)
      refine ⟨f, ?_⟩
      rw [h_step_46413]
      rw [aux_lem_319, map_one] at hf
      have := h_step_51460 1 _ one_pos (apply_nonneg v _) hf
      rwa [Real.log_one] at this
  have aux_sym_6804 : ∀ w : FinitePlace F, 0 ≤ Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) := fun w =>
    Real.log_nonneg (by exact_mod_cast (HeightOneSpectrum.one_lt_absNorm w.maximalIdeal).le)
  have h_step_20472 : ∀ (w : FinitePlace F) (p p' q' : Prop) [Decidable p] [Decidable p'] [Decidable q'],
      (p → p' ∨ q') → (if p then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
        (if p' then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) +
          (if q' then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
    intro w p p' q' _ _ _ h
    have := aux_sym_6804 w
    by_cases hp : p
    · rw [if_pos hp]
      rcases h hp with h' | h'
      · rw [if_pos h']; split_ifs <;> linarith
      · rw [if_pos h' (c := q')]; split_ifs <;> linarith
    · rw [if_neg hp]; split_ifs <;> linarith
  have h_step_25227 : ∀ w : FinitePlace F, 0 < w (R : F) := fun w => FinitePlace.pos_iff.2 (Nat.cast_ne_zero.2 hR.ne')
  have h_step_7959 : ∀ (w : FinitePlace F) (x y : F), x ≠ 0 → w ((R : F) ^ (2 * Φ.n) * x) ≤ w y →
      Real.log (w x) ≤ 2 * Φ.n * Real.log (w (R : F))⁻¹ + Real.log (w y) := by
    intro w x y hx h
    have hx' : 0 < w x := FinitePlace.pos_iff.2 hx
    have hpos : 0 < w ((R : F) ^ (2 * Φ.n) * x) := by
      rw [map_mul, map_pow]; exact mul_pos (pow_pos (h_step_25227 w) _) hx'
    have h2 := Real.log_le_log hpos h
    rw [map_mul, map_pow, Real.log_mul (pow_ne_zero _ (h_step_25227 w).ne') hx'.ne', Real.log_pow] at h2
    rw [Real.log_inv]
    push_cast at h2 ⊢
    linarith
  set aux_sym_5800 : FinitePlace F → Prop := fun w => ∀ o', ω.Λ o' = ∅ → ∃ j, w (z.val (ξ o')) < w (z.val (ξ j)) with hPb
  have h_step_34767 : ∀ w : FinitePlace F, ∃ f : AuxNs100 P U,
      Real.log (w (aux_sym_4775 (b w))) -
          (if ∃ t, w (aux_sym_10153 (b w) t) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) ≤
        2 * Φ.n * Real.log (w (R : F))⁻¹ + (Real.log (w (z.val (P.aux_sym_10671 (aux_sym_6147 f)))) -
          (if ∃ t, w (z.val (aux_sym_6147 f t)) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)) +
          (if aux_sym_5800 w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
    intro w
    have key : ∀ (q : K) (u₀ : Fin (r + 1) → (Fin (r + 1) → Bool) → K) (J : Fin Φ.n → Fin (Φ.n + 1)),
        AuxNs1237 Φ lam q u₀ J → q ∈ z.A → (∀ b β, u₀ b β ∈ U) →
        (∀ (b : Fin (r + 1)) (β : Fin (r + 1) → Bool) (τ : Fin Φ.n → Fin (r + 2)),
          matrixDetDef_17 Φ (fun m => aux_sym_2772 ξ b β (u₀ b β) (τ m)) ∈ z.A) →
        z.val q ≠ 0 → ∃ (f : AuxNs100 P U) (b' : Fin (r + 1)) (β' : Fin (r + 1) → Bool),
          (∀ m, w (z.val (aux_sym_6147 f m)) ≠ 1 → w (z.val (u₀ b' β')) ≠ 1 ∨ aux_sym_5800 w) ∧
          (∀ l, w (z.val (aux_sym_2394 ξ b' β' l)) ≠ 1 → aux_sym_5800 w) ∧
          Real.log (w (z.val q)) ≤ 2 * Φ.n * Real.log (w (R : F))⁻¹ +
            Real.log (w (z.val (P.aux_sym_10671 (aux_sym_6147 f)))) := by
      intro q u₀ J hq h_step_26342 h_step_22970 h_step_46070 aux_sym_2439
      obtain ⟨b', β', τ, hle, hunit⟩ := of_number_field_place_lem_19 hρ Φ lam z aux_sym_6646 h_step_32086 R h_step_20973 q u₀ J hq h_step_26342 h_step_46070 w
      have aux_sym_5952 : matrixDetDef_17 Φ (fun m => aux_sym_2772 ξ b' β' (u₀ b' β') (τ m)) ≠ 0 := by
        intro h
        rw [h, aux_sym_290, map_zero] at hle
        have hpos : 0 < w ((R : F) ^ (2 * Φ.n) * z.val q) :=
          FinitePlace.pos_iff.2 (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 hR.ne')) aux_sym_2439)
        linarith
      obtain ⟨f, hf⟩ := h_step_2073 _ (fun m => h_step_50480 b' β' _ (h_step_22970 b' β') (τ m)) aux_sym_5952
      have hfe : aux_sym_6147 f = fun m => aux_sym_2772 ξ b' β' (u₀ b' β') (τ m) := funext hf
      refine ⟨f, b', β', fun m hm => ?_, hunit, ?_⟩
      · rw [hfe] at hm
        beta_reduce at hm
        rcases Fin.eq_zero_or_eq_succ (τ m) with h | ⟨l, h⟩
        · rw [h] at hm
          exact Or.inl (by simpa [aux_sym_2772] using hm)
        · rw [h] at hm
          exact Or.inr (hunit l (by simpa [aux_sym_2772] using hm))
      · rw [hfe, hPJ]
        exact h_step_7959 w _ _ aux_sym_2439 hle
    by_cases hc : ∃ β, b w = some β ∧ z.val (Φ.D (i β) (u β) / u β) ≠ 0
    · obtain ⟨β, hβ, aux_sym_8036⟩ := hc
      obtain ⟨f, b', β', h_step_52623, -, aux_sym_5417⟩ := key _ _ _ (h_step_4078 β) (h_step_290 β) (fun _ _ => h_step_4437 β) (h_step_17738 β) aux_sym_8036
      refine ⟨f, ?_⟩
      have hp := h_step_20472 w (∃ t, w (z.val (aux_sym_6147 f t)) ≠ 1) (∃ t : Unit, w (z.val (u β)) ≠ 1) (aux_sym_5800 w)
        (fun ⟨m, hm⟩ => (h_step_52623 m hm).imp (fun h => ⟨(), h⟩) id)
      have hj : aux_sym_4775 (b w) = z.val (Φ.D (i β) (u β) / u β) := by simp only [h_step_34372, hβ, Option.elim]
      have hpo : (if ∃ t, w (aux_sym_10153 (b w) t) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) =
          (if ∃ t : Unit, w (z.val (u β)) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
        simp only [h_step_22072, hβ, Option.elim]
      rw [hj, hpo]
      linarith
    · have h_step_46413 : Real.log (w (aux_sym_4775 (b w))) = 0 := by
        rcases hbw : b w with _ | β
        · simp [h_step_34372]
        · have h0 : z.val (Φ.D (i β) (u β) / u β) = 0 := by
            by_contra h
            exact hc ⟨β, hbw, h⟩
          simp [h_step_34372, h0]
      obtain ⟨f, b', β', h_step_52623, h_step_29353, aux_sym_5417⟩ := key 1 h_step_46250 Fin.succ h_step_53882 (one_mem _) (fun b β => h_step_40779 b β o) h_step_24902
        (by rw [aux_lem_319]; exact one_ne_zero)
      refine ⟨f, ?_⟩
      rw [aux_lem_319, map_one, Real.log_one] at aux_sym_5417
      have hp := h_step_20472 w (∃ t, w (z.val (aux_sym_6147 f t)) ≠ 1) False (aux_sym_5800 w) (fun ⟨m, hm⟩ => by
        rcases h_step_52623 m hm with h | h
        · exact Or.inr (h_step_29353 o h)
        · exact Or.inr h)
      have hours : 0 ≤ (if ∃ t, w (aux_sym_10153 (b w) t) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0) := by
        split_ifs
        · exact aux_sym_6804 w
        · exact le_rfl
      rw [if_neg not_false] at hp
      rw [h_step_46413]
      linarith
  choose a' ha' using h_step_53496
  choose b' hb' using h_step_34767
  have h_step_32549 : ∀ (β : Option B) (t : Unit), aux_sym_10153 β t ≠ 0 := by
    rintro (_ | β) t
    · simp [h_step_22072]
    · simpa [h_step_22072] using hUne (u β) (h_step_4437 β) (hu0 β)
  have h_step_35500 : ∀ (f : AuxNs100 P U) m, z.val (aux_sym_6147 f m) ≠ 0 := fun f m =>
    hUne _ (f.1 m).2 (f.2.1 m)
  have hsupp : (Function.support fun w : FinitePlace F => Real.log (w (R : F))⁻¹).Finite :=
    (FinitePlace.hasFiniteMulSupport (Nat.cast_ne_zero.2 hR.ne')).subset fun w hw h1 => hw (by
      simp only [Function.mem_mulSupport, not_not] at h1
      simp [h1])
  have h_step_25493 : (Function.support fun w : FinitePlace F => 2 * (Φ.n : ℝ) * Real.log (w (R : F))⁻¹).Finite :=
    hsupp.subset fun w hw h1 => hw (by simp [h1])
  have h_step_41272 : {w | aux_sym_5800 w}.Finite := by
    have hfin : (⋃ l, {w : FinitePlace F | 1 < w (z.val (ξ l))}).Finite := by
      refine Set.finite_iUnion fun l => ?_
      by_cases hl : z.val (ξ l) = 0
      · refine Set.finite_empty.subset fun w hw => ?_
        have hlt : (1 : ℝ) < w (z.val (ξ l)) := hw
        rw [hl, map_zero] at hlt
        exact absurd hlt (by norm_num)
      · exact (FinitePlace.hasFiniteMulSupport hl).subset fun w hw => ne_of_gt hw
    refine hfin.subset fun w hw => ?_
    obtain ⟨l, hl⟩ := hw o h_step_6787
    rw [h_step_49849, map_one] at hl
    exact Set.mem_iUnion.2 ⟨l, hl⟩
  have hcmp := place_ideal_le_of_number_field_lem_3 aux_sym_4775 aux_sym_10153 a b (fun f => z.val (P.aux_sym_10671 (aux_sym_6147 f)))
    (fun f m => z.val (aux_sym_6147 f m)) a' b' h_step_32549 h_step_35500 (fun _ => Real.log intermediateFieldDef_6)
    (fun w => 2 * (Φ.n : ℝ) * Real.log (w (R : F))⁻¹) h_step_25493 aux_sym_5800 h_step_41272 ha' (fun w => by convert hb' w)
  have h_step_41594 := hC₁ F rfl z hA₁ hQ a' b'
  have hH := hC₀ F z hA₀ aux_sym_6646
  try rw [← hP] at hH
  have aux_sym_7917 := AuxNs5524.place_ideal_le_of_number_field_lem_5 ω (fun l => z.val (ξ l)) o h_step_49849 h_step_6787 aux_sym_5800 fun w h => h
  rw [place_sum_lem_2] at hcmp
  rw [← mul_finsum (fun w : FinitePlace F => Real.log (w (R : F))⁻¹) (2 * (Φ.n : ℝ))] at hcmp
  rw [place_finrank_eq_of_number_field_lem_5 hR] at hcmp
  exact aux_lem_19674 hcmp h_step_41594 aux_sym_7917 hH hε (log_le_lem_414 F)

end AuxNs3019.AuxNs3294
