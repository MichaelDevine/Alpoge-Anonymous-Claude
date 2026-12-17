import Proofs.IntermediateField.IntermediateFieldDerivationMatrixDefs
import Proofs.Galois.GaloisIntermediateFieldMatrixIff

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs18

open Module AuxNs6291
open scoped NNReal Classical

namespace AuxStruct286

section Span

variable {R K M : Type} [CommRing R] [Field K] [Algebra R K] [AddCommGroup M] [Module K M] [Module R M]
  [IsScalarTower R K M]

theorem submodule_lem_7 (c : K) (S : Set M) :
    Submodule.span R ((c • ·) '' S) =
      (Submodule.span R S).map (DistribSMul.toLinearMap R M c) := by
  rw [← Submodule.span_image]
  rfl

theorem submodule_iff_lem_15 {c : K} (hc : c ≠ 0) (S : Set M) (w : M) :
    w ∈ Submodule.span R ((c • ·) '' S) ↔ c⁻¹ • w ∈ Submodule.span R S := by
  rw [submodule_lem_7, Submodule.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [inv_smul_smul₀ hc] using hy
  · intro h
    exact ⟨_, h, by simp [smul_inv_smul₀ hc]⟩

end Span

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {ρ r : ℕ}

theorem aux_lem_37 {ι : Type} {V : ValuationSubring F} (s : Finset ι) (a : V.ValueGroup) (f : ι → V.ValueGroup) :
    (s.sup fun i => a * f i) = a * s.sup f := by
  induction s using Finset.induction_on with
  | empty => simp [bot_eq_zero]
  | insert i s hi ih =>
    rw [Finset.sup_insert, Finset.sup_insert, ih]
    exact (Monotone.map_sup (f := (a * ·)) (fun _ _ h => mul_le_mul_right h a) _ _).symm

theorem alg_hom_eq_lem_71 {V : ValuationSubring F} (hV : ∀ a, algebraMap Ω F a ∈ V) {c : Ω} (hc : c ≠ 0) :
    V.valuation (algebraMap Ω F c) = 1 :=
  (V.valuation_eq_one_iff ⟨_, hV c⟩).1
    (IsUnit.of_mul_eq_one (a := (⟨_, hV c⟩ : V)) ⟨_, hV c⁻¹⟩ (by ext; simp [hc]))

variable {c : Ω} (d : Finset (AuxNs5020 Ω F ρ))

theorem finset_lem_51 : ((aux_sym_4847 (d.image (AuxNs5020.aux_sym_10448 c)) : Finset (Fin ρ → Ω)) : Set (Fin ρ → Ω)) =
    (c • ·) '' (aux_sym_4847 d : Set (Fin ρ → Ω)) := by
  simp only [aux_sym_4847, Finset.coe_image, Set.image_image]
  rfl

theorem alg_hom_finset_lem_3 : ((aux_sym_7356 (d.image (AuxNs5020.aux_sym_10448 c)) : Finset (aux_sym_5458 F ρ)) : Set (aux_sym_5458 F ρ)) =
    (algebraMap Ω F c • ·) '' (aux_sym_7356 d : Set (aux_sym_5458 F ρ)) := by
  simp only [aux_sym_7356, Finset.coe_image, Set.image_image]
  congr 1
  funext i
  exact (algebraMap_smul F c i.g).symm

theorem alg_hom_eq_lem_394 (V : ValuationSubring F) :
    aux_sym_6786 (d.image (AuxNs5020.aux_sym_10448 c)) V = V.valuation (algebraMap Ω F c) * aux_sym_6786 d V := by
  unfold aux_sym_6786
  rw [Finset.sup_image, ← aux_lem_37]
  congr 1
  funext i
  simp [AuxNs5020.aux_sym_10448, Algebra.smul_def]

theorem alg_hom_eq_lem_226 (V : ValuationSubring F) :
    aux_sym_178 (d.image (AuxNs5020.aux_sym_10448 c)) V = V.valuation (algebraMap Ω F c) * aux_sym_178 d V := by
  unfold aux_sym_178
  rw [Finset.sup_image, ← aux_lem_37]
  congr 1
  funext i
  simp [AuxNs5020.aux_sym_10448, Algebra.smul_def]

variable {d}

theorem eq_of_valuation_nnreal_lem_14 (b : Valuation Ω ℝ≥0) (hc : c ≠ 0) : aux_decl_65 b (d.image (AuxNs5020.aux_sym_10448 c)) = aux_decl_65 b d := by
  ext v
  simp only [aux_decl_65, Set.mem_ofPred_eq, Finset.forall_mem_image]
  refine forall₂_congr fun i _ => ?_
  rw [finset_lem_51, submodule_iff_lem_15 hc, smul_smul]
  have h : c⁻¹ * (i.aux_sym_10448 c).c = i.c := by simp [AuxNs5020.aux_sym_10448, hc]
  rw [h]

theorem alg_hom_lem_61 {E P : Set (Fin ρ → Ω)} {G : Set (aux_sym_5458 F ρ)} {V : ValuationSubring F} {u x σ : F}
    (hc : c ≠ 0) (h : AuxNs38 E P G V u x σ) :
    AuxNs38 E ((c • ·) '' P) ((algebraMap Ω F c • ·) '' G) V (algebraMap Ω F c * u) x (algebraMap Ω F c * σ) := by
  obtain ⟨p, hp, ⟨c₀, p₀, hp₀, rfl⟩, w, hw⟩ := h
  refine ⟨c₀ • p₀, hp, ⟨c₀ / c, c • p₀, ⟨p₀, hp₀, rfl⟩, ?_⟩, algebraMap Ω F c • w, ?_⟩
  · rw [smul_smul, div_mul_cancel₀ _ hc]
  have key : (fun e => (algebraMap Ω F c * u) • up F e) '' E ∪
      {((algebraMap Ω F c * u) / x) • up F (c₀ • p₀), (algebraMap Ω F c • w, algebraMap Ω F c * σ)} =
      (algebraMap Ω F c • ·) '' ((fun e => u • up F e) '' E ∪ {(u / x) • up F (c₀ • p₀), (w, σ)}) := by
    rw [Set.image_union, Set.image_pair, Set.image_image]
    congr 1
    · congr 1
      funext e
      rw [smul_smul]
    · rw [smul_smul, mul_div_assoc]
      rfl
  rw [key, submodule_lem_7, submodule_lem_7, hw]

variable {t : Ω} {E : Ext Ω F ρ r} {n : ℕ} {b : Valuation Ω ℝ≥0}

theorem aux_lem_5828 (hc : c ≠ 0) (h : aux_sym_7570 E n d) : aux_sym_7570 E n (d.image (AuxNs5020.aux_sym_10448 c)) where
  base := by
    obtain ⟨⟨i, hi, hci⟩, hs⟩ := h.base
    refine ⟨⟨i.aux_sym_10448 c, Finset.mem_image_of_mem _ hi, mul_ne_zero hc hci⟩, ?_⟩
    rw [finset_lem_51, eq_top_iff]
    intro v _
    rw [submodule_iff_lem_15 hc, hs]
    trivial
  sec V hV := by
    have h1 := alg_hom_eq_lem_71 hV hc
    obtain ⟨h₁, h₂, h₃⟩ := h.sec V hV
    refine ⟨by rw [alg_hom_eq_lem_394, h1, one_mul, h₁], by rw [alg_hom_eq_lem_226, h1, one_mul, h₂], ?_⟩
    intro i' hi' j
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hi'
    have e : (i.aux_sym_10448 c).g.1 j - (i.aux_sym_10448 c).g.2 * E.aux_sym_260 V j = algebraMap Ω F c * (i.g.1 j - i.g.2 * E.aux_sym_260 V j) := by
      simp only [AuxNs5020.aux_sym_10448, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply]
      simp only [Algebra.smul_def]
      ring
    rw [alg_hom_eq_lem_394, h1, one_mul, e, map_mul, h1, one_mul]
    exact h₃ i hi j

theorem aux_lem_18083 (hc : c ≠ 0) {V : ValuationSubring F} (h : AuxNs3805 t E b d V) : AuxNs3805 t E b (d.image (AuxNs5020.aux_sym_10448 c)) V := by
  have hC : algebraMap Ω F c ≠ 0 := (map_ne_zero _).2 hc
  obtain ⟨u, x, σ, hu, hx, hσ, hvu, hxV, h_step_45126, heq⟩ := h
  refine ⟨algebraMap Ω F c * u, x, algebraMap Ω F c * σ, mul_ne_zero hC hu, hx, mul_ne_zero hC hσ,
    by rw [map_mul, hvu, alg_hom_eq_lem_394], hxV, ?_, ?_⟩
  · rw [eq_of_valuation_nnreal_lem_14 b hc, finset_lem_51, alg_hom_finset_lem_3]
    exact alg_hom_lem_61 hc h_step_45126
  · rw [map_mul] at heq
    have := congrArg (V.valuation (algebraMap Ω F c) ^ 3 * ·) heq
    simp only [map_mul, mul_pow] at this ⊢
    simpa only [mul_assoc, mul_left_comm] using this

theorem aux_lem_6801 (hc : c ≠ 0) {V : ValuationSubring F} (h : submoduleDef_63 E d V) : submoduleDef_63 E (d.image (AuxNs5020.aux_sym_10448 c)) V := by
  have hC : algebraMap Ω F c ≠ 0 := (map_ne_zero _).2 hc
  intro i' hi'
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hi'
  have h_step_10179 : {ω | ∃ i' ∈ d.image (AuxNs5020.aux_sym_10448 c), ∃ i'' ∈ d.image (AuxNs5020.aux_sym_10448 c), ω = i'.s • aux_decl_102 E.a E.X.D i''.φ} =
      (algebraMap Ω F c • ·) '' {ω | ∃ i' ∈ d, ∃ i'' ∈ d, ω = i'.s • aux_decl_102 E.a E.X.D i''.φ} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨aux_sym_7635, h1, rfl⟩, _, ⟨aux_sym_4725, h2, rfl⟩, rfl⟩
      exact ⟨_, ⟨aux_sym_7635, h1, aux_sym_4725, h2, rfl⟩, by rw [show (aux_sym_7635.aux_sym_10448 c).s = algebraMap Ω F c * aux_sym_7635.s from Algebra.smul_def c aux_sym_7635.s, mul_smul]; rfl⟩
    · rintro ⟨_, ⟨aux_sym_7635, h1, aux_sym_4725, h2, rfl⟩, rfl⟩
      exact ⟨_, ⟨aux_sym_7635, h1, rfl⟩, _, ⟨aux_sym_4725, h2, rfl⟩, by rw [show (aux_sym_7635.aux_sym_10448 c).s = algebraMap Ω F c * aux_sym_7635.s from Algebra.smul_def c aux_sym_7635.s, mul_smul]; rfl⟩
  have h_step_40165 : aux_sym_7793 E.κ (i.aux_sym_10448 c).g = algebraMap Ω F c • aux_sym_7793 E.κ i.g := by
    rw [← aux_eq_lem_9958, ← aux_eq_lem_9958, ← map_smul]
    congr 1
    exact (algebraMap_smul F c i.g).symm
  rw [h_step_10179, submodule_iff_lem_15 hC, h_step_40165, inv_smul_smul₀ hC]
  exact h i hi

theorem aux_lem_19569 {μ : aux_sym_9762 Ω F → ℝ} (h : algHomDef_2 t E b d μ) : algHomDef_2 t E b (d.image (AuxNs5020.aux_sym_10448 c)) μ := by
  intro y V hV
  obtain ⟨c₀, hc₀, hl, hle⟩ := h y V hV
  refine ⟨c₀, hc₀, hl, ?_⟩
  rw [alg_hom_eq_lem_394, alg_hom_eq_lem_226]
  have := mul_le_mul_right hle (V.valuation (algebraMap Ω F c) ^ 3)
  simp only [mul_pow] at this ⊢
  simpa only [mul_assoc, mul_left_comm] using this

theorem aux_eq_lem_10987 [AuxNs699 Ω F] (hM : auxDef_6758) (hC : algHomDef_173) (X : Frame Ω F) (μ : aux_sym_9762 Ω F → ℝ) (m : ℤ)
    {a : Ω} (ha : a ≠ 0) (q : F) : sum_aux_3 X μ m (a • q) = sum_aux_3 X μ m q := by
  have : aux_decl_448 Ω (a • q) = aux_decl_448 Ω q := by
    unfold aux_decl_448
    congr 1
    funext P
    rw [Algebra.smul_def]
    exact P.alg_hom_eq_lem_51 hM hC ha q
  rw [sum_aux_3, sum_aux_3, this]

theorem of_finset_lem_186 [AuxNs699 Ω F] (hM : auxDef_6758) (hO : algHomDef_173) (hc : c ≠ 0) {μ : aux_sym_9762 Ω F → ℝ}
    {𝒱 : Finset (ValuationSubring F)} {z : ℝ} (h : AuxNs20 t E n b d μ 𝒱 z) :
    AuxNs20 t E n b (d.image (AuxNs5020.aux_sym_10448 c)) μ 𝒱 z where
  aux_sym_8590 := h.aux_sym_8590
  depth := aux_lem_19569 h.depth
  top q hq aux_sym_2439 aux_sym_6589 := by
    have hq' : c⁻¹ • q ≠ 0 := by
      rw [Algebra.smul_def]
      exact mul_ne_zero ((map_ne_zero _).2 (inv_ne_zero hc)) aux_sym_2439
    have := h.top (c⁻¹ • q) (Submodule.smul_mem _ _ hq) hq' fun V hV => by
      have e : V.valuation (algebraMap Ω F c⁻¹) * V.valuation (algebraMap Ω F c) = 1 := by
        rw [← map_mul, ← map_mul, inv_mul_cancel₀ hc, map_one, map_one]
      rw [Algebra.smul_def, map_mul, aux_sym_6589 V hV, alg_hom_eq_lem_226, ← mul_assoc, e, one_mul]
    rwa [aux_eq_lem_10987 hM hO _ _ _ (inv_ne_zero hc)] at this
  twist q hq aux_sym_2439 aux_sym_6589 := by
    have hq' : c⁻¹ • q ≠ 0 := by
      rw [Algebra.smul_def]
      exact mul_ne_zero ((map_ne_zero _).2 (inv_ne_zero hc)) aux_sym_2439
    have := h.twist (c⁻¹ • q) (Submodule.smul_mem _ _ hq) hq' fun V hV => by
      have e : V.valuation (algebraMap Ω F c⁻¹) * V.valuation (algebraMap Ω F c) = 1 := by
        rw [← map_mul, ← map_mul, inv_mul_cancel₀ hc, map_one, map_one]
      rw [Algebra.smul_def, map_mul, aux_sym_6589 V hV, alg_hom_eq_lem_394, ← mul_assoc, e, one_mul]
    rwa [aux_eq_lem_10987 hM hO _ _ _ (inv_ne_zero hc)] at this
  can := h.can

theorem aux_lem_26570 (hc : c ≠ 0) (h : AuxNs781 L t E n b d) : AuxNs781 L t E n b (d.image (AuxNs5020.aux_sym_10448 c)) where
  adm := aux_lem_5828 hc h.adm
  aux_sym_3124 V hV := aux_lem_18083 hc (h.aux_sym_3124 V hV)
  log V hV := aux_lem_6801 hc (h.log V hV)
  fld_1326 := by
    rw [eq_of_valuation_nnreal_lem_14 b hc]
    exact h.fld_1326

theorem aux_lem_29699 (hc : c ≠ 0) {z y : ℝ} (h : matrixDetSubmoduleDef_4 E b d z y) : matrixDetSubmoduleDef_4 E b (d.image (AuxNs5020.aux_sym_10448 c)) z y := by
  unfold matrixDetSubmoduleDef_4 at h ⊢
  rw [eq_of_valuation_nnreal_lem_14 b hc]
  exact h

end AuxStruct286

open AuxStruct286 in
theorem aux_sym_5964 : auxDef_3791 := by
  intro k L Ω F _ _ _ _ _ _ t _ _ ρ r E η ξ _ b n d y c hc hG
  obtain ⟨hF, z, μ, 𝒱, hP, hC⟩ := hG
  exact ⟨aux_lem_26570 hc hF, z, μ, 𝒱, aux_lem_29699 hc hP, of_finset_lem_186 k.aux_sym_5632.aux_sym_7194 k.aux_sym_5632.fld_124 hc hC⟩

end aux_sym_5167.AuxNs6225.AuxNs18
