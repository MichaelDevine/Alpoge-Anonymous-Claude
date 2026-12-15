import Proofs.MatrixLinear.ArtinGaloisNs2MatrixLinearPred16
import Proofs.ArtinGalois.ArtinGaloisNs2Le4

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs2

open Module CoreArithmeticNs3662
open scoped NNReal Classical Matrix

namespace MatrixLinearMapsNs2

variable {K W W' : Type} [Field K] [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W']

theorem submodule_mem_lem_406 {V : ValuationSubring K} (c : V) (w : W) : c • w = (c : K) • w := rfl

theorem ideal_mem_of_mvpoly_poly_lem_50 {V : ValuationSubring K} (f : W →ₗ[K] W') {S : Set W} {T : Set W'}
    (h : ∀ y ∈ S, f y ∈ Submodule.span V T) {y : W} (hy : y ∈ Submodule.span V S) :
    f y ∈ Submodule.span V T := by
  induction hy using Submodule.span_induction with
  | mem y hy => exact h y hy
  | zero => simp
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | smul c y _ hy => rw [submodule_mem_lem_406, map_smul]; exact matrix_linear_mem_lem_2108 c.2 hy

theorem submodule_le_lem_100 {V : ValuationSubring K} {α : Type} (d : α → W) {S S' : Set α} (hS : S ⊆ S')
    {a a' : K} (ha' : a' ≠ 0) (h : a / a' ∈ V) :
    Submodule.span V ((fun f => a • d f) '' S) ≤ Submodule.span V ((fun f => a' • d f) '' S') := by
  rw [Submodule.span_le]
  rintro _ ⟨f, hf, rfl⟩
  have e : a • d f = (a / a') • (a' • d f) := by rw [smul_smul, div_mul_cancel₀ _ ha']
  show a • d f ∈ _
  rw [e]
  exact matrix_linear_mem_lem_2108 h (Submodule.subset_span ⟨f, hS hf, rfl⟩)


section Maps

variable {Ω K : Type} [Field Ω] [Field K] [Algebra Ω K] {r n : ℕ}

theorem matrix_lt_lem_112 (c : Ω) (a : Fin r → Ω) : up K (c • a) = algebraMap Ω K c • up K a := by
  ext <;> simp [up, Algebra.smul_def]

theorem sum_eq_lem_2080 {α : Type} (A : Finset α) (c : α → Ω) (q : α → Fin r → Ω) :
    up K (∑ i ∈ A, c i • q i) = ∑ i ∈ A, algebraMap Ω K (c i) • up K (q i) := by
  ext j
  · simp [up, Finset.sum_apply, Prod.fst_sum, map_sum, Algebra.smul_def]
  · simp [up, Prod.snd_sum]

def coreArithmeticDef_294 (π : Matrix (Fin n) (Fin r) Ω) : IsMultiplicativeSpectrumPoint K r →ₗ[K] IsMultiplicativeSpectrumPoint K n where
  toFun g := (π.map (algebraMap Ω K) *ᵥ g.1, g.2)
  map_add' g g' := by ext <;> simp [Matrix.mulVec_add]
  map_smul' c g := by ext <;> simp [Matrix.mulVec_smul]

theorem matrix_linear_eq_of_matrix_lem_1134 (π : Matrix (Fin n) (Fin r) Ω) (g : IsMultiplicativeSpectrumPoint K r) :
    coreArithmeticDef_294 π g = (π.map (algebraMap Ω K) *ᵥ g.1, g.2) := rfl

theorem matrix_linear_eq_of_matrix_lem_402 (π : Matrix (Fin n) (Fin r) Ω) (e : Fin r → Ω) : coreArithmeticDef_294 π (up K e) = up K (π *ᵥ e) := by
  ext j
  · simp only [matrix_linear_eq_of_matrix_lem_1134, up]
    exact (RingHom.map_mulVec (algebraMap Ω K) π e j).symm
  · rfl

theorem matrix_eq_lem_2722 (κ : Fin r → Ω) (g : IsMultiplicativeSpectrumPoint K r) : (rho κ g).1 = (algebraMap Ω K ∘ κ) ⬝ᵥ g.1 := by
  simp [rho, dotProduct, Algebra.smul_def]

theorem matrix_linear_eq_of_matrix_lem_48 (π : Matrix (Fin n) (Fin r) Ω) {κ : Fin r → Ω} {κ' : Fin n → Ω} (h : κ' ᵥ* π = κ)
    (g : IsMultiplicativeSpectrumPoint K r) : rho κ' (coreArithmeticDef_294 π g) = rho κ g := by
  ext
  · rw [matrix_eq_lem_2722, matrix_eq_lem_2722, matrix_linear_eq_of_matrix_lem_1134, Matrix.dotProduct_mulVec, ← h]
    congr 1
    ext l
    exact (RingHom.map_vecMul (algebraMap Ω K) π κ' l).symm
  · rfl

end Maps
section ArtinGaloisDefsNs6

variable {L Ω K : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] {t : Ω}

def artin_galois_exists_lem_16 (b : ArtinGaloisDefsNs6 L t) : Ω := if 1 < b.1 t then t else 1

theorem matrix_linear_ne_zero_lem_156 (b : ArtinGaloisDefsNs6 L t) : b.1 (artin_galois_exists_lem_16 b) = max 1 (b.1 t) := by
  unfold artin_galois_exists_lem_16
  split_ifs with h
  · exact (max_eq_right h.le).symm
  · simp [max_eq_left (not_lt.1 h)]

theorem val_iff_lem_280 (ht : t ≠ 0) (b : ArtinGaloisDefsNs6 L t) : artin_galois_exists_lem_16 b ≠ 0 := by
  unfold artin_galois_exists_lem_16
  split_ifs <;> simp [ht]

theorem val_eq_lem_274 (ht : t ≠ 0) (b : ArtinGaloisDefsNs6 L t) (V : ValuationSubring K)
    (h : (∀ a, algebraMap Ω K a ∈ V) ∨ ∀ a, algebraMap Ω K a ∈ V ↔ b.1 a ≤ 1) :
    V.valuation (algebraMap Ω K (artin_galois_exists_lem_16 b)) = max 1 (V.valuation (algebraMap Ω K t)) := by
  rcases h with h | h
  · have h1 : V.valuation (algebraMap Ω K t) = 1 := by
      have hle := (V.valuation_le_one_iff _).2 (h t)
      have hinv := (V.valuation_le_one_iff _).2 (h t⁻¹)
      rw [map_inv₀, map_inv₀] at hinv
      have coeff_ne_zero_of_val_lem : V.valuation (algebraMap Ω K t) ≠ 0 := by simp [ht]
      exact le_antisymm hle ((inv_le_one₀ (zero_lt_iff.2 coeff_ne_zero_of_val_lem)).1 hinv)
    unfold artin_galois_exists_lem_16
    split_ifs <;> simp [h1]
  · unfold artin_galois_exists_lem_16
    split_ifs with hb
    · have hn : algebraMap Ω K t ∉ V := fun m => (not_le.2 hb) ((h t).1 m)
      rw [← V.valuation_le_one_iff, not_le] at hn
      exact (max_eq_right hn.le).symm
    · have hm := (V.valuation_le_one_iff _).2 ((h t).2 (not_lt.1 hb))
      simp [max_eq_left hm]

theorem matrix_linear_prop_of_val_lem_20 (hG : IsAbelianHeightsExistsPred240) [IsAlgClosed K] (V : ValuationSubring K) {τ : K}
    (hτ : V.valuation τ = max 1 (V.valuation (algebraMap Ω K t))) : GeneralPosition (convex_measure_eq_lem_120 K t) V τ := by
  refine ((hG K V).2.2.2 (Fin 2) ![1, algebraMap Ω K t] τ ?_).2 ?_
  · intro h
    simpa using congrFun h 0
  · rw [hτ]
    simp [Fin.univ_succ]

theorem matrix_linear_prop_lem_1588 (hG : IsAbelianHeightsExistsPred240) [IsAlgClosed K] (V : ValuationSubring K) {D : ArtinGaloisNs28 K} {u τ : K}
    (hu : GeneralPosition D V u) (hτ : GeneralPosition (convex_measure_eq_lem_120 K t) V τ) (k : ℕ) : GeneralPosition (D + (k : ℚ) • convex_measure_eq_lem_120 K t) V (u * τ ^ k) :=
  (((hG K V).2.1 D u hu).2.2.2 _ _ (((hG K V).2.2.1 _ τ k).1 hτ)).1

theorem matrix_linear_ne_zero_lem_96 (hG : IsAbelianHeightsExistsPred240) [IsAlgClosed K] (V : ValuationSubring K) {D : ArtinGaloisNs28 K} {u : K}
    (hu : GeneralPosition D V u) : u ≠ 0 := ((hG K V).2.1 D u hu).1

theorem matrix_linear_mem_lem_2500 (hG : IsAbelianHeightsExistsPred240) [IsAlgClosed K] (V : ValuationSubring K) {ι : Type} [Fintype ι]
    {s : ι → K} (hs : s ≠ 0) {u : K} (hu : GeneralPosition (IsSubmoduleIffPred s) V u) (i : ι) : s i / u ∈ V := by
  rw [← val_le_lem_4 V (matrix_linear_ne_zero_lem_96 hG V hu), ((hG K V).2.2.2 ι s u hs).1 hu]
  exact Finset.le_sup (f := fun i => V.valuation (s i)) (Finset.mem_univ i)

theorem matrix_linear_exists_lem_994 (hG : IsAbelianHeightsExistsPred240) [IsAlgClosed K] (V : ValuationSubring K) {ι : Type} [Fintype ι]
    {s : ι → K} (hs : s ≠ 0) {u : K} (hu : GeneralPosition (IsSubmoduleIffPred s) V u) : ∃ i, s i ≠ 0 ∧ u / s i ∈ V := by
  obtain ⟨j, -⟩ := Function.ne_iff.1 hs
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨j, Finset.mem_univ j⟩
    (fun i => V.valuation (s i))
  have core_arithmetic_eq_lem_15176 := ((hG K V).2.2.2 ι s u hs).1 hu
  rw [hi] at core_arithmetic_eq_lem_15176
  have hsi : s i ≠ 0 := by
    intro h0
    rw [h0, map_zero, Valuation.zero_iff] at core_arithmetic_eq_lem_15176
    exact matrix_linear_ne_zero_lem_96 hG V hu core_arithmetic_eq_lem_15176
  exact ⟨i, hsi, (val_le_lem_4 V hsi).1 core_arithmetic_eq_lem_15176.le⟩

theorem convex_measure_eq_lem_3856 {ρ : ℕ} {ν : ArtinGaloisDefsNs6 L t → (Fin ρ → Ω) → ℝ≥0} (h : MatrixLinearLocalNs ν (⊤ : Submodule Ω (Fin ρ → Ω)))
    (b : ArtinGaloisDefsNs6 L t) (c : Ω) (v : Fin ρ → Ω) : ν b (c • v) = b.1 c * ν b v := by
  obtain ⟨r, e, he, h_step_hyp_2712⟩ := h.1 b
  exact h_step_hyp_2712.smul c (he ▸ Submodule.mem_top)

end ArtinGaloisDefsNs6
section ArtinGaloisNs2818

variable {L Ω K : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] {t : Ω}

theorem matrix_linear_ne_zero_lem_26 (hG : IsAbelianHeightsExistsPred240) [IsAlgClosed K] (ht : t ≠ 0) (b : ArtinGaloisDefsNs6 L t) (V : ValuationSubring K)
    (h : (∀ a, algebraMap Ω K a ∈ V) ∨ ∀ a, algebraMap Ω K a ∈ V ↔ b.1 a ≤ 1) (k : ℕ) :
    GeneralPosition (convex_measure_eq_lem_120 K t) V (algebraMap Ω K (artin_galois_exists_lem_16 b)) ∧ (algebraMap Ω K (artin_galois_exists_lem_16 b) ^ k)⁻¹ ∈ V ∧
      algebraMap Ω K t ^ k / algebraMap Ω K (artin_galois_exists_lem_16 b) ^ k ∈ V ∧ algebraMap Ω K (artin_galois_exists_lem_16 b) ≠ 0 := by
  have core_arithmetic_eq_lem_15176 := val_eq_lem_274 ht b V h
  have h0 : algebraMap Ω K (artin_galois_exists_lem_16 b) ≠ 0 := by simp [val_iff_lem_280 ht b]
  refine ⟨matrix_linear_prop_of_val_lem_20 hG V core_arithmetic_eq_lem_15176, ?_, ?_, h0⟩
  · rw [← V.valuation_le_one_iff, map_inv₀, map_pow, core_arithmetic_eq_lem_15176]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (le_max_left _ _))
  · rw [← div_pow]
    exact pow_mem ((val_le_lem_4 V h0).1 (core_arithmetic_eq_lem_15176 ▸ le_max_right _ _)) k

variable {ρ : ℕ} {ν : ArtinGaloisDefsNs6 L t → (Fin ρ → Ω) → ℝ≥0}

theorem matrix_linear_le_of_submodule_lem_56 (h : MatrixLinearLocalNs ν (⊤ : Submodule Ω (Fin ρ → Ω))) (b : ArtinGaloisDefsNs6 L t) {k : ℕ} {q : Fin ρ → Ω}
    (hq : ν b q ≤ max 1 (b.1 t) ^ k) : ν b ((artin_galois_exists_lem_16 b ^ k)⁻¹ • q) ≤ 1 := by
  have hpos : 0 < max 1 (b.1 t) ^ k := pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) k
  rw [convex_measure_eq_lem_3856 h, map_inv₀, map_pow, matrix_linear_ne_zero_lem_156]
  exact (inv_mul_le_iff₀ hpos).2 (by simpa using hq)

theorem matrix_linear_eq_lem_11712 (h : MatrixLinearLocalNs ν (⊤ : Submodule Ω (Fin ρ → Ω))) (b : ArtinGaloisDefsNs6 L t) (k : ℕ) {e : Fin ρ → Ω}
    (he : ν b e ≤ 1) : ν b (artin_galois_exists_lem_16 b ^ k • e) ≤ max 1 (b.1 t) ^ k := by
  rw [convex_measure_eq_lem_3856 h, map_pow, matrix_linear_ne_zero_lem_156]
  exact mul_le_of_le_one_right (by positivity) he

theorem matrix_linear_eq_lem_10592 (ht : t ≠ 0) (b : ArtinGaloisDefsNs6 L t) (k : ℕ) (u : K) (q : Fin ρ → Ω) :
    (u * algebraMap Ω K (artin_galois_exists_lem_16 b) ^ k) • up K ((artin_galois_exists_lem_16 b ^ k)⁻¹ • q) = u • up K q := by
  have h0 : algebraMap Ω K (artin_galois_exists_lem_16 b) ^ k ≠ 0 := pow_ne_zero _ (by simp [val_iff_lem_280 ht b])
  rw [matrix_lt_lem_112, smul_smul, map_inv₀, map_pow, mul_assoc, mul_inv_cancel₀ h0, mul_one]

end ArtinGaloisNs2818
section WittSubspaceWeightsNs4

variable {L Ω K : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] {t : Ω} {n : ℕ}

theorem matrix_linear_eq_lem_11486 {x : K} {A A' : Derivation ℤ K K} (hD : MatrixLinearStruct40 L t x A A') (c : L) :
    matrixDef_2 A A' (algebraMap Ω K (t - algebraMap L Ω c)) = ((algebraMap Ω K (t - algebraMap L Ω c))⁻¹, 0) := by
  have hA : A (algebraMap Ω K (t - algebraMap L Ω c)) = 1 := by
    rw [map_sub, A.map_sub, hD.mvpolyPolyDerivDef_50, show algebraMap Ω K (algebraMap L Ω c) = IsAbelianHeightsLePred24 Ω c from rfl, hD.const,
      sub_zero]
  have hA' : A' (algebraMap Ω K (t - algebraMap L Ω c)) = 0 := hD.vert _
  ext
  · show A _ / _ = _
    rw [hA, one_div]
  · show A' _ / _ = 0
    rw [hA', zero_div]

theorem matrix_linear_eq_lem_8516 (κ' : Fin n → Ω) (a : K) (q : Fin n → Ω) :
    rho κ' (a • up K q) = (a * algebraMap Ω K (κ' ⬝ᵥ q), 0) := by
  ext
  · rw [matrix_eq_lem_2722, Prod.smul_fst]
    show (algebraMap Ω K ∘ κ') ⬝ᵥ (a • (algebraMap Ω K ∘ q)) = _
    rw [dotProduct_smul, RingHom.map_dotProduct, smul_eq_mul]
  · simp [rho, up]

theorem matrix_linear_eq_lem_6138 {x : K} {A A' : Derivation ℤ K K} (hD : MatrixLinearStruct40 L t x A A') (c : L)
    (h : t - algebraMap L Ω c ≠ 0) {p : Ω} (hp : p ≠ 0) (k : ℕ) (κ' : Fin n → Ω) {u : K} (hu : u ≠ 0)
    (a : K) (q : Fin n → Ω) : rho κ' (a • up K q) = ((a / u) * algebraMap Ω K
      (κ' ⬝ᵥ ((p ^ k)⁻¹ • q) * (t - algebraMap L Ω c))) •
        ((u * algebraMap Ω K p ^ k) • matrixDef_2 A A' (algebraMap Ω K (t - algebraMap L Ω c))) := by
  have hp' : algebraMap Ω K p ≠ 0 := by simpa using hp
  have h' : algebraMap Ω K (t - algebraMap L Ω c) ≠ 0 := (map_ne_zero _).2 h
  rw [matrix_linear_eq_lem_8516, matrix_linear_eq_lem_11486 hD c]
  ext
  · simp only [Prod.smul_fst, smul_eq_mul, dotProduct_smul, map_mul, map_inv₀, map_pow]
    field_simp
  · simp

end WittSubspaceWeightsNs4
end MatrixLinearMapsNs2

open MatrixLinearMapsNs2 in
theorem matrix_linear_eq_lem_806 : IsMatrixLinearEqPred934 := by
  intro matrix_linear_eq_lem_7804 abs_exists_lem_148 hG L Ω K _ _ _ _ _ t x hL hx A A' hD r n κ ν P G ι _ s PolynomialRingsNs2010 PolynomialRingsNs1076 hs h_eq_hyp_9522 π κ' ν' matrix_det_le_of_cont_lem hle hκ diff_on_diff_exists_lem_8
  have := hx.closed
  have ht : t ≠ 0 := fun h => hL.trans (h ▸ isAlgebraic_zero)
  have htc : ∀ c : L, t - algebraMap L Ω c ≠ 0 := fun c h =>
    hL.trans (sub_eq_zero.1 h ▸ isAlgebraic_algebraMap c)
  obtain ⟨k₀, hk⟩ := abs_exists_lem_148.val_fld_6410 L Ω t hL (Fin n → Ω) ν' ⊤ matrix_det_le_of_cont_lem
  obtain ⟨B, hB⟩ := hk k₀ le_rfl
  obtain ⟨Z, IsConvexMeasureExistsPred82⟩ := diff_on_diff_exists_lem_8
  obtain ⟨Ψ, hΨ⟩ := h_eq_hyp_9522.log
  have hU := fun V : ValuationSubring K => abs_exists_lem_148.under L Ω t hL K V
  refine ⟨P.image (π *ᵥ ·), G.image (coreArithmeticDef_294 π) ∪ G.image (fun g => algebraMap Ω K t ^ k₀ • coreArithmeticDef_294 π g) ∪
    (B ×ˢ Finset.univ).image (fun q => s q.2 • up K q.1), k₀, matrix_det_le_of_cont_lem, ?_, h_eq_hyp_9522.flat, ?_⟩
  · intro b V hV
    obtain ⟨u, θ, y, hu, hθ, hy, hyV, p, h_step_hyp_49208, ⟨c, p₀, hp₀, rfl⟩, w, h_mem_hyp_2074⟩ := h_eq_hyp_9522.shape b V hV
    obtain ⟨h_step_hyp_26934, hinv, abs_exists_of_submodule_lem_2, h_le_hyp_8702⟩ := matrix_linear_ne_zero_lem_26 hG ht b V ((hU V).2 b hV) k₀
    have hu0 := matrix_linear_ne_zero_lem_96 hG V hu
    set τ := algebraMap Ω K (artin_galois_exists_lem_16 b) with hτ
    let ψ : IsMultiplicativeSpectrumPoint K r →ₗ[K] IsMultiplicativeSpectrumPoint K n := τ ^ k₀ • coreArithmeticDef_294 π
    have hψ : ∀ g, ψ g = τ ^ k₀ • coreArithmeticDef_294 π g := fun g => rfl
    set G' := G.image (coreArithmeticDef_294 π) ∪ G.image (fun g => algebraMap Ω K t ^ k₀ • coreArithmeticDef_294 π g) ∪
      (B ×ˢ Finset.univ).image (fun q => s q.2 • up K q.1) with hG'
    have hgen : ∀ g ∈ G, ψ g ∈ (G' : Set (IsMultiplicativeSpectrumPoint K n)) := by
      intro g hg
      rw [hψ, hτ]
      unfold artin_galois_exists_lem_16
      split_ifs
      · exact Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hg)))
      · rw [map_one, one_pow, one_smul]
        exact Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hg)))
    have tensorLiouvilleDef_128 : ∀ g ∈ Submodule.span V (G : Set (IsMultiplicativeSpectrumPoint K r)), ψ g ∈ Submodule.span V (G' : Set (IsMultiplicativeSpectrumPoint K n)) :=
      fun g hg => ideal_mem_of_mvpoly_poly_lem_50 ψ (fun g hg => Submodule.subset_span (hgen g hg)) hg
    refine ⟨u * τ ^ k₀, θ, y, matrix_linear_prop_lem_1588 hG V hu h_step_hyp_26934 k₀, hθ, hy, hyV, π *ᵥ (c • p₀), (hle b _).trans h_step_hyp_49208,
      ⟨c, π *ᵥ p₀, Finset.mem_image_of_mem _ hp₀, Matrix.mulVec_smul π c p₀⟩,
      τ ^ k₀ • (π.map (algebraMap Ω K) *ᵥ w), ?_⟩
    have e1 : ∀ e, ψ (u • up K e) = (u * τ ^ k₀) • up K (π *ᵥ e) := fun e => by
      rw [hψ, map_smul, matrix_linear_eq_of_matrix_lem_402, smul_smul, mul_comm]
    have e2 : ψ ((u / y) • up K (c • p₀)) = (u * τ ^ k₀ / y) • up K (π *ᵥ (c • p₀)) := by
      rw [hψ, map_smul, matrix_linear_eq_of_matrix_lem_402, smul_smul]
      congr 1
      ring
    have matrix_linear_eq_lem_9940 : ψ (w, u * θ * y) = (τ ^ k₀ • (π.map (algebraMap Ω K) *ᵥ w), u * τ ^ k₀ * θ * y) := by
      rw [hψ, matrix_linear_eq_of_matrix_lem_1134]
      ext
      · rfl
      · simp only [Prod.smul_snd, smul_eq_mul]
        ring
    apply le_antisymm
    · rw [Submodule.span_le]
      have hT : ∀ g ∈ Submodule.span V (G : Set (IsMultiplicativeSpectrumPoint K r)), ψ g ∈ Submodule.span V
          ((fun e => (u * τ ^ k₀) • up K e) '' {v | ν' b v ≤ 1} ∪
            {(u * τ ^ k₀ / y) • up K (π *ᵥ (c • p₀)),
              (τ ^ k₀ • (π.map (algebraMap Ω K) *ᵥ w), u * τ ^ k₀ * θ * y)}) := by
        intro g hg
        rw [h_mem_hyp_2074] at hg
        refine ideal_mem_of_mvpoly_poly_lem_50 ψ ?_ hg
        rintro g (⟨e, he, rfl⟩ | hg)
        · rw [e1]
          exact Submodule.subset_span (Or.inl ⟨π *ᵥ e, (hle b e).trans he, rfl⟩)
        · rcases hg with rfl | rfl
          · rw [e2]
            exact Submodule.subset_span (Or.inr (Or.inl rfl))
          · rw [matrix_linear_eq_lem_9940]
            exact Submodule.subset_span (Or.inr (Or.inr rfl))
      intro g hg
      rw [hG', Finset.coe_union, Finset.coe_union] at hg
      rcases hg with (hg | hg) | hg
      · obtain ⟨g₀, hg₀, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hg)
        have e : coreArithmeticDef_294 π g₀ = (τ ^ k₀)⁻¹ • ψ g₀ := by
          rw [hψ, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ h_le_hyp_8702), one_smul]
        rw [SetLike.mem_coe, e]
        exact matrix_linear_mem_lem_2108 hinv (hT g₀ (Submodule.subset_span hg₀))
      · obtain ⟨g₀, hg₀, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hg)
        have e : algebraMap Ω K t ^ k₀ • coreArithmeticDef_294 π g₀ = (algebraMap Ω K t ^ k₀ / τ ^ k₀) • ψ g₀ := by
          rw [hψ, smul_smul, div_mul_cancel₀ _ (pow_ne_zero _ h_le_hyp_8702)]
        rw [SetLike.mem_coe, e]
        exact matrix_linear_mem_lem_2108 abs_exists_of_submodule_lem_2 (hT g₀ (Submodule.subset_span hg₀))
      · obtain ⟨⟨q, i⟩, hq, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hg)
        have h_step_hyp_45578 := (Finset.mem_product.1 hq).1
        have e : s i • up K q = (s i / u) • ((u * τ ^ k₀) • up K ((artin_galois_exists_lem_16 b ^ k₀)⁻¹ • q)) := by
          rw [matrix_linear_eq_lem_10592 ht b k₀ u q, smul_smul, div_mul_cancel₀ _ hu0]
        rw [SetLike.mem_coe, e]
        exact matrix_linear_mem_lem_2108 (matrix_linear_mem_lem_2500 hG V hs hu i) (Submodule.subset_span (Or.inl
          ⟨_, matrix_linear_le_of_submodule_lem_56 matrix_det_le_of_cont_lem b ((hB b).1 q h_step_hyp_45578).2, rfl⟩))
    · rw [Submodule.span_le]
      rintro g (⟨e, he, rfl⟩ | hg)
      · obtain ⟨i₀, hi₀, h_ne_zero_hyp_810⟩ := matrix_linear_exists_lem_994 hG V hs hu
        obtain ⟨a, ha, hae⟩ := (hB b).2 (artin_galois_exists_lem_16 b ^ k₀ • e) Submodule.mem_top (matrix_linear_eq_lem_11712 matrix_det_le_of_cont_lem b k₀ he)
        have hsum : (u * τ ^ k₀) • up K e =
            ∑ q ∈ B, algebraMap Ω K (a q) • ((u / s i₀) • (s i₀ • up K q)) := by
          simp_rw [smul_smul (u / s i₀), div_mul_cancel₀ _ hi₀, smul_comm _ u, ← Finset.smul_sum,
            ← sum_eq_lem_2080, ← hae, matrix_lt_lem_112, smul_smul, map_pow]
          rfl
        show (u * τ ^ k₀) • up K e ∈ _
        rw [hsum]
        refine Submodule.sum_mem _ fun q hq => matrix_linear_mem_lem_2108 (hV _ (ha q)) (matrix_linear_mem_lem_2108 h_ne_zero_hyp_810 ?_)
        exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_union_right _
          (Finset.mem_image.2 ⟨(q, i₀), Finset.mem_product.2 ⟨hq, Finset.mem_univ _⟩, rfl⟩)))
      · rcases hg with rfl | rfl
        · rw [SetLike.mem_coe, ← e2]
          exact tensorLiouvilleDef_128 _ (h_mem_hyp_2074 ▸ Submodule.subset_span (Or.inr (Or.inl rfl)))
        · rw [SetLike.mem_coe, ← matrix_linear_eq_lem_9940]
          exact tensorLiouvilleDef_128 _ (h_mem_hyp_2074 ▸ Submodule.subset_span (Or.inr (Or.inr rfl)))
  · refine ⟨Ψ ∪ Z.image (fun c => algebraMap Ω K (t - algebraMap L Ω c)), ?_⟩
    intro V hV u' hu' g hg
    obtain ⟨b, hb⟩ := (hU V).1.1 hV
    obtain ⟨u, hu⟩ := (hG K V).1 (IsSubmoduleIffPred s)
    obtain ⟨h_step_hyp_26934, hinv, abs_exists_of_submodule_lem_2, h_le_hyp_8702⟩ := matrix_linear_ne_zero_lem_26 hG ht b V ((hU V).2 b hb) k₀
    have hu0 := matrix_linear_ne_zero_lem_96 hG V hu
    have h_ne_zero_hyp_660 := matrix_linear_ne_zero_lem_96 hG V hu'
    set τ := algebraMap Ω K (artin_galois_exists_lem_16 b) with hτ
    have hgen := matrix_linear_prop_lem_1588 hG V hu h_step_hyp_26934 k₀
    have core_arithmetic_eq_lem_15176 : V.valuation u' = V.valuation (u * τ ^ k₀) := (((hG K V).2.1 _ _ hgen).2.2.1 u').1 hu'
    have mvpoly_poly_supp_mem_lem_114 : ∀ (a : K) (S : Set K), S ⊆ ↑(Ψ ∪ Z.image (fun c => algebraMap Ω K (t - algebraMap L Ω c))) →
        a / (u * τ ^ k₀) ∈ V → Submodule.span V ((fun f => a • matrixDef_2 A A' f) '' S) ≤
          Submodule.span V ((fun f => u' • matrixDef_2 A A' f) ''
            ↑(Ψ ∪ Z.image (fun c => algebraMap Ω K (t - algebraMap L Ω c)))) := by
      intro a S hS ha
      refine submodule_le_lem_100 _ hS h_ne_zero_hyp_660 ?_
      have hm : u * τ ^ k₀ / u' ∈ V := (val_le_lem_4 V h_ne_zero_hyp_660).1 core_arithmetic_eq_lem_15176.ge
      have e : a / u' = a / (u * τ ^ k₀) * (u * τ ^ k₀ / u') := by
        field_simp
      rw [e]
      exact mul_mem ha hm
    have h_eventually_hyp_60 : (Ψ : Set K) ⊆ ↑(Ψ ∪ Z.image (fun c => algebraMap Ω K (t - algebraMap L Ω c))) := by
      rw [Finset.coe_union]
      exact Set.subset_union_left
    simp only [Finset.mem_union] at hg
    rcases hg with (hg | hg) | hg
    · obtain ⟨g₀, hg₀, rfl⟩ := Finset.mem_image.1 hg
      rw [matrix_linear_eq_of_matrix_lem_48 π hκ]
      refine mvpoly_poly_supp_mem_lem_114 u _ h_eventually_hyp_60 ?_ (hΨ V hV u hu g₀ hg₀)
      rw [div_mul_cancel_left₀ hu0]
      exact hinv
    · obtain ⟨g₀, hg₀, rfl⟩ := Finset.mem_image.1 hg
      rw [← artin_galois_eq_lem_6238, map_smul, artin_galois_eq_lem_6238, matrix_linear_eq_of_matrix_lem_48 π hκ]
      refine mvpoly_poly_supp_mem_lem_114 (algebraMap Ω K t ^ k₀ * u) _ h_eventually_hyp_60 ?_ ?_
      · rw [mul_comm (algebraMap Ω K t ^ k₀) u, mul_div_mul_left _ _ hu0]
        exact abs_exists_of_submodule_lem_2
      · refine ideal_mem_of_mvpoly_poly_lem_50 (algebraMap Ω K t ^ k₀ • (LinearMap.id : (K × K) →ₗ[K] K × K)) ?_
          (hΨ V hV u hu g₀ hg₀)
        rintro _ ⟨f, hf, rfl⟩
        rw [LinearMap.smul_apply, LinearMap.id_apply, smul_smul]
        exact Submodule.subset_span ⟨f, hf, rfl⟩
    · obtain ⟨⟨q, i⟩, hq, rfl⟩ := Finset.mem_image.1 hg
      have h_step_hyp_45578 := (Finset.mem_product.1 hq).1
      obtain ⟨c, h_eq_hyp_2230, hc⟩ := IsConvexMeasureExistsPred82 b
      have hm := hc _ (matrix_linear_le_of_submodule_lem_56 matrix_det_le_of_cont_lem b ((hB b).1 q h_step_hyp_45578).2)
      rw [matrix_linear_eq_lem_6138 hD c (htc c) (val_iff_lem_280 ht b) k₀ κ' hu0 (s i) q]
      refine matrix_linear_mem_lem_2108 (mul_mem (matrix_linear_mem_lem_2500 hG V hs hu i) (hb _ hm)) ?_
      refine mvpoly_poly_supp_mem_lem_114 (u * τ ^ k₀) {algebraMap Ω K (t - algebraMap L Ω c)} ?_ ?_ (Submodule.subset_span ⟨_, rfl, rfl⟩)
      · rw [Set.singleton_subset_iff, Finset.mem_coe]
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h_eq_hyp_2230)
      · rw [div_self (mul_ne_zero hu0 (pow_ne_zero _ h_le_hyp_8702))]
        exact one_mem V

end Arithmetic2.Parshin.ArtinGaloisNs2
