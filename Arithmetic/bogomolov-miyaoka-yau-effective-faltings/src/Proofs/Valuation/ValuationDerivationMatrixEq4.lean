import Proofs.IntermediateField.IntermediateFieldKaehlerMatrix
import Proofs.Galois.GaloisIntermediateFieldMatrixIff

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs18

open Module AuxNs6291
open scoped NNReal Classical Matrix

namespace AuxNs4457

variable {K W W' : Type} [Field K] [AddCommGroup W] [Module K W] [AddCommGroup W'] [Module K W']

theorem aux_eq_lem_15398 {V : ValuationSubring K} (c : V) (w : W) : c • w = (c : K) • w := rfl

theorem aux_mem_lem_1580 {V : ValuationSubring K} (f : W →ₗ[K] W') {S : Set W} {T : Set W'}
    (h : ∀ y ∈ S, f y ∈ Submodule.span V T) {y : W} (hy : y ∈ Submodule.span V S) :
    f y ∈ Submodule.span V T := by
  induction hy using Submodule.span_induction with
  | mem y hy => exact h y hy
  | zero => simp
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | smul c y _ hy => rw [aux_eq_lem_15398, map_smul]; exact aux_lem_24988 c.2 hy

theorem submodule_le_lem_14 {V : ValuationSubring K} {α : Type} (d : α → W) {S S' : Set α} (hS : S ⊆ S')
    {a a' : K} (ha' : a' ≠ 0) (h : a / a' ∈ V) :
    Submodule.span V ((fun f => a • d f) '' S) ≤ Submodule.span V ((fun f => a' • d f) '' S') := by
  rw [Submodule.span_le]
  rintro _ ⟨f, hf, rfl⟩
  have e : a • d f = (a / a') • (a' • d f) := by rw [smul_smul, div_mul_cancel₀ _ ha']
  show a • d f ∈ _
  rw [e]
  exact aux_lem_24988 h (Submodule.subset_span ⟨f, hS hf, rfl⟩)


section Maps

variable {Ω K : Type} [Field Ω] [Field K] [Algebra Ω K] {r n : ℕ}

theorem aux_sym_7291 (c : Ω) (a : Fin r → Ω) : up K (c • a) = algebraMap Ω K c • up K a := by
  ext <;> simp [up, Algebra.smul_def]

theorem sum_eq_lem_739 {α : Type} (A : Finset α) (c : α → Ω) (q : α → Fin r → Ω) :
    up K (∑ i ∈ A, c i • q i) = ∑ i ∈ A, algebraMap Ω K (c i) • up K (q i) := by
  ext j
  · simp [up, Finset.sum_apply, Prod.fst_sum, map_sum, Algebra.smul_def]
  · simp [up, Prod.snd_sum]

def auxDef_1218 (π : Matrix (Fin n) (Fin r) Ω) : aux_sym_5458 K r →ₗ[K] aux_sym_5458 K n where
  toFun g := (π.map (algebraMap Ω K) *ᵥ g.1, g.2)
  map_add' g g' := by ext <;> simp [Matrix.mulVec_add]
  map_smul' c g := by ext <;> simp [Matrix.mulVec_smul]

theorem alg_hom_eq_of_matrix_lem_23 (π : Matrix (Fin n) (Fin r) Ω) (g : aux_sym_5458 K r) :
    auxDef_1218 π g = (π.map (algebraMap Ω K) *ᵥ g.1, g.2) := rfl

theorem eq_of_matrix_lem_249 (π : Matrix (Fin n) (Fin r) Ω) (e : Fin r → Ω) : auxDef_1218 π (up K e) = up K (π *ᵥ e) := by
  ext j
  · simp only [alg_hom_eq_of_matrix_lem_23, up]
    exact (RingHom.map_mulVec (algebraMap Ω K) π e j).symm
  · rfl

theorem alg_hom_eq_lem_372 (κ : Fin r → Ω) (g : aux_sym_5458 K r) : (aux_sym_7793 κ g).1 = (algebraMap Ω K ∘ κ) ⬝ᵥ g.1 := by
  simp [aux_sym_7793, dotProduct, Algebra.smul_def]

theorem eq_of_matrix_lem_30 (π : Matrix (Fin n) (Fin r) Ω) {κ : Fin r → Ω} {κ' : Fin n → Ω} (h : κ' ᵥ* π = κ)
    (g : aux_sym_5458 K r) : aux_sym_7793 κ' (auxDef_1218 π g) = aux_sym_7793 κ g := by
  ext
  · rw [alg_hom_eq_lem_372, alg_hom_eq_lem_372, alg_hom_eq_of_matrix_lem_23, Matrix.dotProduct_mulVec, ← h]
    congr 1
    ext l
    exact (RingHom.map_vecMul (algebraMap Ω K) π κ' l).symm
  · rfl

end Maps
section aux_sym_3292

variable {L Ω K : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] {t : Ω}

def aux_sym_308 (b : aux_sym_3292 L t) : Ω := if 1 < b.1 t then t else 1

theorem aux_eq_lem_2525 (b : aux_sym_3292 L t) : b.1 (aux_sym_308 b) = max 1 (b.1 t) := by
  unfold aux_sym_308
  split_ifs with h
  · exact (max_eq_right h.le).symm
  · simp [max_eq_left (not_lt.1 h)]

theorem aux_ne_zero_lem_637 (ht : t ≠ 0) (b : aux_sym_3292 L t) : aux_sym_308 b ≠ 0 := by
  unfold aux_sym_308
  split_ifs <;> simp [ht]

theorem alg_hom_eq_lem_228 (ht : t ≠ 0) (b : aux_sym_3292 L t) (V : ValuationSubring K)
    (h : (∀ a, algebraMap Ω K a ∈ V) ∨ ∀ a, algebraMap Ω K a ∈ V ↔ b.1 a ≤ 1) :
    V.valuation (algebraMap Ω K (aux_sym_308 b)) = max 1 (V.valuation (algebraMap Ω K t)) := by
  rcases h with h | h
  · have h1 : V.valuation (algebraMap Ω K t) = 1 := by
      have hle := (V.valuation_le_one_iff _).2 (h t)
      have hinv := (V.valuation_le_one_iff _).2 (h t⁻¹)
      rw [map_inv₀, map_inv₀] at hinv
      have aux_sym_8036 : V.valuation (algebraMap Ω K t) ≠ 0 := by simp [ht]
      exact le_antisymm hle ((inv_le_one₀ (zero_lt_iff.2 aux_sym_8036)).1 hinv)
    unfold aux_sym_308
    split_ifs <;> simp [h1]
  · unfold aux_sym_308
    split_ifs with hb
    · have hn : algebraMap Ω K t ∉ V := fun m => (not_le.2 hb) ((h t).1 m)
      rw [← V.valuation_le_one_iff, not_le] at hn
      exact (max_eq_right hn.le).symm
    · have hm := (V.valuation_le_one_iff _).2 ((h t).2 (not_lt.1 hb))
      simp [max_eq_left hm]

theorem aux_lem_28478 (hG : auxDef_10629) [IsAlgClosed K] (V : ValuationSubring K) {τ : K}
    (hτ : V.valuation τ = max 1 (V.valuation (algebraMap Ω K t))) : AuxStruct27 (aux_sym_347 K t) V τ := by
  refine ((hG K V).2.2.2 (Fin 2) ![1, algebraMap Ω K t] τ ?_).2 ?_
  · intro h
    simpa using congrFun h 0
  · rw [hτ]
    simp [Fin.univ_succ]

theorem aux_lem_21488 (hG : auxDef_10629) [IsAlgClosed K] (V : ValuationSubring K) {D : AuxNs190 K} {u τ : K}
    (hu : AuxStruct27 D V u) (hτ : AuxStruct27 (aux_sym_347 K t) V τ) (k : ℕ) : AuxStruct27 (D + (k : ℚ) • aux_sym_347 K t) V (u * τ ^ k) :=
  (((hG K V).2.1 D u hu).2.2.2 _ _ (((hG K V).2.2.1 _ τ k).1 hτ)).1

theorem aux_ne_zero_lem_108 (hG : auxDef_10629) [IsAlgClosed K] (V : ValuationSubring K) {D : AuxNs190 K} {u : K}
    (hu : AuxStruct27 D V u) : u ≠ 0 := ((hG K V).2.1 D u hu).1

theorem aux_mem_lem_2468 (hG : auxDef_10629) [IsAlgClosed K] (V : ValuationSubring K) {ι : Type} [Fintype ι]
    {s : ι → K} (hs : s ≠ 0) {u : K} (hu : AuxStruct27 (aux_sym_205 s) V u) (i : ι) : s i / u ∈ V := by
  rw [← aux_lem_474 V (aux_ne_zero_lem_108 hG V hu), ((hG K V).2.2.2 ι s u hs).1 hu]
  exact Finset.le_sup (f := fun i => V.valuation (s i)) (Finset.mem_univ i)

theorem aux_ne_zero_lem_789 (hG : auxDef_10629) [IsAlgClosed K] (V : ValuationSubring K) {ι : Type} [Fintype ι]
    {s : ι → K} (hs : s ≠ 0) {u : K} (hu : AuxStruct27 (aux_sym_205 s) V u) : ∃ i, s i ≠ 0 ∧ u / s i ∈ V := by
  obtain ⟨j, -⟩ := Function.ne_iff.1 hs
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨j, Finset.mem_univ j⟩
    (fun i => V.valuation (s i))
  have aux_sym_6589 := ((hG K V).2.2.2 ι s u hs).1 hu
  rw [hi] at aux_sym_6589
  have hsi : s i ≠ 0 := by
    intro h0
    rw [h0, map_zero, Valuation.zero_iff] at aux_sym_6589
    exact aux_ne_zero_lem_108 hG V hu aux_sym_6589
  exact ⟨i, hsi, (aux_lem_474 V hsi).1 aux_sym_6589.le⟩

theorem aux_eq_lem_8588 {ρ : ℕ} {ν : aux_sym_3292 L t → (Fin ρ → Ω) → ℝ≥0} (h : AuxNs1126 ν (⊤ : Submodule Ω (Fin ρ → Ω)))
    (b : aux_sym_3292 L t) (c : Ω) (v : Fin ρ → Ω) : ν b (c • v) = b.1 c * ν b v := by
  obtain ⟨r, e, he, h_step_2341⟩ := h.1 b
  exact h_step_2341.smul c (he ▸ Submodule.mem_top)

end aux_sym_3292
section AuxNs6116

variable {L Ω K : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] {t : Ω}

theorem alg_hom_ne_zero_lem_2 (hG : auxDef_10629) [IsAlgClosed K] (ht : t ≠ 0) (b : aux_sym_3292 L t) (V : ValuationSubring K)
    (h : (∀ a, algebraMap Ω K a ∈ V) ∨ ∀ a, algebraMap Ω K a ∈ V ↔ b.1 a ≤ 1) (k : ℕ) :
    AuxStruct27 (aux_sym_347 K t) V (algebraMap Ω K (aux_sym_308 b)) ∧ (algebraMap Ω K (aux_sym_308 b) ^ k)⁻¹ ∈ V ∧
      algebraMap Ω K t ^ k / algebraMap Ω K (aux_sym_308 b) ^ k ∈ V ∧ algebraMap Ω K (aux_sym_308 b) ≠ 0 := by
  have aux_sym_6589 := alg_hom_eq_lem_228 ht b V h
  have h0 : algebraMap Ω K (aux_sym_308 b) ≠ 0 := by simp [aux_ne_zero_lem_637 ht b]
  refine ⟨aux_lem_28478 hG V aux_sym_6589, ?_, ?_, h0⟩
  · rw [← V.valuation_le_one_iff, map_inv₀, map_pow, aux_sym_6589]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (le_max_left _ _))
  · rw [← div_pow]
    exact pow_mem ((aux_lem_474 V h0).1 (aux_sym_6589 ▸ le_max_right _ _)) k

variable {ρ : ℕ} {ν : aux_sym_3292 L t → (Fin ρ → Ω) → ℝ≥0}

theorem le_of_submodule_lem_45 (h : AuxNs1126 ν (⊤ : Submodule Ω (Fin ρ → Ω))) (b : aux_sym_3292 L t) {k : ℕ} {q : Fin ρ → Ω}
    (hq : ν b q ≤ max 1 (b.1 t) ^ k) : ν b ((aux_sym_308 b ^ k)⁻¹ • q) ≤ 1 := by
  have hpos : 0 < max 1 (b.1 t) ^ k := pow_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) k
  rw [aux_eq_lem_8588 h, map_inv₀, map_pow, aux_eq_lem_2525]
  exact (inv_mul_le_iff₀ hpos).2 (by simpa using hq)

theorem aux_lem_27781 (h : AuxNs1126 ν (⊤ : Submodule Ω (Fin ρ → Ω))) (b : aux_sym_3292 L t) (k : ℕ) {e : Fin ρ → Ω}
    (he : ν b e ≤ 1) : ν b (aux_sym_308 b ^ k • e) ≤ max 1 (b.1 t) ^ k := by
  rw [aux_eq_lem_8588 h, map_pow, aux_eq_lem_2525]
  exact mul_le_of_le_one_right (by positivity) he

theorem alg_hom_eq_lem_305 (ht : t ≠ 0) (b : aux_sym_3292 L t) (k : ℕ) (u : K) (q : Fin ρ → Ω) :
    (u * algebraMap Ω K (aux_sym_308 b) ^ k) • up K ((aux_sym_308 b ^ k)⁻¹ • q) = u • up K q := by
  have h0 : algebraMap Ω K (aux_sym_308 b) ^ k ≠ 0 := pow_ne_zero _ (by simp [aux_ne_zero_lem_637 ht b])
  rw [aux_sym_7291, smul_smul, map_inv₀, map_pow, mul_assoc, mul_inv_cancel₀ h0, mul_one]

end AuxNs6116
section AuxNs5246

variable {L Ω K : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] {t : Ω} {n : ℕ}

theorem alg_hom_eq_of_derivation_lem_31 {x : K} {A A' : Derivation ℤ K K} (hD : DerivationAlgHomStruct L t x A A') (c : L) :
    aux_decl_102 A A' (algebraMap Ω K (t - algebraMap L Ω c)) = ((algebraMap Ω K (t - algebraMap L Ω c))⁻¹, 0) := by
  have hA : A (algebraMap Ω K (t - algebraMap L Ω c)) = 1 := by
    rw [map_sub, A.map_sub, hD.aux_sym_6637, show algebraMap Ω K (algebraMap L Ω c) = aux_sym_2745 Ω c from rfl, hD.const,
      sub_zero]
  have hA' : A' (algebraMap Ω K (t - algebraMap L Ω c)) = 0 := hD.vert _
  ext
  · show A _ / _ = _
    rw [hA, one_div]
  · show A' _ / _ = 0
    rw [hA', zero_div]

theorem alg_hom_eq_lem_242 (κ' : Fin n → Ω) (a : K) (q : Fin n → Ω) :
    aux_sym_7793 κ' (a • up K q) = (a * algebraMap Ω K (κ' ⬝ᵥ q), 0) := by
  ext
  · rw [alg_hom_eq_lem_372, Prod.smul_fst]
    show (algebraMap Ω K ∘ κ') ⬝ᵥ (a • (algebraMap Ω K ∘ q)) = _
    rw [dotProduct_smul, RingHom.map_dotProduct, smul_eq_mul]
  · simp [aux_sym_7793, up]

theorem alg_hom_eq_of_derivation_lem_18 {x : K} {A A' : Derivation ℤ K K} (hD : DerivationAlgHomStruct L t x A A') (c : L)
    (h : t - algebraMap L Ω c ≠ 0) {p : Ω} (hp : p ≠ 0) (k : ℕ) (κ' : Fin n → Ω) {u : K} (hu : u ≠ 0)
    (a : K) (q : Fin n → Ω) : aux_sym_7793 κ' (a • up K q) = ((a / u) * algebraMap Ω K
      (κ' ⬝ᵥ ((p ^ k)⁻¹ • q) * (t - algebraMap L Ω c))) •
        ((u * algebraMap Ω K p ^ k) • aux_decl_102 A A' (algebraMap Ω K (t - algebraMap L Ω c))) := by
  have hp' : algebraMap Ω K p ≠ 0 := by simpa using hp
  have h' : algebraMap Ω K (t - algebraMap L Ω c) ≠ 0 := (map_ne_zero _).2 h
  rw [alg_hom_eq_lem_242, alg_hom_eq_of_derivation_lem_31 hD c]
  ext
  · simp only [Prod.smul_fst, smul_eq_mul, dotProduct_smul, map_mul, map_inv₀, map_pow]
    field_simp
  · simp

end AuxNs5246
end AuxNs4457

open AuxNs4457 in
theorem aux_sym_855 : auxDef_6881 := by
  intro aux_sym_6199 aux_sym_3262 hG L Ω K _ _ _ _ _ t x hL hx A A' hD r n κ ν P G ι _ s aux_sym_9593 aux_sym_4950 hs h_step_54327 π κ' ν' aux_sym_5150 hle hκ aux_sym_5417
  have := hx.closed
  have ht : t ≠ 0 := fun h => hL.trans (h ▸ isAlgebraic_zero)
  have htc : ∀ c : L, t - algebraMap L Ω c ≠ 0 := fun c h =>
    hL.trans (sub_eq_zero.1 h ▸ isAlgebraic_algebraMap c)
  obtain ⟨k₀, hk⟩ := aux_sym_3262.fld_2839 L Ω t hL (Fin n → Ω) ν' ⊤ aux_sym_5150
  obtain ⟨B, hB⟩ := hk k₀ le_rfl
  obtain ⟨Z, aux_sym_5944⟩ := aux_sym_5417
  obtain ⟨Ψ, hΨ⟩ := h_step_54327.log
  have hU := fun V : ValuationSubring K => aux_sym_3262.under L Ω t hL K V
  refine ⟨P.image (π *ᵥ ·), G.image (auxDef_1218 π) ∪ G.image (fun g => algebraMap Ω K t ^ k₀ • auxDef_1218 π g) ∪
    (B ×ˢ Finset.univ).image (fun q => s q.2 • up K q.1), k₀, aux_sym_5150, ?_, h_step_54327.flat, ?_⟩
  · intro b V hV
    obtain ⟨u, θ, y, hu, hθ, hy, hyV, p, h_step_43532, ⟨c, p₀, hp₀, rfl⟩, w, h_step_26873⟩ := h_step_54327.shape b V hV
    obtain ⟨h_step_23817, hinv, aux_sym_3163, h_step_31128⟩ := alg_hom_ne_zero_lem_2 hG ht b V ((hU V).2 b hV) k₀
    have hu0 := aux_ne_zero_lem_108 hG V hu
    set τ := algebraMap Ω K (aux_sym_308 b) with hτ
    let ψ : aux_sym_5458 K r →ₗ[K] aux_sym_5458 K n := τ ^ k₀ • auxDef_1218 π
    have hψ : ∀ g, ψ g = τ ^ k₀ • auxDef_1218 π g := fun g => rfl
    set G' := G.image (auxDef_1218 π) ∪ G.image (fun g => algebraMap Ω K t ^ k₀ • auxDef_1218 π g) ∪
      (B ×ˢ Finset.univ).image (fun q => s q.2 • up K q.1) with hG'
    have hgen : ∀ g ∈ G, ψ g ∈ (G' : Set (aux_sym_5458 K n)) := by
      intro g hg
      rw [hψ, hτ]
      unfold aux_sym_308
      split_ifs
      · exact Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hg)))
      · rw [map_one, one_pow, one_smul]
        exact Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hg)))
    have aux_sym_6193 : ∀ g ∈ Submodule.span V (G : Set (aux_sym_5458 K r)), ψ g ∈ Submodule.span V (G' : Set (aux_sym_5458 K n)) :=
      fun g hg => aux_mem_lem_1580 ψ (fun g hg => Submodule.subset_span (hgen g hg)) hg
    refine ⟨u * τ ^ k₀, θ, y, aux_lem_21488 hG V hu h_step_23817 k₀, hθ, hy, hyV, π *ᵥ (c • p₀), (hle b _).trans h_step_43532,
      ⟨c, π *ᵥ p₀, Finset.mem_image_of_mem _ hp₀, Matrix.mulVec_smul π c p₀⟩,
      τ ^ k₀ • (π.map (algebraMap Ω K) *ᵥ w), ?_⟩
    have e1 : ∀ e, ψ (u • up K e) = (u * τ ^ k₀) • up K (π *ᵥ e) := fun e => by
      rw [hψ, map_smul, eq_of_matrix_lem_249, smul_smul, mul_comm]
    have e2 : ψ ((u / y) • up K (c • p₀)) = (u * τ ^ k₀ / y) • up K (π *ᵥ (c • p₀)) := by
      rw [hψ, map_smul, eq_of_matrix_lem_249, smul_smul]
      congr 1
      ring
    have aux_sym_7858 : ψ (w, u * θ * y) = (τ ^ k₀ • (π.map (algebraMap Ω K) *ᵥ w), u * τ ^ k₀ * θ * y) := by
      rw [hψ, alg_hom_eq_of_matrix_lem_23]
      ext
      · rfl
      · simp only [Prod.smul_snd, smul_eq_mul]
        ring
    apply le_antisymm
    · rw [Submodule.span_le]
      have hT : ∀ g ∈ Submodule.span V (G : Set (aux_sym_5458 K r)), ψ g ∈ Submodule.span V
          ((fun e => (u * τ ^ k₀) • up K e) '' {v | ν' b v ≤ 1} ∪
            {(u * τ ^ k₀ / y) • up K (π *ᵥ (c • p₀)),
              (τ ^ k₀ • (π.map (algebraMap Ω K) *ᵥ w), u * τ ^ k₀ * θ * y)}) := by
        intro g hg
        rw [h_step_26873] at hg
        refine aux_mem_lem_1580 ψ ?_ hg
        rintro g (⟨e, he, rfl⟩ | hg)
        · rw [e1]
          exact Submodule.subset_span (Or.inl ⟨π *ᵥ e, (hle b e).trans he, rfl⟩)
        · rcases hg with rfl | rfl
          · rw [e2]
            exact Submodule.subset_span (Or.inr (Or.inl rfl))
          · rw [aux_sym_7858]
            exact Submodule.subset_span (Or.inr (Or.inr rfl))
      intro g hg
      rw [hG', Finset.coe_union, Finset.coe_union] at hg
      rcases hg with (hg | hg) | hg
      · obtain ⟨g₀, hg₀, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hg)
        have e : auxDef_1218 π g₀ = (τ ^ k₀)⁻¹ • ψ g₀ := by
          rw [hψ, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ h_step_31128), one_smul]
        rw [SetLike.mem_coe, e]
        exact aux_lem_24988 hinv (hT g₀ (Submodule.subset_span hg₀))
      · obtain ⟨g₀, hg₀, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hg)
        have e : algebraMap Ω K t ^ k₀ • auxDef_1218 π g₀ = (algebraMap Ω K t ^ k₀ / τ ^ k₀) • ψ g₀ := by
          rw [hψ, smul_smul, div_mul_cancel₀ _ (pow_ne_zero _ h_step_31128)]
        rw [SetLike.mem_coe, e]
        exact aux_lem_24988 aux_sym_3163 (hT g₀ (Submodule.subset_span hg₀))
      · obtain ⟨⟨q, i⟩, hq, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hg)
        have h_step_40234 := (Finset.mem_product.1 hq).1
        have e : s i • up K q = (s i / u) • ((u * τ ^ k₀) • up K ((aux_sym_308 b ^ k₀)⁻¹ • q)) := by
          rw [alg_hom_eq_lem_305 ht b k₀ u q, smul_smul, div_mul_cancel₀ _ hu0]
        rw [SetLike.mem_coe, e]
        exact aux_lem_24988 (aux_mem_lem_2468 hG V hs hu i) (Submodule.subset_span (Or.inl
          ⟨_, le_of_submodule_lem_45 aux_sym_5150 b ((hB b).1 q h_step_40234).2, rfl⟩))
    · rw [Submodule.span_le]
      rintro g (⟨e, he, rfl⟩ | hg)
      · obtain ⟨i₀, hi₀, h_step_22970⟩ := aux_ne_zero_lem_789 hG V hs hu
        obtain ⟨a, ha, hae⟩ := (hB b).2 (aux_sym_308 b ^ k₀ • e) Submodule.mem_top (aux_lem_27781 aux_sym_5150 b k₀ he)
        have hsum : (u * τ ^ k₀) • up K e =
            ∑ q ∈ B, algebraMap Ω K (a q) • ((u / s i₀) • (s i₀ • up K q)) := by
          simp_rw [smul_smul (u / s i₀), div_mul_cancel₀ _ hi₀, smul_comm _ u, ← Finset.smul_sum,
            ← sum_eq_lem_739, ← hae, aux_sym_7291, smul_smul, map_pow]
          rfl
        show (u * τ ^ k₀) • up K e ∈ _
        rw [hsum]
        refine Submodule.sum_mem _ fun q hq => aux_lem_24988 (hV _ (ha q)) (aux_lem_24988 h_step_22970 ?_)
        exact Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_union_right _
          (Finset.mem_image.2 ⟨(q, i₀), Finset.mem_product.2 ⟨hq, Finset.mem_univ _⟩, rfl⟩)))
      · rcases hg with rfl | rfl
        · rw [SetLike.mem_coe, ← e2]
          exact aux_sym_6193 _ (h_step_26873 ▸ Submodule.subset_span (Or.inr (Or.inl rfl)))
        · rw [SetLike.mem_coe, ← aux_sym_7858]
          exact aux_sym_6193 _ (h_step_26873 ▸ Submodule.subset_span (Or.inr (Or.inr rfl)))
  · refine ⟨Ψ ∪ Z.image (fun c => algebraMap Ω K (t - algebraMap L Ω c)), ?_⟩
    intro V hV u' hu' g hg
    obtain ⟨b, hb⟩ := (hU V).1.1 hV
    obtain ⟨u, hu⟩ := (hG K V).1 (aux_sym_205 s)
    obtain ⟨h_step_23817, hinv, aux_sym_3163, h_step_31128⟩ := alg_hom_ne_zero_lem_2 hG ht b V ((hU V).2 b hb) k₀
    have hu0 := aux_ne_zero_lem_108 hG V hu
    have h_step_19278 := aux_ne_zero_lem_108 hG V hu'
    set τ := algebraMap Ω K (aux_sym_308 b) with hτ
    have hgen := aux_lem_21488 hG V hu h_step_23817 k₀
    have aux_sym_6589 : V.valuation u' = V.valuation (u * τ ^ k₀) := (((hG K V).2.1 _ _ hgen).2.2.1 u').1 hu'
    have aux_sym_9897 : ∀ (a : K) (S : Set K), S ⊆ ↑(Ψ ∪ Z.image (fun c => algebraMap Ω K (t - algebraMap L Ω c))) →
        a / (u * τ ^ k₀) ∈ V → Submodule.span V ((fun f => a • aux_decl_102 A A' f) '' S) ≤
          Submodule.span V ((fun f => u' • aux_decl_102 A A' f) ''
            ↑(Ψ ∪ Z.image (fun c => algebraMap Ω K (t - algebraMap L Ω c)))) := by
      intro a S hS ha
      refine submodule_le_lem_14 _ hS h_step_19278 ?_
      have hm : u * τ ^ k₀ / u' ∈ V := (aux_lem_474 V h_step_19278).1 aux_sym_6589.ge
      have e : a / u' = a / (u * τ ^ k₀) * (u * τ ^ k₀ / u') := by
        field_simp
      rw [e]
      exact mul_mem ha hm
    have h_step_11151 : (Ψ : Set K) ⊆ ↑(Ψ ∪ Z.image (fun c => algebraMap Ω K (t - algebraMap L Ω c))) := by
      rw [Finset.coe_union]
      exact Set.subset_union_left
    simp only [Finset.mem_union] at hg
    rcases hg with (hg | hg) | hg
    · obtain ⟨g₀, hg₀, rfl⟩ := Finset.mem_image.1 hg
      rw [eq_of_matrix_lem_30 π hκ]
      refine aux_sym_9897 u _ h_step_11151 ?_ (hΨ V hV u hu g₀ hg₀)
      rw [div_mul_cancel_left₀ hu0]
      exact hinv
    · obtain ⟨g₀, hg₀, rfl⟩ := Finset.mem_image.1 hg
      rw [← aux_eq_lem_9958, map_smul, aux_eq_lem_9958, eq_of_matrix_lem_30 π hκ]
      refine aux_sym_9897 (algebraMap Ω K t ^ k₀ * u) _ h_step_11151 ?_ ?_
      · rw [mul_comm (algebraMap Ω K t ^ k₀) u, mul_div_mul_left _ _ hu0]
        exact aux_sym_3163
      · refine aux_mem_lem_1580 (algebraMap Ω K t ^ k₀ • (LinearMap.id : (K × K) →ₗ[K] K × K)) ?_
          (hΨ V hV u hu g₀ hg₀)
        rintro _ ⟨f, hf, rfl⟩
        rw [LinearMap.smul_apply, LinearMap.id_apply, smul_smul]
        exact Submodule.subset_span ⟨f, hf, rfl⟩
    · obtain ⟨⟨q, i⟩, hq, rfl⟩ := Finset.mem_image.1 hg
      have h_step_40234 := (Finset.mem_product.1 hq).1
      obtain ⟨c, h_step_12891, hc⟩ := aux_sym_5944 b
      have hm := hc _ (le_of_submodule_lem_45 aux_sym_5150 b ((hB b).1 q h_step_40234).2)
      rw [alg_hom_eq_of_derivation_lem_18 hD c (htc c) (aux_ne_zero_lem_637 ht b) k₀ κ' hu0 (s i) q]
      refine aux_lem_24988 (mul_mem (aux_mem_lem_2468 hG V hs hu i) (hb _ hm)) ?_
      refine aux_sym_9897 (u * τ ^ k₀) {algebraMap Ω K (t - algebraMap L Ω c)} ?_ ?_ (Submodule.subset_span ⟨_, rfl, rfl⟩)
      · rw [Set.singleton_subset_iff, Finset.mem_coe]
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ h_step_12891)
      · rw [div_self (mul_ne_zero hu0 (pow_ne_zero _ h_step_31128))]
        exact one_mem V

end aux_sym_5167.AuxNs6225.AuxNs18
