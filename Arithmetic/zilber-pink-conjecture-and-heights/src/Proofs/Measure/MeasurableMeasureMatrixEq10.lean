module
public import Proofs.Measure.MeasureMatrixDet37
public import Proofs.Matrix.MatrixDetZmodEq24
public import Proofs.Measure.MeasureZmodPrime178
public import Proofs.Measure.MeasurableMeasureZmod53
public import Proofs.Measure.MeasurableMeasurePrimeLe11
public import Proofs.Measure.MeasurableMeasureZmod71

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Cone
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_9833.MeasurableMeasureNs75 aux_sym_9833.Cone.Order

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D)
  {n : ℕ} {a b c e : ℕ → ℝ → ℝ≥0} {E : aux_sym_1797 → ZMod (p ^ n)}

private theorem eq_of_zmod_lem_380 (hn : 0 < n) (x y : ZMod (p ^ n)) : aux_sym_1611 p 0 (x * y) = aux_sym_1611 p 0 x * aux_sym_1611 p 0 y := by
  have hd : p ∣ p ^ n := dvd_pow_self p hn.ne'
  simp only [eq_of_zmod_lem_220, ZMod.natCast_val]
  exact ZMod.cast_mul hd x y

private theorem eq_of_zmod_lem_273 (hn : 0 < n) (x y : ZMod (p ^ n)) : aux_sym_1611 p 0 (x + y) = aux_sym_1611 p 0 x + aux_sym_1611 p 0 y := by
  have hd : p ∣ p ^ n := dvd_pow_self p hn.ne'
  simp only [eq_of_zmod_lem_220, ZMod.natCast_val]
  exact ZMod.cast_add hd x y

private theorem eq_of_zmod_lem_383 (hn : 0 < n) (x y : ZMod (p ^ n)) : aux_sym_1611 p 0 (x - y) = aux_sym_1611 p 0 x - aux_sym_1611 p 0 y := by
  have hd : p ∣ p ^ n := dvd_pow_self p hn.ne'
  simp only [eq_of_zmod_lem_220, ZMod.natCast_val]
  exact ZMod.cast_sub hd x y

private theorem ne_zero_of_zmod_lem_7 (hn : 0 < n) {x : ZMod (p ^ n)} (hx : IsUnit x) : aux_sym_1611 p 0 x ≠ 0 := by
  have hd : p ∣ p ^ n := dvd_pow_self p hn.ne'
  obtain ⟨u, rfl⟩ := hx
  intro h
  have h1 := eq_of_zmod_lem_380 hn (u : ZMod (p ^ n)) (↑u⁻¹)
  rw [Units.mul_inv, h, zero_mul, eq_of_zmod_lem_220, ZMod.natCast_val, ZMod.cast_one hd] at h1
  exact one_ne_zero h1

private theorem of_zmod_lem_203 {X Y : aux_sym_1797 → ZMod (p ^ n)} (h : AuxNs2909 (aux_sym_352 X Y)) {α β γ δ : ZMod (p ^ n)}
    (hd : IsUnit (α * δ - β * γ)) :
    AuxNs2909 (aux_sym_352 (fun ω => α * X ω + β * Y ω) (fun ω => γ * X ω + δ * Y ω)) := by
  obtain ⟨u, hu⟩ := hd
  refine AuxNs2909.aux_lem_15845 h fun ω ω' => ?_
  simp only [aux_sym_352, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    have e1 : (α * δ - β * γ) * X ω = (α * δ - β * γ) * X ω' := by linear_combination δ * h1 - β * h2
    have e2 : (α * δ - β * γ) * Y ω = (α * δ - β * γ) * Y ω' := by linear_combination α * h2 - γ * h1
    rw [← hu] at e1 e2
    exact ⟨(Units.mul_right_inj u).1 e1, (Units.mul_right_inj u).1 e2⟩

private theorem aux_lem_18355 {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 (aux_sym_352 E₁ E₂))
    (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ n))) (hg : IsUnit g.det) :
    AuxNs2909 (aux_sym_352 (aux_sym_378 (g 0) ![E₁, E₂]) (aux_sym_378 (g 1) ![E₁, E₂])) := by
  obtain ⟨α, β, γ, δ, hL, hL', aux_sym_6395⟩ := zmod_eq_of_matrix_det_lem g hg E₁ E₂ (0 : ZMod p)
  have h := of_zmod_lem_203 (aux_lem_14401 (p := p) hE (0 : ZMod p)).1 aux_sym_6395
  rw [show aux_sym_378 (g 0) ![E₁, E₂] = _ from funext hL, show aux_sym_378 (g 1) ![E₁, E₂] = _ from funext hL']
  exact h

private theorem aux_sym_9942 (hn : 0 < n) {x y : ℕ → ℝ → ℝ≥0} (hx : AuxNs5949 n x) (hy : AuxNs5949 n y)
    (hyx : ∀ i, ∀ μ ∈ aux_decl_165 p, y i μ ≤ x i μ) (hb : AuxNs5949 n b) (he : AuxNs5949 n e)
    (h_step_42796 : ∀ i, ∀ μ ∈ aux_decl_165 p, e i μ ≤ b i μ) {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)}
    (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ n))) (hg : IsUnit g.det)
    {w : OnePoint (ZMod p)} (hw : ¬ AuxNs6901 E₁ E₂ w (aux_sym_378 (g 0) ![E₁, E₂]) (aux_sym_378 (g 1) ![E₁, E₂])) :
    aux_sym_6129 (zmodPrimeNnrealDef_6 S n x (aux_sym_378 (g 0) ![E₁, E₂]) ⊞₂ zmodPrimeNnrealDef_6 S n y (aux_sym_378 (g 1) ![E₁, E₂])) (zmodNnrealDef_14 S n b e E₁ E₂ w) =
      aux_decl_156 p n x e + aux_decl_156 p n y b := by
  obtain ⟨α, β, γ, δ, hL, hL', aux_sym_6395⟩ := zmod_eq_of_matrix_det_lem g hg E₁ E₂ w
  have hβ : IsUnit β := by
    apply of_zmod_lem_232
    intro h0
    apply hw
    have hα : aux_sym_1611 p 0 α ≠ 0 := by
      intro hα0
      apply ne_zero_of_zmod_lem_7 hn aux_sym_6395
      rw [eq_of_zmod_lem_383 hn, eq_of_zmod_lem_380 hn, eq_of_zmod_lem_380 hn, hα0, h0]
      simp
    refine ⟨g, hg, rfl, rfl, Units.mk0 _ hα, fun ω => ?_⟩
    rw [hL ω, eq_of_zmod_lem_273 hn, eq_of_zmod_lem_380 hn, eq_of_zmod_lem_380 hn, h0, zero_mul, add_zero, Units.val_mk0]
  set X := aux_sym_4010 E₁ E₂ w with hX
  set Y := aux_sym_8286 E₁ E₂ w with hY
  have hXY : AuxNs2909 (aux_sym_352 X Y) := (aux_lem_14401 hE w).1
  obtain ⟨Δ, hΔ⟩ := aux_sym_6395
  rw [show aux_sym_378 (g 0) ![E₁, E₂] = _ from funext hL, show aux_sym_378 (g 1) ![E₁, E₂] = _ from funext hL']
  set Λ : aux_sym_1797 → ZMod (p ^ n) := fun ω => α * X ω + β * Y ω with hΛ
  set Λ' : aux_sym_1797 → ZMod (p ^ n) := fun ω => γ * X ω + δ * Y ω with h_step_46660
  have h_step_33834 : AuxNs2909 (aux_sym_352 X Λ) := by
    have h := of_zmod_lem_203 hXY (α := 1) (β := 0) (γ := α) (δ := β) (by rw [one_mul, zero_mul, sub_zero]; exact hβ)
    have hXe : (fun ω => (1 : ZMod (p ^ n)) * X ω + 0 * Y ω) = X := by funext ω; ring
    rw [hXe] at h
    exact h
  have h_step_4550 : AuxNs2909 (aux_sym_352 Λ' Λ) := by
    refine of_zmod_lem_203 hXY ?_
    have h : γ * β - δ * α = -(α * δ - β * γ) := by ring
    rw [h, ← hΔ]
    exact (Units.isUnit Δ).neg
  have hβ' : IsUnit (-(β * ↑Δ⁻¹)) := (hβ.mul (Units.isUnit _)).neg
  have h_step_55349 : (fun ω => (hβ'.unit : ZMod (p ^ n)) * Λ' ω +
      (p : ZMod (p ^ n)) ^ ((0 : Fin 2) : ℕ) * (δ * ↑Δ⁻¹) * Λ ω) = X := by
    funext ω
    simp only [IsUnit.unit_spec, Fin.val_zero, pow_zero, one_mul, Λ, Λ']
    have h_step_34887 : (↑Δ⁻¹ : ZMod (p ^ n)) * (α * δ - β * γ) = 1 := by rw [← hΔ]; exact Δ.inv_mul
    linear_combination (X ω) * h_step_34887
  have s1 := zmod_lem_72 S hy hx 0 (fun m μ hμ => by simpa using hyx m μ hμ) hβ'.unit (δ * ↑Δ⁻¹) h_step_4550
  rw [h_step_55349] at s1
  have h_step_1263 : (fun ω => (hβ.unit : ZMod (p ^ n)) * Y ω + (p : ZMod (p ^ n)) ^ ((0 : Fin 2) : ℕ) * α * X ω) = Λ := by
    funext ω
    simp only [IsUnit.unit_spec, Fin.val_zero, pow_zero, one_mul, Λ]
    ring
  have s2 := zmod_lem_72 S he hb 0 (fun m μ hμ => by simpa using h_step_42796 m μ hμ) hβ.unit α hXY.swap
  rw [h_step_1263] at s2
  have aux_sym_8385 : zmodNnrealDef_14 S n b e E₁ E₂ w = zmodPrimeNnrealDef_6 S n e Λ ⊞₂ zmodPrimeNnrealDef_6 S n b X := by
    show zmodPrimeNnrealDef_6 S n b X ⊞₂ zmodPrimeNnrealDef_6 S n e Y = _
    rw [aux_sym_7494, s2]
  rw [aux_sym_8385, aux_sym_7494 (zmodPrimeNnrealDef_6 S n x Λ) (zmodPrimeNnrealDef_6 S n y Λ'), ← s1, aux_sym_7494 (zmodPrimeNnrealDef_6 S n y X)]
  have hU : AuxNs2909 (aux_sym_352 Λ X) := h_step_33834.swap
  have fix : ∀ {d : ℕ → ℝ → ℝ≥0} {Z : aux_sym_1797 → ZMod (p ^ n)}, AuxNs5949 n d → AuxNs2909 Z →
      AuxNs3846 (zmodPrimeNnrealDef_6 S n d Z) ∧ aux_sym_34 Z (zmodPrimeNnrealDef_6 S n d Z) := fun hd aux_sym_5944 => (S.aux_lem_5543 aux_sym_5944).2 _ (aux_sym_6999 S hd)
  have hxe : AuxNs3846 (zmodPrimeNnrealDef_6 S n x Λ ⊞₂ zmodPrimeNnrealDef_6 S n e Λ) :=
    ((S.aux_lem_5543 hU.aux_decl_90).2 _ (Cone.box (aux_sym_6999 S hx) (aux_sym_6999 S he))).1
  rw [(dist_eq_lem_155 hU.aux_lem_150 (fix hx hU.aux_decl_90).1 (fix he hU.aux_decl_90).1 hxe (fix hx hU.aux_decl_90).2 (fix he hU.aux_decl_90).2
    (fix hy hU.snd).2 (fix hb hU.snd).2).2.1, aux_eq_lem_13245 S hx he hU.aux_decl_90, aux_eq_lem_13245 S hy hb hU.snd]

omit [W.IsDense] in
private theorem eq_zero_of_zmod_nnreal_lem_10 (d : ℕ → ℝ → ℝ≥0) (F : aux_sym_1797 → ZMod (p ^ 0)) : zmodPrimeNnrealDef_6 S 0 d F = 0 := by
  simp [zmodPrimeNnrealDef_6, aux_sym_4518]

private theorem finset_sum_mem_lem_11 (ha : AuxNs5949 n a) (hc : AuxNs5949 n c) (hb : AuxNs5949 n b) (he : AuxNs5949 n e)
    (h_step_42796 : ∀ i, ∀ μ ∈ aux_decl_165 p, e i μ ≤ b i μ) :
    ∑ j ∈ Finset.range (n + 1), ∑ j' ∈ Finset.range (n + 1),
      (aux_decl_156 p n (auxDef_5939 (max j j') (nnrealDef_170 p a c j j')) e + aux_decl_156 p n (auxDef_5939 (min j j') (nnrealDef_170 p a c j j')) b) =
      aux_decl_156 p n (a + c) e + ∑ m ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (a m ⊓ c m)) (aux_sym_9833.aux_sym_23 p (b m - e m)) := by
  exact finset_sum_mem_lem_50 ha hc hb he h_step_42796 (fun i μ => finset_sum_lt_lem_20 ha hc i μ) (fun i μ => finset_sum_lt_lem_19 ha hc i μ)
    (fun i μ => finset_sum_lt_lem ha hc i μ)

private theorem le_of_zmod_lem_31 {x y : ℕ → ℝ → ℝ≥0} (hx : AuxNs5949 n x) (hy : AuxNs5949 n y)
    (hyx : ∀ i, ∀ μ ∈ aux_decl_165 p, y i μ ≤ x i μ) (hb : AuxNs5949 n b) (he : AuxNs5949 n e)
    (hint : ∀ m, ∀ μ ∈ aux_decl_165 p, e m μ ≤ b m μ ∧ b (m + 1) μ ≤ e m μ) {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)}
    (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) (g : Matrix (Fin 2) (Fin 2) (ZMod (p ^ n))) (hg : IsUnit g.det)
    (w : OnePoint (ZMod p)) :
    aux_decl_156 p n x e + aux_decl_156 p n y b ≤
      aux_sym_6129 (zmodPrimeNnrealDef_6 S n x (aux_sym_378 (g 0) ![E₁, E₂]) ⊞₂ zmodPrimeNnrealDef_6 S n y (aux_sym_378 (g 1) ![E₁, E₂])) (zmodNnrealDef_14 S n b e E₁ E₂ w) := by
  have h_step_42796 : ∀ i, ∀ μ ∈ aux_decl_165 p, e i μ ≤ b i μ := fun i μ hμ => (hint i μ hμ).1
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [aux_decl_156, Finset.range_zero, Finset.sum_empty, add_zero, zmodNnrealDef_14, aux_sym_5829]
    rw [eq_zero_of_zmod_nnreal_lem_10 S, eq_zero_of_zmod_nnreal_lem_10 S, eq_zero_of_zmod_nnreal_lem_10 S, eq_zero_of_zmod_nnreal_lem_10 S, aux_sym_3680]
    simp
  by_cases hF : AuxNs6901 E₁ E₂ w (aux_sym_378 (g 0) ![E₁, E₂]) (aux_sym_378 (g 1) ![E₁, E₂])
  · rw [eq_of_zmod_lem_261 S hb he hint hE hF]
    have hU := aux_lem_18355 hE g hg
    have fix : ∀ {d : ℕ → ℝ → ℝ≥0} {Z : aux_sym_1797 → ZMod (p ^ n)}, AuxNs5949 n d → AuxNs2909 Z →
        AuxNs3846 (zmodPrimeNnrealDef_6 S n d Z) ∧ aux_sym_34 Z (zmodPrimeNnrealDef_6 S n d Z) := fun hd aux_sym_5944 => (S.aux_lem_5543 aux_sym_5944).2 _ (aux_sym_6999 S hd)
    have hxb : AuxNs3846 (zmodPrimeNnrealDef_6 S n x (aux_sym_378 (g 0) ![E₁, E₂]) ⊞₂ zmodPrimeNnrealDef_6 S n b (aux_sym_378 (g 0) ![E₁, E₂])) :=
      ((S.aux_lem_5543 hU.aux_decl_90).2 _ (Cone.box (aux_sym_6999 S hx) (aux_sym_6999 S hb))).1
    rw [(dist_eq_lem_155 hU.aux_lem_150 (fix hx hU.aux_decl_90).1 (fix hb hU.aux_decl_90).1 hxb (fix hx hU.aux_decl_90).2 (fix hb hU.aux_decl_90).2
      (fix hy hU.snd).2 (fix he hU.snd).2).2.1, aux_eq_lem_13245 S hx hb hU.aux_decl_90, aux_eq_lem_13245 S hy he hU.snd]
    exact le_of_nnreal_lem_138 hx hy hb he hyx h_step_42796
  · exact (aux_sym_9942 S hn hx hy hyx hb he h_step_42796 hE g hg hF).ge

private theorem finset_of_zmod_lem_11 (ha : AuxNs5949 n a) (hc : AuxNs5949 n c) {E : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 E) :
    (aux_sym_4518 (Finset.range (n + 1)) fun j => aux_sym_4518 (Finset.range (n + 1)) fun j' => S.G (nnrealDef_170 p a c j j') n j E) =
      zmodPrimeNnrealDef_6 S n a E := by
  have hγ : ∀ j j', aux_sym_8188 p (nnrealDef_170 p a c j j') := aux_lem_13975 ha hc
  have gen : ∀ (γ : ℝ → ℝ≥0) (l : ℕ), aux_sym_8188 p γ → l ≤ n → ∀ E : aux_sym_1797 → ZMod (p ^ n),
      Cone (S.aux_sym_1281 n E) (S.G γ n l E) := fun γ l hγ' hl E => Cone.gen (Or.inl ⟨γ, l, hγ', hl, rfl⟩)
  have hK := (S.aux_lem_5543 hE).1
  rw [finset_eq_lem_29 hK (g := fun j => aux_sym_4518 (Finset.range (n + 1)) fun j' => S.G (nnrealDef_170 p a c j j') n j E) n
    fun j hj => mem_of_finset_lem_69 hK fun j' _ => gen _ _ (hγ _ _) hj E]
  rw [AuxNs2796.eq_zero_of_finset_lem_6 (s := Finset.range (n + 1)) (u := fun j' => S.G (nnrealDef_170 p a c 0 j') n 0 E)
    fun j' _ => S.aux_sym_478 (hγ _ _) hE, aux_sym_3680]
  unfold zmodPrimeNnrealDef_6
  refine aux_sym_1256.aux_eq_lem_11186 fun m hm => ?_
  simp only [Finset.mem_range] at hm
  rw [finset_sum_eq_lem_56 ha hc m, S.sum_eq_of_nnreal_finset_lem_4 (fun j' _ => hγ _ _) (by omega) hE]

private theorem finset_of_zmod_lem_5 (ha : AuxNs5949 n a) (hc : AuxNs5949 n c) {E : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 E) :
    (aux_sym_4518 (Finset.range (n + 1)) fun j => aux_sym_4518 (Finset.range (n + 1)) fun j' => S.G (nnrealDef_170 p a c j j') n j' E) =
      zmodPrimeNnrealDef_6 S n c E := by
  have hγ : ∀ j j', aux_sym_8188 p (nnrealDef_170 p a c j j') := aux_lem_13975 ha hc
  have gen : ∀ (γ : ℝ → ℝ≥0) (l : ℕ), aux_sym_8188 p γ → l ≤ n → ∀ E : aux_sym_1797 → ZMod (p ^ n),
      Cone (S.aux_sym_1281 n E) (S.G γ n l E) := fun γ l hγ' hl E => Cone.gen (Or.inl ⟨γ, l, hγ', hl, rfl⟩)
  have hK := (S.aux_lem_5543 hE).1
  rw [eq_of_finset_lem_368 hK (Finset.range (n + 1)) (Finset.range (n + 1))
    (f := fun j j' => S.G (nnrealDef_170 p a c j j') n j' E) fun j _ j' hj' => gen _ _ (hγ _ _) (by simp at hj'; omega) E]
  rw [finset_eq_lem_29 hK (g := fun j' => aux_sym_4518 (Finset.range (n + 1)) fun j => S.G (nnrealDef_170 p a c j j') n j' E) n
    fun j' hj' => mem_of_finset_lem_69 hK fun j _ => gen _ _ (hγ _ _) hj' E]
  rw [AuxNs2796.eq_zero_of_finset_lem_6 (s := Finset.range (n + 1)) (u := fun j => S.G (nnrealDef_170 p a c j 0) n 0 E)
    fun j _ => S.aux_sym_478 (hγ _ _) hE, aux_sym_3680]
  unfold zmodPrimeNnrealDef_6
  refine aux_sym_1256.aux_eq_lem_11186 fun m hm => ?_
  simp only [Finset.mem_range] at hm
  rw [finset_sum_eq_lem_118 ha hc m, S.sum_eq_of_nnreal_finset_lem_4 (fun j _ => hγ _ _) (by omega) hE]

private theorem finset_eq_of_zmod_lem_8 (ha : AuxNs5949 n a) (hc : AuxNs5949 n c) {L L' : aux_sym_1797 → ZMod (p ^ n)}
    (hU : AuxNs2909 (aux_sym_352 L L')) :
    zmodPrimeNnrealDef_6 S n a L ⊞₂ zmodPrimeNnrealDef_6 S n c L' = aux_sym_4518 (Finset.range (n + 1)) fun j => aux_sym_4518 (Finset.range (n + 1))
      fun j' => S.G (nnrealDef_170 p a c j j') n j L ⊞₂ S.G (nnrealDef_170 p a c j j') n j' L' := by
  obtain ⟨ℒ, h_step_50765, h₁, h₂⟩ := aux_mem_lem_2080 S hU
  have hγ : ∀ j j', aux_sym_8188 p (nnrealDef_170 p a c j j') := aux_lem_13975 ha hc
  have m₁ : ∀ j ∈ Finset.range (n + 1), ∀ j', S.G (nnrealDef_170 p a c j j') n j L ∈ ℒ := fun j hj j' =>
    h₁ _ (Cone.gen (Or.inl ⟨_, j, hγ j j', by simp at hj; omega, rfl⟩))
  have m₂ : ∀ j' ∈ Finset.range (n + 1), ∀ j, S.G (nnrealDef_170 p a c j j') n j' L' ∈ ℒ := fun j' hj' j =>
    h₂ _ (Cone.gen (Or.inl ⟨_, j', hγ j j', by simp at hj'; omega, rfl⟩))
  rw [← finset_of_zmod_lem_11 S ha hc hU.aux_decl_90, ← finset_of_zmod_lem_5 S ha hc hU.snd,
    ← AuxNs938.aux_sym_8544 h_step_50765 (fun j hj => mem_of_finset_lem_69 h_step_50765 fun j' _ => m₁ j hj j')
      (fun j _ => mem_of_finset_lem_69 h_step_50765 fun j' hj' => m₂ j' hj' j)]
  refine aux_sym_1256.aux_eq_lem_11186 fun j hj => ?_
  exact (AuxNs938.aux_sym_8544 h_step_50765 (fun j' _ => m₁ j hj j') (fun j' hj' => m₂ j' hj' j)).symm

private theorem aux_eq_lem_5800 (ha : AuxNs5949 n a) (hc : AuxNs5949 n c) (j j' : ℕ) :
    aux_sym_9833.aux_sym_23 p (nnrealDef_170 p a c j j') = nnrealDef_170 p a c j j' := by
  funext μ
  rw [aux_eq_lem_14884]
  split_ifs with hμ
  · rfl
  · exact ((aux_lem_13975 ha hc j j').2 μ hμ).symm

omit [Fact p.Prime] in
private theorem aux_lem_710 {γ : ℝ → ℝ≥0} (hm : Measurable γ) {B : ℝ≥0} (hB : ∀ μ, γ μ ≤ B) {j : ℕ}
    (hj : j ≤ n) : AuxNs5949 n (auxDef_5939 j γ) := by
  refine ⟨fun m => ?_, ⟨B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · unfold auxDef_5939; split_ifs
    · exact hm
    · exact measurable_const
  · unfold auxDef_5939; split_ifs
    · exact hB μ
    · simp
  · unfold auxDef_5939; split_ifs <;> first | exact le_rfl | (exfalso; omega) | simp
  · unfold auxDef_5939; simp [show ¬ m < j by omega]

omit [Fact p.Prime] in
private theorem aux_sym_1373 {γ : ℝ → ℝ≥0} {j j' : ℕ} (h : j' ≤ j) (i : ℕ) (μ : ℝ) :
    auxDef_5939 j' γ i μ ≤ auxDef_5939 j γ i μ := by
  unfold auxDef_5939; split_ifs <;> first | exact le_rfl | (exfalso; omega) | simp

theorem finset_sum_le_of_zmod_lem_6 (ha : AuxNs5949 n a) (hc : AuxNs5949 n c) (hb : AuxNs5949 n b) (he : AuxNs5949 n e)
    (hint : ∀ m, ∀ μ ∈ aux_decl_165 p, e m μ ≤ b m μ ∧ b (m + 1) μ ≤ e m μ) {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)}
    (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) {v : OnePoint (ZMod p)} {L L' : aux_sym_1797 → ZMod (p ^ n)} (hF : AuxNs6901 E₁ E₂ v L L')
    (w : OnePoint (ZMod p)) :
    aux_decl_156 p n (a + c) e + ∑ m ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (a m ⊓ c m)) (aux_sym_9833.aux_sym_23 p (b m - e m)) ≤
      aux_sym_6129 (zmodPrimeNnrealDef_6 S n a L ⊞₂ zmodPrimeNnrealDef_6 S n c L') (zmodNnrealDef_14 S n b e E₁ E₂ w) := by
  obtain ⟨g, hg, rfl, rfl, -⟩ := hF
  have hU := aux_lem_18355 hE g hg
  have h_step_42796 : ∀ i, ∀ μ ∈ aux_decl_165 p, e i μ ≤ b i μ := fun i μ hμ => (hint i μ hμ).1
  rw [finset_eq_of_zmod_lem_8 S ha hc hU, aux_sym_876, ← finset_sum_mem_lem_11 ha hc hb he h_step_42796]
  refine le_trans ?_ (sum_lem_175 _ _ _)
  refine Finset.sum_le_sum fun j hj => le_trans ?_ (sum_lem_175 _ _ _)
  refine Finset.sum_le_sum fun j' hj' => ?_
  simp only [Finset.mem_range] at hj hj'
  have h_step_23577 : Measurable (nnrealDef_170 p a c j j') := (aux_lem_13975 (p := p) ha hc j j').1.1
  obtain ⟨A, hA⟩ := ha.2.1
  obtain ⟨C, hC⟩ := hc.2.1
  set B := max A C
  have aux_sym_7917 : ∀ μ, nnrealDef_170 p a c j j' μ ≤ B := fun μ =>
    calc nnrealDef_170 p a c j j' μ ≤ nnrealDef_94 p a c j μ := tsub_le_self.trans (min_le_left _ _)
      _ ≤ nnrealDef_94 p a c 0 μ := aux_lem_17224 ha μ (Nat.zero_le j)
      _ ≤ max A C := by
        simp only [nnrealDef_94, ↓reduceIte]
        exact max_le_max ((aux_sym_10251 _ μ).trans (hA 0 μ)) ((aux_sym_10251 _ μ).trans (hC 0 μ))
  have hbl : ∀ {k : ℕ} {F : aux_sym_1797 → ZMod (p ^ n)}, k ≤ n → AuxNs2909 F →
      S.G (nnrealDef_170 p a c j j') n k F = zmodPrimeNnrealDef_6 S n (auxDef_5939 k (nnrealDef_170 p a c j j')) F := fun hk hF => by
    rw [eq_of_measurable_nnreal_lem_4 S h_step_23577 ⟨B, aux_sym_7917⟩ hk hF, aux_eq_lem_5800 ha hc]
  rw [aux_sym_876, hbl (by omega) hU.aux_decl_90, hbl (by omega) hU.snd]
  rcases le_total j' j with h | h
  · rw [max_eq_left h, min_eq_right h]
    exact le_of_zmod_lem_31 S (aux_lem_710 h_step_23577 aux_sym_7917 (by omega)) (aux_lem_710 h_step_23577 aux_sym_7917 (by omega))
      (fun i μ _ => aux_sym_1373 h i μ) hb he hint hE g hg w
  · rw [max_eq_right h, min_eq_left h, aux_sym_7494]
    have hg' : IsUnit (Matrix.of ![g 1, g 0]).det := by
      rw [Matrix.det_fin_two] at hg ⊢
      have h' : Matrix.of ![g 1, g 0] 0 0 * Matrix.of ![g 1, g 0] 1 1 -
          Matrix.of ![g 1, g 0] 0 1 * Matrix.of ![g 1, g 0] 1 0 = -(g 0 0 * g 1 1 - g 0 1 * g 1 0) := by
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      rw [h']
      exact hg.neg
    exact le_of_zmod_lem_31 S (aux_lem_710 h_step_23577 aux_sym_7917 (by omega)) (aux_lem_710 h_step_23577 aux_sym_7917 (by omega))
      (fun i μ _ => aux_sym_1373 h i μ) hb he hint hE (Matrix.of ![g 1, g 0]) hg' w

theorem finset_sum_mem_of_zmod_lem (ha : AuxNs5949 n a) (hc : AuxNs5949 n c) (hb : AuxNs5949 n b) (he : AuxNs5949 n e)
    (hca : ∀ m, ∀ μ ∈ aux_decl_165 p, c m μ ≤ a m μ) (hint : ∀ m, ∀ μ ∈ aux_decl_165 p, e m μ ≤ b m μ ∧ b (m + 1) μ ≤ e m μ)
    {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 (aux_sym_352 E₁ E₂)) {v : OnePoint (ZMod p)} {L L' : aux_sym_1797 → ZMod (p ^ n)}
    (hF : AuxNs6901 E₁ E₂ v L L') {w : OnePoint (ZMod p)} (hw : w ≠ v) :
    aux_sym_6129 (zmodPrimeNnrealDef_6 S n a L ⊞₂ zmodPrimeNnrealDef_6 S n c L') (zmodNnrealDef_14 S n b e E₁ E₂ w) =
      aux_decl_156 p n (a + c) e + ∑ m ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (a m ⊓ c m)) (aux_sym_9833.aux_sym_23 p (b m - e m)) := by
  obtain ⟨g, hg, rfl, rfl, u, hu⟩ := hF
  have h_step_42796 : ∀ i, ∀ μ ∈ aux_decl_165 p, e i μ ≤ b i μ := fun i μ hμ => (hint i μ hμ).1
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [aux_decl_156, Finset.range_zero, Finset.sum_empty, add_zero, zmodNnrealDef_14, aux_sym_5829]
    rw [eq_zero_of_zmod_nnreal_lem_10 S, eq_zero_of_zmod_nnreal_lem_10 S, eq_zero_of_zmod_nnreal_lem_10 S, eq_zero_of_zmod_nnreal_lem_10 S, aux_sym_3680]
    simp
  have hnot : ¬ AuxNs6901 E₁ E₂ w (aux_sym_378 (g 0) ![E₁, E₂]) (aux_sym_378 (g 1) ![E₁, E₂]) := by
    rintro ⟨-, -, -, -, u', hu'⟩
    obtain ⟨β, χ, h_step_45958⟩ := zmod_eq_lem_89 (E₁ := E₁) (E₂ := E₂) (Ne.symm hw)
    obtain ⟨ω, h1, h2⟩ := eq_of_zmod_lem_111 (aux_lem_14401 (p := p) hE v).1 0 1
    have aux_sym_5336 := hu ω
    have aux_sym_5555 := hu' ω
    have hz : aux_sym_1611 p 0 (0 : ZMod (p ^ n)) = 0 := by simp [eq_of_zmod_lem_220]
    rw [h1, hz, mul_zero] at aux_sym_5336
    rw [h_step_45958] at aux_sym_5555
    simp only [h1, h2, mul_one, mul_zero, add_zero] at aux_sym_5555
    rw [aux_sym_5336] at aux_sym_5555
    exact (mul_ne_zero u'.ne_zero (ne_zero_of_zmod_lem_7 hn β.isUnit)) aux_sym_5555.symm
  rw [aux_sym_9942 S hn ha hc hca hb he h_step_42796 hE g hg hnot]
  exact finset_sum_mem_lem_57 ha hc hb he hca h_step_42796

end aux_sym_9833.Cone
