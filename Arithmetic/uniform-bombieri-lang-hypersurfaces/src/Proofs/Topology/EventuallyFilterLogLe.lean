module

public import Proofs.Topology.FilterFinsetSumEq2
public import Proofs.Topology.EventuallyFilterDistLe4
public import Proofs.Topology.TendstoEventuallyNhdsLe8
public import Proofs.Topology.TendstoNhdsFilter8
import Proofs.Euclidean.EuclideanDistFinsetLe

@[expose] public section

open Finset Filter Topology

namespace aux_sym_4249

namespace AuxNs1051
variable {Q : Type} [Fintype Q] [DecidableEq Q]

private theorem log_card_le_lem_112 {P V A : Type} [Fintype V] [DecidableEq V] [Fintype A] (F : AuxStruct18 P) (T : (V → A) → ℚ)
    (y y' : V → P) : F.val (aux_sym_2072 T y') ≤ F.val (aux_sym_2072 T y) + Real.log (Fintype.card A) * ∑ v, F.d (y v) (y' v) := by
  rw [mul_sum]
  exact F.log_card_le_lem_20 T y y' (fun _ => univ) fun _ _ _ => mem_univ _

private theorem log_card_le_lem_127 {P V A : Type} [Fintype V] [DecidableEq V] [Fintype A] (F : AuxStruct18 P) (T : (V → A) → ℚ)
    (z : P) (y : V → P) {t : ℝ} (ht : ∀ v, F.d z (y v) ≤ t) :
    F.val (aux_sym_2072 T y) ≤ Real.log (Fintype.card A) * (Fintype.card V * t) := by
  have h := log_card_le_lem_112 F T (fun _ => z) y
  rw [F.aux_sym_10984 T (fun _ => z) fun _ _ => rfl, zero_add] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (Real.log_natCast_nonneg _))
  simpa using sum_le_card_nsmul univ _ t fun v _ => ht v

omit [DecidableEq Q] in
private theorem log_card_eq_lem (ι : Type) [Fintype ι] [DecidableEq ι] :
    Real.log (Fintype.card (ι → Q)) = Fintype.card ι * Real.log (Fintype.card Q) := by
  rw [Fintype.card_fun, Nat.cast_pow, Real.log_pow]

private theorem log_card_le_of_finset_lem_33 {P : Type} (F : AuxStruct18 P) (L : Fin 3 → (aux_sym_7379 → Q) → ℚ) {k : ℕ} (τ : Fin 3 → ℕ)
    (M : Finset (Fin k)) (z : P) (y : aux_sym_7379 → P) {t : ℝ} (ht : ∀ l, F.d z (y l) ≤ t)
    (h0 : (fun x : aux_sym_7379 → Fin k → Q => (∏ i ∈ M, L 0 fun l => x l i) * aux_sym_5108 L k τ M x) ≠ 0) :
    F.val (aux_sym_2072 (fun x : aux_sym_7379 → Fin k → Q => (∏ i ∈ M, L 0 fun l => x l i) * aux_sym_5108 L k τ M x) y) ≤
      #M * F.val (aux_sym_2072 (L 0) y) + (k - #M) * (4 * t * Real.log (Fintype.card Q)) := by
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 h0
  have hL : ∀ _ : M, L 0 ≠ 0 := fun i h => prod_ne_zero_iff.1 (left_ne_zero_of_mul hx₀) i i.2 (by rw [h]; rfl)
  let R : (aux_sym_7379 → {i // i ∉ M} → Q) → ℚ := fun u => aux_sym_5108 L k τ M fun l i => if h : i ∈ M then x₀ l i else u l ⟨i, h⟩
  have hres : AuxNs451 (fun x : aux_sym_7379 → Fin k → Q => (∏ i ∈ M, L 0 fun l => x l i) * aux_sym_5108 L k τ M x)
      (aux_sym_6806 (aux_decl_529 (X := fun (_ : M) (_ : aux_sym_7379) => Q) fun _ => L 0) R) :=
    AuxNs451.sub' (fun _ a => (fun i => a i, fun i => a i)) fun x => by
      rw [← prod_coe_sort M, aux_eq_lem_8920 L τ M (z' := fun l i => if i ∈ M then x₀ l i else x l i)
        fun l i hi => (ite_eq_right hi).symm]
      rfl
  refine (F.aux_sym_81 hres y).trans ((F.aux_sym_351 _ _ y).trans (add_le_add (le_of_eq ?_) ?_))
  · rw [F.aux_decl_529 _ hL, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
  · refine (log_card_le_lem_127 F R z y ht).trans_eq ?_
    have hk : #M ≤ k := by simpa using card_le_univ M
    rw [log_card_eq_lem, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, Nat.cast_sub hk]
    simp only [aux_sym_7379, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    push_cast
    ring

theorem log_card_le_lem_42 {P : Type} (F : AuxStruct18 P) (L : Fin 3 → (aux_sym_7379 → Q) → ℚ) (k : ℕ) (τ : Fin 3 → ℕ) {μ : ℕ}
    (hμ : μ ≤ τ 0) (hk : μ ≤ k) (z : P) (y w : aux_sym_7379 → P) {t : ℝ} (ht : ∀ l, F.d z (y l) ≤ t) :
    F.val (aux_sym_2072 (aux_decl_1013 L k τ) y) ≤ μ * (F.val (aux_sym_2072 (L 0) w) + Real.log (Fintype.card Q) * ∑ l, F.d (w l) (y l)) +
      (k - μ) * (4 * t * Real.log (Fintype.card Q)) + 4 * t * Real.log (k.choose μ) := by
  have hQ := Real.log_natCast_nonneg (Fintype.card Q)
  have hC := Real.log_natCast_nonneg (k.choose μ)
  have aux_sym_9449 : 0 ≤ t := (F.aux_sym_1976 ..).trans (ht default)
  have hg : F.g y ≤ 4 * t := (F.sum_le_lem_365 y z).trans (by simpa using sum_le_card_nsmul univ _ t fun l _ => ht l)
  have hsum : aux_decl_1013 L k τ = ∑ M : powersetCard μ (univ : Finset (Fin k)),
      fun x : aux_sym_7379 → Fin k → Q => (∏ i ∈ M.1, L 0 fun l => x l i) * aux_sym_5108 L k τ M x := funext fun x => by
    rw [sum_prod_eq_lem_30 L τ hμ, Finset.sum_apply, ← sum_coe_sort]
  by_cases h0 : aux_decl_1013 L k τ = 0
  · have hd : 0 ≤ ∑ l, F.d (w l) (y l) := sum_nonneg fun _ _ => F.aux_sym_1976 ..
    have aux_sym_6589 := F.aux_sym_189 (aux_sym_2072 (L 0) w)
    have hk' : (0 : ℝ) ≤ k - μ := sub_nonneg.2 (by exact_mod_cast hk)
    rw [h0, F.zero]
    positivity
  rw [hsum] at h0 ⊢
  refine (F.aux_lem_504 _ y (fun M hM => ?_) h0).trans (add_le_add le_rfl ?_)
  · have h := log_card_le_of_finset_lem_33 F L τ M.1 z y ht hM
    rw [(mem_powersetCard.1 M.2).2] at h
    exact h.trans (add_le_add (mul_le_mul_of_nonneg_left (log_card_le_lem_112 F (L 0) w y) μ.cast_nonneg) le_rfl)
  · rw [Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right hg hC

private theorem log_card_le_lem_41 {P : Type} (G : AuxNs4435 P) {g k : ℕ} (hg : 0 < g) (L : Fin 3 → (aux_sym_7379 → Q) → ℚ)
    (τ : AuxNs4497 g k) (μ : AuxNs2966 g → ℕ) (hμ : ∀ s, μ s ≤ τ s 0) (z : AuxNs2966 g → P) (Φ : AuxNs4045 g → P)
    (c : AuxNs2966 g → aux_sym_7379 → P) (y : aux_sym_340 g → P) {σ ε : ℝ} (hσ : ∀ s, G.val (aux_sym_2072 (L 0) (c s)) ≤ σ)
    (aux_sym_9100 : ∀ s l, G.d (z s) (Φ (auxDef_7949 s l)) ≤ 1 / g)
    (h_step_624 : ∑ s, ∑ l, G.d (G.aux_sym_3431 (z s) (c s l) (1 / g)) (Φ (auxDef_7949 s l)) ≤ ε * g)
    (aux_sym_9899 : ∀ e, G.d (Φ (auxDef_172 e)) (y e) ≤ ε) :
    G.val (aux_sym_2072 (aux_sym_55 L τ) y) ≤
      ((∑ s, (μ s : ℝ)) * σ + (k * (g : ℝ) ^ 2 - ∑ s, (μ s : ℝ)) * (4 * Real.log (Fintype.card Q)) +
        4 * ∑ s, Real.log (k.choose (μ s))) / g + 5 * ε * k * g * Real.log (Fintype.card Q) := by
  have hQ := Real.log_natCast_nonneg (Fintype.card Q)
  have hk : ∀ s, μ s ≤ k := fun s => (hμ s).trans (τ s 0).is_le
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hr : 1 / (g : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one (by positivity)).2 hg1⟩
  have hw : ∀ s, G.val (aux_sym_2072 (L 0) fun l => G.aux_sym_3431 (z s) (c s l) (1 / g)) ≤ 1 / g * σ := fun s => by
    have h := G.aux_decl_448 (L 0) (fun _ => z s) (c s) _ hr fun l => G.d_interpolate_eq (z s) (c s l) _ hr
    rw [G.aux_sym_10984 (L 0) (fun _ => z s) fun _ _ => rfl, mul_zero, zero_add] at h
    exact h.trans (mul_le_mul_of_nonneg_left (hσ s) hr.1)
  have h_step_36281 : ∀ s, G.val (aux_sym_2072 (aux_decl_1013 L k fun c => τ s c) (Φ ∘ auxDef_7949 s)) ≤
      (μ s * σ + (k - μ s) * (4 * Real.log (Fintype.card Q)) + 4 * Real.log (k.choose (μ s))) / g +
        k * Real.log (Fintype.card Q) * ∑ l, G.d (G.aux_sym_3431 (z s) (c s l) (1 / g)) (Φ (auxDef_7949 s l)) := fun s => by
    have h := log_card_le_lem_42 G.toAuxStruct18 L k (fun c => τ s c) (hμ s) (hk s) (z s) (Φ ∘ auxDef_7949 s)
      (fun l => G.aux_sym_3431 (z s) (c s l) (1 / g)) (aux_sym_9100 s)
    have h1 := mul_le_mul_of_nonneg_left (hw s) (μ s).cast_nonneg
    have h2 := mul_le_mul_of_nonneg_right (show (μ s : ℝ) ≤ k by exact_mod_cast hk s)
      (mul_nonneg hQ (sum_nonneg (s := univ) fun l _ => G.aux_sym_1976 (G.aux_sym_3431 (z s) (c s l) (1 / g)) (Φ (auxDef_7949 s l))))
    simp only [Function.comp] at h ⊢
    rw [div_eq_mul_one_div]
    linarith
  have h_step_21986 := (sum_le_lem_450 G.toAuxStruct18 _ Φ).trans (sum_le_sum fun s _ => h_step_36281 s)
  rw [sum_add_distrib, ← sum_div, sum_add_distrib, sum_add_distrib, ← sum_mul, ← sum_mul, ← mul_sum, ← mul_sum,
    sum_sub_distrib, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_pow, mul_comm _ (k : ℝ)] at h_step_21986
  have h_step_13132 : ∑ e, G.d (Φ (auxDef_172 e)) (y e) ≤ 4 * g * ε := by
    refine (sum_le_card_nsmul univ _ ε fun e _ => aux_sym_9899 e).trans_eq ?_
    simp only [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
    push_cast
    ring
  have aux_sym_4717 := log_card_le_lem_112 G.toAuxStruct18 (aux_sym_55 L τ) (Φ ∘ auxDef_172) y
  rw [log_card_eq_lem, Fintype.card_fin] at aux_sym_4717
  have h_step_39428 : 0 ≤ k * Real.log (Fintype.card Q) := by positivity
  have h1 := mul_le_mul_of_nonneg_left h_step_624 h_step_39428
  have h2 := mul_le_mul_of_nonneg_left h_step_13132 h_step_39428
  unfold aux_sym_55 at aux_sym_4717 ⊢
  simp only [Function.comp] at aux_sym_4717 h_step_21986
  linarith

theorem eventually_filter_le_lem_108 {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, ∃ q : ℕ, ∀ (h k : ℕ), 0 < h →
    ∀ (Q : Type) [Fintype Q] [DecidableEq Q] (L : Fin 3 → (aux_sym_7379 → Q) → ℚ) (τ : AuxNs4497 (2 * m * h) k)
      (μ : AuxNs2966 (2 * m * h) → ℕ), (∀ s, μ s ≤ τ s 0) → ∀ (F : AuxStruct18 (aux_sym_6503 m)) (σ : ℝ), distDef F.d →
      (∀ α, F.val (aux_sym_2072 (L 0) (target α)) ≤ σ) →
      F.val (aux_sym_2072 (aux_sym_55 L τ) fun e => auxDef_7965 (aux_decl_670 e)) + h * k * q * Real.log (Fintype.card Q) * auxDef_6804 F.d ≤
        ((∑ s, (μ s : ℝ)) * σ + (k * (2 * m * h : ℕ) ^ 2 - ∑ s, (μ s : ℝ)) * (4 * Real.log (Fintype.card Q)) +
          4 * ∑ s, Real.log (k.choose (μ s))) / (2 * m * h : ℕ) +
        (ε * k * (2 * m * h : ℕ) + h * k * q * (8 * √2)) * Real.log (Fintype.card Q) := by
  filter_upwards [eventually_filter_le_lem_64 (show 0 < ε / 5 by positivity), eventually_gt_atTop 0] with m ⟨κ, hκ, h_step_624⟩ hm
  obtain ⟨γ, hγ, h_step_31329⟩ :=
    dist_le_lem_359 auxDef_4567 2 κ two_pos hκ (aux_sym_161 m) (AuxNs281.aux_eq_lem_14630 hm) AuxNs281.aux_le_lem_8244
  refine ⟨⌈32 * m / γ⌉₊, fun h k hh Q _ _ L τ μ hμ F σ hd hσ => ?_⟩
  have hq : 32 * m ≤ ⌈32 * m / γ⌉₊ * γ := (div_le_iff₀ hγ).1 (Nat.le_ceil _)
  generalize ⌈32 * m / γ⌉₊ = q at hq ⊢
  have hQ := Real.log_natCast_nonneg (Fintype.card Q)
  have hg : 0 < 2 * m * h := by positivity
  by_cases hdiag : auxDef_6804 F.d < 8 * √2 - γ
  ·
    have h_step_3679 := log_card_le_lem_127 F (aux_sym_55 L τ) (AuxNs281.aux_decl_415 m) (fun e => auxDef_7965 (aux_decl_670 e))
      fun _ => AuxNs281.aux_le_lem_2343 hm hd _
    rw [log_card_eq_lem] at h_step_3679
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at h_step_3679
    have h_step_41279 : 0 ≤ σ := (F.aux_sym_189 _).trans (hσ fun _ => ⟨0, by omega⟩)
    have hk : ∑ s, (μ s : ℝ) ≤ k * (2 * m * h : ℕ) ^ 2 := by
      refine (sum_le_card_nsmul univ _ (k : ℝ) fun s _ => ?_).trans_eq ?_
      · exact_mod_cast (hμ s).trans (τ s 0).is_le
      · rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, mul_comm]
    have hC : 0 ≤ ∑ s, Real.log (k.choose (μ s)) := sum_nonneg fun _ _ => Real.log_natCast_nonneg _
    have hk' := sub_nonneg.2 hk
    refine le_add_of_nonneg_of_le (by positivity) ?_
    have h1 := mul_le_mul_of_nonneg_left hdiag.le (show 0 ≤ h * k * q * Real.log (Fintype.card Q) by positivity)
    have h2 := mul_le_mul_of_nonneg_left hq (show 0 ≤ h * k * Real.log (Fintype.card Q) by positivity)
    have h3 : 0 ≤ ε * k * (2 * m * h : ℕ) * Real.log (Fintype.card Q) := by positivity
    push_cast at h_step_3679
    linarith
  · obtain ⟨P, G, ι, rfl⟩ := F.aux_decl_443
    simp only [auxDef_6804, AuxStruct18.aux_eq_lem_2930, not_lt] at hdiag
    obtain ⟨Φ, hlip, h_step_42453⟩ := h_step_31329 G ι (fun p p' hp => by simpa using hd p p' hp) (by linarith)
    obtain ⟨h₁, h₂⟩ := h_step_624 h hh G ι Φ hlip h_step_42453
    have aux_sym_1515 := log_card_le_lem_41 G hg L τ μ hμ (fun s => Φ (auxDef_13147 s)) (fun e => Φ (auxDef_2197 e))
      (fun s l => ι (target (aux_decl_164 s) l)) (fun e => ι (auxDef_7965 (aux_decl_670 e))) (fun s => hσ (aux_decl_164 s))
      (fun s l => (hlip _ _ (AuxNs281.aux_le_lem_3136 s) (AuxNs281.aux_le_lem_9949 _)).trans_eq (AuxNs281.aux_eq_lem_15101 s l)) h₁ h₂
    have h1 := mul_le_mul_of_nonneg_left (AuxNs281.aux_le_lem_1658 hm _ hd)
      (show 0 ≤ h * k * q * Real.log (Fintype.card Q) by positivity)
    refine (add_le_add aux_sym_1515 h1).trans_eq ?_
    ring

end AuxNs1051

end aux_sym_4249
