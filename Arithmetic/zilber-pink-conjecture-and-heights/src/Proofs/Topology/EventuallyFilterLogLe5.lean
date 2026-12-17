module

public import Proofs.Topology.FilterFinsetSumEq5
public import Proofs.Topology.EventuallyFilterDistLe6
public import Proofs.Euclidean.EuclideanTendstoNhdsLe2
public import Proofs.Topology.TendstoNhdsFilter29
import Proofs.Euclidean.EuclideanDistFinsetLe2

@[expose] public section

open Finset Filter Topology

namespace aux_sym_4249

namespace AuxNs1051
variable {Q : Type} [Fintype Q] [DecidableEq Q]

private theorem log_card_le_lem_112 {P V A : Type} [Fintype V] [DecidableEq V] [Fintype A] (F : AuxStruct18 P)
    (T : (V → A) → ℚ) (y y' : V → P) :
    F.val (aux_sym_2072 T y') ≤ F.val (aux_sym_2072 T y) + Real.log (Fintype.card A) * ∑ v, F.d (y v) (y' v) := by
  have h := F.log_card_le_lem_20 T y y' (fun _ => univ) fun _ _ _ => mem_univ _
  simpa [← mul_sum] using h

private theorem log_card_le_lem_127 {P V A : Type} [Fintype V] [DecidableEq V] [Fintype A] (F : AuxStruct18 P)
    (T : (V → A) → ℚ) (z : P) (y : V → P) {t : ℝ} (ht : ∀ v, F.d z (y v) ≤ t) :
    F.val (aux_sym_2072 T y) ≤ Real.log (Fintype.card A) * (Fintype.card V * t) := by
  have h := log_card_le_lem_112 F T (fun _ => z) y
  rw [F.aux_sym_10984 T (fun _ => z) fun _ _ => rfl, zero_add] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (Real.log_natCast_nonneg _))
  simpa using sum_le_card_nsmul univ _ t fun v _ => ht v

omit [DecidableEq Q] in
private theorem log_card_eq_lem (ι : Type) [Fintype ι] [DecidableEq ι] :
    Real.log (Fintype.card (ι → Q)) = Fintype.card ι * Real.log (Fintype.card Q) := by
  rw [Fintype.card_fun, Nat.cast_pow, Real.log_pow]

private theorem log_card_le_of_finset_lem_33 {P : Type} (F : AuxStruct18 P) (L : Fin 3 → (aux_sym_7379 → Q) → ℚ) {k : ℕ}
    (τ : Fin 3 → ℕ) (M : Finset (Fin k)) (z : P) (y : aux_sym_7379 → P) {t : ℝ} (ht : ∀ l, F.d z (y l) ≤ t)
    (h0 : (fun x : aux_sym_7379 → Fin k → Q => (∏ i ∈ M, L 0 fun l => x l i) * aux_sym_5108 L k τ M x) ≠ 0) :
    F.val (aux_sym_2072 (fun x : aux_sym_7379 → Fin k → Q => (∏ i ∈ M, L 0 fun l => x l i) * aux_sym_5108 L k τ M x) y) ≤
      #M * F.val (aux_sym_2072 (L 0) y) + (k - #M) * (4 * t * Real.log (Fintype.card Q)) := by
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 h0
  let R : (aux_sym_7379 → ↥Mᶜ → Q) → ℚ := fun u =>
    aux_sym_5108 L k τ M fun l i => if hi : i ∈ M then x₀ l i else u l ⟨i, mem_compl.2 hi⟩
  have hR := log_card_le_lem_127 F R z y ht
  simp only [log_card_eq_lem, Fintype.card_coe, card_compl, Fintype.card_fin, Fintype.card_prod,
    Fintype.card_bool] at hR
  push_cast [Nat.cast_sub (by simpa using M.card_le_univ : #M ≤ k)] at hR
  calc _ ≤ F.val (aux_sym_2072 (aux_sym_6806 (aux_decl_529 fun _ : ↥M => L 0) R) y) :=
        F.aux_sym_81 (AuxNs451.sub' (fun _ x => (fun i : ↥M => x i, fun i : ↥Mᶜ => x i)) fun x => by
          simp only [aux_sym_6806, aux_decl_529, R]
          congr 1
          · exact (prod_coe_sort M fun i => L 0 fun l => x l i).symm
          · exact aux_eq_lem_8920 L τ M fun l i hi => by rw [dite_eq_right hi]) y
    _ ≤ _ := F.aux_sym_351 _ _ y
    _ ≤ _ := by
      rw [F.aux_decl_529 _ (fun i hz => hx₀ (by
        show _ * _ = 0; rw [prod_eq_zero i.prop (by rw [hz]; rfl), zero_mul])) y, sum_const,
        card_univ, Fintype.card_coe, nsmul_eq_mul]
      linarith

theorem log_card_le_lem_42 {P : Type} (F : AuxStruct18 P) (L : Fin 3 → (aux_sym_7379 → Q) → ℚ) (k : ℕ) (τ : Fin 3 → ℕ)
    {μ : ℕ} (hμ : μ ≤ τ 0) (hk : μ ≤ k) (z : P) (y w : aux_sym_7379 → P) {t : ℝ}
    (ht : ∀ l, F.d z (y l) ≤ t) :
    F.val (aux_sym_2072 (aux_decl_1013 L k τ) y) ≤
      μ * (F.val (aux_sym_2072 (L 0) w) + Real.log (Fintype.card Q) * ∑ l, F.d (w l) (y l)) +
      (k - μ) * (4 * t * Real.log (Fintype.card Q)) + 4 * t * Real.log (k.choose μ) := by
  have hQ := Real.log_natCast_nonneg (Fintype.card Q)
  have aux_sym_9449 : 0 ≤ t := (F.aux_sym_1976 _ _).trans (ht (0, true))
  have hc := Real.log_natCast_nonneg (k.choose μ)
  have hsum : F.g y ≤ 4 * t := (F.sum_le_lem_365 y z).trans <| by
    simpa using sum_le_card_nsmul univ _ t fun l _ => ht l
  by_cases h0 : aux_decl_1013 L k τ = 0
  · rw [h0, F.zero]
    have := mul_nonneg (Nat.cast_nonneg μ) (add_nonneg (F.aux_sym_189 (aux_sym_2072 (L 0) w))
      (mul_nonneg hQ (sum_nonneg fun l (_ : l ∈ univ) => F.aux_sym_1976 (w l) (y l))))
    have := mul_nonneg (sub_nonneg.2 (Nat.cast_le.2 hk)) (mul_nonneg aux_sym_9449 hQ)
    nlinarith
  rw [(funext (sum_prod_eq_lem_30 L τ hμ)).trans (sum_fn _ _).symm,
    ← sum_coe_sort (powersetCard μ univ)] at h0 ⊢
  refine (F.aux_lem_504 _ y (s := μ * (F.val (aux_sym_2072 (L 0) w) + Real.log (Fintype.card Q) *
    ∑ l, F.d (w l) (y l)) + (k - μ) * (4 * t * Real.log (Fintype.card Q)))
    (fun M hM => ?_) h0).trans ?_
  · have h1 := log_card_le_of_finset_lem_33 F L τ M.1 z y ht hM
    rw [(mem_powersetCard.1 M.2).2] at h1
    have := mul_le_mul_of_nonneg_left (log_card_le_lem_112 F (L 0) w y) (Nat.cast_nonneg μ)
    linarith
  · simp only [Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin]
    have := mul_le_mul_of_nonneg_right hsum hc
    linarith

private theorem log_card_le_lem_41 {P : Type} (G : AuxNs4435 P) {g k : ℕ} (hg : 0 < g)
    (L : Fin 3 → (aux_sym_7379 → Q) → ℚ) (τ : AuxNs4497 g k) (μ : AuxNs2966 g → ℕ) (hμ : ∀ s, μ s ≤ τ s 0)
    (z : AuxNs2966 g → P) (Φ : AuxNs4045 g → P)
    (c : AuxNs2966 g → aux_sym_7379 → P) (y : aux_sym_340 g → P) {σ ε : ℝ} (hσ : ∀ s, G.val (aux_sym_2072 (L 0) (c s)) ≤ σ)
    (aux_sym_9100 : ∀ s l, G.d (z s) (Φ (auxDef_7949 s l)) ≤ 1 / g)
    (h_step_624 : ∑ s, ∑ l, G.d (G.aux_sym_3431 (z s) (c s l) (1 / g)) (Φ (auxDef_7949 s l)) ≤ ε * g)
    (aux_sym_9899 : ∀ e, G.d (Φ (auxDef_172 e)) (y e) ≤ ε) :
    G.val (aux_sym_2072 (aux_sym_55 L τ) y) ≤
      ((∑ s, (μ s : ℝ)) * σ + (k * (g : ℝ) ^ 2 - ∑ s, (μ s : ℝ)) * (4 * Real.log (Fintype.card Q)) +
        4 * ∑ s, Real.log (k.choose (μ s))) / g + 5 * ε * k * g * Real.log (Fintype.card Q) := by
  have hQ := Real.log_natCast_nonneg (Fintype.card Q)
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  have hr : (1 / g : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hg').2 (by exact_mod_cast hg)⟩
  have h_step_36281 : ∀ s, G.val (aux_sym_2072 (aux_decl_1013 L k fun c => (τ s c : ℕ)) (Φ ∘ auxDef_7949 s)) ≤
      μ s * σ * (1 / g) + k * Real.log (Fintype.card Q) *
        ∑ l, G.d (G.aux_sym_3431 (z s) (c s l) (1 / g)) (Φ (auxDef_7949 s l)) +
      (k - μ s) * (4 * (1 / g) * Real.log (Fintype.card Q)) +
        4 * (1 / g) * Real.log (k.choose (μ s)) := by
    intro s
    have hk : μ s ≤ k := (hμ s).trans (τ s 0).is_le
    have h := log_card_le_lem_42 G.toAuxStruct18 L k (fun c => τ s c) (hμ s) hk (z s) (Φ ∘ auxDef_7949 s)
      (fun l => G.aux_sym_3431 (z s) (c s l) (1 / g)) fun l => aux_sym_9100 s l
    have aux_sym_6589 := G.toAuxStruct18.aux_decl_448 (L 0) (fun _ => z s) (c s) (fun l => G.aux_sym_3431 (z s) (c s l) (1 / g)) hr
      fun l => G.d_interpolate_eq _ _ _ hr
    rw [G.aux_sym_10984 (L 0) (fun _ => z s) fun _ _ => rfl] at aux_sym_6589
    have e1 := mul_le_mul_of_nonneg_left aux_sym_6589 (Nat.cast_nonneg (μ s))
    have e2 := mul_le_mul_of_nonneg_left (hσ s) (by positivity : (0 : ℝ) ≤ μ s * (1 / g))
    have aux_sym_7858 := mul_le_mul_of_nonneg_right (Nat.cast_le.2 hk : (μ s : ℝ) ≤ k)
      (mul_nonneg hQ (sum_nonneg fun l _ => G.aux_sym_1976 _ _ :
        0 ≤ ∑ l, G.d (G.aux_sym_3431 (z s) (c s l) (1 / g)) (Φ (auxDef_7949 s l))))
    simp only [Function.comp_apply] at h
    linarith
  have hΦ := log_card_le_lem_112 G.toAuxStruct18 (aux_sym_55 L τ) (Φ ∘ auxDef_172) y
  rw [log_card_eq_lem, Fintype.card_fin] at hΦ
  have h_step_13132 := sum_le_card_nsmul univ (fun e => G.d ((Φ ∘ auxDef_172) e) (y e)) ε fun e _ => aux_sym_9899 e
  have h_step_53503 : G.val (aux_sym_2072 (aux_sym_55 L τ) (Φ ∘ auxDef_172)) ≤
      ∑ s, G.val (aux_sym_2072 (aux_decl_1013 L k fun c => (τ s c : ℕ)) (Φ ∘ auxDef_7949 s)) := sum_le_lem_450 _ _ _
  have hsum := sum_le_sum fun s (_ : s ∈ univ) => h_step_36281 s
  simp only [sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const, card_univ,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, Fintype.card_bool,
    nsmul_eq_mul] at hsum h_step_13132
  push_cast at hsum h_step_13132
  have hk := mul_le_mul_of_nonneg_left h_step_13132 (mul_nonneg (Nat.cast_nonneg k) hQ)
  have hs := mul_le_mul_of_nonneg_left h_step_624 (mul_nonneg (Nat.cast_nonneg k) hQ)
  rw [div_eq_mul_one_div _ (g : ℝ)]
  linarith

theorem eventually_filter_le_lem_108 {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop, ∃ q : ℕ, ∀ (h k : ℕ), 0 < h →
    ∀ (Q : Type) [Fintype Q] [DecidableEq Q] (L : Fin 3 → (aux_sym_7379 → Q) → ℚ) (τ : AuxNs4497 (2 * m * h) k)
      (μ : AuxNs2966 (2 * m * h) → ℕ), (∀ s, μ s ≤ τ s 0) → ∀ (F : AuxStruct18 (aux_sym_6503 m)) (σ : ℝ), distDef F.d →
      (∀ α, F.val (aux_sym_2072 (L 0) (target α)) ≤ σ) →
      F.val (aux_sym_2072 (aux_sym_55 L τ) fun e => auxDef_7965 (aux_decl_670 e)) +
          h * k * q * Real.log (Fintype.card Q) * auxDef_6804 F.d ≤
        ((∑ s, (μ s : ℝ)) * σ +
          (k * (2 * m * h : ℕ) ^ 2 - ∑ s, (μ s : ℝ)) * (4 * Real.log (Fintype.card Q)) +
          4 * ∑ s, Real.log (k.choose (μ s))) / (2 * m * h : ℕ) +
        (ε * k * (2 * m * h : ℕ) + h * k * q * (8 * √2)) * Real.log (Fintype.card Q) := by
  filter_upwards [eventually_filter_le_lem_64 (ε := ε / 5) (by positivity), eventually_gt_atTop 0] with m hs hm
  obtain ⟨κ, hκ, hs⟩ := hs
  obtain ⟨γ, hγ, hr⟩ := dist_le_lem_359 (auxDef_4567 (m := m)) 2 κ two_pos hκ (aux_sym_161 m)
    (AuxNs281.aux_eq_lem_14630 hm) AuxNs281.aux_le_lem_8244
  refine ⟨⌈32 * m / γ⌉₊, fun h k hh Q _ _ L τ μ hμ F σ hd hσ => ?_⟩
  have hQ := Real.log_natCast_nonneg (Fintype.card Q)
  have hg : 0 < 2 * m * h := by positivity
  have hq : 32 * (m : ℝ) ≤ ⌈32 * m / γ⌉₊ * γ := (div_le_iff₀ hγ).1 (Nat.le_ceil _)
  have h_step_41279 : 0 ≤ σ := (F.aux_sym_189 _).trans (hσ fun _ => ⟨0, by omega⟩)
  have h_step_49709 : ∀ s, (μ s : ℝ) ≤ k := fun s => by exact_mod_cast (hμ s).trans (τ s 0).is_le
  have h_step_36560 : (0 : ℝ) ≤ h * k * ⌈32 * m / γ⌉₊ * Real.log (Fintype.card Q) :=
    mul_nonneg (by positivity) hQ
  by_cases hlt : auxDef_6804 F.d < 8 * √2 - γ
  · have aux_sym_6589 := log_card_le_lem_127 F (aux_sym_55 L τ) (AuxNs281.aux_decl_415 m) (fun e => auxDef_7965 (aux_decl_670 e)) (t := 4)
      fun e => AuxNs281.aux_le_lem_2343 hm hd _
    have h1 := sum_le_card_nsmul univ (fun s => (μ s : ℝ)) k fun s _ => h_step_49709 s
    simp only [Fintype.card_fun, Nat.cast_pow, Real.log_pow, Fintype.card_fin, Fintype.card_prod,
      Fintype.card_bool, card_univ, nsmul_eq_mul] at aux_sym_6589 h1
    refine le_add_of_nonneg_of_le (div_nonneg ?_ (Nat.cast_nonneg _)) ?_
    · have := sum_nonneg fun s (_ : s ∈ univ) => Real.log_natCast_nonneg (k.choose (μ s))
      have := mul_nonneg (sum_nonneg fun s _ => Nat.cast_nonneg (μ s) : 0 ≤ ∑ s, (μ s : ℝ)) h_step_41279
      push_cast at *
      nlinarith
    have := mul_le_mul_of_nonneg_left hlt.le h_step_36560
    have := mul_le_mul_of_nonneg_left hq (mul_nonneg (by positivity) hQ :
      (0 : ℝ) ≤ h * k * Real.log (Fintype.card Q))
    have : 0 ≤ ε * k * (2 * m * h : ℕ) * Real.log (Fintype.card Q) := mul_nonneg (by positivity) hQ
    push_cast at *
    linarith
  · obtain ⟨P', G, i, rfl⟩ := F.aux_decl_443
    obtain ⟨Φ, hlip, h_step_42453⟩ := hr G i (fun p q hpq => by simpa using hd p q hpq)
      (by simp only [not_lt, auxDef_6804, AuxStruct18.aux_eq_lem_2930] at hlt; linarith)
    obtain ⟨hst, aux_sym_9899⟩ := hs h hh G i Φ hlip h_step_42453
    exact (add_le_add (log_card_le_lem_41 G hg L τ μ hμ (fun s => Φ (auxDef_13147 s)) (fun j => Φ (auxDef_2197 j))
      (fun s l => i (target (aux_decl_164 s) l)) (fun e => i (auxDef_7965 (aux_decl_670 e))) (fun s => hσ (aux_decl_164 s))
      (fun s l => (hlip _ _ (AuxNs281.aux_le_lem_3136 s) (AuxNs281.aux_le_lem_9949 _)).trans
        (AuxNs281.aux_eq_lem_15101 s l).le) hst aux_sym_9899)
      (mul_le_mul_of_nonneg_left (AuxNs281.aux_le_lem_1658 hm _ hd) h_step_36560)).trans_eq (by ring)

end AuxNs1051

end aux_sym_4249
