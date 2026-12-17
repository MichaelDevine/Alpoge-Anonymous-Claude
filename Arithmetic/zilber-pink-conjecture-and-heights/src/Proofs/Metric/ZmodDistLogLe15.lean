module

public import Proofs.Integration.IntegralZmodPrime3
public import Proofs.Metric.ZmodDistNnrealLe6
public import Proofs.Measure.MeasureIntegralZmodLe6
public import Proofs.Metric.ZmodDistExpLe9
public import Proofs.ZMod.ZmodExpLogLe7
public import Proofs.General.AuxLeLemmas167
public import Proofs.Matrix.MatrixDetAlgHomLe3
public import Proofs.Matrix.MatrixDetZmod20
public import Proofs.ZMod.ZmodNnreal15
public import Proofs.Metric.ZmodDistExpNeZero4
public import Proofs.Topology.PrimeFilterDistEqZero2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833
namespace AuxNs5429
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033

theorem aux_le_lem_1827 {t G e M Λ A K R : ℝ} {c' m : ℕ} (ht : 100 ≤ t) (hG : t ≤ G) (he : 0 < e)
    (aux_sym_7719 : e ≤ 1 / t) (hM : t ≤ M) (h_step_37854 : 0 ≤ A) (hA : A ≤ M ^ 2) (hK0 : 0 ≤ K) (hK : K ≤ M ^ 61) (h_step_12408 : 0 ≤ R)
    (hR : R ≤ 7 * M ^ 6) (hm : 10 * c' + 670 ≤ m) (h_step_25591 : (G / e) ^ 20 ≤ Λ) (h_step_5508 : M ^ (2 * m) ≤ Λ) :
    ((K + 2) * ((A * G + R + M ^ c') + (A * G + M ^ c') + t ^ 2 + 100)) ^ 10 ≤ Λ := by
  have hM1 : 1 ≤ M := by linarith
  have h_step_41509 : 0 ≤ G := by linarith
  have hP : ∀ {a b : ℕ}, a ≤ b → M ^ a ≤ M ^ b := fun h => pow_le_pow_right₀ hM1 h
  have h_step_22929 : 0 ≤ M ^ (c' + 6) := by positivity
  have h_step_16717 : 1 ≤ M ^ (c' + 6) := one_le_pow₀ hM1
  have hb1 : M ^ 2 ≤ M ^ (c' + 6) := hP (by omega)
  have hb2 : M ^ 6 ≤ M ^ (c' + 6) := hP (by omega)
  have h_step_52102 : M ^ c' ≤ M ^ (c' + 6) := hP (by omega)
  have aux_sym_4050 : t ^ 2 + 100 ≤ 2 * M ^ 2 := by nlinarith
  have hS : (A * G + R + M ^ c') + (A * G + M ^ c') + t ^ 2 + 100 ≤ 13 * G * M ^ (c' + 6) := by
    have h1 : A * G ≤ G * M ^ (c' + 6) := by
      have := mul_le_mul_of_nonneg_left (hA.trans hb1) h_step_41509
      linarith [mul_comm A G]
    have h2 : R ≤ 7 * G * M ^ (c' + 6) := by nlinarith
    have h3 : M ^ c' ≤ G * M ^ (c' + 6) := by nlinarith
    have h4 : t ^ 2 + 100 ≤ 2 * G * M ^ (c' + 6) := by nlinarith
    nlinarith
  have hK2 : K + 2 ≤ 3 * M ^ 61 := by
    have : 1 ≤ M ^ 61 := one_le_pow₀ hM1
    linarith
  have h_step_25777 : 0 ≤ (A * G + R + M ^ c') + (A * G + M ^ c') + t ^ 2 + 100 := by positivity
  have hX : (K + 2) * ((A * G + R + M ^ c') + (A * G + M ^ c') + t ^ 2 + 100) ≤ 39 * G * M ^ (c' + 67) := by
    calc (K + 2) * ((A * G + R + M ^ c') + (A * G + M ^ c') + t ^ 2 + 100)
        ≤ (3 * M ^ 61) * (13 * G * M ^ (c' + 6)) := mul_le_mul hK2 hS h_step_25777 (by positivity)
      _ = 39 * G * M ^ (c' + 67) := by ring
  have h_step_54353 : 0 ≤ (K + 2) * ((A * G + R + M ^ c') + (A * G + M ^ c') + t ^ 2 + 100) := by positivity
  have hte : t ≤ 1 / e := by
    rw [le_div_iff₀ he]
    have := mul_le_mul_of_nonneg_left aux_sym_7719 (by linarith : (0 : ℝ) ≤ t)
    rw [mul_one_div_cancel (by linarith)] at this
    linarith
  have h_step_41027 : (39 : ℝ) * G ≤ G / e := by
    rw [div_eq_mul_one_div]
    nlinarith
  have hQ : (39 * G * M ^ (c' + 67)) ^ 10 ≤ (G / e) ^ 10 * M ^ m := by
    calc (39 * G * M ^ (c' + 67)) ^ 10 = (39 * G) ^ 10 * M ^ (10 * c' + 670) := by ring
      _ ≤ (G / e) ^ 10 * M ^ m :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) h_step_41027 10) (hP hm) (by positivity) (by positivity)
  have h_step_24673 : 0 ≤ Λ := le_trans (by positivity) h_step_25591
  have h_step_51723 : (G / e) ^ 10 * M ^ m ≤ Λ := by
    have hsq : ((G / e) ^ 10 * M ^ m) ^ 2 ≤ Λ ^ 2 := by
      calc ((G / e) ^ 10 * M ^ m) ^ 2 = (G / e) ^ 20 * M ^ (2 * m) := by ring
        _ ≤ Λ * Λ := mul_le_mul h_step_25591 h_step_5508 (by positivity) h_step_24673
        _ = Λ ^ 2 := by ring
    exact le_of_pow_le_pow_left₀ two_ne_zero h_step_24673 hsq
  calc ((K + 2) * ((A * G + R + M ^ c') + (A * G + M ^ c') + t ^ 2 + 100)) ^ 10
      ≤ (39 * G * M ^ (c' + 67)) ^ 10 := pow_le_pow_left₀ h_step_54353 hX 10
    _ ≤ Λ := hQ.trans h_step_51723

theorem aux_le_lem_1956 {t K Λ : ℝ} (ht : 100 ≤ t) (hK0 : 0 ≤ K) (hK : K ≤ t ^ 61) (hΛ : t ^ 187 ≤ Λ) :
    1 / 10 + (K + 1) * ((t ^ 190)⁻¹ + 4 * (K + 1) ^ 2 * (t ^ 2 + 1) / Λ) ≤ 1 / 2 := by
  have aux_sym_799 : 1 ≤ t := by linarith
  have h_step_19826 : 1 ≤ t ^ 61 := one_le_pow₀ aux_sym_799
  have hK1 : K + 1 ≤ 2 * t ^ 61 := by linarith
  have h_step_42929 : 10000 ≤ t ^ 129 := by
    have : t ^ 2 ≤ t ^ 129 := pow_le_pow_right₀ aux_sym_799 (by norm_num)
    nlinarith
  have h_step_45655 : t ^ 190 = t ^ 61 * t ^ 129 := by ring
  have h_step_28507 : 0 < t ^ 190 := by positivity
  have hA : (K + 1) * (t ^ 190)⁻¹ ≤ 1 / 100 := by
    rw [← div_eq_mul_inv, div_le_iff₀ h_step_28507, h_step_45655]
    nlinarith
  have h_step_24673 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have h_step_36119 : 0 ≤ t ^ 185 := by positivity
  have h_step_45053 : t ^ 187 = t ^ 185 * t ^ 2 := by ring
  have h_step_32201 : (K + 1) ^ 3 ≤ (2 * t ^ 61) ^ 3 := pow_le_pow_left₀ (by linarith) hK1 3
  have hB : (K + 1) * (4 * (K + 1) ^ 2 * (t ^ 2 + 1) / Λ) ≤ 1 / 100 := by
    have heq : (K + 1) * (4 * (K + 1) ^ 2 * (t ^ 2 + 1) / Λ) = 4 * (K + 1) ^ 3 * (t ^ 2 + 1) / Λ := by ring
    rw [heq, div_le_iff₀ h_step_24673]
    have aux_sym_4050 : t ^ 2 + 1 ≤ 2 * t ^ 2 := by nlinarith
    have h_step_21241 : (2 * t ^ 61) ^ 3 = 8 * t ^ 183 := by ring
    have hX : 4 * (K + 1) ^ 3 * (t ^ 2 + 1) ≤ 64 * t ^ 185 := by
      calc 4 * (K + 1) ^ 3 * (t ^ 2 + 1) ≤ 4 * (8 * t ^ 183) * (2 * t ^ 2) := by
            apply mul_le_mul (by nlinarith) aux_sym_4050 (by positivity) (by positivity)
        _ = 64 * t ^ 185 := by ring
    have h_step_36891 : 10000 ≤ t ^ 2 := by nlinarith
    nlinarith
  nlinarith

theorem aux_le_lem_7681 {t C τ e : ℝ} (ht : 100 ≤ t) (aux_sym_9176 : 0 ≤ C) (hC : C ≤ t) (h_step_31128 : 0 ≤ τ) (hτ : τ ≤ (e / t) ^ 4)
    (he : 0 < e) (aux_sym_7719 : e ≤ 1 / t) : 8 * C * (τ / 4) ≤ 1 / 2 := by
  have aux_sym_9449 : 0 < t := by linarith
  set s := e / t with hs
  have hs0 : 0 ≤ s := by positivity
  have aux_sym_1270 : t * s = e := by rw [hs]; field_simp
  have hinv : 1 / t ≤ 1 / 100 := by
    rw [div_le_div_iff₀ aux_sym_9449 (by norm_num)]; linarith
  have hts' : t * s ≤ 1 / 100 := by linarith
  have hs1 : s ≤ 1 := by
    have : s ≤ t * s := by nlinarith
    linarith
  have h_step_49251 : s ^ 3 ≤ 1 := pow_le_one₀ hs0 hs1
  have h_step_48674 : C * τ ≤ t * s ^ 4 := mul_le_mul hC hτ h_step_31128 aux_sym_9449.le
  have : t * s ^ 4 = (t * s) * s ^ 3 := by ring
  have h2 : t * s ^ 4 ≤ 1 / 100 := by
    rw [this]
    calc t * s * s ^ 3 ≤ (1 / 100) * 1 := mul_le_mul hts' h_step_49251 (by positivity) (by norm_num)
      _ = 1 / 100 := by ring
  nlinarith

theorem dist_nnreal_le_of_zmod_lem_5 (w : AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503) {c' k : ℕ} {σ₀ σ₁ : Type} [Fintype σ₀]
    [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) {a : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0}
    (hst : ∀ α, AuxNs5949 sc.n (a α)) {aux_sym_998 lo hi : ℝ} {N : ℕ} [NeZero N] {X : aux_sym_1797 → ZMod N}
    {aux_sym_4014 : σ₀ ⊕ σ₁ → ℕ} [∀ β, NeZero (aux_sym_4014 β)] {U : ∀ β, aux_sym_1797 → ZMod (aux_sym_4014 β)}
    (hT : 100 ≤ sc.T) (h_step_20842 : sc.T ^ (100 * c' + 10000) ≤ g.β)
    (h_step_31285 : (g.β * sc.T) ^ (100 * c' + 10000) ≤ sc.ω.Λ) (h_step_6938 : g.β ≤ aux_sym_998) (h_step_8832 : aux_sym_998 ≤ g.β * sc.T ^ 2)
    (h_step_44299 : hi ≤ g.β * sc.T ^ 2) (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ sc.T)
    (h_step_4343 : (k : ℝ) ≤ sc.T ^ 61) (aux_sym_9068 : 3 ≤ k) {b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0}
    (h_step_48490 : b = aux_sym_998.toNNReal • a) (hb : ∀ α, AuxNs5949 sc.n (b α))
    (h_step_16565 : ∀ α m μ, (b α m μ : ℝ) ≤ g.β * sc.T ^ 2) (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < sc.lo)
    (aux_sym_9839 : ∀ P ∈ sc.ω.S, sc.lo ≤ (P : ℝ)) (h_step_29166 : ∀ P ∈ sc.ω.S, sc.n * Real.log P ≤ sc.T)
    (h_step_37813 : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ)
    (h_step_11357 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧
      2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    {V : Option (σ₀ ⊕ σ₁) → aux_sym_1797 → ℤ} (h_step_39105 : V none = aux_sym_1850 X) (hVU : ∀ β, V (some β) = aux_sym_1850 (U β))
    (h_step_25688 : ∀ α, Loc (V α))
    (aux_sym_1020 : ∀ P ∈ sc.ω.S, ∃ E : Option (σ₀ ⊕ σ₁) → aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n), AuxNs1163 (sc.τ / 4) E V)
    {cN : Fin k → ℤ} (h_step_55393 : Function.Injective cN) (h_step_754 : ∀ v, Real.log (1 + |(cN v : ℝ)|) ≤ sc.T ^ 2)
    (D : aux_sym_10033.AuxStruct29 w.A.M k) {R₀ : ℕ} (h_step_12208 : R₀ = ⌈2 * aux_sym_998 * sc.T ^ 4⌉₊ + 4) (h_step_5815 : ∀ v, D.g v = aux_sym_3825 (cN v))
    (h_step_3064 : ∀ v, D.R v = R₀) (hfin : ∀ v, w.A.AuxNs1526 (D.z v)) (hD : ∀ v, w.d.D (D.z v) ≤ (g.β * sc.T) ^ c')
    (aux_sym_9320 : ∀ v, sc.ω.AuxNs6603 (sc.T ^ 190)⁻¹ fun P => ∀ E : Option (σ₀ ⊕ σ₁) → aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n),
      AuxNs1163 (sc.τ / 4) E V → dist (w.A.auxDef_6224 P (D.z v))
        (w.aux_decl_413 P sc.n b (zmodDef_11 E none (some (.inr j)) (cN v : ZMod ((P : ℕ) ^ sc.n)))) ≤
          g.β * (sc.T ^ 190)⁻¹)
    (u₁ : ℤ) (V₁ : aux_sym_1797 → ℤ) (y : w.A.M.F) (hu₁ : Real.log (1 + |(u₁ : ℝ)|) ≤ sc.T) (h_step_16657 : ∀ v, cN v ≠ u₁)
    (aux_sym_10702 : sc.ω.AuxNs6603 (4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ) (fun P =>
        (Function.Injective fun v => (cN v : ZMod (P : ℕ))) ∧ ∀ v, (cN v : ZMod (P : ℕ)) ≠ u₁))
    (hV₁ : Loc V₁) (h_step_40790 : aux_sym_297 (fun ω => V₁ ω ≠ aux_sym_1850 X ω + u₁ * aux_sym_1850 (U (.inr j)) ω) ≤ sc.τ / 4)
    (hy : w.AuxNs6522 sc a (fun α => α.elim V₁ fun β => aux_sym_1850 (U β)) y) :
    dist ((k : ℝ≥0)⁻¹ • (D.aux_sym_228.aux_sym_347 ((u₁ : ℚ), 1)).aux_sym_2728) (aux_sym_998.toNNReal • y) ≤
      3 * (g.β * (sc.T ^ 190)⁻¹ + aux_sym_998 * sc.e) + 2 * (g.β * sc.T ^ 2) * sc.T ^ 2 / k + 10 := by
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have h_step_23329 : sc.T ≤ sc.T ^ 2 := by nlinarith
  have h_step_10953 : 1 ≤ g.β := le_trans (one_le_pow₀ aux_sym_9572) h_step_20842
  have h_step_47831 : 0 ≤ aux_sym_998 := by linarith
  have h_step_876 : (1 : ℝ) ≤ g.β * sc.T ^ 2 := by nlinarith
  obtain ⟨hy0, hyA, h_step_9341⟩ := zmod_dist_eq_zero_of_nnreal_lem w sc hst hy h_step_47831
  have h_step_24673 : 0 < sc.ω.Λ := sc.ω.fld_258
  have hε0 : 0 ≤ 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ := by positivity
  have aux_sym_3785 : 0 ≤ (sc.T ^ 190)⁻¹ := by positivity
  have hG : sc.T ≤ sc.G := sc.aux_sym_10381
  have h_step_41509 : 0 ≤ sc.G := by linarith
  have h_step_26352 : 0 ≤ aux_sym_998 * sc.G := mul_nonneg h_step_47831 h_step_41509
  have hM : sc.T ≤ g.β * sc.T := by nlinarith
  have h_step_22929 : 0 ≤ (g.β * sc.T) ^ c' := by positivity
  have h_step_31128 : 0 ≤ sc.τ := sc.aux_sym_3445.le
  have h_step_34305 : sc.T ^ 187 ≤ sc.ω.Λ := by
    refine le_trans ?_ h_step_31285
    calc sc.T ^ 187 ≤ sc.T ^ (100 * c' + 10000) := pow_le_pow_right₀ aux_sym_9572 (by omega)
      _ ≤ (g.β * sc.T) ^ (100 * c' + 10000) := pow_le_pow_left₀ (by linarith) hM _
  have hR₀ : (R₀ : ℝ) ≤ 7 * (g.β * sc.T) ^ 6 := by
    have hc : ((⌈2 * aux_sym_998 * sc.T ^ 4⌉₊ : ℕ) : ℝ) < 2 * aux_sym_998 * sc.T ^ 4 + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have aux_sym_10106 : aux_sym_998 * sc.T ^ 4 ≤ (g.β * sc.T) ^ 6 := by
      have h_step_55759 : g.β ≤ g.β ^ 6 := le_self_pow₀ h_step_10953 (by norm_num)
      calc aux_sym_998 * sc.T ^ 4 ≤ (g.β * sc.T ^ 2) * sc.T ^ 4 := mul_le_mul_of_nonneg_right h_step_8832 (by positivity)
        _ = g.β * sc.T ^ 6 := by ring
        _ ≤ g.β ^ 6 * sc.T ^ 6 := mul_le_mul_of_nonneg_right h_step_55759 (by positivity)
        _ = (g.β * sc.T) ^ 6 := by ring
    have h1 : (1 : ℝ) ≤ (g.β * sc.T) ^ 6 := one_le_pow₀ (by linarith)
    rw [h_step_12208]
    push_cast
    linarith
  have h_step_7955 : (((k : ℝ) + 2) * ((aux_sym_998 * sc.G + R₀ + (g.β * sc.T) ^ c') + (aux_sym_998 * sc.G + (g.β * sc.T) ^ c') +
      sc.T ^ 2 + 100)) ^ 10 ≤ sc.ω.Λ := by
    refine aux_le_lem_1827 (t := sc.T) (M := g.β * sc.T) (m := 50 * c' + 5000) hT hG sc.aux_sym_1729 sc.aux_sym_2272 hM h_step_47831
      ?_ (Nat.cast_nonneg _) ?_ (Nat.cast_nonneg _) hR₀ (by omega) sc.fld_1990 ?_
    · calc aux_sym_998 ≤ g.β * sc.T ^ 2 := h_step_8832
        _ ≤ g.β ^ 2 * sc.T ^ 2 := mul_le_mul_of_nonneg_right (le_self_pow₀ h_step_10953 (by norm_num)) (by positivity)
        _ = (g.β * sc.T) ^ 2 := by ring
    · exact h_step_4343.trans (pow_le_pow_left₀ (by linarith) hM _)
    · rw [show 2 * (50 * c' + 5000) = 100 * c' + 10000 by ring]
      exact h_step_31285
  have h_step_44576 : (fun α => Option.elim α V₁ fun β => V (some β)) = fun α => α.elim V₁ fun β => aux_sym_1850 (U β) := by
    funext α
    cases α with
    | none => rfl
    | some β => exact hVU β
  have hx : sc.ω.AuxNs6603 (1 / 10) fun P => ∀ E' : Option (σ₀ ⊕ σ₁) → aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n),
      AuxNs1163 sc.τ E' (fun α => Option.elim α V₁ fun β => V (some β)) →
        dist (w.A.auxDef_6224 P (aux_sym_998.toNNReal • y)) (w.aux_decl_413 P sc.n b E') ≤ aux_sym_998 * sc.e := by
    rw [h_step_44576, h_step_48490]
    exact h_step_9341
  have h_step_29404 : aux_sym_297 (fun ω => V₁ ω ≠ V none ω + u₁ * V (some (.inr j)) ω) ≤ sc.τ / 4 := by
    rw [h_step_39105, hVU]
    exact h_step_40790
  have aux_sym_10464 : (1 : ℝ) ≤ sc.T ^ 2 := le_trans aux_sym_9572 h_step_23329
  have h_step_9407 : 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ ≤
      (sc.T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ := le_add_of_nonneg_left aux_sym_3785
  have h_step_402 : (sc.T ^ 190)⁻¹ ≤ (sc.T ^ 190)⁻¹ + 4 * ((k : ℝ) + 1) ^ 2 * (sc.T ^ 2 + 1) / sc.ω.Λ :=
    le_add_of_nonneg_right hε0
  have h_step_37551 : ∀ v, (D.R v : ℝ) ≤ aux_sym_998 * sc.G + R₀ + (g.β * sc.T) ^ c' := fun v => by
    rw [h_step_3064 v]; linarith only [h_step_26352, h_step_22929]
  have h_step_38058 : ∀ v, w.d.D (D.z v) ≤ aux_sym_998 * sc.G + (g.β * sc.T) ^ c' := fun v => by
    linarith only [hD v, h_step_26352]
  have hτ' : 2 * (sc.τ / 4) + sc.τ / 4 ≤ sc.τ := by linarith only [h_step_31128]
  have h_step_38468 : 0 ≤ sc.τ / 4 := by linarith only [h_step_31128]
  have h_step_10155 : aux_sym_998 * sc.G ≤ aux_sym_998 * sc.G + R₀ + (g.β * sc.T) ^ c' := by
    have : (0 : ℝ) ≤ R₀ := Nat.cast_nonneg _
    linarith only [h_step_22929, this]
  have hAB : aux_sym_998 * sc.G ≤ aux_sym_998 * sc.G + (g.β * sc.T) ^ c' := le_add_of_nonneg_right h_step_22929
  have h_step_34745 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → μ ≤ g.β * sc.T ^ 2 ∧
      2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ :=
    fun m μ hd => ⟨((h_step_11357 m μ hd).1.2).trans h_step_44299, (h_step_11357 m μ hd).2⟩
  have hn2 : ∀ P ∈ sc.ω.S, sc.n * Real.log P ≤ sc.T ^ 2 := fun P hP => (h_step_29166 P hP).trans h_step_23329
  have h_step_41505 := AuxNs26.AuxNs6603.mono _ aux_sym_10702 h_step_9407 fun P _ hP => hP
  have h_step_10034 := fun v => AuxNs26.AuxNs6603.mono _ (aux_sym_9320 v) h_step_402 fun P _ hP => hP
  have h_step_9260 := AuxNs1686.aux_sym_49.mono w hyA h_step_10155 hAB le_rfl
  have h_step_29987 := aux_le_lem_1956 hT (Nat.cast_nonneg _) h_step_4343 h_step_34305
  have h_step_13495 := aux_le_lem_7681 hT (Nat.cast_nonneg _) hcard h_step_31128 sc.fld_2523 sc.aux_sym_1729 sc.aux_sym_2272
  exact dist_nnreal_le_of_zmod_lem_7 w aux_sym_10464 hn2 j (hcard.trans h_step_23329) b hb h_step_876 h_step_16565 hsupp aux_sym_9839 h_step_37813 aux_sym_9068 h_step_34745 V h_step_25688 aux_sym_1020 cN h_step_55393
    u₁ h_step_16657 h_step_754 (hu₁.trans h_step_23329) h_step_41505 D h_step_5815 h_step_37551 hfin h_step_38058 h_step_10034 hV₁ h_step_29404 hτ' hy0 h_step_9260 hx h_step_29987 h_step_38468 h_step_13495 h_step_7955

theorem aux_le_lem_9085 {T β aux_sym_998 e hi : ℝ} {c k : ℕ} (hc : 200 ≤ c) (hT : 100 ≤ T) (hβ : T ^ c ≤ β)
    (h_step_47831 : 0 ≤ aux_sym_998) (h_step_8832 : aux_sym_998 ≤ β * T ^ 2) (he0 : 0 < e) (he : e ≤ (T ^ c)⁻¹) (hhi : hi ≤ β * T ^ 2)
    (hk : T ^ 60 ≤ k) :
    0 ≤ β * T ^ 2 ∧ 0 ≤ aux_sym_998 * e ∧ aux_sym_998 * e ≤ β / T ^ 10 ∧ 0 ≤ β * (T ^ 190)⁻¹ ∧ β * (T ^ 190)⁻¹ ≤ β / T ^ 10 ∧
      ((⌈2 * aux_sym_998 * T ^ 4⌉₊ + 4 : ℕ) : ℝ) ≤ 3 * β * T ^ 6 ∧ 2 * hi / k ≤ β / T ^ 2 ∧ 1 ≤ β / T ^ 10 ∧
      T ^ 200 ≤ β := by
  have aux_sym_4786 : (0 : ℝ) < T := by linarith
  have aux_sym_9572 : (1 : ℝ) ≤ T := by linarith
  have h_step_18002 : T ^ 200 ≤ β := le_trans (pow_le_pow_right₀ aux_sym_9572 hc) hβ
  have h1 : (1 : ℝ) ≤ T ^ 200 := one_le_pow₀ aux_sym_9572
  have h_step_45916 : 0 < β := by linarith
  have h_step_12536 : T ^ 12 ≤ T ^ c := pow_le_pow_right₀ aux_sym_9572 (by omega)
  refine ⟨by positivity, mul_nonneg h_step_47831 he0.le, ?_, by positivity, ?_, ?_, ?_, ?_, h_step_18002⟩
  · calc aux_sym_998 * e ≤ (β * T ^ 2) * (T ^ 12)⁻¹ :=
          mul_le_mul h_step_8832 (he.trans (inv_anti₀ (by positivity) h_step_12536)) he0.le (by positivity)
      _ = β / T ^ 10 := by field_simp
  · rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 (by norm_num))) h_step_45916.le
  · have hc1 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 2 * aux_sym_998 * T ^ 4)
    have h4 : aux_sym_998 * T ^ 4 ≤ β * T ^ 6 := by
      calc aux_sym_998 * T ^ 4 ≤ β * T ^ 2 * T ^ 4 := mul_le_mul_of_nonneg_right h_step_8832 (by positivity)
        _ = β * T ^ 6 := by ring
    have aux_sym_10106 : (100 : ℝ) ≤ T ^ 6 := le_trans hT (le_self_pow₀ aux_sym_9572 (by norm_num))
    have h5 : 5 ≤ β * T ^ 6 := by nlinarith
    push_cast
    linarith
  · have aux_sym_6142 : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hk
    rw [div_le_div_iff₀ aux_sym_6142 (by positivity)]
    have h_step_1224 : (2 : ℝ) ≤ T ^ 56 := le_trans (by linarith) (le_self_pow₀ aux_sym_9572 (by norm_num))
    have h_step_14821 : T ^ 60 = T ^ 4 * T ^ 56 := by ring
    have aux_sym_2708 : 0 ≤ T ^ 4 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h_step_1224 (mul_nonneg h_step_45916.le aux_sym_2708), mul_le_mul_of_nonneg_left hk h_step_45916.le]
  · rw [le_div_iff₀ (by positivity), one_mul]
    exact le_trans (pow_le_pow_right₀ aux_sym_9572 (by omega)) hβ

end AuxNs5429
end aux_sym_9833
