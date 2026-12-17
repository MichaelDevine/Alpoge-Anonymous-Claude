import Proofs.NumberField.NumberFieldPlaceMvpoly24
import Proofs.NumberField.NumberFieldPlaceFinrankMem

noncomputable section
namespace aux_sym_5167.AuxNs108
open aux_sym_4249 NumberField Module aux_sym_4157 Height aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.AuxNs207 aux_sym_5167.V.AuxNs391
open aux_sym_5167.aux_sym_10058.aux_sym_5681
open aux_sym_5167.aux_sym_10678.Core (AuxNs400)
open Fintype (card)

private theorem aux_le_lem_10087 {a : ℕ} {G : ℕ → ℕ} (h : AuxNs6762 a G) (y : ℕ) :
    1000 * (y + 1) ^ 6 ≤ G y := by
  refine le_trans ?_ (h.2 y)
  unfold aux_sym_6031
  have h_step_17156 : 16 ≤ (a + 10) ^ 2 :=
    (by norm_num : 16 = 4 ^ 2).trans_le (Nat.pow_le_pow_left (by omega) 2)
  calc 1000 * (y + 1) ^ 6 ≤ 2 ^ 10 * (y + 2) ^ 6 :=
        Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left (by omega) 6)
    _ ≤ (y + 2) ^ 10 * (y + 2) ^ 6 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 10)
    _ = (y + 2) ^ 16 := by ring
    _ ≤ (a + y + 2) ^ 16 := Nat.pow_le_pow_left (by omega) 16
    _ ≤ (a + y + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) h_step_17156

private theorem aux_le_lem_2323 {a : ℕ} {G : ℕ → ℕ} (h : AuxNs6762 a G) (y : ℕ) : a + y + 2 ≤ G y :=
  le_trans (Nat.le_self_pow (by positivity) _) (h.2 y)

private theorem aux_le_lem_5421 {a : ℕ} {G : ℕ → ℕ} (h : AuxNs6762 a G) {i j : ℕ} (hij : i ≤ j)
    (x : ℕ) :
    G^[i] x ≤ G^[j] x := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    rw [Function.iterate_succ_apply']
    exact ih.trans (le_trans (by omega : G^[j] x ≤ a + G^[j] x + 2) (aux_le_lem_2323 h _))

private theorem le_of_option_lem_3 {F Φ : Type} [Field F] (ν : F → ℝ)
    (hmul : ∀ x z, ν (x * z) = ν x * ν z) (hnn : ∀ x, 0 ≤ ν x) (aux_sym_3753 : ν 1 = 1) (v : Φ → F)
    (inv : Φ → Φ) (hinv : ∀ f, v f * v (inv f) = 1) (y : Φ)
    (hy : ∀ f, ν (v f) ≤ ν (v y)) (o : Option Φ) : ν (o.elim 1 v * v (inv y)) ≤ 1 := by
  have h1 : ν (v y) * ν (v (inv y)) = 1 := by rw [← hmul, hinv, aux_sym_3753]
  have h2 := hy (inv y)
  have h0 := hnn (v (inv y))
  have hy1 : 1 ≤ ν (v y) := by nlinarith [hnn (v y)]
  cases o with
  | none =>
    rw [Option.elim_none, one_mul]
    nlinarith
  | some o =>
    rw [Option.elim_some, hmul]
    calc ν (v o) * ν (v (inv y)) ≤ ν (v y) * ν (v (inv y)) := mul_le_mul_of_nonneg_right (hy o) h0
      _ = 1 := h1

private theorem aux_le_lem_1021 {X Y ρ z J : ℝ} (hX : 0 < X) (hXY : X ≤ Y) (hρ : 1 ≤ X * ρ)
    (hz : 0 ≤ z) (aux_sym_5952 : Y * z ≤ J) : z ≤ ρ * J := by
  have h_step_22640 : 0 ≤ ρ := (pos_of_mul_pos_right (by linarith) hX.le).le
  calc z = 1 * z := (one_mul z).symm
    _ ≤ (X * ρ) * z := mul_le_mul_of_nonneg_right hρ hz
    _ ≤ (Y * ρ) * z := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hXY h_step_22640) hz
    _ = ρ * (Y * z) := by ring
    _ ≤ ρ * J := mul_le_mul_of_nonneg_left aux_sym_5952 h_step_22640

private theorem aux_sym_6339 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ aux_sym_4157.ht x :=
  div_nonneg (zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem log_le_lem_657 {F : Type} [Field F] [NumberField F] (x y : F) :
    aux_sym_4157.ht (x - y) ≤ Real.log 2 + aux_sym_4157.ht x + aux_sym_4157.ht y := by
  have hD : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h := logHeight₁_sub_le x y
  rw [totalWeight_eq_finrank] at h
  unfold aux_sym_4157.ht
  rw [show Real.log 2 + logHeight₁ x / finrank ℚ F + logHeight₁ y / finrank ℚ F =
      (finrank ℚ F * Real.log 2 + logHeight₁ x + logHeight₁ y) / finrank ℚ F by field_simp]
  gcongr

private theorem aux_lem_33018 {γ Φ B : Type} [Fintype γ] [Fintype Φ] [Fintype B] {s : ℕ}
    {𝓜 : AuxNs400 γ s Φ B} {g g₁ : ℕ} (h : AuxNs4843 g 𝓜) (hg : g ≤ g₁) : AuxNs4843 g₁ 𝓜 := by
  have hb : ∀ {σ : Type} {P : MvPolynomial σ ℤ}, aux_sym_388 g P → aux_sym_388 g₁ P := fun hP =>
    ⟨hP.1.trans hg, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩
  have hp : ∀ {σ : Type} {q : Polynomial (MvPolynomial σ ℤ)}, AuxNs4315 g q → AuxNs4315 g₁ q :=
    fun hq =>
    ⟨hq.1.trans hg, fun k => hb (hq.2 k)⟩
  exact ⟨h.1.trans hg, hb h.2.1, hp h.2.2.1, fun f => hp (h.2.2.2.1 f), fun β => hb (h.2.2.2.2 β)⟩

private theorem aux_lem_11972 {γ ι ζ φ : Type} {𝒜 : aux_sym_5167.V.aux_sym_280 γ ι ζ φ} {g g₁ : ℕ}
    (h : AuxNs3237 g 𝒜) (hg : g ≤ g₁) : AuxNs3237 g₁ 𝒜 := by
  have hb : ∀ {σ : Type} {P : MvPolynomial σ ℤ}, aux_sym_388 g P → aux_sym_388 g₁ P := fun hP =>
    ⟨hP.1.trans hg, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩
  have hp : ∀ {σ : Type} {q : Polynomial (MvPolynomial σ ℤ)}, AuxNs4315 g q → AuxNs4315 g₁ q :=
    fun hq =>
    ⟨hq.1.trans hg, fun k => hb (hq.2 k)⟩
  exact ⟨hb h.1, hp h.2.1, fun f i => hp (h.2.2.1 f i), fun f => hp (h.2.2.2 f)⟩

private theorem aux_lem_20374 {Φ η ψ ζ : Type} [Fintype η] [Fintype ψ] [Fintype ζ]
    {𝒞 : AuxNs471 Φ η ψ ζ} {g g₁ : ℕ} (h : 𝒞.AuxNs32 g) (hg : g ≤ g₁) : 𝒞.AuxNs32 g₁ :=
  ⟨h.1.trans hg, fun f j => ⟨(h.2 f j).1.trans hg, fun i μ hμ => ((h.2 f j).2 i μ hμ).trans hg⟩⟩

theorem aux_lem_18038 : aux_sym_5167.AuxNs108.auxDef_4715 := by
  intro aux_sym_7170 sizes a G G' step family cover product γ Φ η ψ ζ _ _ _ _ _ s 𝓜 I 𝒞 n g Q hvalid hsize
    hs hn hns hgen F _ _ J c t ϑ v u f₀ f₁ aux_sym_5952 h_step_15598 hI aux_sym_2202 aux_sym_6589 hu hinf hfin horder
  have h_step_19720 := step.1
  set d := finrank ℚ F with h_step_42880
  obtain ⟨D, h_step_30293, hD⟩ := family γ Φ η ψ ζ s 𝓜 I 𝒞 n g hvalid hn hns
  set b : ℕ := g * (D * g ^ 2 + 1) with h_step_42297
  obtain ⟨h_step_36895, -⟩ := hvalid.2.2
  have h_step_35666 := hsize.1
  set N := G g with hN
  have h_step_26496 : g ≤ N := (by omega : g ≤ a + g + 2).trans (aux_le_lem_2323 h_step_19720 g)
  have haN : a ≤ N := (by omega : a ≤ a + g + 2).trans (aux_le_lem_2323 h_step_19720 g)
  have h_step_32709 : N + 1 ≤ (N + 1) ^ 6 := Nat.le_self_pow (by norm_num) _
  have h_step_20824 : b ≤ 2 * (N + 1) ^ 6 := by
    have hg1 : g ≤ N + 1 := by omega
    have hD1 : D ≤ N + 1 := by omega
    have h1 : b ≤ (N + 1) * ((N + 1) * (N + 1) ^ 2 + 1) := by
      rw [h_step_42297]
      exact Nat.mul_le_mul hg1
        (Nat.add_le_add_right (Nat.mul_le_mul hD1 (Nat.pow_le_pow_left hg1 2)) 1)
    have h4 : (N + 1) ^ 4 ≤ (N + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : (N + 1) * ((N + 1) * (N + 1) ^ 2 + 1) = (N + 1) ^ 4 + (N + 1) := by ring
    omega
  have hg₁ : g + b + D ≤ G N := by
    have := aux_le_lem_10087 h_step_19720 N
    omega
  set M := G (G N) with hM
  have h_step_27925 : G N ≤ M := (by omega : G N ≤ a + G N + 2).trans (aux_le_lem_2323 h_step_19720 _)
  set E := G (g + b) with hE
  have h_step_45233 : E ≤ M := h_step_19720.1 (by omega)
  have h_step_5022 : g < E := (by omega : g < a + (g + b) + 2).trans_le (aux_le_lem_2323 h_step_19720 _)
  set g' := G M with hg'
  have h_step_29728 : M + a + 2 ≤ g' := (by omega : M + a + 2 ≤ a + M + 2).trans (aux_le_lem_2323 h_step_19720 _)
  have h_step_1289 := aux_le_lem_10087 h_step_19720 M
  have h_step_24407 : M * M ≤ (M + 1) ^ 6 := by
    calc M * M ≤ (M + 1) ^ 2 := by nlinarith
      _ ≤ (M + 1) ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
  have h_step_43190 : card ψ * card Φ ≤ M * M := Nat.mul_le_mul (by omega) (by omega)
  have aux_sym_2965 : E + E + card γ + card η + card (ζ ⊕ Option Φ) + card (ψ × Φ) ≤ g' := by
    rw [Fintype.card_sum, Fintype.card_option, Fintype.card_prod]
    have : M + 1 ≤ (M + 1) ^ 6 := Nat.le_self_pow (by norm_num) _
    omega
  have h_step_2583 : G g' ≤ G' g := by
    have h_step_34948 := aux_le_lem_5421 h_step_19720 (by norm_num : 5 ≤ 9) g
    exact h_step_34948.trans (step.2 g)
  have h_step_30280 : E ≤ G' g := by
    have h_step_41027 : G^[3] g ≤ G^[9] g := aux_le_lem_5421 h_step_19720 (by norm_num) g
    exact h_step_45233.trans (h_step_41027.trans (step.2 g))
  obtain ⟨𝒜, hcov, h_step_31211, h_step_10315, h_step_31441⟩ := cover γ Φ η ψ ζ s 𝓜 𝒞 b D (g + b + D)
    (aux_lem_33018 hvalid.2.2 (by omega)) (aux_lem_20374 hsize (by omega)) (by omega)
  have hcov' : AuxNs3237 g' 𝒜 := aux_lem_11972 hcov ((h_step_19720.1 hg₁).trans (by omega))
  have h_step_9383 : ∀ (p : ℕ) [Fact p.Prime], E < p → ∀ c', AuxNs1139 I c' → wittMvpolyAlgHomDef_3 𝒜 p n E E c' :=
    fun p _ hp c' hc' => h_step_10315 p n E c' (hD b p hp c' hc' (hgen p (h_step_5022.trans hp) c' hc'))
  set C : ℝ := 2 * g + 1 with h_step_18410
  have hC : C ≤ (g' : ℝ) := by
    have : 2 * g + 1 ≤ g' := by omega
    rw [h_step_18410]; exact_mod_cast this
  have h_step_8187 : (0 : ℝ) < (Q : ℝ) + 1 := by positivity
  obtain ⟨ρ, hρ, h_step_48339⟩ :=
    product γ (Fin s) η (ζ ⊕ Option Φ) (ψ × Φ) 𝒜 I n E E g' Q 1 C ((Q : ℝ) + 1)⁻¹
    trivial hn (by rw [Fintype.card_fin]; omega) (h_step_31211 I hvalid.1) h_step_9383 aux_sym_2965 hcov'
    (by rw [mul_one]; exact_mod_cast (by omega : 1 ≤ g')) hC
    (le_of_eq (mul_inv_cancel₀ h_step_8187.ne').symm)
  obtain ⟨-, hinv, aux_sym_5102, -, -⟩ := hvalid.1 F c t ϑ v hI aux_sym_2202.1 aux_sym_2202.2.1 aux_sym_2202.2.2
  obtain ⟨a₁, a₂, _b₁, _e₁, hcomp⟩ := hvalid.2.1
  have aux_sym_4395 : v a₁ - v a₂ = ϑ := (hcomp F c t ϑ v hI aux_sym_2202.1 aux_sym_2202.2.1 aux_sym_2202.2.2).1
  have aux_sym_10642 : ∀ f, v f ≠ 0 := fun f h0 => by
    have h1 := hinv f
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have h_step_9876 : ∀ f, 𝒞.aux_sym_5421 v u f ≠ 0 := fun f => mul_ne_zero (aux_sym_10642 _) (Units.ne_zero _)
  obtain ⟨hD0, h_step_30850, hz, hβ⟩ := h_step_31441 F c t ϑ v u aux_sym_2202
  set x : Fin s ⊕ η → F := Sum.elim t fun j => (u j : F) with hx
  have hmax : ∀ ν : F → ℝ, ∃ y : Φ, ∀ f, ν (v f) ≤ ν (v y) := fun ν => by
    obtain ⟨y, -, hy⟩ :=
      Finset.exists_max_image Finset.univ (fun f => ν (v f)) ⟨a₁, Finset.mem_univ _⟩
    exact ⟨y, fun f => hy f (Finset.mem_univ _)⟩
  choose y₀ hy₀ using fun w : InfinitePlace F => hmax w
  choose y₁ hy₁ using fun w : FinitePlace F => hmax w
  let a' : InfinitePlace F → ψ × Φ := fun w => (f₀ w, y₀ w)
  let b' : FinitePlace F → ψ × Φ := fun w => (f₁ w, y₁ w)
  obtain ⟨-, h_step_19785⟩ := aux_sym_7170 F
  have aux_sym_9303 : 1 ≤ numberFieldFinrankLogDef_10 (G' g) F := (h_step_19785 (G' g)).1
  have h_step_50627 : numberFieldFinrankLogDef_10 (G g') F ≤ numberFieldFinrankLogDef_10 (G' g) F := (h_step_19785 (G g')).2.2 _ h_step_2583
  have h_step_21208 : (1 : ℝ) ≤ (Q : ℝ) + 2 := by linarith [(Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)]
  have h_step_40752 : (1 : ℝ) ≤ ((Q : ℝ) + 2) ^ G' g := one_le_pow₀ h_step_21208
  have hJ1 : 1 ≤ J := by
    have := one_le_mul_of_one_le_of_one_le h_step_40752 aux_sym_9303
    linarith
  have h_step_35628 : 0 ≤ J := by linarith
  have h_step_54353 : (0 : ℝ) < ((Q : ℝ) + 2) ^ G g' := by positivity
  have hXY : ((Q : ℝ) + 2) ^ G g' ≤ ((Q : ℝ) + 2) ^ G' g := pow_le_pow_right₀ h_step_21208 h_step_2583
  have aux_sym_6653 : (0 : ℝ) < d := by rw [h_step_42880]; exact_mod_cast Module.finrank_pos
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have h_step_31856 : (g : ℝ) * J ≤ C * J := mul_le_mul_of_nonneg_right (by rw [h_step_18410]; linarith) h_step_35628
  have h_step_16908 : 1 * (d : ℝ) * J ≤
      numberFieldPlaceLogDef_2 (fun f => mvpolyPolyEvalDef_14 c x ϑ (𝒜.β f) / aux_sym_636 c x 𝒜.D) a' b' := by
    have h_step_55675 : (fun f => mvpolyPolyEvalDef_14 c x ϑ (𝒜.β f) / aux_sym_636 c x 𝒜.D) =
        fun f : ψ × Φ => 𝒞.aux_sym_5421 v u f.1 ^ b * v f.2 ^ D := funext fun f => by rw [hβ f]; rfl
    rw [h_step_55675, aux_sym_286.eq_of_number_field_place_lem_15 (fun f : ψ × Φ => 𝒞.aux_sym_5421 v u f.1) (fun f => v f.2)
      (fun f => h_step_9876 _) (fun f => aux_sym_10642 _) b D a' b']
    have hS : numberFieldPlaceLogDef_2 (fun f : ψ × Φ => 𝒞.aux_sym_5421 v u f.1) a' b' = numberFieldPlaceLogDef_2 (𝒞.aux_sym_5421 v u) f₀ f₁ := rfl
    have hT : -(∑ f, logHeight₁ (v f)) ≤ numberFieldPlaceLogDef_2 (fun f : ψ × Φ => v f.2) a' b' := by
      have := aux_sym_286.place_log_le_of_number_field_lem_6 sizes v aux_sym_10642 y₀ y₁
      change -(∑ f, logHeight₁ (v f)) ≤
        -(∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (v (y₀ w))) +
          ∑ᶠ w : FinitePlace F, Real.log (w (v (y₁ w))))
      linarith
    have hH : ∑ f, logHeight₁ (v f) ≤ g * (d * (g * J)) := by
      have hf : ∀ f, logHeight₁ (v f) ≤ d * (g * J) := fun f => by
        have h1 := aux_sym_6589 f
        rw [aux_sym_4157.ht, ← h_step_42880, div_le_iff₀ aux_sym_6653] at h1
        linarith
      calc ∑ f, logHeight₁ (v f) ≤ ∑ _f : Φ, (d : ℝ) * (g * J) := Finset.sum_le_sum fun f _ => hf f
        _ = card Φ * (d * (g * J)) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ g * (d * (g * J)) := by
          have : (card Φ : ℝ) ≤ g := by exact_mod_cast (by omega : card Φ ≤ g)
          exact mul_le_mul_of_nonneg_right this (by positivity)
    rw [hS]
    have h_step_25814 : (b : ℝ) = g * (D * g ^ 2 + 1) := by rw [h_step_42297]; push_cast; ring
    have hK : (0 : ℝ) ≤ D * g ^ 2 := by positivity
    have h1 : (D * g ^ 2 + 1) * (d * J) ≤ (b : ℝ) * numberFieldPlaceLogDef_2 (𝒞.aux_sym_5421 v u) f₀ f₁ := by
      rw [h_step_25814]
      calc ((D : ℝ) * g ^ 2 + 1) * (d * J)
          ≤ (D * g ^ 2 + 1) * (g * numberFieldPlaceLogDef_2 (𝒞.aux_sym_5421 v u) f₀ f₁) :=
            mul_le_mul_of_nonneg_left horder (by linarith)
        _ = g * (D * g ^ 2 + 1) * numberFieldPlaceLogDef_2 (𝒞.aux_sym_5421 v u) f₀ f₁ := by ring
    have h2 : -((D : ℝ) * (g * (d * (g * J)))) ≤ D * numberFieldPlaceLogDef_2 (fun f : ψ × Φ => v f.2) a' b' := by
      have := mul_le_mul_of_nonneg_left (hT.trans' (neg_le_neg hH)) (Nat.cast_nonneg D)
      linarith
    have h3 : (D : ℝ) * (g * (d * (g * J))) = D * g ^ 2 * (d * J) := by ring
    have h4 : ((D : ℝ) * g ^ 2 + 1) * (d * J) = D * g ^ 2 * (d * J) + d * J := by ring
    have h5 : 1 * (d : ℝ) * J = d * J := by ring
    linarith
  have hdisc : numberFieldFinrankLogDef_10 (G g') F ≤ ρ * J :=
    aux_le_lem_1021 h_step_54353 hXY hρ (by linarith [(h_step_19785 (G g')).1])
      ((mul_le_mul_of_nonneg_left h_step_50627 (by positivity)).trans aux_sym_5952)
  have h_step_30987 : ∀ j, aux_sym_4157.ht (c j) ≤ ρ * J :=
    fun j => aux_le_lem_1021 h_step_54353 hXY hρ (aux_sym_6339 _) (h_step_15598 j)
  have hxC : ∀ l, aux_sym_4157.ht (x l) ≤ C * J := by
    rintro (i | j)
    · change aux_sym_4157.ht (t i) ≤ C * J
      rw [← aux_sym_5102 i]
      exact (aux_sym_6589 _).trans h_step_31856
    · exact (hu j).trans h_step_31856
  have h_step_30170 : aux_sym_4157.ht ϑ ≤ C * J := by
    rw [← aux_sym_4395]
    have h1 := log_le_lem_657 (v a₁) (v a₂)
    have h2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have h3 := aux_sym_6589 a₁
    have h4 := aux_sym_6589 a₂
    rw [h_step_18410]
    linarith
  have h_step_45916 : ∀ f, mvpolyPolyEvalDef_14 c x ϑ (𝒜.β f) ≠ 0 := by
    intro f h0
    have h1 := hβ f
    rw [h0, zero_div] at h1
    exact mul_ne_zero (pow_ne_zero _ (h_step_9876 f.1)) (pow_ne_zero _ (aux_sym_10642 f.2)) h1.symm
  have h_step_30417 : ∀ (w : FinitePlace F) i, w (mvpolyPolyEvalDef_14 c x ϑ (𝒜.z (b' w) i) / aux_sym_636 c x 𝒜.D) ≤ 1 := by
    intro w i
    rw [hz (b' w) i]
    rcases i with i | o
    · exact hfin w i
    · exact le_of_option_lem_3 (fun z => w z) (map_mul w) (apply_nonneg w) (map_one w) v 𝓜.inv
        hinv (y₁ w) (hy₁ w) o
  have h_step_50490 :
      ∀ (w : InfinitePlace F) i, w (mvpolyPolyEvalDef_14 c x ϑ (𝒜.z (a' w) i) / aux_sym_636 c x 𝒜.D) ≤ 1 := by
    intro w i
    rw [hz (a' w) i]
    rcases i with i | o
    · exact hinf w i
    · exact le_of_option_lem_3 (fun z => w z) (map_mul w) (apply_nonneg w) (map_one w) v 𝓜.inv
        hinv (y₀ w) (hy₀ w) o
  obtain ⟨H, h_step_8519, aux_sym_8921, h_step_36023, aux_sym_398⟩ :=
    h_step_48339 F J c x ϑ a' b' hdisc hI h_step_30987 hxC h_step_30170 hD0 h_step_30850 h_step_45916 h_step_30417 h_step_50490 h_step_16908
  exact ⟨H, h_step_8519, aux_sym_8921.trans h_step_30280, fun α => (h_step_36023 α).trans_eq (inv_mul_eq_div _ _), aux_sym_398⟩

end aux_sym_5167.AuxNs108
