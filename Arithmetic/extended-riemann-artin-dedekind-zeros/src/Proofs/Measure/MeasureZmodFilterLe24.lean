module
public import Proofs.Measure.MeasureZmodFilter25
public import Proofs.Measure.MeasureZmodNnreal27
public import Proofs.Measure.MeasureZmodDist40
public import Proofs.Metric.DistNnrealFinset18
public import Proofs.Measure.MeasureDistLogLe13
public import Proofs.Measure.MeasureZmodDistLe32
public import Proofs.ZMod.ZmodNnrealFinsetEqZero
public import Proofs.Measure.MeasureLinIndepZmodEq2
public import Proofs.Measure.MeasureFilterDist32

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.aux_sym_1917
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.aux_sym_1256.aux_sym_1069 aux_sym_10020 AuxNs355 aux_sym_10207.AuxNs829 aux_sym_10207.Filter aux_sym_10207.aux_sym_142

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Q q : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (q α)]

private theorem aux_sym_6560 (sc : AuxStruct286) (hT : aux_sym_7357.auxDef_12108 sc) : sc.G ^ 20 * sc.T ^ 400 ≤ sc.ω.Λ := by
  have aux_sym_4786 : 0 < sc.T := by linarith [sc.aux_sym_5686]
  have h_step_41509 : 0 < sc.G := lt_of_lt_of_le aux_sym_4786 sc.aux_sym_10381
  have he : sc.e ≤ (sc.T ^ 20)⁻¹ := by
    have := hT.2.2
    rwa [Real.rpow_neg aux_sym_4786.le, show ((20 : ℝ)) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at this
  have h1 : sc.G * sc.T ^ 20 ≤ sc.G / sc.e := by
    rw [le_div_iff₀ sc.aux_sym_1729]
    have : sc.e * sc.T ^ 20 ≤ 1 := by
      rw [← le_div_iff₀ (by positivity), one_div]; exact he
    nlinarith
  have h2 := pow_le_pow_left₀ (by positivity) h1 20
  calc sc.G ^ 20 * sc.T ^ 400 = (sc.G * sc.T ^ 20) ^ 20 := by ring
    _ ≤ (sc.G / sc.e) ^ 20 := h2
    _ ≤ sc.ω.Λ := sc.fld_1990


private theorem aux_le_lem_8075 {S B B' T Λ : ℝ} (hS : 1 ≤ S) (hT : 100 ≤ T) (h_step_45557 : B + B' ≤ 10 ^ 6 * S ^ 2) (hΛ : 10 ^ 8 * S ^ 3 * T ^ 8 ≤ Λ) :
    (B + B' + 2000 * S * (2 * S / (1 / T ^ 2))) / (1 / (8 * S * T ^ 4) * Λ) ≤ 1 / T ^ 2 := by
  have aux_sym_4786 : 0 < T := by linarith
  have hS0 : 0 < S := by linarith
  have h_step_24673 : 0 < Λ := lt_of_lt_of_le (by positivity) hΛ
  have e1 : 2000 * S * (2 * S / (1 / T ^ 2)) = 4000 * S ^ 2 * T ^ 2 := by field_simp; ring
  have e2 : 1 / (8 * S * T ^ 4) * Λ = Λ / (8 * S * T ^ 4) := by ring
  rw [e1, e2, div_div_eq_mul_div, div_le_div_iff₀ h_step_24673 (by positivity)]
  have aux_sym_10464 : (10 : ℝ) ^ 4 ≤ T ^ 2 := by nlinarith
  have aux_sym_2979 : 0 < T ^ 6 := by positivity
  have aux_sym_5336 : (B + B' + 4000 * S ^ 2 * T ^ 2) * (8 * S * T ^ 4) * T ^ 2 ≤
      (10 ^ 6 * S ^ 2 + 4000 * S ^ 2 * T ^ 2) * (8 * S * T ^ 6) := by
    have : (B + B' + 4000 * S ^ 2 * T ^ 2) ≤ 10 ^ 6 * S ^ 2 + 4000 * S ^ 2 * T ^ 2 := by linarith
    have h_step_21241 : 0 ≤ 8 * S * T ^ 6 := by positivity
    calc (B + B' + 4000 * S ^ 2 * T ^ 2) * (8 * S * T ^ 4) * T ^ 2
        = (B + B' + 4000 * S ^ 2 * T ^ 2) * (8 * S * T ^ 6) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right this h_step_21241
  have aux_sym_5555 : (10 ^ 6 * S ^ 2 + 4000 * S ^ 2 * T ^ 2) * (8 * S * T ^ 6) ≤ 10 ^ 8 * S ^ 3 * T ^ 8 := by
    have aux_sym_6639 : 0 ≤ S ^ 3 * T ^ 6 := by positivity
    have : (10 ^ 6 * S ^ 2 + 4000 * S ^ 2 * T ^ 2) * (8 * S * T ^ 6) =
        S ^ 3 * T ^ 6 * (8 * 10 ^ 6 + 32000 * T ^ 2) := by ring
    rw [this, show (10 : ℝ) ^ 8 * S ^ 3 * T ^ 8 = S ^ 3 * T ^ 6 * (10 ^ 8 * T ^ 2) by ring]
    exact mul_le_mul_of_nonneg_left (by nlinarith) aux_sym_6639
  nlinarith

private theorem aux_le_lem_7474 {T : ℝ} (hT : 1 ≤ T) : T ^ (1 / 1000 : ℝ) ≤ T := by
  calc T ^ (1 / 1000 : ℝ) ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
    _ = T := Real.rpow_one T


private theorem aux_le_lem_4616 {G T S : ℝ} (hT : 100 ≤ T) (h_step_41943 : T ≤ G) (h0 : 0 ≤ S) (hS : S ≤ 10 * G * T ^ 8) :
    S ^ 10 ≤ G ^ 20 * T ^ 400 ∧ 10 ^ 8 * S ^ 3 * T ^ 8 ≤ G ^ 20 * T ^ 400 := by
  have aux_sym_9572 : (1 : ℝ) ≤ T := by linarith
  have aux_sym_4939 : (1 : ℝ) ≤ G := by linarith
  have hc : (0 : ℝ) ≤ 10 * G * T ^ 8 := by positivity
  have hG : ∀ k : ℕ, k ≤ 20 → G ^ k ≤ G ^ 20 := fun k hk => pow_le_pow_right₀ aux_sym_4939 hk
  have h_step_18917 : ∀ a b : ℕ, a ≤ b → T ^ a ≤ T ^ b := fun a b h => pow_le_pow_right₀ aux_sym_9572 h
  have h_step_40367 : ∀ k : ℕ, (100 : ℝ) ^ k ≤ T ^ k := fun k => pow_le_pow_left₀ (by norm_num) hT k
  constructor
  · calc S ^ 10 ≤ (10 * G * T ^ 8) ^ 10 := pow_le_pow_left₀ h0 hS 10
      _ = G ^ 10 * (10 ^ 10 * T ^ 80) := by ring
      _ ≤ G ^ 20 * (T ^ 320 * T ^ 80) := by
          refine mul_le_mul (hG 10 (by norm_num)) ?_ (by positivity) (by positivity)
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          calc (10 : ℝ) ^ 10 ≤ 100 ^ 320 :=
                (show (10 : ℝ) ^ 10 = 100 ^ 5 by norm_num) ▸ pow_le_pow_right₀ (by norm_num) (by norm_num)
            _ ≤ T ^ 320 := h_step_40367 320
      _ = G ^ 20 * T ^ 400 := by ring
  · calc 10 ^ 8 * S ^ 3 * T ^ 8 ≤ 10 ^ 8 * (10 * G * T ^ 8) ^ 3 * T ^ 8 := by
          gcongr
      _ = G ^ 3 * (10 ^ 11 * T ^ 32) := by ring
      _ ≤ G ^ 20 * (T ^ 368 * T ^ 32) := by
          refine mul_le_mul (hG 3 (by norm_num)) ?_ (by positivity) (by positivity)
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          calc (10 : ℝ) ^ 11 ≤ 100 ^ 368 :=
                le_trans (by norm_num : (10 : ℝ) ^ 11 ≤ 100 ^ 6) (pow_le_pow_right₀ (by norm_num) (by norm_num))
            _ ≤ T ^ 368 := h_step_40367 368
      _ = G ^ 20 * T ^ 400 := by ring

private theorem aux_eq_lem_13544 {S T : ℝ} (hS : 0 < S) (hT : 0 < T) : √(8 * S * (1 / (8 * S * T ^ 4))) = 1 / T ^ 2 := by
  have : 8 * S * (1 / (8 * S * T ^ 4)) = (1 / T ^ 2) ^ 2 := by field_simp
  rw [this, Real.sqrt_sq (by positivity)]

private theorem aux_eq_lem_11496 {K : Type} [Field K] (W : AuxStruct53 K) (g : auxDef_4947) (a b : W.M.F) :
    g • a ⊞₂ g • b = g • (a ⊞₂ b) := by
  simp only [AuxStruct53.aux_eq_lem_22, AuxStruct53.aux_eq_lem_10995]

private theorem aux_le_lem_4286 {T G Λ : ℝ} (aux_sym_9572 : 100 ≤ T) (h_step_41943 : T ≤ G) (hΛ : G ^ 20 * T ^ 400 ≤ Λ) :
    (T ^ 8 + G + 2000 * (T ^ 8 + G + 1) * (2 * (T ^ 8 + G + 1) / (1 / T ^ 2))) /
        (1 / (8 * (T ^ 8 + G + 1) * T ^ 4) * Λ) +
      (G + 10 ^ 5 * (T ^ 8 + G) ^ 2 + 2000 * (G + 2 * (T ^ 8 + G) + 1) *
          (2 * (G + 2 * (T ^ 8 + G) + 1) / (1 / T ^ 2))) /
        (1 / (8 * (G + 2 * (T ^ 8 + G) + 1) * T ^ 4) * Λ) +
      (G + 10 ^ 5 * (T ^ 8 + G) ^ 2 + 2000 * (G + 2 * (T ^ 8 + G) + 1) *
          (2 * (G + 2 * (T ^ 8 + G) + 1) / (1 / T ^ 2))) /
        (1 / (8 * (G + 2 * (T ^ 8 + G) + 1) * T ^ 4) * Λ) ≤ 2 / T := by
  have aux_sym_4786 : 0 < T := by linarith
  have h_step_41509 : 0 < G := by linarith
  have aux_sym_4939 : (1 : ℝ) ≤ G := by linarith
  have h_step_5047 : (1 : ℝ) ≤ T ^ 8 := one_le_pow₀ (by linarith)
  have h_step_32301 : T ^ 8 ≤ G * T ^ 8 := le_mul_of_one_le_left (by positivity) aux_sym_4939
  have h_step_31387 : G ≤ G * T ^ 8 := le_mul_of_one_le_right h_step_41509.le h_step_5047
  set S₁ := T ^ 8 + G + 1 with hS₁
  set S₂ := T ^ 8 + G with hS₂
  set S₃ := G + 2 * S₂ + 1 with h_step_40384
  have h_step_11940 : 1 ≤ S₁ := by rw [hS₁]; linarith
  have h_step_42666 : 1 ≤ S₂ := by rw [hS₂]; linarith
  have h_step_38601 : S₂ ≤ S₃ := by rw [h_step_40384]; linarith
  have h_step_47389 := aux_le_lem_4616 aux_sym_9572 h_step_41943 (by linarith) (show S₁ ≤ 10 * G * T ^ 8 by rw [hS₁]; linarith)
  have h_step_14956 := aux_le_lem_4616 aux_sym_9572 h_step_41943 (by linarith) (show S₃ ≤ 10 * G * T ^ 8 by rw [h_step_40384, hS₂]; linarith)
  have hB₁ : T ^ 8 + G ≤ 10 ^ 6 * S₁ ^ 2 := by
    have aux_sym_5270 : T ^ 8 + G ≤ S₁ := by rw [hS₁]; linarith
    have aux_sym_5336 : S₁ ≤ S₁ ^ 2 := by rw [sq]; exact le_mul_of_one_le_left (by linarith) h_step_11940
    have aux_sym_5555 : 0 ≤ S₁ ^ 2 := sq_nonneg _
    linarith
  have h_step_1611 : G + 10 ^ 5 * S₂ ^ 2 ≤ 10 ^ 6 * S₃ ^ 2 := by
    have aux_sym_5336 : S₂ ^ 2 ≤ S₃ ^ 2 := pow_le_pow_left₀ (by linarith) h_step_38601 2
    have aux_sym_5555 : G ≤ S₂ := by rw [hS₂]; linarith
    have aux_sym_3657 : S₂ ≤ S₂ ^ 2 := by rw [sq]; exact le_mul_of_one_le_left (by linarith) h_step_42666
    linarith
  have s1 := aux_le_lem_8075 (S := S₁) (B := T ^ 8) (B' := G) (Λ := Λ) h_step_11940 aux_sym_9572 hB₁ (h_step_47389.2.trans hΛ)
  have s2 := aux_le_lem_8075 (S := S₃) (B := G) (B' := 10 ^ 5 * S₂ ^ 2) (Λ := Λ) (by linarith) aux_sym_9572 h_step_1611 (h_step_14956.2.trans hΛ)
  have aux_sym_7858 : 3 / T ^ 2 ≤ 2 / T := by
    rw [div_le_div_iff₀ (by positivity) aux_sym_4786]
    have := mul_le_mul_of_nonneg_left (show (3 : ℝ) ≤ 2 * T by linarith) aux_sym_4786.le
    nlinarith
  have aux_sym_755 : 1 / T ^ 2 + 1 / T ^ 2 + 1 / T ^ 2 = 3 / T ^ 2 := by ring
  linarith

private theorem dist_le_lem_101 {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] {L a u v z : X} {c₁ c₂ : ℝ}
    (h₁ : dist L (a ⊞₂ u) ≤ c₁) (h₂ : dist u (v ⊞₂ z) ≤ c₂) : dist L (a ⊞₂ (v ⊞₂ z)) ≤ c₁ + c₂ := by
  have k := aux_sym_10020.dist_lem_19 a u a (v ⊞₂ z)
  rw [dist_self, zero_add] at k
  linarith [dist_triangle L (a ⊞₂ u) (a ⊞₂ (v ⊞₂ z))]

private theorem aux_le_lem_2240 {o T : ℝ} (ho : 0 ≤ o) (aux_sym_9572 : 100 ≤ T) :
    2 * (o + (o + 2 / T ^ 2) + 4 * (1 / T ^ 2)) + 1 / T ^ 2 + (2 * (1 / T ^ 2 + o + 4 * (1 / T ^ 2)) + 1 / T ^ 2) ≤
      60 * o + 61 / T := by
  have aux_sym_4786 : 0 < T := by linarith
  have e : 2 * (o + (o + 2 / T ^ 2) + 4 * (1 / T ^ 2)) + 1 / T ^ 2 +
      (2 * (1 / T ^ 2 + o + 4 * (1 / T ^ 2)) + 1 / T ^ 2) = 6 * o + 24 / T ^ 2 := by ring
  have aux_sym_6595 : 24 / T ^ 2 ≤ 61 / T := by
    rw [div_le_div_iff₀ (by positivity) aux_sym_4786]
    have := mul_le_mul_of_nonneg_left (show (24 : ℝ) ≤ 61 * T by linarith) aux_sym_4786.le
    nlinarith
  linarith

theorem zmod_dist_le_lem_13 {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} (hT : aux_sym_7357.auxDef_12108 sc)
    (h_step_34771 : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hlq : ∀ α, Real.log (q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (θ : ℝ≥0) (hθ : (θ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {ξ : AuxStruct302 w (∀ α, ZMod (Q α))} {y : AuxStruct302 w (∀ α, ZMod (q α))}
    {o : ℝ} (ho : o ≤ sc.T ^ (-(1 / 2 : ℝ))) (h_step_25288 : AuxNs207.AuxNs243 ξ sc.G sc.G o) (hyR : AuxNs207.AuxNs243 y sc.G sc.G o) :
    sc.ω.AuxNs6603 (2 / sc.T) fun P => ∀ (A : aux_sym_1797 → ∀ α, ZMod (Q α)) (X : aux_sym_1797 → ∀ α, ZMod (q α)),
      AuxNs2909 (fun o => (A o, X o)) →
      dist (w.A.auxDef_6224 P (ξ.Y A ⊞₂ (AuxStruct302.auxDef_12680 (AuxStruct302.aux_decl_151 fun _ : σ => AuxStruct302.aux_sym_8746 θ) y).Y X))
        (w.A.auxDef_6224 P (ξ.Y A) ⊞₂ (aux_sym_4646 (w.A.res P) (fun α o => X o α) (fun _ => θ) ⊞₂ w.A.auxDef_6224 P (y.Y X))) ≤
          60 * o + 61 / sc.T ∧
      dist (w.A.auxDef_6224 P (ξ.Y (fun o => zmodDef_292 (A o) (X o)) ⊞₂ (AuxStruct302.auxDef_12680 (AuxStruct302.aux_decl_151 fun _ : σ => AuxStruct302.aux_sym_8746 θ) y).Y X))
        (w.A.auxDef_6224 P (ξ.Y (fun o => zmodDef_292 (A o) (X o))) ⊞₂
          (aux_sym_4646 (w.A.res P) (fun α o => X o α) (fun _ => θ) ⊞₂ w.A.auxDef_6224 P (y.Y X))) ≤ 60 * o + 61 / sc.T := by
  classical
  have aux_sym_9572 : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_4786 : 0 < sc.T := by linarith
  have h_step_41943 : sc.T ≤ sc.G := sc.aux_sym_10381
  have h_step_41509 : 0 < sc.G := by linarith
  have hΛ := aux_sym_6560 sc hT
  have h_step_34602 : o ≤ sc.T ^ (-(1 / 2 : ℝ)) := ho
  have h_step_24761 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := aux_le_lem_7474 (by linarith)
  obtain ⟨Z, aux_sym_5944, -⟩ := aux_lem_9289 ((∀ α, ZMod (Q α)) × (∀ α, ZMod (q α))) (Z := fun _ : aux_sym_1797 => (0 : ℕ))
    ⟨∅, by intro x y _; rfl⟩
  set A₀ : aux_sym_1797 → ∀ α, ZMod (Q α) := fun o => (Z o).1 with h_step_12777
  set X₀ : aux_sym_1797 → ∀ α, ZMod (q α) := fun o => (Z o).2 with h_step_14090
  have h_step_34477 : AuxNs2909 fun o => (A₀ o, X₀ o) := aux_sym_5944
  have hA : AuxNs2909 A₀ := aux_sym_9113 h_step_34477
  have hX : AuxNs2909 X₀ := aux_sym_10511 h_step_34477
  have hA' : AuxNs2909 fun o => zmodDef_292 (A₀ o) (X₀ o) := (MeasureZmodNs26.zmod_le_lem_26 1 h_step_34477).1
  have h_step_6475 : 0 ≤ o := by
    obtain ⟨z, -, hz⟩ := h_step_25288 A₀ hA
    exact dist_nonneg.trans hz
  set m₀ := aux_sym_4646 w.A.toAuxStruct53 (fun α o => X₀ o α) (fun _ => θ) with hm₀
  have h_step_31141 : ∃ a : ℚ, a ≠ 0 ∧ a ≠ 1 := ⟨2, by norm_num, by norm_num⟩
  have hI : AuxNs2970 fun α (o : aux_sym_1797) => X₀ o α := ((aux_iff_lem_1763 (E := fun α o => X₀ o α)).1 hX).2
  have h_step_4069 : ∀ α, AuxNs2909 fun o => X₀ o α := ((aux_iff_lem_1763 (E := fun α o => X₀ o α)).1 hX).1
  have hL : ∀ α, Loc fun o => X₀ o α := fun α => (h_step_4069 α).1
  have h_step_14260 : aux_sym_2804 m₀ ≤ sc.T ^ 2 := by
    have h1 : aux_sym_2804 m₀ ^ 2 = ∑ α, (θ : ℝ) * θ * H (fun o => X₀ o α) := by
      rw [← aux_sym_2604]; exact eq_of_nnreal_lem_197 w.A.toAuxStruct53 h_step_31141 hI hL _ _
    have h2 : ∀ α, (θ : ℝ) * θ * H (fun o => X₀ o α) ≤ sc.T * sc.T * sc.T := by
      intro α
      rw [AuxNs2909.H (h_step_4069 α), ZMod.card]
      have h_step_17229 : 0 ≤ Real.log (q α) := Real.log_natCast_nonneg _
      have h_step_24697 : (θ : ℝ) ≤ sc.T := hθ.trans h_step_24761
      have := mul_le_mul (mul_le_mul h_step_24697 h_step_24697 θ.coe_nonneg aux_sym_4786.le) ((hlq α).trans h_step_24761) h_step_17229 (by positivity)
      exact this
    have h3 : aux_sym_2804 m₀ ^ 2 ≤ (sc.T ^ 2) ^ 2 := by
      rw [h1]
      calc ∑ α, (θ : ℝ) * θ * H (fun o => X₀ o α) ≤ ∑ _α : σ, sc.T * sc.T * sc.T := Finset.sum_le_sum fun α _ => h2 α
        _ = (Fintype.card σ : ℝ) * (sc.T * sc.T * sc.T) := by simp
        _ ≤ sc.T * (sc.T * sc.T * sc.T) := mul_le_mul_of_nonneg_right (h_step_34771.trans h_step_24761) (by positivity)
        _ = (sc.T ^ 2) ^ 2 := by ring
    exact (pow_le_pow_iff_left₀ (aux_sym_6881 _) (by positivity) two_ne_zero).1 h3
  obtain ⟨aux_sym_6377, hxP, hxF⟩ := aux_lem_32886 (A := w.A) (fun _ : σ => θ) hX
  have aux_sym_10464 : (1 : ℝ) ≤ sc.T ^ 2 := by nlinarith
  have hm : w.aux_sym_49 m₀ (sc.T ^ 8) (sc.T ^ 8) (1 / sc.T ^ 2) := by
    have h := aux_lem_18208 w hxP (N := sc.T ^ 2) (e := 1 / sc.T ^ 3) aux_sym_10464 (by positivity)
      (by rw [div_le_one (by positivity)]; nlinarith) (by rw [hxF]; exact h_step_14260)
    rw [hxF] at h
    refine AuxNs1686.aux_sym_49.mono w h ?_ ?_ ?_
    · rw [div_div_eq_mul_div, div_one]
      have : (10 : ℝ) ≤ sc.T := by linarith
      calc 10 * (sc.T ^ 2) ^ 2 * sc.T ^ 3 = 10 * sc.T ^ 7 := by ring
        _ ≤ sc.T * sc.T ^ 7 := mul_le_mul_of_nonneg_right this (by positivity)
        _ = sc.T ^ 8 := by ring
    · have aux_sym_10106 : (4000 : ℝ) ≤ sc.T ^ 6 := by nlinarith [pow_le_pow_left₀ (by norm_num) aux_sym_9572 6]
      nlinarith
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  set S₁ : ℝ := sc.T ^ 8 + sc.G + 1 with hS₁
  set S₂ : ℝ := sc.T ^ 8 + sc.G with hS₂
  set S₃ : ℝ := sc.G + 2 * S₂ + 1 with h_step_40384
  have h_step_44833 : sc.T ^ 2 ≤ sc.T ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hδ1 : 1 / sc.T ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; exact aux_sym_10464
  have aux_sym_1090 := AuxNs1686.dist_le_lem_364 w hm (hyR X₀ hX) (δ := 1 / sc.T ^ 2) (S := S₁)
    (K := 1 / (8 * S₁ * sc.T ^ 4)) (by positivity) (by rw [hS₁]; linarith) (by rw [hS₁]; nlinarith)
    (by positivity) sc.ω
  have h_step_28654 : w.aux_sym_49 (m₀ ⊞₂ y.Y X₀) (2 * S₂) (10 ^ 5 * S₂ ^ 2) (o + 2 / sc.T ^ 2) := by
    have h_step_40367 : (100 : ℝ) ≤ S₂ := by rw [hS₂]; nlinarith
    have h_step_36010 : S₂ ^ 10 ≤ sc.ω.Λ := by
      refine le_trans ?_ hΛ
      exact (aux_le_lem_4616 aux_sym_9572 h_step_41943 (by rw [hS₂]; positivity) (by rw [hS₂]; nlinarith)).1
    have h := aux_sym_10207.aux_sym_5838.AuxNs4733.log_lem_25 (w := w) sc.ω h_step_40367 (by rw [hS₂]; linarith)
      (by rw [hS₂]; nlinarith) (by rw [hS₂]; linarith) (by rw [hS₂]; nlinarith) h_step_36010 hm (hyR X₀ hX)
    refine AuxNs1686.aux_sym_49.mono w h ?_ ?_ ?_
    · have : 1 / S₂ ≤ 1 := by rw [div_le_one (by linarith)]; linarith
      rw [hS₂] at this ⊢; linarith
    · have hl : Real.log S₂ ≤ S₂ := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      have h_step_17229 : 0 ≤ Real.log S₂ := Real.log_nonneg (by linarith)
      have k : 10 ^ 4 * (sc.T ^ 8 + sc.G + 1) * Real.log S₂ ≤ 10 ^ 4 * (2 * S₂) * S₂ := by
        have : sc.T ^ 8 + sc.G + 1 ≤ 2 * S₂ := by rw [hS₂]; linarith
        exact mul_le_mul (mul_le_mul_of_nonneg_left this (by norm_num)) hl h_step_17229 (by positivity)
      rw [hS₂] at k ⊢; nlinarith
    · have : 1 / S₂ ≤ 1 / sc.T ^ 2 := by
        rw [div_le_div_iff₀ (by linarith) (by positivity)]; rw [hS₂]; linarith
      have e2 : 2 / sc.T ^ 2 = 1 / sc.T ^ 2 + 1 / sc.T ^ 2 := by ring
      linarith
  have M2 := AuxNs1686.dist_le_lem_364 w (h_step_25288 A₀ hA) h_step_28654 (δ := 1 / sc.T ^ 2) (S := S₃)
    (K := 1 / (8 * S₃ * sc.T ^ 4)) (by positivity) (by rw [h_step_40384]; nlinarith) (by rw [h_step_40384]; linarith)
    (by positivity) sc.ω
  have aux_sym_7414 := AuxNs1686.dist_le_lem_364 w (h_step_25288 _ hA') h_step_28654 (δ := 1 / sc.T ^ 2) (S := S₃)
    (K := 1 / (8 * S₃ * sc.T ^ 4)) (by positivity) (by rw [h_step_40384]; nlinarith) (by rw [h_step_40384]; linarith)
    (by positivity) sc.ω
  have h_step_45509 : 0 < S₁ := by rw [hS₁]; positivity
  have h_step_12865 : 0 < S₃ := by rw [h_step_40384, hS₂]; positivity
  refine AuxNs26.AuxNs6603.mono sc.ω (AuxNs26.AuxNs6603.aux_decl_400 sc.ω (AuxNs26.AuxNs6603.aux_decl_400 sc.ω aux_sym_1090 M2) aux_sym_7414)
    (aux_le_lem_4286 aux_sym_9572 h_step_41943 hΛ) ?_
  rintro P - ⟨⟨h1, h2⟩, h3⟩ A X hU
  rw [aux_eq_lem_13544 h_step_45509 aux_sym_4786] at h1
  rw [aux_eq_lem_13544 h_step_12865 aux_sym_4786] at h2 h3
  have hb : ∀ a : w.A.M.F,
      dist (w.A.auxDef_6224 P (a ⊞₂ (m₀ ⊞₂ y.Y X₀))) (w.A.auxDef_6224 P a ⊞₂ w.A.auxDef_6224 P (m₀ ⊞₂ y.Y X₀)) ≤
        2 * (o + (o + 2 / sc.T ^ 2) + 4 * (1 / sc.T ^ 2)) + 1 / sc.T ^ 2 →
      dist (w.A.auxDef_6224 P (a ⊞₂ (m₀ ⊞₂ y.Y X₀))) (w.A.auxDef_6224 P a ⊞₂ (w.A.auxDef_6224 P m₀ ⊞₂ w.A.auxDef_6224 P (y.Y X₀))) ≤
        60 * o + 61 / sc.T :=
    fun a ha => (dist_le_lem_101 ha h1).trans (aux_le_lem_2240 h_step_6475 aux_sym_9572)
  obtain ⟨g, hgA, h_step_40088⟩ := AuxNs2909.aux_lem_2523 (E₀ := A₀) (h_step_21666 := X₀) h_step_34477 hU
  subst hgA h_step_40088
  have h_step_22154 : AuxNs2909 (aux_decl_574 g X₀) := aux_sym_10511 hU
  have h_step_48458 : AuxNs2970 fun α (o : aux_sym_1797) => aux_decl_574 g X₀ o α := ((aux_iff_lem_1763 (E := fun α o => aux_decl_574 g X₀ o α)).1 h_step_22154).2
  have h_step_48459 : ∀ α, Loc fun o => aux_decl_574 g X₀ o α :=
    fun α => (((aux_iff_lem_1763 (E := fun α o => aux_decl_574 g X₀ o α)).1 h_step_22154).1 α).1
  have aux_sym_7699 : (AuxStruct302.auxDef_12680 (AuxStruct302.aux_decl_151 fun _ : σ => AuxStruct302.aux_sym_8746 θ) y).Y (aux_decl_574 g X₀) = g • (m₀ ⊞₂ y.Y X₀) :=
    ((AuxStruct302.auxDef_12680 (AuxStruct302.aux_decl_151 fun _ : σ => AuxStruct302.aux_sym_8746 θ) y).eqv g X₀ hX).symm
  have em : aux_sym_4646 (w.A.res P) (fun α o => aux_decl_574 g X₀ o α) (fun _ => θ) = g • w.A.auxDef_6224 P m₀ := by
    rw [← aux_eq_lem_8263, ← eq_of_nnreal_lem_370 w P h_step_48458 h_step_48459]
    congr 1
    exact ((AuxStruct302.aux_decl_151 (w := w) (Γ := fun α => ZMod (q α)) fun _ => AuxStruct302.aux_sym_8746 θ).eqv g X₀ hX).symm
  have aux_sym_5223 : y.Y (aux_decl_574 g X₀) = g • y.Y X₀ := (y.eqv g X₀ hX).symm
  have eA : ξ.Y (aux_decl_574 g A₀) = g • ξ.Y A₀ := (ξ.eqv g A₀ hA).symm
  have aux_sym_1064 : ξ.Y (fun o => zmodDef_292 (aux_decl_574 g A₀ o) (aux_decl_574 g X₀ o)) = g • ξ.Y (fun o => zmodDef_292 (A₀ o) (X₀ o)) :=
    (ξ.eqv g _ hA').symm
  rw [aux_sym_7699, em, aux_sym_5223, eA, aux_sym_1064]
  simp only [aux_eq_lem_8263, aux_eq_lem_11496, _root_.dist_smul]
  exact ⟨hb _ h2, hb _ h3⟩

end aux_sym_10207.aux_sym_1917
