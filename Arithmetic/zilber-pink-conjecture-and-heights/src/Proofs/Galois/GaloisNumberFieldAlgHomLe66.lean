module
public import Proofs.Galois.GaloisNumberFieldAlgHomDefs4
public import Proofs.Galois.GaloisNumberFieldAlgHomEqZero9
public import Proofs.Measure.MeasureGaloisNumberFieldEq135
public import Proofs.Measure.MeasureGaloisNumberFieldEq146
public import Proofs.Galois.GaloisNumberFieldDist19
public import Proofs.Measure.MeasurableMeasureIntegrableMem9
public import Proofs.Metric.ZmodDistLog12
public import Proofs.Measure.MeasureFilterDistEqZero3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157


@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace aux_sym_9833.Field.AuxNs305.GaloisNumberFieldNs26
open aux_sym_4249 aux_sym_10020 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : AuxNs1686 L} {sc : AuxStruct286} {g : aux_sym_6503} {aux_sym_5829 : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ]
  {S : σ → AuxNs38 g} {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.AuxNs3805 sc aux_sym_5829 (q α) (S α).aux_sym_3831}
  {p : aux_sym_360 L} {s : σ → ℝ} {cS : ℕ}

theorem aux_le_lem_1798 {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] (x y : X) :
    aux_sym_2804 (x ⊞₂ y) ≤ aux_sym_2804 x + aux_sym_2804 y := by
  have h := dist_lem_19 x y (0 : X) 0
  have h0 : (0 : X) ⊞₂ 0 = 0 := by simp
  rw [h0] at h
  exact h

theorem le_of_card_lem_17 (w : AuxNs1686 L) {x z : ℝ} (hx : 0 ≤ x) (h : (Fintype.card w.D : ℝ) * x ≤ z) :
    x ≤ z := by
  have h1 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_2
  nlinarith


theorem log_le_lem_771 (ST : AuxNs4477 w sc g aux_sym_5829 S hi q J p s cS) (α : σ) : 1 ≤ Real.log (q α) := by
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have h_step_23650 : (1 : ℝ) ≤ ST.h := (one_le_pow₀ (by linarith)).trans ST.fld_2143
  have hD1 : (1 : ℝ) ≤ ST.D α := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (ST.D α))
  have aux_sym_9278 : (1 : ℝ) ≤ sc.T ^ 3 := one_le_pow₀ (by linarith)
  have h_step_14497 : (100 : ℝ) ≤ sc.T ^ 41 := le_trans hT (le_self_pow₀ (by linarith) (by norm_num))
  have hq : (100 : ℝ) ≤ q α := by
    have := ST.fld_813 α
    have aux_sym_8200 : (1 : ℝ) * 1 * 1 * 100 ≤ sc.T ^ 3 * (ST.h : ℝ) * ST.D α * sc.T ^ 41 := by gcongr
    linarith
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

theorem log_le_lem_351 (ST : AuxNs4477 w sc g aux_sym_5829 S hi q J p s cS) (hf : ∀ α i, (S α).f i ≤ sc.n)
    (hs0 : ∀ α, 0 ≤ s α) (α : σ) (k : ℕ) :
    integralNnrealFinsetDef ST.aux_sym_5316.n (nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) k)
        (nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) k) + 100 * ST.aux_sym_5316.e * ST.aux_sym_5316.T ≤
      2 * Real.log (q α) := by
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have hspec := aux_le_lem_4223 sc.n g p.1.P (S α) (hi α) (hf α) (hs0 α) le_rfl k
  have hn : ST.aux_sym_5316.n = sc.n := ST.fld_1516.2.1
  have hg : integralNnrealFinsetDef ST.aux_sym_5316.n (nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) k)
      (nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) k) ≤ Real.log (q α) := by
    calc _ ≤ ST.aux_sym_5316.n * (g.K * g.η) := le_of_measurable_nnreal_lem_7 hspec.2.1 hspec.2.2 hspec.1.1
      _ ≤ Real.log (q α) := by rw [hn, ← mul_assoc]; exact ST.log_fld_22 α
  have he : 100 * ST.aux_sym_5316.e * ST.aux_sym_5316.T ≤ 1 := by
    rw [ST.e'', ST.fld_1516.2.2.2.2]
    have aux_sym_9278 : 200 * sc.T ≤ sc.T ^ 30 := by
      have h3 : sc.T ^ 3 ≤ sc.T ^ 30 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have h2 : 200 ≤ sc.T ^ 2 := by nlinarith
      have h4 : 200 * sc.T ≤ sc.T ^ 2 * sc.T := by nlinarith
      have h5 : sc.T ^ 2 * sc.T = sc.T ^ 3 := by ring
      linarith
    have hpos : 0 < sc.T ^ 30 := by positivity
    rw [show 100 * (sc.T ^ 30)⁻¹ * (2 * sc.T) = 200 * sc.T / sc.T ^ 30 by field_simp; ring,
      div_le_one hpos]
    exact aux_sym_9278
  have := log_le_lem_771 ST α
  linarith

theorem card_le_of_nnreal_lem_11 (w : AuxNs1686 L) {sc₁ : AuxStruct286} {qq : σ → ℕ} [∀ α, NeZero (qq α)]
    {a : σ → ℕ → ℝ → ℝ≥0} (aux_sym_733 : ∀ α, w.AuxNs3805 sc₁ aux_sym_5829 (qq α) (a α)) {s' : σ → ℝ≥0} {s₀ : ℝ≥0}
    (hs : ∀ α, s' α ≤ s₀) {z : ℝ} (hg : ∀ α, integralNnrealFinsetDef sc₁.n (a α) (a α) + 100 * sc₁.e * sc₁.T ≤ 2 * z)
    (Y : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (qq α)) (hY : AuxNs2909 fun ω α => Y α ω) :
    aux_sym_2804 (w.nnrealFinsetDef_6 aux_sym_733 s' Y) ≤ s₀ * √(2 * Fintype.card σ * z) := by
  have hsq := AuxNs1686.sum_le_of_nnreal_lem_7 w aux_sym_733 hs hY
  have hsum : ∑ α, (integralNnrealFinsetDef sc₁.n (a α) (a α) + 100 * sc₁.e * sc₁.T) ≤ 2 * Fintype.card σ * z := by
    calc ∑ α, (integralNnrealFinsetDef sc₁.n (a α) (a α) + 100 * sc₁.e * sc₁.T) ≤ ∑ _α : σ, 2 * z :=
          Finset.sum_le_sum fun α _ => hg α
      _ = 2 * Fintype.card σ * z := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have h2 : aux_sym_2804 (w.nnrealFinsetDef_6 aux_sym_733 s' Y) ^ 2 ≤ (s₀ : ℝ) ^ 2 * (2 * Fintype.card σ * z) :=
    hsq.trans (mul_le_mul_of_nonneg_left hsum (sq_nonneg _))
  calc aux_sym_2804 (w.nnrealFinsetDef_6 aux_sym_733 s' Y) = √(aux_sym_2804 (w.nnrealFinsetDef_6 aux_sym_733 s' Y) ^ 2) := (Real.sqrt_sq (aux_sym_6881 _)).symm
    _ ≤ √((s₀ : ℝ) ^ 2 * (2 * Fintype.card σ * z)) := Real.sqrt_le_sqrt h2
    _ = s₀ * √(2 * Fintype.card σ * z) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (NNReal.coe_nonneg s₀)]

theorem card_le_of_log_lem_2 (ST : AuxNs4477 w sc g aux_sym_5829 S hi q J p s cS) {z : ℝ}
    (hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ z) {G : aux_sym_1797 → ST.AuxNs4832} (hG : Loc G) :
    aux_sym_2804 (aux_sym_9505 w.W G) ≤ 2 * √(Fintype.card σ * z) := by
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have hpos : ∀ α, (0 : ℝ) < (ST.aux_sym_2186 α : ℝ) * ((ST.h : ℝ) ^ 2 * ((ST.h : ℝ) * ST.D α)) := fun α => by
    have h_step_23455 : (0 : ℝ) < ST.aux_sym_2186 α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have aux_sym_8602 : (0 : ℝ) < ST.h := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have hD0 : (0 : ℝ) < ST.D α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    positivity
  have hloc : ∀ α, Real.log ((ST.aux_sym_2186 α : ℝ) * ((ST.h : ℝ) ^ 2 * ((ST.h : ℝ) * ST.D α))) ≤
      4 * Real.log (q α) := by
    intro α
    have h_step_26069 : (1 : ℝ) ≤ sc.T ^ 40 := one_le_pow₀ (by linarith)
    have h_step_14497 : (1 : ℝ) ≤ sc.T ^ 41 := one_le_pow₀ (by linarith)
    have aux_sym_9278 : (1 : ℝ) ≤ sc.T ^ 3 := one_le_pow₀ (by linarith)
    have hD1 : (1 : ℝ) ≤ ST.D α := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (ST.D α))
    have aux_sym_8602 : (0 : ℝ) ≤ ST.h := Nat.cast_nonneg _
    have h_step_23455 : (0 : ℝ) ≤ ST.aux_sym_2186 α := Nat.cast_nonneg _
    have h_step_51167 : (ST.aux_sym_2186 α : ℝ) ≤ q α := by nlinarith [ST.fld_2897 α]
    have h_step_20393 : (ST.h : ℝ) * ST.D α ≤ q α := by
      have := ST.fld_813 α
      have hx : 0 ≤ (ST.h : ℝ) * ST.D α := by positivity
      have h1 : (ST.h : ℝ) * ST.D α ≤ sc.T ^ 3 * (ST.h : ℝ) * ST.D α * sc.T ^ 41 := by
        calc (ST.h : ℝ) * ST.D α = 1 * ((ST.h : ℝ) * ST.D α) * 1 := by ring
          _ ≤ sc.T ^ 3 * ((ST.h : ℝ) * ST.D α) * sc.T ^ 41 := by gcongr
          _ = _ := by ring
      linarith
    have hh : (ST.h : ℝ) ≤ q α := by nlinarith
    have hle : (ST.aux_sym_2186 α : ℝ) * ((ST.h : ℝ) ^ 2 * ((ST.h : ℝ) * ST.D α)) ≤ (q α : ℝ) ^ 4 := by
      calc (ST.aux_sym_2186 α : ℝ) * ((ST.h : ℝ) ^ 2 * ((ST.h : ℝ) * ST.D α)) ≤ q α * ((q α : ℝ) ^ 2 * q α) := by
            gcongr
        _ = (q α : ℝ) ^ 4 := by ring
    calc _ ≤ Real.log ((q α : ℝ) ^ 4) := Real.log_le_log (hpos α) hle
      _ = 4 * Real.log (q α) := by rw [Real.log_pow]; norm_num
  have hcard : (Fintype.card ST.AuxNs4832 : ℝ) =
      ∏ α, ((ST.aux_sym_2186 α : ℝ) * ((ST.h : ℝ) ^ 2 * ((ST.h : ℝ) * ST.D α))) ^ Fintype.card w.D := by
    simp only [AuxNs4477.AuxNs4832, Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const,
      Finset.card_univ, mul_pow, Finset.prod_mul_distrib]
    push_cast
    ring
  have hd : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have hH : H G ≤ 4 * (Fintype.card σ * z) := by
    calc H G ≤ Real.log (Fintype.card ST.AuxNs4832) := log_card_le_lem_38 hG
      _ = ∑ α, (Fintype.card w.D : ℝ) * Real.log ((ST.aux_sym_2186 α : ℝ) * ((ST.h : ℝ) ^ 2 * ((ST.h : ℝ) * ST.D α))) := by
          rw [hcard, Real.log_prod fun α _ => (pow_pos (hpos α) _).ne']
          simp [Real.log_pow]
      _ ≤ ∑ _α : σ, 4 * z := Finset.sum_le_sum fun α _ => by nlinarith [hq α, hloc α]
      _ = 4 * (Fintype.card σ * z) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have h2 : aux_sym_2804 (aux_sym_9505 w.W G) ^ 2 ≤ 4 * (Fintype.card σ * z) := by rw [aux_eq_lem_12804 hG]; exact hH
  calc aux_sym_2804 (aux_sym_9505 w.W G) = √(aux_sym_2804 (aux_sym_9505 w.W G) ^ 2) := (Real.sqrt_sq (aux_sym_6881 _)).symm
    _ ≤ √(4 * (Fintype.card σ * z)) := Real.sqrt_le_sqrt h2
    _ = 2 * √(Fintype.card σ * z) := by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem finset_card_le_of_log_lem (w : AuxNs1686 L) {z : ℝ} {h_step_2921 : σ → Type} [∀ α, Fintype (h_step_2921 α)]
    [∀ α, Nonempty (h_step_2921 α)] [∀ α, DecidableEq (h_step_2921 α)] (hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ z)
    (aux_sym_6589 : ∀ α, Real.log (Fintype.card (h_step_2921 α)) ≤ z) {s' : σ → ℝ≥0} {s₀ : ℝ≥0} (hs : ∀ α, s' α ≤ s₀)
    {Γ : σ → Type} (F : ∀ α, aux_sym_8728 w.D (q α) × h_step_2921 α → Γ α) (X : aux_sym_1797 → ∀ α, aux_sym_8728 w.D (q α))
    (Rx : aux_sym_1797 → ∀ α, h_step_2921 α) (hU : AuxNs2909 (aux_sym_352 X Rx)) :
    aux_sym_2804 (aux_sym_4518 Finset.univ fun α => s' α • aux_sym_9505 w.W (fun ω => F α (X ω α, Rx ω α))) ≤
      s₀ * √(2 * Fintype.card σ * z) := by
  let Z : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (q α) × h_step_2921 α := fun α ω => (X ω α, Rx ω α)
  let e : ((∀ α, aux_sym_8728 w.D (q α)) × (∀ α, h_step_2921 α)) ≃ (∀ α, aux_sym_8728 w.D (q α) × h_step_2921 α) :=
    { toFun := fun p α => (p.1 α, p.2 α), invFun := fun f => (fun α => (f α).1, fun α => (f α).2),
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  have h_step_18853 : AuxNs2909 fun ω α => Z α ω := aux_sym_1069.aux_lem_17925 hU e
  have hI : AuxNs2970 Z := (aux_iff_lem_1763.mp h_step_18853).2
  have hL : ∀ α, Loc (Z α) := fun α => ((aux_iff_lem_1763.mp h_step_18853).1 α).1
  have h_step_55675 : ∀ α, auxDef_10189 (fun ω => F α (X ω α, Rx ω α)) (Z α) := fun α ω ω' h => by
    simp only [Z] at h
    dsimp only
    rw [h]
  have h_step_51169 : ∀ α, Loc (fun ω => F α (X ω α, Rx ω α)) := fun α => Loc.aux_decl_1006 (hL α) (h_step_55675 α)
  have hC := w.toAuxStruct6.toExt.aux_lem_1820
  have hc : ∀ α, AuxNs3846 (s' α • aux_sym_9505 w.W (fun ω => F α (X ω α, Rx ω α))) ∧
      aux_sym_34 (Z α) (s' α • aux_sym_9505 w.W (fun ω => F α (X ω α, Rx ω α))) := fun α =>
    ⟨hC.2.2 _ _ (aux_lem_13361 (h_step_51169 α)), (aux_lem_5172 _).1.smul _ _ ((aux_sym_9660 (h_step_51169 α)).mono (h_step_55675 α))⟩
  obtain ⟨-, hn, -⟩ := aux_sym_2044 (h := w.toAuxStruct6) hI hc hc
  have hper : ∀ α, aux_sym_2804 (s' α • aux_sym_9505 w.W (fun ω => F α (X ω α, Rx ω α))) ^ 2 ≤ (s₀ : ℝ) ^ 2 * (2 * z) := by
    intro α
    have h_step_6656 : H (fun ω => F α (X ω α, Rx ω α)) ≤ H (Z α) := aux_le_lem_9674 (hL α) (h_step_55675 α)
    have h_step_43708 : H (Z α) ≤ Real.log (Fintype.card (aux_sym_8728 w.D (q α) × h_step_2921 α)) := log_card_le_lem_38 (hL α)
    have aux_sym_2439 : (0 : ℝ) < q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
    have aux_sym_10642 : (0 : ℝ) < Fintype.card (h_step_2921 α) := by exact_mod_cast Fintype.card_pos
    have aux_sym_514 : Real.log (Fintype.card (aux_sym_8728 w.D (q α) × h_step_2921 α)) =
        (Fintype.card w.D : ℝ) * Real.log (q α) + Real.log (Fintype.card (h_step_2921 α)) := by
      rw [Fintype.card_prod, w.card_eq_lem_11, Nat.cast_mul, Nat.cast_pow,
        Real.log_mul (pow_pos aux_sym_2439 _).ne' aux_sym_10642.ne', Real.log_pow]
    have hs1 : (s' α : ℝ) ≤ s₀ := by exact_mod_cast hs α
    have aux_sym_4074 : (s' α : ℝ) ^ 2 ≤ (s₀ : ℝ) ^ 2 := pow_le_pow_left₀ (s' α).2 hs1 2
    have h_step_21811 : aux_sym_2804 (aux_sym_9505 w.W (fun ω => F α (X ω α, Rx ω α))) ^ 2 ≤ 2 * z := by
      rw [aux_eq_lem_12804 (h_step_51169 α)]; linarith [hq α, aux_sym_6589 α]
    rw [aux_eq_lem_14871, mul_pow]
    have h0 : 0 ≤ aux_sym_2804 (aux_sym_9505 w.W (fun ω => F α (X ω α, Rx ω α))) ^ 2 := sq_nonneg _
    calc (s' α : ℝ) ^ 2 * aux_sym_2804 (aux_sym_9505 w.W (fun ω => F α (X ω α, Rx ω α))) ^ 2
        ≤ (s₀ : ℝ) ^ 2 * aux_sym_2804 (aux_sym_9505 w.W (fun ω => F α (X ω α, Rx ω α))) ^ 2 :=
          mul_le_mul_of_nonneg_right aux_sym_4074 h0
      _ ≤ (s₀ : ℝ) ^ 2 * (2 * z) := mul_le_mul_of_nonneg_left h_step_21811 (sq_nonneg _)
  have h2 : aux_sym_2804 (aux_sym_4518 Finset.univ fun α => s' α • aux_sym_9505 w.W (fun ω => F α (X ω α, Rx ω α))) ^ 2 ≤
      (s₀ : ℝ) ^ 2 * (2 * Fintype.card σ * z) := by
    rw [hn]
    calc _ ≤ ∑ _α : σ, (s₀ : ℝ) ^ 2 * (2 * z) := Finset.sum_le_sum fun α _ => hper α
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  calc _ = √(aux_sym_2804 (aux_sym_4518 Finset.univ fun α => s' α • aux_sym_9505 w.W (fun ω => F α (X ω α, Rx ω α))) ^ 2) :=
        (Real.sqrt_sq (aux_sym_6881 _)).symm
    _ ≤ √((s₀ : ℝ) ^ 2 * (2 * Fintype.card σ * z)) := Real.sqrt_le_sqrt h2
    _ = s₀ * √(2 * Fintype.card σ * z) := by
        rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (NNReal.coe_nonneg s₀)]

end aux_sym_9833.Field.AuxNs305.GaloisNumberFieldNs26
