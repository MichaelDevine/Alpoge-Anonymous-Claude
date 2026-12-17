module

public import Proofs.ZMod.ZmodExpLogDefs2
public import Proofs.ZMod.ZmodNnrealFinset8
public import Proofs.Metric.ZmodDistLogLe19
public import Proofs.Measure.MeasurableMeasureIntegrableMem9
public import Proofs.Metric.ZmodDistLog12

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace aux_sym_9833
open aux_sym_4249 aux_sym_10020 aux_sym_4249.aux_sym_1256 ZmodNnrealNs6

variable {w : AuxNs1686} {sc : AuxStruct286} {g : aux_sym_6503} {σ : Type} [Fintype σ] [DecidableEq σ] {S : σ → AuxNs38 g}
  {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.AuxNs3805 sc (q α) (S α).aux_sym_3831} {P : Nat.Primes}
  {s : σ → ℝ} {cS : ℕ}

def zmodDef_16 (ST : AuxNs4477 w sc g S hi q J P s cS) (V₀ : aux_sym_1797 → ∀ _ : σ, ZMod (ST.h ^ 2))
    (H : aux_sym_1797 → ∀ _ : σ, ZMod ST.h) (L : aux_sym_1797 → ∀ α, ZMod (ST.D α)) : aux_sym_1797 → ∀ α, ZMod (ST.D α * ST.h ^ 2) :=
  fun ω α => (((V₀ ω α + (((H ω α).val : ℕ) : ZMod (ST.h ^ 2))).val * ST.D α + (L ω α).val : ℕ) :
    ZMod (ST.D α * ST.h ^ 2))

def nnrealDef_171 (ST : AuxNs4477 w sc g S hi q J P s cS) (s₀ : ℝ≥0) (G : aux_sym_1797 → ST.AuxNs4832) : w.A.M.F :=
  (w.nnrealFinsetDef_6 ST.aux_sym_2264 (fun α => (s α).toNNReal) (fun α ω => (G ω).1 α) ⊞₂
      w.nnrealFinsetDef_6 ST.aux_sym_1681 (fun α => (s α).toNNReal)
        (fun α ω => zmodDef_16 ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α)) ⊞₂
    s₀ • aux_sym_9505 w.A.toAuxStruct53 G

def auxDef_1282 (ST : AuxNs4477 w sc g S hi q J P s cS) : ℝ :=
  aux_sym_2300 (2 * (4 * (sc.T ^ 40)⁻¹) + 2 * ST.aux_sym_5316.τ) ST.aux_sym_5316.T

private theorem aux_le_lem_1798 {X : Type} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] (x y : X) :
    aux_sym_2804 (x ⊞₂ y) ≤ aux_sym_2804 x + aux_sym_2804 y := by
  have h := dist_lem_19 x y (0 : X) 0
  have h0 : (0 : X) ⊞₂ 0 = 0 := by simp
  rw [h0] at h
  exact h

private theorem aux_lem_24835 (ST : AuxNs4477 w sc g S hi q J P s cS) {G : aux_sym_1797 → ST.AuxNs4832} (hG : AuxNs2909 G) :
    (AuxNs2909 fun ω α => (G ω).1 α) ∧
      AuxNs2909 fun ω α => zmodDef_16 ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α := by
  let f : ST.AuxNs4832 → (∀ α, ZMod (ST.aux_sym_2186 α)) × ((∀ α, ZMod (ST.D α * ST.h ^ 2)) × (∀ _ : σ, ZMod ST.h)) :=
    fun p => (p.1, fun α => (((p.2.1 α + (((p.2.2.1 α).val : ℕ) : ZMod (ST.h ^ 2))).val * ST.D α +
      (p.2.2.2 α).val : ℕ) : ZMod (ST.D α * ST.h ^ 2)), p.2.2.1)
  have hfb : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, v, hh, l⟩ ⟨u', v', hh', l'⟩ he
      simp only [f, Prod.mk.injEq] at he
      obtain ⟨hu, hy, h_step_28323⟩ := he
      subst hu h_step_28323
      have key : ∀ α, v α = v' α ∧ l α = l' α := by
        intro α
        have e1 := congrFun hy α
        have hD : 0 < ST.D α := Nat.pos_of_ne_zero (NeZero.ne _)
        have hlt : ∀ (a : ZMod (ST.h ^ 2)) (b : ZMod (ST.D α)), a.val * ST.D α + b.val < ST.D α * ST.h ^ 2 := by
          intro a b
          have h1 : (a.val + 1) * ST.D α ≤ ST.h ^ 2 * ST.D α := Nat.mul_le_mul_right _ a.val_lt
          have h2 := b.val_lt
          nlinarith
        rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hlt _ _), Nat.mod_eq_of_lt (hlt _ _)] at e1
        have aux_sym_2075 := congrArg (· / ST.D α) e1
        have aux_sym_3024 := congrArg (· % ST.D α) e1
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt (l α).val_lt, zero_add,
          Nat.add_comm, Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt (l' α).val_lt, zero_add] at aux_sym_2075
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (l α).val_lt,
          Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (l' α).val_lt] at aux_sym_3024
        have aux_sym_6589 := ZMod.val_injective _ aux_sym_2075
        exact ⟨add_right_cancel aux_sym_6589, ZMod.val_injective _ aux_sym_3024⟩
      exact Prod.ext rfl (Prod.ext (funext fun α => (key α).1) (Prod.ext rfl (funext fun α => (key α).2)))
    · simp only [AuxNs4477.AuxNs4832, Fintype.card_prod, Fintype.card_pi, ZMod.card]
      rw [Finset.prod_mul_distrib, Finset.prod_pow]
      ring
  have hf := aux_sym_1069.aux_lem_17925 hG (Equiv.ofBijective f hfb)
  exact ⟨aux_sym_1069.aux_sym_9113 hf, aux_sym_1069.aux_sym_9113 (aux_sym_1069.aux_sym_10511 hf)⟩

private theorem card_le_of_nnreal_lem_11 {sc₁ : AuxStruct286} {qq : σ → ℕ} [∀ α, NeZero (qq α)] {a : σ → ℕ → ℝ → ℝ≥0}
    (aux_sym_733 : ∀ α, w.AuxNs3805 sc₁ (qq α) (a α)) {s' : σ → ℝ≥0} {s₀ : ℝ≥0} (hs : ∀ α, s' α ≤ s₀) {z : ℝ}
    (hg : ∀ α, integralNnrealFinsetDef sc₁.n (a α) (a α) + 100 * sc₁.e * sc₁.T ≤ 2 * z) (Y : ∀ α, aux_sym_1797 → ZMod (qq α))
    (hY : AuxNs2909 fun ω α => Y α ω) : aux_sym_2804 (w.nnrealFinsetDef_6 aux_sym_733 s' Y) ≤ s₀ * √(2 * Fintype.card σ * z) := by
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

private theorem log_le_lem_771 (ST : AuxNs4477 w sc g S hi q J P s cS) (α : σ) : 1 ≤ Real.log (q α) := by
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have hP2 : (2 : ℝ) ≤ (P : ℕ) := by exact_mod_cast P.2.two_le
  have h_step_23650 : (1 : ℝ) ≤ ST.h := by
    have h_step_31637 : (1 : ℝ) ≤ sc.T ^ 40 := one_le_pow₀ (by linarith)
    exact h_step_31637.trans ST.fld_2143
  have hD1 : (1 : ℝ) ≤ ST.D α := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (ST.D α))
  have h_step_14497 : (100 : ℝ) ≤ sc.T ^ 41 := le_trans hT (le_self_pow₀ (by linarith) (by norm_num))
  have hq : (200 : ℝ) ≤ q α := by
    have := ST.fld_813 α
    have aux_sym_8200 : (2 : ℝ) * 1 * 1 * 100 ≤ (P : ℕ) * (ST.h : ℝ) * ST.D α * sc.T ^ 41 := by gcongr
    linarith
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

private theorem log_le_lem_351 (ST : AuxNs4477 w sc g S hi q J P s cS) (hf : ∀ α i, (S α).f i ≤ sc.n)
    (hs0 : ∀ α, 0 ≤ s α) (α : σ) (k : ℕ) :
    integralNnrealFinsetDef ST.aux_sym_5316.n (nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) P (s α) k)
        (nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) P (s α) k) + 100 * ST.aux_sym_5316.e * ST.aux_sym_5316.T ≤
      2 * Real.log (q α) := by
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have hspec := aux_le_lem_4223 sc.n g P (S α) (hi α) (hf α) (hs0 α) le_rfl k
  have hn : ST.aux_sym_5316.n = sc.n := ST.fld_1516.2.1
  have hg : integralNnrealFinsetDef ST.aux_sym_5316.n (nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) P (s α) k)
      (nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) P (s α) k) ≤ Real.log (q α) := by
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

private theorem card_le_of_log_lem_2 (ST : AuxNs4477 w sc g S hi q J P s cS) {z : ℝ}
    (hq : ∀ α, Real.log (q α) ≤ z) {G : aux_sym_1797 → ST.AuxNs4832} (hG : Loc G) :
    aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 G) ≤ 2 * √(Fintype.card σ * z) := by
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have hcard : (Fintype.card ST.AuxNs4832 : ℝ) ≤ ∏ α, (q α : ℝ) ^ 4 := by
    simp only [AuxNs4477.AuxNs4832, Fintype.card_prod, Fintype.card_pi, ZMod.card]
    push_cast
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun α _ => by positivity) fun α _ => ?_
    have h_step_26069 : (1 : ℝ) ≤ sc.T ^ 40 := one_le_pow₀ (by linarith)
    have h_step_14497 : (1 : ℝ) ≤ sc.T ^ 41 := one_le_pow₀ (by linarith)
    have hP1 : (1 : ℝ) ≤ (P : ℕ) := by exact_mod_cast P.2.one_lt.le
    have hD1 : (1 : ℝ) ≤ ST.D α := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (ST.D α))
    have aux_sym_8602 : (0 : ℝ) ≤ ST.h := Nat.cast_nonneg _
    have h_step_23455 : (0 : ℝ) ≤ ST.aux_sym_2186 α := Nat.cast_nonneg _
    have h_step_51167 : (ST.aux_sym_2186 α : ℝ) ≤ q α := by nlinarith [ST.fld_2897 α]
    have h_step_20393 : (ST.h : ℝ) * ST.D α ≤ q α := by
      have := ST.fld_813 α
      have hx : 0 ≤ (ST.h : ℝ) * ST.D α := by positivity
      have h1 : (ST.h : ℝ) * ST.D α ≤ (P : ℕ) * (ST.h : ℝ) * ST.D α * sc.T ^ 41 := by
        calc (ST.h : ℝ) * ST.D α = 1 * ((ST.h : ℝ) * ST.D α) * 1 := by ring
          _ ≤ (P : ℕ) * ((ST.h : ℝ) * ST.D α) * sc.T ^ 41 := by gcongr
          _ = _ := by ring
      linarith
    have hh : (ST.h : ℝ) ≤ q α := by nlinarith
    calc (ST.aux_sym_2186 α : ℝ) * ((ST.h : ℝ) ^ 2 * ((ST.h : ℝ) * ST.D α)) ≤ q α * ((q α : ℝ) ^ 2 * q α) := by
          gcongr
      _ = (q α : ℝ) ^ 4 := by ring
  have aux_sym_2439 : ∀ α, (0 : ℝ) < q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
  have hH : H G ≤ 4 * (Fintype.card σ * z) := by
    calc H G ≤ Real.log (Fintype.card ST.AuxNs4832) := log_card_le_lem_38 hG
      _ ≤ Real.log (∏ α, (q α : ℝ) ^ 4) :=
          Real.log_le_log (by exact_mod_cast Fintype.card_pos) hcard
      _ = ∑ α, 4 * Real.log (q α) := by
          rw [Real.log_prod fun α _ => (pow_pos (aux_sym_2439 α) 4).ne']
          simp [Real.log_pow]
      _ ≤ ∑ _α : σ, 4 * z := Finset.sum_le_sum fun α _ => by linarith [hq α]
      _ = 4 * (Fintype.card σ * z) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  have h2 : aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 G) ^ 2 ≤ 4 * (Fintype.card σ * z) := by rw [aux_eq_lem_12804 hG]; exact hH
  calc aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 G) = √(aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 G) ^ 2) := (Real.sqrt_sq (aux_sym_6881 _)).symm
    _ ≤ √(4 * (Fintype.card σ * z)) := Real.sqrt_le_sqrt h2
    _ = 2 * √(Fintype.card σ * z) := by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private theorem finset_card_le_of_log_lem {z : ℝ} {v : σ → ℕ} [∀ α, NeZero (v α)] (hq : ∀ α, Real.log (q α) ≤ z)
    (aux_sym_6589 : ∀ α, Real.log (v α) ≤ z) {s' : σ → ℝ≥0} {s₀ : ℝ≥0} (hs : ∀ α, s' α ≤ s₀) (A : aux_sym_279)
    {Γ : σ → Type} (F : ∀ α, ZMod (q α) × Fin (v α) → Γ α) (X : aux_sym_1797 → ∀ α, ZMod (q α))
    (Rx : aux_sym_1797 → ∀ α, Fin (v α)) (hU : AuxNs2909 (aux_sym_352 X Rx)) :
    aux_sym_2804 (aux_sym_4518 Finset.univ fun α => s' α • aux_sym_9505 A.toAuxStruct53 (fun ω => F α (X ω α, Rx ω α))) ≤
      s₀ * √(2 * Fintype.card σ * z) := by
  let Z : ∀ α, aux_sym_1797 → ZMod (q α) × Fin (v α) := fun α ω => (X ω α, Rx ω α)
  let e : ((∀ α, ZMod (q α)) × (∀ α, Fin (v α))) ≃ (∀ α, ZMod (q α) × Fin (v α)) :=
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
  have hc : ∀ α, (s' α • aux_sym_9505 A.toAuxStruct53 (fun ω => F α (X ω α, Rx ω α))).aux_sym_181 = 0 ∧
      aux_sym_34 (Z α) (s' α • aux_sym_9505 A.toAuxStruct53 (fun ω => F α (X ω α, Rx ω α))) := fun α => by
    have hm : (aux_sym_9505 A.toAuxStruct53 (fun ω => F α (X ω α, Rx ω α))).aux_sym_181 = 0 :=
      (A.toAuxStruct53.aux_eq_zero_lem_665 (aux_lem_15041 (h_step_51169 α))).1
    exact ⟨by rw [aux_sym_6440.aux_sym_1080, hm, mul_zero], (aux_lem_5172 _).1.smul _ _ ((aux_sym_9660 (h_step_51169 α)).mono (h_step_55675 α))⟩
  obtain ⟨-, hn, -⟩ := aux_sym_2044 hI hc hc
  have hper : ∀ α, aux_sym_2804 (s' α • aux_sym_9505 A.toAuxStruct53 (fun ω => F α (X ω α, Rx ω α))) ^ 2 ≤ (s₀ : ℝ) ^ 2 * (2 * z) := by
    intro α
    have h_step_6656 : H (fun ω => F α (X ω α, Rx ω α)) ≤ H (Z α) := aux_le_lem_9674 (hL α) (h_step_55675 α)
    have h_step_43708 : H (Z α) ≤ Real.log (Fintype.card (ZMod (q α) × Fin (v α))) := log_card_le_lem_38 (hL α)
    have aux_sym_2439 : (0 : ℝ) < q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
    have aux_sym_10642 : (0 : ℝ) < v α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (v α))
    have aux_sym_514 : Real.log (Fintype.card (ZMod (q α) × Fin (v α))) = Real.log (q α) + Real.log (v α) := by
      rw [Fintype.card_prod, ZMod.card, Fintype.card_fin, Nat.cast_mul, Real.log_mul aux_sym_2439.ne' aux_sym_10642.ne']
    have hs1 : (s' α : ℝ) ≤ s₀ := by exact_mod_cast hs α
    have aux_sym_4074 : (s' α : ℝ) ^ 2 ≤ (s₀ : ℝ) ^ 2 := pow_le_pow_left₀ (s' α).2 hs1 2
    have h_step_21811 : aux_sym_2804 (aux_sym_9505 A.toAuxStruct53 (fun ω => F α (X ω α, Rx ω α))) ^ 2 ≤ 2 * z := by
      rw [aux_eq_lem_12804 (h_step_51169 α)]; linarith [hq α, aux_sym_6589 α]
    rw [aux_eq_lem_14871, mul_pow]
    have h0 : 0 ≤ aux_sym_2804 (aux_sym_9505 A.toAuxStruct53 (fun ω => F α (X ω α, Rx ω α))) ^ 2 := sq_nonneg _
    calc (s' α : ℝ) ^ 2 * aux_sym_2804 (aux_sym_9505 A.toAuxStruct53 (fun ω => F α (X ω α, Rx ω α))) ^ 2
        ≤ (s₀ : ℝ) ^ 2 * aux_sym_2804 (aux_sym_9505 A.toAuxStruct53 (fun ω => F α (X ω α, Rx ω α))) ^ 2 :=
          mul_le_mul_of_nonneg_right aux_sym_4074 h0
      _ ≤ (s₀ : ℝ) ^ 2 * (2 * z) := mul_le_mul_of_nonneg_left h_step_21811 (sq_nonneg _)
  have h2 : aux_sym_2804 (aux_sym_4518 Finset.univ fun α => s' α • aux_sym_9505 A.toAuxStruct53 (fun ω => F α (X ω α, Rx ω α))) ^ 2 ≤
      (s₀ : ℝ) ^ 2 * (2 * Fintype.card σ * z) := by
    rw [hn]
    calc _ ≤ ∑ _α : σ, (s₀ : ℝ) ^ 2 * (2 * z) := Finset.sum_le_sum fun α _ => hper α
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  calc _ = √(aux_sym_2804 (aux_sym_4518 Finset.univ fun α => s' α • aux_sym_9505 A.toAuxStruct53 (fun ω => F α (X ω α, Rx ω α))) ^ 2) :=
        (Real.sqrt_sq (aux_sym_6881 _)).symm
    _ ≤ √((s₀ : ℝ) ^ 2 * (2 * Fintype.card σ * z)) := Real.sqrt_le_sqrt h2
    _ = s₀ * √(2 * Fintype.card σ * z) := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (NNReal.coe_nonneg s₀)]

theorem of_nnreal_lem_212 (ST : AuxNs4477 w sc g S hi q J P s cS) (s₀ : ℝ≥0) :
    Eqv (nnrealDef_171 ST s₀) ∧ ∀ G : aux_sym_1797 → ST.AuxNs4832, AuxNs2909 G → (nnrealDef_171 ST s₀ G).aux_sym_181 = 0 ∧ aux_sym_34 G (nnrealDef_171 ST s₀ G) := by
  refine ⟨fun aux_sym_8744 G hG => ?_, fun G hG => ?_⟩
  · obtain ⟨hu, hy⟩ := aux_lem_24835 ST hG
    have e1 := AuxNs1686.of_nnreal_lem_138 w ST.aux_sym_2264 (fun α => (s α).toNNReal) aux_sym_8744 (fun ω α => (G ω).1 α) hu
    have e2 := AuxNs1686.of_nnreal_lem_138 w ST.aux_sym_1681 (fun α => (s α).toNNReal) aux_sym_8744
      (fun ω α => zmodDef_16 ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α) hy
    simp only at e1 e2
    unfold nnrealDef_171
    rw [aux_sym_5795, aux_sym_5795, smul_comm aux_sym_8744 s₀, aux_sym_7913 aux_sym_8744 hG.1, e1, e2]
    rfl
  · obtain ⟨hu, hy⟩ := aux_lem_24835 ST hG
    refine ⟨?_, ?_⟩
    · unfold nnrealDef_171
      have hm : (aux_sym_9505 w.A.toAuxStruct53 G).aux_sym_181 = 0 := (w.A.toAuxStruct53.aux_eq_zero_lem_665 (aux_lem_15041 hG.1)).1
      rw [aux_sym_6440.aux_eq_lem_2289, aux_sym_6440.aux_eq_lem_2289, aux_sym_6440.aux_sym_1080, AuxNs1686.of_nnreal_lem_455 w _ _ hu, AuxNs1686.of_nnreal_lem_455 w _ _ hy, hm]
      simp
    · unfold nnrealDef_171
      have h1 : aux_sym_34 G (w.nnrealFinsetDef_6 ST.aux_sym_2264 (fun α => (s α).toNNReal) fun α ω => (G ω).1 α) :=
        (AuxNs1686.of_nnreal_lem_291 w ST.aux_sym_2264 _ hu).mono fun ω ω' h => by dsimp only; rw [h]
      have h2 : aux_sym_34 G (w.nnrealFinsetDef_6 ST.aux_sym_1681 (fun α => (s α).toNNReal) fun α ω =>
          zmodDef_16 ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α) :=
        (AuxNs1686.of_nnreal_lem_291 w ST.aux_sym_1681 _ hy).mono fun ω ω' h => by simp only [zmodDef_16, h]
      have h3 : aux_sym_34 G (s₀ • aux_sym_9505 w.A.toAuxStruct53 G) := (aux_lem_5172 G).1.smul _ _ (aux_sym_9660 hG.1)
      exact (aux_lem_5172 G).1.box _ ((aux_lem_5172 G).1.box _ h1 _ h2) _ h3

theorem le_of_log_nnreal_lem_3 (ST : AuxNs4477 w sc g S hi q J P s cS)
    (h_step_26655 : ∀ α, (S α).AuxNs1162 (hi α)) (hf : ∀ α i, (S α).f i ≤ sc.n) (hP : (P : ℝ) ≤ sc.T)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) (h_step_55897 : (s₀ : ℝ) ≤ g.β * sc.T) {z : ℝ} (hq : ∀ α, Real.log (q α) ≤ z)
    (hz : z ≤ sc.T) (X : ∀ α, aux_sym_1797 → ZMod (q α)) (hX : AuxNs2909 fun ω α => X α ω) :
    aux_sym_2804 (w.nnrealFinsetDef J X) ≤ 3 * sc.T := by
  have hI : AuxNs2970 X := (aux_iff_lem_1763.mp hX).2
  have hc : ∀ α, ((J α).Y (X α)).aux_sym_181 = 0 ∧ aux_sym_34 (X α) ((J α).Y (X α)) := fun α =>
    ⟨(J α).mean (X α) ((aux_iff_lem_1763.mp hX).1 α), (J α).fix (X α) ((aux_iff_lem_1763.mp hX).1 α)⟩
  obtain ⟨-, hn, -⟩ := aux_sym_2044 hI hc hc
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have hsq : aux_sym_2804 (w.nnrealFinsetDef J X) ^ 2 ≤ (3 * sc.T) ^ 2 := by
    unfold AuxNs1686.nnrealFinsetDef
    rw [hn]
    calc ∑ α, aux_sym_2804 ((J α).Y (X α)) ^ 2 ≤ ∑ _α : σ, 4 * sc.T := by
          refine Finset.sum_le_sum fun α _ => ?_
          have h := AuxNs1686.AuxNs3805.aux_sym_9458 w (J α) ((aux_iff_lem_1763.mp hX).1 α)
          have h0 := aux_sym_6881 ((J α).Y (X α))
          have h4 : (2 * √sc.T) ^ 2 = 4 * sc.T := by
            rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
          nlinarith
      _ = Fintype.card σ * (4 * sc.T) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ sc.T * (4 * sc.T) := by gcongr
      _ ≤ (3 * sc.T) ^ 2 := by nlinarith
  have h0 := aux_sym_6881 (w.nnrealFinsetDef J X)
  nlinarith

theorem card_le_of_log_nnreal_lem_2 (ST : AuxNs4477 w sc g S hi q J P s cS)
    (h_step_26655 : ∀ α, (S α).AuxNs1162 (hi α)) (hf : ∀ α i, (S α).f i ≤ sc.n) (hP : (P : ℝ) ≤ sc.T)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) (h_step_55897 : (s₀ : ℝ) ≤ g.β * sc.T) {z : ℝ} (hq : ∀ α, Real.log (q α) ≤ z)
    (hz : z ≤ sc.T) (U : ∀ α, aux_sym_1797 → ZMod (ST.aux_sym_2186 α)) (hU : AuxNs2909 fun ω α => U α ω)
    (Y : ∀ α, aux_sym_1797 → ZMod (ST.D α * ST.h ^ 2)) (hY : AuxNs2909 fun ω α => Y α ω) :
    aux_sym_2804 (w.nnrealFinsetDef_6 ST.aux_sym_2264 (fun α => (s α).toNNReal) U) ≤ s₀ * √(2 * Fintype.card σ * z) ∧
      aux_sym_2804 (w.nnrealFinsetDef_6 ST.aux_sym_1681 (fun α => (s α).toNNReal) Y) ≤ s₀ * √(2 * Fintype.card σ * z) := by
  have hβ := g.fld_2271
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have hs0 : ∀ α, 0 ≤ s α := fun α => by
    rcases hs α with h | ⟨h1, -⟩
    · rw [h]
    · exact le_trans (by positivity) h1
  have hs' : ∀ α, (s α).toNNReal ≤ s₀ := fun α => Real.toNNReal_le_iff_le_coe.mpr (hs₀ α)
  have hg : ∀ α (k : ℕ), integralNnrealFinsetDef ST.aux_sym_5316.n (nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) P (s α) k)
      (nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) P (s α) k) + 100 * ST.aux_sym_5316.e * ST.aux_sym_5316.T ≤ 2 * z := fun α k =>
    (log_le_lem_351 ST hf hs0 α k).trans (by linarith [hq α])
  exact ⟨card_le_of_nnreal_lem_11 ST.aux_sym_2264 hs' (fun α => hg α 0) U hU, card_le_of_nnreal_lem_11 ST.aux_sym_1681 hs' (fun α => hg α 1) Y hY⟩

theorem finset_card_le_of_log_lem_3 (ST : AuxNs4477 w sc g S hi q J P s cS)
    (h_step_26655 : ∀ α, (S α).AuxNs1162 (hi α)) (hf : ∀ α i, (S α).f i ≤ sc.n) (hP : (P : ℝ) ≤ sc.T)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) (h_step_55897 : (s₀ : ℝ) ≤ g.β * sc.T) {z : ℝ} (hq : ∀ α, Real.log (q α) ≤ z)
    (hz : z ≤ sc.T) (Ω : σ → ℕ) (h_step_12600 : ∀ α, 1 ≤ Ω α) {v : σ → ℕ} [∀ α, NeZero (v α)]
    (aux_sym_6589 : ∀ α, Real.log (v α) ≤ z) (X : aux_sym_1797 → ∀ α, ZMod (q α)) (Rx : aux_sym_1797 → ∀ α, Fin (v α)) (G : aux_sym_1797 → ST.AuxNs4832)
    (hU : AuxNs2909 (aux_sym_352 (aux_sym_352 X Rx) G)) :
    aux_sym_2804 ((aux_sym_4518 Finset.univ fun α => (s α).toNNReal • aux_sym_9505 w.A.toAuxStruct53
              (fun ω => (((X ω α).val : ZMod (P : ℕ)), (X ω α).val / Ω α, Rx ω α))) ⊞₂ nnrealDef_171 ST s₀ G) ≤ 10 * s₀ * √(Fintype.card σ * z) ∧
      aux_sym_2804 (nnrealDef_171 ST s₀ G) ≤ 10 * s₀ * √(Fintype.card σ * z) := by
  have hG : AuxNs2909 G := aux_sym_1069.aux_sym_10511 hU
  have hXR : AuxNs2909 (aux_sym_352 X Rx) := aux_sym_1069.aux_sym_9113 hU
  obtain ⟨hu, hy⟩ := aux_lem_24835 ST hG
  obtain ⟨ha, hb⟩ := card_le_of_log_nnreal_lem_2 ST h_step_26655 hf hP hσ hs hs₀ h_step_55897 hq hz (fun α ω => (G ω).1 α) hu
    (fun α ω => zmodDef_16 ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α) hy
  have hF := card_le_of_log_lem_2 ST hq hG.1
  have hs' : ∀ α, (s α).toNNReal ≤ s₀ := fun α => Real.toNNReal_le_iff_le_coe.mpr (hs₀ α)
  have hB := finset_card_le_of_log_lem hq aux_sym_6589 hs' w.A
    (fun α p => (((p.1.val : ℕ) : ZMod (P : ℕ)), p.1.val / Ω α, p.2)) X Rx hXR
  have hr0 : 0 ≤ √(Fintype.card σ * z) := Real.sqrt_nonneg _
  have h2 : √(2 * Fintype.card σ * z) = √2 * √(Fintype.card σ * z) := by
    rw [mul_assoc, Real.sqrt_mul (by norm_num)]
  have h_step_49918 : √2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have h_step_37392 : (0 : ℝ) ≤ s₀ := s₀.2
  have hk : (s₀ : ℝ) * √2 * √(Fintype.card σ * z) ≤ (s₀ : ℝ) * (3 / 2) * √(Fintype.card σ * z) := by
    gcongr
  have hR : aux_sym_2804 (nnrealDef_171 ST s₀ G) ≤ 4 * s₀ * √(Fintype.card σ * z) + 2 * s₀ * √(Fintype.card σ * z) := by
    unfold nnrealDef_171
    have e1 := aux_le_lem_1798
      (w.nnrealFinsetDef_6 ST.aux_sym_2264 (fun α => (s α).toNNReal) (fun α ω => (G ω).1 α) ⊞₂ w.nnrealFinsetDef_6 ST.aux_sym_1681 (fun α => (s α).toNNReal)
        (fun α ω => zmodDef_16 ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α))
      (s₀ • aux_sym_9505 w.A.toAuxStruct53 G)
    have e2 := aux_le_lem_1798 (w.nnrealFinsetDef_6 ST.aux_sym_2264 (fun α => (s α).toNNReal) (fun α ω => (G ω).1 α))
      (w.nnrealFinsetDef_6 ST.aux_sym_1681 (fun α => (s α).toNNReal)
        (fun α ω => zmodDef_16 ST (fun ω => (G ω).2.1) (fun ω => (G ω).2.2.1) (fun ω => (G ω).2.2.2) ω α))
    rw [aux_eq_lem_14871] at e1
    rw [h2] at ha hb
    have aux_sym_7858 : (s₀ : ℝ) * aux_sym_2804 (aux_sym_9505 w.A.toAuxStruct53 G) ≤ s₀ * (2 * √(Fintype.card σ * z)) :=
      mul_le_mul_of_nonneg_left hF h_step_37392
    nlinarith
  have hsr : 0 ≤ (s₀ : ℝ) * √(Fintype.card σ * z) := mul_nonneg h_step_37392 hr0
  refine ⟨?_, by linarith⟩
  rw [h2] at hB
  have aux_sym_755 := aux_le_lem_1798 (aux_sym_4518 Finset.univ fun α => (s α).toNNReal • aux_sym_9505 w.A.toAuxStruct53
    (fun ω => (((X ω α).val : ZMod (P : ℕ)), (X ω α).val / Ω α, Rx ω α))) (nnrealDef_171 ST s₀ G)
  linarith

end aux_sym_9833
