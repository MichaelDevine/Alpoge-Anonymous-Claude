module
public import Proofs.Galois.GaloisNumberFieldAlgHom44
public import Proofs.Measure.MeasureGaloisNumberField273
public import Proofs.Measure.MeasurableMeasureGalois14
public import Proofs.Measure.MeasureIntegralGalois4
import Proofs.Measure.MeasureGaloisNumberFieldNonempty5
import Proofs.Measure.MeasureGaloisNumberFieldDefs12
import Proofs.Measure.MeasureGaloisNumberFieldLe418
import Proofs.Measure.MeasurableMeasureIntegrableEq59
import Proofs.Galois.GaloisNumberFieldAlgHom42
import Proofs.NumberField.NumberFieldEq6
import Proofs.Galois.GaloisNumberFieldAlgHom39
import Proofs.Galois.GaloisNumberFieldIdealEqZero2
import Proofs.General.AuxLeLemmas186
import Proofs.General.AuxLeLemmas190
import Proofs.General.LogLe57
import Proofs.General.AuxLeLemmas207
import Proofs.NumberField.NumberFieldLogLe11
import Proofs.Measure.MeasurableExpNnreal2
import Proofs.Finset.LogFinsetLe4
import Proofs.Measure.MeasurableMeasureFinsetLe2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
theorem aux_le_lem_4564 (hH : expNnrealDef_4 L) (c₁ : ℕ) : ∃ c : ℕ, ∀ (w : AuxNs1686 L) (sc : AuxStruct286) (g : aux_sym_6503), w.AuxNs3444 c sc g →
    ∀ (p₀ : aux_sym_360 L), ((p₀.1.P : ℕ) ∈ aux_sym_9833.primeDef_167 L) → ((p₀.1.P : ℕ) : ℝ) ≤ sc.T →
    ∀ (R : ℕ) (τ₀ τ₁ : L ≃ₐ[ℚ] L), R ≤ sc.n + 1 → 0 < R →
    ∀ (C : AuxNs423 g sc.n R τ₀ τ₁ (((p₀.1.P : ℕ) : ℝ) * (1 - 1 / sc.T))),
    ∀ (N₀ u : ℕ), 1 ≤ N₀ → Nat.Coprime N₀ (p₀.1.P : ℕ) →
      sc.T ^ c * ((p₀.1.P : ℕ) : ℝ) ^ ((R : ℝ) / (Fintype.card w.D : ℝ)) ≤ (u : ℝ) →
      sc.Y ^ sc.n * (g.β * sc.T) ^ (c * (sc.n + 2)) ≤ ((N₀ * u : ℕ) : ℝ) →
      (Fintype.card w.D : ℝ) * Real.log ((N₀ * u : ℕ) : ℝ) ≤ sc.T →
    ∃ (sc' : AuxStruct286) (G : AuxNs6046 (w.aux_decl_33 1) w.aux_sym_9065) (hR : G.n = R) (G₀ e₀ ε₀ κ : ℝ)
      (aux_sym_6957 : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.AuxStruct96 sc'.ω τ' (G.aux_sym_10933 k) sc'.n (C.S r τ').aux_sym_3831 G₀ G₀ e₀ sc'.τ ε₀)
      (aux_sym_5531 : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.AuxStruct96 sc'.ω τ' (G.M k) sc'.n (C.S r τ').aux_sym_3831 G₀ G₀ e₀ sc'.τ ε₀),
      G.AuxNs1035 w c₁ sc' g p₀ τ₀ τ₁ G₀ e₀ ε₀ ∧ G.q₀ = p₀.1.P ∧
      G.M 0 ≤ N₀ * u ∧
      (Fintype.card w.D : ℝ) * (((N₀ * u : ℕ) : ℝ) - G.M 0) ≤ sc'.τ / 4 * ((N₀ * u : ℕ) : ℝ) ∧
      (∃ A : ℝ, 0 ≤ A ∧ (Ideal.absNorm (Ideal.span {G.aux_sym_246, (G.S : 𝓞 L)}) : ℝ) ≤ A ^ Fintype.card w.D ∧
        (G.N : ℝ) * w.aux_sym_9065 ^ 2 * A * N₀ * sc.T ^ 40 ≤ G.M 0) ∧
      sc'.T = sc.T ^ 20 ∧ sc.T ^ 8 ≤ (G.N : ℝ) ∧ (G.N : ℝ) ≤ 2 * sc.T ^ 8 ∧ sc.T ^ 20 ≤ g.β ∧
      sc'.e ≤ (sc'.T ^ 2)⁻¹ ∧ 0 ≤ κ ∧ 16 * (G.n : ℝ) * (Fintype.card w.D : ℝ) * κ * sc.T ≤ 1 ∧
      100 * (Fintype.card w.D : ℝ) ^ 2 * sc'.e * √sc'.T ≤ 1 / (4 * sc.T) ∧ sc'.τ ≤ (sc.T ^ 40)⁻¹ ∧
      sc'.ω = sc.ω ∧ sc'.n = sc.n ∧ sc'.lo = sc.lo ∧ sc'.Y = sc.Y ∧ sc.T ≤ sc'.T ∧ sc.e ≤ sc'.e ∧ sc.G ≤ sc'.G ∧
      sc'.τ ≤ sc.τ ∧ 10 * (Fintype.card w.D : ℝ) * sc'.Y ^ sc'.n ≤ sc'.τ * (G.M 0 : ℝ) ∧
      (∀ r k τ' (X : aux_sym_1797 → aux_sym_8728 w.D (G.aux_sym_10933 k)), AuxNs2909 X → aux_sym_2804 ((aux_sym_6957 r k τ').Y X) ≤ 2 * √sc.T) ∧
      (∀ (Γ : Type) (Z : aux_sym_1797 → Γ), Loc Z → H Z ≤ sc.T → ∀ r k τ' (X : aux_sym_1797 → aux_sym_8728 w.D (G.M k)), AuxNs2909 X →
        -κ ≤ aux_sym_6129 (aux_sym_9505 w.W Z) ((aux_sym_5531 r k τ').Y X)) ∧
      ∃ J' : w.AuxNs3532 sc' (G.M 0) (fun τ' => (C.S R τ').aux_sym_3831), ∀ τ', (J' τ').Y = (aux_sym_5531 G.n 0 τ').Y := by
  obtain ⟨cH, hF⟩ := nnreal_le_lem_34 L hH
  obtain ⟨aux_sym_2428, h_step_10688⟩ : ∃ aux_sym_2428, aux_sym_2428 = c₁ + 2 := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = 20 * aux_sym_2428 + 5 := ⟨_, rfl⟩
  obtain ⟨aH, h_step_52633⟩ : ∃ aH, aH = a * cH := ⟨_, rfl⟩
  obtain ⟨aux_sym_4684, h_step_12493⟩ : ∃ aux_sym_4684, aux_sym_4684 = aH + a + 200 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = 1000 * (aux_sym_4684 + aH + 2 * a + aux_sym_2428 + 10) + 120 * (c₁ + aH) + 80 := ⟨_, rfl⟩
  refine ⟨c, ?_⟩
  intro w sc g hR p₀ hsplit hq₀ R τ₀ τ₁ h_step_11261 h_step_12408 AuxStruct76 N₀ u hN₀ hcop hu aux_sym_903 aux_sym_5417
  obtain ⟨⟨⟨he, h_step_37521⟩, hK, h_step_27655, h_step_49283, hlo, hΛ, h_step_50465, h_step_12496, h_step_33477⟩, -, h_step_33459, h_step_49661⟩ := hR
  have h_step_49552 : 100 ≤ sc.T := sc.aux_sym_5686
  have aux_sym_9572 : 1 ≤ sc.T := by linarith
  have aux_sym_4786 : 0 < sc.T := by linarith
  have h_step_10953 : 1 ≤ g.β := (one_le_pow₀ aux_sym_9572).trans h_step_49283
  have h_step_45916 : 0 < g.β := by linarith
  have h_step_45884 : 1 ≤ g.β * sc.T := by nlinarith
  have h_step_17555 : ∀ m, m ≤ c → sc.T ^ m ≤ g.β := fun m hm => (pow_le_pow_right₀ aux_sym_9572 hm).trans h_step_49283
  have h_step_30913 : ∀ m, m ≤ c → (g.β * sc.T) ^ m ≤ (g.β * sc.T) ^ c := fun m hm => pow_le_pow_right₀ h_step_45884 hm
  have h_step_54713 := AuxNs617.aux_le_lem_2013 sc
  have h_step_40752 : 1 ≤ sc.Y := by linarith [h_step_54713.2]
  have h_step_29166 : (sc.n : ℝ) ≤ sc.T := AuxNs617.aux_le_lem_10431 sc
  have h_step_31216 : sc.T ≤ sc.T ^ a := le_self_pow₀ aux_sym_9572 (by omega)
  have h_step_44386 : sc.T ≤ sc.T ^ 20 := le_self_pow₀ aux_sym_9572 (by norm_num)
  have h_step_25931 : 1 ≤ sc.T ^ 20 := aux_sym_9572.trans h_step_44386
  have h_step_25479 := w.fld_2853.of_galois_number_field_lem_11 1
  have h_step_18879 : 1 ≤ w.aux_sym_9065 := h_step_25479.one_le
  have h_step_45000 : w.aux_sym_9065 ≤ sc.T := (le_self_pow₀ h_step_18879 (by norm_num : (10 : ℕ) ≠ 0)).trans h_step_49661
  have aux_sym_1538 : (1 : ℝ) ≤ (Fintype.card w.D : ℝ) := by
    have : 0 < Fintype.card w.D := Fintype.card_pos_iff.2 (w.aux_decl_33 1).index_nonempty
    exact_mod_cast this
  have h_step_53920 : (Fintype.card w.D : ℝ) ≤ sc.T := h_step_25479.card_le.trans h_step_45000
  have aux_sym_1386 : (1 : ℝ) ≤ ((p₀.1.P : ℕ) : ℝ) := by exact_mod_cast (p₀.1.P).2.one_lt.le
  have hRT : (R : ℝ) ≤ sc.T + 1 := by
    have : (R : ℝ) ≤ (sc.n : ℝ) + 1 := by exact_mod_cast h_step_11261
    linarith
  obtain ⟨π, h_step_16899, h_step_21499, h_step_7303⟩ := AuxNs617.number_field_ideal_eq_zero_of_alg_hom_lem w p₀ hsplit R h_step_12408 τ₀ τ₁
  have h_step_13560 : 1 ≤ w.aux_sym_9065 ^ 2 * ((p₀.1.P : ℕ) : ℝ) ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ h_step_18879) (one_le_pow₀ aux_sym_1386)
  have hV1 : 1 ≤ w.aux_sym_9065 ^ 4 * (w.aux_sym_9065 ^ 2 * ((p₀.1.P : ℕ) : ℝ) ^ 2) :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ h_step_18879) h_step_13560
  have h_step_21241 : 1 ≤ 8 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β := by
    have : (1 : ℝ) ≤ 8 * ((R : ℝ) + 1) := by linarith
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le this aux_sym_1538) h_step_10953
  have h_step_39800 : 1 ≤ (sc.T ^ 20) ^ (c₁ + aH) := one_le_pow₀ h_step_25931
  have hX1 : 1 ≤ (sc.T ^ 20) ^ (c₁ + aH) * (w.aux_sym_9065 ^ 4 * (w.aux_sym_9065 ^ 2 * ((p₀.1.P : ℕ) : ℝ) ^ 2)) *
      (8 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h_step_39800 hV1) h_step_21241
  have h_step_37731 := AuxNs617.aux_le_lem_4016 (T := sc.T) (β := g.β) (Y := sc.Y) (aux_sym_9065 := w.aux_sym_9065)
    (q := ((p₀.1.P : ℕ) : ℝ)) (d := (Fintype.card w.D : ℝ)) (M := ((N₀ * u : ℕ) : ℝ)) (n := sc.n) (R := R)
    (c₁ := c₁ + aH) (c := c) h_step_49552 h_step_10953 h_step_40752 h_step_18879 h_step_45000 aux_sym_1386 hq₀ aux_sym_1538 h_step_53920 h_step_11261 h_step_29166 (by omega) aux_sym_903
  obtain ⟨e, R', B₀, he1, h_step_28969, h_step_28943, hdvd, h_step_45997, huX, h_step_25255, h_step_12375, hSB, aux_sym_3898⟩ :=
    AuxNs617.aux_le_lem_3029 p₀.1.P (R := R) (T := sc.T) (d := (Fintype.card w.D : ℝ)) (β := g.β)
      (M := N₀ * u) h_step_12408 aux_sym_9572 hq₀ hX1 (by positivity) hV1 aux_sym_1538 h_step_10953 h_step_37731
  have : NeZero B₀ := ⟨h_step_28943.ne'⟩
  have : NeZero R' := ⟨h_step_28969.ne'⟩
  have h_step_22935 : w.aux_sym_9065 ^ 4 * (w.aux_sym_9065 ^ 2 * ((p₀.1.P : ℕ) : ℝ) ^ 2) ≤ (((p₀.1.P : ℕ) ^ e : ℕ) : ℝ) := by
    refine le_trans ?_ h_step_45997
    calc w.aux_sym_9065 ^ 4 * (w.aux_sym_9065 ^ 2 * ((p₀.1.P : ℕ) : ℝ) ^ 2)
        = 1 * (w.aux_sym_9065 ^ 4 * (w.aux_sym_9065 ^ 2 * ((p₀.1.P : ℕ) : ℝ) ^ 2)) * 1 := by ring
      _ ≤ _ := by gcongr
  obtain ⟨G, h_step_17067, h_step_23409, h_step_49339, h_step_27925, h_step_16681, h_step_54421, h_step_15134, hGH, -⟩ :=
    aux_sym_9833.Field.AuxNs6046.aux_lem_9289 (b := w.aux_decl_33 1) (c := w.aux_sym_9065) p₀.1.P e R ⌈sc.T ^ 8⌉₊ B₀ R' π
      (w.aux_sym_9065 ^ 2 * ((p₀.1.P : ℕ) : ℝ) ^ 2) h_step_25479 he1 h_step_13560 h_step_16899 h_step_22935 h_step_12375 hdvd (fun _ : aux_sym_1797 => ()) (AuxNs325.aux_lem_10750 ())
  have h_step_39007 : 1 ≤ G.n := h_step_49339 ▸ h_step_12408
  have h_step_46921 : G.M 0 = (p₀.1.P : ℕ) ^ (2 * e * R) * B₀ := by
    simp only [AuxNs6046.M, h_step_17067, h_step_23409, h_step_49339, h_step_16681, Nat.sub_zero]
  have h_step_50915 : G.aux_sym_447 = (p₀.1.P : ℕ) ^ (2 * e * R) * R' := by
    simp only [AuxNs6046.aux_sym_447, h_step_17067, h_step_23409, h_step_49339, h_step_54421]
  have h_step_12480 : ((G.u : ℕ) : ℝ) = (((p₀.1.P : ℕ) ^ e : ℕ) : ℝ) := by
    simp only [AuxNs6046.u, h_step_17067, h_step_23409]
  have h_step_16631 : G.M 0 ≤ N₀ * u := h_step_46921 ▸ hSB
  have h_step_42529 : ∀ k, G.aux_sym_10933 k ≤ G.M 0 := AuxNs617.aux_le_lem_10321 G h_step_39007
  have h_step_44817 : ∀ k, G.M k ≤ G.M 0 := AuxNs617.aux_le_lem_1906 G
  have h_step_13548 : ∀ k, G.B₀ ≤ G.aux_sym_10933 k := fun k => Nat.le_mul_of_pos_left _ (pow_pos G.q₀.2.pos _)
  have h_step_25685 : ∀ k, G.B₀ ≤ G.M k := fun k => Nat.le_mul_of_pos_left _ (pow_pos G.q₀.2.pos _)
  have h_step_36557 : ((G.M 0 : ℕ) : ℝ) = (((p₀.1.P : ℕ) ^ (2 * e * R) * B₀ : ℕ) : ℝ) := by rw [h_step_46921]
  have h_step_24109 : 4 * (Fintype.card w.D : ℝ) * g.β * (((N₀ * u : ℕ) : ℝ) - ((G.M 0 : ℕ) : ℝ)) ≤
      ((N₀ * u : ℕ) : ℝ) := by rw [h_step_36557]; exact aux_sym_3898
  have h_step_28458 : ((G.M 0 : ℕ) : ℝ) ≤ ((N₀ * u : ℕ) : ℝ) := by exact_mod_cast h_step_16631
  have h_step_21916 : ((N₀ * u : ℕ) : ℝ) ≤ 2 * ((G.M 0 : ℕ) : ℝ) := by
    have h4 : (4 : ℝ) ≤ 4 * (Fintype.card w.D : ℝ) * g.β := by
      have := one_le_mul_of_one_le_of_one_le aux_sym_1538 h_step_10953
      linarith only [this]
    have h5 : 0 ≤ ((N₀ * u : ℕ) : ℝ) - ((G.M 0 : ℕ) : ℝ) := by linarith only [h_step_28458]
    have aux_sym_10106 := mul_le_mul_of_nonneg_right h4 h5
    have h7 : (0 : ℝ) ≤ ((G.M 0 : ℕ) : ℝ) := by positivity
    linarith only [aux_sym_10106, h_step_24109, h7]
  have hQR : (((p₀.1.P : ℕ) ^ (2 * e * R) * R' : ℕ) : ℝ) = ((G.aux_sym_447 : ℕ) : ℝ) := by rw [h_step_50915]
  have h_step_27067 : ((G.aux_sym_447 : ℕ) : ℝ) ≤ ((G.B₀ : ℕ) : ℝ) := by
    rw [← hQR, h_step_16681]
    have h0 : (0 : ℝ) ≤ (((p₀.1.P : ℕ) ^ (2 * e * R) * R' : ℕ) : ℝ) := by positivity
    exact le_trans (le_mul_of_one_le_left h0 hV1) h_step_12375
  have h_step_1838 : 32 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β * sc.Y ^ sc.n *
      (g.β * sc.T ^ 20) ^ (c₁ + aH) ≤ ((G.aux_sym_447 : ℕ) : ℝ) := hQR ▸ h_step_25255
  have h_step_27086 : 1 ≤ g.β * sc.T ^ 20 := one_le_mul_of_one_le_of_one_le h_step_10953 h_step_25931
  have h32 : 1 ≤ 32 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β := by
    have : (1 : ℝ) ≤ 32 * ((R : ℝ) + 1) := by linarith
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le this aux_sym_1538) h_step_10953
  have h_step_23350 : 0 ≤ sc.Y ^ sc.n := by positivity
  have h_step_38526 : sc.Y ^ sc.n * (g.β * sc.T ^ a) ^ cH ≤ ((G.B₀ : ℕ) : ℝ) := by
    have h1 : g.β * sc.T ^ a ≤ (g.β * sc.T ^ 20) ^ a := by
      rw [mul_pow, ← pow_mul]
      exact mul_le_mul (le_self_pow₀ h_step_10953 (by omega)) (pow_le_pow_right₀ aux_sym_9572 (by omega)) (by positivity)
        (by positivity)
    have h2 : (g.β * sc.T ^ a) ^ cH ≤ (g.β * sc.T ^ 20) ^ (c₁ + aH) := by
      calc (g.β * sc.T ^ a) ^ cH ≤ ((g.β * sc.T ^ 20) ^ a) ^ cH := by gcongr
        _ = (g.β * sc.T ^ 20) ^ aH := by rw [← pow_mul, h_step_52633]
        _ ≤ (g.β * sc.T ^ 20) ^ (c₁ + aH) := pow_le_pow_right₀ h_step_27086 (by omega)
    calc sc.Y ^ sc.n * (g.β * sc.T ^ a) ^ cH ≤ sc.Y ^ sc.n * (g.β * sc.T ^ 20) ^ (c₁ + aH) := by gcongr
      _ = 1 * (sc.Y ^ sc.n * (g.β * sc.T ^ 20) ^ (c₁ + aH)) := by ring
      _ ≤ (32 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β) * (sc.Y ^ sc.n * (g.β * sc.T ^ 20) ^ (c₁ + aH)) := by
          gcongr
      _ = _ := by ring
      _ ≤ _ := h_step_1838.trans h_step_27067
  have h_step_51285 : ∀ q : ℕ, G.B₀ ≤ q → q ≤ G.M 0 →
      sc.Y ^ sc.n * (g.β * sc.T ^ a) ^ cH ≤ (q : ℝ) ∧ (Fintype.card w.D : ℝ) * Real.log q ≤ sc.T := by
    intro q h1 h2
    have aux_sym_2439 : (0 : ℝ) < q := by
      have : 0 < q := lt_of_lt_of_le G.aux_lt_lem_1205 h1
      exact_mod_cast this
    refine ⟨h_step_38526.trans (by exact_mod_cast h1), ?_⟩
    have h3 : (q : ℝ) ≤ ((N₀ * u : ℕ) : ℝ) := by
      have : q ≤ N₀ * u := h2.trans h_step_16631
      exact_mod_cast this
    have h4 := Real.log_le_log aux_sym_2439 h3
    have h5 : 0 ≤ (Fintype.card w.D : ℝ) := by positivity
    exact (mul_le_mul_of_nonneg_left h4 h5).trans aux_sym_5417
  have h_step_831 : g.β * sc.T ^ a ≤ (g.β * sc.T) ^ a := AuxNs617.aux_le_lem_5976 h_step_10953 aux_sym_4786.le (by omega)
  have h_step_5332 : 1 ≤ g.β * sc.T ^ a := one_le_mul_of_one_le_of_one_le h_step_10953 (aux_sym_9572.trans h_step_31216)
  obtain ⟨h_step_25570, h_step_37542, h_step_23131, h_step_41589, h_step_325⟩ := AuxNs617.aux_le_lem_5637 (a := a) (cH := cH) (aH := aH) (c := c)
    h_step_49552 h_step_49283 hΛ h_step_52633 (by omega) (by omega) (by omega)
  let aux_sym_7801 : AuxStruct286 := ⟨sc.ω, sc.n, sc.T, (sc.T ^ a)⁻¹, g.β⁻¹, (g.β * sc.T ^ a) ^ (cH + 1), sc.lo, sc.Y,
    sc.aux_sym_7862, sc.aux_sym_1418, sc.log_fld_46, sc.aux_sym_5686, h_step_25570, by positivity, h_step_37542, by positivity, h_step_23131, h_step_41589⟩
  have hee : sc.e ≤ (sc.T ^ (20 * aux_sym_2428))⁻¹ :=
    he.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 (by omega)))
  obtain ⟨h_step_1159, h_step_28225, h_step_41989, h_step_25941⟩ := AuxNs617.aux_le_lem_8324 (G := sc.G) (e := sc.e) (aux_sym_2428 := aux_sym_2428) (aux_sym_4684 := aux_sym_4684)
    (c := c) h_step_49552 h_step_49283 hΛ sc.aux_sym_10381 sc.aux_sym_1729 sc.fld_1990 hee (by omega) (by omega) (by omega) (by omega)
  let sc' : AuxStruct286 := ⟨sc.ω, sc.n, sc.T ^ 20, (sc.T ^ (20 * aux_sym_2428))⁻¹, g.β⁻¹, max sc.G ((g.β * sc.T) ^ aux_sym_4684), sc.lo,
    sc.Y, sc.aux_sym_7862, sc.aux_sym_1418, sc.log_fld_46.trans h_step_44386, sc.aux_sym_5686.trans h_step_44386, h_step_1159, by positivity, h_step_28225, by positivity,
    h_step_41989, h_step_25941⟩
  have h_step_12175 : (sc.T ^ a) ^ cH ≤ sc.T ^ c := by
    rw [← pow_mul, ← h_step_52633]; exact pow_le_pow_right₀ aux_sym_9572 (by omega)
  have h_step_36235 : w.AuxNs5751 cH aux_sym_7801 g (sc.T ^ a) := by
    have h_step_66 : (g.β * sc.T ^ a) ^ cH ≤ (g.β * sc.T) ^ c := by
      calc (g.β * sc.T ^ a) ^ cH ≤ ((g.β * sc.T) ^ a) ^ cH := by gcongr
        _ = (g.β * sc.T) ^ aH := by rw [← pow_mul, h_step_52633]
        _ ≤ (g.β * sc.T) ^ c := h_step_30913 _ (by omega)
    exact ⟨⟨hK.trans h_step_31216, h_step_27655.trans h_step_31216, h_step_12175.trans h_step_49283, h_step_66.trans hlo, h_step_66.trans hΛ, h_step_50465,
      AuxNs617.aux_lem_20532 h_step_12496 (inv_anti₀ (by positivity) h_step_12175), h_step_33477⟩,
      AuxNs1686.AuxNs1736.mono w (inv_anti₀ (by positivity) h_step_12175) h_step_33459, h_step_49661.trans h_step_31216⟩
  have aux_sym_5952 : ∀ (q : ℕ) [NeZero q] (τ' : L ≃ₐ[ℚ] L) (r : ℕ), sc.Y ^ sc.n * (g.β * sc.T ^ a) ^ cH ≤ (q : ℝ) →
      (Fintype.card w.D : ℝ) * Real.log q ≤ sc.T → Nonempty (w.AuxNs3805 aux_sym_7801 τ' q (AuxStruct76.S r τ').aux_sym_3831) := by
    intro q _ τ' r h1 h2
    exact hF w τ' aux_sym_7801 g (sc.T ^ a) h_step_31216 le_rfl h_step_36235 (pow_le_pow_right₀ h_step_5332 (by omega))
      (inv_anti₀ (by positivity) (h_step_12175.trans h_step_49283)) le_rfl _ q (AuxNs38.aux_lem_32991 _ (AuxStruct76.aux_sym_1246 r τ'))
      (AuxNs38.aux_lem_25197 _) (AuxNs38.aux_le_lem_2961 _) h1 h2
  have h_step_35146 : ∀ k, sc.Y ^ sc.n * (g.β * sc.T ^ a) ^ cH ≤ ((G.aux_sym_10933 k : ℕ) : ℝ) ∧
      (Fintype.card w.D : ℝ) * Real.log (G.aux_sym_10933 k : ℕ) ≤ sc.T := fun k => h_step_51285 _ (h_step_13548 k) (h_step_42529 k)
  have hMk : ∀ k, sc.Y ^ sc.n * (g.β * sc.T ^ a) ^ cH ≤ ((G.M k : ℕ) : ℝ) ∧
      (Fintype.card w.D : ℝ) * Real.log (G.M k : ℕ) ≤ sc.T := fun k => h_step_51285 _ (h_step_25685 k) (h_step_44817 k)
  let aux_sym_6957 : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.AuxStruct96 sc'.ω τ' (G.aux_sym_10933 k) sc'.n (AuxStruct76.S r τ').aux_sym_3831
      ((g.β * sc.T ^ a) ^ (cH + 1)) ((g.β * sc.T ^ a) ^ (cH + 1)) (sc.T ^ a)⁻¹ sc'.τ (sc.T ^ a)⁻¹ :=
    fun r k τ' => (Classical.choice (aux_sym_5952 (G.aux_sym_10933 k) τ' r (h_step_35146 k).1 (h_step_35146 k).2)).toAuxStruct96
  let aux_sym_5531 : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.AuxStruct96 sc'.ω τ' (G.M k) sc'.n (AuxStruct76.S r τ').aux_sym_3831
      ((g.β * sc.T ^ a) ^ (cH + 1)) ((g.β * sc.T ^ a) ^ (cH + 1)) (sc.T ^ a)⁻¹ sc'.τ (sc.T ^ a)⁻¹ :=
    fun r k τ' => (Classical.choice (aux_sym_5952 (G.M k) τ' r (hMk k).1 (hMk k).2)).toAuxStruct96
  have h_step_22808 : g.β ≠ 0 := h_step_45916.ne'
  obtain ⟨aux_sym_4281, aux_sym_7495, h_step_38702, h_step_1912, h_step_52611, h_step_30084, h_step_51595, h_step_376, h_step_41841, h_step_28199⟩ :=
    AuxNs617.log_le_lem_499 (T := sc.T) (β := g.β) (Y := sc.Y) (d := (Fintype.card w.D : ℝ)) (aux_sym_9065 := w.aux_sym_9065)
      (n := sc.n) (R := R) (a := a) (cH := cH) (aH := aH) (aux_sym_4684 := aux_sym_4684) (aux_sym_2428 := aux_sym_2428) (c := c) h_step_49552 h_step_10953 aux_sym_1538 h_step_53920 h_step_18879
      h_step_45000 h_step_12408 hRT h_step_40752 (hlo.trans h_step_54713.1) sc.aux_sym_1418 sc.log_fld_46 ha h_step_52633 h_step_12493 (by omega) (by omega)
  have h_step_15303 : (sc.T ^ 20) ^ c₁ ≤ sc.T ^ c := by rw [← pow_mul]; exact pow_le_pow_right₀ aux_sym_9572 (by omega)
  have h_step_5127 : (g.β * sc.T ^ 20) ^ c₁ ≤ (g.β * sc.T) ^ c := by
    calc (g.β * sc.T ^ 20) ^ c₁ ≤ ((g.β * sc.T) ^ 20) ^ c₁ := by
          gcongr; exact AuxNs617.aux_le_lem_5976 h_step_10953 aux_sym_4786.le (by norm_num)
      _ = (g.β * sc.T) ^ (20 * c₁) := by rw [← pow_mul]
      _ ≤ (g.β * sc.T) ^ c := h_step_30913 _ (by omega)
  have h_step_36242 : ((G.n : ℕ) : ℝ) = (R : ℝ) := by rw [h_step_49339]
  have h_step_54648 : 1 ≤ (g.β * sc.T ^ 20) ^ (c₁ + aH) := one_le_pow₀ h_step_27086
  have h_step_52225 : 8 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β ≤ (((p₀.1.P : ℕ) ^ e : ℕ) : ℝ) := by
    refine le_trans ?_ h_step_45997
    calc 8 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β
        = 1 * 1 * (8 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β) := by ring
      _ ≤ _ := by gcongr
  have h_step_36762 : aux_sym_4585 c₁ sc' g (sc.T ^ 20) := ⟨hK.trans h_step_44386, h_step_27655.trans h_step_44386, h_step_15303.trans h_step_49283, h_step_5127.trans hlo,
    h_step_5127.trans hΛ, h_step_50465, AuxNs617.aux_lem_20532 h_step_12496 (inv_anti₀ (by positivity) h_step_15303), h_step_33477⟩
  have h_step_12484 : G.AuxNs1035 w c₁ sc' g p₀ τ₀ τ₁ ((g.β * sc.T ^ a) ^ (cH + 1)) (sc.T ^ a)⁻¹ (sc.T ^ a)⁻¹ :=
    { aux_sym_7415 := ⟨⟨⟨by
          show (sc.T ^ (20 * aux_sym_2428))⁻¹ ≤ ((sc.T ^ 20) ^ c₁)⁻¹
          rw [← pow_mul]
          exact inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 (by omega)), le_rfl⟩, h_step_36762⟩,
        h_step_36762, AuxNs1686.AuxNs1736.mono w (inv_anti₀ (by positivity) h_step_15303) h_step_33459, h_step_49661.trans h_step_44386⟩
      fld_14 := h_step_17067.symm
      fld_2202 := by
        intro k hk
        rw [h_step_49339, h_step_15134]
        exact h_step_21499 k (h_step_49339 ▸ hk)
      fld_2985 := by rw [h_step_17067]; exact hq₀.trans h_step_44386
      aux_sym_9024 := h_step_49339 ▸ h_step_11261
      card_le := by rw [h_step_36242]; exact aux_sym_4281
      fld_2973 := by
        show (sc.T ^ 20) ^ c₁ ≤ ((G.u : ℕ) : ℝ)
        rw [h_step_12480]
        refine le_trans ?_ h_step_45997
        calc (sc.T ^ 20) ^ c₁ ≤ (sc.T ^ 20) ^ (c₁ + aH) := pow_le_pow_right₀ h_step_25931 (by omega)
          _ = (sc.T ^ 20) ^ (c₁ + aH) * 1 * 1 := by ring
          _ ≤ _ := by gcongr
      fld_1346 := by
        show 8 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) / ((G.u : ℕ) : ℝ) ≤ g.β⁻¹
        have hu0 : (0 : ℝ) < ((G.u : ℕ) : ℝ) := by exact_mod_cast pow_pos G.q₀.2.pos _
        rw [h_step_36242, div_le_iff₀ hu0, ← div_eq_inv_mul, le_div_iff₀ h_step_45916, h_step_12480]
        exact h_step_52225
      aux_sym_1041 := by
        intro P hP
        show 4 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n / ((G.aux_sym_447 : ℕ) : ℝ) ≤ g.β⁻¹ / 8
        have h_step_43370 : ((P : ℕ) : ℝ) ^ sc.n ≤ sc.Y ^ sc.n := pow_le_pow_left₀ (by positivity) (sc.aux_sym_7862 P hP).2 _
        have h1 : 32 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β * ((P : ℕ) : ℝ) ^ sc.n ≤
            ((G.aux_sym_447 : ℕ) : ℝ) := by
          refine le_trans ?_ h_step_1838
          calc 32 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β * ((P : ℕ) : ℝ) ^ sc.n
              = 32 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β * ((P : ℕ) : ℝ) ^ sc.n * 1 := by ring
            _ ≤ _ := by gcongr
        have h_step_17208 : (0 : ℝ) < ((G.aux_sym_447 : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne G.aux_sym_447)
        rw [h_step_36242, div_le_iff₀ h_step_17208]
        have h2 : 4 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n =
            g.β⁻¹ / 8 * (32 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β * ((P : ℕ) : ℝ) ^ sc.n) := by
          field_simp
          ring
        rw [h2]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
      aux_sym_7128 := by
        show sc.Y ^ sc.n * (g.β * sc.T ^ 20) ^ c₁ ≤ ((G.aux_sym_447 : ℕ) : ℝ)
        refine le_trans ?_ h_step_1838
        calc sc.Y ^ sc.n * (g.β * sc.T ^ 20) ^ c₁ = 1 * sc.Y ^ sc.n * (g.β * sc.T ^ 20) ^ c₁ := by ring
          _ ≤ 32 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β * sc.Y ^ sc.n * (g.β * sc.T ^ 20) ^ (c₁ + aH) :=
            mul_le_mul (mul_le_mul_of_nonneg_right h32 h_step_23350) (pow_le_pow_right₀ h_step_27086 (by omega))
              (by positivity) (by positivity)
      size_le := by
        show ((G.n : ℝ) + 2) * (Fintype.card w.D : ℝ) * Real.log ((G.S * G.u * G.B₀ * G.aux_sym_447 : ℕ) : ℝ) ≤
          sc.T ^ 20
        exact AuxNs617.log_le_lem_774 G h_step_49552 (by rw [h_step_36242]; exact hRT) (by positivity) h_step_16631
          (by exact_mod_cast h_step_27067) aux_sym_5417
      fld_2091 := by positivity
      share := by rw [h_step_36242]; exact aux_sym_7495
      fld_2645 := by rw [h_step_36242]; exact h_step_38702
      fld_5 := one_le_pow₀ h_step_5332
      log_fld_12 := h_step_52611
      fld_440 := by rw [h_step_36242]; exact le_max_of_le_right h_step_30084
      card_fld_8 := by rw [h_step_36242]; exact h_step_1912
      card_fld_4 := by rw [h_step_36242]; exact le_max_of_le_right h_step_51595 }
  have h_step_33907 : (sc.T ^ a)⁻¹ ≤ (sc.T ^ (20 * aux_sym_2428))⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 (by omega))
  have h_step_43943 : (g.β * sc.T ^ a) ^ (cH + 1) ≤ max sc.G ((g.β * sc.T) ^ aux_sym_4684) :=
    le_max_of_le_right (h_step_325.trans (pow_le_pow_right₀ h_step_45884 (by omega)))
  have h_step_24901 : 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n ≤ g.β⁻¹ * ((G.M 0 : ℕ) : ℝ) := by
    have h1 : 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n * g.β ≤ ((G.M 0 : ℕ) : ℝ) := by
      have hB : ((G.B₀ : ℕ) : ℝ) ≤ ((G.M 0 : ℕ) : ℝ) := by exact_mod_cast h_step_25685 0
      refine le_trans ?_ (h_step_1838.trans (h_step_27067.trans hB))
      have hR' : (10 : ℝ) ≤ 32 * ((R : ℝ) + 1) := by linarith
      calc 10 * (Fintype.card w.D : ℝ) * sc.Y ^ sc.n * g.β
          = 10 * (Fintype.card w.D : ℝ) * g.β * sc.Y ^ sc.n * 1 := by ring
        _ ≤ 32 * ((R : ℝ) + 1) * (Fintype.card w.D : ℝ) * g.β * sc.Y ^ sc.n * (g.β * sc.T ^ 20) ^ (c₁ + aH) := by
          gcongr
    rw [← div_eq_inv_mul, le_div_iff₀ h_step_45916]
    exact h1
  have hJ' : ∀ τ' : L ≃ₐ[ℚ] L, ∃ J' : w.AuxNs3805 sc' τ' (G.M 0) (AuxStruct76.S R τ').aux_sym_3831, J'.Y = (aux_sym_5531 G.n 0 τ').Y := by
    intro τ'
    obtain ⟨J₁, hJ₁⟩ := AuxNs1686.AuxNs3805.aux_decl_337 w (sc' := sc')
      (Classical.choice (aux_sym_5952 (G.M 0) τ' G.n (hMk 0).1 (hMk 0).2)) rfl rfl rfl rfl h_step_44386 h_step_33907 h_step_43943 le_rfl h_step_24901
    obtain ⟨J₂, h_step_18401⟩ := AuxNs1686.AuxNs3805.eq_of_nnreal_lem_420 w J₁ (by rw [h_step_49339])
    exact ⟨J₂, h_step_18401.trans hJ₁⟩
  choose J' h_step_40512 using hJ'
  have hN2 : (G.N : ℝ) ≤ 2 * sc.T ^ 8 := by
    rw [h_step_27925]
    have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ sc.T ^ 8 by positivity)
    have h_step_21241 : (1 : ℝ) ≤ sc.T ^ 8 := one_le_pow₀ aux_sym_9572
    linarith
  refine ⟨sc', G, h_step_49339, (g.β * sc.T ^ a) ^ (cH + 1), (sc.T ^ a)⁻¹, (sc.T ^ a)⁻¹, 100 * (sc.T ^ a)⁻¹ * sc.T, aux_sym_6957, aux_sym_5531,
    h_step_12484, h_step_17067, h_step_16631, ?_, ?_, rfl, by rw [h_step_27925]; exact Nat.le_ceil _, hN2, h_step_17555 20 (by omega), h_step_28199,
    by positivity, by rw [h_step_36242]; exact h_step_376, h_step_41841, inv_anti₀ (by positivity) (h_step_17555 40 (by omega)),
    rfl, rfl, rfl, rfl, h_step_44386, hee, le_max_left _ _, h_step_37521, h_step_24901, ?_, ?_, ⟨J', h_step_40512⟩⟩
  · show (Fintype.card w.D : ℝ) * (((N₀ * u : ℕ) : ℝ) - ((G.M 0 : ℕ) : ℝ)) ≤ g.β⁻¹ / 4 * ((N₀ * u : ℕ) : ℝ)
    rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num : (0 : ℝ) < 4), ← div_eq_inv_mul, le_div_iff₀ h_step_45916]
    linarith only [h_step_24109]
  · refine ⟨((p₀.1.P : ℕ) : ℝ) ^ ((R : ℝ) / (Fintype.card w.D : ℝ)), by positivity, ?_, ?_⟩
    · have h_step_26873 : Ideal.span {G.aux_sym_246, (G.S : 𝓞 L)} = Ideal.span {∑ k ∈ Finset.range R,
            (((p₀.1.P : ℕ) : 𝓞 L) ^ (2 * e)) ^ k * ∏ j ∈ Finset.Ico k R, π j,
          (((p₀.1.P : ℕ) : 𝓞 L) ^ (2 * e)) ^ R} := by
        simp only [AuxNs6046.aux_sym_246, AuxNs6046.finsetDef_11, AuxNs6046.s, AuxNs6046.S, h_step_17067, h_step_23409, h_step_49339, h_step_15134, Nat.cast_pow, ← pow_mul]
      have hA : (((p₀.1.P : ℕ) : ℝ) ^ ((R : ℝ) / (Fintype.card w.D : ℝ))) ^ Fintype.card w.D =
          ((p₀.1.P : ℕ) : ℝ) ^ R := by
        rw [← Real.rpow_natCast _ (Fintype.card w.D), ← Real.rpow_mul (by positivity),
          div_mul_cancel₀ _ (lt_of_lt_of_le one_pos aux_sym_1538).ne', Real.rpow_natCast]
      rw [h_step_26873, hA]
      exact_mod_cast h_step_7303 e he1
    · have h_step_8237 : w.aux_sym_9065 ^ 2 ≤ sc.T ^ 2 := pow_le_pow_left₀ (by linarith) h_step_45000 2
      have h_step_25915 : 4 * sc.T ^ 50 ≤ sc.T ^ c := by
        calc 4 * sc.T ^ 50 ≤ sc.T * sc.T ^ 50 := by gcongr; linarith
          _ = sc.T ^ 51 := by ring
          _ ≤ sc.T ^ c := pow_le_pow_right₀ aux_sym_9572 (by omega)
      have aux_sym_6804 : (1 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast hN₀
      calc (G.N : ℝ) * w.aux_sym_9065 ^ 2 * ((p₀.1.P : ℕ) : ℝ) ^ ((R : ℝ) / (Fintype.card w.D : ℝ)) * N₀ * sc.T ^ 40
          ≤ (2 * sc.T ^ 8) * sc.T ^ 2 * ((p₀.1.P : ℕ) : ℝ) ^ ((R : ℝ) / (Fintype.card w.D : ℝ)) * N₀ *
            sc.T ^ 40 := by gcongr
        _ = (4 * sc.T ^ 50) * (((p₀.1.P : ℕ) : ℝ) ^ ((R : ℝ) / (Fintype.card w.D : ℝ)) * N₀) / 2 := by ring
        _ ≤ sc.T ^ c * (((p₀.1.P : ℕ) : ℝ) ^ ((R : ℝ) / (Fintype.card w.D : ℝ)) * N₀) / 2 := by gcongr
        _ = sc.T ^ c * ((p₀.1.P : ℕ) : ℝ) ^ ((R : ℝ) / (Fintype.card w.D : ℝ)) * N₀ / 2 := by ring
        _ ≤ (u : ℝ) * N₀ / 2 := by gcongr
        _ = ((N₀ * u : ℕ) : ℝ) / 2 := by push_cast; ring
        _ ≤ ((G.M 0 : ℕ) : ℝ) := by linarith only [h_step_21916]
  · intro r k τ' X hX
    exact AuxNs1686.AuxNs3805.aux_sym_9458 w (Classical.choice (aux_sym_5952 (G.aux_sym_10933 k) τ' r (h_step_35146 k).1 (h_step_35146 k).2)) hX
  · intro Γ Z aux_sym_5944 hH r k τ' X hX
    rw [aux_sym_876]
    exact AuxNs1686.AuxNs3805.aux_le_lem_8864 w (Classical.choice (aux_sym_5952 (G.M k) τ' r (hMk k).1 (hMk k).2)) h_step_45000 hX aux_sym_5944 hH

end aux_sym_9833.Field.AuxNs305
