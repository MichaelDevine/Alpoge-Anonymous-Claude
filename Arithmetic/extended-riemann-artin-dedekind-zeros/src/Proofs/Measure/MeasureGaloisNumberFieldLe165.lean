module

public import Proofs.Measure.MeasureGaloisNumberFieldExists18
public import Proofs.General.AuxModule153
public import Proofs.Measure.MeasureGaloisNumberField5
public import Proofs.Galois.GaloisNumberFieldSubmoduleEq
public import Proofs.NumberField.NumberFieldNnrealLe3
public import Proofs.Measure.MeasureGaloisNumberField217
public import Proofs.Measure.MeasureGaloisNumberField156
public import Proofs.Measure.MeasureGaloisNumberFieldLe96
public import Proofs.Measure.MeasureGaloisNumberFieldEq72
public import Proofs.Measure.MeasureGaloisNumberFieldLe196
public import Proofs.Measure.MeasureGaloisNumberFieldEq32
public import Proofs.Measure.MeasureGaloisNumberFieldLe277
public import Proofs.Measure.MeasureGaloisNumberFieldMem2
public import Proofs.Measure.MeasurableMeasureGalois2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_le_lem_3020 {K Z T : ℝ} {k n₀ M k₀ : ℕ} (hK : K ≤ n₀) (hK1 : 1 ≤ K) (aux_sym_5944 : 2 ≤ Z)
    (hk₀ : k₀ = 8 * (k + n₀ + M * n₀) + 1) (hT : Z ^ k₀ ≤ T) :
    K * (Z ^ M) ^ K * ((Z ^ k₀)⁻¹ + T⁻¹) ^ ((1 : ℝ) / 8) ≤ (Z ^ k)⁻¹ := by
  set B := k + n₀ + M * n₀ with hB
  have h_step_1054 : 0 < Z := by linarith
  have aux_sym_1266 : 1 ≤ Z := by linarith
  have aux_sym_6646 : 0 < Z ^ k₀ := pow_pos h_step_1054 _
  have hs : (Z ^ k₀)⁻¹ + T⁻¹ ≤ ((Z ^ B) ^ 8)⁻¹ := by
    have h1 : T⁻¹ ≤ (Z ^ k₀)⁻¹ := inv_anti₀ aux_sym_6646 hT
    have h2 : 2 * (Z ^ B) ^ 8 ≤ Z ^ k₀ := by
      rw [hk₀, ← pow_mul, pow_succ, mul_comm B 8]
      exact by nlinarith [pow_pos h_step_1054 (8 * B)]
    have h3 : 0 < (Z ^ B) ^ 8 := by positivity
    calc (Z ^ k₀)⁻¹ + T⁻¹ ≤ 2 * (Z ^ k₀)⁻¹ := by linarith
      _ ≤ ((Z ^ B) ^ 8)⁻¹ := by
        rw [← div_eq_mul_inv, div_le_iff₀ aux_sym_6646, inv_mul_eq_div, le_div_iff₀ h3]; linarith
  have hs0 : 0 ≤ (Z ^ k₀)⁻¹ + T⁻¹ := by
    have : 0 < T := lt_of_lt_of_le aux_sym_6646 hT
    positivity
  have aux_sym_5102 : ((Z ^ k₀)⁻¹ + T⁻¹) ^ ((1 : ℝ) / 8) ≤ (Z ^ B)⁻¹ := by
    calc ((Z ^ k₀)⁻¹ + T⁻¹) ^ ((1 : ℝ) / 8) ≤ (((Z ^ B)⁻¹) ^ 8) ^ ((1 : ℝ) / 8) := by
          rw [inv_pow]; exact Real.rpow_le_rpow hs0 hs (by norm_num)
      _ = (Z ^ B)⁻¹ := by
          rw [show ((1 : ℝ) / 8) = ((8 : ℕ) : ℝ)⁻¹ by norm_num]
          exact Real.pow_rpow_inv_natCast (by positivity) (by norm_num)
  have h_step_51392 : K ≤ Z ^ n₀ := by
    have h1 : (n₀ : ℝ) ≤ 2 ^ n₀ := by exact_mod_cast (Nat.lt_two_pow_self).le
    have h2 : (2 : ℝ) ^ n₀ ≤ Z ^ n₀ := pow_le_pow_left₀ (by norm_num) aux_sym_5944 _
    linarith
  have h_step_1794 : (Z ^ M) ^ K ≤ Z ^ (M * n₀) := by
    calc (Z ^ M) ^ K ≤ (Z ^ M) ^ (n₀ : ℝ) := Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ aux_sym_1266) hK
      _ = Z ^ (M * n₀) := by rw [Real.rpow_natCast, ← pow_mul]
  have hK0 : 0 ≤ K := by linarith
  have h_step_842 : 0 ≤ (Z ^ M) ^ K := Real.rpow_nonneg (by positivity) _
  calc K * (Z ^ M) ^ K * ((Z ^ k₀)⁻¹ + T⁻¹) ^ ((1 : ℝ) / 8)
      ≤ Z ^ n₀ * Z ^ (M * n₀) * (Z ^ B)⁻¹ := by
        apply mul_le_mul (mul_le_mul h_step_51392 h_step_1794 h_step_842 (by positivity)) aux_sym_5102 (Real.rpow_nonneg hs0 _) (by positivity)
    _ = (Z ^ k)⁻¹ := by
        rw [hB, pow_add, pow_add]
        field_simp

set_option maxHeartbeats 800000 in
open Classical in
theorem ring_hom_alg_hom_le_lem_2 (hH : AuxNs305.expNnrealDef_4 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r₁ r₂ : ℕ) (F F' : ℕ → AuxNs2220 L) (t : ι → ℕ × ℕ) (x y : ι)
      (i j Q : ℕ) (q : ι → ℕ) [∀ z, NeZero (q z)] (X : ∀ z, aux_sym_1797 → aux_sym_8728 E.w.D (q z))
      (τ τ' : L ≃ₐ[ℚ] L) (j₁ j₂ : ℕ),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → ((r₁ + r₂ : ℕ) : ℝ) ≤ E.Z ^ 3 →
      E.AuxNs232 m r₁ F → E.AuxNs232 m r₂ F' → E.algHomDef_125 (F r₁) (F' r₂) → x ≠ y → t x = (i + 1, j + 1) →
      t y = (i, j) → (∀ z, (t z).1 ≤ r₁ ∧ (t z).2 ≤ r₂) → (∃ e, Q = E.P ^ e) → E.AuxNs421 m (r₁ + r₂) Q →
      E.AuxNs421 m (r₁ + r₂) (Q * E.Υ ^ 2) → E.AuxNs421 m (r₁ + r₂) (Q * E.Υ ^ 4) → q x = Q * E.Υ ^ 2 → (∀ z, z ≠ x → q z = Q) →
      (∀ z, aux_sym_7570 E.w E.sc m (q z)) → E.auxDef_4480 X → j₁ < E.aux_sym_7328 → j₂ < E.aux_sym_7328 →
      F (i + 1) = Function.update (F i) τ (Function.update (F i τ) j₁ (F i τ j₁ + 1)) →
      F' (j + 1) = Function.update (F' j) τ' (Function.update (F' j τ') j₂ (F' j τ' j₂ + 1)) →
      RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ)) =
        RingHom.ker (E.p.1.ι.comp (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) τ')) →
      E.auxDef_846 F F' t q X ≤
        E.auxDef_846 F F' (Function.update (Function.update t x (i + 1, j)) y (i, j + 1)) q X + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨K, hK1, hK⟩ := AuxNs316.aux_lem_461 (L := L)
  obtain ⟨aux_sym_2847, hR⟩ := number_field_ring_hom_eq_zero_lem_4 hH κ
  obtain ⟨aux_sym_6769, hC⟩ := number_field_ring_hom_eq_zero_lem (L := L)
  obtain ⟨aux_sym_9065, hL⟩ := AuxNs4411.aux_lem_11 hH κ
  obtain ⟨aux_sym_3979, hM⟩ := AuxNs4411.aux_sym_8187 hH κ
  obtain ⟨cS, hS⟩ := AuxNs4411.ring_hom_alg_hom_le_lem_7 hH κ (8 * (k + ⌈K⌉₊ + (2 * κ + 8) * ⌈K⌉₊) + 1)
  obtain ⟨aux_sym_6792, hP⟩ := AuxNs4411.ring_hom_alg_hom_le_lem_5 hH κ (8 * (k + ⌈K⌉₊ + (2 * κ + 8) * ⌈K⌉₊) + 1)
  obtain ⟨cN, hN⟩ := AuxNs4411.aux_sym_3599 hH κ (8 * (k + ⌈K⌉₊ + (2 * κ + 8) * ⌈K⌉₊) + 1)
  refine ⟨aux_sym_2847 + aux_sym_6769 + aux_sym_9065 + aux_sym_3979 + cS + aux_sym_6792 + cN + (8 * (k + ⌈K⌉₊ + (2 * κ + 8) * ⌈K⌉₊) + 1) + 10 * (2 * κ + 8),
    fun E hE => ?_⟩
  intro ι _ _ m r₁ r₂ F F' t x y i j Q q _ X τ τ' j₁ j₂ hcard hm1 h_step_38147 hmn hr hF hF' h_step_8167 hxy htx h_step_40749 hle hQ hS1
    hS2 aux_sym_2784 h_step_14307 hqz h_step_12497 aux_sym_5952 hj₁ hj₂ hFi h_step_28428 aux_sym_5181
  set n₀ := ⌈K⌉₊ with hn₀
  set M := 2 * κ + 8 with hM'
  set k₀ := 8 * (k + n₀ + M * n₀) + 1 with hk₀
  have h_step_1921 : ∀ c' : ℕ, c' ≤ aux_sym_2847 + aux_sym_6769 + aux_sym_9065 + aux_sym_3979 + cS + aux_sym_6792 + cN + k₀ + 10 * M → E.AuxNs149 c' := fun _ h => hE.mono h
  have hZ2 : (2 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) hZ2
  have h_step_1054 : (0 : ℝ) < E.Z := by linarith
  obtain ⟨C, _, _, c₀, v₁, ul, aux_sym_4223, h_step_44067, h_step_35666, h_step_20556, hinj, h_step_21209, hneg, h_step_25078, h_step_6378⟩ :=
    hC E (h_step_1921 aux_sym_6769 (by omega)) τ τ' aux_sym_5181
  have hi : i + 1 ≤ r₁ := by have h := (hle x).1; rw [htx] at h; exact h
  have hj : j + 1 ≤ r₂ := by have h := (hle x).2; rw [htx] at h; exact h
  have hbF : ∀ n, n ≤ r₁ → ∀ σ j', F n σ j' ≤ m := fun n hn σ j' => hF.2.2 n hn σ j'
  have h_step_32212 : ∀ n, n ≤ r₂ → ∀ σ j', F' n σ j' ≤ m := fun n hn σ j' => hF'.2.2 n hn σ j'
  have h_step_34073 : ∀ (f : AuxNs2220 L) (z : ι), (∀ σ j', f σ j' ≤ m) → E.AuxNs2627 m (E.aux_sym_205 f) (q z) :=
    fun f z hf => E.aux_lem_27419 f hf hm1 hmn h_step_38147 (h_step_12497 z)
  have h_step_38089 : E.AuxNs421 m 0 Q := by
    obtain ⟨h1, h2, h3⟩ := hS1
    refine ⟨h1, le_trans ?_ h2, h3⟩
    have : 0 < E.P := E.p.1.P.prop.pos
    simp only [pow_zero, one_mul]
    exact Nat.le_mul_of_pos_left _ (pow_pos this _)
  obtain ⟨D, hDX, h_step_3358, h_step_22785, h_step_36939, h_step_44613, h_step_28888, h_step_44928, h_step_5325, h_step_22218, h_step_18569, hDF, h_step_27663, h_step_29928, h_step_8312, h_step_21839, h_step_22967⟩ :=
    hR E (h_step_1921 aux_sym_2847 (by omega)) m i F (fun z => E.aux_sym_205 (F (t z).1)) x y Q q X τ j₁ C c₀ ul ∅ hcard hm1 h_step_38147 hmn hxy
      hj₁ hFi (hbF (i + 1) hi) (by simp only [htx]) (by simp only [h_step_40749]) hQ h_step_14307 hqz h_step_38089
      (fun z => h_step_34073 _ z (hbF _ (hle z).1)) (by simp only [h_step_40749]; exact h_step_34073 _ x (hbF i (by omega)))
      (by simp only [htx]; exact h_step_34073 _ y (hbF (i + 1) hi)) aux_sym_5952 (by simp) aux_sym_4223 h_step_35666 h_step_20556 hinj hneg h_step_6378
  obtain ⟨G, hGX, h_step_52789, h_step_44467, h_step_21088, h_step_4777, h_step_9901, h_step_46622, h_step_48528, h_step_15632, h_step_11019, h_step_52251, h_step_8239, h_step_18610, h_step_42519, h_step_11651, h_step_28558⟩ :=
    hR E (h_step_1921 aux_sym_2847 (by omega)) m j F' (fun z => E.aux_sym_205 (F' (t z).2)) x y Q q X τ' j₂ C c₀ ul ∅ hcard hm1 h_step_38147 hmn
      hxy hj₂ h_step_28428 (h_step_32212 (j + 1) hj) (by simp only [htx]) (by simp only [h_step_40749]) hQ h_step_14307 hqz h_step_38089
      (fun z => h_step_34073 _ z (h_step_32212 _ (hle z).2)) (by simp only [h_step_40749]; exact h_step_34073 _ x (h_step_32212 j (by omega)))
      (by simp only [htx]; exact h_step_34073 _ y (h_step_32212 (j + 1) hj)) aux_sym_5952 (by simp) aux_sym_4223 h_step_35666 h_step_20556 h_step_21209 h_step_25078 h_step_6378
  obtain ⟨b, b', aux_sym_10268, h_step_10817, h_step_24763, hPb, h_step_25160, h_step_25292, h_step_7687, hβ, h_step_25833, h_step_11120, h_step_21851⟩ :=
    hL E (h_step_1921 aux_sym_9065 (by omega)) m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hcard hm1 h_step_38147 hmn hr hF hF' h_step_8167 hxy htx h_step_40749
      hle hQ hS1 hS2 aux_sym_2784 h_step_14307 hqz h_step_12497 aux_sym_5952 hj₁ hj₂ hFi h_step_28428 aux_sym_5181
  obtain ⟨h_step_31340, h_step_27897⟩ :=
    hM E (h_step_1921 aux_sym_3979 (by omega)) m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hcard hm1 h_step_38147 hmn hr hF hF' h_step_8167 hxy htx h_step_40749
      hle hQ hS1 hS2 aux_sym_2784 h_step_14307 hqz h_step_12497 aux_sym_5952 hj₁ hj₂ hFi h_step_28428 aux_sym_5181
  have hst :=
    hS E (h_step_1921 cS (by omega)) m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hcard hm1 h_step_38147 hmn hr hF hF' h_step_8167 hxy htx h_step_40749
      hle hQ hS1 hS2 aux_sym_2784 h_step_14307 hqz h_step_12497 aux_sym_5952 hj₁ hj₂ hFi h_step_28428 aux_sym_5181
  obtain ⟨aux_sym_10766, aux_sym_4386, aux_sym_861, h_step_19240, aux_sym_9633, h_step_9192, h_step_29963, h_step_25304, h_step_33312, h_step_34757, h_step_29291, h_step_10014, h_step_22976, h_step_24541, h_step_16994, h_step_28105⟩ :=
    hP E (h_step_1921 aux_sym_6792 (by omega)) m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hcard hm1 h_step_38147 hmn hr hF hF' h_step_8167 hxy htx h_step_40749
      hle hQ hS1 hS2 aux_sym_2784 h_step_14307 hqz h_step_12497 aux_sym_5952 hj₁ hj₂ hFi h_step_28428 aux_sym_5181
  obtain ⟨h_step_27217, hny, h_step_13830, h_step_41805, h_step_18309, h_step_5014, h_step_22147, h_step_29823, h_step_16459, h_step_41796, h_step_4495, h_step_36907⟩ :=
    hN E (h_step_1921 cN (by omega)) m r₁ r₂ F F' t x y i j Q q X τ τ' j₁ j₂ hcard hm1 h_step_38147 hmn hr hF hF' h_step_8167 hxy htx h_step_40749
      hle hQ hS1 hS2 aux_sym_2784 h_step_14307 hqz h_step_12497 aux_sym_5952 hj₁ hj₂ hFi h_step_28428 aux_sym_5181
  have hx0 : (Function.update X x (E.w.auxDef_6287 1 (X x) fun o => ul c₀ * E.w.algHomDef_175 1 (X y) o)) = X := by
    rw [aux_sym_4223, h_step_31340, Function.update_eq_self]
  have h_step_26674 : (1 : ℝ) ≤ E.Z ^ M := one_le_pow₀ aux_sym_1266
  have h_step_41528 : E.Z ^ 5 ≤ E.Z ^ M := pow_le_pow_right₀ aux_sym_1266 (by omega)
  have h_step_52626 : E.Z ^ 3 ≤ E.Z ^ M := pow_le_pow_right₀ aux_sym_1266 (by omega)
  have h_step_39769 : E.Z ^ 2 ≤ E.Z ^ M := pow_le_pow_right₀ aux_sym_1266 (by omega)
  have h_step_43784 : E.Z ≤ E.Z ^ M := by simpa using pow_le_pow_right₀ aux_sym_1266 (show 1 ≤ M by omega)
  have h_step_35489 : E.Z ^ k₀ ≤ E.sc.T := (h_step_1921 k₀ (by omega)).2.1
  have h_step_53901 : E.Z ^ (10 * M) ≤ E.sc.T := (h_step_1921 (10 * M) (by omega)).2.1
  let Q' : AuxNs316.AuxNs4385 E.w (AuxStruct286.depth E.sc m) E.g E.aux_sym_2847 (auxDef_2800 x y) (∀ z : auxDef_2800 x y, aux_sym_8728 E.w.D (q z.1))
      (aux_sym_8728 E.w.D (q y)) (q x) (auxDef_7475 q x y) C E.S :=
    { D := D
      E := G
      X_eq := hGX.trans hDX.symm
      aux_sym_8968 := h_step_52789.trans h_step_3358.symm
      fld_2483 := h_step_44467.trans h_step_22785.symm
      aux_sym_7830 := h_step_11019.trans h_step_18569.symm
      fld_2551 := h_step_15632.trans h_step_22218.symm
      fld_974 := h_step_44613
      fld_533 := h_step_4777
      b := b
      b' := b'
      node := by rw [h_step_28888, h_step_9901]; exact aux_sym_10268
      wide := by rw [h_step_44928, h_step_5325, h_step_46622, h_step_48528, ← h_step_35666]; exact h_step_10817
      aux_sym_6434 := by rw [h_step_44928, h_step_5325, h_step_46622, h_step_48528]; exact h_step_24763
      xs := fun v => E.finsetDef_88 (fun z => E.aux_sym_205 (F (t z).1)) q
        (Function.update X x (E.w.auxDef_6287 1 (X x) fun o => ul v * E.w.algHomDef_175 1 (X y) o))
      fld_833 := fun v => by rw [h_step_18569]; exact h_step_21839 (ul v) (h_step_6378 v)
      us := fun v => E.finsetDef_88 (fun z => E.aux_sym_205 (F' (t z).2)) q
        (Function.update X x (E.w.auxDef_6287 1 (X x) fun o => ul v * E.w.algHomDef_175 1 (X y) o))
      fld_2148 := fun v => by rw [h_step_18569]; exact h_step_11651 (ul v) (h_step_6378 v)
      aux_sym_7192 := fun v => by rw [h_step_22218]; exact ((h_step_27897 (ul v)).1).trans ((h_step_27897 (ul c₀)).1).symm
      aux_sym_10794 := fun v => by rw [h_step_22218]; exact ((h_step_27897 (ul v)).2.1).trans ((h_step_27897 (ul c₀)).2.1).symm
      aux_sym_4277 := fun v => by rw [h_step_22218]; exact ((h_step_27897 (ul v)).2.2).trans ((h_step_27897 (ul c₀)).2.2).symm
      u' := E.finsetDef_88 (auxDef_211 (fun z => E.aux_sym_205 (F' (t z).2)) x y) q X
      fld_2762 := h_step_28558
      v₁ := v₁
      aux_sym_10320 := (E.Z ^ k₀)⁻¹
      fld_2892 := by positivity
      fld_71 := by
        show aux_sym_6129 (E.S.aux_sym_27 (E.finsetDef_88 _ q _)) (E.S.aux_sym_7528 G.aux_sym_7877.X) ≤ _
        rw [hGX, h_step_18610, h_step_44067]; exact hst
      aux_sym_10766 := aux_sym_10766
      aux_sym_4386 := aux_sym_4386
      fld_1687 := by rw [hDX]; exact aux_sym_861
      fld_1181 := h_step_19240
      fld_2449 := by rw [h_step_3358]; exact aux_sym_9633
      fld_30 := h_step_9192
      fld_522 := by rw [hDX]; exact h_step_29963
      fld_2713 := by rw [h_step_3358]; exact h_step_25304
      fld_938 := by rw [hDX, h_step_22218]; show aux_sym_6440.AuxNs5301 _ _ (E.finsetDef_88 _ q _); rw [hx0]; exact h_step_33312
      fld_1708 := by rw [hDX]; exact h_step_34757
      fld_515 := by rw [h_step_3358, h_step_22218]; show aux_sym_6440.AuxNs5301 _ _ (E.finsetDef_88 _ q _); rw [hx0]; exact h_step_29291
      fld_823 := by rw [h_step_3358]; exact h_step_10014
      fld_1303 := by rw [hDX, h_step_22218, h_step_27663]; show aux_sym_6129 (E.finsetDef_88 _ q _) _ ≤ _; rw [hx0]; exact h_step_22976
      fld_1541 := by rw [h_step_3358, h_step_22218, h_step_29928]; show aux_sym_6129 (E.finsetDef_88 _ q _) _ ≤ _; rw [hx0]; exact h_step_24541
      fld_2142 := by rw [hDX, h_step_18610]; exact h_step_16994
      fld_1380 := by rw [h_step_3358, h_step_8239]; exact h_step_28105
      aux_sym_10773 := by rw [h_step_22218]; show |aux_sym_2804 (E.S.aux_sym_27 _) ^ 2 - aux_sym_2804 (E.S.aux_sym_27 (E.finsetDef_88 _ q _)) ^ 2| ≤ _; rw [hx0]; exact h_step_27217
      aux_sym_924 := E.Z ^ M
      fld_1782 := h_step_26674
      aux_sym_6003 := ⟨by rw [h_step_5325]; nlinarith, by rw [h_step_48528]; nlinarith⟩
      fld_2477 := ⟨by
          rw [h_step_5325]
          have h0 : 0 ≤ E.expDef_32 j₁ * Real.exp E.auxDef_5233 := by unfold AuxNs3964.expDef_32; positivity
          calc ((E.p.1.P : ℕ) : ℝ) ^ b * (E.expDef_32 j₁ * Real.exp E.auxDef_5233) ≤ E.Z ^ 3 * (E.g.β * E.Z ^ 2) :=
                mul_le_mul hPb h_step_25292 h0 (by positivity)
            _ = E.g.β * E.Z ^ 5 := by ring
            _ ≤ E.g.β * E.Z ^ M := mul_le_mul_of_nonneg_left h_step_41528 hβ, by
          rw [h_step_48528]
          have h0 : 0 ≤ E.expDef_32 j₂ * Real.exp E.auxDef_5233 := by unfold AuxNs3964.expDef_32; positivity
          calc ((E.p.1.P : ℕ) : ℝ) ^ b' * (E.expDef_32 j₂ * Real.exp E.auxDef_5233) ≤ E.Z ^ 3 * (E.g.β * E.Z ^ 2) :=
                mul_le_mul h_step_25160 h_step_7687 h0 (by positivity)
            _ = E.g.β * E.Z ^ 5 := by ring
            _ ≤ E.g.β * E.Z ^ M := mul_le_mul_of_nonneg_left h_step_41528 hβ⟩
      pow_le := ⟨le_trans hPb (le_trans h_step_52626 (by simpa using pow_le_pow_right₀ h_step_26674 (show 1 ≤ 3 by norm_num))),
        le_trans h_step_25160 (le_trans h_step_52626 (by simpa using pow_le_pow_right₀ h_step_26674 (show 1 ≤ 3 by norm_num)))⟩
      aux_sym_9458 := ⟨by rw [h_step_22218]; show aux_sym_2804 (E.S.aux_sym_27 (E.finsetDef_88 _ q _)) ^ 2 ≤ _; rw [hx0]; exact hny,
        by rw [h_step_22218]; show aux_sym_2804 (E.S.aux_sym_27 (E.finsetDef_88 _ q _)) ^ 2 ≤ _; rw [hx0]; exact h_step_13830, h_step_41805⟩
      fld_1677 := le_trans h_step_11120 h_step_43784
      aux_sym_6187 := h_step_21851
      aux_sym_1658 := ⟨by
          rw [h_step_8312]; show sumDef_210 m (E.aux_sym_205 (F (t x).1)) + _ ≤ _; rw [htx]; exact h_step_22147,
        by rw [h_step_29928]; exact h_step_41796, by rw [h_step_27663]; exact h_step_16459, by
          rw [h_step_42519]; show sumDef_210 m (E.aux_sym_205 (F' (t x).2)) + _ ≤ _; rw [htx]; exact h_step_29823,
        by rw [h_step_18610]; exact h_step_36907,
        by rw [h_step_8239]; exact h_step_4495⟩
      fld_2578 := by
        show E.Z ^ M ≤ E.sc.T ^ ((1 : ℝ) / 10)
        calc E.Z ^ M = ((E.Z ^ M) ^ 10) ^ ((10 : ℕ) : ℝ)⁻¹ :=
              (Real.pow_rpow_inv_natCast (by positivity) (by norm_num)).symm
          _ ≤ E.sc.T ^ ((1 : ℝ) / 10) := by
              rw [show ((1 : ℝ) / 10) = ((10 : ℕ) : ℝ)⁻¹ by norm_num]
              exact Real.rpow_le_rpow (by positivity) (by rw [← pow_mul, mul_comm]; exact h_step_53901) (by positivity)
      aux_sym_2657 := ⟨by rw [hDX]; exact h_step_18309, by rw [h_step_3358]; exact h_step_5014⟩ }
  have hcmp : aux_sym_6129 (E.S.aux_sym_27 (E.finsetDef_88 (fun z => E.aux_sym_205 (F (t z).1)) q (Function.update X x (E.w.auxDef_6287 1 (X x) fun o => ul c₀ * E.w.algHomDef_175 1 (X y) o)))) (E.S.aux_sym_27 (E.finsetDef_88 (fun z => E.aux_sym_205 (F' (t z).2)) q (Function.update X x (E.w.auxDef_6287 1 (X x) fun o => ul c₀ * E.w.algHomDef_175 1 (X y) o)))) ≤
      aux_sym_6129 (E.S.aux_sym_27 (E.finsetDef_88 (fun z => E.aux_sym_205 (F (t z).1)) q (Function.update X x (E.w.auxDef_6287 1 (X x) fun o => ul c₀ * E.w.algHomDef_175 1 (X y) o)))) (E.S.aux_sym_27 (E.finsetDef_88 (auxDef_211 (fun z => E.aux_sym_205 (F' (t z).2)) x y) q X)) +
        K * (E.Z ^ M) ^ K * ((E.Z ^ k₀)⁻¹ + E.sc.T⁻¹) ^ ((1 : ℝ) / 8) := by
    rw [← h_step_22218]
    exact hK E.w (AuxStruct286.depth E.sc m) E.g E.aux_sym_2847 (auxDef_2800 x y) _ _ (q x) (auxDef_7475 q x y) C E.cp E.p E.S Q'
  rw [hx0] at hcmp
  have h_step_1806 := aux_le_lem_3020 (K := K) (T := E.sc.T) (k := k) (M := M) (Nat.le_ceil K) hK1 hZ2 rfl h_step_35489
  have aux_sym_799 : (fun z => E.aux_sym_205 (F ((Function.update (Function.update t x (i + 1, j)) y (i, j + 1)) z).1)) =
      (fun z => E.aux_sym_205 (F (t z).1)) := by
    funext z
    by_cases hzy : z = y
    · subst hzy; simp [h_step_40749]
    · by_cases hzx : z = x
      · subst hzx; simp [Function.update_apply, hzy, htx]
      · simp [Function.update_apply, hzy, hzx]
  have aux_sym_4050 : (fun z => E.aux_sym_205 (F' ((Function.update (Function.update t x (i + 1, j)) y (i, j + 1)) z).2)) =
      auxDef_211 (fun z => E.aux_sym_205 (F' (t z).2)) x y := by
    funext z
    unfold auxDef_211
    by_cases hzy : z = y
    · subst hzy; simp [Function.update_apply, Ne.symm hxy, htx]
    · by_cases hzx : z = x
      · subst hzx; simp [Function.update_apply, hzy, h_step_40749]
      · simp [Function.update_apply, hzy, hzx]
  unfold AuxNs3964.auxDef_846
  rw [aux_sym_799, aux_sym_4050]
  linarith

end aux_sym_10207.AuxNs3964

end
