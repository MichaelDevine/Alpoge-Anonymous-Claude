module

public import Proofs.Measure.MeasureGaloisNumberField143
public import Proofs.Measure.MeasureGaloisNumberFieldLe58
public import Proofs.Measure.MeasureZmodNnrealEq5
public import Proofs.Measure.MeasureMatrixRingHom3

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace MeasureGaloisNs135

namespace MeasureGaloisNs47

theorem card_le_lem_345 (E : AuxNs3964 L) {κ : ℕ} (h_step_1921 : E.AuxNs149 (κ + 2)) :
    (Fintype.card E.w.D : ℝ) * (E.Z ^ κ / E.Υ) ≤ E.sc.τ / 8 := by
  have hcR : κ + 2 ≤ E.aux_sym_2847 := h_step_1921.1
  have hZT : E.Z ^ (κ + 2) ≤ E.sc.T := h_step_1921.2.1
  have aux_sym_9572 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.aux_sym_5686
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  have hW := E.aux_sym_7415.1.2
  have hβ : 1 ≤ E.g.β := le_trans (one_le_pow₀ aux_sym_9572) hW.2.2.1
  have h_step_45884 : 1 ≤ E.g.β * E.sc.T := one_le_mul_of_one_le_of_one_le hβ aux_sym_9572
  have h_step_21650 : (E.g.β * E.sc.T) ^ 2 ≤ E.sc.lo :=
    (pow_le_pow_right₀ h_step_45884 (by omega : 2 ≤ E.aux_sym_2847)).trans hW.2.2.2.1
  have h_step_44419 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by rw [AuxNs3964.Υ, Nat.cast_pow]; exact E.fld_1571
  have h_step_16169 : (E.g.β * E.sc.T) ^ 4 ≤ (E.Υ : ℝ) := by
    have h1 : ((E.g.β * E.sc.T) ^ 2) ^ 2 ≤ E.sc.lo ^ 2 := pow_le_pow_left₀ (by positivity) h_step_21650 2
    calc (E.g.β * E.sc.T) ^ 4 = ((E.g.β * E.sc.T) ^ 2) ^ 2 := by ring
      _ ≤ _ := h1.trans h_step_44419
  have h_step_34208 : E.g.β⁻¹ ≤ E.sc.τ := E.aux_sym_7415.1.1.2
  have h_step_45916 : 0 < E.g.β := by linarith
  have h_step_15745 : (0 : ℝ) < E.Υ := lt_of_lt_of_le (by positivity) h_step_16169
  have hdP : (Fintype.card E.w.D : ℝ) ≤ (E.P : ℝ) ^ Fintype.card E.w.D := by
    have h1 := Nat.lt_two_pow_self (n := Fintype.card E.w.D)
    have h2 : 2 ^ Fintype.card E.w.D ≤ E.P ^ Fintype.card E.w.D :=
      Nat.pow_le_pow_left (le_trans (by norm_num) E.aux_sym_10850) _
    exact_mod_cast (h1.le.trans h2)
  have h_step_54745 : E.Z ≤ E.sc.T :=
    (le_self_pow₀ aux_sym_1266 (by omega : κ + 2 ≠ 0)).trans hZT
  have h_step_53920 : (Fintype.card E.w.D : ℝ) ≤ E.sc.T := (hdP.trans E.pow_le).trans h_step_54745
  have h_step_10123 : E.Z ^ κ ≤ E.sc.T := (pow_le_pow_right₀ aux_sym_1266 (by omega : κ ≤ κ + 2)).trans hZT
  have h_step_44833 : (8 : ℝ) ≤ E.sc.T := by linarith [E.sc.aux_sym_5686]
  have aux_sym_6653 : (0 : ℝ) ≤ Fintype.card E.w.D := Nat.cast_nonneg _
  have h_step_11459 : (0 : ℝ) ≤ E.Z ^ κ := by positivity
  have key : 8 * ((Fintype.card E.w.D : ℝ) * E.Z ^ κ) ≤ E.sc.τ * E.Υ := by
    have a1 : (Fintype.card E.w.D : ℝ) * E.Z ^ κ ≤ E.sc.T * E.sc.T := mul_le_mul h_step_53920 h_step_10123 h_step_11459 (by linarith)
    have a2 : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 4 ≤ E.sc.τ * E.Υ :=
      mul_le_mul h_step_34208 h_step_16169 (by positivity) (le_trans (by positivity) h_step_34208)
    have a3 : E.g.β⁻¹ * (E.g.β * E.sc.T) ^ 4 = E.g.β ^ 3 * E.sc.T ^ 4 := by field_simp
    have aux_sym_6438 : (1 : ℝ) ≤ E.g.β ^ 3 := one_le_pow₀ hβ
    have aux_sym_6135 : E.sc.T ^ 4 ≤ E.g.β ^ 3 * E.sc.T ^ 4 := le_mul_of_one_le_left (by positivity) aux_sym_6438
    have aux_sym_1912 : 8 * (E.sc.T * E.sc.T) ≤ E.sc.T ^ 4 := by
      have t2 : (64 : ℝ) ≤ E.sc.T ^ 2 := by nlinarith
      have aux_sym_9222 := mul_le_mul_of_nonneg_right t2 (by positivity : (0 : ℝ) ≤ E.sc.T ^ 2)
      have aux_sym_8421 : E.sc.T ^ 4 = E.sc.T ^ 2 * E.sc.T ^ 2 := by ring
      have aux_sym_9739 : E.sc.T * E.sc.T = E.sc.T ^ 2 := by ring
      rw [aux_sym_8421, aux_sym_9739]
      nlinarith
    nlinarith
  rw [mul_div_assoc', div_le_div_iff₀ h_step_15745 (by norm_num)]
  nlinarith

theorem sum_of_matrix_lem_11 (E : AuxNs3964 L) {ι : Type} [Fintype ι] (G : Matrix ι ι ℤ)
    (h_step_20221 : ∀ i j, G i j = 0 ∨ G i j = 1) {aux_sym_4611 : ι → ℕ} [∀ i, NeZero (aux_sym_4611 i)]
    (Y : ι → aux_sym_1797 → aux_sym_8728 E.w.D E.top) (X' : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (aux_sym_4611 i)) (i : ι) (ω : aux_sym_1797)
    (h : ∀ c, (Y i ω c).val + ∑ l, aux_sym_4611 l < E.top) :
    E.w.algHomDef_175 1 (AuxNs4475.matrixZmodSumDef_2 E G Y X' i) ω =
      1 * E.w.algHomDef_175 1 (Y i) ω + ∑ l, (G i l : 𝓞 L) * aux_sym_1850 (E.w.aux_decl_33 1) (X' l ω) := by
  have aux_sym_1515 : ∀ c, ((AuxNs4475.matrixZmodSumDef_2 E G Y X' i ω c).val : ℤ) =
      ((Y i ω c).val : ℤ) + ∑ l, G i l * ((X' l ω c).val : ℤ) := by
    intro c
    have hle : ∑ l, (G i l).toNat * (X' l ω c).val ≤ ∑ l, aux_sym_4611 l := by
      refine Finset.sum_le_sum fun l _ => ?_
      rcases h_step_20221 i l with hg | hg
      · simp [hg]
      · simp only [hg, Int.toNat_one, one_mul]
        exact (ZMod.val_lt _).le
    have hn : (Y i ω c).val + ∑ l, (G i l).toNat * (X' l ω c).val < E.top := by
      have := h c
      omega
    have hs : AuxNs4475.matrixZmodSumDef_2 E G Y X' i ω c =
        (((Y i ω c).val + ∑ l, (G i l).toNat * (X' l ω c).val : ℕ) : ZMod E.top) := by
      unfold AuxNs4475.matrixZmodSumDef_2
      push_cast
      rw [ZMod.natCast_zmod_val]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      rcases h_step_20221 i l with hg | hg <;> simp [hg]
    rw [hs, ZMod.val_natCast_of_lt hn]
    push_cast
    congr 1
    refine Finset.sum_congr rfl fun l _ => ?_
    rcases h_step_20221 i l with hg | hg <;> simp [hg]
  simp only [aux_sym_9833.Field.AuxNs305.AuxNs1686.algHomDef_175, aux_sym_9833.Field.aux_sym_1850, aux_sym_1515, add_smul, Finset.sum_add_distrib, one_mul,
    Finset.sum_smul, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun c _ => ?_
  rw [mul_smul, zsmul_eq_mul]

end MeasureGaloisNs47

theorem matrix_det_eq_zero_lem_6 : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (r : ℕ) (G : Matrix ι ι ℤ) (aux_sym_4611 h_step_55642 : ι → ℕ) [∀ i, NeZero (aux_sym_4611 i)]
      [∀ i, NeZero (h_step_55642 i)] (X : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (aux_sym_4611 i)) (D : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (h_step_55642 i))
      (H : ι → aux_sym_1797 → aux_sym_8728 E.w.D (E.auxDef_6353 r)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 → (∀ i j, G i j = 0 ∨ G i j = 1) → G.det = 1 →
      (∀ i, E.P ^ r ∣ aux_sym_4611 i) → (∀ i, E.P ^ r ∣ h_step_55642 i) → (∀ i, h_step_55642 i * E.Υ ≤ aux_sym_4611 i) → (∀ i, aux_sym_4611 i * E.Υ ≤ E.top) →
      AuxNs2909 (fun ω => ((fun i => X i ω), ((fun i => D i ω), (fun i => H i ω)))) →
      ∀ i, aux_sym_297 (fun o => E.w.algHomDef_175 1 (AuxNs4475.matrixZmodSumDef_2 E G (AuxNs4475.aux_sym_1173 E G r D H)
          (fun l => AuxNs4475.aux_sym_840 (X l) (D l)) i) o ≠
          1 * E.w.algHomDef_175 1 (AuxNs4475.aux_sym_1173 E G r D H i) o +
            ∑ l, (G i l : 𝓞 L) * aux_sym_1850 (E.w.aux_decl_33 1) (AuxNs4475.aux_sym_840 (X l) (D l) o)) ≤ E.sc.τ / 8 := by
  intro κ
  refine ⟨κ + 2, ?_⟩
  intro E hE ι _ _ r G aux_sym_4611 h_step_55642 _ _ X D H hcard hr h_step_20221 aux_sym_6395 h_step_43411 h_step_49761 h_step_12557 hqX hU i
  classical
  have h_step_4520 := MeasureGaloisNs47.card_le_lem_345 E hE
  have h_step_47652 := MeasureGaloisNs96.matrix_det_le_lem_24 E r G aux_sym_4611 h_step_55642 X D H hr aux_sym_6395 h_step_49761 hU
  have hL : AuxNs2909 (fun ω i => AuxNs4475.aux_sym_1173 E G r D H i ω) := (aux_sym_3104.1 h_step_47652).1
  have h_step_26368 : AuxNs2909 (AuxNs4475.aux_sym_1173 E G r D H i) :=
    ((aux_iff_lem_1763 (E := fun i ω => AuxNs4475.aux_sym_1173 E G r D H i ω)).1 hL).1 i
  have hLc : ∀ c : E.w.D, AuxNs2909 (fun ω => AuxNs4475.aux_sym_1173 E G r D H i ω c) := fun c =>
    ((aux_iff_lem_1763 (E := fun c ω => AuxNs4475.aux_sym_1173 E G r D H i ω c)).1 h_step_26368).1 c
  set K : ℕ := ∑ l, aux_sym_4611 l with h_step_50376
  have h_step_3314 : ∀ ω, (E.w.algHomDef_175 1 (AuxNs4475.matrixZmodSumDef_2 E G (AuxNs4475.aux_sym_1173 E G r D H)
      (fun l => AuxNs4475.aux_sym_840 (X l) (D l)) i) ω ≠
        1 * E.w.algHomDef_175 1 (AuxNs4475.aux_sym_1173 E G r D H i) ω +
          ∑ l, (G i l : 𝓞 L) * aux_sym_1850 (E.w.aux_decl_33 1) (AuxNs4475.aux_sym_840 (X l) (D l) ω)) →
      ∃ c : E.w.D, E.top - K ≤ (AuxNs4475.aux_sym_1173 E G r D H i ω c).val := by
    intro ω aux_sym_8036
    by_contra hno
    push_neg at hno
    apply aux_sym_8036
    refine MeasureGaloisNs47.sum_of_matrix_lem_11 E G h_step_20221 (AuxNs4475.aux_sym_1173 E G r D H) (fun l => AuxNs4475.aux_sym_840 (X l) (D l)) i ω
      fun c => ?_
    have := hno c
    omega
  have htop : (0 : ℝ) < E.top := by
    have : 0 < E.top := Nat.pos_of_ne_zero (NeZero.ne _)
    exact_mod_cast this
  have h_step_15745 : (0 : ℝ) < E.Υ := by
    have : 0 < E.Υ := Nat.pos_of_ne_zero (NeZero.ne _)
    exact_mod_cast this
  have h_step_21838 : (K : ℝ) / E.top ≤ E.Z ^ κ / E.Υ := by
    have h1 : (K : ℝ) * E.Υ ≤ Fintype.card ι * E.top := by
      have h2 : ∀ l, (aux_sym_4611 l : ℝ) * E.Υ ≤ E.top := fun l => by exact_mod_cast hqX l
      calc (K : ℝ) * E.Υ = ∑ l, (aux_sym_4611 l : ℝ) * E.Υ := by rw [h_step_50376]; push_cast; rw [Finset.sum_mul]
        _ ≤ ∑ _l : ι, (E.top : ℝ) := Finset.sum_le_sum fun l _ => h2 l
        _ = Fintype.card ι * E.top := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [div_le_div_iff₀ htop h_step_15745]
    calc (K : ℝ) * E.Υ ≤ Fintype.card ι * E.top := h1
      _ ≤ E.Z ^ κ * E.top := mul_le_mul_of_nonneg_right hcard htop.le
  calc _ ≤ aux_sym_297 (fun ω => ∃ c : E.w.D, E.top - K ≤ (AuxNs4475.aux_sym_1173 E G r D H i ω c).val) :=
        AuxNs325.aux_le_lem_3747 h_step_3314
    _ ≤ ∑ c : E.w.D, aux_sym_297 (fun ω => E.top - K ≤ (AuxNs4475.aux_sym_1173 E G r D H i ω c).val) :=
        aux_sym_10207.AuxNs214.MeasureMatrixNs41.sum_le_lem_174 _
    _ ≤ ∑ _c : E.w.D, (K : ℝ) / E.top := by
        refine Finset.sum_le_sum fun c _ => ?_
        refine (aux_sym_9833.MeasureZmodNs130.le_of_zmod_lem_30 (hLc c) _).trans ?_
        refine div_le_div_of_nonneg_right ?_ htop.le
        exact_mod_cast (by omega : E.top - (E.top - K) ≤ K)
    _ = (Fintype.card E.w.D : ℝ) * ((K : ℝ) / E.top) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ (Fintype.card E.w.D : ℝ) * (E.Z ^ κ / E.Υ) :=
        mul_le_mul_of_nonneg_left h_step_21838 (Nat.cast_nonneg _)
    _ ≤ E.sc.τ / 8 := h_step_4520

end MeasureGaloisNs135

end aux_sym_10207.AuxNs3964

end
