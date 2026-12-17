module

public import Proofs.Measure.MeasureGaloisNumberFieldExists18
public import Proofs.Measure.MeasureGaloisNumberFieldEq76
public import Proofs.Measure.MeasureGaloisNumberFieldLe157
public import Proofs.Measure.MeasureGaloisNumberFieldLe47
public import Proofs.Measure.MeasureGaloisNumberFieldLt8
public import Proofs.Measure.MeasureGaloisNumberFieldEq2
public import Proofs.Galois.GaloisNumberFieldDistEqZero2
public import Proofs.Measure.MeasureGaloisNumberField197
public import Proofs.Galois.GaloisNumberFieldDist6
public import Proofs.Measure.MeasureGaloisNumberField82
public import Proofs.Measure.MeasureGaloisNumberFieldLe5
public import Proofs.Galois.GaloisNumberFieldDistEqZero4
public import Proofs.NumberField.NumberFieldFinrankLinearMapEq3
public import Proofs.Measure.MeasureLinIndepZmodEq2
public import Proofs.Measure.MeasureFilterDistExists3
public import Proofs.Measure.MeasureFinsetCard2
public import Proofs.Measure.MeasureLogFinsetEq2
public import Proofs.Measure.MeasureIntegralFilterLe4
public import Proofs.Measure.MeasureFilterContinuousEq3

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs2437
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace MeasureGaloisNs89

theorem eq_of_zmod_lem_80 {a M N : ℕ} [NeZero a] [NeZero M] (hN : N = a * M) {z z' : ZMod a} {h h' : ZMod M}
    (he : ((z.val + a * h.val : ℕ) : ZMod N) = ((z'.val + a * h'.val : ℕ) : ZMod N)) : z = z' ∧ h = h' := by
  subst hN
  have ha : 0 < a := Nat.pos_of_ne_zero (NeZero.ne a)
  have bound : ∀ (y : ZMod a) (k : ZMod M), y.val + a * k.val < a * M := fun y k => by
    have hy := ZMod.val_lt y
    have hk := ZMod.val_lt k
    calc y.val + a * k.val < a + a * k.val := by omega
      _ = a * (k.val + 1) := by ring
      _ ≤ a * M := Nat.mul_le_mul_left _ hk
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (bound z h), Nat.mod_eq_of_lt (bound z' h')] at he
  have hz : z.val = z'.val := by
    have := congrArg (· % a) he
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt z),
      Nat.mod_eq_of_lt (ZMod.val_lt z')] at this
    exact this
  have hh : h.val = h'.val := by
    have := congrArg (· / a) he
    simp only [Nat.add_mul_div_left _ _ ha, Nat.div_eq_of_lt (ZMod.val_lt z),
      Nat.div_eq_of_lt (ZMod.val_lt z'), zero_add] at this
    exact this
  exact ⟨ZMod.val_injective _ hz, ZMod.val_injective _ hh⟩

theorem aux_lem_823 (E : AuxNs3964 L) (r : ℕ) {q : ℕ} (Y : aux_sym_1797 → aux_sym_8728 E.w.D q) (o : aux_sym_1797) (j : E.w.D) :
    E.aux_sym_81 r Y o j = ((Y o j).val : ZMod (E.P ^ r)) := by
  show (((E.w.aux_decl_33 1).repr (aux_sym_1850 (E.w.aux_decl_33 1) (Y o)) j : ℤ) : ZMod (E.P ^ r)) = _
  rw [aux_eq_lem_9834]
  exact Int.cast_natCast _

end MeasureGaloisNs89

theorem card_sum_le_lem_52 : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r : ℕ) (b c : ι → aux_sym_4209 L) (q : ι → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (q i)) (D : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ r))
      (H : ∀ i, aux_sym_1797 → aux_sym_8728 E.w.D (E.auxDef_6353 r)), (Fintype.card ι : ℝ) ≤ E.Z ^ κ → (r : ℝ) ≤ E.Z ^ 3 →
      (∀ i, E.AuxNs2627 m (b i) (q i)) → (∀ i, E.AuxNs2627 m (c i) (q i)) →
      (∀ i, E.AuxNs421 m r (q i)) → (∀ i, q i * E.Υ ≤ E.top) →
      AuxNs2909 (fun ω => ((fun i : ι => X i ω), (fun i : ι => D i ω), (fun i : ι => H i ω))) →
      aux_sym_6129 (E.S.aux_sym_27 (aux_sym_9505 E.w.W (fun ω (i : ι) => D i ω))) (E.S.aux_sym_27 (E.finsetDef_88 c (fun _ => E.top) (fun i => E.zmodDef_105 r (D i) (H i) E.top))) ≤ ∑ i, sumDef_210 m (c i) + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨cF, hF⟩ := aux_sym_10207.AuxNs3964.AuxNs6675.aux_sym_10919 (L := L)
  refine ⟨k + κ + 3 + cF, ?_⟩
  intro E hE ι _ _ m r b c q _ X D G hι hr _hb hc h_step_51285 htop hU
  classical
  have hEF : E.AuxNs149 cF := hE.mono (by omega)
  have : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  have h_step_1054 : (0 : ℝ) < E.Z := by linarith
  have hZT : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ aux_sym_1266 (by omega : k + κ + 3 + cF ≠ 0)) hE.2.1
  have h_step_34835 : E.Z ^ κ ≤ E.sc.T :=
    le_trans (pow_le_pow_right₀ aux_sym_1266 (by omega : κ ≤ k + κ + 3 + cF)) hE.2.1
  have h_step_41466 : 0 < E.sc.T := by linarith
  set AuxStruct54 : aux_sym_1797 → (ι → aux_sym_8728 E.w.D (E.P ^ r)) := fun ω i => D i ω with h_step_21322
  set aux_sym_5986 : aux_sym_1797 → (ι → aux_sym_8728 E.w.D (E.auxDef_6353 r)) := fun ω i => G i ω with h_step_6257
  set D2 : ι → aux_sym_1797 → aux_sym_8728 E.w.D E.top := fun i => E.zmodDef_105 r (D i) (G i) E.top with aux_sym_8433
  set Z := aux_sym_352 AuxStruct54 aux_sym_5986 with h_step_28647
  have hXZ : AuxNs2909 (aux_sym_352 (fun ω (i : ι) => X i ω) Z) := hU
  have hZU : AuxNs2909 Z := aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_sym_10511 hXZ
  have h_step_24688 : AuxNs2909 (aux_sym_352 Z (fun ω (i : ι) => X i ω)) := AuxNs2909.swap hXZ
  have h_step_31681 : AuxNs2909 aux_sym_5986 := aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_sym_10511 hZU
  have h_step_25315 : r ≤ ⌈E.Z ^ 5⌉₊ := by
    have h_step_18467 : E.Z ^ 3 ≤ E.Z ^ 5 := pow_le_pow_right₀ aux_sym_1266 (by norm_num)
    exact_mod_cast (hr.trans h_step_18467).trans (Nat.le_ceil _)
  have hN : E.top = E.P ^ r * E.auxDef_6353 r := by
    unfold AuxNs3964.top AuxNs3964.auxDef_6353
    rw [← pow_add, Nat.add_sub_cancel' h_step_25315]
  let φ : (ι → aux_sym_8728 E.w.D (E.P ^ r)) × (ι → aux_sym_8728 E.w.D (E.auxDef_6353 r)) → (ι → aux_sym_8728 E.w.D E.top) :=
    fun p i j => (((p.1 i j).val + E.P ^ r * (p.2 i j).val : ℕ) : ZMod E.top)
  have hφ : Function.Bijective φ := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨d, h⟩ ⟨d', h'⟩ he
      have key : ∀ i j, d i j = d' i j ∧ h i j = h' i j := fun i j =>
        MeasureGaloisNs89.eq_of_zmod_lem_80 hN (congrFun (congrFun he i) j)
      simp only [Prod.mk.injEq]
      exact ⟨funext fun i => funext fun j => (key i j).1, funext fun i => funext fun j => (key i j).2⟩
    · simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card]
      rw [hN]
      ring
  have h_step_39459 : ∀ ω, (fun i => D2 i ω) = φ (Z ω) := by
    intro ω
    funext i j
    show (((E.aux_sym_81 r (D i) ω j).val + E.P ^ r * (G i ω j).val : ℕ) : ZMod E.top) =
      (((D i ω j).val + E.P ^ r * (G i ω j).val : ℕ) : ZMod E.top)
    rw [MeasureGaloisNs89.aux_lem_823, ZMod.natCast_zmod_val]
  have h_step_5609 : auxDef_10189 (fun ω i => D2 i ω) Z := fun ω ω' h =>
    (h_step_39459 ω).trans ((congrArg φ h).trans (h_step_39459 ω').symm)
  have h_step_47377 : auxDef_10189 Z (fun ω i => D2 i ω) := fun ω ω' h =>
    hφ.1 ((h_step_39459 ω).symm.trans (h.trans (h_step_39459 ω')))
  have h_step_24414 : AuxNs2909 (fun ω i => D2 i ω) := by
    have h2 := AuxNs2909.comp hZU (aux_lem_18682 (Equiv.ofBijective φ hφ))
    convert h2 using 1
    funext ω
    exact h_step_39459 ω
  obtain ⟨h_step_32337, h_step_41455⟩ := (aux_sym_4249.aux_sym_1256.aux_iff_lem_1763 (E := D2)).1 h_step_24414
  have h_step_42166 : 1 ≤ E.Υ :=
    Nat.one_le_iff_ne_zero.2 (by unfold AuxNs3964.Υ; exact pow_ne_zero _ E.p.1.P.prop.ne_zero)
  have hqt : ∀ i, q i ≤ E.top := fun i => le_trans (Nat.le_mul_of_pos_right _ h_step_42166) (htop i)
  have hft : ∀ i, E.AuxNs2627 m (c i) E.top := fun i => by
    have hs := h_step_51285 i
    refine (hF E hEF m r (c i) (hc i).1 (hc i).2.2.1 (hc i).2.1 (hc i).2.2.2.1 hr ⟨?_, ?_, Or.inr rfl⟩).1
    · exact hs.1.trans (by exact_mod_cast hqt i)
    · exact hs.2.1.trans (hqt i)
  have h_step_32598 : ∀ {a : aux_sym_4209 L} {qq : ℕ}, E.AuxNs2627 m a qq → AuxNs5212 E.w E.sc E.aux_sym_2847 E.B m a :=
    fun hf => ⟨hf.1, hf.2.1, E.g, E.aux_sym_7415, E.fld_2971, hf.2.2.2.1⟩
  set y : ι → E.w.W.M.F := fun i => E.ℛ.aux_sym_3555 (c i) E.top (D2 i) with hy
  have h_step_2463 : ∀ i, aux_sym_34 (D2 i) (y i) := fun i => E.ℛ.fix (D2 i) (h_step_32598 (hft i)) (hft i).2.2.2.2 (h_step_32337 i)
  have h_step_18367 : ∀ i, AuxNs3846 (y i) := fun i => E.ℛ.aux_sym_3123 (D2 i) (h_step_32598 (hft i)) (hft i).2.2.2.2 (h_step_32337 i)
  set β := aux_sym_4518 Finset.univ y with hβ
  set F : ι → E.w.W.M.F := fun i => aux_sym_9505 E.w.W (D2 i) with h_step_29193
  have h_step_10659 : ∀ i, aux_sym_34 (D2 i) (F i) := fun i => aux_sym_9660 (h_step_32337 i).1
  have h_step_45346 : ∀ i, AuxNs3846 (F i) := fun i => (aux_sym_9833.Field.AuxNs305.aux_lem_23461 (h := E.w.toAuxStruct6) (h_step_32337 i).1).aux_sym_3123
  have h_step_39879 : aux_sym_9505 E.w.W Z = aux_sym_4518 Finset.univ F := by
    rw [aux_sym_4249.aux_sym_1256.aux_eq_lem_12077 h_step_47377 h_step_5609]
    exact (aux_sym_9833.Field.AuxNs305.finset_eq_lem_162 E.w.toAuxStruct6 h_step_41455 fun i => (h_step_32337 i).1).symm
  have h_step_42243 : aux_sym_6129 β (aux_sym_9505 E.w.W Z) ≤
      ∑ i, sumDef_210 m (c i) + (Fintype.card ι : ℝ) * (E.sc.e * E.sc.T ^ 2) := by
    rw [h_step_39879, aux_sym_10207.AuxNs205.sum_eq_lem_800 h_step_24414 y F h_step_18367 h_step_45346 h_step_2463 h_step_10659]
    have hi : ∀ i, aux_sym_6129 (y i) (F i) ≤ sumDef_210 m (c i) + E.sc.e * E.sc.T ^ 2 := fun i => by
      have h := aux_sym_10207.AuxNs205.MeasureGaloisNs56.aux_le_lem_7872 E.ℛ (by have := hE.1; omega)
        (by have := hE.1; omega) (h_step_32598 (hft i)) (hft i).2.2.2.2 (h_step_32337 i)
      linarith [(abs_le.1 h).2]
    calc ∑ i, aux_sym_6129 (y i) (F i) ≤ ∑ i, (sumDef_210 m (c i) + E.sc.e * E.sc.T ^ 2) :=
          Finset.sum_le_sum fun i _ => hi i
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_step_27513 : ∀ i : ι, H aux_sym_5986 ≤ E.sc.T ^ 2 := fun i => by
    have hcard : (Fintype.card (ι → aux_sym_8728 E.w.D (E.auxDef_6353 r)) : ℝ) =
        ((E.auxDef_6353 r : ℝ) ^ Fintype.card E.w.D) ^ Fintype.card ι := by
      simp [Fintype.card_fun, ZMod.card]
    rw [AuxNs2909.H h_step_31681, hcard, Real.log_pow, Real.log_pow]
    have h_step_34399 : E.auxDef_6353 r ≤ E.top := by
      unfold AuxNs3964.auxDef_6353 AuxNs3964.top
      exact Nat.pow_le_pow_right E.p.1.P.prop.pos (Nat.sub_le _ _)
    have h_step_33379 : (0 : ℝ) < E.auxDef_6353 r := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have aux_sym_812 : Real.log (E.auxDef_6353 r) ≤ Real.log E.top :=
      Real.log_le_log h_step_33379 (by exact_mod_cast h_step_34399)
    have h_step_46413 : 0 ≤ Real.log (E.auxDef_6353 r) :=
      Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _))
    have hdl : (Fintype.card E.w.D : ℝ) * Real.log (E.auxDef_6353 r) ≤ E.sc.T :=
      le_trans (mul_le_mul_of_nonneg_left aux_sym_812 (by positivity)) (hft i).2.2.2.2.2
    calc (Fintype.card ι : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log (E.auxDef_6353 r)) ≤ E.sc.T * E.sc.T :=
          mul_le_mul (hι.trans h_step_34835) hdl (by positivity) h_step_41466.le
      _ = E.sc.T ^ 2 := by ring
  have aux_sym_8976 : -((Fintype.card ι : ℝ) * (E.sc.e * E.sc.T ^ 2)) ≤ aux_sym_6129 (aux_sym_9505 E.w.W aux_sym_5986) β := by
    have h1 := aux_sym_9833.Field.AuxNs305.AuxNs503.MeasureGaloisNs174.sum_le_of_finset_lem_82 E.w (aux_sym_9505 E.w.W aux_sym_5986) Finset.univ y
    have h2 : ∀ i, -(E.sc.e * E.sc.T ^ 2) ≤ aux_sym_6129 (aux_sym_9505 E.w.W aux_sym_5986) (y i) := fun i => by
      rw [aux_sym_10020.aux_sym_876]
      exact aux_sym_10207.AuxNs205.AuxNs6105.aux_le_lem_8864 E.ℛ (by have := hE.1; omega) (h_step_32598 (hft i))
        (hft i).2.2.2.2 (h_step_32337 i) h_step_31681.1 (h_step_27513 i)
    have h3 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h2 i
    simp only [Finset.sum_neg_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h3
    linarith
  obtain ⟨u₁, hu₁, ho₁, h_step_42868, -⟩ := aux_sym_10207.AuxNs2966.aux_lem_25785 (h := E.w.toAuxStruct6) h_step_24688 (1 : ℝ≥0)
  simp only [one_smul] at ho₁ h_step_42868
  have h_step_50834 : aux_sym_34 Z β := aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1103.aux_lem_6628 E.w _ fun i _ =>
    (h_step_2463 i).mono (fun o o' h => congrFun (h_step_5609 o o' h) i)
  have h_step_6261 : aux_sym_6440.AuxNs5301 (aux_sym_9505 E.w.W Z) u₁ β := h_step_42868 _ h_step_50834
  have h_step_14899 : aux_sym_9833.Field.AuxNs305.AuxNs6591 E.w.toAuxStruct6 (aux_sym_9505 E.w.W Z) := aux_sym_9833.Field.AuxNs305.aux_lem_23461 hZU.1
  have R := aux_sym_10207.AuxNs2966.aux_eq_lem_16120 E.S h_step_14899 hu₁ ho₁ h_step_6261
  have h_step_16059 := (aux_sym_10207.AuxNs2966.aux_eq_zero_lem_1051 E.S hZU).1
  have e1 : aux_sym_6129 (E.S.aux_sym_27 β) (E.S.aux_sym_27 (aux_sym_9505 E.w.W AuxStruct54)) + aux_sym_6129 (E.S.aux_sym_27 β) (E.S.aux_sym_27 (aux_sym_9505 E.w.W aux_sym_5986)) ≤
      aux_sym_6129 β (aux_sym_9505 E.w.W Z) := by
    calc _ ≤ aux_sym_6129 (E.S.aux_sym_27 β) (E.S.aux_sym_27 (aux_sym_9505 E.w.W AuxStruct54) ⊞₂ E.S.aux_sym_27 (aux_sym_9505 E.w.W aux_sym_5986)) :=
          aux_sym_10020.aux_lem_27896 (E.S.aux_sym_27 β) (E.S.aux_sym_27 (aux_sym_9505 E.w.W AuxStruct54)) (E.S.aux_sym_27 (aux_sym_9505 E.w.W aux_sym_5986))
      _ = aux_sym_6129 (E.S.aux_sym_27 β) (E.S.aux_sym_27 (aux_sym_9505 E.w.W Z)) := (congrArg (aux_sym_6129 (E.S.aux_sym_27 β)) h_step_16059).symm
      _ = aux_sym_6129 β (aux_sym_9505 E.w.W Z) := R.2.1
  have h_step_28291 : aux_sym_6129 (aux_sym_9505 E.w.W aux_sym_5986) β ≤ aux_sym_6129 (E.S.aux_sym_27 (aux_sym_9505 E.w.W aux_sym_5986)) (E.S.aux_sym_27 β) :=
    (aux_sym_4249.aux_sym_6440.aux_le_lem_396 _ _ _ _ _).1
  have e2 : -((Fintype.card ι : ℝ) * (E.sc.e * E.sc.T ^ 2)) ≤ aux_sym_6129 (E.S.aux_sym_27 β) (E.S.aux_sym_27 (aux_sym_9505 E.w.W aux_sym_5986)) := by
    rw [aux_sym_10020.aux_sym_876]
    exact aux_sym_8976.trans h_step_28291
  have aux_sym_9572 : (1 : ℝ) ≤ E.sc.T := by linarith
  have aux_sym_5406 : E.sc.T ^ (k + κ + 1 + 2) ≤ E.sc.T ^ E.aux_sym_2847 :=
    pow_le_pow_right₀ aux_sym_9572 (by have := hE.1; omega)
  have hbound : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ (k + κ + 1))⁻¹ := by
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.aux_sym_2847)⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right E.aux_sym_7415.1.1.1 (by positivity)
      _ ≤ (E.sc.T ^ (k + κ + 1 + 2))⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) aux_sym_5406) (by positivity)
      _ = (E.sc.T ^ (k + κ + 1))⁻¹ := by
          rw [pow_add _ (k + κ + 1) 2, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
      _ ≤ (E.Z ^ (k + κ + 1))⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ h_step_1054.le hZT _)
  have he0 : 0 ≤ E.sc.e * E.sc.T ^ 2 := by have := E.sc.aux_sym_1729; positivity
  have hn : (Fintype.card ι : ℝ) * (E.sc.e * E.sc.T ^ 2) ≤ (E.Z ^ (k + 1))⁻¹ := by
    calc (Fintype.card ι : ℝ) * (E.sc.e * E.sc.T ^ 2) ≤ E.Z ^ κ * (E.Z ^ (k + κ + 1))⁻¹ :=
          mul_le_mul hι hbound he0 (pow_pos h_step_1054 κ).le
      _ = (E.Z ^ (k + 1))⁻¹ := by
          rw [show k + κ + 1 = κ + (k + 1) by ring, pow_add, mul_inv, ← mul_assoc,
            mul_inv_cancel₀ (pow_pos h_step_1054 κ).ne', one_mul]
  have aux_sym_5944 : 2 * (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    rw [pow_succ, mul_inv]
    have h_step_12450 : E.Z⁻¹ ≤ 1 / 2 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [E.aux_sym_5516])
    have : 0 ≤ (E.Z ^ k)⁻¹ := (inv_pos.2 (pow_pos h_step_1054 k)).le
    nlinarith
  change aux_sym_6129 (E.S.aux_sym_27 (aux_sym_9505 E.w.W AuxStruct54)) (E.S.aux_sym_27 β) ≤ _
  rw [aux_sym_10020.aux_sym_876]
  linarith

end aux_sym_10207.AuxNs3964.AuxNs2437

end
