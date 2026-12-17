module

public import Proofs.Measure.MeasureGaloisNumberField204
public import Proofs.Measure.MeasureGaloisNumberField168
public import Proofs.Measure.MeasureGaloisNumberFieldIff3
public import Proofs.Measure.MeasureZmodFilterLe30
public import Proofs.Measure.MeasureFinsetCard2
public import Proofs.NumberField.NumberFieldFinrankLinearMapEq3

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.MeasureGaloisNs145
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_lem_823 (E : AuxNs3964 L) (r : ℕ) {q : ℕ} (X : aux_sym_1797 → aux_sym_8728 E.w.D q) (o : aux_sym_1797) (j : E.w.D) :
    E.aux_sym_81 r X o j = (((X o j).val : ℤ) : ZMod (E.P ^ r)) := by
  simp only [AuxNs3964.aux_sym_81, zmodDef_268, AuxNs305.AuxNs1686.algHomDef_175, aux_eq_lem_9834]

theorem aux_eq_lem_13839 (E : AuxNs3964 L) {q q' : ℕ} (X : aux_sym_1797 → aux_sym_8728 E.w.D q) (X' : aux_sym_1797 → aux_sym_8728 E.w.D q') (o : aux_sym_1797)
    (h : ∀ j, (X o j).val = (X' o j).val) : E.w.algHomDef_175 1 X o = E.w.algHomDef_175 1 X' o := by
  simp only [AuxNs305.AuxNs1686.algHomDef_175, aux_sym_9833.Field.aux_sym_1850, h]

theorem aux_eq_lem_15983 (E : AuxNs3964 L) (r : ℕ) {q q' : ℕ} (X : aux_sym_1797 → aux_sym_8728 E.w.D q) (X' : aux_sym_1797 → aux_sym_8728 E.w.D q')
    (o : aux_sym_1797) (h : ∀ j, (X o j).val = (X' o j).val) : E.aux_sym_81 r X o = E.aux_sym_81 r X' o := by
  funext j
  rw [aux_lem_823, aux_lem_823, h]

theorem aux_lem_5862 (E : AuxNs3964 L) (r : ℕ) [NeZero (E.P ^ r)] {N K : ℕ} [NeZero N] [NeZero K]
    (hdvd : E.P ^ r ∣ N) (Y : aux_sym_1797 → aux_sym_8728 E.w.D N) (H : aux_sym_1797 → aux_sym_8728 E.w.D K) (h : AuxNs2909 (aux_sym_352 Y H)) :
    AuxNs2909 (aux_sym_352 (E.aux_sym_81 r Y) H) := by
  let g : ZMod N →+* ZMod (E.P ^ r) := ZMod.castHom hdvd (ZMod (E.P ^ r))
  have hg : Function.Surjective g := ZMod.ringHom_surjective g
  let aux_sym_10916 : aux_sym_8728 E.w.D N →+ aux_sym_8728 E.w.D (E.P ^ r) := AddMonoidHom.compLeft g.toAddMonoidHom E.w.D
  have h_step_234 : Function.Surjective aux_sym_10916 := fun y =>
    ⟨fun c => (hg (y c)).choose, funext fun c => (hg (y c)).choose_spec⟩
  let f : aux_sym_8728 E.w.D N × aux_sym_8728 E.w.D K →+ aux_sym_8728 E.w.D (E.P ^ r) × aux_sym_8728 E.w.D K :=
    aux_sym_10916.prodMap (AddMonoidHom.id _)
  have hf : Function.Surjective f := by
    rintro ⟨y, v⟩
    obtain ⟨x, hx⟩ := h_step_234 y
    exact ⟨(x, v), by simp [f, hx]⟩
  have hu := AuxNs2909.comp h (aux_lem_30302 f hf)
  convert hu using 1
  funext o
  refine Prod.ext ?_ rfl
  funext j
  show E.aux_sym_81 r Y o j = ZMod.cast (Y o j)
  rw [aux_lem_823, ZMod.cast_eq_val, Int.cast_natCast]

theorem aux_eq_lem_8676 (E : AuxNs3964 L) {r : ℕ} (hr : r ≤ ⌈E.Z ^ 5⌉₊) : E.P ^ r * E.auxDef_6353 r = E.top := by
  simp only [AuxNs3964.auxDef_6353, AuxNs3964.top]
  rw [← pow_add, Nat.add_sub_cancel' hr]

theorem aux_lem_15968 (E : AuxNs3964 L) (r : ℕ) [NeZero (E.P ^ r)] (hr : r ≤ ⌈E.Z ^ 5⌉₊) {N : ℕ} [NeZero N]
    (hdvd : E.P ^ r ∣ N) (Y : aux_sym_1797 → aux_sym_8728 E.w.D N) (H : aux_sym_1797 → aux_sym_8728 E.w.D (E.auxDef_6353 r)) (h : AuxNs2909 (aux_sym_352 Y H)) :
    AuxNs2909 (E.zmodDef_105 r Y H E.top) := by
  have hp := aux_lem_5862 E r hdvd Y H h
  have key : ∀ (N' : ℕ) [NeZero N'], E.P ^ r * E.auxDef_6353 r = N' →
      AuxNs2909 (fun o (j : E.w.D) => ((((E.aux_sym_81 r Y o j).val + E.P ^ r * (H o j).val : ℕ)) : ZMod N')) := by
    intro N' _ hN
    subst hN
    exact (AuxNs205.aux_decl_914 (E.aux_sym_81 r Y) H hp).1
  exact key E.top (aux_eq_lem_8676 E hr)

theorem aux_eq_lem_891 (E : AuxNs3964 L) (r : ℕ) [NeZero (E.P ^ r)] (hr : r ≤ ⌈E.Z ^ 5⌉₊) {N : ℕ}
    (Y : aux_sym_1797 → aux_sym_8728 E.w.D N) (H : aux_sym_1797 → aux_sym_8728 E.w.D (E.auxDef_6353 r)) (o : aux_sym_1797) :
    E.aux_sym_81 r (E.zmodDef_105 r Y H E.top) o = E.aux_sym_81 r Y o := by
  funext j
  have htop := aux_eq_lem_8676 E hr
  have hlt : (E.aux_sym_81 r Y o j).val + E.P ^ r * (H o j).val < E.top := by
    have h1 := ZMod.val_lt (E.aux_sym_81 r Y o j)
    have h2 := ZMod.val_lt (H o j)
    rw [← htop]
    calc (E.aux_sym_81 r Y o j).val + E.P ^ r * (H o j).val < E.P ^ r + E.P ^ r * (H o j).val := by omega
      _ = E.P ^ r * ((H o j).val + 1) := by ring
      _ ≤ E.P ^ r * E.auxDef_6353 r := Nat.mul_le_mul_left _ h2
  rw [aux_lem_823]
  simp only [AuxNs3964.zmodDef_105]
  rw [ZMod.val_cast_of_lt hlt, Int.cast_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul,
    add_zero, ZMod.natCast_zmod_val]

def aux_decl_351 (Ω M : ℕ) (x : ZMod Ω × ZMod M) : ZMod (Ω * M) := ((x.1.val + Ω * x.2.val : ℕ) : ZMod (Ω * M))

theorem eq_of_zmod_lem_138 {Ω M : ℕ} [NeZero Ω] [NeZero M] (x : ZMod Ω × ZMod M) : (aux_decl_351 Ω M x).val = x.1.val + Ω * x.2.val := by
  apply ZMod.val_cast_of_lt
  have h1 := ZMod.val_lt x.1
  have h2 := ZMod.val_lt x.2
  calc x.1.val + Ω * x.2.val < Ω + Ω * x.2.val := by omega
    _ = Ω * (x.2.val + 1) := by ring
    _ ≤ Ω * M := Nat.mul_le_mul_left _ h2

theorem aux_injective_lem_50 {Ω M : ℕ} [NeZero Ω] [NeZero M] : Function.Injective (aux_decl_351 Ω M) := by
  intro x y h
  have aux_sym_6589 := congrArg ZMod.val h
  rw [eq_of_zmod_lem_138, eq_of_zmod_lem_138] at aux_sym_6589
  have h1 := ZMod.val_lt x.1
  have h2 := ZMod.val_lt y.1
  have e1 : x.1.val = y.1.val := by
    have := congrArg (· % Ω) aux_sym_6589
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at this
    exact this
  have e2 : x.2.val = y.2.val := by
    have h_step_54887 : 0 < Ω := Nat.pos_of_ne_zero (NeZero.ne Ω)
    rw [e1] at aux_sym_6589
    exact Nat.eq_of_mul_eq_mul_left h_step_54887 (Nat.add_left_cancel aux_sym_6589)
  exact Prod.ext (ZMod.val_injective _ e1) (ZMod.val_injective _ e2)

def zmodCardDef_3 (D : Type) [Fintype D] [DecidableEq D] (Ω M : ℕ) [NeZero Ω] [NeZero M] :
    aux_sym_8728 D Ω × aux_sym_8728 D M ≃ aux_sym_8728 D (Ω * M) :=
  Equiv.ofBijective (fun x j => aux_decl_351 Ω M (x.1 j, x.2 j)) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun x y h => ?_, ?_⟩
    · have h' : ∀ j, (x.1 j, x.2 j) = (y.1 j, y.2 j) := fun j => aux_injective_lem_50 (congrFun h j)
      exact Prod.ext (funext fun j => (Prod.mk.inj (h' j)).1) (funext fun j => (Prod.mk.inj (h' j)).2)
    · simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, mul_pow])

theorem aux_eq_lem_6552 (E : AuxNs3964 L) (r : ℕ) {Ω M : ℕ} [NeZero Ω] [NeZero M] (hdvd : E.P ^ r ∣ Ω)
    (X : aux_sym_1797 → aux_sym_8728 E.w.D Ω) (V : aux_sym_1797 → aux_sym_8728 E.w.D M) (o : aux_sym_1797) :
    E.aux_sym_81 r (MeasureGaloisNs42.lift X V) o = E.aux_sym_81 r X o := by
  funext j
  have aux_sym_6589 : (MeasureGaloisNs42.lift X V o j).val = (X o j).val + Ω * (V o j).val := eq_of_zmod_lem_138 (X o j, V o j)
  have h0 : ((Ω : ℕ) : ZMod (E.P ^ r)) = 0 := by
    obtain ⟨t, ht⟩ := hdvd
    rw [ht, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  rw [aux_lem_823, aux_lem_823, aux_sym_6589, Int.cast_natCast, Int.cast_natCast, Nat.cast_add, Nat.cast_mul, h0, zero_mul, add_zero]

theorem aux_lem_23896 (E : AuxNs3964 L) (hE : E.AuxNs149 7) {m N : ℕ} (aux_sym_6804 : 0 < N) (hN : N ≤ E.top)
    (hY : E.sc.Y ^ m * E.sc.lo ≤ N) : aux_sym_7570 E.w E.sc m N := by
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  refine ⟨hY, ?_⟩
  have h_step_28935 : (E.P : ℝ) ^ Fintype.card E.w.D ≤ E.Z := E.pow_le
  have hP0 : (0 : ℝ) < E.P := by exact_mod_cast (lt_of_lt_of_le (by norm_num) E.aux_sym_10850 : 0 < E.P)
  have hd : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ Real.log E.Z := by
    rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h_step_28935
  have h_step_55398 : Real.log E.Z ≤ E.Z := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have htop : Real.log (E.top : ℝ) = ⌈E.Z ^ 5⌉₊ * Real.log (E.P : ℝ) := by
    rw [AuxNs3964.top, Nat.cast_pow, Real.log_pow]
  have h_step_33088 : Real.log (N : ℝ) ≤ Real.log (E.top : ℝ) :=
    Real.log_le_log (by exact_mod_cast aux_sym_6804) (by exact_mod_cast hN)
  have a2 : 2 * E.Z ^ 6 ≤ E.Z ^ 7 := by
    rw [pow_succ]; nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ E.Z) 6, E.aux_sym_5516]
  have a1 : E.Z ≤ E.Z ^ 6 := le_self_pow₀ aux_sym_1266 (by norm_num)
  calc (Fintype.card E.w.D : ℝ) * Real.log (N : ℝ)
      ≤ (Fintype.card E.w.D : ℝ) * Real.log (E.top : ℝ) := mul_le_mul_of_nonneg_left h_step_33088 (by positivity)
    _ = ⌈E.Z ^ 5⌉₊ * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) := by rw [htop]; ring
    _ ≤ (E.Z ^ 5 + 1) * E.Z := mul_le_mul hceil (hd.trans h_step_55398) (by positivity) (by positivity)
    _ = E.Z ^ 6 + E.Z := by ring
    _ ≤ E.Z ^ 7 := by linarith
    _ ≤ E.sc.T := hE.2.1

theorem aux_le_lem_3033 (E : AuxNs3964 L) {j : ℕ} (hj : j + 2 ≤ E.aux_sym_2847) (hZT : E.Z ≤ E.sc.T) :
    E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ j)⁻¹ := by
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  have aux_sym_9572 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.aux_sym_5686
  have he1 : E.sc.e ≤ (E.sc.T ^ E.aux_sym_2847)⁻¹ := E.aux_sym_7415.1.1.1
  have h_step_41466 : 0 < E.sc.T := by linarith
  calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.aux_sym_2847)⁻¹ * E.sc.T ^ 2 := mul_le_mul_of_nonneg_right he1 (by positivity)
    _ ≤ (E.sc.T ^ (j + 2))⁻¹ * E.sc.T ^ 2 :=
        mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 hj)) (by positivity)
    _ = (E.sc.T ^ j)⁻¹ := by
        rw [pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
    _ ≤ (E.Z ^ j)⁻¹ := inv_anti₀ (pow_pos (by linarith) j) (pow_le_pow_left₀ (by linarith) hZT j)

theorem aux_le_lem_6928 {Z : ℝ} (aux_sym_5944 : 3 ≤ Z) (j : ℕ) : 3 * (Z ^ (j + 1))⁻¹ ≤ (Z ^ j)⁻¹ := by
  have h_step_1054 : 0 < Z := by linarith
  have h0 : 0 < (Z ^ j)⁻¹ := by positivity
  have h3 : 3 * Z⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one h_step_1054]; exact aux_sym_5944
  rw [pow_succ, mul_inv]
  calc 3 * ((Z ^ j)⁻¹ * Z⁻¹) = (Z ^ j)⁻¹ * (3 * Z⁻¹) := by ring
    _ ≤ (Z ^ j)⁻¹ * 1 := mul_le_mul_of_nonneg_left h3 h0.le
    _ = (Z ^ j)⁻¹ := mul_one _

end aux_sym_10207.AuxNs3964.MeasureGaloisNs145

end
