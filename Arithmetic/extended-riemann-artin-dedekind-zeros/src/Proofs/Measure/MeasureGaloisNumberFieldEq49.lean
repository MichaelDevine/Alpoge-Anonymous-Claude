module

public import Proofs.Measure.MeasureGaloisNumberField204
public import Proofs.Measure.MeasureGaloisNumberFieldLe136
public import Proofs.Measure.MeasureGaloisNumberFieldIff3
public import Proofs.Measure.MeasureZmodFilterLe30
public import Proofs.Measure.MeasureFinsetCard2
public import Proofs.NumberField.NumberFieldFinrankLinearMapEq3
public import Proofs.Ideal.IdealRingHomDistEq

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs5104
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem zmod_eq_lem_172 (E : AuxNs3964 L) (r : ℕ) {q : ℕ} (X : aux_sym_1797 → aux_sym_8728 E.w.D q) (o : aux_sym_1797) (j : E.w.D) :
    E.aux_sym_81 r X o j = (((X o j).val : ℤ) : ZMod (E.P ^ r)) := by
  simp only [AuxNs3964.aux_sym_81, zmodDef_268, AuxNs305.AuxNs1686.algHomDef_175, aux_eq_lem_9834]

theorem aux_lem_5862 (E : AuxNs3964 L) (r : ℕ) [NeZero (E.P ^ r)] (hr : r ≤ ⌈E.Z ^ 5⌉₊)
    (Y : aux_sym_1797 → aux_sym_8728 E.w.D E.top) (H : aux_sym_1797 → aux_sym_8728 E.w.D (E.auxDef_6353 r)) (h : AuxNs2909 (aux_sym_352 Y H)) :
    AuxNs2909 (aux_sym_352 (E.aux_sym_81 r Y) H) := by
  have hdvd : E.P ^ r ∣ E.top := pow_dvd_pow _ hr
  let g : ZMod E.top →+* ZMod (E.P ^ r) := ZMod.castHom hdvd (ZMod (E.P ^ r))
  have hg : Function.Surjective g := ZMod.ringHom_surjective g
  let aux_sym_10916 : aux_sym_8728 E.w.D E.top →+ aux_sym_8728 E.w.D (E.P ^ r) := AddMonoidHom.compLeft g.toAddMonoidHom E.w.D
  have h_step_234 : Function.Surjective aux_sym_10916 := fun y =>
    ⟨fun c => (hg (y c)).choose, funext fun c => (hg (y c)).choose_spec⟩
  let f : aux_sym_8728 E.w.D E.top × aux_sym_8728 E.w.D (E.auxDef_6353 r) →+ aux_sym_8728 E.w.D (E.P ^ r) × aux_sym_8728 E.w.D (E.auxDef_6353 r) :=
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
  rw [zmod_eq_lem_172, ZMod.cast_eq_val, Int.cast_natCast]

theorem aux_lem_31301 (E : AuxNs3964 L) (r : ℕ) [NeZero (E.P ^ r)] (hr : r ≤ ⌈E.Z ^ 5⌉₊)
    (Y : aux_sym_1797 → aux_sym_8728 E.w.D E.top) (H : aux_sym_1797 → aux_sym_8728 E.w.D (E.auxDef_6353 r)) (h : AuxNs2909 (aux_sym_352 Y H)) :
    AuxNs2909 (E.aux_decl_914 r Y H) := by
  have hp := aux_lem_5862 E r hr Y H h
  have key : ∀ (N : ℕ) [NeZero N], E.P ^ r * E.auxDef_6353 r = N →
      AuxNs2909 (fun o (j : E.w.D) => ((((E.aux_sym_81 r Y o j).val + E.P ^ r * (H o j).val : ℕ)) : ZMod N)) := by
    intro N _ hN
    subst hN
    exact (AuxNs205.aux_decl_914 (E.aux_sym_81 r Y) H hp).1
  exact key E.top (by simp only [AuxNs3964.auxDef_6353, AuxNs3964.top]; rw [← pow_add, Nat.add_sub_cancel' hr])

theorem aux_lem_24071 (E : AuxNs3964 L) (hE : E.AuxNs149 7) {m r : ℕ} (hs : E.AuxNs421 m r E.top) : aux_sym_7570 E.w E.sc m E.top := by
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  have aux_sym_9572 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.aux_sym_5686
  have hW := E.aux_sym_7415.1.2
  have hβ : 1 ≤ E.g.β := le_trans (one_le_pow₀ aux_sym_9572) hW.2.2.1
  have hlo : 1 ≤ E.sc.lo := le_trans (one_le_pow₀ (one_le_mul_of_one_le_of_one_le hβ aux_sym_9572)) hW.2.2.2.1
  have h_step_25930 : 5 ≤ E.P := E.aux_sym_10850
  have hP1 : (1 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast (by omega : 1 ≤ E.P)
  have h_step_2954 : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by rw [AuxNs3964.Υ, Nat.cast_pow]; exact E.fld_1571
  have h_step_42166 : (1 : ℝ) ≤ E.Υ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne E.Υ)
  have h_step_55298 : E.sc.lo ≤ (E.Υ : ℝ) ^ 2 := by
    have a1 : E.sc.lo ≤ E.sc.lo ^ 2 := le_self_pow₀ hlo (by norm_num)
    have a2 : (E.Υ : ℝ) ≤ (E.Υ : ℝ) ^ 2 := le_self_pow₀ h_step_42166 (by norm_num)
    linarith
  refine ⟨?_, ?_⟩
  · rcases le_or_gt 0 (E.sc.Y ^ m) with hY | hY
    · exact (mul_le_mul_of_nonneg_left h_step_55298 hY).trans hs.1
    · have : E.sc.Y ^ m * E.sc.lo ≤ 0 := by nlinarith
      exact this.trans (Nat.cast_nonneg _)
  · have h_step_28935 : (E.P : ℝ) ^ Fintype.card E.w.D ≤ E.Z := E.pow_le
    have hd : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ Real.log E.Z := by
      rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h_step_28935
    have h_step_55398 : Real.log E.Z ≤ E.Z := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have htop : Real.log (E.top : ℝ) = ⌈E.Z ^ 5⌉₊ * Real.log (E.P : ℝ) := by
      rw [AuxNs3964.top, Nat.cast_pow, Real.log_pow]
    have a1 : E.Z ≤ E.Z ^ 6 := le_self_pow₀ aux_sym_1266 (by norm_num)
    have a2 : 2 * E.Z ^ 6 ≤ E.Z ^ 7 := by
      rw [pow_succ]; nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ E.Z) 6, E.aux_sym_5516]
    rw [htop]
    calc (Fintype.card E.w.D : ℝ) * (⌈E.Z ^ 5⌉₊ * Real.log (E.P : ℝ))
        = ⌈E.Z ^ 5⌉₊ * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) := by ring
      _ ≤ (E.Z ^ 5 + 1) * E.Z := mul_le_mul hceil (hd.trans h_step_55398) (by positivity) (by positivity)
      _ = E.Z ^ 6 + E.Z := by ring
      _ ≤ E.Z ^ 7 := by linarith
      _ ≤ E.sc.T := hE.2.1

theorem dist_le_lem_203 : ∀ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ (m r : ℕ) (a : aux_sym_4209 L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → aux_sym_4209.aux_sym_7508 E.g m a → (r : ℝ) ≤ E.Z ^ 3 →
      E.AuxNs421 m r E.top → ∀ δ : ℝ, E.distDef_7 m r δ a → ∀ (Y Y' : aux_sym_1797 → aux_sym_8728 E.w.D E.top), AuxNs2909 Y → AuxNs2909 Y' →
        aux_sym_297 (fun o => E.aux_sym_81 r Y o ≠ E.aux_sym_81 r Y' o) ≤ E.sc.τ / 4 →
        dist (E.aux_sym_74 a E.top Y) (E.aux_sym_74 a E.top Y') ≤ 2 * δ + (E.Z ^ k)⁻¹ := by
  intro k
  refine ⟨k + 7, ?_⟩
  intro E hE m r a hm h_step_38147 hmn ha hr hs δ hT Y Y' hY hY' hres
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  have aux_sym_9572 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.aux_sym_5686
  haveI : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have h_step_32667 : r ≤ ⌈E.Z ^ 5⌉₊ := by
    have h_step_18467 : E.Z ^ 3 ≤ E.Z ^ 5 := pow_le_pow_right₀ aux_sym_1266 (by norm_num)
    exact_mod_cast hr.trans (h_step_18467.trans (Nat.le_ceil _))
  obtain ⟨H, hH, hind⟩ := AuxNs205.aux_exists_lem_103 (fun i : Fin 2 => ![Y, Y'] i)
    (fun i => by fin_cases i; exacts [hY.1, hY'.1]) (aux_sym_8728 E.w.D (E.auxDef_6353 r))
  have h_step_55675 : ∀ i : Fin 2, auxDef_10189 (![Y, Y'] i) (fun o (i' : Fin 2) => ![Y, Y'] i' o) :=
    fun i ω ω' h => congrFun h i
  have h_step_46316 : AuxNs2909 (aux_sym_352 Y H) := AuxNs1721.aux_lem_10183 hY hH (Indep.mono hind (h_step_55675 0) (AuxNs1721.aux_lem_22342 H))
  have h_step_8091 : AuxNs2909 (aux_sym_352 Y' H) :=
    AuxNs1721.aux_lem_10183 hY' hH (Indep.mono hind (h_step_55675 1) (AuxNs1721.aux_lem_22342 H))
  have h1 := hT hs Y H h_step_46316
  have h2 := hT hs Y' H h_step_8091
  have hU := aux_lem_31301 E r h_step_32667 Y H h_step_46316
  have hU' := aux_lem_31301 E r h_step_32667 Y' H h_step_8091
  have hsub : aux_sym_297 (fun o => E.w.algHomDef_175 1 (E.aux_decl_914 r Y H) o ≠ E.w.algHomDef_175 1 (E.aux_decl_914 r Y' H) o) ≤
      aux_sym_297 (fun o => E.aux_sym_81 r Y o ≠ E.aux_sym_81 r Y' o) :=
    AuxNs1721.aux_le_lem_3747 (fun o aux_sym_8036 heq => aux_sym_8036 (by
      have hx : E.aux_decl_914 r Y H o = E.aux_decl_914 r Y' H o := by
        funext j
        show ((((E.aux_sym_81 r Y o j).val + E.P ^ r * (H o j).val : ℕ)) : ZMod E.top) =
          ((((E.aux_sym_81 r Y' o j).val + E.P ^ r * (H o j).val : ℕ)) : ZMod E.top)
        rw [heq]
      show aux_sym_1850 (E.w.aux_decl_33 1) (E.aux_decl_914 r Y H o) = aux_sym_1850 (E.w.aux_decl_33 1) (E.aux_decl_914 r Y' H o)
      rw [hx]))
  have h_step_43093 : aux_sym_297 (fun o => E.w.algHomDef_175 1 (E.aux_decl_914 r Y H) o ≠ E.w.algHomDef_175 1 (E.aux_decl_914 r Y' H) o) ≤ E.sc.τ / 2 := by
    linarith [E.sc.aux_sym_3445]
  have aux_sym_7163 : AuxNs5212 E.w E.sc E.aux_sym_2847 E.B m a := ⟨hm, hmn, E.g, E.aux_sym_7415, E.fld_2971, ha⟩
  have hc1 : 1 ≤ E.aux_sym_2847 := le_trans (by omega) hE.1
  have hadm := aux_lem_24071 E (hE.mono (by omega)) hs
  have h_step_42453 := E.ℛ.dist_le_lem_229 hc1 aux_sym_7163 hadm hadm hU hU' h_step_43093
  have he : E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ k)⁻¹ := by
    have he1 : E.sc.e ≤ (E.sc.T ^ E.aux_sym_2847)⁻¹ := E.aux_sym_7415.1.1.1
    have hcR : k + 2 ≤ E.aux_sym_2847 := le_trans (by omega) hE.1
    have h_step_41466 : 0 < E.sc.T := by linarith
    have hZT : E.Z ≤ E.sc.T := (le_self_pow₀ aux_sym_1266 (by omega)).trans hE.2.1
    calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ E.aux_sym_2847)⁻¹ * E.sc.T ^ 2 := mul_le_mul_of_nonneg_right he1 (by positivity)
      _ ≤ (E.sc.T ^ (k + 2))⁻¹ * E.sc.T ^ 2 :=
          mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 hcR)) (by positivity)
      _ = (E.sc.T ^ k)⁻¹ := by
          rw [pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
      _ ≤ (E.Z ^ k)⁻¹ := inv_anti₀ (pow_pos (by linarith) k) (pow_le_pow_left₀ (by linarith) hZT k)
  have hmid : dist (E.aux_sym_74 a E.top (E.aux_decl_914 r Y H)) (E.aux_sym_74 a E.top (E.aux_decl_914 r Y' H)) ≤ E.sc.e * E.sc.T ^ 2 :=
    (E.S.res.dist_le_lem_162 _ _).trans h_step_42453
  calc dist (E.aux_sym_74 a E.top Y) (E.aux_sym_74 a E.top Y')
      ≤ dist (E.aux_sym_74 a E.top Y) (E.aux_sym_74 a E.top (E.aux_decl_914 r Y H)) +
          dist (E.aux_sym_74 a E.top (E.aux_decl_914 r Y H)) (E.aux_sym_74 a E.top (E.aux_decl_914 r Y' H)) +
          dist (E.aux_sym_74 a E.top (E.aux_decl_914 r Y' H)) (E.aux_sym_74 a E.top Y') := dist_triangle4 _ _ _ _
    _ ≤ 2 * δ + (E.Z ^ k)⁻¹ := by
        rw [dist_comm (E.aux_sym_74 a E.top (E.aux_decl_914 r Y' H))]
        linarith

end aux_sym_10207.AuxNs3964.AuxNs5104

end
