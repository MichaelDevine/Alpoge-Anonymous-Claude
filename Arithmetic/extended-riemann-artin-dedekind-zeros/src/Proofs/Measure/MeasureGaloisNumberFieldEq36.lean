module
public import Proofs.Measure.MeasureGaloisNumberFieldExists18
public import Proofs.Measure.MeasureGaloisNumberFieldLe184
public import Proofs.Galois.GaloisNumberFieldDistEq7
public import Proofs.Measure.MeasureGaloisNumberFieldEq101
public import Proofs.Measure.MeasureZmodNnrealEq5
public import Proofs.Matrix.MatrixZmodPrimeEq25

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs1842.AuxNs5876
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_lem_14974 {a M N : ℕ} [NeZero a] [NeZero M] (hN : N = a * M) {z z' : ZMod a} {h h' : ZMod M}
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

theorem zmod_eq_lem_123 (E : AuxNs3964 L) (r : ℕ) {q : ℕ} (Y : aux_sym_1797 → aux_sym_8728 E.w.D q) (o : aux_sym_1797) (j : E.w.D) :
    E.aux_sym_81 r Y o j = ((Y o j).val : ZMod (E.P ^ r)) := by
  show (((E.w.aux_decl_33 1).repr (aux_sym_1850 (E.w.aux_decl_33 1) (Y o)) j : ℤ) : ZMod (E.P ^ r)) = _
  rw [aux_eq_lem_9834]
  exact Int.cast_natCast _

theorem aux_le_lem_9489 (k : ℕ) : ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c → E.sc.e * E.sc.T ^ 2 ≤ (E.Z ^ k)⁻¹ := by
  refine ⟨k + 2, fun E hE => ?_⟩
  obtain ⟨hcR, hZT, -⟩ := hE
  have aux_sym_9572 : (1 : ℝ) ≤ E.sc.T := by linarith [E.sc.aux_sym_5686]
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := by linarith [E.aux_sym_5516]
  have h_step_36643 : E.Z ≤ E.sc.T := le_trans (le_self_pow₀ aux_sym_1266 (by omega)) hZT
  have he : E.sc.e ≤ (E.sc.T ^ E.aux_sym_2847)⁻¹ := E.aux_sym_7415.1.1.1
  have h_step_13241 : E.sc.T ^ (k + 2) ≤ E.sc.T ^ E.aux_sym_2847 := pow_le_pow_right₀ aux_sym_9572 hcR
  have h_step_41466 : 0 < E.sc.T := by linarith
  calc E.sc.e * E.sc.T ^ 2 ≤ (E.sc.T ^ (k + 2))⁻¹ * E.sc.T ^ 2 := by
        gcongr
        exact he.trans (inv_anti₀ (by positivity) h_step_13241)
    _ = (E.sc.T ^ k)⁻¹ := by
        rw [pow_add]
        field_simp
    _ ≤ (E.Z ^ k)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ (by linarith) h_step_36643 k)

theorem aux_lem_21273 (E : AuxNs3964 L) {ι : Type} [Fintype ι] [DecidableEq ι] (r e : ℕ) (aux_sym_8919 : r ≤ e)
    (X : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ e))
    (H H' : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ e))
    (hU : AuxNs2909 (fun ω => ((X ω, Y ω, H ω, fun z => T z ω), H' ω))) :
    AuxNs2909 (aux_sym_352 (E.aux_sym_10502 (E.zmodDef_105 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) (E.aux_sym_10502 X Y)) (E.aux_sym_10502 X Y)) := by
  have h_step_25364 : NeZero (E.P ^ r) := ⟨fun h => NeZero.ne (E.P ^ e * E.Υ ^ 2)
    (by rw [show e = r + (e - r) by omega, pow_add, h, zero_mul, zero_mul])⟩
  have hN : E.P ^ e * E.Υ ^ 4 = E.P ^ r * (E.P ^ (e - r) * E.Υ ^ 4) := by
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' aux_sym_8919]
  have hdvd : E.P ^ r ∣ E.P ^ e := pow_dvd_pow _ aux_sym_8919
  have h_step_53786 : E.P ^ r ∣ E.P ^ e * E.Υ ^ 2 := Dvd.dvd.mul_right hdvd _
  let g : ZMod (E.P ^ e) →+* ZMod (E.P ^ r) := ZMod.castHom hdvd (ZMod (E.P ^ r))
  let g' : ZMod (E.P ^ e * E.Υ ^ 2) →+* ZMod (E.P ^ r) := ZMod.castHom h_step_53786 (ZMod (E.P ^ r))
  have hg : Function.Surjective g := ZMod.ringHom_surjective g
  let aux_sym_10916 : aux_sym_8728 E.w.D (E.P ^ e) →+ aux_sym_8728 E.w.D (E.P ^ r) := AddMonoidHom.compLeft g.toAddMonoidHom E.w.D
  have h_step_234 : Function.Surjective aux_sym_10916 := fun y =>
    ⟨fun c => (hg (y c)).choose, funext fun c => (hg (y c)).choose_spec⟩
  let aux_sym_1305 : ((aux_sym_8728 E.w.D (E.P ^ e * E.Υ ^ 2) × aux_sym_8728 E.w.D (E.P ^ e) × aux_sym_8728 E.w.D (E.P ^ (e - r) * E.Υ ^ 4) ×
      (ι → aux_sym_8728 E.w.D (E.P ^ e))) × aux_sym_8728 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) →+
      aux_sym_8728 E.w.D (E.P ^ e * E.Υ ^ 2) × aux_sym_8728 E.w.D (E.P ^ e) × aux_sym_8728 E.w.D (E.P ^ (e - r) * E.Υ ^ 4) :=
    ((AddMonoidHom.fst _ _).comp (AddMonoidHom.fst _ _)).prod
      (((AddMonoidHom.fst _ _).comp ((AddMonoidHom.snd _ _).comp (AddMonoidHom.fst _ _))).prod (AddMonoidHom.snd _ _))
  have aux_sym_706 : Function.Surjective aux_sym_1305 := by
    rintro ⟨x, y, h⟩
    exact ⟨((x, y, 0, 0), h), by simp [aux_sym_1305]⟩
  have h0 := AuxNs2909.comp hU (aux_lem_30302 aux_sym_1305 aux_sym_706)
  let ψ : aux_sym_8728 E.w.D (E.P ^ e * E.Υ ^ 2) × aux_sym_8728 E.w.D (E.P ^ e) × aux_sym_8728 E.w.D (E.P ^ (e - r) * E.Υ ^ 4) →
      aux_sym_8728 E.w.D (E.P ^ e * E.Υ ^ 2) × aux_sym_8728 E.w.D (E.P ^ e) × aux_sym_8728 E.w.D (E.P ^ (e - r) * E.Υ ^ 4) :=
    fun q => (fun j => q.1 j + (((q.2.1 j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 2)), q.2.1, q.2.2)
  have hψ : Function.Bijective ψ := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, rfl⟩
    rintro ⟨x, y, h⟩ ⟨x', y', h'⟩ he
    simp only [ψ, Prod.mk.injEq] at he
    obtain ⟨hx, rfl, rfl⟩ := he
    have : x = x' := funext fun j => add_right_cancel (congrFun hx j)
    subst this
    rfl
  have h1 := AuxNs2909.comp h0 (aux_lem_18682 (Equiv.ofBijective ψ hψ))
  let f2 : aux_sym_8728 E.w.D (E.P ^ e * E.Υ ^ 2) × aux_sym_8728 E.w.D (E.P ^ e) × aux_sym_8728 E.w.D (E.P ^ (e - r) * E.Υ ^ 4) →+
      aux_sym_8728 E.w.D (E.P ^ e * E.Υ ^ 2) × aux_sym_8728 E.w.D (E.P ^ r) × aux_sym_8728 E.w.D (E.P ^ (e - r) * E.Υ ^ 4) :=
    (AddMonoidHom.id _).prodMap (aux_sym_10916.prodMap (AddMonoidHom.id _))
  have hf2 : Function.Surjective f2 := by
    rintro ⟨x, y, h⟩
    obtain ⟨y', hy'⟩ := h_step_234 y
    exact ⟨(x, y', h), by simp [f2, hy']⟩
  have h2 := AuxNs2909.comp h1 (aux_lem_30302 f2 hf2)
  let φ : aux_sym_8728 E.w.D (E.P ^ e * E.Υ ^ 2) × aux_sym_8728 E.w.D (E.P ^ r) × aux_sym_8728 E.w.D (E.P ^ (e - r) * E.Υ ^ 4) →
      aux_sym_8728 E.w.D (E.P ^ e * E.Υ ^ 4) × aux_sym_8728 E.w.D (E.P ^ e * E.Υ ^ 2) := fun q =>
    (fun j => (((q.2.1 j - g' (q.1 j)).val + E.P ^ r * (q.2.2 j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4)) +
      (((q.1 j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4)), q.1)
  have hφ : Function.Bijective φ := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, z, h⟩ ⟨u', z', h'⟩ he
      simp only [φ, Prod.mk.injEq] at he
      obtain ⟨hw, rfl⟩ := he
      have key : ∀ j, z j - g' (u j) = z' j - g' (u j) ∧ h j = h' j := fun j =>
        aux_lem_14974 hN (add_right_cancel (congrFun hw j))
      have hz : z = z' := funext fun j => sub_left_inj.mp (key j).1
      have hh : h = h' := funext fun j => (key j).2
      subst hz
      subst hh
      rfl
    · simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card]
      rw [hN, mul_pow]
      ring
  have h3 := AuxNs2909.comp h2 (aux_lem_18682 (Equiv.ofBijective φ hφ))
  convert h3 using 1
  funext ω
  refine Prod.ext ?_ rfl
  funext j
  show (((E.aux_sym_81 r (fun ω j => -X ω j) ω j).val + E.P ^ r * (H' ω j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4)) +
      (((X ω j + (((Y ω j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 2))).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4)) =
    (((g (Y ω j) - g' (X ω j + (((Y ω j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 2)))).val + E.P ^ r * (H' ω j).val : ℕ) :
        ZMod (E.P ^ e * E.Υ ^ 4)) +
      (((X ω j + (((Y ω j).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 2))).val : ℕ) : ZMod (E.P ^ e * E.Υ ^ 4))
  congr 4
  rw [zmod_eq_lem_123, map_add, map_natCast]
  simp only [g, g', ZMod.castHom_apply, ZMod.cast_eq_val]
  rw [show (((-X ω j).val : ℕ) : ZMod (E.P ^ r)) = ZMod.cast (-X ω j) from (ZMod.cast_eq_val _).symm,
    ZMod.cast_neg h_step_53786, ZMod.cast_eq_val]
  ring

theorem aux_lem_22308 (E : AuxNs3964 L) {ι : Type} [Fintype ι] [DecidableEq ι] (r e : ℕ) (aux_sym_8919 : r ≤ e)
    (X : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ e * E.Υ ^ 2)) (Y : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ e))
    (H H' : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) (T : ι → aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ e))
    (hU : AuxNs2909 (fun ω => ((X ω, Y ω, H ω, fun z => T z ω), H' ω))) :
    AuxNs2909 (E.zmodDef_105 r (fun ω j => -X ω j) H' (E.P ^ e * E.Υ ^ 4)) := by
  have : NeZero (E.P ^ r) := ⟨fun h => NeZero.ne (E.P ^ e * E.Υ ^ 2)
    (by rw [show e = r + (e - r) by omega, pow_add, h, zero_mul, zero_mul])⟩
  have hdvd : E.P ^ r ∣ E.P ^ e * E.Υ ^ 2 := Dvd.dvd.mul_right (pow_dvd_pow _ aux_sym_8919) _
  let f : ((aux_sym_8728 E.w.D (E.P ^ e * E.Υ ^ 2) × aux_sym_8728 E.w.D (E.P ^ e) × aux_sym_8728 E.w.D (E.P ^ (e - r) * E.Υ ^ 4) ×
      (ι → aux_sym_8728 E.w.D (E.P ^ e))) × aux_sym_8728 E.w.D (E.P ^ (e - r) * E.Υ ^ 4)) →+
      aux_sym_8728 E.w.D (E.P ^ e * E.Υ ^ 2) × aux_sym_8728 E.w.D (E.P ^ (e - r) * E.Υ ^ 4) :=
    (-((AddMonoidHom.fst _ _).comp (AddMonoidHom.fst _ _))).prod (AddMonoidHom.snd _ _)
  have hf : Function.Surjective f := by
    rintro ⟨y, v⟩
    exact ⟨((-y, 0, 0, 0), v), by simp [f]⟩
  have hu := AuxNs2909.comp hU (aux_lem_30302 f hf)
  have h_step_16059 : AuxNs2909 (aux_sym_352 (fun ω j => -X ω j) H') := by
    convert hu using 1
    funext ω
    rfl
  have hp := MeasureGaloisNs145.aux_lem_5862 E r hdvd _ H' h_step_16059
  have key : ∀ (N' : ℕ) [NeZero N'], E.P ^ r * (E.P ^ (e - r) * E.Υ ^ 4) = N' →
      AuxNs2909 (fun o (j : E.w.D) => ((((E.aux_sym_81 r (fun ω j => -X ω j) o j).val + E.P ^ r * (H' o j).val : ℕ)) : ZMod N')) := by
    intro N' _ hN
    subst hN
    exact (AuxNs205.aux_decl_914 (E.aux_sym_81 r (fun ω j => -X ω j)) H' hp).1
  exact key (E.P ^ e * E.Υ ^ 4) (by rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' aux_sym_8919])

theorem aux_le_lem_9882 : ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c → ∀ (e : ℕ) (W : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ e * E.Υ ^ 4))
    (U : aux_sym_1797 → aux_sym_8728 E.w.D (E.P ^ e * E.Υ ^ 2)), AuxNs2909 W →
    aux_sym_297 (fun o => E.w.algHomDef_175 1 W o ≠ E.w.algHomDef_175 1 (E.aux_sym_10502 W U) o + (-1) * E.w.algHomDef_175 1 U o) ≤ E.sc.τ / 8 := by
  refine ⟨1, fun E hE e W U hW => ?_⟩
  obtain ⟨hcR, hZT, -⟩ := hE
  have h_step_42166 : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have hQ : E.P ^ e * E.Υ ^ 2 ≤ E.P ^ e * E.Υ ^ 4 :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h_step_42166 (by norm_num))
  have h_step_53135 : E.P ^ e * E.Υ ^ 4 = E.P ^ e * E.Υ ^ 2 * E.Υ ^ 2 := by ring
  have himp : ∀ o, E.w.algHomDef_175 1 W o ≠ E.w.algHomDef_175 1 (E.aux_sym_10502 W U) o + (-1) * E.w.algHomDef_175 1 U o →
      ∃ j ∈ (Finset.univ : Finset E.w.D), E.P ^ e * E.Υ ^ 4 - E.P ^ e * E.Υ ^ 2 ≤ (W o j).val := by
    intro o ho
    by_contra hno
    push Not at hno
    apply ho
    have aux_sym_6589 : ∀ j, (E.aux_sym_10502 W U o j).val = (W o j).val + (U o j).val := by
      intro j
      have h1 := hno j (Finset.mem_univ _)
      have h2 := ZMod.val_lt (U o j)
      simp only [AuxNs3964.aux_sym_10502]
      rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : (U o j).val < E.P ^ e * E.Υ ^ 4),
        Nat.mod_eq_of_lt (by omega)]
    simp only [AuxNs305.AuxNs1686.algHomDef_175, aux_sym_9833.Field.aux_sym_1850, aux_sym_6589, Nat.cast_add, add_smul, Finset.sum_add_distrib]
    ring
  refine (aux_sym_9833.MeasureZmodNs130.aux_le_lem_3112 himp).trans ?_
  refine (aux_sym_9833.Field.MatrixZmodNs3.sum_le_lem_240 _ _).trans ?_
  have hj : ∀ j, aux_sym_297 (fun o => E.P ^ e * E.Υ ^ 4 - E.P ^ e * E.Υ ^ 2 ≤ (W o j).val) ≤
      ((E.P ^ e * E.Υ ^ 2 : ℕ) : ℝ) / ((E.P ^ e * E.Υ ^ 4 : ℕ) : ℝ) := by
    intro j
    have h_step_14214 : AuxNs2909 (fun o => W o j) := by
      have hs : Function.Surjective (Pi.evalAddMonoidHom (fun _ : E.w.D => ZMod (E.P ^ e * E.Υ ^ 4)) j) :=
        fun y => ⟨fun _ => y, rfl⟩
      have := AuxNs2909.comp hW (aux_lem_30302 _ hs)
      convert this using 1
      funext o
      rfl
    have := aux_sym_9833.MeasureZmodNs130.le_of_zmod_lem_30 h_step_14214 (E.P ^ e * E.Υ ^ 4 - E.P ^ e * E.Υ ^ 2)
    rwa [Nat.sub_sub_self hQ] at this
  refine (Finset.sum_le_sum fun j _ => hj j).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  obtain ⟨⟨-, hτ⟩, hW'⟩ := E.aux_sym_7415.1
  obtain ⟨-, -, h_step_49283, h_step_38957, -⟩ := hW'
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.aux_sym_5686
  have hc1 : 1 ≤ E.aux_sym_2847 := le_trans (by norm_num) hcR
  have h_step_6004 : E.sc.T ≤ E.g.β := le_trans (le_self_pow₀ (by linarith) (by omega)) h_step_49283
  have aux_sym_989 : 0 < E.g.β := by linarith
  have hlo : E.g.β * E.sc.T ≤ E.sc.lo :=
    le_trans (le_self_pow₀ (by nlinarith) (by omega)) h_step_38957
  have hY : E.sc.lo ^ 2 ≤ (E.Υ : ℝ) := by
    have := E.fld_1571
    simp only [AuxNs3964.Υ, Nat.cast_pow]
    exact this
  have hd : (Fintype.card E.w.D : ℝ) ≤ E.sc.T := by
    have h5 := E.aux_sym_10850
    have aux_sym_5406 := E.pow_le
    have hlt : Fintype.card E.w.D < (E.p.1.P : ℕ) ^ Fintype.card E.w.D := Nat.lt_pow_self (by omega)
    have : (Fintype.card E.w.D : ℝ) ≤ ((E.p.1.P : ℕ) : ℝ) ^ Fintype.card E.w.D := by exact_mod_cast hlt.le
    have aux_sym_5944 : E.Z ≤ E.sc.T := by simpa using hZT
    linarith
  have h_step_29856 : (0 : ℝ) < ((E.P ^ e * E.Υ ^ 2 : ℕ) : ℝ) := by
    have : 0 < E.P ^ e * E.Υ ^ 2 := Nat.pos_of_ne_zero (NeZero.ne _)
    exact_mod_cast this
  have h_step_48149 : (0 : ℝ) < (E.Υ : ℝ) := by exact_mod_cast h_step_42166
  have h_step_28292 : ((E.P ^ e * E.Υ ^ 2 : ℕ) : ℝ) / ((E.P ^ e * E.Υ ^ 4 : ℕ) : ℝ) = 1 / (E.Υ : ℝ) ^ 2 := by
    have hc : ((E.P ^ e * E.Υ ^ 4 : ℕ) : ℝ) = ((E.P ^ e * E.Υ ^ 2 : ℕ) : ℝ) * (E.Υ : ℝ) ^ 2 := by
      rw [h_step_53135]
      push_cast
      ring
    rw [hc]
    field_simp
  rw [h_step_28292]
  have h_step_17523 : 1 ≤ E.g.β * E.sc.T := by nlinarith
  have h_step_33477 : (E.g.β * E.sc.T) ^ 4 ≤ (E.Υ : ℝ) ^ 2 := by
    have h1 : (E.g.β * E.sc.T) ^ 2 ≤ E.sc.lo ^ 2 := pow_le_pow_left₀ (by positivity) hlo 2
    have h2 : (E.g.β * E.sc.T) ^ 2 ≤ (E.Υ : ℝ) := h1.trans hY
    calc (E.g.β * E.sc.T) ^ 4 = ((E.g.β * E.sc.T) ^ 2) ^ 2 := by ring
      _ ≤ (E.Υ : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
  have h_step_47604 : 1 ≤ E.sc.τ * E.g.β := by
    have := mul_le_mul_of_nonneg_right hτ aux_sym_989.le
    rwa [inv_mul_cancel₀ aux_sym_989.ne'] at this
  calc (Fintype.card E.w.D : ℝ) * (1 / (E.Υ : ℝ) ^ 2) ≤ E.sc.T * (1 / (E.g.β * E.sc.T) ^ 4) := by
        apply mul_le_mul hd _ (by positivity) (by linarith)
        exact one_div_le_one_div_of_le (by positivity) h_step_33477
    _ ≤ E.sc.τ / 8 := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        have hbt : 100 ≤ E.g.β * E.sc.T := by nlinarith
        have h3 : 8 * (E.g.β * E.sc.T) ≤ (E.g.β * E.sc.T) ^ 4 := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hbt 3]
        have h4 : 0 < E.sc.T := by linarith
        nlinarith [mul_le_mul_of_nonneg_left h_step_47604 (by positivity : (0:ℝ) ≤ (E.g.β * E.sc.T) ^ 4 / E.g.β)]

end aux_sym_10207.AuxNs3964.AuxNs1842.AuxNs5876

end
