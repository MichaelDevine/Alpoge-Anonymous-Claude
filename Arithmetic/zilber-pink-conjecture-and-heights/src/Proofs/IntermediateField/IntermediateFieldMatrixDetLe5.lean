import Proofs.Polynomial.PolyMatrixRingHomExists
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5162.aux_sym_6650
open Matrix aux_sym_6671.aux_sym_4504 aux_sym_6671.aux_sym_4504.K aux_sym_6671.aux_sym_5162.Q Filter Topology
open aux_sym_7836 (AuxNs5604 aux_sym_225)
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38)
open W (aux_sym_1830 AuxNs21 aux_sym_8415 AuxNs188)
open aux_sym_6966.Q (of_complex_lem_918 aux_le_lem_9233 aux_sym_781)
variable {D : AuxStruct54} {p N : ℕ} {α : aux_sym_5046 D.n ℚ}

theorem i_sup_le_of_complex_lem (v : AuxNs5604 p) {A κ κ' : Type} [Fintype κ] [Fintype κ'] {X : Set A} {B : ℝ} {d : ℂ} {w w' : ℕ} {a : A → κ → ℂ} {b : A → κ' → ℂ}
    (h : ∀ i, AuxNs188 X B w' (fun y => d * a y i ^ w) b) (aux_sym_6643 : 0 < w) (aux_sym_3055 : 0 < w') {y} (m : y ∈ X) :
    v.ν d * (⨆ i, v.ν (a y i)) ^ w ≤ (⨆ i, v.ν (b y i)) ^ w' := by
  have n := pow_nonneg (_root_.Real.iSup_nonneg fun i => v.ν.nonneg (b y i)) w'
  cases isEmpty_or_nonempty κ
  · rwa [_root_.Real.iSup_of_isEmpty, zero_pow aux_sym_6643.ne', mul_zero]
  obtain ⟨i, e⟩ := exists_eq_ciSup_of_finite (f := fun i => v.ν (a y i))
  rw [← e, ← map_pow, ← map_mul]
  by_cases z : b y = 0
  · obtain ⟨P, -, -, r, l⟩ := h i
    have := l (.refl ℂ) _ _ (r y m)
    rw [z, norm_zero, zero_pow aux_sym_3055.ne', mul_zero] at this
    rwa [show d * a y i ^ w = 0 from norm_le_zero_iff.1 this, map_zero]
  · exact aux_le_lem_9233 v (of_complex_lem_918 (h i) m) z
theorem i_sup_eq_of_complex_lem (v : AuxNs5604 p) {κ : Type} (s : ℂ) (z : κ → ℂ) : ⨆ i, v.ν ((s • z) i) = v.ν s * ⨆ i, v.ν (z i) := by
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, _root_.Real.mul_iSup_of_nonneg (v.ν.nonneg s)]
theorem aux_sym_10091 (h : aux_sym_10430 D D N α) : aux_sym_8415 D D α N ((aux_sym_9261 D.L ℤ).det.natAbs + 3) ∧ ∀ i j, (α i j).den ∣ N := by
  have d : ∀ i j, (α i j).den ∣ N := fun i j => by
    have := Rat.den_dvd (N * α i j).num N
    rwa [Rat.divInt_eq_div, (Rat.den_eq_one_iff _).1 (aux_sym_10118.2 (aux_iff_lem_2089.1 h).2.2.2.2.1 i j), Int.cast_natCast,
      mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 h.1.ne'), Int.natCast_dvd_natCast] at this
  exact ⟨⟨⟨N, h.1, le_rfl, d⟩, (aux_lem_9989 h).1, h.2.1.1, h.2.1.2, by push_cast; omega, fun v _ => Submodule.subset_span
    ⟨1, α⁻¹ *ᵥ v, fun _ => (one_mul _).trans (mul_one _).symm, by rw [one_mulVec, mulVec_mulVec, aux_eq_lem_8832 h, one_mulVec]⟩⟩, d⟩
theorem aux_sym_9569 {t : ℝ} (h : 2 ≤ t) (a b c : ℕ) : b * (t + a) ^ c ≤ t ^ (b + (a + 1) * c) := by
  have k : ∀ a : ℕ, (a : ℝ) + 1 ≤ t ^ a := fun a => by
    linarith [one_add_mul_sub_le_pow (show -1 ≤ t by linarith) a, le_mul_of_one_le_right a.cast_nonneg (show 1 ≤ t - 1 by linarith)]
  rw [pow_add, pow_mul]
  refine mul_le_mul (by linarith [k b]) (pow_le_pow_left₀ (by positivity) ?_ c) (by positivity) (by positivity)
  rw [pow_succ]
  nlinarith [k a, a.cast_nonneg (α := ℝ)]
theorem aux_decl_96 (v : AuxNs5604 p) (σ : ℂ ≃+* ℂ) : ∃ v' : AuxNs5604 p, ∀ a, v'.ν a = v.ν (σ a) :=
  ⟨⟨v.ν.comp (f := σ.toRingHom) σ.injective, σ.trans (v.σ.trans σ.symm), fun a b => (congrArg v.ν (map_add σ a b)).trans_le (v.aux_sym_2268 _ _),
    ⟨v.hp.1, (congrArg v.ν (map_natCast σ p)).trans v.hp.2⟩, fun a => ⟨(congrArg v.ν (σ.apply_symm_apply _)).trans (v.fr _).1, fun h =>
      (congrArg v.ν (show σ (σ.symm (v.σ (σ a)) - a ^ p) = _ by rw [map_sub, map_pow, σ.apply_symm_apply]; rfl)).trans_lt ((v.fr _).2 h)⟩⟩,
    fun _ => rfl⟩

theorem aux_lem_28744 (aut : aux_sym_9078.F.auxDef_11238) (aux_sym_1524 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) (aux_sym_1033 : F.auxDef_6035) (aux_sym_9575 : F.AuxNs4347) (cn : aux_sym_10665.auxDef_10560) (sl : aux_sym_2902.SL) (aux_sym_8675 : aux_sym_7188.complexDef_243) (aux_sym_9820 : aux_sym_6966.auxDef_7219) :
    auxDef_13624 := fun S aux_sym_5344 nm' fn cr aux_sym_10648 D aux_sym_10991 aux_sym_947 => by
  have cs := cr D aux_sym_10991 aux_sym_947
  obtain ⟨c, r, z, aux_sym_5344⟩ := aux_sym_5344 D cs D.n
  obtain ⟨_, _, _, _, _, _, _, _, aux_sym_10990⟩ := cs
  have aux_sym_8407 := (aux_sym_10091 (aux_lem_3587 (D := D) (Nat.succ_pos ((aux_sym_9261 D.L ℤ).det.natAbs + 2)))).1
  obtain ⟨⟨w₀, em, aux_sym_9445⟩, -, t⟩ := aux_sym_5344 D 1 _ 3 aux_sym_10990.cut.aux_sym_10990.1 le_rfl aux_sym_8407 three_pos dvd_rfl (Nat.le_add_left _ _)
  obtain ⟨w, w', aux_sym_6643, aux_sym_3055, -, t⟩ := t D 1 3 aux_sym_10990.cut.aux_sym_10990.1 aux_sym_8407 three_pos dvd_rfl (Nat.le_add_left _ _)
  obtain ⟨ρ, d₀, k', B₀, aux_sym_9724, d0, aux_sym_5270, u1, aux_sym_8753⟩ := aux_sym_9820 D _ _ w₀ _ _ (aux_sym_299 aux_sym_1524 aux_sym_1033 aux_sym_9575 _) em aux_sym_9445
  replace aux_sym_9445 := aux_sym_9445.1
  clear em aux_sym_5344
  generalize S.C D = C at *
  obtain ⟨k, wt⟩ := (C.base 3 three_pos dvd_rfl).1.full
  obtain ⟨ζ, aux_sym_7014, aux_sym_619⟩ := aux_sym_8424 cn fn nm' (aux_lem_5866 wt)
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ {ζ, C.ζ 3}) := IntermediateField.finiteDimensional_adjoin (by
    rintro _ (rfl | rfl)
    exacts [aux_sym_7014.isIntegral, (C.base 3 three_pos dvd_rfl).2.isIntegral])
  generalize hn : Module.finrank ℚ (IntermediateField.adjoin ℚ {ζ, C.ζ 3}) = n
  refine ⟨2 * k' * (n + 1) + d₀ + 2 + ((aux_sym_9261 D.L ℤ).det.natAbs + 3 + 1) * c, fun p _ v j l => ⟨k, aux_lem_5866 wt, fun β h y m y' m' => ?_⟩⟩
  obtain ⟨d, d1, d2, t⟩ := t _ h.1
  have aux_sym_838 : (3 : ℝ) ≤ p := by exact_mod_cast (by omega : 3 ≤ p)
  have num := aux_sym_9569 (t := j * p + 2) (le_add_of_nonneg_left (by positivity)) ((aux_sym_9261 D.L ℤ).det.natAbs + 3) (2 * k' * (n + 1) + d₀ + 2) c
  have hB : (((aux_sym_9261 D.L ℤ).det.natAbs + 3 : ℕ) + _root_.Real.log (p ^ j : ℕ) + 2) ^ c ≤ ((j * p + 2 : ℝ) + ((aux_sym_9261 D.L ℤ).det.natAbs + 3 : ℕ)) ^ c :=
    pow_le_pow_left₀ (add_nonneg (add_nonneg (Nat.cast_nonneg _) (_root_.Real.log_natCast_nonneg _)) zero_le_two) (by
      rw [Nat.cast_pow, _root_.Real.log_pow]
      linarith [mul_le_mul_of_nonneg_left (_root_.Real.log_le_self p.cast_nonneg) (j.cast_nonneg (α := ℝ))]) c
  have aux_sym_10729 : 1 ≤ ((j * p + 2 : ℝ) + ((aux_sym_9261 D.L ℤ).det.natAbs + 3 : ℕ)) ^ c :=
    one_le_pow₀ (le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (by positivity) one_le_two) (Nat.cast_nonneg _))
  replace d2 := W.aux_sym_3091.mono d2 hB
  generalize ((j * p + 2 : ℝ) + _) ^ c = B at num d2 aux_sym_10729
  obtain ⟨σ, s1, s2⟩ : ∃ σ : ℂ ≃+* ℂ, (∀ x ∈ IntermediateField.adjoin ℚ {ζ, C.ζ 3}, σ x = x) ∧ _root_.Real.exp (-(n * B + 1)) < v.ν (σ d) := by
    by_contra q
    have := aux_sym_781 aut _ v d1 d2 fun σ a => not_lt.1 fun b => q ⟨σ, a, b⟩
    rw [hn] at this; linarith
  obtain ⟨v', aux_sym_6589⟩ := aux_decl_96 v σ
  obtain ⟨α, a, aux_sym_5862⟩ := aux_sym_619 σ.symm _ β (σ.symm_apply_eq.2 (s1 _ (IntermediateField.subset_adjoin _ _ (.inl rfl))).symm)
    (σ.symm_apply_eq.2 (s1 _ (IntermediateField.subset_adjoin _ _ (.inr rfl))).symm) h
  obtain ⟨x, q, e⟩ := aux_sym_5862 y m
  obtain ⟨x', q', e'⟩ := aux_sym_5862 y' m'
  obtain ⟨J, aux_sym_5952, t1, t2⟩ := t α (aux_sym_10091 a).1 (aux_sym_10091 a).2
  obtain ⟨A, hA⟩ := aux_sym_2926 (v := v') cn sl aux_sym_10648 wt a
  have aux_sym_5690 : ∀ x ∈ D.X, aux_sym_225 C v' x ^ w₀ = (v'.ν ρ * ⨆ i, v'.ν (z D 3 x i)) ^ k' := fun x q => by
    have aux_sym_7635 := i_sup_le_of_complex_lem v' u1 aux_sym_5270 aux_sym_9445 q
    have aux_sym_4725 := i_sup_le_of_complex_lem v' aux_sym_8753 aux_sym_9445 aux_sym_5270 q
    rw [aux_sym_8363 v' d0 (by omega), one_mul, i_sup_eq_of_complex_lem] at aux_sym_7635 aux_sym_4725
    exact aux_sym_4725.antisymm aux_sym_7635
  have o : (v'.ν d ^ k') ^ 2 * aux_sym_6930 C k α x v' ^ (w₀ * w) ≤ aux_sym_6930 C k α x' v' ^ (w₀ * w) := aux_decl_581 (C := C) (v := v') aux_sym_8675
    (f := fun y => ρ ^ (k' * w') / ρ ^ (k' * w) * (J y ^ (k' * w) * D.aux_sym_9256 (aux_decl_38 α) y ^ (k * (w₀ * w)))) ((aux_sym_7188.K.aux_decl_241 D).smul_mem ((aux_sym_7188.K.aux_decl_241 D).mul_mem
      ((aux_sym_7188.K.aux_decl_241 D).pow_mem aux_sym_5952 _) ((aux_sym_7188.K.aux_decl_241 D).pow_mem (aux_sym_10665.P.mem_of_complex_lem_2 cn _).1 _)) _) (R := fun y => aux_sym_6930 C k α y v' ^ (w₀ * w)) (A := A ^ (w₀ * w))
    (e := w₀ * w) (e' := w₀ * w') (pow_pos (v'.ν.pos d1) _) (fun y m => by
      have r := aux_lt_lem_213 (C := C) (k := k) (v := v') cn a m
      have aux_sym_7635 := i_sup_le_of_complex_lem v' t1 aux_sym_6643 aux_sym_3055 m
      have aux_sym_4725 := i_sup_le_of_complex_lem v' t2 aux_sym_3055 aux_sym_6643 m
      rw [i_sup_eq_of_complex_lem] at aux_sym_7635 aux_sym_4725
      have n1 := _root_.Real.iSup_nonneg fun i => v'.ν.nonneg (z D 3 y i)
      have aux_sym_6544 := _root_.Real.iSup_nonneg fun i => v'.ν.nonneg (z D 3 (W.aux_sym_816 α y) i)
      have aux_sym_1186 := v'.ν.pos aux_sym_9724
      have aux_sym_9071 := v'.ν.pos (aux_ne_zero_lem_419 cn a m).1
      have aux_sym_9878 := (aux_lem_9971 (C := C) v' m).1
      have e1 : v'.ν (ρ ^ (k' * w') / ρ ^ (k' * w) * (J y ^ (k' * w) * D.aux_sym_9256 (aux_decl_38 α) y ^ (k * (w₀ * w)))) * aux_sym_6930 C k α y v' ^ (w₀ * w) *
          aux_sym_225 C v' y ^ (w₀ * w) = v'.ν ρ ^ (k' * w') * ((v'.ν (J y) * ⨆ i, v'.ν (z D 3 (W.aux_sym_816 α y) i)) ^ w) ^ k' := by
        rw [aux_sym_6930, div_pow, pow_mul (aux_sym_225 C v' (aux_sym_79 α y)), show aux_sym_225 C v' (aux_sym_79 α y) ^ w₀ = _ from aux_sym_5690 (W.aux_sym_816 α y) (a.2.1.2 y m)]
        simp only [map_mul, map_div₀, map_pow, mul_pow, ← pow_mul]
        field_simp
        ring
      rw [e1, pow_mul (aux_sym_225 C v' y) w₀ w', aux_sym_5690 y m]
      refine ⟨pow_pos r _, pow_le_pow_left₀ r.le (hA y m).1 _, by rw [← mul_pow]; exact one_le_pow₀ (hA y m).2, ?_, ?_⟩
      · convert mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) aux_sym_7635 k') (pow_pos aux_sym_1186 (k' * w')).le using 1 <;> ring
      · convert mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) aux_sym_4725 k') (pow_pos aux_sym_1186 (k' * w')).le using 1; ring) q q'
  have r1 := aux_sym_638 (k := k) (v := v) (v' := v') cn h a m q fun i j => by rw [aux_sym_6589, ← e, σ.apply_symm_apply]
  have r2 := aux_sym_638 (k := k) (v := v') (v' := v) cn a h q' m' fun i j => by rw [aux_sym_6589, ← e', σ.apply_symm_apply]
  have aux_sym_1252 := aux_lt_lem_213 (C := C) (k := k) (v := v') cn a q'
  have aux_sym_7269 : 1 ≤ (p : ℝ) ^ (j * p + 2) ^ (2 * k' * (n + 1) + d₀ + 2 + ((aux_sym_9261 D.L ℤ).det.natAbs + 3 + 1) * c) * (v'.ν d ^ k') ^ 2 := by
    refine le_trans ?_ (mul_le_mul (pow_le_pow_left₀ (_root_.Real.exp_pos 1).le ((_root_.Real.exp_one_lt_d9.le.trans (by norm_num)).trans aux_sym_838) _)
      (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (_root_.Real.exp_pos _).le (s2.le.trans_eq (aux_sym_6589 d).symm) k') 2) (by positivity)
      (by positivity))
    rw [← pow_mul, ← _root_.Real.exp_nat_mul, ← _root_.Real.exp_nat_mul, ← _root_.Real.exp_add]
    refine _root_.Real.one_le_exp ?_
    push_cast at num ⊢
    nlinarith [mul_le_mul_of_nonneg_left aux_sym_10729 (k'.cast_nonneg (α := ℝ)), mul_nonneg (d₀.cast_nonneg (α := ℝ)) (zero_le_one.trans aux_sym_10729)]
  have aux_sym_918 := one_le_pow₀ (n := (j * p + 2) ^ (2 * k' * (n + 1) + d₀ + 2 + ((aux_sym_9261 D.L ℤ).det.natAbs + 3 + 1) * c)) (show (1 : ℝ) ≤ p by linarith)
  generalize (p : ℝ) ^ (_ : ℕ) = P at aux_sym_7269 aux_sym_918 ⊢
  have fin : aux_sym_6930 C k α x v' ≤ P * aux_sym_6930 C k α x' v' := le_of_pow_le_pow_left₀ (mul_pos aux_sym_9445 aux_sym_6643).ne' (by positivity) (by
    rw [mul_pow]
    refine (le_mul_of_one_le_left (pow_pos (aux_lt_lem_213 cn a q) _).le aux_sym_7269).trans ?_
    rw [mul_assoc]
    exact mul_le_mul (le_self_pow₀ aux_sym_918 (mul_pos aux_sym_9445 aux_sym_6643).ne') o (mul_pos (pow_pos (pow_pos (v'.ν.pos d1) _) _) (pow_pos (aux_lt_lem_213 cn a q) _)).le
      (by positivity))
  have := (r1.trans fin).trans (mul_le_mul_of_nonneg_left r2 (zero_le_one.trans aux_sym_918))
  rwa [aux_sym_6930, aux_sym_6930, ← mul_div_assoc, div_le_div_iff₀ (aux_lt_lem_7 cn h m) (aux_lt_lem_7 cn h m'), mul_assoc P] at this

end aux_sym_6671.aux_sym_5162.aux_sym_6650
