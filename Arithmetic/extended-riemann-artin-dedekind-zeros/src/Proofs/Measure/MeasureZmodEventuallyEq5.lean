module
public import Proofs.Measure.MeasureLogNnrealDefs
public import Proofs.Measure.MeasureIntegrableZmodLe
public import Proofs.Measure.MeasureZmodDistLe46
public import Proofs.Measure.MeasureNnrealFinset6
public import Proofs.Measure.MeasureFilterDistEqZero3
public import Proofs.Measure.MeasureFilterDist32
public import Proofs.Topology.FilterContinuousDistMem2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs77.AuxNs3855.AuxNs3131.MeasureZmodNs53

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286}

theorem dist_eq_lem_126 {Γ Δ : Type} {X : aux_sym_1797 → Γ} {V : aux_sym_1797 → Δ} (h_step_5023 : Indep X V) {x x' y y' : w.A.M.F}
    (hx : aux_sym_34 X x) (hx0 : x.aux_sym_181 = 0) (hx' : aux_sym_34 X x') (h_step_54125 : x'.aux_sym_181 = 0) (hy : aux_sym_34 V y) (hy' : aux_sym_34 V y') :
    dist (x ⊞₂ y) (x' ⊞₂ y') ^ 2 = dist x x' ^ 2 + dist y y' ^ 2 := by
  have hF : AuxNs2970 (fun _ : Unit => X) := by
    refine ⟨fun _ => h_step_5023.1, fun c => ?_⟩
    simp only [Finset.univ_unique, Finset.prod_singleton]
    congr 1
    funext ω
    exact propext ⟨fun h => h _, fun h u => by cases u; exact h⟩
  have hI : Indep (fun ω (_ : Unit) => X ω) V :=
    h_step_5023.mono (fun ω ω' e => by simp [e]) (aux_sym_1069.aux_lem_22342 V)
  obtain ⟨-, hd, -, -⟩ := dist_finset_eq_lem_9 (W := w.A.toAuxStruct53) hF hI (fun _ => aux_lem_16178 w.A X)
    (fun _ z hz => ⟨aux_lem_17726 hz.2, hz.1⟩) (x := fun _ => x) (x' := fun _ => x')
    (fun _ => ⟨hx, hx0⟩) (fun _ => ⟨hx', h_step_54125⟩) hy hy'
  simpa [aux_sym_4518, AuxNs3948.aux_sym_4274] using hd

theorem of_nnreal_lem_346 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (t : ℝ≥0) : AuxNs5949 n (t • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hanti, hz⟩ := ha
  refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hB m μ) bot_le
  · simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (hanti m μ) bot_le
  · funext μ; simp [hz m hm']

theorem aux_lem_8366 {n : ℕ} {a b : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (hb : AuxNs5949 n b) : AuxNs5949 n (a + b) := by
  obtain ⟨am, ⟨A, hA⟩, aux_sym_1895, az⟩ := ha
  obtain ⟨aux_sym_2756, ⟨B, hB⟩, aux_sym_10261, aux_sym_490⟩ := hb
  refine ⟨fun m => (am m).add (aux_sym_2756 m), ⟨A + B, fun m μ => add_le_add (hA m μ) (hB m μ)⟩,
    fun m μ => add_le_add (aux_sym_1895 m μ) (aux_sym_10261 m μ), fun m hm => ?_⟩
  simp [az m hm, aux_sym_490 m hm]

theorem of_nnreal_lem_332 {aux_sym_8744 : aux_sym_6503} {a : ℕ → ℝ → ℝ≥0} (h : aux_sym_8744.AuxNs4445 a) (t : ℝ≥0) : aux_sym_8744.AuxNs4445 (t • a) := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [h.1 m i hi μ hμ μ' hμ']
  · simp only [Pi.smul_apply, smul_eq_mul]; rw [h.2 m μ hμ, mul_zero]

theorem of_nnreal_lem_304 {aux_sym_8744 : aux_sym_6503} {a b : ℕ → ℝ → ℝ≥0} (ha : aux_sym_8744.AuxNs4445 a) (hb : aux_sym_8744.AuxNs4445 b) :
    aux_sym_8744.AuxNs4445 (a + b) := by
  refine ⟨fun m i hi μ hμ μ' hμ' => ?_, fun m μ hμ => ?_⟩
  · simp only [Pi.add_apply]; rw [ha.1 m i hi μ hμ μ' hμ', hb.1 m i hi μ hμ μ' hμ']
  · simp only [Pi.add_apply]; rw [ha.2 m μ hμ, hb.2 m μ hμ, add_zero]

theorem eq_of_nnreal_lem_469 {n : ℕ} {p b : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}
    (h : ∀ j μ, b j μ ≠ 0 → p j μ = lam) : integralNnrealFinsetDef n p b = lam * integralNnrealFinsetDef_3 n b := by
  unfold integralNnrealFinsetDef integralNnrealFinsetDef_3
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  have aux_sym_2202 : (p m μ : ℝ) * b m μ = lam * b m μ := by
    by_cases hb : b m μ = 0
    · simp [hb]
    · rw [h m μ hb]
  show (p m μ : ℝ) * (b m μ : ℝ) / μ = (lam : ℝ) * ((b m μ : ℝ) / μ)
  rw [aux_sym_2202, mul_div_assoc]

theorem log_le_lem_694 {q : ℕ} [NeZero q] (hT : aux_sym_7357.auxDef_12108 sc)
    (h_step_4520 : sc.T ^ (1 / 2000 : ℝ) + 21 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ))
    (h_step_38262 : Real.log q ≤ sc.T ^ (1 / 2000 : ℝ)) :
    ∃ Q : ℕ, 0 < Q ∧ (q : ℝ) * sc.T ^ 10 ≤ Q ∧ sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q ∧
      Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by
  have aux_sym_10464 : (2 : ℝ) ≤ sc.T :=
    le_trans (le_trans (by norm_num : (2 : ℝ) ≤ 10) (le_self_pow₀ (by norm_num) (by norm_num))) hT.1
  have aux_sym_4786 : 0 < sc.T := by linarith
  have aux_sym_1386 : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have h_step_4308 : 0 < Real.exp (sc.T ^ (1 / 2000 : ℝ)) := Real.exp_pos _
  have h_step_45233 : Real.exp (sc.T ^ (1 / 2000 : ℝ)) ≤ max ((q : ℝ) * sc.T ^ 10) (Real.exp (sc.T ^ (1 / 2000 : ℝ))) :=
    le_max_right _ _
  have h_step_44009 : (q : ℝ) * sc.T ^ 10 ≤ max ((q : ℝ) * sc.T ^ 10) (Real.exp (sc.T ^ (1 / 2000 : ℝ))) :=
    le_max_left _ _
  have h_step_14570 : Real.log (max ((q : ℝ) * sc.T ^ 10) (Real.exp (sc.T ^ (1 / 2000 : ℝ)))) ≤
      sc.T ^ (1 / 2000 : ℝ) + 10 * Real.log sc.T := by
    have h_step_8625 : 0 ≤ Real.log sc.T := Real.log_nonneg (by linarith)
    rcases le_total ((q : ℝ) * sc.T ^ 10) (Real.exp (sc.T ^ (1 / 2000 : ℝ))) with h | h
    · rw [max_eq_right h, Real.log_exp]; linarith
    · rw [max_eq_left h, Real.log_mul (ne_of_gt (by linarith)) (pow_pos aux_sym_4786 10).ne', Real.log_pow]
      push_cast; linarith
  generalize max ((q : ℝ) * sc.T ^ 10) (Real.exp (sc.T ^ (1 / 2000 : ℝ))) = M at h_step_45233 h_step_44009 h_step_14570
  have aux_sym_7333 : 0 < M := lt_of_lt_of_le h_step_4308 h_step_45233
  have h_step_4686 : M ≤ (⌈M⌉₊ : ℝ) := Nat.le_ceil M
  have h_step_10494 : (⌈M⌉₊ : ℝ) < M + 1 := Nat.ceil_lt_add_one aux_sym_7333.le
  have h_step_17208 : 0 < (⌈M⌉₊ : ℝ) := lt_of_lt_of_le aux_sym_7333 h_step_4686
  refine ⟨⌈M⌉₊, by exact_mod_cast h_step_17208, h_step_44009.trans h_step_4686, ?_, ?_⟩
  · calc sc.T ^ (1 / 2000 : ℝ) = Real.log (Real.exp (sc.T ^ (1 / 2000 : ℝ))) := (Real.log_exp _).symm
      _ ≤ Real.log (⌈M⌉₊ : ℝ) := Real.log_le_log h_step_4308 (h_step_45233.trans h_step_4686)
  · have aux_sym_4735 : 1 ≤ Real.exp (sc.T ^ (1 / 2000 : ℝ)) := Real.one_le_exp (Real.rpow_nonneg aux_sym_4786.le _)
    have hM1 : 1 ≤ M := aux_sym_4735.trans h_step_45233
    have h_step_11388 : Real.log 2 ≤ Real.log sc.T := Real.log_le_log (by norm_num) aux_sym_10464
    have h_step_8625 : 0 ≤ Real.log sc.T := Real.log_nonneg (by linarith)
    have h_step_50112 : (⌈M⌉₊ : ℝ) ≤ 2 * M := by linarith
    calc Real.log (⌈M⌉₊ : ℝ) ≤ Real.log (2 * M) := Real.log_le_log h_step_17208 h_step_50112
      _ = Real.log 2 + Real.log M := Real.log_mul (by norm_num) aux_sym_7333.ne'
      _ ≤ sc.T ^ (1 / 2000 : ℝ) + 21 * Real.log sc.T := by linarith
      _ ≤ sc.T ^ (1 / 1000 : ℝ) := h_step_4520

theorem aux_le_lem_10277 (hT : aux_sym_7357.auxDef_12108 sc) :
    10 / sc.T + aux_sym_7357.aux_decl_302 sc 2 ^ 2 / 25 ≤ sc.T ^ (1 / 100 : ℝ) * aux_sym_7357.aux_decl_302 sc 2 := by
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have h32 := aux_sym_10207.aux_sym_7357.MeasureZmodNs55.aux_le_lem_7064 hT
  have h12 : aux_sym_7357.aux_decl_302 sc 1 ≤ aux_sym_7357.aux_decl_302 sc 2 := by
    unfold aux_sym_7357.aux_decl_302
    exact Real.rpow_le_rpow_of_exponent_le aux_sym_9572 (by norm_num)
  have he0 : 0 ≤ aux_sym_7357.aux_decl_302 sc 2 := by unfold aux_sym_7357.aux_decl_302; positivity
  have he1 : aux_sym_7357.aux_decl_302 sc 2 ≤ 1 := by
    unfold aux_sym_7357.aux_decl_302
    exact Real.rpow_le_one_of_one_le_of_nonpos aux_sym_9572 (by norm_num)
  have hr : 1 ≤ sc.T ^ (1 / 100 : ℝ) := Real.one_le_rpow aux_sym_9572 (by norm_num)
  have h_step_42554 : 10 / sc.T ≤ aux_sym_7357.aux_decl_302 sc 2 / 3 := by
    have : 10 / sc.T = (10 / 32) * (32 / sc.T) := by ring
    rw [this]
    nlinarith
  have hsq : aux_sym_7357.aux_decl_302 sc 2 ^ 2 ≤ aux_sym_7357.aux_decl_302 sc 2 := by nlinarith
  nlinarith

end aux_sym_10207.AuxNs77.AuxNs3855.AuxNs3131.MeasureZmodNs53

namespace aux_sym_10207.AuxNs77.AuxNs3855.AuxNs3131

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

variable {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {aux_sym_8744 : aux_sym_6503} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

theorem zmod_dist_le_lem_33 (H : AuxStruct10 w sc aux_sym_8744 q q' p g g' top lam)
    {h_step_50171 : ZmodDistLogStruct2 w sc q p} {h_step_16259 : ZmodDistLogStruct2 w sc q ((1 - lam) • g')} {h_step_2587 : ZmodDistLogStruct2 w sc q' ((1 - lam) • g)}
    {h_step_47783 : ZmodDistLogStruct2 w sc q' ((1 - lam) • g')} {h_step_41490 : ZmodDistLogStruct2 w sc q ((1 - lam) • g)}
    (h_step_35904 : aux_sym_7357.ZmodNnrealStruct h_step_50171) (h_step_6654 : aux_sym_7357.ZmodNnrealStruct h_step_16259) (h_step_23532 : aux_sym_7357.ZmodNnrealStruct h_step_2587) (h_step_8702 : aux_sym_7357.ZmodNnrealStruct h_step_47783) (h_step_1747 : aux_sym_7357.ZmodNnrealStruct h_step_41490)
    {Z : aux_sym_1797 → ZMod q} {X' : aux_sym_1797 → ZMod q'} (h_step_24688 : AuxNs2909 fun o => (Z o, X' o)) :
    dist (h_step_50171.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ lam • aux_sym_9505 w.A.toAuxStruct53 X') (h_step_16259.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ h_step_2587.Y X') ^ 2 ≤
      dist (h_step_50171.Y Z ⊞₂ lam • aux_sym_9505 w.A.toAuxStruct53 X') (h_step_47783.Y X' ⊞₂ h_step_41490.Y Z) ^ 2 + sc.T ^ (1 / 100 : ℝ) * aux_sym_7357.aux_decl_302 sc 2 := by
  obtain ⟨h_step_18853, h_step_45997, h_step_7446⟩ := aux_sym_3104.1 h_step_24688
  obtain ⟨h_step_21911, hYX⟩ := Indep.aux_sym_4519 h_step_18853 h_step_7446 (fun x : ZMod q' => Equiv.subRight ((x.val : ℕ) : ZMod q))
  set Y : aux_sym_1797 → ZMod q := fun o => Z o - ((X' o).val : ZMod q) with h_step_47949
  have h_step_49141 : AuxNs2909 Y := h_step_21911
  have h_step_2190 : Indep Y X' := hYX
  have h_step_327 := aux_sym_10207.AuxStruct302.of_nnreal_lem_370 (w := w) lam X' h_step_45997
  have h1 := MeasureZmodNs53.dist_eq_lem_126 h_step_2190 (h_step_50171.fix _ h_step_49141) (h_step_50171.mean _ h_step_49141) (h_step_16259.fix _ h_step_49141) (h_step_16259.mean _ h_step_49141)
    h_step_327 (h_step_2587.fix X' h_step_45997)
  rw [AuxNs3948.aux_sym_7494 (h_step_47783.Y X') (h_step_41490.Y Z)]
  have h2 := MeasureZmodNs53.dist_eq_lem_126 h_step_7446 (h_step_50171.fix Z h_step_18853) (h_step_50171.mean Z h_step_18853) (h_step_41490.fix Z h_step_18853) (h_step_41490.mean Z h_step_18853)
    h_step_327 (h_step_47783.fix X' h_step_45997)
  rw [h1, h2]
  have e1 : dist (h_step_50171.Y Y) (h_step_16259.Y Y) ^ 2 = aux_sym_2804 (h_step_50171.Y Y) ^ 2 + aux_sym_2804 (h_step_16259.Y Y) ^ 2 - 2 * aux_sym_6129 (h_step_50171.Y Y) (h_step_16259.Y Y) := by
    unfold aux_sym_6129; ring
  have e2 : dist (lam • aux_sym_9505 w.A.toAuxStruct53 X') (h_step_2587.Y X') ^ 2 = aux_sym_2804 (lam • aux_sym_9505 w.A.toAuxStruct53 X') ^ 2 +
      aux_sym_2804 (h_step_2587.Y X') ^ 2 - 2 * (lam * aux_sym_6129 (h_step_2587.Y X') (aux_sym_9505 w.A.toAuxStruct53 X')) := by
    rw [AuxNs3948.aux_sym_876 (h_step_2587.Y X'), ← AuxNs3948.aux_sym_1725]
    unfold aux_sym_6129; ring
  have aux_sym_7858 : dist (h_step_50171.Y Z) (h_step_41490.Y Z) ^ 2 = aux_sym_2804 (h_step_50171.Y Z) ^ 2 + aux_sym_2804 (h_step_41490.Y Z) ^ 2 - 2 * aux_sym_6129 (h_step_50171.Y Z) (h_step_41490.Y Z) := by
    unfold aux_sym_6129; ring
  have aux_sym_755 : dist (lam • aux_sym_9505 w.A.toAuxStruct53 X') (h_step_47783.Y X') ^ 2 = aux_sym_2804 (lam • aux_sym_9505 w.A.toAuxStruct53 X') ^ 2 +
      aux_sym_2804 (h_step_47783.Y X') ^ 2 - 2 * (lam * aux_sym_6129 (h_step_47783.Y X') (aux_sym_9505 w.A.toAuxStruct53 X')) := by
    rw [AuxNs3948.aux_sym_876 (h_step_47783.Y X'), ← AuxNs3948.aux_sym_1725]
    unfold aux_sym_6129; ring
  rw [e1, e2, aux_sym_7858, aux_sym_755]
  obtain ⟨aux_sym_2720, hsg, h_step_7063, -⟩ := H.aux_sym_3831
  obtain ⟨htp, aux_sym_1552, h_step_5458, -⟩ := H.tiles
  have hc' : ∀ j μ, ((1 - lam) • g') j μ ≤ top j μ := fun j μ => by
    simp only [Pi.smul_apply, smul_eq_mul]; exact le_trans le_add_self (H.le_top j μ)
  have hcc : ∀ j μ, ((1 - lam) • g) j μ ≤ ((1 - lam) • g') j μ := fun j μ => by
    simp only [Pi.smul_apply, smul_eq_mul]; exact mul_le_mul_of_nonneg_left (H.aux_sym_1786 j μ) zero_le
  have aux_sym_2202 : ∀ j μ, p j μ ≤ top j μ := fun j μ => le_trans le_self_add (H.le_top j μ)
  have hm' : ∀ j μ, ((1 / 2 : ℝ≥0) • (p + (1 - lam) • g')) j μ ≤ top j μ := fun j μ => by
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    exact le_trans (mul_le_of_le_one_left zero_le (by norm_num)) (H.le_top j μ)
  have hm : ∀ j μ, ((1 / 2 : ℝ≥0) • (p + (1 - lam) • g)) j μ ≤ top j μ := fun j μ => by
    have h0 := hcc j μ
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at h0 ⊢
    exact le_trans (mul_le_of_le_one_left zero_le (by norm_num))
      (le_trans (add_le_add le_rfl h0) (H.le_top j μ))
  have h_step_37567 := MeasureZmodNs53.of_nnreal_lem_346 h_step_7063 (1 - lam)
  have aux_sym_10852 := MeasureZmodNs53.of_nnreal_lem_346 hsg (1 - lam)
  have h_step_42713 := MeasureZmodNs53.of_nnreal_lem_332 h_step_5458 (1 - lam)
  have aux_sym_5855 := MeasureZmodNs53.of_nnreal_lem_332 aux_sym_1552 (1 - lam)
  obtain ⟨Q, h_step_17208, h_step_3981, h_step_18382, h_step_6071⟩ := MeasureZmodNs53.log_le_lem_694 H.aux_sym_4140 H.aux_sym_7415 H.aux_sym_1981
  haveI : NeZero Q := ⟨h_step_17208.ne'⟩
  obtain ⟨aux_sym_3377⟩ := (H.aux_sym_8401 p aux_sym_2720 htp aux_sym_2202).1 Q h_step_18382 h_step_6071
  obtain ⟨aux_sym_4195⟩ := (H.aux_sym_8401 _ h_step_37567 h_step_42713 hc').1 Q h_step_18382 h_step_6071
  obtain ⟨aux_sym_1634⟩ := (H.aux_sym_8401 _ aux_sym_10852 aux_sym_5855 (fun j μ => (hcc j μ).trans (hc' j μ))).1 Q h_step_18382 h_step_6071
  have aux_sym_8008 := MeasureZmodNs53.of_nnreal_lem_346 (MeasureZmodNs53.aux_lem_8366 aux_sym_2720 h_step_37567) (1 / 2)
  have tm' := MeasureZmodNs53.of_nnreal_lem_332 (MeasureZmodNs53.of_nnreal_lem_304 htp h_step_42713) (1 / 2)
  have aux_sym_10448 := MeasureZmodNs53.of_nnreal_lem_346 (MeasureZmodNs53.aux_lem_8366 aux_sym_2720 aux_sym_10852) (1 / 2)
  have tm := MeasureZmodNs53.of_nnreal_lem_332 (MeasureZmodNs53.of_nnreal_lem_304 htp aux_sym_5855) (1 / 2)
  obtain ⟨h_step_35755⟩ := (H.aux_sym_8401 _ aux_sym_8008 tm' hm').1 Q h_step_18382 h_step_6071
  obtain ⟨aux_sym_5531⟩ := (H.aux_sym_8401 _ aux_sym_10448 tm hm).1 Q h_step_18382 h_step_6071
  obtain ⟨h_step_43922, h_step_7196⟩ := (H.aux_sym_8401 _ aux_sym_8008 tm' hm').2.1
  obtain ⟨h_step_49150, h_step_6966⟩ := (H.aux_sym_8401 _ aux_sym_10448 tm hm).2.1
  have h_step_22781 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := h_step_6071
  have c1 := aux_sym_7357.le_of_zmod_log_lem_10 h_step_3981 h_step_22781 H.aux_sym_4140 aux_sym_3377 aux_sym_4195 h_step_35755 h_step_7196 h_step_35904 h_step_6654 h_step_49141
  have c2 := aux_sym_7357.le_of_zmod_log_lem_10 h_step_3981 h_step_22781 H.aux_sym_4140 aux_sym_3377 aux_sym_1634 aux_sym_5531 h_step_6966 h_step_35904 h_step_1747 h_step_18853
  have g1 : integralNnrealFinsetDef sc.n p ((1 - lam) • g') = lam * integralNnrealFinsetDef_3 sc.n ((1 - lam) • g') :=
    MeasureZmodNs53.eq_of_nnreal_lem_469 fun j μ h => H.aux_sym_9331 j μ fun h0 => h (by simp [h0])
  have g2 : integralNnrealFinsetDef sc.n p ((1 - lam) • g) = lam * integralNnrealFinsetDef_3 sc.n ((1 - lam) • g) :=
    MeasureZmodNs53.eq_of_nnreal_lem_469 fun j μ h => H.aux_sym_9331 j μ fun h0 => h (by
      have hg0 : g j μ = 0 := le_antisymm ((H.aux_sym_1786 j μ).trans h0.le) zero_le
      simp [hg0])
  rw [g1] at c1
  rw [g2] at c2
  have n1 := h_step_35904.aux_sym_9005 _ h_step_49141
  have aux_sym_6544 := h_step_35904.aux_sym_9005 Z h_step_18853
  have aux_sym_1186 := h_step_6654.aux_sym_9005 _ h_step_49141
  have aux_sym_9071 := h_step_8702.aux_sym_9005 X' h_step_45997
  have aux_sym_9878 := h_step_23532.aux_sym_9005 X' h_step_45997
  have aux_sym_6223 := h_step_1747.aux_sym_9005 Z h_step_18853
  have aux_sym_4786 : 0 < sc.T := lt_of_lt_of_le (by positivity) H.aux_sym_4140.1
  have h_step_17229 : (0 : ℝ) ≤ lam := lam.2
  have aux_sym_2961 : (lam : ℝ) ≤ 1 := by exact_mod_cast H.aux_sym_1290
  have aux_sym_9897 : ∀ x y : ℝ, |x - y| ≤ 1 / sc.T → |(lam : ℝ) * x - lam * y| ≤ 1 / sc.T := by
    intro x y h
    rw [← mul_sub, abs_mul, abs_of_nonneg h_step_17229]
    calc (lam : ℝ) * |x - y| ≤ 1 * (1 / sc.T) := mul_le_mul aux_sym_2961 h (abs_nonneg _) zero_le_one
      _ = 1 / sc.T := one_mul _
  have p1 := aux_sym_9897 _ _ (h_step_23532.zmod_fld_8 X' h_step_45997)
  have p2 := aux_sym_9897 _ _ (h_step_8702.zmod_fld_8 X' h_step_45997)
  have hb := MeasureZmodNs53.aux_le_lem_10277 H.aux_sym_4140
  have h_step_42554 : 10 / sc.T = 10 * (1 / sc.T) := by ring
  rw [h_step_42554] at hb
  rw [abs_le] at n1 aux_sym_6544 aux_sym_1186 aux_sym_9071 aux_sym_9878 aux_sym_6223 c1 c2 p1 p2
  linarith [n1.1, n1.2, aux_sym_6544.1, aux_sym_6544.2, aux_sym_1186.1, aux_sym_1186.2, aux_sym_9071.1, aux_sym_9071.2, aux_sym_9878.1, aux_sym_9878.2, aux_sym_6223.1, aux_sym_6223.2, c1.1, c1.2, c2.1, c2.2,
    p1.1, p1.2, p2.1, p2.2]

end aux_sym_10207.AuxNs77.AuxNs3855.AuxNs3131
