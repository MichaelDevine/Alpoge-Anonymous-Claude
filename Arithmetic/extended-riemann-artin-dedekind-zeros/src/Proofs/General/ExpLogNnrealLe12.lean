module

public import Proofs.Topology.ZmodFilterExp2
public import Proofs.Galois.GaloisNumberFieldLogDefs
public import Proofs.General.LogNnrealDefs3
public import Proofs.Galois.GaloisNumberField5
public import Proofs.Measure.MeasureZmodFilter41
public import Proofs.Measure.MeasureFilterExpLe3
public import Proofs.General.ExpLogNnrealLe17
public import Proofs.Finset.ExpLogNnrealLe8
public import Proofs.Topology.FilterExpLogIff
public import Proofs.General.AuxLemmas1411
public import Proofs.Finset.ExpLogNnrealLe6

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs259.ExpLogNs34

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207

set_option maxHeartbeats 800000 in
theorem log_nnreal_le_lem_27 (hH : expNnrealDef_4) (hT : aux_sym_10207.AuxNs77.zmodExpLogDef_2) : ∃ h_step_15061 : ℕ, ∀ ce : ℕ, h_step_15061 ≤ ce → ∀ A : ℝ,
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : AuxNs1686) (sc : AuxStruct286) (h η : ℝ) (m r M : ℕ) (g : ℤ → ℕ),
    AuxNs4777.LogStruct9 ce c B x sc h → LogStruct c Θ sc h η M → r + 1 ≤ M → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → expDef_21 η m (fun _ : Unit => g) → aux_sym_7357.auxDef_12108 sc →
    ∀ (Q₁ Q₀ : ℕ) [NeZero Q₁] [NeZero Q₀], (Q₀ : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ Q₁ →
      Real.log Q₁ + Real.log Q₀ ≤ sc.T ^ (1 / 1000 : ℝ) → sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ Q₀ →
    ∀ (J : w.AuxNs3805 sc Q₁ ((aux_sym_2427.aux_decl_583 g).aux_sym_3831 h η))
      (J₀ : ∀ l : Fin (r + 1), w.AuxNs3805 sc Q₀ ((nnrealDef_104 r g l).aux_sym_3831 h η)),
    ∀ R : ℕ, 2 / 5 * h * sc.G ^ 2 ≤ R → (R : ℝ) ≤ sc.G ^ 4 →
      aux_sym_7087 (aux_sym_142.zmodNnrealDef r 0 J Q₀ (Real.toNNReal (2 / 5 * h)) R)
        (AuxStruct302.smul (10 * r : ℝ≥0) (AuxStruct302.aux_decl_151 fun β : Unit × Fin (r + 1) => (J₀ β.2).toAuxStruct96.toAuxStruct302))
        (Θ ^ (-A)) := by
  obtain ⟨h_step_13413, h_step_27684⟩ := aux_sym_142.aux_sym_21 hT hH
  refine ⟨h_step_13413, fun ce hce A => ?_⟩
  obtain ⟨C, cF, hF⟩ := h_step_27684 ce hce ⌈A⌉₊
  obtain ⟨c', hD⟩ := AuxNs259.log_le_lem_412 h_step_13413 (max cF C)
  refine ⟨c' + cF + C + 1, fun c hc => ?_⟩
  intro Θ B x w sc h η m r M g h_step_55044 hSt hrM hr1 hrm hmn h_step_32633 h_step_50137 Q₁ Q₀ _ _ hQ h_step_6634 h_step_30366 J J₀ R hR1 h_step_2433
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) h_step_50137.1
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have h_step_16016 : (100 : ℝ) ≤ Θ := hSt.ge
  have h_step_36657 : (1 : ℝ) ≤ Θ := le_trans (by norm_num) h_step_16016
  have h_step_41210 : Θ ^ c ≤ sc.T := hSt.pow_le
  have h_step_1643 : Θ ^ c' ≤ sc.T := (pow_le_pow_right₀ h_step_36657 (by omega)).trans h_step_41210
  have h_step_31332 : Θ ^ cF ≤ sc.T := (pow_le_pow_right₀ h_step_36657 (by omega)).trans h_step_41210
  have h_step_23650 : (1 : ℝ) ≤ h := (one_le_pow₀ aux_sym_9572).trans h_step_55044.fld_2143
  have hh : 0 < h := by linarith
  have hη : 0 < η := hSt.aux_sym_10092
  have aux_sym_600 : η ≤ 1 / 50 := hSt.aux_sym_6187.trans (by norm_num)
  have hx : 1 ≤ x := by
    have h2 : 1 < ⌈x⌉₊ := lt_of_lt_of_le (by norm_num) (le_trans hSt.fld_2754 h_step_55044.aux_sym_9024)
    have := (Nat.lt_ceil.mp h2).le
    exact_mod_cast this
  have h_step_21377 := AuxNs200.AuxStruct21.aux_lem_30996 hx (show c' ≤ c by omega) h_step_55044
  have h_step_15033 : 0 ≤ Real.log Θ := Real.log_nonneg h_step_36657
  have hi₀ : ((⌈(C : ℝ) * Real.log Θ / η⌉₊ : ℕ) : ℝ) * η ≤ ((max cF C : ℕ) : ℝ) * Real.log Θ + 1 := by
    have h1 : ((⌈(C : ℝ) * Real.log Θ / η⌉₊ : ℕ) : ℝ) < (C : ℝ) * Real.log Θ / η + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (mul_nonneg (Nat.cast_nonneg _) h_step_15033) hη.le)
    have h2 : ((⌈(C : ℝ) * Real.log Θ / η⌉₊ : ℕ) : ℝ) * η ≤ (C : ℝ) * Real.log Θ + η := by
      have := mul_le_mul_of_nonneg_right h1.le hη.le
      rw [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
      exact this
    have h3 : (C : ℝ) ≤ ((max cF C : ℕ) : ℝ) := by exact_mod_cast le_max_right cF C
    have h4 := mul_le_mul_of_nonneg_right h3 h_step_15033
    have h5 : η ≤ 1 := by linarith [hSt.aux_sym_6187]
    linarith
  obtain ⟨h_step_5876, h_step_36235, h_step_26254⟩ := hD ce B x sc h η Θ hh hη aux_sym_600 ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊ h_step_21377 hce h_step_50137 h_step_16016 h_step_1643
    hSt.eta hi₀ rfl
  have h_step_10953 : (1 : ℝ) ≤ (Base.expDef_50 h η hh hη aux_sym_600 ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊).β := (one_le_pow₀ aux_sym_9572).trans h_step_36235.2.2.1
  have h_step_51269 : (Base.expDef_50 h η hh hη aux_sym_600 ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊).β ≤ h := by
    show h * Real.exp (-(((⌈(C : ℝ) * Real.log Θ / η⌉₊ : ℕ) : ℝ) * η)) ≤ h
    exact mul_le_of_le_one_right hh.le (Real.exp_le_one_iff.mpr (by
      have : 0 ≤ ((⌈(C : ℝ) * Real.log Θ / η⌉₊ : ℕ) : ℝ) * η := mul_nonneg (Nat.cast_nonneg _) hη.le
      linarith))
  have h_step_17974 : (1 : ℝ) ≤ (Base.expDef_50 h η hh hη aux_sym_600 ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊).β * sc.T := by nlinarith
  have h_step_11188 : ((Base.expDef_50 h η hh hη aux_sym_600 ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊).β * sc.T) ^ cF ≤ sc.G := (pow_le_pow_right₀ h_step_17974 (le_max_left cF C)).trans h_step_26254
  have h_step_17128 : (1 : ℝ) ≤ h * sc.T := by nlinarith
  have aux_sym_4939 : (1 : ℝ) ≤ sc.G := (one_le_pow₀ h_step_17128).trans h_step_55044.fld_2759
  have h_step_29810 : sc.G ^ cF ≤ sc.ω.Λ := (pow_le_pow_right₀ aux_sym_4939 (by omega)).trans h_step_55044.fld_1383
  have hrn : r ≤ sc.n := hrm.trans (by exact_mod_cast hmn)
  have h_step_8765 : (r : ℝ) ≤ Θ := by
    have h1 : ((r + 1 : ℕ) : ℝ) ≤ M := by exact_mod_cast hrM
    push_cast at h1
    linarith [hSt.names]
  have h_step_56032 : Real.log ((Base.expDef_50 h η hh hη aux_sym_600 ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊).β * sc.T) ≤ Θ :=
    (Real.log_le_log (by linarith) (mul_le_mul_of_nonneg_right h_step_51269 aux_sym_4786.le)).trans hSt.hT
  have hϖ : (((Real.toNNReal (2 / 5 * h)) : ℝ≥0) : ℝ) = 2 / 5 * ((Base.expDef_50 h η hh hη aux_sym_600 ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊).β * Real.exp ((⌈(C : ℝ) * Real.log Θ / η⌉₊ : ℕ) * (Base.expDef_50 h η hh hη aux_sym_600 ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊).η)) := by
    rw [Real.coe_toNNReal _ (by linarith)]
    show 2 / 5 * h = 2 / 5 * (h * Real.exp (-(((⌈(C : ℝ) * Real.log Θ / η⌉₊ : ℕ) : ℝ) * η)) * Real.exp (((⌈(C : ℝ) * Real.log Θ / η⌉₊ : ℕ) : ℝ) * η))
    rw [mul_assoc h, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  have aux_sym_875 : ∀ i, (fun i : ℕ => g ((i : ℤ) - ⌈(C : ℝ) * Real.log Θ / η⌉₊)) i ≤ sc.n := fun i => (h_step_32633.1 () _).trans (by exact_mod_cast hmn)
  have h_step_52232 : ∀ i, (fun i : ℕ => g ((i : ℤ) - ⌈(C : ℝ) * Real.log Θ / η⌉₊)) i ≠ 0 → i < (Base.expDef_50 h η hh hη aux_sym_600 ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊).K ∧
      (Base.expDef_50 h η hh hη aux_sym_600 ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊).aux_sym_2084 i ⊆ Set.Icc (3 * (((Real.toNNReal (2 / 5 * h)) : ℝ≥0) : ℝ)) (4 * (((Real.toNNReal (2 / 5 * h)) : ℝ≥0) : ℝ)) := by
    intro i hi
    rw [Real.coe_toNNReal _ (by linarith)]
    exact AuxNs3571.log_lt_of_exp_lem_2 hh hη aux_sym_600 ⌈(C : ℝ) * Real.log Θ / η⌉₊ (h_step_32633.2 ()) i hi
  have h_step_46246 : (((Real.toNNReal (2 / 5 * h)) : ℝ≥0) : ℝ) * sc.G ^ 2 ≤ R := by
    rw [Real.coe_toNNReal _ (by linarith)]
    exact hR1
  have h_step_29497 : (C : ℝ) ≤ sc.Y := by
    have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 by norm_num) C
    have h2C : (1 + 1 : ℝ) ^ C ≤ Θ ^ C := pow_le_pow_left₀ (by norm_num) (by linarith) C
    have h3 : Θ ^ C ≤ Θ ^ c := pow_le_pow_right₀ h_step_36657 (by omega)
    have h4 : sc.T ≤ h * sc.T := le_mul_of_one_le_left aux_sym_4786.le h_step_23650
    have h5 : h * sc.T ≤ (h * sc.T) ^ c := le_self_pow₀ h_step_17128 (by omega)
    have aux_sym_10106 : (h * sc.T) ^ c ≤ sc.Y := h_step_55044.aux_sym_4805.trans sc.aux_le_lem_5434
    linarith
  have h_step_40752 : (1 : ℝ) ≤ sc.Y := ((one_le_pow₀ h_step_17128).trans h_step_55044.aux_sym_4805).trans sc.aux_le_lem_5434
  have h_step_33655 : (0 : ℝ) ≤ sc.Y := by linarith
  have h_step_2826 : (C : ℝ) ^ r ≤ sc.Y ^ sc.n :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) h_step_29497 r).trans (pow_le_pow_right₀ h_step_40752 hrn)
  have h_step_46761 : ((Base.expDef_50 h η hh hη aux_sym_600 ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊).β * sc.T) ^ cF ≤ (h * sc.T) ^ c :=
    (pow_le_pow_left₀ (by linarith) (mul_le_mul_of_nonneg_right h_step_51269 aux_sym_4786.le) cF).trans
      (pow_le_pow_right₀ h_step_17128 (by omega))
  have h_step_35208 : sc.Y ^ sc.n * sc.Y ^ sc.n ≤ sc.Y ^ (3 * sc.n) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ h_step_40752 (by omega)
  have h_step_5702 : (C : ℝ) ^ r * sc.Y ^ sc.n * ((Base.expDef_50 h η hh hη aux_sym_600 ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊).β * sc.T) ^ cF ≤ Q₀ := by
    calc (C : ℝ) ^ r * sc.Y ^ sc.n * ((Base.expDef_50 h η hh hη aux_sym_600 ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊).β * sc.T) ^ cF
        ≤ sc.Y ^ sc.n * sc.Y ^ sc.n * (h * sc.T) ^ c :=
          mul_le_mul (mul_le_mul_of_nonneg_right h_step_2826 (pow_nonneg h_step_33655 _)) h_step_46761 (pow_nonneg (by linarith) _)
            (mul_nonneg (pow_nonneg h_step_33655 _) (pow_nonneg h_step_33655 _))
      _ ≤ sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c := mul_le_mul_of_nonneg_right h_step_35208 (pow_nonneg (by linarith) _)
      _ ≤ Q₀ := h_step_30366
  have key : ∀ (a : ℕ → ℝ → ℝ≥0), a = aux_sym_142.nnrealFinsetIndicatorDef_6 (Base.expDef_50 h η hh hη aux_sym_600 ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊) (fun i : ℕ => g ((i : ℤ) - ⌈(C : ℝ) * Real.log Θ / η⌉₊)) →
      ∀ (a' : Fin (r + 1) → ℕ → ℝ → ℝ≥0), (∀ l, a' l = aux_sym_142.nnrealFinsetIndicatorDef_3 (Base.expDef_50 h η hh hη aux_sym_600 ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊) (fun i : ℕ => g ((i : ℤ) - ⌈(C : ℝ) * Real.log Θ / η⌉₊)) r l) →
      ∀ (J : w.AuxNs3805 sc Q₁ a) (J₀ : ∀ l, w.AuxNs3805 sc Q₀ (a' l)),
      aux_sym_7087 (aux_sym_142.zmodNnrealDef r 0 J Q₀ (Real.toNNReal (2 / 5 * h)) R)
        (AuxStruct302.smul (10 * r : ℝ≥0) (AuxStruct302.aux_decl_151 fun β : Unit × Fin (r + 1) => (J₀ β.2).toAuxStruct96.toAuxStruct302))
        (Θ ^ (-((⌈A⌉₊ : ℕ) : ℝ))) := by
    intro a ha a' ha' J J₀
    obtain rfl : a' = fun l : Fin (r + 1) => aux_sym_142.nnrealFinsetIndicatorDef_3 (Base.expDef_50 h η hh hη aux_sym_600 ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊) (fun i : ℕ => g ((i : ℤ) - ⌈(C : ℝ) * Real.log Θ / η⌉₊)) r l := funext ha'
    subst ha
    exact hF w sc (Base.expDef_50 h η hh hη aux_sym_600 ⌈(C : ℝ) * Real.log Θ / η⌉₊ ⌈Real.log 2 / η⌉₊) h_step_5876 (aux_sym_9833.AuxNs3631.aux_lem_15531 h_step_36235 (le_max_left cF C)) h_step_11188 h_step_50137 h_step_29810 h_step_55044.aux_sym_3761
      Θ r hr1 hrn h_step_8765 h_step_16016 h_step_31332 hSt.aux_sym_4386 h_step_56032 (show η ≤ 1 / 10 by linarith [hSt.aux_sym_6187]) _ ⌈(C : ℝ) * Real.log Θ / η⌉₊ le_rfl le_rfl
      hϖ (fun i : ℕ => g ((i : ℤ) - ⌈(C : ℝ) * Real.log Θ / η⌉₊)) aux_sym_875 h_step_52232 R h_step_46246 h_step_2433 Q₁ Q₀ hQ h_step_6634 h_step_5702 J J₀
  have h_step_7688 := key _ (by rw [Base.aux_eq_lem_16605, AuxNs3571.log_eq_of_exp_lem_2 hη ⌈(C : ℝ) * Real.log Θ / η⌉₊ (h_step_32633.2 ())]) _
    (fun l => (AuxNs3571.log_of_exp_lem_2 hh hη aux_sym_600 ⌈(C : ℝ) * Real.log Θ / η⌉₊ (h_step_32633.2 ()) r l).symm) J J₀
  intro X hX
  refine (h_step_7688 X hX).trans ?_
  exact Real.rpow_le_rpow_of_exponent_le h_step_36657 (neg_le_neg (Nat.le_ceil A))

end aux_sym_10207.AuxNs259.ExpLogNs34
