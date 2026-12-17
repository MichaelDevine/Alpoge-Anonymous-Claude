module

public import Proofs.Measure.MeasureGaloisNumberField138
public import Proofs.Measure.MeasureGaloisNumberFieldLe12
public import Proofs.Measure.MeasureGaloisNumberFieldIff
public import Proofs.Measure.MeasureGaloisNumberFieldLe228
public import Proofs.Galois.GaloisNumberFieldAlgHomLe21
public import Proofs.Galois.GaloisNumberFieldNnreal14
public import Proofs.Measure.MeasureGaloisNumberField22
public import Proofs.Galois.GaloisNumberFieldFinrankLt
public import Proofs.General.LogLe49
public import Proofs.Measure.MeasureGaloisNumberFieldLe150
public import Proofs.Measure.MeasureGaloisNumberField111

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace aux_sym_10207

open aux_sym_9833 aux_sym_9833.Field aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open AuxNs3919.LogNs17

namespace AuxNs3919.MeasureGaloisNs188


set_option maxHeartbeats 800000 in
theorem aux_eq_zero_lem_723 (hH : aux_sym_9833.Field.AuxNs305.expNnrealDef_4 L) :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ h_step_22687 : ℕ, c₀ ≤ h_step_22687 → ∀ (aux_sym_10075 aux_sym_1105 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (AuxStruct101 : aux_sym_2318 L β₀ A a c B) (R : AuxNs3715 AuxStruct101 K₀ Q cH aux_sym_10075 h_step_22687 aux_sym_1105), x₀ ≤ AuxStruct101.x →
    ∀ (X : R.AuxStruct203 → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D AuxStruct101.q) (aux_sym_7894 : Fin AuxStruct101.I → aux_sym_1797 → aux_sym_8728 AuxStruct101.w.D R.q'), R.auxDef_12946 X aux_sym_7894 →
    ∀ bi : Fin AuxStruct101.I × Fin R.aux_decl_444,
      (haveI := AuxStruct101.fld_337; R.ℛ.aux_sym_3555 (algHomDef_93 AuxStruct101.a₀ (R.S (.inr bi))) AuxStruct101.q (X (.inr bi))).aux_sym_181 = 0 ∧
      AuxStruct101.w.aux_sym_49 (haveI := AuxStruct101.fld_337; R.ℛ.aux_sym_3555 (algHomDef_93 AuxStruct101.a₀ (R.S (.inr bi))) AuxStruct101.q (X (.inr bi)))
        (AuxStruct101.x ^ ((a + 12) * (cH + 1))) (AuxStruct101.h * AuxStruct101.x ^ (-(10 * a + 70))) (AuxStruct101.x ^ (-(2 * a + 20))) := by
  intro β₀ A a K₀ Q cH
  obtain ⟨cF, hF⟩ := AuxNs3715.aux_lem_53 (L := L) β₀ A a K₀ Q cH
  obtain ⟨cG, hG⟩ := MeasureGaloisNs143.exp_le_lem_97 (L := L) β₀ A a K₀ Q cH
  obtain ⟨aux_sym_2291, aux_sym_5952⟩ := MeasureGaloisNs32.alg_hom_le_lem_38 hH β₀ A a K₀ Q cH
  refine ⟨max cF (max cG aux_sym_2291), fun h_step_22687 hc aux_sym_10075 aux_sym_1105 c B => ?_⟩
  obtain ⟨aux_sym_10451, h_step_28570⟩ := hF h_step_22687 (le_trans (le_max_left _ _) hc) aux_sym_10075 aux_sym_1105 c B
  obtain ⟨h_step_51608, h_step_7263⟩ := hG h_step_22687 (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hc) aux_sym_10075 aux_sym_1105 c B
  obtain ⟨h_step_53784, h_step_9913⟩ := aux_sym_5952 h_step_22687 (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hc) aux_sym_10075 aux_sym_1105 c B
  refine ⟨max (max aux_sym_10451 h_step_51608) (max h_step_53784 (100000 * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) + 1))),
    fun AuxStruct101 R hx X aux_sym_7894 h_step_4137 bi => ?_⟩
  have := AuxStruct101.fld_337
  have hxF : aux_sym_10451 ≤ AuxStruct101.x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have h_step_50430 : h_step_51608 ≤ AuxStruct101.x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxJ : h_step_53784 ≤ AuxStruct101.x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hxd : 100000 * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) + 1) ≤ AuxStruct101.x :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  obtain ⟨d, hd⟩ : ∃ d : ℕ, d = Fintype.card (L ≃ₐ[ℚ] L) := ⟨_, rfl⟩
  rw [← hd] at hxd
  obtain ⟨-, -, -, h_step_32598, h_step_12497, -⟩ := h_step_28570 AuxStruct101 R hxF
  obtain ⟨g, -, -, -, -, h_step_23016⟩ := h_step_7263 AuxStruct101 R h_step_50430 bi
  have J := fun τ => (h_step_9913 AuxStruct101 R hxJ bi τ).some
  have h_step_45997 : AuxNs2909 (X (.inr bi)) := R.aux_lem_7411 h_step_4137 (.inr bi)
  have h_step_27621 : 1 ≤ d := by rw [hd]; exact Fintype.card_pos
  have aux_sym_1538 : (1 : ℝ) ≤ d := by exact_mod_cast h_step_27621
  have hx1 : 1 ≤ AuxStruct101.x := by linarith
  have hx0 : 0 < AuxStruct101.x := by linarith
  have hdx : 8 * (d : ℝ) ≤ AuxStruct101.x := by linarith
  have ha : 0 ≤ a := R.fld_404
  have hD1 : (1 : ℝ) ≤ Fintype.card AuxStruct101.w.D := by exact_mod_cast AuxStruct101.w.card_le_lem_2
  have h_step_39129 : (Fintype.card AuxStruct101.w.D : ℝ) ≤ AuxStruct101.w.aux_sym_9065 := AuxStruct101.w.card_le_lem_138
  have h_step_18879 : 1 ≤ AuxStruct101.w.aux_sym_9065 := hD1.trans h_step_39129
  have h_step_51966 : Real.log AuxStruct101.x ≤ AuxStruct101.x := (Real.log_le_sub_one_of_pos hx0).trans (by linarith)
  have h_step_13617 : AuxStruct101.w.aux_sym_9065 ≤ AuxStruct101.x := by
    have h1 : AuxStruct101.w.aux_sym_9065 ≤ AuxStruct101.w.aux_sym_9065 ^ 10 := le_self_pow₀ h_step_18879 (by norm_num)
    have h2 := AuxStruct101.aux_sym_4392.aux_sym_5715
    linarith
  have h_step_14152 : (Fintype.card AuxStruct101.w.D : ℝ) ≤ AuxStruct101.x := h_step_39129.trans h_step_13617
  have h_step_34391 : 100 ≤ R.Z := R.aux_sym_5516
  have aux_sym_1266 : 1 ≤ R.Z := by linarith
  have hh : R.Z ^ 100 ≤ AuxStruct101.h := (pow_le_pow_right₀ aux_sym_1266 (by omega)).trans R.fld_2191
  have h_step_23650 : 1 ≤ AuxStruct101.h := (one_le_pow₀ aux_sym_1266).trans hh
  have hc1 : 1 ≤ c := R.fld_471.trans R.fld_2797
  have h_step_49552 : 100 ≤ AuxStruct101.sc.T := AuxStruct101.sc.aux_sym_5686
  have h_step_17128 : 1 ≤ AuxStruct101.h * AuxStruct101.sc.T := one_le_mul_of_one_le_of_one_le h_step_23650 (by linarith)
  have h_step_47881 : AuxStruct101.h * AuxStruct101.sc.T ≤ AuxStruct101.sc.G := (le_self_pow₀ h_step_17128 (by omega)).trans AuxStruct101.aux_sym_4392.fld_2759
  have h_step_27029 : AuxStruct101.h * AuxStruct101.sc.T ≤ AuxStruct101.sc.lo := (le_self_pow₀ h_step_17128 (by omega)).trans AuxStruct101.aux_sym_4392.aux_sym_4805
  have h_step_25591 : 1 ≤ AuxStruct101.sc.ω.Λ := (one_le_pow₀ h_step_17128).trans AuxStruct101.aux_sym_4392.fld_1990
  have h_step_30075 : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.prime_fld_3.one_lt.le
  have hxp : 1 ≤ AuxStruct101.x ^ (4 * (a + 30)) := Real.one_le_rpow hx1 (by linarith)
  have h_step_7887 : AuxStruct101.x ^ (4 * (a + 30)) ≤ R.Z := by
    have h1 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) := one_le_pow₀ h_step_30075
    calc AuxStruct101.x ^ (4 * (a + 30)) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) * AuxStruct101.x ^ (4 * (a + 30)) :=
          le_mul_of_one_le_left (by linarith) h1
      _ ≤ R.Z := R.alg_hom_card_fld
  have h_step_48475 : AuxStruct101.x ≤ R.Z := by
    have : AuxStruct101.x ≤ AuxStruct101.x ^ (4 * (a + 30)) := by
      conv_lhs => rw [← Real.rpow_one AuxStruct101.x]
      exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    linarith
  have h_step_24319 : 0 ≤ 4 * (a + 30) := by linarith
  have h_step_9506 : AuxStruct101.x ^ (10 * a + 70) ≤ R.Z ^ 3 :=
    (Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)).trans (aux_le_lem_4818 hx1 h_step_24319 h_step_7887 3)
  have h_step_25930 : AuxStruct101.x ^ (20 * (a + 12)) ≤ R.Z ^ 5 :=
    (Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)).trans (aux_le_lem_4818 hx1 h_step_24319 h_step_7887 5)
  have hP2 : AuxStruct101.x ^ (8 * a + 240) ≤ R.Z ^ 2 :=
    (Real.rpow_le_rpow_of_exponent_le hx1 (by push_cast; linarith)).trans (aux_le_lem_4818 hx1 h_step_24319 h_step_7887 2)
  have h_step_25678 : AuxStruct101.x ^ ((a + 12) * cH) ≤ R.q₀ :=
    (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)).trans R.fld_986
  have h_step_55937 : (R.q₀ : ℝ) ≤ R.Z := by
    have h1 : (R.q₀ : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
      le_self_pow₀ h_step_30075 (by have := Fintype.card_pos (α := L ≃ₐ[ℚ] L); omega)
    calc (R.q₀ : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) := h1
      _ ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) * AuxStruct101.x ^ (4 * (a + 30)) :=
          le_mul_of_one_le_right (by positivity) hxp
      _ ≤ R.Z := R.alg_hom_card_fld
  have h_step_39033 : AuxStruct101.x ^ ((a + 12) * cH) ≤ R.Z := h_step_25678.trans h_step_55937
  have h_step_27509 : 1 ≤ AuxStruct101.x ^ ((a + 12) * cH) :=
    Real.one_le_rpow hx1 (mul_nonneg (by linarith) (Nat.cast_nonneg _))
  have h_step_44204 : 100 ≤ R.sc'.T := R.sc'.aux_sym_5686
  have h_step_21873 : 0 < R.sc'.T := by linarith
  have h_step_14040 : 1 ≤ aux_sym_10075 := by
    rcases Nat.eq_zero_or_pos aux_sym_10075 with h0 | h0
    · have key : ∀ k : ℕ, k = 0 → R.Z ^ k = 1 := fun k hk => by rw [hk, pow_zero]
      have h := R.sc'.aux_sym_5686
      have h2 : R.sc'.T = 1 := R.fld_380.trans (key aux_sym_10075 h0)
      linarith
    · exact h0
  have h_step_52111 : R.Z ≤ R.sc'.T := by rw [R.fld_380]; exact le_self_pow₀ aux_sym_1266 (by omega)
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = R.sc'.T⁻¹ := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; positivity
  have h_step_53037 : s * R.sc'.T = 1 := by rw [hs]; exact inv_mul_cancel₀ h_step_21873.ne'
  have hs1 : s ≤ 1 / 100 := by rw [hs, one_div]; exact inv_anti₀ (by norm_num) h_step_44204
  have h_step_20410 : R.sc'.e ≤ s := by rw [hs, ← one_div]; exact R.sc'.aux_sym_2272
  have h_step_52148 : R.sc'.τ ≤ s ^ 8 := by
    have h1 : R.sc'.e / R.sc'.T ≤ s ^ 2 := by
      rw [div_eq_mul_inv, ← hs, sq]; exact mul_le_mul_of_nonneg_right h_step_20410 hs0.le
    have h2 : 0 ≤ R.sc'.e / R.sc'.T := div_nonneg R.sc'.aux_sym_1729.le h_step_21873.le
    calc R.sc'.τ ≤ (R.sc'.e / R.sc'.T) ^ 4 := R.sc'.fld_2523
      _ ≤ (s ^ 2) ^ 4 := pow_le_pow_left₀ h2 h1 4
      _ = s ^ 8 := by rw [← pow_mul]
  have h_step_26612 : aux_sym_9833.aux_sym_2300 (2 * R.sc'.τ) R.sc'.T ≤ 4 * s ^ 2 :=
    aux_le_lem_5512 R.sc'.aux_sym_3445.le hs0 hs1 h_step_53037 h_step_52148
  have h_step_17756 : R.sc'.e ≤ s ^ 4 := by
    rw [R.e'_eq, hs, inv_pow]
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) R.fld_1098)
  have h_step_14050 : R.sc'.e * R.sc'.T ^ 2 ≤ s ^ 2 := by
    have h : s ^ 4 * R.sc'.T ^ 2 = s ^ 2 := by
      calc s ^ 4 * R.sc'.T ^ 2 = s ^ 2 * (s * R.sc'.T) ^ 2 := by ring
        _ = s ^ 2 := by rw [h_step_53037]; ring
    rw [← h]; exact mul_le_mul_of_nonneg_right h_step_17756 (by positivity)
  have aux_sym_4074 : s ^ 2 ≤ AuxStruct101.x ^ (-(8 * a + 240)) := by
    rw [Real.rpow_neg hx0.le, hs, inv_pow]
    exact inv_anti₀ (Real.rpow_pos_of_pos hx0 _) (hP2.trans (pow_le_pow_left₀ (by linarith) h_step_52111 2))
  have hn : AuxStruct101.sc.n ≤ AuxStruct101.aux_sym_3042 := by
    have h_step_28299 : 1 ≤ Real.log AuxStruct101.x := by
      rw [Real.le_log_iff_exp_le hx0]
      have := Real.exp_one_lt_d9
      linarith
    have h1 : AuxStruct101.x ≤ AuxStruct101.x * Real.log AuxStruct101.x ^ 2 := le_mul_of_one_le_right hx0.le (one_le_pow₀ h_step_28299)
    rw [AuxStruct101.aux_sym_4392.n_eq]
    exact Nat.ceil_mono h1
  have h_step_51002 : R.sc'.lo⁻¹ ≤ R.sc'.τ := by
    have h_step_45916 : 0 < R.fld_1227.β := by
      refine lt_of_lt_of_le ?_ R.exp_fld_8
      have : 0 < (R.q₀ : ℝ) := by linarith
      positivity
    have hxq : AuxStruct101.x ≤ (R.q₀ : ℝ) ^ 2 := by
      have h1 : AuxStruct101.x ≤ AuxStruct101.x ^ ((a + 12) * cH + 10 * (a + 8)) := by
        conv_lhs => rw [← Real.rpow_one AuxStruct101.x]
        exact Real.rpow_le_rpow_of_exponent_le hx1
          (by have := mul_nonneg (by linarith : (0 : ℝ) ≤ a + 12) (Nat.cast_nonneg (α := ℝ) cH); linarith)
      exact h1.trans (R.fld_986.trans (le_self_pow₀ h_step_30075 (by norm_num)))
    have h_step_38957 : R.fld_1227.β ≤ R.sc'.lo := by
      rw [R.fld_2492]
      have aux_sym_5010 : 0 < (R.q₀ : ℝ) ^ 2 := by positivity
      have h1 : AuxStruct101.h * AuxStruct101.x / (R.q₀ : ℝ) ^ 2 ≤ AuxStruct101.h := by
        rw [div_le_iff₀ aux_sym_5010]; nlinarith
      have h2 : AuxStruct101.h ≤ AuxStruct101.h * AuxStruct101.sc.T := le_mul_of_one_le_right (by linarith) (by linarith)
      linarith [R.fld_1137]
    exact (inv_anti₀ h_step_45916 h_step_38957).trans R.fld_2320.1.1.2
  have h_step_24901 : ∀ P ∈ R.sc'.ω.S, ∀ τ : L ≃ₐ[ℚ] L, ∃ E : aux_sym_1797 → ZMod ((P : ℕ) ^ AuxStruct101.sc.n),
      AuxStruct101.w.AuxNs4512 P AuxStruct101.sc.n R.sc'.τ E (AuxStruct101.w.algHomDef_175 τ (X (.inr bi))) := by
    intro P hP τ
    have : NeZero ((P : ℕ) ^ AuxStruct101.sc.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
    have h_step_32314 : P ∈ AuxStruct101.w.aux_sym_5458 := AuxStruct101.aux_sym_4392.fld_916.2.1 (by rw [← R.fld_1394]; exact hP)
    have h_step_43370 : (P : ℝ) ≤ R.sc'.Y := (R.sc'.aux_sym_7862 P hP).2
    have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast P.2.one_lt.le
    have h_step_40752 : 1 ≤ R.sc'.Y := hP1.trans h_step_43370
    have h_step_11548 : 1 ≤ R.sc'.lo := by rw [R.fld_2492]; linarith
    have h_step_43576 : ((P : ℝ) ^ AuxStruct101.sc.n) * R.sc'.lo ≤ AuxStruct101.q :=
      (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (by linarith) h_step_43370 _).trans (pow_le_pow_right₀ h_step_40752 hn))
        (by linarith)).trans h_step_12497.1
    have h_step_51406 : 0 ≤ (P : ℝ) ^ AuxStruct101.sc.n := by positivity
    have hm : (P : ℕ) ^ AuxStruct101.sc.n ≤ AuxStruct101.q := by
      have h : ((P : ℝ) ^ AuxStruct101.sc.n) ≤ AuxStruct101.q := (le_mul_of_one_le_right h_step_51406 h_step_11548).trans h_step_43576
      exact_mod_cast h
    obtain ⟨E, h_step_50981, h_step_25703⟩ := aux_sym_9833.Field.AuxNs305.zmod_le_lem_6 AuxStruct101.w (β := τ) (σ := Unit) (q := fun _ => AuxStruct101.q)
      (X := fun _ => X (.inr bi)) (aux_sym_9833.Field.AuxNs305.AuxNs5678.aux_lem_33143 h_step_45997) h_step_32314 (n := AuxStruct101.sc.n) (fun _ => hm)
    refine ⟨E (), (aux_iff_lem_1763.mp h_step_50981).1 (), (h_step_25703 ()).trans ?_⟩
    have aux_sym_2439 : (0 : ℝ) < AuxStruct101.q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne AuxStruct101.q)
    show (((P : ℕ) ^ AuxStruct101.sc.n : ℕ) : ℝ) / (AuxStruct101.q : ℝ) ≤ R.sc'.τ
    rw [div_le_iff₀ aux_sym_2439]
    push_cast
    have h_step_54627 : 0 < R.sc'.lo := by linarith
    calc (P : ℝ) ^ AuxStruct101.sc.n = (P : ℝ) ^ AuxStruct101.sc.n * R.sc'.lo * R.sc'.lo⁻¹ := by field_simp
      _ ≤ AuxStruct101.q * R.sc'.lo⁻¹ := mul_le_mul_of_nonneg_right h_step_43576 (inv_nonneg.2 h_step_54627.le)
      _ ≤ AuxStruct101.q * R.sc'.τ := mul_le_mul_of_nonneg_left h_step_51002 aux_sym_2439.le
      _ = R.sc'.τ * AuxStruct101.q := mul_comm _ _
  have h_step_47883 : 0 < AuxStruct101.x ^ (-(20 * (a + 12))) := Real.rpow_pos_of_pos hx0 _
  have h_step_14258 : AuxStruct101.x ^ (-(20 * (a + 12))) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
  have hx2 : AuxStruct101.x ^ (-2 : ℝ) = (AuxStruct101.x ^ 2)⁻¹ := by rw [Real.rpow_neg hx0.le, Real.rpow_two]
  have hε : AuxStruct101.x ^ (-(20 * (a + 12))) ≤ 1 / (20 * Fintype.card AuxStruct101.w.D) := by
    have h1 : AuxStruct101.x ^ (-(20 * (a + 12))) ≤ AuxStruct101.x ^ (-2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    rw [hx2] at h1
    rw [le_div_iff₀ (by positivity)]
    have h2 : 20 * (Fintype.card AuxStruct101.w.D : ℝ) ≤ AuxStruct101.x ^ 2 := by
      have := mul_le_mul_of_nonneg_right (show (20 : ℝ) ≤ AuxStruct101.x by linarith) hx0.le
      rw [sq]; linarith
    calc AuxStruct101.x ^ (-(20 * (a + 12))) * (20 * Fintype.card AuxStruct101.w.D) ≤ (AuxStruct101.x ^ 2)⁻¹ * AuxStruct101.x ^ 2 :=
          mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 1 := inv_mul_cancel₀ (by positivity)
  have h_step_38512 : AuxStruct101.x ^ ((a + 12) * ((cH : ℝ) + 1)) ≤ AuxStruct101.sc.T := by
    have h := R.fld_2604
    rw [← Real.rpow_mul_natCast hx0.le] at h
    push_cast at h
    exact h
  have h_step_33797 : AuxStruct101.x ^ ((a + 12) * cH) ≤ max R.sc'.G AuxStruct101.sc.G :=
    (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith only [ha])).trans (h_step_38512.trans (AuxStruct101.sc.aux_sym_10381.trans (le_max_right _ _)))
  have h_step_16121 : AuxStruct101.h * AuxStruct101.x ^ (-(10 * a + 79)) ≤ max R.sc'.G AuxStruct101.sc.G := by
    have h1 : AuxStruct101.x ^ (-(10 * a + 79)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
    have h2 : AuxStruct101.h ≤ AuxStruct101.h * AuxStruct101.sc.T := le_mul_of_one_le_right (by linarith) (by linarith)
    have h3 : AuxStruct101.h * AuxStruct101.x ^ (-(10 * a + 79)) ≤ AuxStruct101.h := mul_le_of_le_one_right (by linarith) h1
    exact h3.trans (h2.trans (h_step_47881.trans (le_max_right _ _)))
  have h_step_46660 : (max R.sc'.G AuxStruct101.sc.G / R.sc'.e) ^ 20 ≤ R.sc'.ω.Λ := by
    rcases le_total R.sc'.G AuxStruct101.sc.G with h | h
    · rw [max_eq_right h, R.fld_1394]
      have hee : AuxStruct101.sc.e ≤ R.sc'.e :=
        R.aux_sym_2272.trans (div_le_self R.sc'.aux_sym_1729.le (one_le_pow₀ (by linarith)))
      have h_step_41509 : 0 ≤ AuxStruct101.sc.G := by linarith [AuxStruct101.sc.aux_sym_10381]
      calc (AuxStruct101.sc.G / R.sc'.e) ^ 20 ≤ (AuxStruct101.sc.G / AuxStruct101.sc.e) ^ 20 :=
            pow_le_pow_left₀ (div_nonneg h_step_41509 R.sc'.aux_sym_1729.le) (div_le_div_of_nonneg_left h_step_41509 AuxStruct101.sc.aux_sym_1729 hee) 20
        _ ≤ AuxStruct101.sc.ω.Λ := AuxStruct101.sc.fld_1990
    · rw [max_eq_left h]; exact R.sc'.fld_1990
  have hdist := MeasureGaloisNs17.dist_finset_le_of_alg_hom_lem_2 R.ℛ (by have := R.fld_1098; omega) (h_step_32598 (.inr bi)) h_step_12497 hn J
    (fun τ => (h_step_23016 τ).1) h_step_14258 (le_max_left R.sc'.G AuxStruct101.sc.G) h_step_46660 h_step_33797 h_step_16121 hε h_step_45997 h_step_24901
  have h_step_28685 : ∀ K : ℝ, K / (max 1 K) ^ 3 ≤ AuxStruct101.sc.ω.Λ := fun K => by
    have h1 : (1 : ℝ) ≤ max 1 K := le_max_left _ _
    have h2 : K ≤ (max 1 K) ^ 3 := (le_max_right _ _).trans (le_self_pow₀ h1 (by norm_num))
    exact (div_le_one_of_le₀ h2 (by positivity)).trans h_step_25591
  obtain ⟨hsum, -⟩ := AuxStruct101.w.dist_log_le_of_nnreal_lem_2 (Finset.univ : Finset (L ≃ₐ[ℚ] L)) (N := d)
    (by rw [hd, Finset.card_univ]) h_step_27621 (fun τ => (J τ).Y (X (.inr bi))) (fun _ => (1 : ℝ≥0)) AuxStruct101.sc.ω
    AuxStruct101.aux_sym_4392.fld_916.2.1 (R₀ := AuxStruct101.x ^ ((a + 12) * cH)) (B₀ := AuxStruct101.h * AuxStruct101.x ^ (-(10 * a + 79)))
    (e₀ := AuxStruct101.x ^ (-(20 * (a + 12)))) (S := d * (AuxStruct101.x ^ ((a + 12) * cH) + 2))
    (fun τ _ => AuxNs3846.aux_sym_181 ((J τ).aux_sym_3123 _ h_step_45997)) (fun τ _ => (J τ).approx _ h_step_45997) (fun _ _ => le_rfl)
    h_step_27509 (mul_nonneg (by linarith) (Real.rpow_nonneg hx0.le _)) h_step_47883 h_step_14258
    (lt_of_lt_of_le one_pos (le_max_left _ _)) rfl (h_step_28685 _)
  simp only [one_smul] at hsum
  have happ := aux_sym_9833.Field.AuxNs305.AuxNs1686.aux_sym_49.of_dist_lem_15 AuxStruct101.w hsum hdist
  refine ⟨AuxNs3846.aux_sym_181 (R.ℛ.aux_sym_3123 (X (.inr bi)) (h_step_32598 (.inr bi)) h_step_12497 h_step_45997),
    aux_sym_9833.Field.AuxNs305.AuxNs1686.aux_sym_49.mono AuxStruct101.w happ ?_ ?_ ?_⟩
  · exact aux_le_lem_46 hx1 ha (Nat.cast_nonneg _) (by linarith) hdx
  · exact aux_sym_33 hx1 ha aux_sym_1538 hdx h_step_34391 hh h_step_48475 (by linarith) (h_step_13617.trans h_step_48475) h_step_27509 h_step_39033 h_step_9506 h_step_25930
  · exact aux_le_lem_2929 (by linarith) ha (by linarith) (by linarith) h_step_14152 (Real.sqrt_nonneg _) h_step_26612 h_step_14050 aux_sym_4074

end AuxNs3919.MeasureGaloisNs188

end aux_sym_10207
