import Proofs.General.AuxLemmas118
import Proofs.General.CardLe7

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349

private theorem le_of_number_field_lem_67 (hF : AuxNs2119) {F : Type} [Field F] [NumberField F]
    (s : 𝓞 F) {N : ℤ} {H : ℕ} (hN : |N| ≤ H) : aux_sym_2211 (s - (N : 𝓞 F)) ≤ aux_sym_2211 s + H + 1 := by
  obtain ⟨-, -, -, -, hneg, -, hint, -⟩ := hF (N : 𝓞 F) s
  obtain ⟨-, -, -, aux_sym_1264, -⟩ := hF s (-(N : 𝓞 F))
  have h_step_42370 : |(N : ℝ)| ≤ (H : ℝ) := by exact_mod_cast hN
  have aux_sym_4200 : (H : ℝ) ≤ Real.exp H := by linarith [Real.add_one_le_exp (H : ℝ)]
  have hN' := hint N H (Nat.cast_nonneg H) (h_step_42370.trans aux_sym_4200)
  rw [sub_eq_add_neg]
  linarith

private theorem eq_of_zmod_lem_196 {p H : ℕ} {a b : ℤ} (hp : 2 * H < p) (ha : |a| ≤ H)
    (hb : |b| ≤ H) (e : (a : ZMod p) = (b : ZMod p)) : a = b := by
  have hd : (p : ℤ) ∣ b - a := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e
  obtain ⟨a1, a2⟩ := abs_le.1 ha
  obtain ⟨aux_sym_8407, aux_sym_6691⟩ := abs_le.1 hb
  have hlt : |b - a| < (p : ℤ) := abs_lt.2 ⟨by omega, by omega⟩
  exact (Int.eq_of_sub_eq_zero (Int.eq_zero_of_abs_lt_dvd hd hlt)).symm

theorem aux_lem_21382 : auxDef_4632 := by
  intro hM hF A n S k R H N z C s X T hs hH hX hT
  have L := hM S
  obtain ⟨f, g, hfg, hg, h_step_23599⟩ := S.aux_sym_8186.aux_sym_5632.red C
  have h_step_53081 : (0 : ℝ) ≤ 2 * (k * R) := by positivity
  have hg' : aux_sym_2669 g (2 * (k * R) * X) :=
    ⟨hg.1, fun t => (hg.2 t).trans (mul_le_mul_of_nonneg_left hX h_step_53081)⟩
  have m1 := L.fld_937 hfg hg' S.fld_2681
  have aux_sym_5417 : ∀ v, aux_sym_4393 (s - (N v : A.AuxStruct4)) ≤ T := fun v =>
    (hF (s - (N v : A.AuxStruct4)) 0).2.1.trans ((le_of_number_field_lem_67 hF s (C.le v)).trans hT)
  have aux_sym_1112 := L.all Finset.univ (2 * T) (fun v P => IsUnit (P.2 (s - (N v : A.AuxStruct4))))
    fun v _ => L.unit _ T (sub_ne_zero.2 (hs v)) (aux_sym_5417 v)
  have aux_sym_9946 : S.AuxNs6603 0 fun P : A.aux_sym_7730 => Function.Injective fun v => (N v : ZMod P.1) :=
    L.of_forall fun P hP v w e =>
      C.inj (eq_of_zmod_lem_196 (hH.trans_le (S.hP P hP).1) (C.le v) (C.le w) e)
  refine L.mono (L.and (L.and aux_sym_9946 aux_sym_1112) m1) ?_ ?_
  · simp only [Finset.card_univ, Fintype.card_fin]
    exact le_of_eq (by ring)
  · rintro P hP ⟨⟨hinj, hunit⟩, hfP⟩
    have hu : ∀ v, IsUnit (P.2 s - (N v : AuxNs265 P.1)) := fun v => by
      simpa only [map_sub, map_intCast] using hunit v (Finset.mem_univ v)
    refine ⟨hinj, hu, Real.le_sqrt_of_sq_le ?_⟩
    calc _ ≤ 4 * (k * R) * f P := h_step_23599 P s (hH.trans_le (S.hP P hP).1) hu
      _ ≤ 4 * (k * R) * S.η := mul_le_mul_of_nonneg_left hfP (by positivity)

end aux_sym_5167.aux_sym_10058.AuxNs4887
