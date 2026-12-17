module
public import Proofs.NumberField.NumberFieldFinsetSum2
public import Proofs.ZMod.ZmodFinsetCardLe6
public import Proofs.NumberField.NumberFieldFinrankLinearMapEq3

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace aux_sym_9833.Field.AuxNs1072
open aux_sym_4249 aux_sym_4249.aux_sym_1256

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

private theorem number_field_card_le_of_finset_lem (s : Finset ℕ) (g : ℕ → 𝓞 L) {H : ℝ} (hH : 0 ≤ H)
    (hg : ∀ i, NumberField.house ((g i : 𝓞 L) : L) ≤ H) :
    NumberField.house (((∏ i ∈ s, g i : 𝓞 L)) : L) ≤ H ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 : (((∏ i ∈ (∅ : Finset ℕ), g i : 𝓞 L)) : L) = ((1 : ℤ) : L) := by simp
    rw [h1, NumberField.house_intCast]
    simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ]
    have hm : (((g a * ∏ i ∈ s, g i : 𝓞 L)) : L) = ((g a : 𝓞 L) : L) * (((∏ i ∈ s, g i : 𝓞 L)) : L) := by
      push_cast
      rfl
    rw [hm]
    calc NumberField.house (((g a : 𝓞 L) : L) * (((∏ i ∈ s, g i : 𝓞 L)) : L))
        ≤ NumberField.house ((g a : 𝓞 L) : L) * NumberField.house (((∏ i ∈ s, g i : 𝓞 L)) : L) :=
          NumberField.house_mul_le _ _
      _ ≤ H * H ^ s.card := mul_le_mul (hg a) ih (NumberField.house_nonneg _) hH
      _ = H ^ s.card * H := by ring

variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : AuxNs6046 b c)

theorem aux_le_lem_10660 {j k : ℕ} (hj : j < G.N) (hk : k < G.n) :
    aux_sym_297 (fun ω => aux_sym_1850 b (auxDef_3892 b (G.X k ω) (G.finsetDef_11 k * aux_sym_1850 b (G.aux_sym_491 j ω))) ≠ aux_sym_1850 b (G.X k ω) + G.finsetDef_11 k * aux_sym_1850 b (G.aux_sym_491 j ω)) ≤
      1 / (G.u : ℝ) := by
  classical
  let e := ((Equiv.piSplitAt (⟨k, hk⟩ : Fin G.n)
      (fun i : Fin G.n => aux_sym_8728 D ((G.q₀ : ℕ) ^ (G.e + 2 * G.e * (G.n - i - 1)) * G.B₀))).prodCongr
      (Equiv.refl (aux_sym_8728 D G.B₀ × aux_sym_8728 D ((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R') ×
        (Fin G.N → aux_sym_8728 D ((G.q₀ : ℕ) ^ (2 * G.e * G.n) * G.R') × aux_sym_8728 D G.B₀)))).trans
      (Equiv.prodAssoc _ _ _)
  have h_step_27866 : AuxNs2909 fun ω => e ((fun i : Fin G.n => G.X i ω), G.Z ω, G.R ω,
      fun i : Fin G.N => (G.aux_sym_491 i ω, G.aux_sym_1100 i ω)) := aux_sym_1069.aux_lem_17925 G.aux_sym_4795 e
  obtain ⟨h_step_6856, -, hind⟩ := (aux_sym_3104
    (E := fun ω => (e ((fun i : Fin G.n => G.X i ω), G.Z ω, G.R ω,
      fun i : Fin G.N => (G.aux_sym_491 i ω, G.aux_sym_1100 i ω))).1)
    (E' := fun ω => (e ((fun i : Fin G.n => G.X i ω), G.Z ω, G.R ω,
      fun i : Fin G.N => (G.aux_sym_491 i ω, G.aux_sym_1100 i ω))).2)).mp h_step_27866
  have hF : auxDef_10189 (fun ω => G.finsetDef_11 k * aux_sym_1850 b (G.aux_sym_491 j ω)) (fun ω => (e ((fun i : Fin G.n => G.X i ω), G.Z ω,
      G.R ω, fun i : Fin G.N => (G.aux_sym_491 i ω, G.aux_sym_1100 i ω))).2) := by
    intro ω ω' h
    have h2 := congrArg (fun p => (p.2.2.2 ⟨j, hj⟩).1) h
    have hR : G.aux_sym_491 j ω = G.aux_sym_491 j ω' := h2
    show G.finsetDef_11 k * aux_sym_1850 b (G.aux_sym_491 j ω) = G.finsetDef_11 k * aux_sym_1850 b (G.aux_sym_491 j ω')
    rw [hR]
  have h_step_21955 : AuxNs2909 (G.X k) := h_step_6856
  have h_step_23585 : Indep (G.X k) (fun ω => G.finsetDef_11 k * aux_sym_1850 b (G.aux_sym_491 j ω)) := hind.mono (fun _ _ h => h) hF
  have hu : (0 : ℝ) < (G.u : ℝ) := Nat.cast_pos.mpr (pow_pos G.q₀.2.pos _)
  have hN : (0 : ℝ) < (G.aux_sym_10933 k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
  have hc1 : 1 ≤ c := G.law.one_le
  have h_step_36264 : (Fintype.card D : ℝ) ≤ c := G.law.card_le
  have hc3 : 0 ≤ c ^ 3 := pow_nonneg (by linarith) 3
  have h_step_34512 : 0 ≤ G.aux_sym_2665 := by linarith [G.fld_2980]
  have hPi : NumberField.house ((G.finsetDef_11 k : 𝓞 L) : L) ≤ G.aux_sym_2665 ^ (G.n - k) := by
    have := number_field_card_le_of_finset_lem (Finset.Ico k G.n) G.π h_step_34512 G.aux_sym_7599
    rw [Nat.card_Ico] at this
    exact this
  have hK0 : 0 ≤ c ^ 3 * G.aux_sym_2665 ^ (G.n - k) * (G.aux_sym_447 : ℝ) :=
    mul_nonneg (mul_nonneg hc3 (pow_nonneg h_step_34512 _)) (Nat.cast_nonneg _)
  have hB : ∀ ω, finsetDef_86 b (G.finsetDef_11 k * aux_sym_1850 b (G.aux_sym_491 j ω)) ≤ ⌊c ^ 3 * G.aux_sym_2665 ^ (G.n - k) * (G.aux_sym_447 : ℝ)⌋₊ := by
    intro ω
    apply Nat.le_floor
    have hlt : (finsetDef_86 b (aux_sym_1850 b (G.aux_sym_491 j ω)) : ℝ) ≤ (G.aux_sym_447 : ℝ) := by
      exact_mod_cast (aux_lt_lem_1163 b (G.aux_sym_491 j ω)).le
    calc (finsetDef_86 b (G.finsetDef_11 k * aux_sym_1850 b (G.aux_sym_491 j ω)) : ℝ)
        ≤ c ^ 3 * NumberField.house ((G.finsetDef_11 k : 𝓞 L) : L) * finsetDef_86 b (aux_sym_1850 b (G.aux_sym_491 j ω)) :=
          G.law.number_field_le_lem_8 _ _
      _ ≤ c ^ 3 * G.aux_sym_2665 ^ (G.n - k) * (G.aux_sym_447 : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hPi hc3) hlt (Nat.cast_nonneg _)
            (mul_nonneg hc3 (pow_nonneg h_step_34512 _))
  have hKu : c ^ 4 * G.aux_sym_2665 ^ (G.n - k) * (G.aux_sym_447 : ℝ) * (G.u : ℝ) ≤ (G.aux_sym_10933 k : ℝ) := by
    obtain ⟨m, hm⟩ : ∃ m, G.n - k = m + 1 := ⟨G.n - k - 1, by omega⟩
    have hm' : G.n - k - 1 = m := by omega
    have h_step_35146 : (G.aux_sym_10933 k : ℝ) = (G.u : ℝ) * (G.s : ℝ) ^ m * (G.B₀ : ℝ) := by
      simp only [AuxNs6046.aux_sym_10933, AuxNs6046.u, AuxNs6046.s]
      rw [hm']
      push_cast
      ring
    have hle : c ^ 4 * G.aux_sym_2665 * (G.aux_sym_447 : ℝ) ≤ (G.B₀ : ℝ) := G.fld_2301
    have h_step_43642 : G.aux_sym_2665 ≤ (G.u : ℝ) := by
      have h4 : 1 ≤ c ^ 4 := one_le_pow₀ hc1
      have h5 : c ^ 4 * G.aux_sym_2665 ≤ (G.u : ℝ) := G.le_u
      nlinarith
    have hus : (G.u : ℝ) ≤ (G.s : ℝ) := by
      have aux_sym_10045 : (G.s : ℝ) = (G.u : ℝ) * (G.u : ℝ) := by
        simp only [AuxNs6046.s, AuxNs6046.u]
        push_cast
        ring
      have hu1 : (1 : ℝ) ≤ (G.u : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ G.q₀.2.ne_zero)
      rw [aux_sym_10045]
      nlinarith
    have aux_sym_5406 : G.aux_sym_2665 ^ m ≤ (G.s : ℝ) ^ m := pow_le_pow_left₀ h_step_34512 (h_step_43642.trans hus) m
    rw [h_step_35146, hm, pow_succ]
    calc c ^ 4 * (G.aux_sym_2665 ^ m * G.aux_sym_2665) * (G.aux_sym_447 : ℝ) * (G.u : ℝ)
        = (c ^ 4 * G.aux_sym_2665 * (G.aux_sym_447 : ℝ)) * (G.aux_sym_2665 ^ m * (G.u : ℝ)) := by ring
      _ ≤ (G.B₀ : ℝ) * ((G.s : ℝ) ^ m * (G.u : ℝ)) :=
          mul_le_mul hle (mul_le_mul_of_nonneg_right aux_sym_5406 hu.le)
            (mul_nonneg (pow_nonneg h_step_34512 _) hu.le) (Nat.cast_nonneg _)
      _ = (G.u : ℝ) * (G.s : ℝ) ^ m * (G.B₀ : ℝ) := by ring
  refine (card_le_lem_85 b h_step_21955 h_step_23585 hB).trans ?_
  apply (div_le_div_iff₀ hN hu).mpr
  have hfl : (⌊c ^ 3 * G.aux_sym_2665 ^ (G.n - k) * (G.aux_sym_447 : ℝ)⌋₊ : ℝ) ≤ c ^ 3 * G.aux_sym_2665 ^ (G.n - k) * (G.aux_sym_447 : ℝ) :=
    Nat.floor_le hK0
  calc (Fintype.card D : ℝ) * (⌊c ^ 3 * G.aux_sym_2665 ^ (G.n - k) * (G.aux_sym_447 : ℝ)⌋₊ : ℝ) * (G.u : ℝ)
      ≤ c * (c ^ 3 * G.aux_sym_2665 ^ (G.n - k) * (G.aux_sym_447 : ℝ)) * (G.u : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul h_step_36264 hfl (Nat.cast_nonneg _) (by linarith)) hu.le
    _ = c ^ 4 * G.aux_sym_2665 ^ (G.n - k) * (G.aux_sym_447 : ℝ) * (G.u : ℝ) := by ring
    _ ≤ (G.aux_sym_10933 k : ℝ) := hKu
    _ = 1 * (G.aux_sym_10933 k : ℝ) := by ring

end aux_sym_9833.Field.AuxNs1072
