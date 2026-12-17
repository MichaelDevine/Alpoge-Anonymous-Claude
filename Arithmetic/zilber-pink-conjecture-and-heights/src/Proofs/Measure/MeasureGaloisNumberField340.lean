module
public import Proofs.Measure.MeasureGaloisNumberField342
public import Proofs.Measure.MeasureFinsetCard2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs2624.MeasureGaloisNs101
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869 aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs2624
open aux_sym_4249.aux_sym_1256.aux_sym_1069

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {ν : Type} [Fintype ν] [DecidableEq ν]

def auxDef_1704 {w : AuxNs1686 L} {aux_sym_4014 : ν → ℕ} (X : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ)) (x y : ν) :
    ∀ i : aux_sym_1782 x y ⊕ Unit, aux_sym_1797 → aux_sym_8728 w.D (auxDef_7490 aux_sym_4014 x y i)
  | .inl γ => X γ.1
  | .inr _ => X y

def auxDef_1021 (w : AuxNs1686 L) (aux_sym_4014 : ν → ℕ) (x y : ν) (hxy : x ≠ y) :
    (∀ γ, aux_sym_8728 w.D (aux_sym_4014 γ)) ≃ aux_sym_8728 w.D (aux_sym_4014 x) × auxDef_5664 w aux_sym_4014 x y × aux_sym_8728 w.D (aux_sym_4014 y) where
  toFun f := (f x, fun γ => f γ.1, f y)
  invFun u γ := if h : γ = x then h ▸ u.1 else if h' : γ = y then h' ▸ u.2.2 else u.2.1 ⟨γ, h, h'⟩
  left_inv f := by
    funext γ
    by_cases h : γ = x
    · subst h; simp
    · by_cases h' : γ = y
      · subst h'; simp [h]
      · simp [h, h']
  right_inv u := by
    obtain ⟨u₁, r, aux_sym_2424⟩ := u
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp
    · funext γ; simp [γ.2.1, γ.2.2]
    · simp [hxy.symm]

def auxDef_10947 (w : AuxNs1686 L) (aux_sym_4014 : ν → ℕ) (x y : ν) :
    auxDef_5664 w aux_sym_4014 x y × aux_sym_8728 w.D (aux_sym_4014 y) ≃ ∀ i : aux_sym_1782 x y ⊕ Unit, aux_sym_8728 w.D (auxDef_7490 aux_sym_4014 x y i) where
  toFun u := fun
    | .inl γ => u.1 γ
    | .inr _ => u.2
  invFun f := (fun γ => f (.inl γ), f (.inr ()))
  left_inv _ := rfl
  right_inv f := by
    funext i
    rcases i with γ | ⟨⟩ <;> rfl

variable {w : AuxNs1686 L} {aux_sym_4014 : ν → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)]

theorem aux_lem_9246 {X : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ)} (hX : AuxNs2909 fun o γ => X γ o) {x y : ν} (hxy : x ≠ y) :
    AuxNs2909 fun o => (X x o, (fun γ : aux_sym_1782 x y => X γ.1 o), X y o) :=
  aux_lem_17925 hX (auxDef_1021 w aux_sym_4014 x y hxy)

theorem aux_lem_8115 {X : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ)} (hX : AuxNs2909 fun o γ => X γ o) {x y : ν} (hxy : x ≠ y) :
    AuxNs2909 fun o i => auxDef_1704 X x y i o := by
  have h₁ : AuxNs2909 fun o => ((fun γ : aux_sym_1782 x y => X γ.1 o), X y o) :=
    aux_sym_10511 (E := X x) (E' := fun o => ((fun γ : aux_sym_1782 x y => X γ.1 o), X y o)) (aux_lem_9246 hX hxy)
  have h₂ := aux_lem_17925 h₁ (auxDef_10947 w aux_sym_4014 x y)
  have e : (fun o i => auxDef_1704 X x y i o) = fun o => auxDef_10947 w aux_sym_4014 x y ((fun γ : aux_sym_1782 x y => X γ.1 o), X y o) := by
    funext o i
    rcases i with γ | ⟨⟩ <;> rfl
  rw [e]
  exact h₂

theorem aux_lem_33244 {ι : Type} [Fintype ι] [DecidableEq ι] {Γ : ι → Type} [∀ i, Fintype (Γ i)]
    {E : ∀ i, aux_sym_1797 → Γ i} (h : AuxNs2909 fun o i => E i o) (i : ι) : AuxNs2909 (E i) :=
  aux_sym_9113 (E := E i) (E' := fun o (j : {j // j ≠ i}) => E j o) (aux_lem_17925 h (Equiv.piSplitAt i Γ))

theorem exp_card_le_of_log_lem_3 {q : ℕ} [NeZero q] {B : ℝ} (h : (Fintype.card w.D : ℝ) * Real.log q ≤ B) :
    (Fintype.card (aux_sym_8728 w.D q) : ℝ) ≤ Real.exp B := by
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  rw [Fintype.card_fun, ZMod.card]
  push_cast
  rw [← Real.exp_log (pow_pos hq _), Real.log_pow]
  exact Real.exp_le_exp.mpr h

theorem aux_le_lem_10685 {t : ℝ} (ht : 100 ≤ t) : t * (t ^ 4 + 2) ≤ t ^ 30 := by
  have h1 : (1 : ℝ) ≤ t := by linarith
  have h5 : t ≤ t ^ 5 := le_self_pow₀ h1 (by norm_num)
  have aux_sym_10106 : t ^ 6 ≤ t ^ 30 := pow_le_pow_right₀ h1 (by norm_num)
  nlinarith [show t ^ 6 = t * t ^ 5 by ring]

variable {sc : AuxStruct286} {g : aux_sym_6503} {c₂ cF : ℕ} {aux_sym_5427 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : aux_sym_360 L} {κ : Type} [Fintype κ]
  [DecidableEq κ]

theorem card_le_lem_60 (K : AuxNs3404 w c₂ cF sc g aux_sym_5427 σ p κ) :
    1 ≤ g.β ∧ 100 ≤ aux_sym_5427 ∧ aux_sym_5427 ≤ sc.T ∧ (Fintype.card w.D : ℝ) ≤ aux_sym_5427 ∧ 0 ≤ sc.Y := by
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  have hβ : 1 ≤ g.β := (one_le_pow₀ hT).trans K.aux_sym_7415.1.2.2.2.1
  have h_step_7433 := K.fld_1559
  have h_step_23329 : aux_sym_5427 ≤ sc.T := by
    rw [K.T_eq]; exact le_self_pow₀ (by linarith) (by norm_num)
  have h2 : (2 : ℝ) ≤ (aux_sym_1974 p : ℝ) := by exact_mod_cast (p.1.P).2.two_le
  have hd : (Fintype.card w.D : ℝ) ≤ aux_sym_5427 := by
    have h₁ : (Fintype.card w.D : ℝ) < 2 ^ Fintype.card w.D := by exact_mod_cast Nat.lt_two_pow_self
    have h₂ : (2 : ℝ) ^ Fintype.card w.D ≤ (aux_sym_1974 p : ℝ) ^ Fintype.card w.D := pow_le_pow_left₀ (by norm_num) h2 _
    linarith [K.aux_sym_6155]
  have hY : 0 ≤ sc.Y := by
    obtain ⟨P, hP⟩ : sc.ω.S.Nonempty :=
      Finset.nonempty_of_sum_ne_zero (f := sc.ω.w) (by rw [sc.ω.aux_sym_7409]; norm_num)
    exact (Nat.cast_nonneg _).trans (sc.aux_sym_7862 P hP).2
  exact ⟨hβ, h_step_7433, h_step_23329, hd, hY⟩

theorem aux_le_lem_1997 (K : AuxNs3404 w c₂ cF sc g aux_sym_5427 σ p κ) {c : ℕ} (hc : c ≤ cF) {N : ℕ} (hN : K.logCardDef_6 N) :
    sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ N ∧ (Fintype.card w.D : ℝ) * Real.log N ≤ sc.T := by
  obtain ⟨hβ, -, h_step_23329, -, hY⟩ := card_le_lem_60 K
  obtain ⟨-, hn, hY', hT', -⟩ := K.fld_2865
  obtain ⟨-, hs, hl⟩ := hN
  rw [hn, hY', hT', Real.rpow_natCast] at hs
  have hB : 1 ≤ g.β * sc.T := by nlinarith [sc.aux_sym_5686]
  refine ⟨le_trans ?_ hs, hl.trans h_step_23329⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB hc) (pow_nonneg hY _)

theorem exists_of_alg_hom_nnreal_lem (K : AuxNs3404 w c₂ cF sc g aux_sym_5427 σ p κ) {c : ℕ} (hc : c ≤ cF) (hc₂ : 2 ≤ c)
    {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (hK : K.algHomNnrealDef_10 aux_sym_4014 a) (hν : (Fintype.card ν : ℝ) ≤ aux_sym_5427 ^ 4 + 2)
    {X : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ)} (hX : AuxNs2909 fun o γ => X γ o) {x y : ν} (hxy : x ≠ y)
    (hQ : (aux_sym_4014 y : ℝ) * sc.T ^ c ≤ aux_sym_4014 x) (τ : L ≃ₐ[ℚ] L) {aux_sym_998 : ℝ} (h_step_5902 : g.β ≤ aux_sym_998) (h_step_32047 : aux_sym_998 ≤ g.β * sc.T ^ 2)
    (hint : ∀ m μ, a (y, τ) m μ ≤ a (x, τ) m μ ∧ a (x, τ) (m + 1) μ ≤ a (y, τ) m μ)
    (aux_sym_3898 : ∀ m μ, (a (x, τ) m μ : ℝ) - a (y, τ) m μ ≠ 0 →
      g.β / sc.T ^ 2 ≤ aux_sym_998 * ((a (x, τ) m μ : ℝ) - a (y, τ) m μ) ∧ aux_sym_998 * ((a (x, τ) m μ : ℝ) - a (y, τ) m μ) ≤ μ)
    (heq : ∀ τ', τ' ≠ τ → a (x, τ') = a (y, τ')) :
    ∃ aux_sym_7877 : AuxNs4655 w sc g c (aux_sym_1782 x y) Unit (auxDef_5664 w aux_sym_4014 x y) (aux_sym_8728 w.D (aux_sym_4014 y)) (aux_sym_4014 x) (auxDef_7490 aux_sym_4014 x y),
      algHomNnrealDef_12 x y hxy X a τ aux_sym_998 aux_sym_7877 := by
  obtain ⟨hβ, h_step_7433, h_step_23329, hd, hY⟩ := card_le_lem_60 K
  have hT := sc.aux_sym_5686
  have aux_sym_6653 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have h_step_13830 : (Fintype.card ν : ℝ) ≤ aux_sym_5427 ^ 4 + 2 := hν
  have hcard : (Fintype.card w.D : ℝ) * Fintype.card (Option (aux_sym_1782 x y ⊕ Unit)) ≤ sc.T := by
    rw [Fintype.card_congr (aux_sym_6703 x y hxy), K.T_eq]
    calc (Fintype.card w.D : ℝ) * Fintype.card ν ≤ aux_sym_5427 * (aux_sym_5427 ^ 4 + 2) :=
          mul_le_mul hd h_step_13830 (Nat.cast_nonneg _) (by linarith)
      _ ≤ aux_sym_5427 ^ 30 := aux_le_lem_10685 h_step_7433
  have h_step_12352 : (Fintype.card (aux_sym_1782 x y) : ℝ) ≤ aux_sym_5427 ^ 4 + 2 :=
    (Nat.cast_le.mpr (Fintype.card_subtype_le _)).trans h_step_13830
  have h_step_49716 : (Fintype.card (auxDef_5664 w aux_sym_4014 x y) : ℝ) ≤ Real.exp sc.T := by
    rw [Fintype.card_pi]
    push_cast
    calc (∏ γ : aux_sym_1782 x y, (Fintype.card (aux_sym_8728 w.D (aux_sym_4014 γ.1)) : ℝ)) ≤ ∏ h_step_26639 : aux_sym_1782 x y, Real.exp aux_sym_5427 :=
          Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun γ _ => exp_card_le_of_log_lem_3 (hK.2 γ.1).2.2)
      _ = Real.exp (Fintype.card (aux_sym_1782 x y) * aux_sym_5427) := by
          rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]
      _ ≤ Real.exp sc.T := by
          refine Real.exp_le_exp.mpr ?_
          rw [K.T_eq]
          calc (Fintype.card (aux_sym_1782 x y) : ℝ) * aux_sym_5427 ≤ (aux_sym_5427 ^ 4 + 2) * aux_sym_5427 :=
                mul_le_mul_of_nonneg_right h_step_12352 (by linarith)
            _ = aux_sym_5427 * (aux_sym_5427 ^ 4 + 2) := by ring
            _ ≤ aux_sym_5427 ^ 30 := aux_le_lem_10685 h_step_7433
  have h_step_33525 : (Fintype.card (aux_sym_8728 w.D (aux_sym_4014 y)) : ℝ) ≤ Real.exp sc.T :=
    (exp_card_le_of_log_lem_3 (hK.2 y).2.2).trans (Real.exp_le_exp.mpr h_step_23329)
  have h_step_43771 : ∀ i, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ auxDef_7490 aux_sym_4014 x y i ∧
      (Fintype.card w.D : ℝ) * Real.log (auxDef_7490 aux_sym_4014 x y i) ≤ sc.T := by
    rintro (γ | ⟨⟩)
    · exact aux_le_lem_1997 K hc (hK.2 γ.1)
    · exact aux_le_lem_1997 K hc (hK.2 y)
  have hU := aux_lem_8115 hX hxy
  have aux_sym_3530 : ∀ P ∈ sc.ω.S, ∃ E : (aux_sym_1782 x y ⊕ Unit) × (L ≃ₐ[ℚ] L) → aux_sym_1797 → ZMod ((P : ℕ) ^ sc.n),
      w.algHomZmodDef_5 P sc.n (sc.τ / 4) E (fun γ => w.algHomDef_175 1 (auxDef_1704 X x y γ)) := by
    intro P hP
    have hPs : P ∈ w.aux_sym_5458 := K.aux_sym_7415.2.2.1.2.1 (Finset.mem_coe.mpr hP)
    set B : ℝ := g.β * sc.T with h_step_18648
    have hB : 100 ≤ B := by nlinarith
    set M : ℕ := ⌊B ^ 2⌋₊ with h_step_20107
    have hM1 : B ^ 2 - 1 < (M : ℝ) := Nat.sub_one_lt_floor _
    have hM2 : (M : ℝ) ≤ B ^ 2 := Nat.floor_le (sq_nonneg _)
    have h_step_52482 : (0 : ℝ) < M := by nlinarith
    have h_step_17019 : 0 < M := by exact_mod_cast h_step_52482
    have h_step_43370 : ((P : ℕ) : ℝ) ≤ sc.Y := (sc.aux_sym_7862 P hP).2
    have h_step_43576 : (0 : ℝ) < ((P : ℕ) : ℝ) ^ sc.n := pow_pos (by exact_mod_cast P.2.pos) _
    obtain ⟨E, hE⟩ := w.alg_hom_zmod_exists_lem_4 hPs sc.n (q := auxDef_7490 aux_sym_4014 x y) ((P : ℕ) ^ sc.n * M)
      (Nat.le_mul_of_pos_right _ h_step_17019)
      (fun i => by
        have h₁ := (h_step_43771 i).1
        have h₂ : ((P : ℕ) : ℝ) ^ sc.n * M ≤ sc.Y ^ sc.n * B ^ c :=
          mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) h_step_43370 _)
            (hM2.trans (pow_le_pow_right₀ (by linarith) hc₂)) h_step_52482.le (pow_nonneg hY _)
        exact_mod_cast h₂.trans h₁)
      (auxDef_1704 X x y) hU
    refine ⟨E, hE.1, fun α τ' => (hE.2 α τ').trans ?_⟩
    have hτ : g.β⁻¹ ≤ sc.τ := K.aux_sym_7415.1.1.2
    push_cast
    rw [mul_comm (Fintype.card w.D : ℝ), mul_div_mul_left _ _ h_step_43576.ne',
      div_le_div_iff₀ h_step_52482 (by norm_num)]
    have h_step_45916 : 0 < g.β := by linarith
    have h_step_2030 : (Fintype.card w.D : ℝ) * 4 ≤ g.β⁻¹ * (B ^ 2 / 2) := by
      have : g.β⁻¹ * (B ^ 2 / 2) = g.β * sc.T ^ 2 / 2 := by
        rw [h_step_18648]; field_simp
      rw [this]
      nlinarith
    calc (Fintype.card w.D : ℝ) * 4 ≤ g.β⁻¹ * (B ^ 2 / 2) := h_step_2030
      _ ≤ sc.τ * M := mul_le_mul hτ (by nlinarith) (by positivity) (by linarith [inv_pos.mpr h_step_45916])
  let aux_sym_7877 : AuxNs4655 w sc g c (aux_sym_1782 x y) Unit (auxDef_5664 w aux_sym_4014 x y) (aux_sym_8728 w.D (aux_sym_4014 y)) (aux_sym_4014 x) (auxDef_7490 aux_sym_4014 x y) :=
    { j := ()
      τ := τ
      card := hcard
      a := fun i => a (aux_sym_6703 x y hxy i.1, i.2)
      aux_sym_3831 := fun _ => (hK.1 _).1
      fld_2634 := fun _ => (hK.1 _).2.1
      le_one := fun _ => (hK.1 _).2.2
      aux_sym_998 := aux_sym_998
      fld_529 := h_step_5902
      fld_901 := h_step_32047
      int := hint
      aux_sym_10411 := aux_sym_3898
      eq := heq
      X := X x
      T₀ := fun o γ => X γ.1 o
      T₁ := X y
      exp_card_fld := h_step_49716
      aux_sym_6761 := h_step_33525
      aux_sym_4795 := aux_lem_9246 hX hxy
      U := auxDef_1704 X x y
      fld_499 := fun i => aux_lem_33244 hU i
      fld_1426 := fun γ _ _ h => congrFun h γ
      fld_1194 := fun _ _ _ h => h
      log_card_fld_3 := h_step_43771
      aux_sym_3530 := aux_sym_3530
      log_card_fld_4 := ⟨hQ, (aux_le_lem_1997 K hc (hK.2 x)).2⟩ }
  refine ⟨aux_sym_7877, ?_⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl⟩

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs2624.MeasureGaloisNs101
