import Proofs.NumberField.NumberFieldMvpolyPrime3
import Proofs.MvPolynomial.MvpolyLogNnrealEqZero2

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10514.AuxNs3032.Over
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxStruct12 AuxNs2501 aux_sym_349
open aux_sym_4249.AuxNs4096 (aux_sym_7815 finrankSubmoduleDef_10)
variable [AuxNs32]

namespace AuxNs2163

variable {F : Type} [Field F] [NumberField F]

theorem aux_sym_3995 (a : ℤ) : aux_sym_2211 (a : 𝓞 F) = aux_sym_17 a := by
  unfold aux_sym_2211 aux_sym_17
  congr 2
  have h : ((a : 𝓞 F) : F) = ((a : ℤ) : F) := rfl
  rw [h, house_intCast, Int.cast_abs]

theorem aux_eq_zero_lem_513 : aux_sym_2211 (0 : 𝓞 F) = 0 := by
  have h := aux_sym_3995 (F := F) 0
  rw [Int.cast_zero] at h
  rw [h, aux_eq_zero_lem_2130]

theorem log_le_lem_82 (k : ℕ) {a B : ℕ} (h : a ≤ B) :
    aux_sym_2211 (a : 𝓞 F) ≤ (k + 1 : ℝ) * Real.log ((B + 2) * (k + 1)) := by
  have e : aux_sym_2211 (a : 𝓞 F) = aux_sym_17 (a : ℤ) := by rw [← aux_sym_3995 (F := F), Int.cast_natCast]
  rw [e]; exact log_le_lem_481 k h

theorem aux_le_lem_4148 {Q Q' a J : ℝ} (hQ : 0 ≤ Q) (hQQ' : Q ≤ Q') (aux_sym_5952 : 0 ≤ J) (h : Q' * a ≤ J) :
    Q * a ≤ J := by
  rcases le_or_gt 0 a with ha | ha
  · exact (mul_le_mul_of_nonneg_right hQQ' ha).trans h
  · have : Q * a ≤ 0 := by nlinarith
    linarith

end AuxNs2163

def numberFieldMvpolyLogDef : Prop := auxDef_5163 → AuxNs4549 → ∀ (F : Type) [Field F] [NumberField F] (ι κ : Type) [Fintype ι]
    [Fintype κ] (n s k : ℕ), Fintype.card ι ≤ k → Fintype.card κ ≤ k → 0 < n → n ≤ k → AuxNs6177 ι κ Unit n s k →
  ∀ (Q : ℕ) (J : ℝ) (pl : ℕ → ι) (w : ℕ → 𝓞 F) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : 𝓞 F) (q : ℕ)
    (y : ι → 𝓞 F) (e : ι → ℕ) (ρ : κ → MvPolynomial ι (𝓞 F)) (x : AuxStruct7 ι Unit s k),
    (((Q + 1) * AuxNs32.sz k : ℕ) : ℝ) ≤ J → (∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) →
    (∀ j < s, g j ≤ k ∧ w j ∣ M ∧ aux_sym_4393 (w j) ≤ J / 4) →
    (∀ l, e l * Real.log q ≤ τ l * J ∧ (((Q + 1) * AuxNs32.sz k : ℕ) : ℝ) * (aux_sym_2211 (y l) - e l * Real.log q) ≤ J) →
    (∀ i, numberFieldMvpolyCoeffDef_7 k ((Q + 1) * AuxNs32.sz k) J (ρ i)) → (∀ j < s, y (pl j) = w j) → auxDef_4726 x (fun j _ => g j) τ γ →
    numberFieldFinrankLogDef_47 n F ≤ J → (∀ l, numberFieldFinrankLogDef_47 n F ≤ τ l * J ∧ auxDef_11231 n (y l)) →
    (∀ i, ∃ P : MvPolynomial ι ℤ, ρ i = MvPolynomial.map (Int.castRingHom _) P) →
    LogStruct6 (listDef_82 ι κ Unit n s k x) Q J q M (mvpolyEvalDef_50 (s := s) (k := k) n y ρ pl)
      (auxDef_2857 (s := s) (k := k) n e pl)

open AuxNs2163 in
theorem aux_lem_19318 : numberFieldMvpolyLogDef := by
  intro flat h_step_48768 F _ _ ι κ _ _ n s k c1 c2 aux_sym_10146 aux_sym_10046 h_step_48459 Q J pl w g τ γ M q y e ρ x aux_sym_5952 hτ hw h_step_25185 hρ h_step_16510 hA hF hy hint
  have hk : 1 ≤ k := by omega
  obtain ⟨h_step_7985, aux_sym_5187, h_step_9922, hL⟩ := aux_sym_3465 h_step_48459 hk
  have h_step_8789 : (0:ℝ) < AuxNs32.sz k := by linarith
  have hJ' : ((Q:ℝ) + 1) * (AuxNs32.sz k : ℝ) ≤ J := by exact_mod_cast aux_sym_5952
  have h_step_17208 : (0:ℝ) ≤ Q := Nat.cast_nonneg Q
  have h_step_31368 : (AuxNs32.sz k : ℝ) ≤ J := by nlinarith
  have h_step_15765 : (0:ℝ) < J := by linarith
  have h_step_35628 : (0:ℝ) ≤ J := h_step_15765.le
  have he1 : 1 / (AuxNs32.sz k : ℝ) ≤ aux_sym_2158 k / k := by
    have : 1 / (AuxNs32.sz k : ℝ) ≤ 2 / (AuxNs32.sz k : ℝ) := by gcongr; norm_num
    linarith
  have h_step_17596 : ((Q:ℝ) + 1) * (AuxNs32.sz k : ℝ) ≤ (((Q + 1) * AuxNs32.sz k : ℕ) : ℝ) := by push_cast; exact le_rfl
  have hQQ' : (Q:ℝ) ≤ (((Q + 1) * AuxNs32.sz k : ℕ) : ℝ) := by nlinarith
  have h_step_18664 : 0 < (Q + 1) * AuxNs32.sz k := Nat.mul_pos (Nat.succ_pos Q) (by have := AuxNs32.aux_sym_7269 k; omega)
  have h_step_31128 : ∀ l, 0 ≤ τ l := fun l => (hτ l).1
  obtain ⟨-, hA2, -⟩ := hA
  have h_step_14942 : ∀ m, 1 / (AuxNs32.sz k : ℝ) ≤ (nnrealDef_175 x m : ℝ) := fun m => by linarith [(hA2 m).1, h_step_31128 m]
  have htT : ∀ l, 1 / (AuxNs32.sz k : ℝ) ≤ (auxDef_709 (κ := κ) x l : ℝ) := by
    have h1 : 1 / (AuxNs32.sz k : ℝ) ≤ ((1 : ℝ≥0) : ℝ) := by
      rw [NNReal.coe_one, div_le_one h_step_8789]; linarith
    intro l
    rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact h_step_14942 m
    · exact h1
    · exact h1
    · exact h_step_14942 m
    · exact h1
  have hgp : ∀ (gp : ι → Fin (aux_sym_1120 ι n s k + 1)) m, ((gp m : ℕ)) ≤ aux_sym_9892 (Fintype.card ι) n k s :=
    fun gp m => Nat.lt_succ_iff.mp (gp m).isLt
  have aux_sym_2965 : ∀ l, (Q:ℝ) * (aux_sym_2211 (y l) - e l * Real.log q) ≤ J := fun l =>
    aux_le_lem_4148 h_step_17208 hQQ' h_step_35628 (h_step_25185 l).2
  have h_step_18726 : ∀ l : aux_sym_6157 ι κ Unit s, ((0:ℕ):ℝ) * Real.log q ≤ ((auxDef_709 (κ := κ) x l : ℝ) - 1 / (AuxNs32.sz k : ℝ)) * J :=
    fun l => by rw [Nat.cast_zero, zero_mul]; exact mul_nonneg (by linarith [htT l]) h_step_35628
  have hs0 : ∀ a : 𝓞 F, (Q:ℝ) * aux_sym_2211 a ≤ J → (Q:ℝ) * (aux_sym_2211 a - ((0:ℕ):ℝ) * Real.log q) ≤ J := fun a h => by
    rw [Nat.cast_zero, zero_mul, sub_zero]; exact h
  have h_step_26775 : (Q:ℝ) * aux_sym_2211 (0 : 𝓞 F) ≤ J := by rw [aux_eq_zero_lem_513, mul_zero]; exact h_step_35628
  have aux_sym_1276 : ∀ a : ℕ, a ≤ aux_sym_9892 (Fintype.card ι) n k s → (Q:ℝ) * aux_sym_2211 (a : 𝓞 F) ≤ J := fun a ha =>
    aux_decl_399 h_step_17208 (log_le_lem_82 k ha) hL h_step_9922 h_step_8789 hJ'
  have aux_sym_7039 : ∀ j, (e (pl j) : ℝ) * Real.log q ≤ J / 4 := fun j => by
    have h1 := (h_step_25185 (pl j)).1
    have h2 := mul_le_mul_of_nonneg_right (hτ (pl j)).2 h_step_35628
    linarith
  have h_step_41736 : ∀ v, (∀ i, v ≠ .inr (.inl i)) → ∀ l, ∃ c : ℤ, mvpolyEvalDef_50 (s := s) (k := k) n y ρ pl v l = c := by
    intro v aux_sym_6589 l
    rcases v with _ | i | ⟨i, gp⟩
    · exact ⟨0, Int.cast_zero.symm⟩
    · exact absurd rfl (aux_sym_6589 i)
    · rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
      · exact ⟨(gp m : ℕ), (Int.cast_natCast _).symm⟩
      · obtain ⟨P, hP⟩ := hint c
        refine ⟨eval (fun m => ((gp m : ℕ) : ℤ)) P, ?_⟩
        change eval (fun m => ((gp m : ℕ) : 𝓞 F)) (ρ c) = Int.castRingHom _ _
        rw [hP, eval_map, eval₂_comp]
        exact congrArg (eval₂ _ · P) (funext fun m => (Int.cast_natCast _).symm)
      · exact ⟨(gp (pl j) : ℕ), (Int.cast_natCast _).symm⟩
      · by_cases hji : j ≤ i
        · exact ⟨(gp m : ℕ), (ite_eq_left hji).trans (Int.cast_natCast _).symm⟩
        · exact ⟨0, (ite_eq_right hji).trans Int.cast_zero.symm⟩
      · exact ⟨0, Int.cast_zero.symm⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, hF, fun l => ?_, fun v l => ?_, h_step_41736⟩
  · funext l; rfl
  · intro v l
    change ((auxDef_2857 (κ := κ) (s := s) (k := k) n e pl v l : ℕ) : ℝ) * Real.log q ≤
        ((auxDef_709 (κ := κ) x l : ℝ) - 1 / (AuxNs32.sz k : ℝ)) * J ∧
      (Q : ℝ) * (aux_sym_2211 (mvpolyEvalDef_50 (s := s) (k := k) n y ρ pl v l) -
        ((auxDef_2857 (κ := κ) (s := s) (k := k) n e pl v l : ℕ) : ℝ) * Real.log q) ≤ J
    rcases v with _ | i | ⟨i, gp⟩ <;> rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact ⟨h_step_18726 _, hs0 _ h_step_26775⟩
    · exact ⟨h_step_18726 _, hs0 _ h_step_26775⟩
    · exact ⟨h_step_18726 _, hs0 _ h_step_26775⟩
    · exact ⟨h_step_18726 _, hs0 _ h_step_26775⟩
    · exact ⟨h_step_18726 _, hs0 _ h_step_26775⟩
    · exact ⟨aux_decl_362 h_step_35628 (h_step_25185 m).1 (hA2 m).1 he1, aux_sym_2965 m⟩
    · exact ⟨h_step_18726 _, hs0 _ h_step_26775⟩
    · exact ⟨aux_decl_67 NNReal.coe_one h_step_35628 (aux_sym_7039 j) h_step_7985, aux_sym_2965 (pl j)⟩
    · by_cases hji : j ≤ i
      · have aux_sym_6589 : mvpolyEvalDef_50 (s := s) (k := k) n y ρ pl (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) = y m :=
          ite_eq_left hji
        have aux_sym_398 : auxDef_2857 (κ := κ) (s := s) (k := k) n e pl (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) =
            e m := ite_eq_left hji
        rw [aux_sym_6589, aux_sym_398]; exact ⟨aux_decl_362 h_step_35628 (h_step_25185 m).1 (hA2 m).1 he1, aux_sym_2965 m⟩
      · have aux_sym_6589 : mvpolyEvalDef_50 (s := s) (k := k) n y ρ pl (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) = 0 :=
          ite_eq_right hji
        have aux_sym_398 : auxDef_2857 (κ := κ) (s := s) (k := k) n e pl (.inr (.inl i)) (.inr (.inr (.inr (.inl (j, m))))) =
            0 := ite_eq_right hji
        rw [aux_sym_6589, aux_sym_398]; exact ⟨h_step_18726 _, hs0 _ h_step_26775⟩
    · exact ⟨h_step_18726 _, hs0 _ h_step_26775⟩
    · exact ⟨h_step_18726 _, hs0 _ (aux_sym_1276 _ (hgp gp m))⟩
    · exact ⟨h_step_18726 _, hs0 _ (aux_decl_131 h_step_17208 (h_step_48768 F ι k _ (aux_sym_9892 (Fintype.card ι) n k s) J (ρ c) (fun m => (gp m : ℕ)) c1
        h_step_18664 (hgp gp) (hρ c)) h_step_17596 h_step_7985 hL h_step_9922 hJ')⟩
    · exact ⟨h_step_18726 _, hs0 _ (aux_sym_1276 _ (hgp gp _))⟩
    · by_cases hji : j ≤ i
      · have aux_sym_6589 : mvpolyEvalDef_50 (s := s) (k := k) n y ρ pl (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl (j, m))))) =
            ((gp m : ℕ) : 𝓞 F) := ite_eq_left hji
        rw [aux_sym_6589]; exact ⟨h_step_18726 _, hs0 _ (aux_sym_1276 _ (hgp gp m))⟩
      · have aux_sym_6589 : mvpolyEvalDef_50 (s := s) (k := k) n y ρ pl (.inr (.inr (i, gp))) (.inr (.inr (.inr (.inl (j, m))))) =
            0 := ite_eq_right hji
        rw [aux_sym_6589]; exact ⟨h_step_18726 _, hs0 _ h_step_26775⟩
    · exact ⟨h_step_18726 _, hs0 _ h_step_26775⟩
  · intro v aux_sym_6589
    rcases v with _ | i | ⟨i, gp⟩
    · funext l; rfl
    · exact absurd rfl (aux_sym_6589 i)
    · funext l; rfl
  · intro r hr l
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    change nnrealDef_227 κ x i l = auxDef_709 (κ := κ) x l ∨
      (nnrealDef_227 κ x i l = 0 ∧ mvpolyEvalDef_50 (s := s) (k := k) n y ρ pl (.inr (.inl i)) l = 0)
    unfold nnrealDef_227
    split_ifs with hl
    · exact Or.inl rfl
    · refine Or.inr ⟨rfl, ?_⟩
      rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
      · exact absurd (by simp [aux_sym_6772]) hl
      · exact absurd (by simp [aux_sym_6772]) hl
      · exact absurd (by simp [aux_sym_6772]) hl
      · have hji : ¬ j ≤ i := fun h => hl (by simp [aux_sym_6772, h])
        exact ite_eq_right hji
      · exact absurd (by simp [aux_sym_6772]) hl
  · intro r hr f hf
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
    obtain ⟨f, -, rfl⟩ := List.mem_map.1 hf
    change y (pl i) ∣ M ∧ 2 * aux_sym_4393 (y (pl i)) ≤ (((1 : ℝ≥0) : ℝ) - 1 / (AuxNs32.sz k : ℝ)) * J
    obtain ⟨-, h_step_43837, h_step_54908⟩ := hw i i.2
    rw [h_step_16510 i i.2]
    exact ⟨h_step_43837, aux_le_lem_567 NNReal.coe_one h_step_35628 h_step_54908 h_step_7985⟩
  · have main : ∀ m, numberFieldFinrankLogDef_47 n F ≤ (nnrealDef_175 x m : ℝ) * J := fun m => (hy m).1.trans
      (mul_le_mul_of_nonneg_right (by linarith [(hA2 m).1, one_div_pos.2 h_step_8789]) h_step_35628)
    have one : numberFieldFinrankLogDef_47 n F ≤ ((1 : ℝ≥0) : ℝ) * J := by rwa [NNReal.coe_one, one_mul]
    rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    exacts [main m, one, one, main m, one]
  · have zero : auxDef_11231 n (0 : 𝓞 F) := Int.cast_zero (R := 𝓞 F) ▸ (flat (𝓞 F) n).1 0
    by_cases aux_sym_6589 : ∀ i, v ≠ .inr (.inl i)
    · obtain ⟨c, hc⟩ := h_step_41736 v aux_sym_6589 l
      exact hc ▸ (flat (𝓞 F) n).1 c
    · obtain ⟨i, rfl⟩ : ∃ i, v = .inr (.inl i) := by simpa using aux_sym_6589
      rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
      · exact (hy m).2
      · exact zero
      · exact (hy (pl j)).2
      · change auxDef_11231 n (if j ≤ i then y m else 0)
        split_ifs
        exacts [(hy m).2, zero]
      · exact zero

theorem aux_lem_10423 : auxDef_4213 := by
  intro ι κ _ _ n s k x r hr
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
  exact (List.length_map _).trans_le <| (List.length_filter_le _ _).trans <| by simp

end aux_sym_5167.aux_sym_10514.AuxNs3032.Over
