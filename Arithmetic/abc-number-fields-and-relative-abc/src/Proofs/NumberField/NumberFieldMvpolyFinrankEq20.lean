import Proofs.WittVector.WittNumberFieldMvpoly72
import Proofs.MvPolynomial.MvpolyFinrankSubmodule17
import Proofs.Finset.FinsetSumEq18
import Proofs.MvPolynomial.MvpolySubmodulePrimeEqZero
import Proofs.NumberField.NumberFieldMvpolySubmoduleMem4
import Proofs.NumberField.NumberFieldMvpolySubmoduleEq4

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10514.AuxNs3032.Over
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxStruct12
open aux_sym_4249.AuxNs4096 (aux_sym_7815 finrankSubmoduleDef_10)
variable [AuxNs32]

namespace AuxNs5318
variable {ι κ : Type} {n s k : ℕ} {p : ℕ} [Fact p.Prime]

theorem eq_of_mvpoly_lem_163 [Fintype ι] (z : ι → AuxNs265 p) (ρ : κ → MvPolynomial ι (AuxNs265 p)) (pl : ℕ → ι)
    (i : Fin s)
    (F : AuxStruct4 (aux_sym_1256.aux_sym_7932 p) fun _ : ι => n) :
    ev (aux_sym_1256.aux_sym_7932 p) (aux_sym_2524 ι κ Unit n s) (mvpolyDef_76 (s := s) (k := k) n z ρ pl (.inr (.inl i)))
        (aux_sym_240 (κ := κ) (φ := Unit) (s := s) p n F) = ev (aux_sym_1256.aux_sym_7932 p) (fun _ : ι => n) z F := by
  unfold aux_sym_240 ev
  rw [MvPolynomial.aeval_rename]
  congr 2
  funext v
  simp [mvpolyDef_76, aux_sym_3628.aux_decl_111, aux_sym_7958, auxDef_7101, aux_sym_2524]

theorem mem_of_mvpoly_lem_12 [Fintype ι] [Fintype κ] (z : ι → AuxNs265 p)
    (ρ : κ → MvPolynomial ι (AuxNs265 p)) (pl : ℕ → ι) (i j : Fin s)
    (hij : i ≤ j) : ∀ l ∈ aux_sym_6772 κ i, mvpolyDef_76 (s := s) (k := k) n z ρ pl (.inr (.inl i)) l =
      mvpolyDef_76 (s := s) (k := k) n z ρ pl (.inr (.inl j)) l := by
  intro l hl
  have key : aux_sym_7958 (s := s) (k := k) n z ρ pl (.inr (.inl i)) l =
      aux_sym_7958 (s := s) (k := k) n z ρ pl (.inr (.inl j)) l := by
    rcases l with m | c | aux_sym_9256 | ⟨j', m⟩ | w
    · rfl
    · rfl
    · rfl
    · simp only [aux_sym_6772, Finset.mem_filter, Finset.mem_univ, true_and] at hl
      simp [aux_sym_7958, hl, le_trans hl hij]
    · rfl
  simp only [mvpolyDef_76, aux_sym_3628.aux_decl_111, key]

theorem aux_lt_lem_477 (k : ℕ) : (0 : ℝ) < AuxNs32.sz k := by
  exact_mod_cast (show 0 < AuxNs32.sz k by have := AuxNs32.aux_sym_7269 k; omega)

end AuxNs5318

open AuxNs5318 in
theorem aux_lem_27376 : AuxNs5318 := by
  intro h1 h_step_17385 hloc h2 h_step_256 h_step_42554 ι κ _ _ n s k hι hκ aux_sym_1930 hnk h_step_48459 p _ z ρ pl g τ γ x N dp dq hρ
      hp hN aux_sym_4271
    aux_sym_4142 aux_sym_3898 h_step_21135 h_step_34073 F hF
  by_contra aux_sym_8036
  obtain ⟨i, hi, G, hG, h_step_41509⟩ := ne_zero_of_prime_lem_5 p _ τ γ _ z s F hF aux_sym_8036
  have hs : 0 < s := by omega
  have hk : 1 ≤ k := by omega
  have hsk := h_step_48459.le
  have hθ := h_step_48459.pos
  have h_step_31626 := h_step_48459.count
  have h_step_28005 := aux_lt_lem_353 k s hk hsk
  have h_step_24957 : (4 * k ^ 2 + 2 * k + 1) * k ≤ AuxNs32.sz k := by
    have := AuxNs32.aux_sym_7269 k
    nlinarith [Nat.mul_le_mul hk (le_refl (k ^ 2)), Nat.mul_le_mul hk (le_refl k)]
  have h_step_7190 : 0 < N := lt_of_lt_of_le (aux_lt_lem_477 k) hN
  let i' : Fin s := ⟨i, hi⟩
  let L : Fin s := ⟨s - 1, by omega⟩
  have h_step_52682 : i' ≤ L := Fin.le_iff_val_le_val.2 (by simp only [i', L]; omega)
  set aux_sym_5721 := mvpolyDef_76 (s := s) (k := k) n z ρ pl with hyv
  have h_step_46337 := h_step_256 ι κ n s k hι hκ aux_sym_1930 hnk h_step_48459 p z ρ pl g τ γ x N h_step_34073 (fun c => (hρ c).1) hp hN aux_sym_4271
    i' (fun _ => G) (fun _ => hG)
  have aux_sym_398 : ev (aux_sym_1256.aux_sym_7932 p) (aux_sym_2524 ι κ Unit n s) (aux_sym_5721 (.inr (.inl L)))
      (∏ _a : Fin (aux_sym_10237 k s (i' + 1) N), aux_sym_240 (κ := κ) (φ := Unit) (s := s) p n G) ≠ 0 := by
    rw [map_prod]
    simp only [hyv, eq_of_mvpoly_lem_163 z ρ pl L G]
    rw [Finset.prod_const]
    exact pow_ne_zero _ h_step_41509
  have hE := h_step_17385 p (aux_sym_2524 ι κ Unit n s) N aux_sym_5721 (.inr (.inl L)) (auxDef_12410 k s) (aux_sym_1660 κ n x i')
    (∏ _a : Fin (aux_sym_10237 k s (i' + 1) N), aux_sym_240 (κ := κ) (φ := Unit) (s := s) p n G) aux_sym_398 hθ
    (fun R hR => h_step_46337 R
      (mem_of_prime_finset_lem_6 p _ (aux_sym_6772 (ι := ι) (φ := Unit) κ i') h_step_7190.le (aux_le_lem_3134 hθ _) hR).1
      (mem_of_prime_finset_lem_6 p _ (aux_sym_6772 (ι := ι) (φ := Unit) κ i') h_step_7190.le (aux_le_lem_645 k s _) hR).2)
  have hL : (aux_sym_7815.atom (AuxNs4792.t (.inr (.inl L)) Finset.univ (auxDef_12410 k s)) :
      aux_sym_7815 (AuxNs4792 (aux_sym_6157 ι κ Unit s) (aux_sym_10993 ι s (aux_sym_1120 ι n s k)))) = aux_sym_10233 κ n L := by
    simp only [aux_sym_10233, L, finset_lem_13 hs]
  rw [hL] at hE
  have h_step_13491 := h_step_42554 h1 hloc h2 ι κ n s k hι hκ aux_sym_1930 hnk h_step_48459 p z ρ pl x N dp dq hρ hp hN aux_sym_4271
    aux_sym_4142 aux_sym_3898 h_step_21135 i'
  have h_step_4910 : submoduleDef_144 p (aux_sym_2524 ι κ Unit n s) N aux_sym_5721 (aux_sym_10233 κ n i') ≤
      submoduleDef_144 p (aux_sym_2524 ι κ Unit n s) N aux_sym_5721 (aux_sym_10233 κ n L) := by
    have hsub : aux_sym_6772 (ι := ι) (φ := Unit) κ i' ⊆ aux_sym_6772 (ι := ι) (φ := Unit) κ L := by
      rw [show aux_sym_6772 (ι := ι) (φ := Unit) κ L = Finset.univ from finset_lem_13 hs]; exact
          Finset.subset_univ _
    have hc := hloc p (aux_sym_2524 ι κ Unit n s) (aux_sym_5721 (.inr (.inl i'))) (aux_sym_5721 (.inr (.inl L)))
      (aux_sym_6772 (ι := ι) (φ := Unit) κ i') (aux_sym_6772 (ι := ι) (φ := Unit) κ L) (auxDef_12410 k s * N)
      (fun l hl j _ => by rw [hyv, mem_of_mvpoly_lem_12 z ρ pl i' L h_step_52682 l hl]) hsub
    exact Submodule.comap_mono hc
  have aux_sym_9197 := h1 p (aux_sym_2524 ι κ Unit n s) N aux_sym_5721 (aux_sym_10233 κ n L) (aux_sym_10233 κ n i') (aux_sym_1660 κ n x i')
  have aux_sym_6647 := aux_sym_9197.2.2.2.2.1 h_step_4910
  have h_step_35581 := aux_sym_9197.2.2.2.2.2.1
  have hcard := card_le_lem_430 (ι := ι) (κ := κ) (φ := Unit) hι hκ
      (by simp only [Fintype.card_unit]; omega) hnk hsk
  have hb : (Fintype.card (aux_sym_384 (aux_sym_2524 ι κ Unit n s)) : ℝ) ≤ N :=
    (Nat.cast_le.2 (hcard.trans h_step_24957)).trans hN
  have hR := finrank_card_le_lem_3 (p := p) (dep := aux_sym_2524 ι κ Unit n s) (K := aux_sym_1256.aux_sym_7932 p) hθ h_step_7190 hb
  have hD := finrank_lt_of_prime_lem p (aux_sym_2524 ι κ Unit n s) h_step_7190
  have aux_sym_8976 : (auxDef_12410 k s / 2) ^ Fintype.card (aux_sym_384 (aux_sym_2524 ι κ Unit n s)) ≤
      (Module.finrank (aux_sym_1256.aux_sym_7932 p) (submoduleDef_41 p (aux_sym_2524 ι κ Unit n s) (aux_sym_1256.aux_sym_7932 p) 1
          (auxDef_12410 k s * N)) : ℝ) /
        Module.finrank (aux_sym_1256.aux_sym_7932 p) (aux_sym_5392 p (aux_sym_2524 ι κ Unit n s) (aux_sym_1256.aux_sym_7932 p) N) :=
    (le_div_iff₀ (by exact_mod_cast hD)).2 hR
  have h_step_16523 : aux_sym_8628 k s (i' : ℕ) / (AuxNs32.sz k : ℝ) ≤ aux_sym_8628 k s s / (AuxNs32.sz k : ℝ) :=
    div_le_div_of_nonneg_right (aux_le_lem_372 (by simp only [i']; omega)) (aux_lt_lem_477 k).le
  linarith

end aux_sym_5167.aux_sym_10514.AuxNs3032.Over

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10514.AuxNs3032.Over
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxStruct12
  AuxNs2501 aux_sym_349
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

theorem aux_le_lem_4148 {Q Q' a J : ℝ} (hQ : 0 ≤ Q) (hQQ' : Q ≤ Q') (aux_sym_5952 : 0 ≤ J)
    (h : Q' * a ≤ J) :
    Q * a ≤ J := by
  rcases le_or_gt 0 a with ha | ha
  · exact (mul_le_mul_of_nonneg_right hQQ' ha).trans h
  · have : Q * a ≤ 0 := by nlinarith
    linarith

end AuxNs2163

open AuxNs2163 in
theorem aux_lem_1481 : AuxNs2163 := by
  intro h_step_48768 F _ _ ι κ _ _ n s k c1 c2 aux_sym_10146 aux_sym_10046 h_step_48459 Q J pl w g τ γ M q y e ρ x aux_sym_5952 hτ hw h_step_25185 hρ h_step_16510 hA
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
  have h_step_17596 : ((Q:ℝ) + 1) * (AuxNs32.sz k : ℝ) ≤ (((Q + 1) * AuxNs32.sz k : ℕ) : ℝ) := by
    push_cast; exact le_rfl
  have hQQ' : (Q:ℝ) ≤ (((Q + 1) * AuxNs32.sz k : ℕ) : ℝ) := by nlinarith
  have h_step_18664 : 0 < (Q + 1) * AuxNs32.sz k :=
      Nat.mul_pos (Nat.succ_pos Q) (by have := AuxNs32.aux_sym_7269 k; omega)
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
  have h_step_18726 : ∀ l : aux_sym_6157 ι κ Unit s, ((0:ℕ):ℝ) * Real.log q ≤
      ((auxDef_709 (κ := κ) x l : ℝ) - 1 / (AuxNs32.sz k : ℝ)) * J :=
    fun l => by rw [Nat.cast_zero, zero_mul]; exact mul_nonneg (by linarith [htT l]) h_step_35628
  have hs0 : ∀ a : 𝓞 F, (Q:ℝ) * aux_sym_2211 a ≤ J → (Q:ℝ) * (aux_sym_2211 a - ((0:ℕ):ℝ) * Real.log q) ≤ J :=
      fun a h => by
    rw [Nat.cast_zero, zero_mul, sub_zero]; exact h
  have h_step_26775 : (Q:ℝ) * aux_sym_2211 (0 : 𝓞 F) ≤ J := by rw [aux_eq_zero_lem_513, mul_zero]; exact h_step_35628
  have aux_sym_1276 : ∀ a : ℕ, a ≤ aux_sym_9892 (Fintype.card ι) n k s → (Q:ℝ) * aux_sym_2211 (a : 𝓞 F) ≤ J := fun a ha =>
    aux_decl_399 h_step_17208 (log_le_lem_82 k ha) hL h_step_9922 h_step_8789 hJ'
  have aux_sym_7039 : ∀ j, (e (pl j) : ℝ) * Real.log q ≤ J / 4 := fun j => by
    have h1 := (h_step_25185 (pl j)).1
    have h2 := mul_le_mul_of_nonneg_right (hτ (pl j)).2 h_step_35628
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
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
      · have aux_sym_6589 : mvpolyEvalDef_50 (s := s) (k := k) n y ρ pl (.inr (.inl i))
            (.inr (.inr (.inr (.inl (j, m))))) = y m :=
          ite_eq_left hji
        have aux_sym_398 : auxDef_2857 (κ := κ) (s := s) (k := k) n e pl (.inr (.inl i))
            (.inr (.inr (.inr (.inl (j, m))))) =
            e m := ite_eq_left hji
        rw [aux_sym_6589, aux_sym_398]; exact ⟨aux_decl_362 h_step_35628 (h_step_25185 m).1 (hA2 m).1 he1, aux_sym_2965 m⟩
      · have aux_sym_6589 : mvpolyEvalDef_50 (s := s) (k := k) n y ρ pl (.inr (.inl i))
            (.inr (.inr (.inr (.inl (j, m))))) = 0 :=
          ite_eq_right hji
        have aux_sym_398 : auxDef_2857 (κ := κ) (s := s) (k := k) n e pl (.inr (.inl i))
            (.inr (.inr (.inr (.inl (j, m))))) =
            0 := ite_eq_right hji
        rw [aux_sym_6589, aux_sym_398]; exact ⟨h_step_18726 _, hs0 _ h_step_26775⟩
    · exact ⟨h_step_18726 _, hs0 _ h_step_26775⟩
    · exact ⟨h_step_18726 _, hs0 _ (aux_sym_1276 _ (hgp gp m))⟩
    · exact ⟨h_step_18726 _, hs0 _ (aux_decl_131 h_step_17208 (h_step_48768 F ι k _ (aux_sym_9892 (Fintype.card ι) n k s) J (ρ c)
          (fun m => (gp m : ℕ)) c1
        h_step_18664 (hgp gp) (hρ c)) h_step_17596 h_step_7985 hL h_step_9922 hJ')⟩
    · exact ⟨h_step_18726 _, hs0 _ (aux_sym_1276 _ (hgp gp _))⟩
    · by_cases hji : j ≤ i
      · have aux_sym_6589 : mvpolyEvalDef_50 (s := s) (k := k) n y ρ pl (.inr (.inr (i, gp)))
            (.inr (.inr (.inr (.inl (j, m))))) =
            ((gp m : ℕ) : 𝓞 F) := ite_eq_left hji
        rw [aux_sym_6589]; exact ⟨h_step_18726 _, hs0 _ (aux_sym_1276 _ (hgp gp m))⟩
      · have aux_sym_6589 : mvpolyEvalDef_50 (s := s) (k := k) n y ρ pl (.inr (.inr (i, gp)))
            (.inr (.inr (.inr (.inl (j, m))))) =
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

theorem aux_lem_10423 : auxDef_4213 := by
  intro ι κ _ _ n s k x r hr
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
  exact (List.length_map _).trans_le <| (List.length_filter_le _ _).trans <| by simp

end aux_sym_5167.aux_sym_10514.AuxNs3032.Over

end

end
