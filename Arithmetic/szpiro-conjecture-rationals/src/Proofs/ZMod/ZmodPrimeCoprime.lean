import Proofs.General.AuxLemmas627

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.AuxNs6095
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.E aux_sym_5167.E.aux_sym_96 aux_sym_5167.E.AuxNs124 aux_sym_5167.E.AuxStruct286
open aux_sym_5167.G (aux_sym_788 AuxStruct196)
open aux_sym_4249.AuxNs4096 (aux_sym_7815)
open aux_sym_4249.AuxNs4096.AuxNs5507 (aux_decl_877 aux_eq_lem_15621)

open AuxNs3967 in
def zmodPrimeListDef_4 (T : AuxNs4834) (s : AuxNs4096.AuxStruct286) (m Q : ℕ) (J : ℝ) (𝒲 : List (aux_sym_7815 (aux_sym_6738 T))) : Prop :=
  ∀ M : ℤ, M ≠ 0 → aux_sym_5167.aux_sym_17 M ≤ m * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, aux_sym_5167.E.LogStruct3 T Q J q y e →
    ∃ L : AuxNs1724 T s m (fun v l => aux_sym_5167.aux_sym_17 (y v l) / J) (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)),
        ∃ (p : ℕ) (_ : Fact p.Prime) (_ : NeZero p) (W : aux_sym_1256.zmodPrimeDef_17 p) (ζ : AuxNs1028.AuxNs5297 W T.n) (σ : ℝ)
          (E : G.AuxStruct196 T.dep → aux_sym_1256.aux_sym_1797 → ZMod (p ^ T.n)), ¬ (p : ℤ) ∣ q * M ∧ AuxNs4096.AuxNs124 ζ (σ ^ 2) ∧
          aux_sym_1256.AuxNs2909 (fun ω α => E α ω) ∧ (m : ℝ) ≤ σ ∧ σ ^ 3 ≤ p ∧
          ∀ y' : T.V → T.ι → ℤ, (∀ v, aux_sym_5167.E.auxDef_1642 q ((p : ℤ) ^ T.n) (y v) (e v) (y' v)) →
            L.listEvalDef T 𝒲 ζ σ E fun v l => ((y' v l : ℤ) : ZMod (p ^ T.n))

variable {A : aux_sym_279} {d : AuxNs273 A} {T : AuxNs4834} {s : AuxNs4096.AuxStruct286} {m Q' : ℕ} {𝒲 : List (aux_sym_7815 (AuxNs3967.aux_sym_6738 T))}

theorem of_sum_lem_39 (K : aux_sym_190 d T.n) (hK : K.Std) (hT : AuxNs3967.AuxNs327 T s m) (hQ : K.Q = 100 * m ^ 3)
    (hQ' : K.Q ^ 12 ≤ Q') (hw : ∀ x ∈ 𝒲, x.AuxNs366 (AuxNs3967.aux_sym_6738.AuxNs149 T m)) (hsum : (𝒲.map aux_decl_877).sum ≤ 35 * m ^ 3) :
    zmodPrimeListDef_4 T s m Q' K.J 𝒲 := by
  have aux_sym_2777 : AuxNs2823 := aux_sym_7389.aux_sym_2777 aux_sym_8572
  have aux_sym_9045 : AuxNs5326 := aux_sym_7389.aux_sym_9045 aux_sym_8572 aux_sym_2777
  have aux_sym_7849 : cardDef_74 := aux_sym_7389.aux_sym_7849 aux_sym_8572
  have aux_sym_4745 : distNnrealDef := aux_sym_7389.aux_sym_4745 aux_sym_8572 aux_sym_2777
  have aux_sym_5115 : expCardDef_2 := aux_sym_7389.aux_sym_5115 aux_sym_8572
  have aux_sym_7700 : nnrealDef_135 := aux_sym_7389.aux_sym_7700 aux_sym_8572
  have aux_sym_3173 : nnrealDef_96 := aux_sym_7389.aux_sym_3173 aux_sym_8572 aux_sym_7700
  have aux_sym_4086 : distDef_3 := aux_sym_7389.aux_sym_4086 aux_sym_8572
  have aux_sym_9680 : AuxNs3586 := aux_sym_7389.aux_sym_9680 aux_sym_8572 aux_sym_9045 aux_sym_7849 aux_sym_4745
  have upperBound : auxDef_158 := aux_sym_7389.upperBound aux_sym_8572
  have aux_sym_2436 : auxDef_855 := aux_sym_7389.aux_sym_2436 aux_sym_8572
  have aux_sym_9492 : nnrealDef_206 := aux_sym_7389.aux_sym_9492 aux_sym_8572
  have aux_sym_5788 : AuxNs1140 := aux_sym_7389.aux_sym_5788 aux_sym_8572 aux_sym_9492
  have aux_sym_5956 : nnrealDef_226 := aux_sym_7389.aux_sym_5956 aux_sym_8572 aux_sym_9492
  have aux_sym_3845 : nnrealDef_36 := aux_sym_7389.aux_sym_3845 aux_sym_8572 aux_sym_9492 aux_sym_5956
  have aux_sym_10148 : nnrealDef_192 := aux_sym_7389.aux_sym_10148 aux_sym_8572 aux_sym_9492 aux_sym_9045
  have aux_sym_7529 : AuxNs1157 := aux_sym_7389.aux_sym_7529 aux_sym_8572 aux_sym_9492 aux_sym_2777 aux_sym_9680
  have aux_sym_6576 : AuxNs719 := aux_sym_7389.aux_sym_6576 aux_sym_8572 aux_sym_9492 aux_sym_4086
  have aux_sym_7707 : AuxNs6711 := aux_sym_7389.aux_sym_7707 aux_sym_8572 aux_sym_9492 aux_sym_5956 aux_sym_9045 aux_sym_7849 aux_sym_4745 aux_sym_4086 aux_sym_6576
  have aux_sym_2413 : AuxNs4398 := aux_sym_7389.aux_sym_2413 aux_sym_8572 aux_sym_9492 aux_sym_5788 aux_sym_7849
  have aux_sym_7979 : AuxNs6804 := aux_sym_7389.aux_sym_7979 aux_sym_8572 aux_sym_7707
  have aux_sym_7094 : AuxNs4787 := aux_sym_7389.aux_sym_7094 aux_sym_8572 aux_sym_2777 aux_sym_7707 aux_sym_2413 aux_sym_7979
  have aux_sym_10318 : nnrealDef_116 := aux_sym_7389.aux_sym_10318 aux_sym_8572 aux_sym_9492 aux_sym_5956 aux_sym_3845 aux_sym_9045 aux_sym_7849 aux_sym_4745
  have aux_sym_4561 : nnrealDef_189 := aux_sym_7389.aux_sym_4561 aux_sym_8572 aux_sym_9492 aux_sym_5788 aux_sym_5115 aux_sym_7707
  have aux_sym_2911 : nnrealDef_69 := aux_sym_7389.aux_sym_2911 aux_sym_8572 aux_sym_9492 aux_sym_5956 aux_sym_9045 aux_sym_7849 aux_sym_4745
  have aux_sym_6633 : distLogNnrealDef_7 := aux_sym_7389.aux_sym_6633 aux_sym_8572 aux_sym_9492 aux_sym_9045 aux_sym_7849 aux_sym_4745 aux_sym_7700
  have aux_sym_5090 : logNnrealDef_9 := aux_sym_7389.aux_sym_5090 aux_sym_8572 aux_sym_9492 aux_sym_5788 aux_sym_5115
  have aux_sym_5564 : auxDef_5941 := aux_sym_7389.aux_sym_5564 aux_sym_8572
  have aux_sym_7282 : AuxNs1627 := aux_sym_7389.aux_sym_7282 aux_sym_8572
  have aux_sym_2278 : nnrealEvalDef_3 := aux_sym_7389.aux_sym_2278 aux_sym_8572 aux_sym_7282
  have aux_sym_4060 : nnrealDef_113 := aux_sym_7389.aux_sym_4060 aux_sym_8572 aux_sym_9492 aux_sym_5956 aux_sym_2777 aux_sym_9045 aux_sym_7849 aux_sym_4745
  have aux_sym_2440 : nnrealDef_137 := aux_sym_7389.aux_sym_2440 aux_sym_8572 aux_sym_2777 aux_sym_9045
  have aux_sym_1055 : nnrealDef_44 := aux_sym_7389.aux_sym_1055 aux_sym_8572 aux_sym_9492 aux_sym_5956 aux_sym_9045 aux_sym_7849 aux_sym_4745 aux_sym_2777 aux_sym_2440
  have aux_sym_7680 : nnrealDef_225 := aux_sym_7389.aux_sym_7680 aux_sym_8572 aux_sym_5956 aux_sym_2777 aux_sym_7282
  have aux_sym_3288 : nnrealDef_203 := aux_sym_7389.aux_sym_3288 aux_sym_8572
  have aux_sym_9546 : AuxNs6771 := aux_sym_7389.aux_sym_9546 aux_sym_8572 aux_sym_9492 aux_sym_7849 aux_sym_3288
  have aux_sym_8871 : nnrealDef_142 := aux_sym_7389.aux_sym_8871 aux_sym_8572 aux_sym_9045 aux_sym_3173 aux_sym_7680 aux_sym_3288
  have aux_sym_10065 : AuxNs4399 := aux_sym_7389.aux_sym_10065 aux_sym_8572 aux_sym_2278 aux_sym_9546 aux_sym_8871
  have aux_sym_1044 : nnrealEvalDef := aux_sym_7389.aux_sym_1044 aux_sym_8572 aux_sym_2777 aux_sym_9045 aux_sym_10065 upperBound
  have corner : auxDef_98 := aux_sym_7389.corner aux_sym_8572 aux_sym_9492 aux_sym_9045 aux_sym_7849 aux_sym_4745
  have aux_sym_3586 : AuxNs1772 := aux_sym_7389.aux_sym_3586 aux_sym_8572 aux_sym_2777 aux_sym_5564 aux_sym_10065
  have aux_sym_8444 : nnrealDef_197 := aux_sym_7389.aux_sym_8444 aux_sym_8572 aux_sym_9546 aux_sym_8871
  have congruence : AuxNs248 := aux_sym_7389.congruence aux_sym_8572 aux_sym_9492 aux_sym_5956 aux_sym_2777 aux_sym_9045 aux_sym_3173 aux_sym_4060 aux_sym_7680 aux_sym_9546 aux_sym_8871
  have liouville : Liouville := aux_sym_7389.liouville aux_sym_8572 aux_sym_9492 aux_sym_9045 aux_sym_3173 aux_sym_7849 aux_sym_4745 aux_sym_2436 aux_sym_10065 aux_sym_1044 corner
  have reduction : AuxNs353 := aux_sym_7389.reduction aux_sym_8572 aux_sym_9492 aux_sym_7849 aux_sym_9546 aux_sym_8871
  have aux_sym_10706 : AuxNs4679 := aux_sym_7389.aux_sym_10706 aux_sym_8572
  have aux_sym_7772 : AuxNs1229 := aux_sym_7389.aux_sym_7772 aux_sym_8572
  have aux_sym_5710 : AuxNs3569 := aux_sym_7389.aux_sym_5710 aux_sym_8572 aux_sym_10706 aux_sym_7772
  have h_step_33526 : nnrealListDef_2 := aux_lem_12498 aux_sym_9492 aux_sym_10148 aux_sym_7529 aux_sym_7707 aux_sym_7094 aux_sym_10318
    aux_sym_4561 aux_sym_2911 aux_sym_6633 aux_sym_5090
  have hN : K.AuxNs2514 := hK.num
  obtain ⟨h_step_45126, hlen, -⟩ := aux_sym_10706 T K s m hT hQ
  have hm1 : 1 ≤ m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · have h := hT.aux_sym_1412
      rw [h0] at h
      norm_num at h
    · exact h0
  have h_step_40041 : m ≤ K.Q := by
    rw [hQ]
    calc m ≤ m ^ 3 := Nat.le_self_pow (by norm_num) m
      _ ≤ 100 * m ^ 3 := Nat.le_mul_of_pos_left _ (by norm_num)
  intro M hM aux_sym_2101
  have h_step_14710 : |(M : ℝ)| ≤ Real.exp (K.Q * K.J) :=
    (exp_le_lem_63 aux_sym_2101).trans
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_40041) hN.aux_lt_lem_956.le))
  obtain ⟨a, haM, h_step_2240⟩ := h_step_33526 K T.dep T.τ hK h_step_45126 (T.rules.map (·.ω)) M
    (by rw [List.length_map]; exact hlen) hM h_step_14710
  refine ⟨a.q, a.q.2, haM, (hN.aux_sym_3054 a.q a.mem).2, ?_⟩
  intro y e hy
  obtain ⟨hle, hadm, -, -⟩ := aux_sym_7772 T a Q' y e hN hQ' hy
  obtain ⟨V⟩ := aux_sym_1055 a hK h_step_45126
  have aux_sym_8119 : ∀ r ∈ T.rules, a.nnrealDef_178 r.ω := fun r hr =>
    h_step_2240 r.ω (List.mem_map.2 ⟨r, hr, rfl⟩) fun l => (hy.wt r hr l).imp_right And.left
  obtain ⟨L, hL⟩ := aux_sym_5710 T a V s m Q' y e hN hT hQ hQ' hy aux_sym_8119 (aux_sym_3586 a hN h_step_45126 V)
    (aux_sym_8444 a hN h_step_45126 V) (congruence a hK h_step_45126 V) (liouville a hN h_step_45126 V)
  refine ⟨L, ?_⟩
  let g : AuxNs3967.aux_sym_6738 T → G.AuxNs470 T.dep (T.ι → ℤ) :=
    G.AuxNs470.map fun v : AuxNs3967.aux_sym_3628 T => aux_sym_1845 a.q a.aux_sym_9930 y e v.1
  have h_step_6258 : ∀ x ∈ 𝒲.map (fun x => x.map g), x.AuxNs366 a.AuxNs149 := by
    intro x hx
    obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.1 hx
    exact aux_sym_7815.AuxNs366.aux_decl_5 (q := fun i => a.AuxNs149 (g i)) (fun i hi => (aux_sym_7815.aux_iff_lem_1905 _ _).2 hi)
      ((hw x₀ hx₀).mono fun i hi => ⟨hadm i.y.1, ⟨hi.1, hi.2.1⟩⟩)
  have aux_sym_2965 : ((𝒲.map fun x => x.map g).map aux_decl_877).sum ≤ K.Q := by
    rw [List.map_map]
    have hf : (aux_decl_877 ∘ fun x : aux_sym_7815 (AuxNs3967.aux_sym_6738 T) => x.map g) = aux_decl_877 := funext fun x => aux_eq_lem_15621 g x
    rw [hf, hQ]
    exact hsum.trans (Nat.mul_le_mul_right _ (by norm_num))
  obtain ⟨P, h_step_42658, h_step_8840, h_step_31127, E', h_step_42058, h_step_23599⟩ :=
    reduction a hN h_step_45126 V (𝒲.map fun x => x.map g) M h_step_6258 aux_sym_2965 hM h_step_14710
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  haveI : NeZero (P : ℕ) := ⟨P.2.ne_zero⟩
  haveI : NeZero ((P : ℕ) ^ T.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hunit : IsUnit ((a.q : ℕ) : ZMod ((P : ℕ) ^ T.n)) := by
    have hcop : Nat.Coprime (a.q : ℕ) ((P : ℕ) ^ T.n) :=
      Nat.Coprime.pow_right _ ((Nat.coprime_primes a.q.2 P.2).2 fun h => h_step_8840 (Subtype.ext h.symm))
    exact (ZMod.isUnit_iff_coprime _ _).2 hcop
  have hσ := hN.aux_le_lem_9301
  refine ⟨(P : ℕ), inferInstance, inferInstance, A.res P, K.S.ζ' P, K.sig, aux_decl_774 a.q a.aux_sym_9930 0 E',
    ?_, ?_, (aux_sym_7282 ((P : ℕ) ^ T.n) a.q a.aux_sym_9930 0 E' hunit).1 h_step_42058, ?_, ?_, ?_⟩
  · intro hdvd
    have hPp : Prime ((P : ℕ) : ℤ) := Nat.prime_iff_prime_int.1 P.2
    rcases hPp.dvd_or_dvd hdvd with h | h
    · exact h_step_8840 (Subtype.ext ((Nat.prime_dvd_prime_iff_eq P.2 a.q.2).1 (Int.natCast_dvd_natCast.1 h)))
    · exact h_step_31127 h
  · rw [hN.aux_eq_lem_14825]
    exact K.S.exact P h_step_42658
  · have h1 : (m : ℝ) ≤ K.Q := by exact_mod_cast h_step_40041
    have h2 : 100 * (K.Q : ℝ) ≤ K.lam := by
      have h := hN.aux_le_lem_2126 (i :=   1) (j := 60) (by norm_num)
      rw [pow_one] at h
      exact h.trans hN.aux_sym_6560
    linarith [hσ.1, hN.aux_lt_lem_1298]
  · calc K.sig ^ 3 ≤ K.lam ^ 3 :=
          pow_le_pow_left₀ hN.aux_lem_27493.le (by linarith [hσ.2, hN.aux_sym_9855]) 3
      _ ≤ _ := (hN.aux_sym_3054 P h_step_42658).1
  · intro y' hy'
    have hfr : ∀ v, G.aux_sym_53 T.dep (fun l => ((y' v l : ℤ) : ZMod ((P : ℕ) ^ T.n))) (aux_decl_774 a.q a.aux_sym_9930 0 E') =
        aux_decl_774 a.q a.aux_sym_9930 (aux_sym_1845 a.q a.aux_sym_9930 y e v) E' := fun v =>
      (aux_sym_7282 ((P : ℕ) ^ T.n) a.q a.aux_sym_9930 (aux_sym_1845 a.q a.aux_sym_9930 y e v) E' hunit).2 _ fun l =>
        zmod_eq_lem_7 (hle v l) (by rw [Nat.cast_pow]; exact hy' v l)
    have h3 : (6 : ℝ) / (K.Q : ℝ) ^ 4 ≤ 1 / (1200 * (m : ℝ) ^ 6) := by
      have h_step_37700 : (K.Q : ℝ) = 100 * (m : ℝ) ^ 3 := by exact_mod_cast hQ
      have h_step_46769 : (1 : ℝ) ≤ (m : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast hm1)
      rw [div_le_div_iff₀ (hN.aux_lt_lem_883 4) (by positivity), h_step_37700]
      have aux_sym_755 : (100 * (m : ℝ) ^ 3) ^ 4 = 10 ^ 8 * ((m : ℝ) ^ 6 * (m : ℝ) ^ 6) := by ring
      rw [aux_sym_755]
      nlinarith [mul_le_mul_of_nonneg_left h_step_46769 (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 6)]
    intro x hx
    have h1 := h_step_23599 _ (List.mem_map.2 ⟨x, hx, rfl⟩)
    rw [aux_eq_lem_15621] at h1
    have h2 : (x.map g).eval (fun i => a.aux_sym_4865 i.y i.s i.t (i.β * K.sig) P E') =
        (x.map (G.AuxNs470.map fun v : AuxNs3967.aux_sym_3628 T => fun l => ((y' v.1 l : ℤ) : ZMod ((P : ℕ) ^ T.n)))).eval
          (G.aux_sym_7011 (K.S.ζ' P) (aux_decl_774 a.q a.aux_sym_9930 0 E') K.sig) := by
      rw [aux_sym_7815.eval_eq_lem_5, aux_sym_7815.eval_eq_lem_5]
      congr 1
      funext i
      show (K.S.ζ' P (aux_decl_774 a.q a.aux_sym_9930 (aux_sym_1845 a.q a.aux_sym_9930 y e i.y.1) E') (G.wt T.dep i.s i.t)).step (i.β * K.sig) =
        (K.S.ζ' P (G.aux_sym_53 T.dep (fun l => ((y' i.y.1 l : ℤ) : ZMod ((P : ℕ) ^ T.n))) (aux_decl_774 a.q a.aux_sym_9930 0 E'))
          (G.wt T.dep i.s i.t)).step (i.β * K.sig)
      rw [hfr]
    have hb := h1.trans (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _))
    rw [h2] at hb
    rw [hL x]
    exact hb

theorem of_sum_lem_21 {S : AuxNs1460 d T.n} {b C : ℕ} {J t : ℝ} (pre : AuxStruct28 S b C J t (100 * m ^ 3))
    (hT : AuxNs3967.AuxNs327 T s m) (tol : (100 * m ^ 3) ^ 12 ≤ Q') (hw : ∀ x ∈ 𝒲, x.AuxNs366 (AuxNs3967.aux_sym_6738.AuxNs149 T m))
    (hsum : (𝒲.map aux_decl_877).sum ≤ 35 * m ^ 3) : zmodPrimeListDef_4 T s m Q' J 𝒲 :=
  have aux_sym_5639 : expDef_54 := aux_sym_7389.aux_sym_9129 aux_sym_8572
  have aux_sym_10951 : auxDef_7559 := aux_sym_7389.aux_sym_8513 aux_sym_8572 aux_sym_5639
  of_sum_lem_39 (auxDef_14240 S b J t (100 * m ^ 3)) ⟨aux_sym_10951 _ _ _ _ _ _ pre, aux_sym_7389.aux_sym_7212 aux_sym_8572 aux_sym_5639 aux_sym_10951 _ _ _ _ _ _ pre,
    aux_sym_7389.aux_sym_7562 aux_sym_8572 aux_sym_5639 aux_sym_10951 _ _ _ _ _ _ pre, aux_sym_7389.aux_sym_7178 aux_sym_8572 aux_sym_5639 aux_sym_10951 _ _ _ _ _ _ pre⟩
    hT rfl tol hw hsum

end aux_sym_5167.AuxNs6095
