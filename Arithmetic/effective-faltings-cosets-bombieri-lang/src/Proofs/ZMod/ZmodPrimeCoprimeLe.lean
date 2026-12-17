import Proofs.General.LogNnrealCardDefs
import Proofs.General.CardLe6

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxStruct286
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.E.aux_sym_96 aux_sym_5167.E.AuxNs124
open aux_sym_5167.G (aux_sym_788 AuxStruct196)
open aux_sym_4249.AuxNs4096 (aux_sym_7815)
open aux_sym_4249.AuxNs4096.AuxNs5507 (aux_decl_877 aux_eq_lem_15621)

theorem exp_le_lem_63 {M : ℤ} {c : ℝ} (h : aux_sym_5167.aux_sym_17 M ≤ c) : |(M : ℝ)| ≤ Real.exp c := by
  have hpos : (0 : ℝ) < max 1 |(M : ℝ)| := lt_of_lt_of_le one_pos (le_max_left _ _)
  calc |(M : ℝ)| ≤ max 1 |(M : ℝ)| := le_max_right _ _
    _ = Real.exp (aux_sym_5167.aux_sym_17 M) := (Real.exp_log hpos).symm
    _ ≤ Real.exp c := Real.exp_le_exp.2 h

theorem zmod_eq_lem_7 {N q k e : ℕ} {y y' : ℤ} (he : e ≤ k)
    (h : (q : ℤ) ^ e * y' ≡ y [ZMOD (N : ℤ)]) :
    (q : ZMod N) ^ k * ((y' : ℤ) : ZMod N) = ((y * (q : ℤ) ^ (k - e) : ℤ) : ZMod N) := by
  have h₂ : (((q : ℤ) ^ e * y' : ℤ) : ZMod N) = ((y : ℤ) : ZMod N) :=
    (ZMod.intCast_eq_intCast_iff _ _ N).2 h
  have hk : (q : ZMod N) ^ k = (q : ZMod N) ^ (k - e) * (q : ZMod N) ^ e := by
    rw [← pow_add, Nat.sub_add_cancel he]
  push_cast at h₂ ⊢
  rw [hk, mul_assoc, h₂, mul_comm]

theorem aux_lem_6061 : auxDef_676 := by
  intro aux_sym_8572 aux_sym_10706 aux_sym_7772 aux_sym_7282 h_step_33526 aux_sym_1055 aux_sym_3586 aux_sym_8444 congruence
    liouville reduction aux_sym_5710
  intro A d T K s m Q' hK hT hQ hQ'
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
  obtain ⟨hw, hsum, -⟩ := aux_sym_8572.aux_sym_4681 T s m hT
  let g : AuxNs3967.aux_sym_6738 T → G.AuxNs470 T.dep (T.ι → ℤ) :=
    G.AuxNs470.map fun v : AuxNs3967.aux_sym_3628 T => aux_sym_1845 a.q a.aux_sym_9930 y e v.1
  have h_step_6258 : ∀ x ∈ (AuxNs3967.aux_sym_4681 T s).map (fun x => x.map g), x.AuxNs366 a.AuxNs149 := by
    intro x hx
    obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.1 hx
    exact aux_sym_7815.AuxNs366.aux_decl_5 (q := fun i => a.AuxNs149 (g i)) (fun i hi => (aux_sym_7815.aux_iff_lem_1905 _ _).2 hi)
      ((hw x₀ hx₀).1.mono fun i hi => ⟨hadm i.y.1, ⟨hi.1, hi.2.1⟩⟩)
  have aux_sym_2965 : (((AuxNs3967.aux_sym_4681 T s).map fun x => x.map g).map aux_decl_877).sum ≤ K.Q := by
    rw [List.map_map]
    have hf : (aux_decl_877 ∘ fun x : aux_sym_7815 (AuxNs3967.aux_sym_6738 T) => x.map g) = aux_decl_877 := funext fun x => aux_eq_lem_15621 g x
    rw [hf, hQ]
    exact hsum.trans (Nat.mul_le_mul_right _ (by norm_num))
  obtain ⟨P, h_step_42658, h_step_8840, h_step_31127, E', h_step_42058, h_step_23599⟩ :=
    reduction a hN h_step_45126 V ((AuxNs3967.aux_sym_4681 T s).map fun x => x.map g) M h_step_6258 aux_sym_2965 hM h_step_14710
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

end aux_sym_5167.E.AuxStruct286
