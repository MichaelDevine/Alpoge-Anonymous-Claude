import Proofs.MvPolynomial.MvpolyExpLogLe7
import Proofs.Prime.CoprimeLogNnrealEq2
import Proofs.Metric.DistExpLog4
import Proofs.Metric.ZmodDistExpLe2
import Proofs.General.NnrealSumLe
import Proofs.ZMod.ZmodCoprimeNnreal2
import Proofs.General.ExpLogNnreal2
import Proofs.Finset.TraceExpNnrealEq
import Proofs.Finset.NnrealFinsetCardLe14
import Proofs.General.ExpNnrealSumLe
import Proofs.Finset.ExpLogNnrealLe4
import Proofs.WittVector.WittNumberFieldMvpoly52
import Proofs.ZMod.ZmodPrimeList2
import Proofs.General.AuxLemmas1323
import Proofs.Submodule.FinrankSubmoduleZmod2
import Proofs.Measure.MeasureFilterNnreal5
import Proofs.WittVector.WittMvpolySubmodule34

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.AuxNs6095
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_5167.E
open aux_sym_5167.G (aux_sym_788 AuxStruct196)
open aux_sym_4249.AuxNs4096 (aux_sym_7815)
open aux_sym_4249.AuxNs4096.AuxNs5507 (aux_decl_877 aux_eq_lem_15621)

def zmodPrimeListDef_4 (T : AuxNs4834) (s : AuxNs4096.AuxStruct286) (m Q : ℕ) (J : ℝ) (𝒲 : List (aux_sym_7815 (AuxNs3967.aux_sym_6738 T))) : Prop :=
  ∀ M : ℤ, M ≠ 0 → aux_sym_5167.aux_sym_17 M ≤ m * J → ∃ q : ℕ, q.Prime ∧ ¬ (q : ℤ) ∣ M ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, aux_sym_5167.E.LogStruct3 T Q J q y e →
    ∃ L : AuxNs3967.AuxNs1724 T s m (fun v l => aux_sym_5167.aux_sym_17 (y v l) / J) (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)),
        ∃ (p : ℕ) (_ : Fact p.Prime) (_ : NeZero p) (W : aux_sym_1256.zmodPrimeDef_17 p) (ζ : AuxNs1028.AuxNs5297 W T.n) (σ : ℝ)
          (E : G.AuxStruct196 T.dep → aux_sym_1256.aux_sym_1797 → ZMod (p ^ T.n)), ¬ (p : ℤ) ∣ q * M ∧ AuxNs4096.AuxNs124 ζ (σ ^ 2) ∧
          aux_sym_1256.AuxNs2909 (fun ω α => E α ω) ∧ (m : ℝ) ≤ σ ∧ σ ^ 3 ≤ p ∧
          ∀ y' : T.V → T.ι → ℤ, (∀ v, aux_sym_5167.E.auxDef_1642 q ((p : ℤ) ^ T.n) (y v) (e v) (y' v)) →
            L.listEvalDef T 𝒲 ζ σ E fun v l => ((y' v l : ℤ) : ZMod (p ^ T.n))

variable {A : aux_sym_279} {d : AuxNs273 A} {T : AuxNs4834} {s : AuxNs4096.AuxStruct286} {m Q' : ℕ} {𝒲 : List (aux_sym_7815 (AuxNs3967.aux_sym_6738 T))}

theorem of_sum_lem_39 (K : aux_sym_4781.AuxStruct286.AuxNs3387 d T.n) (hK : K.AuxNs1447) (hT : AuxNs3967.AuxNs327 T s m) (hQ : K.Q = 100 * m ^ 3)
    (hQ' : K.Q ^ 12 ≤ Q') (hw : ∀ x ∈ 𝒲, x.AuxNs366 (AuxNs3967.aux_sym_6738.AuxNs149 T m)) (hsum : (𝒲.map aux_decl_877).sum ≤ 35 * m ^ 3) :
    zmodPrimeListDef_4 T s m Q' K.J 𝒲 := by
  have hN : K.AuxNs6394 := hK.aux_sym_3841
  obtain ⟨h_step_45126, hlen, -⟩ := aux_sym_4781.AuxStruct286.aux_le_lem_787 (K := K) (aux_lem_17460 hT) hQ
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.2 fun h0 => by
    have := hT.aux_sym_1412
    norm_num [h0] at this
  have h_step_40041 : m ≤ K.Q :=
    hQ ▸ (Nat.le_self_pow three_ne_zero m).trans (Nat.le_mul_of_pos_left _ (by norm_num))
  intro M hM aux_sym_2101
  have h_step_14710 : |(M : ℝ)| ≤ Real.exp (K.Q * K.J) := (aux_sym_4781.exp_le_lem_63 aux_sym_2101).trans
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_40041) hN.aux_lt_lem_956.le))
  obtain ⟨a, haM, h_step_2240⟩ := hK.eq_zero_of_exp_nnreal_lem_3 h_step_45126 (T.rules.map (·.ω)) M
    (by rwa [List.length_map]) hM h_step_14710
  refine ⟨a.q, a.q.2, haM, (hN.aux_sym_6851 a.q a.mem).2, fun y e hy => ?_⟩
  obtain ⟨hle, hadm, -, -⟩ := aux_sym_4781.AuxStruct286.aux_eq_zero_lem_456 T a Q' y e hN hQ' hy
  obtain ⟨V⟩ := a.aux_nonempty_lem_16 hK h_step_45126
  obtain ⟨L, hL⟩ := V.eval_exists_lem T s m Q' y e hK (aux_lem_17460 hT) hQ hQ' hy fun r hr =>
    h_step_2240 r.ω (List.mem_map.2 ⟨r, hr, rfl⟩) fun l => (hy.wt r hr l).imp_right And.left
  refine ⟨auxDef_2335 L, ?_⟩
  let g : AuxNs3967.aux_sym_6738 T → G.AuxNs470 T.dep (T.ι → ℤ) :=
    G.AuxNs470.map fun v : AuxNs3967.aux_sym_3628 T => aux_sym_4781.AuxStruct286.aux_sym_4433 a.q a.fld_2222 y e v.1
  have h_step_6258 : ∀ x ∈ 𝒲.map (·.map g), x.AuxNs366 a.auxDef_10619 := by
    intro x hx
    obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.1 hx
    exact aux_sym_7815.AuxNs366.aux_decl_5 (q := fun i => a.auxDef_10619 (g i)) (fun i hi => (aux_sym_7815.aux_iff_lem_1905 _ _).2 hi)
      ((hw x₀ hx₀).mono fun i hi => ⟨hadm i.y.1, hi.1, hi.2.1⟩)
  have aux_sym_2965 : ((𝒲.map (·.map g)).map aux_decl_877).sum ≤ K.Q := by
    simp only [List.map_map, Function.comp_def, aux_eq_lem_15621, hQ]
    exact hsum.trans (Nat.mul_le_mul_right _ (by norm_num))
  obtain ⟨P, h_step_42658, h_step_8840, h_step_31127, E, hE, h_step_23599⟩ :=
    V.zmod_eval_le_of_exp_lem hN h_step_45126 (𝒲.map (·.map g)) M h_step_6258 aux_sym_2965 hM h_step_14710
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have : NeZero (P : ℕ) := ⟨P.2.ne_zero⟩
  have : NeZero ((P : ℕ) ^ T.n) := ⟨pow_ne_zero _ P.2.ne_zero⟩
  have hunit : IsUnit ((a.q : ℕ) : ZMod ((P : ℕ) ^ T.n)) :=
    (ZMod.isUnit_iff_coprime _ _).2 <| Nat.Coprime.pow_right _ <|
      (Nat.coprime_primes a.q.2 P.2).2 fun hq => h_step_8840 (Subtype.ext hq.symm)
  have hσ := hN.aux_le_lem_8645
  refine ⟨P, inferInstance, inferInstance, A.res P, K.level.fld_1627 P, K.auxDef_5095,
    aux_sym_4781.AuxStruct286.zmodDef_266 a.q a.fld_2222 0 E, ?_, ?_,
    aux_sym_4781.AuxStruct286.of_zmod_lem_145 a.fld_2222 0 E hunit hE, ?_, ?_, ?_⟩
  · intro hdvd
    rcases (Nat.prime_iff_prime_int.1 P.2).dvd_or_dvd hdvd with hd | hd
    · exact h_step_8840 <| Subtype.ext <|
        (Nat.prime_dvd_prime_iff_eq P.2 a.q.2).1 (Int.natCast_dvd_natCast.1 hd)
    · exact h_step_31127 hd
  · rw [hN.aux_eq_lem_14688]
    exact K.level.isExact P h_step_42658
  · have h2 : 100 * (K.Q : ℝ) ≤ K.auxDef_482 := by
      simpa using (hN.aux_le_lem_5181 (i := 1) (j := 60) (by norm_num)).trans hN.fld_682
    have h1 : (m : ℝ) ≤ K.Q := by exact_mod_cast h_step_40041
    linarith [hσ.1, hN.aux_lt_lem_1298]
  · calc K.auxDef_5095 ^ 3 ≤ K.auxDef_482 ^ 3 :=
          pow_le_pow_left₀ hN.aux_lt_lem_815.le (by linarith [hσ.2, hN.aux_lt_lem_508]) 3
      _ ≤ _ := (hN.aux_sym_6851 P h_step_42658).1
  · intro y' hy' x hx
    have aux_sym_5406 : ∀ {N k e : ℕ} {z z' : ℤ}, e ≤ k → (a.q : ℤ) ^ e * z' ≡ z [ZMOD (N : ℤ)] →
        ((a.q : ℕ) : ZMod N) ^ k * ((z' : ℤ) : ZMod N) =
          ((z * ((a.q : ℕ) : ℤ) ^ (k - e) : ℤ) : ZMod N) := by
      intro N k e z z' he h
      have h₂ := (ZMod.intCast_eq_intCast_iff _ _ N).2 h
      push_cast at h₂ ⊢
      rw [← Nat.sub_add_cancel he, pow_add, mul_assoc, h₂, Nat.add_sub_cancel, mul_comm]
    have hfr : ∀ v, G.aux_sym_53 T.dep (fun l => ((y' v l : ℤ) : ZMod ((P : ℕ) ^ T.n)))
        (aux_sym_4781.AuxStruct286.zmodDef_266 a.q a.fld_2222 0 E) =
          aux_sym_4781.AuxStruct286.zmodDef_266 a.q a.fld_2222 (aux_sym_4781.AuxStruct286.aux_sym_4433 a.q a.fld_2222 y e v) E :=
      fun v => aux_sym_4781.AuxStruct286.eq_of_zmod_lem_313 a.fld_2222 _ E hunit _ fun l =>
        aux_sym_5406 (hle v l) (by rw [Nat.cast_pow]; exact hy' v l)
    have h3 : (6 : ℝ) / (K.Q : ℝ) ^ 4 ≤ 1 / (1200 * (m : ℝ) ^ 6) := by
      have h_step_37700 : (K.Q : ℝ) = 100 * (m : ℝ) ^ 3 := by exact_mod_cast hQ
      have h_step_46769 : (1 : ℝ) ≤ (m : ℝ) ^ 6 := one_le_pow₀ (by exact_mod_cast hm1)
      rw [div_le_div_iff₀ (hN.aux_lt_lem_170 4) (by positivity), h_step_37700]
      nlinarith [mul_le_mul_of_nonneg_left h_step_46769 (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ 6)]
    have hb := (h_step_23599 _ (List.mem_map.2 ⟨x, hx, rfl⟩)).trans
      (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _))
    have h2 : (x.map g).eval (fun i => a.nnrealDef_164 i.y i.s i.t (i.β * K.auxDef_5095) P E) =
        (x.map (G.AuxNs470.map fun v : AuxNs3967.aux_sym_3628 T =>
            fun l => ((y' v.1 l : ℤ) : ZMod ((P : ℕ) ^ T.n)))).eval
          (G.aux_sym_7011 (K.level.fld_1627 P) (aux_sym_4781.AuxStruct286.zmodDef_266 a.q a.fld_2222 0 E) K.auxDef_5095) := by
      rw [aux_sym_7815.eval_eq_lem_5, aux_sym_7815.eval_eq_lem_5]
      congr 1
      funext i
      exact congrArg
          (fun F => (K.level.fld_1627 P F (G.wt T.dep i.s i.t)).step (i.β * K.auxDef_5095))
        (hfr i.y.1).symm
    rw [aux_eq_lem_15621] at hb
    have hL' : AuxStruct315.val (x.eval (auxDef_2335 L).val) =
        AuxStruct315.val ((x.map g).eval V.auxDef_2123) := hL x
    rwa [hL', ← h2]

theorem of_sum_lem_21 {S : aux_sym_4781.AuxNs2854 d T.n} {b C : ℕ} {J t : ℝ} (pre : aux_sym_4781.AuxStruct286.AuxNs940 S b C J t (100 * m ^ 3))
    (hT : AuxNs3967.AuxNs327 T s m) (tol : (100 * m ^ 3) ^ 12 ≤ Q') (hw : ∀ x ∈ 𝒲, x.AuxNs366 (AuxNs3967.aux_sym_6738.AuxNs149 T m))
    (hsum : (𝒲.map aux_decl_877).sum ≤ 35 * m ^ 3) : zmodPrimeListDef_4 T s m Q' J 𝒲 :=
  of_sum_lem_39 (aux_sym_4781.AuxStruct286.auxDef_13504 S b J t (100 * m ^ 3))
    ⟨pre.aux_sym_3841, pre.aux_sym_6509, pre.aux_sym_5227, pre.aux_sym_9234⟩
    hT rfl tol hw hsum

end aux_sym_5167.AuxNs6095
