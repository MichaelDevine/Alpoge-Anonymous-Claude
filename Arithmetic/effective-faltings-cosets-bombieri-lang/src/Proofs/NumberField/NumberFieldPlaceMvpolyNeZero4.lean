module
public import Proofs.NumberField.NumberFieldDerivationMvpolyEq6
public import Proofs.NumberField.NumberFieldPlaceMvpolyLe54
public import Proofs.NumberField.NumberFieldPlaceIdealLe5
public import Proofs.General.AuxLeLemmas21
import Proofs.MvPolynomial.MvpolyMatrixDet143
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyEq42

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs4389
open NumberField Height Module MvPolynomial

namespace aux_sym_7037
open aux_sym_5167.V.aux_sym_7037

variable {r : ℕ} {B : Finset (Fin (r + 1))}

private lemma ne_zero_of_number_field_mvpoly_lem_3 {G : ℕ → ℕ} {k : Type} [Field k] [NumberField k] {θ : k}
    {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {μ : MvPolynomial Unit ℤ}
    {qs : MvPolynomial (Option (Fin (r + 1))) ℤ} {e : ℕ} {F : Type} [Field F] [Algebra k F]
    {z : Fin (r + 1) → F} {o : Fin (r + 1)} {m₀ : ℕ} (aux_sym_5538 : AuxNs6080 G θ ρ μ qs e z o B m₀) :
    z o ≠ 0 := by
  intro h0
  have aux_sym_6672 : (aux_sym_4987.aux_sym_271 o : aux_sym_4987 r B) ∉ aux_sym_452 o := by
    simp [aux_sym_452, aux_sym_4987.aux_sym_271]
  have h := aux_sym_5538.etale.1 _ fun h => aux_sym_6672 (aux_sym_5538.fld_325 h)
  rw [aux_sym_5538.keep _ aux_sym_6672] at h
  simp [mvpolyOptionDef_12, aux_sym_4987.aux_sym_271, mvpolyAlgHomOptionDef, aux_sym_6358, h0] at h

private lemma ne_zero_of_number_field_lem_5 {k : Type} [Field k] [NumberField k] {Z : AuxNs455 k r}
    {w : aux_sym_4987 r B → Z.K} {F : Type} [Field F] {φ : aux_sym_5167.V.AuxStruct13 Z.K F}
    {I : Fin Z.n → aux_sym_4987 r B} (h : matrixDetDef_8 Z w φ I ≠ 0) (t : Fin Z.n) :
    φ.val (w (I t)) ≠ 0 := by
  intro h0
  apply h
  unfold matrixDetDef_8
  exact Matrix.det_eq_zero_of_column_eq_zero t fun j => by simp [h0]

private lemma aux_le_lem_3370 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (m d : ℕ) :
    d * G^[2] m + (G^[2] m + 1) * d * G^[2] m +
        G^[2] m * (d * (G^[2] m + 1) + (G^[2] m + 1) * d * G^[2] m) ≤ G (G^[12] m + d) := by
  set K := G^[2] m
  set b := G^[12] m + d
  have h_step_33515 : K ≤ G^[12] m := hG.aux_sym_3857 (by norm_num) le_rfl
  have hK : 1000 ≤ K := hG.aux_le_lem_4309 m
  have hd : d ≤ b + 2 := by omega
  have hK1 : K + 1 ≤ b + 2 := by omega
  have hK2 : K ≤ b + 2 := by omega
  have h5 : 5 ≤ b + 2 := by omega
  calc d * K + (K + 1) * d * K + K * (d * (K + 1) + (K + 1) * d * K)
        ≤ (b + 2) * (b + 2) + (b + 2) * (b + 2) * (b + 2) +
          (b + 2) * ((b + 2) * (b + 2) + (b + 2) * (b + 2) * (b + 2)) := by gcongr
    _ = (b + 2) ^ 2 + 2 * (b + 2) ^ 3 + (b + 2) ^ 4 := by ring
    _ ≤ (b + 2) ^ 4 + 2 * (b + 2) ^ 4 + (b + 2) ^ 4 :=
        Nat.add_le_add (Nat.add_le_add (Nat.pow_le_pow_right (by omega) (by norm_num))
          (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by omega) (by norm_num)))) le_rfl
    _ = 4 * (b + 2) ^ 4 := by ring
    _ ≤ (b + 2) * (b + 2) ^ 4 := Nat.mul_le_mul_right _ (by omega)
    _ = (b + 2) ^ 5 := by ring
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) h5
    _ ≤ G b := hG.2 b

open Classical in
theorem place_finrank_le_of_number_field_lem_2 {G : ℕ → ℕ} (hG : aux_sym_8606 G) {g : ℕ} {k : Type} [Field k]
    [NumberField k] {θ : k} {ι : Type} [Fintype ι] {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    (ω : AuxNs2798 ρ) (h_step_15124 : AuxNs4373 g θ ρ ω) {qs : MvPolynomial (Option (Fin (r + 1))) ℤ}
    (hq : aux_sym_388 g qs) {e : ℕ} (hs : (aux_sym_9076 θ qs).IsHomogeneous e) {F : Type} [Field F]
    [NumberField F] [Algebra k F] {z : Fin (r + 1) → F} (aux_sym_2965 : aeval z (aux_sym_9076 θ qs) ≠ 0)
    {o : Fin (r + 1)} (hB : ∀ b, b ∈ B ↔ z b ≠ 0)
    {μ : MvPolynomial Unit ℤ} {m₀ : ℕ} (hm₀ : G g ≤ m₀) (aux_sym_5538 : AuxNs6080 G θ ρ μ qs e z o B m₀)
    (h_step_21768 : numberFieldSumDef_15 G (auxDef_4561 G)) (φ : aux_sym_5167.V.AuxStruct13 aux_sym_5538.Z.K F)
    (hφ : ∀ i, aux_sym_5538.w i ∈ φ.A ∧ φ.val (aux_sym_5538.w i) = mvpolyAlgHomOptionDef θ qs e z o i)
    (hD : ∀ j i, aux_sym_5538.Z.D j (aux_sym_5538.w i) ∈ φ.A) (bv : AbsoluteValue F ℝ → Fin (r + 1))
    (hpos : ∀ v : AbsoluteValue F ℝ,
      0 < numberFieldMvpolyISupDef aux_sym_5538.Z ω (aeval aux_sym_5538.Z.ξ (aux_sym_9076 θ qs)) e φ v (bv v))
    (h_step_38223 : AbsoluteValue F ℝ → Fin aux_sym_5538.Z.n → aux_sym_4987 r B)
    (hI : ∀ v, matrixDetDef_8 aux_sym_5538.Z aux_sym_5538.w φ (h_step_38223 v) ≠ 0 ∧
      numberFieldMvpolyISupDef aux_sym_5538.Z ω (aeval aux_sym_5538.Z.ξ (aux_sym_9076 θ qs)) e φ v (bv v) ≤
        (if IsNonarchimedean v then 1 else (G^[2] aux_sym_5538.m : ℝ)) *
          max 1 (v (algebraMap k F θ)) ^ (G^[2] aux_sym_5538.m) * v (matrixDetDef_8 aux_sym_5538.Z aux_sym_5538.w φ (h_step_38223 v)) ∧
      (∀ t, (∃ (l : Fin (r + 1)) (b' : B), b'.1 = bv v ∧
          (h_step_38223 v t = aux_sym_4987.aux_decl_310 l b' ∨ h_step_38223 v t = aux_sym_4987.shift l b')) ∨
        ∃ b' : B, b'.1 = bv v ∧ h_step_38223 v t = aux_sym_4987.aux_decl_265 b') ∧
      (IsNonarchimedean v → v (algebraMap k F θ) ≤ 1 → ∀ t, v (φ.val (aux_sym_5538.w (h_step_38223 v t))) = 1 ∨
        ∃ b' : B, h_step_38223 v t = aux_sym_4987.aux_decl_265 b' ∧ v (φ.val (aux_sym_5538.w (h_step_38223 v t))) ≤ 1)) :
    ∑ v : InfinitePlace F,
        v.mult * Real.log (numberFieldMvpolyISupDef aux_sym_5538.Z ω (aeval aux_sym_5538.Z.ξ (aux_sym_9076 θ qs)) e φ v.1 (bv v.1)) +
        ∑ᶠ w : FinitePlace F,
          Real.log (numberFieldMvpolyISupDef aux_sym_5538.Z ω (aeval aux_sym_5538.Z.ξ (aux_sym_9076 θ qs)) e φ w.1 (bv w.1)) ≤
      sumDef_48 z (aeval z (aux_sym_9076 θ qs)) e +
        ((Fintype.card (aux_sym_4987 r B) * (e + 2) : ℕ) : ℝ) / (auxDef_4349 G aux_sym_5538.m + 1) * logHeight z +
        auxDef_1834 G aux_sym_5538.m (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  classical
  set d := finrank ℚ F
  set K := G^[2] aux_sym_5538.m
  set t := algebraMap k F θ
  set g' := auxDef_4349 G aux_sym_5538.m
  have ho : z o ≠ 0 := ne_zero_of_number_field_mvpoly_lem_3 aux_sym_5538
  obtain ⟨μ', h_step_14121, h_step_15455, h_step_47131⟩ := h_step_15124.aeval_ne_zero_lem_14
  have hH : logHeight₁ t ≤ d * g := finrank_alg_hom_le_of_number_field_lem_2 h_step_14121 h_step_15455 h_step_47131 F
  have hgm : g ≤ aux_sym_5538.m := ((hG.aux_sym_117 g).le.trans hm₀).trans aux_sym_5538.aux_sym_4744
  have h_step_50450 : aux_sym_5538.m ≤ K := hG.aux_sym_582 2 aux_sym_5538.m
  have hK1 : (1 : ℝ) ≤ K := by have := hG.aux_le_lem_4309 aux_sym_5538.m; exact_mod_cast (by omega : 1 ≤ K)
  have h_step_45622 : aux_sym_5538.m ≤ g' := hG.aux_sym_582 10 aux_sym_5538.m
  obtain ⟨σ, ν, _, _, _, _, ρ', x', v', eqv, τ, hcard, hbdd, htan, hx', h_step_16883, h_step_4656⟩ :=
    mvpoly_card_le_of_number_field_lem hG ω h_step_15124 hm₀ aux_sym_5538
  rcases h_step_21768 g' σ ν ρ' (hcard.trans h_step_45622) (fun i => aux_sym_388.mono h_step_45622 (hbdd i)) F x' v' htan
    with hex | hfr
  · refine absurd (aux_sym_6190.mono ?_ hex) h_step_16883
    change G (G^[10] aux_sym_5538.m) ≤ G^[16] aux_sym_5538.m
    rw [← Function.iterate_succ_apply' G 10 aux_sym_5538.m]
    exact hG.aux_sym_3857 (by norm_num) le_rfl
  set J : AbsoluteValue F ℝ → F := fun v => matrixDetDef_8 aux_sym_5538.Z aux_sym_5538.w φ (h_step_38223 v)
  set Q : AbsoluteValue F ℝ → ℝ :=
    fun v => numberFieldMvpolyISupDef aux_sym_5538.Z ω (aeval aux_sym_5538.Z.ξ (aux_sym_9076 θ qs)) e φ v (bv v)
  have aux_sym_5952 : ∀ v, matrixDetDef_2 x' v' (fun s => eqv (h_step_38223 v (τ.symm s))) = J v :=
    fun v => (h_step_4656 φ hφ hD (h_step_38223 v)).symm
  have hf := hfr (fun v s => eqv (h_step_38223 v.1 (τ.symm s))) (fun w s => eqv (h_step_38223 w.1 (τ.symm s)))
    (fun v => by rw [aux_sym_5952]; exact (hI v.1).1) (fun w => by rw [aux_sym_5952]; exact (hI w.1).1)
  unfold aux_sym_5167.V.aux_sym_5267 auxDef_4561 at hf
  simp only [aux_sym_5952] at hf
  set h_step_51436 : FinitePlace F → Prop := fun w => ∃ i : σ, w (x' (eqv (h_step_38223 w.1 (τ.symm i)))) ≠ 1
  set h_step_35804 : FinitePlace F → ℝ :=
    fun w => if h_step_51436 w then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0
  have h_step_40909 : ∀ v : InfinitePlace F,
      Real.log (Q v.1) ≤ Real.log (v.1 (J v.1)) + (Real.log K + K * Real.posLog (v.1 t)) := by
    intro v
    have h_step_35628 : 0 < v.1 (J v.1) := v.1.pos (hI v.1).1
    have hK' : (if IsNonarchimedean v.1 then 1 else (K : ℝ)) ≤ K := by
      split_ifs
      · exact hK1
      · exact le_rfl
    have h2 : Q v.1 ≤ K * max 1 (v.1 t) ^ K * v.1 (J v.1) :=
      (hI v.1).2.1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK'
        (by positivity)) (v.1.nonneg _))
    have hl := Real.log_le_log (hpos v.1) h2
    rw [Real.log_mul (by positivity) h_step_35628.ne', Real.log_mul (by positivity) (by positivity),
      Real.log_pow, ← Real.posLog_eq_log_max_one (v.1.nonneg t)] at hl
    linarith
  have h_step_19910 : ∀ w : FinitePlace F,
      Real.log (Q w.1) ≤ Real.log (w.1 (J w.1)) + K * Real.posLog (w.1 t) := by
    intro w
    have h_step_35628 : 0 < w.1 (J w.1) := w.1.pos (hI w.1).1
    have h2 : Q w.1 ≤ max 1 (w.1 t) ^ K * w.1 (J w.1) := by
      have := (hI w.1).2.1
      have hna : IsNonarchimedean w.1 := FinitePlace.add_le w
      rwa [ite_eq_left hna, one_mul] at this
    have hl := Real.log_le_log (hpos w.1) h2
    rw [Real.log_mul (by positivity) h_step_35628.ne', Real.log_pow,
      ← Real.posLog_eq_log_max_one (w.1.nonneg t)] at hl
    linarith
  have h_step_48927 : (Function.support fun w : FinitePlace F => Real.log (Q w.1)).Finite := by
    refine of_place_lem_3 (fun w : FinitePlace F => bv w.1) (fun b w => Real.log
      (⨆ f : aux_sym_5538.Z.finsetDef_178 (numberFieldMvpolyDef_13 aux_sym_5538.Z ω) (aeval aux_sym_5538.Z.ξ (aux_sym_9076 θ qs)) e b,
        w (φ.val f))) fun w₀ => ?_
    refine log_i_sup_lem_2 _ _ ?_
    by_contra aux_sym_3246
    simp only [not_exists, not_and, not_not] at aux_sym_3246
    have h0 : Q w₀.1 ≤ 0 := Real.iSup_le (fun f => by simp [aux_sym_3246 f f.2]) le_rfl
    exact absurd (hpos w₀.1) (not_lt.mpr h0)
  have h_step_36185 : (Function.support fun w : FinitePlace F => Real.log (w (J w.1))).Finite :=
    of_place_lem_3 (fun w : FinitePlace F => h_step_38223 w.1)
      (fun I w => Real.log (w (matrixDetDef_8 aux_sym_5538.Z aux_sym_5538.w φ I)))
      fun w₀ => AuxNs379.place_log_lem_10 _
  have h_step_53493 : (Function.support h_step_35804).Finite := by
    refine of_place_lem_3 (fun w : FinitePlace F => h_step_38223 w.1) (fun I w => if ∃ i : σ,
      w (x' (eqv (I (τ.symm i)))) ≠ 1 then Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) else 0)
      fun w₀ => ?_
    have aux_sym_8036 : ∀ i : σ, x' (eqv (h_step_38223 w₀.1 (τ.symm i))) ≠ 0 := fun i => by
      rw [hx', ← (hφ _).2]
      exact ne_zero_of_number_field_lem_5 (hI w₀.1).1 _
    refine (Set.finite_iUnion fun i => FinitePlace.hasFiniteMulSupport (aux_sym_8036 i)).subset
      fun w hw => ?_
    by_contra hout
    simp only [Set.mem_iUnion, Function.mem_mulSupport, not_exists, not_not] at hout
    exact hw (by simp [hout])
  have h_step_2530 := AuxNs379.place_lem_3 (F := F) t
  have h_step_32922 :
      (Function.support fun w : FinitePlace F => Real.log (w (J w.1)) - h_step_35804 w).Finite :=
    (h_step_36185.union h_step_53493).subset (Function.support_sub _ _)
  have h_step_52635 : (Function.support fun w : FinitePlace F => (K : ℝ) * Real.posLog (w t)).Finite :=
    h_step_2530.subset fun w hw => right_ne_zero_of_mul hw
  have h_step_27898 : ∑ᶠ w : FinitePlace F, Real.log (Q w.1) ≤
      ∑ᶠ w : FinitePlace F, (Real.log (w (J w.1)) - h_step_35804 w) +
        ∑ᶠ w : FinitePlace F, h_step_35804 w + K * ∑ᶠ w : FinitePlace F, Real.posLog (w t) := by
    have h_step_34378 := (h_step_32922.union h_step_53493).subset (Function.support_add _ _)
    rw [mul_finsum, ← finsum_add_distrib h_step_32922 h_step_53493, ← finsum_add_distrib h_step_34378 h_step_52635]
    refine finsum_le_finsum h_step_48927 ((h_step_34378.union h_step_52635).subset (Function.support_add _ _))
      fun w => ?_
    have := h_step_19910 w
    change Real.log (Q w.1) ≤
      Real.log (w.1 (J w.1)) - h_step_35804 w + h_step_35804 w + K * Real.posLog (w.1 t)
    linarith
  have hT : ∀ w : FinitePlace F, h_step_51436 w → w t ≤ 1 →
      ∃ b, w (aeval z (aux_sym_9076 θ qs)) < w (z b) ^ e := by
    rintro w ⟨i, hi⟩ hwt
    have aux_sym_1515 : x' (eqv (h_step_38223 w.1 (τ.symm i))) = φ.val (aux_sym_5538.w (h_step_38223 w.1 (τ.symm i))) := by
      rw [hx', (hφ _).2]
    rw [aux_sym_1515] at hi
    rcases (hI w.1).2.2.2 (FinitePlace.add_le w) hwt (τ.symm i) with h1 | ⟨b', hb', hle⟩
    · exact absurd h1 hi
    · have hlt : w.1 (φ.val (aux_sym_5538.w (h_step_38223 w.1 (τ.symm i)))) < 1 := lt_of_le_of_ne hle hi
      have hzb : z b'.1 ≠ 0 := (hB b'.1).mp b'.2
      rw [(hφ _).2, hb', aeval_eq_of_mvpoly_option_lem_7 θ hs ho b' hzb] at hlt
      refine ⟨b'.1, ?_⟩
      have h_step_12089 : 0 < w (z b'.1) ^ e := pow_pos (FinitePlace.pos_iff.mpr hzb) e
      change w (aeval z (aux_sym_9076 θ qs) / z b'.1 ^ e) < 1 at hlt
      rwa [map_div₀, map_pow, div_lt_one h_step_12089] at hlt
  have h_step_13830 : ∑ᶠ w : FinitePlace F, h_step_35804 w ≤ sumDef_48 z (aeval z (aux_sym_9076 θ qs)) e +
      ∑ᶠ w : FinitePlace F, Real.posLog (w t) := by
    convert place_ideal_le_lem_2 z aux_sym_2965 e t h_step_51436 hT
  have h_step_42457 : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (Q v.1) ≤
      ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (J v.1)) +
        (d * Real.log K + K * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v t)) := by
    have aux_sym_4595 : ∑ v : InfinitePlace F, (v.mult : ℝ) = d := by
      exact_mod_cast InfinitePlace.sum_mult_eq
    calc ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (Q v.1)
        ≤ ∑ v : InfinitePlace F, ((v.mult : ℝ) * Real.log (v (J v.1)) +
            ((v.mult : ℝ) * Real.log K + K * ((v.mult : ℝ) * Real.posLog (v t)))) :=
          Finset.sum_le_sum fun v _ => by
            have := mul_le_mul_of_nonneg_left (h_step_40909 v) (Nat.cast_nonneg (α := ℝ) v.mult)
            change _ ≤ (v.mult : ℝ) *
              (Real.log (v.1 (J v.1)) + (Real.log K + K * Real.posLog (v.1 t))) at this
            change (v.mult : ℝ) * Real.log (Q v.1) ≤ (v.mult : ℝ) * Real.log (v.1 (J v.1)) +
              ((v.mult : ℝ) * Real.log K + K * ((v.mult : ℝ) * Real.posLog (v.1 t)))
            linarith
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, aux_sym_4595,
            ← Finset.mul_sum]
  have hhx : ∑ l, logHeight₁ (x' l) ≤ (Fintype.card (aux_sym_4987 r B) : ℝ) *
      ((e + 1) * logHeight z + d * (g + 1) + (g + 1) * logHeight₁ t) := by
    rw [← Fintype.sum_equiv eqv (fun i => logHeight₁ (x' (eqv i))) _ (fun i => rfl)]
    calc ∑ i, logHeight₁ (x' (eqv i)) ≤ ∑ _i : aux_sym_4987 r B,
          ((e + 1) * logHeight z + d * (g + 1) + (g + 1) * logHeight₁ t) :=
          Finset.sum_le_sum fun i _ => by rw [hx']; exact finrank_alg_hom_le_of_number_field_lem_7 hq hs ho hB i
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hf' : ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (v (J v.1)) +
      ∑ᶠ w : FinitePlace F, (Real.log (w (J w.1)) - h_step_35804 w) ≤
        1 / (g' + 1) * ∑ l, logHeight₁ (x' l) +
          (G (g' + d) : ℝ) * (1 + Real.log |(discr F : ℝ)|) := by
    convert hf using 4
    simp only [h_step_35804, h_step_51436]
    split_ifs <;> rfl
  have h_step_42719 : logHeight₁ t = ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v t) +
      ∑ᶠ w : FinitePlace F, Real.posLog (w t) := NumberField.logHeight₁_eq t
  have h_step_7312 : 0 ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v t) :=
    Finset.sum_nonneg fun v _ => mul_nonneg (Nat.cast_nonneg _) Real.posLog_nonneg
  have h_step_28750 : 0 ≤ ∑ᶠ w : FinitePlace F, Real.posLog (w t) :=
    finsum_nonneg fun w => Real.posLog_nonneg
  have hL := log_le_lem_384 F
  have h_step_51460 : Real.log K ≤ K := by
    have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < K); linarith
  have hN : (Fintype.card (aux_sym_4987 r B) : ℝ) ≤ K := by
    have : Fintype.card (aux_sym_4987 r B) = Fintype.card (σ ⊕ ν) := Fintype.card_congr eqv
    exact_mod_cast (this ▸ hcard).trans h_step_50450
  have h_step_18697 : (g : ℝ) ≤ K := by exact_mod_cast hgm.trans h_step_50450
  have aux_sym_6653 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have aux_sym_8602 := logHeight_nonneg z
  have h_step_8519 := zero_le_logHeight₁ t
  have h_step_40784 : (G (g' + d) : ℝ) ≤ G (G^[12] aux_sym_5538.m + d) := by
    exact_mod_cast hG.1 (Nat.add_le_add_right (hG.aux_sym_3857 (by norm_num) le_rfl) d)
  have hconst : (d * K + (K + 1) * d * K + K * (d * (K + 1) + (K + 1) * d * K) : ℝ) ≤
      G (G^[12] aux_sym_5538.m + d) := by exact_mod_cast aux_le_lem_3370 hG aux_sym_5538.m d
  have h_step_4260 : (0 : ℝ) ≤ G (G^[12] aux_sym_5538.m + d) := Nat.cast_nonneg _
  have hc0 : (0 : ℝ) ≤ 1 / (g' + 1) := by positivity
  have hc1 : 1 / ((g' : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg g' : (0 : ℝ) ≤ g')]
  have hX : (0 : ℝ) ≤ d * (g + 1) + (g + 1) * logHeight₁ t := by positivity
  have hsplit : 1 / ((g' : ℝ) + 1) * ((Fintype.card (aux_sym_4987 r B) : ℝ) *
      ((e + 1) * logHeight z + d * (g + 1) + (g + 1) * logHeight₁ t)) =
      (Fintype.card (aux_sym_4987 r B) * (e + 1)) / (g' + 1) * logHeight z +
        1 / ((g' : ℝ) + 1) *
          ((Fintype.card (aux_sym_4987 r B) : ℝ) * (d * (g + 1) + (g + 1) * logHeight₁ t)) := by
    ring
  have h_step_36023 : (Fintype.card (aux_sym_4987 r B) * (e + 1) : ℝ) / (g' + 1) * logHeight z ≤
      ((Fintype.card (aux_sym_4987 r B) * (e + 2) : ℕ) : ℝ) / (g' + 1) * logHeight z := by
    push_cast
    gcongr
    linarith
  have h_step_12352 : 1 / ((g' : ℝ) + 1) *
      ((Fintype.card (aux_sym_4987 r B) : ℝ) * (d * (g + 1) + (g + 1) * logHeight₁ t)) ≤
      K * (d * (K + 1) + (K + 1) * d * K) := by
    calc _ ≤ 1 * ((Fintype.card (aux_sym_4987 r B) : ℝ) * (d * (g + 1) + (g + 1) * logHeight₁ t)) :=
          mul_le_mul_of_nonneg_right hc1 (by positivity)
      _ ≤ K * (d * (K + 1) + (K + 1) * (d * K)) := by
          rw [one_mul]
          gcongr
          nlinarith
      _ = _ := by ring
  have h_step_49901 : (0 : ℝ) ≤ Fintype.card (aux_sym_4987 r B) := Nat.cast_nonneg _
  have hmul := mul_le_mul_of_nonneg_left hhx hc0
  have h_step_31753 : (K : ℝ) * logHeight₁ t ≤ (K : ℝ) * (d * K) :=
    mul_le_mul_of_nonneg_left (hH.trans (by gcongr)) (by linarith)
  have h_step_2288 : (d : ℝ) * Real.log K ≤ d * K := mul_le_mul_of_nonneg_left h_step_51460 aux_sym_6653
  have hHK : logHeight₁ t ≤ d * K := hH.trans (by gcongr)
  have h_step_52494 : (G (g' + d) : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤
      G (G^[12] aux_sym_5538.m + d) * (1 + Real.log |(discr F : ℝ)|) := by gcongr
  have h_step_4878 : (G (G^[12] aux_sym_5538.m + d) : ℝ) ≤ G (G^[12] aux_sym_5538.m + d) * (1 + Real.log |(discr F : ℝ)|) :=
    le_mul_of_one_le_right h_step_4260 (by linarith)
  have h_step_45528 : (auxDef_1834 G aux_sym_5538.m d : ℝ) * (1 + Real.log |(discr F : ℝ)|) =
      G (G^[12] aux_sym_5538.m + d) * (1 + Real.log |(discr F : ℝ)|) +
        G (G^[12] aux_sym_5538.m + d) * (1 + Real.log |(discr F : ℝ)|) := by
    unfold auxDef_1834; push_cast; ring
  have h_step_13652 : (K : ℝ) * (d * K) + d * K = (K + 1) * d * K := by ring
  have hKP : (K : ℝ) * ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.posLog (v t) +
      K * ∑ᶠ w : FinitePlace F, Real.posLog (w t) = K * logHeight₁ t := by rw [h_step_42719]; ring
  change ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (Q v.1) +
    ∑ᶠ w : FinitePlace F, Real.log (Q w.1) ≤ _
  linarith [h_step_42457, h_step_27898, h_step_13830, hf', h_step_42719, hsplit, hmul, h_step_36023, h_step_12352, h_step_52494, h_step_4878, h_step_2288, h_step_31753, hHK,
    hconst, h_step_45528, h_step_13652, hKP]

end aux_sym_7037

end AuxNs3019.AuxNs4389
