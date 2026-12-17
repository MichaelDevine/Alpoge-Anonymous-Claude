module

public import Proofs.Measure.MeasureZmodFilterDefs3
public import Proofs.Topology.ZmodFilterFinset
import Proofs.Measure.MeasureMatrixDetEqZero3
import Proofs.Measure.MeasureDistLogLe17
import Proofs.Measure.MeasureMatrixDet24
import Proofs.Measure.MeasureIntegrableIntegralLe35
import Proofs.Measure.MeasureIntegralPolyEq3
import Proofs.Measure.MeasureFilterDistEqZero4
import Proofs.Measure.MeasurableMeasureIntegrableEq50
import Proofs.Measure.MeasureFilterContinuousEq3
import Proofs.Measure.MeasureZmodPrimeNonempty5
import Proofs.Measure.MeasureFilterDist32

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter.MeasureAlgHomNs

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.Filter

namespace MeasureAlgHomNs2

theorem aux_le_lem_2415 (sc : AuxStruct286) {t : ℝ} (ht : sc.T ≤ t) : 6 / t ≤ aux_sym_7357.aux_decl_302 sc 2 := by
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  set s : ℝ := sc.T ^ ((1 : ℝ) / 9) with h_step_2211
  have hs0 : 0 < s := Real.rpow_pos_of_pos aux_sym_4786 _
  have h_step_55022 : s ^ (9 : ℕ) = sc.T := by
    rw [h_step_2211, ← Real.rpow_natCast, ← Real.rpow_mul aux_sym_4786.le]
    norm_num
  have h_step_1806 : aux_sym_7357.aux_decl_302 sc 2 = s⁻¹ := by
    rw [aux_sym_7357.aux_decl_302, Real.rpow_neg aux_sym_4786.le, h_step_2211]
    norm_num
  have h_step_25247 : (3 / 2 : ℝ) ≤ s := by
    by_contra h
    push_neg at h
    have h_step_256 : s ^ (9 : ℕ) < (3 / 2 : ℝ) ^ (9 : ℕ) := pow_lt_pow_left₀ h hs0.le (by norm_num)
    rw [h_step_55022] at h_step_256
    norm_num at h_step_256
    linarith
  have h_step_41461 : (6 : ℝ) ≤ s ^ (8 : ℕ) := by
    have h_step_21241 : (3 / 2 : ℝ) ^ (8 : ℕ) ≤ s ^ (8 : ℕ) := pow_le_pow_left₀ (by norm_num) h_step_25247 8
    norm_num at h_step_21241
    linarith
  have aux_sym_9449 : 0 < t := by linarith
  rw [h_step_1806, div_le_iff₀ aux_sym_9449]
  have h1 : s ^ (8 : ℕ) = s⁻¹ * s ^ (9 : ℕ) := by
    field_simp
  have h2 : s⁻¹ * s ^ (9 : ℕ) ≤ s⁻¹ * t := mul_le_mul_of_nonneg_left (by rw [h_step_55022]; exact ht) (inv_nonneg.2 hs0.le)
  linarith

theorem nnreal_eq_lem_15 {A : aux_sym_279} {u : A.M.F} {t : ℝ≥0} (ht : 0 < t) {R : ℕ}
    (hu : aux_sym_740 u (R / t)) : (t • u).aux_decl_133 (R : ℝ≥0) = t • u := by
  have aux_sym_9449 : (0 : ℝ) < t := by exact_mod_cast ht
  obtain ⟨h1, h2⟩ := hu
  apply aux_sym_6440.ext
  funext a
  rw [aux_sym_6440.aux_sym_7525, aux_sym_6440.aux_sym_10291 (ne_of_gt ht)]
  split_ifs with c1 c2
  · symm
    apply top_unique
    rw [← h1]
    apply u.anti
    push_cast at c1
    rw [div_le_iff₀ aux_sym_9449, neg_mul, div_mul_cancel₀ _ aux_sym_9449.ne']
    linarith
  · rfl
  · symm
    apply h2
    push_cast at c2
    exact div_lt_div_of_pos_right (by linarith) aux_sym_9449

theorem aux_eq_lem_6806 {P : Nat.Primes} (h7 : 7 ≤ (P : ℕ)) {a b : ℤ} (ha0 : 0 ≤ a) (aux_sym_2090 : a ≤ 2)
    (aux_sym_989 : 0 ≤ b) (hb2 : b ≤ 2) (h : ((a : ℤ) : aux_sym_7243 P) = ((b : ℤ) : aux_sym_7243 P)) : a = b := by
  have e : ∀ c : ℤ, ((c : ℤ) : aux_sym_7243 P) = algebraMap (ZMod (P : ℕ)) (aux_sym_7243 P) (c : ZMod (P : ℕ)) :=
    fun c => (map_intCast _ c).symm
  rw [e a, e b] at h
  have h' := (algebraMap (ZMod (P : ℕ)) (aux_sym_7243 P)).injective h
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub a b (P : ℕ)).1 h'
  have hz : b - a = 0 := by
    refine Int.eq_zero_of_abs_lt_dvd hd ?_
    have : |b - a| ≤ 2 := abs_le.2 ⟨by linarith, by linarith⟩
    have h_step_21577 : (7 : ℤ) ≤ (P : ℕ) := by exact_mod_cast h7
    linarith
  linarith

end MeasureAlgHomNs2

open MeasureAlgHomNs2

open Classical in
theorem zmod_dist_eq_zero_lem_2 : ∃ c : ℕ, ∀ (w : aux_sym_9833.AuxNs1686) (sc : AuxStruct286) (g : aux_sym_6503), aux_sym_6649 c sc g →
    ∀ (t : ℝ≥0) (R : ℕ), sc.T ≤ t → (t : ℝ) ≤ g.β * sc.T → (t : ℝ) * sc.G ^ 2 ≤ R → (R : ℝ) ≤ sc.G ^ 4 →
    ∀ {Γ : Type} [Fintype Γ] (z : Fin 3 → AuxStruct302 w Γ) {o : ℝ}, 0 ≤ o → o ≤ 1 → (∀ i, AuxNs207.AuxNs5581 (z i) (R / t) o) →
    ∀ {D : ℝ}, (∀ i, AuxNs207.AuxNs243 (z i) (R / t) D o) → D ≤ sc.G ^ 20 →
    ∀ X : aux_sym_1797 → Γ, AuxNs2909 X → sc.ω.AuxNs6603 (1 / 16) fun P => 7 ≤ (P : ℕ) →
      ∀ (y : Fin 3 → (w.core P).W'.M.F) (z' : (OnePoint (ZMod (P : ℕ))) → (w.core P).W'.M.F),
        (∀ i, (y i).aux_sym_181 = 0) →
        z' ((0 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))) = t • y 0 → z' ((1 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))) = t • y 1 →
        z' ((2 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))) = t • y 2 →
        dist (w.A.auxDef_6224 P ((AuxNs207.aux_sym_5632 aux_sym_11033 (1, 0) t R z).Y X))
          ((w.core P).aux_decl_62 ((3 * t)⁻¹ • aux_sym_312 (P : ℕ) {((0 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))), ((1 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))),
            ((2 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ))))} z' OnePoint.infty)) ≤
          ∑ i, dist (w.A.auxDef_6224 P ((z i).Y X)) ((w.core P).aux_decl_62 (y i)) + 2 * o + aux_sym_7357.aux_decl_302 sc 2 := by
  classical
  refine ⟨460, ?_⟩
  intro w sc g hE t R h_step_23726 h_step_53964 h_step_41314 h_step_50127 Γ _ z o h_step_6475 h_step_6791 h_step_27280 D h_step_11302 h_step_30293 X hX
  have hm : aux_sym_127 (w.A.M.Sub Unit) = 1 := aux_eq_lem_4943 w.A
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have h_step_41943 : sc.T ≤ sc.G := sc.aux_sym_10381
  have aux_sym_4939 : (1 : ℝ) ≤ sc.G := by linarith
  have h_step_41509 : (0 : ℝ) < sc.G := by linarith
  have aux_sym_9449 : (0 : ℝ) < t := by linarith
  have h_step_12154 : (0 : ℝ≥0) < t := by exact_mod_cast aux_sym_9449
  have h_step_28413 : (t : ℝ) ≤ sc.G ^ 2 := by
    have h1 : (t : ℝ) * sc.G ^ 2 ≤ sc.G ^ 2 * sc.G ^ 2 := by
      have := h_step_41314.trans h_step_50127
      nlinarith
    exact le_of_mul_le_mul_right h1 (by positivity)
  have hz : ∀ i, w.aux_sym_49 ((z i).Y X) (R / t) D o := fun i => h_step_11302 i X hX
  choose u hu hud using hz
  have hr : ∀ i, ∃ y' : w.A.M.F, w.A.AuxNs1526 y' ∧ AuxNs3783 y' 1 (t * (R / t) + 2 * 1) ∧ w.d.D y' ≤ t * D ∧
      dist y' (t • u i) ≤ 2 * 1 := by
    intro i
    obtain ⟨y', h1, h2, h3, h4, -, -, -⟩ :=
      AuxNs3641.dist_le_lem_353 w.aux_sym_8186 ((hu i).smul w.aux_sym_8186 t) one_pos
    exact ⟨y', h1, h2, h3, h4⟩
  choose aux_sym_9820 hfin h_step_6298 hD hdu using hr
  have h_step_37565 : (t : ℝ) * (R / t) = R := by field_simp
  have aux_sym_9320 : ∀ i, aux_sym_10033.AuxNs2652 (aux_sym_9820 i) (R + 2) := by
    intro i
    obtain ⟨m1, aux_sym_1112, aux_sym_9946⟩ := h_step_6298 i
    rw [h_step_37565] at aux_sym_1112 aux_sym_9946
    refine ⟨fun a => by simpa using m1 a, ?_, ?_⟩
    · convert aux_sym_1112 using 2
      push_cast
      ring
    · apply aux_sym_9946
      push_cast
      linarith
  have h_step_24935 : ∀ i, dist (aux_sym_9820 i) (t • (z i).Y X) ≤ t * o + 2 := by
    intro i
    calc dist (aux_sym_9820 i) (t • (z i).Y X) ≤ dist (aux_sym_9820 i) (t • u i) + dist (t • u i) (t • (z i).Y X) :=
          dist_triangle _ _ _
      _ ≤ 2 * 1 + t * o := by
          rw [aux_sym_4249.aux_sym_10020.dist_eq_of_nnreal_lem]
          exact add_le_add (hdu i) (mul_le_mul_of_nonneg_left (hud i) t.2)
      _ = t * o + 2 := by ring
  have h_step_17 : ∀ i, dist (aux_sym_10033.aux_decl_664 R (t • (z i).Y X)) (aux_sym_9820 i) ≤ t * o + 3 := by
    intro i
    set x := t • (z i).Y X with hx
    have e1 : dist (x.aux_decl_133 (R : ℝ≥0)) (aux_sym_10033.aux_decl_664 R x) ≤ 1 := by
      have h1 := aux_sym_6440.dist_le_lem_299 (δ := 1) (θ := 0) one_pos (x.aux_decl_133 (R : ℝ≥0))
      rw [hm, Real.sqrt_one, mul_one] at h1
      exact h1
    have aux_sym_446 : (t • u i).aux_decl_133 (R : ℝ≥0) = t • u i := nnreal_eq_lem_15 h_step_12154 (hu i).range
    have e2 : dist (x.aux_decl_133 (R : ℝ≥0)) (t • u i) ≤ t * o := by
      calc dist (x.aux_decl_133 (R : ℝ≥0)) (t • u i) = dist (x.aux_decl_133 (R : ℝ≥0)) ((t • u i).aux_decl_133 (R : ℝ≥0)) := by
            rw [aux_sym_446]
        _ ≤ dist x (t • u i) := by simpa using (aux_sym_6440.of_nnreal_lem_366 (R : ℝ≥0)).dist_le_mul x (t • u i)
        _ = t * dist ((z i).Y X) (u i) := by rw [hx, aux_sym_4249.aux_sym_10020.dist_eq_of_nnreal_lem]
        _ ≤ t * o := by rw [dist_comm]; exact mul_le_mul_of_nonneg_left (hud i) t.2
    have h_step_44587 : dist (aux_sym_10033.aux_decl_664 R x) (x.aux_decl_133 (R : ℝ≥0)) ≤ 1 := by rw [dist_comm]; exact e1
    have aux_sym_7858 : dist (t • u i) (aux_sym_9820 i) ≤ 2 * 1 := by rw [dist_comm]; exact hdu i
    have aux_sym_755 := dist_triangle4 (aux_sym_10033.aux_decl_664 R x) (x.aux_decl_133 (R : ℝ≥0)) (t • u i) (aux_sym_9820 i)
    linarith
  have hcop : IsCoprime (((1 : ℤ), (0 : ℤ)) : ℤ × ℤ).1 (((1 : ℤ), (0 : ℤ)) : ℤ × ℤ).2 := isCoprime_one_left
  have h_step_18213 : ∀ v, AuxNs207.aux_sym_439 ((![0, 1, 2] : Fin 3 → ℤ) v) 0 0 * (((1 : ℤ), (0 : ℤ)) : ℤ × ℤ).1 +
      AuxNs207.aux_sym_439 ((![0, 1, 2] : Fin 3 → ℤ) v) 0 1 * (((1 : ℤ), (0 : ℤ)) : ℤ × ℤ).2 ≠ 0 := by
    intro v
    simp [AuxNs207.aux_sym_439]
  set E := matrixDetDef_15 (fun v => AuxNs207.aux_sym_439 ((![0, 1, 2] : Fin 3 → ℤ) v)) (fun v => AuxNs207.det_lem_46 _)
    (AuxNs207.aux_lem_11125 aux_sym_11033) aux_sym_9820 (R + 2) aux_sym_9320 with h_step_41183
  have h_step_6368 : E.aux_sym_10349 (aux_sym_154 ((1 : ℤ), (0 : ℤ))) :=
    of_matrix_det_lem_11 (fun v => AuxNs207.det_lem_46 _) (AuxNs207.aux_lem_11125 aux_sym_11033) hcop h_step_18213 aux_sym_9820 (R + 2) aux_sym_9320
  have aux_sym_2439 : aux_sym_154 ((1 : ℤ), (0 : ℤ)) ≠ 0 := h_step_6368.1
  have hF : E.aux_sym_228.aux_sym_347 (aux_sym_154 ((1 : ℤ), (0 : ℤ))) = E.aux_sym_347 (aux_sym_154 ((1 : ℤ), (0 : ℤ))) := aux_sym_10033.AuxStruct29.aux_eq_lem_13012 E h_step_6368
  set aux_sym_5432 := AuxNs207.nnrealDef_29 aux_sym_11033 t R z X with h_step_4308
  have aux_sym_1538 := aux_sym_10033.dist_sum_le_lem_20 aux_sym_5432 E rfl (aux_sym_154 ((1 : ℤ), (0 : ℤ))) aux_sym_2439
  have aux_sym_5488 : ∑ v, dist (aux_sym_5432.z v) (E.z v) ≤ 3 * (t * o + 3) := by
    calc ∑ v, dist (aux_sym_5432.z v) (E.z v) ≤ ∑ _v : Fin 3, ((t : ℝ) * o + 3) := Finset.sum_le_sum fun v _ => h_step_17 v
      _ = 3 * (t * o + 3) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  set S : ℝ := sc.G ^ 23 with hS
  have h_step_298 : (100 : ℝ) ≤ sc.G := by linarith
  have h_step_39906 : sc.G ≤ S := le_self_pow₀ aux_sym_4939 (by norm_num)
  have h_step_24598 : sc.G ^ 5 ≤ S := pow_le_pow_right₀ aux_sym_4939 (by norm_num)
  have h_step_11172 : 3 * sc.G ^ 22 ≤ S := by
    have : sc.G ^ 23 = sc.G * sc.G ^ 22 := by ring
    rw [hS, this]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h_step_4953 : (100 : ℝ) ≤ S := h_step_298.trans h_step_39906
  have h_step_21803 : 1 / S ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hH : ∀ v, aux_sym_109 (AuxNs207.aux_sym_439 ((![0, 1, 2] : Fin 3 → ℤ) v)) ≤ 2 := by
    intro v
    unfold aux_sym_109
    refine Finset.sup_le fun q _ => ?_
    rcases q with ⟨i, j⟩
    fin_cases v <;> fin_cases i <;> fin_cases j <;> simp [AuxNs207.aux_sym_439]
  have aux_sym_5417 : Real.log ((2 : ℕ) : ℝ) ≤ S := by
    have h2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    push_cast
    linarith
  have hρ : ((3 : ℕ) : ℝ) * ((R + 2 : ℕ) : ℝ) ≤ S := by
    push_cast
    have aux_sym_4670 : (1 : ℝ) ≤ sc.G ^ 4 := one_le_pow₀ aux_sym_4939
    have h_step_256 : 9 * sc.G ^ 4 ≤ sc.G ^ 5 := by
      have : sc.G ^ 5 = sc.G * sc.G ^ 4 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    linarith
  have hB : ∑ v, w.d.D (aux_sym_9820 v) ≤ S := by
    have aux_sym_3753 : ∀ v, w.d.D (aux_sym_9820 v) ≤ sc.G ^ 22 := by
      intro v
      refine (hD v).trans ?_
      rcases le_total D 0 with hD0 | hD0
      · have : (t : ℝ) * D ≤ 0 := mul_nonpos_of_nonneg_of_nonpos t.2 hD0
        have : (0 : ℝ) ≤ sc.G ^ 22 := by positivity
        linarith
      · have : sc.G ^ 22 = sc.G ^ 2 * sc.G ^ 20 := by ring
        rw [this]
        exact mul_le_mul h_step_28413 h_step_30293 hD0 (by positivity)
    calc ∑ v, w.d.D (aux_sym_9820 v) ≤ ∑ _v : Fin 3, sc.G ^ 22 := Finset.sum_le_sum fun v _ => aux_sym_3753 v
      _ = 3 * sc.G ^ 22 := by simp
      _ ≤ S := h_step_11172
  have hΛ : S ^ 20 ≤ sc.ω.Λ := by
    have : S ^ 20 = sc.G ^ 460 := by rw [hS, ← pow_mul]
    rw [this]
    exact hE.fld_1990
  have h_step_50292 := aux_sym_10207.aux_sym_5838.AuxNs4733.dist_finset_eq_zero_of_matrix_lem w.aux_sym_8186 sc.ω h_step_4953 h_step_21803
    (fun v => AuxNs207.aux_sym_439 ((![0, 1, 2] : Fin 3 → ℤ) v)) (fun v => AuxNs207.det_lem_46 _) (AuxNs207.aux_lem_11125 aux_sym_11033) hH hcop
    (by norm_num) aux_sym_5417 aux_sym_9820 aux_sym_9320 hfin hρ hB hΛ
  refine AuxNs26.AuxNs6603.mono sc.ω h_step_50292 le_rfl ?_
  intro P _ hQ h7 y z' hy0 h_step_18726 aux_sym_10234 hz2
  set nd : Fin 3 → OnePoint (aux_sym_7243 P) := fun v => ((((![0, 1, 2] : Fin 3 → ℤ) v : ℤ) : aux_sym_7243 P) : OnePoint (aux_sym_7243 P))
    with hnd
  have h_step_53790 : Function.Injective nd := by
    intro a b hab
    have h := OnePoint.coe_injective hab
    have hν : ∀ v : Fin 3, 0 ≤ (![0, 1, 2] : Fin 3 → ℤ) v ∧ (![0, 1, 2] : Fin 3 → ℤ) v ≤ 2 := by
      intro v; fin_cases v <;> simp
    exact aux_sym_11033 (aux_eq_lem_6806 h7 (hν a).1 (hν a).2 (hν b).1 (hν b).2 h)
  have aux_sym_10077 : ∀ v, aux_sym_4479 (AuxNs207.aux_sym_439 ((![0, 1, 2] : Fin 3 → ℤ) v)) (aux_sym_10033.aux_sym_283 (nd v)) = 0 := by
    intro v
    simp [aux_sym_4479, AuxNs207.aux_sym_439, aux_sym_10033.aux_sym_283, nd]
  have hs' : (OnePoint.infty : OnePoint (aux_sym_7243 P)) ∉ Set.range nd := by
    rintro ⟨v, aux_sym_6589⟩
    exact OnePoint.coe_ne_infty _ aux_sym_6589
  have h_step_39849 : (aux_sym_10033.aux_sym_283 (OnePoint.infty : OnePoint (aux_sym_7243 P))).1 * (((((1 : ℤ), (0 : ℤ)) : ℤ × ℤ).2 : ℤ) : aux_sym_7243 P) =
      (aux_sym_10033.aux_sym_283 (OnePoint.infty : OnePoint (aux_sym_7243 P))).2 * (((((1 : ℤ), (0 : ℤ)) : ℤ × ℤ).1 : ℤ) : aux_sym_7243 P) := by
    simp [aux_sym_10033.aux_sym_283]
  have key := hQ nd h_step_53790 aux_sym_10077 OnePoint.infty hs' h_step_39849
    (fun s => (w.core P).aux_decl_62 (z' (Function.invFun (aux_sym_4249.aux_sym_1256.aux_sym_138 (P : ℕ)) s)))
  have h_step_50318 : ∀ v, nd v = aux_sym_4249.aux_sym_1256.aux_sym_138 (P : ℕ)
      ((((![0, 1, 2] : Fin 3 → ℤ) v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) := by
    intro v
    simp [aux_sym_4249.aux_sym_1256.aux_sym_138, nd]
  have aux_sym_5944 : ∀ v, (w.core P).aux_decl_62 (z' (Function.invFun (aux_sym_4249.aux_sym_1256.aux_sym_138 (P : ℕ)) (nd v))) =
      t • (w.core P).aux_decl_62 (y v) := by
    intro v
    rw [h_step_50318 v, Function.leftInverse_invFun (aux_sym_4249.aux_sym_1256.aux_sym_138 (P : ℕ)).injective, ← Core.eq_of_nnreal_lem_250]
    congr 1
    fin_cases v
    · simpa using h_step_18726
    · simpa using aux_sym_10234
    · simpa using hz2
  have hC : (({((0 : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))), ((1 : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))),
      ((2 : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))} : Finset (OnePoint (ZMod (P : ℕ)))).map
        (aux_sym_4249.aux_sym_1256.aux_sym_138 (P : ℕ))) = Finset.univ.image nd := by
    ext x
    simp only [Finset.map_insert, Finset.map_singleton, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ, Fin.exists_fin_zero]
    have e0 : aux_sym_4249.aux_sym_1256.aux_sym_138 (P : ℕ) ((0 : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = nd 0 := by
      rw [h_step_50318 0]
      have h0 : ((![0, 1, 2] : Fin 3 → ℤ) 0) = 0 := rfl
      rw [h0, Int.cast_zero]
    have e1 : aux_sym_4249.aux_sym_1256.aux_sym_138 (P : ℕ) ((1 : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = nd 1 := by
      rw [h_step_50318 1]
      have h1 : ((![0, 1, 2] : Fin 3 → ℤ) 1) = 1 := rfl
      rw [h1, Int.cast_one]
    have e2 : aux_sym_4249.aux_sym_1256.aux_sym_138 (P : ℕ) ((2 : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = nd 2 := by
      rw [h_step_50318 2]
      have h2 : ((![0, 1, 2] : Fin 3 → ℤ) 2) = 2 := rfl
      rw [h2, Int.cast_ofNat]
    simp only [Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    rw [e0, e1, e2]
    tauto
  have h_step_3314 : (w.core P).aux_decl_62 (aux_sym_312 (P : ℕ) {((0 : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))),
        ((1 : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))), ((2 : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))} z'
        OnePoint.infty) =
      aux_sym_10283 (P : ℕ) (Finset.univ.image nd)
        (fun s => (w.core P).aux_decl_62 (z' (Function.invFun (aux_sym_4249.aux_sym_1256.aux_sym_138 (P : ℕ)) s))) OnePoint.infty := by
    rw [← hC]
    unfold aux_sym_312 Core.aux_decl_62
    rw [aux_eq_lem_12801]
    rfl
  have hY : (AuxNs207.aux_sym_5632 aux_sym_11033 (1, 0) t R z).Y X = (3 * t)⁻¹ • (aux_sym_5432.aux_sym_228.aux_sym_347 (aux_sym_154 ((1 : ℤ), (0 : ℤ)))).aux_sym_2728 := by
    show (((3 : ℕ) : ℝ≥0) * t)⁻¹ • _ = _
    rw [Nat.cast_ofNat]
    rfl
  rw [hY, aux_sym_279.eq_of_nnreal_lem_449, Core.eq_of_nnreal_lem_250, aux_sym_4249.aux_sym_10020.dist_eq_of_nnreal_lem, h_step_3314]
  have hA1 : dist (w.A.auxDef_6224 P (aux_sym_5432.aux_sym_228.aux_sym_347 (aux_sym_154 ((1 : ℤ), (0 : ℤ)))).aux_sym_2728) (w.A.auxDef_6224 P (E.aux_sym_347 (aux_sym_154 ((1 : ℤ), (0 : ℤ)))).aux_sym_2728)
      ≤ 3 * (t * o + 3) := by
    refine (aux_lem_20003 P _ _).trans ((aux_sym_6440.dist_le_lem_184 hm _ _).trans ?_)
    rw [← hF]
    exact aux_sym_1538.trans aux_sym_5488
  have h_step_55444 : ∑ v, dist (w.A.auxDef_6224 P (aux_sym_9820 v))
      ((w.core P).aux_decl_62 (z' (Function.invFun (aux_sym_4249.aux_sym_1256.aux_sym_138 (P : ℕ)) (nd v)))) ≤
      ∑ v, ((t : ℝ) * o + 2 + t * dist (w.A.auxDef_6224 P ((z v).Y X)) ((w.core P).aux_decl_62 (y v))) := by
    refine Finset.sum_le_sum fun v _ => ?_
    rw [aux_sym_5944 v]
    calc dist (w.A.auxDef_6224 P (aux_sym_9820 v)) (t • (w.core P).aux_decl_62 (y v))
        ≤ dist (w.A.auxDef_6224 P (aux_sym_9820 v)) (w.A.auxDef_6224 P (t • (z v).Y X)) +
          dist (w.A.auxDef_6224 P (t • (z v).Y X)) (t • (w.core P).aux_decl_62 (y v)) := dist_triangle _ _ _
      _ ≤ (t * o + 2) + t * dist (w.A.auxDef_6224 P ((z v).Y X)) ((w.core P).aux_decl_62 (y v)) := by
          refine add_le_add ((aux_lem_20003 P _ _).trans (h_step_24935 v)) (le_of_eq ?_)
          rw [aux_sym_279.eq_of_nnreal_lem_449, aux_sym_4249.aux_sym_10020.dist_eq_of_nnreal_lem]
  have h_step_47938 : ∑ v, ((w.core P).aux_decl_62 (z' (Function.invFun (aux_sym_4249.aux_sym_1256.aux_sym_138 (P : ℕ)) (nd v)))).aux_sym_181 = 0 := by
    refine Finset.sum_eq_zero fun v _ => ?_
    rw [aux_sym_5944 v, aux_sym_6440.aux_sym_1080, ((w.core P).aux_eq_lem_13823 (y v)).2, hy0 v, mul_zero]
  rw [h_step_47938, abs_zero, add_zero] at key
  have hK := hA1
  set A₀ := ∑ i, dist (w.A.auxDef_6224 P ((z i).Y X)) ((w.core P).aux_decl_62 (y i)) with hA₀
  have h_step_37854 : 0 ≤ A₀ := Finset.sum_nonneg fun i _ => dist_nonneg
  have aux_sym_4074 : ∑ v, ((t : ℝ) * o + 2 + t * dist (w.A.auxDef_6224 P ((z v).Y X)) ((w.core P).aux_decl_62 (y v))) =
      3 * (t * o + 2) + t * A₀ := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    ring
  have h_step_25190 : dist (w.A.auxDef_6224 P (aux_sym_5432.aux_sym_228.aux_sym_347 (aux_sym_154 ((1 : ℤ), (0 : ℤ)))).aux_sym_2728)
      (aux_sym_10283 (P : ℕ) (Finset.univ.image nd)
        (fun s => (w.core P).aux_decl_62 (z' (Function.invFun (aux_sym_4249.aux_sym_1256.aux_sym_138 (P : ℕ)) s))) OnePoint.infty) ≤
      3 * (t * o + 3) + (3 * (t * o + 2) + t * A₀) + 1 / 16 := by
    have := dist_triangle (w.A.auxDef_6224 P (aux_sym_5432.aux_sym_228.aux_sym_347 (aux_sym_154 ((1 : ℤ), (0 : ℤ)))).aux_sym_2728)
      (w.A.auxDef_6224 P (E.aux_sym_347 (aux_sym_154 ((1 : ℤ), (0 : ℤ)))).aux_sym_2728)
      (aux_sym_10283 (P : ℕ) (Finset.univ.image nd)
        (fun s => (w.core P).aux_decl_62 (z' (Function.invFun (aux_sym_4249.aux_sym_1256.aux_sym_138 (P : ℕ)) s))) OnePoint.infty)
    linarith
  have h_step_1806 := aux_le_lem_2415 sc h_step_23726
  have hcoe : (((3 * t)⁻¹ : ℝ≥0) : ℝ) = (3 * (t : ℝ))⁻¹ := by push_cast; ring
  rw [hcoe]
  have e : (3 * (t : ℝ))⁻¹ * (3 * (t * o + 3) + (3 * (t * o + 2) + t * A₀) + 1 / 16) =
      2 * o + A₀ / 3 + (5 + 1 / 48) / t := by
    field_simp
    ring
  have aux_sym_10106 : (5 + 1 / 48 : ℝ) / t ≤ 6 / t := div_le_div_of_nonneg_right (by norm_num) aux_sym_9449.le
  calc (3 * (t : ℝ))⁻¹ * dist _ _ ≤ (3 * (t : ℝ))⁻¹ * (3 * (t * o + 3) + (3 * (t * o + 2) + t * A₀) + 1 / 16) :=
        mul_le_mul_of_nonneg_left h_step_25190 (by positivity)
    _ = 2 * o + A₀ / 3 + (5 + 1 / 48) / t := e
    _ ≤ A₀ + 2 * o + aux_sym_7357.aux_decl_302 sc 2 := by linarith

end aux_sym_10207.Filter.MeasureAlgHomNs
