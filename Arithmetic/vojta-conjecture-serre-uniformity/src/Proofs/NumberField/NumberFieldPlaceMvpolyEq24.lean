module
public import Proofs.NumberField.NumberFieldPlaceMvpoly87
import Proofs.General.AuxLemmas60
import Proofs.NumberField.NumberFieldMvpolyLog6
import Proofs.General.AuxLeLemmas21
import Proofs.NumberField.NumberFieldMvpolyFinset6

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6159
open aux_sym_4157 NumberField MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.V.aux_sym_956 aux_sym_5167.AuxNs416
open aux_sym_5167.AuxNs890.aux_sym_7242 (aux_sym_10705 aux_sym_6400 aux_lem_585 aux_sym_9639)

namespace AuxNs6029

theorem eq_of_number_field_lem_62 {F : Type} [Field F] [NumberField F] (w : aux_sym_9762 F) {a c : ℕ} (h : a ≤ c)
    (hc : w.bound (aux_decl_18 c) = 1) : w.bound (aux_decl_18 a) = 1 := by
  obtain ⟨m, hm⟩ := Nat.factorial_dvd_factorial h
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by simp [h0, Nat.factorial_ne_zero] at hm
  have he : aux_decl_18 c = aux_decl_18 a * ⟨m, hm0⟩ := PNat.eq hm
  have hl := (aux_lem_18416 F).2.1 w
  rw [he, (hl (aux_decl_18 a) ⟨m, hm0⟩).2.1] at hc
  have h1 := (hl (aux_decl_18 a) 1).1
  have h2 := (hl ⟨m, hm0⟩ 1).1
  exact le_antisymm (by nlinarith) h1

theorem aux_lem_531 {K F : Type} [Field K] [Field F] (z : AuxStruct13 K F) {a : K} (ha : a ∈ z.A) (k : ℕ) :
    z.val (a ^ k) = z.val a ^ k := by
  rw [aux_sym_6400 z ha, aux_sym_6400 z (z.A.pow_mem ha k), ← map_pow]
  exact congrArg z.φ (Subtype.ext (by simp))

theorem ideal_le_of_number_field_place_lem {F : Type} [Field F] [NumberField F] (v : FinitePlace F) {x : F} (h : v x < 1) :
    (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) * v x ≤ 1 := by
  by_cases hx : x = 0
  · simp [hx]
  have hN : (1 : NNReal) < (Ideal.absNorm v.maximalIdeal.asIdeal : NNReal) :=
    NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v.maximalIdeal
  have aux_sym_1515 : v.maximalIdeal.valuation F x ≠ 0 := by simpa using hx
  have key : v x = (((Ideal.absNorm v.maximalIdeal.asIdeal : NNReal) ^ (WithZero.unzero aux_sym_1515).toAdd : NNReal) : ℝ) := by
    rw [← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding', WithZeroMulInt.toNNReal_neg_apply _ aux_sym_1515]
  set k := (WithZero.unzero aux_sym_1515).toAdd
  set N : NNReal := (Ideal.absNorm v.maximalIdeal.asIdeal : NNReal) with h_step_50861
  have hN' : ((Ideal.absNorm v.maximalIdeal.asIdeal : ℕ) : ℝ) = (N : ℝ) := by simp [h_step_50861]
  rw [key, hN']
  rw [key] at h
  have h' : N ^ k < 1 := by exact_mod_cast h
  have hk : k < 0 := by
    by_contra hk
    push_neg at hk
    exact absurd h' (not_lt.mpr (one_le_zpow₀ hN.le hk))
  have hle : N * N ^ k ≤ 1 := by
    rw [← zpow_one_add₀ (ne_of_gt (zero_lt_one.trans hN))]
    exact zpow_le_one_of_nonpos₀ hN.le (by omega)
  exact_mod_cast hle

theorem aux_lem_24747 {g g' : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} {u : Fin P.n → P.K} (h : g ≤ g')
    (hu : AuxNs564 g P T u) : AuxNs564 g' P T u :=
  ⟨fun l => aux_sym_10705 h (hu.1 l), hu.2⟩

theorem of_mvpoly_lem_150 {σ : Type} {g : ℕ} {p : MvPolynomial σ ℤ} (m : σ →₀ ℕ) (hp : p = monomial m 1)
    (hd : p.totalDegree ≤ g) : aux_sym_388 g p := by
  classical
  refine ⟨hd, ?_⟩
  rw [hp, support_monomial, if_neg one_ne_zero, Finset.sum_singleton, coeff_monomial, if_pos rfl]
  simpa using Nat.one_le_two_pow

end AuxNs6029

open AuxNs6029 in
theorem aux_lem_9219 : AuxNs6029 := by
  intro G G' h_step_51950 hL h_step_54327 h_step_23503 g L P T e s t b u hQ _ hreg hu F _ _ z w hz hw h_step_50472 hu1
  subst hQ
  have hG := h_step_51950.1
  have hP : auxDef_4018 g P T := hreg.1
  have hT : aux_sym_8946.auxDef_5423 P T := hreg.2.1
  have he : e ≤ g := hreg.2.2.2.1
  have ht : ∀ j, aux_sym_9536 g (P.x ∘ T) (t j) := hreg.2.2.2.2.1
  have hb : aux_sym_9536 g (P.x ∘ T) b := hreg.2.2.2.2.2.1
  have hn : P.n ≤ g := AuxNs745.aux_le_lem_3229 hP
  let E : AuxNs1828 := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := hP.2.1 }
  set g₂ := G^[6] g
  have aux_sym_10764 : ∀ i, i ≤ 6 → G^[i] g ≤ g₂ := fun i hi => hG.aux_sym_3857 hi le_rfl
  have aux_sym_2965 : ∀ i, i ≤ 6 → ∀ x, aux_sym_9536 (G^[i] g) (P.x ∘ T) x → aux_sym_9536 g₂ E.y x :=
    fun i hi x hx => aux_sym_10705 (aux_sym_10764 i hi) hx
  have h_step_38406 : G g₂ ≤ G' g := h_step_51950.le (i := 7) (Function.iterate_succ_apply' G 6 g).ge (by norm_num)
  have hA : ∀ i, i ≤ 6 → ∀ x, aux_sym_9536 (G^[i] g) (P.x ∘ T) x → x ∈ z.A :=
    fun i hi x hx => hz x (aux_sym_10705 (h_step_51950.le (i := i) le_rfl (by omega)) hx)
  have aux_sym_5952 : aux_sym_9536 (G^[3] g) (P.x ∘ T) (P.aux_sym_10671 u) :=
    (AuxNs745.aux_lem_18224 hG hL hP hT hb hu.1).1
  have hc : aux_sym_9536 (G^[4] g) (P.x ∘ T) (b * P.aux_sym_10671 u ^ e) := by
    have hw' : ∀ l, aux_sym_9536 (G^[3] g) E.y (![b, P.aux_sym_10671 u] l) := by
      intro l
      fin_cases l
      · exact aux_sym_10705 (hG.aux_sym_582 3 g) hb
      · exact aux_sym_5952
    have h_step_16576 : (X 0 * X 1 ^ e : MvPolynomial (Fin 2) ℤ) =
        monomial (Finsupp.single 0 1 + Finsupp.single 1 e) 1 := by
      rw [X_pow_eq_monomial, X, monomial_mul, one_mul]
    have hq : aeval ![b, P.aux_sym_10671 u] (1 : MvPolynomial (Fin 2) ℤ) * (b * P.aux_sym_10671 u ^ e) =
        aeval ![b, P.aux_sym_10671 u] (X 0 * X 1 ^ e : MvPolynomial (Fin 2) ℤ) := by
      simp
    rw [Function.iterate_succ_apply']
    refine (hL.2.1 E (G^[3] g) (Fin 2)).1 _ _ hw' ⟨X 0 * X 1 ^ e, 1, of_mvpoly_lem_150 _ h_step_16576 ?_,
      of_mvpoly_lem_150 0 (by rw [← C_1, C_apply]) (by simp), by simp, hq⟩
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X, totalDegree_X_pow]
    have := hG.aux_le_lem_9459 3 g
    omega
  obtain ⟨O, h_step_30171, hO⟩ := h_step_54327 E g₂ F z w (show Fintype.card (Fin P.n) ≤ g₂ by simpa using hn.trans (aux_sym_10764 0 (by norm_num)))
    (fun f hf => hz f (aux_sym_10705 h_step_38406 hf)) (eq_of_number_field_lem_62 _ h_step_38406 hw)
  have hunit : ∀ x, aux_sym_9536 g₂ E.y x → w (z.val x) = 1 → O.valuation x = 1 := by
    intro x hx h1
    obtain ⟨hm, hl⟩ := hO x hx
    exact le_antisymm ((O.valuation_le_one_iff x).mpr (hm.mpr h1.le)) (not_lt.mp fun h => (hl.mp h).ne h1)
  have h_step_25630 : ∀ x, aux_sym_9536 g₂ E.y x → O.valuation x = 1 → w (z.val x) = 1 := by
    intro x hx h1
    obtain ⟨hm, hl⟩ := hO x hx
    exact le_antisymm (hm.mp ((O.valuation_le_one_iff x).mp h1.le)) (not_lt.mp fun h => (hl.mpr h).ne h1)
  have h_step_44625 : AuxNs711 O t := ⟨h_step_30171, fun j => (hO (t j) (aux_sym_2965 0 (by norm_num) _ (ht j))).1.mpr (h_step_50472 j)⟩
  rcases h_step_23503 g P T e s t b O u hreg h_step_44625 hu fun l => hunit _ (aux_sym_2965 0 (by norm_num) _ (hu.1 l)) (hu1 l) with
    h_step_34892 | ⟨u', hu', h_step_14437, hlt⟩
  ·
    refine ⟨u, aux_lem_24747 (h_step_51950.le (i := 0) le_rfl (by norm_num)) hu, hu1, Or.inl ?_⟩
    have h1 : 1 ≤ w (z.val (b * P.aux_sym_10671 u ^ e)) :=
      not_lt.mp fun h => not_lt.mpr h_step_34892 ((hO _ (aux_sym_2965 4 (by norm_num) _ hc)).2.mpr h)
    have h_step_11398 := hA 0 (by norm_num) b hb
    have h_step_46070 := hA 3 (by norm_num) _ aux_sym_5952
    rwa [aux_lem_585 z h_step_11398 (z.A.pow_mem h_step_46070 e), aux_lem_531 z h_step_46070, map_mul, map_pow] at h1
  ·
    have hJ' : aux_sym_9536 (G^[4] g) (P.x ∘ T) (P.aux_sym_10671 u') :=
      (AuxNs745.aux_lem_18224 hG hL (aux_sym_9639 (hG.aux_sym_582 1 g) hP) hT
        (aux_sym_10705 (hG.aux_sym_582 1 g) hb) hu'.1).1
    have h_step_51567 : P.aux_sym_10671 u' ≠ 0 := hu'.2
    set q := P.aux_sym_10671 u / P.aux_sym_10671 u' with hq
    have h_step_49820 : aux_sym_9536 (G^[6] g) (P.x ∘ T) q := by
      have hinv : aux_sym_9536 (G^[5] g) E.y (P.aux_sym_10671 u')⁻¹ := by
        rw [Function.iterate_succ_apply']
        exact (hL.1 E (G^[4] g) _ _ hJ' hJ').2.2.2.1
      have h_step_39318 : aux_sym_9536 (G^[5] g) E.y (P.aux_sym_10671 u) := aux_sym_10705 (hG.aux_sym_3857 (by norm_num) le_rfl) aux_sym_5952
      rw [hq, div_eq_mul_inv, Function.iterate_succ_apply']
      exact (hL.1 E (G^[5] g) _ _ h_step_39318 hinv).2.1
    have h_step_508 : O.valuation q < 1 := by
      by_contra h
      push_neg at h
      have h2 : O.valuation (P.aux_sym_10671 u') ≤ O.valuation q * O.valuation (P.aux_sym_10671 u') :=
        le_mul_of_one_le_left' h
      rw [← map_mul, hq, div_mul_cancel₀ _ h_step_51567] at h2
      exact not_lt.mpr h2 hlt
    have hwq : w (z.val q) < 1 := ((hO q (aux_sym_2965 6 le_rfl _ h_step_49820)).2).mp h_step_508
    have aux_sym_1515 : z.val (P.aux_sym_10671 u) = z.val q * z.val (P.aux_sym_10671 u') := by
      rw [← aux_lem_585 z (hA 6 le_rfl _ h_step_49820) (hA 4 (by norm_num) _ hJ'), hq, div_mul_cancel₀ _ h_step_51567]
    refine ⟨u', aux_lem_24747 (h_step_51950.le (i := 1) le_rfl (by norm_num)) hu',
      fun l => h_step_25630 _ (aux_sym_2965 1 (by norm_num) _ (hu'.1 l)) (h_step_14437 l), Or.inr ?_⟩
    have hN := ideal_le_of_number_field_place_lem w hwq
    have hpos : (0 : ℝ) < (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) := by
      have := NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal
      exact_mod_cast Nat.zero_lt_one.trans this
    rw [show aux_sym_9762.aux_sym_4393 (Sum.inr w : aux_sym_9762 F) = Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) from rfl,
      Nat.cast_one, one_mul, Real.exp_log hpos, aux_sym_1515, map_mul, ← mul_assoc]
    exact mul_le_of_le_one_left (apply_nonneg w _) hN

end aux_sym_5167.aux_sym_6159
