import Proofs.PolynomialRings.CombinatoricsGraphNs334CoeffLeMvpoly
import Proofs.MatrixLinear.CoreArithmeticNs2522DetMatrix

namespace CombinatoricsGraphNs334

open MvPolynomial

variable {K : Type} [CommRing K] {m n : ℕ} {z w : K}

theorem CombinatoricsGraphNs712.mono (h : CombinatoricsGraphNs712 m z) (hmn : m ≤ n) : CombinatoricsGraphNs712 n z := by
  obtain ⟨l, h1, h2, h3⟩ := h
  exact ⟨l, h1.trans hmn, h2, h3⟩

theorem CombinatoricsGraphNs712.mvpoly_poly_eq_lem_20 : CombinatoricsGraphNs712 n (0 : K) := by
  exact ⟨0, by simp, by simp, by simp⟩

theorem CombinatoricsGraphNs712.combinatorics_graph_eq_lem_1572 (h : IsOfFinOrder z) : CombinatoricsGraphNs712 1 z := by
  exact ⟨{z}, by simp, by simpa using h, by simp⟩

theorem CombinatoricsGraphNs712.combinatorics_graph_eq_lem_22 (k : ℤ) : CombinatoricsGraphNs712 k.natAbs (k : K) := by
  have hneg : IsOfFinOrder (-1 : K) := isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, by ring⟩
  obtain ⟨a, rfl | rfl⟩ := k.eq_nat_or_neg
  · exact ⟨Multiset.replicate a 1, by simp,
      fun ζ hζ => Multiset.eq_of_mem_replicate hζ ▸ IsOfFinOrder.one, by simp⟩
  · exact ⟨Multiset.replicate a (-1), by simp,
      fun ζ hζ => Multiset.eq_of_mem_replicate hζ ▸ hneg, by simp⟩

theorem CombinatoricsGraphNs712.add (hz : CombinatoricsGraphNs712 m z) (hw : CombinatoricsGraphNs712 n w) : CombinatoricsGraphNs712 (m + n) (z + w) := by
  obtain ⟨l, h1, h2, h3⟩ := hz
  obtain ⟨l', h_eq_hyp_8490, h2', h_eq_hyp_9622⟩ := hw
  refine ⟨l + l', by simpa using Nat.add_le_add h1 h_eq_hyp_8490, fun ζ hζ => ?_, by simp [h3, h_eq_hyp_9622]⟩
  rcases Multiset.mem_add.1 hζ with h | h
  exacts [h2 ζ h, h2' ζ h]

theorem CombinatoricsGraphNs712.mul (hz : CombinatoricsGraphNs712 m z) (hw : CombinatoricsGraphNs712 n w) : CombinatoricsGraphNs712 (m * n) (z * w) := by
  obtain ⟨l, h1, h2, rfl⟩ := hz
  obtain ⟨l', h_eq_hyp_8490, h2', rfl⟩ := hw
  refine ⟨l.bind fun x => l'.map fun y => x * y, ?_, fun ζ hζ => ?_, ?_⟩
  · simpa [Multiset.card_bind] using Nat.mul_le_mul h1 h_eq_hyp_8490
  · obtain ⟨x, hx, hζ⟩ := Multiset.mem_bind.1 hζ
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hζ
    exact (h2 x hx).mul (h2' y hy)
  · rw [Multiset.sum_bind]
    simp only [Multiset.sum_map_mul_left (f := fun y : K => y), Multiset.map_id']
    rw [Multiset.sum_map_mul_right (f := fun y : K => y), Multiset.map_id']

theorem CombinatoricsGraphNs712.mvpoly_poly_eq_lem_14 (hz : CombinatoricsGraphNs712 m z) : CombinatoricsGraphNs712 m (-z) := by
  have hneg : IsOfFinOrder (-1 : K) := isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, by ring⟩
  simpa using (CombinatoricsGraphNs712.combinatorics_graph_eq_lem_1572 hneg).mul hz

theorem CombinatoricsGraphNs712.core_arithmetic_prop_lem_8 {ι : Type} {s : Finset ι} {z : ι → K} (h : ∀ i ∈ s, CombinatoricsGraphNs712 n (z i)) :
    CombinatoricsGraphNs712 (s.card * n) (∑ i ∈ s, z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using CombinatoricsGraphNs712.mvpoly_poly_eq_lem_20
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, add_mul, one_mul, add_comm _ n]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem CombinatoricsGraphNs712.combinatorics_graph_le_lem_3038 {K : Type} [Field K] {z : K} (h : CombinatoricsGraphNs712 n z) (v : AbsoluteValue K ℝ) :
    v z ≤ n ∧ (IsNonarchimedean v → v z ≤ 1) := by
  obtain ⟨l, h1, h2, rfl⟩ := h
  have matrix_linear_le_lem_796 : ∀ ζ ∈ l, v ζ = 1 := fun ζ hζ => by
    obtain ⟨k, hk, h_step_hyp_52684⟩ := isOfFinOrder_iff_pow_eq_one.1 (h2 ζ hζ)
    have : v ζ ^ k = 1 := by rw [← map_pow, h_step_hyp_52684, map_one]
    exact (pow_eq_one_iff_of_nonneg (v.nonneg ζ) hk.ne').1 this
  have key : v l.sum ≤ l.card ∧ (IsNonarchimedean v → v l.sum ≤ 1) := by
    clear h1 h2
    induction l using Multiset.induction_on with
    | empty => simp
    | cons x l ih =>
      obtain ⟨ih1, ih2⟩ := ih fun ζ hζ => matrix_linear_le_lem_796 ζ (Multiset.mem_cons_of_mem hζ)
      have hx := matrix_linear_le_lem_796 x (Multiset.mem_cons_self x l)
      rw [Multiset.sum_cons, Multiset.card_cons]
      refine ⟨?_, fun core_arithmetic_eq_lem_15176 => (core_arithmetic_eq_lem_15176 x l.sum).trans (max_le hx.le (ih2 core_arithmetic_eq_lem_15176))⟩
      have := v.add_le x l.sum
      push_cast
      linarith
  exact ⟨key.1.trans (by exact_mod_cast h1), key.2⟩

variable {σ : Type} [Fintype σ] {A B : ℕ}

private theorem card_deg_le_lem [DecidableEq σ] (d : σ →₀ ℕ) :
    (Finset.HasAntidiagonal.antidiagonal d).card ≤ (d.degree + 2) ^ Fintype.card σ := by
  have h : (Finset.HasAntidiagonal.antidiagonal d).card ≤
      (Fintype.piFinset fun _ : σ => Finset.range (d.degree + 2)).card := by
    refine Finset.card_le_card_of_injOn (fun p => ⇑p.1) (fun p hp => ?_) fun p hp q hq hpq => ?_
    · have hp' : p.1 + p.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
      refine Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun j => Finset.mem_range.2 ?_)
      have h1 : p.1 j + p.2 j = d j := by rw [← hp', Finsupp.add_apply]
      have h2 : d j ≤ d.degree := Finsupp.le_degree j d
      show p.1 j < d.degree + 2
      omega
    · have hp' : p.1 + p.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
      have hq' : q.1 + q.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
      have h1 : p.1 = q.1 := DFunLike.coe_injective hpq
      exact Prod.ext h1 (add_left_cancel (a := q.1) (by rw [hq', ← h1, hp']))
  simpa using h

theorem card_coeff_deg_prop_lem_2 {a b : MvPowerSeries σ ℂ}
    (ha : ∀ d, CombinatoricsGraphNs712 ((d.degree + 2) ^ A) (MvPowerSeries.coeff d a))
    (hb : ∀ d, CombinatoricsGraphNs712 ((d.degree + 2) ^ B) (MvPowerSeries.coeff d b)) (d : σ →₀ ℕ) :
    CombinatoricsGraphNs712 ((d.degree + 2) ^ (A + B + Fintype.card σ)) (MvPowerSeries.coeff d (a * b)) := by
  classical
  rw [MvPowerSeries.coeff_mul]
  have h_abs_hyp_36 : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal d, CombinatoricsGraphNs712 ((d.degree + 2) ^ (A + B))
      (MvPowerSeries.coeff p.1 a * MvPowerSeries.coeff p.2 b) := fun p hp => by
    have hd : p.1.degree + p.2.degree = d.degree := by
      rw [← map_add, Finset.HasAntidiagonal.mem_antidiagonal.1 hp]
    refine ((ha p.1).mul (hb p.2)).mono ?_
    rw [pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_left (by omega) _)
  refine (CombinatoricsGraphNs712.core_arithmetic_prop_lem_8 h_abs_hyp_36).mono ?_
  rw [pow_add _ (A + B), mul_comm]
  exact Nat.mul_le_mul_left _ (card_deg_le_lem d)

theorem card_coeff_deg_prop_lem {ι : Type} {a : ι → MvPowerSeries σ ℂ}
    (ha : ∀ i d, CombinatoricsGraphNs712 ((d.degree + 2) ^ B) (MvPowerSeries.coeff d (a i))) (e : ι →₀ ℕ)
      (d : σ →₀ ℕ) :
    CombinatoricsGraphNs712 ((d.degree + 2) ^ (e.degree * (B + Fintype.card σ)))
      (MvPowerSeries.coeff d (aeval a (monomial e (1 : ℂ)))) := by
  classical
  induction hk : e.degree generalizing e d with
  | zero =>
    obtain rfl : e = 0 := (Finsupp.degree_eq_zero_iff e).1 hk
    have h1 : aeval a (monomial (0 : ι →₀ ℕ) (1 : ℂ)) = 1 := map_one _
    rw [h1, MvPowerSeries.coeff_one, zero_mul, pow_zero]
    split_ifs
    exacts [CombinatoricsGraphNs712.combinatorics_graph_eq_lem_1572 IsOfFinOrder.one, CombinatoricsGraphNs712.mvpoly_poly_eq_lem_20]
  | succ k ih =>
    have he : e ≠ 0 := by
      rintro rfl
      simp at hk
    obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.2 he
    have hle : Finsupp.single i 1 ≤ e :=
      Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi))
    obtain ⟨e', rfl⟩ := exists_add_of_le hle
    have hk' : e'.degree = k := by
      rw [map_add, Finsupp.degree_single] at hk
      omega
    have h1 : aeval a (monomial (Finsupp.single i 1 + e') (1 : ℂ)) = a i * aeval a
      (monomial e' (1 : ℂ)) := by
      rw [monomial_single_add, map_mul, pow_one, aeval_X]
    rw [h1]
    refine (card_coeff_deg_prop_lem_2 (ha i) (fun d => ih e' d hk') d).mono (le_of_eq ?_)
    congr 1
    ring

end CombinatoricsGraphNs334

namespace CombinatoricsGraphNs334

variable {σ : Type} [Fintype σ] {H : Set (σ → ℂ)} {A B : ℕ} {F G : (σ → ℂ) → ℂ} {z : ℂ}

theorem CombinatoricsGraphNs868.mono (h : CombinatoricsGraphNs868 H A F) (hAB : A ≤ B) : CombinatoricsGraphNs868 H B F := by
  obtain ⟨a, ha, hc⟩ := h
  exact ⟨a, ha, fun d => (hc d).mono (Nat.pow_le_pow_right (by omega) hAB)⟩

theorem CombinatoricsGraphNs868.congr (h : CombinatoricsGraphNs868 H A F) (hFG : ∀ ξ ∈ H, F ξ = G ξ) : CombinatoricsGraphNs868 H A G := by
  obtain ⟨a, ha, hc⟩ := h
  exact ⟨a, fun ξ hξ => hFG ξ hξ ▸ ha ξ hξ, hc⟩

theorem CombinatoricsGraphNs868.const (h : IsOfFinOrder z) : CombinatoricsGraphNs868 H 0 fun _ => z := by
  classical
  refine ⟨MvPowerSeries.C z, PolynomialRingsNs2194.const z, fun d => ?_⟩
  rw [pow_zero, MvPowerSeries.coeff_C]
  split_ifs
  · exact CombinatoricsGraphNs712.combinatorics_graph_eq_lem_1572 h
  · exact CombinatoricsGraphNs712.mvpoly_poly_eq_lem_20

theorem CombinatoricsGraphNs868.combinatorics_graph_eq_lem_8 (hz : IsOfFinOrder z) (h : CombinatoricsGraphNs868 H A F) :
    CombinatoricsGraphNs868 H A fun ξ => z * F ξ := by
  obtain ⟨a, ha, hc⟩ := h
  refine ⟨MvPowerSeries.C z * a, (PolynomialRingsNs2194.const z).mul ha, fun d => ?_⟩
  rw [MvPowerSeries.coeff_C_mul]
  simpa only [one_mul] using (CombinatoricsGraphNs712.combinatorics_graph_eq_lem_1572 hz).mul (hc d)

theorem CombinatoricsGraphNs868.mvpoly_poly_eq_lem_14 (h : CombinatoricsGraphNs868 H A F) : CombinatoricsGraphNs868 H A fun ξ => -F ξ := by
  have hz : IsOfFinOrder (-1 : ℂ) := isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, neg_one_sq⟩
  exact (h.combinatorics_graph_eq_lem_8 hz).congr fun ξ _ => neg_one_mul (F ξ)

theorem CombinatoricsGraphNs868.mul (hF : CombinatoricsGraphNs868 H A F) (hG : CombinatoricsGraphNs868 H B G) :
    CombinatoricsGraphNs868 H (A + B + Fintype.card σ) fun ξ => F ξ * G ξ := by
  obtain ⟨a, ha, hca⟩ := hF
  obtain ⟨b, hb, hcb⟩ := hG
  exact ⟨a * b, ha.mul hb, card_coeff_deg_prop_lem_2 hca hcb⟩

private theorem card_coeff_deg_exists_lem {ι : Type} {s : Finset ι} {F : ι → (σ → ℂ) → ℂ}
    (h : ∀ i ∈ s, CombinatoricsGraphNs868 H A (F i)) :
    ∃ a, PolynomialRingsNs2194 H a (fun ξ => ∑ i ∈ s, F i ξ) ∧
      ∀ d, CombinatoricsGraphNs712 (s.card * (d.degree + 2) ^ A) (MvPowerSeries.coeff d a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨MvPowerSeries.C 0, by simpa using PolynomialRingsNs2194.const (H := H) 0, fun d => ?_⟩
    simpa using CombinatoricsGraphNs712.mvpoly_poly_eq_lem_20
  | insert i s hi ih =>
    obtain ⟨a, ha, hca⟩ := h i (Finset.mem_insert_self i s)
    obtain ⟨b, hb, hcb⟩ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    refine ⟨a + b, by simpa only [Finset.sum_insert hi] using ha.add hb, fun d => ?_⟩
    rw [map_add, Finset.card_insert_of_notMem hi, add_mul, one_mul, add_comm]
    exact (hca d).add (hcb d)

theorem CombinatoricsGraphNs868.core_arithmetic_prop_lem_8 {ι : Type} {s : Finset ι} {F : ι → (σ → ℂ) → ℂ} (h : ∀ i ∈ s,
    CombinatoricsGraphNs868 H A (F i)) :
    CombinatoricsGraphNs868 H (A + s.card) fun ξ => ∑ i ∈ s, F i ξ := by
  obtain ⟨a, ha, hc⟩ := card_coeff_deg_exists_lem h
  refine ⟨a, ha, fun d => (hc d).mono ?_⟩
  rw [pow_add, mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.lt_pow_self (by omega)).le

theorem CombinatoricsGraphNs868.sum_prod_mem_of_mvpoly_poly_lem {ι : Type} {s : Finset ι} {F : ι → (σ → ℂ) → ℂ} (h : ∀ i ∈ s,
    CombinatoricsGraphNs868 H A (F i)) :
    CombinatoricsGraphNs868 H (s.card * (A + Fintype.card σ)) fun ξ => ∏ i ∈ s, F i ξ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using CombinatoricsGraphNs868.const (H := H) (IsOfFinOrder.one (G := ℂ))
  | insert i s hi ih =>
    have hm := (h i (Finset.mem_insert_self i s)).mul (ih fun j hj =>
      h j (Finset.mem_insert_of_mem hj))
    refine (hm.mono (le_of_eq ?_)).congr fun ξ _ => by rw [Finset.prod_insert hi]
    rw [Finset.card_insert_of_notMem hi]
    ring

theorem CombinatoricsGraphNs868.pow (h : CombinatoricsGraphNs868 H A F) (k : ℕ) :
    CombinatoricsGraphNs868 H (k * (A + Fintype.card σ)) fun ξ => F ξ ^ k := by
  simpa using CombinatoricsGraphNs868.sum_prod_mem_of_mvpoly_poly_lem (s := Finset.range k) (F := fun _ => F) fun _ _ => h

theorem CombinatoricsGraphNs868.det {ι : Type} [Fintype ι] [DecidableEq ι] {F : (σ → ℂ) → Matrix ι ι ℂ}
    (h : ∀ i j, CombinatoricsGraphNs868 H A fun ξ => F ξ i j) :
    CombinatoricsGraphNs868 H (Fintype.card ι * (A + Fintype.card σ) + (Fintype.card ι).factorial) fun ξ =>
      (F ξ).det := by
  have h_abs_hyp_36 : ∀ p ∈ (Finset.univ : Finset (Equiv.Perm ι)),
      CombinatoricsGraphNs868 H (Fintype.card ι * (A + Fintype.card σ)) fun ξ => Equiv.Perm.sign p • ∏ i,
        F ξ (p i) i := by
    intro p _
    have hp := CombinatoricsGraphNs868.sum_prod_mem_of_mvpoly_poly_lem (s := Finset.univ) (F := fun i ξ => F ξ (p i) i) fun i _ => h (p i) i
    rw [Finset.card_univ] at hp
    rcases Int.units_eq_one_or (Equiv.Perm.sign p) with e | e
    · exact hp.congr fun ξ _ => by rw [e, one_smul]
    · exact hp.mvpoly_poly_eq_lem_14.congr fun ξ _ => by rw [e, Units.neg_smul, one_smul]
  have hs := CombinatoricsGraphNs868.core_arithmetic_prop_lem_8 h_abs_hyp_36
  rw [Finset.card_univ, Fintype.card_perm] at hs
  exact hs.congr fun ξ _ => (Matrix.det_apply (F ξ)).symm

end CombinatoricsGraphNs334

namespace CombinatoricsGraphNs334

open Complex MvPolynomial

private theorem matrix_linear_exists_of_mvpoly_poly_lem_66 {τ ρ : Type} [Fintype τ] [Fintype ρ] {e D : ℕ}
    (hD : Fintype.card τ * e ≤ D)
    (hρ : Fintype.card ρ < (e + 1) ^ Fintype.card τ) (T : MvPolynomial (Option τ) ℂ →ₗ[ℂ] (ρ → ℂ)) :
    ∃ P, P ≠ 0 ∧ P.IsHomogeneous D ∧ T P = 0 := by
  classical
  let ex : (τ → Fin (e + 1)) → Option τ →₀ ℕ := fun m =>
    Finsupp.equivFunOnFinite.symm fun o => o.elim (D - ∑ j, (m j : ℕ)) fun j => m j
  have inj : Function.Injective ex :=
    fun m m' h => funext fun j => Fin.ext (DFunLike.congr_fun h (some j))
  have deg : ∀ m, (ex m).degree = D := fun m => by
    have : ∑ j, (m j : ℕ) ≤ D := (Finset.sum_le_card_nsmul _ _ e fun j _ => (m j).is_le).trans hD
    rw [Finsupp.degree_eq_sum, Fintype.sum_option]
    exact Nat.sub_add_cancel this
  let Φ := Fintype.linearCombination ℂ fun m => (monomial (ex m) 1 : MvPolynomial (Option τ) ℂ)
  obtain ⟨c, hc, c0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := T ∘ₗ Φ) (by simpa using hρ))
  refine ⟨Φ c, fun h => c0 (funext fun m => ?_), ?_, hc⟩
  · simpa [Φ, Fintype.linearCombination_apply, coeff_sum, coeff_monomial, inj.eq_iff] using
      congrArg (fun P => P.coeff (ex m)) h
  · rw [Fintype.linearCombination_apply]
    exact IsHomogeneous.sum _ _ _ fun m _ =>
      (homogeneousSubmodule _ ℂ D).smul_mem _ (isHomogeneous_monomial _ (deg m))

private theorem matrix_linear_lt_lem_344 {B g n e : ℕ} (hg : g ≤ B) (hn : n ≤ B)
    (he : B * (B ^ 2 * (B + 1) + 1) ^ B < e) :
    n * (B ^ 2 * ((B + 1) * e) + 1) ^ g < (e + 1) ^ (g + 1) := by
  have e0 : 0 < e := he.trans_le' (Nat.zero_le _)
  calc n * (B ^ 2 * ((B + 1) * e) + 1) ^ g ≤ B * ((B ^ 2 * (B + 1) + 1) * e) ^ g := by
        gcongr
        nlinarith
    _ ≤ B * (B ^ 2 * (B + 1) + 1) ^ B * e ^ g := by
        rw [mul_pow, ← mul_assoc]
        gcongr
    _ < e * e ^ g := by gcongr
    _ ≤ (e + 1) ^ (g + 1) := by
        rw [← pow_succ']
        gcongr
        exact e.le_succ

theorem mvpoly_poly_eq_lem_854 : MvpolyPolyStruct322 := by
  classical
  intro σ ι S _ _ _ B Y L
  let l : Option (Option σ) → MvPolynomial ι ℂ := fun o => ∑ i, C (L (Pi.single i 1) o) * X i
  have hl : ∀ o, (l o).IsHomogeneous 1 := fun o =>
    IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ _
  have hL : ∀ p, (fun o => eval p (l o)) = L p := fun p => funext fun o => by
    conv_rhs => rw [pi_eq_sum_univ' p]
    simp [l, mul_comm]
  let T : MvPolynomial (Option (Option σ)) ℂ →ₗ[ℂ] (S × (σ → Fin (B ^ 2 * abelianHeightsDef_650 B + 1)) →
    ℂ) :=
    LinearMap.pi fun r => MvPowerSeries.coeff (Finsupp.equivFunOnFinite.symm fun j =>
      (r.2 j : ℕ)) ∘ₗ
      (aeval (Y.core_arithmetic_eq_lem_24118 r.1)).toLinearMap ∘ₗ (aeval l).toLinearMap
  obtain ⟨P, P0, hP, hT⟩ :=
    matrix_linear_exists_of_mvpoly_poly_lem_66 (e := B * (B ^ 2 * (B + 1) + 1) ^ B + 1) (D := abelianHeightsDef_650 B)
    (Nat.mul_le_mul_right _ (by simpa using Y.card_abs_ne_zero_lem_2))
    (by
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_option]
      exact matrix_linear_lt_lem_344 Y.card_abs_ne_zero_lem_2 Y.card_le_lem_416 (Nat.lt_succ_self _)) T
  refine ⟨P, P0, hP, fun p hp => ?_⟩
  have h := Y.artin_galois_eq_zero_of_mvpoly_poly_lem_94 (P := aeval l P) (k := abelianHeightsDef_650 B) (by simpa using hP.aeval l hl)
    (fun s d hd => by
      have := congrFun hT (s, fun j => ⟨d j, Nat.lt_succ_of_le ((Finsupp.le_degree j d).trans hd)⟩)
      simpa [T] using this) p hp
  rwa [← coe_aeval_eq_eval, RingHom.coe_coe, ← AlgHom.comp_apply, comp_aeval, ← RingHom.coe_coe,
    coe_aeval_eq_eval,
    show (fun o => aeval p (l o)) = L p from hL p] at h

end CombinatoricsGraphNs334

section

open ExplicitBounds.TorusFourierNs22
namespace CoreArithmeticNs2522

open Matrix CombinatoricsGraphNs334

theorem sum_eq_of_card_deg_lem {σ Λ : Type} [Fintype σ] {H : Set (σ → ℂ)} {A B : ℕ} {c : Λ → ℂ} {n : Λ →
    σ →₀ ℕ}
    (hc : ∀ l, CombinatoricsGraphNs712 (((n l).degree + 2) ^ A) (c l))
    (hn : ∀ d, ∃ s : Finset Λ, s.card ≤ (d.degree + 2) ^ B ∧ ∀ l, n l = d → l ∈ s)
    (hs : ∀ ξ ∈ H, Summable fun l => c l * sumDef_510 (n l) ξ) :
    CombinatoricsGraphNs868 H (A + B) fun ξ => ∑' l, c l * sumDef_510 (n l) ξ := by
  choose s hcard hmem using hn
  have hi : ∀ d, Function.Injective fun x : {l // n l = d} => (⟨x.1, hmem d x.1 x.2⟩ : s d) :=
    fun d x y h => Subtype.ext (congrArg (fun z : s d => z.1) h)
  have : ∀ d, Fintype {l // n l = d} := fun d => @Fintype.ofFinite _ (Finite.of_injective _ (hi d))
  refine ⟨fun d => ∑ x : {l // n l = d}, c x, fun ξ hξ => ?_, fun d => ?_⟩
  · refine ((Equiv.sigmaFiberEquiv n).hasSum_iff.2 (hs ξ hξ).hasSum).sigma fun d => ?_
    convert hasSum_fintype _ using 1
    change (∑ x : {l // n l = d}, c x) * _ = _
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => by simp [x.2]
  · refine (CombinatoricsGraphNs712.core_arithmetic_prop_lem_8 (n := (d.degree + 2) ^ A) fun x _ => by simpa [x.2] using hc x.1).mono ?_
    rw [pow_add, mul_comm]
    refine Nat.mul_le_mul_left _ (le_trans ?_ (hcard d))
    simpa using Fintype.card_le_of_injective _ (hi d)

section
variable {ν : Type} [Fintype ν] [DecidableEq ν]

noncomputable def combinatoricsGraphDef_18 (v : ν → ℤ) : Sym2 ν →₀ ℕ := Finsupp.equivFunOnFinite.symm
  (Sym2.lift ⟨fun i j => (v i + v j).natAbs ^ 2, fun i j => by simp only [add_comm]⟩)

omit [DecidableEq ν] in
private theorem deg_le_lem_66 (v : ν → ℤ) (i j : ν) :
    combinatoricsGraphDef_18 v s(i, j) = (v i + v j).natAbs ^ 2 := rfl

omit [DecidableEq ν] in
private theorem deg_sum_le_lem_6 (v : ν → ℤ) (i : ν) : (v i).natAbs ≤ (combinatoricsGraphDef_18 v).degree := by
  refine le_trans ?_ (Finsupp.le_degree s(i, i) _)
  rw [deg_le_lem_66]
  exact le_trans (by omega) (Nat.le_self_pow two_ne_zero _)

theorem sum_eq_lem_772 {M : ℕ} {x : ν → ℂ} {v : ν → ℤ} (h : ∀ i, M * x i = v i) (ξ : Sym2 ν → ℂ) :
    x ⬝ᵥ matrixSumDef M ξ *ᵥ x = ∑ s, combinatoricsGraphDef_18 v s * ξ s := by
  let a : ν × ν → ℂ :=
    fun p => v p.1 * v p.2 + v p.1 ^ 2 + if p.1 = p.2 then 2 * (v p.1 : ℂ) ^ 2 else 0
  have h1 : x ⬝ᵥ matrixSumDef M ξ *ᵥ x = ∑ p : ν × ν, a p * ξ s(p.1, p.2) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [matrixSumDef, mulVec, dotProduct, of_apply, a, mul_add, add_mul, Finset.sum_add_distrib,
      ite_mul, mul_ite,
      zero_mul, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← h, Finset.mul_sum,
        Finset.sum_mul]
    rw [add_assoc, add_comm (∑ k, (M * x i) ^ 2 * ξ s(i, k))]
    congr 2
    · exact funext fun j => by ring
    · ring
    · exact Finset.sum_congr rfl fun j _ => by ring
  rw [h1, ← Finset.sum_fiberwise Finset.univ fun p : ν × ν => s(p.1, p.2)]
  refine Finset.sum_congr rfl fun s _ => ?_
  induction s using Sym2.ind with
  | h i j =>
    have h2 : (Finset.univ.filter fun p : ν × ν => s(p.1, p.2) = s(i, j)) = {(i, j), (j, i)} := by
      ext p
      simp [Prod.ext_iff]
    have h3 : ((combinatoricsGraphDef_18 v s(i, j) : ℕ) : ℂ) = (v i + v j) ^ 2 := by
      rw [deg_le_lem_66, ← Int.cast_natCast, Nat.cast_pow, Int.natAbs_sq]
      push_cast
      rfl
    rw [h2, h3]
    obtain rfl | hij := eq_or_ne i j
    · simp only [Finset.insert_eq_of_mem (Finset.mem_singleton_self _), Finset.sum_singleton, a,
        ite_true]
      ring
    · rw [Finset.sum_pair fun e => hij (congrArg Prod.fst e)]
      simp only [a, ite_eq_right hij, ite_eq_right hij.symm, Sym2.eq_swap (a := j)]
      ring

omit [DecidableEq ν] in
theorem combinatorics_graph_eq_lem_3796 {M : ℕ} (b : CoreArithmeticStruct10 ν M) (l : ν → ℤ) :
    IsOfFinOrder (wittSubspaceDef_304 ((fun i => 2 * (l i : ℂ) + (matrixDef_680 b).1 i) ⬝ᵥ matrixDef_856
      (matrixDef_680 b).2)) := by
  rw [wittSubspaceDef_304, dotProduct, Finset.mul_sum, Complex.exp_sum]
  refine Finset.prod_induction _ _ (fun _ _ => IsOfFinOrder.mul) IsOfFinOrder.one fun i _ => ?_
  have h0 := (b.1 i).pos
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h0.ne'
  refine isOfFinOrder_iff_pow_eq_one.2 ⟨2 * M ^ 2, by positivity, ?_⟩
  rw [← Complex.exp_nat_mul, ← Complex.exp_int_mul_two_pi_mul_I ((2 * l i * M + (b.1 i : ℕ)) *
    (b.2 i : ℕ))]
  congr 1
  simp only [matrixDef_680, matrixDef_856]
  push_cast
  field_simp

end

theorem card_le_lem_1106 {g M : ℕ} (b : CoreArithmeticStruct10 (Fin g) M) (n : ℕ) : ∃ s : Finset (Fin g → ℤ),
    s.card ≤ (n + 2) ^ (2 * g) ∧ ∀ l, (∀ i, (M * l i + (b.1 i : ℕ) : ℤ).natAbs ≤ n) → l ∈ s := by
  refine ⟨Fintype.piFinset fun _ => Finset.Icc (-(n : ℤ)) n, ?_, fun l hl => ?_⟩
  · rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_mul,
      Int.card_Icc]
    refine Nat.pow_le_pow_left (Int.toNat_le.2 ?_) _
    push_cast
    nlinarith [Int.natCast_nonneg n]
  · refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 (abs_le.1 ?_)
    have h1 : |M * l i + (b.1 i : ℕ)| ≤ (n : ℤ) := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast hl i
    have h2 : ((b.1 i : ℕ) : ℤ) < M := by exact_mod_cast (b.1 i).2
    have h3 : (0 : ℤ) ≤ (b.1 i : ℕ) := Int.natCast_nonneg _
    refine le_trans ?_ h1
    rcases le_or_gt 0 (l i) with h | h
    · rw [abs_of_nonneg h]
      exact le_trans (by nlinarith) (le_abs_self _)
    · rw [abs_of_neg h]
      exact le_trans (by nlinarith) (neg_le_abs _)

theorem abs_sum_eq_lem_8 {g M A : ℕ} (b : CoreArithmeticStruct10 (Fin g) M) {p : (Fin g → ℤ) →
    ℤ} {w : (Fin g → ℤ) → ℂ}
    (hp : ∀ v n, (∀ i, (v i).natAbs ≤ n) → (p v).natAbs ≤ (n + 2) ^ A)
    (hw : ∀ (v : Fin g → ℤ) l, (∀ i, M * IsIdealCardAbsExistsPred (matrixDef_680 b) l i = v i) → w l = p v)
    (hs : ∀ Ω, ComplexAnalyticNs12 Ω → Summable fun l => w l * term Ω (matrixDef_680 b) l) :
    CombinatoricsGraphNs868 {ξ | ComplexAnalyticNs12 (matrixSumDef M ξ)} (A + 2 * g) fun ξ => ∑' l,
      w l * term (matrixSumDef M ξ) (matrixDef_680 b) l := by
  have hM : ∀ i : Fin g, (M : ℂ) ≠ 0 := fun i => Nat.cast_ne_zero.2 (b.1 i).pos.ne'
  let v : (Fin g → ℤ) → Fin g → ℤ := fun l i => M * l i + (b.1 i : ℕ)
  let c : (Fin g → ℤ) → ℂ :=
    fun l => p (v l) * wittSubspaceDef_304 ((fun i =>
    2 * (l i : ℂ) + (matrixDef_680 b).1 i) ⬝ᵥ matrixDef_856 (matrixDef_680 b).2)
  have core_arithmetic_eq_lem_15176 : ∀ l i, (M : ℂ) * IsIdealCardAbsExistsPred (matrixDef_680 b) l i = v l i := fun l i => by
    have := hM i
    simp only [IsIdealCardAbsExistsPred, matrixDef_680, v]
    push_cast
    field_simp
  have h_abs_hyp_36 : ∀ ξ l, w l * term (matrixSumDef M ξ) (matrixDef_680 b) l = c l * sumDef_510
    (combinatoricsGraphDef_18 (v l)) ξ := fun ξ l => by
    rw [hw _ l (core_arithmetic_eq_lem_15176 l), term, sum_eq_lem_772 (core_arithmetic_eq_lem_15176 l), sumDef_510, wittSubspaceDef_304, mul_add, Complex.exp_add]
    simp only [c, wittSubspaceDef_304]
    ring
  simp only [h_abs_hyp_36]
  refine sum_eq_of_card_deg_lem (fun l => ?_) (fun d => ?_) fun ξ hξ => ?_
  · refine ((CombinatoricsGraphNs712.combinatorics_graph_eq_lem_22 (p (v l))).mul (.combinatorics_graph_eq_lem_1572 (combinatorics_graph_eq_lem_3796 b l))).mono ?_
    exact (mul_one _).trans_le (hp _ _ (deg_sum_le_lem_6 (v l)))
  · obtain ⟨s, hs, hl⟩ := card_le_lem_1106 b d.degree
    exact ⟨s, hs, fun l e => hl l fun i => e ▸ deg_sum_le_lem_6 (v l) i⟩
  · simpa only [h_abs_hyp_36] using hs _ hξ

theorem combinatorics_graph_eq_lem_328 : IsAbsEqPred42 := by
  intro g M b j
  have key := abs_sum_eq_lem_8 (A := 2) b (p := fun v => j.elim 1 v)
    (w := fun l => j.elim 1 (fun _ => (M : ℂ)) * j.elim 1 (IsIdealCardAbsExistsPred (matrixDef_680 b) l))
      (fun v n h => ?_)
    (fun v l h => by cases j <;> simp [h]) fun Ω h => ?_
  · rw [add_comm] at key
    simpa only [mul_assoc, tsum_mul_left, ← sum_eq_lem_1990] using key
  · cases j with
    | none => exact Nat.one_le_pow _ _ (by omega)
    | some i => exact (h i).trans (by nlinarith)
  · simpa only [mul_assoc] using
      (norm_eq_lem_266 h.2 (matrixDef_680 b) j).of_norm.mul_left (j.elim 1 fun _ =>
        (M : ℂ))

end CoreArithmeticNs2522

end
