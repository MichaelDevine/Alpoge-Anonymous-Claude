module
public import Proofs.Galois.GaloisNumberFieldValuationLe2
public import Proofs.NumberField.NumberFieldValuationIdealEq5

@[expose] public section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10678.Loc.NumberFieldPolyNs3
open Polynomial NumberField IsDedekindDomain aux_sym_5167.aux_sym_10678.Core

variable {L : Type} [Field L] [NumberField L] {w : aux_sym_7730 L} {q : ℕ}

def AuxNs4527 (w : aux_sym_7730 L) (q : ℕ) (N : ℤ) (y : L) : Prop := w.valuation L (q : L) ^ N ≤ w.valuation L y

theorem aux_le_lem_2801 (hq : Over w q) {M N : ℤ} (h : M ≤ N) : w.valuation L (q : L) ^ N ≤ w.valuation L (q : L) ^ M :=
  aux_le_lem_4162 (aux_ne_zero_lem_513 hq) (aux_lt_lem_1058 hq).le h

theorem AuxNs4527.mono (hq : Over w q) {M N : ℤ} (h : M ≤ N) {y : L} (hy : AuxNs4527 w q M y) : AuxNs4527 w q N y :=
  (aux_le_lem_2801 hq h).trans hy

theorem AuxNs4527.aux_sym_356 (hq : Over w q) {N : ℤ} {y : L} (hy : AuxNs4527 w q N y) : y ≠ 0 := by
  rintro rfl
  rw [AuxNs4527, map_zero, le_zero_iff] at hy
  exact zpow_ne_zero _ (aux_ne_zero_lem_513 hq) hy

theorem AuxNs4527.mul (hq : Over w q) {M N : ℤ} {x y : L} (hx : AuxNs4527 w q M x) (hy : AuxNs4527 w q N y) :
    AuxNs4527 w q (M + N) (x * y) := by
  rw [AuxNs4527, zpow_add₀ (aux_ne_zero_lem_513 hq), map_mul]
  exact mul_le_mul' hx hy

theorem aux_le_lem_8449 (hq : Over w q) {K M N : ℤ} {e x c d : L} (h : x * c = d) (hc : AuxNs4527 w q K c)
    (hd : aux_sym_10637 w q M d) (he : aux_sym_10637 w q N e) (hK : K ≤ N + M) : w.valuation L (e * x) ≤ 1 := by
  refine aux_le_lem_7096 w (hc.aux_sym_356 hq) h ?_
  rw [← map_mul]
  exact (aux_iff_lem_29.1 ((he.mul hq hd).mono hq hK)).trans hc

theorem aux_le_lem_3691 (hq : Over w q) {M N : ℤ} {e x : L} (he : aux_sym_10637 w q N e) (hx : aux_sym_10637 w q M x) (h : 0 ≤ N + M) :
    w.valuation L (e * x) ≤ 1 :=
  aux_iff_lem_68.1 ((he.mul hq hx).mono hq h)

theorem aux_lem_15647 {η ζ A : Type} {E : ζ → Type} [Fintype η] [Fintype ζ] [Fintype A] [∀ i, Fintype (E i)]
    [∀ i, DecidableEq (E i)] (T : aux_sym_2427 L η ζ A E) (hq : Over w q) {k₁ k₂ a B G N : ℕ} {m : ℤ} (hT : T.AuxNs149 k₁ k₂)
    (aux_sym_3679 : A → Prop) (aux_sym_827 : ∀ i, E i → Prop) (h_step_42453 : ∀ i x, aux_sym_3679 x → aux_sym_827 i (T.s i x))
    (hN : G + 2 * B + 1 ≤ N) (hm : m ≤ B) (h_step_7003 : ∀ i σ, aux_sym_10637 w q 0 (T.aux_sym_5344 i σ))
    (h_step_20194 : ∀ i σ, (aux_sym_827 i σ → w.valuation L (T.ep' i σ) = 1) ∧
      (¬ aux_sym_827 i σ → w.valuation L (T.ep' i σ) = w.valuation L (q : L) ^ (B + 1)))
    (hz : ∀ i σ, (aux_sym_827 i σ → aux_sym_10637 w q 0 (T.z i σ)) ∧ aux_sym_10637 w q (-B) (T.z i σ))
    (hg : ∀ i σ, (aux_sym_827 i σ → AuxNs4527 w q a (T.g' i σ)) ∧ AuxNs4527 w q G (T.g' i σ))
    (hep : ∀ x, aux_sym_10637 w q 0 (T.aux_sym_2 x) ∧ (¬ aux_sym_3679 x → aux_sym_10637 w q N (T.aux_sym_2 x)))
    (hy : ∀ j x, (aux_sym_3679 x → aux_sym_10637 w q 0 (T.y j x)) ∧ aux_sym_10637 w q (-B) (T.y j x))
    (hbe : ∀ x, (aux_sym_3679 x → aux_sym_10637 w q m (T.be x)) ∧ aux_sym_10637 w q (-B) (T.be x))
    (hvp : aux_sym_10637 w q a T.vp) (hβ : AuxNs4527 w q m (T.β * T.vp ^ (k₁ + 1))) (hsum : AuxNs4527 w q a (∑ x, T.aux_sym_2 x ^ k₂)) :
    ∀ t ∈ T.aux_sym_4531, aux_sym_10637 w q 0 t := by
  have one : aux_sym_10637 w q 0 1 := aux_iff_lem_68.2 (map_one _).le
  have aux_sym_3399 : ∀ i σ, ¬ aux_sym_827 i σ → aux_sym_10637 w q (B + 1 : ℕ) (T.ep' i σ) := fun i σ h =>
    aux_iff_lem_29.2 (by rw [(h_step_20194 i σ).2 h, zpow_natCast])
  have unit : ∀ i σ, aux_sym_827 i σ → AuxNs4527 w q 0 (T.ep' i σ) := fun i σ h => by rw [AuxNs4527, (h_step_20194 i σ).1 h, zpow_zero]
  have upper : ∀ i σ, AuxNs4527 w q (B + 1 : ℕ) (T.ep' i σ) := fun i σ => by
    by_cases h : aux_sym_827 i σ
    · exact (unit i σ h).mono hq (by positivity)
    · rw [AuxNs4527, (h_step_20194 i σ).2 h, zpow_natCast]
  refine fun t ht => aux_iff_lem_68.2 (T.aux_lem_15647 w (fun i σ => aux_iff_lem_68.1 (h_step_7003 i σ)) (fun i σ => ?_)
    (fun i σ => ?_) (fun j x => ?_) ?_ t ht)
  · by_cases h : aux_sym_827 i σ
    · exact ((h_step_20194 i σ).1 h).le
    · exact aux_iff_lem_68.1 ((aux_sym_3399 i σ h).mono hq (by positivity))
  · by_cases h : aux_sym_827 i σ
    · exact aux_le_lem_3691 hq (aux_iff_lem_68.2 ((h_step_20194 i σ).1 h).le) ((hz i σ).1 h) le_rfl
    · exact aux_le_lem_3691 hq (aux_sym_3399 i σ h) (hz i σ).2 (by omega)
  · have h_step_22354 : T.aux_sym_7971 x * (T.β * T.vp ^ (k₁ + 1)) = T.be x := by rw [← mul_assoc, hT.2.1]
    rcases j with j | j | ⟨j, i⟩
    · fin_cases j
      · exact aux_le_lem_3691 hq (hep x).1 one le_rfl
      · exact aux_le_lem_3691 hq (hep x).1 hvp (by omega)
      · by_cases h : aux_sym_3679 x
        · exact aux_le_lem_8449 hq h_step_22354 hβ ((hbe x).1 h) (hep x).1            (by omega)
        · exact aux_le_lem_8449 hq h_step_22354 hβ (hbe x).2 ((hep x).2               h) (by omega)
    · by_cases h : aux_sym_3679 x
      · exact aux_le_lem_3691 hq (hep x).1 ((hy j x).1 h) le_rfl
      · exact aux_le_lem_3691 hq ((hep x).2 h) (hy j x).2 (by omega)
    · fin_cases j
      · exact aux_le_lem_3691 hq (hep x).1 (h_step_7003 _ _) le_rfl
      · by_cases h : aux_sym_3679 x
        · exact aux_le_lem_8449 hq (hT.1 i x).1 ((hg _ _).1 (h_step_42453             i x h)) hvp (hep x).1 (by omega)
        · exact aux_le_lem_8449 hq (hT.1 i x).1 (hg _ _).2 hvp                   ((hep x).2 h) (by omega)
      · by_cases h : aux_sym_3679 x
        · exact aux_le_lem_8449 hq (hT.1 i x).2 ((unit _ _ (h_step_42453              i x h)).mul hq ((hg _ _).1 (h_step_42453 i x h))) hvp
            (hep x).1 (by omega)
        · exact aux_le_lem_8449 hq (hT.1 i x).2 ((upper _ _).mul                 hq (hg _ _).2) hvp ((hep x).2 h) (by omega)
  · simpa using aux_le_lem_8449 hq hT.2.2 hsum hvp one (by omega)

theorem sum_of_card_lem_5 (hq : Over w q) {A : Type} [Fintype A] (e : A → L) (aux_sym_3679 : A → Prop) {a₀ : A} (h₀ : aux_sym_3679 a₀)
    {δ a N k : ℕ} (hA : Fintype.card A ≤ δ) (hN : δ < N) (ha : δ ≤ a ∨ δ < q) (hk : 0 < k)
    (he : ∀ x, aux_sym_10637 w q 0 (e x) ∧ (aux_sym_3679 x → aux_sym_10637 w q N (e x - 1)) ∧ (¬ aux_sym_3679 x → aux_sym_10637 w q N (e x))) :
    AuxNs4527 w q a (∑ x, e x ^ k) := by
  classical
  set c := (Finset.univ.filter aux_sym_3679).card with hc
  have hc0 : 0 < c := Finset.card_pos.2 ⟨a₀, by simpa using h₀⟩
  have h_step_9115 : c ≤ δ := (Finset.card_filter_le _ _).trans hA
  have hdvd : q ^ padicValNat q c ≤ c := Nat.le_of_dvd hc0 pow_padicValNat_dvd
  have aux_sym_6589 : padicValNat q c < c := (Nat.lt_pow_self hq.1.one_lt).trans_le hdvd
  have hva : padicValNat q c ≤ a := by
    rcases ha with ha | ha
    · omega
    · by_contra h
      have := Nat.le_self_pow (n := padicValNat q c) (by omega) q
      omega
  have aux_sym_1515 : AuxNs4527 w q (padicValNat q c) (c : L) := by
    rw [AuxNs4527, aux_eq_lem_11140 hq hc0.ne', zpow_natCast]
  have h_step_12352 : aux_sym_10637 w q N (∑ x, (e x ^ k - if aux_sym_3679 x then 1 else 0)) := aux_sym_10637.aux_sym_39 _ _ fun x _ => by
    split_ifs with h
    · exact aux_sym_10637.aux_lem_227 hq (he x).1 ((he x).2.1 h) k
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      have hp : aux_sym_10637 w q 0 (e x ^ k) := aux_iff_lem_68.2 (by
        rw [map_pow]
        exact pow_le_one' (aux_iff_lem_68.1 (he x).1) k)
      simpa [pow_succ] using hp.mul hq ((he x).2.2 h)
  have hsum : ∑ x, e x ^ k = (c : L) + ∑ x, (e x ^ k - if aux_sym_3679 x then 1 else 0) := by
    rw [Finset.sum_sub_distrib, Finset.sum_boole, hc]
    ring
  rw [AuxNs4527, hsum, aux_eq_lem_1291 hq (by omega) aux_sym_1515 h_step_12352]
  exact aux_sym_1515.mono hq (by omega)

theorem aeval_of_poly_lem_5 {ι : Type} (Φ : AuxNs473 L ι) {i : ι} (h : Φ.aux_sym_7087 w i) {N : ℤ} (P : ℚ[X]) (D : ℚ)
    (h₀ : aux_sym_10637 w q N (aeval (Φ.ρ Φ.i₀) P / (D : L))) : aux_sym_10637 w q N (aeval (Φ.ρ i) P / (D : L)) := by
  obtain ⟨γ, hγ, hi⟩ := h
  rw [← hi, aeval_eq_of_poly_alg_hom_lem_2, ← eq_of_alg_hom_lem_20]
  exact (aux_sym_10637.map hγ).2 h₀

theorem aeval_of_poly_lem_2 {ι : Type} (Φ : AuxNs473 L ι) {i j : ι} (h : Φ.aux_sym_7087 w i) (hj : j ≠ i) {N : ℤ} (P : ℚ[X])
    (h₀ : ∀ i, i ≠ Φ.i₀ → AuxNs4527 w q N (aeval (Φ.ρ Φ.i₀) P - aeval (Φ.ρ i) P)) :
    AuxNs4527 w q N (aeval (Φ.ρ i) P - aeval (Φ.ρ j) P) := by
  obtain ⟨γ, hγ, hi⟩ := h
  obtain ⟨l, hl⟩ := Φ.aux_sym_472 γ.symm j
  have hl' : γ (Φ.ρ l) = Φ.ρ j := by rw [← hl, AlgEquiv.apply_symm_apply]
  have aux_sym_8036 : l ≠ Φ.i₀ := fun e => hj (Φ.inj (by rw [← hl', e, hi]))
  rw [AuxNs4527, ← hi, ← hl', aeval_eq_of_poly_alg_hom_lem_2, aeval_eq_of_poly_alg_hom_lem_2, ← map_sub, hγ]
  exact h₀ l aux_sym_8036

theorem finset_prod_mem_of_card_lem (hq : Over w q) {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → L) (i : ι) {K δ G : ℕ}
    (hδ : Fintype.card ι ≤ δ) (hG : δ * K ≤ G) (h : ∀ j, j ≠ i → AuxNs4527 w q K (f j)) :
    AuxNs4527 w q G (∏ j ∈ Finset.univ.erase i, f j) := by
  refine AuxNs4527.mono hq ?_ (card_prod_le_of_finset_lem_6 w _ f _ K fun j hj => h j (Finset.ne_of_mem_erase hj))
  have : K * (Finset.univ.erase i).card ≤ G :=
    (Nat.mul_le_mul_left K (Finset.card_erase_le.trans hδ)).trans (mul_comm δ K ▸ hG)
  exact_mod_cast this

theorem alg_hom_eq_of_prime_finset_lem {Ps : Finset ℕ} (hs : ∀ q ∈ Ps, q.Prime) (n : ℕ → ℤ) (hq : Over w q) (hP : q ∈ Ps) :
    w.valuation L (algebraMap ℚ L (auxDef_1093 Ps n)) = w.valuation L (q : L) ^ n q := by
  rw [eq_ratCast, aux_eq_lem_5866 hq (ne_zero_of_finset_lem_15 (fun q hq => (hs q hq).ne_zero) n),
    eq_of_prime_finset_lem_6 hs n hP]

theorem log_sum_le_of_finset_lem_36 {Ps : Finset ℕ} {B : ℕ → ℕ} {f : ℕ → ℝ} {K : ℝ} (h : ∀ q ∈ Ps, f q ≤ K * (B q + 1)) :
    ∑ q ∈ Ps, f q * Real.log q ≤ K * ∑ q ∈ Ps, (B q + 1) * Real.log q := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun q hq => by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h q hq) (Real.log_natCast_nonneg q)

theorem coeff_sum_le_of_poly_lem_3 {Ps : Finset ℕ} {B N : ℕ → ℕ} {δ c : ℕ} (k₁ : ℕ) (hc : c ≤ δ)
    (hN : ∀ q, N q ≤ auxDef_11393 δ (B q)) {b : ℚ[X]}
    (hb : aux_sym_4554 b (∑ q ∈ Ps, ((N q : ℝ) + 4 * c * B q) * Real.log q + 2 * c + 2)) (k : ℕ) :
    Height.logHeight₁ (b.coeff k) ≤ auxDef_4294 δ k₁ * (1 + ∑ q ∈ Ps, (B q + 1) * Real.log q) := by
  have h1 := log_sum_le_of_finset_lem_36 (Ps := Ps) (B := B) (f := fun q => (N q : ℝ) + 4 * c * B q)
    (K := (8 * (δ + 1) ^ 5 : ℕ)) fun q _ => by
      have : N q + 4 * c * B q ≤ 8 * (δ + 1) ^ 5 * (B q + 1) :=
        (Nat.add_le_add (hN q) (by gcongr)).trans (aux_le_lem_7626 δ (B q))
      exact_mod_cast this
  have h2 : 2 * c + 2 ≤ 8 * (δ + 1) ^ 5 := by
    have := Nat.le_self_pow (n := 5) (by norm_num) (δ + 1)
    omega
  have h3 : 2 * (8 * (δ + 1) ^ 5) ≤ auxDef_4294 δ k₁ := by
    rw [auxDef_4294]
    nlinarith [Nat.zero_le ((δ + 1) ^ 5 * k₁), Nat.zero_le ((δ + 1) ^ 5)]
  have h2' : (2 * c + 2 : ℝ) ≤ (8 * (δ + 1) ^ 5 : ℕ) := by exact_mod_cast h2
  have h_step_54981 : (2 * (8 * (δ + 1) ^ 5 : ℕ) : ℝ) ≤ auxDef_4294 δ k₁ := by exact_mod_cast h3
  have h4 : 0 ≤ 1 + ∑ q ∈ Ps, ((B q : ℝ) + 1) * Real.log q := by positivity
  have h5 := mul_le_mul_of_nonneg_right h_step_54981 h4
  linarith [coeff_le_of_poly_lem_16 hb k]

theorem log_sum_le_of_prime_lem_8 {Ps : Finset ℕ} (hs : ∀ q ∈ Ps, q.Prime) {B : ℕ → ℕ} {n : ℕ → ℤ} {K : ℕ}
    (h : ∀ q ∈ Ps, |n q| ≤ K * (B q + 1)) :
    Height.logHeight₁ (auxDef_1093 Ps n) ≤ K * (1 + ∑ q ∈ Ps, (B q + 1) * Real.log q) := by
  have h1 := log_sum_le_of_finset_lem_36 (Ps := Ps) (B := B) (f := fun q => |(n q : ℝ)|) (K := K) fun q hq => by
    exact_mod_cast h q hq
  linarith [log_sum_le_of_finset_lem_10 (fun q hq => (hs q hq).ne_zero) n, Nat.cast_nonneg (α := ℝ) K]

theorem aux_le_lem_790 (δ k₁ : ℕ) (aux_sym_6848 : Bool) : aux_sym_905 δ aux_sym_6848 * (k₁ + 1) + 1 ≤ auxDef_4294 δ k₁ := by
  have h1 : aux_sym_905 δ aux_sym_6848 ≤ (δ + 1) ^ 5 := by
    rw [aux_sym_905, pow_succ' _ 4]
    split_ifs
    exacts [Nat.mul_le_mul_right _ (Nat.le_succ δ), Nat.zero_le _]
  have h2 : 0 < (δ + 1) ^ 5 := by positivity
  rw [auxDef_4294]
  nlinarith [Nat.mul_le_mul_right (k₁ + 1) h1, Nat.zero_le ((δ + 1) ^ 5 * k₁)]

end aux_sym_5167.aux_sym_10678.Loc.NumberFieldPolyNs3

open Polynomial NumberField aux_sym_5167.aux_sym_10678.Core aux_sym_5167.aux_sym_10678.Loc.NumberFieldPolyNs3 in
theorem aux_sym_5167.aux_sym_10678.Loc.aux_lem_10035 : aux_sym_5167.aux_sym_10678.Loc.auxDef_6882 := by
  intro _ _ _ _ h_step_37007 h_step_7988 h_step_45705 h_step_35960 δ k₁ k₂ hk₂
  refine ⟨auxDef_4294 δ k₁, ?_⟩
  intro L η ζ A E _ _ _ _ _ _ _ _ 𝒞 S a₀ aux_sym_6848 Ps w B hn hA hE hD v h
  have hδ : 0 < δ := (Fintype.card_pos_iff.2 ⟨a₀⟩).trans_le hA
  have hs : ∀ q ∈ Ps, q.Prime := fun q hq => (h q hq).1.1
  have hDL : algebraMap ℚ L 𝒞.D ≠ 0 := (_root_.map_ne_zero _).2 hD
  obtain ⟨C₀, hC, hC₁, hC₂⟩ : ∃ C₀ : ℕ, (C₀ = (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 4 ∨ C₀ = 0 ∧ aux_sym_6848 = false) ∧
      C₀ ≤ (δ + 1) ^ 4 ∧ δ * C₀ ≤ aux_sym_905 δ aux_sym_6848 := by
    cases aux_sym_6848
    · exact ⟨0, Or.inr ⟨rfl, rfl⟩, Nat.zero_le _, Nat.zero_le _⟩
    · exact ⟨_, Or.inl rfl, by gcongr, by rw [aux_sym_905, if_pos rfl]; gcongr⟩
  have ha : ∀ q ∈ Ps, δ ≤ aux_sym_905 δ aux_sym_6848 ∨ δ < q := fun q hq => by
    rcases Bool.eq_false_or_eq_true aux_sym_6848 with hc | hc
    · exact Or.inl (by rw [aux_sym_905, if_pos hc]; exact Nat.le_mul_of_pos_right _ (by positivity))
    · exact Or.inr ((h q hq).2.2.2.2.2.2.2.2 hc).1
  have hsep : ∀ i q, C₀ + 1 + Fintype.card (E i) ^ 2 * (2 * B q + 1) ≤ auxDef_13810 δ (B q) := fun i q => by
    have := hE i
    rw [auxDef_13810]
    gcongr
  choose θ h_step_44774 h_step_10994 _ h_step_20762 hθ using fun i => poly_log_ne_zero_of_alg_hom_lem h_step_7988 h_step_37007 h_step_35960 (S.auxDef_11414 i (S.s i a₀)) Ps w B
    (fun _ => C₀) fun q hq => ⟨(h q hq).1, (h q hq).2.2.1 i, hC.imp_right fun hc =>
      ⟨hc.1, hn.trans_lt ((h q hq).2.2.2.2.2.2.2.2 hc.2).1, ((h q hq).2.2.2.2.2.2.2.2 hc.2).2 i⟩⟩
  choose e' hed h_step_47748 he0 aux_sym_7719 using fun i => poly_log_ne_zero_of_finset_lem h_step_45705 h_step_35960 (S.auxDef_11414 i (S.s i a₀)) Ps w B
    fun q hq => ⟨(h q hq).1, (h q hq).2.2.1 i⟩
  have psum := fun (e : ℚ[X]) q hq => sum_of_card_lem_5 (h q hq).1 (fun a => aeval (S.Θ a) e)
    ((S.auxDef_3160 a₀).aux_sym_7087 (w q)) (a₀ := a₀) ⟨AlgEquiv.refl, fun _ => rfl, rfl⟩ (N := auxDef_11393 δ (B q)) hA
    (by rw [auxDef_11393]; omega) (ha q hq) hk₂
  obtain ⟨e, hd, hh, aux_sym_8036, he⟩ : ∃ e : ℚ[X], e.degree < δ ∧
      (∀ k, Height.logHeight₁ (e.coeff k) ≤ auxDef_4294 δ k₁ * (1 + ∑ q ∈ Ps, (B q + 1) * Real.log q)) ∧
      ∑ a, aeval (S.Θ a) e ^ k₂ ≠ 0 ∧ ∀ q ∈ Ps, ∀ a, aux_sym_10637 (w q) q 0 (aeval (S.Θ a) e) ∧
        ((S.auxDef_3160 a₀).aux_sym_7087 (w q) a → aux_sym_10637 (w q) q (auxDef_11393 δ (B q)) (aeval (S.Θ a) e - 1)) ∧
        (¬ (S.auxDef_3160 a₀).aux_sym_7087 (w q) a → aux_sym_10637 (w q) q (auxDef_11393 δ (B q)) (aeval (S.Θ a) e)) := by
    rcases Ps.eq_empty_or_nonempty with hP | ⟨q, hq⟩
    · refine ⟨1, by rw [degree_one]; exact_mod_cast hδ, fun k => ?_, ?_, by simp [hP]⟩
      · rw [coeff_one, hP]
        split_ifs <;> simp
      · simpa using (Fintype.card_pos_iff.2 ⟨a₀⟩).ne'
    · obtain ⟨e, hd, hh, he⟩ := poly_log_lt_of_finset_lem h_step_45705 h_step_35960 (S.auxDef_3160 a₀) Ps w B (fun q => auxDef_11393 δ (B q))
        fun q hq => ⟨(h q hq).1, (h q hq).2.1⟩
      exact ⟨e, hd.trans_le (by exact_mod_cast hA), coeff_sum_le_of_poly_lem_3 k₁ hA (fun _ => le_rfl) hh,
        (psum e q hq (he q hq)).aux_sym_356 (h q hq).1, he⟩
  let m : ℕ → ℤ := fun q => ⌊aux_sym_7136 (w q) q (v 𝒞.be (S.Θ a₀))⌋
  have hm : ∀ q ∈ Ps, aux_sym_10637 (w q) q (m q) (v 𝒞.be (S.Θ a₀)) ∧ -(B q : ℤ) ≤ m q ∧ m q ≤ B q := fun q hq => by
    have h1 : AuxNs4527 (w q) q (B q) (v 𝒞.be (S.Θ a₀)) := by
      rw [AuxNs4527, zpow_natCast, ← map_pow]
      exact (h q hq).2.2.2.2.2.2.2.1
    have h2 := aux_le_lem_10319 (h q hq).1 (h1.aux_sym_356 (h q hq).1)
    refine ⟨aux_iff_lem_29.2 h2, aux_le_lem_3753 (h q hq).1 (h1.aux_sym_356 (h q hq).1) ((h q hq).2.2.2.1 a₀).1, ?_⟩
    by_contra hlt
    exact (aux_lt_lem_461 (aux_ne_zero_lem_513 (h q hq).1) (aux_lt_lem_1058 (h q hq).1)
      (not_le.1 hlt)).not_ge (le_trans h1 h2)
  have hK : (aux_sym_905 δ aux_sym_6848 : ℤ) * (k₁ + 1) + 1 ≤ auxDef_4294 δ k₁ := by exact_mod_cast aux_le_lem_790 δ k₁ aux_sym_6848
  have ha0 : (0 : ℤ) ≤ aux_sym_905 δ aux_sym_6848 := Int.natCast_nonneg _
  have hak : (0 : ℤ) ≤ aux_sym_905 δ aux_sym_6848 * k₁ := by positivity
  have h_step_41356 : ∀ q, (B q : ℤ) ≤ auxDef_4294 δ k₁ * B q := fun q =>
    le_mul_of_one_le_left (Int.natCast_nonneg _) (by linarith)
  have hP0 := fun n => (_root_.map_ne_zero (algebraMap ℚ L)).2 (ne_zero_of_finset_lem_15 (fun q hq => (hs q hq).ne_zero) n)
  refine ⟨θ, e', e, auxDef_1093 Ps fun _ => aux_sym_905 δ aux_sym_6848, auxDef_1093 Ps fun q => m q - aux_sym_905 δ aux_sym_6848 * (k₁ + 1),
    ⟨?_, log_sum_le_of_prime_lem_8 hs fun q _ => ?_, log_sum_le_of_prime_lem_8 hs fun q hq => ?_⟩,
    ⟨hDL, hP0 _, hP0 _, h_step_20762, he0, aux_sym_8036⟩, fun q hq => ⟨fun T hF hT => ?_, ?_⟩⟩
  · rintro a ((⟨i, rfl⟩ | ⟨i, rfl⟩) | rfl)
    · exact ⟨(h_step_44774 i).trans_le (by exact_mod_cast hE i), coeff_sum_le_of_poly_lem_3 k₁ (hE i) (fun q => (hsep i q).trans (by
        have := Nat.le_mul_of_pos_left (auxDef_13810 δ (B q)) hδ
        rw [auxDef_11393]
        omega)) (h_step_10994 i)⟩
    · exact ⟨(hed i).trans_le (by exact_mod_cast hE i), coeff_sum_le_of_poly_lem_3 k₁ (hE i) (fun q => by
        rw [auxDef_11393]
        omega) (h_step_47748 i)⟩
    · exact ⟨hd, hh⟩
  · rw [abs_of_nonneg ha0]
    linarith [h_step_41356 q, Int.natCast_nonneg (B q)]
  · obtain ⟨-, h1, h2⟩ := hm q hq
    rw [abs_le]
    constructor <;> linarith [h_step_41356 q]
  · obtain ⟨hq', -, -, hb, h_step_45611, hy₀, hz₀, -⟩ := h q hq
    obtain ⟨f₁, f₂, f₃, f₄, f₅⟩ := hF
    have div : ∀ {x y : L}, algebraMap ℚ L 𝒞.D * x = y → x = y / (𝒞.D : L) := fun hxy => by
      rw [← hxy, ← eq_ratCast (algebraMap ℚ L), mul_div_cancel_left₀ _ hDL]
    have h_step_17984 : ∀ i σ, T.aux_sym_5344 i σ = aeval (S.ρ i σ) (θ i) := fun i σ => (f₄ i σ).1
    have h_step_50844 : ∀ i σ, T.ep' i σ = aeval (S.ρ i σ) (e' i) := fun i σ => (f₄ i σ).2.1
    have aux_sym_3994 : ∀ i σ, T.z i σ = v (𝒞.aux_sym_5578 i) (S.ρ i σ) := fun i σ => div (f₄ i σ).2.2
    have h_step_22775 : ∀ a, T.aux_sym_2 a = aeval (S.Θ a) e := fun a => (f₅ a).1
    have h_step_39200 : ∀ a, T.be a = v 𝒞.be (S.Θ a) := fun a => div (f₅ a).2.1
    have aux_sym_5223 : ∀ j a, T.y j a = v (𝒞.y j) (S.Θ a) := fun j a => div ((f₅ a).2.2 j)
    have aux_sym_10826 : (w q).valuation L T.vp = (w q).valuation L (q : L) ^ (aux_sym_905 δ aux_sym_6848 : ℤ) :=
      f₂ ▸ alg_hom_eq_of_prime_finset_lem hs _ hq' hq
    have eβ : (w q).valuation L T.β = (w q).valuation L (q : L) ^ (m q - aux_sym_905 δ aux_sym_6848 * (k₁ + 1)) :=
      f₃ ▸ alg_hom_eq_of_prime_finset_lem hs _ hq' hq
    refine aux_lem_15647 T hq' hT (a := aux_sym_905 δ aux_sym_6848) (B := B q) (G := δ * auxDef_13810 δ (B q))
      (N := auxDef_11393 δ (B q)) (m := m q) ((S.auxDef_3160 a₀).aux_sym_7087 (w q)) (fun i => (S.auxDef_11414 i (S.s i a₀)).aux_sym_7087 (w q))
      (fun i a ha => by rw [f₁]; exact S.aux_lem_24303 ha i) (by rw [auxDef_11393]; omega) (hm q hq).2.2
      (fun i σ => h_step_17984 i σ ▸ (hθ i q hq).1 σ) (fun i σ => h_step_50844 i σ ▸ aux_sym_7719 i q hq σ)
      (fun i σ => aux_sym_3994 i σ ▸ ⟨fun hn => aeval_of_poly_lem_5 _ hn _ _ (hz₀ i), h_step_45611 i σ⟩) (fun i σ => ⟨fun hn => ?_, ?_⟩)
      (fun a => h_step_22775 a ▸ ⟨(he q hq a).1, (he q hq a).2.2⟩)
      (fun j a => aux_sym_5223 j a ▸ ⟨fun hn => aeval_of_poly_lem_5 _ hn _ _ (hy₀ j), (hb a).2 j⟩)
      (fun a => h_step_39200 a ▸ ⟨fun hn => aeval_of_poly_lem_5 _ hn _ _ (hm q hq).1, (hb a).1⟩) (aux_iff_lem_29.2 aux_sym_10826.le) ?_ ?_
    · refine finset_prod_mem_of_card_lem hq' _ σ (hE i) hC₂ fun j hj => ?_
      rw [h_step_17984, h_step_17984]
      exact aeval_of_poly_lem_2 _ hn hj _ (hθ i q hq).2.2
    · refine finset_prod_mem_of_card_lem hq' _ σ (hE i) (Nat.mul_le_mul_left δ (hsep i q)) fun j hj => ?_
      rw [h_step_17984, h_step_17984]
      exact (not_le.1 (mt aux_iff_lem_29.2 ((hθ i q hq).2.1 σ j hj.symm))).le
    · rw [AuxNs4527, map_mul, map_pow, aux_sym_10826, eβ, ← zpow_natCast, ← zpow_mul,
        ← zpow_add₀ (aux_ne_zero_lem_513 hq')]
      exact aux_le_lem_2801 hq' (by push_cast; omega)
    · simp only [h_step_22775]
      exact psum e q hq (he q hq)
  · rw [eq_of_prime_finset_lem_6 hs _ hq]
    push_cast
    linarith [Int.sub_one_lt_floor (aux_sym_7136 (w q) q (v 𝒞.be (S.Θ a₀)))]
