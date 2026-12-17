module
public import Proofs.MvPolynomial.MvpolyDetDerivLe
public import Proofs.IntermediateField.IntermediateFieldDerivationMatrixMem3
public import Proofs.IntermediateField.IntermediateFieldValuationMatrixNeZero3
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationMem3

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs5494
open aux_sym_4157 MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_956 aux_sym_5167.AuxNs416 aux_sym_5167.aux_sym_6159
open aux_sym_5167.AuxNs890.aux_sym_7242 aux_sym_5167.AuxNs416.AuxNs4368.AuxNs5093

namespace AuxNs3417

theorem of_mvpoly_lem_282 {σ : Type} {p : MvPolynomial σ ℤ} {m : σ →₀ ℕ}
    (hm : p = monomial m 1) {g : ℕ} (hg : p.totalDegree ≤ g) : aux_sym_388 g p := by
  classical
  refine ⟨hg, ?_⟩
  rw [hm, support_monomial, if_neg one_ne_zero, Finset.sum_singleton, coeff_monomial, if_pos rfl,
    Int.natAbs_one]
  exact Nat.one_le_two_pow

theorem mvpoly_lem_226 {σ : Type} (i : σ) {g : ℕ} (hg : 1 ≤ g) : aux_sym_388 g (X i : MvPolynomial σ ℤ) :=
  of_mvpoly_lem_282 (p := X i) rfl (by rw [totalDegree_X]; exact hg)

theorem aux_sym_413 {σ : Type} {g : ℕ} : aux_sym_388 g (1 : MvPolynomial σ ℤ) :=
  of_mvpoly_lem_282 (p := 1) (m := 0) (by rw [← C_1, C_apply]) (by rw [totalDegree_one]; exact Nat.zero_le _)

theorem mvpoly_prod_mem_of_finset_lem {ι σ : Type} (s : Finset ι) (f : ι → σ) (e : ℕ) {g : ℕ}
    (hg : s.card * e ≤ g) : aux_sym_388 g (∏ c ∈ s, (X (f c) : MvPolynomial σ ℤ) ^ e) := by
  refine of_mvpoly_lem_282 (m := ∑ c ∈ s, Finsupp.single (f c) e) ?_ ?_
  · rw [monomial_sum_one]
    exact Finset.prod_congr rfl fun c _ => X_pow_eq_monomial
  · refine (totalDegree_finset_prod _ _).trans ?_
    simp only [totalDegree_X_pow, Finset.sum_const, smul_eq_mul]
    exact hg

section
variable {M : Type} [Field M] [CharZero M] {n : ℕ}

theorem prod_eq_of_derivation_lem_8 (d : Fin n → Derivation ℚ M M) (w : Fin n → M) :
    AuxNs5957.aux_sym_10671 d w = aux_sym_211 d w * ∏ i, (w i)⁻¹ := by
  have h : (Matrix.of fun i j => d j (w i) / w i) =
      Matrix.diagonal (fun i => (w i)⁻¹) * Matrix.of fun i j => d j (w i) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.diagonal_mul, div_eq_inv_mul]
  simp only [AuxNs5957.aux_sym_10671, aux_sym_211]
  rw [h, Matrix.det_mul, Matrix.det_diagonal]
  ring

theorem prod_eq_of_derivation_lem_6 (c : Fin n → M) (d : Fin n → Derivation ℚ M M) (w : Fin n → M) :
    AuxNs5957.aux_sym_10671 (fun j => c j • d j) w = (∏ j, c j) * AuxNs5957.aux_sym_10671 d w := by
  have h : (Matrix.of fun i j => (c j • d j) (w i) / w i) =
      (Matrix.of fun i j => d j (w i) / w i) * Matrix.diagonal c := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_diagonal, Derivation.smul_apply, smul_eq_mul]
    ring
  simp only [AuxNs5957.aux_sym_10671]
  rw [h, Matrix.det_mul, Matrix.det_diagonal]
  ring

theorem of_derivation_lem_185 (d D' : Fin n → Derivation ℚ M M) (ξ : Fin n → M) (hξ : ∀ j, ξ j ≠ 0)
    (chain : ∀ u', aux_sym_211 d u' = aux_sym_211 D' u' * aux_sym_211 d ξ) (w : Fin n → M) :
    AuxNs5957.aux_sym_10671 d w =
      AuxNs5957.aux_sym_10671 (fun j => ξ j • D' j) w * AuxNs5957.aux_sym_10671 d ξ := by
  rw [prod_eq_of_derivation_lem_6, prod_eq_of_derivation_lem_8, prod_eq_of_derivation_lem_8, prod_eq_of_derivation_lem_8,
    chain w]
  have h : (∏ j, ξ j) * ∏ j, (ξ j)⁻¹ = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun j _ => mul_inv_cancel₀ (hξ j)
  linear_combination (-(aux_sym_211 D' w * aux_sym_211 d ξ * ∏ i, (w i)⁻¹)) * h

end

theorem alg_hom_eq_of_derivation_lem_34 {P : Pair} {L : Type} [Field L] [CharZero L] [Algebra P.K L]
    (D : Fin P.n → Derivation ℚ L L)
    (hD : ∀ j a, D j (algebraMap P.K L a) = algebraMap P.K L (P.aux_sym_1508 j a)) (u : Fin P.n → P.K) :
    AuxNs5957.aux_sym_10671 D (fun i => algebraMap P.K L (u i)) = algebraMap P.K L (P.aux_sym_10671 u) := by
  simp only [AuxNs5957.aux_sym_10671, Pair.aux_sym_10671]
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [hD, map_div₀]

theorem aeval_eq_of_mvpoly_ring_hom_lem_9 {σ K L : Type} [Field K] [Field L] (φ : K →+* L) (x : σ → K)
    (q : MvPolynomial σ ℤ) : aeval (φ ∘ x) q = φ (aeval x q) := by
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem aux_eq_lem_6507 {L : Type} [Field L] (x l j : L) (e : ℕ) (hx : x ≠ 0) (hj : j ≠ 0) :
    x * (l * j) ^ e * (x * j ^ e)⁻¹ = l ^ e := by
  calc x * (l * j) ^ e * (x * j ^ e)⁻¹ = l ^ e * (x * x⁻¹) * (j ^ e * (j ^ e)⁻¹) := by ring
    _ = l ^ e := by rw [mul_inv_cancel₀ hx, mul_inv_cancel₀ (pow_ne_zero e hj), mul_one, mul_one]

theorem aux_eq_lem_2895 {L : Type} [Field L] (x x' l j : L) (e : ℕ) (hx' : x' ≠ 0) (hl : l ^ e ≠ 0) :
    (x * j ^ e)⁻¹ = x' / x * l ^ e * (x' * (l * j) ^ e)⁻¹ := by
  calc (x * j ^ e)⁻¹ = (x * j ^ e)⁻¹ * (x' * x'⁻¹) * (l ^ e * (l ^ e)⁻¹) := by
        rw [mul_inv_cancel₀ hx', mul_inv_cancel₀ hl, mul_one, mul_one]
    _ = x' / x * l ^ e * (x' * (l * j) ^ e)⁻¹ := by ring

theorem aux_eq_lem_11345 {L : Type} [Field L] (x m j : L) (e : ℕ) (hj : j ≠ 0) :
    (x * m ^ e)⁻¹ = (x * j ^ e)⁻¹ * (j / m) ^ e := by
  calc (x * m ^ e)⁻¹ = (x * m ^ e)⁻¹ * (j ^ e * (j ^ e)⁻¹) := by
        rw [mul_inv_cancel₀ (pow_ne_zero e hj), mul_one]
    _ = (x * j ^ e)⁻¹ * (j / m) ^ e := by ring

theorem prod_lem_18 {a : ℕ} {G : ℕ → ℕ} (hG : AuxNs5212 a G) {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hT : auxDef_11380 a P T) {g e : ℕ} (he : e ≤ g) {x : P.K}
    (hx : aux_sym_9536 g (P.x ∘ T) x) :
    aux_sym_9536 (G (G g)) (P.x ∘ T) (x * (∏ c, (P.x (T c))⁻¹) ^ e) := by
  classical
  let E₀ : AuxNs1828 := ⟨P.K, Fin P.n, P.x ∘ T, hT.1.1⟩
  have hτ : ∀ c, aux_sym_9536 (G g) (P.x ∘ T) (P.x (T c)) := fun c =>
    ((hG.aux_sym_5779 E₀) g x x hx hx).2.2.2.2.1 c
  let w : Option (Fin P.n) → P.K := fun o => o.elim x (P.x ∘ T)
  have hw : ∀ l, aux_sym_9536 (G g) (P.x ∘ T) (w l) := by
    rintro (_ | c)
    · exact aux_sym_10705 (hG.aux_sym_582 1 g) hx
    · exact hτ c
  have hn := hT.2.1
  have hcard : Fintype.card (Option (Fin P.n)) ≤ (a + 2) ^ 2 := by
    rw [Fintype.card_option, Fintype.card_fin]
    exact le_trans (by omega) (Nat.le_self_pow two_ne_zero _)
  have aux_sym_8921 : (Finset.univ : Finset (Fin P.n)).card * e ≤ G g := by
    rw [Finset.card_univ, Fintype.card_fin]
    calc P.n * e ≤ (a + g + 2) * (a + g + 2) := Nat.mul_le_mul (by omega) (by omega)
      _ ≤ (a + g + 2) ^ 4 := by rw [← sq]; exact Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ G g := hG.aux_sym_6938 g
  have h1 : 1 ≤ G g := le_trans (by omega) (hG.aux_sym_266 g)
  have hq : (∏ c, P.x (T c)) ^ e ≠ 0 :=
    pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun c _ => P.x_ne _)
  refine (hG.field P.K P.n (P.x ∘ T) hT.1 hT.2.1).quot (G g) (Option (Fin P.n)) w _ hcard hw
    ⟨X none, ∏ c, X (some c) ^ e, mvpoly_lem_226 none h1, mvpoly_prod_mem_of_finset_lem _ some e aux_sym_8921, ?_, ?_⟩
  · simp only [map_prod, map_pow, aeval_X, w, Option.elim, Function.comp_apply]
    rw [Finset.prod_pow]
    exact hq
  · simp only [map_prod, map_pow, aeval_X, w, Option.elim, Function.comp_apply]
    rw [Finset.prod_pow, Finset.prod_inv_distrib, inv_pow, mul_left_comm, mul_inv_cancel₀ hq, mul_one]

end AuxNs3417

open AuxNs3417 in
theorem aux_lem_31810 : AuxNs5494.AuxNs3417 := by
  classical
  intro lift aux_sym_6266 pole taylor a G G' hS model g P T e s nb t b hT hL O hO
  obtain ⟨h_step_55255, h_step_24382, he, ht, hb, ⟨i₀, hi₀⟩, aux_sym_2075⟩ := hL
  have hG := hS.1
  let E₀ : AuxNs1828 := ⟨P.K, Fin P.n, P.x ∘ T, hT.1.1⟩
  have am := hG.aux_sym_5779 E₀
  have hg1 : g ≤ G g := hG.aux_sym_582 1 g
  have hg2 : G g ≤ G (G g) := hG.aux_sym_582 1 (G g)
  have hτ : ∀ c, aux_sym_9536 (G g) (P.x ∘ T) (P.x (T c)) := fun c =>
    (am g _ _ (hb i₀) (hb i₀)).2.2.2.2.1 c
  have hτi : ∀ c, aux_sym_9536 (G (G g)) (P.x ∘ T) (P.x (T c))⁻¹ := fun c =>
    (am _ _ _ (hτ c) (hτ c)).2.2.2.1
  have hquot : ∀ i i', aux_sym_9536 (G (G g)) (P.x ∘ T) (b i' / b i) := fun i i' => by
    rw [div_eq_mul_inv]
    exact (am (G g) _ _ (aux_sym_10705 hg1 (hb i')) (am g _ _ (hb i) (hb i)).2.2.2.1).2.1
  have : Nonempty (Fin nb) := ⟨i₀⟩
  obtain ⟨i, hi⟩ := Finite.exists_max fun i => O.valuation (b i)
  have aux_sym_6026 : b i ≠ 0 := by
    intro h0
    have h₁ := hi i₀
    rw [h0, map_zero, le_zero_iff, Valuation.zero_iff] at h₁
    exact hi₀ h₁
  set aux_sym_10430 := b i * P.aux_sym_10671 (P.x ∘ T) ^ e with h_step_6652
  have h_step_48194 : aux_sym_9536 (G (G g)) (P.x ∘ T) aux_sym_10430 := by
    rw [h_step_6652, prod_eq_lem_104 h_step_24382]
    exact prod_lem_18 hG hT he (hb i)
  have h_step_41477 : P.aux_sym_10671 (P.x ∘ T) ≠ 0 := by
    rw [prod_eq_lem_104 h_step_24382]
    exact Finset.prod_ne_zero_iff.2 fun c _ => inv_ne_zero (P.x_ne _)
  have h_step_44427 : aux_sym_10430 ≠ 0 := mul_ne_zero aux_sym_6026 (pow_ne_zero _ h_step_41477)
  obtain ⟨O', h_step_27837⟩ := AuxNs2660.AuxNs3507.alg_hom_iff_lem_67 O
  have h_step_39657 := AuxNs2660.AuxNs3507.alg_hom_lem_182 h_step_55255
  choose D hD using fun j => lift P.K (P.aux_sym_1508 j)
  set φ := algebraMap P.K (AlgebraicClosure P.K)
  set y := φ ∘ P.x ∘ T
  have hQ' : ∀ q : ℚ, (q : AlgebraicClosure P.K) ∈ O' := fun q => by
    rw [show (q : AlgebraicClosure P.K) = φ q from (map_ratCast φ q).symm, h_step_27837]
    exact hO.1 q
  have h_step_35907 : derivationDef_74 D y := fun k j => by
    show D k (φ (P.x (T j))) = _
    rw [hD, h_step_24382 j k]
    by_cases h : k = j
    · subst h; simp
    · simp [h, Ne.symm h]
  obtain ⟨α, R, h_step_35581, h_step_40488, h_step_16706, h_step_26250, h_step_34018⟩ :=
    model (AlgebraicClosure P.K) O' P.n (G (G g)) y hQ' h_step_39657 hT.2.1
  obtain ⟨h_step_11621, p, hp, aux_sym_6589⟩ := taylor (AlgebraicClosure P.K) O' P.n (G (G (G g))) y α D hQ' h_step_39657.1 h_step_35907 h_step_35581
  set ξ := y - α
  set u : Fin P.n → P.K := fun l => aeval (P.x ∘ T) (p l)
  replace aux_sym_6589 : O'.valuation (AuxNs5957.aux_sym_10671 D ξ) ≤ O'.valuation (φ (P.aux_sym_10671 u)) :=
    aux_sym_6589.trans_eq (congrArg _ ((congrArg (AuxNs5957.aux_sym_10671 D)
      (funext fun l => aeval_eq_of_mvpoly_ring_hom_lem_9 φ (P.x ∘ T) (p l))).trans (alg_hom_eq_of_derivation_lem_34 D hD u)))
  have h_step_4656 : aux_sym_211 D ξ ≠ 0 := fun h => h_step_11621 (by rw [prod_eq_of_derivation_lem_8, h, zero_mul])
  obtain ⟨h_step_1164, D', hD', hchain⟩ := (aux_sym_6266 _ P.n D ξ).2 h_step_4656
  set E : Fin P.n → Derivation ℚ (AlgebraicClosure P.K) (AlgebraicClosure P.K) :=
    fun j => ξ j • D' j
  have h_step_26032 : ∀ w, AuxNs5957.aux_sym_10671 D w = AuxNs5957.aux_sym_10671 E w * AuxNs5957.aux_sym_10671 D ξ :=
    of_derivation_lem_185 D D' ξ h_step_1164.ne_zero hchain
  have h_step_2472 : ∀ j k, ∃ c : ℚ, E j (ξ k) = c • ξ k := fun j k => by
    refine ⟨if j = k then 1 else 0, ?_⟩
    show (ξ j • D' j) (ξ k) = _
    rw [Derivation.smul_apply, smul_eq_mul, hD' j k]
    by_cases h : j = k
    · subst h; simp
    · simp [h]
  have hRE := fun j => h_step_34018 (E j) (h_step_2472 j)
  have h_step_19319 : ∀ (x : P.K) (m : ℕ), m ≤ G (G g) → aux_sym_9536 m (P.x ∘ T) x → φ x ∈ O' → φ x ∈ R :=
    fun x m hm hx hmem => h_step_26250 _ ((AuxNs2660.AuxNs3507.alg_hom_iff_lem_59
      (L := AlgebraicClosure P.K) _ _ _).2 (aux_sym_10705 hm hx)) hmem
  have h_step_13567 : ∀ j (x : P.K) (m : ℕ), m ≤ G (G g) → aux_sym_9536 m (P.x ∘ T) x →
      IsIntegral R (E j (φ x) / φ x) :=
    fun j x m hm hx => (hRE j).2 _ ((AuxNs2660.AuxNs3507.alg_hom_iff_lem_59
      (L := AlgebraicClosure P.K) _ _ _).2 (aux_sym_10705 hm hx))
  set Lt := AuxNs5957.aux_sym_10671 E y with h_step_44441
  have h_step_49919 : IsIntegral R Lt := by
    rw [h_step_44441]
    unfold AuxNs5957.aux_sym_10671
    exact det_of_matrix_lem_3 R _ fun k j => h_step_13567 j (P.x (T k)) (G g) hg2 (hτ k)
  have h_step_51342 : AuxNs5957.aux_sym_10671 D y = φ (P.aux_sym_10671 (P.x ∘ T)) :=
    alg_hom_eq_of_derivation_lem_34 D hD (P.x ∘ T)
  set h_step_33687 := AuxNs5957.aux_sym_10671 D ξ
  have h_step_17733 : φ (b i) ≠ 0 := (map_ne_zero φ).2 aux_sym_6026
  have h_step_10475 : φ aux_sym_10430 ≠ 0 := (map_ne_zero φ).2 h_step_44427
  set ρ := (φ (b i) * h_step_33687 ^ e)⁻¹ with hρ
  have h_step_7812 : φ aux_sym_10430 * ρ = Lt ^ e := by
    rw [hρ, h_step_6652, map_mul, map_pow, ← h_step_51342, h_step_26032 y]
    exact aux_eq_lem_6507 _ _ _ e h_step_17733 h_step_11621
  have h_step_12477 : ρ ∈ O' := by
    by_cases hψ : aux_sym_10430⁻¹ ∈ O
    · have h : ρ = φ aux_sym_10430⁻¹ * Lt ^ e := by
        rw [map_inv₀, ← h_step_7812, ← mul_assoc, inv_mul_cancel₀ h_step_10475, one_mul]
      rw [h]
      exact O'.mul_mem _ _ ((h_step_27837 _).2 hψ)
        (O'.pow_mem (AuxNs2660.AuxNs127.aux_sym_10156 O' R h_step_16706 h_step_49919) e)
    have h_step_28161 : aux_sym_10430 ∈ O := by simpa using (O.mem_or_inv_mem aux_sym_10430⁻¹).resolve_left hψ
    have h_step_51876 : φ aux_sym_10430 ∈ R := h_step_19319 aux_sym_10430 _ le_rfl h_step_48194 ((h_step_27837 _).2 h_step_28161)
    by_cases hint : IsIntegral R ρ
    · exact AuxNs2660.AuxNs127.aux_sym_10156 O' R h_step_16706 hint
    exfalso
    have h_step_2392 : ∀ x : AlgebraicClosure P.K, IsAlgebraic R x :=
      of_subalgebra_lem_32 h_step_39657 R fun c => by
        show φ (P.x (T c)) ∈ R ∨ (φ (P.x (T c)))⁻¹ ∈ R
        rcases O'.mem_or_inv_mem (φ (P.x (T c))) with h | h
        · exact Or.inl (h_step_19319 _ (G g) hg2 (hτ c) h)
        · rw [← map_inv₀] at h ⊢
          exact Or.inr (h_step_19319 _ (G (G g)) le_rfl (hτi c) h)
    obtain ⟨O₁, h_step_9182, h_step_55786, h_step_5125, h_step_20940⟩ := pole P.K (AlgebraicClosure P.K) (Fin P.n) P.n (P.x ∘ T) R E
      (φ aux_sym_10430) ρ hT.1 (intermediate_field_lem P) inferInstance h_step_2392 h_step_40488 (fun j => (hRE j).1) h_step_51876 h_step_10475
      (fun j => h_step_13567 j aux_sym_10430 _ le_rfl h_step_48194) (by rw [h_step_7812]; exact h_step_49919.pow e) hint
    have hcont : AuxNs711 (O₁.comap φ) t := by
      refine ⟨fun q => ?_, fun j => ?_⟩
      · rw [ValuationSubring.mem_comap, map_ratCast]
        exact h_step_55786 _ (by simpa using R.algebraMap_mem q)
      · rw [ValuationSubring.mem_comap]
        exact h_step_55786 _ (h_step_19319 _ g (hg1.trans hg2) (ht j) ((h_step_27837 _).2 (hO.2 j)))
    obtain ⟨u', i', hu'⟩ := aux_sym_2075 _ h_step_9182 hcont
    set a' := b i' * P.aux_sym_10671 u' ^ e with ha'
    have h_step_51665 : a' ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hu'
      exact absurd hu' (by simp)
    have h_step_55118 : φ a'⁻¹ ∈ O₁ := by
      rw [Valuation.one_le_val_iff _ h_step_51665, ValuationSubring.valuation_le_one_iff,
        ValuationSubring.mem_comap] at hu'
      exact hu'
    have h_step_28292 : φ (b i' / b i) ∈ O₁ := by
      refine h_step_55786 _ (h_step_19319 _ _ le_rfl (hquot i i') ((h_step_27837 _).2 ?_))
      rw [← O.valuation_le_one_iff, map_div₀]
      exact div_le_one_of_le₀ (hi i') zero_le
    have h_step_23900 : AuxNs5957.aux_sym_10671 E (fun l => φ (u' l)) ∈ O₁ := by
      unfold AuxNs5957.aux_sym_10671
      exact det_lem_55 O₁ _ fun k j => h_step_20940 j (u' k)
    have h1 : φ (P.aux_sym_10671 u') = AuxNs5957.aux_sym_10671 E (fun l => φ (u' l)) * h_step_33687 := by
      rw [← h_step_26032]
      exact (alg_hom_eq_of_derivation_lem_34 D hD u').symm
    have h_step_18446 : φ (b i') ≠ 0 := (map_ne_zero φ).2 (left_ne_zero_of_mul h_step_51665)
    have h_step_6872 : AuxNs5957.aux_sym_10671 E (fun l => φ (u' l)) ^ e ≠ 0 := by
      have h2 : φ (P.aux_sym_10671 u' ^ e) ≠ 0 := (map_ne_zero φ).2 (right_ne_zero_of_mul h_step_51665)
      rw [map_pow, h1, mul_pow] at h2
      exact left_ne_zero_of_mul h2
    have key : ρ = φ (b i' / b i) * AuxNs5957.aux_sym_10671 E (fun l => φ (u' l)) ^ e * φ a'⁻¹ := by
      rw [hρ, map_inv₀ φ a', ha', map_mul, map_pow, h1, map_div₀]
      exact aux_eq_lem_2895 _ _ _ _ e h_step_18446 h_step_6872
    exact h_step_5125 (key ▸ O₁.mul_mem _ _ (O₁.mul_mem _ _ h_step_28292 (O₁.pow_mem h_step_23900 e)) h_step_55118)
  have h_step_23427 : P.aux_sym_10671 u ≠ 0 := by
    intro h0
    rw [h0, map_zero, Valuation.map_zero, le_zero_iff, Valuation.zero_iff] at aux_sym_6589
    exact h_step_11621 aux_sym_6589
  have aux_sym_2965 : ∀ l, aux_sym_9536 (G' g) (P.x ∘ T) (u l) := by
    intro l
    set aux_sym_1581 := G (G (G g))
    have h4 : aux_sym_1581 * aux_sym_1581 + aux_sym_1581 ≤ G^[4] g := by
      have h := hG.aux_le_lem_5683 (x := aux_sym_1581) (y := aux_sym_1581) (i := 3) (b := g) (Nat.le_add_left _ _)
        (Nat.le_add_left _ _)
      exact le_trans (by nlinarith) h
    have h_step_13443 : G g ≤ aux_sym_1581 * aux_sym_1581 + aux_sym_1581 := le_trans (hG.aux_sym_582 2 (G g)) (Nat.le_add_left _ _)
    have hcard : Fintype.card (Fin P.n) ≤ (a + 2) ^ 2 := by
      rw [Fintype.card_fin]
      exact le_trans (by have := hT.2.1; omega) (Nat.le_self_pow two_ne_zero _)
    have hq := (hG.field P.K P.n (P.x ∘ T) hT.1 hT.2.1).quot (aux_sym_1581 * aux_sym_1581 + aux_sym_1581) (Fin P.n) (P.x ∘ T)
      (u l) hcard (fun c => aux_sym_10705 h_step_13443 (hτ c))
      ⟨p l, 1, hp l, aux_sym_413, by rw [map_one]; exact one_ne_zero, by rw [map_one, one_mul]⟩
    exact aux_sym_10705 ((hG.mono h4).trans (hS.le (i := 5) (b := g) (b' := g) (by norm_num) le_rfl)) hq
  refine ⟨u, i, ⟨aux_sym_2965, h_step_23427⟩, ?_⟩
  have aux_sym_8036 : b i * P.aux_sym_10671 u ^ e ≠ 0 := mul_ne_zero aux_sym_6026 (pow_ne_zero _ h_step_23427)
  have h_step_42872 : h_step_33687 / φ (P.aux_sym_10671 u) ∈ O' := by
    rw [← O'.valuation_le_one_iff, map_div₀]
    exact div_le_one_of_le₀ aux_sym_6589 zero_le
  rw [Valuation.one_le_val_iff _ aux_sym_8036, O.valuation_le_one_iff, ← h_step_27837, map_inv₀, map_mul, map_pow,
    aux_eq_lem_11345 _ _ h_step_33687 e h_step_11621]
  exact O'.mul_mem _ _ h_step_12477 (O'.pow_mem h_step_42872 e)

end aux_sym_5167.AuxNs5494
