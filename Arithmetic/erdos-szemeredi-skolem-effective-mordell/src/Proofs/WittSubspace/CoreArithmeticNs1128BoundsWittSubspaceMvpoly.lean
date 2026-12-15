module
public import Proofs.CoreArithmetic.CoreArithmeticUnitPart47
public import Proofs.WittSubspace.CoreArithmeticNs1128ProductAbelianHeightsNe

@[expose] public section

noncomputable section
namespace Corollaries.CoreArithmeticNs1128
open NumberField Height MvPolynomial Module Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768
open Corollaries.CoreArithmeticNs1128.WittSubspaceProductNs

namespace WittSubspaceBoundsNs2

theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 g P) (hg : g ≤ g') :
    Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem mvpoly_poly_inj_le_lem_8 {σ : Type} {g : ℕ} (hg : 1 ≤ g) (i : σ) : Bounded2 g (X i : MvPolynomial σ ℤ) := by
  classical
  refine ⟨by rw [totalDegree_X]; exact hg, ?_⟩
  rw [support_X, Finset.sum_singleton, coeff_X]
  simpa using Nat.one_le_two_pow

theorem witt_subspace_ne_zero_lem_66 {σ K : Type} [CommRing K] {e : ℕ} (he : 1 ≤ e) {t : σ → K}
    (h : ¬ Exceptional e t) (i : σ) : t i ≠ 0 := fun h0 =>
  h ⟨X i, X_ne_zero i, mvpoly_poly_inj_le_lem_8 he i, by simp [h0]⟩

theorem abelian_heights_prop_lem_178 {σ K : Type} [CommRing K] {e e' : ℕ} {t : σ → K} (h : Exceptional e t) (he : e ≤ e') :
    Exceptional e' t :=
  h.elim fun H hH => ⟨H, hH.1, witt_subspace_prop_of_mvpoly_poly_lem_190 hH.2.1 he, hH.2.2⟩

theorem core_arithmetic_prop_lem_2712 {σ ν K : Type} [Field K] {N N' : ℕ} {T : Set ((σ ⊕ ν → K) × (σ → σ ⊕ ν → K))} (h : ConvexMeasureNs58 N T)
    (hN : N' ≤ N) : ConvexMeasureNs58 N' T :=
  fun H hH IsPolyCoeffNatDegLePred6 => h H hH (IsPolyCoeffNatDegLePred6.trans hN)

theorem mvpoly_poly_prop_lem_384 {Z K : Type} [Fintype Z] [Field K] (z : Z → K) :
    IsMvpolyPolyPropPred238 (Finset.univ : Finset Z) (0 : Z → MvPolynomial Z ℤ) z :=
  ⟨fun i hi => absurd (Finset.mem_univ i) hi, fun _ core_arithmetic_eq_lem_15176 _ => funext fun l => core_arithmetic_eq_lem_15176 l (Finset.mem_univ l)⟩

def monoAbsDef_2 (G : ℕ → ℕ) (g : ℕ) : ℕ → ℕ
  | 0 => g + 3 * (g + 1) * g
  | k + 1 => 2 ^ G (monoAbsDef_2 G g k) * G (monoAbsDef_2 G g k)

theorem mono_le_lem_28 {G : ℕ → ℕ} (hG : ∀ b, b < G b) (g : ℕ) : Monotone (monoAbsDef_2 G g) := by
  refine monotone_nat_of_le_succ fun k => ?_
  show monoAbsDef_2 G g k ≤ 2 ^ G (monoAbsDef_2 G g k) * G (monoAbsDef_2 G g k)
  exact (hG _).le.trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))

section Bounds
variable {G G' : ℕ → ℕ}

theorem witt_subspace_le_lem_1266 (witt_subspace_eq_of_mvpoly_poly_lem_350 : IsPolynomialRingsLePred138) (matrix_eq_zero_lem_168 : CoreArithmeticNs78 1 G G') (g d : ℕ) :
    G^[99] (monoAbsDef_2 G g g + d) ≤ G' (g + d) := by
  obtain ⟨-, -, -, hmono, h_eq_hyp_3802, h_eq_hyp_32, hrec, -⟩ := witt_subspace_eq_of_mvpoly_poly_lem_350 G matrix_eq_zero_lem_168.1
  have mvpoly_poly_ideal_exists_lem_42 : ∀ {b x i j : ℕ}, x ≤ G^[i] b → i ≤ j → x ≤ G^[j] b := fun hx hij =>
    hx.trans (hmono _ _ _ _ hij le_rfl)
  have ideal_mem_lem_130 : ∀ {b x : ℕ} (j : ℕ), x ≤ b → x ≤ G^[j] b := fun j hx =>
    hx.trans (hmono 0 j _ _ (Nat.zero_le j) le_rfl)
  refine (hrec (g + d) g (fun k => monoAbsDef_2 G g k + d) (ideal_mem_lem_130 97 (Nat.le_add_right g d)) ?_ ?_).trans (matrix_eq_zero_lem_168.2 _)
  · show g + 3 * (g + 1) * g + d ≤ G^[99] (g + d)
    have hg : g ≤ G^[3] (g + d) := ideal_mem_lem_130 3 (Nat.le_add_right g d)
    have hd : d ≤ G^[3] (g + d) := ideal_mem_lem_130 3 (Nat.le_add_left d g)
    have h1 : 1 ≤ G^[3] (g + d) := le_trans (by norm_num) (h_eq_hyp_32 (g + d))
    have h3 : 3 ≤ G^[3] (g + d) := le_trans (by norm_num) (h_eq_hyp_32 (g + d))
    have hg1 : g + 1 ≤ G^[4] (g + d) := (h_eq_hyp_3802 3 _ _ _ hg h1).1
    have hm : 3 * (g + 1) ≤ G^[5] (g + d) := (h_eq_hyp_3802 4 _ _ _ (mvpoly_poly_ideal_exists_lem_42 h3 (by norm_num)) hg1).2.1
    have hm' : 3 * (g + 1) * g ≤ G^[6] (g + d) := (h_eq_hyp_3802 5 _ _ _ hm (mvpoly_poly_ideal_exists_lem_42 hg (by norm_num))).2.1
    have hs : g + 3 * (g + 1) * g ≤ G^[7] (g + d) := (h_eq_hyp_3802 6 _ _ _ (mvpoly_poly_ideal_exists_lem_42 hg (by norm_num)) hm').1
    exact mvpoly_poly_ideal_exists_lem_42 (h_eq_hyp_3802 7 _ _ _ hs (mvpoly_poly_ideal_exists_lem_42 hd (by norm_num))).1 (by norm_num)
  · intro j _
    show 2 ^ G (monoAbsDef_2 G g j) * G (monoAbsDef_2 G g j) + d ≤ G^[99] (monoAbsDef_2 G g j + d)
    have hs : monoAbsDef_2 G g j ≤ G^[0] (monoAbsDef_2 G g j + d) := Nat.le_add_right _ d
    have val_fld_2938 := (h_eq_hyp_3802 0 _ _ _ hs hs).2.2.2.2.2
    have val_fld_4718 := (h_eq_hyp_3802 1 _ _ _ val_fld_2938 val_fld_2938).2.2.2.1
    have hp := (h_eq_hyp_3802 2 _ _ _ val_fld_4718 (mvpoly_poly_ideal_exists_lem_42 val_fld_2938 (by norm_num))).2.1
    have hd : d ≤ G^[3] (monoAbsDef_2 G g j + d) := ideal_mem_lem_130 3 (Nat.le_add_left d _)
    exact mvpoly_poly_ideal_exists_lem_42 (h_eq_hyp_3802 3 _ _ _ hp hd).1 (by norm_num)

theorem witt_subspace_le_lem_562 (witt_subspace_eq_of_mvpoly_poly_lem_350 : IsPolynomialRingsLePred138) (matrix_eq_zero_lem_168 : CoreArithmeticNs78 1 G G') {g k : ℕ} (hk : k ≤ g) (d : ℕ) :
    G (monoAbsDef_2 G g k + d) ≤ G' (g + d) := by
  obtain ⟨hlt, -, -, hmono, h_eq_hyp_3802, -⟩ := witt_subspace_eq_of_mvpoly_poly_lem_350 G matrix_eq_zero_lem_168.1
  have hs : monoAbsDef_2 G g k + d ≤ G^[0] (monoAbsDef_2 G g g + d) := Nat.add_le_add_right (mono_le_lem_28 hlt g hk) d
  exact ((h_eq_hyp_3802 0 _ _ _ hs hs).2.2.2.2.2.trans (hmono 1 99 _ _ (by norm_num) le_rfl)).trans
    (witt_subspace_le_lem_1266 witt_subspace_eq_of_mvpoly_poly_lem_350 matrix_eq_zero_lem_168 g d)

theorem witt_subspace_le_lem_468 (witt_subspace_eq_of_mvpoly_poly_lem_350 : IsPolynomialRingsLePred138) (matrix_eq_zero_lem_168 : CoreArithmeticNs78 1 G G') {g k m : ℕ} (hk : k ≤ g)
    (hm : m ≤ monoAbsDef_2 G g k) :
    G (monoAbsDef_2 G g k) * (2 ^ (G (monoAbsDef_2 G g k) + 1) + 1) ^ (G (monoAbsDef_2 G g k) + 1) ^ m ≤ G' g := by
  obtain ⟨hlt, -, -, hmono, h_eq_hyp_3802, h_eq_hyp_32, -⟩ := witt_subspace_eq_of_mvpoly_poly_lem_350 G matrix_eq_zero_lem_168.1
  have mvpoly_poly_ideal_exists_lem_42 : ∀ {b x i j : ℕ}, x ≤ G^[i] b → i ≤ j → x ≤ G^[j] b := fun hx hij =>
    hx.trans (hmono _ _ _ _ hij le_rfl)
  have hy : monoAbsDef_2 G g k ≤ monoAbsDef_2 G g g := mono_le_lem_28 hlt g hk
  have he : G (monoAbsDef_2 G g k) ≤ G^[1] (monoAbsDef_2 G g g) := matrix_eq_zero_lem_168.1.1 hy
  have h1 : 1 ≤ G^[3] (monoAbsDef_2 G g g) := le_trans (by norm_num) (h_eq_hyp_32 _)
  have he1 := (h_eq_hyp_3802 3 _ _ _ (mvpoly_poly_ideal_exists_lem_42 he (by norm_num)) h1).1
  have h2 := (h_eq_hyp_3802 4 _ _ _ he1 he1).2.2.2.1
  have h21 := (h_eq_hyp_3802 5 _ _ _ h2 (mvpoly_poly_ideal_exists_lem_42 h1 (by norm_num))).1
  have hm' : m ≤ G^[6] (monoAbsDef_2 G g g) := (hm.trans hy).trans (hmono 0 6 _ _ (by norm_num) le_rfl)
  have deriv_coeff_nat_deg_le_lem_6 := (h_eq_hyp_3802 6 _ _ _ (mvpoly_poly_ideal_exists_lem_42 he1 (by norm_num)) hm').2.2.1
  have hpow2 := (h_eq_hyp_3802 7 _ _ _ (mvpoly_poly_ideal_exists_lem_42 h21 (by norm_num)) deriv_coeff_nat_deg_le_lem_6).2.2.1
  have core_arithmetic_eq_lem_7230 := (h_eq_hyp_3802 8 _ _ _ (mvpoly_poly_ideal_exists_lem_42 he (by norm_num)) hpow2).2.1
  exact (core_arithmetic_eq_lem_7230.trans (hmono 9 99 _ _ (by norm_num) le_rfl)).trans (witt_subspace_le_lem_1266 witt_subspace_eq_of_mvpoly_poly_lem_350 matrix_eq_zero_lem_168 g 0)

end Bounds

theorem mvpoly_poly_eq_zero_lem_158 {G : ℕ → ℕ} (hnext : PolynomialRingsNs2096) (hG : ∀ b, b < G b) {g : ℕ} {Z K : Type} [Fintype Z]
    [DecidableEq Z] [Field K] [CharZero K] (z : Z → K) (IsConvexMeasureExistsPred82 : Fintype.card Z ≤ g) :
    ∃ k ≤ g, ∃ (U : Finset Z) (H : Z → MvPolynomial Z ℤ), (∀ j, Bounded2 (monoAbsDef_2 G g k) (H j)) ∧ IsMvpolyPolyPropPred238 U H z ∧
      ¬ Exceptional (G (monoAbsDef_2 G g k)) fun j : U => z j := by
  have key : ∀ m k (U : Finset Z) (H : Z → MvPolynomial Z ℤ), U.card ≤ m → k + U.card ≤ g →
      (∀ j, Bounded2 (monoAbsDef_2 G g k) (H j)) → IsMvpolyPolyPropPred238 U H z →
      ∃ k ≤ g, ∃ (U : Finset Z) (H : Z → MvPolynomial Z ℤ), (∀ j, Bounded2 (monoAbsDef_2 G g k) (H j)) ∧
        IsMvpolyPolyPropPred238 U H z ∧ ¬ Exceptional (G (monoAbsDef_2 G g k)) fun j : U => z j := by
    intro m
    induction m with
    | zero =>
      intro k U H hU hk hH hE
      refine ⟨k, by omega, U, H, hH, hE, fun hx => ?_⟩
      obtain ⟨j, hj, -⟩ := hnext _ Z K U H z (fun j => witt_subspace_prop_of_mvpoly_poly_lem_190 (hH j) (hG _).le) hE hx
      have := Finset.card_pos.2 ⟨j, hj⟩
      omega
    | succ m ih =>
      intro k U H hU hk hH hE
      by_cases hx : Exceptional (G (monoAbsDef_2 G g k)) fun j : U => z j
      · obtain ⟨j, hj, H', h_lt_hyp_1960, h_exp_le_hyp_114⟩ := hnext _ Z K U H z (fun j => witt_subspace_prop_of_mvpoly_poly_lem_190 (hH j) (hG _).le) hE hx
        have hcard := Finset.card_erase_of_mem hj
        have := Finset.card_pos.2 ⟨j, hj⟩
        exact ih (k + 1) (U.erase j) H' (by omega) (by omega) h_lt_hyp_1960 h_exp_le_hyp_114
      · exact ⟨k, by omega, U, H, hH, hE, hx⟩
  exact key _ 0 Finset.univ 0 le_rfl (by simpa using IsConvexMeasureExistsPred82) (fun _ => ⟨by simp, by simp⟩) (mvpoly_poly_prop_lem_384 z)

theorem witt_subspace_prop_of_mvpoly_poly_lem_46 (witt_subspace_eq_of_mvpoly_poly_lem_350 : IsPolynomialRingsLePred138) (hnext : PolynomialRingsNs2096) (hgen : IsCardExistsPred2) (deriv_coeff_nat_deg_le_lem_6 : IsMvpolyPolyExistsPred110)
    {G G' : ℕ → ℕ} (matrix_eq_zero_lem_168 : CoreArithmeticNs78 1 G G') (g : ℕ) {Z σ ν : Type} [Fintype Z] [Fintype σ] [DecidableEq σ] [Fintype ν]
    [DecidableEq ν] (ρ : ν → MvPolynomial (Z ⊕ σ ⊕ ν) ℤ) (hcard : Fintype.card (Z ⊕ σ ⊕ ν) ≤ g)
    (hρ : ∀ i, Bounded2 g (ρ i)) {F : Type} [Field F] [NumberField F] (K : ℕ → ℝ) (err : ℝ)
    (hK : ∀ k ≤ g, K (monoAbsDef_2 G g k) ≤ 3 * (g + 1) * err)
    (hF : ∀ (n : ℕ) (σ' ν' : Type) [Fintype σ'] [DecidableEq σ'] [Fintype ν'] [DecidableEq ν']
      (ρ' : ν' → MvPolynomial (σ' ⊕ ν') ℤ), g ≤ n → Fintype.card (σ' ⊕ ν') ≤ n → (∀ i, Bounded2 n (ρ' i)) →
      ∀ (x : σ' ⊕ ν' → F) (v : σ' → σ' ⊕ ν' → F), Tangent2 ρ' x v → Exceptional (G n) (x ∘ .inl) ∨
        ∀ (a : InfinitePlace F → σ' → σ' ⊕ ν') (b : FinitePlace F → σ' → σ' ⊕ ν'),
          (∀ w, matrixDetDef_4 x v (a w) ≠ 0) → (∀ w, matrixDetDef_4 x v (b w) ≠ 0) →
          infPlaceFinPlaceDef_4 (matrixDetDef_4 x v) (fun I s => x (I s)) a b ≤ (1 / (n + 1) : ℝ) * ∑ l, logHeight₁ (x l) + K n)
    (z : Z → F) (T : Set ((σ ⊕ ν → F) × (σ → σ ⊕ ν → F))) (hT : ∀ p ∈ T, IsMatrixLinearEqZeroPred40 ρ z p.1 p.2)
    (hD : ConvexMeasureNs58 (G' g) T) :
    ∃ p ∈ T, IsPrimeSpectrumPropPred6 z p.1 p.2 ((1 / (g + 1) : ℝ) * (∑ j, logHeight₁ (z j) + ∑ l, logHeight₁ (p.1 l)) + err) := by
  classical
  have hlt := (witt_subspace_eq_of_mvpoly_poly_lem_350 G matrix_eq_zero_lem_168.1).1
  have hc := hcard
  simp only [Fintype.card_sum] at hc
  have IsConvexMeasureExistsPred82 : Fintype.card Z ≤ g := by omega
  obtain ⟨k, hk, U, H, hH, hE, h_not_hyp_74⟩ := mvpoly_poly_eq_zero_lem_158 (G := G) hnext hlt z IsConvexMeasureExistsPred82
  have core_arithmetic_le_lem_1142 : g + 3 * (g + 1) * g ≤ monoAbsDef_2 G g k := mono_le_lem_28 hlt g (Nat.zero_le k)
  have hgn : g ≤ monoAbsDef_2 G g k := le_trans (Nat.le_add_right _ _) core_arithmetic_le_lem_1142
  have h_mem_hyp_1992 : ∀ j ∈ U, z j ≠ 0 := fun j hj =>
    witt_subspace_ne_zero_lem_66 (lt_of_le_of_lt (Nat.zero_le _) (hlt _)) h_not_hyp_74 ⟨j, hj⟩
  have h_card_le_hyp_42 : Fintype.card U ≤ Fintype.card Z := by simpa using Finset.card_le_univ U
  have hUc : Fintype.card U + Fintype.card {j // j ∉ U} = Fintype.card Z := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr (Equiv.sumCompl _)
  have hσ : 3 * (g + 1) * Fintype.card σ ≤ 3 * (g + 1) * g := Nat.mul_le_mul_left _ (by omega)
  have h_step_hyp_19764 : 3 * (g + 1) * (Fintype.card σ + Fintype.card ν) ≤ 3 * (g + 1) * g := Nat.mul_le_mul_left _ (by omega)
  obtain ⟨p, hpT, h_step_hyp_58066⟩ := hgen (G (monoAbsDef_2 G g k)) (3 * (g + 1)) U σ ν F (fun j : U => z j) T h_not_hyp_74
    (core_arithmetic_prop_lem_2712 hD (witt_subspace_le_lem_468 witt_subspace_eq_of_mvpoly_poly_lem_350 matrix_eq_zero_lem_168 hk (by omega)))
  obtain ⟨R, V, hR, h_step_hyp_43010, h_exists_hyp_344⟩ := deriv_coeff_nat_deg_le_lem_6 (monoAbsDef_2 G g k) (3 * (g + 1)) Z σ ν F ρ U H z (fun i => (p i).1)
    (fun i => (p i).2) (fun i => witt_subspace_prop_of_mvpoly_poly_lem_190 (hρ i) hgn) hH hE (fun i => hT _ (hpT i))
  have h_le_hyp_9248 : Fintype.card ((U ⊕ Fin (3 * (g + 1)) × σ) ⊕ {j // j ∉ U} ⊕ Fin (3 * (g + 1)) × ν) ≤
      monoAbsDef_2 G g k := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    rw [Nat.mul_add] at h_step_hyp_19764
    omega
  rcases hF (monoAbsDef_2 G g k) _ _ R hgn h_le_hyp_9248 hR _ V h_step_hyp_43010 with hex | hbound
  · exact absurd hex h_step_hyp_58066
  refine (witt_subspace_exists_of_inf_place_fin_place_lem_4 (by omega : 0 < 3 * (g + 1)) z (fun i => (p i).1) (fun i => (p i).2)
    (fun i => (1 / (g + 1) : ℝ) * (∑ j, logHeight₁ (z j) + ∑ l, logHeight₁ ((p i).1 l)) + err) ?_).elim
    fun i hi => ⟨p i, hpT i, hi⟩
  intro a b ha hb
  have h1 := sum_le_of_inf_place_fin_place_lem h_mem_hyp_1992 ?hX₁ ?hX₂ h_exists_hyp_344 a b ha hb
  case hX₁ => exact fun _ _ => rfl
  case hX₂ => exact fun I q => by rcases h : I q.1 q.2 with s | m <;> simp [h]
  have h2 := hbound _ _ (fun w => witt_subspace_ne_zero_of_prod_lem h_mem_hyp_1992 h_exists_hyp_344 fun i => ha i w)
    (fun w => witt_subspace_ne_zero_of_prod_lem h_mem_hyp_1992 h_exists_hyp_344 fun i => hb i w)
  have h3 : ∑ l, logHeight₁ (Sum.elim (Sum.elim (fun j : U => z j) fun q : Fin (3 * (g + 1)) × σ =>
      (p q.1).1 (.inl q.2)) (Sum.elim (fun j : {j // j ∉ U} => z j) fun q : Fin (3 * (g + 1)) × ν =>
        (p q.1).1 (.inr q.2)) l) = ∑ j, logHeight₁ (z j) + ∑ i, ∑ l, logHeight₁ ((p i).1 l) := by
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.sum_prod_type, Finset.sum_add_distrib]
    have hsplit : ∑ j : U, logHeight₁ (z j) + ∑ j : {j // j ∉ U}, logHeight₁ (z j) = ∑ j, logHeight₁ (z j) := by
      convert Fintype.sum_subtype_add_sum_subtype (fun j => j ∈ U) fun j => logHeight₁ (z j)
    linarith
  rw [h3] at h2
  have hK' := hK k hk
  have hA : 0 ≤ ∑ j, logHeight₁ (z j) := Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _
  have hB : 0 ≤ ∑ i, ∑ l, logHeight₁ ((p i).1 l) :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => zero_le_logHeight₁ _
  have hg0 : (0 : ℝ) < g + 1 := by positivity
  have hng : (g : ℝ) + 1 ≤ monoAbsDef_2 G g k + 1 := by exact_mod_cast Nat.add_le_add_right hgn 1
  have polynomial_rings_eq_lem_774 : 1 / ((monoAbsDef_2 G g k : ℝ) + 1) ≤ 1 / ((g : ℝ) + 1) := one_div_le_one_div_of_le hg0 hng
  have norm_le_lem_540 : 1 / ((monoAbsDef_2 G g k : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg (monoAbsDef_2 G g k) : (0 : ℝ) ≤ _)]
  have h4 : 1 / ((monoAbsDef_2 G g k : ℝ) + 1) * (∑ j, logHeight₁ (z j) + ∑ i, ∑ l, logHeight₁ ((p i).1 l)) ≤
      ∑ j, logHeight₁ (z j) + 1 / ((g : ℝ) + 1) * ∑ i, ∑ l, logHeight₁ ((p i).1 l) := by
    rw [mul_add]
    nlinarith [mul_le_mul_of_nonneg_right polynomial_rings_eq_lem_774 hB, mul_le_mul_of_nonneg_right norm_le_lem_540 hA]
  have hsum : ∑ i : Fin (3 * (g + 1)), (1 / ((g : ℝ) + 1) * (∑ j, logHeight₁ (z j) + ∑ l, logHeight₁ ((p i).1 l)) +
      err) = 3 * ∑ j, logHeight₁ (z j) + 1 / ((g : ℝ) + 1) * ∑ i, ∑ l, logHeight₁ ((p i).1 l) +
        3 * (g + 1) * err := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
    push_cast
    field_simp
  rw [hsum]
  linarith

end WittSubspaceBoundsNs2

open WittSubspaceBoundsNs2 in
theorem discr_log_abs_le_lem_42 : WittSubspaceBoundsNs2 := by
  intro witt_subspace_eq_of_mvpoly_poly_lem_350 hnext hgen deriv_coeff_nat_deg_le_lem_6 G G' matrix_eq_zero_lem_168
  have hL : ∀ (F : Type) [Field F] [NumberField F], 0 ≤ Real.log |(discr F : ℝ)| := fun F _ _ =>
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  refine ⟨fun hF g Z σ ν _ _ _ _ _ ρ hcard hρ F _ _ _ z T hT hD => ?_,
    fun hF g Z σ ν _ _ _ _ _ ρ hcard hρ F _ _ hd z T hT hD => ?_⟩
  · refine witt_subspace_prop_of_mvpoly_poly_lem_46 witt_subspace_eq_of_mvpoly_poly_lem_350 hnext hgen deriv_coeff_nat_deg_le_lem_6 matrix_eq_zero_lem_168 g ρ hcard hρ
      (fun n => (G (n + finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|)) _ (fun k hk => ?_)
      (fun n σ' ν' _ _ _ _ ρ' _ hc hb x v ht => hF n σ' ν' ρ' hc hb F x v ht) z T hT hD
    have h1 : (G (monoAbsDef_2 G g k + finrank ℚ F) : ℝ) ≤ G' (g + finrank ℚ F) := by
      exact_mod_cast witt_subspace_le_lem_562 witt_subspace_eq_of_mvpoly_poly_lem_350 matrix_eq_zero_lem_168 hk (finrank ℚ F)
    have hl := hL F
    have h0 : (0 : ℝ) ≤ G' (g + finrank ℚ F) := Nat.cast_nonneg _
    show (G (monoAbsDef_2 G g k + finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤
      3 * (g + 1) * ((G' (g + finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|))
    have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|)
    have h3 : (0 : ℝ) ≤ (G' (g + finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|) := by positivity
    have hg : (1 : ℝ) ≤ 3 * (g + 1) := by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
    nlinarith
  · refine witt_subspace_prop_of_mvpoly_poly_lem_46 witt_subspace_eq_of_mvpoly_poly_lem_350 hnext hgen deriv_coeff_nat_deg_le_lem_6 matrix_eq_zero_lem_168 g ρ hcard hρ (fun n => Real.log |(discr F : ℝ)| + G n) _
      (fun k hk => ?_) (fun n σ' ν' _ _ _ _ ρ' hgn hc hb x v ht =>
        (hF n σ' ν' ρ' hc hb F (hd.trans hgn) x v ht).imp_right fun h a b ha hb =>
          (h a b ha hb).trans_eq (by ring)) z T hT hD
    have h1 : (G (monoAbsDef_2 G g k) : ℝ) ≤ G' g := by
      exact_mod_cast witt_subspace_le_lem_562 witt_subspace_eq_of_mvpoly_poly_lem_350 matrix_eq_zero_lem_168 hk 0
    have hl := hL F
    have hg : (0 : ℝ) < g + 1 := by positivity
    show Real.log |(discr F : ℝ)| + G (monoAbsDef_2 G g k) ≤
      3 * (g + 1) * (Real.log |(discr F : ℝ)| / (g + 1) + G' g)
    have h3 : 3 * ((g : ℝ) + 1) * (Real.log |(discr F : ℝ)| / (g + 1)) = 3 * Real.log |(discr F : ℝ)| := by
      field_simp
    have h4 : (G' g : ℝ) ≤ 3 * (g + 1) * G' g := by
      nlinarith [(Nat.cast_nonneg (G' g) : (0 : ℝ) ≤ _), (Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
    rw [mul_add, h3]
    linarith

end Corollaries.CoreArithmeticNs1128
