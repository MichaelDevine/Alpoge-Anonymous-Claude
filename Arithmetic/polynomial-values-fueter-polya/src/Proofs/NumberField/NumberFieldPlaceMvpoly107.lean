module
public import Proofs.General.AuxModule81
public import Proofs.NumberField.NumberFieldPlaceMatrixNeZero8

@[expose] public section

noncomputable section
namespace AuxNs3019.aux_sym_2892
open NumberField Height MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934
open AuxNs3019.aux_sym_2892.NumberFieldPlaceNs7

namespace AuxNs4667

theorem aux_sym_6714 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : aux_sym_388 g P) (hg : g ≤ g') :
    aux_sym_388 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩

theorem mvpoly_lem_226 {σ : Type} {g : ℕ} (hg : 1 ≤ g) (i : σ) : aux_sym_388 g (X i : MvPolynomial σ ℤ) := by
  classical
  refine ⟨by rw [totalDegree_X]; exact hg, ?_⟩
  rw [support_X, Finset.sum_singleton, coeff_X]
  simpa using Nat.one_le_two_pow

theorem aux_ne_zero_lem_241 {σ K : Type} [CommRing K] {e : ℕ} (he : 1 ≤ e) {t : σ → K}
    (h : ¬ aux_sym_6190 e t) (i : σ) : t i ≠ 0 := fun h0 =>
  h ⟨X i, X_ne_zero i, mvpoly_lem_226 he i, by simp [h0]⟩

theorem aux_lem_7501 {σ K : Type} [CommRing K] {e e' : ℕ} {t : σ → K} (h : aux_sym_6190 e t) (he : e ≤ e') :
    aux_sym_6190 e' t :=
  h.elim fun H hH => ⟨H, hH.1, aux_sym_6714 hH.2.1 he, hH.2.2⟩

theorem aux_lem_23173 {σ ν K : Type} [Field K] {N N' : ℕ} {T : Set ((σ ⊕ ν → K) × (σ → σ ⊕ ν → K))} (h : AuxNs235 N T)
    (hN : N' ≤ N) : AuxNs235 N' T :=
  fun H hH aux_sym_8921 => h H hH (aux_sym_8921.trans hN)

theorem mvpoly_finset_lem_2 {Z K : Type} [Fintype Z] [Field K] (z : Z → K) :
    mvpolyFinsetAevalDef_14 (Finset.univ : Finset Z) (0 : Z → MvPolynomial Z ℤ) z :=
  ⟨fun i hi => absurd (Finset.mem_univ i) hi, fun _ aux_sym_6589 _ => funext fun l => aux_sym_6589 l (Finset.mem_univ l)⟩

def aux_sym_10985 (G : ℕ → ℕ) (g : ℕ) : ℕ → ℕ
  | 0 => g + 3 * (g + 1) * g
  | k + 1 => 2 ^ G (aux_sym_10985 G g k) * G (aux_sym_10985 G g k)

theorem aux_mono_lem_32 {G : ℕ → ℕ} (hG : ∀ b, b < G b) (g : ℕ) : Monotone (aux_sym_10985 G g) := by
  refine monotone_nat_of_le_succ fun k => ?_
  show aux_sym_10985 G g k ≤ 2 ^ G (aux_sym_10985 G g k) * G (aux_sym_10985 G g k)
  exact (hG _).le.trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))

section Bounds
variable {G G' : ℕ → ℕ}

theorem aux_le_lem_10006 (aux_sym_8186 : auxDef_9374) (aux_sym_5952 : AuxNs156 1 G G') (g d : ℕ) :
    G^[99] (aux_sym_10985 G g g + d) ≤ G' (g + d) := by
  obtain ⟨-, -, -, hmono, h_step_21562, h_step_256, hrec, -⟩ := aux_sym_8186 G aux_sym_5952.1
  have aux_sym_10764 : ∀ {b x i j : ℕ}, x ≤ G^[i] b → i ≤ j → x ≤ G^[j] b := fun hx hij =>
    hx.trans (hmono _ _ _ _ hij le_rfl)
  have aux_sym_6294 : ∀ {b x : ℕ} (j : ℕ), x ≤ b → x ≤ G^[j] b := fun j hx =>
    hx.trans (hmono 0 j _ _ (Nat.zero_le j) le_rfl)
  refine (hrec (g + d) g (fun k => aux_sym_10985 G g k + d) (aux_sym_6294 97 (Nat.le_add_right g d)) ?_ ?_).trans (aux_sym_5952.2 _)
  · show g + 3 * (g + 1) * g + d ≤ G^[99] (g + d)
    have hg : g ≤ G^[3] (g + d) := aux_sym_6294 3 (Nat.le_add_right g d)
    have hd : d ≤ G^[3] (g + d) := aux_sym_6294 3 (Nat.le_add_left d g)
    have h1 : 1 ≤ G^[3] (g + d) := le_trans (by norm_num) (h_step_256 (g + d))
    have h3 : 3 ≤ G^[3] (g + d) := le_trans (by norm_num) (h_step_256 (g + d))
    have hg1 : g + 1 ≤ G^[4] (g + d) := (h_step_21562 3 _ _ _ hg h1).1
    have hm : 3 * (g + 1) ≤ G^[5] (g + d) := (h_step_21562 4 _ _ _ (aux_sym_10764 h3 (by norm_num)) hg1).2.1
    have hm' : 3 * (g + 1) * g ≤ G^[6] (g + d) := (h_step_21562 5 _ _ _ hm (aux_sym_10764 hg (by norm_num))).2.1
    have hs : g + 3 * (g + 1) * g ≤ G^[7] (g + d) := (h_step_21562 6 _ _ _ (aux_sym_10764 hg (by norm_num)) hm').1
    exact aux_sym_10764 (h_step_21562 7 _ _ _ hs (aux_sym_10764 hd (by norm_num))).1 (by norm_num)
  · intro j _
    show 2 ^ G (aux_sym_10985 G g j) * G (aux_sym_10985 G g j) + d ≤ G^[99] (aux_sym_10985 G g j + d)
    have hs : aux_sym_10985 G g j ≤ G^[0] (aux_sym_10985 G g j + d) := Nat.le_add_right _ d
    have aux_sym_4939 := (h_step_21562 0 _ _ _ hs hs).2.2.2.2.2
    have aux_sym_7803 := (h_step_21562 1 _ _ _ aux_sym_4939 aux_sym_4939).2.2.2.1
    have hp := (h_step_21562 2 _ _ _ aux_sym_7803 (aux_sym_10764 aux_sym_4939 (by norm_num))).2.1
    have hd : d ≤ G^[3] (aux_sym_10985 G g j + d) := aux_sym_6294 3 (Nat.le_add_left d _)
    exact aux_sym_10764 (h_step_21562 3 _ _ _ hp hd).1 (by norm_num)

theorem aux_le_lem_4441 (aux_sym_8186 : auxDef_9374) (aux_sym_5952 : AuxNs156 1 G G') {g k : ℕ} (hk : k ≤ g) (d : ℕ) :
    G (aux_sym_10985 G g k + d) ≤ G' (g + d) := by
  obtain ⟨hlt, -, -, hmono, h_step_21562, -⟩ := aux_sym_8186 G aux_sym_5952.1
  have hs : aux_sym_10985 G g k + d ≤ G^[0] (aux_sym_10985 G g g + d) := Nat.add_le_add_right (aux_mono_lem_32 hlt g hk) d
  exact ((h_step_21562 0 _ _ _ hs hs).2.2.2.2.2.trans (hmono 1 99 _ _ (by norm_num) le_rfl)).trans
    (aux_le_lem_10006 aux_sym_8186 aux_sym_5952 g d)

theorem aux_le_lem_3840 (aux_sym_8186 : auxDef_9374) (aux_sym_5952 : AuxNs156 1 G G') {g k m : ℕ} (hk : k ≤ g)
    (hm : m ≤ aux_sym_10985 G g k) :
    G (aux_sym_10985 G g k) * (2 ^ (G (aux_sym_10985 G g k) + 1) + 1) ^ (G (aux_sym_10985 G g k) + 1) ^ m ≤ G' g := by
  obtain ⟨hlt, -, -, hmono, h_step_21562, h_step_256, -⟩ := aux_sym_8186 G aux_sym_5952.1
  have aux_sym_10764 : ∀ {b x i j : ℕ}, x ≤ G^[i] b → i ≤ j → x ≤ G^[j] b := fun hx hij =>
    hx.trans (hmono _ _ _ _ hij le_rfl)
  have hy : aux_sym_10985 G g k ≤ aux_sym_10985 G g g := aux_mono_lem_32 hlt g hk
  have he : G (aux_sym_10985 G g k) ≤ G^[1] (aux_sym_10985 G g g) := aux_sym_5952.1.1 hy
  have h1 : 1 ≤ G^[3] (aux_sym_10985 G g g) := le_trans (by norm_num) (h_step_256 _)
  have he1 := (h_step_21562 3 _ _ _ (aux_sym_10764 he (by norm_num)) h1).1
  have h2 := (h_step_21562 4 _ _ _ he1 he1).2.2.2.1
  have h21 := (h_step_21562 5 _ _ _ h2 (aux_sym_10764 h1 (by norm_num))).1
  have hm' : m ≤ G^[6] (aux_sym_10985 G g g) := (hm.trans hy).trans (hmono 0 6 _ _ (by norm_num) le_rfl)
  have aux_sym_5406 := (h_step_21562 6 _ _ _ (aux_sym_10764 he1 (by norm_num)) hm').2.2.1
  have hpow2 := (h_step_21562 7 _ _ _ (aux_sym_10764 h21 (by norm_num)) aux_sym_5406).2.2.1
  have aux_sym_3246 := (h_step_21562 8 _ _ _ (aux_sym_10764 he (by norm_num)) hpow2).2.1
  exact (aux_sym_3246.trans (hmono 9 99 _ _ (by norm_num) le_rfl)).trans (aux_le_lem_10006 aux_sym_8186 aux_sym_5952 g 0)

end Bounds

theorem aux_lem_15347 {G : ℕ → ℕ} (hnext : AuxNs6205) (hG : ∀ b, b < G b) {g : ℕ} {Z K : Type} [Fintype Z]
    [DecidableEq Z] [Field K] [CharZero K] (z : Z → K) (aux_sym_5944 : Fintype.card Z ≤ g) :
    ∃ k ≤ g, ∃ (U : Finset Z) (H : Z → MvPolynomial Z ℤ), (∀ j, aux_sym_388 (aux_sym_10985 G g k) (H j)) ∧ mvpolyFinsetAevalDef_14 U H z ∧
      ¬ aux_sym_6190 (G (aux_sym_10985 G g k)) fun j : U => z j := by
  have key : ∀ m k (U : Finset Z) (H : Z → MvPolynomial Z ℤ), U.card ≤ m → k + U.card ≤ g →
      (∀ j, aux_sym_388 (aux_sym_10985 G g k) (H j)) → mvpolyFinsetAevalDef_14 U H z →
      ∃ k ≤ g, ∃ (U : Finset Z) (H : Z → MvPolynomial Z ℤ), (∀ j, aux_sym_388 (aux_sym_10985 G g k) (H j)) ∧
        mvpolyFinsetAevalDef_14 U H z ∧ ¬ aux_sym_6190 (G (aux_sym_10985 G g k)) fun j : U => z j := by
    intro m
    induction m with
    | zero =>
      intro k U H hU hk hH hE
      refine ⟨k, by omega, U, H, hH, hE, fun hx => ?_⟩
      obtain ⟨j, hj, -⟩ := hnext _ Z K U H z (fun j => aux_sym_6714 (hH j) (hG _).le) hE hx
      have := Finset.card_pos.2 ⟨j, hj⟩
      omega
    | succ m ih =>
      intro k U H hU hk hH hE
      by_cases hx : aux_sym_6190 (G (aux_sym_10985 G g k)) fun j : U => z j
      · obtain ⟨j, hj, H', h_step_47210, h_step_42058⟩ := hnext _ Z K U H z (fun j => aux_sym_6714 (hH j) (hG _).le) hE hx
        have hcard := Finset.card_erase_of_mem hj
        have := Finset.card_pos.2 ⟨j, hj⟩
        exact ih (k + 1) (U.erase j) H' (by omega) (by omega) h_step_47210 h_step_42058
      · exact ⟨k, by omega, U, H, hH, hE, hx⟩
  exact key _ 0 Finset.univ 0 le_rfl (by simpa using aux_sym_5944) (fun _ => ⟨by simp, by simp⟩) (mvpoly_finset_lem_2 z)

theorem sum_mem_of_number_field_place_lem (aux_sym_8186 : auxDef_9374) (hnext : AuxNs6205) (hgen : cardDef_2) (aux_sym_5406 : mvpolyFinsetProdDef_7)
    {G G' : ℕ → ℕ} (aux_sym_5952 : AuxNs156 1 G G') (g : ℕ) {Z σ ν : Type} [Fintype Z] [Fintype σ] [DecidableEq σ] [Fintype ν]
    [DecidableEq ν] (ρ : ν → MvPolynomial (Z ⊕ σ ⊕ ν) ℤ) (hcard : Fintype.card (Z ⊕ σ ⊕ ν) ≤ g)
    (hρ : ∀ i, aux_sym_388 g (ρ i)) {F : Type} [Field F] [NumberField F] (K : ℕ → ℝ) (err : ℝ)
    (hK : ∀ k ≤ g, K (aux_sym_10985 G g k) ≤ 3 * (g + 1) * err)
    (hF : ∀ (n : ℕ) (σ' ν' : Type) [Fintype σ'] [DecidableEq σ'] [Fintype ν'] [DecidableEq ν']
      (ρ' : ν' → MvPolynomial (σ' ⊕ ν') ℤ), g ≤ n → Fintype.card (σ' ⊕ ν') ≤ n → (∀ i, aux_sym_388 n (ρ' i)) →
      ∀ (x : σ' ⊕ ν' → F) (v : σ' → σ' ⊕ ν' → F), AuxNs332 ρ' x v → aux_sym_6190 (G n) (x ∘ .inl) ∨
        ∀ (a : InfinitePlace F → σ' → σ' ⊕ ν') (b : FinitePlace F → σ' → σ' ⊕ ν'),
          (∀ w, matrixDetDef_2 x v (a w) ≠ 0) → (∀ w, matrixDetDef_2 x v (b w) ≠ 0) →
          aux_sym_5267 (matrixDetDef_2 x v) (fun I s => x (I s)) a b ≤ (1 / (n + 1) : ℝ) * ∑ l, logHeight₁ (x l) + K n)
    (z : Z → F) (T : Set ((σ ⊕ ν → F) × (σ → σ ⊕ ν → F))) (hT : ∀ p ∈ T, auxDef_11051 ρ z p.1 p.2)
    (hD : AuxNs235 (G' g) T) :
    ∃ p ∈ T, numberFieldDef_32 z p.1 p.2 ((1 / (g + 1) : ℝ) * (∑ j, logHeight₁ (z j) + ∑ l, logHeight₁ (p.1 l)) + err) := by
  classical
  have hlt := (aux_sym_8186 G aux_sym_5952.1).1
  have hc := hcard
  simp only [Fintype.card_sum] at hc
  have aux_sym_5944 : Fintype.card Z ≤ g := by omega
  obtain ⟨k, hk, U, H, hH, hE, h_step_16883⟩ := aux_lem_15347 (G := G) hnext hlt z aux_sym_5944
  have aux_sym_1930 : g + 3 * (g + 1) * g ≤ aux_sym_10985 G g k := aux_mono_lem_32 hlt g (Nat.zero_le k)
  have hgn : g ≤ aux_sym_10985 G g k := le_trans (Nat.le_add_right _ _) aux_sym_1930
  have h_step_25586 : ∀ j ∈ U, z j ≠ 0 := fun j hj =>
    aux_ne_zero_lem_241 (lt_of_le_of_lt (Nat.zero_le _) (hlt _)) h_step_16883 ⟨j, hj⟩
  have h_step_7259 : Fintype.card U ≤ Fintype.card Z := by simpa using Finset.card_le_univ U
  have hUc : Fintype.card U + Fintype.card {j // j ∉ U} = Fintype.card Z := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr (Equiv.sumCompl _)
  have hσ : 3 * (g + 1) * Fintype.card σ ≤ 3 * (g + 1) * g := Nat.mul_le_mul_left _ (by omega)
  have h_step_17498 : 3 * (g + 1) * (Fintype.card σ + Fintype.card ν) ≤ 3 * (g + 1) * g := Nat.mul_le_mul_left _ (by omega)
  obtain ⟨p, hpT, h_step_51368⟩ := hgen (G (aux_sym_10985 G g k)) (3 * (g + 1)) U σ ν F (fun j : U => z j) T h_step_16883
    (aux_lem_23173 hD (aux_le_lem_3840 aux_sym_8186 aux_sym_5952 hk (by omega)))
  obtain ⟨R, V, hR, h_step_37986, h_step_42791⟩ := aux_sym_5406 (aux_sym_10985 G g k) (3 * (g + 1)) Z σ ν F ρ U H z (fun i => (p i).1)
    (fun i => (p i).2) (fun i => aux_sym_6714 (hρ i) hgn) hH hE (fun i => hT _ (hpT i))
  have h_step_32987 : Fintype.card ((U ⊕ Fin (3 * (g + 1)) × σ) ⊕ {j // j ∉ U} ⊕ Fin (3 * (g + 1)) × ν) ≤
      aux_sym_10985 G g k := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    rw [Nat.mul_add] at h_step_17498
    omega
  rcases hF (aux_sym_10985 G g k) _ _ R hgn h_step_32987 hR _ V h_step_37986 with hex | hbound
  · exact absurd hex h_step_51368
  refine (exists_of_place_sum_lem (by omega : 0 < 3 * (g + 1)) z (fun i => (p i).1) (fun i => (p i).2)
    (fun i => (1 / (g + 1) : ℝ) * (∑ j, logHeight₁ (z j) + ∑ l, logHeight₁ ((p i).1 l)) + err) ?_).elim
    fun i hi => ⟨p i, hpT i, hi⟩
  intro a b ha hb
  have h1 := sum_le_of_place_prod_lem h_step_25586 ?hX₁ ?hX₂ h_step_42791 a b ha hb
  case hX₁ => exact fun _ _ => rfl
  case hX₂ => exact fun I q => by rcases h : I q.1 q.2 with s | m <;> simp [h]
  have h2 := hbound _ _ (fun w => ne_zero_of_prod_lem h_step_25586 h_step_42791 fun i => ha i w)
    (fun w => ne_zero_of_prod_lem h_step_25586 h_step_42791 fun i => hb i w)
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
  have hng : (g : ℝ) + 1 ≤ aux_sym_10985 G g k + 1 := by exact_mod_cast Nat.add_le_add_right hgn 1
  have aux_sym_1386 : 1 / ((aux_sym_10985 G g k : ℝ) + 1) ≤ 1 / ((g : ℝ) + 1) := one_div_le_one_div_of_le hg0 hng
  have aux_sym_5010 : 1 / ((aux_sym_10985 G g k : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg (aux_sym_10985 G g k) : (0 : ℝ) ≤ _)]
  have h4 : 1 / ((aux_sym_10985 G g k : ℝ) + 1) * (∑ j, logHeight₁ (z j) + ∑ i, ∑ l, logHeight₁ ((p i).1 l)) ≤
      ∑ j, logHeight₁ (z j) + 1 / ((g : ℝ) + 1) * ∑ i, ∑ l, logHeight₁ ((p i).1 l) := by
    rw [mul_add]
    nlinarith [mul_le_mul_of_nonneg_right aux_sym_1386 hB, mul_le_mul_of_nonneg_right aux_sym_5010 hA]
  have hsum : ∑ i : Fin (3 * (g + 1)), (1 / ((g : ℝ) + 1) * (∑ j, logHeight₁ (z j) + ∑ l, logHeight₁ ((p i).1 l)) +
      err) = 3 * ∑ j, logHeight₁ (z j) + 1 / ((g : ℝ) + 1) * ∑ i, ∑ l, logHeight₁ ((p i).1 l) +
        3 * (g + 1) * err := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul]
    push_cast
    field_simp
  rw [hsum]
  linarith

end AuxNs4667

open AuxNs4667 in
theorem aux_lem_21283 : AuxNs4667 := by
  intro aux_sym_8186 hnext hgen aux_sym_5406 G G' aux_sym_5952
  have hL : ∀ (F : Type) [Field F] [NumberField F], 0 ≤ Real.log |(discr F : ℝ)| := fun F _ _ =>
    Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  refine ⟨fun hF g Z σ ν _ _ _ _ _ ρ hcard hρ F _ _ _ z T hT hD => ?_,
    fun hF g Z σ ν _ _ _ _ _ ρ hcard hρ F _ _ hd z T hT hD => ?_⟩
  · refine sum_mem_of_number_field_place_lem aux_sym_8186 hnext hgen aux_sym_5406 aux_sym_5952 g ρ hcard hρ
      (fun n => (G (n + finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|)) _ (fun k hk => ?_)
      (fun n σ' ν' _ _ _ _ ρ' _ hc hb x v ht => hF n σ' ν' ρ' hc hb F x v ht) z T hT hD
    have h1 : (G (aux_sym_10985 G g k + finrank ℚ F) : ℝ) ≤ G' (g + finrank ℚ F) := by
      exact_mod_cast aux_le_lem_4441 aux_sym_8186 aux_sym_5952 hk (finrank ℚ F)
    have hl := hL F
    have h0 : (0 : ℝ) ≤ G' (g + finrank ℚ F) := Nat.cast_nonneg _
    show (G (aux_sym_10985 G g k + finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤
      3 * (g + 1) * ((G' (g + finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|))
    have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : (0 : ℝ) ≤ 1 + Real.log |(discr F : ℝ)|)
    have h3 : (0 : ℝ) ≤ (G' (g + finrank ℚ F) : ℝ) * (1 + Real.log |(discr F : ℝ)|) := by positivity
    have hg : (1 : ℝ) ≤ 3 * (g + 1) := by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
    nlinarith
  · refine sum_mem_of_number_field_place_lem aux_sym_8186 hnext hgen aux_sym_5406 aux_sym_5952 g ρ hcard hρ (fun n => Real.log |(discr F : ℝ)| + G n) _
      (fun k hk => ?_) (fun n σ' ν' _ _ _ _ ρ' hgn hc hb x v ht =>
        (hF n σ' ν' ρ' hc hb F (hd.trans hgn) x v ht).imp_right fun h a b ha hb =>
          (h a b ha hb).trans_eq (by ring)) z T hT hD
    have h1 : (G (aux_sym_10985 G g k) : ℝ) ≤ G' g := by
      exact_mod_cast aux_le_lem_4441 aux_sym_8186 aux_sym_5952 hk 0
    have hl := hL F
    have hg : (0 : ℝ) < g + 1 := by positivity
    show Real.log |(discr F : ℝ)| + G (aux_sym_10985 G g k) ≤
      3 * (g + 1) * (Real.log |(discr F : ℝ)| / (g + 1) + G' g)
    have h3 : 3 * ((g : ℝ) + 1) * (Real.log |(discr F : ℝ)| / (g + 1)) = 3 * Real.log |(discr F : ℝ)| := by
      field_simp
    have h4 : (G' g : ℝ) ≤ 3 * (g + 1) * G' g := by
      nlinarith [(Nat.cast_nonneg (G' g) : (0 : ℝ) ≤ _), (Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
    rw [mul_add, h3]
    linarith

end AuxNs3019.aux_sym_2892
