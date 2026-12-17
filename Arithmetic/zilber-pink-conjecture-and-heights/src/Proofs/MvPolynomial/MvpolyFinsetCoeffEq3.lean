import Proofs.MvPolynomial.MvpolyMatrixFinset2
import Proofs.MvPolynomial.MvpolyFinsetCoeffLe2

noncomputable section
namespace aux_sym_5167.AuxNs108.AuxNs5160
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037 aux_sym_5167.aux_sym_10678.AuxNs6472

theorem eq_of_mvpoly_lem_278 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) (P : MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_18 (rename f P) = mvpolyCoeffSumDef_18 P := by
  classical
  unfold mvpolyCoeffSumDef_18
  rw [support_rename_of_injective hf, Finset.sum_image fun m _ m' _ h => Finsupp.mapDomain_injective hf h]
  simp [coeff_rename_mapDomain f hf]

theorem le_of_mvpoly_lem_46 {σ : Type} (P Q : MvPolynomial σ ℤ) : mvpolyCoeffSumDef_18 (P - Q) ≤ mvpolyCoeffSumDef_18 P + mvpolyCoeffSumDef_18 Q := by
  rw [sub_eq_add_neg]
  exact (le_of_mvpoly_lem_32 _ _).trans (by rw [eq_of_mvpoly_lem_133])

theorem aux_lem_12292 {σ : Type} (n : σ) : aux_sym_270 2 1 (X n : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_X n).le, ?_⟩
  rw [X, aux_lem_10125]
  norm_num

theorem mvpoly_lem_124 {σ : Type} (n : σ) {t : ℤ} (ht : t.natAbs ≤ 1) : aux_sym_270 2 1 (X n - C t : MvPolynomial σ ℤ) := by
  refine ⟨(totalDegree_sub _ _).trans (max_le (totalDegree_X n).le (by rw [totalDegree_C]; omega)),
    (le_of_mvpoly_lem_46 _ _).trans ?_⟩
  rw [X, C_apply, aux_lem_10125, aux_lem_10125]
  norm_num
  omega

theorem aeval_of_mvpoly_lem_47 {σ τ : Type} {b : ℕ} (Φ : σ → MvPolynomial τ ℤ) (hΦ : ∀ m, aux_sym_270 2 1 (Φ m))
    {P : MvPolynomial σ ℤ} (hP : aux_sym_388 b P) :
    (aeval Φ P).totalDegree ≤ b ∧ mvpolyCoeffSumDef_18 (aeval Φ P) ≤ 2 ^ b * 2 ^ b := by
  have hm : ∀ m ∈ P.support, 1 * (m.sum fun _ e => e) ≤ b := fun m hm => by
    rw [one_mul]
    exact (le_totalDegree hm).trans hP.1
  rw [P.as_sum, map_sum]
  constructor
  · exact (totalDegree_finsetSum _ _).trans
      (Finset.sup_le fun m hm' => (mvpoly_aeval_le_lem_19 Φ hΦ m _).1.trans (hm m hm'))
  · refine (sum_le_of_mvpoly_finset_lem_16 _ _).trans ?_
    calc ∑ m ∈ P.support, mvpolyCoeffSumDef_18 (aeval Φ (monomial m (P.coeff m)))
        ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * 2 ^ b := Finset.sum_le_sum fun m hm' =>
          (mvpoly_aeval_le_lem_19 Φ hΦ m _).2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (hm m hm')))
      _ = (∑ m ∈ P.support, (P.coeff m).natAbs) * 2 ^ b := by rw [Finset.sum_mul]
      _ ≤ 2 ^ b * 2 ^ b := Nat.mul_le_mul_right _ hP.2

variable {k : Type} [Field k] {d N : ℕ} (𝓛 : AuxNs455 (Fin d) 0) (a : Fin d → k) (ξ : Fin N → MvPolynomial (Fin d) ℤ)

theorem aux_lem_10574 (l : Fin d) : aux_sym_270 2 1 (aux_sym_271 𝓛 a ξ l) := by
  by_cases h : l ∈ Finset.univ.map 𝓛.e
  · obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 h
    rw [aux_eq_lem_1527]
    exact aux_lem_12292 _
  · rw [aux_lem_15641 𝓛 a ξ ⟨l, h⟩, mvpolyDef_57]
    exact mvpoly_lem_124 _ (aux_le_lem_8672 a l)

theorem mvpoly_lem_132 (m : 𝓛.γ ⊕ Fin d) :
    aux_sym_270 2 1 (Sum.elim (fun g => X (.inl g)) (fun l => rename .inr (aux_sym_271 𝓛 a ξ l)) m :
      MvPolynomial (𝓛.γ ⊕ AuxNs985 𝓛 a ξ) ℤ) := by
  rcases m with g | l
  · exact aux_lem_12292 _
  · have h := aux_lem_10574 𝓛 a ξ l
    exact ⟨(totalDegree_rename_le _ _).trans h.1, by rw [Sum.elim_inr, eq_of_mvpoly_lem_278 Sum.inr_injective]; exact h.2⟩

theorem mvpoly_le_lem_353 {b : ℕ} {P : MvPolynomial (𝓛.γ ⊕ Fin d) ℤ} (hP : aux_sym_388 b P) :
    (lift 𝓛 a ξ P).totalDegree ≤ b ∧ mvpolyCoeffSumDef_18 (lift 𝓛 a ξ P) ≤ 2 ^ b * 2 ^ b :=
  aeval_of_mvpoly_lem_47 _ (mvpoly_lem_132 𝓛 a ξ) hP

theorem aux_sym_10023 {σ τ : Type} {f : σ → τ} (hf : Function.Injective f) {b : ℕ} {P : MvPolynomial σ ℤ}
    (hP : aux_sym_388 b P) : aux_sym_388 b (rename f P) :=
  ⟨(totalDegree_rename_le _ _).trans hP.1, (eq_of_mvpoly_lem_278 hf P).trans_le hP.2⟩

theorem aux_lem_1313 {g e : ℕ} (hg : 𝓛.AuxNs32 g) (h_step_7586 : e ≤ g) (hξ : ∀ i, aux_sym_388 e (ξ i)) (δ : AuxNs105 𝓛 a ξ) :
    aux_sym_388 (2 * g + 1) (aux_sym_2690 𝓛 a ξ δ) := by
  have h2 : ∀ n : ℕ, n ≤ g → 2 ^ n * 2 ^ n ≤ 2 ^ (2 * g) := fun n hn => by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : 2 ^ (2 * g + 1) = 2 ^ (2 * g) + 2 ^ (2 * g) := by ring
  have h4 : 1 ≤ 2 ^ (2 * g) := Nat.one_le_two_pow
  rcases δ with u | _ | z
  · have h := mvpoly_le_lem_353 𝓛 a ξ (hg.2.1 u.1)
    exact ⟨h.1.trans (by omega), h.2.trans ((h2 g le_rfl).trans (by omega))⟩
  · rw [aux_sym_2690, mvpolyDef_57, rename_X]
    refine ⟨(totalDegree_sub _ _).trans (max_le ((totalDegree_X _).trans_le (by omega)) (by simp)),
      (le_of_mvpoly_lem_46 _ _).trans ?_⟩
    rw [X, aux_lem_10125, mvpoly_eq_lem_190]
    omega
  · have h := mvpoly_le_lem_353 𝓛 a ξ (aux_sym_10023 Sum.inr_injective (hξ z.1))
    rw [aux_sym_2690, mvpolyDef_57, rename_X]
    refine ⟨(totalDegree_sub _ _).trans (max_le ((totalDegree_X _).trans_le (by omega)) (h.1.trans (by omega))),
      (le_of_mvpoly_lem_46 _ _).trans ?_⟩
    rw [X, aux_lem_10125]
    have := (h.2.trans (h2 e h_step_7586))
    simp only [Int.natAbs_one]
    omega

theorem aux_lem_22507 {g e : ℕ} (hg : 𝓛.AuxNs32 g) (h_step_7586 : e ≤ g) (hξ : ∀ i, aux_sym_388 e (ξ i)) :
    (aux_sym_2671 𝓛 a ξ).AuxNs32 (2 * g + 1) :=
  ⟨hg.1.trans (by omega), fun _ => ⟨by simp [aux_sym_2671], by simp [aux_sym_2671]⟩,
    fun j => aux_lem_1313 𝓛 a ξ hg h_step_7586 hξ (aux_sym_329 𝓛 a ξ j)⟩

theorem mvpoly_aeval_eq_lem_68 {e : ℕ} (he : 0 < e) (hξ : ∀ i, aux_sym_388 e (ξ i)) (l : AuxNs985 𝓛 a ξ) :
    ∃ P : MvPolynomial (Fin d) ℤ, aux_sym_388 e P ∧ aux_sym_296 𝓛 a ξ l = aeval a P := by
  have h2 : 2 ≤ 2 ^ e := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
  rcases l with j | j
  · refine ⟨X (𝓛.e j), ⟨(totalDegree_X _).trans_le he, ?_⟩, by simp [aux_sym_296]⟩
    have := (aux_lem_12292 (𝓛.e j)).2
    exact this.trans (by simpa using h2)
  · simp only [aux_sym_296, Sum.elim_inr]
    rcases aux_sym_329 𝓛 a ξ j with u | _ | z
    · have hs := mvpoly_lem_124 u.1 (t := -shift a u.1) (by simpa using aux_le_lem_8672 a u.1)
      refine ⟨X u.1 - C (-shift a u.1), ⟨hs.1.trans he, hs.2.trans (by simpa using h2)⟩, ?_⟩
      simp [aevalDef_19]
    · exact ⟨1, ⟨by simp, by rw [← mvpolyCoeffSumDef_18, mvpoly_eq_lem_190]; exact Nat.one_le_two_pow⟩, by simp [aevalDef_19]⟩
    · exact ⟨ξ z.1, hξ z.1, rfl⟩

end aux_sym_5167.AuxNs108.AuxNs5160
