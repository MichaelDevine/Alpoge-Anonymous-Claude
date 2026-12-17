import Proofs.NumberField.NumberFieldPlaceMvpoly145
import Proofs.NumberField.NumberFieldPlaceMvpolyLe85

section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs5223
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField
open aux_sym_5167.aux_sym_349 (aux_sym_2211)
open aux_sym_5167.E.AuxNs5223 (auxDef_1121 auxDef_12142 aux_sym_6521 aux_sym_1981 aux_sym_6686 aux_sym_10288 aux_sym_1369 auxDef_12700)

namespace AuxNs2984

section h_step_26727
variable {F : Type} [Field F] [NumberField F]

theorem aux_eq_zero_lem_274 {x : 𝓞 F} (hx : house (x : F) ≤ 1) : aux_sym_2211 x = 0 := by
  simp [aux_sym_2211, max_eq_left hx]

theorem aux_eq_zero_lem_136 {x : 𝓞 F} (hx : x = 0 ∨ x = 1 ∨ x = -1) : aux_sym_2211 x = 0 := by
  apply aux_eq_zero_lem_274
  rcases hx with rfl | rfl | rfl
  · have h := house_intCast (K := F) 0
    simp at h
    simp [h]
  · have h := house_intCast (K := F) 1
    simp at h
    simp [h]
  · have h := house_intCast (K := F) (-1)
    simp at h
    simp [h]

theorem aux_le_lem_7573 (x : 𝓞 F) : 0 ≤ aux_sym_2211 x := Real.log_nonneg (le_max_left _ _)

end h_step_26727

section Weights
variable {ι : Type}

theorem aux_sym_420 (n k : ℕ) (τ : ι → ℝ) (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) (l : ι) : aux_sym_10288 n k τ l ≤
    (n + 1) * k ^ 2 := by
  unfold aux_sym_10288 aux_sym_6686
  apply Nat.ceil_le.mpr
  push_cast
  have h1 := (hτ l).2
  have h2 : (0 : ℝ) ≤ (n + 1) * k ^ 2 := by positivity
  nlinarith

theorem finsupp_sum_le_lem_7 (w : ι → ℕ) (K : ℕ) (hw : ∀ l, w l ≤ K) (a : ι →₀ ℕ) :
    Finsupp.weight w a ≤ K * a.sum fun _ e => e := by
  rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [smul_eq_mul, mul_comm K]
  exact Nat.mul_le_mul_left _ (hw l)

end Weights

section mvpolyDef_181
variable {ι : Type} {s : ℕ}

def finsuppDef_43 (a : ι →₀ ℕ) (e : ℕ) : auxDef_1121 ι Unit s →₀ ℕ :=
  Finsupp.mapDomain Sum.inl a + Finsupp.single (aux_sym_6521 : auxDef_1121 ι Unit s) e

theorem aux_eq_lem_5301 (a : ι →₀ ℕ) (e : ℕ) (l : ι) : finsuppDef_43 (s := s) a e (Sum.inl l) = a l := by
  simp [finsuppDef_43, Finsupp.mapDomain_apply_of_injective Sum.inl_injective, aux_sym_6521]

theorem sum_eq_lem_895 (a : ι →₀ ℕ) (e : ℕ) :
    ((finsuppDef_43 (s := s) a e).sum fun _ e => e) = (a.sum fun _ e => e) + e := by
  unfold finsuppDef_43
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]

theorem aux_lem_6772 (w : ι → ℕ) (E : ℕ) {a b : ι →₀ ℕ}
    (h : finsuppDef_43 (s := s) a (E - Finsupp.weight w a) = finsuppDef_43 (s := s) b (E - Finsupp.weight w b)) :
        a = b := by
  ext l
  rw [← aux_eq_lem_5301 (s := s) a (E - Finsupp.weight w a) l, h, aux_eq_lem_5301]

theorem aux_sym_1528 {R : Type} [CommSemiring R] (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι R)
    (b : auxDef_1121 ι Unit s →₀ ℕ) :
    (aux_decl_569 (s := s) w E U).coeff b = 0 ∨ ∃ a, (aux_decl_569 (s := s) w E U).coeff b = U.coeff a := by
  classical
  have hsum : (aux_decl_569 (s := s) w E U).coeff b =
      ∑ a ∈ U.support, if finsuppDef_43 (s := s) a (E - Finsupp.weight w a) = b then U.coeff a else 0 := by
    unfold aux_decl_569
    rw [coeff_sum]
    simp only [coeff_monomial, finsuppDef_43]
    exact Finset.sum_congr rfl fun a _ => by congr
  rw [hsum]
  by_cases h : ∃ a ∈ U.support, finsuppDef_43 (s := s) a (E - Finsupp.weight w a) = b
  · obtain ⟨a, ha, hab⟩ := h
    right
    refine ⟨a, ?_⟩
    rw [Finset.sum_eq_single_of_mem a ha (fun a' _ aux_sym_8036 => by
      rw [ite_eq_right_iff]
      intro h'
      exact (aux_sym_8036 (aux_lem_6772 w E (h'.trans hab.symm))).elim),
      ite_eq_left_iff.mpr fun h' => (h' hab).elim]
  · left
    refine Finset.sum_eq_zero fun a ha => by
      rw [ite_eq_right_iff]
      intro h'
      exact (h ⟨a, ha, h'⟩).elim

theorem mvpoly_le_lem_94 {R : Type} [CommSemiring R] (w : ι → ℕ) (E D : ℕ) (U : MvPolynomial ι R)
    (hU : U.totalDegree ≤ D) : (aux_decl_569 (s := s) w E U).totalDegree ≤ D + E := by
  unfold aux_decl_569
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  refine (totalDegree_monomial_le _ _).trans ?_
  change ((finsuppDef_43 (s := s) a (E - Finsupp.weight w a)).sum fun _ e => e) ≤ D + E
  rw [sum_eq_lem_895]
  exact Nat.add_le_add ((le_totalDegree ha).trans hU) (Nat.sub_le _ _)

end mvpolyDef_181

section Small
variable {σ R : Type} [CommRing R]

theorem mvpoly_le_lem_89 (v : σ) : (X v : MvPolynomial σ R).totalDegree ≤ 1 := by
  refine (totalDegree_monomial_le _ _).trans ?_
  simp [Finsupp.sum_single_index]

theorem mvpoly_le_lem_98 (a b : σ) : (X a * X b : MvPolynomial σ R).totalDegree ≤ 2 :=
  (totalDegree_mul _ _).trans (Nat.add_le_add (mvpoly_le_lem_89 a) (mvpoly_le_lem_89 b))

theorem mvpoly_finsupp_eq_lem_5 (a b : σ) :
    (X a * X b : MvPolynomial σ R) = monomial (Finsupp.single a 1 + Finsupp.single b 1) 1 := by
  rw [X, X, monomial_mul_monomial, one_mul]

theorem mvpoly_coeff_eq_zero_lem_10 (v a b : σ) (hva : v ≠ a) (hvb : v ≠ b) (m : σ →₀ ℕ) :
    (X v - X a * X b : MvPolynomial σ R).coeff m = 0 ∨
        (X v - X a * X b : MvPolynomial σ R).coeff m = 1 ∨
      (X v - X a * X b : MvPolynomial σ R).coeff m = -1 := by
  classical
  have aux_sym_8036 : Finsupp.single v 1 ≠ Finsupp.single a 1 + Finsupp.single b 1 := by
    intro h
    have := congrArg (fun f => f v) h
    simp [Ne.symm hva, Ne.symm hvb] at this
  rw [mvpoly_finsupp_eq_lem_5, MvPolynomial.coeff_sub, coeff_X, coeff_monomial]
  split_ifs with h1 h2 h2
  · exact absurd (h1.trans h2.symm) aux_sym_8036
  · simp
  · simp
  · simp

theorem mvpoly_coeff_eq_zero_lem_6 (c t d a : σ) (hcd : c ≠ d) (hca : c ≠ a) (m : σ →₀ ℕ) :
    (X c * X t + X d * X a - 1 : MvPolynomial σ R).coeff m = 0 ∨
      (X c * X t + X d * X a - 1 : MvPolynomial σ R).coeff m = 1 ∨
      (X c * X t + X d * X a - 1 : MvPolynomial σ R).coeff m = -1 := by
  classical
  have h12 : Finsupp.single c 1 + Finsupp.single t 1 ≠ Finsupp.single d 1 + Finsupp.single a 1 := by
    intro h
    have := congrArg (fun f => f c) h
    simp [Finsupp.single_apply, Ne.symm hcd, Ne.symm hca] at this
  have h1 : Finsupp.single c 1 + Finsupp.single t 1 ≠ 0 := by
    intro h
    have := congrArg (fun f => f c) h
    simp at this
  have h2 : Finsupp.single d 1 + Finsupp.single a 1 ≠ 0 := by
    intro h
    have := congrArg (fun f => f d) h
    simp at this
  rw [mvpoly_finsupp_eq_lem_5, mvpoly_finsupp_eq_lem_5, MvPolynomial.coeff_sub, MvPolynomial.coeff_add, coeff_monomial,
      coeff_monomial,
    MvPolynomial.coeff_one]
  split_ifs with e1 e2 aux_sym_7858 aux_sym_7858 e2 aux_sym_7858 aux_sym_7858
  · exact absurd (e1.trans e2.symm) h12
  · exact absurd (e1.trans e2.symm) h12
  · exact absurd (e1.trans aux_sym_7858.symm) h1
  · simp
  · exact absurd (e2.trans aux_sym_7858.symm) h2
  · simp
  · simp
  · simp

end Small

section Slow
variable {F : Type} [Field F] [NumberField F] {σ : Type}

theorem of_mvpoly_coeff_lem_13 (K Q : ℕ) (J : ℝ) (P : MvPolynomial σ (𝓞 F)) (hK : 2 ≤ K) (aux_sym_5952 : 0 ≤ J)
    (hP : P.totalDegree ≤ 2) (hc : ∀ m, P.coeff m = 0 ∨ P.coeff m = 1 ∨ P.coeff m = -1) :
        numberFieldMvpolyCoeffDef_7 K Q J P := by
  refine ⟨hP.trans hK, fun m => ?_⟩
  rw [aux_eq_zero_lem_136 (hc m), mul_zero]
  exact aux_sym_5952

end Slow

theorem aux_le_lem_3311 (n k : ℕ) (hk : 1 ≤ k) (hnk : n ≤ k) : k + (n + 1) * k ^ 2 * k ≤ aux_sym_1369 k := by
  unfold aux_sym_1369
  have h1 : k ≤ k ^ 8 := Nat.le_self_pow (by norm_num) k
  have h2 : (n + 1) * k ^ 2 * k ≤ 2 * k ^ 8 :=
    calc (n + 1) * k ^ 2 * k ≤ (2 * k) * k ^ 2 * k := by gcongr; omega
      _ = 2 * k ^ 4 := by ring
      _ ≤ 2 * k ^ 8 := by gcongr; omega
  omega

end AuxNs2984

open AuxNs2984 in
theorem aux_lem_25721 : numberFieldMvpolyDef_19 := by
  intro F _ _ ι κ n s k hn hnk aux_sym_10966 Q' J ρ u τ aux_sym_5952 hQ hτ hρ i
  have hk : 1 ≤ k := le_trans hn hnk
  have aux_sym_9897 : (1 : ℝ) ≤ (auxDef_12700 k : ℝ) := by
    unfold auxDef_12700
    exact_mod_cast (by omega : 1 ≤ 4 * k)
  have hJ' : 0 ≤ (auxDef_12700 k : ℝ) * J := mul_nonneg (Nat.cast_nonneg _) aux_sym_5952.le
  have hK : 2 ≤ aux_sym_1369 k := by
    unfold aux_sym_1369
    have : 1 ≤ k ^ 8 := Nat.one_le_pow _ _ hk
    omega
  rcases i with i | ⟨⟨j, f⟩, a⟩
  · show numberFieldMvpolyCoeffDef_7 (aux_sym_1369 k) Q' (auxDef_12700 k * J) (aux_decl_569 (s := s) (aux_sym_10288 n k τ) (auxDef_7055 n k τ ρ i) (ρ i))
    have hE : auxDef_7055 n k τ ρ i ≤ (n + 1) * k ^ 2 * k := by
      unfold auxDef_7055
      refine Finset.sup_le fun b hb => ?_
      exact (finsupp_sum_le_lem_7 _ _ (aux_sym_420 n k τ hτ) b).trans
        (Nat.mul_le_mul_left _ ((le_totalDegree hb).trans (hρ i).1))
    refine ⟨(mvpoly_le_lem_94 _ _ k _ (hρ i).1).trans ?_, fun b => ?_⟩
    · exact (Nat.add_le_add_left hE k).trans (aux_le_lem_3311 n k hk hnk)
    · rcases aux_sym_1528 (s := s) (aux_sym_10288 n k τ) (auxDef_7055 n k τ ρ i) (ρ i) b with h | ⟨c, h⟩
      · rw [h, aux_eq_zero_lem_136 (Or.inl rfl), mul_zero]
        exact hJ'
      · rw [h]
        have aux_sym_9943 : (Q' : ℝ) ≤ aux_sym_10966 := by exact_mod_cast (by omega : Q' ≤ aux_sym_10966)
        calc (Q' : ℝ) * aux_sym_2211 ((ρ i).coeff c) ≤ aux_sym_10966 * aux_sym_2211 ((ρ i).coeff c) :=
              mul_le_mul_of_nonneg_right aux_sym_9943 (aux_le_lem_7573 _)
          _ ≤ J := (hρ i).2 c
          _ ≤ auxDef_12700 k * J := le_mul_of_one_le_left aux_sym_5952.le aux_sym_9897
  · fin_cases a
    · show numberFieldMvpolyCoeffDef_7 (aux_sym_1369 k) Q' (auxDef_12700 k * J) (X (Sum.inl (u j)) - X (aux_sym_1981 j f 0) * X (aux_sym_1981 j f 1))
      refine of_mvpoly_coeff_lem_13 _ _ _ _ hK hJ' ?_
          (mvpoly_coeff_eq_zero_lem_10 _ _ _ (by simp [aux_sym_1981]) (by simp [aux_sym_1981]))
      exact (totalDegree_sub _ _).trans (max_le ((mvpoly_le_lem_89 _).trans (by norm_num))
        (mvpoly_le_lem_98 _ _))
    · show numberFieldMvpolyCoeffDef_7 (aux_sym_1369 k) Q' (auxDef_12700 k * J) (X (aux_sym_1981 j f 2) * X aux_sym_6521 + X (aux_sym_1981 j f 3) * X (aux_sym_1981 j f 0) - 1)
      refine of_mvpoly_coeff_lem_13 _ _ _ _ hK hJ' ?_
        (mvpoly_coeff_eq_zero_lem_6 _ _ _ _ (by simp [aux_sym_1981]) (by simp [aux_sym_1981]))
      refine (totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans
        (max_le (mvpoly_le_lem_98 _ _) (mvpoly_le_lem_98 _ _))) ?_)
      rw [totalDegree_one]
      norm_num

end aux_sym_5167.aux_sym_10058.AuxNs5223

end

end

section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs5223
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField
open aux_sym_5167.E.AuxNs5223 (auxDef_1121 auxDef_12142 aux_sym_6521 aux_sym_1981 aux_sym_6686 auxDef_6706 aux_sym_10288 aux_sym_1369 auxDef_12700 auxDef_709 aux_decl_585 auxDef_6641 aux_sym_671 aux_sym_6111)

namespace AuxNs5294

section Hom
variable {ι : Type} {s : ℕ}

theorem finsupp_aeval_lem_4 {R A : Type} [CommSemiring R] [CommSemiring A] [Algebra R A]
    (x : ι → A) (T : A)
    (w : ι → ℕ) (a : ι →₀ ℕ) (c : R) :
    aeval (fun i => x i * T ^ w i) (monomial a c) =
        aeval x (monomial a c) * T ^ Finsupp.weight w a := by
  rw [aeval_monomial, aeval_monomial, Finsupp.prod, Finsupp.prod, Finsupp.weight_apply, Finsupp.sum]
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, smul_eq_mul]
  rw [Finset.prod_pow_eq_pow_sum]
  have hs : ∑ i ∈ a.support, w i * a i = ∑ i ∈ a.support, a i * w i :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hs]
  ring

theorem coeff_finsupp_eq_of_mvpoly_lem_6 {R : Type} [CommSemiring R] (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι R) :
    aux_decl_569 (s := s) w E U = ∑ a ∈ U.support,
      rename Sum.inl (monomial a (U.coeff a)) * X
          (aux_sym_6521 : auxDef_1121 ι Unit s) ^ (E - Finsupp.weight w a) := by
  unfold aux_decl_569
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [rename_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one]

theorem aeval_eq_of_mvpoly_finsupp_lem {R A : Type} [CommSemiring R] [CommSemiring A] [Algebra R A] (w : ι → ℕ) (E : ℕ)
    (U : MvPolynomial ι R) (x : auxDef_1121 ι Unit s → A) (y : ι → A)
    (hx : ∀ i, x (Sum.inl i) = y i * x aux_sym_6521 ^ w i)
    (hE : ∀ a ∈ U.support, Finsupp.weight w a ≤ E) :
    aeval x (aux_decl_569 (s := s) w E U) = x aux_sym_6521 ^ E * aeval y U := by
  have hxl : x ∘ Sum.inl = fun i => y i * x aux_sym_6521 ^ w i := funext hx
  conv_rhs => rw [U.as_sum]
  rw [coeff_finsupp_eq_of_mvpoly_lem_6, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [map_mul, map_pow, aeval_X, aeval_rename, hxl, finsupp_aeval_lem_4, mul_assoc, ← pow_add,
    Nat.add_sub_cancel' (hE a ha), mul_comm]

end Hom

section Field
variable {F : Type} [Field F] [NumberField F] {ι κ : Type} {s : ℕ}

omit [NumberField F] in
theorem aeval_eq_of_mvpoly_lem_3 (z : ι → 𝓞 F) (U : MvPolynomial ι (𝓞 F)) :
    aeval (fun i => (z i : F)) U = ((eval z U : 𝓞 F) : F) := by
  have h := aeval_algebraMap_apply F z U
  rw [← coe_aeval_eq_eval]
  exact h

def aux_sym_296 (n k q : ℕ) (J : ℝ) (τ : ι → ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (c : ℕ → 𝓞 F) :
    auxDef_1121 ι Unit s → F :=
  fun l => (auxDef_10073 n k q J z u c l : F) / (q : F) ^ auxDef_12334 n k q J τ z u l

theorem aux_eq_lem_721 (n k q : ℕ) (J : ℝ) (τ : ι → ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (c : ℕ → 𝓞 F) :
    aux_sym_296 (s := s) n k q J τ z u c aux_sym_6521 = 1 / (q : F) ^ aux_sym_6111 n k q J := by
  simp [aux_sym_296, auxDef_10073, auxDef_12334, aux_sym_6521]

theorem aux_lem_12323 (n k q : ℕ) (J : ℝ) (τ : ι → ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (c : ℕ → 𝓞 F) (l : ι) :
    aux_sym_296 (s := s) n k q J τ z u c (Sum.inl l) =
      (z l : F) * aux_sym_296 (s := s) n k q J τ z u c aux_sym_6521 ^ aux_sym_10288 n k τ l := by
  rw [aux_eq_lem_721, div_pow, one_pow, mul_one_div, ← pow_mul]
  rfl

theorem aeval_eq_zero_of_mvpoly_eval_lem {n k q : ℕ} {J : ℝ} {τ : ι → ℝ} {z : ι → 𝓞 F} {u : ℕ → ι} {c : ℕ → 𝓞 F}
    {ρ : κ → MvPolynomial ι (𝓞 F)} (hρ : ∀ i, eval z (ρ i) = 0) (i : κ) :
    aeval (aux_sym_296 (s := s) n k q J τ z u c)
        (aux_decl_569 (s := s) (aux_sym_10288 n k τ) (auxDef_7055 n k τ ρ i) (ρ i)) = 0 := by
  have hE : ∀ a ∈ (ρ i).support, Finsupp.weight (aux_sym_10288 n k τ) a ≤ auxDef_7055 n k τ ρ i := fun a ha =>
    Finset.le_sup (f := fun a => Finsupp.weight (aux_sym_10288 n k τ) a) ha
  rw [aeval_eq_of_mvpoly_finsupp_lem (aux_sym_10288 n k τ) (auxDef_7055 n k τ ρ i) (ρ i) _ (fun l => (z l : F))
      (aux_lem_12323 n k q J τ z u c) hE,
    aeval_eq_of_mvpoly_lem_3, hρ i]
  simp

theorem mvpoly_aeval_eq_zero_lem_10 {n k q : ℕ} {J : ℝ} {τ : ι → ℝ} {z : ι → 𝓞 F} {u : ℕ → ι} {c : ℕ → 𝓞 F}
    (hq : (q : F) ≠ 0) (j : Fin s) :
    aeval (aux_sym_296 (s := s) n k q J τ z u c)
      (X (Sum.inl (u j)) - X (aux_sym_1981 j () 0) * X (aux_sym_1981 j () 1) :
          MvPolynomial (auxDef_1121 ι Unit s) (𝓞 F)) = 0 := by
  rw [map_sub, map_mul, aeval_X, aeval_X, aeval_X]
  simp [aux_sym_296, auxDef_10073, auxDef_12334, aux_sym_1981]
  field_simp
  ring

theorem mvpoly_aeval_eq_zero_lem_13 {n k q : ℕ} {J : ℝ} {τ : ι → ℝ} {z : ι → 𝓞 F} {u : ℕ → ι} {c : ℕ → 𝓞 F}
    (hq : (q : F) ≠ 0) (j : Fin s) :
    aeval (aux_sym_296 (s := s) n k q J τ z u c)
      (X (aux_sym_1981 j () 2) * X aux_sym_6521 + X (aux_sym_1981 j () 3) * X (aux_sym_1981 j () 0) - 1 :
          MvPolynomial (auxDef_1121 ι Unit s) (𝓞 F)) = 0 := by
  rw [map_sub, map_add, map_mul, map_mul, aeval_X, aeval_X, aeval_X, aeval_X, map_one, aux_eq_lem_721]
  simp [aux_sym_296, auxDef_10073, auxDef_12334, aux_sym_1981]
  field_simp
  ring

end Field

end AuxNs5294

open AuxNs5294 in
theorem aux_lem_17385 : numberFieldMvpolyPrimeDef := by
  intro F _ _ ι κ n s k J z ρ u τ q c hq hρ
  have aux_sym_2439 : (q : F) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  refine ⟨fun i => ?_, fun j hj => ?_⟩
  · change aeval (aux_sym_296 n k q J τ z u c) (auxDef_2074 n k τ (auxDef_7055 n k τ ρ) ρ u i) = 0
    rcases i with i | ⟨⟨j, f⟩, a⟩
    · exact aeval_eq_zero_of_mvpoly_eval_lem hρ i
    · cases f
      fin_cases a
      · exact mvpoly_aeval_eq_zero_lem_10 aux_sym_2439 j
      · exact mvpoly_aeval_eq_zero_lem_13 aux_sym_2439 j
  · simp only [auxDef_11943, aux_sym_671, hj, ↓reduceDIte]
    rfl

end aux_sym_5167.aux_sym_10058.AuxNs5223

end

end

section

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs5223
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField
open aux_sym_5167.E.AuxNs5223 (aux_sym_6686 aux_sym_10288)

namespace AuxNs843

theorem aux_sym_420 {ι : Type} (n k : ℕ) (τ : ι → ℝ) (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) (l : ι) :
    aux_sym_10288 n k τ l ≤ (n + 1) * k ^ 2 := by
  unfold aux_sym_10288 aux_sym_6686
  rw [Nat.ceil_le]
  have h := (hτ l).2
  push_cast
  nlinarith [(hτ l).1, show (0 : ℝ) ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 by positivity]

theorem finsupp_sum_le_lem {ι : Type} (w : ι → ℕ) (C : ℕ) (hw : ∀ l, w l ≤ C) (a : ι →₀ ℕ) :
    Finsupp.weight w a ≤ C * a.sum fun _ e => e := by
  rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [smul_eq_mul, mul_comm C]
  exact Nat.mul_le_mul_left _ (hw l)

end AuxNs843

open AuxNs843 in
theorem aux_lem_25199 : numberFieldMvpolyRingHomDef_18 := by
  intro F _ _ ι κ n k τ ρ R _ σ hτ aux_sym_8921 i
  have hsub := support_map_subset σ (ρ i)
  refine ⟨?_, fun a ha => ?_, ?_⟩
  · exact Finset.sup_le fun a ha => (le_totalDegree (hsub ha)).trans (aux_sym_8921 i)
  · exact Finset.le_sup (f := fun a => Finsupp.weight (aux_sym_10288 n k τ) a) (hsub ha)
  · refine Finset.sup_le fun a ha => ?_
    calc Finsupp.weight (aux_sym_10288 n k τ) a ≤ (n + 1) * k ^ 2 * a.sum fun _ e => e :=
          finsupp_sum_le_lem _ _ (aux_sym_420 n k τ hτ) a
      _ ≤ (n + 1) * k ^ 2 * k := Nat.mul_le_mul_left _ ((le_totalDegree ha).trans (aux_sym_8921 i))
      _ = (n + 1) * k ^ 3 := by ring

end aux_sym_5167.aux_sym_10058.AuxNs5223

end

end

namespace aux_sym_5167.aux_sym_10058.AuxNs5223

theorem aux_sym_7519 : AuxNs1286 := aux_lem_30740 aux_lem_23513 aux_lem_2818 aux_lem_8254

theorem aux_sym_9300 : numberFieldMvpolyPrimeDef_2 := aux_lem_5095 aux_lem_25721 aux_lem_17385

theorem aux_lem_3953 : numberFieldMvpolyRingHomDef_8 := aux_lem_6875 aux_decl_402 aux_lem_25199

end aux_sym_5167.aux_sym_10058.AuxNs5223
