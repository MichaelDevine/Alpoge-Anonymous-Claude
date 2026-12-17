module
public import Proofs.WittVector.WittNumberFieldPlace
public import Proofs.WittVector.WittMvpolyPoly17
public import Proofs.MvPolynomial.MvpolyFinsetCoeffLe2

public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.AuxNs207
open aux_sym_4249 aux_sym_5167.V.aux_sym_286 aux_sym_5167.V.aux_sym_286.WittMvpolyNs4
open aux_sym_5167.aux_sym_10678.Core (AuxNs400)
open Fintype (card)

section AuxNs6858
open MvPolynomial aux_sym_5167.aux_sym_10678.AuxNs6472
variable {σ τ : Type}

private def mvpolyCoeffSumDef_30 (q : Polynomial (MvPolynomial σ ℤ)) : ℕ :=
  ∑ k ∈ q.support, mvpolyCoeffSumDef_18 (q.coeff k)

private def mvpolyPolyCoeffDef_11 (n : ℕ) (q : Polynomial (MvPolynomial σ ℤ)) : Prop :=
  q.natDegree ≤ n ∧ (∀ k, (q.coeff k).totalDegree ≤ n) ∧ mvpolyCoeffSumDef_30 q ≤ 2 ^ n

private theorem coeff_sum_eq_of_mvpoly_lem_2 {q : Polynomial (MvPolynomial σ ℤ)} {S : Finset ℕ}
    (h : q.support ⊆ S) : mvpolyCoeffSumDef_30 q = ∑ k ∈ S, mvpolyCoeffSumDef_18 (q.coeff k) :=
  Finset.sum_subset h fun k _ hk => by rw [Polynomial.notMem_support_iff.1 hk, mvpoly_eq_zero_lem_60]

private theorem le_of_mvpoly_poly_lem_3 (p q : Polynomial (MvPolynomial σ ℤ)) :
    mvpolyCoeffSumDef_30 (p + q) ≤ mvpolyCoeffSumDef_30 p + mvpolyCoeffSumDef_30 q := by
  classical
  rw [coeff_sum_eq_of_mvpoly_lem_2 (Polynomial.support_add (p := p) (q := q)),
    coeff_sum_eq_of_mvpoly_lem_2 (Finset.subset_union_left (s₂ := q.support)),
    coeff_sum_eq_of_mvpoly_lem_2 (Finset.subset_union_right (s₁ := p.support)),
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ => by rw [Polynomial.coeff_add]; exact le_of_mvpoly_lem_32 _ _

private theorem sum_le_of_mvpoly_poly_lem_2 {ι : Type} (s : Finset ι)
    (f : ι → Polynomial (MvPolynomial σ ℤ)) :
    mvpolyCoeffSumDef_30 (∑ j ∈ s, f j) ≤ ∑ j ∈ s, mvpolyCoeffSumDef_30 (f j) := by
  classical
  refine Finset.induction_on s (by simp [mvpolyCoeffSumDef_30]) fun a s ha ih => ?_
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (le_of_mvpoly_poly_lem_3 _ _).trans (Nat.add_le_add_left ih _)

private theorem poly_eq_of_mvpoly_lem_23 (k : ℕ) (c : MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_30 (Polynomial.monomial k c) = mvpolyCoeffSumDef_18 c := by
  rw [coeff_sum_eq_of_mvpoly_lem_2 (Polynomial.support_monomial_subset k c), Finset.sum_singleton,
    Polynomial.coeff_monomial_same]

private theorem le_of_mvpoly_poly_lem_13 (p q : Polynomial (MvPolynomial σ ℤ)) :
    mvpolyCoeffSumDef_30 (p * q) ≤ mvpolyCoeffSumDef_30 p * mvpolyCoeffSumDef_30 q := by
  calc mvpolyCoeffSumDef_30 (p * q)
      = mvpolyCoeffSumDef_30 (∑ i ∈ p.support, ∑ j ∈ q.support,
          Polynomial.monomial (i + j) (p.coeff i * q.coeff j)) := by
        congr 1
        conv_lhs => rw [p.as_sum_support, q.as_sum_support]
        rw [Finset.sum_mul]
        simp_rw [Finset.mul_sum, Polynomial.monomial_mul_monomial]
    _ ≤ ∑ i ∈ p.support, ∑ j ∈ q.support, mvpolyCoeffSumDef_18 (p.coeff i) * mvpolyCoeffSumDef_18 (q.coeff j) :=
        (sum_le_of_mvpoly_poly_lem_2 _ _).trans <| Finset.sum_le_sum fun i _ =>
          (sum_le_of_mvpoly_poly_lem_2 _ _).trans <| Finset.sum_le_sum fun j _ =>
            (poly_eq_of_mvpoly_lem_23 _ _).trans_le (le_of_mvpoly_lem_131 _ _)
    _ = mvpolyCoeffSumDef_30 p * mvpolyCoeffSumDef_30 q := by rw [mvpolyCoeffSumDef_30, mvpolyCoeffSumDef_30, Finset.sum_mul_sum]

private theorem le_of_mvpoly_lem_15 (f : σ → τ) (P : MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_18 (rename f P) ≤ mvpolyCoeffSumDef_18 P := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (sum_le_of_mvpoly_finset_lem_16 _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [rename_monomial, aux_lem_10125]

private theorem aux_sym_6714 {m n : ℕ} {P : MvPolynomial σ ℤ} (h : m ≤ n)
    (hP : aux_sym_388 m P) :
    aux_sym_388 n P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem aux_lem_8754 {m n : ℕ} {P Q : MvPolynomial σ ℤ} (hP : aux_sym_388 m P)
    (hQ : aux_sym_388 n Q) :
    aux_sym_388 (m + n) (P * Q) :=
  ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1),
    (le_of_mvpoly_lem_131 P Q).trans (by rw [pow_add]; exact Nat.mul_le_mul hP.2 hQ.2)⟩

private theorem aux_lem_9332 {n : ℕ} {P : MvPolynomial σ ℤ} (hP : aux_sym_388 n P) (k : ℕ) :
    aux_sym_388 (k * n) (P ^ k) := by
  induction k with
  | zero => exact ⟨by simp, by simp⟩
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact aux_lem_8754 ih hP

private theorem mvpoly_lem_226 (i : σ) : aux_sym_388 1 (X i : MvPolynomial σ ℤ) :=
  ⟨(totalDegree_X i).le, (aux_lem_10125 (Finsupp.single i 1) 1).trans_le (by norm_num)⟩

private theorem aux_sym_10023 {n : ℕ} (f : σ → τ) {P : MvPolynomial σ ℤ}
    (hP : aux_sym_388 n P) :
    aux_sym_388 n (rename f P) :=
  ⟨(totalDegree_rename_le f P).trans hP.1, (le_of_mvpoly_lem_15 f P).trans hP.2⟩

private theorem of_mvpoly_poly_lem_14 {m n : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : m ≤ n)
    (hq : mvpolyPolyCoeffDef_11 m q) : mvpolyPolyCoeffDef_11 n q :=
  ⟨hq.1.trans h, fun k => (hq.2.1 k).trans h, hq.2.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem of_mvpoly_poly_lem_40 {m n : ℕ} {p q : Polynomial (MvPolynomial σ ℤ)}
    (hp : mvpolyPolyCoeffDef_11 m p) (hq : mvpolyPolyCoeffDef_11 n q) : mvpolyPolyCoeffDef_11 (m + n) (p * q) := by
  refine ⟨Polynomial.natDegree_mul_le.trans (Nat.add_le_add hp.1 hq.1), fun k => ?_,
    (le_of_mvpoly_poly_lem_13 p q).trans (by rw [pow_add]; exact Nat.mul_le_mul hp.2.2 hq.2.2)⟩
  rw [Polynomial.coeff_mul]
  exact (totalDegree_finsetSum _ _).trans (Finset.sup_le fun x _ =>
    (totalDegree_mul _ _).trans (Nat.add_le_add (hp.2.1 _) (hq.2.1 _)))

private theorem mvpoly_poly_lem_64 : mvpolyPolyCoeffDef_11 0 (1 : Polynomial (MvPolynomial σ ℤ)) := by
  refine ⟨by simp, fun k => ?_, ?_⟩
  · rw [Polynomial.coeff_one]; split_ifs <;> simp
  · rw [← Polynomial.monomial_zero_one, poly_eq_of_mvpoly_lem_23, mvpoly_eq_lem_190]; simp

private theorem of_mvpoly_poly_lem_31 {n : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (hq : mvpolyPolyCoeffDef_11 n q)
    (k : ℕ) :
    mvpolyPolyCoeffDef_11 (k * n) (q ^ k) := by
  induction k with
  | zero => rw [pow_zero, zero_mul]; exact mvpoly_poly_lem_64
  | succ k ih => rw [pow_succ, Nat.succ_mul]; exact of_mvpoly_poly_lem_40 ih hq

private theorem poly_of_mvpoly_lem_18 {n : ℕ} {c : MvPolynomial σ ℤ} (hc : aux_sym_388 n c) :
    mvpolyPolyCoeffDef_11 n (Polynomial.C c) := by
  refine ⟨by simp, fun k => ?_, ?_⟩
  · rw [Polynomial.coeff_C]; split_ifs
    · exact hc.1
    · simp
  · rw [← Polynomial.monomial_zero_left, poly_eq_of_mvpoly_lem_23]; exact hc.2

private theorem of_mvpoly_poly_lem_64 {n : ℕ} (f : σ → τ)
    {q : Polynomial (MvPolynomial σ ℤ)} (hq : mvpolyPolyCoeffDef_11 n q) :
    mvpolyPolyCoeffDef_11 n (q.map (rename f).toRingHom) := by
  refine ⟨Polynomial.natDegree_map_le.trans hq.1, fun k => ?_, ?_⟩
  · rw [Polynomial.coeff_map]; exact (totalDegree_rename_le f _).trans (hq.2.1 k)
  · rw [coeff_sum_eq_of_mvpoly_lem_2 (Polynomial.support_map_subset _ q)]
    refine le_trans (Finset.sum_le_sum fun k _ => ?_) hq.2.2
    rw [Polynomial.coeff_map]; exact le_of_mvpoly_lem_15 f _

private theorem of_mvpoly_poly_lem_99 {g : ℕ} {q : Polynomial (MvPolynomial σ ℤ)}
    (hq : AuxNs4315 g q) :
    mvpolyPolyCoeffDef_11 (2 * g) q := by
  refine ⟨hq.1.trans (by omega), fun k => (hq.2 k).1.trans (by omega), ?_⟩
  rw [coeff_sum_eq_of_mvpoly_lem_2 (Polynomial.supp_subset_range_natDegree_succ.trans
    (Finset.range_subset_range.2 (Nat.succ_le_succ hq.1)))]
  calc ∑ k ∈ Finset.range (g + 1), mvpolyCoeffSumDef_18 (q.coeff k)
      ≤ ∑ _k ∈ Finset.range (g + 1), 2 ^ g := Finset.sum_le_sum fun k _ => (hq.2 k).2
    _ = (g + 1) * 2 ^ g := by simp
    _ ≤ 2 ^ g * 2 ^ g := Nat.mul_le_mul_right _ Nat.lt_two_pow_self
    _ = 2 ^ (2 * g) := by rw [← pow_add, two_mul]

private theorem of_mvpoly_poly_lem_67 {n : ℕ} {q : Polynomial (MvPolynomial σ ℤ)}
    (hq : mvpolyPolyCoeffDef_11 n q) :
    AuxNs4315 n q := by
  refine ⟨hq.1, fun k => ⟨hq.2.1 k, le_trans ?_ hq.2.2⟩⟩
  by_cases hk : k ∈ q.support
  · exact Finset.single_le_sum (f := fun k => mvpolyCoeffSumDef_18 (q.coeff k)) (fun _ _ => Nat.zero_le _) hk
  · rw [Polynomial.notMem_support_iff.1 hk]
    exact (le_of_eq mvpoly_eq_zero_lem_60).trans (Nat.zero_le _)

end AuxNs6858

section Cover
open MvPolynomial aux_sym_5167.aux_sym_10678.AuxNs6472
variable {γ Φ B : Type} {s : ℕ}

private theorem aux_lem_13537 {g : ℕ} (𝓜 : AuxNs400 γ s Φ B) (h_step_16731 : ∀ f, AuxNs4315 g (𝓜.el f))
    (f : Φ) :
    mvpolyPolyCoeffDef_11 (2 * g) (mvpolyPolyDef_25 𝓜 f) :=
  of_mvpoly_poly_lem_64 _ (of_mvpoly_poly_lem_99 (h_step_16731 f))

private theorem of_mvpoly_poly_lem_115 {g m : ℕ} {dl : MvPolynomial (γ ⊕ Fin s) ℤ}
    (hdl : aux_sym_388 g dl) (a b k : ℕ) (j : Bool) (z : ℤ)
    {P : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)}
    (hP : mvpolyPolyCoeffDef_11 m P) :
    mvpolyPolyCoeffDef_11 ((a - k) * g + (b + 1) * 1 + ((b : ℤ) + 1 + z).toNat * 1 + m)
      (aux_sym_1845 dl a b k j z P) :=
  of_mvpoly_poly_lem_40 (poly_of_mvpoly_lem_18 (aux_lem_8754 (aux_lem_8754 (aux_lem_9332 (aux_sym_10023 _ hdl) _)
    (aux_lem_9332 (mvpoly_lem_226 _) _)) (aux_lem_9332 (mvpoly_lem_226 _) _))) hP

private theorem aux_le_lem_7408 {g a b k m : ℕ} {z : ℤ} (ha : a ≤ g + 2)
    (hb : b ≤ g * (g * g + g)) (hz : z ≤ 2 * g + 1) (hm : m ≤ 2 * g * g + 4 * g) :
    (a - k) * g + (b + 1) * 1 + ((b : ℤ) + 1 + z).toNat * 1 + m ≤ 8 * (g + 2) ^ 3 := by
  have h1 : (a - k) * g ≤ (g + 2) * g := Nat.mul_le_mul_right _ (by omega)
  have h2 : ((b : ℤ) + 1 + z).toNat ≤ b + 2 * g + 2 := by omega
  nlinarith

private theorem le_of_card_lem_19 {φ : Type} [Fintype φ] (κ : φ → aux_sym_371 Φ B s) {g : ℕ}
    (hs : s ≤ g) (hφ : card φ ≤ g) (hκ : ∀ f, auxDef_3393 g (κ f)) : aux_decl_993 κ ≤ g * (g * g + g) :=
  calc aux_decl_993 κ ≤ ∑ _f : φ, (s * g + g) := Finset.sum_le_sum fun f _ => Nat.add_le_add
        ((Finset.sum_le_sum fun i _ => (hκ f).1 i).trans (by simp))
        ((Nat.le_add_left _ _).trans (hκ f).2)
    _ = card φ * (s * g + g) := by simp
    _ ≤ g * (g * g + g) := Nat.mul_le_mul hφ (by gcongr)

private theorem aux_le_lem_3080 {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    8 * (g + 2) ^ 3 ≤ G' g := by
  obtain ⟨⟨hmono, aux_sym_5406⟩, aux_sym_6565⟩ := hG
  have aux_sym_6294 : ∀ b, b ≤ G b := fun b =>
    (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (aux_sym_5406 b))
  have hx : (g + 2) ^ 2 ≤ G g := (Nat.pow_le_pow_right (by omega) (by omega)).trans (aux_sym_5406 g)
  have hx2 : 2 ^ 2 ≤ (g + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hc : (g + 2) ^ 3 ≤ (G g + 2) ^ 3 := Nat.pow_le_pow_left (by nlinarith) 3
  have h_step_21241 : 8 ≤ (G g + 2) ^ 3 :=
    (Nat.pow_le_pow_left (show 2 ≤ G g + 2 by omega) 3).trans' (by norm_num)
  calc 8 * (g + 2) ^ 3 ≤ (G g + 2) ^ 3 * (G g + 2) ^ 3 := Nat.mul_le_mul h_step_21241 hc
    _ = (G g + 2) ^ 6 := by ring
    _ ≤ (G g + 2) ^ (G g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G^[2] g := aux_sym_5406 _
    _ ≤ G^[99] g := hmono.monotone_iterate_of_le_map (aux_sym_6294 g) (by norm_num)
    _ ≤ G' g := aux_sym_6565 g

private theorem aux_lem_28426 {G G' : ℕ → ℕ} (hG : Lift G G') {γ Φ B : Type} [Fintype γ]
    [Fintype Φ] [Fintype B] {s : ℕ} (𝓜 : AuxNs400 γ s Φ B) {φ : Type} [Fintype φ]
    (κ : φ → aux_sym_371 Φ B s) {l D g : ℕ}
    (h_step_55611 : AuxNs4843 g 𝓜) (hg : l + D + card φ ≤ g) (hκ : ∀ f, auxDef_3393 g (κ f)) :
    AuxNs3237 (G' g) (AuxNs334 𝓜 κ l D) := by
  obtain ⟨hcard, hdl, hW, h_step_16731, -⟩ := h_step_55611
  have hb := le_of_card_lem_19 κ (by omega) (by omega) hκ
  have hM := aux_le_lem_3080 hG g
  have hsize : ∀ {q : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)},
      mvpolyPolyCoeffDef_11 (8 * (g + 2) ^ 3) q → AuxNs4315 (G' g) q := fun hq =>
    of_mvpoly_poly_lem_67 (of_mvpoly_poly_lem_14 hM hq)
  have h_step_44318 := aux_lem_13537 𝓜 h_step_16731
  refine ⟨?_, ?_, fun f i => hsize ?_, fun f => hsize ?_⟩
  · refine aux_sym_6714 ?_ (aux_lem_8754 (aux_lem_9332 (aux_sym_10023 _ hdl) _)
      (aux_lem_9332 (aux_lem_8754 (mvpoly_lem_226 _) (mvpoly_lem_226 _)) _))
    have : (l + D + 2) * g ≤ (g + 2) * g := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  · exact of_mvpoly_poly_lem_67 (of_mvpoly_poly_lem_14 (by nlinarith)
      (of_mvpoly_poly_lem_64 _ (of_mvpoly_poly_lem_99 hW)))
  · have he := (hκ f).1
    have hε := (hκ f).2
    rcases i with (_ | g') | (_ | i) | i
    · exact of_mvpoly_poly_lem_14 (aux_le_lem_7408 (by omega) hb (by omega) (by nlinarith))
        (of_mvpoly_poly_lem_115 hdl _ _ 1 _ 0 (h_step_44318 _))
    · exact of_mvpoly_poly_lem_14 (aux_le_lem_7408 (by omega) hb (by omega) (by nlinarith))
        (of_mvpoly_poly_lem_115 hdl _ _ 2 _ 0 (of_mvpoly_poly_lem_40 (h_step_44318 _) (h_step_44318 _)))
    · exact of_mvpoly_poly_lem_14 (aux_le_lem_7408 (by omega) hb (by omega) (by nlinarith))
        (of_mvpoly_poly_lem_115 hdl _ _ 0 _ 1 mvpoly_poly_lem_64)
    · have := he i
      exact of_mvpoly_poly_lem_14 (aux_le_lem_7408 (by omega) hb (by omega) (by nlinarith))
        (of_mvpoly_poly_lem_115 hdl _ _ 1 _ (-(κ f).e i) (h_step_44318 _))
    · have := he i
      exact of_mvpoly_poly_lem_14 (aux_le_lem_7408 (by omega) hb (by omega) (by nlinarith))
        (of_mvpoly_poly_lem_115 hdl _ _ 1 _ ((κ f).e i + (κ f).ε) (h_step_44318 _))
  · have hm : l * (2 * g) + D * (2 * g) ≤ 2 * g * g + 4 * g := by nlinarith
    exact of_mvpoly_poly_lem_14 (aux_le_lem_7408 (by omega) hb (by omega) hm)
      (of_mvpoly_poly_lem_115 hdl _ _ (l + D) _ (-((κ f).N : ℤ))
        (of_mvpoly_poly_lem_40 (of_mvpoly_poly_lem_31 (h_step_44318 _) l) (of_mvpoly_poly_lem_31 (h_step_44318         _) D)))

end Cover

section Properties
open aux_sym_4249.AuxNs4096.aux_sym_9450
variable {γ Φ B : Type} {s : ℕ}

private theorem witt_prime_ne_zero_lem (𝓜 : AuxNs400 γ s Φ B) {φ : Type} [Fintype φ] (κ : φ → aux_sym_371 Φ B s)
    (l D : ℕ) :
    (∀ I, mvpolyPolyIdealDef_4 𝓜 I → (AuxNs334 𝓜 κ l D).AuxNs454 I) ∧
    (∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (aux_sym_1256.aux_sym_7932 p)) (f : φ) Q R,
      (κ f).AuxNs781 𝓜 l D p n c Q R → (AuxNs334 𝓜 κ l D).AuxNs781 p n c f Q R) ∧
    ∀ (F : Type) [Field F] (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F)
      (u : Bool → Fˣ), aux_sym_636 c t 𝓜.dl ≠ 0 → mvpolyPolyEvalDef_14 c t ϑ 𝓜.W = 0 →
      (∀ f, aux_sym_636 c t 𝓜.dl * v f = mvpolyPolyEvalDef_14 c t ϑ (𝓜.el f)) →
      let x : Fin s ⊕ Bool → F := Sum.elim t fun j => u j
      aux_sym_636 c x (AuxNs334 𝓜 κ l D).D ≠ 0 ∧ mvpolyPolyEvalDef_14 c x ϑ (AuxNs334 𝓜 κ l D).W = 0 ∧
        (∀ f i, mvpolyPolyEvalDef_14 c x ϑ ((AuxNs334 𝓜 κ l D).z f i) / aux_sym_636 c x (AuxNs334 𝓜 κ l D).D =
          (κ f).aux_sym_8097 𝓜 v u i) ∧
        ∀ f, mvpolyPolyEvalDef_14 c x ϑ ((AuxNs334 𝓜 κ l D).β f) / aux_sym_636 c x (AuxNs334 𝓜 κ l D).D =
          (κ f).aux_sym_5421 𝓜 l D v u := by
  refine ⟨?_, ?_, ?_⟩
  · intro I hI S _ c x Θ hc hD hW
    have hd : aux_sym_636 c (x ∘ Sum.inl) 𝓜.dl ≠ 0 := fun h => hD (by
      change aux_sym_636 c x (aux_decl_84 _ _ _) = 0
      rw [of_mvpoly_lem_329, h, zero_pow (by omega), zero_mul])
    have hW' : mvpolyPolyEvalDef_14 c (x ∘ Sum.inl) Θ 𝓜.W = 0 := by
      rw [← eq_of_mvpoly_poly_lem_5]; exact hW
    have h := (hI S c (x ∘ Sum.inl) Θ
      (fun f => (aux_sym_636 c (x ∘ Sum.inl) 𝓜.dl)⁻¹ * mvpolyPolyEvalDef_14 c (x ∘ Sum.inl) Θ (𝓜.el f)) hc
      (isUnit_iff_ne_zero.mpr hd) hW' fun f => mul_inv_cancel_left₀ hd _).1
    change mvpolyPolyEvalDef_14 c x Θ (Polynomial.derivative (𝓜.W.map mvpolyDef_127)) ≠ 0
    rw [Polynomial.derivative_map, eq_of_mvpoly_poly_lem_5]
    exact h.ne_zero
  · intro p _ n c f Q R hF S _ _ _ x Θ β Z c' hD0 hW aux_sym_5944 hβ
    have : CharP S p := charP_of_injective_algebraMap (algebraMap (aux_sym_1256.aux_sym_7932 p) S).injective p
    have h_step_32482 : IsUnit (aux_sym_636 c' x (AuxNs334 𝓜 κ l D).D) :=
      WittVector.isUnit_of_coeff_zero_ne_zero _ hD0
    have h_step_52837 := h_step_32482
    change IsUnit (aux_sym_636 c' x (aux_decl_84 _ _ _)) at h_step_52837
    rw [of_mvpoly_lem_329, IsUnit.mul_iff, isUnit_pow_iff (by omega), isUnit_pow_iff (by omega),
      IsUnit.mul_iff] at h_step_52837
    obtain ⟨⟨U, hU⟩, hx0, hx1⟩ := h_step_52837
    have hxu : ∀ j, IsUnit (x (.inr j)) := fun j => by cases j <;> assumption
    set u : Bool → (WittVector p S)ˣ := fun j => (hxu j).unit
    have hx : ∀ j, x (.inr j) = u j := fun j => (hxu j).unit_spec.symm
    set v : Φ → WittVector p S := fun f => ↑U⁻¹ * mvpolyPolyEvalDef_14 c' (x ∘ Sum.inl) Θ (𝓜.el f)
    have aux_sym_6589 : ∀ f, aux_sym_636 c' (x ∘ Sum.inl) 𝓜.dl * v f = mvpolyPolyEvalDef_14 c' (x ∘ Sum.inl) Θ (𝓜.el f) :=
      fun f => by rw [← hU]; exact U.mul_inv_cancel_left _
    have hW' : mvpolyPolyEvalDef_14 c' (x ∘ Sum.inl) Θ 𝓜.W = 0 := by
      rw [← eq_of_mvpoly_poly_lem_5]; exact hW
    have hZ' : Z = (κ f).aux_sym_8097 𝓜 v u := funext fun i => h_step_32482.mul_left_cancel ((aux_sym_5944 i).trans
      (aux_lem_4375 𝓜 aux_sym_6589 u hx (κ f) (by omega) (aux_le_lem_1475 κ f) i))
    have hβ' : β = (κ f).aux_sym_5421 𝓜 l D v u := h_step_32482.mul_left_cancel (hβ.trans
      (aux_lem_1883 𝓜 aux_sym_6589 u hx (κ f) (by omega) (aux_le_lem_3511 κ f)))
    rw [hZ', hβ']
    exact hF S (fun i => x (.inl i)) Θ v u (hU ▸ U.isUnit) hW' aux_sym_6589
  · intro F _ c t ϑ v u hdl hW aux_sym_6589 x
    have hx : ∀ j, x (.inr j) = u j := fun _ => rfl
    have ht : x ∘ Sum.inl = t := rfl
    have hv' : ∀ f, aux_sym_636 c (x ∘ Sum.inl) 𝓜.dl * v f =
        mvpolyPolyEvalDef_14 c (x ∘ Sum.inl) ϑ (𝓜.el f) := by
      rw [ht]; exact aux_sym_6589
    have hD : aux_sym_636 c x (AuxNs334 𝓜 κ l D).D ≠ 0 := by
      change aux_sym_636 c x (aux_decl_84 _ _ _) ≠ 0
      rw [of_mvpoly_lem_329, hx, hx]
      exact mul_ne_zero (pow_ne_zero _ hdl)
        (pow_ne_zero _ (mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)))
    refine ⟨hD, ?_, fun f i => ?_, fun f => ?_⟩
    · change mvpolyPolyEvalDef_14 c x ϑ (𝓜.W.map mvpolyDef_127) = 0
      rw [eq_of_mvpoly_poly_lem_5]; exact hW
    · rw [div_eq_iff hD, mul_comm]
      exact aux_lem_4375 𝓜 hv' u hx (κ f) (by omega) (aux_le_lem_1475 κ f) i
    · rw [div_eq_iff hD, mul_comm]
      exact aux_lem_1883 𝓜 hv' u hx (κ f) (by omega) (aux_le_lem_3511 κ f)

end Properties

theorem aux_lem_26452 : AuxNs2632 := by
  intro G G' hG γ Φ B _ _ _ s 𝓜 φ _ κ l D g h_step_55611 hg hκ
  exact ⟨AuxNs334 𝓜 κ l D, aux_lem_28426 hG 𝓜 κ h_step_55611 hg hκ, witt_prime_ne_zero_lem 𝓜 κ l D⟩

end aux_sym_5167.V.aux_sym_7037.AuxNs207
