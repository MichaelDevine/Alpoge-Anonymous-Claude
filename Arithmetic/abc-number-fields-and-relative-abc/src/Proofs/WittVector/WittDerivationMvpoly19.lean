import Proofs.WittVector.WittMvpolyFinrank2
import Foundations.WittVector.WittMvpolyPoly4
import Foundations.MvPolynomial.MvpolyPolyEnnrealEq

section

noncomputable section
open scoped ENNReal

namespace aux_sym_5167.aux_sym_10678.AuxNs27.AuxNs2867

variable (p : ℕ) [Fact p.Prime]

open Classical in
def aux_sym_2953 {s m : ℕ} (x : ℝ≥0∞) (A : (Fin s × Fin m →₀ ℕ) → Prop)
    (b : Fin s × Fin m →₀ ℕ) : ℝ≥0∞ :=
  if A b then x ^ Finsupp.weight (aux_sym_10461 p) b else 0

theorem sum_eq_of_ennreal_nnreal_lem_13 {s m : ℕ} (x : ℝ≥0∞) (A : (Fin s × Fin m →₀ ℕ) → Prop) :
    ennrealFinsuppSumDef p x A = ∑' b, aux_sym_2953 p x A b := rfl

theorem aux_ne_zero_lem_417 {s m : ℕ} (v : Fin s × Fin m) : aux_sym_10461 p v ≠ 0 := by
  simp [aux_sym_10461, (Fact.out : p.Prime).ne_zero]

theorem finsupp_le_lem_16 {s m : ℕ} (w : ℕ) :
    {b : Fin s × Fin m →₀ ℕ | Finsupp.weight (aux_sym_10461 p) b ≤ w}.Finite := by
  refine ((Set.Finite.pi (t := fun _ : Fin s × Fin m => Set.Iic w) fun _ =>
      Set.finite_Iic w).preimage
    Finsupp.equivFunOnFinite.injective.injOn).subset ?_
  intro b hb
  simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_Iic]
  intro v
  exact (Finsupp.le_weight _ (aux_ne_zero_lem_417 p v) b).trans hb

theorem finsupp_sum_le_of_ennreal_lem_4 {s m : ℕ} (x : ℝ≥0∞) (A : (Fin s × Fin m →₀ ℕ) → Prop) :
    ∑' w : ℕ, x ^ w * aux_decl_297 {b | Finsupp.weight (aux_sym_10461 p) b ≤ w ∧ A b} =
        ennrealFinsuppSumDef p x A * (1 - x)⁻¹ := by
  simp only [aux_decl_297, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm, sum_eq_of_ennreal_nnreal_lem_13, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun b => ?_
  by_cases hA : A b
  · rw [aux_sym_2953, if_pos hA, ← sum_le_of_ennreal_nnreal_lem_4]
    refine tsum_congr fun w => ?_
    by_cases h : Finsupp.weight (aux_sym_10461 p) b ≤ w <;> simp [Set.indicator_apply, h, hA]
  · simp [aux_sym_2953, Set.indicator_apply, hA]

end aux_sym_5167.aux_sym_10678.AuxNs27.AuxNs2867

end

end

section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs27
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

theorem of_witt_lem_49 {n m : ℕ} {w : WittVector p S} (h : n ≤ m) (hw : aux_sym_6310.WittMvpolyNs16.Z m w) :
    aux_sym_6310.WittMvpolyNs16.Z n w :=
  fun l hl => hw l (lt_of_lt_of_le hl h)

def wittCoeffDef_11 (n : ℕ) : AddSubgroup (WittVector p S) where
  carrier := {w | aux_sym_6310.WittMvpolyNs16.Z n w}
  add_mem' hx hy := (aux_sym_6310.AuxNs199.coeff_eq_zero_of_witt_lem_2 hx hy).1
  zero_mem' l _ := by simp
  neg_mem' {w} hw := by
    have e := WittVector.eq_iterate_verschiebung hw
    intro l hl
    show (-w).coeff l = 0
    rw [e, ← iterate_map_neg]
    exact WittVector.iterate_verschiebung_coeff_eq_zero _ hl

variable (p S) in
def wittDef_10 [CharP S p] : aux_sym_6310.aux_sym_6440 (WittVector p S) where
  F x := wittCoeffDef_11 (-x).toNat
  one l hl := by simp at hl
  mul {x y a b} ha hb := of_witt_lem_49 (by omega) (aux_sym_6310.WittMvpolyNs16.Z.mul ha hb)

theorem aux_mono_lem_97 [CharP S p] : Monotone (wittDef_10 p S).F :=
  fun _ _ hxy _ hw => of_witt_lem_49 (by omega) hw

theorem coeff_eq_of_witt_lem_41 {n : ℕ} (x y : WittVector p S) (hy : aux_sym_6310.WittMvpolyNs16.Z n y) :
    (x + y).coeff n = x.coeff n + y.coeff n := by
  have aux_sym_10991 : ∀ (Q : ℕ → Prop) [DecidablePred Q] (v : WittVector p S) (l : ℕ),
      (WittVector.select Q v).coeff l = if Q l then v.coeff l else 0 := by
    intro Q _ v l; simp [WittVector.select]
  have e := WittVector.select_add_select_not (fun l => l < n) x
  have h2 : aux_sym_6310.WittMvpolyNs16.Z n (WittVector.select (fun l => ¬ l < n) x) := fun l hl => by
    rw [aux_sym_10991, if_neg (not_not.2 hl)]
  have hs := aux_sym_6310.AuxNs199.coeff_eq_zero_of_witt_lem_2 h2 hy
  have ex : x + y = WittVector.select (fun l => l < n) x +
      (WittVector.select (fun l => ¬ l < n) x + y) := by
    rw [← add_assoc, e]
  have hd : ∀ l, (WittVector.select (fun l => l < n) x).coeff l = 0 ∨
      (WittVector.select (fun l => ¬ l < n) x + y).coeff l = 0 := by
    intro l
    by_cases hl : l < n
    · exact Or.inr (hs.1 l hl)
    · left; rw [aux_sym_10991, if_neg hl]
  rw [ex, WittVector.coeff_add_of_disjoint (h := hd), hs.2, aux_sym_10991, aux_sym_10991, if_neg (lt_irrefl n),
    if_pos (lt_irrefl n), zero_add]

theorem coeff_sum_eq_of_witt_lem_2 {ι : Type} (s : Finset ι) (f : ι → WittVector p S) (n : ℕ)
    (h : ∀ i ∈ s, aux_sym_6310.WittMvpolyNs16.Z n (f i)) :
    aux_sym_6310.WittMvpolyNs16.Z n (∑ i ∈ s, f i) ∧ (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun l _ => by simp, by simp⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hs := ih fun k hk => h k (Finset.mem_insert_of_mem hk)
    have ha := aux_sym_6310.AuxNs199.coeff_eq_zero_of_witt_lem_2 (h i (Finset.mem_insert_self i s)) hs.1
    exact ⟨ha.1, by rw [ha.2, hs.2]⟩

theorem coeff_eq_of_witt_lem_11 [CharP S p] {n : ℕ} (z w : WittVector p S) (hw : aux_sym_6310.WittMvpolyNs16.Z n w) :
    (z * w).coeff n = z.coeff 0 ^ p ^ n * w.coeff n := by
  have e := WittVector.eq_iterate_verschiebung hw
  set u := w.shift n
  have hu : w.coeff n = u.coeff 0 := by
    rw [e]; simpa using WittVector.iterate_verschiebung_coeff u n 0
  have hm := WittVector.iterate_verschiebung_mul z u 0 n
  simp only [Function.iterate_zero, id_eq, zero_add] at hm
  have hc := WittVector.iterate_verschiebung_coeff
    ((⇑(WittVector.frobenius (p := p) (R := S)))^[n] z * u) n 0
  rw [zero_add] at hc
  rw [hu, e, hm, hc, WittVector.mul_coeff_zero, WittVector.iterate_frobenius_coeff]

theorem coeff_eval_eq_of_witt_lem_2 {Λ σ : Type} [CommRing Λ] (c : Λ →+* WittVector p S)
    (a : σ → WittVector p S)
    (Q : MvPolynomial σ Λ) (j : ℕ) :
    (eval₂ c (fun i => aux_sym_6310.AuxNs199.aux_sym_79 j (a i)) Q).coeff 0 = (eval₂ c a Q).coeff 0 := by
  have h : WittVector.truncate (j + 1) (eval₂ c (fun i => aux_sym_6310.AuxNs199.aux_sym_79 j (a i)) Q) =
      WittVector.truncate (j + 1) (eval₂ c a Q) := by
    rw [MvPolynomial.hom_eval₂, MvPolynomial.hom_eval₂]
    congr 1
    funext i
    exact aux_sym_6310.AuxNs199.witt_eq_lem_8 j (a i)
  exact aux_sym_6310.witt_coeff_iff_lem_4.1 h 0 (Nat.zero_le j)

theorem coeff_of_witt_lem_10 (a : WittVector p S) (j : ℕ) :
    aux_sym_6310.WittMvpolyNs16.Z (j + 1) (a - aux_sym_6310.AuxNs199.aux_sym_79 j a) ∧ (a - aux_sym_6310.AuxNs199.aux_sym_79 j a).coeff (j + 1) =
        a.coeff (j + 1) := by
  have aux_sym_10991 : ∀ (Q : ℕ → Prop) [DecidablePred Q] (v : WittVector p S) (l : ℕ),
      (WittVector.select Q v).coeff l = if Q l then v.coeff l else 0 := by
    intro Q _ v l; simp [WittVector.select]
  have aux_sym_6778 : aux_sym_6310.AuxNs199.aux_sym_79 j a = WittVector.select (fun l => l ≤ j) a := by
    ext l
    rw [aux_sym_10991]
    simp [aux_sym_6310.AuxNs199.aux_sym_79]
  have e := WittVector.select_add_select_not (fun l => l ≤ j) a
  have hd : a - aux_sym_6310.AuxNs199.aux_sym_79 j a = WittVector.select (fun l => ¬ l ≤ j) a := by
    rw [aux_sym_6778]
    calc a - WittVector.select (fun l => l ≤ j) a
        = (WittVector.select (fun l => l ≤ j) a + WittVector.select (fun l => ¬ l ≤ j) a) -
            WittVector.select (fun l => l ≤ j) a := by rw [e]
      _ = WittVector.select (fun l => ¬ l ≤ j) a := add_sub_cancel_left _ _
  rw [hd]
  refine ⟨fun l hl => ?_, ?_⟩
  · rw [aux_sym_10991, if_neg (by omega)]
  · rw [aux_sym_10991, if_pos (by omega)]

end aux_sym_5167.aux_sym_10678.AuxNs27

open MvPolynomial aux_sym_5167.aux_sym_10678.AuxNs27 in
theorem aux_sym_5167.aux_sym_10678.AuxNs27.prime_lem_15 : ∀ (p : ℕ) [Fact p.Prime],
    aux_sym_5167.aux_sym_10678.AuxNs27.auxDef_13113 p := by
  intro p _
  unfold aux_sym_5167.aux_sym_10678.AuxNs27.auxDef_13113 aux_sym_5167.aux_sym_10678.AuxNs27.wittMvpolyRingHomDef_7
  intro hT Λ S σ _ _ _ _ _ c a P j
  set t : σ → WittVector p S := fun i => aux_sym_6310.AuxNs199.aux_sym_79 j (a i) with ht
  set h : σ → WittVector p S := fun i => a i - t i with hh
  have aux_sym_5944 : ∀ i, aux_sym_6310.WittMvpolyNs16.Z (j + 1) (h i) := fun i => (coeff_of_witt_lem_10 (a i) j).1
  have hT' := (hT Λ (WittVector p S) σ c (wittDef_10 p S) 0
      (j + 1) P.totalDegree t h P aux_mono_lem_97
    (fun x l hl => by simp at hl) (fun i => ⟨fun l hl => by simp at hl,
      of_witt_lem_49 (by simp) (aux_sym_5944 i)⟩) le_rfl).2
  have h_step_17984 : t + h = a := by funext i; simp [hh]
  rw [h_step_17984] at hT'
  set R := eval₂ c a P - eval₂ c t P - ∑ i, eval₂ c t (pderiv i P) * h i with hR
  have h_step_42381 : aux_sym_6310.WittMvpolyNs16.Z (j + 2) R := of_witt_lem_49 (by simp; omega) hT'
  have h_step_12338 : ∀ i ∈ (Finset.univ : Finset σ), aux_sym_6310.WittMvpolyNs16.Z (j + 1) (eval₂ c t (pderiv i P) * h i) :=
    fun i _ => of_witt_lem_49 (by simp) (aux_sym_6310.WittMvpolyNs16.Z.mul (i := 0)
        (fun l hl => absurd hl (Nat.not_lt_zero l)) (aux_sym_5944 i))
  have hsum := coeff_sum_eq_of_witt_lem_2 Finset.univ _ (j + 1) h_step_12338
  have hY := aux_sym_6310.AuxNs199.coeff_eq_zero_of_witt_lem_2 hsum.1 (of_witt_lem_49 (by omega) h_step_42381)
  have aux_sym_2418 : eval₂ c a P = eval₂ c t P + ((∑ i, eval₂ c t (pderiv i P) * h i) + R) := by
    rw [hR]; ring
  rw [aux_sym_2418, coeff_eq_of_witt_lem_41 _ _ hY.1, hY.2, hsum.2, h_step_42381 (j + 1) (by omega), add_zero, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_eq_of_witt_lem_11 _ _ (aux_sym_5944 i), ht, coeff_eval_eq_of_witt_lem_2, (coeff_of_witt_lem_10 (a i) j).2]

end

end

section

noncomputable section

namespace aux_sym_5167.aux_sym_10678.AuxNs27

open MvPolynomial aux_sym_6310

variable {Λ W σ : Type*} [CommRing Λ] [CommRing W] [Fintype σ] [DecidableEq σ]

def mvpolyRingHomFinsetDef_4 (c : Λ →+* W) (a h : σ → W) : MvPolynomial σ Λ →+ W where
  toFun P := eval₂ c (a + h) P - eval₂ c a P - ∑ i, eval₂ c a (pderiv i P) * h i
  map_zero' := by simp
  map_add' P Q := by
    simp only [eval₂_add, map_add, add_mul, Finset.sum_add_distrib]
    abel

theorem mvpoly_eval_eq_of_ring_hom_lem_5 (c : Λ →+* W) (a h : σ → W) (P : MvPolynomial σ Λ) :
    mvpolyRingHomFinsetDef_4 c a h P = eval₂ c (a + h) P - eval₂ c a P - ∑ i, eval₂ c a (pderiv i P) * h i :=
  rfl

def AuxNs1873 (c : Λ →+* W) (Ψ : aux_sym_6440 W) (κ δ : ℕ) (a h : σ → W) (d : ℕ)
    (P : MvPolynomial σ Λ) :
    Prop :=
  eval₂ c a P ∈ Ψ.F (κ * d) ∧ (∀ k, eval₂ c a (pderiv k P) ∈ Ψ.F (κ * d - κ)) ∧
    mvpolyRingHomFinsetDef_4 c a h P ∈ Ψ.F (κ * d - 2 * δ)

variable {c : Λ →+* W} {Ψ : aux_sym_6440 W} {κ δ : ℕ} {a h : σ → W}

theorem AuxNs1873.add {d : ℕ} {P Q : MvPolynomial σ Λ}
    (hP : AuxNs1873 c Ψ κ δ a h d P)
    (hQ : AuxNs1873 c Ψ κ δ a h d Q) : AuxNs1873 c Ψ κ δ a h d (P + Q) := by
  refine ⟨?_, fun k => ?_, ?_⟩
  · rw [eval₂_add]; exact add_mem hP.1 hQ.1
  · rw [map_add, eval₂_add]; exact add_mem (hP.2.1 k) (hQ.2.1 k)
  · rw [map_add]; exact add_mem hP.2.2 hQ.2.2

theorem AuxNs1873.aux_sym_256 (d : ℕ) : AuxNs1873 c Ψ κ δ a h d 0 := by
  refine ⟨?_, fun k => ?_, ?_⟩ <;> simp

theorem AuxNs1873.mono (hΨ : Monotone Ψ.F) {d e : ℕ} (hde : d ≤ e) {P : MvPolynomial σ Λ}
    (hP : AuxNs1873 c Ψ κ δ a h d P) : AuxNs1873 c Ψ κ δ a h e P := by
  have hle : (κ : ℤ) * d ≤ κ * e := mul_le_mul_of_nonneg_left (by exact_mod_cast hde)
      (by positivity)
  exact ⟨hΨ hle hP.1, fun k => hΨ (by linarith) (hP.2.1 k), hΨ (by linarith) hP.2.2⟩

theorem aux_lem_12099 (hc : ∀ x, c x ∈ Ψ.F 0) (r : Λ) :
    AuxNs1873 c Ψ κ δ a h 0 (C r) := by
  refine ⟨?_, fun k => ?_, ?_⟩
  · simpa using hc r
  · simp
  · simp [mvpoly_eval_eq_of_ring_hom_lem_5]

theorem AuxNs1873.aux_lem_387 (hΨ : Monotone Ψ.F) (h_step_37184 : ∀ i, a i ∈ Ψ.F κ ∧ h i ∈ Ψ.F (-(δ : ℤ)))
    {d : ℕ} {Q : MvPolynomial σ Λ} (hQ : AuxNs1873 c Ψ κ δ a h d Q) (i : σ) :
    AuxNs1873 c Ψ κ δ a h (d + 1) (X i * Q) := by
  obtain ⟨hE, hD, hR⟩ := hQ
  have ha := (h_step_37184 i).1
  have hh : ∀ k, h k ∈ Ψ.F (-(δ : ℤ)) := fun k => (h_step_37184 k).2
  have hκ : (0 : ℤ) ≤ κ := Nat.cast_nonneg κ
  have hδ : (0 : ℤ) ≤ δ := Nat.cast_nonneg δ
  have up : ∀ {x : W} {m n : ℤ}, x ∈ Ψ.F m → m ≤ n → x ∈ Ψ.F n := fun hx hmn => hΨ hmn hx
  have hderiv : ∀ k, eval₂ c a (pderiv k (X i * Q)) =
      (if k = i then eval₂ c a Q else 0) + a i * eval₂ c a (pderiv k Q) := by
    intro k
    rw [Derivation.leibniz, eval₂_add, smul_eq_mul, smul_eq_mul, eval₂_mul, eval₂_mul, eval₂_X]
    by_cases hki : k = i
    · subst hki; simp [pderiv_X, add_comm]
    · simp [pderiv_X, Pi.single_apply, hki, Ne.symm hki, add_comm]
  refine ⟨?_, fun k => ?_, ?_⟩
  · rw [eval₂_mul, eval₂_X]
    exact up (Ψ.mul ha hE) (by push_cast; linarith)
  · rw [hderiv k]
    refine add_mem ?_ (up (Ψ.mul ha (hD k)) (by push_cast; linarith))
    split_ifs
    · exact up hE (by push_cast; linarith)
    · exact zero_mem _
  · have hsum : ∑ k, eval₂ c a (pderiv k (X i * Q)) * h k =
        eval₂ c a Q * h i + a i * ∑ k, eval₂ c a (pderiv k Q) * h k := by
      simp only [hderiv, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, Finset.mul_sum, mul_assoc]
    have h_step_1963 : mvpolyRingHomFinsetDef_4 c a h (X i * Q) =
        (a i + h i) * mvpolyRingHomFinsetDef_4 c a h Q + h i * ∑ k, eval₂ c a (pderiv k Q) * h k := by
      rw [mvpoly_eval_eq_of_ring_hom_lem_5, mvpoly_eval_eq_of_ring_hom_lem_5, hsum, eval₂_mul, eval₂_mul, eval₂_X,
          eval₂_X,
        Pi.add_apply]
      ring
    rw [h_step_1963]
    refine add_mem (up (Ψ.mul (add_mem ha (up (hh i) (by linarith))) hR)
        (by push_cast; linarith)) ?_
    exact up (Ψ.mul (hh i) (sum_mem fun k _ => Ψ.mul (hD k) (hh k))) (by push_cast; linarith)

theorem AuxNs1873.aux_lem_597 (hΨ : Monotone Ψ.F)
    (h_step_37184 : ∀ i, a i ∈ Ψ.F κ ∧ h i ∈ Ψ.F (-(δ : ℤ)))
    {d : ℕ} {Q : MvPolynomial σ Λ} (hQ : AuxNs1873 c Ψ κ δ a h d Q) (i : σ) (b : ℕ) :
    AuxNs1873 c Ψ κ δ a h (d + b) (X i ^ b * Q) := by
  induction b with
  | zero => simpa using hQ
  | succ b ih =>
    rw [pow_succ', mul_assoc, ← add_assoc]
    exact ih.aux_lem_387 hΨ h_step_37184 i

theorem aux_lem_33462 (hΨ : Monotone Ψ.F) (hc : ∀ x, c x ∈ Ψ.F 0)
    (h_step_37184 : ∀ i, a i ∈ Ψ.F κ ∧ h i ∈ Ψ.F (-(δ : ℤ))) (m : σ →₀ ℕ) (r : Λ) :
    AuxNs1873 c Ψ κ δ a h (m.sum fun _ e => e) (monomial m r) := by
  induction m using Finsupp.induction
  next =>
    rw [Finsupp.sum_zero_index, ← C_apply]
    exact aux_lem_12099 hc r
  next x b f _ _ ih =>
    rw [monomial_single_add, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl, add_comm b]
    exact ih.aux_lem_597 hΨ h_step_37184 x b

theorem aux_lem_25092 : mvpolyRingHomEvalDef_12 := by
  intro Λ W σ _ _ _ _ c Ψ κ δ g a h P hΨ hc h_step_37184 hg
  have hP : AuxNs1873 c Ψ κ δ a h g P := by
    rw [P.as_sum]
    refine Finset.sum_induction _ (AuxNs1873 c Ψ κ δ a h g) (fun _ _ => AuxNs1873.add)
      (AuxNs1873.aux_sym_256 g) fun m hm => ?_
    exact (aux_lem_33462 hΨ hc h_step_37184 m _).mono hΨ ((le_totalDegree hm).trans hg)
  obtain ⟨h1, -, h2⟩ := hP
  rw [mvpoly_eval_eq_of_ring_hom_lem_5] at h2
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

end aux_sym_5167.aux_sym_10678.AuxNs27

end

end

section

noncomputable section
namespace aux_sym_5167.aux_sym_10678.AuxNs27
open scoped ENNReal

theorem prod_eq_of_ennreal_nnreal_lem (p : ℕ) [Fact p.Prime] {s m : ℕ} (x : ℝ≥0∞) :
    ennrealFinsuppSumDef p (s := s) (m := m) x (fun _ => True) = ∏ v : Fin s × Fin m, (1 - x ^ aux_sym_10461 p v)⁻¹ := by
  rw [← aux_sym_6310.sum_prod_eq_of_ennreal_lem]
  unfold ennrealFinsuppSumDef
  rw [← (Finsupp.equivFunOnFinite (α := Fin s × Fin m) (M := ℕ)).symm.tsum_eq]
  congr 1
  funext a
  rw [if_pos trivial, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
    ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun v _ => ?_
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply, smul_eq_mul]
  rw [← pow_mul, mul_comm]

theorem ne_zero_of_prime_ennreal_lem (p : ℕ) [Fact p.Prime] {s m : ℕ} {x : ℝ≥0∞} (hx : x < 1) :
    ennrealFinsuppSumDef p (s := s) (m := m) x (fun _ => True) ≠ 0 ∧
      ennrealFinsuppSumDef p (s := s) (m := m) x (fun _ => True) ≠ ⊤ := by
  rw [prod_eq_of_ennreal_nnreal_lem]
  refine ⟨Finset.prod_ne_zero_iff.2 fun v _ =>
    ENNReal.inv_ne_zero.2 (ENNReal.sub_ne_top ENNReal.one_ne_top),
    ENNReal.prod_ne_top fun v _ => ENNReal.inv_ne_top.2 ?_⟩
  have hw : aux_sym_10461 p v ≠ 0 :=
    mul_ne_zero (Nat.succ_ne_zero _) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  exact (tsub_pos_of_lt (pow_lt_one₀ zero_le hx hw)).ne'

def ennrealNnrealDef_6 (N : ℕ) : ℝ≥0∞ := (2⁻¹ : ℝ≥0∞) ^ ((N : ℝ)⁻¹)

theorem aux_eq_lem_3087 {N : ℕ} (hN : N ≠ 0) : ennrealNnrealDef_6 N ^ N = 2⁻¹ := by
  unfold ennrealNnrealDef_6
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hN),
    ENNReal.rpow_one]

theorem aux_lt_lem_138 (N : ℕ) : 0 < ennrealNnrealDef_6 N :=
  ENNReal.rpow_pos (ENNReal.inv_pos.2 ENNReal.ofNat_ne_top) (ENNReal.inv_ne_top.2 two_ne_zero)

theorem aux_lt_lem_972 {N : ℕ} (hN : N ≠ 0) : ennrealNnrealDef_6 N < 1 := by
  by_contra h
  have h1 : 1 ≤ ennrealNnrealDef_6 N ^ N := one_le_pow₀ (not_lt.1 h)
  rw [aux_eq_lem_3087 hN] at h1
  exact absurd h1 (by norm_num)

end aux_sym_5167.aux_sym_10678.AuxNs27

theorem aux_sym_5167.aux_sym_10678.AuxNs27.prime_lem_7 : ∀ (p : ℕ) [Fact p.Prime], aux_sym_5167.aux_sym_10678.AuxNs27.ennrealDef_4 p := by
  intro p _ s l _
  have hN : p ^ 2 ^ l ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hx := aux_sym_5167.aux_sym_10678.AuxNs27.aux_lt_lem_972 hN
  exact ⟨_, aux_sym_5167.aux_sym_10678.AuxNs27.aux_lt_lem_138 _, hx, aux_sym_5167.aux_sym_10678.AuxNs27.aux_eq_lem_3087 hN,
    aux_sym_5167.aux_sym_10678.AuxNs27.ne_zero_of_prime_ennreal_lem p hx⟩

end

end
