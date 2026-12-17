module
public import Proofs.WittVector.WittMvpolyPoly35
import Proofs.General.AuxLeLemmas21
import Proofs.MvPolynomial.MvpolyPolyMatrix83

@[expose] public section

namespace aux_sym_5167.aux_sym_3096.aux_sym_7037
open MvPolynomial aux_sym_5167.V.aux_sym_7037

private theorem aeval_eq_of_mvpoly_option_lem {μ R : Type} [CommRing R] (x : Option μ → R)
    (q : MvPolynomial (Option μ) ℤ) :
    aeval x q = mvpolyPolyAlgHomDef_9 (x ∘ some) (x none) (optionEquivLeft ℤ μ q) := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    simp only [mvpolyPolyAlgHomDef_9, optionEquivLeft_C, Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, aeval_C]
  | add p q hp hq => simp only [map_add, hp, hq, mvpolyPolyAlgHomDef_9, Polynomial.eval₂_add]
  | mul_X p o hp =>
    cases o <;> simp [hp, mvpolyPolyAlgHomDef_9, optionEquivLeft_X_none, optionEquivLeft_X_some]

private theorem aeval_eval_of_mvpoly_lem_7 {μ R K : Type} [CommRing R] [CommRing K] (π : R →+* K)
    (x : Option μ → R) (q : MvPolynomial (Option μ) ℤ) :
    π (aeval x q) =
      ((optionEquivLeft ℤ μ q).map (π.comp (aeval (x ∘ some)).toRingHom)).eval (π (x none)) := by
  rw [aeval_eq_of_mvpoly_option_lem, mvpolyPolyAlgHomDef_9, Polynomial.hom_eval₂, Polynomial.eval_map]

private theorem poly_finset_eq_of_mvpoly_lem_4 {τ R : Type} [CommRing R] (w : τ → R) (x : R)
    (ν : Polynomial (MvPolynomial τ ℤ)) :
    mvpolyPolyAlgHomDef_9 w x ν = ∑ k ∈ Finset.range (ν.natDegree + 1), aeval w (ν.coeff k) * x ^ k :=
  Polynomial.eval₂_eq_sum_range _ _

private theorem coeff_aeval_ne_zero_of_mvpoly_lem {τ R : Type} [CommRing R] {w : τ → R} {x : R}
    {ν : Polynomial (MvPolynomial τ ℤ)} (h : mvpolyPolyAlgHomDef_9 w x ν ≠ 0) :
    ∃ k, aeval w (ν.coeff k) ≠ 0 := by
  by_contra! h'
  exact h (by simp [poly_finset_eq_of_mvpoly_lem_4, h'])

open Polynomial in
private theorem eval_ne_zero_of_poly_lem_4 {K : Type} [Field K] [IsAlgClosed K] {ν P q r c : K[X]}
    (hν : ν ≠ 0) (hr : r ≠ 0) (aux_sym_8921 : r.natDegree < ν.natDegree)
    (h : c * P ^ ν.natDegree = q * ν + r) : ∃ a, ν.eval a = 0 ∧ P.eval a ≠ 0 := by
  classical
  by_contra! aux_sym_3246
  have hdvd : ν ∣ P ^ ν.natDegree := by
    rcases eq_or_ne P 0 with hP | hP
    · rw [hP, zero_pow (by omega)]
      exact dvd_zero _
    conv_lhs =>
      rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C (p := ν) IsAlgClosed.card_roots_eq_natDegree]
    rw [(isUnit_C.mpr (leadingCoeff_ne_zero.mpr hν).isUnit).mul_left_dvd,
      Multiset.prod_X_sub_C_dvd_iff_le_roots (pow_ne_zero _ hP), roots_pow, Multiset.le_iff_count]
    intro a
    rcases Nat.eq_zero_or_pos (ν.roots.count a) with h0 | hpos
    · simp [h0]
    have aux_sym_5102 : P.eval a = 0 := aux_sym_3246 a (Multiset.count_pos.mp hpos |> (mem_roots hν).mp)
    have : 1 ≤ P.roots.count a := Multiset.count_pos.mpr ((mem_roots hP).mpr aux_sym_5102)
    calc ν.roots.count a ≤ ν.roots.card := Multiset.count_le_card _ _
      _ = ν.natDegree := IsAlgClosed.card_roots_eq_natDegree
      _ ≤ (ν.natDegree • P.roots).count a := by rw [Multiset.count_nsmul]; nlinarith
  have h_step_53786 : ν ∣ r := by
    rw [show r = c * P ^ ν.natDegree - q * ν by rw [h]; ring]
    exact dvd_sub (dvd_mul_of_dvd_right hdvd c) (dvd_mul_left ν q)
  exact hr (eq_zero_of_dvd_of_natDegree_lt h_step_53786 aux_sym_8921)

section AuxNs6858
variable {σ : Type}

private theorem aux_sym_6714 {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : aux_sym_388 g P) :
    aux_sym_388 g' P :=
  (aux_lem_31905 σ σ g g' P P).1 h hP

private theorem of_mvpoly_poly_lem_7 {g g' : ℕ} {q : Polynomial (MvPolynomial σ ℤ)} (h : g ≤ g')
    (hq : AuxNs4315 g q) : AuxNs4315 g' q :=
  ⟨hq.1.trans h, fun k => aux_sym_6714 h (hq.2 k)⟩

private theorem mvpoly_lem_83 (g : ℕ) : aux_sym_388 g (0 : MvPolynomial σ ℤ) :=
  (aux_lem_31905 σ σ g g 0 0).2.1

private theorem aux_sym_413 (g : ℕ) : aux_sym_388 g (1 : MvPolynomial σ ℤ) := by
  simpa using (aux_lem_31905 σ σ g g 0 0).2.2.2.1 1 (Nat.one_le_two_pow)

private theorem aux_lem_16499 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) : aux_sym_388 g (-P) :=
  (aux_lem_31905 σ σ g g P P).2.2.2.2.1 hP

private theorem aux_lem_8754 {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : aux_sym_388 g P)
    (hQ : aux_sym_388 g' Q) : aux_sym_388 (g + g') (P * Q) :=
  (aux_lem_31905 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem aux_lem_9332 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) (k : ℕ) :
    aux_sym_388 (k * g) (P ^ k) :=
  (aux_lem_31905 σ σ g g P P).2.2.2.2.2.2.2.1 hP k

private theorem aux_sym_10023 {τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : aux_sym_388 g P)
    (f : σ → τ) : aux_sym_388 g (rename f P) :=
  (aux_lem_31905 σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

private theorem sum_prod_mem_of_mvpoly_lem_6 {τ : Type} {g : ℕ} (s : Finset τ) (f : τ → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, aux_sym_388 g (f i)) :
    aux_sym_388 (g + s.card) (∑ i ∈ s, f i) ∧ aux_sym_388 (s.card * g) (∏ i ∈ s, f i) :=
  (aux_lem_31905 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf

private theorem of_mvpoly_option_lem_19 {g : ℕ} {R : MvPolynomial (Option σ) ℤ}
    (hR : aux_sym_388 g R) : AuxNs4315 g (optionEquivLeft ℤ σ R) :=
  (aux_lem_31905 σ σ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 R hR

private theorem of_mvpoly_poly_lem_27 {g : ℕ} {q : Polynomial (MvPolynomial σ ℤ)}
    (hq : AuxNs4315 g q) : aux_sym_388 (2 * g + 1) ((optionEquivLeft ℤ σ).symm q) :=
  (aux_lem_31905 σ σ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 _ (by simpa using hq)

private theorem poly_of_mvpoly_lem {g : ℕ} {ν : Polynomial (MvPolynomial σ ℤ)}
    (hν : AuxNs4315 g ν) : AuxNs4315 (g + g) (Polynomial.derivative ν) := by
  refine ⟨(Polynomial.natDegree_derivative_le ν).trans (by have := hν.1; omega), fun k => ?_⟩
  rw [Polynomial.coeff_derivative]
  by_cases hk : k + 1 ≤ g
  · have hc : ((k : MvPolynomial σ ℤ) + 1) = C ((k + 1 : ℕ) : ℤ) := by simp
    rw [hc]
    exact aux_lem_8754 (hν.2 _) ((aux_lem_31905 σ σ g g 0 0).2.2.2.1 _
      (by rw [Int.natAbs_natCast]; exact hk.trans Nat.lt_two_pow_self.le))
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hν.1; omega), zero_mul]
    exact mvpoly_lem_83 _

end AuxNs6858

section AuxNs4457
variable {μ F : Type} [Field F]

private def AuxNs3764 (b : ℕ) (S : Set (MvPolynomial (Option μ) ℤ)) (D : MvPolynomial (Option μ) ℤ)
    (t : Option μ → F) : Prop :=
  ∃ (S' : Set (MvPolynomial μ ℤ)) (D' : MvPolynomial μ ℤ), mvpolyDef_104 b S' ∧ aux_sym_388 b D' ∧
    mvpolyAevalDef_105 S' (t ∘ some) ∧ aeval (t ∘ some) D' ≠ 0 ∧ ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K]
      [IsAlgClosed K] [CharP K p] (y : μ → WittVector p K), wittMvpolyPrimeDef_5 S' D' y →
        ∃ x, wittMvpolyPrimeDef_5 S D x ∧ x ∘ some = y

private theorem AuxNs3764.mono {b b' : ℕ} {S : Set (MvPolynomial (Option μ) ℤ)}
    {D : MvPolynomial (Option μ) ℤ} {t : Option μ → F} (h : b ≤ b') :
    AuxNs3764 b S D t → AuxNs3764 b' S D t := by
  rintro ⟨S', D', hS', hD', h_step_12352⟩
  exact ⟨S', D', fun q hq => aux_sym_6714 h (hS' q hq), aux_sym_6714 h hD', h_step_12352⟩

private theorem of_mvpoly_coeff_lem_4 {g : ℕ} {S : Set (MvPolynomial (Option μ) ℤ)}
    {D : MvPolynomial (Option μ) ℤ} {t : Option μ → F} (hS : mvpolyDef_104 g S) (hD : aux_sym_388 g D)
    (h_step_21322 : aeval t D ≠ 0)
    (h_step_31574 : ∀ q ∈ S, ∀ k, aeval (t ∘ some) ((optionEquivLeft ℤ μ q).coeff k) = 0) :
    AuxNs3764 g S D t := by
  obtain ⟨k₀, hk₀⟩ := coeff_aeval_ne_zero_of_mvpoly_lem (w := t ∘ some) (x := t none)
    (ν := optionEquivLeft ℤ μ D) (by rwa [← aeval_eq_of_mvpoly_option_lem])
  refine ⟨{c | ∃ q ∈ S, ∃ k, c = (optionEquivLeft ℤ μ q).coeff k},
    (optionEquivLeft ℤ μ D).coeff k₀, ?_, (of_mvpoly_option_lem_19 hD).2 k₀, ?_, hk₀, ?_⟩
  · rintro _ ⟨q, hq, k, rfl⟩
    exact (of_mvpoly_option_lem_19 (hS q hq)).2 k
  · rintro _ ⟨q, hq, k, rfl⟩
    exact h_step_31574 q hq k
  intro p _ K _ _ _ y ⟨hy0, h_step_27721⟩
  set φ : MvPolynomial μ ℤ →+* K := WittVector.constantCoeff.comp (aeval y).toRingHom
  have hP : (optionEquivLeft ℤ μ D).map φ ≠ 0 := fun h0 => h_step_27721 <| by
    have h1 := congrArg (Polynomial.coeff · k₀) h0
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at h1
    rw [← WittVector.constantCoeff_apply]
    exact h1
  obtain ⟨a, ha⟩ := Polynomial.exists_eval_ne_zero_of_natDegree_lt_card _ hP
    (Cardinal.natCast_lt_aleph0.trans_le (Cardinal.aleph0_le_mk K))
  refine ⟨fun o => o.elim (WittVector.teichmuller p a) y, ⟨fun q hq => ?_, ?_⟩, rfl⟩
  · rw [aeval_eq_of_mvpoly_option_lem, poly_finset_eq_of_mvpoly_lem_4]
    exact Finset.sum_eq_zero fun k _ => mul_eq_zero_of_left (hy0 _ ⟨q, hq, k, rfl⟩) _
  · rw [← WittVector.constantCoeff_apply, aeval_eval_of_mvpoly_lem_7]
    convert ha using 2 <;> rfl

end AuxNs4457

private theorem aux_lem_5640 {μ F : Type} [Field F] {G : ℕ → ℕ} (hG : aux_sym_8606 G)
    (h_step_24698 : mvpolyProdDef G) {g : ℕ} {t : Option μ → F} {ν : Polynomial (MvPolynomial μ ℤ)}
    (hν : AuxNs4315 (G g) ν) (aux_sym_8921 : 0 < ν.natDegree) (hlc : aeval (t ∘ some) ν.leadingCoeff ≠ 0)
    {f : MvPolynomial (Option μ) ℤ} (hf : aux_sym_388 g f) (hft : aeval t f = 0) :
    ∃ (E : MvPolynomial (Option μ) ℤ) (L : Set (MvPolynomial μ ℤ)), aux_sym_388 (G^[5] g) E ∧
      mvpolyDef_104 (G^[2] g) L ∧ mvpolyAevalDef_105 L (t ∘ some) ∧ aeval t E ≠ 0 ∧
      ∀ (R : Type) [CommRing R] [IsDomain R] (x : Option μ → R), mvpolyAevalDef_105 L (x ∘ some) →
        mvpolyPolyAlgHomDef_9 (x ∘ some) (x none) ν = 0 → aeval x E ≠ 0 → aeval x f = 0 := by
  classical
  obtain ⟨hlt, -, -, hmono, aux_sym_5024, -⟩ := aux_lem_6251 G hG
  have hle : ∀ i j, i ≤ j → G^[i] g ≤ G^[j] g := fun i j h => hmono i j g g h le_rfl
  set e : Option μ → Unit ⊕ μ := fun o => o.elim (Sum.inl ()) Sum.inr
  set h : Polynomial (MvPolynomial (Unit ⊕ μ) ℤ) := Polynomial.X - Polynomial.C (rename e f)
  have hh : AuxNs4315 (G g) h := by
    refine ⟨(Polynomial.natDegree_X_sub_C_le _).trans (by have := hlt g; omega), fun k => ?_⟩
    rcases k with _ | _ | k
    · simpa [h] using aux_lem_16499 (aux_sym_10023 (aux_sym_6714 (hlt g).le hf) e)
    · simpa [h] using aux_sym_413 (G g)
    · simpa [h, Polynomial.coeff_X, Polynomial.coeff_C] using mvpoly_lem_83 (G g)
  obtain ⟨χ, n, hχ, h_step_34218, aux_sym_5102⟩ := h_step_24698 μ Unit (G g) (fun _ => ν) h
    (by simp only [Fintype.card_unit]; have := hlt g; omega) (fun _ => ⟨hν, aux_sym_8921⟩) hh
    (Polynomial.monic_X_sub_C _)
  have hex : ∃ r, aeval (t ∘ some) (χ.coeff r) ≠ 0 := ⟨χ.natDegree, by simp [h_step_34218, hlc]⟩
  obtain ⟨r, hr, aux_sym_8976⟩ : ∃ r, aeval (t ∘ some) (χ.coeff r) ≠ 0 ∧
      ∀ k < r, aeval (t ∘ some) (χ.coeff k) = 0 :=
    ⟨Nat.find hex, Nat.find_spec hex, fun k hk => not_not.mp (Nat.find_min hex hk)⟩
  have h_step_30840 : r ≤ χ.natDegree :=
    Polynomial.le_natDegree_of_ne_zero fun h0 => hr (by rw [h0, map_zero])
  obtain ⟨m, hm⟩ : ∃ m, χ.natDegree + 1 = r + m := ⟨_, (Nat.add_sub_cancel' (by omega)).symm⟩
  set E := ∑ k ∈ Finset.range m, rename some (χ.coeff (r + k)) * f ^ k
  have h_step_34158 : ∀ (R : Type) [CommRing R] (x : Option μ → R), aeval x E =
      ∑ k ∈ Finset.range m, aeval (x ∘ some) (χ.coeff (r + k)) * aeval x f ^ k := by
    intro R _ x
    simp [E, aeval_rename]
  refine ⟨E, χ.coeff '' Set.Iio r, ?_, fun _ ⟨k, _, hk⟩ => hk ▸ hχ.2 k,
    fun _ ⟨k, hk, hk'⟩ => hk' ▸ aux_sym_8976 k hk, ?_, ?_⟩
  · have h_step_21211 : χ.natDegree ≤ G^[2] g := hχ.1
    have h_step_12338 : ∀ k ∈ Finset.range m,
        aux_sym_388 (G^[4] g) (rename some (χ.coeff (r + k)) * f ^ k) := by
      intro k hk
      have hk' : k ≤ G^[2] g := by have := Finset.mem_range.mp hk; omega
      refine aux_sym_6714 ?_ (aux_lem_8754 (aux_sym_10023 (hχ.2 _) some) (aux_lem_9332 hf k))
      exact (aux_sym_5024 3 g _ _ (hle 2 3 (by omega)) (aux_sym_5024 2 g k g hk' (hle 0 2 (by omega))).2.1).1
    refine aux_sym_6714 ?_ (sum_prod_mem_of_mvpoly_lem_6 _ _ h_step_12338).1
    have h23 : G^[2] g < G^[3] g := by
      rw [Function.iterate_succ_apply' G 2]
      exact hlt _
    have aux_sym_4030 := hle 3 4 (by omega)
    exact (aux_sym_5024 4 g _ _ le_rfl (by rw [Finset.card_range]; omega)).1
  · rw [h_step_34158]
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [Finset.sum_range_succ']
    simpa [hft] using hr
  · intro R _ _ x hL h_step_12390 hE
    have hx : Sum.elim (fun _ : Unit => x none) (x ∘ some) ∘ e = x :=
      funext fun o => by cases o <;> rfl
    have h0 := aux_sym_5102 R (x ∘ some) (fun _ => x none) (aeval x f) (fun _ => h_step_12390)
      (by simp [mvpolyPolyAlgHomDef_9, h, aeval_rename, hx])
    have hsplit : mvpolyPolyAlgHomDef_9 (x ∘ some) (aeval x f) χ = ∑ k ∈ Finset.range r,
        aeval (x ∘ some) (χ.coeff k) * aeval x f ^ k + aeval x f ^ r * aeval x E := by
      rw [poly_finset_eq_of_mvpoly_lem_4, hm, Finset.sum_range_add, h_step_34158, Finset.mul_sum]
      exact congrArg _ (Finset.sum_congr rfl fun k _ => by ring)
    rw [hsplit, Finset.sum_eq_zero fun k hk => by
      rw [hL _ ⟨k, Finset.mem_range.mp hk, rfl⟩, zero_mul], zero_add] at h0
    by_contra aux_sym_8036
    exact mul_ne_zero (pow_ne_zero _ aux_sym_8036) hE h0

theorem aux_lem_31327 : AuxNs6156 := by
  intro h_step_36338 G G' h_step_51950 h_step_49761 h_step_24698 h_step_51424 h_step_34634 μ _ F _ _ g S D t hcard hS hD aux_sym_6647 h_step_21322
  obtain ⟨hG, hG'⟩ := h_step_51950
  obtain ⟨hlt, -, -, hmono, aux_sym_5024, -⟩ := aux_lem_6251 G hG
  have hle : ∀ i j, i ≤ j → G^[i] g ≤ G^[j] g := fun i j h => hmono i j g g h le_rfl
  have hsucc : ∀ i, G^[i] g < G^[i + 1] g := fun i => by
    rw [Function.iterate_succ_apply']
    exact hlt _
  suffices hP : AuxNs3764 (G^[99] g) S D t from hP.mono (hG' g)
  by_cases h_step_31574 : ∀ q ∈ S, ∀ k, aeval (t ∘ some) ((optionEquivLeft ℤ μ q).coeff k) = 0
  · exact (of_mvpoly_coeff_lem_4 hS hD h_step_21322 h_step_31574).mono (hle 0 99 (by omega))
  push Not at h_step_31574
  obtain ⟨q, hq, k, hk⟩ := h_step_31574
  obtain ⟨ν, hν, aux_sym_8921, hlc, h_step_3842, h_step_32982⟩ := h_step_51424 μ F g (t ∘ some) (t none)
    ⟨optionEquivLeft ℤ μ q, of_mvpoly_option_lem_19 (hS q hq), ⟨k, hk⟩,
      by rw [← aeval_eq_of_mvpoly_option_lem]; exact aux_sym_6647 q hq⟩
  have h_step_35436 : ∀ f, ∃ (E : MvPolynomial (Option μ) ℤ) (L : Set (MvPolynomial μ ℤ)), f ∈ S →
      aux_sym_388 (G^[5] g) E ∧ mvpolyDef_104 (G^[2] g) L ∧ mvpolyAevalDef_105 L (t ∘ some) ∧ aeval t E ≠ 0 ∧
      ∀ (R : Type) [CommRing R] [IsDomain R] (x : Option μ → R), mvpolyAevalDef_105 L (x ∘ some) →
        mvpolyPolyAlgHomDef_9 (x ∘ some) (x none) ν = 0 → aeval x E ≠ 0 → aeval x f = 0 := fun f => by
    by_cases hf : f ∈ S
    · obtain ⟨E, L, hE⟩ := aux_lem_5640 hG h_step_24698 hν aux_sym_8921 hlc (hS f hf) (aux_sym_6647 f hf)
      exact ⟨E, L, fun _ => hE⟩
    · exact ⟨0, ∅, fun h => (hf h).elim⟩
  choose E L h_step_54773 using h_step_35436
  classical
  obtain ⟨s, hscard, h_step_48857⟩ := h_step_34634 (Option μ) g (by omega)
  set s' := s.filter (· ∈ S)
  set aux_sym_1348 := D * (optionEquivLeft ℤ μ).symm (Polynomial.derivative ν) * ∏ f ∈ s', E f
  have h_step_41706 : aux_sym_388 (G^[8] g) aux_sym_1348 := by
    have aux_sym_8200 := (sum_prod_mem_of_mvpoly_lem_6 s' E fun f hf => (h_step_54773 f (Finset.mem_filter.mp hf).2).1).2
    refine aux_sym_6714 ?_ (aux_lem_8754 (aux_lem_8754 hD
      (of_mvpoly_poly_lem_27 (poly_of_mvpoly_lem hν))) aux_sym_8200)
    have h2 : G g + G g ≤ G^[2] g := (aux_sym_5024 1 g (G g) (G g) le_rfl le_rfl).1
    have h3 : G g + G g + (G g + G g) ≤ G^[3] g := (aux_sym_5024 2 g _ _ h2 h2).1
    have aux_sym_4030 : G^[3] g < G^[4] g := hsucc 3
    have h_step_24792 : s'.card ≤ G^[5] g :=
      (Finset.card_filter_le _ _).trans (hscard.trans (hle 1 5 (by omega)))
    have aux_sym_10106 : s'.card * G^[5] g ≤ G^[6] g := (aux_sym_5024 5 g _ _ h_step_24792 le_rfl).2.1
    have h7 : g + (2 * (G g + G g) + 1) ≤ G^[7] g :=
      (aux_sym_5024 6 g g _ (hle 0 6 (by omega)) (by have := hle 4 6 (by omega); omega)).1
    exact (aux_sym_5024 7 g _ _ h7 (aux_sym_10106.trans (hle 6 7 (by omega)))).1
  obtain ⟨qq, rem, aux_sym_2075, h_step_45793, h_step_1963⟩ :=
    h_step_49761 μ (G^[9] g) ν (optionEquivLeft ℤ μ (aux_sym_1348 ^ ν.natDegree))
    (of_mvpoly_poly_lem_7 (hle 1 9 (by omega)) hν)
    (of_mvpoly_option_lem_19 (aux_sym_6714
      (aux_sym_5024 8 g _ _ (hν.1.trans (hle 1 8 (by omega))) le_rfl).2.1 (aux_lem_9332 h_step_41706 _))) aux_sym_8921
  have h_step_39666 : aeval t aux_sym_1348 ≠ 0 := by
    simp only [aux_sym_1348, map_mul, map_prod]
    refine mul_ne_zero (mul_ne_zero h_step_21322 ?_)
      (Finset.prod_ne_zero_iff.mpr fun f hf => (h_step_54773 f (Finset.mem_filter.mp hf).2).2.2.2.1)
    rw [aeval_eq_of_mvpoly_option_lem, AlgEquiv.apply_symm_apply]
    exact h_step_32982
  have h_step_7146 : mvpolyPolyAlgHomDef_9 (t ∘ some) (t none) rem ≠ 0 := by
    have h1 := congrArg (mvpolyPolyAlgHomDef_9 (t ∘ some) (t none)) aux_sym_2075
    have h2 := (aeval_eq_of_mvpoly_option_lem t (aux_sym_1348 ^ ν.natDegree)).symm
    simp only [mvpolyPolyAlgHomDef_9, Polynomial.eval₂_mul, Polynomial.eval₂_add, Polynomial.eval₂_pow,
      Polynomial.eval₂_C] at h1 h2 h_step_3842
    rw [h_step_3842, mul_zero, zero_add, h2] at h1
    rw [mvpolyPolyAlgHomDef_9, ← h1]
    exact mul_ne_zero (pow_ne_zero _ hlc) (by rw [map_pow]; exact pow_ne_zero _ h_step_39666)
  obtain ⟨j, hj⟩ := coeff_aeval_ne_zero_of_mvpoly_lem h_step_7146
  refine ⟨{c | ∃ f ∈ S, c ∈ L f}, ν.leadingCoeff * rem.coeff j, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨f, hf, hc⟩
    exact aux_sym_6714 (hle 2 99 (by omega)) ((h_step_54773 f hf).2.1 _ hc)
  · refine aux_sym_6714 ?_ (aux_lem_8754 (hν.2 _) (h_step_1963.2 j))
    have h_step_42554 : G (G^[9] g) = G^[10] g := (Function.iterate_succ_apply' G 9 g).symm
    rw [h_step_42554]
    exact ((aux_sym_5024 10 g _ _ (hle 1 10 (by omega)) le_rfl).1).trans (hle 11 99 (by omega))
  · rintro _ ⟨f, hf, hc⟩
    exact (h_step_54773 f hf).2.2.1 _ hc
  · rw [map_mul]
    exact mul_ne_zero hlc hj
  intro p _ K _ _ _ y ⟨hy0, h_step_27721⟩
  set ψ : MvPolynomial μ ℤ →+* WittVector p K := (aeval y).toRingHom
  set φ : MvPolynomial μ ℤ →+* K := WittVector.constantCoeff.comp ψ
  have hφ : φ ν.leadingCoeff * φ (rem.coeff j) ≠ 0 := by
    rw [← map_mul, RingHom.comp_apply, WittVector.constantCoeff_apply]
    exact h_step_27721
  have h_step_8342 := left_ne_zero_of_mul hφ
  have h_step_11130 : (ν.map φ).natDegree = ν.natDegree :=
    Polynomial.natDegree_map_of_leadingCoeff_ne_zero φ h_step_8342
  have aux_sym_5060 := congrArg (Polynomial.map φ) aux_sym_2075
  simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_C,
    map_pow] at aux_sym_5060
  rw [← h_step_11130] at aux_sym_5060
  obtain ⟨a, ha0, h_step_42067⟩ := eval_ne_zero_of_poly_lem_4
    (fun h0 => by rw [h0, Polynomial.natDegree_zero] at h_step_11130; omega)
    (fun h0 => right_ne_zero_of_mul hφ (by simpa using congrArg (Polynomial.coeff · j) h0))
    ((Polynomial.natDegree_map_le).trans_lt (h_step_11130 ▸ h_step_45793)) aux_sym_5060
  simp only [aux_sym_1348, map_mul, map_prod, AlgEquiv.apply_symm_apply, Polynomial.map_mul,
    Polynomial.map_prod, Polynomial.eval_mul, Polynomial.eval_prod, mul_ne_zero_iff,
    Finset.prod_ne_zero_iff] at h_step_42067
  obtain ⟨⟨h_step_11217, h_step_50530⟩, h_step_52434⟩ := h_step_42067
  have h_step_47948 : ψ ν.leadingCoeff ≠ 0 := fun h0 => h_step_8342 (by rw [RingHom.comp_apply, h0, map_zero])
  obtain ⟨z, hz, hza⟩ := h_step_36338 p K (ν.map ψ) a
    (by rw [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero ψ h_step_47948,
      ← WittVector.constantCoeff_apply]; exact h_step_8342)
    (by rw [Polynomial.eval₂_map]; rwa [Polynomial.eval_map] at ha0)
    (by rw [Polynomial.derivative_map, Polynomial.eval₂_map]; rwa [Polynomial.eval_map] at h_step_50530)
  have h_step_36856 : WittVector.constantCoeff z = a := by rw [WittVector.constantCoeff_apply, hza]
  have h_step_29184 : mvpolyPolyAlgHomDef_9 y z ν = 0 := by rw [← hz, Polynomial.eval_map]; rfl
  refine ⟨fun o => o.elim z y, ⟨fun f hf => ?_, ?_⟩, rfl⟩
  · have aux_sym_6822 : f ∈ s' := Finset.mem_filter.mpr ⟨h_step_48857 f (hS f hf), hf⟩
    refine (h_step_54773 f hf).2.2.2.2 (WittVector p K) _ (fun c hc => hy0 c ⟨f, hf, hc⟩) h_step_29184
      fun h0 => h_step_52434 f aux_sym_6822 ?_
    have h1 := aeval_eval_of_mvpoly_lem_7 WittVector.constantCoeff (fun o => o.elim z y) (E f)
    rw [h0, map_zero] at h1
    exact h_step_36856 ▸ h1.symm
  · rw [← WittVector.constantCoeff_apply, aeval_eval_of_mvpoly_lem_7]
    exact h_step_36856 ▸ h_step_11217

end aux_sym_5167.aux_sym_3096.aux_sym_7037
