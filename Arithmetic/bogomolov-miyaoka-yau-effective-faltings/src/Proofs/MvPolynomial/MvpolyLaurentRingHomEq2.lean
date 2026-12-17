import Proofs.General.AuxLemmas707
import Proofs.LaurentSeries.LaurentSubmoduleRingHom2
import Proofs.LaurentSeries.LaurentSubmoduleAlgHom2
import Proofs.MvPolynomial.MvpolyLaurentRingHomEqZero
import Proofs.General.AuxLeLemmas79
import Proofs.MvPolynomial.MvpolyLaurentCoprimeLe

noncomputable section

open MvPolynomial aux_sym_5167.V.aux_sym_7037
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs93

open MvpolyLaurentNs16 AuxNs2928 AuxNs6359

variable {g : ℕ}

private theorem aeval_of_mvpoly_lem_11 {A B σ : Type} [CommRing A] [CommRing B] (ρ : A →+* B) (x : σ → A)
    (Q : MvPolynomial σ ℤ) : ρ (aeval x Q) = aeval (ρ ∘ x) Q :=
  MvPolynomial.comp_aeval_apply x ρ.toIntAlgHom Q

private theorem eq_of_ring_hom_lem_181 {A B : Type} [CommRing A] [CommRing B] (ρ : A →+* B) (C : AuxStruct209 A g) {N : ℕ}
    (co : Fin N → ℕ × ℤ) : (C.map ρ).aux_sym_313 co = ρ ∘ C.aux_sym_313 co := rfl

private theorem aux_le_lem_10109 {A : Type} [CommRing A] (ν : RingSeminorm A) (hν : ν 1 ≤ 1) (m : ℕ) :
    ν (m : A) ≤ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    push_cast
    exact (map_add_le_add ν _ _).trans (by linarith)

private theorem aux_sym_6714 {σ : Type} {k k' : ℕ} {P : MvPolynomial σ ℤ} (h : aux_sym_388 k P) (hk : k ≤ k') :
    aux_sym_388 k' P :=
  ⟨h.1.trans hk, h.2.trans (Nat.pow_le_pow_right (by norm_num) hk)⟩

private theorem mvpoly_lem_83 {σ : Type} (k : ℕ) : aux_sym_388 k (0 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  simp

private theorem aux_eq_lem_220 {A : Type} [CommRing A] (C : AuxStruct209 A g) : C.map (RingHom.id A) = C := by
  cases C
  simp only [AuxStruct209.map, AuxStruct209.mk.injEq, true_and]
  funext j
  ext n
  rfl

private theorem aux_lem_12172 (hg : 0 < g) : 2 * g ∣ small g :=
  Nat.dvd_factorial (by omega) (by nlinarith [Nat.le_self_pow (show 4 ≠ 0 by norm_num) (4 * g + 2)])

private theorem aux_le_lem_3598 (hg : 0 < g) : (4 * g + 2) ^ 4 + 1 ≤ 10000 * g ^ 4 := by
  have : 4 * g + 2 ≤ 6 * g := by omega
  have h := Nat.pow_le_pow_left this 4
  rw [mul_pow] at h
  norm_num at h
  have := Nat.one_le_pow 4 g hg
  omega

private theorem aux_le_lem_6393 (hg : 0 < g) : 20 * (g + (12 * (4 * g ^ 2 - 1) + 1) + 1) + 42 ≤ 10000 * g ^ 4 := by
  have h1 : g ≤ g ^ 2 := Nat.le_self_pow (by norm_num) g
  have h2 : g ^ 2 ≤ g ^ 4 := Nat.pow_le_pow_right hg (by norm_num)
  have h3 := Nat.one_le_pow 4 g hg
  omega

private theorem aux_le_lem_7447 (hg : 0 < g) : 2 ≤ 10000 * g ^ 4 := by
  have := Nat.one_le_pow 4 g hg
  omega

private theorem aux_le_lem_2075 (hg : 0 < g) :
    ((4 * g + 2) ^ 4 + 1) ^ (4 * g + 2) * ((4 * g + 2) ^ 4 + 1) ^ (4 * g + 3) ≤ aux_decl_751 g := by
  have h3 := aux_le_lem_4630 hg
  have hK : (4 * g + 2) ^ 4 + 1 ≤ ex^[3] g := by
    refine le_trans ?_ h3
    exact aux_le_lem_3598 hg
  have hE : 8 * g + 5 ≤ ex^[3] g := le_trans (by nlinarith [Nat.one_le_pow 4 g hg, Nat.le_self_pow (show 4 ≠ 0 by norm_num) g]) h3
  rw [← pow_add, show 4 * g + 2 + (4 * g + 3) = 8 * g + 5 by ring]
  refine (aux_le_lem_3385 hK hE).trans (aux_le_lem_3260 hg ?_)
  nlinarith [Nat.one_le_pow 4 g hg]

theorem aux_lem_20931 : auxDef_7321 := by
  intro h_step_51569 aux_sym_5231 aux_sym_9467 aux_sym_5120 aux_sym_8206 aux_sym_1311 g N S co hg hS h_step_3659 hrange
  obtain ⟨R, _, t, C, ht, h_step_31245, hCS, hsurj, huniv, aux_sym_7917⟩ := aux_sym_8206 g N S co hg hS hrange
  set K := (4 * g + 2) ^ 4 with h_step_23840
  set M := 12 * (4 * g ^ 2 - 1) + 1 with h_step_20107
  set n₀ := 20 * (g + M + 1) with hn₀
  have hu : IsUnit (small g : R) := ⟨⟨_, t, ht, by rw [mul_comm]; exact ht⟩, rfl⟩
  set t₂ : R := ((small g / (2 * g) : ℕ) : R) * t with h_step_39286
  have ht₂ : ((2 * g : ℕ) : R) * t₂ = 1 := by
    rw [h_step_39286, ← mul_assoc, ← Nat.cast_mul, Nat.mul_div_cancel' (aux_lem_12172 hg), ht]
  let ι := (Fin (4 * g + 2) → Fin (K + 1)) × (Fin (4 * g + 3) → Fin (K + 1))
  let aux_sym_1749 : ι → Fin (4 * g + 2) → ℕ := fun i h => (i.1 h : ℕ)
  let aux_sym_6002 : ι → Fin (4 * g + 3) → ℕ := fun i h => (i.2 h : ℕ)
  have hd : ∀ i, ∃ d, C.mvpolyLaurentCoeffDef_3 t₂ (aux_sym_1749 i) (aux_sym_6002 i) d := fun i => aux_exists_lem_445 aux_sym_5120 h_step_31245 hg hu ht₂ _ _
  choose d h_step_14344 using hd
  obtain ⟨ν, h_step_31800, h_step_30737, hrep⟩ := aux_sym_5231.1 R (Option (Fin N)) (fun o => o.elim t (C.aux_sym_313 co)) hsurj
  have aux_sym_8159 := aux_le_lem_4630 hg
  have h_step_25018 : 3 ≤ n₀ := by omega
  have hn : 10000 * g ^ 4 ≤ ex^[n₀] g := aux_sym_8159.trans (aux_le_lem_5421 h_step_25018 g)
  have hf : ∀ j ≤ M, aux_sym_5701 ν (ex^[n₀] g) (C.f j) := by
    intro j hj
    have h := aux_sym_7917 R (RingHom.id R) ν h_step_31800 (h_step_30737 none) (fun p => h_step_30737 (some p)) j
    rw [aux_eq_lem_220] at h
    exact ((aux_sym_9467 R ν h_step_31800).2.1 _ _ h).1 _ (aux_le_lem_5421 (by omega) g)
  have h_step_41736 : small g ≤ ex^[5] g := aux_le_lem_5717 g
  have h2 : 2 ≤ ex^[5] g := (aux_le_lem_7447 hg).trans (aux_sym_8159.trans (aux_le_lem_5421 (by norm_num) g))
  have h_step_3842 : ν t₂ ≤ 2 ^ ex^[n₀] g := by
    have h1 : ν t₂ ≤ (small g / (2 * g) : ℕ) * 2 :=
      (map_mul_le_mul ν _ _).trans (mul_le_mul (aux_le_lem_10109 ν h_step_31800 _) (h_step_30737 none) (apply_nonneg _ _)
        (Nat.cast_nonneg _))
    have h3 : (small g / (2 * g)) * 2 ≤ ex^[n₀] g :=
      ((Nat.mul_le_mul_right 2 (Nat.div_le_self _ _)).trans
        (by rw [mul_comm]; exact aux_le_lem_9758 h2 h_step_41736)).trans (aux_le_lem_5421 (by omega) g)
    refine h1.trans ?_
    exact_mod_cast (h3.trans (Nat.lt_two_pow_self).le)
  have hK : K ≤ ex^[n₀] g := (Nat.le_succ _).trans ((aux_le_lem_3598 hg).trans hn)
  have h_step_40247 : ∀ i, ν (d i) ≤ 2 ^ ex^[n₀ + 40] g := fun i =>
    le_of_mvpoly_laurent_lem aux_sym_5120 aux_sym_9467 hg (h_step_14344 i) (LaurentSubmoduleNs5.aux_lem_29748 h_step_31245 le_rfl)
      (LaurentSubmoduleNs5.aux_lem_29748 h_step_31245 (by omega)) (aux_lem_18870 h_step_31245 (by omega) _) (aux_lem_18870 h_step_31245 (by omega) _)
      (fun F₁ hF₁ => mvpoly_aeval_lem_15 aux_sym_5120 h_step_31245 hg ht₂ F₁ hF₁)
      (fun F₂ hF₂ y hy => mvpoly_aeval_of_laurent_lem_4 aux_sym_5120 h_step_31245 hg hu _ _ F₂ hF₂ hy)
      ν h_step_31800 n₀ hn hf h_step_3842 (fun h => (Nat.le_of_lt_succ (i.1 h).2).trans hK)
      (fun h => (Nat.le_of_lt_succ (i.2 h).2).trans hK)
  set s := ex^[n₀ + 40] g with hs
  have hP : ∀ i, ∃ P, aux_sym_388 (s + 1) P ∧ aeval (fun o : Option (Fin N) => o.elim t (C.aux_sym_313 co)) P = d i :=
    fun i => hrep (d i) s (h_step_40247 i)
  choose P hPb h_step_28935 using hP
  have hP₀ : ∀ i, ∃ P₀ : MvPolynomial (Fin N) ℤ, aux_sym_388 ((s + 1) * (small g + 1)) P₀ ∧
      ∀ (A : Type) [CommRing A] (x : Fin N → A) (u : A), (small g : ℕ) * u = 1 →
        aeval x P₀ = (small g : A) ^ (s + 1) * aeval (fun o : Option (Fin N) => o.elim u x) (P i) :=
    fun i => aux_sym_5231.2 (Fin N) (small g) (s + 1) (P i) (hPb i)
  choose P₀ h_step_862 h_step_13792 using hP₀
  have hsize : (s + 1) * (small g + 1) ≤ aux_decl_751 g := by
    have aux_sym_4074 : 2 ≤ s := h2.trans (aux_le_lem_5421 (by omega) g)
    have hss : small g ≤ s := h_step_41736.trans (aux_le_lem_5421 (by omega) g)
    have hA : 2 * s ≤ ex^[n₀ + 41] g := aux_le_lem_9758 aux_sym_4074 le_rfl
    have hB : (2 * s) * (2 * s) ≤ ex^[n₀ + 42] g := aux_le_lem_9758 hA hA
    have hC : (s + 1) * (small g + 1) ≤ (2 * s) * (2 * s) := Nat.mul_le_mul (by omega) (by omega)
    exact hC.trans (hB.trans (aux_le_lem_3260 hg (aux_le_lem_6393 hg)))
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  have hcard : Fintype.card ι ≤ aux_decl_751 g := by
    simp only [ι, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
    exact aux_le_lem_2075 hg
  refine ⟨fun l => if h : (l : ℕ) < Fintype.card ι then P₀ (e.symm ⟨l, h⟩) else 0, fun l => ?_, ?_⟩
  · dsimp only
    split_ifs
    · exact aux_sym_6714 (h_step_862 _) hsize
    · exact mvpoly_lem_83 _
  intro R' _ D hu' h_step_38058 h_step_30864 h_step_48966 L _ _ ρ
  set D' := D.map ρ with hD'
  have h_step_35492 : D'.AuxNs91 := BaseChange.of_ring_hom_lem_37 ρ h_step_38058
  have h_step_27449 : D'.AuxNs285 := BaseChange.of_ring_hom_lem_84 ρ h_step_30864
  have h_step_8349 : (small g : L) ≠ 0 := by
    have := hu'.map ρ
    rw [map_natCast] at this
    exact this.ne_zero
  obtain ⟨ρ', h_step_39170⟩ := huniv L D' h_step_8349 h_step_35492 h_step_27449 (by rw [hD', ← h_step_48966]; rfl)
  have h_step_5736 : (small g : L) * ρ' t = 1 := by rw [← map_natCast ρ', ← map_mul, ht, map_one]
  have aux_sym_1515 : ∀ i, ρ (aeval (D.aux_sym_313 co) (P₀ i)) = (small g : L) ^ (s + 1) * ρ' (d i) := by
    intro i
    rw [aeval_of_mvpoly_lem_11, ← eq_of_ring_hom_lem_181, ← hD', ← h_step_39170, eq_of_ring_hom_lem_181, ← aeval_of_mvpoly_lem_11, h_step_13792 i R (C.aux_sym_313 co) t ht,
      map_mul, map_pow, map_natCast, h_step_28935]
  have hiff : ∀ i, ρ (aeval (D.aux_sym_313 co) (P₀ i)) ≠ 0 ↔ ρ' (d i) ≠ 0 := by
    intro i
    rw [aux_sym_1515]
    exact ⟨fun h h' => h (by rw [h', mul_zero]), fun h => mul_ne_zero (pow_ne_zero _ h_step_8349) h⟩
  have h_step_36942 : ((2 * g : ℕ) : L) * ρ' t₂ = 1 := by rw [← map_natCast ρ', ← map_mul, ht₂, map_one]
  rw [aux_sym_1311 L g D' (ρ' t₂) hg h_step_8349 h_step_36942 h_step_35492]
  have h_step_27363 : IsUnit (small g : L) := isUnit_iff_ne_zero.2 h_step_8349
  constructor
  · rintro ⟨l, hl⟩
    dsimp only at hl
    split_ifs at hl with h
    · set i := e.symm ⟨l, h⟩
      refine ⟨aux_sym_1749 i, aux_sym_6002 i, ρ' (d i), fun h' => (Nat.le_of_lt_succ (i.1 h').2),
        fun h' => (Nat.le_of_lt_succ (i.2 h').2), ?_, (hiff i).1 hl⟩
      rw [← h_step_39170]
      exact of_ring_hom_lem_55 aux_sym_5120 h_step_31245 hg hu ht₂ (h_step_14344 i) ρ'
    · exact absurd (by simp) hl
  · rintro ⟨b, b', d', hb, hb', hd', h_step_25613⟩
    let i : ι := (fun h => ⟨b h, Nat.lt_succ_of_le (hb h)⟩, fun h => ⟨b' h, Nat.lt_succ_of_le (hb' h)⟩)
    have aux_sym_6026 : aux_sym_1749 i = b := rfl
    have h_step_18446 : aux_sym_6002 i = b' := rfl
    have aux_sym_5060 : D'.mvpolyLaurentCoeffDef_3 (ρ' t₂) b b' (ρ' (d i)) := by
      rw [← h_step_39170, ← aux_sym_6026, ← h_step_18446]
      exact of_ring_hom_lem_55 aux_sym_5120 h_step_31245 hg hu ht₂ (h_step_14344 i) ρ'
    have heq := aux_eq_lem_5757 aux_sym_5120 h_step_35492 hg h_step_27363 h_step_36942 hd' aux_sym_5060
    refine ⟨⟨e i, (e i).2.trans_le hcard⟩, ?_⟩
    dsimp only
    simp only [(e i).2, ↓reduceDIte, Fin.eta, Equiv.symm_apply_apply]
    rw [hiff i, ← heq]
    exact h_step_25613

end aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs93
