import Proofs.General.AuxLemmas912
import Proofs.MvPolynomial.MvpolyIdealFinsetEq6
import Proofs.MvPolynomial.MvpolyFinsetEval2
import Proofs.Derivation.DerivationMvpolyIdeal
import Proofs.MvPolynomial.MvpolyIdealRingHom30

noncomputable section

open MvPolynomial

namespace aux_sym_5167.aux_sym_7962.AuxNs1513
open AuxNs140 MvpolyFinsetNs9 DerivationMvpolyNs3 MvpolyIdealNs3

namespace AuxNs1732

theorem finset_sum_eq_lem_89 {M : Type*} [AddCommMonoid M] (i : Fin 3) (f : Fin 3 → M) :
    ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), f j = f (i + 1) + f (i + 2) := by
  have hs : ({i}ᶜ : Finset (Fin 3)) = {i + 1, i + 2} := by fin_cases i <;> decide
  rw [hs, Finset.sum_pair (by fin_cases i <;> decide)]

theorem aux_sym_6645 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (x : Fin 3 → R)
    (p : MvPolynomial (Fin 3) R) : φ (eval x p) = eval (φ ∘ x) (map φ p) := by
  rw [eval_map]
  show φ (eval₂ (RingHom.id R) x p) = _
  rw [eval₂_comp_left, RingHom.comp_id]

theorem aux_eq_zero_lem_32 {E : AuxNs93} {n : ℕ}
    (h : (X none : aux_sym_4585) ^ (n + 1) ∣ X none ^ n * rename some E) : E = 0 := by
  obtain ⟨c, hc⟩ := h
  have h1 : rename some E = X none * c := by
    apply mul_left_cancel₀ (pow_ne_zero n (X_ne_zero (none : Option auxDef_12192)))
    rw [hc]; ring
  have h2 := congrArg (aeval (R := ℤ) (fun o : Option auxDef_12192 => o.elim (0 : AuxNs93) X)) h1
  rw [aeval_rename, map_mul, aeval_X] at h2
  have h3 : ((fun o : Option auxDef_12192 => o.elim (0 : AuxNs93) X) ∘ some) = X := rfl
  rw [h3, aeval_X_left_apply] at h2
  simpa using h2

def aux_sym_5764 (i : Fin 3) (δ : ℕ) (l k : Fin 3) : AuxNs93 :=
  eval (auxDef_11781 i) (pderiv l (pderiv k (finsetSumDef_131 δ)))

theorem mvpoly_eval_ne_lem {i : Fin 3} {δ : ℕ} (hδ : 1 ≤ δ) {u : Fin 3 → ℤ} (hu : u i = 0) :
    (X none : aux_sym_4585) ^ 2 ∣ aux_sym_864 i δ u (eval (auxDef_11781 i) (finsetSumDef_131 δ)) ∧
    (X none : aux_sym_4585) ^ 3 ∣ 2 * aux_sym_864 i δ u (eval (auxDef_11781 i) (finsetSumDef_131 δ)) -
      X none ^ 2 * rename some (∑ j, ∑ k, (u j : AuxNs93) * (u k : AuxNs93) * aux_sym_5764 i δ j k) ∧
    ∀ k, k ≠ i → ((X none : aux_sym_4585) ^ 2 ∣ aux_sym_864 i δ u (eval (auxDef_11781 i) (pderiv k (finsetSumDef_131 δ))) +
      X none * rename some (∑ l, (u l : AuxNs93) * aux_sym_5764 i δ l k) ∧
      (X none : aux_sym_4585) ∣ aux_sym_864 i δ u (eval (auxDef_11781 i) (pderiv k (finsetSumDef_131 δ)))) := by
  set s : aux_sym_4585 := X none with hs
  set P0 : Fin 3 → aux_sym_4585 := fun j => rename some (auxDef_11781 i j) with hP0
  set V : Fin 3 → aux_sym_4585 := fun j => (u j : aux_sym_4585) with hV
  set B := optionDef_47 i δ with h_step_18648
  have hP : aux_sym_9359 i u = P0 + s • V := by
    funext j; simp [aux_sym_9359, P0, V, s, smul_eq_mul, mul_comm]
  have h_step_1174 : V i = 0 := by simp [V, hu]
  have hξ : auxDef_11781 i i = 1 := by simp [auxDef_11781]
  have aux_sym_5060 : ∀ p : MvPolynomial (Fin 3) AuxNs93,
      eval P0 (map (rename (some : auxDef_12192 → Option auxDef_12192)).toRingHom p) =
        rename some (eval (auxDef_11781 i) p) := by
    intro p; exact (aux_sym_6645 (rename (R := ℤ) (some : auxDef_12192 → Option auxDef_12192)).toRingHom (auxDef_11781 i) p).symm
  have hB0 : eval P0 B = 0 := by
    rw [h_step_18648, optionDef_47, aux_sym_5060, eval_eq_zero_of_mvpoly_lem_11 δ _ hξ, map_zero]
  have hB1 : ∀ k, k ≠ i → eval P0 (pderiv k B) = 0 := by
    intro k hk
    rw [h_step_18648, optionDef_47, pderiv_map, aux_sym_5060, mvpoly_eval_eq_zero_lem_4 δ _ hξ hk, map_zero]
  have aux_sym_4104 : ∀ l k, l ≠ i → k ≠ i → eval P0 (pderiv l (pderiv k B)) = rename some (aux_sym_5764 i δ l k) := by
    intro l k hl hk
    rw [h_step_18648, optionDef_47, pderiv_map, pderiv_map, aux_sym_5060, map_sub, map_sub,
      mvpoly_eq_zero_lem_43 δ _ _ hl hk, sub_zero]
    rfl
  have aux_sym_8385 : ∑ k, V k * eval P0 (pderiv k B) = 0 := Finset.sum_eq_zero fun k _ => by
    by_cases hk : k = i
    · rw [hk, h_step_1174, zero_mul]
    · rw [hB1 k hk, mul_zero]
  have e1 : s ^ 2 ∣ eval (aux_sym_9359 i u) B := by
    have h := mvpoly_ideal_mem_lem_15 B P0 V s
    rw [Ideal.mem_span_singleton, hB0, aux_sym_8385, mul_zero, sub_zero, sub_zero] at h
    rwa [hP]
  have e2 : ∀ k, k ≠ i → s ∣ eval (aux_sym_9359 i u) (pderiv k B) := by
    intro k hk
    have h := ideal_eval_mem_of_mvpoly_lem (pderiv k B) P0 V s
    rw [Ideal.mem_span_singleton, hB1 k hk, sub_zero] at h
    rwa [hP]
  have aux_sym_7858 : ∀ k, k ≠ i → s ^ 2 ∣ eval (aux_sym_9359 i u) (pderiv k B) -
      s * rename some (∑ l, (u l : AuxNs93) * aux_sym_5764 i δ l k) := by
    intro k hk
    have h := mvpoly_ideal_mem_lem_15 (pderiv k B) P0 V s
    have hsum : ∑ l, V l * eval P0 (pderiv l (pderiv k B)) =
        rename some (∑ l, (u l : AuxNs93) * aux_sym_5764 i δ l k) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hl : l = i
      · rw [hl, h_step_1174, hu]; simp
      · rw [aux_sym_4104 l k hl hk, map_mul, map_intCast]
    rw [Ideal.mem_span_singleton, hB1 k hk, sub_zero, hsum] at h
    rwa [hP]
  have aux_sym_755 : s ^ 3 ∣ 2 * eval (aux_sym_9359 i u) B -
      s ^ 2 * rename some (∑ j, ∑ k, (u j : AuxNs93) * (u k : AuxNs93) * aux_sym_5764 i δ j k) := by
    have h := mvpoly_ideal_mem_lem_17 B P0 V s
    have hsum : ∑ j, ∑ k, V j * V k * eval P0 (pderiv j (pderiv k B)) =
        rename some (∑ j, ∑ k, (u j : AuxNs93) * (u k : AuxNs93) * aux_sym_5764 i δ j k) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hj : j = i
      · rw [hj, h_step_1174, hu]; simp
      by_cases hk : k = i
      · rw [hk, h_step_1174, hu]; simp
      rw [aux_sym_4104 j k hj hk, map_mul, map_mul, map_intCast, map_intCast]
    rw [Ideal.mem_span_singleton, hB0, aux_sym_8385, hsum] at h
    rw [hP]; simpa using h
  have hQ : ∑ j, V j * rename some (∑ l, (u l : AuxNs93) * aux_sym_5764 i δ l j) =
      rename some (∑ j, ∑ k, (u j : AuxNs93) * (u k : AuxNs93) * aux_sym_5764 i δ j k) := by
    simp only [V, Fin.sum_univ_three, map_add, map_mul, map_intCast]; ring
  have h_step_27897 := mvpoly_eval_eq_lem_28 (i := i) hδ hu
  refine ⟨?_, ?_, fun k hk => ⟨?_, ?_⟩⟩
  · rw [h_step_27897, pow_two]
    refine dvd_add (dvd_neg.mpr (pow_two s ▸ e1)) (mul_dvd_mul_left s (Finset.dvd_sum fun j _ => ?_))
    by_cases hj : j = i
    · rw [hj, hu]; simp
    · exact dvd_mul_of_dvd_right (e2 j hj) _
  · have hsplit : 2 * aux_sym_864 i δ u (eval (auxDef_11781 i) (finsetSumDef_131 δ)) -
        s ^ 2 * rename some (∑ j, ∑ k, (u j : AuxNs93) * (u k : AuxNs93) * aux_sym_5764 i δ j k) =
        -(2 * eval (aux_sym_9359 i u) B - s ^ 2 * rename some (∑ j, ∑ k, (u j : AuxNs93) * (u k : AuxNs93) * aux_sym_5764 i δ j k)) +
        2 * s * ∑ j, V j * (eval (aux_sym_9359 i u) (pderiv j B) -
          s * rename some (∑ l, (u l : AuxNs93) * aux_sym_5764 i δ l j)) := by
      rw [h_step_27897, ← hQ]; simp only [Fin.sum_univ_three, V]; ring
    rw [hsplit]
    refine dvd_add (dvd_neg.mpr aux_sym_755) ?_
    rw [show s ^ 3 = s * s ^ 2 by ring, mul_comm 2 s, mul_assoc]
    refine mul_dvd_mul_left s (dvd_mul_of_dvd_right (Finset.dvd_sum fun j _ => ?_) _)
    by_cases hj : j = i
    · rw [hj, h_step_1174]; simp
    · exact dvd_mul_of_dvd_right (aux_sym_7858 j hj) _
  · rw [mvpoly_eval_lem_7 hδ u hk]
    have := aux_sym_7858 k hk
    rw [show -eval (aux_sym_9359 i u) (pderiv k (optionDef_47 i δ)) + s * rename some (∑ l, (u l : AuxNs93) * aux_sym_5764 i δ l k) =
      -(eval (aux_sym_9359 i u) (pderiv k B) - s * rename some (∑ l, (u l : AuxNs93) * aux_sym_5764 i δ l k)) by ring]
    exact dvd_neg.mpr this
  · rw [mvpoly_eval_lem_7 hδ u hk]
    exact dvd_neg.mpr (e2 k hk)


theorem aux_lem_8566 {W : Type*} [CommRing W] {s z0 a aux_sym_7014 aux_sym_8407 aux_sym_619 aux_sym_6691 H1 H2 c1 c2 : W}
    (h0 : z0 * a + (aux_sym_7014 * aux_sym_8407 + aux_sym_619 * aux_sym_6691) = 0) (m0 : s ^ 2 ∣ z0) (m1 : s ^ 2 ∣ aux_sym_7014 + s * H1)
    (aux_sym_1112 : s ^ 2 ∣ aux_sym_619 + s * H2) (r1 : s ∣ aux_sym_8407 - c1) (r2 : s ∣ aux_sym_6691 - c2) :
    s ^ 2 ∣ s * (H1 * c1 + H2 * c2) := by
  have key : s * (H1 * c1 + H2 * c2) = z0 * a + ((aux_sym_7014 + s * H1) * aux_sym_8407 - s * (H1 * (aux_sym_8407 - c1))) +
      ((aux_sym_619 + s * H2) * aux_sym_6691 - s * (H2 * (aux_sym_6691 - c2))) := by linear_combination -h0
  have hs : s ^ 2 = s * s := pow_two s
  rw [key]
  refine dvd_add (dvd_add (dvd_mul_of_dvd_left m0 _) (dvd_sub (dvd_mul_of_dvd_left m1 _) ?_))
    (dvd_sub (dvd_mul_of_dvd_left aux_sym_1112 _) ?_)
  · rw [hs]; exact mul_dvd_mul_left s (dvd_mul_of_dvd_right r1 _)
  · rw [hs]; exact mul_dvd_mul_left s (dvd_mul_of_dvd_right r2 _)

theorem aux_lem_25543 {W : Type*} [CommRing W]
    {s z0 a aux_sym_7014 aux_sym_619 aux_sym_3650 aux_sym_10300 aux_sym_2068 aux_sym_6960 Q H1 H2 c h_step_22787 h_step_429 h_step_15212 h_step_28324 : W}
    (h0 : z0 * a + (aux_sym_7014 * aux_sym_7014 * aux_sym_3650 + aux_sym_7014 * aux_sym_619 * aux_sym_10300 + (aux_sym_619 * aux_sym_7014 * aux_sym_2068 + aux_sym_619 * aux_sym_619 * aux_sym_6960)) = 0)
    (m0 : s ^ 3 ∣ 2 * z0 - s ^ 2 * Q) (m1 : s ^ 2 ∣ aux_sym_7014 + s * H1) (aux_sym_1112 : s ^ 2 ∣ aux_sym_619 + s * H2)
    (n1 : s ∣ aux_sym_7014) (aux_sym_6544 : s ∣ aux_sym_619) (aux_sym_5026 : s ∣ a - c) (h_step_44675 : s ∣ aux_sym_3650 - h_step_22787) (aux_sym_10700 : s ∣ aux_sym_10300 - h_step_429)
    (h_step_41007 : s ∣ aux_sym_2068 - h_step_15212) (h_step_43426 : s ∣ aux_sym_6960 - h_step_28324) :
    s ^ 3 ∣ s ^ 2 * (Q * c + 2 * (H1 * H1 * h_step_22787 + H1 * H2 * h_step_429 + H2 * H1 * h_step_15212 + H2 * H2 * h_step_28324)) := by
  have h_step_21098 : ∀ {x y : W}, s ^ 2 ∣ x → s ∣ y → s ^ 3 ∣ x * y := fun hx hy => by
    rw [pow_succ]; exact mul_dvd_mul hx hy
  have aux_sym_8050 : ∀ {x y : W}, s ∣ x → s ^ 2 ∣ y → s ^ 3 ∣ x * y := fun hx hy => by
    rw [pow_succ']; exact mul_dvd_mul hx hy
  have term : ∀ {aux_sym_5621 aux_sym_10749 h_step_46476 aux_sym_10430 b β : W}, s ^ 2 ∣ aux_sym_5621 + s * h_step_46476 → s ^ 2 ∣ aux_sym_10749 + s * aux_sym_10430 → s ∣ aux_sym_10749 → s ∣ b - β →
      s ^ 3 ∣ -((aux_sym_5621 + s * h_step_46476) * (aux_sym_10749 * b)) + s * (h_step_46476 * ((aux_sym_10749 + s * aux_sym_10430) * b)) -
        s ^ 2 * (h_step_46476 * aux_sym_10430 * (b - β)) := by
    intro aux_sym_5621 aux_sym_10749 h_step_46476 aux_sym_10430 b β hj hk aux_sym_2375 aux_sym_8370
    refine dvd_sub (dvd_add (dvd_neg.mpr (h_step_21098 hj (dvd_mul_of_dvd_left aux_sym_2375 _)))
      (aux_sym_8050 (dvd_refl s) (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hk _) _))) ?_
    exact h_step_21098 (dvd_refl _) (dvd_mul_of_dvd_right aux_sym_8370 _)
  have key : s ^ 2 * (Q * c + 2 * (H1 * H1 * h_step_22787 + H1 * H2 * h_step_429 + H2 * H1 * h_step_15212 + H2 * H2 * h_step_28324)) =
      (-((2 * z0 - s ^ 2 * Q) * a) - s ^ 2 * (Q * (a - c))) +
      2 * ((-((aux_sym_7014 + s * H1) * (aux_sym_7014 * aux_sym_3650)) + s * (H1 * ((aux_sym_7014 + s * H1) * aux_sym_3650)) - s ^ 2 * (H1 * H1 * (aux_sym_3650 - h_step_22787))) +
        (-((aux_sym_7014 + s * H1) * (aux_sym_619 * aux_sym_10300)) + s * (H1 * ((aux_sym_619 + s * H2) * aux_sym_10300)) - s ^ 2 * (H1 * H2 * (aux_sym_10300 - h_step_429))) +
        (-((aux_sym_619 + s * H2) * (aux_sym_7014 * aux_sym_2068)) + s * (H2 * ((aux_sym_7014 + s * H1) * aux_sym_2068)) - s ^ 2 * (H2 * H1 * (aux_sym_2068 - h_step_15212))) +
        (-((aux_sym_619 + s * H2) * (aux_sym_619 * aux_sym_6960)) + s * (H2 * ((aux_sym_619 + s * H2) * aux_sym_6960)) - s ^ 2 * (H2 * H2 * (aux_sym_6960 - h_step_28324)))) := by
    linear_combination 2 * h0
  rw [key]
  refine dvd_add (dvd_sub (dvd_neg.mpr (dvd_mul_of_dvd_left m0 _)) (h_step_21098 (dvd_refl _) (dvd_mul_of_dvd_right aux_sym_5026 _)))
    (dvd_mul_of_dvd_right (dvd_add (dvd_add (dvd_add (term m1 m1 n1 h_step_44675) (term m1 aux_sym_1112 aux_sym_6544 aux_sym_10700))
      (term aux_sym_1112 m1 n1 h_step_41007)) (term aux_sym_1112 aux_sym_1112 aux_sym_6544 h_step_43426)) _)

theorem sum_eq_lem_522 (i : Fin 3) (x y : ℤ) (u : Fin 3 → ℤ)
    (hu : u = Pi.single (i + 1) x + Pi.single (i + 2) y) (f : Fin 3 → AuxNs93) :
    ∑ l, (u l : AuxNs93) * f l = x * f (i + 1) + y * f (i + 2) := by
  subst hu
  simp [Pi.single_apply, add_mul, Finset.sum_add_distrib]

theorem sum_lem_87 (i : Fin 3) (x y : ℤ) (u : Fin 3 → ℤ)
    (hu : u = Pi.single (i + 1) x + Pi.single (i + 2) y) (f : Fin 3 → Fin 3 → AuxNs93) :
    ∑ j, ∑ k, (u j : AuxNs93) * (u k : AuxNs93) * f j k =
      x * (x * f (i + 1) (i + 1) + y * f (i + 1) (i + 2)) +
        y * (x * f (i + 2) (i + 1) + y * f (i + 2) (i + 2)) := by
  simp only [mul_assoc, ← Finset.mul_sum, sum_eq_lem_522 i x y u hu]

theorem mvpoly_finset_eq_lem_8 {δ : ℕ} {Δ : MvPolynomial (Fin 3 →₀ ℕ) ℤ} (hδ : 3 ≤ δ)
    (hΔ : mvpolyCoeffSumDef_32 δ Δ) (i : Fin 3) :
    ∃ (a : AuxNs93) (b : Fin 3 → Fin 3 → AuxNs93),
      aux_sym_42 Δ (finsetSumDef_131 δ) = eval (auxDef_11781 i) (finsetSumDef_131 δ) * a +
        ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), ∑ k ∈ ({i}ᶜ : Finset (Fin 3)),
          eval (auxDef_11781 i) (pderiv j (finsetSumDef_131 δ)) * eval (auxDef_11781 i) (pderiv k (finsetSumDef_131 δ)) * b j k ∧
      ∀ l ∈ ({i}ᶜ : Finset (Fin 3)), ∀ m ∈ ({i}ᶜ : Finset (Fin 3)),
        (if l = m then a else 0) + ∑ j ∈ ({i}ᶜ : Finset (Fin 3)),
          (b l j + b j l) * eval (auxDef_11781 i) (pderiv m (pderiv j (finsetSumDef_131 δ))) ∈ mvpolyIdealDef_35 i δ := by
  have hδ1 : 1 ≤ δ := by omega
  have hδ2 : 2 ≤ δ := by omega
  have hj1 : i + 1 ≠ i := by fin_cases i <;> decide
  have hj2 : i + 2 ≠ i := by fin_cases i <;> decide
  have h12 : i + 1 ≠ i + 2 := by fin_cases i <;> decide
  have hui : ∀ x y : ℤ, (Pi.single (i + 1) x + Pi.single (i + 2) y : Fin 3 → ℤ) i = 0 := by
    intro x y; simp [hj1.symm, hj2.symm]
  have hD : aux_sym_42 Δ (finsetSumDef_131 δ) ∈ mvpolyIdealDef_35 i δ := by
    have h := aux_mem_lem_1294 i δ (aux_sym_42 Δ (finsetSumDef_131 δ))
    rwa [eq_zero_of_mvpoly_lem_6 hδ1 hΔ, sub_zero] at h
  obtain ⟨a, b, hab⟩ := mvpoly_finset_eq_lem_3 hD
  rw [finset_sum_eq_lem_89] at hab
  have first : ∀ x y : ℤ,
      ((x : AuxNs93) * aux_sym_5764 i δ (i + 1) (i + 1) + y * aux_sym_5764 i δ (i + 2) (i + 1)) * aux_decl_191 i δ (b (i + 1)) +
      ((x : AuxNs93) * aux_sym_5764 i δ (i + 1) (i + 2) + y * aux_sym_5764 i δ (i + 2) (i + 2)) * aux_decl_191 i δ (b (i + 2)) = 0 := by
    intro x y
    set u : Fin 3 → ℤ := Pi.single (i + 1) x + Pi.single (i + 2) y with h_step_24134
    have hu : u i = 0 := hui x y
    obtain ⟨m0, -, aux_sym_1112⟩ := mvpoly_eval_ne_lem hδ1 hu
    have h0 := eq_zero_of_mvpoly_lem_25 hδ1 hΔ hu
    rw [hab] at h0
    simp only [map_add, map_mul] at h0
    have r1 := ideal_mem_lem_48 i δ u (b (i + 1))
    have r2 := ideal_mem_lem_48 i δ u (b (i + 2))
    rw [Ideal.mem_span_singleton] at r1 r2
    have hd := aux_lem_8566 h0 m0 (aux_sym_1112 _ hj1).1 (aux_sym_1112 _ hj2).1 r1 r2
    have h := aux_eq_zero_lem_32 (n := 1) (E := (∑ l, (u l : AuxNs93) * aux_sym_5764 i δ l (i + 1)) * aux_decl_191 i δ (b (i + 1)) +
      (∑ l, (u l : AuxNs93) * aux_sym_5764 i δ l (i + 2)) * aux_decl_191 i δ (b (i + 2))) (by
        rw [pow_one, map_add, map_mul, map_mul]; exact hd)
    rwa [sum_eq_lem_522 i x y u h_step_24134, sum_eq_lem_522 i x y u h_step_24134] at h
  have hsym : aux_sym_5764 i δ (i + 2) (i + 1) = aux_sym_5764 i δ (i + 1) (i + 2) := by
    simp only [aux_sym_5764]; rw [mvpoly_eq_lem_151]
  have aux_sym_6395 := mvpoly_eval_ne_zero_lem_9 i hδ2
  change aux_sym_5764 i δ (i + 1) (i + 1) * aux_sym_5764 i δ (i + 2) (i + 2) -
    aux_sym_5764 i δ (i + 1) (i + 2) * aux_sym_5764 i δ (i + 2) (i + 1) ≠ 0 at aux_sym_6395
  have aux_sym_10327 := first 1 0
  have h_step_39727 := first 0 1
  push_cast at aux_sym_10327 h_step_39727
  have hb1 : aux_decl_191 i δ (b (i + 1)) = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_left aux_sym_6395
    linear_combination aux_sym_5764 i δ (i + 2) (i + 2) * aux_sym_10327 - aux_sym_5764 i δ (i + 1) (i + 2) * h_step_39727
  have hb2 : aux_decl_191 i δ (b (i + 2)) = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_left aux_sym_6395
    linear_combination aux_sym_5764 i δ (i + 1) (i + 1) * h_step_39727 - aux_sym_5764 i δ (i + 2) (i + 1) * aux_sym_10327
  have hm1 : b (i + 1) ∈ mvpolyIdealDef_35 i δ := by
    have h := aux_mem_lem_1294 i δ (b (i + 1)); rwa [hb1, sub_zero] at h
  have aux_sym_3668 : b (i + 2) ∈ mvpolyIdealDef_35 i δ := by
    have h := aux_mem_lem_1294 i δ (b (i + 2)); rwa [hb2, sub_zero] at h
  obtain ⟨h_step_17806, h_step_39726, h_step_10953⟩ := mvpoly_finset_eq_lem_3 hm1
  obtain ⟨h_step_17987, h_step_6302, h_step_6493⟩ := mvpoly_finset_eq_lem_3 aux_sym_3668
  rw [finset_sum_eq_lem_89] at h_step_10953 h_step_6493
  obtain ⟨a', b', h_step_31253⟩ : ∃ (a' : AuxNs93) (b' : Fin 3 → Fin 3 → AuxNs93),
      aux_sym_42 Δ (finsetSumDef_131 δ) = eval (auxDef_11781 i) (finsetSumDef_131 δ) * a' +
        ∑ j ∈ ({i}ᶜ : Finset (Fin 3)), ∑ k ∈ ({i}ᶜ : Finset (Fin 3)),
          eval (auxDef_11781 i) (pderiv j (finsetSumDef_131 δ)) * eval (auxDef_11781 i) (pderiv k (finsetSumDef_131 δ)) * b' j k := by
    refine ⟨a + eval (auxDef_11781 i) (pderiv (i + 1) (finsetSumDef_131 δ)) * h_step_17806 +
      eval (auxDef_11781 i) (pderiv (i + 2) (finsetSumDef_131 δ)) * h_step_17987,
      fun j k => if j = i + 1 then h_step_39726 k else h_step_6302 k, ?_⟩
    simp only [finset_sum_eq_lem_89, h12.symm, ↓reduceIte]
    rw [hab, h_step_10953, h_step_6493]; ring
  refine ⟨a', b', h_step_31253, ?_⟩
  have second : ∀ x y : ℤ,
      ((x : AuxNs93) * (x * aux_sym_5764 i δ (i + 1) (i + 1) + y * aux_sym_5764 i δ (i + 1) (i + 2)) +
        y * (x * aux_sym_5764 i δ (i + 2) (i + 1) + y * aux_sym_5764 i δ (i + 2) (i + 2))) * aux_decl_191 i δ a' +
      2 * (((x : AuxNs93) * aux_sym_5764 i δ (i + 1) (i + 1) + y * aux_sym_5764 i δ (i + 2) (i + 1)) *
          ((x : AuxNs93) * aux_sym_5764 i δ (i + 1) (i + 1) + y * aux_sym_5764 i δ (i + 2) (i + 1)) * aux_decl_191 i δ (b' (i + 1) (i + 1)) +
        ((x : AuxNs93) * aux_sym_5764 i δ (i + 1) (i + 1) + y * aux_sym_5764 i δ (i + 2) (i + 1)) *
          ((x : AuxNs93) * aux_sym_5764 i δ (i + 1) (i + 2) + y * aux_sym_5764 i δ (i + 2) (i + 2)) * aux_decl_191 i δ (b' (i + 1) (i + 2)) +
        ((x : AuxNs93) * aux_sym_5764 i δ (i + 1) (i + 2) + y * aux_sym_5764 i δ (i + 2) (i + 2)) *
          ((x : AuxNs93) * aux_sym_5764 i δ (i + 1) (i + 1) + y * aux_sym_5764 i δ (i + 2) (i + 1)) * aux_decl_191 i δ (b' (i + 2) (i + 1)) +
        ((x : AuxNs93) * aux_sym_5764 i δ (i + 1) (i + 2) + y * aux_sym_5764 i δ (i + 2) (i + 2)) *
          ((x : AuxNs93) * aux_sym_5764 i δ (i + 1) (i + 2) + y * aux_sym_5764 i δ (i + 2) (i + 2)) * aux_decl_191 i δ (b' (i + 2) (i + 2))) = 0 := by
    intro x y
    set u : Fin 3 → ℤ := Pi.single (i + 1) x + Pi.single (i + 2) y with h_step_24134
    have hu : u i = 0 := hui x y
    obtain ⟨-, m1, aux_sym_1112⟩ := mvpoly_eval_ne_lem hδ1 hu
    have h0 := eq_zero_of_mvpoly_lem_25 hδ1 hΔ hu
    rw [h_step_31253] at h0
    simp only [finset_sum_eq_lem_89, map_add, map_mul] at h0
    have aux_sym_5026 := ideal_mem_lem_48 i δ u a'
    have h_step_44675 := ideal_mem_lem_48 i δ u (b' (i + 1) (i + 1))
    have aux_sym_10700 := ideal_mem_lem_48 i δ u (b' (i + 1) (i + 2))
    have h_step_41007 := ideal_mem_lem_48 i δ u (b' (i + 2) (i + 1))
    have h_step_43426 := ideal_mem_lem_48 i δ u (b' (i + 2) (i + 2))
    rw [Ideal.mem_span_singleton] at aux_sym_5026 h_step_44675 aux_sym_10700 h_step_41007 h_step_43426
    have hd := aux_lem_25543 h0 m1 (aux_sym_1112 _ hj1).1 (aux_sym_1112 _ hj2).1 (aux_sym_1112 _ hj1).2 (aux_sym_1112 _ hj2).2 aux_sym_5026 h_step_44675 aux_sym_10700 h_step_41007 h_step_43426
    have h := aux_eq_zero_lem_32 (n := 2)
      (E := (∑ j, ∑ k, (u j : AuxNs93) * (u k : AuxNs93) * aux_sym_5764 i δ j k) * aux_decl_191 i δ a' +
        2 * ((∑ l, (u l : AuxNs93) * aux_sym_5764 i δ l (i + 1)) * (∑ l, (u l : AuxNs93) * aux_sym_5764 i δ l (i + 1)) *
              aux_decl_191 i δ (b' (i + 1) (i + 1)) +
            (∑ l, (u l : AuxNs93) * aux_sym_5764 i δ l (i + 1)) * (∑ l, (u l : AuxNs93) * aux_sym_5764 i δ l (i + 2)) *
              aux_decl_191 i δ (b' (i + 1) (i + 2)) +
            (∑ l, (u l : AuxNs93) * aux_sym_5764 i δ l (i + 2)) * (∑ l, (u l : AuxNs93) * aux_sym_5764 i δ l (i + 1)) *
              aux_decl_191 i δ (b' (i + 2) (i + 1)) +
            (∑ l, (u l : AuxNs93) * aux_sym_5764 i δ l (i + 2)) * (∑ l, (u l : AuxNs93) * aux_sym_5764 i δ l (i + 2)) *
              aux_decl_191 i δ (b' (i + 2) (i + 2)))) (by
        simp only [map_add, map_mul, map_ofNat]; exact hd)
    rwa [sum_lem_87 i x y u h_step_24134, sum_eq_lem_522 i x y u h_step_24134,
      sum_eq_lem_522 i x y u h_step_24134] at h
  have h_step_45492 := second 1 0
  have h_step_45037 := second 0 1
  have h_step_54080 := second 1 1
  push_cast at h_step_45492 h_step_45037 h_step_54080
  rw [hsym] at h_step_45492 h_step_45037 h_step_54080 aux_sym_6395
  have hM : aux_sym_5764 i δ (i + 1) (i + 1) * ((aux_decl_191 i δ (b' (i + 1) (i + 1)) + aux_decl_191 i δ (b' (i + 1) (i + 1))) *
        aux_sym_5764 i δ (i + 1) (i + 2) + (aux_decl_191 i δ (b' (i + 1) (i + 2)) + aux_decl_191 i δ (b' (i + 2) (i + 1))) *
        aux_sym_5764 i δ (i + 2) (i + 2)) +
      aux_sym_5764 i δ (i + 1) (i + 2) * (aux_decl_191 i δ a' + (aux_decl_191 i δ (b' (i + 2) (i + 1)) + aux_decl_191 i δ (b' (i + 1) (i + 2))) *
        aux_sym_5764 i δ (i + 1) (i + 2) + (aux_decl_191 i δ (b' (i + 2) (i + 2)) + aux_decl_191 i δ (b' (i + 2) (i + 2))) *
        aux_sym_5764 i δ (i + 2) (i + 2)) = 0 := by
    have h2 : (2 : AuxNs93) * (aux_sym_5764 i δ (i + 1) (i + 1) * ((aux_decl_191 i δ (b' (i + 1) (i + 1)) + aux_decl_191 i δ (b' (i + 1) (i + 1))) *
        aux_sym_5764 i δ (i + 1) (i + 2) + (aux_decl_191 i δ (b' (i + 1) (i + 2)) + aux_decl_191 i δ (b' (i + 2) (i + 1))) *
        aux_sym_5764 i δ (i + 2) (i + 2)) +
      aux_sym_5764 i δ (i + 1) (i + 2) * (aux_decl_191 i δ a' + (aux_decl_191 i δ (b' (i + 2) (i + 1)) + aux_decl_191 i δ (b' (i + 1) (i + 2))) *
        aux_sym_5764 i δ (i + 1) (i + 2) + (aux_decl_191 i δ (b' (i + 2) (i + 2)) + aux_decl_191 i δ (b' (i + 2) (i + 2))) *
        aux_sym_5764 i δ (i + 2) (i + 2))) = 0 := by
      linear_combination h_step_54080 - h_step_45492 - h_step_45037
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hcompl : ∀ l : Fin 3, l ≠ i → l = i + 1 ∨ l = i + 2 := by fin_cases i <;> decide
  have hh : ∀ m j, eval (auxDef_11781 i) (pderiv m (pderiv j (finsetSumDef_131 δ))) = aux_sym_5764 i δ m j := fun _ _ => rfl
  intro l hl m hm
  rw [Finset.mem_compl, Finset.mem_singleton] at hl hm
  have hX := aux_mem_lem_1294 i δ ((if l = m then a' else 0) + ∑ j ∈ ({i}ᶜ : Finset (Fin 3)),
    (b' l j + b' j l) * eval (auxDef_11781 i) (pderiv m (pderiv j (finsetSumDef_131 δ))))
  suffices hz : aux_decl_191 i δ ((if l = m then a' else 0) + ∑ j ∈ ({i}ᶜ : Finset (Fin 3)),
      (b' l j + b' j l) * eval (auxDef_11781 i) (pderiv m (pderiv j (finsetSumDef_131 δ)))) = 0 by
    rwa [hz, sub_zero] at hX
  rw [map_add, map_sum, apply_ite (aux_decl_191 i δ), map_zero, finset_sum_eq_lem_89]
  simp only [map_mul, map_add]
  rw [mvpoly_eval_lem_15 hδ1 hm hj1, mvpoly_eval_lem_15 hδ1 hm hj2, hh, hh]
  rcases hcompl l hl with rfl | rfl <;> rcases hcompl m hm with rfl | rfl
  · rw [ite_eq_left rfl]
    refine (mul_eq_zero.mp ?_).resolve_left aux_sym_6395
    linear_combination aux_sym_5764 i δ (i + 2) (i + 2) * h_step_45492 - aux_sym_5764 i δ (i + 1) (i + 2) * hM
  · rw [ite_eq_right h12, hsym]
    refine (mul_eq_zero.mp ?_).resolve_left aux_sym_6395
    linear_combination aux_sym_5764 i δ (i + 2) (i + 2) * hM - aux_sym_5764 i δ (i + 1) (i + 2) * h_step_45037
  · rw [ite_eq_right h12.symm]
    refine (mul_eq_zero.mp ?_).resolve_left aux_sym_6395
    linear_combination aux_sym_5764 i δ (i + 1) (i + 1) * hM - aux_sym_5764 i δ (i + 1) (i + 2) * h_step_45492
  · rw [ite_eq_left rfl, hsym]
    refine (mul_eq_zero.mp ?_).resolve_left aux_sym_6395
    linear_combination aux_sym_5764 i δ (i + 1) (i + 1) * h_step_45037 - aux_sym_5764 i δ (i + 1) (i + 2) * hM

end AuxNs1732

end aux_sym_5167.aux_sym_7962.AuxNs1513
