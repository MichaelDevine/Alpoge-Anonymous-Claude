module
public import Proofs.MvPolynomial.MvpolyPolyMatrix65
public import Proofs.Measure.MeasureDerivationMvpolyEq2
public import Proofs.Measure.MeasureMvpolyIdealEq

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs5683

open MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs2876 aux_sym_5167.AuxNs256 aux_sym_5167.AuxStruct51 aux_sym_5167.aux_sym_6953 Fintype
open scoped Nat

variable {g M : ℕ}

section Bounds

variable {σ : Type}

private theorem of_mvpoly_lem_355 {a b : ℕ} {P : MvPolynomial σ ℤ} (hab : a ≤ b) (h : aux_sym_388 a P) : aux_sym_388 b P :=
  (aux_lem_31905 σ σ a b P P).1 hab h

private theorem of_mvpoly_lem_401 {a : ℕ} (m : ℕ) {P : MvPolynomial σ ℤ} (hP : aux_sym_388 a P) :
    aux_sym_388 (m + a) (C (m : ℤ) * P) :=
  (aux_lem_31905 σ σ m a (C (m : ℤ)) P).2.2.2.2.2.2.1
    ((aux_lem_31905 σ σ m m 0 0).2.2.2.1 m (by simpa using (Nat.lt_two_pow_self).le)) hP

private theorem card_sum_of_mvpoly_lem_4 {ι : Type} [Fintype ι] {a : ℕ} (p : ι → Prop) [DecidablePred p]
    (f : ι → MvPolynomial σ ℤ) (h : ∀ i, aux_sym_388 a (f i)) :
    aux_sym_388 (a + Fintype.card ι) (∑ i, if p i then f i else 0) := by
  refine ((aux_lem_31905 σ ι a a 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 Finset.univ _ fun i _ => ?_).1
  split_ifs
  · exact h i
  · exact (aux_lem_31905 σ σ a a 0 0).2.1

end Bounds

private theorem sum_eq_of_ring_hom_lem_7 {X L A B R : Type} [Fintype X] [Fintype L] [DecidableEq L] [CommRing A]
    [CommRing B] [CommRing R] (h_step_44703 : A →+* B) (h_step_48971 : B →+* R) (pr : X → L) (f : X → A) (w : L → R) :
    ∑ p, h_step_48971 (h_step_44703 (∑ x, if pr x = p then f x else 0)) * w p = ∑ x, h_step_48971 (h_step_44703 (f x)) * w (pr x) := by
  simp only [map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [apply_ite h_step_44703, apply_ite h_step_48971, map_zero, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]
  simp

theorem sum_of_derivation_lem_3 {B K ι : Type} [CommRing B] [Field K] [Algebra B K] (D : Derivation B K K)
    (y : ι → K) {c : ι} (hc : y c ≠ 0) : ∀ (n : ℕ) (β : Fin n → ι),
    y c ^ (n + 2) * D (aux_sym_4545 y β / y c ^ n) =
      ∑ i, aux_sym_4545 y (Function.update β i c) * (y c * D (y (β i)) - y (β i) * D (y c))
  | 0, β => by simp [aux_sym_4545]
  | n + 1, β => by
    have ih := sum_of_derivation_lem_3 D y hc n (Fin.tail β)
    have hm : aux_sym_4545 y β = y (β 0) * aux_sym_4545 y (Fin.tail β) := by
      rw [aux_sym_4545, Fin.prod_univ_succ]
      rfl
    have e : aux_sym_4545 y β / y c ^ (n + 1) = y (β 0) / y c * (aux_sym_4545 y (Fin.tail β) / y c ^ n) := by
      rw [hm]
      field_simp
      ring
    have key : y c ^ (n + 1 + 2) * (y (β 0) / y c * D (aux_sym_4545 y (Fin.tail β) / y c ^ n) +
        aux_sym_4545 y (Fin.tail β) / y c ^ n * D (y (β 0) / y c)) =
        y (β 0) * (y c ^ (n + 2) * D (aux_sym_4545 y (Fin.tail β) / y c ^ n)) +
        aux_sym_4545 y (Fin.tail β) * y c * (y c ^ 2 * D (y (β 0) / y c)) := by
      field_simp
      ring
    have h0 : aux_sym_4545 y (Function.update β 0 c) = y c * aux_sym_4545 y (Fin.tail β) := by
      rw [aux_sym_4545, Fin.prod_univ_succ, Function.update_self, ← Fin.tail_update_zero β c]
      rfl
    have hs : ∀ i : Fin n, aux_sym_4545 y (Function.update β i.succ c) =
        y (β 0) * aux_sym_4545 y (Function.update (Fin.tail β) i c) := by
      intro i
      rw [aux_sym_4545, Fin.prod_univ_succ, Function.update_of_ne (Fin.succ_ne_zero i).symm, ← Fin.tail_update_succ]
      rfl
    have hsum : ∑ i, y (β 0) * (aux_sym_4545 y (Function.update (Fin.tail β) i c) *
        (y c * D (y (Fin.tail β i)) - y (Fin.tail β i) * D (y c))) =
        ∑ i : Fin n, aux_sym_4545 y (Function.update β i.succ c) * (y c * D (y (β i.succ)) - y (β i.succ) * D (y c)) :=
      Finset.sum_congr rfl fun i _ => by
        rw [hs]
        simp only [Fin.tail]
        ring
    rw [e, Derivation.leibniz, smul_eq_mul, smul_eq_mul, key, ih, eq_of_derivation_lem_455 D (y (β 0)) hc, Fin.sum_univ_succ,
      h0, Finset.mul_sum, hsum]
    ring

theorem mvpoly_alg_hom_le_of_measure_lem {G : ℕ → ℕ} (hG : aux_sym_8606 G) (hA : auxDef_3832 G) {s : ℕ} {T : AuxNs4691 g M}
    (hL : auxDef_2144 g M) (hs : AuxNs2363 T s) {N : ℕ} (aux_sym_6804 : 0 < N) (hN : (G^[10] s)! ∣ N) (k : Fin T.r)
    (P : AuxNs1344 (T.auxDef_8912 N k) (aux_sym_10374 g M) g (algHomDef_256 (g := g) M))
    (h_step_28935 : ∀ j f, P.deriv j f = derivationComplexDef_9 j f) (hPc : P.fld_1612 = auxDef_640 M)
    (h_step_22719 : P.volume = auxDef_5615 g T.c) (c₀ : aux_sym_10374 g M) (n : ℕ) (hn : n ≤ G^[21] s)
    (E : Fin g → aux_sym_10374 g M) (j : Fin g) (β : Fin n → aux_sym_10374 g M) :
    ∃ (C : (Fin (n + 2) → aux_sym_10374 g M) → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) (e m : ℕ),
      (∀ γ, aux_sym_388 (G^[30] s) (C γ)) ∧ e ≤ G^[30] s ∧ 0 < m ∧ m ∣ (G^[10] s)! ∧
      algebraMap T.cone.auxDef_10237 (auxDef_9557 g) (T.aux_decl_360 m k) ^ e *
        (algHomDef_256 M c₀ ^ (n + 2) * P.field E j (aux_sym_4545 (algHomDef_256 (g := g) M) β / algHomDef_256 M c₀ ^ n)) =
        ∑ γ, algebraMap T.cone.auxDef_10237 (auxDef_9557 g) (T.cone.aux_sym_4193 (C γ)) * aux_sym_4545 (algHomDef_256 (g := g) M) γ := by
  classical
  choose Q hQb hQ using fun a => mvpoly_alg_hom_exists_of_measure_lem hG hA hL hs k P h_step_28935 hPc h_step_22719 E j a c₀
  set m : ℕ := 2 ^ g * ((G^[2] s)!) ^ 2 with hm
  set word : Fin n × (aux_sym_10374 g M × aux_sym_10374 g M) → Fin (n + 2) → aux_sym_10374 g M :=
    fun x => Fin.append (Function.update β x.1 c₀) ![x.2.1, x.2.2] with h_step_33896
  have hgs : g ≤ s := by have := hs.level; omega
  have aux_sym_9959 : (G^[2] s)! ≤ G^[3] s := aux_sym_8606.aux_le_lem_55 hG le_rfl
  have h_step_21979 : m ≤ G^[5] s := by
    have h2g : 2 ^ g ≤ G^[4] s := (pow_le_pow_right₀ (by norm_num) hgs).trans
      ((aux_sym_8606.aux_sym_1341 hG (i := 0) le_rfl).trans (aux_sym_8606.aux_sym_3857 hG (by norm_num) le_rfl))
    have aux_sym_6735 : ((G^[2] s)!) ^ 2 ≤ G^[4] s := by rw [sq]; exact aux_sym_8606.aux_sym_351 hG aux_sym_9959 aux_sym_9959
    exact aux_sym_8606.aux_sym_351 hG h2g aux_sym_6735
  have h_step_8699 : 0 < m := by positivity
  refine ⟨fun γ => ∑ x, if word x = γ then C (m : ℤ) * Q (β x.1) x.2 else 0, 2, m, fun γ => ?_, ?_, h_step_8699,
    Nat.dvd_factorial h_step_8699 (h_step_21979.trans (aux_sym_8606.aux_sym_3857 hG (by norm_num) le_rfl)), ?_⟩
  · have hcard : Fintype.card (Fin n × (aux_sym_10374 g M × aux_sym_10374 g M)) ≤ G^[22] s := by
      rw [Fintype.card_prod (Fin n), Fintype.card_prod (aux_sym_10374 g M) (aux_sym_10374 g M), Fintype.card_fin]
      have hcc := hs.card_le_lem_301
      have h1 : card (aux_sym_10374 g M) * card (aux_sym_10374 g M) ≤ G^[21] s :=
        (Nat.mul_le_mul hcc hcc).trans ((aux_sym_8606.aux_sym_351 hG (i := 0) le_rfl le_rfl).trans
          (aux_sym_8606.aux_sym_3857 hG (by norm_num) le_rfl))
      exact aux_sym_8606.aux_sym_351 hG hn h1
    have h_step_12338 : ∀ x : Fin n × (aux_sym_10374 g M × aux_sym_10374 g M),
        aux_sym_388 (G^[8] s) (C (m : ℤ) * Q (β x.1) x.2) := fun x =>
      of_mvpoly_lem_355 (aux_sym_8606.aux_sym_266 hG (h_step_21979.trans (aux_sym_8606.aux_sym_3857 hG (by norm_num) le_rfl)) le_rfl)
        (of_mvpoly_lem_401 m (hQb (β x.1) x.2))
    exact of_mvpoly_lem_355 ((aux_sym_8606.aux_sym_266 hG (aux_sym_8606.aux_sym_3857 hG (show 8 ≤ 22 by norm_num) le_rfl) hcard).trans
      (aux_sym_8606.aux_sym_3857 hG (by norm_num) le_rfl)) (card_sum_of_mvpoly_lem_4 _ _ h_step_12338)
  · exact (show 2 ≤ 1000 by norm_num).trans ((aux_sym_8606.aux_le_lem_4309 hG s).trans (aux_sym_8606.aux_sym_3857 hG (by norm_num) le_rfl))
  · have h_step_6986 : ∀ x, aux_sym_4545 (algHomDef_256 (g := g) M) (word x) =
        aux_sym_4545 (algHomDef_256 (g := g) M) (Function.update β x.1 c₀) *
          (algHomDef_256 M x.2.1 * algHomDef_256 M x.2.2) := by
      intro x
      rw [h_step_33896]
      simp [aux_sym_4545, Fin.prod_univ_add, Fin.prod_univ_two]
    rw [AuxNs4691.alg_hom_lem_156, sum_of_derivation_lem_3 (P.field E j) (algHomDef_256 M)
      (aux_ne_zero_lem_680 M c₀) n β, sum_eq_of_ring_hom_lem_7 (Ideal.Quotient.mk T.cone.I)
      (algebraMap T.cone.auxDef_10237 (auxDef_9557 g)) word, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    calc _ = (m : auxDef_9557 g) * aux_sym_4545 (algHomDef_256 (g := g) M) (Function.update β i c₀) *
          ((m : auxDef_9557 g) * algebraMap T.cone.auxDef_10237 (auxDef_9557 g) (T.cone.aux_sym_4193 (T.ch k)) ^ 2 *
            (algHomDef_256 M c₀ * P.field E j (algHomDef_256 M (β i)) -
              algHomDef_256 M (β i) * P.field E j (algHomDef_256 M c₀))) := by ring
      _ = _ := by
        rw [hQ (β i), Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [h_step_6986]
        simp only [map_mul, map_natCast]
        ring

end aux_sym_5167.aux_sym_6953.AuxNs5683
