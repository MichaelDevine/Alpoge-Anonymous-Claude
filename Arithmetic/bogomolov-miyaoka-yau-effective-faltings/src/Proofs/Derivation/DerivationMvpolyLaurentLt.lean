import Proofs.General.AuxLemmas707
import Proofs.LaurentSeries.LaurentSubmoduleRingHom2

noncomputable section

open MvPolynomial aux_sym_5167.V.aux_sym_7037
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs93
open AuxNs204 Cone

private theorem aux_lt_lem_1042 (n : ℕ) : n < ex n := by
  have : n + 2 ≤ (n + 2) ^ (n + 2) := Nat.le_self_pow (by omega) _
  unfold ex; omega

private theorem aux_lem_9357 : Monotone ex := fun a b h => by
  unfold ex
  calc (a + 2) ^ (a + 2) ≤ (b + 2) ^ (a + 2) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem aux_le_lem_8331 (n : ℕ) : (n + 2) ^ 2 ≤ ex n := Nat.pow_le_pow_right (by omega) (by omega)

private theorem aux_le_lem_9464 {n : ℕ} (hn : 2 ≤ n) : (n + 2) ^ 4 ≤ ex n :=
  Nat.pow_le_pow_right (by omega) (by omega)

private theorem aux_mono_lem_151 (g : ℕ) : Monotone fun k => ex^[k] g :=
  monotone_nat_of_le_succ fun k => by
    rw [Function.iterate_succ_apply']; exact (aux_lt_lem_1042 _).le

private theorem aux_le_lem_6661 (g k : ℕ) : k ≤ ex^[k] g := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih => rw [Function.iterate_succ_apply']; exact Nat.succ_le_of_lt (ih.trans_lt (aux_lt_lem_1042 _))

private theorem aux_le_lem_6444 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (k b : ℕ) : ex^[k] b ≤ G^[k] b := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact (aux_lem_9357 ih).trans (hG.2 _)

private theorem aux_mono_lem_57 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) : Monotone fun k => G^[k] b :=
  monotone_nat_of_le_succ fun k => by
    rw [Function.iterate_succ_apply']; exact (aux_lt_lem_1042 _).le.trans (hG.2 _)

private theorem aux_le_lem_9294 {G G' : ℕ → ℕ} (h : AuxNs156 1 G G') (g : ℕ) : ex (aux_decl_751 g) ≤ G' g := by
  have h_step_42554 : ex^[9] g + 1 ≤ ex^[10] g := by
    rw [Function.iterate_succ_apply']; exact aux_lt_lem_1042 _
  have hT : ex^[9] g + 1 ≤ G^[99] g :=
    h_step_42554.trans ((aux_mono_lem_151 g (by norm_num : 10 ≤ 99)).trans (aux_le_lem_6444 h.1 99 g))
  calc ex (aux_decl_751 g) = ex^[ex^[9] g + 1] g := (Function.iterate_succ_apply' ex _ g).symm
    _ ≤ G^[ex^[9] g + 1] g := aux_le_lem_6444 h.1 _ _
    _ ≤ G^[G^[99] g] g := aux_mono_lem_57 h.1 g hT
    _ ≤ G' g := h.2 g

private theorem aux_le_lem_1607 (g r : ℕ) (S₀ : Finset ℕ) (h_step_11691 : auxDef_2399 g S₀) (hr : r ≤ 2 ^ (2 * g)) :
    2 * (aux_sym_8337 g).card + (2 * g + 3) + r + aux_decl_751 g + small g + small g * (1 + ∑ i ∈ S₀, i) ≤ ex (aux_decl_751 g) := by
  have aux_sym_5406 : ∀ n, n ^ n ≤ ex n := fun n =>
    (Nat.pow_le_pow_left (by omega) n).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have ha : 4 * g + 4 ≤ ex g := by have := aux_le_lem_8331 g; nlinarith
  have h12 : ex g ≤ ex (ex g) := (aux_lt_lem_1042 _).le
  have h23 : ex (ex g) ≤ ex (ex (ex g)) := (aux_lt_lem_1042 _).le
  have aux_sym_4030 : ex (ex (ex g)) ≤ ex (ex (ex (ex g))) := (aux_lt_lem_1042 _).le
  have h4 : ex (ex (ex (ex g))) ≤ aux_decl_751 g :=
    aux_mono_lem_151 g ((by norm_num : 4 ≤ 9).trans (aux_le_lem_6661 g 9))
  have hcard : (aux_sym_8337 g).card = (4 * g + 2) * ((4 * g + 2) ^ 2 + 2 * g + 1) := by
    have h1 : ((4 * (g : ℤ) + 2) ^ 2 + 1 - -(2 * (g : ℤ))).toNat = (4 * g + 2) ^ 2 + 2 * g + 1 := by
      have : (4 * (g : ℤ) + 2) ^ 2 + 1 - -(2 * (g : ℤ)) = (((4 * g + 2) ^ 2 + 2 * g + 1 : ℕ) : ℤ) := by
        push_cast; ring
      rw [this, Int.toNat_natCast]
    rw [aux_sym_8337, Finset.card_product, Finset.card_range, Int.card_Icc, h1]
  have hN : 2 * (aux_sym_8337 g).card ≤ ex (ex g) := by
    rw [hcard]
    have h5 := aux_le_lem_9464 (n := ex g) (by omega)
    have hb : 4 * g + 2 ≤ ex g := by omega
    have hc : 2 * g + 1 ≤ ex g := by omega
    have hb2 : (4 * g + 2) ^ 2 ≤ ex g ^ 2 := Nat.pow_le_pow_left hb 2
    calc 2 * ((4 * g + 2) * ((4 * g + 2) ^ 2 + 2 * g + 1)) ≤ 2 * (ex g * (ex g ^ 2 + ex g)) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul hb (by omega))
      _ ≤ (ex g + 2) ^ 4 := by nlinarith [Nat.zero_le (ex g ^ 4), Nat.zero_le (ex g ^ 3)]
      _ ≤ ex (ex g) := h5
  have hR : r ≤ ex (ex g) := by
    have e1 : 2 ^ (2 * g) ≤ (2 * g + 2) ^ (2 * g) := Nat.pow_le_pow_left (by omega) _
    have e2 : (2 * g + 2) ^ (2 * g) ≤ (2 * g + 2) ^ (2 * g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have aux_sym_7858 : ex (2 * g) ≤ ex (ex g) := aux_lem_9357 (by omega)
    have aux_sym_755 : ex (2 * g) = (2 * g + 2) ^ (2 * g + 2) := rfl
    omega
  have hW : small g ≤ ex (ex (ex g)) := by
    have h5 : (4 * g + 2) ^ 4 ≤ ex (ex g) :=
      (Nat.pow_le_pow_left (by omega) 4).trans (aux_le_lem_9464 (n := ex g) (by omega))
    calc small g ≤ ((4 * g + 2) ^ 4) ^ ((4 * g + 2) ^ 4) := Nat.factorial_le_pow _
      _ ≤ ex ((4 * g + 2) ^ 4) := aux_sym_5406 _
      _ ≤ ex (ex (ex g)) := aux_lem_9357 h5
  have hE : small g * (1 + ∑ i ∈ S₀, i) ≤ ex (ex (ex (ex g))) := by
    have hs : ∑ i ∈ S₀, i ≤ S₀.card * (2 * g) := by
      simpa using Finset.sum_le_card_nsmul S₀ id (2 * g) fun i hi => (h_step_11691.2 i hi).2.le
    rw [h_step_11691.1] at hs
    have h1 : 1 + ∑ i ∈ S₀, i ≤ ex (ex (ex g)) := by
      have := aux_le_lem_8331 (ex g)
      have : (4 * g + 4 + 2) ^ 2 ≤ (ex g + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      nlinarith
    calc small g * (1 + ∑ i ∈ S₀, i) ≤ ex (ex (ex g)) * ex (ex (ex g)) := Nat.mul_le_mul hW h1
      _ ≤ (ex (ex (ex g)) + 2) ^ 2 := by nlinarith
      _ ≤ ex (ex (ex (ex g))) := aux_le_lem_8331 _
  have aux_sym_10106 : 6 * aux_decl_751 g ≤ ex (aux_decl_751 g) := by have := aux_le_lem_8331 (aux_decl_751 g); nlinarith
  omega

private theorem aux_sym_6714 {σ : Type} {s t : ℕ} {p : MvPolynomial σ ℤ} (h : aux_sym_388 s p) (hst : s ≤ t) :
    aux_sym_388 t p :=
  ⟨h.1.trans hst, h.2.trans (Nat.pow_le_pow_right (by norm_num) hst)⟩

private theorem ring_hom_eq_lem_38 {R : Type} [CommRing R] {g : ℕ} (C : AuxStruct209 R g) : C.map (RingHom.id R) = C := by
  cases C with
  | mk aux_sym_7455 f =>
    simp only [AuxStruct209.map, AuxStruct209.mk.injEq, true_and]
    funext j
    ext n
    simp

private theorem mvpoly_alg_hom_lem_7 {L σ : Type} [Field L] [Fintype σ] (x y : σ → L) (p : MvPolynomial σ ℤ) :
    aeval (fun k => algebraMap L (DualNumber L) (x k) + DualNumber.eps * algebraMap L (DualNumber L) (y k)) p =
      algebraMap L (DualNumber L) (aeval x p) +
        DualNumber.eps * algebraMap L (DualNumber L) (∑ k, y k * aeval x (pderiv k p)) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
    ring
  | mul_X p i hp =>
    have hX : ∑ k, y k * aeval x (pderiv k (X i : MvPolynomial σ ℤ)) = y i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hk
        simp [pderiv_X_of_ne (Ne.symm hk)]
      · simp
    have hs : ∑ k, y k * aeval x (pderiv k (p * X i)) =
        aeval x p * y i + x i * ∑ k, y k * aeval x (pderiv k p) := by
      rw [← hX, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Derivation.leibniz]
      simp only [smul_eq_mul, map_add, map_mul, aeval_X]
      ring
    rw [map_mul, map_mul, aeval_X, aeval_X, hp, hs]
    simp only [map_add, map_mul]
    linear_combination (algebraMap L (DualNumber L) (∑ k, y k * aeval x (pderiv k p)) *
      algebraMap L (DualNumber L) (y i)) * DualNumber.eps_mul_eps (R := L)

private theorem eq_of_alg_hom_lem_185 {L : Type} [Field L] {a a' c c' : L}
    (h : algebraMap L (DualNumber L) a + DualNumber.eps * algebraMap L (DualNumber L) c =
      algebraMap L (DualNumber L) a' + DualNumber.eps * algebraMap L (DualNumber L) c') : c = c' := by
  have := congrArg TrivSqZeroExt.snd h
  simpa [TrivSqZeroExt.algebraMap_eq_inl] using this

variable {g N q : ℕ} {S₀ S : Finset ℕ} {co : Fin N → ℕ × ℤ}
  {P : Fin q → MvPolynomial (Fin N ⊕ Fin N ⊕ Fin (2 * g + 3)) ℤ}

private def mvpolyRingHomFinsetDef_8 (g : ℕ) (S₀ S : Finset ℕ) (co : Fin N → ℕ × ℤ)
    (P : Fin q → MvPolynomial (Fin N ⊕ Fin N ⊕ Fin (2 * g + 3)) ℤ) : Prop :=
  ∀ (L R : Type) [Field L] [CharZero L] [CommRing R] (ρ : L →+* R) (C : AuxStruct209 L g), C.AuxNs2025 S₀ →
    ∀ (z : Fin N → R) (b : Fin (2 * g) → R),
      ((∃ D, (C.map ρ).AuxNs6072 S b D ∧ D.aux_sym_313 co = z) ↔
        ∃ u : Fin 3 → R, ∀ i, aeval (Sum.elim (ρ ∘ C.aux_sym_313 co) (Sum.elim z (Fin.append b u))) (P i) = 0) ∧
      {u : Fin 3 → R | ∀ i, aeval (Sum.elim (ρ ∘ C.aux_sym_313 co) (Sum.elim z (Fin.append b u))) (P i) = 0}.Subsingleton

private theorem aeval_iff_lem_5 (hP : mvpolyRingHomFinsetDef_8 g S₀ S co P) {L : Type} [Field L] [CharZero L] (C : AuxStruct209 L g)
    (hC : C.AuxNs2025 S₀) (z : Fin N → L) :
    (∃ w : Fin (2 * g + 3) → L, ∀ i, aeval (Sum.elim (C.aux_sym_313 co) (Sum.elim z w)) (P i) = 0) ↔
      ∃ b D, C.AuxNs6072 S b D ∧ D.aux_sym_313 co = z := by
  have aux_sym_8526 : ∀ b : Fin (2 * g) → L, (∃ D, C.AuxNs6072 S b D ∧ D.aux_sym_313 co = z) ↔
      ∃ u : Fin 3 → L, ∀ i, aeval (Sum.elim (C.aux_sym_313 co) (Sum.elim z (Fin.append b u))) (P i) = 0 := fun b => by
    simpa only [ring_hom_eq_lem_38, RingHom.coe_id, Function.id_comp] using (hP L L (RingHom.id L) C hC z b).1
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨fun h => w (Fin.castAdd 3 h), (aux_sym_8526 _).2 ⟨fun j => w (Fin.natAdd (2 * g) j), ?_⟩⟩
    rwa [Fin.append_castAdd_natAdd]
  · rintro ⟨b, hb⟩
    obtain ⟨u, hu⟩ := (aux_sym_8526 b).1 hb
    exact ⟨Fin.append b u, hu⟩

private theorem eq_zero_of_mvpoly_aeval_lem_13 (hg : 0 < g) (aux_sym_9614 : ringHomDef_129) (h_step_50854 : AuxNs324) (hP : mvpolyRingHomFinsetDef_8 g S₀ S co P)
    {L : Type} [Field L] [CharZero L] (C : AuxStruct209 L g) (hC : C.AuxNs2025 S₀) (w : Fin N ⊕ Fin (2 * g + 3) → L)
    (hw : ∀ i, aeval (Sum.elim (C.aux_sym_313 co) w) (P i) = 0) (v : Fin N ⊕ Fin (2 * g + 3) → L)
    (aux_sym_6589 : ∀ i, ∑ l, v l * aeval (Sum.elim (C.aux_sym_313 co) w) (pderiv (Sum.inr l) (P i)) = 0) : v = 0 := by
  classical
  set ρ : L →+* DualNumber L := algebraMap L (DualNumber L) with hρ
  let z : (Fin N ⊕ Fin (2 * g + 3) → L) → Fin N → DualNumber L :=
    fun t p => ρ (w (Sum.inl p)) + DualNumber.eps * ρ (t (Sum.inl p))
  let u : (Fin N ⊕ Fin (2 * g + 3) → L) → Fin (2 * g + 3) → DualNumber L :=
    fun t j => ρ (w (Sum.inr j)) + DualNumber.eps * ρ (t (Sum.inr j))
  have heq : ∀ t : Fin N ⊕ Fin (2 * g + 3) → L,
      (∀ i, ∑ l, t l * aeval (Sum.elim (C.aux_sym_313 co) w) (pderiv (Sum.inr l) (P i)) = 0) →
      ∀ i, aeval (Sum.elim (ρ ∘ C.aux_sym_313 co) (Sum.elim (z t) (u t))) (P i) = 0 := by
    intro t ht i
    have h := mvpoly_alg_hom_lem_7 (Sum.elim (C.aux_sym_313 co) w) (Sum.elim 0 t) (P i)
    rw [Fintype.sum_sum_type] at h
    simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul, Finset.sum_const_zero, ht i, hw i,
      map_zero, mul_zero, add_zero] at h
    have aux_sym_2202 : Sum.elim (ρ ∘ C.aux_sym_313 co) (Sum.elim (z t) (u t)) = fun k =>
        algebraMap L (DualNumber L) (Sum.elim (C.aux_sym_313 co) w k) +
          DualNumber.eps * algebraMap L (DualNumber L) (Sum.elim 0 t k) := by
      funext k
      rcases k with p | p | j <;> simp [z, u, ρ]
    rw [aux_sym_2202]
    exact h
  have h₀ := heq 0 fun i => by simp
  have h₁ := heq v aux_sym_6589
  have h_step_41736 : IsUnit (small g : DualNumber L) := by
    have : (small g : L) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    simpa using this.isUnit.map ρ
  have aux_sym_1515 : (C.map ρ).AuxNs91 := BaseChange.of_ring_hom_lem_37 ρ hC.1
  have h_step_2799 : ∀ t, (∀ i, aeval (Sum.elim (ρ ∘ C.aux_sym_313 co) (Sum.elim (z t) (u t))) (P i) = 0) →
      ∃ D, (C.map ρ).AuxNs6072 S (fun h => u t (Fin.castAdd 3 h)) D ∧ D.aux_sym_313 co = z t := fun t ht =>
    (hP L _ ρ C hC (z t) _).1.2 ⟨fun j => u t (Fin.natAdd (2 * g) j), by rwa [Fin.append_castAdd_natAdd]⟩
  obtain ⟨D₀, h_step_19176, hz₀⟩ := h_step_2799 0 h₀
  obtain ⟨D₁, h_step_41229, hz₁⟩ := h_step_2799 v h₁
  have hI : (Ideal.span {DualNumber.eps} : Ideal (DualNumber L)) ^ 2 = ⊥ := by
    rw [Ideal.span_singleton_pow, pow_two, DualNumber.eps_mul_eps, Ideal.span_singleton_eq_bot]
  have hb : (fun h => u v (Fin.castAdd 3 h)) = fun h => u 0 (Fin.castAdd 3 h) :=
    h_step_50854 (DualNumber L) g (C.map ρ) D₁ D₀ S _ _ _ hg h_step_41736 aux_sym_1515 hI (fun h => Ideal.mem_span_singleton.2
      (Dvd.intro (ρ (v (Sum.inr (Fin.castAdd 3 h)))) (by simp only [u, Pi.zero_apply, map_zero, mul_zero, add_zero]; ring)))
      h_step_41229 h_step_19176
  have hD : D₁ = D₀ := ((aux_sym_9614 (DualNumber L) g (C.map ρ) hg h_step_41736 aux_sym_1515).1 S _ D₀ h_step_19176.1).2.1 D₁ (hb ▸ h_step_41229.1)
  have hz : z v = z 0 := by rw [← hz₁, ← hz₀, hD]
  have hw' : Fin.append (fun h => u 0 (Fin.castAdd 3 h)) (fun j => u v (Fin.natAdd (2 * g) j)) = u v := by
    rw [← hb, Fin.append_castAdd_natAdd]
  have hu : (fun j => u v (Fin.natAdd (2 * g) j)) = fun j => u 0 (Fin.natAdd (2 * g) j) :=
    (hP L _ ρ C hC (z 0) (fun h => u 0 (Fin.castAdd 3 h))).2
      (show ∀ i, _ by rw [hw', ← hz]; exact h₁) (show ∀ i, _ by rw [Fin.append_castAdd_natAdd]; exact h₀)
  funext k
  rcases k with p | j
  · exact eq_of_alg_hom_lem_185 (congrFun hz p)
  · induction j using Fin.addCases with
    | left h => exact eq_of_alg_hom_lem_185 (congrFun hb h)
    | right j => exact eq_of_alg_hom_lem_185 (congrFun hu j)

attribute [local irreducible] aux_decl_751 small

theorem aux_lem_10731 : auxDef_8837 := by
  intro h_step_44210 h_step_26073 h_step_44711 h_step_34467 G G' aux_sym_5952 g S₀ hg h_step_11691
  classical
  let co : Fin (aux_sym_8337 g).card → ℕ × ℤ := fun p => ((aux_sym_8337 g).equivFin.symm p).1
  have hinj : Function.Injective co := fun p p' h => (aux_sym_8337 g).equivFin.symm.injective (Subtype.ext h)
  have hrange : Set.range co = aux_sym_8337 g := by
    ext x
    constructor
    · rintro ⟨p, rfl⟩; exact ((aux_sym_8337 g).equivFin.symm p).2
    · intro hx; exact ⟨(aux_sym_8337 g).equivFin ⟨x, hx⟩, by simp [co]⟩
  let cells : Finset (Finset ℕ) := (Finset.range (2 * g)).powerset.filter (auxDef_2399 g)
  have hmem : ∀ S, S ∈ cells ↔ auxDef_2399 g S := fun S => by
    simp only [cells, Finset.mem_filter, Finset.mem_powerset, and_iff_right_iff_imp]
    exact fun h i hi => Finset.mem_range.2 (h.2 i hi).2
  let cell : Fin cells.card → Finset ℕ := fun i => (cells.equivFin.symm i).1
  have hcell : ∀ i, auxDef_2399 g (cell i) := fun i => (hmem _).1 (cells.equivFin.symm i).2
  let base : Fin cells.card := cells.equivFin ⟨S₀, (hmem S₀).2 h_step_11691⟩
  have hbase : cell base = S₀ := by simp [cell, base]
  have h_step_23519 : Function.Injective cell := fun i i' h => cells.equivFin.symm.injective (Subtype.ext h)
  have h_step_25744 : Set.range cell = {S | auxDef_2399 g S} := by
    ext S
    constructor
    · rintro ⟨i, rfl⟩; exact hcell i
    · intro hS; exact ⟨cells.equivFin ⟨S, (hmem S).2 hS⟩, by simp [cell]⟩
  have hr : cells.card ≤ 2 ^ (2 * g) := by
    simpa using Finset.card_filter_le (Finset.range (2 * g)).powerset (auxDef_2399 g)
  obtain ⟨E, h_step_8288, hE⟩ := h_step_26073 g _ S₀ co hg h_step_11691 hinj hrange
  choose δ h_step_896 hδ using fun i => h_step_44711 g _ (cell i) co hg (hcell i) hinj hrange
  choose P hPb hP using fun i => h_step_34467 g _ S₀ co hg h_step_11691 hinj hrange (cell i) (hcell i)
  let Q : System := ⟨(aux_sym_8337 g).card, 2 * g + 3, cells.card, aux_decl_751 g, fun p => (co p).2, small g,
    small g * (1 + ∑ i ∈ S₀, i), Finset.univ.filter fun p => co p ∈ finsetDef_352 g, base, E, P, δ⟩
  have hsize : aux_decl_751 g ≤ G' g := (aux_lt_lem_1042 _).le.trans (aux_le_lem_9294 aux_sym_5952 g)
  refine ⟨Q, co, cell, ⟨⟨hrange, fun p => rfl, fun p => by simp [Q]⟩, ⟨rfl, rfl⟩, ⟨hbase, h_step_23519, h_step_25744⟩,
    hE, fun L _ _ C hC z => aeval_iff_lem_5 (hP z.1) C hC z.2,
    fun L _ _ C S b hC hb v aux_sym_6589 => eq_zero_of_mvpoly_aeval_lem_13 hg h_step_44210.aux_sym_7146 h_step_44210.aux_sym_2534 (hP S) C hC b hb v aux_sym_6589,
    fun R _ D S => hδ S R D⟩, ?_, fun i => ⟨aux_sym_6714 (h_step_8288 i) hsize, fun S =>
      ⟨aux_sym_6714 (hPb S i) hsize, aux_sym_6714 (h_step_896 S i) hsize⟩⟩⟩
  have h₁ := aux_le_lem_1607 g cells.card S₀ h_step_11691 hr
  have h₂ := aux_le_lem_9294 aux_sym_5952 g
  show 2 * (aux_sym_8337 g).card + (2 * g + 3) + cells.card + aux_decl_751 g + small g + small g * (1 + ∑ i ∈ S₀, i) ≤ G' g
  omega

end aux_sym_5167.aux_sym_7962.AuxNs3968.AuxNs93
