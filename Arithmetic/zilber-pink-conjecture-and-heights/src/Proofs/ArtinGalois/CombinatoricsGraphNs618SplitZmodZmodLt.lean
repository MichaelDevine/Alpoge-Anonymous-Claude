module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618FamilyConvexMeasureNs2052

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {σ : Type} [Fintype σ] [DecidableEq σ]

namespace ArtinGaloisSplitNs

section Split
variable {q m : ℕ} [NeZero q] [NeZero m]

def IsZmodZmodLtPred6 (p : ZMod q × (ZMod m × Fin (q / m))) : ZMod m × Fin (q / m) :=
  if h : p.1.val < q / m * m then
    ((p.1.val : ZMod m), ⟨p.1.val / m, (Nat.div_lt_iff_lt_mul (NeZero.pos m)).2 h⟩)
  else p.2

def IsZmodZmodLtPred4 (c : ZMod m × Fin (q / m)) : ZMod q := ((c.1.val + m * c.2.val : ℕ) : ZMod q)

omit [NeZero q] in
theorem artin_galois_lt_of_zmod_lem_2 (c : ZMod m × Fin (q / m)) : c.1.val + m * c.2.val < q / m * m := by
  have h1 := ZMod.val_lt c.1
  have h2 := c.2.isLt
  calc c.1.val + m * c.2.val < m * (c.2.val + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    _ ≤ m * (q / m) := Nat.mul_le_mul_left _ h2
    _ = q / m * m := Nat.mul_comm _ _

omit [NeZero q] in
theorem zmod_iff_lem_22 (c : ZMod m × Fin (q / m)) : (IsZmodZmodLtPred4 c : ZMod q).val = c.1.val + m * c.2.val := by
  unfold IsZmodZmodLtPred4
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt ((artin_galois_lt_of_zmod_lem_2 c).trans_le (Nat.div_mul_le_self q m))]

theorem zmod_iff_lem_98 {x : ZMod q} (h : x.val < q / m * m) (c : ZMod m × Fin (q / m)) :
    (((x.val : ZMod m), (⟨x.val / m, (Nat.div_lt_iff_lt_mul (NeZero.pos m)).2 h⟩ : Fin (q / m))) = c) ↔
      x = IsZmodZmodLtPred4 c := by
  have hm := NeZero.pos m
  have hc1 := ZMod.val_lt c.1
  constructor
  · intro he
    have e1 : x.val % m = c.1.val := by
      have := congrArg (fun p : ZMod m × Fin (q / m) => p.1.val) he
      dsimp only at this
      rw [ZMod.val_natCast] at this
      exact this
    have e2 : x.val / m = c.2.val := by rw [← he]
    apply ZMod.val_injective
    rw [zmod_iff_lem_22, ← e1, ← e2, Nat.mod_add_div]
  · rintro rfl
    have core_arithmetic_eq_lem_15176 := zmod_iff_lem_22 (q := q) c
    have e1 : (c.1.val + m * c.2.val) % m = c.1.val := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc1]
    have e2 : (c.1.val + m * c.2.val) / m = c.2.val := by
      rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt hc1, zero_add]
    ext
    · apply ZMod.val_injective
      simp only [core_arithmetic_eq_lem_15176, ZMod.val_natCast, e1]
    · simp only [core_arithmetic_eq_lem_15176, e2]

omit [NeZero m] in
theorem card_mem_lem_20 : Fintype.card {x : ZMod q // x.val < q / m * m} = q / m * m := by
  have hle : q / m * m ≤ q := Nat.div_mul_le_self q m
  let e : {x : ZMod q // x.val < q / m * m} ≃ Fin (q / m * m) :=
    { toFun := fun x => ⟨x.1.val, x.2⟩
      invFun := fun i => ⟨(i.val : ZMod q), by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (i.isLt.trans_le hle)]; exact i.isLt⟩
      left_inv := fun x => Subtype.ext (ZMod.natCast_zmod_val x.1)
      right_inv := fun i => Fin.ext (by simp only; rw [ZMod.val_natCast, Nat.mod_eq_of_lt (i.isLt.trans_le hle)]) }
  rw [Fintype.card_congr e, Fintype.card_fin]

omit [NeZero m] in
theorem card_zmod_lt_lem : (Finset.univ.filter fun x : ZMod q => ¬ x.val < q / m * m).card = q - q / m * m := by
  have h := Fintype.card_subtype_compl (fun x : ZMod q => x.val < q / m * m)
  rw [card_mem_lem_20, ZMod.card] at h
  rw [← h, Fintype.card_subtype]

theorem card_eq_of_prime_lem_4 (c : ZMod m × Fin (q / m)) : Fintype.card {p // IsZmodZmodLtPred6 p = c} = q := by
  classical
  rw [Fintype.card_subtype, Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
  have hT : ∀ x : ZMod q, (∑ u : ZMod m × Fin (q / m), if IsZmodZmodLtPred6 (x, u) = c then 1 else 0) =
      (if x = IsZmodZmodLtPred4 c then q / m * m else 0) + (if ¬ x.val < q / m * m then 1 else 0) := by
    intro x
    by_cases h : x.val < q / m * m
    · have hx : ∀ u : ZMod m × Fin (q / m), IsZmodZmodLtPred6 (x, u) = ((x.val : ZMod m), ⟨x.val / m, (Nat.div_lt_iff_lt_mul (NeZero.pos m)).2 h⟩) :=
        fun u => by simp [IsZmodZmodLtPred6, h]
      simp only [hx, zmod_iff_lem_98 h, h, not_true_eq_false, ite_false, add_zero]
      split_ifs
      · simp [Finset.card_univ, ZMod.card, Nat.mul_comm]
      · simp
    · have coeff_ne_zero_of_val_lem : x ≠ IsZmodZmodLtPred4 c := by
        rintro rfl; exact h (by rw [zmod_iff_lem_22]; exact artin_galois_lt_of_zmod_lem_2 c)
      have hx : ∀ u : ZMod m × Fin (q / m), IsZmodZmodLtPred6 (x, u) = u := fun u => by simp [IsZmodZmodLtPred6, h]
      simp [hx, coeff_ne_zero_of_val_lem, h]
  rw [Finset.sum_congr rfl fun x _ => hT x, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ]
  simp only [Finset.mem_univ, ite_true, Finset.sum_boole, card_zmod_lt_lem, Nat.cast_id]
  have := Nat.div_mul_le_self q m
  omega

end Split

def zmodZmodDef_150 {q : σ → ℕ} {m : ℕ} [NeZero m]
    (p : ((α : σ) → ZMod (q α)) × ((α : σ) → ZMod m × Fin (q α / m))) : (α : σ) → ZMod m × Fin (q α / m) :=
  fun α => IsZmodZmodLtPred6 (p.1 α, p.2 α)

theorem artin_galois_prop_lem_1642 {q : σ → ℕ} [∀ α, NeZero (q α)] {m : ℕ} [NeZero m] :
    CoreArithmeticNs118 (zmodZmodDef_150 (q := q) (m := m)) := by
  intro c
  let e : {p // zmodZmodDef_150 (q := q) (m := m) p = c} ≃
      ((α : σ) → {r : ZMod (q α) × (ZMod m × Fin (q α / m)) // IsZmodZmodLtPred6 r = c α}) :=
    { toFun := fun p α => ⟨(p.1.1 α, p.1.2 α), congrFun p.2 α⟩
      invFun := fun r => ⟨(fun α => (r α).1.1, fun α => (r α).1.2), funext fun α => (r α).2⟩
      left_inv := fun p => rfl
      right_inv := fun r => rfl }
  rw [Nat.card_congr e, Nat.card_pi]
  simp only [Nat.card_eq_fintype_card, card_eq_of_prime_lem_4, Fintype.card_prod, Fintype.card_pi, ZMod.card,
    Fintype.card_fin]

theorem convex_measure_prop_lem_754 {A B Y : Type} [Fintype A] [Fintype B] [Fintype Y] {f : A → B}
    (hf : CoreArithmeticNs118 f) : CoreArithmeticNs118 (Prod.map f (id : Y → Y)) := by
  rintro ⟨s, y⟩
  let e : {p : A × Y // Prod.map f id p = (s, y)} ≃ {a // f a = s} :=
    { toFun := fun p => ⟨p.1.1, congrArg Prod.fst p.2⟩
      invFun := fun a => ⟨(a.1, y), by simp [a.2]⟩
      left_inv := fun p => by
        obtain ⟨⟨a, y'⟩, h⟩ := p
        have h2 : y' = y := congrArg Prod.snd h
        subst h2
        rfl
      right_inv := fun a => rfl }
  rw [Nat.card_congr e, Fintype.card_prod, Fintype.card_prod, ← mul_assoc, hf s]

theorem zmod_eq_zero_of_prime_lem_6 {p : ℕ} [hp : Fact p.Prime] {n : ℕ} (hn : n ≠ 0)
    {x : ZMod (p ^ n)} (hx : ¬ IsUnit x) : ZMod.castHom (dvd_pow_self p hn) (ZMod p) x = 0 := by
  have hpn : NeZero (p ^ n) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  have hdvd : p ∣ x.val := by
    by_contra hnd
    apply hx
    have hc : x.val.Coprime (p ^ n) :=
      (Nat.coprime_pow_right_iff (Nat.pos_of_ne_zero hn) _ _).2
        (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp.out).2 hnd))
    have := (ZMod.isUnit_iff_coprime x.val (p ^ n)).2 hc
    rwa [ZMod.natCast_zmod_val] at this
  rw [← ZMod.natCast_zmod_val x, map_natCast]
  exact (ZMod.natCast_eq_zero_iff _ _).2 hdvd

theorem artin_galois_exists_of_prime_zmod_lem {R : Type} [CommRing R] [Nontrivial R] {D : Type} [Fintype D]
    (b : Module.Basis D ℤ R) (p : ℕ) [hp : Fact p.Prime] (n : ℕ) (φ : R →+* ZMod (p ^ n)) :
    ∃ j, IsUnit (φ (b j)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨j⟩ := b.index_nonempty
    have : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.2 (pow_zero p)
    exact ⟨j, isUnit_of_subsingleton _⟩
  · by_contra h
    simp only [not_exists] at h
    have h1 : (ZMod.castHom (dvd_pow_self p hn.ne') (ZMod p)).comp φ 1 = 0 := by
      rw [← b.sum_repr 1, map_sum]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [map_zsmul, RingHom.comp_apply, zmod_eq_zero_of_prime_lem_6 hn.ne' (h j), _root_.smul_zero]
    rw [map_one] at h1
    exact one_ne_zero h1

def IsCombinatoricsGraphLtPred14 {D : Type} [Fintype D] [DecidableEq D] {m q : ℕ} (r : D → ZMod m) (j : D)
    (y : {c // c ≠ j} → ZMod q) : ZMod m :=
  ∑ c : {c // c ≠ j}, ((y c).val : ZMod m) * r c.1

def zmodZmodDef_84 {D : Type} [Fintype D] [DecidableEq D] {m q : ℕ} [NeZero m] [NeZero q] (r : D → ZMod m) (j : D)
    (u : (ZMod m)ˣ) (p : ZMod m × (Fin (q / m) × ({c // c ≠ j} → ZMod q))) : D → ZMod q :=
  fun c => if h : c = j then IsZmodZmodLtPred4 ((p.1 - IsCombinatoricsGraphLtPred14 r j p.2.2) * ((u⁻¹ : (ZMod m)ˣ) : ZMod m), p.2.1) else p.2.2 ⟨c, h⟩

section CoreArithmeticNs518
variable {D : Type} [Fintype D] [DecidableEq D] {m q : ℕ} [NeZero m] [NeZero q] (r : D → ZMod m) (j : D)
  (u : (ZMod m)ˣ)

theorem zmod_eq_lem_740 (p : ZMod m × (Fin (q / m) × ({c // c ≠ j} → ZMod q))) :
    zmodZmodDef_84 r j u p j = IsZmodZmodLtPred4 ((p.1 - IsCombinatoricsGraphLtPred14 r j p.2.2) * ((u⁻¹ : (ZMod m)ˣ) : ZMod m), p.2.1) := by
  simp [zmodZmodDef_84]

theorem artin_galois_eq_of_zmod_lem_12 (p : ZMod m × (Fin (q / m) × ({c // c ≠ j} → ZMod q))) (c : {c // c ≠ j}) :
    zmodZmodDef_84 r j u p c.1 = p.2.2 c := by
  simp [zmodZmodDef_84, c.2]

theorem sum_zmod_eq_lem_8 (hj : r j = u) (p : ZMod m × (Fin (q / m) × ({c // c ≠ j} → ZMod q))) :
    ∑ c, ((zmodZmodDef_84 r j u p c).val : ZMod m) * r c = p.1 := by
  rw [Fintype.sum_eq_add_sum_subtype_ne _ j, zmod_eq_lem_740]
  simp only [artin_galois_eq_of_zmod_lem_12, zmod_iff_lem_22, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
    ZMod.natCast_zmod_val, hj]
  change (p.1 - IsCombinatoricsGraphLtPred14 r j p.2.2) * ((u⁻¹ : (ZMod m)ˣ) : ZMod m) * (u : ZMod m) + IsCombinatoricsGraphLtPred14 r j p.2.2 = p.1
  rw [mul_assoc, Units.inv_mul, mul_one, sub_add_cancel]

theorem inj_eq_lem_230 (hj : r j = u) : Function.Injective (zmodZmodDef_84 (q := q) r j u) := by
  intro p p' h
  have h1 : p.1 = p'.1 := by rw [← sum_zmod_eq_lem_8 r j u hj p, ← sum_zmod_eq_lem_8 r j u hj p', h]
  have h3 : p.2.2 = p'.2.2 := by
    funext c
    have := congrFun h c.1
    rwa [artin_galois_eq_of_zmod_lem_12, artin_galois_eq_of_zmod_lem_12] at this
  have h2 : p.2.1 = p'.2.1 := by
    have hj' := congrFun h j
    rw [zmod_eq_lem_740, zmod_eq_lem_740, h1, h3] at hj'
    have core_arithmetic_eq_lem_15176 := congrArg ZMod.val hj'
    rw [zmod_iff_lem_22, zmod_iff_lem_22] at core_arithmetic_eq_lem_15176
    dsimp only at core_arithmetic_eq_lem_15176
    apply Fin.ext
    exact Nat.eq_of_mul_eq_mul_left (NeZero.pos m) (by omega)
  exact Prod.ext h1 (Prod.ext h2 h3)

end CoreArithmeticNs518

theorem sum_zmod_eq_of_galois_prime_lem {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : CombinatoricsGraphNs232 L) {P : Nat.Primes}
    (hP : P ∈ w.IsMultiplicativeSpectrumPoint) (n : ℕ) (b : Module.Basis w.D ℤ (𝓞 L)) {q : ℕ} (x : convexMeasureDef_696 w.D q) :
    w.matrix_linear_exists_lem_470 P n (core_arithmetic_iff_lem_206 b x) = ∑ c, ((x c).val : ZMod ((P : ℕ) ^ n)) * w.prime_zmod_mem_fld P hP n (b c) := by
  unfold core_arithmetic_iff_lem_206
  unfold CombinatoricsGraphNs232.matrix_linear_exists_lem_470
  rw [dite_cond_eq_true (eq_true hP)]
  show (w.prime_zmod_mem_fld P hP n) (∑ c, ((x c).val : ℤ) • b c) = _
  rw [map_sum]
  simp only [zsmul_eq_mul, Int.cast_natCast, map_mul, map_natCast]

theorem supp_abs_exists_lem {D : Type} [Fintype D] [DecidableEq D] {m : ℕ} [NeZero m] (r : D → ZMod m) (j : D)
    (u : (ZMod m)ˣ) {q : σ → ℕ} [∀ α, NeZero (q α)] {X : (α : σ) → towerBound → (D → ZMod (q α))}
    (hX : MatrixLinearNs1134 fun o α => X α o) {Δ : Type} {Z : towerBound → Δ} (IsConvexMeasureExistsPred82 : Loc Z) (hXZ : Indep (fun o α => X α o) Z)
    (hm : ∀ α, m ≤ q α) :
    ∃ (E : σ → towerBound → ZMod m) (Q : (α : σ) → towerBound → Fin (q α / m) × ({c // c ≠ j} → ZMod (q α))),
      MatrixLinearNs1134 (fun o α => (E α o, Q α o)) ∧
        Indep (fun o => ((fun α => X α o), (fun α => E α o), (fun α => Q α o))) Z ∧
        ∀ α, card_abs_prod_le_lem (fun o => X α o ≠ zmodZmodDef_84 r j u (E α o, Q α o)) ≤ (m : ℝ) / q α := by
  classical
  obtain ⟨IsMonoMemPred, hIX⟩ := hX.1
  obtain ⟨h_step_hyp_51566, h_step_hyp_5958⟩ := IsConvexMeasureExistsPred82
  have hk : ∀ α, 0 < q α / m := fun α => Nat.div_pos (hm α) (NeZero.pos m)
  have : Nonempty ((α : σ) → ZMod m × Fin (q α / m)) := ⟨fun α => (0, ⟨0, hk α⟩)⟩
  obtain ⟨U, J, matrix_eq_zero_lem_168, hU, h_le_hyp_2596⟩ := disjoint_exists_lem_62 ((α : σ) → ZMod m × Fin (q α / m)) (IsMonoMemPred ∪ h_step_hyp_51566)
  have prop_fld_1338 := CombinatoricsGraphNs104.card_eq_lem_652 h_le_hyp_2596
  have h_le_hyp_10292 : Indep (fun o α => X α o) U :=
    convex_measure_prop_of_disjoint_lem_2 hIX prop_fld_1338 (Finset.disjoint_of_subset_left Finset.subset_union_left matrix_eq_zero_lem_168)
  have h_step_hyp_55606 : Indep U (mvpoly_poly_eq_lem_28 (fun o α => X α o) Z) :=
    convex_measure_prop_of_disjoint_lem_2 prop_fld_1338 (CombinatoricsGraphNs104.convex_measure_prop_lem_56 hIX h_step_hyp_5958) matrix_eq_zero_lem_168.symm
  have h_step_hyp_41482 : Indep (mvpoly_poly_eq_lem_28 U (fun o α => X α o)) Z := (Indep.convex_measure_eq_lem_18 h_step_hyp_55606 hXZ).1
  let e1 : ((α : σ) → D → ZMod (q α)) × ((α : σ) → ZMod m × Fin (q α / m)) ≃
      (((α : σ) → ZMod (q α)) × ((α : σ) → ZMod m × Fin (q α / m))) × ((α : σ) → {c // c ≠ j} → ZMod (q α)) :=
    { toFun := fun p => ((fun α => p.1 α j, p.2), fun α c => p.1 α c.1)
      invFun := fun p => (fun α c => if h : c = j then p.1.1 α else p.2 α ⟨c, h⟩, p.1.2)
      left_inv := fun p => Prod.ext (funext fun α => funext fun c => by by_cases h : c = j <;> simp [h]) rfl
      right_inv := fun p => Prod.ext (Prod.ext (funext fun α => by simp) rfl)
        (funext fun α => funext fun c => by simp [c.2]) }
  let e2 : ((α : σ) → ZMod m × Fin (q α / m)) × ((α : σ) → {c // c ≠ j} → ZMod (q α)) ≃
      ((α : σ) → ZMod m × (Fin (q α / m) × ({c // c ≠ j} → ZMod (q α)))) :=
    { toFun := fun p α => ((p.1 α).1 * (u : ZMod m) + IsCombinatoricsGraphLtPred14 r j (p.2 α), ((p.1 α).2, p.2 α))
      invFun := fun p => (fun α => (((p α).1 - IsCombinatoricsGraphLtPred14 r j (p α).2.2) * ((u⁻¹ : (ZMod m)ˣ) : ZMod m), (p α).2.1), fun α => (p α).2.2)
      left_inv := fun p => Prod.ext (funext fun α => Prod.ext (by simp) rfl) rfl
      right_inv := fun p => funext fun α => Prod.ext (by simp) rfl }
  have h0 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o α => X α o) U) := convex_measure_iff_lem_102.2 ⟨hX, hU, h_le_hyp_10292⟩
  have h1 := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h0 e1
  have h2 := h1.comp (convex_measure_prop_lem_754 (Y := (α : σ) → {c // c ≠ j} → ZMod (q α)) (artin_galois_prop_lem_1642 (q := q) (m := m)))
  have h3 := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h2 e2
  obtain ⟨E, hE⟩ : ∃ E : σ → towerBound → ZMod m,
      E = fun α o => (zmodZmodDef_150 ((fun α => X α o j), U o) α).1 * (u : ZMod m) + IsCombinatoricsGraphLtPred14 r j (fun c => X α o c.1) := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : (α : σ) → towerBound → Fin (q α / m) × ({c // c ≠ j} → ZMod (q α)),
      Q = fun α o => ((zmodZmodDef_150 ((fun α => X α o j), U o) α).2, fun c => X α o c.1) := ⟨_, rfl⟩
  refine ⟨E, Q, ?_, ?_, ?_⟩
  · rw [hE, hQ]
    exact h3
  · refine h_step_hyp_41482.mono ?_ (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 Z)
    intro o o' h
    have h1 : U o = U o' := congrArg Prod.fst h
    have h2 : (fun α => X α o) = fun α => X α o' := congrArg Prod.snd h
    have h3 : ∀ α, X α o = X α o' := fun α => congrFun h2 α
    simp only [hE, hQ, h1, h3]
  · intro α
    have hsub : {o | X α o ≠ zmodZmodDef_84 r j u (E α o, Q α o)} ⊆ {o | ¬ (X α o j).val < q α / m * m} := by
      intro o ho hlt
      apply ho
      have he : zmodZmodDef_150 ((fun α => X α o j), U o) α =
          (((X α o j).val : ZMod m), ⟨(X α o j).val / m, (Nat.div_lt_iff_lt_mul (NeZero.pos m)).2 hlt⟩) := by
        simp [zmodZmodDef_150, IsZmodZmodLtPred6, hlt]
      funext c
      by_cases hc : c = j
      · rw [hc, zmod_eq_lem_740]
        simp only [hE, hQ, he, add_sub_cancel_right, Units.mul_inv_cancel_right]
        exact (zmod_iff_lem_98 hlt _).1 rfl
      · rw [artin_galois_eq_of_zmod_lem_12 r j u (E α o, Q α o) ⟨c, hc⟩]
        simp only [hQ]
    have h_step_hyp_5936 : MatrixLinearNs1134 (X α) := (convex_measure_iff_lem_316.1 hX).1 α
    have h_step_hyp_25760 : MatrixLinearNs1134 (fun o => X α o j) :=
      h_step_hyp_5936.comp (convex_measure_prop_of_surj_lem_8 (Pi.evalAddMonoidHom (fun _ : D => ZMod (q α)) j) fun y => ⟨fun _ => y, rfl⟩)
    calc card_abs_prod_le_lem (fun o => X α o ≠ zmodZmodDef_84 r j u (E α o, Q α o))
        ≤ card_abs_prod_le_lem (fun o => ¬ (X α o j).val < q α / m * m) := measureReal_mono hsub
      _ = ((q α - q α / m * m : ℕ) : ℝ) / q α := by
        rw [CombinatoricsGraphNs104.convex_measure_eq_lem_1192 h_step_hyp_25760 (fun x => ¬ x.val < q α / m * m)]
        unfold ComplexAnalyticNs196.card_abs_prod_le_lem
        rw [ZMod.card]
        congr 2
        convert card_zmod_lt_lem (q := q α) (m := m)
      _ ≤ (m : ℝ) / q α := by
        apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
        have h1 := Nat.mod_add_div (q α) m
        have h2 := Nat.mod_lt (q α) (NeZero.pos m)
        have h3 : q α / m * m = m * (q α / m) := Nat.mul_comm _ _
        exact_mod_cast (by omega : q α - q α / m * m ≤ m)

end ArtinGaloisSplitNs

end AnalyticZeroFree.Field.Quantitative
