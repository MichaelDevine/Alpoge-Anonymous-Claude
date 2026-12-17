module

public import Proofs.General.AuxLemmas259

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.Dual
namespace AuxNs4410
open Polynomial IntermediateField
open scoped NNReal

theorem eval_le_of_valuation_poly_lem {N : Type*} [Field N] (w : Valuation N ℝ≥0) (f : N[X]) (hf : ∀ i, w (f.coeff i) ≤ 1)
    {a h : N} (ha : w a ≤ 1) (hh : w h ≤ 1) :
    w (f.eval (a + h) - f.eval a - f.derivative.eval a * h) ≤ w h ^ 2 := by
  have hc : (↑f.coeffs : Set N) ⊆ w.integer := fun c hc => by
    obtain ⟨n, -, rfl⟩ := Polynomial.mem_coeffs_iff.1 hc
    exact (Valuation.mem_integer_iff _ _).2 (hf n)
  obtain ⟨k, hk⟩ := Polynomial.binomExpansion (f.toSubring w.integer hc)
    ⟨a, (Valuation.mem_integer_iff _ _).2 ha⟩ ⟨h, (Valuation.mem_integer_iff _ _).2 hh⟩
  have ev : ∀ (p : w.integer[X]) (x : w.integer),
      ((p.eval x : w.integer) : N) = (p.map w.integer.subtype).eval (x : N) := fun p x => by
    rw [Polynomial.eval_map]; exact (Polynomial.eval₂_at_apply (p := p) w.integer.subtype x).symm
  have aux_sym_5060 := Polynomial.map_toSubring f w.integer hc
  have key := congrArg (fun x : w.integer => (x : N)) hk
  simp only [ev, AddMemClass.coe_add, MulMemClass.coe_mul, SubmonoidClass.coe_pow, Subtype.coe_mk,
    ← derivative_map, aux_sym_5060] at key
  rw [key, show f.eval a + f.derivative.eval a * h + (k : N) * h ^ 2 - f.eval a - f.derivative.eval a * h =
    (k : N) * h ^ 2 by ring, map_mul, map_pow]
  calc w (k : N) * w h ^ 2 ≤ 1 * w h ^ 2 := by gcongr; exact (Valuation.mem_integer_iff _ _).1 k.2
    _ = w h ^ 2 := one_mul _

theorem aux_lem_3416 (hC : AuxNs930) (s : aux_sym_3292) {N : Type*} [Field N] (w : Valuation N ℝ≥0) (j : aux_sym_7787 →+* N)
    (hj : ∀ c, w (j c) = s.v c) (S : Finset N) : ∃ c : aux_sym_7787, s.v c ≤ 1 ∧ ∀ z ∈ S, 1 ≤ w (j c - z) := by
  obtain ⟨l, h_step_34078, hl⟩ := Nat.exists_infinite_primes (S.card + s.p + 1)
  have h_step_17229 : l ≠ 0 := hl.ne_zero
  haveI : NeZero (l : aux_sym_7787) := ⟨Nat.cast_ne_zero.2 h_step_17229⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot aux_sym_7787 l
  have hunit : ∀ ξ : aux_sym_7787, IsPrimitiveRoot ξ l → s.v (ξ - 1) = 1 := fun ξ hξ => by
    obtain ⟨h1, h2⟩ := (hC s).2.2.2 l ξ hl hξ
    rw [h2 (by omega)] at h1
    exact (pow_eq_one_iff_of_nonneg (zero_le) (by have := hl.two_le; omega)).1 h1
  have hζ1 : s.v ζ = 1 := by
    have h := congrArg s.v hζ.pow_eq_one
    rw [map_pow, map_one] at h
    exact (pow_eq_one_iff_of_nonneg (zero_le) h_step_17229).1 h
  have hsep : ∀ a b, a < b → b < l → s.v (ζ ^ b - ζ ^ a) = 1 := fun a b hab hb => by
    have hcop : Nat.Coprime (b - a) l := Nat.coprime_comm.1
      ((Nat.Prime.coprime_iff_not_dvd hl).2 (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)))
    have h1 := hunit _ (hζ.pow_of_coprime _ hcop)
    rw [show ζ ^ b - ζ ^ a = ζ ^ a * (ζ ^ (b - a) - 1) by
      rw [mul_sub, ← pow_add, Nat.add_sub_cancel' hab.le, mul_one], map_mul, map_pow, hζ1, one_pow, one_mul, h1]
  by_contra hcon
  push_neg at hcon
  have h_step_46044 : ∀ i ∈ Finset.range l, ∃ z ∈ S, w (j (ζ ^ i) - z) < 1 := fun i _ =>
    hcon _ (le_of_eq (by rw [map_pow, hζ1, one_pow]))
  choose! f aux_sym_3593 hf using h_step_46044
  have aux_sym_8036 : ∀ a ∈ Finset.range l, ∀ b ∈ Finset.range l, a < b → f a ≠ f b := by
    intro a ha b hb hab he
    have h1 := hf a ha
    have h2 := hf b hb
    rw [he] at h1
    have hlt : w (j (ζ ^ b) - j (ζ ^ a)) < 1 := by
      have := Valuation.map_sub w (j (ζ ^ b) - f b) (j (ζ ^ a) - f b)
      rw [sub_sub_sub_cancel_right] at this
      exact lt_of_le_of_lt this (max_lt h2 h1)
    rw [← map_sub, hj, hsep a b hab (Finset.mem_range.1 hb)] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨a, ha, b, hb, hab, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (by rw [Finset.card_range]; omega) aux_sym_3593
  rcases lt_or_gt_of_ne hab with h | h
  · exact aux_sym_8036 a ha b hb h heq
  · exact aux_sym_8036 b hb a ha h heq.symm

variable {F : Type} [Field F] [Algebra aux_sym_7787 F] {K₀ : IntermediateField aux_sym_7787 F} {N : Type*} [Field N] [Algebra F N]

theorem alg_hom_eq_lem_288 (σ : F →ₐ[K₀] N) {x : F} (hx : x ∈ K₀) : σ x = algebraMap F N x := by
  have := σ.commutes ⟨x, hx⟩
  rwa [IsScalarTower.algebraMap_apply K₀ F N] at this

theorem aux_lem_347 (σ : F →ₐ[K₀] N) (c : aux_sym_7787) :
    σ (algebraMap aux_sym_7787 F c) = algebraMap F N (algebraMap aux_sym_7787 F c) :=
  alg_hom_eq_lem_288 σ (K₀.algebraMap_mem c)

theorem aux_eq_lem_11104 {s : aux_sym_3292} {v : Valuation F ℝ≥0} {g : ℕ} {T : Fin g → F} (hP : AuxNs3083 s v)
    (hS : auxDef_12956 v T) (hT : ∀ i, T i ∈ K₀) (w : Valuation N ℝ≥0) (hw : ∀ x, w (algebraMap F N x) = v x)
    (σ : F →ₐ[K₀] N) (hσ : ∀ x, v x ≤ 1 → w (σ x - algebraMap F N x) < 1) (x : F) :
    σ x = algebraMap F N x := by
  suffices h : ∀ x, v x ≤ 1 → σ x = algebraMap F N x by
    rcases le_or_gt (v x) 1 with hx | hx
    · exact h x hx
    · have := h x⁻¹ (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ hx.le)
      rwa [map_inv₀, map_inv₀, inv_inj] at this
  intro x hx
  classical
  obtain ⟨K, π, hSK, h_step_27302, aux_sym_5293, h_step_13317, aux_sym_1515⟩ := hP.level (insert x (Finset.univ.image T))
  have hxK : x ∈ K := hSK (by simp)
  have hTK : ∀ i, T i ∈ K := fun i => hSK (by simp)
  have h_step_32579 : Subfield.closure (Set.range T) ≤ K := Subfield.closure_le.2 (by rintro _ ⟨i, rfl⟩; exact hTK i)
  have h_step_21166 : ∀ y ∈ Subfield.closure (Set.range T), σ y = algebraMap F N y := fun y hy =>
    alg_hom_eq_lem_288 σ ((Subfield.closure_le (t := K₀.toSubfield)).2 (by rintro _ ⟨i, rfl⟩; exact hT i) hy)
  have aux_sym_681 : 0 < s.v π := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 aux_sym_5293)
  have hP0 : w (algebraMap F N (algebraMap aux_sym_7787 F π)) = s.v π := by rw [hw, hP.const]
  have key : ∀ k : ℕ, ∀ y ∈ K, v y ≤ 1 → w (σ y - algebraMap F N y) ≤ s.v π ^ k := by
    intro k
    induction k with
    | zero => intro y _ hy; rw [pow_zero]; exact (hσ y hy).le
    | succ k ih =>
      intro y h_step_15471 hy
      obtain ⟨q, hq, h_step_31961, hq'⟩ := hS y hy
      have h_step_6524 : q.map (σ : F →+* N) = q.map (algebraMap F N) := by
        ext i; simp only [coeff_map]; exact h_step_21166 _ (hq i).1
      have e1 : σ (q.eval y) = (q.map (algebraMap F N)).eval (σ y) := by
        rw [← h_step_6524, eval_map]; exact (Polynomial.eval₂_at_apply (p := q) (σ : F →+* N) y).symm
      have e2 : algebraMap F N (q.eval y) = (q.map (algebraMap F N)).eval (algebraMap F N y) := by
        rw [eval_map, eval₂_at_apply]
      have aux_sym_7858 : (q.map (algebraMap F N)).derivative.eval (algebraMap F N y) =
          algebraMap F N (q.derivative.eval y) := by
        rw [derivative_map, eval_map, eval₂_at_apply]
      have hd : w (σ y - algebraMap F N y) < 1 := hσ y hy
      have aux_sym_10464 := eval_le_of_valuation_poly_lem w (q.map (algebraMap F N)) (fun i => by rw [coeff_map, hw]; exact (hq i).2)
        (a := algebraMap F N y) (h := σ y - algebraMap F N y) (by rw [hw]; exact hy) hd.le
      rw [show algebraMap F N y + (σ y - algebraMap F N y) = σ y by ring, aux_sym_7858, ← e1, ← e2] at aux_sym_10464
      have aux_sym_8385 : w (algebraMap F N (q.derivative.eval y) * (σ y - algebraMap F N y)) =
          w (σ y - algebraMap F N y) := by
        rw [map_mul, hw, hq', one_mul]
      rcases eq_or_lt_of_le (zero_le : 0 ≤ w (σ y - algebraMap F N y)) with aux_sym_6653 | aux_sym_6653
      · rw [← aux_sym_6653]; exact zero_le
      have hD : w (σ (q.eval y) - algebraMap F N (q.eval y)) = w (σ y - algebraMap F N y) := by
        have hlt : w (σ (q.eval y) - algebraMap F N (q.eval y) -
            algebraMap F N (q.derivative.eval y) * (σ y - algebraMap F N y)) <
            w (algebraMap F N (q.derivative.eval y) * (σ y - algebraMap F N y)) := by
          rw [aux_sym_8385]
          calc _ ≤ w (σ y - algebraMap F N y) ^ 2 := aux_sym_10464
            _ < w (σ y - algebraMap F N y) := by rw [sq]; exact mul_lt_of_lt_one_left aux_sym_6653 hd
        have := Valuation.map_add_eq_of_lt_left w hlt
        rwa [add_sub_cancel, aux_sym_8385] at this
      have h_step_26473 : q.eval y ∈ K := by
        rw [eval_eq_sum_range]
        exact K.sum_mem fun i _ => K.mul_mem (h_step_32579 (hq i).1) (K.pow_mem h_step_15471 _)
      by_cases aux_sym_2439 : q.eval y = 0
      · rw [aux_sym_2439, map_zero, map_zero, sub_zero, map_zero] at hD; rw [← hD]; exact zero_le
      obtain ⟨n, hn⟩ := aux_sym_1515 _ h_step_26473 aux_sym_2439
      obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
      · rw [zpow_natCast] at hn
        have hm : m ≠ 0 := by rintro rfl; rw [pow_zero] at hn; exact absurd h_step_31961 (by rw [hn]; exact lt_irrefl _)
        set y₁ := q.eval y / algebraMap aux_sym_7787 F π ^ m with h_step_11871
        have hP1 : algebraMap aux_sym_7787 F π ≠ 0 := fun h => by
          have := hP.const π; rw [h, map_zero] at this; exact aux_sym_681.ne this
        have h_step_42171 : y₁ ∈ K := K.div_mem h_step_26473 (K.pow_mem h_step_27302 m)
        have hy₁ : v y₁ ≤ 1 := le_of_eq (by
          rw [h_step_11871, map_div₀, map_pow, hP.const, hn, div_self (pow_ne_zero _ aux_sym_681.ne')])
        have h_step_12378 : q.eval y = algebraMap aux_sym_7787 F π ^ m * y₁ := by
          rw [h_step_11871]; field_simp
        have h_step_41706 : σ (q.eval y) - algebraMap F N (q.eval y) =
            algebraMap F N (algebraMap aux_sym_7787 F π) ^ m * (σ y₁ - algebraMap F N y₁) := by
          rw [h_step_12378, map_mul, map_mul, map_pow, map_pow, aux_lem_347]; ring
        rw [h_step_41706, map_mul, map_pow, hP0] at hD
        calc w (σ y - algebraMap F N y) = s.v π ^ m * w (σ y₁ - algebraMap F N y₁) := hD.symm
          _ ≤ s.v π * s.v π ^ k := mul_le_mul' (pow_le_of_le_one (zero_le) h_step_13317.le hm) (ih y₁ h_step_42171 hy₁)
          _ = s.v π ^ (k + 1) := by ring
      · rw [zpow_neg, zpow_natCast] at hn
        have : 1 ≤ (s.v π ^ m)⁻¹ := (one_le_inv₀ (pow_pos aux_sym_681 m)).2 (pow_le_one₀ (zero_le) h_step_13317.le)
        exact absurd h_step_31961 (not_lt.2 (by rw [hn]; exact this))
  by_contra aux_sym_8036
  have hpos : 0 < w (σ x - algebraMap F N x) := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff _).2 (sub_ne_zero.2 aux_sym_8036))
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hpos h_step_13317
  exact absurd (key k x hxK hx) (not_le.2 hk)

theorem alg_hom_le_of_valuation_nnreal_lem_4 (hC : AuxNs930) {s : aux_sym_3292} {v : Valuation F ℝ≥0}
    (hc : ∀ c, v (algebraMap aux_sym_7787 F c) = s.v c) [Finite (F →ₐ[K₀] N)] (w : Valuation N ℝ≥0)
    (hw : ∀ x, w (algebraMap F N x) = v x) (σ : F →ₐ[K₀] N) {x : F} (hx : v x ≤ 1)
    (h_step_28580 : 1 ≤ w (σ x - algebraMap F N x)) :
    ∃ y : F, (∀ τ : F →ₐ[K₀] N, w (τ y) ≤ 1) ∧ 1 ≤ w (σ y - algebraMap F N y) := by
  classical
  have : Fintype (F →ₐ[K₀] N) := Fintype.ofFinite _
  have hj : ∀ c, w (((algebraMap F N).comp (algebraMap aux_sym_7787 F)) c) = s.v c := fun c => by
    rw [RingHom.comp_apply, hw, hc]
  obtain ⟨a, ha, h_step_54295⟩ := aux_lem_3416 hC s w _ hj (Finset.univ.image fun τ : F →ₐ[K₀] N => τ x)
  simp only [RingHom.comp_apply] at h_step_54295
  have h_step_54248 : ∀ τ : F →ₐ[K₀] N, 1 ≤ w (τ x - algebraMap F N (algebraMap aux_sym_7787 F a)) := fun τ => by
    rw [Valuation.map_sub_swap]; exact h_step_54295 _ (Finset.mem_image_of_mem _ (Finset.mem_univ τ))
  have hB1 : 1 ≤ w (algebraMap F N x - algebraMap F N (algebraMap aux_sym_7787 F a)) :=
    h_step_54248 (IsScalarTower.toAlgHom K₀ F N)
  refine ⟨(x - algebraMap aux_sym_7787 F a)⁻¹, fun τ => ?_, ?_⟩
  · rw [map_inv₀, map_sub τ, aux_lem_347, map_inv₀]
    exact inv_le_one_of_one_le₀ (h_step_54248 τ)
  · have hA := h_step_54248 σ
    have hB : w (algebraMap F N x - algebraMap F N (algebraMap aux_sym_7787 F a)) = 1 :=
      le_antisymm (Valuation.map_sub_le w (by rw [hw]; exact hx) (by rw [hw, hc]; exact ha)) hB1
    have h_step_51935 : 0 < w (σ x - algebraMap F N (algebraMap aux_sym_7787 F a)) := lt_of_lt_of_le one_pos hA
    have h_step_37854 := (Valuation.ne_zero_iff _).1 h_step_51935.ne'
    have hB0 : algebraMap F N x - algebraMap F N (algebraMap aux_sym_7787 F a) ≠ 0 :=
      (Valuation.ne_zero_iff _).1 (by rw [hB]; exact one_ne_zero)
    rw [map_inv₀, map_inv₀, map_sub σ, map_sub (algebraMap F N), aux_lem_347, inv_sub_inv h_step_37854 hB0, map_div₀, map_mul, hB, mul_one,
      le_div_iff₀ h_step_51935, one_mul, sub_sub_sub_cancel_right, Valuation.map_sub_swap w (algebraMap F N x) (σ x)]
    calc w (σ x - algebraMap F N (algebraMap aux_sym_7787 F a))
        = w ((σ x - algebraMap F N x) + (algebraMap F N x - algebraMap F N (algebraMap aux_sym_7787 F a))) := by
          congr 1; ring
      _ ≤ max (w (σ x - algebraMap F N x)) (w (algebraMap F N x - algebraMap F N (algebraMap aux_sym_7787 F a))) :=
          Valuation.map_add w _ _
      _ = w (σ x - algebraMap F N x) := by rw [hB]; exact max_eq_left h_step_28580

theorem alg_hom_le_of_valuation_nnreal_lem_5 (hC : AuxNs930) {s : aux_sym_3292} {v : Valuation F ℝ≥0}
    (hc : ∀ c, v (algebraMap aux_sym_7787 F c) = s.v c) (w : Valuation N ℝ≥0) (hw : ∀ x, w (algebraMap F N x) = v x)
    (hA : ∀ σ : F →ₐ[K₀] N, σ ≠ IsScalarTower.toAlgHom K₀ F N →
      ∃ y : F, (∀ τ : F →ₐ[K₀] N, w (τ y) ≤ 1) ∧ 1 ≤ w (σ y - algebraMap F N y))
    (S : Finset (F →ₐ[K₀] N)) (hS : IsScalarTower.toAlgHom K₀ F N ∉ S) :
    ∃ z : F, (∀ τ : F →ₐ[K₀] N, w (τ z) ≤ 1) ∧ ∀ σ ∈ S, 1 ≤ w (σ z - algebraMap F N z) := by
  classical
  have hj : ∀ c, w (((algebraMap F N).comp (algebraMap aux_sym_7787 F)) c) = s.v c := fun c => by
    rw [RingHom.comp_apply, hw, hc]
  induction S using Finset.induction_on with
  | empty => exact ⟨0, fun τ => by simp, by simp⟩
  | insert σ₀ S h_step_36334 ih =>
    obtain ⟨z, hz, h_step_3067⟩ := ih (fun h => hS (Finset.mem_insert_of_mem h))
    obtain ⟨y, hy, h_step_10138⟩ := hA σ₀ (fun h => hS (by rw [← h]; exact Finset.mem_insert_self _ _))
    obtain ⟨c, hc1, h_step_54295⟩ := aux_lem_3416 hC s w _ hj ((insert σ₀ S).image fun σ : F →ₐ[K₀] N =>
      -((σ z - algebraMap F N z) / (σ y - algebraMap F N y)))
    simp only [RingHom.comp_apply] at h_step_54295
    have hβ : ∀ σ : F →ₐ[K₀] N, w (σ y - algebraMap F N y) ≤ 1 := fun σ =>
      Valuation.map_sub_le w (hy σ) (hy (IsScalarTower.toAlgHom K₀ F N))
    have hjc : w (algebraMap F N (algebraMap aux_sym_7787 F c)) ≤ 1 := by rw [hw, hc]; exact hc1
    refine ⟨z + algebraMap aux_sym_7787 F c * y, fun τ => ?_, fun σ hσ => ?_⟩
    · rw [map_add, map_mul, aux_lem_347]
      exact Valuation.map_add_le w (hz τ) (by rw [map_mul]; exact mul_le_one' hjc (hy τ))
    · have e : σ (z + algebraMap aux_sym_7787 F c * y) - algebraMap F N (z + algebraMap aux_sym_7787 F c * y) =
          (σ z - algebraMap F N z) + algebraMap F N (algebraMap aux_sym_7787 F c) * (σ y - algebraMap F N y) := by
        rw [map_add, map_mul, aux_lem_347, map_add, map_mul]; ring
      rw [e]
      have hf := h_step_54295 _ (Finset.mem_image_of_mem _ hσ)
      rw [sub_neg_eq_add] at hf
      rcases eq_or_lt_of_le (hβ σ) with h1 | h1
      · have h_step_45916 : σ y - algebraMap F N y ≠ 0 := fun h => by rw [h, map_zero] at h1; exact zero_ne_one h1
        rw [show (σ z - algebraMap F N z) + algebraMap F N (algebraMap aux_sym_7787 F c) * (σ y - algebraMap F N y) =
          (σ y - algebraMap F N y) * (algebraMap F N (algebraMap  aux_sym_7787 F c) +
            (σ z - algebraMap F N z) / (σ y - algebraMap F N y))  by field_simp; ring, map_mul, h1, one_mul]
        exact hf
      · have h_step_23319 : σ ∈ S := by
          rcases Finset.mem_insert.1 hσ with rfl | h
          · exact absurd h_step_10138 (not_le.2 h1)
          · exact h
        have hα := h_step_3067 σ h_step_23319
        have hlt : w (algebraMap F N (algebraMap aux_sym_7787 F c) * (σ y - algebraMap F N y)) < w (σ z - algebraMap F N z) :=
          lt_of_le_of_lt (by rw [map_mul]; exact mul_le_of_le_one_left (zero_le) hjc) (lt_of_lt_of_le h1 hα)
        rw [Valuation.map_add_eq_of_lt_left w hlt]
        exact hα

end AuxNs4410

open AuxNs4410 Polynomial IntermediateField in
public theorem aux_lem_15266 : auxDef_776 := by
  intro hV hC F _ _ s v g T hP hB hS
  classical
  haveI : FiniteDimensional (adjoin aux_sym_7787 (Set.range T)) F := hB.2
  haveI : CharZero (adjoin aux_sym_7787 (Set.range T)) :=
    charZero_of_injective_algebraMap (algebraMap aux_sym_7787 (adjoin aux_sym_7787 (Set.range T))).injective
  haveI : Algebra.IsSeparable (adjoin aux_sym_7787 (Set.range T)) F := Algebra.IsAlgebraic.isSeparable_of_perfectField
  obtain ⟨w, hw⟩ := hV F (AlgebraicClosure F) v
  haveI : Fintype (F →ₐ[adjoin aux_sym_7787 (Set.range T)] AlgebraicClosure F) := Fintype.ofFinite _
  have hT : ∀ i, T i ∈ adjoin aux_sym_7787 (Set.range T) := fun i => subset_adjoin _ _ ⟨i, rfl⟩
  have hA : ∀ σ : F →ₐ[adjoin aux_sym_7787 (Set.range T)] AlgebraicClosure F,
      σ ≠ IsScalarTower.toAlgHom (adjoin aux_sym_7787 (Set.range T)) F (AlgebraicClosure F) →
      ∃ y : F, (∀ τ : F →ₐ[adjoin aux_sym_7787 (Set.range T)] AlgebraicClosure F, w (τ y) ≤ 1) ∧
        1 ≤ w (σ y - algebraMap F (AlgebraicClosure F) y) := by
    intro σ hσ
    have : ∃ x, v x ≤ 1 ∧ 1 ≤ w (σ x - algebraMap F (AlgebraicClosure F) x) := by
      by_contra h
      push_neg at h
      exact hσ (AlgHom.ext (aux_eq_lem_11104 hP hS hT w hw σ h))
    obtain ⟨x, hx, h_step_28580⟩ := this
    exact alg_hom_le_of_valuation_nnreal_lem_4 hC hP.const w hw σ hx h_step_28580
  obtain ⟨z, hz, h_step_17063⟩ := alg_hom_le_of_valuation_nnreal_lem_5 hC hP.const w hw hA
    (Finset.univ.erase (IsScalarTower.toAlgHom (adjoin aux_sym_7787 (Set.range T)) F (AlgebraicClosure F))) (by simp)
  have h_step_36357 : ∀ σ : F →ₐ[adjoin aux_sym_7787 (Set.range T)] AlgebraicClosure F,
      σ ≠ IsScalarTower.toAlgHom (adjoin aux_sym_7787 (Set.range T)) F (AlgebraicClosure F) →
      1 ≤ w (σ z - algebraMap F (AlgebraicClosure F) z) := fun σ h => h_step_17063 σ (by simp [h])
  have hsplit : ∀ x : F, ((minpoly (adjoin aux_sym_7787 (Set.range T)) x).map
      (algebraMap (adjoin aux_sym_7787 (Set.range T)) (AlgebraicClosure F))).Splits := fun x => IsAlgClosed.splits _
  have hprim : (adjoin aux_sym_7787 (Set.range T))⟮z⟯ = ⊤ :=
    (Field.primitive_element_iff_algHom_eq_of_eval _ _ hsplit z
      (IsScalarTower.toAlgHom (adjoin aux_sym_7787 (Set.range T)) F (AlgebraicClosure F))).2 fun ψ h => by
      by_contra aux_sym_8036
      have h1 := h_step_36357 ψ (Ne.symm aux_sym_8036)
      have e : ψ z = algebraMap F (AlgebraicClosure F) z := h.symm
      rw [e, sub_self, map_zero] at h1
      exact absurd h1 (by norm_num)
  have hint : IsIntegral (adjoin aux_sym_7787 (Set.range T)) z := IsIntegral.of_finite _ z
  have aux_sym_5102 : ∀ r ∈ (minpoly (adjoin aux_sym_7787 (Set.range T)) z).aroots (AlgebraicClosure F),
      ∃ τ : F →ₐ[adjoin aux_sym_7787 (Set.range T)] AlgebraicClosure F, τ z = r := by
    intro r hr
    have hzu : z ∈ adjoin (adjoin aux_sym_7787 (Set.range T)) (Set.univ : Set F) := subset_adjoin _ _ (Set.mem_univ z)
    obtain ⟨φ, hφ⟩ := exists_algHom_adjoin_of_splits_of_aeval
      (fun s _ => ⟨IsIntegral.of_finite _ s, hsplit s⟩) hzu (mem_aroots'.1 hr).2
    refine ⟨φ.comp ((equivOfEq (adjoin_univ _ F)).trans topEquiv).symm.toAlgHom, ?_⟩
    rw [← hφ]
    rfl
  set p := (minpoly (adjoin aux_sym_7787 (Set.range T)) z).map
    (algebraMap (adjoin aux_sym_7787 (Set.range T)) (AlgebraicClosure F)) with hp
  have aux_sym_6094 : p.Monic := (minpoly.monic hint).map _
  have h_step_11385 : ∀ r ∈ p.roots, w r ≤ 1 := fun r hr => by
    obtain ⟨τ, rfl⟩ := aux_sym_5102 r hr; exact hz τ
  have hcoeff : ∀ i, v (algebraMap (adjoin aux_sym_7787 (Set.range T)) F
      ((minpoly (adjoin aux_sym_7787 (Set.range T)) z).coeff i)) ≤ 1 := by
    intro i
    rw [← hw, ← IsScalarTower.algebraMap_apply, ← coeff_map, ← hp]
    rcases le_or_gt i p.natDegree with hi | hi
    · rw [coeff_eq_esymm_roots_of_splits (hsplit z) hi, aux_sym_6094.leadingCoeff, one_mul, map_mul, map_pow,
        Valuation.map_neg, map_one, one_pow, one_mul]
      have aux_sym_2136 : p.roots.esymm (p.natDegree - i) ∈ w.integer := by
        rw [Multiset.esymm]
        refine Subring.multiset_sum_mem _ _ fun u hu => ?_
        obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 hu
        exact Subring.multiset_prod_mem _ _ fun r hr => (Valuation.mem_integer_iff _ _).2
          (h_step_11385 r (Multiset.mem_of_le (Multiset.mem_powersetCard.1 ht).1 hr))
      exact (Valuation.mem_integer_iff _ _).1 aux_sym_2136
    · rw [coeff_eq_zero_of_natDegree_lt hi, map_zero]; exact zero_le
  have hzr : algebraMap F (AlgebraicClosure F) z ∈ p.roots := by
    rw [mem_roots aux_sym_6094.ne_zero, IsRoot.def, hp, eval_map_algebraMap, aeval_algebraMap_apply, minpoly.aeval,
      map_zero]
  have hnd : p.roots.Nodup :=
    nodup_roots (Polynomial.Separable.map (Algebra.IsSeparable.isSeparable (adjoin aux_sym_7787 (Set.range T)) z))
  have aux_sym_2511 : v (aeval z (derivative (minpoly (adjoin aux_sym_7787 (Set.range T)) z))) = 1 := by
    rw [← hw, ← aeval_algebraMap_apply, ← eval_map_algebraMap, ← derivative_map, ← hp,
      (hsplit z).eval_root_derivative aux_sym_6094 hzr, map_multiset_prod, Multiset.map_map]
    refine Multiset.prod_eq_one fun u hu => ?_
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hu
    obtain ⟨aux_sym_8036, hr'⟩ := hnd.mem_erase_iff.1 hr
    obtain ⟨τ, rfl⟩ := aux_sym_5102 r hr'
    have hτ : τ ≠ IsScalarTower.toAlgHom (adjoin aux_sym_7787 (Set.range T)) F (AlgebraicClosure F) := by
      rintro rfl; exact aux_sym_8036 rfl
    simp only [Function.comp_apply]
    rw [Valuation.map_sub_swap]
    exact le_antisymm (Valuation.map_sub_le w (hz τ) (hz (IsScalarTower.toAlgHom _ F _))) (h_step_36357 τ hτ)
  exact ⟨z, hint, hprim, hcoeff, aux_sym_2511⟩

end aux_sym_5167.aux_sym_6953.Dual
