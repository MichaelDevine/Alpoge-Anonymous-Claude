module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation76

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs288.AuxNs2543
open Polynomial IntermediateField

namespace AuxNs4619

section Gauss

variable {M : Type} [Field M] [CharZero M] (O : ValuationSubring M) {a b : M}

theorem aux_mem_lem_1669 (hb : aux_sym_311 O b) (q : ℚ) : (q : M) ∈ O := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  · have h := hb (C q) (by simpa using hq)
    rw [aeval_C, eq_ratCast] at h
    exact (O.valuation_le_one_iff _).1 h.le

theorem aux_mem_lem_2164 (hb : aux_sym_311 O b) : b ∈ O :=
  (O.valuation_le_one_iff _).1 (by simpa using (hb X X_ne_zero).le)

omit [CharZero M] in
theorem aux_mem_lem_2736 {u : M} (hu : O.valuation u = 1) : u⁻¹ ∈ O :=
  (O.valuation_le_one_iff _).1 (by rw [map_inv₀, hu, inv_one])

omit [CharZero M] in
variable {O} in
theorem aux_lt_lem_680 {x y : M} (hx : O.valuation x < 1) (hy : y ∈ O) :
    O.valuation (x * y) < 1 := by
  rw [map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 hy)) hx

def derivationSubalgebraDef_2 (hb : aux_sym_311 O b) (D : Derivation ℚ M M) : Subalgebra ℚ M where
  carrier := {r | r ∈ O ∧ D r ∈ O}
  mul_mem' {x y} hx hy := ⟨mul_mem hx.1 hy.1, by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx.1 hy.2) (mul_mem hy.1 hx.2)⟩
  add_mem' {x y} hx hy := ⟨add_mem hx.1 hy.1, by rw [map_add]; exact add_mem hx.2 hy.2⟩
  algebraMap_mem' q := by
    refine ⟨?_, ?_⟩
    · simpa using aux_mem_lem_1669 O hb q
    · rw [Derivation.map_algebraMap]
      exact zero_mem O

theorem aux_mem_lem_2049 (T : Subalgebra ℚ M) (ha : a ∈ T) (hb : b ∈ T) (P : ℚ[X][X]) :
    aevalAeval b a P ∈ T := by
  have h : (aevalAeval b a : ℚ[X][X] →ₐ[ℚ] M) = T.val.comp (aevalAeval (⟨b, hb⟩ : T) ⟨a, ha⟩) := by
    apply (aevalAevalEquiv ℚ M).symm.injective
    simp [aevalAevalEquiv_symm_apply]
  rw [h]
  exact (aevalAeval (⟨b, hb⟩ : T) ⟨a, ha⟩ P).2

variable {O}

theorem aux_sym_4199 (ha : O.valuation a < 1) (hb : aux_sym_311 O b) (D : Derivation ℚ M M) (h_step_47264 : D a ∈ O)
    (h_step_46571 : D b ∈ O) (P : ℚ[X][X]) : aevalAeval b a P = 0 ∨ ∃ (t : ℕ) (u : M),
      O.valuation u = 1 ∧ D u ∈ O ∧ aevalAeval b a P = a ^ t * u := by
  have h_step_15612 : a ∈ O := (O.valuation_le_one_iff _).1 ha.le
  have hT : ∀ Q : ℚ[X][X], aevalAeval b a Q ∈ derivationSubalgebraDef_2 O hb D :=
    aux_mem_lem_2049 _ (show a ∈ derivationSubalgebraDef_2 O hb D from ⟨h_step_15612, h_step_47264⟩)
      (show b ∈ derivationSubalgebraDef_2 O hb D from ⟨aux_mem_lem_2164 O hb, h_step_46571⟩)
  induction P using Polynomial.recOnHorner with
  | M0 => exact Or.inl (map_zero _)
  | MC p c hp0 hc _ =>
    refine Or.inr ⟨0, _, ?_, (hT _).2, by rw [pow_zero, one_mul]⟩
    have hX : p = X * divX p := by simpa [hp0] using (X_mul_divX_add p).symm
    have hlt : O.valuation (aevalAeval b a p) < 1 := by
      rw [hX, map_mul]
      simpa using aux_lt_lem_680 ha (hT (divX p)).1
    rw [map_add, aevalAeval_C, Valuation.map_add_eq_of_lt_right]
    · exact hb c hc
    · rwa [hb c hc]
  | MX p _ ih =>
    rcases ih with h | ⟨t, u, hu, h_step_32482, h⟩
    · exact Or.inl (by rw [map_mul, h, zero_mul])
    · exact Or.inr ⟨t + 1, u, hu, h_step_32482, by rw [map_mul, h]; simp; ring⟩

theorem eq_of_derivation_lem_484 (D : Derivation ℚ M M) (ha0 : a ≠ 0) (t : ℕ) {u : M} (hu : u ≠ 0) :
    D (a ^ t * u) / (a ^ t * u) = t * (D a / a) + D u / u := by
  have aux_sym_5406 : ∀ n : ℕ, D (a ^ n) = n * a ^ n * (D a / a) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Derivation.leibniz, ih, smul_eq_mul, smul_eq_mul]
      field_simp
      push_cast
      ring
  rw [Derivation.leibniz, aux_sym_5406, smul_eq_mul, smul_eq_mul]
  field_simp
  ring

theorem aux_lem_11172 (ha : O.valuation a < 1) (ha0 : a ≠ 0) (hb : aux_sym_311 O b) (D : Derivation ℚ M M)
    (h_step_47264 : D a / a ∈ O) (h_step_46571 : D b ∈ O) : ∀ g ∈ ℚ⟮a, b⟯, D g / g ∈ O := by
  have h_step_15612 : a ∈ O := (O.valuation_le_one_iff _).1 ha.le
  have h_step_7281 : D a ∈ O := by simpa [ha0] using mul_mem h_step_47264 h_step_15612
  have aux_sym_8159 : ∀ r ∈ Algebra.adjoin ℚ {a, b}, r = 0 ∨ D r / r ∈ O := by
    intro r hr
    obtain ⟨P, rfl⟩ : ∃ P : ℚ[X][X], aevalAeval b a P = r := by
      have hle : Algebra.adjoin ℚ {a, b} ≤ (aevalAeval b a : ℚ[X][X] →ₐ[ℚ] M).range := by
        rw [Algebra.adjoin_le_iff]
        rintro x (rfl | rfl)
        exacts [⟨X, by simp⟩, ⟨C X, by simp⟩]
      exact hle hr
    rcases aux_sym_4199 ha hb D h_step_7281 h_step_46571 P with h | ⟨t, u, hu, h_step_32482, h⟩
    · exact Or.inl h
    · right
      have hu0 : u ≠ 0 := by rintro rfl; simp at hu
      rw [h, eq_of_derivation_lem_484 D ha0 t hu0, div_eq_mul_inv (D u)]
      exact add_mem (mul_mem (natCast_mem O t) h_step_47264) (mul_mem h_step_32482 (aux_mem_lem_2736 O hu))
  intro g hg
  obtain ⟨r, hr, s, hs, rfl⟩ := mem_adjoin_iff_div.1 hg
  rcases eq_or_ne r 0 with hr0 | hr0
  · simp [hr0]
  rcases eq_or_ne s 0 with hs0 | hs0
  · simp [hs0]
  have h1 := (aux_sym_8159 r hr).resolve_left hr0
  have h2 := (aux_sym_8159 s hs).resolve_left hs0
  have hq : D (r / s) / (r / s) = D r / r - D s / s := by
    rw [Derivation.leibniz_div]
    simp only [smul_eq_mul]
    field_simp
  rw [hq]
  exact sub_mem h1 h2

end Gauss

section Jacobian

variable {M : Type} [Field M] [CharZero M] {a b : M}

theorem eq_zero_of_derivation_lem_9 (D : Derivation ℚ M M) (h_step_47264 : D a = 0) (h_step_46571 : D b = 0) :
    ∀ g ∈ ℚ⟮a, b⟯, D g = 0 := by
  have aux_sym_8159 : ∀ r ∈ Algebra.adjoin ℚ {a, b}, D r = 0 := by
    intro r hr
    induction hr using Algebra.adjoin_induction with
    | mem x hx => rcases hx with rfl | rfl; exacts [h_step_47264, h_step_46571]
    | algebraMap q => exact D.map_algebraMap q
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | mul x y _ _ hx hy => rw [Derivation.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
  intro g hg
  obtain ⟨r, hr, s, hs, rfl⟩ := mem_adjoin_iff_div.1 hg
  rw [Derivation.leibniz_div, aux_sym_8159 r hr, aux_sym_8159 s hs]
  simp

theorem aux_eq_zero_lem_433 (halg : ∀ w : M, IsAlgebraic ℚ⟮a, b⟯ w) (D : Derivation ℚ M M)
    (h_step_47264 : D a = 0) (h_step_46571 : D b = 0) (w : M) : D w = 0 := by
  have hint := (halg w).isIntegral
  have hsep : (minpoly ℚ⟮a, b⟯ w).Separable := (minpoly.irreducible hint).separable
  have h0 : (D.compAlgebraMap ℚ⟮a, b⟯).mapCoeffs (minpoly ℚ⟮a, b⟯ w) = 0 := by
    ext i
    simp [eq_zero_of_derivation_lem_9 D h_step_47264 h_step_46571 _ (coeff (minpoly ℚ⟮a, b⟯ w) i).2]
  have h := D.apply_aeval_eq w (minpoly ℚ⟮a, b⟯ w)
  rw [minpoly.aeval, map_zero, h0] at h
  simp only [map_zero, zero_add, smul_eq_mul] at h
  exact (mul_eq_zero.1 h.symm).resolve_left (hsep.aeval_derivative_ne_zero (minpoly.aeval _ w))

theorem aux_sym_3190 (P : AuxNs1909 M) (halg : ∀ w : M, IsAlgebraic ℚ⟮a, b⟯ w) : P.aux_sym_211 a b ≠ 0 := by
  intro aux_sym_5952
  unfold AuxNs1909.aux_sym_211 at aux_sym_5952
  obtain ⟨h1x, h_step_25047, h_step_53569, h_step_49017⟩ := P.dual
  have hE := aux_eq_zero_lem_433 halg (P.D₂ b • P.D₁ - P.D₁ b • P.D₂)
    (by simp only [Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul]; linear_combination aux_sym_5952)
    (by simp only [Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul]; ring)
  have hb1 : P.D₁ b = 0 := by simpa [h_step_25047, h_step_49017] using hE P.y
  have hb2 : P.D₂ b = 0 := by simpa [h1x, h_step_53569] using hE P.x
  have hF := aux_eq_zero_lem_433 halg (P.D₂ a • P.D₁ - P.D₁ a • P.D₂)
    (by simp only [Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul]; ring)
    (by simp [hb1, hb2])
  have aux_sym_4153 : P.D₁ a = 0 := by simpa [h_step_25047, h_step_49017] using hF P.y
  have h := aux_eq_zero_lem_433 halg P.D₁ aux_sym_4153 hb1 P.x
  rw [h1x] at h
  exact one_ne_zero h

def derivationDef_23 (P : AuxNs1909 M) (a b : M) : Derivation ℚ M M :=
  (a / P.aux_sym_211 a b) • (P.D₂ b • P.D₁ - P.D₁ b • P.D₂)

def aux_decl_1009 (P : AuxNs1909 M) (a b : M) : Derivation ℚ M M :=
  (P.aux_sym_211 a b)⁻¹ • (P.D₁ a • P.D₂ - P.D₂ a • P.D₁)

theorem aux_eq_lem_2553 (P : AuxNs1909 M) (w : M) :
    derivationDef_23 P a b w = a / P.aux_sym_211 a b * (P.D₂ b * P.D₁ w - P.D₁ b * P.D₂ w) := by
  simp [derivationDef_23]

theorem aux_eq_lem_1657 (P : AuxNs1909 M) (w : M) :
    aux_decl_1009 P a b w = (P.aux_sym_211 a b)⁻¹ * (P.D₁ a * P.D₂ w - P.D₂ a * P.D₁ w) := by
  simp [aux_decl_1009]

theorem aux_eq_lem_3260 (P : AuxNs1909 M) (ha : a ≠ 0) (aux_sym_5952 : P.aux_sym_211 a b ≠ 0) (s t : M) :
    P.aux_sym_211 s t / (s * t) = P.aux_sym_211 a b / a * (derivationDef_23 P a b s / s * (aux_decl_1009 P a b t / t) -
      aux_decl_1009 P a b s / s * (derivationDef_23 P a b t / t)) := by
  rcases eq_or_ne s 0 with rfl | hs
  · simp
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  rw [aux_eq_lem_2553, aux_eq_lem_2553, aux_eq_lem_1657, aux_eq_lem_1657]
  unfold AuxNs1909.aux_sym_211 at aux_sym_5952 ⊢
  field_simp
  ring

end Jacobian

theorem alg_hom_lem_24 {K : Type} [Field K] [CharZero K] {π z : K}
    (h : ∀ w : K, IsAlgebraic ℚ⟮π, z⟯ w) (w : AlgebraicClosure K) :
    IsAlgebraic ℚ⟮algebraMap K (AlgebraicClosure K) π, algebraMap K (AlgebraicClosure K) z⟯ w := by
  have : Algebra.IsAlgebraic ℚ⟮π, z⟯ K := ⟨h⟩
  have : Algebra.IsAlgebraic ℚ⟮π, z⟯ (AlgebraicClosure K) := .trans ℚ⟮π, z⟯ K _
  let φ := IsScalarTower.toAlgHom ℚ K (AlgebraicClosure K)
  have aux_sym_5060 : ℚ⟮π, z⟯.map φ =
      ℚ⟮algebraMap K (AlgebraicClosure K) π, algebraMap K (AlgebraicClosure K) z⟯ := by
    rw [adjoin_map, Set.image_pair]
    rfl
  rw [← aux_sym_5060]
  obtain ⟨p, hp0, h_step_38512⟩ := Algebra.IsAlgebraic.isAlgebraic (R := ℚ⟮π, z⟯) w
  let e := equivMap ℚ⟮π, z⟯ φ
  refine ⟨p.map (e : ℚ⟮π, z⟯ →+* ℚ⟮π, z⟯.map φ), (Polynomial.map_ne_zero_iff e.injective).2 hp0, ?_⟩
  rw [aeval_def, eval₂_map]
  rw [aeval_def] at h_step_38512
  convert h_step_38512 using 2
  ext c
  simp [e, φ, IsScalarTower.algebraMap_apply ℚ⟮π, z⟯ K (AlgebraicClosure K)]

end AuxNs4619

open AuxNs4619 in
theorem aux_sym_5633 : AuxNs4619 := by
  intro hLog h_step_51950 h_step_32912 K _ _ P O hfin aux_sym_2075
  obtain ⟨hO, z, hz⟩ := aux_sym_2075
  obtain ⟨π, aux_sym_5293, h_step_13317, h_step_14249, halg⟩ := h_step_32912 K P O z hfin hO hz
  obtain ⟨P', O', hx, hy, hcomap, hD⟩ := h_step_51950 K P O
  have hle : ∀ w, O'.valuation (algebraMap K _ w) ≤ 1 ↔ O.valuation w ≤ 1 := by
    intro w
    rw [ValuationSubring.valuation_le_one_iff, ValuationSubring.valuation_le_one_iff, ← hcomap]
    rfl
  have hequiv : (O'.valuation.comap (algebraMap K (AlgebraicClosure K))).IsEquiv O.valuation :=
    Valuation.isEquiv_iff_val_le_one.2 fun {w} => hle w
  have hlt : ∀ w, O'.valuation (algebraMap K _ w) < 1 ↔ O.valuation w < 1 := fun w =>
    Valuation.isEquiv_iff_val_lt_one.1 hequiv
  have heq : ∀ w, O'.valuation (algebraMap K _ w) = 1 ↔ O.valuation w = 1 := fun w =>
    Valuation.isEquiv_iff_val_eq_one.1 hequiv
  have h_step_31574 : aux_sym_311 O' (algebraMap K (AlgebraicClosure K) z) := fun p hp => by
    rw [aeval_algebraMap_apply, heq]
    exact hz p hp
  have h_step_3578 : O'.valuation (algebraMap K (AlgebraicClosure K) π) < 1 := (hlt π).2 h_step_13317
  have h_step_49412 : algebraMap K (AlgebraicClosure K) π ≠ 0 := (_root_.map_ne_zero _).2 aux_sym_5293
  have h_step_3772 := alg_hom_lem_24 halg
  have h_step_4656 : ∀ u v, P'.aux_sym_211 (algebraMap K _ u) (algebraMap K _ v) = algebraMap K _ (P.aux_sym_211 u v) := by
    intro u v
    simp only [AuxNs1909.aux_sym_211, (hD _).1, (hD _).2, map_sub, map_mul]
  have hJ' := aux_sym_3190 P' h_step_3772
  have aux_sym_5952 : P.aux_sym_211 π z ≠ 0 := fun h => hJ' (by rw [h_step_4656, h, map_zero])
  refine ⟨π, (O.valuation_le_one_iff _).1 h_step_13317.le, z, aux_mem_lem_2164 O hz, P', O', hx, hy, hcomap, ?_⟩
  rintro φ ⟨n, c, u, v, hc, hφ⟩
  set a := algebraMap K (AlgebraicClosure K) π with ha
  set b := algebraMap K (AlgebraicClosure K) z with hb
  have hA : ∀ g ∈ ℚ⟮a, b⟯, derivationDef_23 P' a b g / g ∈ O' := by
    refine aux_lem_11172 h_step_3578 h_step_49412 h_step_31574 _ ?_ ?_
    · rw [aux_eq_lem_2553, show P'.D₂ b * P'.D₁ a - P'.D₁ b * P'.D₂ a = P'.aux_sym_211 a b by
        unfold AuxNs1909.aux_sym_211; ring, div_mul_cancel₀ _ hJ', div_self h_step_49412]
      exact one_mem O'
    · rw [aux_eq_lem_2553, show P'.D₂ b * P'.D₁ b - P'.D₁ b * P'.D₂ b = 0 by ring, mul_zero]
      exact zero_mem O'
  have hB : ∀ g ∈ ℚ⟮a, b⟯, aux_decl_1009 P' a b g / g ∈ O' := by
    refine aux_lem_11172 h_step_3578 h_step_49412 h_step_31574 _ ?_ ?_
    · rw [aux_eq_lem_1657, show P'.D₁ a * P'.D₂ a - P'.D₂ a * P'.D₁ a = 0 by ring, mul_zero,
        zero_div]
      exact zero_mem O'
    · rw [aux_eq_lem_1657, show P'.D₁ a * P'.D₂ b - P'.D₂ a * P'.D₁ b = P'.aux_sym_211 a b by rfl,
        inv_mul_cancel₀ hJ']
      exact one_mem O'
  have h1 : ∀ s, derivationDef_23 P' a b s / s ∈ O' := fun s =>
    hLog _ O' ℚ⟮a, b⟯ _ (aux_mem_lem_1669 O' h_step_31574) hA s (h_step_3772 s)
  have h2 : ∀ s, aux_decl_1009 P' a b s / s ∈ O' := fun s =>
    hLog _ O' ℚ⟮a, b⟯ _ (aux_mem_lem_1669 O' h_step_31574) hB s (h_step_3772 s)
  set m := ∑ i, c i * (derivationDef_23 P' a b (u i) / u i * (aux_decl_1009 P' a b (v i) / v i) -
    aux_decl_1009 P' a b (u i) / u i * (derivationDef_23 P' a b (v i) / v i)) with hm
  have h_step_32964 : algebraMap K _ φ = P'.aux_sym_211 a b / a * m := by
    rw [hφ, hm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [aux_eq_lem_3260 P' h_step_49412 hJ']
    ring
  have h_step_27897 : O'.valuation m < 1 := Valuation.map_sum_lt _ one_ne_zero fun i _ =>
    aux_lt_lem_680 (hc i) (sub_mem (mul_mem (h1 _) (h2 _)) (mul_mem (h2 _) (h1 _)))
  have hm' : algebraMap K _ (φ * π / P.aux_sym_211 π z) = m := by
    rw [map_div₀, map_mul, ← h_step_4656, ← ha, ← hb, h_step_32964]
    field_simp
  have h_step_41736 : O.valuation (φ * π / P.aux_sym_211 π z) < 1 := (hlt _).1 (hm' ▸ h_step_27897)
  have hc' := h_step_14249 _ h_step_41736
  refine ⟨φ / P.aux_sym_211 π z, ?_, (div_mul_cancel₀ φ aux_sym_5952).symm⟩
  rwa [show φ * π / P.aux_sym_211 π z / π = φ / P.aux_sym_211 π z by field_simp] at hc'

end aux_sym_5167.AuxNs288.AuxNs2543
