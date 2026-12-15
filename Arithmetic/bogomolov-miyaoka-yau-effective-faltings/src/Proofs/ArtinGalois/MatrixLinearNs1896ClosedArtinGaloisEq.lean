import Proofs.ArtinGalois.MatrixLinearNs1896NormMatrixLinearEq
import Proofs.ArtinGalois.MatrixLinearNs1896SubadditiveTensorNorm

noncomputable section

namespace Arithmetic2.Parshin.MatrixLinearNs1896

open Module CoreArithmeticNs3662 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace ArtinGaloisClosedNs

variable {L Ω K F : Type} [Field L] [Field Ω] [Field K] [Field F] [Algebra L Ω] [Algebra Ω K]
  [Algebra Ω F] [Algebra F K]

variable (L Ω F) in
def P (D : ArtinGaloisNs28 K) : Prop :=
  ∃ (l : List F) (R : Finset F), PolynomialRingsNs910 Ω l ∧ ArtinGaloisMemNs R ∧ CombinatoricsGraphNs772 L Ω (artinGaloisDef_1180 K l) (D + core_arithmetic_eq_lem_154 K R)

theorem artin_galois_eq_lem_9530 {S T : Finset F} (h : ArtinGaloisMemNs S) : ArtinGaloisMemNs (S ∪ T) :=
  let ⟨s, hs, h0⟩ := h
  ⟨s, Finset.mem_union_left _ hs, h0⟩

theorem artin_galois_eq_lem_4888 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {a b c : Γ} (h1 : a ≤ b)
    (h2 : b ≤ c) :
    max (max a b) c * max (max (a * b) (b * c)) (c * a) = max a b * max b c * max c a := by
  have e1 : max a b = b := max_eq_right h1
  have e2 : max b c = c := max_eq_right h2
  have matrix_linear_eq_lem_9940 : max c a = c := max_eq_left (h1.trans h2)
  have matrix_linear_eq_lem_662 : max (a * b) (b * c) = b * c :=
    max_eq_right (by rw [mul_comm b c]; exact mul_le_mul_left (h1.trans h2) b)
  have matrix_linear_eq_lem_8308 : max (b * c) (c * a) = b * c :=
    max_eq_left (by rw [mul_comm b c]; exact mul_le_mul_right h1 c)
  rw [e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662, matrix_linear_eq_lem_8308]
  exact mul_comm _ _

theorem det_eq_lem_342 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (x y z : Γ) :
    max (max x y) z * max (max (x * y) (y * z)) (z * x) = max x y * max y z * max z x := by
  rcases le_total x y with h1 | h1 <;> rcases le_total y z with h2 | h2 <;>
    rcases le_total x z with h3 | h3
  all_goals first
    | exact artin_galois_eq_lem_4888 (a := x) (b := y) (c := z) (by assumption) (by assumption)
    | (have h := artin_galois_eq_lem_4888 (a := x) (b := z) (c := y) (by assumption) (by assumption)
       convert h using 1 <;> ac_rfl)
    | (have h := artin_galois_eq_lem_4888 (a := y) (b := x) (c := z) (by assumption) (by assumption)
       convert h using 1 <;> ac_rfl)
    | (have h := artin_galois_eq_lem_4888 (a := y) (b := z) (c := x) (by assumption) (by assumption)
       convert h using 1 <;> ac_rfl)
    | (have h := artin_galois_eq_lem_4888 (a := z) (b := x) (c := y) (by assumption) (by assumption)
       convert h using 1 <;> ac_rfl)
    | (have h := artin_galois_eq_lem_4888 (a := z) (b := y) (c := x) (by assumption) (by assumption)
       convert h using 1 <;> ac_rfl)

theorem SurjStruct4 (V : ValuationSubring K) (X Y : K) (e : Y = X - 1) :
    max (V.valuation X) (V.valuation Y) = max 1 (V.valuation X) := by
  subst e
  apply le_antisymm
  · refine max_le (le_max_right _ _) ?_
    have := V.valuation.map_sub X 1
    rw [map_one] at this
    exact this.trans (max_comm _ _).le
  · refine max_le ?_ (le_max_left _ _)
    have := V.valuation.map_sub X (X - 1)
    rwa [sub_sub_cancel, map_one] at this

theorem val_eq_lem_154 (V : ValuationSubring K) (X Y : K) (e : Y = X - 1) :
    max 1 (V.valuation Y) = max 1 (V.valuation X) := by
  subst e
  apply le_antisymm
  · refine max_le (le_max_left _ _) ?_
    have := V.valuation.map_sub X 1
    rw [map_one] at this
    exact this.trans (max_comm _ _).le
  · refine max_le (le_max_left _ _) ?_
    have := V.valuation.map_add (X - 1) 1
    rw [sub_add_cancel, map_one] at this
    exact this.trans (max_comm _ _).le

section Closed

variable [IsAlgClosed K]

theorem P.congr {D D' : ArtinGaloisNs28 K} (h : P L Ω F D) (e : CombinatoricsGraphNs772 L Ω D D') : P L Ω F D' := by
  obtain ⟨l, R, hl, hR, hs⟩ := h
  exact ⟨l, R, hl, hR, fun V hV => by rw [hs V hV, core_arithmetic_le_lem_6606, core_arithmetic_le_lem_6606, e V hV]⟩

theorem P.add {D D' : ArtinGaloisNs28 K} (h : P L Ω F D) (h' : P L Ω F D') : P L Ω F (D + D') := by
  obtain ⟨l, R, hl, hR, hs⟩ := h
  obtain ⟨l', R', hl', hR', hs'⟩ := h'
  refine ⟨l ++ l', R * R', fun u hu => ?_, hR.mul hR', fun V hV => ?_⟩
  · rcases List.mem_append.mp hu with hu | hu
    exacts [hl u hu, hl' u hu]
  · rw [artin_galois_eq_lem_8302, core_arithmetic_le_lem_6606, hs V hV, hs' V hV, core_arithmetic_le_lem_6606, core_arithmetic_le_lem_6606, core_arithmetic_le_lem_6606, core_arithmetic_le_lem_6606,
      artin_galois_eq_lem_6750 hR hR']
    exact mul_mul_mul_comm _ _ _ _

theorem P.witt_subspace_le_lem_306 {D : ArtinGaloisNs28 K} {S : Finset F} (hS : ArtinGaloisMemNs S) (h : P L Ω F (D + core_arithmetic_eq_lem_154 K S)) :
    P L Ω F D := by
  obtain ⟨l, R, hl, hR, hs⟩ := h
  refine ⟨l, S * R, hl, hS.mul hR, fun V hV => ?_⟩
  rw [hs V hV, core_arithmetic_le_lem_6606, core_arithmetic_le_lem_6606, core_arithmetic_le_lem_6606, artin_galois_eq_lem_6750 hS hR, mul_assoc]

theorem P.mvpoly_poly_eq_lem_20 : P L Ω F (0 : ArtinGaloisNs28 K) :=
  ⟨[], 1, fun u hu => by simp at hu, artin_galois_eq_lem_6482, fun V _ => by
    rw [artin_galois_eq_zero_lem_518, zero_add, artin_galois_eq_lem_4268, artin_galois_eq_lem_4722]⟩

theorem P.convexMeasureDef_234 {u : F} (hu : PolynomialRingsNs910 Ω [u]) : P L Ω F (core_arithmetic_eq_lem_154 K {1, u}) :=
  ⟨[u], 1, hu, artin_galois_eq_lem_6482, fun V _ => by
    rw [artin_galois_eq_lem_5406, artin_galois_eq_zero_lem_518, add_zero, core_arithmetic_le_lem_6606, artin_galois_eq_lem_4722, mul_one]⟩

theorem P.matrix_linear_eq_lem_138 {a : F} (ha : a ≠ 0) : P L Ω F (core_arithmetic_eq_lem_154 K {a}) :=
  ⟨[], {a⁻¹}, fun u hu => by simp at hu, ⟨a⁻¹, by simp, inv_ne_zero ha⟩, fun V _ => by
    rw [artin_galois_eq_zero_lem_518, artin_galois_eq_lem_4268, core_arithmetic_le_lem_6606, val_eq_lem_230 (S := {a}) ⟨a, by simp, ha⟩,
      val_eq_lem_230 (S := {a⁻¹}) ⟨a⁻¹, by simp, inv_ne_zero ha⟩]
    simp [map_inv₀, ha]⟩

theorem artin_galois_eq_lem_962 {S T : Finset F} (h : ArtinGaloisMemNs S) (h' : ArtinGaloisMemNs T) (V : ValuationSubring K) :
    matrix_linear_le_lem_4 (core_arithmetic_eq_lem_154 K (S ∪ T)) V = max (matrix_linear_le_lem_4 (core_arithmetic_eq_lem_154 K S) V) (matrix_linear_le_lem_4 (core_arithmetic_eq_lem_154 K T) V) := by
  rw [val_eq_lem_230 (artin_galois_eq_lem_9530 h), val_eq_lem_230 h, val_eq_lem_230 h', Finset.sup_union]

theorem artin_galois_prop_lem_3068 {a b : F} (ha : a ≠ 0) :
    CombinatoricsGraphNs772 L Ω (core_arithmetic_eq_lem_154 K {a, b}) (core_arithmetic_eq_lem_154 K {a} + core_arithmetic_eq_lem_154 K {1, b / a}) := fun V _ => by
  have core_arithmetic_eq_lem_15176 : V.valuation (algebraMap F K a) ≠ 0 := by simp [ha]
  rw [core_arithmetic_le_lem_6606, val_eq_lem_262, val_eq_lem_230 (S := {a, b}) ⟨a, by simp, ha⟩, val_eq_lem_230 (S := {a}) ⟨a, by simp, ha⟩]
  simp only [Finset.sup_insert, Finset.sup_singleton, map_div₀]
  rw [mul_max, mul_one, mul_div_cancel₀ _ core_arithmetic_eq_lem_15176]

theorem artin_galois_prop_lem_2766 {A B C : Finset F} (hA : ArtinGaloisMemNs A) (hB : ArtinGaloisMemNs B) (hC : ArtinGaloisMemNs C) :
    CombinatoricsGraphNs772 L Ω (core_arithmetic_eq_lem_154 K (A ∪ B ∪ C) + core_arithmetic_eq_lem_154 K (A * B ∪ B * C ∪ C * A))
      (core_arithmetic_eq_lem_154 K (A ∪ B) + core_arithmetic_eq_lem_154 K (B ∪ C) + core_arithmetic_eq_lem_154 K (C ∪ A)) := fun V _ => by
  rw [core_arithmetic_le_lem_6606, core_arithmetic_le_lem_6606, core_arithmetic_le_lem_6606, artin_galois_eq_lem_962 (artin_galois_eq_lem_9530 hA) hC, artin_galois_eq_lem_962 hA hB,
    artin_galois_eq_lem_962 (artin_galois_eq_lem_9530 (hA.mul hB)) (hC.mul hA), artin_galois_eq_lem_962 (hA.mul hB) (hB.mul hC),
    artin_galois_eq_lem_962 hB hC, artin_galois_eq_lem_962 hC hA, artin_galois_eq_lem_6750 hA hB, artin_galois_eq_lem_6750 hB hC, artin_galois_eq_lem_6750 hC hA]
  exact det_eq_lem_342 _ _ _

theorem Q : ∀ T : Finset F, 0 ∉ T → T.Nonempty →
    (∀ a ∈ T, ∀ b ∈ T, a ≠ b → P L Ω F (core_arithmetic_eq_lem_154 K {1, b / a})) → P L Ω F (core_arithmetic_eq_lem_154 K T) := by
  intro T
  induction T using Finset.strongInduction with
  | H T ih =>
  intro h0 coeff_ne_zero_of_val_lem H
  have sub : ∀ S ⊂ T, S.Nonempty → P L Ω F (core_arithmetic_eq_lem_154 K S) := fun S hS hSn =>
    ih S hS (fun h => h0 (hS.subset h)) hSn
      (fun a ha b hb hab => H a (hS.subset ha) b (hS.subset hb) hab)
  obtain ⟨a, ha⟩ := coeff_ne_zero_of_val_lem
  have ha0 : a ≠ 0 := fun e => h0 (e ▸ ha)
  by_cases h1 : T.erase a = ∅
  · have hT : T = {a} := by
      ext z
      simp only [Finset.mem_singleton]
      constructor
      · intro hz
        by_contra hza
        have : z ∈ T.erase a := Finset.mem_erase.mpr ⟨hza, hz⟩
        rw [h1] at this
        simp at this
      · rintro rfl
        exact ha
    rw [hT]
    exact P.matrix_linear_eq_lem_138 ha0
  obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr h1
  have hba : b ≠ a := Finset.ne_of_mem_erase hb
  have h_step_hyp_6868 : b ∈ T := Finset.mem_of_mem_erase hb
  have polynomial_rings_eq_lem_496 : b ≠ 0 := fun e => h0 (e ▸ h_step_hyp_6868)
  by_cases h2 : (T.erase a).erase b = ∅
  · have hT : T = {a, b} := by
      ext z
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hz
        by_contra hz'
        push Not at hz'
        have : z ∈ (T.erase a).erase b :=
          Finset.mem_erase.mpr ⟨hz'.2, Finset.mem_erase.mpr ⟨hz'.1, hz⟩⟩
        rw [h2] at this
        simp at this
      · rintro (rfl | rfl)
        exacts [ha, h_step_hyp_6868]
    rw [hT]
    exact ((P.matrix_linear_eq_lem_138 ha0).add (H a ha b h_step_hyp_6868 hba.symm)).congr
      fun V hV => (artin_galois_prop_lem_3068 ha0 V hV).symm
  obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.mpr h2
  have hcb : c ≠ b := Finset.ne_of_mem_erase hc
  have hca : c ≠ a := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc)
  have h_card_hyp_30 : c ∈ T := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc)
  set C := (T.erase a).erase b with hC
  have hsub : C ⊆ T := fun z hz => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)
  have hT : T = {a} ∪ {b} ∪ C := by
    ext z
    simp only [Finset.mem_union, Finset.mem_singleton, hC, Finset.mem_erase]
    constructor
    · intro hz
      by_cases hza : z = a
      · exact Or.inl (Or.inl hza)
      by_cases hzb : z = b
      · exact Or.inl (Or.inr hzb)
      exact Or.inr ⟨hzb, hza, hz⟩
    · rintro ((rfl | rfl) | ⟨-, -, hz⟩)
      exacts [ha, h_step_hyp_6868, hz]
  have norm_le_lem : ArtinGaloisMemNs ({a} : Finset F) := ⟨a, by simp, ha0⟩
  have matrix_linear_le_lem_1332 : ArtinGaloisMemNs ({b} : Finset F) := ⟨b, by simp, polynomial_rings_eq_lem_496⟩
  have matrix_linear_le_lem_2276 : ArtinGaloisMemNs C := ⟨c, hc, fun e => h0 (e ▸ h_card_hyp_30)⟩
  have s1 : {a} ∪ {b} ⊂ T := by
    refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨c, h_card_hyp_30, ?_⟩
    · intro z hz
      simp only [Finset.mem_union, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      exacts [ha, h_step_hyp_6868]
    · simp [hca, hcb]
  have s2 : {b} ∪ C ⊂ T := by
    refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨a, ha, ?_⟩
    · intro z hz
      rcases Finset.mem_union.mp hz with hz | hz
      · rw [Finset.mem_singleton.mp hz]; exact h_step_hyp_6868
      · exact hsub hz
    · simp [hC, hba.symm]
  have witt_subspace_eq_lem_2272 : C ∪ {a} ⊂ T := by
    refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨b, h_step_hyp_6868, ?_⟩
    · intro z hz
      rcases Finset.mem_union.mp hz with hz | hz
      · exact hsub hz
      · rw [Finset.mem_singleton.mp hz]; exact ha
    · simp [hC, hba]
  have PolynomialRingsNs244 := sub _ s1 ⟨a, by simp⟩
  have BinaryPolynomial := sub _ s2 ⟨b, by simp⟩
  have MatrixLinearNs1854 := sub _ witt_subspace_eq_lem_2272 ⟨a, by simp⟩
  have e := artin_galois_prop_lem_2766 (K := K) (L := L) (Ω := Ω) norm_le_lem matrix_linear_le_lem_1332 matrix_linear_le_lem_2276
  rw [← hT] at e
  exact P.witt_subspace_le_lem_306 (artin_galois_eq_lem_9530 (artin_galois_eq_lem_9530 (norm_le_lem.mul matrix_linear_le_lem_1332))) (((PolynomialRingsNs244.add BinaryPolynomial).add MatrixLinearNs1854).congr
    fun V hV => (e V hV).symm)

end Closed

section CoreArithmeticNs2430

variable {y : F}

theorem combinatorics_graph_eventually_lem_42 (hy : PolynomialRingsNs910 Ω [y]) {α β : Ω} (hα : α ≠ 0) :
    algebraMap Ω F α * y + algebraMap Ω F β ≠ 0 := by
  intro h
  have hα' : algebraMap Ω F α ≠ 0 := (map_ne_zero _).mpr hα
  apply hy y (List.mem_singleton_self y) (-β / α)
  rw [map_div₀, map_neg, eq_div_iff hα']
  linear_combination h

theorem artin_galois_eq_zero_of_mvpoly_poly_lem_20 (hy : PolynomialRingsNs910 Ω [y]) {α β γ δ : Ω} (hα : α ≠ 0) (hd : α * δ - β * γ ≠ 0) :
    PolynomialRingsNs910 Ω [(algebraMap Ω F γ * y + algebraMap Ω F δ) /
      (algebraMap Ω F α * y + algebraMap Ω F β)] := by
  intro w hw c hc
  rw [List.mem_singleton.mp hw, div_eq_iff (combinatorics_graph_eventually_lem_42 hy hα)] at hc
  by_cases h : γ - c * α = 0
  · have hγ : algebraMap Ω F γ - algebraMap Ω F c * algebraMap Ω F α = 0 := by
      rw [← map_mul, ← map_sub, h, map_zero]
    have h2 : algebraMap Ω F (δ - c * β) = 0 := by
      rw [map_sub, map_mul]
      linear_combination hc - y * hγ
    have h3 : δ - c * β = 0 := (map_eq_zero_iff _ (algebraMap Ω F).injective).mp h2
    exact hd (by linear_combination α * h3 - β * h)
  · have coeff_ne_zero_of_val_lem : algebraMap Ω F γ - algebraMap Ω F c * algebraMap Ω F α ≠ 0 := by
      rw [← map_mul, ← map_sub]; exact (map_ne_zero _).mpr h
    apply hy y (List.mem_singleton_self y) ((c * β - δ) / (γ - c * α))
    rw [map_div₀, map_sub, map_sub, map_mul, map_mul, eq_div_iff coeff_ne_zero_of_val_lem]
    linear_combination hc

def S (c : Ω) : Finset (Ω × Ω) := {(1, 0), (1, -1), (c, -(2 * c)), (c, -(3 * c))}

def r (y : F) (p : Ω × Ω) : F := algebraMap Ω F p.1 * y + algebraMap Ω F p.2

theorem abs_ne_zero_lem_156 {c : Ω} (hc : c ≠ 0) : ∀ p ∈ S c, p.1 ≠ 0 := by
  intro p hp
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl <;> simp [hc]

theorem artin_galois_ne_zero_lem_774 [CharZero Ω] {c : Ω} (hc : c ≠ 0) :
    ∀ p ∈ S c, ∀ q ∈ S c, p ≠ q → p.1 * q.2 - p.2 * q.1 ≠ 0 := by
  intro p hp q hq hpq
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp hq
  rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl hpq | (intro h; ring_nf at h; simp_all)

theorem coeff_iff_lem_50 {c : Ω} {a : F}
    (ha : a ∈ ({y, y - 1, algebraMap Ω F c * (y - 2), algebraMap Ω F c * (y - 3)} : Finset F)) :
    ∃ p ∈ S c, a = r y p := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl | rfl
  · exact ⟨(1, 0), by simp [S], by simp [r]⟩
  · exact ⟨(1, -1), by simp [S], by simp [r, sub_eq_add_neg]⟩
  · exact ⟨(c, -(2 * c)), by simp [S], by
    simp only [r, map_mul, map_neg, map_ofNat]; ring⟩
  · exact ⟨(c, -(3 * c)), by simp [S], by
    simp only [r, map_mul, map_neg, map_ofNat]; ring⟩

variable [IsAlgClosed K]

theorem artin_galois_prop_lem_2538 {c : Ω}
    (hN : ArtinGaloisMemNs ({y, y - 1, algebraMap Ω F c * (y - 2), algebraMap Ω F c * (y - 3)} : Finset F)) :
    CombinatoricsGraphNs772 L Ω (core_arithmetic_eq_lem_154 K ({y, y - 1, algebraMap Ω F c * (y - 2), algebraMap Ω F c * (y - 3)} : Finset F))
      (core_arithmetic_eq_lem_154 K {1, algebraMap Ω F c} + core_arithmetic_eq_lem_154 K {1, y}) := fun V _ => by
  rw [core_arithmetic_le_lem_6606, val_eq_lem_262, val_eq_lem_262, val_eq_lem_230 hN]
  simp only [Finset.sup_insert, Finset.sup_singleton, map_mul, map_sub, map_one, map_ofNat]
  set X := algebraMap F K y
  have hB : max (V.valuation (X - 2)) (V.valuation (X - 3)) = max 1 (V.valuation X) := by
    rw [SurjStruct4 V (X - 2) (X - 3) (by ring), val_eq_lem_154 V (X - 1) (X - 2) (by ring),
      val_eq_lem_154 V X (X - 1) rfl]
  rw [← max_assoc, SurjStruct4 V X (X - 1) rfl, ← mul_max, hB, max_mul, one_mul]

theorem artin_galois_exists_lem_284 [CharZero Ω] (hy : PolynomialRingsNs910 Ω [y]) (u : F) : P L Ω F (core_arithmetic_eq_lem_154 K {1, u}) := by
  by_cases hu : PolynomialRingsNs910 Ω [u]
  · exact P.convexMeasureDef_234 hu
  obtain ⟨c, rfl⟩ : ∃ c : Ω, u = algebraMap Ω F c := by
    by_contra hc
    push Not at hc
    exact hu fun w hw c => by rw [List.mem_singleton.mp hw]; exact hc c
  by_cases hc : c = 0
  · subst hc
    refine P.mvpoly_poly_eq_lem_20.congr fun V _ => ?_
    rw [artin_galois_eq_lem_4268, val_eq_lem_262]
    simp
  have h0 : (0 : F) ∉
      ({y, y - 1, algebraMap Ω F c * (y - 2), algebraMap Ω F c * (y - 3)} : Finset F) :=
    fun h => by
      obtain ⟨p, hp, e⟩ := coeff_iff_lem_50 h
      exact combinatorics_graph_eventually_lem_42 hy (abs_ne_zero_lem_156 hc p hp) e.symm
  have hN : ArtinGaloisMemNs ({y, y - 1, algebraMap Ω F c * (y - 2), algebraMap Ω F c * (y - 3)} : Finset F) :=
    ⟨y, by simp, fun e => h0 (by rw [← e]; simp)⟩
  have hQ := Q (L := L) (K := K) _ h0 ⟨y, by simp⟩ fun a ha b hb hab => by
    obtain ⟨p, hp, rfl⟩ := coeff_iff_lem_50 ha
    obtain ⟨q, hq, rfl⟩ := coeff_iff_lem_50 hb
    have hpq : p ≠ q := fun e => hab (e ▸ rfl)
    exact P.convexMeasureDef_234 (artin_galois_eq_zero_of_mvpoly_poly_lem_20 hy (abs_ne_zero_lem_156 hc p hp) (artin_galois_ne_zero_lem_774 hc p hp q hq hpq))
  exact P.witt_subspace_le_lem_306 (artin_galois_eq_lem_5944 y) (hQ.congr (artin_galois_prop_lem_2538 hN))

theorem artin_galois_eq_lem_92 {T : Finset F} (hT : ArtinGaloisMemNs T) : CombinatoricsGraphNs772 L Ω (core_arithmetic_eq_lem_154 K (T.erase 0)) (core_arithmetic_eq_lem_154 K T) :=
  fun V _ => by
  obtain ⟨s, hs, h0⟩ := hT
  rw [val_eq_lem_230 (S := T.erase 0) ⟨s, Finset.mem_erase.mpr ⟨h0, hs⟩, h0⟩, val_eq_lem_230 (S := T) ⟨s, hs, h0⟩]
  apply le_antisymm (Finset.sup_mono (Finset.erase_subset _ _))
  refine Finset.sup_le fun z hz => ?_
  by_cases h_step_hyp_21172 : z = 0
  · simp [h_step_hyp_21172]
  · exact Finset.le_sup (f := fun s => V.valuation (algebraMap F K s))
      (Finset.mem_erase.mpr ⟨h_step_hyp_21172, hz⟩)

end CoreArithmeticNs2430

end ArtinGaloisClosedNs

theorem ArtinGaloisClosedNs : IsArtinGaloisEqPred108 := by
  unfold IsArtinGaloisEqPred108 IsNormSumLePred10 IsArtinGaloisPropPred84
  intro L Ω K _ _ _ _ _ t x hL hx F _ _ _ _ y hy T hT
  have := hx.closed
  have : CharZero L := hL.char
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap L Ω).injective
  have hm : PolynomialRingsNs910 Ω [y] := finrank_le_lem_198 hx hy
  have coeff_ne_zero_of_val_lem : (T.erase 0).Nonempty :=
    let ⟨s, hs, h0⟩ := hT
    ⟨s, Finset.mem_erase.mpr ⟨h0, hs⟩⟩
  have hQ := ArtinGaloisClosedNs.Q (L := L) (Ω := Ω) (K := K) (T.erase 0) (by simp) coeff_ne_zero_of_val_lem
    fun a _ b _ _ => ArtinGaloisClosedNs.artin_galois_exists_lem_284 hm (b / a)
  obtain ⟨l, R, hl, hR, hs⟩ := hQ.congr (ArtinGaloisClosedNs.artin_galois_eq_lem_92 hT)
  exact ⟨l, R, hl, hR, hs⟩

end Arithmetic2.Parshin.MatrixLinearNs1896
