import Proofs.ArtinGalois.CoreArithmeticNs3662MatrixLinear1382
import Proofs.MatrixLinear.CoreArithmeticNs3662ArtinGaloisEq

namespace Arithmetic2.CoreArithmeticNs3662

open scoped Classical
open Polynomial

variable {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]

omit [MatrixLinearNs232 k F] in
private theorem coeff_eq_zero_lem_274 (P : Place k F) (z f : F) {i : ℤ} (hi : i < P.nat_deg_exists_lem f) :
    (P.sum_exists_lem_8 z f).coeff i = 0 := by
  unfold Place.sum_exists_lem_8
  split_ifs with h
  · show P.mvpoly_poly_tot_deg_exists_lem z i f = 0
    unfold Place.mvpoly_poly_tot_deg_exists_lem
    rw [ite_eq_left_iff.mpr fun h => absurd hi h]
  · simp

private theorem coeff_ne_zero_lem_36 (hM : ArtinGaloisStruct316) (P : Place k F) (z : F)
    (φ : F →ₐ[k] LaurentSeries k) (hφ : ∀ f, φ f = P.sum_exists_lem_8 z f) {u : F} (hu : u ≠ 0)
    (h0 : P.nat_deg_exists_lem u = 0) : (φ u).coeff 0 ≠ 0 := by
  have hnn : ∀ v : F, P.nat_deg_exists_lem v = 0 → φ v ≠ 0 → 0 ≤ (φ v).order := by
    intro v core_arithmetic_eq_lem_15176 coeff_ne_zero_of_val_lem
    by_contra hlt
    push Not at hlt
    have := (HahnSeries.coeff_order_eq_zero.not).mpr coeff_ne_zero_of_val_lem
    rw [hφ] at this hlt
    rw [coeff_eq_zero_lem_274 P z v (by rw [core_arithmetic_eq_lem_15176]; exact hlt)] at this
    exact this rfl
  have mvpoly_poly_tot_deg_le_lem_206 : φ u * φ u⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hu, map_one]
  have hA : φ u ≠ 0 := fun h => by rw [h, zero_mul] at mvpoly_poly_tot_deg_le_lem_206; exact zero_ne_one mvpoly_poly_tot_deg_le_lem_206
  have hB : φ u⁻¹ ≠ 0 := fun h => by rw [h, mul_zero] at mvpoly_poly_tot_deg_le_lem_206; exact zero_ne_one mvpoly_poly_tot_deg_le_lem_206
  intro hc
  have h1 : (φ u).order ≠ 0 := fun h => (HahnSeries.coeff_order_eq_zero.not).mpr hA (by rw [h]; exact hc)
  have h2 := hnn u h0 hA
  have h3 := hnn u⁻¹ (by rw [P.artin_galois_eq_lem_9850 hM hu, h0, neg_zero]) hB
  have h4 := HahnSeries.order_mul hA hB
  rw [mvpoly_poly_tot_deg_le_lem_206, HahnSeries.order_one] at h4
  omega

private theorem artin_galois_prop_lem_2370 (hM : ArtinGaloisStruct316) (hA : ArtinGaloisStruct216) (hC : ArtinGaloisStruct412)
    (hH : ArtinGaloisStruct354) (hP : ArtinGaloisStruct334) (P : Place k F) {f : F} (hf : P.suppSumProdDef 0 f) :
    ∃ c : k, P.suppSumProdDef 1 (f - algebraMap k F c) := by
  obtain ⟨φ, hφ, -⟩ := hH k F P P.polynomial_rings_exists_lem_18 (P.matrix_linear_exists_lem_1188 hP)
  refine ⟨(φ f).coeff 0, ?_⟩
  by_cases hg0 : f - algebraMap k F ((φ f).coeff 0) = 0
  · exact Or.inl hg0
  have hpos : 0 ≤ P.nat_deg_exists_lem (f - algebraMap k F ((φ f).coeff 0)) :=
    (P.matrix_linear_eq_lem_4472 hM hA hf (P.artin_galois_eq_lem_1500 hC _)).resolve_left hg0
  refine Or.inr ?_
  by_contra hlt
  apply coeff_ne_zero_lem_36 hM P P.polynomial_rings_exists_lem_18 φ hφ hg0 (by omega)
  rw [map_sub, AlgHom.commutes, HahnSeries.coeff_sub, LaurentSeries.algebraMap_apply,
    HahnSeries.C_apply]
  simp

private theorem abs_not_lem (IsConvexMeasureExistsPred82 : AbsStruct76) (a : F) :
    {P : Place k F | ¬ P.suppSumProdDef 0 a}.Finite := by
  by_cases ha : a = 0
  · simp [Place.suppSumProdDef, ha]
  · refine (IsConvexMeasureExistsPred82 k F a ha).subset fun P hP => ?_
    simp only [Set.mem_ofPred_eq, Place.suppSumProdDef, not_or, not_le] at hP ⊢
    omega

private def cont_eventually_lem_24 (hM : ArtinGaloisStruct316) (P : Place k F) (B : Subalgebra k F) : Subalgebra k F where
  carrier := {f | ∃ g ∈ B, ∃ h ∈ B, h ≠ 0 ∧ P.nat_deg_exists_lem h = 0 ∧ f = g / h}
  mul_mem' := by
    rintro _ _ ⟨g, hg, h, hh, h0, ho, rfl⟩ ⟨g', hg', h', hh', h_deriv_hyp_28, ho', rfl⟩
    exact ⟨g * g', B.mul_mem hg hg', h * h', B.mul_mem hh hh', mul_ne_zero h0 h_deriv_hyp_28,
      by rw [hM k F P h h' h0 h_deriv_hyp_28, ho, ho', add_zero], by rw [div_mul_div_comm]⟩
  add_mem' := by
    rintro _ _ ⟨g, hg, h, hh, h0, ho, rfl⟩ ⟨g', hg', h', hh', h_deriv_hyp_28, ho', rfl⟩
    exact ⟨g * h' + h * g', B.add_mem (B.mul_mem hg hh') (B.mul_mem hh hg'), h * h',
      B.mul_mem hh hh', mul_ne_zero h0 h_deriv_hyp_28, by rw [hM k F P h h' h0 h_deriv_hyp_28, ho, ho', add_zero],
      by rw [div_add_div _ _ h0 h_deriv_hyp_28]⟩
  algebraMap_mem' c := ⟨algebraMap k F c, B.algebraMap_mem c, 1, B.one_mem, one_ne_zero,
    P.artin_galois_eq_zero_lem_10 hM, by rw [div_one]⟩

private theorem artin_galois_iff_lem_108 {hM : ArtinGaloisStruct316} {P : Place k F} {B : Subalgebra k F} {f : F} :
    f ∈ cont_eventually_lem_24 hM P B ↔ ∃ g ∈ B, ∃ h ∈ B, h ≠ 0 ∧ P.nat_deg_exists_lem h = 0 ∧ f = g / h := Iff.rfl

private def ArtinGaloisNs1926 (L : Subalgebra k F) (s f : F) : Prop :=
  ∃ κ : k, ∃ f₁ ∈ L, f = algebraMap k F κ + s * f₁

omit [MatrixLinearNs232 k F] in
private theorem ArtinGaloisNs1926.const (L : Subalgebra k F) (s : F) (κ : k) :
    ArtinGaloisNs1926 L s (algebraMap k F κ) :=
  ⟨κ, 0, L.zero_mem, by rw [mul_zero, add_zero]⟩

omit [MatrixLinearNs232 k F] in
private theorem ArtinGaloisNs1926.add {L : Subalgebra k F} {s f g : F} (hf : ArtinGaloisNs1926 L s f)
    (hg : ArtinGaloisNs1926 L s g) : ArtinGaloisNs1926 L s (f + g) := by
  obtain ⟨κ, f₁, hf₁, rfl⟩ := hf
  obtain ⟨ι, g₁, hg₁, rfl⟩ := hg
  exact ⟨κ + ι, f₁ + g₁, L.add_mem hf₁ hg₁, by rw [map_add]; ring⟩

omit [MatrixLinearNs232 k F] in
private theorem ArtinGaloisNs1926.mul {L : Subalgebra k F} {s f g : F} (hs : s ∈ L) (hf : ArtinGaloisNs1926 L s f)
    (hg : ArtinGaloisNs1926 L s g) : ArtinGaloisNs1926 L s (f * g) := by
  obtain ⟨κ, f₁, hf₁, rfl⟩ := hf
  obtain ⟨ι, g₁, hg₁, rfl⟩ := hg
  refine ⟨κ * ι, algebraMap k F κ * g₁ + algebraMap k F ι * f₁ + s * f₁ * g₁, ?_,
    by rw [map_mul]; ring⟩
  exact L.add_mem (L.add_mem (L.mul_mem (L.algebraMap_mem κ) hg₁)
    (L.mul_mem (L.algebraMap_mem ι) hf₁)) (L.mul_mem (L.mul_mem hs hf₁) hg₁)

private theorem artin_galois_prop_of_deriv_coeff_lem (hM : ArtinGaloisStruct316) (hA : ArtinGaloisStruct216) (hC : ArtinGaloisStruct412)
    (P : Place k F) {x y s : F} {c b : k} (hx : P.suppSumProdDef 0 x) (hy : P.suppSumProdDef 0 y)
    (hsx : x = algebraMap k F c + s) (hs1 : P.suppSumProdDef 1 s) (hs0 : s ≠ 0)
    (hyb : P.suppSumProdDef 1 (y - algebraMap k F b)) (p : F[X])
    (hp : ∀ n, ∃ g ∈ Algebra.adjoin k ({x} : Set F), ∃ h ∈ Algebra.adjoin k ({x} : Set F),
      h ≠ 0 ∧ P.nat_deg_exists_lem h = 0 ∧ p.coeff n = g / h)
    (hpy : p.eval y = 0) (core_arithmetic_exists_lem_828 : (derivative p).eval y ≠ 0)
    (hd : P.nat_deg_exists_lem ((derivative p).eval y) = 0) {f : F} (hf : f ∈ Algebra.adjoin k ({x, y} : Set F))
    (core_arithmetic_eq_zero_lem_46 : f ≠ 0) : P.nat_deg_exists_lem s ∣ P.nat_deg_exists_lem f := by
  set B := Algebra.adjoin k ({x, y} : Set F) with hB
  set L := cont_eventually_lem_24 hM P B with hL
  have hxB : x ∈ B := Algebra.subset_adjoin (Set.mem_insert _ _)
  have h_mem_hyp_1420 : y ∈ B := Algebra.subset_adjoin (Set.mem_insert_of_mem _ rfl)
  have hXB : Algebra.adjoin k ({x} : Set F) ≤ B :=
    Algebra.adjoin_mono (Set.singleton_subset_iff.mpr (Set.mem_insert _ _))
  have h_discr_finrank_eq_hyp_2 : ∀ g ∈ B, P.suppSumProdDef 0 g := by
    intro g hg
    induction hg using Algebra.adjoin_induction with
    | mem a ha =>
      rcases ha with h | h
      · rw [h]; exact hx
      · rw [Set.mem_singleton_iff.mp h]; exact hy
    | algebraMap r => exact P.artin_galois_eq_lem_1500 hC r
    | add a b _ _ ha hb => exact hA k F P 0 a b ha hb
    | mul a b _ _ ha hb => simpa using P.matrix_linear_le_lem_176 hM ha hb
  have h_le_hyp_10214 : ∀ g ∈ L, P.suppSumProdDef 0 g := by
    intro g hg
    obtain ⟨g', hg', h, _, h0, ho, rfl⟩ := artin_galois_iff_lem_108.mp hg
    by_cases hg0 : g' = 0
    · exact Or.inl (by rw [hg0, zero_div])
    · exact Or.inr (by rw [P.sum_prod_ne_zero_lem_10 hM hg0 h0, ho, sub_zero]; exact (h_discr_finrank_eq_hyp_2 g' hg').resolve_left hg0)
  have h_step_hyp_30772 : ∀ g ∈ B, g ∈ L := fun g hg =>
    artin_galois_iff_lem_108.mpr ⟨g, hg, 1, B.one_mem, one_ne_zero, P.artin_galois_eq_zero_lem_10 hM, (div_one g).symm⟩
  have hinv : ∀ g ∈ L, g ≠ 0 → P.nat_deg_exists_lem g = 0 → g⁻¹ ∈ L := by
    intro g hg hg0 h_eq_hyp_8004
    obtain ⟨g', hg', h, hh, h0, ho, rfl⟩ := artin_galois_iff_lem_108.mp hg
    have h_ne_zero_hyp_436 : g' ≠ 0 := by rintro rfl; simp at hg0
    refine artin_galois_iff_lem_108.mpr ⟨h, hh, g', hg', h_ne_zero_hyp_436, ?_, by rw [inv_div]⟩
    rw [P.sum_prod_ne_zero_lem_10 hM h_ne_zero_hyp_436 h0, ho, sub_zero] at h_eq_hyp_8004
    exact h_eq_hyp_8004
  have hsL : s ∈ L := h_step_hyp_30772 s (by
    rw [show s = x - algebraMap k F c by rw [hsx]; ring]
    exact B.sub_mem hxB (B.algebraMap_mem c))
  have h_eq_hyp_7502 : ∀ g h, ArtinGaloisNs1926 L s g → ArtinGaloisNs1926 L s h → h ∈ L → h ≠ 0 → P.nat_deg_exists_lem h = 0 →
      ArtinGaloisNs1926 L s (g / h) := by
    rintro _ _ ⟨γ, g₁, hg₁, rfl⟩ ⟨η, h₁, hh₁, rfl⟩ h_step_hyp_1130 infPlaceFinPlaceDiscrDef h_le_hyp_1424
    have hη : η ≠ 0 := by
      rintro rfl
      rw [map_zero, zero_add] at infPlaceFinPlaceDiscrDef h_le_hyp_1424
      rcases P.matrix_linear_le_lem_176 hM hs1 (h_le_hyp_10214 h₁ hh₁) with h | h
      · exact infPlaceFinPlaceDiscrDef h
      · omega
    have h_ne_zero_hyp_2080 : algebraMap k F η ≠ 0 := (_root_.map_ne_zero _).mpr hη
    refine ⟨γ / η, algebraMap k F η⁻¹ * (algebraMap k F η * g₁ - algebraMap k F γ * h₁) *
      (algebraMap k F η + s * h₁)⁻¹, ?_, ?_⟩
    · exact L.mul_mem (L.mul_mem (L.algebraMap_mem _) (L.sub_mem (L.mul_mem
        (L.algebraMap_mem _) hg₁) (L.mul_mem (L.algebraMap_mem _) hh₁))) (hinv _ h_step_hyp_1130 infPlaceFinPlaceDiscrDef h_le_hyp_1424)
    · rw [map_div₀, map_inv₀]
      field_simp
      ring
  have h_step_hyp_6248 : ∀ g, ArtinGaloisNs1926 L s g → P.suppSumProdDef 1 g → ∃ g₁ ∈ L, g = s * g₁ := by
    rintro _ ⟨κ, g₁, hg₁, rfl⟩ hg
    have h1 : P.suppSumProdDef 1 (algebraMap k F κ) := by
      have := P.matrix_linear_eq_lem_4472 hM hA hg (by simpa using P.matrix_linear_le_lem_176 hM hs1 (h_le_hyp_10214 g₁ hg₁))
      simpa using this
    rw [P.abs_eq_zero_lem_240 hC h1, map_zero, zero_add]
    exact ⟨g₁, hg₁, rfl⟩
  have hxA : ArtinGaloisNs1926 L s x := ⟨c, 1, L.one_mem, by rw [hsx, mul_one]⟩
  have hX : ∀ g ∈ Algebra.adjoin k ({x} : Set F), ArtinGaloisNs1926 L s g := by
    intro g hg
    induction hg using Algebra.adjoin_induction with
    | mem a ha => rw [Set.mem_singleton_iff.mp ha]; exact hxA
    | algebraMap r => exact ArtinGaloisNs1926.const L s r
    | add a b _ _ ha hb => exact ha.add hb
    | mul a b _ _ ha hb => exact ha.mul hsL hb
  have prop_fld_2202 : ∀ n, p.coeff n ∈ L := by
    intro n
    obtain ⟨g, hg, h, hh, h0, ho, he⟩ := hp n
    exact artin_galois_iff_lem_108.mpr ⟨g, hXB hg, h, hXB hh, h0, ho, he⟩
  have h_step_hyp_61688 : ∀ n, ArtinGaloisNs1926 L s (p.coeff n) := by
    intro n
    obtain ⟨g, hg, h, hh, h0, ho, he⟩ := hp n
    rw [he]
    exact h_eq_hyp_7502 g h (hX g hg) (hX h hh) (h_step_hyp_30772 h (hXB hh)) h0 ho
  obtain ⟨q, hq⟩ := (Polynomial.mem_lifts p).mp
    ((Polynomial.lifts_iff_coeff_lifts (f := algebraMap L F) p).mpr fun n =>
      Set.mem_range.mpr ⟨⟨p.coeff n, prop_fld_2202 n⟩, rfl⟩)
  have h_eq_hyp_322 : ∀ (r : L[X]) (a : L), algebraMap L F (r.eval a) =
      (r.map (algebraMap L F)).eval (algebraMap L F a) := fun r a => by
    rw [Polynomial.eval_map, Polynomial.eval₂_hom]
  set derivDef_122 : L := ⟨y, h_step_hyp_30772 y h_mem_hyp_1420⟩
  set bL : L := algebraMap k L b
  set N := q /ₘ (X - C bL)
  have log_height_le_lem_26 : q = C (q.eval bL) + (X - C bL) * N := by
    have := Polynomial.modByMonic_add_div q (X - C bL)
    rw [Polynomial.modByMonic_X_sub_C_eq_C_eval] at this
    exact this.symm
  have val_fld_2826 : q.eval derivDef_122 = q.eval bL + (derivDef_122 - bL) * N.eval derivDef_122 := by
    conv_lhs => rw [log_height_le_lem_26]
    simp
  have val_fld_1674 : (derivative q).eval derivDef_122 = N.eval derivDef_122 + (derivDef_122 - bL) * (derivative N).eval derivDef_122 := by
    conv_lhs => rw [log_height_le_lem_26]
    simp [derivative_mul]
  have polynomial_rings_eq_lem_5492 : algebraMap L F derivDef_122 = y := rfl
  have hbF : algebraMap L F bL = algebraMap k F b := rfl
  have h_step_hyp_36240 : algebraMap L F (q.eval derivDef_122) = 0 := by rw [h_eq_hyp_322, hq, polynomial_rings_eq_lem_5492, hpy]
  have h_step_hyp_9328 : algebraMap L F ((derivative q).eval derivDef_122) = (derivative p).eval y := by
    rw [h_eq_hyp_322, ← Polynomial.derivative_map, hq, polynomial_rings_eq_lem_5492]
  set r := algebraMap L F (q.eval bL) with hr
  set n₀ := algebraMap L F (N.eval derivDef_122) with hn₀
  set n₁ := algebraMap L F ((derivative N).eval derivDef_122) with hn₁
  have h_mem_hyp_2478 : n₀ ∈ L := (N.eval derivDef_122).2
  have h_mem_hyp_3008 : n₁ ∈ L := ((derivative N).eval derivDef_122).2
  have val_fld_1424 : 0 = r + (y - algebraMap k F b) * n₀ := by
    rw [← h_step_hyp_36240, val_fld_2826, map_add, map_mul, map_sub, polynomial_rings_eq_lem_5492, hbF]
  have val_fld_2760 : (derivative p).eval y = n₀ + (y - algebraMap k F b) * n₁ := by
    rw [← h_step_hyp_9328, val_fld_1674, map_add, map_mul, map_sub, polynomial_rings_eq_lem_5492, hbF]
  have h_le_hyp_3174 : ArtinGaloisNs1926 L s r := by
    have : r = p.eval (algebraMap k F b) := by rw [hr, h_eq_hyp_322, hq, hbF]
    rw [this, Polynomial.eval_eq_sum_range]
    refine Finset.sum_induction _ (ArtinGaloisNs1926 L s) (fun a b ha hb => ha.add hb)
      (by simpa using ArtinGaloisNs1926.const L s 0) fun i _ => (h_step_hyp_61688 i).mul hsL ?_
    rw [← map_pow]
    exact ArtinGaloisNs1926.const L s _
  have h_ne_zero_hyp_1578 : n₀ ≠ 0 ∧ P.nat_deg_exists_lem n₀ = 0 := by
    by_contra hcon
    have h1 : P.suppSumProdDef 1 n₀ := by
      rcases h_le_hyp_10214 n₀ h_mem_hyp_2478 with h | h
      · exact Or.inl h
      · by_cases h0 : n₀ = 0
        · exact Or.inl h0
        · exact Or.inr (by have := not_and.mp hcon h0; omega)
    have h2 : P.suppSumProdDef 1 ((derivative p).eval y) := by
      rw [val_fld_2760]
      exact hA k F P 1 _ _ h1 (by simpa using P.matrix_linear_le_lem_176 hM hyb (h_le_hyp_10214 n₁ h_mem_hyp_3008))
    rcases h2 with h | h
    · exact core_arithmetic_exists_lem_828 h
    · omega
  have hr1 : P.suppSumProdDef 1 r := by
    have : r = -((y - algebraMap k F b) * n₀) := by linear_combination -val_fld_1424
    rw [this]
    exact P.matrix_linear_eq_lem_9004 hM (by simpa using P.matrix_linear_le_lem_176 hM hyb (h_le_hyp_10214 n₀ h_mem_hyp_2478))
  obtain ⟨w, h_finrank_le_hyp_36, hw⟩ := h_step_hyp_6248 r h_le_hyp_3174 hr1
  have hyA : ArtinGaloisNs1926 L s y := by
    refine ⟨b, -(w * n₀⁻¹), L.neg_mem (L.mul_mem h_finrank_le_hyp_36 (hinv n₀ h_mem_hyp_2478 h_ne_zero_hyp_1578.1 h_ne_zero_hyp_1578.2)), ?_⟩
    have h1 : (y - algebraMap k F b) * n₀ = -(s * w) := by linear_combination -val_fld_1424 - hw
    calc y = algebraMap k F b + (y - algebraMap k F b) * n₀ * n₀⁻¹ := by
          rw [mul_inv_cancel_right₀ h_ne_zero_hyp_1578.1]; ring
      _ = _ := by rw [h1]; ring
  have hBA : ∀ g ∈ B, ArtinGaloisNs1926 L s g := by
    intro g hg
    induction hg using Algebra.adjoin_induction with
    | mem a ha =>
      rcases ha with h | h
      · rw [h]; exact hxA
      · rw [Set.mem_singleton_iff.mp h]; exact hyA
    | algebraMap r => exact ArtinGaloisNs1926.const L s r
    | add a b _ _ ha hb => exact ha.add hb
    | mul a b _ _ ha hb => exact ha.mul hsL hb
  have h_step_hyp_36432 : ∀ g ∈ L, ArtinGaloisNs1926 L s g := by
    intro g hg
    obtain ⟨g', hg', h, hh, h0, ho, rfl⟩ := artin_galois_iff_lem_108.mp hg
    exact h_eq_hyp_7502 g' h (hBA g' hg') (hBA h hh) (h_step_hyp_30772 h hh) h0 ho
  have hdvd : ∀ n : ℕ, ∀ g ∈ L, g ≠ 0 → P.nat_deg_exists_lem g = n → P.nat_deg_exists_lem s ∣ n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro g h_ideal_mem_hyp_64 hg0 hgn
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact dvd_zero _
      obtain ⟨g₁, hg₁, rfl⟩ := h_step_hyp_6248 g (h_step_hyp_36432 g h_ideal_mem_hyp_64) (Or.inr (by omega))
      have h_lt_hyp_1140 : g₁ ≠ 0 := right_ne_zero_of_mul hg0
      have h_step_hyp_30152 := hM k F P s g₁ hs0 h_lt_hyp_1140
      have hpos := (h_le_hyp_10214 g₁ hg₁).resolve_left h_lt_hyp_1140
      have hs := hs1.resolve_left hs0
      have := ih (P.nat_deg_exists_lem g₁).toNat (by omega) g₁ hg₁ h_lt_hyp_1140 (by omega)
      rw [Int.toNat_of_nonneg hpos] at this
      rw [← hgn, h_step_hyp_30152]
      exact dvd_add dvd_rfl this
  have hpos := (h_discr_finrank_eq_hyp_2 f hf).resolve_left core_arithmetic_eq_zero_lem_46
  have := hdvd (P.nat_deg_exists_lem f).toNat f (h_step_hyp_30772 f hf) core_arithmetic_eq_zero_lem_46 (by omega)
  rwa [Int.toNat_of_nonneg hpos] at this

theorem artin_galois_eq_lem_7128 : IsArtinGaloisEqPred2144 := by
  intro IsConvexMeasureExistsPred82 h_step_hyp_56208 h_le_hyp_2940 h_log_le_hyp_294 _ hM hA hC hR hP k F _ _ _ _ Φ
  have h_mem_hyp_2010 : MatrixLinearNs232 k F := inferInstance
  have := h_mem_hyp_2010.val_fld_5046
  set x := Φ.x with h_step_hyp_6264
  have hnc : ∀ c : k, x ≠ algebraMap k F c := by
    intro c h
    have := Φ.hD
    rw [← h_step_hyp_6264, h, Derivation.map_algebraMap] at this
    exact zero_ne_one this
  set K := IntermediateField.adjoin k ({x} : Set F) with hK
  have : FiniteDimensional K F := (h_step_hyp_56208 k F x hnc).1
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨y, hy⟩ := Field.exists_primitive_element K F
  have hgen : ∀ f : F, ∃ r ∈ Algebra.adjoin k ({x, y} : Set F),
      ∃ t ∈ Algebra.adjoin k ({x, y} : Set F), f = r / t := by
    intro f
    rw [← IntermediateField.mem_adjoin_iff_div, ← IntermediateField.adjoin_simple_adjoin_simple,
      hy]
    simp
  have hint : IsIntegral K y := IsIntegral.of_finite K y
  set p : F[X] := (minpoly K y).map (algebraMap K F) with h_step_hyp_13888
  have hpy : p.eval y = 0 := by
    rw [h_step_hyp_13888, Polynomial.eval_map, ← Polynomial.aeval_def, minpoly.aeval]
  have core_arithmetic_exists_lem_828 : (derivative p).eval y ≠ 0 := by
    rw [h_step_hyp_13888, Polynomial.derivative_map, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact (Irreducible.separable (minpoly.irreducible hint)).aeval_derivative_ne_zero
      (minpoly.aeval K y)
  have h_step_hyp_40776 : ∀ n, ∃ g ∈ Algebra.adjoin k ({x} : Set F), ∃ h ∈ Algebra.adjoin k ({x} : Set F),
      h ≠ 0 ∧ p.coeff n = g / h := by
    intro n
    have hmem : p.coeff n ∈ K := by
      rw [h_step_hyp_13888, Polynomial.coeff_map]
      exact ((minpoly K y).coeff n).2
    obtain ⟨g, hg, h, hh, he⟩ := IntermediateField.mem_adjoin_iff_div.mp hmem
    by_cases h0 : h = 0
    · exact ⟨0, Subalgebra.zero_mem _, 1, Subalgebra.one_mem _, one_ne_zero,
        by rw [he, h0, div_zero, zero_div]⟩
    · exact ⟨g, hg, h, hh, h0, he⟩
  choose abelianHeightsDef_598 h_le_hyp_7400 hN hhN val_fld_4070 hNe using h_step_hyp_40776
  have hfin : ({P : Place k F | ¬ P.suppSumProdDef 0 x} ∪ {P | ¬ P.suppSumProdDef 0 y} ∪
      {P | P.nat_deg_exists_lem ((derivative p).eval y) ≠ 0} ∪
      ⋃ n ∈ Finset.range (p.natDegree + 1), {P : Place k F | P.nat_deg_exists_lem (hN n) ≠ 0}).Finite :=
    (((abs_not_lem IsConvexMeasureExistsPred82 x).union (abs_not_lem IsConvexMeasureExistsPred82 y)).union
      (IsConvexMeasureExistsPred82 k F _ core_arithmetic_exists_lem_828)).union
      (Set.Finite.biUnion (Finset.finite_toSet _) fun n _ => IsConvexMeasureExistsPred82 k F (hN n) (val_fld_4070 n))
  refine hfin.subset fun P hsupp => ?_
  by_contra h_step_hyp_23802
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion, not_or, not_not, not_exists,
    Finset.mem_range] at h_step_hyp_23802
  obtain ⟨⟨⟨hxP, h_step_hyp_56252⟩, hdP⟩, h_eq_zero_hyp_4⟩ := h_step_hyp_23802
  apply hsupp
  obtain ⟨c, hc⟩ := artin_galois_prop_lem_2370 hM hA hC h_log_le_hyp_294 hP P hxP
  obtain ⟨b, hb⟩ := artin_galois_prop_lem_2370 hM hA hC h_log_le_hyp_294 hP P h_step_hyp_56252
  have hs0 : x - algebraMap k F c ≠ 0 := sub_ne_zero.mpr (hnc c)
  have h_exists_hyp_66 : ∀ n, ∃ g ∈ Algebra.adjoin k ({x} : Set F),
      ∃ h ∈ Algebra.adjoin k ({x} : Set F), h ≠ 0 ∧ P.nat_deg_exists_lem h = 0 ∧ p.coeff n = g / h := by
    intro n
    by_cases hn : n < p.natDegree + 1
    · exact ⟨abelianHeightsDef_598 n, h_le_hyp_7400 n, hN n, hhN n, val_fld_4070 n, h_eq_zero_hyp_4 n hn, hNe n⟩
    · refine ⟨0, Subalgebra.zero_mem _, 1, Subalgebra.one_mem _, one_ne_zero, P.artin_galois_eq_zero_lem_10 hM, ?_⟩
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_div]
  have hdvd : ∀ f ∈ Algebra.adjoin k ({x, y} : Set F), f ≠ 0 →
      P.nat_deg_exists_lem (x - algebraMap k F c) ∣ P.nat_deg_exists_lem f := fun f hf core_arithmetic_eq_zero_lem_46 =>
    artin_galois_prop_of_deriv_coeff_lem hM hA hC P hxP h_step_hyp_56252 (by ring) hc hs0 hb p h_exists_hyp_66 hpy core_arithmetic_exists_lem_828 hdP hf core_arithmetic_eq_zero_lem_46
  have hz := P.matrix_linear_exists_lem_1188 hP
  have h_step_hyp_21172 := P.matrix_linear_ne_zero_lem_230 hP
  obtain ⟨r, hr, t, ht, log_height_finrank_eq_zero_of_mvpoly_poly_lem⟩ := hgen P.polynomial_rings_exists_lem_18
  have matrix_linear_exists_lem_1318 : t ≠ 0 := by rintro rfl; rw [div_zero] at log_height_finrank_eq_zero_of_mvpoly_poly_lem; exact h_step_hyp_21172 log_height_finrank_eq_zero_of_mvpoly_poly_lem
  have hr0 : r ≠ 0 := by rintro rfl; rw [zero_div] at log_height_finrank_eq_zero_of_mvpoly_poly_lem; exact h_step_hyp_21172 log_height_finrank_eq_zero_of_mvpoly_poly_lem
  have he1 : P.nat_deg_exists_lem (x - algebraMap k F c) = 1 := by
    have hd : P.nat_deg_exists_lem (x - algebraMap k F c) ∣ 1 := by
      rw [← hz, log_height_finrank_eq_zero_of_mvpoly_poly_lem, P.sum_prod_ne_zero_lem_10 hM hr0 matrix_linear_exists_lem_1318]
      exact dvd_sub (hdvd r hr hr0) (hdvd t ht matrix_linear_exists_lem_1318)
    have hpos : 0 ≤ P.nat_deg_exists_lem (x - algebraMap k F c) := by
      have := hc.resolve_left hs0
      omega
    exact Int.eq_one_of_dvd_one hpos hd
  have hDs : Φ.D (x - algebraMap k F c) = 1 := by
    rw [map_sub, Derivation.map_algebraMap, sub_zero]
    exact Φ.hD
  have polynomial_rings_eq_lem_496 : ∀ (E : Derivation k F F) (c : k), (E.restrictScalars ℤ) (algebraMap k F c) =
      algebraMap k F ((0 : Derivation ℤ k k) c) := fun E c => by simp
  have hpres : ∀ f ∈ P.R, Φ.D f ∈ P.R := fun f hf =>
    ((h_le_hyp_2940 k F P _ (Φ.D.restrictScalars ℤ) 0 he1 (polynomial_rings_eq_lem_496 Φ.D)).1.mpr
      (by simp [hDs])) f hf
  have h_mem_hyp_2100 : P.polynomial_rings_exists_lem_18 ∈ P.R := (hR k F P _).mpr (Or.inr (by rw [hz]; norm_num))
  have hxR : x ∈ P.R := (hR k F P _).mpr hxP
  have hDz : P.suppSumProdDef 0 (Φ.D P.polynomial_rings_exists_lem_18) := (hR k F P _).mp (hpres _ h_mem_hyp_2100)
  show -(P.nat_deg_exists_lem (Φ.D P.polynomial_rings_exists_lem_18)) = 0
  by_cases hD0 : Φ.D P.polynomial_rings_exists_lem_18 = 0
  · rw [hD0, P.artin_galois_eq_zero_lem_4, neg_zero]
  set E := (Φ.D P.polynomial_rings_exists_lem_18)⁻¹ • Φ.D with hE
  have h_eq_hyp_752 : E P.polynomial_rings_exists_lem_18 = 1 := by
    rw [hE, Derivation.smul_apply, smul_eq_mul, inv_mul_cancel₀ hD0]
  have h_step_hyp_10822 : E x = (Φ.D P.polynomial_rings_exists_lem_18)⁻¹ := by
    rw [hE, Derivation.smul_apply, smul_eq_mul, h_step_hyp_6264, Φ.hD, mul_one]
  have h_mem_hyp_2754 : ∀ f ∈ P.R, E f ∈ P.R := fun f hf =>
    ((h_le_hyp_2940 k F P _ (E.restrictScalars ℤ) 0 hz (polynomial_rings_eq_lem_496 E)).1.mpr
      (by simp [h_eq_hyp_752])) f hf
  have hinv : P.suppSumProdDef 0 (Φ.D P.polynomial_rings_exists_lem_18)⁻¹ := by
    rw [← h_step_hyp_10822]
    exact (hR k F P _).mp (h_mem_hyp_2754 x hxR)
  have h1 := hDz.resolve_left hD0
  have h2 := hinv.resolve_left (inv_ne_zero hD0)
  rw [P.artin_galois_eq_lem_9850 hM hD0] at h2
  omega

end Arithmetic2.CoreArithmeticNs3662
