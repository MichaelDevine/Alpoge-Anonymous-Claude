import Proofs.CombinatoricsGraph.ArtinGaloisNs304CutCoreArithmeticNs2200

noncomputable section
namespace Arithmetic2.ArtinGaloisNs304
open Arithmetic2.CoreArithmeticNs2070 Classical
namespace CombinatoricsGraphNs606

section FinPlaceStruct12
variable {p : ℕ} [Fact p.Prime]
local notation "K" => PadicAlgCl p

theorem det_eq_lem_342 (x y z : K) : ‖x - z‖ ≤ max ‖x - y‖ ‖y - z‖ := by
  have h := IsUltrametricDist.norm_add_le_max (x - y) (y - z)
  rwa [sub_add_sub_cancel] at h

theorem norm_le_lem_1102 (x y : K) : ‖x‖ ≤ max ‖x - y‖ ‖y‖ := by simpa using det_eq_lem_342 x y 0

def IsCoreArithmeticExistsPred526 (S : Set K) : K := if 0 ∈ S then 0 else Classical.epsilon (· ∈ S)
def IsNormAbsLtPred (b r : K) : Set K := {x | ‖x - b‖ < ‖r‖}
def IsCoreArithmeticLtPred24 (b r : K) : Set K := {x | ‖x - b‖ ≤ ‖r‖}
def IsCoreArithmeticExistsPred22 (Z : Set K) (r b : K) : K := if (Z ∩ IsNormAbsLtPred b r).Nonempty then IsCoreArithmeticExistsPred526 (Z ∩ IsNormAbsLtPred b r) else IsCoreArithmeticExistsPred526 (IsNormAbsLtPred b r)

theorem core_arithmetic_eq_zero_lem_968 {S : Set K} (h : S.Nonempty) : IsCoreArithmeticExistsPred526 S ∈ S := by
  unfold IsCoreArithmeticExistsPred526
  split_ifs with h0
  · exact h0
  · exact Classical.epsilon_spec h

theorem norm_eq_zero_lem_34 {S : Set K} (h : 0 ∈ S) : IsCoreArithmeticExistsPred526 S = 0 := if_pos h

theorem norm_le_lem_684 {b b' r : K} (h : ‖b - b'‖ < ‖r‖) : IsNormAbsLtPred b r = IsNormAbsLtPred b' r := by
  ext x
  exact ⟨fun hx => (det_eq_lem_342 x b b').trans_lt (max_lt hx h),
    fun hx => (det_eq_lem_342 x b' b).trans_lt (max_lt hx (by rwa [norm_sub_rev]))⟩

theorem core_arithmetic_ne_zero_of_norm_lem {b b' r : K} (h : ‖b - b'‖ ≤ ‖r‖) : IsCoreArithmeticLtPred24 b r = IsCoreArithmeticLtPred24 b' r := by
  ext x
  exact ⟨fun hx => (det_eq_lem_342 x b b').trans (max_le hx h),
    fun hx => (det_eq_lem_342 x b' b).trans (max_le hx (by rwa [norm_sub_rev]))⟩

theorem core_arithmetic_mem_lem_398 {b r : K} (h : r ≠ 0) : b ∈ IsNormAbsLtPred b r := by simp [IsNormAbsLtPred, h]

theorem core_arithmetic_ne_zero_lem_492 (b r : K) : b ∈ IsCoreArithmeticLtPred24 b r := by simp [IsCoreArithmeticLtPred24]

theorem sum_mem_lem_1432 (Z : Set K) {r : K} (h : r ≠ 0) (b : K) : IsCoreArithmeticExistsPred22 Z r b ∈ IsNormAbsLtPred b r := by
  unfold IsCoreArithmeticExistsPred22
  split_ifs with h0
  · exact (core_arithmetic_eq_zero_lem_968 h0).2
  · exact core_arithmetic_eq_zero_lem_968 ⟨b, core_arithmetic_mem_lem_398 h⟩

theorem val_lt_of_irred_lem {c a : K} (h : ArtinGaloisNs846 c a ∨ a = 0) : ‖a‖ < 1 := h.elim (·.1) fun h => by simp [h]

theorem move {c a b r : K} (h : ‖c‖ < max ‖a‖ ‖r‖) (hb : ‖a - b‖ ≤ ‖r‖) : ‖c‖ < max ‖b‖ ‖r‖ :=
  h.trans_le (max_le ((norm_le_lem_1102 a b).trans (max_le (hb.trans (le_max_right _ _)) (le_max_left _ _))) (le_max_right _ _))

theorem core_arithmetic_prop_of_norm_lem_16 {c a r b x : K} (h : ConvexMeasureNs1540 c a r) (hb : ‖b - a‖ ≤ ‖r‖) (h0 : 0 ∉ IsNormAbsLtPred b r) (hx : x ∈ IsNormAbsLtPred b r) :
    ArtinGaloisNs846 c x := by
  have hxa : ‖x - a‖ ≤ ‖r‖ := (det_eq_lem_342 x b a).trans (max_le (le_of_lt hx) hb)
  have hr : ‖r‖ ≤ ‖x‖ := by
    by_contra hlt
    apply h0
    rw [← norm_le_lem_684 hx]
    simpa [IsNormAbsLtPred] using hlt
  refine ⟨(norm_le_lem_1102 x a).trans_lt (max_lt (hxa.trans_lt h.2.2.1) (val_lt_of_irred_lem h.1)), Or.inr ?_⟩
  have := move h.2.2.2 (b := x) (by rwa [norm_sub_rev])
  rwa [max_eq_left hr] at this

structure CoreArithmeticNs2422 (c : K) where
  Z : Set K
  G : Finset K
  fin : Z.Finite
  zero : 0 ∈ Z
  ok : ∀ z ∈ Z, ArtinGaloisNs846 c z ∨ z = 0
  sum_mem_of_ideal_lem_10 : ∀ g ∈ G, g ≠ 0 ∧ ‖g‖ < 1
  inj : ∀ g ∈ G, ∀ g' ∈ G, ‖g‖ = ‖g'‖ → g = g'
  matrix_linear_mem_of_mvpoly_poly_lem_134 : ∃ g ∈ G, ‖c‖ < ‖g‖
  dist : ∀ z ∈ Z, ∀ z' ∈ Z, z ≠ z' → ∃ g ∈ G, ‖g‖ = ‖z - z'‖

variable {c : PadicAlgCl p} (Q : CoreArithmeticNs2422 c)
def CoreArithmeticNs2422.V : Type := {q : K × K // q.1 ∈ Q.Z ∧ q.2 ∈ Q.G ∧ ConvexMeasureNs1540 c q.1 q.2 ∧ IsCoreArithmeticExistsPred526 (Q.Z ∩ IsCoreArithmeticLtPred24 q.1 q.2) = q.1}
def CoreArithmeticNs2422.IsCombinatoricsGraphIffPred6 (r r' : K) : Prop := ‖r‖ < ‖r'‖ ∧ ∀ g ∈ Q.G, ¬ (‖r‖ < ‖g‖ ∧ ‖g‖ < ‖r'‖)

theorem CoreArithmeticNs2422.convex_measure_eq_of_measurable_lem : Finite Q.V :=
  ((Q.fin.prod Q.G.finite_toSet).subset fun _ h => ⟨h.1, h.2.1⟩ :
    {q : K × K | q.1 ∈ Q.Z ∧ q.2 ∈ Q.G ∧ ConvexMeasureNs1540 c q.1 q.2 ∧ IsCoreArithmeticExistsPred526 (Q.Z ∩ IsCoreArithmeticLtPred24 q.1 q.2) = q.1}.Finite).to_subtype

theorem CoreArithmeticNs2422.norm_le_lem_6 {z r : K} (hz : z ∈ Q.Z) (hr : r ∈ Q.G) (h : ‖c‖ < max ‖z‖ ‖r‖) :
    ∃ x : Q.V, x.1.2 = r ∧ ‖z - x.1.1‖ ≤ ‖r‖ := by
  have hm := core_arithmetic_eq_zero_lem_968 (S := Q.Z ∩ IsCoreArithmeticLtPred24 z r) ⟨z, hz, core_arithmetic_ne_zero_lem_492 z r⟩
  have hn : ‖z - IsCoreArithmeticExistsPred526 (Q.Z ∩ IsCoreArithmeticLtPred24 z r)‖ ≤ ‖r‖ := by rw [norm_sub_rev]; exact hm.2
  exact ⟨⟨(IsCoreArithmeticExistsPred526 (Q.Z ∩ IsCoreArithmeticLtPred24 z r), r), hm.1, hr, ⟨Q.ok _ hm.1, (Q.sum_mem_of_ideal_lem_10 r hr).1, (Q.sum_mem_of_ideal_lem_10 r hr).2, move h hn⟩,
    by rw [← core_arithmetic_ne_zero_of_norm_lem hn]⟩, rfl, hn⟩

theorem CoreArithmeticNs2422.polynomial_rings_eq_zero_of_mvpoly_poly_lem (x : Q.V) (h : ‖x.1.1‖ ≤ ‖x.1.2‖) : x.1.1 = 0 :=
  x.2.2.2.2.symm.trans (norm_eq_zero_lem_34 ⟨Q.zero, by simpa [IsCoreArithmeticLtPred24] using h⟩)

theorem CoreArithmeticNs2422.IsSubmoduleIffPred {a r r' : K} (ha : a ∈ Q.Z) (h : Q.IsCombinatoricsGraphIffPred6 r r') : Q.Z ∩ IsNormAbsLtPred a r' = Q.Z ∩ IsCoreArithmeticLtPred24 a r := by
  ext z
  refine and_congr_right fun hz => ⟨fun h1 => ?_, fun h1 => lt_of_le_of_lt h1 h.1⟩
  by_contra h2
  have h3 : ‖r‖ < ‖z - a‖ := not_le.1 h2
  obtain ⟨g, hg, e⟩ := Q.dist z hz a ha (by rintro rfl; simp at h3; exact absurd h3 (not_lt.2 (norm_nonneg _)))
  exact h.2 g hg ⟨e ▸ h3, e ▸ h1⟩

theorem CoreArithmeticNs2422.norm_eq_zero_lem_2 (x : Q.V) {r' : K} (h : Q.IsCombinatoricsGraphIffPred6 x.1.2 r') : IsCoreArithmeticExistsPred22 Q.Z r' x.1.1 = x.1.1 := by
  unfold IsCoreArithmeticExistsPred22
  rw [Q.IsSubmoduleIffPred x.2.1 h, if_pos ⟨_, x.2.1, core_arithmetic_ne_zero_lem_492 _ _⟩, x.2.2.2.2]

theorem CoreArithmeticNs2422.norm_eq_zero_lem_4 (x : Q.V) (b : K) (hb : ‖b - x.1.1‖ ≤ ‖x.1.2‖) :
    ‖IsCoreArithmeticExistsPred22 Q.Z x.1.2 b - b‖ < ‖x.1.2‖ ∧ (ArtinGaloisNs846 c (IsCoreArithmeticExistsPred22 Q.Z x.1.2 b) ∨ IsCoreArithmeticExistsPred22 Q.Z x.1.2 b = 0) := by
  have hm := sum_mem_lem_1432 Q.Z x.2.2.2.1.2.1 b
  refine ⟨hm, ?_⟩
  by_cases h0 : (Q.Z ∩ IsNormAbsLtPred b x.1.2).Nonempty
  · rw [IsCoreArithmeticExistsPred22, if_pos h0]; exact Q.ok _ (core_arithmetic_eq_zero_lem_968 h0).1
  · exact Or.inl (core_arithmetic_prop_of_norm_lem_16 x.2.2.2.1 hb (fun h => h0 ⟨0, Q.zero, h⟩) hm)

theorem CoreArithmeticNs2422.InjSurjStruct (t : K) (h : ∃ g ∈ Q.G, ‖t‖ < ‖g‖) : ∃ g ∈ Q.G, Q.IsCombinatoricsGraphIffPred6 t g := by
  obtain ⟨g, hg, hm⟩ := (Q.G.filter fun g => ‖t‖ < ‖g‖).exists_min_image (‖·‖)
    (by obtain ⟨g, h1, h2⟩ := h; exact ⟨g, Finset.mem_filter.2 ⟨h1, h2⟩⟩)
  rw [Finset.mem_filter] at hg
  exact ⟨g, hg.1, hg.2, fun g' h1 h2 => absurd h2.2 (not_lt.2 (hm g' (Finset.mem_filter.2 ⟨h1, h2.1⟩)))⟩

theorem CoreArithmeticNs2422.IsPolynomialRingsLePred (t : K) (h : ∃ g ∈ Q.G, ‖g‖ < ‖t‖) : ∃ g ∈ Q.G, Q.IsCombinatoricsGraphIffPred6 g t := by
  obtain ⟨g, hg, hm⟩ := (Q.G.filter fun g => ‖g‖ < ‖t‖).exists_max_image (‖·‖)
    (by obtain ⟨g, h1, h2⟩ := h; exact ⟨g, Finset.mem_filter.2 ⟨h1, h2⟩⟩)
  rw [Finset.mem_filter] at hg
  exact ⟨g, hg.1, hg.2, fun g' h1 h2 => absurd h2.1 (not_lt.2 (hm g' (Finset.mem_filter.2 ⟨h1, h2.2⟩)))⟩

theorem CoreArithmeticNs2422.top : ∃ x : Q.V, x.1.1 = 0 ∧ Q.IsCombinatoricsGraphIffPred6 x.1.2 1 ∧ ∀ y : Q.V, (¬ ∃ g ∈ Q.G, ‖y.1.2‖ < ‖g‖) → y = x := by
  obtain ⟨matrixLinearDef_936, h0, hc⟩ := Q.matrix_linear_mem_of_mvpoly_poly_lem_134
  obtain ⟨g, hg, hn⟩ := Q.IsPolynomialRingsLePred 1 ⟨matrixLinearDef_936, h0, by simpa using (Q.sum_mem_of_ideal_lem_10 matrixLinearDef_936 h0).2⟩
  have hle : ∀ g' ∈ Q.G, ‖g'‖ ≤ ‖g‖ := fun g' h' =>
    not_lt.1 fun h => hn.2 g' h' ⟨h, by simpa using (Q.sum_mem_of_ideal_lem_10 g' h').2⟩
  have key : ∀ y : Q.V, y.1.2 = g → y.1.1 = 0 := fun y e => by
    by_contra coeff_ne_zero_of_val_lem
    obtain ⟨g', h', e'⟩ := Q.dist _ y.2.1 0 Q.zero coeff_ne_zero_of_val_lem
    exact coeff_ne_zero_of_val_lem (Q.polynomial_rings_eq_zero_of_mvpoly_poly_lem y (by rw [e]; simpa [e'] using hle g' h'))
  obtain ⟨x, e, -⟩ := Q.norm_le_lem_6 Q.zero hg (lt_max_of_lt_right (hc.trans_le (hle matrixLinearDef_936 h0)))
  refine ⟨x, key x e, e ▸ hn, fun y hy => ?_⟩
  have e' : y.1.2 = g := Q.inj _ y.2.2.1 _ hg (le_antisymm (hle _ y.2.2.1) (not_lt.1 fun h => hy ⟨g, hg, h⟩))
  exact Subtype.ext (Prod.ext ((key y e').trans (key x e).symm) (e'.trans e.symm))

theorem CoreArithmeticNs2422.low : ∃ x : Q.V, x.1.1 = 0 ∧ Q.IsCombinatoricsGraphIffPred6 c x.1.2 ∧ ∀ y : Q.V, y.1.1 = 0 → Q.IsCombinatoricsGraphIffPred6 c y.1.2 → y = x := by
  obtain ⟨g, hg, hn⟩ := Q.InjSurjStruct c Q.matrix_linear_mem_of_mvpoly_poly_lem_134
  obtain ⟨x, e, hx⟩ := Q.norm_le_lem_6 Q.zero hg (lt_max_of_lt_right hn.1)
  have x0 : x.1.1 = 0 := Q.polynomial_rings_eq_zero_of_mvpoly_poly_lem x (by rw [e]; simpa using hx)
  refine ⟨x, x0, e ▸ hn, fun y sumDef_200 hy => Subtype.ext (Prod.ext (sumDef_200.trans x0.symm) ?_)⟩
  rw [e]
  exact Q.inj _ y.2.2.1 _ hg (le_antisymm (not_lt.1 fun h => hy.2 g hg ⟨hn.1, h⟩)
    (not_lt.1 fun h => hn.2 _ y.2.2.1 ⟨hy.1, h⟩))
end FinPlaceStruct12

theorem core_arithmetic_ne_zero_lem_732 {F : Type} [Field F] (u : Valuation F Γ) (hu : ∀ g, matrixLinearDef_900 (u g) = 0) (g h : F)
    (h0 : 0 < IsPolynomialRingsIffPred48 (u (g / h))) : ¬ u (h / g) ≤ 1 ∧ (IsPolynomialRingsIffPred48 (u g) ≠ 0 ∨ IsPolynomialRingsIffPred48 (u h) ≠ 0) := by
  have coeff_ne_zero_of_val_lem : u (g / h) ≠ 0 := fun e => by simp [e, IsPolynomialRingsIffPred48] at h0
  have hg : u g ≠ 0 := fun e => coeff_ne_zero_of_val_lem (by simp [e])
  have hh : u h ≠ 0 := fun e => coeff_ne_zero_of_val_lem (by simp [e])
  have l1 := hu g
  have sqrtNormIntegralDef := hu h
  rw [map_div₀] at h0 ⊢
  obtain ⟨x, hx⟩ := WithZero.ne_zero_iff_exists.1 hg
  obtain ⟨y, hy⟩ := WithZero.ne_zero_iff_exists.1 hh
  rw [← hx] at l1 h0 ⊢
  rw [← hy] at sqrtNormIntegralDef h0 ⊢
  rw [← WithZero.coe_div] at h0 ⊢
  simp only [matrixLinearDef_900, IsPolynomialRingsIffPred48, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at l1 sqrtNormIntegralDef h0 ⊢
  have e : (ofLex (Multiplicative.toAdd (x / y))).2 =
      (ofLex (Multiplicative.toAdd x)).2 - (ofLex (Multiplicative.toAdd y)).2 := rfl
  refine ⟨fun hle => ?_, by omega⟩
  rw [← WithZero.coe_one, WithZero.coe_le_coe, div_le_one'] at hle
  have := (Prod.Lex.le_iff (x := Multiplicative.toAdd y) (y := Multiplicative.toAdd x)).1 hle
  rw [l1, sqrtNormIntegralDef] at this
  rcases this with h | h
  · exact lt_irrefl _ h
  · omega

end CombinatoricsGraphNs606

end Arithmetic2.ArtinGaloisNs304
