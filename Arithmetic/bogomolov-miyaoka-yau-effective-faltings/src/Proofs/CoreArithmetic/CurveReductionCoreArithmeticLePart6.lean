module
public import Proofs.CoreArithmetic.CurveReductionCoreArithmeticLePart7

@[expose] public section

noncomputable section

open Arithmetic2.V.EffectiveForm Polynomial
open scoped Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {R : Type} [CommRing R] {ν : IsSubadditiveTensorNorm R} {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {i b : ℕ} {s : ArtinGaloisNs502} {ψ φ : Type}
include hG

theorem IsSubadditiveTensorNorm.core_arithmetic_le_lem_6100 {q : R[X]} (hq : ν.witt_subspace_eq_of_mvpoly_poly_lem.size q ≤ G^[i] b) {z : R} (hz : z ∈ mvpolyPolyDef_422 q) :
    ν.size z ≤ G^[i + 1] b := by
  obtain ⟨k, rfl⟩ := hz
  exact ν.coeff_abs_le_of_finrank_lem hG hq k

theorem IsSubadditiveTensorNorm.core_arithmetic_le_lem_5740 {q : R[X][Y]} (hq : ν.CombinatoricsGraphNs350.size q ≤ G^[i] b) {z : R} (hz : z ∈ coeffDef_48 q) :
    ν.size z ≤ G^[i + 2] b := by
  obtain ⟨⟨k, l⟩, rfl⟩ := hz
  exact ν.coeff_abs_le_of_finrank_lem hG (ν.witt_subspace_eq_of_mvpoly_poly_lem.coeff_abs_le_of_finrank_lem hG hq l) k

private theorem core_arithmetic_le_lem_6786 {x : R} {n : ℕ} (hx : ν.size x ≤ G^[i] b) (hn : n ≤ 1) :
    ν.size (x ^ n) ≤ G^[i + 2] b :=
  ν.artin_galois_le_of_nat_deg_lem hG (i := i + 1) (hG.up hx (by omega)) (hn.trans hG.matrix_linear_le_lem_14)

theorem CoreArithmeticNs3828.CoreArithmeticNs3446.core_arithmetic_le_lem_2910 {t : CoreArithmeticNs3828 s φ R} {u : CoreArithmeticNs1012 s R} (ht : t.CoreArithmeticNs3446 ν (G^[i] b))
    (hu : u.CoreArithmeticNs3446 ν (G^[i] b)) (c : CoreArithmeticStruct222 s φ) (f : φ) : ∀ z ∈ t.core_arithmetic_le_lem_12 c u f, ν.size z ≤ G^[i + 3] b := by
  intro z hz
  simp only [CoreArithmeticNs3828.core_arithmetic_le_lem_12, CoreArithmeticNs704.coeffDef_2, Set.mem_insert_iff, Set.mem_union, Set.mem_iUnion] at hz
  rcases hz with rfl | ⟨η, -, ⟨c', hz⟩ | ⟨γ, hz⟩⟩
  · exact hG.up (core_arithmetic_le_lem_6786 hG hu.abs_eq_lem_636 (c.card_le_lem_534 f)) (by omega)
  · exact hG.up (IsSubadditiveTensorNorm.core_arithmetic_le_lem_5740 hG ((ht.table f η).eqn c') hz) (by omega)
  · exact hG.up (IsSubadditiveTensorNorm.core_arithmetic_le_lem_6100 hG ((ht.table f η).trace γ) hz) (by omega)

theorem CoreArithmeticNs244.CoreArithmeticNs3446.core_arithmetic_le_lem_2910 {P : CoreArithmeticNs244 R} {u : CoreArithmeticNs1012 s R} (hP : P.CoreArithmeticNs3446 ν (G^[i] b))
    (hu : u.CoreArithmeticNs3446 ν (G^[i] b)) (hs : s.CoreArithmeticNs3446 (G^[i] b)) (A : s.σ.Γ) {e : ℕ} (he : e ≤ G^[i] b) :
    ∀ z ∈ P.core_arithmetic_le_lem_12 u A e, ν.size z ≤ G^[i + 22] b := by
  intro z hz
  have hE := CoreArithmeticNs1012.CoreArithmeticNs3446.core_arithmetic_le_lem_858 hG hu hs A
  simp only [CoreArithmeticNs244.core_arithmetic_le_lem_12, Set.mem_insert_iff, Set.mem_union, Set.mem_iUnion, or_assoc] at hz
  rcases hz with rfl | h | h | h | h | h | h | h | h | ⟨k, h⟩
  · exact hG.up hu.U (by omega)
  · exact hG.up (IsSubadditiveTensorNorm.core_arithmetic_le_lem_5740 hG hE h) (by omega)
  · exact hG.up (IsSubadditiveTensorNorm.core_arithmetic_le_lem_5740 hG hP.num h) (by omega)
  · exact hG.up (IsSubadditiveTensorNorm.core_arithmetic_le_lem_5740 hG hP.den h) (by omega)
  · exact hG.up (IsSubadditiveTensorNorm.core_arithmetic_le_lem_5740 hG hP.prop_fld_1980 h) (by omega)
  · exact hG.up (IsSubadditiveTensorNorm.core_arithmetic_le_lem_5740 hG hP.prop_fld_684 h) (by omega)
  · exact hG.up (IsSubadditiveTensorNorm.core_arithmetic_le_lem_6100 hG hP.poly h) (by omega)
  · exact hG.up (IsSubadditiveTensorNorm.core_arithmetic_le_lem_6100 hG hP.inverse h) (by omega)
  · have hN := ν.witt_subspace_eq_of_mvpoly_poly_lem.artin_galois_le_of_nat_deg_lem hG (i := i + 2) (CoreArithmeticNs244.CoreArithmeticNs3446.core_arithmetic_le_lem_282 hG hP) (hG.up he (by omega))
    exact hG.up (IsSubadditiveTensorNorm.core_arithmetic_le_lem_6100 hG hN h) (by omega)
  · have hM := ν.witt_subspace_eq_of_mvpoly_poly_lem.combinatorics_graph_le_lem_2078 hG (CoreArithmeticNs1012.CoreArithmeticNs3446.core_arithmetic_le_lem_1674 hG hu hs A (s.basis k)) hE
    exact hG.up (IsSubadditiveTensorNorm.core_arithmetic_le_lem_5740 hG hM h) (by omega)

theorem CoreArithmeticNs970.CoreArithmeticNs3446.core_arithmetic_le_lem_2910 {t : CoreArithmeticNs970 s φ R} (ht : t.CoreArithmeticNs3446 ν (G^[i] b)) (c : CoreArithmeticNs3926 s φ) (f : φ) :
    ∀ z ∈ t.core_arithmetic_le_lem_12 c f, ν.size z ≤ G^[i + 3] b := by
  intro z hz
  simp only [CoreArithmeticNs970.core_arithmetic_le_lem_12, Set.mem_union, Set.mem_range] at hz
  rcases hz with (hz | ⟨a, rfl⟩) | ⟨a, rfl⟩
  · exact CoreArithmeticNs3828.CoreArithmeticNs3446.core_arithmetic_le_lem_2910 hG ht.classes ht.base c.toCoreArithmeticStruct222 f z hz
  · exact hG.up (ht.quotient f a) (by omega)
  · exact hG.up (ht.matrix f a) (by omega)

theorem CoreArithmeticNs970.CoreArithmeticNs3446.abs_eventually_lem_52 {t : CoreArithmeticNs970 s φ R} (ht : t.CoreArithmeticNs3446 ν (G^[i] b)) (c : CoreArithmeticNs3926 s φ) (f : φ) :
    ν.size (t.sumDef_10 c f) ≤ G^[i + 3] b :=
  ν.tensor_liouville_le_lem_8 hG (i := i + 2) (hG.up ht.base.prop_fld_1488 (by omega)) (core_arithmetic_le_lem_6786 hG ht.base.abs_eq_lem_636 (c.card_le_lem_534 f))

theorem CoreArithmeticNs2456.CoreArithmeticNs3446.tensor_liouville_le_lem_172 {t : CoreArithmeticNs2456 s ψ φ R} (ht : t.CoreArithmeticNs3446 ν (G^[i] b)) (c : CoreArithmeticNs2900 s ψ φ) (f : φ) :
    ν.size (t.small c f) ≤ G^[i] b :=
  ν.combinatorics_graph_le_lem_2024 hG ht.base.U ht.base.prop_fld_1488

theorem CoreArithmeticNs2456.CoreArithmeticNs3446.core_arithmetic_le_lem_2910 {t : CoreArithmeticNs2456 s ψ φ R} (ht : t.CoreArithmeticNs3446 ν (G^[i] b)) (hs : s.CoreArithmeticNs3446 (G^[i] b))
    {c : CoreArithmeticNs2900 s ψ φ} (hc : c.CoreArithmeticNs3446 (G^[i] b)) (f : ψ ⊕ φ) : ∀ z ∈ t.core_arithmetic_le_lem_12 c f, ν.size z ≤ G^[i + 22] b := by
  intro z hz
  rcases f with f | f
  · exact CoreArithmeticNs244.CoreArithmeticNs3446.core_arithmetic_le_lem_2910 hG (ht.pair f) ht.base hs (c.first f) hc.power z hz
  · simp only [CoreArithmeticNs2456.core_arithmetic_le_lem_12, Set.mem_insert_iff, Set.mem_union, Set.mem_image, Set.mem_range, or_assoc] at hz
    rcases hz with rfl | h | ⟨q, -, rfl⟩ | ⟨⟨k, l⟩, rfl⟩ | ⟨⟨k, l⟩, rfl⟩
    · exact hG.up (CoreArithmeticNs2456.CoreArithmeticNs3446.tensor_liouville_le_lem_172 hG ht c f) (by omega)
    · exact hG.up (CoreArithmeticNs3828.CoreArithmeticNs3446.core_arithmetic_le_lem_2910 hG ht.classes ht.base c.toCoreArithmeticStruct222 f z h) (by omega)
    · exact hG.up (CoreArithmeticNs1012.CoreArithmeticNs3446.core_arithmetic_le_lem_4308 hG ht.base q) (by omega)
    · exact hG.up (ht.part f k l) (by omega)
    · exact hG.up (ht.prop_fld_1516 f k l) (by omega)

theorem CoreArithmeticNs2456.CoreArithmeticNs3446.abs_eventually_lem_52 {t : CoreArithmeticNs2456 s ψ φ R} (ht : t.CoreArithmeticNs3446 ν (G^[i] b)) (c : CoreArithmeticNs2900 s ψ φ)
    (f : ψ ⊕ φ) : ν.size (t.sumDef_10 c f) ≤ G^[i + 3] b := by
  rcases f with f | f
  · exact hG.up ht.base.prop_fld_1488 (by omega)
  · have h₁ : ν.size (t.coreArithmeticDef_1140 c f) ≤ G^[i + 2] b := hG.up (ν.combinatorics_graph_le_lem_2024 hG ht.base.prop_fld_1488 ht.base.U) (by omega)
    exact ν.tensor_liouville_le_lem_8 hG (i := i + 2) h₁ (core_arithmetic_le_lem_6786 hG ht.base.abs_eq_lem_636 (c.card_le_lem_534 f))

end Arithmetic2.CurveReduction
