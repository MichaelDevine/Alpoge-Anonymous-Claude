import Proofs.MatrixLinear.ArtinGaloisNs2MatrixLinearPred16
import Proofs.ArtinGalois.ArtinGaloisNs2Le4

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs2

namespace MatrixLinearNs2390

open Module CoreArithmeticNs3662 MatrixLinearNs1896
open scoped NNReal Classical

variable {L Ω K W : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K]
  [AddCommGroup W] [Module K W]

theorem val_le_lem_150 (V : ValuationSubring K) (G : Finset W) (f : W →ₗ[K] K) {a : V.ValueGroup}
    (h : ∀ g ∈ G, V.valuation (f g) ≤ a) {w : W} (hw : w ∈ polynomial_rings_ne_zero_of_matrix_abs_lem G V) : V.valuation (f w) ≤ a := by
  induction hw using Submodule.span_induction with
  | mem y hy => exact h y hy
  | zero => simp
  | add y z _ _ hy hz => rw [map_add]; exact (V.valuation.map_add _ _).trans (max_le hy hz)
  | smul c y _ hy =>
    have : c • y = (c : K) • y := rfl
    rw [this, map_smul, smul_eq_mul, map_mul]
    exact (mul_le_of_le_one_left' (V.valuation_le_one c)).trans hy

theorem matrix_linear_eq_lem_1462 {r : ℕ} {j : Fin (r + 2)} (hj : (Fin.last r).castSucc < j) : j = Fin.last (r + 1) := by
  have := j.isLt
  rw [Fin.lt_def, Fin.val_castSucc, Fin.val_last] at hj
  exact Fin.ext (by rw [Fin.val_last]; omega)

def mvpolyPolyMvpolyDef {r : ℕ} (e : Basis (Fin (r + 2)) K W) (g : W) : W →ₗ[K] K :=
  e.repr g (Fin.last r).castSucc • e.coord (Fin.last (r + 1)) -
    e.repr g (Fin.last (r + 1)) • e.coord (Fin.last r).castSucc

theorem matrix_linear_eq_lem_1786 {r : ℕ} (e : Basis (Fin (r + 2)) K W) (g h : W) :
    mvpolyPolyMvpolyDef e g h = e.repr g (Fin.last r).castSucc * e.repr h (Fin.last (r + 1)) -
      e.repr g (Fin.last (r + 1)) * e.repr h (Fin.last r).castSucc := by
  simp [mvpolyPolyMvpolyDef]

variable [IsAlgClosed K] {r : ℕ} {G : Finset W} {e : Basis (Fin (r + 2)) K W} {M : Fin (r + 2) → ArtinGaloisNs28 K}

theorem val_exists_lem_58 (hS : CoreArithmeticNs908 L Ω G e M) {V : ValuationSubring K} (hV : Over L Ω V) :
    (∀ g ∈ G, V.valuation (e.repr g (Fin.last _)) ≤ matrix_linear_le_lem_4 (M (Fin.last _)) V) ∧
      ∃ g ∈ G, V.valuation (e.repr g (Fin.last _)) = matrix_linear_le_lem_4 (M (Fin.last _)) V := by
  obtain ⟨u, hu⟩ := prod_eq_zero_of_coeff_lem (M (Fin.last _)) V
  have hu0 := artin_galois_ne_zero_lem_104 hu
  rw [← prime_iff_lem_2.mp hu]
  have hle : ∀ g ∈ G, V.valuation (e.repr g (Fin.last _)) ≤ V.valuation u := fun g hg =>
    (val_le_lem_4 V hu0).2 (hS.2 V hV _ u _ hu ⟨g, Submodule.subset_span hg,
      fun j hj => absurd hj (not_lt.2 (Fin.le_last j)), rfl⟩)
  refine ⟨hle, ?_⟩
  obtain ⟨w, hw, -, hwu⟩ := hS.1 V hV _ u hu
  rcases G.eq_empty_or_nonempty with rfl | coeff_ne_zero_of_val_lem
  · exfalso
    have : w = 0 := by simpa [polynomial_rings_ne_zero_of_matrix_abs_lem] using hw
    exact hu0 (by simp [← hwu, this])
  obtain ⟨g, hg, hmax⟩ := G.exists_max_image (fun g => V.valuation (e.repr g (Fin.last _))) coeff_ne_zero_of_val_lem
  refine ⟨g, hg, le_antisymm (hle g hg) ?_⟩
  have := val_le_lem_150 V G (e.coord (Fin.last _)) (a := V.valuation (e.repr g (Fin.last _)))
    (fun g' hg' => by simpa using hmax g' hg') hw
  simpa [hwu] using this

theorem val_exists_lem_150 (hS : CoreArithmeticNs908 L Ω G e M) {V : ValuationSubring K} (hV : Over L Ω V) :
    (∀ w ∈ polynomial_rings_ne_zero_of_matrix_abs_lem G V, e.repr w (Fin.last _) = 0 →
      V.valuation (e.repr w (Fin.last r).castSucc) ≤ matrix_linear_le_lem_4 (M (Fin.last r).castSucc) V) ∧
    ∃ w ∈ polynomial_rings_ne_zero_of_matrix_abs_lem G V, e.repr w (Fin.last _) = 0 ∧
      V.valuation (e.repr w (Fin.last r).castSucc) = matrix_linear_le_lem_4 (M (Fin.last r).castSucc) V := by
  obtain ⟨u, hu⟩ := prod_eq_zero_of_coeff_lem (M (Fin.last r).castSucc) V
  rw [← prime_iff_lem_2.mp hu]
  obtain ⟨w, hw, hz, hwu⟩ := hS.1 V hV _ u hu
  refine ⟨fun w' hw' h0 => (val_le_lem_4 V (artin_galois_ne_zero_lem_104 hu)).2 (hS.2 V hV _ u _ hu ⟨w', hw', fun j hj => ?_, rfl⟩),
    w, hw, hz _ (Fin.castSucc_lt_last _), by rw [hwu]⟩
  rw [matrix_linear_eq_lem_1462 hj]
  exact h0

theorem val_exists_lem_90 (hS : CoreArithmeticNs908 L Ω G e M) {V : ValuationSubring K} (hV : Over L Ω V) :
    (∀ g ∈ G, ∀ h ∈ G, V.valuation (mvpolyPolyMvpolyDef e g h) ≤
      matrix_linear_le_lem_4 (M (Fin.last _)) V * matrix_linear_le_lem_4 (M (Fin.last r).castSucc) V) ∧
    ∃ g ∈ G, ∃ h ∈ G, V.valuation (mvpolyPolyMvpolyDef e g h) =
      matrix_linear_le_lem_4 (M (Fin.last _)) V * matrix_linear_le_lem_4 (M (Fin.last r).castSucc) V := by
  obtain ⟨hle, g₁, hg₁, h₁⟩ := val_exists_lem_58 hS hV
  obtain ⟨hle', w₀, hw₀, hl₀, h₀⟩ := val_exists_lem_150 hS hV
  set a := e.repr g₁ (Fin.last (r + 1)) with h_step_hyp_7092
  have ha : a ≠ 0 := fun h => artin_galois_ne_zero_lem_692 (M _) V (by rw [← h₁, h, map_zero])
  have red : ∀ g ∈ G, ∃ α ∈ V, V.valuation (e.repr g (Fin.last r).castSucc -
      α * e.repr g₁ (Fin.last r).castSucc) ≤ matrix_linear_le_lem_4 (M (Fin.last r).castSucc) V ∧
      e.repr g (Fin.last (r + 1)) = α * a := by
    intro g hg
    have hα : e.repr g (Fin.last (r + 1)) / a ∈ V := (val_le_lem_4 V ha).1 (h₁ ▸ hle g hg)
    refine ⟨_, hα, ?_, by field_simp⟩
    have hmem : g - (e.repr g (Fin.last (r + 1)) / a) • g₁ ∈ polynomial_rings_ne_zero_of_matrix_abs_lem G V :=
      Submodule.sub_mem _ (Submodule.subset_span hg) (matrix_linear_mem_lem_2108 hα (Submodule.subset_span hg₁))
    have h0 : e.repr (g - (e.repr g (Fin.last (r + 1)) / a) • g₁) (Fin.last _) = 0 := by
      simp only [map_sub, map_smul, Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, ← h_step_hyp_7092]
      field_simp
      ring
    simpa using hle' _ hmem h0
  have key : ∀ γ ∈ V, ∀ y : K, V.valuation y ≤ matrix_linear_le_lem_4 (M (Fin.last r).castSucc) V →
      V.valuation (γ * a * y) ≤ matrix_linear_le_lem_4 (M (Fin.last _)) V * matrix_linear_le_lem_4 (M (Fin.last r).castSucc) V := by
    intro γ hγ y hy
    rw [map_mul, map_mul, mul_assoc, h₁]
    exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 hγ)).trans (mul_le_mul' le_rfl hy)
  have mvpoly_poly_ideal_exists_lem_42 : ∀ g ∈ G, ∀ h ∈ G, V.valuation (mvpolyPolyMvpolyDef e g h) ≤
      matrix_linear_le_lem_4 (M (Fin.last _)) V * matrix_linear_le_lem_4 (M (Fin.last r).castSucc) V := by
    intro g hg h hh
    obtain ⟨α, hα, hg', hgl⟩ := red g hg
    obtain ⟨β, hβ, hh', h_step_hyp_60428⟩ := red h hh
    have e1 : mvpolyPolyMvpolyDef e g h = β * a * (e.repr g (Fin.last r).castSucc - α * e.repr g₁ (Fin.last r).castSucc) -
        α * a * (e.repr h (Fin.last r).castSucc - β * e.repr g₁ (Fin.last r).castSucc) := by
      rw [matrix_linear_eq_lem_1786, hgl, h_step_hyp_60428]; ring
    rw [e1]
    exact (V.valuation.map_sub _ _).trans (max_le (key β hβ _ hg') (key α hα _ hh'))
  refine ⟨mvpoly_poly_ideal_exists_lem_42, g₁, hg₁, ?_⟩
  have hw : V.valuation (mvpolyPolyMvpolyDef e g₁ w₀) = matrix_linear_le_lem_4 (M (Fin.last _)) V * matrix_linear_le_lem_4 (M (Fin.last r).castSucc) V := by
    rw [matrix_linear_eq_lem_1786, hl₀, mul_zero, zero_sub, Valuation.map_neg, map_mul, ← h_step_hyp_7092, h₁, h₀]
  obtain ⟨h, hh, hmax⟩ := G.exists_mem_eq_sup ⟨g₁, hg₁⟩ fun h => V.valuation (mvpolyPolyMvpolyDef e g₁ h)
  refine ⟨h, hh, le_antisymm (mvpoly_poly_ideal_exists_lem_42 g₁ hg₁ h hh) ?_⟩
  rw [← hw, ← hmax]
  exact val_le_lem_150 V G (mvpolyPolyMvpolyDef e g₁) (fun h' hh' => Finset.le_sup (f := fun h => V.valuation (mvpolyPolyMvpolyDef e g₁ h)) hh') hw₀

omit [IsAlgClosed K] in
theorem matrix_linear_prop_of_val_lem_4 [IsAlgClosed K] {t : Ω} {x : K} {B : ArtinGaloisNs28 K →ₗ[ℚ] ArtinGaloisNs28 K →ₗ[ℚ] ℝ} (hB : ArtinGaloisStruct472 L t x B)
    {ι : Type} [Fintype ι] (s : ι → K) (D : ArtinGaloisNs28 K) (h : ∀ V : ValuationSubring K, Over L Ω V →
      (∀ i, V.valuation (s i) ≤ matrix_linear_le_lem_4 D V) ∧ ∃ i, V.valuation (s i) = matrix_linear_le_lem_4 D V) :
    IsMatrixLinearLePred8 L Ω B D := by
  have hs : s ≠ 0 := by
    rintro rfl
    obtain ⟨i, hi⟩ := (h ⊤ fun _ => ValuationSubring.mem_top _).2
    exact artin_galois_ne_zero_lem_692 D ⊤ (by rw [← hi]; simp)
  have h_step_hyp_50286 : CombinatoricsGraphNs772 L Ω D (IsSubmoduleIffPred s) := fun V hV => by
    rw [val_eq_lem_270 hs]
    obtain ⟨hle, i, hi⟩ := h V hV
    exact le_antisymm (hi.symm.le.trans (Finset.le_sup (f := fun i => V.valuation (s i)) (Finset.mem_univ i)))
      (Finset.sup_le fun j _ => hle j)
  obtain ⟨S, -, hS⟩ := tensor_liouville_eq_lem_860 hs
  intro E hE
  rw [hB.symm, h_step_hyp_50286.matrix_linear_prop_of_mvpoly_poly_lem_16.right hB E, hS, hB.symm]
  exact hB.core_arithmetic_eq_lem_8186 S E hE

end MatrixLinearNs2390

theorem matrix_linear_eq_lem_3090 : IsMatrixLinearEqPred1820 := by
  intro _ _ _ L Ω K _ _ _ _ _ t x _ hx B hB W _ _ r G e M hS
  have := hx.closed
  refine ⟨MatrixLinearNs2390.matrix_linear_prop_of_val_lem_4 hB (fun g : G => e.repr g.1 (Fin.last _)) _ fun V hV => ?_,
    MatrixLinearNs2390.matrix_linear_prop_of_val_lem_4 hB (fun p : G × G => MatrixLinearNs2390.mvpolyPolyMvpolyDef e p.1.1 p.2.1) _ fun V hV => ?_⟩
  · obtain ⟨hle, g, hg, h⟩ := MatrixLinearNs2390.val_exists_lem_58 hS hV
    exact ⟨fun i => hle i.1 i.2, ⟨g, hg⟩, h⟩
  · obtain ⟨hle, g, hg, h, hh, e1⟩ := MatrixLinearNs2390.val_exists_lem_90 hS hV
    rw [MatrixLinearNs1896.core_arithmetic_le_lem_6606]
    exact ⟨fun p => hle p.1.1 p.1.2 p.2.1 p.2.2, (⟨g, hg⟩, ⟨h, hh⟩), e1⟩

end Arithmetic2.Parshin.ArtinGaloisNs2
