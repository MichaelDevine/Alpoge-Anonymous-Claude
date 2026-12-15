module
public import Proofs.AbelianHeights.CompleteVarietiesWittSubspaceNs188
public import Proofs.SchemesCurves.CompleteVarietiesSchemeLocalRing

@[expose] public section

noncomputable section
namespace Arithmetic2.CompleteVarieties
open NumberField Arithmetic2.V Arithmetic2.V.EffectiveForm SchemesCurvesPointsNs

namespace PolynomialRingsNs980

theorem abelian_heights_prop_lem_178 {e e' : ℕ} {σ R : Type} [CommRing R] {t : σ → R} (h : e ≤ e')
    (ht : Exceptional e t) : Exceptional e' t := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := ht
  exact ⟨H, hH, ⟨hd.trans h, hc.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, hz⟩

theorem combinatorics_graph_le_lem_1332 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b))

theorem abs_ne_zero_lem {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F) {y : K} (hy : y ∈ z.A)
    (hy' : y⁻¹ ∈ z.A) (h₀ : y ≠ 0) : z.val y⁻¹ = (z.val y)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  have h : (⟨y⁻¹, hy'⟩ : z.A) * ⟨y, hy⟩ = 1 := Subtype.ext (inv_mul_cancel₀ h₀)
  simp only [CoreArithmeticNs62.val, hy, hy', dite_true]
  rw [← map_mul, h, map_one]

theorem abelian_heights_le_lem_422 (hL : WittSubspaceNs188) {F : Type} [Field F] [NumberField F] (w : Place F)
    {a b : ℕ} (h : a ≤ b) : w.bound (factorial_2 a) ≤ w.bound (factorial_2 b) := by
  obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial h
  have hc₀ : 0 < c :=
    Nat.pos_of_ne_zero fun h₀ => (Nat.factorial_pos b).ne' (by rw [hc, h₀, mul_zero])
  have hN : factorial_2 b = factorial_2 a * ⟨c, hc₀⟩ := PNat.eq hc
  obtain ⟨h₁, h₂, -⟩ := (hL F).2.1 w (factorial_2 a) ⟨c, hc₀⟩
  obtain ⟨h₃, -⟩ := (hL F).2.1 w ⟨c, hc₀⟩ 1
  rw [hN, h₂]
  exact le_mul_of_one_le_right (zero_le_one.trans h₁) h₃

theorem core_arithmetic_exists_lem_806 (hC : SchemesCurvesNs524) {k : Type} [Field k] [NumberField k] {V : SchemesCurvesPointsNs k}
    {q s : ℕ} (𝒜 : V.MatrixLinearNs52 q s) (O : ValuationSubring V.K) (hO : ∀ c : ℚ, (c : V.K) ∈ O) :
    ∃ i, ∀ j, 𝒜.t i j ∈ O := by
  have hk : ∀ c : k, algebraMap k V.K c ∈ O := fun c =>
    SchemesCurvesSchemeNs.schemes_curves_mem_lem_328 (t := (Empty.elim : Empty → V.K)) ⟨hO, fun j => j.elim⟩
      (Subalgebra.algebraMap_mem _ c)
  obtain ⟨x, hx⟩ := hC k V O hk
  obtain ⟨i, hi⟩ := 𝒜.covers x
  exact ⟨i, fun j => hx _ ((𝒜.mvpolyPolyDef_1202 i (𝒜.t i j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩) x hi)⟩

abbrev artinGaloisDef_576 {k : Type} [Field k] [NumberField k] {V : SchemesCurvesPointsNs k} {q s : ℕ} (𝒜 : V.MatrixLinearNs52 q s) :
    ArtinGaloisNs758 where
  K := V.K
  τ := Fin V.dim
  y := 𝒜.τ
  indep := 𝒜.independent

theorem abs_le_lem_20 {k : Type} [Field k] [NumberField k] {V : SchemesCurvesPointsNs k} {q s : ℕ} (𝒜 : V.MatrixLinearNs52 q s) :
    V.dim ≤ s := by
  simpa using Fintype.card_le_of_injective 𝒜.base (𝒜.independent.injective.of_comp)

end PolynomialRingsNs980

open PolynomialRingsNs980 in
theorem core_arithmetic_eq_lem_11392 : PolynomialRingsNs980 := by
  intro hL hC G G' hGG' hS hT hP g k _ _ V q s 𝒜 hsize F _ _ _ P h_eq_hyp_6392
  obtain ⟨hG, hG'⟩ := hGG'
  have hmono := Function.monotone_iterate_of_id_le (combinatorics_graph_le_lem_1332 hG)
  have h₁ : g ≤ G g := combinatorics_graph_le_lem_1332 hG g
  have h₂ : G g ≤ G (G g) := combinatorics_graph_le_lem_1332 hG _
  have h₃ : G (G g) ≤ G' g := (hmono (by norm_num : 2 ≤ 99) g).trans (hG' g)
  have h₄ : G (G (G g)) ≤ G' g := (hmono (by norm_num : 3 ≤ 99) g).trans (hG' g)
  have hqs : q + s ≤ g := hsize.1
  obtain ⟨z, h_step_hyp_8818, hz⟩ := hP k V q s 𝒜 F P (h_eq_hyp_6392 0)
  have h_step_hyp_40568 : 𝒜.PolynomialRingsNs10 (G (G g)) :=
    ⟨hsize.1.trans (h₁.trans h₂), fun i j => abelian_heights_prop_lem_178 (h₁.trans h₂) (hsize.2 i j)⟩
  rcases hz _ h_step_hyp_40568 with hex | hgen
  · exact Or.inl (abelian_heights_prop_lem_178 h₄ hex)
  refine Or.inr fun w i h_step_hyp_7160 j => ?_
  have : Nonempty (Fin s) := ⟨j⟩
  choose φ hφ using fun i => Finite.exists_max fun j => w.norm (P.value_2 (𝒜.t i j))
  have hinv : ∀ i, AlgOfSize (G g) 𝒜.τ (𝒜.t i (φ i))⁻¹ := fun i =>
    (hS.1 (artinGaloisDef_576 𝒜) g _ _ (hsize.2 i (φ i)) (hsize.2 i (φ i))).2.2.2.1
  have hcard : Fintype.card (Fin V.dim) ≤ G g := by
    simpa using (abs_le_lem_20 𝒜).trans (by omega : s ≤ g) |>.trans h₁
  obtain ⟨i₀, hi₀⟩ := hT (artinGaloisDef_576 𝒜) (G g) Empty (Fin (q + 1)) Empty.elim (fun i => (𝒜.t i (φ i))⁻¹)
    ⟨hcard, by simp, fun l => l.elim⟩
    ⟨hcard, by simpa using (by have := j.2; omega : q + 1 ≤ g).trans h₁, hinv⟩
    (fun O hO => by
      obtain ⟨i, hi⟩ := core_arithmetic_exists_lem_806 hC 𝒜 O hO.1
      refine ⟨i, ?_⟩
      have hle : O.valuation (𝒜.t i (φ i)) ≤ 1 := (O.valuation_le_one_iff _).2 (hi _)
      calc (1 : _) = O.valuation (𝒜.t i (φ i) * (𝒜.t i (φ i))⁻¹) := by
            rw [mul_inv_cancel₀ (𝒜.ne_zero i (φ i)), map_one]
        _ = O.valuation (𝒜.t i (φ i)) * O.valuation (𝒜.t i (φ i))⁻¹ := map_mul _ _ _
        _ ≤ 1 * O.valuation (𝒜.t i (φ i))⁻¹ := by gcongr
        _ = _ := one_mul _)
    F z w hgen (fun i => i.elim)
  have hB : 1 ≤ w.bound (factorial_2 (G (G g))) := ((hL F).2.1 w _ 1).1
  have zmodDef_48 : z.val (𝒜.t i₀ (φ i₀))⁻¹ = (z.val (𝒜.t i₀ (φ i₀)))⁻¹ :=
    abs_ne_zero_lem z (hgen _ (abelian_heights_prop_lem_178 (h₁.trans h₂) (hsize.2 i₀ (φ i₀))))
      (hgen _ (abelian_heights_prop_lem_178 h₂ (hinv i₀))) (𝒜.ne_zero i₀ (φ i₀))
  have hmax : w.norm (P.value_2 (𝒜.t i₀ (φ i₀))) ≤ w.bound (factorial_2 (G (G g))) := by
    obtain ⟨-, h_norm_hyp_80, sum_le_lem_332, -⟩ := (hL F).1 w (P.value_2 (𝒜.t i₀ (φ i₀))) 0
    rw [zmodDef_48, h_step_hyp_8818, h_norm_hyp_80] at hi₀
    rcases sum_le_lem_332.eq_or_lt with h0 | hpos
    · rw [← h0]; exact zero_le_one.trans hB
    · rwa [← div_eq_mul_inv, one_le_div hpos] at hi₀
  exact (h_step_hyp_7160.2 i₀ (h_eq_hyp_6392 i₀) _ hB (fun j => (hφ i₀ j).trans hmax) j).trans
    (abelian_heights_le_lem_422 hL w h₃)

end Arithmetic2.CompleteVarieties
