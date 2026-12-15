module
public import Proofs.CoreArithmetic.CoreArithmeticNs2408ConvexMeasureNs1966
public import Proofs.CombinatoricsGraph.PolynomialRingsNs2126CombinatoricsGraphInj
public import Proofs.PolynomialRings.PolynomialRingsNs2126PolynomialRings1064
public import Proofs.PolynomialRings.PolynomialRingsNs2126Eq96
public import Proofs.ArtinGalois.PolynomialRingsNs2126ArtinGaloisClosure
public import Proofs.PolynomialRings.PolynomialRingsNs2126Iff260

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.CoreArithmeticNs2408.PolynomialRingsNs2126
open Dual IsLocalRing
open scoped NNReal

section MatrixLinearNs726
variable {Φ : Type} [Field Φ] (w : Valuation Φ ℝ≥0)

private theorem val_eq_zero_lem_20 {x : Φ} (h : w x ≤ 1) : polynomialRingsDef_1170 w x = residue w.valuationSubring ⟨x, h⟩ := dif_pos h

private theorem polynomial_rings_iff_lem_566 {x : Φ} (h : ¬w x ≤ 1) : polynomialRingsDef_1170 w x = 0 := dif_neg h

private theorem ideal_iff_lem_112 {x : Φ} (h : w x ≤ 1) : polynomialRingsDef_1170 w x = 0 ↔ w x < 1 := by
  rw [val_eq_zero_lem_20 w h, residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]

private theorem polynomial_rings_eq_zero_lem_280 : polynomialRingsDef_1170 w 0 = 0 := (ideal_iff_lem_112 w (by simp)).2 (by simp)

private theorem val_le_lem_132 : polynomialRingsDef_1170 w 1 = 1 := by
  rw [val_eq_zero_lem_20 w (by simp)]
  exact map_one (residue w.valuationSubring)

private theorem polynomial_rings_eq_lem_3710 {x y : Φ} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    polynomialRingsDef_1170 w (x + y) = polynomialRingsDef_1170 w x + polynomialRingsDef_1170 w y := by
  rw [val_eq_zero_lem_20 w hx, val_eq_zero_lem_20 w hy, val_eq_zero_lem_20 w ((w.map_add x y).trans (max_le hx hy))]
  exact map_add (residue w.valuationSubring) ⟨x, hx⟩ ⟨y, hy⟩

private theorem polynomial_rings_eq_lem_2366 {x y : Φ} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    polynomialRingsDef_1170 w (x * y) = polynomialRingsDef_1170 w x * polynomialRingsDef_1170 w y := by
  rw [val_eq_zero_lem_20 w hx, val_eq_zero_lem_20 w hy, val_eq_zero_lem_20 w ((w.map_mul x y).trans_le (mul_le_one' hx hy))]
  exact map_mul (residue w.valuationSubring) ⟨x, hx⟩ ⟨y, hy⟩

private theorem val_iff_lem_212 {x : Φ} (hx : w x ≤ 1) : polynomialRingsDef_1170 w (-x) = -polynomialRingsDef_1170 w x := by
  rw [val_eq_zero_lem_20 w hx, val_eq_zero_lem_20 w (by rwa [Valuation.map_neg])]
  exact map_neg (residue w.valuationSubring) ⟨x, hx⟩

private theorem polynomial_rings_iff_lem_36 {x y : Φ} (hx : w x ≤ 1) (hy : w y ≤ 1) :
    polynomialRingsDef_1170 w x = polynomialRingsDef_1170 w y ↔ w (x - y) < 1 := by
  have hxy : w (x - y) ≤ 1 := (w.map_sub x y).trans (max_le hx hy)
  rw [← ideal_iff_lem_112 w hxy, sub_eq_add_neg, polynomial_rings_eq_lem_3710 w hx (by rwa [Valuation.map_neg]), val_iff_lem_212 w hy,
    ← sub_eq_add_neg, sub_eq_zero]

private theorem val_le_lem_14 {S : Set Φ} {x : Φ} (hx : x ∈ S) : polynomialRingsDef_1170 w x ∈ IsValAbsLePred2 w S := by
  by_cases h : w x ≤ 1
  · exact Subfield.subset_closure ⟨x, ⟨hx, h⟩, rfl⟩
  · rw [polynomial_rings_iff_lem_566 w h]
    exact zero_mem _

end MatrixLinearNs726

section Map
variable {F Φ : Type} [Field F] [Field Φ] (v : Valuation F ℝ≥0) (w : Valuation Φ ℝ≥0) (l : F →+* Φ)
  (hl : ∀ x, w (l x) = v x)

def valDef_4 : v.valuationSubring →+* w.valuationSubring where
  toFun x := ⟨l x.1, show w (l x.1) ≤ 1 by rw [hl]; exact x.2⟩
  map_one' := Subtype.ext (map_one l)
  map_mul' x y := Subtype.ext (map_mul l x.1 y.1)
  map_zero' := Subtype.ext (map_zero l)
  map_add' x y := Subtype.ext (map_add l x.1 y.1)

instance : IsLocalHom (valDef_4 v w l hl) := ⟨fun x hx => by
  by_contra h
  have h1 : x ∈ maximalIdeal v.valuationSubring := (mem_maximalIdeal x).2 h
  rw [Valuation.mem_maximalIdeal_iff] at h1
  have h2 : valDef_4 v w l hl x ∈ maximalIdeal w.valuationSubring := by
    rw [Valuation.mem_maximalIdeal_iff]
    show w (l x.1) < 1
    rw [hl]
    exact h1
  exact (mem_maximalIdeal _).1 h2 hx⟩

def valDef_24 : ResidueField v.valuationSubring →+* ResidueField w.valuationSubring :=
  ResidueField.map (valDef_4 v w l hl)

private theorem polynomial_rings_le_lem_746 (x : F) : valDef_24 v w l hl (polynomialRingsDef_1170 v x) = polynomialRingsDef_1170 w (l x) := by
  by_cases h : v x ≤ 1
  · rw [val_eq_zero_lem_20 v h, val_eq_zero_lem_20 w (show w (l x) ≤ 1 by rw [hl]; exact h), valDef_24,
      ResidueField.map_residue]
    rfl
  · rw [polynomial_rings_iff_lem_566 v h, polynomial_rings_iff_lem_566 w (by rwa [hl]), map_zero]

end Map

theorem polynomial_rings_eq_lem_4560 (h_step_hyp_260 : PolynomialRingsNs1914) : IsCoreArithmeticEqPred442 := by
  intro facts hPL hFG prop_fld_480 h_step_hyp_46990 h_step_hyp_61286 hLP F Φ _ _ _ _ a b c s w g hab hw h_supp_mem_hyp_54 h_step_hyp_52664 h_step_hyp_28100 submodule_le_lem_172
  classical
  obtain ⟨MatrixLinearNs862, h_step_hyp_35408⟩ := h_step_hyp_52664
  obtain ⟨sumDef_210, h_mem_hyp_1064⟩ := h_step_hyp_28100
  have h_step_hyp_53832 : ∀ j, w (a (MatrixLinearNs862 j)) ≤ 1 := fun j => h_step_hyp_35408.frame.mem j
  have h_step_hyp_45072 : ∀ j, w (c (sumDef_210 j)) ≤ 1 := fun j => h_mem_hyp_1064.frame.mem j
  set K := IsValAbsLePred2 w (Set.range (b : F →+* Φ)) with hK
  have hind : AlgebraicIndependent K (polynomialRingsDef_1170 w ∘ a ∘ MatrixLinearNs862) :=
    (polynomial_rings_eq_lem_5180 F Φ b w g (a ∘ MatrixLinearNs862) h_step_hyp_53832).mp ((prop_fld_480 F F Φ a b s w hw h_supp_mem_hyp_54).2.1 g MatrixLinearNs862 h_step_hyp_35408.matrix_linear_dvd_of_ideal_prime_lem)
  have h_lin_indep_not_hyp : ¬AlgebraicIndependent K (polynomialRingsDef_1170 w ∘ c ∘ sumDef_210) := fun h =>
    submodule_le_lem_172 (hFG F F Φ c b s w hw g sumDef_210 ⟨sumDef_210, h_mem_hyp_1064⟩ ((polynomial_rings_eq_lem_5180 F Φ b w g (c ∘ sumDef_210) h_step_hyp_45072).mpr h))
  obtain ⟨κ', i, h_step_hyp_35698, h_step_hyp_2476, hclosed, matrix_linear_mem_lem_1702⟩ := combinatorics_graph_eq_lem_1076 _ K g _ _ hind h_lin_indep_not_hyp
  have h_step_hyp_24762 : ∀ f, w (c f) ≤ 1 → polynomialRingsDef_1170 w (c f) ∈ κ' := fun f hf =>
    hclosed _ (artin_galois_prop_lem_802 (Subfield.closure_le.mpr h_step_hyp_2476) (h_step_hyp_260 F Φ c s w g sumDef_210 h_mem_hyp_1064 f hf))
  obtain ⟨Ω, _, _, _, w₀, l, S, hw₀, hl, hres, hS⟩ :=
    artin_galois_eq_lem_2516 facts.core_arithmetic_eq_lem_17754 facts.core_arithmetic_eq_lem_17382 Φ s w hw
  have hl' : ∀ x, w₀ (l x) = w x := fun x => DFunLike.congr_fun hl x
  set θ := valDef_24 w w₀ (l : Φ →+* Ω) hl' with h_step_hyp_38700
  have hθ : ∀ x, θ (polynomialRingsDef_1170 w x) = polynomialRingsDef_1170 w₀ (l x) := polynomial_rings_le_lem_746 w w₀ (l : Φ →+* Ω) hl'
  have hS1 : w₀ S ≤ 1 := by
    have h := hS (MvPolynomial.X 0)
    simp [MvPolynomial.support_X] at h
    exact h.le
  have h_step_hyp_8676 : Transcendental (IsValAbsLePred2 w₀ (Set.range (l : Φ →+* Ω))) (polynomialRingsDef_1170 w₀ S) :=
    algebraicIndependent_unique_type_iff.mp
      ((polynomial_rings_eq_lem_5180 Φ Ω l w₀ 1 ![S] (fun j => by rw [Subsingleton.elim j 0]; exact hS1)).mp hS)
  have h_step_hyp_34214 : θ.fieldRange ≤ IsValAbsLePred2 w₀ (Set.range (l : Φ →+* Ω)) := by
    rintro _ ⟨z, rfl⟩
    obtain ⟨x, rfl⟩ := residue_surjective z
    have hx : residue w.valuationSubring x = polynomialRingsDef_1170 w x := (val_eq_zero_lem_20 w x.2).symm
    rw [hx, hθ]
    exact val_le_lem_14 w₀ ⟨(x : Φ), rfl⟩
  have h_step_hyp_19756 : Transcendental θ.fieldRange (polynomialRingsDef_1170 w₀ S) := fun h => h_step_hyp_8676 (artin_galois_prop_lem_802 h_step_hyp_34214 h)
  haveI := hres
  obtain ⟨ι, h_step_hyp_24174, h_step_hyp_3974⟩ := polynomial_rings_eq_lem_662 _ _ κ' (polynomialRingsDef_1170 w (a (MatrixLinearNs862 i))) θ (polynomialRingsDef_1170 w₀ S) matrix_linear_mem_lem_1702 h_step_hyp_19756
  have h_mem_hyp_3852 : ∀ x, polynomialRingsDef_1170 w x ∈ κ' → ι (polynomialRingsDef_1170 w x) = polynomialRingsDef_1170 w₀ (l x) := fun x hx => by
    rw [h_step_hyp_24174 _ hx, hθ]
  have h_ne_zero_hyp_914 : ∀ e, ι (polynomialRingsDef_1170 w (b e)) = polynomialRingsDef_1170 w₀ (l (b e)) := fun e =>
    h_mem_hyp_3852 _ (h_step_hyp_35698 (val_le_lem_14 w ⟨e, rfl⟩))
  let ιF : (mvpolyPolyDerivDef_50 w a).valuationSubring →+* ResidueField w₀.valuationSubring :=
    ι.comp ((residue w.valuationSubring).comp (valDef_4 (mvpolyPolyDerivDef_50 w a) w (a : F →+* Φ) fun _ => rfl))
  have h_iff_hyp_24 : ∀ x : (mvpolyPolyDerivDef_50 w a).valuationSubring, w (a x) ≤ 1 := fun x => x.2
  have h_step_hyp_39624 : ∀ x : (mvpolyPolyDerivDef_50 w a).valuationSubring, ιF x = ι (polynomialRingsDef_1170 w (a x)) := fun x => by
    show ι (residue _ _) = _
    rw [val_eq_zero_lem_20 w (h_iff_hyp_24 x)]
    rfl
  obtain ⟨a', h_step_hyp_46052, h_step_hyp_44048⟩ := hLP F s (mvpolyPolyDerivDef_50 w a) g Ω w₀ ιF ⟨MatrixLinearNs862, h_step_hyp_35408⟩ hw₀
    (fun x => by rw [h_step_hyp_39624, map_eq_zero_iff ι ι.injective]; exact ideal_iff_lem_112 w (h_iff_hyp_24 x))
    (fun q h h' => by
      rw [h_step_hyp_39624]
      show ι (polynomialRingsDef_1170 w (a (algebraMap ArtinGaloisStruct462 F q))) = _
      rw [a.commutes, ← b.commutes, h_ne_zero_hyp_914, b.commutes, l.commutes,
        val_eq_zero_lem_20 w₀ (h' : w₀ (algebraMap ArtinGaloisStruct462 Ω q) ≤ 1)])
  have h_step_hyp_61158 : ∀ x, w₀ (a' x) = w (a x) := fun x => DFunLike.congr_fun h_step_hyp_46052 x
  have h_step_hyp_7168 : ∀ x, w (a x) ≤ 1 → polynomialRingsDef_1170 w₀ (a' x) = ι (polynomialRingsDef_1170 w (a x)) := fun x hx => by
    have hx' : w₀ (a' x) ≤ 1 := by rw [h_step_hyp_61158]; exact hx
    rw [val_eq_zero_lem_20 w₀ hx', ← h_step_hyp_44048 x hx hx']
    exact h_step_hyp_39624 ⟨x, hx⟩
  let lb : F →+* Ω := ((l.comp b : F →ₐ[ArtinGaloisStruct462] Ω) : F →+* Ω)
  have h_le_hyp_8966 : K ≤ (IsValAbsLePred2 w₀ (Set.range lb)).comap ι := Subfield.closure_le.mpr (by
    rintro _ ⟨x, ⟨⟨e, rfl⟩, -⟩, rfl⟩
    show ι (polynomialRingsDef_1170 w (b e)) ∈ IsValAbsLePred2 w₀ (Set.range lb)
    rw [h_ne_zero_hyp_914]
    exact val_le_lem_14 w₀ ⟨e, rfl⟩)
  have h_ne_zero_hyp_1758 : IsValAbsLePred2 w₀ (Set.range lb) ≤ K.map ι := Subfield.closure_le.mpr (by
    rintro _ ⟨y, ⟨⟨e, rfl⟩, -⟩, rfl⟩
    exact ⟨polynomialRingsDef_1170 w (b e), val_le_lem_14 w ⟨e, rfl⟩, h_ne_zero_hyp_914 e⟩)
  let artinGaloisDef_710 : K →+* IsValAbsLePred2 w₀ (Set.range lb) :=
    { toFun := fun k => ⟨ι k, h_le_hyp_8966 k.2⟩, map_one' := Subtype.ext (map_one ι),
      map_mul' := fun x y => Subtype.ext (map_mul ι x.1 y.1), map_zero' := Subtype.ext (map_zero ι),
      map_add' := fun x y => Subtype.ext (map_add ι x.1 y.1) }
  have hfK : Function.Surjective artinGaloisDef_710 := fun y => by
    obtain ⟨k, hk, h_mvpoly_poly_hyp_4⟩ := h_ne_zero_hyp_1758 y.2
    exact ⟨⟨k, hk⟩, Subtype.ext h_mvpoly_poly_hyp_4⟩
  have h_step_hyp_14118 : polynomialRingsDef_1170 w₀ ∘ a' ∘ MatrixLinearNs862 = ι ∘ (polynomialRingsDef_1170 w ∘ a ∘ MatrixLinearNs862) := funext fun j => h_step_hyp_7168 _ (h_step_hyp_53832 j)
  have h_exp_lt_hyp_12 : IsArtinGaloisEqPred516 (l.comp b) w₀ (a' ∘ MatrixLinearNs862) := by
    refine (polynomial_rings_eq_lem_5180 F Ω lb w₀ g (a' ∘ MatrixLinearNs862) (fun j => (h_step_hyp_61158 _).trans_le (h_step_hyp_53832 j))).mpr ?_
    rw [h_step_hyp_14118]
    exact hind.ringHom_of_comp_eq artinGaloisDef_710 ι hfK ι.injective (RingHom.ext fun _ => rfl)
  have h_step_hyp_19316 : IsArtinGaloisExistsPred214 s g (mvpolyPolyDerivDef_50 w₀ a') := by rw [h_step_hyp_46052]; exact ⟨MatrixLinearNs862, h_step_hyp_35408⟩
  have h_step_hyp_58656 : WittSubspaceNs64 s w₀ a' (l.comp b) := hFG F F Ω a' (l.comp b) s w₀ hw₀ g MatrixLinearNs862 h_step_hyp_19316 h_exp_lt_hyp_12
  have hdisj : PolynomialRingsNs102 a' (l.comp b) := (prop_fld_480 F F Ω a' (l.comp b) s w₀ hw₀ h_step_hyp_58656).2.2 g h_step_hyp_19316
  obtain ⟨l', hl'a, h_step_hyp_21514⟩ := ((hPL F F).2 Ω a' (l.comp b)).2.2 Φ a b hab hdisj
  have hla : ∀ x, l' (a x) = a' x := fun x => DFunLike.congr_fun hl'a x
  have hlb : ∀ x, l' (b x) = l (b x) := fun x => DFunLike.congr_fun h_step_hyp_21514 x
  have hw' : IsArtinGaloisExistsPred20 s (mvpolyPolyDerivDef_50 w₀ l') :=
    ⟨fun q => by show w₀ (l' _) = _; rw [l'.commutes]; exact hw₀.1 q, fun x => hw₀.2 (l' x)⟩
  have h_step_hyp_56756 : WittSubspaceNs64 s (mvpolyPolyDerivDef_50 w₀ l') a b := by
    intro n x hx e
    have h1 := h_step_hyp_58656 n x (fun q => by rw [← hla]; exact hx q) e
    show w₀ (l' (∑ i, a (x i) * b (e i))) = Finset.univ.sup fun i => w₀ (l' (b (e i)))
    simp only [map_sum, map_mul, hla, hlb]
    exact h1
  have h_step_hyp_49310 : mvpolyPolyDerivDef_50 w₀ l' = w := h_step_hyp_61286 F F Φ a b s w hw g (mvpolyPolyDerivDef_50 w₀ l') hw' hab ⟨MatrixLinearNs862, h_step_hyp_35408⟩ h_supp_mem_hyp_54 h_step_hyp_56756
    (Valuation.ext fun x => by show w₀ (l' (a x)) = w (a x); rw [hla]; exact h_step_hyp_61158 x)
    (Valuation.ext fun x => by show w₀ (l' (b x)) = w (b x); rw [hlb]; exact hl' (b x))
  have h_step_hyp_32000 : ∀ y, w₀ (l' y) = w y := fun y => DFunLike.congr_fun h_step_hyp_49310 y
  obtain ⟨hfr, -⟩ := h_step_hyp_46990 F F Φ a b s w hw g hab ⟨MatrixLinearNs862, h_step_hyp_35408⟩ h_supp_mem_hyp_54
  have hgen : ∀ y ∈ Subring.closure ((a : F → Φ) '' {x | w (a x) ≤ 1} ∪ (b : F → Φ) '' {x | w (b x) ≤ 1}),
      w y ≤ 1 ∧ polynomialRingsDef_1170 w₀ (l' y) = ι (polynomialRingsDef_1170 w y) := by
    intro y hy
    induction hy using Subring.closure_induction with
    | mem y hy =>
      rcases hy with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩
      · exact ⟨hx, by rw [hla]; exact h_step_hyp_7168 x hx⟩
      · exact ⟨hx, by rw [hlb, h_ne_zero_hyp_914]⟩
    | zero => exact ⟨by simp, by rw [map_zero, polynomial_rings_eq_zero_lem_280 w₀, polynomial_rings_eq_zero_lem_280 w, map_zero]⟩
    | one => exact ⟨by simp, by rw [map_one, val_le_lem_132 w₀, val_le_lem_132 w, map_one]⟩
    | add y z _ _ hy hz =>
      exact ⟨(w.map_add y z).trans (max_le hy.1 hz.1), by
        rw [map_add, polynomial_rings_eq_lem_3710 w₀ ((h_step_hyp_32000 y).trans_le hy.1) ((h_step_hyp_32000 z).trans_le hz.1), polynomial_rings_eq_lem_3710 w hy.1 hz.1,
          map_add, hy.2, hz.2]⟩
    | neg y _ hy =>
      exact ⟨by rw [Valuation.map_neg]; exact hy.1, by
        rw [map_neg, val_iff_lem_212 w₀ ((h_step_hyp_32000 y).trans_le hy.1), val_iff_lem_212 w hy.1, map_neg, hy.2]⟩
    | mul y z _ _ hy hz =>
      exact ⟨(w.map_mul y z).trans_le (mul_le_one' hy.1 hz.1), by
        rw [map_mul, polynomial_rings_eq_lem_2366 w₀ ((h_step_hyp_32000 y).trans_le hy.1) ((h_step_hyp_32000 z).trans_le hz.1), polynomial_rings_eq_lem_2366 w hy.1 hz.1,
          map_mul, hy.2, hz.2]⟩
  have hint : ∀ y, w y ≤ 1 → polynomialRingsDef_1170 w₀ (l' y) = ι (polynomialRingsDef_1170 w y) := by
    intro y hy
    obtain ⟨n, hn, d, hd, core_arithmetic_eq_lem_3242, h_step_hyp_37684⟩ := hfr y (Set.mem_univ y) hy
    have hn' := hgen n hn
    have hd' := hgen d hd
    have h_mem_hyp_4368 : ι (polynomialRingsDef_1170 w d) ≠ 0 := by
      rw [Ne, map_eq_zero_iff ι ι.injective, ideal_iff_lem_112 w hd'.1, core_arithmetic_eq_lem_3242]
      exact lt_irrefl 1
    have h1 : polynomialRingsDef_1170 w₀ (l' y) * ι (polynomialRingsDef_1170 w d) = ι (polynomialRingsDef_1170 w y) * ι (polynomialRingsDef_1170 w d) := by
      calc polynomialRingsDef_1170 w₀ (l' y) * ι (polynomialRingsDef_1170 w d) = polynomialRingsDef_1170 w₀ (l' y) * polynomialRingsDef_1170 w₀ (l' d) := by rw [hd'.2]
        _ = polynomialRingsDef_1170 w₀ (l' (y * d)) := by
          rw [map_mul, polynomial_rings_eq_lem_2366 w₀ ((h_step_hyp_32000 y).trans_le hy) ((h_step_hyp_32000 d).trans_le hd'.1)]
        _ = ι (polynomialRingsDef_1170 w (y * d)) := by rw [h_step_hyp_37684]; exact hn'.2
        _ = ι (polynomialRingsDef_1170 w y) * ι (polynomialRingsDef_1170 w d) := by rw [polynomial_rings_eq_lem_2366 w hy hd'.1, map_mul]
    exact mul_right_cancel₀ h_mem_hyp_4368 h1
  have hcong : ∀ f, w (c f) ≤ 1 → w₀ (l' (c f) - l (c f)) < 1 := fun f hf => by
    rw [← polynomial_rings_iff_lem_36 w₀ ((h_step_hyp_32000 _).trans_le hf) ((hl' _).trans_le hf), hint _ hf, h_mem_hyp_3852 _ (h_step_hyp_24762 f hf)]
  refine ⟨Ω, inferInstance, inferInstance, w₀, l, l', hw₀, hl, h_step_hyp_49310, h_step_hyp_21514, hcong, MatrixLinearNs862 i, ?_⟩
  refine (polynomial_rings_eq_lem_5180 F Ω ((l.comp a : F →ₐ[ArtinGaloisStruct462] Ω) : F →+* Ω) w₀ 1 ![l' (a (MatrixLinearNs862 i))]
    (fun j => by rw [Subsingleton.elim j 0]; exact (h_step_hyp_32000 _).trans_le (h_step_hyp_53832 i))).mpr ?_
  refine algebraicIndependent_unique_type_iff.mpr ?_
  show Transcendental _ (polynomialRingsDef_1170 w₀ (l' (a (MatrixLinearNs862 i))))
  rw [hint _ (h_step_hyp_53832 i), h_step_hyp_3974]
  exact fun h => h_step_hyp_8676 (artin_galois_prop_lem_802
    (Subfield.closure_mono (Set.image_mono (by rintro y ⟨⟨x, hx⟩, hy⟩; exact ⟨⟨a x, hx⟩, hy⟩))) h)

end Arithmetic2.AbelianHeights.CoreArithmeticNs2408.PolynomialRingsNs2126

namespace Arithmetic2.AbelianHeights.CoreArithmeticNs2408

public theorem polynomial_rings_eq_lem_1714 : IsCoreArithmeticEqPred442 := PolynomialRingsNs2126.polynomial_rings_eq_lem_4560 PolynomialRingsNs2126.polynomial_rings_eq_lem_5548

end Arithmetic2.AbelianHeights.CoreArithmeticNs2408
