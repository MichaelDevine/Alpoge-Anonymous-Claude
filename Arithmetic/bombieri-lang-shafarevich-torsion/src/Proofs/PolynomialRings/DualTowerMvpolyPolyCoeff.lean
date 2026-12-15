module
public import Proofs.ArtinGalois.ArtinGaloisUnitsNsUnitsIff2

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.Dual
namespace PolynomialRingsTowerNs
open IsLocalRing ArtinGaloisUnitsNs
open scoped NNReal

section IsAnalyticExistsPred4
variable {K : Type} [Field K] (u : Valuation K ℝ≥0)

theorem mvpoly_poly_coeff_exists_lem_54 {σ : Type} (P : MvPolynomial σ K) (hP : P ≠ 0) :
    ∃ (c : K) (Q : MvPolynomial σ u.valuationSubring), c ≠ 0 ∧
      P = MvPolynomial.C c * Q.map u.valuationSubring.subtype ∧ ∃ d, u (Q.coeff d : K) = 1 := by
  classical
  have coeff_ne_zero_of_val_lem : P.support.Nonempty :=
    Finset.nonempty_iff_ne_empty.2 fun h => hP (MvPolynomial.support_eq_empty.1 h)
  obtain ⟨d₀, h₀, hmax⟩ := P.support.exists_max_image (fun d => u (P.coeff d)) coeff_ne_zero_of_val_lem
  set c := P.coeff d₀ with h_step_hyp_53444
  have hc0 : c ≠ 0 := MvPolynomial.mem_support_iff.1 h₀
  have hpos : 0 < u c := pos_iff_ne_zero.2 ((Valuation.ne_zero_iff u).2 hc0)
  have hle : ∀ d, u (P.coeff d) ≤ u c := fun d => by
    by_cases hd : P.coeff d = 0
    · simp [hd]
    · exact hmax d (MvPolynomial.mem_support_iff.2 hd)
  have hmem : MvPolynomial.C c⁻¹ * P ∈ Set.range (MvPolynomial.map u.valuationSubring.subtype) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro a ha
    obtain ⟨d, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 ha
    refine ⟨⟨_, ?_⟩, rfl⟩
    show u ((MvPolynomial.C c⁻¹ * P).coeff d) ≤ 1
    rw [MvPolynomial.coeff_C_mul, map_mul, map_inv₀]
    exact (inv_mul_le_one₀ hpos).2 (hle d)
  obtain ⟨Q, hQ⟩ := hmem
  refine ⟨c, Q, hc0, ?_, d₀, ?_⟩
  · rw [hQ, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc0, map_one, one_mul]
  · have := congrArg (fun p : MvPolynomial σ K => p.coeff d₀) hQ
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul, ← h_step_hyp_53444] at this
    change u (u.valuationSubring.subtype (Q.coeff d₀)) = 1
    rw [this, map_mul, map_inv₀, inv_mul_cancel₀ hpos.ne']

end IsAnalyticExistsPred4

section Tower
variable {E F : Type} [Field E] [Field F] [Algebra E F] (v : Valuation F ℝ≥0)

def IsValLePred24 : (v.comap (algebraMap E F)).valuationSubring →+* v.valuationSubring :=
  ((algebraMap E F).comp (v.comap (algebraMap E F)).valuationSubring.subtype).codRestrict
    v.valuationSubring fun a => by
      show v (algebraMap E F (a : E)) ≤ 1
      exact a.2

theorem polynomial_rings_prop_of_val_lem_2 (a : (v.comap (algebraMap E F)).valuationSubring) :
    ((IsValLePred24 (E := E) v a : v.valuationSubring) : F) = algebraMap E F a := rfl

instance : IsLocalHom (IsValLePred24 (E := E) v) := ⟨fun a ha => by
  rw [ArtinGaloisUnitsNs.val_iff_lem_2] at ha ⊢
  exact ha⟩

def IsValAbsLePred2 : Subfield (ResidueField v.valuationSubring) :=
  (ResidueField.map (IsValLePred24 (E := E) v)).fieldRange

theorem polynomial_rings_mem_of_val_lem_28 {y : ResidueField v.valuationSubring} :
    y ∈ IsValAbsLePred2 (E := E) v ↔ ∃ a, residue _ (IsValLePred24 (E := E) v a) = y := by
  rw [IsValAbsLePred2, RingHom.mem_fieldRange]
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨c, rfl⟩ := residue_surjective z
    exact ⟨c, (ResidueField.map_residue _ _).symm⟩
  · rintro ⟨c, rfl⟩
    exact ⟨residue _ c, ResidueField.map_residue _ _⟩

def valDef_8 : (v.comap (algebraMap E F)).valuationSubring →+* IsValAbsLePred2 (E := E) v :=
  (ResidueField.map (IsValLePred24 (E := E) v)).rangeRestrictField.comp (residue _)

theorem polynomial_rings_prop_of_val_lem_16 (a : (v.comap (algebraMap E F)).valuationSubring) :
    ((valDef_8 (E := E) v a : IsValAbsLePred2 (E := E) v) : ResidueField v.valuationSubring) = residue _ (IsValLePred24 (E := E) v a) :=
  ResidueField.map_residue _ _

theorem polynomial_rings_prop_of_val_lem_14 (a : (v.comap (algebraMap E F)).valuationSubring) :
    valDef_8 (E := E) v a = 0 ↔ v (algebraMap E F a) < 1 := by
  rw [← ZeroMemClass.coe_eq_zero, polynomial_rings_prop_of_val_lem_16, ArtinGaloisUnitsNs.val_iff_lem_16, polynomial_rings_prop_of_val_lem_2]

theorem polynomial_rings_prop_lem_734 {ι : Type} (y : ι → F) (hy : ∀ i, v (y i) ≤ 1)
    (h : AlgebraicIndependent (IsValAbsLePred2 (E := E) v) fun i => residue v.valuationSubring ⟨y i, hy i⟩) :
    AlgebraicIndependent E y := by
  rw [algebraicIndependent_iff]
  intro P hP
  by_contra coeff_ne_zero_of_val_lem
  obtain ⟨c, Q, hc0, hPQ, d, hd⟩ := mvpoly_poly_coeff_exists_lem_54 (v.comap (algebraMap E F)) P coeff_ne_zero_of_val_lem
  let y' : ι → v.valuationSubring := fun i => ⟨y i, hy i⟩
  have hcoe : ((MvPolynomial.eval₂ (IsValLePred24 (E := E) v) y' Q : v.valuationSubring) : F) =
      MvPolynomial.aeval y (Q.map (v.comap (algebraMap E F)).valuationSubring.subtype) := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    exact MvPolynomial.eval₂_comp_left v.valuationSubring.subtype (IsValLePred24 (E := E) v) y' Q
  have hres : residue _ (MvPolynomial.eval₂ (IsValLePred24 (E := E) v) y' Q) =
      MvPolynomial.aeval (fun i => residue _ (y' i)) (Q.map (valDef_8 (E := E) v)) := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.eval₂_comp_left]
    congr 1
  have h0 : MvPolynomial.aeval y (Q.map (v.comap (algebraMap E F)).valuationSubring.subtype) = 0 := by
    rw [hPQ, map_mul, MvPolynomial.aeval_C] at hP
    exact (mul_eq_zero.1 hP).resolve_left ((map_ne_zero (algebraMap E F)).2 hc0)
  have h1 : MvPolynomial.aeval (fun i => residue _ (y' i)) (Q.map (valDef_8 (E := E) v)) = 0 := by
    rw [← hres, ArtinGaloisUnitsNs.val_iff_lem_16, hcoe, h0, map_zero]
    exact zero_lt_one
  have h2 := congrArg (fun p : MvPolynomial ι (IsValAbsLePred2 (E := E) v) => p.coeff d) ((algebraicIndependent_iff.1 h) _ h1)
  simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at h2
  rw [polynomial_rings_prop_of_val_lem_14] at h2
  exact (ne_of_lt h2) hd

end Tower

theorem polynomial_rings_prop_lem_908 {K : Type} [Field K] [Algebra ArtinGaloisStruct462 K] {n : ℕ} {y : Fin n → K}
    (h : LinearRecurrenceNs4 ArtinGaloisStruct462 y) : IsTranscendenceBasis ArtinGaloisStruct462 y := by
  refine h.1.isTranscendenceBasis_iff_isAlgebraic.mpr ?_
  rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
  haveI := h.2
  infer_instance

theorem polynomial_rings_eq_zero_lem_12 {F : Type} [Field F] [Algebra ArtinGaloisStruct462 F] {s : ArtinGaloisDefsNs6} {v : Valuation F ℝ≥0} {G : ℕ}
    {T : Fin G → F} (hG : ArtinGaloisNs1820 s.v v T) (c : ArtinGaloisStruct462) : v (algebraMap ArtinGaloisStruct462 F c) = s.v c := by
  classical
  have h := hG (MvPolynomial.C c)
  rw [MvPolynomial.aeval_C] at h
  rw [h]
  by_cases h0 : c = 0
  · simp [h0]
  refine le_antisymm (Finset.sup_le fun d _ => ?_) (Finset.le_sup_of_le (b := 0) ?_ ?_)
  · rw [MvPolynomial.coeff_C]
    split_ifs <;> simp
  · simp [MvPolynomial.mem_support_iff, h0]
  · simp

theorem polynomial_rings_le_lem_1044 {F : Type} [Field F] [Algebra ArtinGaloisStruct462 F] {s : ArtinGaloisDefsNs6} {v : Valuation F ℝ≥0} {G : ℕ}
    {T : Fin G → F} (hG : ArtinGaloisNs1820 s.v v T) (i : Fin G) : v (T i) ≤ 1 := by
  classical
  have h := hG (MvPolynomial.X i)
  rw [MvPolynomial.aeval_X] at h
  rw [h]
  refine Finset.sup_le fun d _ => ?_
  rw [MvPolynomial.coeff_X']
  split_ifs <;> simp

end PolynomialRingsTowerNs

open PolynomialRingsTowerNs ArtinGaloisUnitsNs IsLocalRing in
public theorem polynomial_rings_eq_lem_2320 : IsCoreArithmeticEqPred2016 := by
  intro h_step_hyp_48964 E F _ _ _ _ _ _ s v g G x T hx hT hG
  classical
  have hc : ∀ c, v (algebraMap ArtinGaloisStruct462 F c) = s.v c := polynomial_rings_eq_zero_lem_12 hG
  have val_fld_5822 : ∀ i, v (T i) ≤ 1 := polynomial_rings_le_lem_1044 hG
  have h_le_hyp_14978 : IsValIffPred12 s v hc ≤ IsValAbsLePred2 (E := E) v := by
    intro y hy
    obtain ⟨c, rfl⟩ := (val_eq_lem_56 s v hc).1 hy
    refine (polynomial_rings_mem_of_val_lem_28 v).2 ⟨⟨algebraMap ArtinGaloisStruct462 E c, ?_⟩, ?_⟩
    · show v (algebraMap E F (algebraMap ArtinGaloisStruct462 E c)) ≤ 1
      rw [← IsScalarTower.algebraMap_apply, hc]
      exact c.2
    · congr 1
      exact Subtype.ext (IsScalarTower.algebraMap_apply ArtinGaloisStruct462 E F c).symm
  set k := IsValIffPred12 s v hc
  set K := IsValAbsLePred2 (E := E) v
  letI : Algebra k K := (Subfield.inclusion h_le_hyp_14978).toAlgebra
  haveI : IsScalarTower k K (ResidueField v.valuationSubring) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hE : Algebra.trdeg ArtinGaloisStruct462 E = g := by
    rw [← (polynomial_rings_prop_lem_908 hx).cardinalMk_eq_trdeg, Cardinal.mk_fin]
  have hF : Algebra.trdeg ArtinGaloisStruct462 F = G := by
    rw [← (polynomial_rings_prop_lem_908 hT).cardinalMk_eq_trdeg, Cardinal.mk_fin]
  have hEF : (g : Cardinal) + Algebra.trdeg E F = G := by
    rw [← hE, ← hF]; exact trdeg_add_eq ArtinGaloisStruct462 E (A := F)
  have hκ : (G : Cardinal) ≤ Algebra.trdeg k (ResidueField v.valuationSubring) := by
    simpa using (polynomial_rings_prop_of_mvpoly_poly_lem_244 s v hc T val_fld_5822 hG).cardinalMk_le_trdeg
  have h_step_hyp_13122 : Algebra.trdeg K (ResidueField v.valuationSubring) ≤ Algebra.trdeg E F := by
    obtain ⟨S, hS⟩ := exists_isTranscendenceBasis K (ResidueField v.valuationSubring)
    rw [← hS.cardinalMk_eq_trdeg]
    choose a ha using fun z : S => residue_surjective (z : ResidueField v.valuationSubring)
    have hind := polynomial_rings_prop_lem_734 (E := E) v (fun z => ((a z : v.valuationSubring) : F))
      (fun z => (a z).2) (by convert hS.1 using 1; funext z; exact ha z)
    exact hind.cardinalMk_le_trdeg
  have matrix_linear_le_lem_250 := trdeg_add_eq k K (A := ResidueField v.valuationSubring)
  have hg : (g : Cardinal) ≤ Algebra.trdeg k K := by
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.1 (hlt.trans ((Cardinal.natCast_lt_aleph0 (n := g))))
    have hfin : Algebra.trdeg E F < Cardinal.aleph0 :=
      lt_of_le_of_lt (le_add_self.trans hEF.le) ((Cardinal.natCast_lt_aleph0 (n := G)))
    obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1 hfin
    obtain ⟨m', hm'⟩ := Cardinal.lt_aleph0.1 (h_step_hyp_13122.trans_lt hfin)
    rw [hm] at hEF h_step_hyp_13122
    rw [hm'] at h_step_hyp_13122 matrix_linear_le_lem_250
    rw [hn] at hlt matrix_linear_le_lem_250
    rw [← matrix_linear_le_lem_250] at hκ
    norm_cast at hEF h_step_hyp_13122 hlt hκ
    omega
  obtain ⟨S', hS'⟩ := exists_isTranscendenceBasis k K
  rw [← hS'.cardinalMk_eq_trdeg, ← Cardinal.mk_fin, Cardinal.le_def] at hg
  obtain ⟨f⟩ := hg
  have hz : AlgebraicIndependent k fun i => ((f i : S') : K) := hS'.1.comp f f.injective
  choose a ha using fun i => (polynomial_rings_mem_of_val_lem_28 (E := E) v).1 (f i : S').1.2
  set T' : Fin g → E := fun i => ((a i : (v.comap (algebraMap E F)).valuationSubring) : E)
  have h_step_hyp_49958 : ∀ i, v ((algebraMap E F ∘ T') i) ≤ 1 := fun i => (a i).2
  have hres : AlgebraicIndependent k (IsMvpolyPolyValLePred2 v (algebraMap E F ∘ T') h_step_hyp_49958) := by
    have := hz.map' (f := IsScalarTower.toAlgHom k K (ResidueField v.valuationSubring)) Subtype.val_injective
    convert this using 1
    funext i
    exact ha i
  have h_le_hyp_14450 := polynomial_rings_prop_lem_394 s v hc _ h_step_hyp_49958 hres
  have hGE : ArtinGaloisNs1820 s.v (v.comap (algebraMap E F)) T' := fun P => by
    rw [Valuation.comap_apply, ← MvPolynomial.aeval_algebraMap_apply]
    exact h_le_hyp_14450 P
  have hind : AlgebraicIndependent ArtinGaloisStruct462 T' := by
    rw [algebraicIndependent_iff]
    intro P hP
    have h0 := hGE P
    rw [hP, map_zero] at h0
    by_contra coeff_ne_zero_of_val_lem
    obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 coeff_ne_zero_of_val_lem
    have hle := Finset.le_sup (f := fun d => s.v (P.coeff d)) (MvPolynomial.mem_support_iff.2 hd)
    rw [← h0] at hle
    exact hd ((Valuation.zero_iff _).1 (le_antisymm hle zero_le'))
  exact ⟨T', ((h_step_hyp_48964 ArtinGaloisStruct462 E g x).2.2 hx).2.1 T' hind, hGE⟩

end Arithmetic2.AbelianHeights.Dual
