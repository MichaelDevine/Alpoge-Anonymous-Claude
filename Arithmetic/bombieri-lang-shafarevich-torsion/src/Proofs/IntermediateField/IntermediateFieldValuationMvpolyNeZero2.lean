module
public import Proofs.IntermediateField.IntermediateFieldValuationMvpolyIff

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.Dual
namespace AuxNs4938
open IsLocalRing AuxNs1914
open scoped NNReal

section auxDef_5648
variable {K : Type} [Field K] (u : Valuation K ℝ≥0)

theorem mvpoly_coeff_ne_zero_lem_6 {σ : Type} (P : MvPolynomial σ K) (hP : P ≠ 0) :
    ∃ (c : K) (Q : MvPolynomial σ u.valuationSubring), c ≠ 0 ∧
      P = MvPolynomial.C c * Q.map u.valuationSubring.subtype ∧ ∃ d, u (Q.coeff d : K) = 1 := by
  classical
  have aux_sym_8036 : P.support.Nonempty :=
    Finset.nonempty_iff_ne_empty.2 fun h => hP (MvPolynomial.support_eq_empty.1 h)
  obtain ⟨d₀, h₀, hmax⟩ := P.support.exists_max_image (fun d => u (P.coeff d)) aux_sym_8036
  set c := P.coeff d₀ with h_step_47321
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
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul, ← h_step_47321] at this
    change u (u.valuationSubring.subtype (Q.coeff d₀)) = 1
    rw [this, map_mul, map_inv₀, inv_mul_cancel₀ hpos.ne']

end auxDef_5648

section Tower
variable {E F : Type} [Field E] [Field F] [Algebra E F] (v : Valuation F ℝ≥0)

def ringHomAlgHomComapDef_5 : (v.comap (algebraMap E F)).valuationSubring →+* v.valuationSubring :=
  ((algebraMap E F).comp (v.comap (algebraMap E F)).valuationSubring.subtype).codRestrict
    v.valuationSubring fun a => by
      show v (algebraMap E F (a : E)) ≤ 1
      exact a.2

theorem alg_hom_eq_of_comap_lem (a : (v.comap (algebraMap E F)).valuationSubring) :
    ((ringHomAlgHomComapDef_5 (E := E) v a : v.valuationSubring) : F) = algebraMap E F a := rfl

instance : IsLocalHom (ringHomAlgHomComapDef_5 (E := E) v) := ⟨fun a ha => by
  rw [AuxNs1914.aux_iff_lem_14] at ha ⊢
  exact ha⟩

def subfieldDef_10 : Subfield (ResidueField v.valuationSubring) :=
  (ResidueField.map (ringHomAlgHomComapDef_5 (E := E) v)).fieldRange

theorem aux_iff_lem_2050 {y : ResidueField v.valuationSubring} :
    y ∈ subfieldDef_10 (E := E) v ↔ ∃ a, residue _ (ringHomAlgHomComapDef_5 (E := E) v a) = y := by
  rw [subfieldDef_10, RingHom.mem_fieldRange]
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨c, rfl⟩ := residue_surjective z
    exact ⟨c, (ResidueField.map_residue _ _).symm⟩
  · rintro ⟨c, rfl⟩
    exact ⟨residue _ c, ResidueField.map_residue _ _⟩

def aux_decl_656 : (v.comap (algebraMap E F)).valuationSubring →+* subfieldDef_10 (E := E) v :=
  (ResidueField.map (ringHomAlgHomComapDef_5 (E := E) v)).rangeRestrictField.comp (residue _)

theorem of_alg_hom_comap_lem (a : (v.comap (algebraMap E F)).valuationSubring) :
    ((aux_decl_656 (E := E) v a : subfieldDef_10 (E := E) v) : ResidueField v.valuationSubring) = residue _ (ringHomAlgHomComapDef_5 (E := E) v a) :=
  ResidueField.map_residue _ _

theorem alg_hom_iff_of_comap_lem_2 (a : (v.comap (algebraMap E F)).valuationSubring) :
    aux_decl_656 (E := E) v a = 0 ↔ v (algebraMap E F a) < 1 := by
  rw [← ZeroMemClass.coe_eq_zero, of_alg_hom_comap_lem, AuxNs1914.aux_iff_lem_54, alg_hom_eq_of_comap_lem]

theorem aux_lem_11693 {ι : Type} (y : ι → F) (hy : ∀ i, v (y i) ≤ 1)
    (h : AlgebraicIndependent (subfieldDef_10 (E := E) v) fun i => residue v.valuationSubring ⟨y i, hy i⟩) :
    AlgebraicIndependent E y := by
  rw [algebraicIndependent_iff]
  intro P hP
  by_contra aux_sym_8036
  obtain ⟨c, Q, hc0, hPQ, d, hd⟩ := mvpoly_coeff_ne_zero_lem_6 (v.comap (algebraMap E F)) P aux_sym_8036
  let y' : ι → v.valuationSubring := fun i => ⟨y i, hy i⟩
  have hcoe : ((MvPolynomial.eval₂ (ringHomAlgHomComapDef_5 (E := E) v) y' Q : v.valuationSubring) : F) =
      MvPolynomial.aeval y (Q.map (v.comap (algebraMap E F)).valuationSubring.subtype) := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map]
    exact MvPolynomial.eval₂_comp_left v.valuationSubring.subtype (ringHomAlgHomComapDef_5 (E := E) v) y' Q
  have hres : residue _ (MvPolynomial.eval₂ (ringHomAlgHomComapDef_5 (E := E) v) y' Q) =
      MvPolynomial.aeval (fun i => residue _ (y' i)) (Q.map (aux_decl_656 (E := E) v)) := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.eval₂_comp_left]
    congr 1
  have h0 : MvPolynomial.aeval y (Q.map (v.comap (algebraMap E F)).valuationSubring.subtype) = 0 := by
    rw [hPQ, map_mul, MvPolynomial.aeval_C] at hP
    exact (mul_eq_zero.1 hP).resolve_left ((map_ne_zero (algebraMap E F)).2 hc0)
  have h1 : MvPolynomial.aeval (fun i => residue _ (y' i)) (Q.map (aux_decl_656 (E := E) v)) = 0 := by
    rw [← hres, AuxNs1914.aux_iff_lem_54, hcoe, h0, map_zero]
    exact zero_lt_one
  have h2 := congrArg (fun p : MvPolynomial ι (subfieldDef_10 (E := E) v) => p.coeff d) ((algebraicIndependent_iff.1 h) _ h1)
  simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at h2
  rw [alg_hom_iff_of_comap_lem_2] at h2
  exact (ne_of_lt h2) hd

end Tower

theorem aux_lem_14336 {K : Type} [Field K] [Algebra aux_sym_7787 K] {n : ℕ} {y : Fin n → K}
    (h : AuxNs146 aux_sym_7787 y) : IsTranscendenceBasis aux_sym_7787 y := by
  refine h.1.isTranscendenceBasis_iff_isAlgebraic.mpr ?_
  rw [← IntermediateField.isAlgebraic_adjoin_iff_top]
  haveI := h.2
  infer_instance

theorem aux_lem_450 {F : Type} [Field F] [Algebra aux_sym_7787 F] {s : aux_sym_3292} {v : Valuation F ℝ≥0} {G : ℕ}
    {T : Fin G → F} (hG : AuxNs4021 s.v v T) (c : aux_sym_7787) : v (algebraMap aux_sym_7787 F c) = s.v c := by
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

theorem le_of_valuation_nnreal_lem_10 {F : Type} [Field F] [Algebra aux_sym_7787 F] {s : aux_sym_3292} {v : Valuation F ℝ≥0} {G : ℕ}
    {T : Fin G → F} (hG : AuxNs4021 s.v v T) (i : Fin G) : v (T i) ≤ 1 := by
  classical
  have h := hG (MvPolynomial.X i)
  rw [MvPolynomial.aeval_X] at h
  rw [h]
  refine Finset.sup_le fun d _ => ?_
  rw [MvPolynomial.coeff_X']
  split_ifs <;> simp

end AuxNs4938

open AuxNs4938 AuxNs1914 IsLocalRing in
public theorem aux_lem_10536 : auxDef_9582 := by
  intro h_step_43326 E F _ _ _ _ _ _ s v g G x T hx hT hG
  classical
  have hc : ∀ c, v (algebraMap aux_sym_7787 F c) = s.v c := aux_lem_450 hG
  have aux_sym_9572 : ∀ i, v (T i) ≤ 1 := le_of_valuation_nnreal_lem_10 hG
  have h_step_54400 : aux_sym_3465 s v hc ≤ subfieldDef_10 (E := E) v := by
    intro y hy
    obtain ⟨c, rfl⟩ := (aux_iff_lem_246 s v hc).1 hy
    refine (aux_iff_lem_2050 v).2 ⟨⟨algebraMap aux_sym_7787 E c, ?_⟩, ?_⟩
    · show v (algebraMap E F (algebraMap aux_sym_7787 E c)) ≤ 1
      rw [← IsScalarTower.algebraMap_apply, hc]
      exact c.2
    · congr 1
      exact Subtype.ext (IsScalarTower.algebraMap_apply aux_sym_7787 E F c).symm
  set k := aux_sym_3465 s v hc
  set K := subfieldDef_10 (E := E) v
  letI : Algebra k K := (Subfield.inclusion h_step_54400).toAlgebra
  haveI : IsScalarTower k K (ResidueField v.valuationSubring) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hE : Algebra.trdeg aux_sym_7787 E = g := by
    rw [← (aux_lem_14336 hx).cardinalMk_eq_trdeg, Cardinal.mk_fin]
  have hF : Algebra.trdeg aux_sym_7787 F = G := by
    rw [← (aux_lem_14336 hT).cardinalMk_eq_trdeg, Cardinal.mk_fin]
  have hEF : (g : Cardinal) + Algebra.trdeg E F = G := by
    rw [← hE, ← hF]; exact trdeg_add_eq aux_sym_7787 E (A := F)
  have hκ : (G : Cardinal) ≤ Algebra.trdeg k (ResidueField v.valuationSubring) := by
    simpa using (aux_lem_7100 s v hc T aux_sym_9572 hG).cardinalMk_le_trdeg
  have h_step_11570 : Algebra.trdeg K (ResidueField v.valuationSubring) ≤ Algebra.trdeg E F := by
    obtain ⟨S, hS⟩ := exists_isTranscendenceBasis K (ResidueField v.valuationSubring)
    rw [← hS.cardinalMk_eq_trdeg]
    choose a ha using fun z : S => residue_surjective (z : ResidueField v.valuationSubring)
    have hind := aux_lem_11693 (E := E) v (fun z => ((a z : v.valuationSubring) : F))
      (fun z => (a z).2) (by convert hS.1 using 1; funext z; exact ha z)
    exact hind.cardinalMk_le_trdeg
  have aux_sym_1264 := trdeg_add_eq k K (A := ResidueField v.valuationSubring)
  have hg : (g : Cardinal) ≤ Algebra.trdeg k K := by
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.1 (hlt.trans ((Cardinal.natCast_lt_aleph0 (n := g))))
    have hfin : Algebra.trdeg E F < Cardinal.aleph0 :=
      lt_of_le_of_lt (le_add_self.trans hEF.le) ((Cardinal.natCast_lt_aleph0 (n := G)))
    obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1 hfin
    obtain ⟨m', hm'⟩ := Cardinal.lt_aleph0.1 (h_step_11570.trans_lt hfin)
    rw [hm] at hEF h_step_11570
    rw [hm'] at h_step_11570 aux_sym_1264
    rw [hn] at hlt aux_sym_1264
    rw [← aux_sym_1264] at hκ
    norm_cast at hEF h_step_11570 hlt hκ
    omega
  obtain ⟨S', hS'⟩ := exists_isTranscendenceBasis k K
  rw [← hS'.cardinalMk_eq_trdeg, ← Cardinal.mk_fin, Cardinal.le_def] at hg
  obtain ⟨f⟩ := hg
  have hz : AlgebraicIndependent k fun i => ((f i : S') : K) := hS'.1.comp f f.injective
  choose a ha using fun i => (aux_iff_lem_2050 (E := E) v).1 (f i : S').1.2
  set T' : Fin g → E := fun i => ((a i : (v.comap (algebraMap E F)).valuationSubring) : E)
  have h_step_44204 : ∀ i, v ((algebraMap E F ∘ T') i) ≤ 1 := fun i => (a i).2
  have hres : AlgebraicIndependent k (auxDef_11271 v (algebraMap E F ∘ T') h_step_44204) := by
    have := hz.map' (f := IsScalarTower.toAlgHom k K (ResidueField v.valuationSubring)) Subtype.val_injective
    convert this using 1
    funext i
    exact ha i
  have h_step_52251 := aux_lem_6478 s v hc _ h_step_44204 hres
  have hGE : AuxNs4021 s.v (v.comap (algebraMap E F)) T' := fun P => by
    rw [Valuation.comap_apply, ← MvPolynomial.aeval_algebraMap_apply]
    exact h_step_52251 P
  have hind : AlgebraicIndependent aux_sym_7787 T' := by
    rw [algebraicIndependent_iff]
    intro P hP
    have h0 := hGE P
    rw [hP, map_zero] at h0
    by_contra aux_sym_8036
    obtain ⟨d, hd⟩ := MvPolynomial.ne_zero_iff.1 aux_sym_8036
    have hle := Finset.le_sup (f := fun d => s.v (P.coeff d)) (MvPolynomial.mem_support_iff.2 hd)
    rw [← h0] at hle
    exact hd ((Valuation.zero_iff _).1 (le_antisymm hle zero_le'))
  exact ⟨T', ((h_step_43326 aux_sym_7787 E g x).2.2 hx).2.1 T' hind, hGE⟩

end aux_sym_5167.aux_sym_6953.Dual
