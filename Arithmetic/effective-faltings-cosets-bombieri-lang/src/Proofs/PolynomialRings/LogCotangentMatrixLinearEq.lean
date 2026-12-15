module
public import Proofs.ArtinGalois.LogCotangentMvpolyPolyMvpoly
public import Proofs.ArtinGalois.WittSubspaceNs620ValPolynomialRingsEq
public import Proofs.PolynomialRings.GeneratedCotangentPolynomialRingsEqPart5
public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Proofs.CombinatoricsGraph.EffectiveFormNormMvpolyPolySupp

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
namespace PolynomialRingsNs946
open MvPolynomial Arithmetic2.V.EffectiveForm

private theorem matrix_linear_eq_lem_11204 {E Ω : Type} [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [Algebra E Ω]
    {μ : MvPolynomial Unit ℤ} (hμ : μ ≠ 0) {c : Ω} (hc : aeval (fun _ => c) μ = 0) : ∃ e, algebraMap E Ω e = c := by
  have IsConvexMeasureExistsPred82 : IsAlgebraic ℤ c := by
    by_contra h
    have hind : AlgebraicIndependent ℤ fun _ : Unit => c := algebraicIndependent_unique_type_iff.2 h
    exact hμ (hind (hc.trans (map_zero _).symm))
  have hint : IsIntegral E c := (IsConvexMeasureExistsPred82.extendScalars (algebraMap ℤ E).injective_int).isIntegral
  exact RingHom.mem_range.1 (minpoly.mem_range_of_degree_eq_one E c
    (IsAlgClosed.degree_eq_one_of_irreducible E (minpoly.irreducible hint)))

private theorem matrix_linear_iff_lem_602 {τ τ' K : Type} [CommRing K] (e : τ ≃ τ') {y : τ' → K} {a : K} {g : ℕ}
    (h : AlgOfSize g y a) : AlgOfSize g (y ∘ e) a := by
  obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, hH⟩ := h
  refine ⟨rename (Option.map e.symm) H, fun h0 => h_ne_zero_hyp_280 ?_, h_step_hyp_60686.rename _, ?_⟩
  · exact rename_injective _ (Option.map_injective e.symm.injective) (h0.trans (map_zero _).symm)
  · rw [aeval_rename]
    refine (congrArg (fun v => aeval v H) ?_).trans hH
    funext o
    cases o <;> simp

theorem polynomial_rings_exists_of_mvpoly_poly_lem_2 {G G' : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (h_eq_hyp_9156 : PolynomialRingsNs788 G G') {g : ℕ} {k : Type}
    [Field k] [NumberField k] {θ : k} {r : ℕ} {ι : Type} [Fintype ι] {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    (hρ : Homogeneous2 ρ) {ω : PolynomialRingsNs1216 ρ} (hD : PolynomialRingsNs1504 g θ ρ ω) {K : Type} [Field K] [CharZero K] [Algebra k K]
    {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} (hξ : ω.IsMvpolyPolyEqZeroPred o ξ) :
    ∃ (m : ℕ) (T : Finset (Fin (r + 1))), g ≤ m ∧ G^[50] m ≤ G' g ∧
      IsTranscendenceBasis ℚ (fun t : T => ξ t) ∧ ∀ l, AlgOfSize m (fun t : T => ξ t) (ξ l) := by
  classical
  have h_step_hyp_53530 : r + 1 ≤ g := hD.2.2.2.1
  have h_le_hyp_10892 : ∀ i, Sized2 g θ (ρ i) := hD.2.2.2.2.2.2.1
  obtain ⟨μ, hμ0, h_step_hyp_38966, h_step_hyp_47262⟩ := hD.2.1
  have coreArithmeticDef_2274 : ∀ b, b ≤ G b := fun b => le_trans (by omega) (le_trans (Nat.le_self_pow (by omega) (b + 2)) (hG.2 b))
  haveI : CharZero (AlgebraicClosure K) :=
    charZero_of_injective_algebraMap (algebraMap K (AlgebraicClosure K)).injective
  let y : Option (Fin (r + 1)) → K := fun i => i.elim (algebraMap k K θ) ξ
  let x : Option (Fin (r + 1)) → AlgebraicClosure K := fun i => algebraMap K (AlgebraicClosure K) (y i)
  obtain ⟨m, Ω, _, _, _, W, T, hgm, h_le_hyp_11988, hspec, hbasis, hsize, h_eq_hyp_1274⟩ :=
    h_eq_hyp_9156 g (Option (Fin (r + 1))) (AlgebraicClosure K) x (by simp; omega)
  letI h_step_hyp_15118 : Algebra k Ω := ((algebraMap (AlgebraicClosure K) Ω).comp
    ((algebraMap K (AlgebraicClosure K)).comp (algebraMap k K))).toAlgebra
  have h2 : 2 ≤ G^[50] m :=
    le_trans (le_trans (by omega) (le_trans (Nat.le_self_pow (by omega) (m + 2)) (hG.2 m)))
      (Function.id_le_iterate_of_id_le coreArithmeticDef_2274 49 (G m))
  have h_le_hyp_13138 : g ≤ G^[50] m := hgm.trans (Function.id_le_iterate_of_id_le coreArithmeticDef_2274 50 m)
  have hxy : ∀ h : MvPolynomial (Option (Fin (r + 1))) ℤ,
      aeval x h = algebraMap K (AlgebraicClosure K) (aeval y h) :=
    fun h => (comp_aeval_apply (f := y) (algebraMap K (AlgebraicClosure K)).toIntAlgHom h).symm
  have h_mem_hyp_1406 : ∀ h : MvPolynomial (Option (Fin (r + 1))) ℤ, Bounded2 (G^[50] m) h → aeval y h = 0 →
      aeval W h = 0 := fun h hh hy =>
    by_contra fun coeff_ne_zero_of_val_lem => h_eq_hyp_1274 h hh coeff_ne_zero_of_val_lem ((hxy h).trans (by rw [hy, map_zero]))
  have h_step_hyp_16948 : ∀ h : MvPolynomial (Option (Fin (r + 1))) ℤ, aeval W h = 0 → aeval y h = 0 := by
    intro h hW
    have h1 := hspec (MvPolynomial.map (algebraMap ℤ (AlgebraicClosure K)) h)
      (by rw [aeval_map_algebraMap]; exact hW)
    rw [aeval_map_algebraMap, hxy] at h1
    exact (algebraMap K (AlgebraicClosure K)).injective (h1.trans (map_zero _).symm)
  have h_step_hyp_17696 : W none = algebraMap k Ω θ := by
    have h_step_hyp_18784 : aeval (fun _ : Unit => W none) μ = 0 := by
      have h := h_mem_hyp_1406 (rename (fun _ => none) μ) ((h_step_hyp_38966.rename _).mono h_le_hyp_13138) (by
        rw [aeval_rename]
        have h := comp_aeval_apply (f := fun _ : Unit => θ) (algebraMap k K).toIntAlgHom μ
        rw [h_step_hyp_47262, map_zero] at h
        exact h.symm)
      rwa [aeval_rename] at h
    obtain ⟨e, he⟩ := matrix_linear_eq_lem_11204 (E := AlgebraicClosure K) hμ0 h_step_hyp_18784
    have hx0 := hspec (X none - C e) (by
      rw [map_sub, aeval_X, aeval_C, ← he]
      exact sub_self _)
    rw [map_sub, aeval_X, aeval_C, sub_eq_zero, Algebra.algebraMap_self, RingHom.id_apply] at hx0
    rw [← he, ← hx0]
    rfl
  let val_fld_48 : Fin (r + 1) → Ω := fun l => W (some l)
  have h_eq_hyp_6796 : ∀ p : MvPolynomial (Fin (r + 1)) k, Sized2 g θ p → aeval ξ p = 0 → aeval val_fld_48 p = 0 := by
    intro p ⟨q, hq, hqp⟩ hp
    have hy0 : aeval y q = 0 := by
      rw [GeneratedCotangent.polynomial_rings_eq_of_mvpoly_poly_lem_426 θ q y rfl, hqp]
      exact hp
    have h := h_mem_hyp_1406 q (hq.mono h_le_hyp_13138) hy0
    rwa [GeneratedCotangent.polynomial_rings_eq_of_mvpoly_poly_lem_426 θ q W h_step_hyp_17696, hqp] at h
  have h_step_hyp_4366 : val_fld_48 o = 1 := by
    have h := h_mem_hyp_1406 (X (some o) - 1) (((mvpoly_poly_inj_le_lem_8 _).core_arithmetic_prop_lem_12 (mvpoly_poly_eq_lem_34 1)).mono h2) (by
      rw [map_sub, aeval_X, map_one]
      exact sub_eq_zero.2 hξ.1.2.1)
    rwa [map_sub, aeval_X, map_one, sub_eq_zero] at h
  have h_step_hyp_22004 : ∀ i, aeval val_fld_48 (ρ i) = 0 := fun i => h_eq_hyp_6796 _ (h_le_hyp_10892 i) (hξ.1.2.2 i)
  have hrel : ∀ p : MvPolynomial (Fin (r + 1)) k, aeval ξ p = 0 → aeval val_fld_48 p = 0 := by
    intro p hp
    have h := WittSubspaceNs620.artin_galois_eq_zero_of_mvpoly_poly_lem_42 ω hρ hξ val_fld_48 h_step_hyp_22004 (by rw [h_step_hyp_4366]; exact one_ne_zero) p hp
    have he : (fun l => val_fld_48 l / val_fld_48 o) = val_fld_48 := by
      funext l
      rw [h_step_hyp_4366, div_one]
    rwa [he] at h
  have hnone : none ∉ T := by
    intro hT
    refine hbasis.1.transcendental ⟨none, hT⟩ ?_
    change IsAlgebraic (AlgebraicClosure K) (W none)
    rw [h_step_hyp_17696]
    exact isAlgebraic_algebraMap (algebraMap K (AlgebraicClosure K) (algebraMap k K θ))
  let T₀ : Finset (Fin (r + 1)) := Finset.univ.filter fun l => some l ∈ T
  let e : T₀ ≃ T := Equiv.ofBijective (fun t => ⟨some t.1, (Finset.mem_filter.1 t.2).2⟩) (by
    constructor
    · intro a b hab
      exact Subtype.ext (Option.some_injective _ (congrArg Subtype.val hab))
    · rintro ⟨_ | l, hl⟩
      · exact absurd hl hnone
      · exact ⟨⟨l, Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩⟩, rfl⟩)
  have h_step_hyp_30004 : ∀ p : MvPolynomial T₀ k, aeval (fun t : T₀ => val_fld_48 t) p = 0 → p = 0 := by
    intro p hp
    have hE : AlgebraicIndependent (AlgebraicClosure K) fun t : T₀ => val_fld_48 t := hbasis.1.comp e e.injective
    have h0 := algebraicIndependent_iff.1 hE
      (MvPolynomial.map ((algebraMap K (AlgebraicClosure K)).comp (algebraMap k K)) p) (by
        rw [aeval_def, eval₂_map]
        exact hp)
    exact MvPolynomial.map_injective _ (RingHom.injective _) (h0.trans (map_zero _).symm)
  have h_step_hyp_16988 : AlgebraicIndependent k fun t : T₀ => ξ t := by
    rw [algebraicIndependent_iff]
    intro p hp
    apply h_step_hyp_30004 p
    have h := hrel (rename (fun t : T₀ => t.1) p) (by rw [aeval_rename]; exact hp)
    rwa [aeval_rename] at h
  have h_step_hyp_49414 : AlgebraicIndependent ℚ fun t : T₀ => ξ t :=
    h_step_hyp_16988.restrictScalars (algebraMap ℚ k).injective
  have log_height_finrank_log_le_lem_8 : ∀ l, AlgOfSize m (fun t : T₀ => ξ t) (ξ l) := by
    intro l
    obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, hH⟩ := matrix_linear_iff_lem_602 e (hsize (some l))
    refine ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, ?_⟩
    let f : Option T₀ → Option (Fin (r + 1)) := fun o => o.elim (some l) fun t => some t.1
    have h := h_step_hyp_16948 (rename f H) (by
      rw [aeval_rename]
      refine (congrArg (fun v => aeval v H) ?_).trans hH
      funext o
      cases o <;> rfl)
    rw [aeval_rename] at h
    refine (congrArg (fun v => aeval v H) ?_).trans h
    funext o
    cases o <;> rfl
  have h_step_hyp_38154 : ∀ l, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun t : T₀ => ξ t)) (ξ l) := by
    intro l
    have hnot : ¬ AlgebraicIndependent ℚ (fun o : Option T₀ => o.elim (ξ l) fun t : T₀ => ξ t) := by
      intro hi
      obtain ⟨H, h_ne_zero_hyp_280, -, hH⟩ := log_height_finrank_log_le_lem_8 l
      exact h_ne_zero_hyp_280 ((hi.restrictScalars (algebraMap ℤ ℚ).injective_int) (hH.trans (map_zero _).symm))
    rw [h_step_hyp_49414.option_iff_transcendental] at hnot
    rw [IntermediateField.isAlgebraic_adjoin_iff]
    by_contra hc
    exact hnot hc
  have h_step_hyp_39598 : ∀ c : k,
      IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun t : T₀ => ξ t)) (algebraMap k K c) := by
    intro c
    have hc : IsAlgebraic ℚ (algebraMap k K c) := (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) c).algebraMap
    exact IsAlgebraic.tower_top _ hc
  have core_arithmetic_eq_lem_7230 : ∀ z : K, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun t : T₀ => ξ t)) z := by
    let L : IntermediateField k K :=
      (algebraicClosure (IntermediateField.adjoin ℚ (Set.range fun t : T₀ => ξ t)) K).toSubfield.toIntermediateField
        fun c => mem_algebraicClosure_iff.2 (h_step_hyp_39598 c)
    have hle : IntermediateField.adjoin k (Set.range ξ) ≤ L :=
      IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 fun l => mem_algebraicClosure_iff.2 (h_step_hyp_38154 l))
    intro z
    have hz : z ∈ L := hle (by rw [hξ.2.1]; exact IntermediateField.mem_top)
    exact mem_algebraicClosure_iff.1 hz
  have h_step_hyp_45824 : IsTranscendenceBasis ℚ fun t : T₀ => ξ t := by
    rw [h_step_hyp_49414.isTranscendenceBasis_iff_isAlgebraic, ← IntermediateField.isAlgebraic_adjoin_iff_top]
    exact ⟨core_arithmetic_eq_lem_7230⟩
  exact ⟨m, T₀, hgm, h_le_hyp_11988, h_step_hyp_45824, log_height_finrank_log_le_lem_8⟩

end PolynomialRingsNs946
end Corollaries.LogCotangent
