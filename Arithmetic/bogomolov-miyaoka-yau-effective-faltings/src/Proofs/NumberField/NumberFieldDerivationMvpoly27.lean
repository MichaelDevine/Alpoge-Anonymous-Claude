module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldValuation24

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs2660
open aux_sym_4157 NumberField Height MvPolynomial Module aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.AuxNs1934 aux_sym_5167.V.AuxNs1934.AuxNs228
open aux_sym_5167.AuxNs890

theorem of_subalgebra_lem_6 {K : Type} [Field K] [CharZero K] {R R' : Subalgebra ℚ K} (hle : R ≤ R') {x : K}
    (hx : IsIntegral R x) : IsIntegral R' x := by
  let : Algebra R R' := (Subalgebra.inclusion hle : R →+* R').toAlgebra
  have : IsScalarTower R R' K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact hx.tower_top

theorem mem_of_derivation_subalgebra_lem_4 {K : Type} [Field K] [CharZero K] (R : Subalgebra ℚ K)
    (D : Derivation ℚ K K) (S : Set K) (hS : ∀ s ∈ S, IsIntegral R s ∧ IsIntegral R (D s)) :
    ∀ r ∈ Algebra.adjoin ℚ S, IsIntegral R r ∧ IsIntegral R (D r) := by
  intro r hr
  induction hr using Algebra.adjoin_induction with
  | mem x hx => exact hS x hx
  | algebraMap q =>
    refine ⟨?_, by rw [D.map_algebraMap]; exact isIntegral_zero⟩
    rw [IsScalarTower.algebraMap_apply ℚ R K]
    exact isIntegral_algebraMap
  | add x y _ _ hx hy => exact ⟨hx.1.add hy.1, by rw [map_add]; exact hx.2.add hy.2⟩
  | mul x y _ _ hx hy =>
    refine ⟨hx.1.mul hy.1, ?_⟩
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact (hx.1.mul hy.2).add (hy.1.mul hx.2)

theorem AuxNs6543.of_derivation_subalgebra_lem_2 {E : AuxNs1828} {O : ValuationSubring E.K} {L : Set E.K} {g : ℕ} {ι : Type} {ξ : ι → E.K}
    {R : Subalgebra ℚ E.K} (h : AuxNs6543 E O L g ξ R) (S : Set E.K) (hS : S.Finite) (hO : ∀ s ∈ S, s ∈ O)
    (hD : ∀ D : Derivation ℚ E.K E.K, (∀ j, ∃ c : ℚ, D (ξ j) = c • ξ j) → ∀ s ∈ S,
      IsIntegral (R ⊔ Algebra.adjoin ℚ S : Subalgebra ℚ E.K) (D s)) :
    AuxNs6543 E O L g ξ (R ⊔ Algebra.adjoin ℚ S) := by
  obtain ⟨hfg, h_step_16706, hL, aux_sym_2511⟩ := h
  set R' : Subalgebra ℚ E.K := R ⊔ Algebra.adjoin ℚ S
  have hle : R ≤ R' := le_sup_left
  let A : Subalgebra ℚ E.K :=
    { O.toSubring with algebraMap_mem' := fun q => h_step_16706 _ (R.algebraMap_mem q) }
  have hRA : R' ≤ A := sup_le (fun r hr => h_step_16706 r hr) (Algebra.adjoin_le fun s hs => hO s hs)
  refine ⟨hfg.sup ?_, fun r hr => hRA hr, fun s hs hg h_step_16278 => hle (hL s hs hg h_step_16278), fun D h_step_14463 => ⟨?_, ?_⟩⟩
  · simpa using Subalgebra.fg_adjoin_finset (R := ℚ) hS.toFinset
  · have hadj : R' = Algebra.adjoin ℚ ((R : Set E.K) ∪ S) := by
      rw [Algebra.adjoin_union, Algebra.adjoin_eq]
    intro r hr
    rw [hadj] at hr
    refine (mem_of_derivation_subalgebra_lem_4 R' D _ ?_ r hr).2
    rintro s (hs | hs)
    · exact ⟨isIntegral_algebraMap (x := (⟨s, hle hs⟩ : R')),
        of_subalgebra_lem_6 hle ((aux_sym_2511 D h_step_14463).1 s hs)⟩
    · exact ⟨isIntegral_algebraMap (x := (⟨s, le_sup_right (a := R) (Algebra.subset_adjoin hs)⟩ : R')),
        hD D h_step_14463 s hs⟩
  · exact fun s hs hg => of_subalgebra_lem_6 (K := E.K) hle ((aux_sym_2511 D h_step_14463).2 s hs hg)

end aux_sym_5167.AuxNs2660
