module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace53
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivationIff2
public import Proofs.MvPolynomial.MvpolyAlgHomOptionEq
import Proofs.MvPolynomial.MvpolyMatrixDet143

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs5908
open MvPolynomial aux_sym_5167.V.aux_sym_7037

private theorem alg_hom_eq_lem_324 {E Ω : Type} [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [Algebra E Ω]
    {μ : MvPolynomial Unit ℤ} (hμ : μ ≠ 0) {c : Ω} (hc : aeval (fun _ => c) μ = 0) : ∃ e, algebraMap E Ω e = c := by
  have aux_sym_5944 : IsAlgebraic ℤ c := by
    by_contra h
    have hind : AlgebraicIndependent ℤ fun _ : Unit => c := algebraicIndependent_unique_type_iff.2 h
    exact hμ (hind (hc.trans (map_zero _).symm))
  have hint : IsIntegral E c := (aux_sym_5944.extendScalars (algebraMap ℤ E).injective_int).isIntegral
  exact RingHom.mem_range.1 (minpoly.mem_range_of_degree_eq_one E c
    (IsAlgClosed.degree_eq_one_of_irreducible E (minpoly.irreducible hint)))

private theorem aux_lem_15362 {τ τ' K : Type} [CommRing K] (e : τ ≃ τ') {y : τ' → K} {a : K} {g : ℕ}
    (h : aux_sym_9536 g y a) : aux_sym_9536 g (y ∘ e) a := by
  obtain ⟨H, h_step_8519, h_step_53716, hH⟩ := h
  refine ⟨rename (Option.map e.symm) H, fun h0 => h_step_8519 ?_, h_step_53716.rename _, ?_⟩
  · exact rename_injective _ (Option.map_injective e.symm.injective) (h0.trans (map_zero _).symm)
  · rw [aeval_rename]
    refine (congrArg (fun v => aeval v H) ?_).trans hH
    funext o
    cases o <;> simp

theorem aux_lem_15065 {G G' : ℕ → ℕ} (hG : aux_sym_8606 G) (h_step_52494 : AuxNs2489 G G') (S : AuxNs1802) {g : ℕ} {θ : S.k}
    (hS : S.AuxNs3915 g θ) {ι' : Type} {σ : ι' → MvPolynomial (Fin (S.r + 1)) S.k} (h_step_34880 : ∀ i, AuxNs302 g θ (σ i))
    {o : Fin (S.r + 1)} {x : Fin (S.r + 1) → S.E} (hx : S.ω.auxDef_5983 o x) (h_step_38859 : ∀ i, aeval x (σ i) = 0) {g₀ : ℕ}
    (hg₀ : g ≤ g₀) :
    ∃ (m : ℕ) (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra S.k Ω) (_ : Algebra S.E Ω)
      (_ : IsScalarTower S.k S.E Ω) (ξ : Fin (S.r + 1) → Ω) (T : Finset (Fin (S.r + 1))),
      g₀ ≤ m ∧ G^[50] m ≤ G' g₀ ∧ S.ω.auxDef_5983 o ξ ∧ (∀ i, aeval ξ (σ i) = 0) ∧
      IsTranscendenceBasis S.E (fun t : T => ξ t) ∧ (∀ l, aux_sym_9536 m (fun t : T => ξ t) (ξ l)) ∧
      AuxNs2546 S.E ξ x ∧ ∀ h : MvPolynomial (Option (Fin (S.r + 1))) ℤ, aux_sym_388 (G^[50] m) h →
        aeval (fun i => i.elim (algebraMap S.k Ω θ) ξ) h ≠ 0 → aeval (fun i => i.elim (algebraMap S.k S.E θ) x) h ≠ 0 := by
  classical
  obtain ⟨_, hD, -⟩ := hS
  have h_step_5251 : ∀ i, AuxNs302 g θ (S.ρ i) := hD.2.2.2.2.2.2.1
  have h_step_47391 : S.r + 1 ≤ g := hD.2.2.2.1
  obtain ⟨μ, hμ0, h_step_34433, h_step_41775⟩ := hD.2.1
  have aux_sym_8526 : ∀ b, b ≤ G b := fun b => le_trans (by omega) (le_trans (Nat.le_self_pow (by omega) (b + 2)) (hG.2 b))
  let aux_sym_4166 : Option (Fin (S.r + 1)) → S.E := fun i => i.elim (algebraMap S.k S.E θ) x
  obtain ⟨m, Ω, instF, instC, h_step_26969, W, T, hgm, h_step_43070, hspec, hbasis, hsize, h_step_7366⟩ :=
    h_step_52494 g₀ (Option (Fin (S.r + 1))) S.E aux_sym_4166 (by simp; omega)
  letI h_step_13350 : Algebra S.k Ω := ((algebraMap S.E Ω).comp (algebraMap S.k S.E)).toAlgebra
  haveI instT : IsScalarTower S.k S.E Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h2 : 2 ≤ G^[50] m :=
    le_trans (le_trans (by omega) (le_trans (Nat.le_self_pow (by omega) (m + 2)) (hG.2 m)))
      (Function.id_le_iterate_of_id_le aux_sym_8526 49 (G m))
  have h_step_17180 : ∀ h : MvPolynomial (Option (Fin (S.r + 1))) ℤ, aux_sym_388 (G^[50] m) h → aeval aux_sym_4166 h = 0 →
      aeval W h = 0 := fun h hh hx => by_contra fun aux_sym_8036 => h_step_7366 h hh aux_sym_8036 hx
  have h_step_47354 : g ≤ G^[50] m := (hg₀.trans hgm).trans (Function.id_le_iterate_of_id_le aux_sym_8526 50 m)
  have h_step_15602 : W none = algebraMap S.k Ω θ := by
    have h_step_16591 : aeval (fun _ : Unit => W none) μ = 0 := by
      have h := h_step_17180 (rename (fun _ => none) μ) ((h_step_34433.rename _).mono h_step_47354) (by
        rw [aeval_rename]
        have h := comp_aeval_apply (f := fun _ : Unit => θ) (algebraMap S.k S.E).toIntAlgHom μ
        rw [h_step_41775, map_zero] at h
        exact h.symm)
      rwa [aeval_rename] at h
    obtain ⟨e, he⟩ := alg_hom_eq_lem_324 (E := S.E) hμ0 h_step_16591
    have hx0 := hspec (X none - C e) (by
      rw [map_sub, aeval_X, aeval_C, ← he]
      exact sub_self _)
    rw [map_sub, aeval_X, aeval_C, sub_eq_zero, Algebra.algebraMap_self, RingHom.id_apply] at hx0
    rw [← he, ← hx0]
    exact (IsScalarTower.algebraMap_apply S.k S.E Ω θ).symm
  let ξ : Fin (S.r + 1) → Ω := fun l => W (some l)
  have h_step_34266 : (fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.k Ω θ) ξ) = W := by
    funext i
    rcases i with _ | l
    · exact h_step_15602.symm
    · rfl
  have h_step_39017 : ∀ p : MvPolynomial (Fin (S.r + 1)) S.k, AuxNs302 g θ p → aeval x p = 0 → aeval ξ p = 0 := by
    intro p ⟨q, hq, hqp⟩ hp
    have hx0 : aeval aux_sym_4166 q = 0 := by
      rw [AuxNs4389.aeval_eq_of_mvpoly_alg_hom_lem_7 θ q aux_sym_4166 rfl, hqp]
      exact hp
    have h := h_step_17180 q (hq.mono h_step_47354) hx0
    rwa [AuxNs4389.aeval_eq_of_mvpoly_alg_hom_lem_7 θ q W h_step_15602, hqp] at h
  have h_step_52872 : ξ o = 1 := by
    have h := h_step_17180 (X (some o) - 1) (((mvpoly_lem_226 _).aux_sym_60 (aux_sym_413 1)).mono h2) (by
      rw [map_sub, aeval_X, map_one]
      exact sub_eq_zero.2 hx.2.1)
    rwa [map_sub, aeval_X, map_one, sub_eq_zero] at h
  have hnone : none ∉ T := by
    intro hT
    refine hbasis.1.transcendental ⟨none, hT⟩ ?_
    change IsAlgebraic S.E (W none)
    rw [h_step_15602, IsScalarTower.algebraMap_apply S.k S.E Ω]
    exact isAlgebraic_algebraMap _
  let T₀ : Finset (Fin (S.r + 1)) := Finset.univ.filter fun l => some l ∈ T
  let e : T₀ ≃ T := Equiv.ofBijective (fun t => ⟨some t.1, (Finset.mem_filter.1 t.2).2⟩) (by
    constructor
    · intro a b hab
      exact Subtype.ext (Option.some_injective _ (congrArg Subtype.val hab))
    · rintro ⟨_ | l, hl⟩
      · exact absurd hl hnone
      · exact ⟨⟨l, Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩⟩, rfl⟩)
  have h_step_22130 : IsTranscendenceBasis S.E fun t : T₀ => ξ t := by
    refine ⟨hbasis.1.comp e e.injective, fun s hs hsub => ?_⟩
    have hr : Set.range (fun t : T₀ => ξ t) = Set.range fun t : T => W t :=
      EquivLike.range_comp (fun t : T => W t) e
    rw [hr] at hsub ⊢
    exact hbasis.2 s hs hsub
  have h_step_206 : S.ω.auxDef_5983 o ξ := ⟨hx.1, h_step_52872, fun i => h_step_39017 _ (h_step_5251 i) (hx.2.2 i)⟩
  have h_step_44372 : ∀ i, aeval ξ (σ i) = 0 := fun i => h_step_39017 _ (h_step_34880 i) (h_step_38859 i)
  have hcomp : (fun t : T₀ => ξ t) = (fun t : T => W t) ∘ e := funext fun t => rfl
  have aux_sym_2965 : ∀ l, aux_sym_9536 m (fun t : T₀ => ξ t) (ξ l) := by
    intro l
    rw [hcomp]
    exact aux_lem_15362 e (hsize (some l))
  have aux_sym_2720 : AuxNs2546 S.E ξ x := by
    intro q hq
    have h := hspec (rename some q) (by rw [aeval_rename]; exact hq)
    rwa [aeval_rename] at h
  have h_step_22941 : ∀ h : MvPolynomial (Option (Fin (S.r + 1))) ℤ, aux_sym_388 (G^[50] m) h →
      aeval (fun i => i.elim (algebraMap S.k Ω θ) ξ) h ≠ 0 → aeval aux_sym_4166 h ≠ 0 := by
    intro h hb aux_sym_8036
    rw [h_step_34266] at aux_sym_8036
    exact h_step_7366 h hb aux_sym_8036
  exact ⟨m, Ω, instF, instC, h_step_13350, h_step_26969, instT, ξ, T₀, hgm, h_step_43070, h_step_206, h_step_44372, h_step_22130, aux_sym_2965, aux_sym_2720, h_step_22941⟩

end AuxNs3019.AuxNs3294.AuxNs5908
