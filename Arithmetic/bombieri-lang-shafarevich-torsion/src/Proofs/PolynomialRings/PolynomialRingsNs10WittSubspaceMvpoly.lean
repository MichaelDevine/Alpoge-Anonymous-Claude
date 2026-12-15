module
public import Proofs.PolynomialRings.PolynomialRingsNs10MvpolyPolyTot

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.PolynomialRingsNs10
open MvPolynomial

namespace PolynomialRingsNs772

theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {g g' : ℕ} (h : g ≤ g') {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) :
    Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, core_arithmetic_eq_lem_15176⟩ := hx
  exact ⟨H, hH, witt_subspace_prop_of_mvpoly_poly_lem_190 h hb, core_arithmetic_eq_lem_15176⟩

theorem artin_galois_prop_lem_1888 (E : ArtinGaloisNs758) {ι : Type} [Fintype ι] {w : ι → E.K} {g g' : ℕ} (h : g ≤ g') (hw : E.ConvexMeasureNs1988 g w) :
    E.ConvexMeasureNs1988 g' w :=
  ⟨hw.1.trans h, hw.2.1.trans h, fun l => artin_galois_prop_lem_3028 h (hw.2.2 l)⟩

theorem matrix_linear_prop_lem_2582 {k K : Type} [Field k] [Field K] [Algebra k K] {S T : Subalgebra k K} {x : K}
    (hT : ∀ y ∈ T, IsIntegral S y) (hx : IsIntegral T x) : IsIntegral S x := by
  let M := integralClosure S K
  have h_step_hyp_10942 : ∀ y ∈ T, y ∈ M := fun y hy => (mem_integralClosure_iff S K).2 (hT y hy)
  let φ : T →+* M :=
    { toFun := fun y => ⟨y, h_step_hyp_10942 y y.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let _ : Algebra T M := φ.toAlgebra
  have : IsScalarTower T M K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact isIntegral_trans (A := M) x (hx.tower_top (A := M))

theorem polynomial_rings_prop_lem_1866 {k K : Type} [Field k] [Field K] [Algebra k K] {S : Subalgebra k K} {x : K}
    (hx : x ∈ S) : IsIntegral S x :=
  isIntegral_algebraMap (R := S) (x := ⟨x, hx⟩)

theorem sum_exists_lem_316 (E : ArtinGaloisNs758) {γ ι : Type} [Fintype γ] [Fintype ι] {c : γ → E.K} {z : ι → E.K} {g g' : ℕ}
    (hg : g ≤ g') (hz : E.ConvexMeasureNs1988 g z) (hi : AlgebraicIndependent (gen c) z) :
    ∃ (r : ℕ) (ℓ : Fin r → ι → ℤ), E.ConvexMeasureNs1988 g' (fun k => ∑ i, ℓ k i * z i) ∧
      AlgebraicIndependent (gen c) (fun k => ∑ i, ℓ k i * z i) ∧
      ∀ i, IsIntegral (Algebra.adjoin (gen c) (Set.range fun k => ∑ i, ℓ k i * z i)) (z i) := by
  classical
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have sumDef_264 : (fun k => ∑ i, ((if e k = i then 1 else 0 : ℤ) : E.K) * z i) = z ∘ e := by
    funext k
    simp
  refine ⟨Fintype.card ι, fun k i => if e k = i then 1 else 0, ?_, ?_, ?_⟩
  · rw [sumDef_264]
    refine ⟨hz.1.trans hg, ?_, fun k => artin_galois_prop_lem_3028 hg (hz.2.2 (e k))⟩
    simpa using hz.2.1.trans hg
  · rw [sumDef_264]
    exact hi.comp e e.injective
  · intro i
    rw [sumDef_264]
    exact polynomial_rings_prop_lem_1866 (Algebra.subset_adjoin ⟨e.symm i, by simp⟩)

end PolynomialRingsNs772

open PolynomialRingsNs772

theorem polynomial_rings_le_lem_806 : PolynomialRingsNs772 := by
  classical
  intro F hF hle E step g γ ι _ _ c z hc hz
  have h_step_hyp_28920 : ∀ n b, b ≤ F^[n] b := fun n b => Function.id_le_iterate_of_id_le hle n b
  suffices key : ∀ (m g : ℕ) (ι : Type) [Fintype ι] (z : ι → E.K), Fintype.card ι = m → E.ConvexMeasureNs1988 g c → E.ConvexMeasureNs1988 g z →
      ∃ (r : ℕ) (ℓ : Fin r → ι → ℤ), E.ConvexMeasureNs1988 (F^[m] g) (fun k => ∑ i, ℓ k i * z i) ∧
        AlgebraicIndependent (gen c) (fun k => ∑ i, ℓ k i * z i) ∧
        ∀ i, IsIntegral (Algebra.adjoin (gen c) (Set.range fun k => ∑ i, ℓ k i * z i)) (z i) from
    key _ g ι z rfl hc hz
  intro m
  induction m with
  | zero =>
    intro g ι _ z hcard hc hz
    have : IsEmpty ι := Fintype.card_eq_zero_iff.1 hcard
    exact sum_exists_lem_316 E (h_step_hyp_28920 0 g) hz algebraicIndependent_empty_type
  | succ m ih =>
    intro g ι _ z hcard hc hz
    by_cases hi : AlgebraicIndependent (gen c) z
    · exact sum_exists_lem_316 E (h_step_hyp_28920 _ g) hz hi
    have coeff_ne_zero_of_val_lem : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
    obtain ⟨j⟩ := coeff_ne_zero_of_val_lem
    obtain ⟨n, hn, hj⟩ := step g γ ι c z j hc hz hi
    let z' : {i // i ≠ j} → E.K := fun i => z i - (n i : E.K) * z j
    have h_card_le_hyp_198 : Fintype.card {i // i ≠ j} = m := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hcard]
      simp
    have hc' : E.ConvexMeasureNs1988 (F g) c := artin_galois_prop_lem_1888 E (hle g) hc
    have hz' : E.ConvexMeasureNs1988 (F g) z' :=
      ⟨hz.1.trans (hle g), (Fintype.card_subtype_le _).trans (hz.2.1.trans (hle g)), fun i => (hn i).2⟩
    obtain ⟨r, val_fld_2370, sumDef_588, hind, hint⟩ := ih (F g) {i // i ≠ j} z' h_card_le_hyp_198 hc' hz'
    let ℓ : Fin r → ι → ℤ := fun k i =>
      if h : i = j then -∑ i' : {i // i ≠ j}, val_fld_2370 k i' * (n i' : ℤ) else val_fld_2370 k ⟨i, h⟩
    have sumDef_264 : (fun k => ∑ i, (ℓ k i : E.K) * z i) = fun k => ∑ i, (val_fld_2370 k i : E.K) * z' i := by
      funext k
      rw [Fintype.sum_eq_add_sum_subtype_ne _ j]
      simp only [ℓ, z', ↓reduceDIte]
      have : ∀ i : {i // i ≠ j}, (if h : (i : ι) = j then -∑ i' : {i // i ≠ j}, val_fld_2370 k i' * (n i' : ℤ)
          else val_fld_2370 k ⟨i, h⟩) = val_fld_2370 k i := fun i => by simp [i.2]
      simp only [this]
      push_cast
      simp only [mul_sub, Finset.sum_sub_distrib]
      have e : ∑ x : {i // i ≠ j}, (val_fld_2370 k x : E.K) * ((n x : E.K) * z j) =
          (∑ x : {i // i ≠ j}, (val_fld_2370 k x : E.K) * (n x : E.K)) * z j := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => by ring
      rw [e]
      ring
    refine ⟨r, ℓ, ?_, ?_, ?_⟩
    · rw [sumDef_264, Function.iterate_succ_apply]
      exact sumDef_588
    · rw [sumDef_264]
      exact hind
    · rw [sumDef_264]
      set A := Algebra.adjoin (gen c) (Set.range fun k => ∑ i, (val_fld_2370 k i : E.K) * z' i)
      have h_inj_hyp_84 : IsIntegral A (z j) := by
        refine matrix_linear_prop_lem_2582 (T := Algebra.adjoin (gen c) (Set.range z')) ?_ hj
        intro y hy
        have hle' : Algebra.adjoin (gen c) (Set.range z') ≤ (integralClosure A E.K).restrictScalars (gen c) := by
          refine Algebra.adjoin_le ?_
          rintro _ ⟨i, rfl⟩
          exact (mem_integralClosure_iff A E.K).2 (hint i)
        exact (mem_integralClosure_iff A E.K).1 (hle' hy)
      intro i
      by_cases hij : i = j
      · subst hij
        exact h_inj_hyp_84
      · have hzi : z i = z' ⟨i, hij⟩ + (n i : E.K) * z j := by simp [z']
        rw [hzi]
        refine (hint ⟨i, hij⟩).add (IsIntegral.mul ?_ h_inj_hyp_84)
        simpa using isIntegral_algebraMap (R := A) (A := E.K) (x := (n i : A))

end Arithmetic2.V.EffectiveForm.PolynomialRingsNs10
