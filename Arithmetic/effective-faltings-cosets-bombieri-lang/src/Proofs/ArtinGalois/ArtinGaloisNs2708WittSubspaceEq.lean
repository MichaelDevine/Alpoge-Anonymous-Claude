module
public import Proofs.ArtinGalois.LogCotangentMvpolyPolyMvpoly
import Proofs.CombinatoricsGraph.EffectiveFormNormMvpolyPolySupp

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.ArtinGaloisNs2708
open MvPolynomial Arithmetic2.V.EffectiveForm

theorem witt_subspace_eq_of_mvpoly_poly_lem_132 {σ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (w : σ → A)
    (H : MvPolynomial σ ℤ) : aeval (fun i => φ (w i)) H = φ (aeval w H) := by
  simp only [aeval_def]
  rw [eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

theorem combinatorics_graph_prop_lem_1130 {τ A B : Type} [CommRing A] [CommRing B] {φ : A →+* B}
    (hφ : Function.Injective φ) {y : τ → A} {x : A} {g : ℕ} (h : AlgOfSize g (fun t => φ (y t)) (φ x)) :
    AlgOfSize g y x := by
  obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, hH⟩ := h
  refine ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, hφ ?_⟩
  rw [map_zero, ← witt_subspace_eq_of_mvpoly_poly_lem_132, ← hH]
  refine congrArg (fun v => aeval v H) (funext fun o => ?_)
  cases o <;> rfl

theorem artin_galois_prop_lem_2062 {τ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) {x : A} {g : ℕ}
    (h : Exceptional g fun _ : Unit => x) (y : τ → B) : AlgOfSize g y (φ x) := by
  obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, hH⟩ := h
  refine ⟨rename (fun _ => none) H, fun h0 => h_ne_zero_hyp_280 (rename_injective _ (fun _ _ _ => rfl)
    (h0.trans (map_zero _).symm)), h_step_hyp_60686.rename _, ?_⟩
  rw [aeval_rename]
  have h1 := witt_subspace_eq_of_mvpoly_poly_lem_132 φ (fun _ : Unit => x) H
  rw [hH, map_zero] at h1
  exact h1

theorem mvpoly_poly_ne_lem_8 {τ K : Type} [CommRing K] (y : τ → K) (i : τ) : AlgOfSize 2 y (y i) := by
  refine ⟨X none - X (some i), fun h => ?_, (mvpoly_poly_inj_le_lem_8 _).core_arithmetic_prop_lem_12 (mvpoly_poly_inj_le_lem_8 _), by simp⟩
  have h1 := congrArg (MvPolynomial.eval fun o : Option τ => if o = none then (1 : ℤ) else 0) h
  simp at h1

theorem matrix_linear_iff_lem_602 {τ τ' K : Type} [CommRing K] (e : τ ≃ τ') {y : τ' → K} {a : K} {g : ℕ}
    (h : AlgOfSize g y a) : AlgOfSize g (y ∘ e) a := by
  obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, hH⟩ := h
  refine ⟨rename (Option.map e.symm) H, fun h0 => h_ne_zero_hyp_280 ?_, h_step_hyp_60686.rename _, ?_⟩
  · exact rename_injective _ (Option.map_injective e.symm.injective) (h0.trans (map_zero _).symm)
  · rw [aeval_rename]
    refine (congrArg (fun v => aeval v H) ?_).trans hH
    funext o
    cases o <;> simp

theorem artin_galois_eq_lem_826 {F L E ι : Type} [Field F] [Field L] [Field E] [Algebra F L] [Algebra F E]
    (v : L →ₐ[F] E) (x : ι → L) (h : ∀ y, v y ∈ IntermediateField.adjoin F (Set.range fun i => v (x i))) :
    IntermediateField.adjoin F (Set.range x) = ⊤ := by
  rw [eq_top_iff]
  intro y _
  have hy : v y ∈ (IntermediateField.adjoin F (Set.range x)).map v := by
    rw [IntermediateField.adjoin_map, ← Set.range_comp]
    exact h y
  obtain ⟨z, hz, hzy⟩ := (IntermediateField.mem_map _).1 hy
  rwa [v.toRingHom.injective hzy] at hz

end Corollaries.LogCotangent.ArtinGaloisNs2708
