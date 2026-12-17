import Proofs.General.AuxDefs22
import Proofs.Matrix.MatrixDetIdealNonempty
set_option autoImplicit false

namespace aux_sym_7646.K
open Matrix

theorem aux_sym_1183.aux_sym_7797 {R ι Λ : Type} [CommRing R] [Fintype ι] {κ : ι → Λ} {g h : Matrix ι ι R} (hg : aux_sym_788 κ g) (hh : aux_sym_788 κ h) :
    aux_sym_788 κ (g * h) := fun i j hij => by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun l _ => ?_
  by_cases h1 : κ i = κ l
  · rw [hh l j (h1 ▸ hij), mul_zero]
  · rw [hg i l h1, zero_mul]

theorem aux_lem_29767 : matrixDetRingHomDef_21 → sumDef_159 → matrixDetRingHomDef_16 := by
  intro al aux_sym_10648 Ω ι Λ _ _ _ _ m κ x hx
  have hw : ∀ (I : Fin m → ι) (n : ι → ℕ), ∑ i, wt I i * n i = ∑ s, n (I s) := fun I n => (aux_sym_1183.aux_sym_347 I n).symm
  have aux_sym_8036 : ∀ h : Matrix ι ι Ω, h.det ≠ 0 → {I | aux_sym_47 h x I ≠ 0}.Nonempty := by
    intro h hh
    by_contra h0
    have h1 : ∀ I, aux_sym_47 h x I = 0 := fun I => by_contra fun hI => h0 ⟨I, hI⟩
    obtain ⟨h2, h3, -⟩ := al Ω ι m 0 (fun _ => 0) h⁻¹ h x
    rw [Matrix.nonsing_inv_mul h (isUnit_iff_ne_zero.2 hh), h3] at h2
    apply hx
    rw [h2]
    funext I
    exact Finset.sum_eq_zero fun J _ => by rw [h1, mul_zero]
  obtain ⟨S, ⟨h, hb, hd, rfl⟩, d, n, d0, c1, c2⟩ := aux_sym_1183.aux_sym_216 (J := Fin m → ι) (ι := ι) wt
    {S | ∃ h : Matrix ι ι Ω, aux_sym_788 κ h ∧ h.det ≠ 0 ∧ S = {I | aux_sym_47 h x I ≠ 0}}
    ⟨_, 1, fun i j hij => Matrix.one_apply_ne fun e => hij (by rw [e]), by simp, rfl⟩ (by
      rintro S ⟨h, -, hd, rfl⟩ _
      have := (aux_sym_8036 h hd).to_subtype
      exact aux_sym_10648 ι _ fun s i => (wt (s : {I | aux_sym_47 h x I ≠ 0}).1 i : ℚ))
  simp only [hw] at c1 c2
  refine ⟨h, d, n, hb, hd, d0, c1, fun k _ φ l lb ln ld => ?_⟩
  obtain ⟨R, _, a, j, ψ, l', hj, ja, h_step_37421, rfl, aux_sym_9902⟩ := aux_sym_1183.spec φ l ld
  have z : ∀ i i', (l'.map j) i i' = 0 → (l'.map ψ) i i' = 0 := fun i i' h0 => by
    have h1 : l' i i' = 0 := hj (by rw [map_zero]; exact h0)
    rw [Matrix.map_apply, h1, map_zero]
  have lb' : aux_sym_788 κ (l'.map ψ) := fun i i' hh => z i i' (lb i i' hh)
  have h_step_55699 : aux_sym_788 n (l'.map ψ) := fun i i' hh => z i i' (ln i i' hh)
  obtain ⟨-, -, -, -, -, aux_sym_1912⟩ := al Ω ι m d n (l'.map ψ) (l'.map ψ) (aux_sym_47 h x)
  obtain ⟨a7, aux_sym_10581⟩ := (aux_sym_1912 (fun i i' hh => h_step_55699 i i' hh.ne) (fun i i' => by
    by_cases hh : n i = n i'
    · rw [if_pos hh]
    · rw [if_neg hh]; exact h_step_55699 i i' hh)).2 c1 d0
  have a1 := (al Ω ι m d n (l'.map ψ) h x).1
  obtain ⟨c, c0, aux_sym_7755, cs⟩ := c2 _ ⟨l'.map ψ * h, aux_sym_1183.aux_sym_7797 lb' hb, by rw [Matrix.det_mul]; exact mul_ne_zero aux_sym_9902 hd, rfl⟩
    (fun I hI => aux_sym_10581 I (by rw [← a1]; exact hI))
  refine ⟨c, c0, fun I hI => aux_sym_7755 I ?_, cs⟩
  rintro ⟨h1, h2⟩
  obtain ⟨-, -, -, -, aux_sym_6135, -⟩ := al R ι m d n l' l' (a ∘ lead d n (aux_sym_47 h x))
  have aux_sym_8407 := congrFun (aux_sym_6135 k j).1 I
  have aux_sym_6691 := congrFun (aux_sym_6135 Ω ψ).1 I
  have e1 : j ∘ a ∘ lead d n (aux_sym_47 h x) = φ ∘ lead d n (aux_sym_47 h x) := funext fun J => ja _
  have e2 : ψ ∘ a ∘ lead d n (aux_sym_47 h x) = lead d n (aux_sym_47 h x) := funext fun J => h_step_37421 _
  rw [e1, hI] at aux_sym_8407
  have aux_sym_5404 : aux_sym_47 l' (a ∘ lead d n (aux_sym_47 h x)) I = 0 := hj (by rw [map_zero]; exact aux_sym_8407)
  rw [e2, ← a7, ← a1, Function.comp_apply, aux_sym_5404, map_zero] at aux_sym_6691
  apply h1
  have aux_sym_9087 : lead d n (aux_sym_47 (l'.map ψ * h) x) I = aux_sym_47 (l'.map ψ * h) x I := if_pos h2
  rw [← aux_sym_9087]; exact aux_sym_6691.symm

end aux_sym_7646.K
