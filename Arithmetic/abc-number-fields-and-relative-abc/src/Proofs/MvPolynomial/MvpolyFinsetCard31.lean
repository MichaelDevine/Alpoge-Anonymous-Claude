import Proofs.MvPolynomial.MvpolyMatrixDet184

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.V.aux_sym_7037 AuxNs3991

namespace AuxNs5220

lemma mono (hB : AuxNs3435) {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : aux_sym_388 g P) : aux_sym_388 g' P :=
  (hB σ σ g g' P P).1 h hP

lemma mvpoly_lem_147 (hB : AuxNs3435) {σ : Type} (i : σ) : aux_sym_388 1 (X i : MvPolynomial σ ℤ) :=
  (hB σ σ 0 0 0 0).2.2.1 i

lemma of_mvpoly_lem_128 (hB : AuxNs3435) {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}
    (hP : aux_sym_388 g P) (hQ : aux_sym_388 g' Q) : aux_sym_388 (g + g') (P * Q) :=
  (hB σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

lemma mvpoly_lem_99 (hB : AuxNs3435) {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ}
    (hP : aux_sym_388 g P) (i : σ) : aux_sym_388 (2 * g) (pderiv i P) :=
  (hB σ σ g g P P).2.2.2.2.2.2.2.2.1 hP i

lemma of_mvpoly_lem_284 (hB : AuxNs3435) {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ}
    (hP : aux_sym_388 g P) (f : σ → τ) : aux_sym_388 g (rename f P) :=
  (hB σ τ g g P P).2.2.2.2.2.2.2.2.2.1 hP f

lemma card_sum_mem_of_mvpoly_lem_3 (hB : AuxNs3435) {σ τ : Type} {g : ℕ} (s : Finset τ)
    (f : τ → MvPolynomial σ ℤ) (h : ∀ i ∈ s, aux_sym_388 g (f i)) :
    aux_sym_388 (g + s.card) (∑ i ∈ s, f i) :=
  ((hB σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f h).1

lemma aux_le_lem_4943 (g : ℕ) : 3 * g + 2 ≤ (g + 2) ^ 20 := by
  have h : (g + 2) ^ 2 ≤ (g + 2) ^ 20 := Nat.pow_le_pow_right (by omega) (by norm_num)
  nlinarith

end AuxNs5220

open AuxNs5220 in
theorem aux_lem_27713 : AuxNs5220 := by
  intro hB s r D W T θ e t g φ _ _ P 𝓛 hS i
  obtain ⟨-, ⟨-, -, hρ⟩, hcard⟩ := hS
  have key := aux_le_lem_4943 g
  rcases i with ⟨i, _ | a⟩
  · exact mono hB (by omega) (of_mvpoly_lem_284 hB (hρ i) _)
  · simp only [mvpolyDef_61, Option.elim]
    refine mono hB ?_ (card_sum_mem_of_mvpoly_lem_3 hB (g := 2 * g + (1 + 1)) _ _ fun l _ =>
      of_mvpoly_lem_128 hB (of_mvpoly_lem_284 hB (mvpoly_lem_99 hB (hρ i) _) _)
        (of_mvpoly_lem_128 hB (mvpoly_lem_147 hB _) (mvpoly_lem_147 hB _)))
    rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    omega
