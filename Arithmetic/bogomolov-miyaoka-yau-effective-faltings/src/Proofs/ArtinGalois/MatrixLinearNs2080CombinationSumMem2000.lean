module
public import Proofs.ArtinGalois.LogCotangentLinearArtinGalois1012

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.MatrixLinearNs2080
open ArtinGaloisLinearNs

section Combination
variable {E C K : Type} [Field E] [Field C] [Field K] [Algebra E C] [Algebra E K] [Algebra C K]
  [IsScalarTower E C K]

theorem sum_mem_lem_2000 {n : ℕ} (D : Fin n → Derivation E K K) (x : K) : (∑ i, D i) x = ∑ i, D i x := by
  have := congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := E) (A := K) (M := K)) D Finset.univ) x
  simpa [Derivation.coeFnAddMonoidHom_apply, Finset.sum_apply] using this

theorem sum_eq_zero_lem_240 [CharZero E] {σ : Type} [Finite σ] {ξ : σ → K}
    (hξ : IntermediateField.adjoin E (Set.range ξ) = ⊤) (u : Derivation E K K) :
    ∃ (n : ℕ) (f : Fin n → K) (u' : Fin n → Derivation E C C), ∀ ũ : Fin n → Derivation E K K,
      (∀ i c, ũ i (algebraMap C K c) = algebraMap C K (u' i c)) →
        ∀ c : C, (u - ∑ i, f i • ũ i) (algebraMap C K c) = 0 := by
  classical
  obtain ⟨n, y, hy⟩ := MatrixLinearNs1930.matrix_linear_exists_lem_1146 (C := C) hξ
  choose u' hu' using fun i => MatrixLinearNs1930.matrix_linear_eq_lem_168 (K := C) hy.1 fun j => if i = j then (1 : C) else 0
  refine ⟨n, fun i => u (algebraMap C K (y i)), u', fun ũ h_step_hyp_18730 c => ?_⟩
  have h_step_hyp_13630 : ∀ s ∈ Set.range y, ((u - ∑ i, u (algebraMap C K (y i)) • ũ i).compAlgebraMap C) s = 0 := by
    rintro _ ⟨j, rfl⟩
    rw [Derivation.compAlgebraMap_apply, Derivation.sub_apply, sum_mem_lem_2000]
    simp only [Derivation.smul_apply, h_step_hyp_18730, hu', smul_eq_mul, apply_ite (algebraMap C K), map_one, map_zero,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, sub_self]
  haveI := hy.isAlgebraic_field
  have := MatrixLinearNs1930.matrix_linear_eq_zero_lem_1238 _ h_step_hyp_13630 (Algebra.IsAlgebraic.isAlgebraic c)
  rwa [Derivation.compAlgebraMap_apply] at this

end Combination

section Descent
variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : PolynomialRingsNs1216 ρ}
  {E K : Type} [Field E] [Field K] [Algebra k E] [Algebra E K] [Algebra k K] [IsScalarTower k E K]
  {o : Fin (r + 1)} {ξ : Fin (r + 1) → K}

theorem inj_prop_lem_84 [CharZero E] (hSp : ω.IsMvpolyPolySumExistsPred) (h : ω.IsAbelianHeightsEqZeroPred8 o ξ)
    (hξ : IntermediateField.adjoin E (Set.range ξ) = ⊤) :
    Function.Injective (artinGaloisDef_1012 (E := E) ω o ξ) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro D hD
  have hl := hSp K o ξ h (D.restrictScalars k) fun a => congrFun hD a
  refine Derivation.ext fun x => ?_
  rw [Derivation.zero_apply]
  have hx : x ∈ IntermediateField.adjoin E (Set.range ξ) := hξ ▸ IntermediateField.mem_top
  exact MatrixLinearNs1930.matrix_linear_eq_zero_lem_1238 D (S := Set.range ξ) (by rintro _ ⟨l, rfl⟩; exact hl l)
    (isAlgebraic_algebraMap (⟨x, hx⟩ : IntermediateField.adjoin E (Set.range ξ)))

theorem sum_eq_lem_1516 {m : ℕ} (D : Derivation E K K) (f : Fin m → K) (ũ : Fin m → Derivation E K K)
    (ν : Derivation E K K) (s : Fin m → Derivation E K K) (h_step_hyp_24422 : Derivation E K K) (a : Fin ω.g)
    (ha : ∀ i, D (artinGaloisDef_1012 ω o ξ (ũ i) a) = artinGaloisDef_1012 ω o ξ (s i) a)
    (hν : D (artinGaloisDef_1012 ω o ξ ν a) = artinGaloisDef_1012 ω o ξ h_step_hyp_24422 a) :
    D (artinGaloisDef_1012 ω o ξ (∑ i, f i • ũ i + ν) a) =
      artinGaloisDef_1012 ω o ξ (∑ i, D (f i) • ũ i + ∑ i, f i • s i + h_step_hyp_24422) a := by
  simp only [map_add, map_sum, map_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Derivation.leibniz, ha, hν, Finset.sum_add_distrib]
  simp only [mul_comm]
  ring

variable [CharZero E] {C : IntermediateField E K}
  (hN : ∀ D : Derivation E K K, MatrixLinearNs836 (artinGaloisDef_1012 (E := E) ω o ξ) D ↔ ∀ f ∈ C, D f = 0)
  {p : ℕ} {lam : Fin p → Fin ω.g → E}
  (val_fld_4140 : ∀ t : Fin ω.g → K, (∀ i, ∑ a, lam i a • t a = 0) →
    ∃ D, MatrixLinearNs836 (artinGaloisDef_1012 (E := E) ω o ξ) D ∧ artinGaloisDef_1012 ω o ξ D = t)
  {w' : Derivation E C C → Fin p → C} {n : ℕ} (hn : 0 < n)
  (hrel : ∀ (D : Derivation E K K) (D' : Derivation E C C), (∀ f, D (algebraMap C K f) = algebraMap C K (D' f)) →
    ∀ i, algebraMap C K (w' D' i) = n • ∑ a, lam i a • ω.value_2 a o ξ D)
include hN

theorem artin_galois_prop_lem_2902 {D : Derivation E K K} {D' : Derivation E C C}
    (hD : ∀ f, D (algebraMap C K f) = algebraMap C K (D' f)) (hst : MatrixLinearNs836 (artinGaloisDef_1012 (E := E) ω o ξ) D) :
    D' = 0 := by
  refine Derivation.ext fun f => ?_
  rw [Derivation.zero_apply]
  apply (algebraMap C K).injective
  rw [← hD, map_zero]
  exact (hN D).1 hst _ f.2

include val_fld_4140 hn hrel

theorem artin_galois_eq_zero_lem_100 (hSp : ω.IsMvpolyPolySumExistsPred) (h : ω.IsAbelianHeightsEqZeroPred8 o ξ)
    (hξ : IntermediateField.adjoin E (Set.range ξ) = ⊤) {D' : Derivation E C C} (hw : w' D' = 0) : D' = 0 := by
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap E K).injective
  obtain ⟨D, hD⟩ := MatrixLinearNs1930.matrix_linear_eq_lem_13060 (K := K) D'
  have h0 : ∀ i, ∑ a, lam i a • ω.value_2 a o ξ D = 0 := fun i => by
    have := hrel D D' hD i
    rw [hw, Pi.zero_apply, map_zero] at this
    exact (smul_eq_zero.1 this.symm).resolve_left (Nat.pos_iff_ne_zero.1 hn)
  obtain ⟨CoreArithmeticNs646, hD0, h_step_hyp_45788⟩ := val_fld_4140 _ h0
  have : CoreArithmeticNs646 = D := inj_prop_lem_84 hSp h hξ (h_step_hyp_45788.trans rfl)
  subst this
  exact artin_galois_prop_lem_2902 hN hD hD0

theorem artin_galois_eq_zero_lem_578 (hSp : ω.IsMvpolyPolySumExistsPred) (hC : ω.Closed2) (h : ω.IsAbelianHeightsEqZeroPred8 o ξ)
    (hξ : IntermediateField.adjoin E (Set.range ξ) = ⊤) {D' : Derivation E C C} (hst : MatrixLinearNs836 w' D') :
    D' = 0 := by
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap E K).injective
  obtain ⟨D, hD⟩ := MatrixLinearNs1930.matrix_linear_eq_lem_13060 (K := K) D'
  refine artin_galois_prop_lem_2902 hN hD fun u => ?_
  obtain ⟨m, f, u', h_exists_hyp_268⟩ := sum_eq_zero_lem_240 (C := C) hξ u
  choose ũ h_step_hyp_18730 using fun i => MatrixLinearNs1930.matrix_linear_eq_lem_13060 (K := K) (u' i)
  have hν := h_exists_hyp_268 ũ h_step_hyp_18730
  have h_norm_lt_hyp_24 : MatrixLinearNs836 (artinGaloisDef_1012 (E := E) ω o ξ) (u - ∑ i, f i • ũ i) :=
    (hN _).2 fun x hx => hν ⟨x, hx⟩
  have hs : ∀ i, ∃ s : Derivation E K K, (fun a => D (artinGaloisDef_1012 ω o ξ (ũ i) a)) = artinGaloisDef_1012 ω o ξ s := by
    intro i
    obtain ⟨s', hs'⟩ := hst (u' i)
    obtain ⟨s, hs⟩ := MatrixLinearNs1930.matrix_linear_eq_lem_13060 (K := K) s'
    have hδ : ∀ l, ∑ a, lam l a • (D (ω.value_2 a o ξ (ũ i)) - ω.value_2 a o ξ s) = 0 := by
      intro l
      have h1 := hrel (ũ i) (u' i) (h_step_hyp_18730 i) l
      have h2 := hrel s s' hs l
      have h3 : D (algebraMap C K (w' (u' i) l)) = algebraMap C K (w' s' l) := by
        rw [hD, ← congrFun hs' l]
      rw [h1, h2, map_nsmul, map_sum] at h3
      simp only [Derivation.map_smul] at h3
      rw [← sub_eq_zero, ← smul_sub, ← Finset.sum_sub_distrib] at h3
      simp only [← smul_sub] at h3
      exact (smul_eq_zero.1 h3).resolve_left (Nat.pos_iff_ne_zero.1 hn)
    obtain ⟨d, -, hde⟩ := val_fld_4140 _ hδ
    refine ⟨s + d, funext fun a => ?_⟩
    rw [map_add, Pi.add_apply, hde, artin_galois_eq_lem_5058, artin_galois_eq_lem_5058]
    ring
  choose s hs using hs
  obtain ⟨h_step_hyp_24422, h_sum_hyp_34⟩ := (artin_galois_eq_lem_1200 hC h).1 h_norm_lt_hyp_24 D
  have hu : u = ∑ i, f i • ũ i + (u - ∑ i, f i • ũ i) := (add_sub_cancel _ _).symm
  refine ⟨∑ i, D (f i) • ũ i + ∑ i, f i • s i + h_step_hyp_24422, funext fun a => ?_⟩
  have ha : ∀ i, D (artinGaloisDef_1012 ω o ξ (ũ i) a) = artinGaloisDef_1012 ω o ξ (s i) a := fun i => congrFun (hs i) a
  have h_le_hyp_9968 := congrFun h_sum_hyp_34 a
  conv_lhs => rw [hu]
  exact sum_eq_lem_1516 D f ũ _ s h_step_hyp_24422 a ha h_le_hyp_9968

end Descent

end Corollaries.LogCotangent.MatrixLinearNs2080
