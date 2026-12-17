module
public import Proofs.Derivation.DerivationKaehlerMvpoly7

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs5683
open MvPolynomial aux_sym_5167.V.aux_sym_7037 aux_sym_5167.AuxNs2876 Fintype
open scoped Nat

variable {g M : ℕ}

private theorem aux_eq_lem_16586 {d e : ℕ} {x : aux_sym_10545 g} (hd : AuxNs4854 d x)
    (he : AuxNs4854 e x) (hx : x ≠ 0) : d = e := by
  by_contra hde
  have hs : ∀ k ∈ ({d, e} : Finset ℕ), AuxNs4854 k (if k = d then x else -x) := by
    intro k hk
    rcases Finset.mem_insert.1 hk with rfl | hk
    · simpa using hd
    · rw [Finset.mem_singleton.1 hk]
      have h := he.aux_lem_101 (-1)
      simpa [Ne.symm hde] using h
  have hsum : ∑ k ∈ ({d, e} : Finset ℕ), (if k = d then x else -x) = 0 := by
    simp [Finset.sum_pair hde, Ne.symm hde]
  have h := AuxNs4854.aux_eq_zero_lem_11 hs hsum d (Finset.mem_insert_self _ _)
  simp only [↓reduceIte] at h
  exact hx h

private theorem aux_le_lem_3842 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (s : ℕ) : 1 ≤ G^[2] s ∧ s ≤ G^[2] s := by
  have hle : ∀ b, b + 2 ≤ G b := fun b => (Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b)
  simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, Function.id_def]
  constructor <;> linarith [hle s, hle (G s)]

private theorem mvpoly_lem_226 {σ : Type} {b : ℕ} (hb : 1 ≤ b) (i : σ) : aux_sym_388 b (X i : MvPolynomial σ ℤ) := by
  classical
  refine ⟨by rw [totalDegree_X]; exact hb, ?_⟩
  rw [support_X, Finset.sum_singleton, coeff_X]
  simpa using Nat.one_le_two_pow

private theorem mvpoly_lem_83 {σ : Type} (b : ℕ) : aux_sym_388 b (0 : MvPolynomial σ ℤ) :=
  ⟨by rw [totalDegree_zero]; exact Nat.zero_le _, by simp⟩

private theorem mvpoly_alg_hom_eq_zero_lem_2 {P : AuxNs3551 g M} {d n : ℕ} (hn : 0 < n) {F : aux_sym_765 g}
    (hF : AuxNs6355 d F) {y : P.η} (hy : P.gen y = n * algebraMap (aux_sym_765 g) (aux_sym_10545 g) F) :
    ∃ W : MvPolynomial P.AuxNs73 ℤ, W.IsWeightedHomogeneous P.aux_sym_257 d ∧ (W = 0 ∨ W = X (Sum.inr y)) ∧
      aeval P.auxDef_10981 W = n * algebraMap (aux_sym_765 g) (aux_sym_10545 g) F := by
  by_cases h0 : algebraMap (aux_sym_765 g) (aux_sym_10545 g) F = 0
  · exact ⟨0, isWeightedHomogeneous_zero _ _ _, Or.inl rfl, by rw [map_zero, h0, mul_zero]⟩
  · have hn' : (n : aux_sym_10545 g) ≠ 0 := by
      rw [← map_natCast (algebraMap ℚ (aux_sym_10545 g))]
      exact (map_ne_zero _).2 (Nat.cast_ne_zero.2 hn.ne')
    have aux_sym_8036 : P.gen y ≠ 0 := by
      rw [hy]
      exact mul_ne_zero hn' h0
    have hfr : AuxNs4854 d (P.gen y) := by
      rw [hy]
      exact_mod_cast (alg_hom_lem_9 hF).aux_lem_101 n
    have hwt : P.wt y = d := aux_eq_lem_16586 (P.fld_2574 y) hfr aux_sym_8036
    refine ⟨X (Sum.inr y), ?_, Or.inr rfl, by rw [aeval_X]; exact hy⟩
    have h := isWeightedHomogeneous_X ℤ P.aux_sym_257 (Sum.inr y : P.AuxNs73)
    rwa [show P.aux_sym_257 (Sum.inr y) = d from hwt] at h

theorem mvpoly_alg_hom_le_lem_2 {G : ℕ → ℕ} (hG : aux_sym_8606 G) (hT : auxDef_3832 G) {P : AuxNs3551 g M} {s : ℕ}
    (hP : AuxNs2734 P s) (h_step_52168 : auxDef_2144 g M) :
    ∃ c : ℕ, 0 < c ∧ c ≤ G^[2] s ∧ ∃ W : Frame g M → MvPolynomial P.AuxNs73 ℤ,
      (∀ f, (W f).IsWeightedHomogeneous P.aux_sym_257 (auxDef_4242 g) ∧ aux_sym_388 (G^[2] s) (W f)) ∧
      (∀ f, aeval P.auxDef_10981 (W f) = c * algebraMap (aux_sym_765 g) (aux_sym_10545 g) (auxDef_10476 M f)) ∧
      ∃ D : (Fin g → aux_sym_10374 g M) → MvPolynomial P.AuxNs73 ℤ,
        (∀ E, (D E).IsWeightedHomogeneous P.aux_sym_257 (g + 2) ∧ aux_sym_388 (G^[2] s) (D E)) ∧
        ∀ E, aeval P.auxDef_10981 (D E) = c * algebraMap (aux_sym_765 g) (aux_sym_10545 g) (matrixDetDef_33 M E) := by
  obtain ⟨n, hn, hns, hf, hE⟩ := hP.aux_sym_4531
  choose aux_sym_886 hyf using hf
  choose aux_sym_4653 h_step_40408 using hE
  choose W hW using fun f => mvpoly_alg_hom_eq_zero_lem_2 hn (aux_lem_22358 M f) (hyf f)
  choose D hD using fun E => mvpoly_alg_hom_eq_zero_lem_2 hn (aux_lem_27246 M E) (h_step_40408 E)
  obtain ⟨h1, hs⟩ := aux_le_lem_3842 hG s
  have hb : ∀ (V : MvPolynomial P.AuxNs73 ℤ) (y : P.η), (V = 0 ∨ V = X (Sum.inr y)) → aux_sym_388 (G^[2] s) V := by
    rintro V y (rfl | rfl)
    · exact mvpoly_lem_83 _
    · exact mvpoly_lem_226 h1 _
  exact ⟨n, hn, hns.trans hs, W, fun f => ⟨(hW f).1, hb _ _ (hW f).2.1⟩, fun f => (hW f).2.2,
    D, fun E => ⟨(hD E).1, hb _ _ (hD E).2.1⟩, fun E => (hD E).2.2⟩

end aux_sym_5167.aux_sym_6953.AuxNs5683
