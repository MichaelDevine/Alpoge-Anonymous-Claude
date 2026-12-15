module

public import Proofs.WittSubspace.EffectiveFormMvpolyPolyMvpoly
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

public section

namespace Arithmetic2.CurveReduction.EffectiveForm
open MvPolynomial Arithmetic2.V.EffectiveForm

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded2 g P) : Bounded2 g' P :=
  (combinatorics_graph_eq_lem_6106 σ σ g g' P 0).1 h hP

private theorem witt_subspace_prop_of_mvpoly_poly_lem_18 {σ : Type} {g g' : ℕ} {q : Polynomial (MvPolynomial σ ℤ)}
    (h : g ≤ g') (hq : PolynomialRingsNs1488 g q) : PolynomialRingsNs1488 g' q :=
  ⟨hq.1.trans h, fun k => witt_subspace_prop_of_mvpoly_poly_lem_190 h (hq.2 k)⟩

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_1020 {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (f : σ → τ)
    (hP : Bounded2 g P) : Bounded2 g (rename f P) :=
  (combinatorics_graph_eq_lem_6106 σ τ g g P 0).2.2.2.2.2.2.2.2.2.1 hP f

private theorem mvpoly_poly_tot_deg_eq_lem_20 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) :
    Bounded2 g (-P) :=
  (combinatorics_graph_eq_lem_6106 σ σ g g P 0).2.2.2.2.1 hP

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_300 {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 g P)
    (hQ : Bounded2 g' Q) : Bounded2 (g + g') (P * Q) :=
  (combinatorics_graph_eq_lem_6106 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem mvpoly_poly_inj_le_lem_8 {σ : Type} (l : σ) : Bounded2 1 (X l : MvPolynomial σ ℤ) :=
  (combinatorics_graph_eq_lem_6106 σ σ 1 1 0 0).2.2.1 l

private theorem mvpoly_poly_le_lem_90 {σ : Type} (g : ℕ) : Bounded2 g (0 : MvPolynomial σ ℤ) :=
  (combinatorics_graph_eq_lem_6106 σ σ g g 0 0).2.1

private theorem mvpoly_poly_eq_lem_34 {σ : Type} (g : ℕ) : Bounded2 g (1 : MvPolynomial σ ℤ) := by
  simpa using (combinatorics_graph_eq_lem_6106 σ σ g g 0 0).2.2.2.1 1 (Nat.one_le_two_pow)

private def polynomialRingsDef_818 {ι β : Type} [DecidableEq ι] {T : Finset ι} (i : ι) (b : β) (l : T) :
    β ⊕ T.erase i :=
  if h : l.1 = i then .inl b else .inr ⟨l.1, Finset.mem_erase.2 ⟨h, l.2⟩⟩

private theorem polynomial_rings_eq_lem_4176 {ι β F : Type} [DecidableEq ι] {T : Finset ι} {i : ι}
    (b : β) (t : ι → F) (v : β → F) (core_arithmetic_eq_lem_15176 : v b = t i) :
    Sum.elim v (fun l : T.erase i => t l) ∘ polynomialRingsDef_818 i b = fun l : T => t l := by
  funext l
  by_cases h : l.1 = i
  · simp [polynomialRingsDef_818, h, core_arithmetic_eq_lem_15176]
  · simp [polynomialRingsDef_818, h]

theorem polynomial_rings_eq_lem_2042 : IsCoreArithmeticEqPred906 := by
  intro G G' hGG' h_step_hyp_27950 h_step_hyp_58122 ι F _ _ _ g T i t x _ hti hx
  have h_eq_hyp_9320 := core_arithmetic_eq_lem_4820 G hGG'.1
  have hlt : ∀ b, b < G b := h_eq_hyp_9320.1
  set w : T.erase i → F := fun l => t l
  set u : T → F := fun l => t l
  obtain ⟨μ, h_step_hyp_38966, h_finrank_hyp_26, h_step_hyp_22498, h_step_hyp_37794, -⟩ := h_step_hyp_58122 _ F g w (t i) hti
  obtain ⟨ν, h_step_hyp_42862, h_mem_hyp_3106, h_log_le_hyp_1116, h_eq_hyp_9204, -⟩ := h_step_hyp_58122 _ F g u x hx
  set a := ν.leadingCoeff
  have abelianHeightsDef_168 : PolynomialRingsNs1488 (G g) (Polynomial.X - Polynomial.C (rename (polynomialRingsDef_818 i ()) a)) := by
    refine ⟨by rw [Polynomial.natDegree_X_sub_C]; have := hlt g; omega, fun k => ?_⟩
    rcases k with _ | _ | k
    · simpa using mvpoly_poly_tot_deg_eq_lem_20 (polynomial_rings_prop_of_mvpoly_poly_lem_1020 (polynomialRingsDef_818 i ()) (h_step_hyp_42862.2 ν.natDegree))
    · simpa using mvpoly_poly_eq_lem_34 (G g)
    · simpa [Polynomial.coeff_X, Polynomial.coeff_C] using mvpoly_poly_le_lem_90 (G g)
  obtain ⟨χ, e, h_norm_hyp_126, h_step_hyp_35788, h_step_hyp_45468⟩ := h_step_hyp_27950 (T.erase i) Unit (G g) (fun _ => μ)
    (Polynomial.X - Polynomial.C (rename (polynomialRingsDef_818 i ()) a)) (by have := hlt g; simp; omega)
    (fun _ => ⟨h_step_hyp_38966, h_finrank_hyp_26⟩) abelianHeightsDef_168 (Polynomial.monic_X_sub_C _)
  have h_step_hyp_54714 : mvpolyPolyMvpolyDef_76 w (aeval u a) χ = 0 := by
    have hs : Sum.elim (fun _ : Unit => t i) w ∘ polynomialRingsDef_818 i () = u :=
      polynomial_rings_eq_lem_4176 () t _ rfl
    refine h_step_hyp_45468 F w (fun _ => t i) _ (fun _ => h_step_hyp_37794) ?_
    simp [mvpolyPolyMvpolyDef_76, aeval_rename, hs]
  have hua : aeval u a ≠ 0 := h_log_le_hyp_1116
  let _ : Invertible (aeval u a) := invertibleOfNonzero hua
  have h_step_hyp_32032 : PolynomialRingsNs1624 (G (G g)) w (aeval u a)⁻¹ := by
    refine ⟨χ.reverse, ⟨(Polynomial.reverse_natDegree_le χ).trans h_norm_hyp_126.1, fun k => ?_⟩, ⟨0, ?_⟩, ?_⟩
    · rw [Polynomial.coeff_reverse]
      exact h_norm_hyp_126.2 _
    · simpa [Polynomial.coeff_zero_reverse, h_step_hyp_35788] using pow_ne_zero e h_step_hyp_22498
    · rw [← invOf_eq_inv]
      exact (Polynomial.eval₂_reverse_eq_zero_iff _ _ χ).2 h_step_hyp_54714
  obtain ⟨ρ, h_step_hyp_53074, h_step_hyp_29196, h_le_hyp_9478, hρr, -⟩ := h_step_hyp_58122 _ F (G (G g)) w _ h_step_hyp_32032
  set h : Polynomial (MvPolynomial (Fin 2 ⊕ T.erase i) ℤ) := Polynomial.X ^ ν.natDegree +
    Polynomial.C (X (.inl 1)) * ν.eraseLead.map (rename (polynomialRingsDef_818 i (0 : Fin 2))).toRingHom
  have h_step_hyp_40434 : G g ≤ G (G (G g)) := (hlt _).le.trans (hlt _).le
  have h_nat_deg_le_hyp_12 : h.natDegree ≤ ν.natDegree := by
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
    refine (Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_map_le.trans ?_)
    exact (Polynomial.eraseLead_natDegree_le _).trans (Nat.sub_le _ _)
  have h_step_hyp_53824 : h.Monic := by
    refine (Polynomial.monic_X_pow _).add_of_left (Polynomial.degree_lt_degree ?_)
    refine (Polynomial.natDegree_C_mul_le _ _).trans_lt (Polynomial.natDegree_map_le.trans_lt ?_)
    rw [Polynomial.natDegree_X_pow]
    exact (Polynomial.eraseLead_natDegree_le _).trans_lt (Nat.sub_lt h_mem_hyp_3106 one_pos)
  have h_step_hyp_32836 : PolynomialRingsNs1488 (G (G (G g))) h := by
    refine ⟨h_nat_deg_le_hyp_12.trans (h_step_hyp_42862.1.trans h_step_hyp_40434), fun k => ?_⟩
    simp only [h, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul,
      Polynomial.coeff_map, Polynomial.eraseLead_coeff, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    by_cases hk : k = ν.natDegree
    · simpa [hk] using mvpoly_poly_eq_lem_34 _
    · simp only [hk, ↓reduceIte, zero_add]
      have hle : 1 + G g ≤ G (G (G g)) := by
        have := hlt (G g)
        have := hlt (G (G g))
        omega
      have hX : Bounded2 1 (X (.inl 1) : MvPolynomial (Fin 2 ⊕ T.erase i) ℤ) := mvpoly_poly_inj_le_lem_8 _
      have hr := polynomial_rings_prop_of_mvpoly_poly_lem_1020 (polynomialRingsDef_818 i (0 : Fin 2)) (h_step_hyp_42862.2 k)
      exact witt_subspace_prop_of_mvpoly_poly_lem_190 hle (polynomial_rings_prop_of_mvpoly_poly_lem_300 hX hr)
  obtain ⟨χ', e', h_step_hyp_13132, h_step_hyp_24946, h_step_hyp_36520⟩ := h_step_hyp_27950 (T.erase i) (Fin 2) (G (G (G g))) ![μ, ρ] h
    (by have := hlt (G (G g)); have := hlt (G g); have := hlt g; simp; omega)
    (by simp [Fin.forall_fin_two, h_finrank_hyp_26, h_step_hyp_29196, h_step_hyp_53074, witt_subspace_prop_of_mvpoly_poly_lem_18 h_step_hyp_40434 h_step_hyp_38966]) h_step_hyp_32836 h_step_hyp_53824
  have hxr : mvpolyPolyMvpolyDef_76 w x χ' = 0 := by
    refine h_step_hyp_36520 F w ![t i, (aeval u a)⁻¹] x (by simp [Fin.forall_fin_two, h_step_hyp_37794, hρr]) ?_
    have hs : Sum.elim ![t i, (aeval u a)⁻¹] w ∘ polynomialRingsDef_818 i (0 : Fin 2) = u :=
      polynomial_rings_eq_lem_4176 0 t _ rfl
    have hc : (aeval (R := ℤ) (Sum.elim ![t i, (aeval u a)⁻¹] w)).toRingHom.comp
        (rename (R := ℤ) (polynomialRingsDef_818 i (0 : Fin 2))).toRingHom = (aeval (R := ℤ) u).toRingHom :=
      RingHom.ext fun p => by simp [aeval_rename, hs]
    have hν := h_eq_hyp_9204
    rw [mvpolyPolyMvpolyDef_76, ← Polynomial.eraseLead_add_C_mul_X_pow ν] at hν
    simp only [mvpolyPolyMvpolyDef_76, h, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_X_pow, Polynomial.eval₂_map, hc] at hν ⊢
    rw [eq_neg_of_add_eq_zero_left hν]
    simp [a, hua]
  refine ⟨χ', witt_subspace_prop_of_mvpoly_poly_lem_18 ?_ h_step_hyp_13132, ⟨χ'.natDegree, ?_⟩, hxr⟩
  · exact (h_eq_hyp_9320.2.2.2.1 4 99 g g (by norm_num) le_rfl).trans (hGG'.2 g)
  · simpa [h_step_hyp_24946, Fin.prod_univ_two] using pow_ne_zero e' (mul_ne_zero h_step_hyp_22498 h_le_hyp_9478)

end Arithmetic2.CurveReduction.EffectiveForm
