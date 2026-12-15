import Proofs.ArtinGalois.ArtinGaloisNs2846MvpolyPolyCoeff
set_option autoImplicit false

namespace MatrixLinearNs2160.ArtinGaloisNs2846
open MvPolynomial IntermediateField Filter ArtinGaloisNs3042 PolynomialRingsNs ENNReal
noncomputable section
variable {σ : CoreArithmeticNs3364} {ι : Type}

theorem artin_galois_eventually_of_mvpoly_poly_lem_4 (g : MvPolynomial ι σ.Q) (p : σ.I → MvPolynomial ι ArtinGaloisStruct462) (S : Finset (ι →₀ ℕ)) (hS : ∀ i, ∀ α ∉ S, (p i).coeff α = 0)
    (h : ∀ α, ∀ᶠ i in σ.U, σ.rep (g.coeff α) i = (p i).coeff α) (z : ι → σ.Q) :
    ∀ᶠ i in σ.U, σ.rep (aeval z g) i = aeval (fun j => σ.rep (z j) i) (p i) := by
  obtain ⟨G, hG⟩ := mvpoly_poly_coeff_eq_lem_182 (R := σ.I → ArtinGaloisStruct462) S (fun α i => (p i).coeff α) fun α a => funext fun i => hS i α a
  have e1 : MvPolynomial.map (Germ.coeRingHom (σ.U : Filter σ.I)) G = g := MvPolynomial.ext _ _ fun α => by
    rw [coeff_map, hG]; exact ((σ.artin_galois_eventually_lem_144 _).symm.trans (Germ.coe_eq.2 (h α))).symm
  have e2 : ∀ i, MvPolynomial.map (Pi.evalRingHom (fun _ => ArtinGaloisStruct462) i) G = p i := fun i => MvPolynomial.ext _ _ fun α => by
    rw [coeff_map, hG]; rfl
  refine (σ.combinatorics_graph_iff_lem_24 (f := eval (fun j => σ.rep (z j)) G) ?_).mono fun i e => e.trans ?_
  · refine ((map_eval (Germ.coeRingHom (σ.U : Filter σ.I)) _ G).trans ?_).symm
    rw [e1]
    exact congrArg (eval · g) (funext fun j => σ.artin_galois_eventually_lem_144 (z j))
  · refine (map_eval (Pi.evalRingHom (fun _ => ArtinGaloisStruct462) i) _ G).trans ?_
    rw [e2]; rfl
theorem artin_galois_eventually_of_mvpoly_poly_lem_16 (g : MvPolynomial ι σ.Q) : ∃ p : σ.I → MvPolynomial ι ArtinGaloisStruct462, ∀ z : ι → σ.Q,
    ∀ᶠ i in σ.U, σ.rep (aeval z g) i = aeval (fun j => σ.rep (z j) i) (p i) := by
  classical
  choose p hp using fun i => mvpoly_poly_coeff_eq_lem_182 g.support (fun α => if α ∈ g.support then σ.rep (g.coeff α) i else 0) fun α a => if_neg a
  refine ⟨p, artin_galois_eventually_of_mvpoly_poly_lem_4 g p g.support (fun i α a => (hp i α).trans (if_neg a)) fun α => ?_⟩
  by_cases a : α ∈ g.support
  · exact .of_forall fun i => ((hp i α).trans (if_pos a)).symm
  · rw [notMem_support_iff.1 a]
    exact σ.combinatorics_graph_eventually_lem_28.mono fun i e => e.trans ((hp i α).trans (if_neg a)).symm
theorem artin_galois_eventually_lem_136 (D : CoreArithmeticNs228 σ) (z : Fin (D.M + 1) → σ.Q) :
    ∀ᶠ i in σ.U, (fun j => σ.rep (matrix_linear_exists_lem_20 D.F z j) i) = matrix_linear_exists_lem_20 (D.f i) fun j => σ.rep (z j) i :=
  (eventually_all.2 fun j => artin_galois_eventually_of_mvpoly_poly_lem_4 (D.F j) (D.f · j) (Finsupp.finite_of_degree_le D.δ).toFinset
    (fun i α a => (D.prop_fld_1646 i j).coeff_eq_zero fun e => a ((Set.Finite.mem_toFinset _).2 e.le)) (D.lim j) z).mono fun _ => funext
theorem mvpoly_poly_ideal_iff_lem_34 [Finite ι] (z : σ.I → ι → ArtinGaloisStruct462) : ∃ w : ι → σ.Q, ∀ᶠ i in σ.U, (fun j => σ.rep (w j) i) = z i :=
  ⟨fun j => ((fun i => z i j : σ.I → ArtinGaloisStruct462) : σ.Q), (eventually_all.2 fun j => σ.artin_galois_iff_lem_880 fun i => z i j).mono fun _ => funext⟩
theorem artin_galois_iff_of_mvpoly_poly_lem_10 [Fintype ι] (I : Ideal (MvPolynomial ι σ.Q)) : ∃ V : σ.I → Set (ι → ArtinGaloisStruct462), (∀ i, 0 ∉ V i) ∧
    ∀ z : ι → σ.Q, z ≠ 0 ∧ I ≤ polyIdealPrimeDef σ.Q z ↔ ∀ᶠ i in σ.U, (fun j => σ.rep (z j) i) ∈ V i := by
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian I
  choose p hp using fun g : MvPolynomial ι σ.Q => artin_galois_eventually_of_mvpoly_poly_lem_16 g
  refine ⟨fun i => {z | z ≠ 0 ∧ ∀ g ∈ s, aeval z (p g i) = 0}, fun i h => h.1 rfl, fun z => ⟨fun h => (σ.combinatorics_graph_eventually_lem_42 h.1).and
    ((eventually_all_finset s).2 fun g a => ((hp g z).and (σ.abs_iff_lem_24 (aeval z g))).mono fun i e =>
      e.1.symm.trans (e.2.2 (h.2 (hs.le (Submodule.subset_span a))))), fun h => ⟨?_, hs.ge.trans (Submodule.span_le.2 fun g a => ?_)⟩⟩⟩
  · rintro rfl
    obtain ⟨i, a, b⟩ := (h.and σ.combinatorics_graph_eventually_lem_28).exists
    exact a.1 (funext fun _ => b)
  · obtain ⟨i, u, v, w⟩ := (h.and ((hp g z).and (σ.abs_iff_lem_24 (aeval z g)))).exists
    exact w.1 (v.trans (u.2 g a))
theorem artin_galois_iff_lem_312 (D : CoreArithmeticNs228 σ) : ∃ V : σ.I → Set (Fin (D.M + 1) → ArtinGaloisStruct462), (∀ i, 0 ∉ V i) ∧
    (∀ z, z ≠ 0 ∧ D.I ≤ polyIdealPrimeDef σ.Q z ↔ ∀ᶠ i in σ.U, (fun j => σ.rep (z j) i) ∈ V i) ∧ ∀ᶠ i in σ.U, ∀ z ∈ V i, matrix_linear_exists_lem_20 (D.f i) z ∈ V i := by
  obtain ⟨V, v0, a⟩ := artin_galois_iff_of_mvpoly_poly_lem_10 D.I
  refine ⟨V, v0, a, by_contra fun n => ?_⟩
  obtain ⟨z, hz⟩ := ((Ultrafilter.eventually_not.2 n).mono fun i => not_forall.1).choice
  obtain ⟨w, e⟩ := mvpoly_poly_ideal_iff_lem_34 z
  have v := (a w).2 ((hz.and e).mono fun i q => q.2 ▸ (Classical.not_imp.1 q.1).1)
  obtain ⟨i, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_1208⟩ := (hz.and (e.and (((a _).1 ⟨mt (D.nd w v.2) v.1, artin_galois_le_lem_2412 D.maps v.2⟩).and (artin_galois_eventually_lem_136 D w)))).exists
  rw [core_arithmetic_exists_lem_1208, core_arithmetic_exists_lem_182] at matrix_linear_ne_zero_lem_334
  exact witt_subspace_eq_lem_336 fun _ => matrix_linear_ne_zero_lem_334
theorem artin_galois_eventually_lem_72 (D : CoreArithmeticNs228 σ) {x} (hx : x ∈ D.P) (h : σ.I → (Fin (D.M + 1) → ArtinGaloisStruct462) → ℝ)
    (hs : ∀ i (c : ArtinGaloisStruct462) z, c ≠ 0 → h i (c • z) = h i z) : ∃ z : Fin (D.M + 1) → σ.Q, z ≠ 0 ∧ D.I ≤ polyIdealPrimeDef σ.Q z ∧ ∀ᶠ i in σ.U,
      h i (fun j => σ.rep (x j) i) ≤ h i (fun j => σ.rep (z j) i) ∧
        h i (fun j => σ.rep (matrix_linear_exists_lem_20 D.F z j) i) ≤ h i (fun j => σ.rep (z j) i) := by
  obtain ⟨V, v0, a, b⟩ := artin_galois_iff_lem_312 D
  have k : ∀ᶠ i in σ.U, ∃ z, z ∈ V i ∧ h i (fun j => σ.rep (x j) i) ≤ h i z ∧ h i (matrix_linear_exists_lem_20 (D.f i) z) ≤ h i z := by
    filter_upwards [b, (a x).1 ⟨hx.1, hx.2.1⟩, hx.2.2.2] with i b v ⟨m, n, c, l, e⟩
    have o : ∀ k, (matrix_linear_exists_lem_20 (D.f i))^[k] (fun j => σ.rep (x j) i) ∈ V i := fun k => Set.MapsTo.iterate b k v
    obtain ⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := (Finset.range n).exists_max_image (fun k => h i ((matrix_linear_exists_lem_20 (D.f i))^[k] fun j => σ.rep (x j) i))
      ⟨m, Finset.mem_range.2 l⟩
    refine ⟨_, o k, linear_recurrence_eq_lem_500 0 (Finset.mem_range.2 (Nat.zero_lt_of_lt l)), ?_⟩
    rw [← Function.iterate_succ_apply' (matrix_linear_exists_lem_20 (D.f i))]
    rcases (Nat.succ_le_of_lt (Finset.mem_range.1 linear_recurrence_eq_lem_486)).eq_or_lt with r | r
    · rw [r, e, hs _ _ _ fun c0 => v0 i (by simpa only [e, c0, zero_smul] using o n)]
      exact linear_recurrence_eq_lem_500 m (Finset.mem_range.2 l)
    · exact linear_recurrence_eq_lem_500 _ (Finset.mem_range.2 r)
  obtain ⟨z, hz⟩ := k.choice
  obtain ⟨w, e⟩ := mvpoly_poly_ideal_iff_lem_34 z
  have v := (a w).2 ((hz.and e).mono fun i q => q.2 ▸ q.1.1)
  refine ⟨w, v.1, v.2, ?_⟩
  filter_upwards [hz, e, artin_galois_eventually_lem_136 D w] with i witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334
  rw [matrix_linear_ne_zero_lem_334, core_arithmetic_exists_lem_182]
  exact witt_subspace_eq_lem_336.2

end
end MatrixLinearNs2160.ArtinGaloisNs2846
