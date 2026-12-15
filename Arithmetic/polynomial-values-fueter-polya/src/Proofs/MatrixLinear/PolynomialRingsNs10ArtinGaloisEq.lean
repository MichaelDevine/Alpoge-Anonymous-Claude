module
public import Proofs.ArtinGalois.EffectiveFormArtinGaloisNs758

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.PolynomialRingsNs10
open MvPolynomial

private theorem artin_galois_eq_lem_8608 {A B τ : Type} [CommRing A] [CommRing B] (f : A →+* B) {g : ℕ} {y : τ → A} {x : A}
    (h : AlgOfSize g y x) : AlgOfSize g (f ∘ y) (f x) := by
  obtain ⟨H, hH, hb, he⟩ := h
  refine ⟨H, hH, hb, ?_⟩
  have h_eq_hyp_9734 : (fun o : Option τ => o.elim (f x) (f ∘ y)) = fun o => f.toIntAlgHom (o.elim x y) := by
    funext o; cases o <;> rfl
  rw [h_eq_hyp_9734, ← comp_aeval_apply, he, map_zero]

private theorem combinatorics_graph_prop_of_inj_lem_4 {A B τ : Type} [CommRing A] [CommRing B] (f : A →+* B)
    (hf : Function.Injective f) {g : ℕ} {y : τ → A} {x : A} (h : AlgOfSize g (f ∘ y) (f x)) : AlgOfSize g y x := by
  obtain ⟨H, hH, hb, he⟩ := h
  refine ⟨H, hH, hb, hf ?_⟩
  have h_eq_hyp_9734 : (fun o : Option τ => o.elim (f x) (f ∘ y)) = fun o => f.toIntAlgHom (o.elim x y) := by
    funext o; cases o <;> rfl
  rw [h_eq_hyp_9734, ← comp_aeval_apply] at he
  rw [map_zero]
  exact he

private theorem artin_galois_prop_lem_3028 {A τ : Type} [CommRing A] {g g' : ℕ} (hg : g ≤ g') {y : τ → A} {x : A}
    (h : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, he⟩ := h
  exact ⟨H, hH, ⟨hb.1.trans hg, hb.2.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, he⟩

private theorem polynomial_rings_le_lem_1000 {G G' : ℕ → ℕ} (h : Lift G G') (b : ℕ) : G b ≤ G' b := by
  have hinf : ∀ c, c ≤ G c := fun c =>
    (Nat.lt_pow_self (by omega : 1 < c + 2) |>.le.trans' (by omega)).trans
      ((Nat.pow_le_pow_right (by omega) (by omega : c + 2 ≤ c + 2)).trans (h.1.2 c))
  have core_arithmetic_le_of_exp_norm_lem : ∀ n c, c ≤ G^[n] c := by
    intro n
    induction n with
    | zero => intro c; rfl
    | succ n ih => intro c; rw [Function.iterate_succ_apply']; exact (ih c).trans (hinf _)
  calc G b ≤ G^[98] (G b) := core_arithmetic_le_of_exp_norm_lem 98 (G b)
    _ = G^[99] b := (Function.iterate_succ_apply G 98 b).symm
    _ ≤ G' b := h.2 b

private theorem matrix_linear_prop_lem_2244 (E : ArtinGaloisNs758) (L : IntermediateField ℚ E.K) (hyL : ∀ i, E.y i ∈ L) {g : ℕ}
    {x : E.K} (h : AlgOfSize g E.y x) : IsIntegral L x := by
  obtain ⟨H, hH, -, he⟩ := h
  have h_lin_indep_not_hyp : ¬ AlgebraicIndependent ℚ (fun o : Option E.τ => o.elim x E.y) := by
    intro hind
    have mvpoly_poly_coeff_eq_lem_106 : MvPolynomial.map (Int.castRingHom ℚ) H ≠ 0 := by
      intro h0
      apply hH
      exact MvPolynomial.map_injective _ (RingHom.injective_int (Int.castRingHom ℚ)) (by rw [h0, map_zero])
    apply mvpoly_poly_coeff_eq_lem_106
    apply hind.eq_zero_of_aeval_eq_zero
    rw [show Int.castRingHom ℚ = algebraMap ℤ ℚ from rfl, MvPolynomial.aeval_map_algebraMap]
    exact he
  have halg : IsAlgebraic (Algebra.adjoin ℚ (Set.range E.y)) x := by
    by_contra hx
    exact h_lin_indep_not_hyp (AlgebraicIndependent.option_iff.2 ⟨E.indep, hx⟩)
  have hle : Algebra.adjoin ℚ (Set.range E.y) ≤ L.toSubalgebra :=
    Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact hyL i)
  exact (IsAlgebraic.tower_top_of_subalgebra_le hle halg).isIntegral

private theorem matrix_linear_eq_zero_of_lin_indep_separable_lem_2 {F K Ω κ : Type} [Field F] [Field K] [Field Ω] [Algebra F K] [Algebra F Ω]
    [IsAlgClosed Ω] [FiniteDimensional F K] [Algebra.IsSeparable F K] [Fintype κ] (w : κ → K)
    (hw : LinearIndependent F w) (u : κ → Ω) (h : ∀ σ : K →ₐ[F] Ω, ∑ k, σ (w k) * u k = 0) : u = 0 := by
  classical
  let B := Module.Basis.sumExtend hw
  have : Finite (κ ⊕ Module.Basis.sumExtendIndex hw) := Module.Finite.finite_basis B
  have : Finite (Module.Basis.sumExtendIndex hw) := Finite.of_injective (Sum.inr : _ → κ ⊕ _) Sum.inr_injective
  have : Fintype (Module.Basis.sumExtendIndex hw) := Fintype.ofFinite _
  have hB : ∀ k, B (Sum.inl k) = w k := by
    intro k
    simp only [B, Module.Basis.sumExtend, Module.Basis.reindex_apply, Module.Basis.coe_extend]
    rfl
  have hcard : Fintype.card (κ ⊕ Module.Basis.sumExtendIndex hw) = Fintype.card (K →ₐ[F] Ω) := by
    rw [AlgHom.card, Module.finrank_eq_card_basis B]
  let e := Fintype.equivOfCardEq hcard
  have diff_det_eq_of_matrix_lem_6 : (Algebra.embeddingsMatrixReindex F Ω B e).det ≠ 0 := by
    intro h0
    apply Algebra.discr_not_zero_of_basis F B
    apply (algebraMap F Ω).injective
    rw [Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two F Ω (b := B) e, h0]
    simp
  let U : κ ⊕ Module.Basis.sumExtendIndex hw → Ω := Sum.elim u 0
  have hU : Matrix.vecMul U (Algebra.embeddingsMatrixReindex F Ω B e) = 0 := by
    funext j
    simp only [Matrix.vecMul, dotProduct, Algebra.embeddingsMatrixReindex, Algebra.embeddingsMatrix,
      Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply, Equiv.refl_symm, Equiv.refl_apply,
      Equiv.symm_symm, Fintype.sum_sum_type, U, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, hB]
    simpa [mul_comm] using h (e j)
  have h_le_hyp_6554 : U = 0 := by
    by_contra coeff_ne_zero_of_val_lem
    exact diff_det_eq_of_matrix_lem_6 (Matrix.exists_vecMul_eq_zero_iff.1 ⟨U, coeff_ne_zero_of_val_lem, hU⟩)
  funext k
  exact congrFun h_le_hyp_6554 (Sum.inl k)

theorem matrix_linear_le_lem_1722 : IsArtinGaloisEqPred1190 := by
  intro G G' hGG' h_mem_hyp_2498 h_mem_hyp_258 E g L ι _ z x hyL hz hx hxs
  classical
  obtain ⟨b, hbz, h_mem_hyp_2074, hli⟩ := exists_linearIndependent L (Set.range z)
  let index : b → ι := fun v => (hbz v.2).choose
  have h_inj_hyp_66 : ∀ v, z (index v) = v := fun v => (hbz v.2).choose_spec
  have h_inj_hyp_102 : Function.Injective index := fun v v' h => Subtype.ext (by rw [← h_inj_hyp_66 v, ← h_inj_hyp_66 v', h])
  have : Finite b := Finite.of_injective index h_inj_hyp_102
  have : Fintype b := Fintype.ofFinite _
  have hcard : Fintype.card b ≤ g := (Fintype.card_le_of_injective index h_inj_hyp_102).trans hz.2.1
  have hxb : x ∈ Submodule.span L (Set.range (Subtype.val : b → E.K)) := by
    rw [Subtype.range_coe, h_mem_hyp_2074]
    exact hxs
  obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun L).1 hxb
  let K1 : IntermediateField L E.K := IntermediateField.adjoin L (b : Set E.K)
  have hint : ∀ v ∈ (b : Set E.K), IsIntegral L v := by
    intro v core_arithmetic_eq_lem_15176
    have := hz.2.2 (index ⟨v, core_arithmetic_eq_lem_15176⟩)
    rw [h_inj_hyp_66] at this
    exact matrix_linear_prop_lem_2244 E L hyL this
  have : FiniteDimensional L K1 := IntermediateField.finiteDimensional_adjoin hint
  let w : b → K1 := fun v => ⟨v, IntermediateField.subset_adjoin L _ v.2⟩
  have hw : LinearIndependent L w := LinearIndependent.of_comp K1.val.toLinearMap hli
  have hxK : x ∈ K1 := by
    rw [← hd]
    exact K1.sum_mem fun v _ => K1.smul_mem (IntermediateField.subset_adjoin L _ v.2)
  let x1 : K1 := ⟨x, hxK⟩
  have hx1 : x1 = ∑ v, d v • w v := Subtype.ext (by simp [x1, w, hd])
  let Ω := AlgebraicClosure E.K
  let E' : ArtinGaloisNs758 :=
    { K := Ω, τ := E.τ, y := algebraMap E.K Ω ∘ E.y,
      indep := E.indep.map' (f := (algebraMap E.K Ω).toRatAlgHom) (algebraMap E.K Ω).injective }
  have matrix_linear_mem_lem_1702 : ∀ a : K1, AlgOfSize g E.y (a : E.K) → ∀ σ : K1 →ₐ[L] Ω, AlgOfSize g E'.y (σ a) := by
    intro a ha σ
    let core_arithmetic_le_lem_1694 : E.τ → K1 := fun i => algebraMap L K1 ⟨E.y i, hyL i⟩
    have h1 : AlgOfSize g core_arithmetic_le_lem_1694 a := combinatorics_graph_prop_of_inj_lem_4 (K1.val : K1 →+* E.K) Subtype.val_injective ha
    have h2 := artin_galois_eq_lem_8608 (σ : K1 →+* Ω) h1
    have hy : (σ : K1 →+* Ω) ∘ core_arithmetic_le_lem_1694 = E'.y := by
      funext i
      simp only [Function.comp_apply, RingHom.coe_coe, core_arithmetic_le_lem_1694, AlgHom.commutes, E']
      exact IsScalarTower.algebraMap_apply L E.K Ω _
    rw [hy] at h2
    exact h2
  have h_step_hyp_45446 : ∀ v, AlgOfSize g E.y ((w v : K1) : E.K) := fun v => by
    show AlgOfSize g E.y (v : E.K)
    rw [← h_inj_hyp_66 v]
    exact hz.2.2 _
  have h_step_hyp_32424 : ∀ σ : K1 →ₐ[L] Ω, σ x1 = ∑ v, σ (w v) * algebraMap L Ω (d v) := by
    intro σ
    rw [hx1, map_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Algebra.smul_def, map_mul, AlgHom.commutes, mul_comm]
  obtain ⟨c, hc, hcs⟩ := h_mem_hyp_258 E' g ⊤ (K1 →ₐ[L] Ω) b (fun σ v => σ (w v)) (fun σ => σ x1) hcard
    (fun σ => ⟨⟨IntermediateField.mem_top, matrix_linear_mem_lem_1702 x1 hx σ⟩,
      fun v => ⟨IntermediateField.mem_top, matrix_linear_mem_lem_1702 (w v) (h_step_hyp_45446 v) σ⟩⟩)
    ⟨fun v => algebraMap L Ω (d v), fun σ => (h_step_hyp_32424 σ).symm⟩
  have h_step_hyp_13646 : ∀ v, c v = algebraMap L Ω (d v) := by
    have h0 := matrix_linear_eq_zero_of_lin_indep_separable_lem_2 w hw (fun v => c v - algebraMap L Ω (d v)) (fun σ => by
      simp only [mul_sub, Finset.sum_sub_distrib, hcs σ, h_step_hyp_32424 σ, sub_self])
    intro v
    exact sub_eq_zero.1 (congrFun h0 v)
  have h_step_hyp_43542 : ∀ v, AlgOfSize (G g) E.y (d v : E.K) := by
    intro v
    apply combinatorics_graph_prop_of_inj_lem_4 (algebraMap E.K Ω) (algebraMap E.K Ω).injective
    have := (hc v).2
    rw [h_step_hyp_13646 v, IsScalarTower.algebraMap_apply L E.K Ω] at this
    exact this
  have h_step_hyp_38502 : AlgOfSize (G g) E.y (0 : E.K) := by
    have := (h_mem_hyp_2498 E g x x hx hx).2.2.2.2.2 0 (by simp)
    simpa using this
  refine ⟨Function.extend index (fun v => (d v : E.K)) 0, fun j => ?_, ?_⟩
  · by_cases hj : ∃ v, index v = j
    · obtain ⟨v, rfl⟩ := hj
      rw [h_inj_hyp_102.extend_apply]
      exact ⟨(d v).2, artin_galois_prop_lem_3028 (polynomial_rings_le_lem_1000 hGG' g) (h_step_hyp_43542 v)⟩
    · rw [Function.extend_apply' _ _ _ hj]
      exact ⟨L.zero_mem, artin_galois_prop_lem_3028 (polynomial_rings_le_lem_1000 hGG' g) h_step_hyp_38502⟩
  · rw [← hd]
    refine Fintype.sum_of_injective index h_inj_hyp_102 _ _ (fun j hj => ?_) (fun v => ?_)
    · rw [Function.extend_apply' _ _ _ (by simpa using hj)]
      simp
    · rw [h_inj_hyp_102.extend_apply, h_inj_hyp_66 v]
      rfl

end Arithmetic2.V.EffectiveForm.PolynomialRingsNs10
