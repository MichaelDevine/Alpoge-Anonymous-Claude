import Proofs.ArtinGalois.WMono
import Proofs.MatrixLinear.ArtinGaloisNs1562MatrixLinearMvpoly
import Proofs.PolynomialRings.ArtinGaloisNs1976ProdEqZero
set_option autoImplicit false
noncomputable section
namespace UniformPoints2.ArtinGaloisNs1366.Y
open IntermediateField Set Module UniformPoints2.ArtinGaloisNs2980.W UniformBounds.ArtinGaloisNs1562
open UniformBounds (ht artin_galois_le_lem_100 val_le_lem_190 val_iff_lem_104 val_exists_lem_122)
open ArtinGaloisNs3042 (Over)
open Fintype (card)

theorem mvpoly_poly_coeff_eq_lem_106 {k K L ι : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L] [Fintype ι] (f : K →ₐ[k] L) {z : ι → K} {c : ℕ} {a : K} :
    H k (f ∘ z) c (f a) ↔ H k z c a := by
  have key : ∀ O : ValuationSubring L, (Over k (O.comap f.toRingHom) ↔ Over k O) ∧
      ((O.comap f.toRingHom).valuation a ≤ ht z (O.comap f.toRingHom) ^ c ↔ O.valuation (f a) ≤ ht (f ∘ z) O ^ c) := fun O => by
    have polynomialRingsDef_562 : ∀ x b, b ≠ 0 → ((O.comap f.toRingHom).valuation x ≤ (O.comap f.toRingHom).valuation b ↔ O.valuation (f x) ≤ O.valuation (f b)) := fun x b n => by
      rw [← val_iff_lem_160 _ n, ← val_iff_lem_160 _ ((map_ne_zero f).2 n), ← map_div₀]; rfl
    obtain ⟨β, m, n, e⟩ := val_exists_lem_122 z (O.comap f.toRingHom)
    have : O.valuation (f β) = ht (f ∘ z) O := le_antisymm (by
      rcases m with rfl | ⟨i, rfl⟩
      · rw [map_one, map_one]; exact artin_galois_le_lem_100 _ _
      · exact val_le_lem_190 (f ∘ z) O i) (val_iff_lem_104 (by simpa using (polynomialRingsDef_562 1 β n).1 ((map_one _).trans_le ((artin_galois_le_lem_100 _ _).trans e.ge)))
        fun i => (polynomialRingsDef_562 _ β n).1 ((val_le_lem_190 z _ i).trans e.ge))
    refine ⟨forall_congr' fun r => ?_, by rw [← e, ← this, ← map_pow, ← map_pow, ← map_pow, polynomialRingsDef_562 _ _ (pow_ne_zero _ n)]⟩
    rw [← f.commutes r]; rfl
  refine ⟨fun h O o => ?_, fun h O o => (key O).2.1 (h _ ((key O).1.2 o))⟩
  obtain ⟨V, rfl⟩ := ArtinGaloisNs3042.ArtinGaloisNs1976.polynomial_rings_eq_lem_1830 f.toRingHom O
  exact (key V).2.2 (h V ((key V).1.1 o))

theorem artin_galois_prop_of_poly_nat_deg_lem {Ω F L R μ : Type} [Field Ω] [CharZero Ω] [Field F] [Field L] [Field R] [Algebra Ω F] [Algebra F L]
    [Algebra Ω L] [IsScalarTower Ω F L] [Algebra Ω R] [IsAlgClosed F] [Algebra.IsAlgebraic Ω F] (j : R →ₐ[Ω] L) 
    (he : ∀ s : F →ₐ[Ω] F, ∃ α : L →ₐ[Ω] L, (∀ a, α (j a) = j a) ∧ ∀ c, α (algebraMap F L c) = algebraMap F L (s c))
    (ω : F) (w : μ → L) (hw : ∀ i, w i ∈ adjoin Ω (insert (algebraMap F L ω) (range j))) {s : ℕ} {p : Polynomial L} (p0 : p ≠ 0) (pd : p.natDegree ≤ s)
    (pr : ∀ α : L →ₐ[Ω] L, (∀ a, α (j a) = j a) → p.eval (α (algebraMap F L ω)) = 0) (nb : adjoin F (range w) ≠ ⊥) :
    ∃ (c : μ × Fin s → R) (A : Type) (_ : Fintype A) (α : A → L →ₐ[Ω] L), (∀ a x, α a (j x) = j x) ∧ (∀ q, j (c q) = ∑ a, α a (algebraMap F L ω ^ (q.2 : ℕ) * w q.1)) ∧
      (∀ a, ∃ σ : F →+* F, ∀ c, α a (algebraMap F L c) = algebraMap F L (σ c)) ∧
        ⨆ a, adjoin F ((α a).toRingHom '' adjoin F (range w)) = adjoin F (j '' adjoin Ω (range c)) ∧ ¬ ∀ q, IsAlgebraic Ω (c q) := by
  classical
  have := UniformBounds.submoduleDef_248 Ω F
  have i : IsIntegral Ω ω := (Algebra.IsAlgebraic.isAlgebraic ω).isIntegral
  have := adjoin.finiteDimensional i
  choose σ hσ using fun a : Ω⟮ω⟯ →ₐ[Ω] F => ext1 (F := F) a.toRingHom a.injective
  choose α derivMvpolyPolyDef_2 polynomial_rings_le_lem_80 using fun a : Ω⟮ω⟯ →ₐ[Ω] F => he ⟨σ a, fun c => (hσ a (algebraMap Ω _ c)).trans (a.commutes c)⟩
  let ρ := fun a : Ω⟮ω⟯ →ₐ[Ω] F => a (AdjoinSimple.gen Ω ω)
  have h_step_hyp_4392 : ∀ a, α a (algebraMap F L ω) = algebraMap F L (ρ a) := fun a => (polynomial_rings_le_lem_80 a ω).trans (congrArg _ (hσ a (AdjoinSimple.gen Ω ω)))
  have inj : ρ.Injective := fun a b e => (adjoin.powerBasis i).algHom_ext e
  have cd : card (Ω⟮ω⟯ →ₐ[Ω] F) ≤ s := by
    rw [← Finset.card_univ, ← Finset.card_image_of_injective _ ((algebraMap F L).injective.comp inj)]
    refine (Polynomial.card_le_degree_of_subset_roots fun x m => ?_).trans pd
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 m
    exact (Polynomial.mem_roots p0).2 ((congrArg (p.eval ·) (h_step_hyp_4392 a)).symm.trans (pr _ (derivMvpolyPolyDef_2 a)))
  have tr : ∀ x ∈ adjoin Ω (insert (algebraMap F L ω) (range j)), ∑ a, α a x ∈ j.fieldRange := fun x m => by
    have m : x ∈ (adjoin j.fieldRange {algebraMap F L ω}).toSubalgebra := (adjoin_le_iff (T := (adjoin j.fieldRange {algebraMap F L ω}).restrictScalars Ω)).2 (by
      rintro _ (rfl | ⟨y, rfl⟩)
      exacts [mem_adjoin_simple_self j.fieldRange _, IntermediateField.algebraMap_mem (adjoin j.fieldRange {algebraMap F L ω}) ⟨j y, y, rfl⟩]) m
    rw [adjoin_simple_toSubalgebra_of_isAlgebraic (i.algebraMap.tower_top).isAlgebraic, Algebra.adjoin_singleton_eq_range_aeval] at m
    obtain ⟨g, rfl⟩ := m
    change ∑ a, α a (Polynomial.aeval _ g) ∈ _
    simp only [Polynomial.aeval_eq_sum_range, map_sum]
    rw [Finset.sum_comm]
    refine sum_mem fun l _ => ?_
    obtain ⟨y, e⟩ := (g.coeff l).2
    have e : algebraMap j.fieldRange L (g.coeff l) = j y := e.symm
    have t := congrArg (algebraMap F L) (trace_eq_sum_embeddings F (K := Ω) (x := AdjoinSimple.gen Ω ω ^ l))
    simp only [map_sum, map_pow, ← IsScalarTower.algebraMap_apply] at t
    simp only [Algebra.smul_def, e, map_mul, map_pow, derivMvpolyPolyDef_2, h_step_hyp_4392, ← Finset.mul_sum]
    exact mul_mem ⟨y, rfl⟩ (t ▸ IntermediateField.algebraMap_mem _ _)
  choose c hc using fun q : μ × Fin s => tr _ (mul_mem (pow_mem (subset_adjoin _ _ (mem_insert _ _)) (q.2 : ℕ)) (hw q.1))
  have hc : ∀ q, j (c q) = ∑ a, α a (algebraMap F L ω ^ (q.2 : ℕ) * w q.1) := hc
  have matrixLinearDef_900 : ∀ b l, α b (w l) ∈ Submodule.span F (j '' range c) := fun b l => by
    have d : (Lagrange.basis Finset.univ ρ b).natDegree < s := by
      have := Fintype.card_pos_iff.2 ⟨b⟩
      rw [Lagrange.natDegree_basis inj.injOn (Finset.mem_univ b), Finset.card_univ]; omega
    have : α b (w l) = ∑ m : Fin s, (Lagrange.basis Finset.univ ρ b).coeff m • j (c (l, m)) := by
      simp only [hc, map_mul, map_pow, h_step_hyp_4392, Finset.smul_sum]
      simp only [← map_pow, ← Algebra.smul_def, smul_smul]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_smul, fun x => (Fin.sum_univ_eq_sum_range (fun m => (Lagrange.basis Finset.univ ρ b).coeff m * x ^ m) s).trans (Polynomial.eval_eq_sum_range' d x).symm]
      rw [Finset.sum_eq_single b (fun a _ n => by rw [Lagrange.eval_basis_of_ne n.symm (Finset.mem_univ a), zero_smul]) (by simp),
        Lagrange.eval_basis_self inj.injOn (Finset.mem_univ b), one_smul]
    exact this ▸ sum_mem fun m _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨_, rfl⟩, rfl⟩)
  refine ⟨c, _, inferInstance, α, derivMvpolyPolyDef_2, hc, fun a => ⟨σ a, polynomial_rings_le_lem_80 a⟩, ?_, fun h => nb (bot_unique (adjoin_le_iff.2 ?_))⟩
  · have : ⨆ a, adjoin F ((α a).toRingHom '' adjoin F (range w)) = adjoin F (j '' adjoin Ω (range c)) := by
      refine le_antisymm (iSup_le fun a => adjoin_le_iff.2 ?_) (adjoin_le_iff.2 ?_)
      · rintro _ ⟨x, m, rfl⟩
        induction m using adjoin_induction with
        | mem x m =>
          obtain ⟨l, rfl⟩ := m
          exact (Submodule.span_le (p := Subalgebra.toSubmodule (adjoin F (j '' adjoin Ω (range c))).toSubalgebra)).2
            ((image_mono (subset_adjoin _ _)).trans (subset_adjoin _ _)) (matrixLinearDef_900 a l)
        | algebraMap r => exact (polynomial_rings_le_lem_80 a r).symm ▸ IntermediateField.algebraMap_mem (adjoin F (j '' adjoin Ω (range c))) _
        | add x y _ _ p q => rw [map_add]; exact add_mem p q
        | inv x _ p => rw [map_inv₀]; exact inv_mem p
        | mul x y _ _ p q => rw [map_mul]; exact mul_mem p q
      · rintro _ ⟨x, m, rfl⟩
        refine adjoin_le_iff.2 ?_ (matrix_linear_mem_of_mvpoly_poly_lem (F := F) j _ x m)
        rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
        rw [hc]
        exact sum_mem fun a _ => le_iSup (fun a => adjoin F ((α a).toRingHom '' adjoin F (range w))) a (subset_adjoin _ _
          ⟨_, mul_mem (pow_mem (IntermediateField.algebraMap_mem (adjoin F (range w)) ω) _) (subset_adjoin _ _ ⟨_, rfl⟩), rfl⟩)
    exact this
  · rintro _ ⟨l, rfl⟩
    have : IsIntegral F (α (val _) (w l)) := (Submodule.span_le (p := Subalgebra.toSubmodule (integralClosure F L))).2 (by
      rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
      exact ((h q).isIntegral.map j).tower_top) (matrixLinearDef_900 (val _) l)
    have := (isIntegral_algHom_iff _ (α (val _)).injective).1 (isIntegral_trans (R := Ω) _ this)
    exact mem_bot.2 (minpoly.mem_range_of_degree_eq_one F _ (IsAlgClosed.degree_eq_one_of_irreducible F (minpoly.irreducible this.tower_top)))
end UniformPoints2.ArtinGaloisNs1366.Y
