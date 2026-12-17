import Proofs.Polynomial.PolyMatrixDet94
import Proofs.Galois.GaloisPolyMatrixEq2
import Proofs.Padic.PadicPolySubmoduleMem
import Proofs.NumberField.NumberFieldPadicSubmoduleEq
import Proofs.IntermediateField.IntermediateFieldPolyMatrix37
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixEq7
import Proofs.MvPolynomial.MvpolyRingHomAlgHomEq16
import Proofs.IntermediateField.IntermediateFieldMvpolyFinrank9

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4354
open Matrix Polynomial aux_sym_6671.L aux_sym_6671.LT.A IntermediateField

theorem aux_decl_759 (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] {c : ℂ} (h : ∀ σ : aux_sym_5908, (∀ y ∈ K, σ y = y) → σ c = c) : c ∈ K :=
  aux_sym_9078.aux_sym_10572.aux_decl_66 (aux_sym_9078.F.aux_lem_26161 aux_sym_9078.F.aux_lem_3728) (K := K.toSubfield) (Module.finBasis ℚ K).equivFun.injective.countable h
theorem aux_mem_lem_754 {n : ℕ} {U : aux_sym_5898 n} {x} (σ : aux_sym_5908) (h : x ∈ aux_sym_13 U) : S σ x ∈ aux_sym_13 U :=
  aux_lem_3956.2 fun φ => aux_lem_3956.1 h (φ ∘ₗ σ.toRingHom.toRatAlgHom.toLinearMap)
theorem aux_sym_3928 {D : AuxStruct54} {E} (p : Top.AuxStruct28 D E) (q : aux_sym_7591 D.L.c) : ∃ θ : ℂ, IsIntegral ℚ θ ∧
    (∀ b ∈ E, star b = b → ∃ s : ℚ[X], aeval θ s = b) ∧ ∃ ω : aux_sym_5046 D.n ℚ, (∀ x, ω * ad D.L ℚ x = ad D.L ℚ x * ω) ∧
      aeval ω (minpoly ℚ θ) = 0 ∧ ∀ (μ : ℂ) v, v ≠ 0 → ω.map (algebraMap ℚ ℂ) *ᵥ v = μ • v → ∃ σ : aux_sym_5908, σ θ = μ := by
  obtain ⟨θ, t1, t2, aux_sym_9222, aux_sym_8421, -⟩ := aux_sym_734 p.cm
  have it : IsIntegral ℚ θ := t2.tower_top
  refine ⟨θ, it, fun b aux_sym_8407 aux_sym_6691 => ?_, ?_⟩
  · have := adjoin.finiteDimensional it
    exact (Algebra.adjoin_singleton_eq_range_aeval ℚ θ).le ((adjoin_simple_toSubalgebra_of_isAlgebraic it.isAlgebraic).le
      (aux_decl_759 ℚ⟮θ⟯ fun σ a => aux_sym_8421 σ (.refl ℂ) (a θ (mem_adjoin_simple_self ℚ θ)) b aux_sym_8407 aux_sym_6691))
  let T : ℂ → Set (aux_sym_3583 D.n ℂ) := fun μ => {v | ∃ j σ, ∃ x ∈ aux_sym_5737 D.L (p.P j).e (p.P j).f, σ θ = μ ∧ v = S σ x}
  have z : ∀ i j, i ≠ j → ∀ x ∈ aux_sym_13 (p.U i), ∀ y ∈ aux_sym_13 (p.U j), aux_sym_2498 D.L.c ℂ x *ᵥ y = 0 := fun i j n x a y b =>
    eq_zero_of_matrix_alg_hom_lem (fun y r => q.aux_sym_2220 (eq_zero_of_matrix_alg_hom_lem (fun x s => by rw [← aux_eq_lem_10227, aux_sym_9054]; exact aux_iff_lem_1823.1 (p.sum.2 i j n s) y r)
      (linear_map_iff_lem_8.2 (aux_lem_3956.1 a)))) (linear_map_iff_lem_8.2 (aux_lem_3956.1 b))
  have m : ∀ j σ, ∀ x ∈ aux_sym_5737 D.L (p.P j).e (p.P j).f, S σ x ∈ Submodule.span ℂ (⋃ μ, T μ) := fun j σ x a =>
    Submodule.subset_span (Set.mem_iUnion.2 ⟨_, j, σ, x, a, rfl, rfl⟩)
  have sub : Lie.Sub D.L (Submodule.span ℂ (⋃ μ, T μ)) := fun x a y b =>
    (Submodule.span_le (p := (Submodule.span ℂ (⋃ μ, T μ)).comap ((B D.L).flip y))).2 (fun x a' =>
      (Submodule.span_le (p := (Submodule.span ℂ (⋃ μ, T μ)).comap (B D.L x))).2 (fun y b' => by
        obtain ⟨_, i, σ, x, a, -, rfl⟩ := Set.mem_iUnion.1 a'
        obtain ⟨_, j, ρ, y, b, -, rfl⟩ := Set.mem_iUnion.1 b'
        change B D.L (S σ x) (S ρ y) ∈ Submodule.span ℂ (⋃ μ, T μ)
        rcases eq_or_ne i j with rfl | n
        · rw [← aux_eq_lem_4214 ρ (S σ x), ← aux_eq_lem_8101]
          exact m i ρ _ (aux_sym_407 _ (aux_mem_lem_754 _ (aux_mem_lem_754 _ (aux_le_lem_3582 _ a))) b)
        · exact (congrArg (· ∈ _) (z i j n _ (aux_mem_lem_754 _ (aux_le_lem_3582 _ a)) _ (aux_mem_lem_754 _ (aux_le_lem_3582 _ b)))).mpr (zero_mem _)) b) a
  obtain ⟨ω, P, P', d, e, f, g, c⟩ := q.aux_sym_5619 T (top_unique fun v _ => aux_lem_7908 (K := ℚ) (U := ⊤) (W := .span ℂ (⋃ μ, T μ)) (fun x _ =>
    (iSup_le fun j x a => gen (p.P j) sub (fun σ i => m j σ _ (aux_mem_lem_1976 i)) (aux_lem_3956.2 (linear_map_iff_lem_8.1 (aux_mem_lem_1857 a))) : ⨆ j, p.U j ≤
      ((Submodule.span ℂ (⋃ μ, T μ)).restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℂ).compLeft _)) (p.sum.1.ge trivial))
      (linear_map_iff_lem_8.2 fun _ => trivial)) (by
    rintro _ _ n _ ⟨i, σ, x, a, rfl, rfl⟩ _ ⟨j, ρ, y, b, rfl, rfl⟩
    rcases eq_or_ne i j with rfl | n'
    · exact (aux_sym_9805 (p.P i)).aux_sym_1126 (p.aux_sym_7902 i).1 (fun r => n (r θ t1 aux_sym_9222)) a b
    · exact z i j n' _ (aux_mem_lem_754 _ (aux_le_lem_3582 _ a)) _ (aux_mem_lem_754 _ (aux_le_lem_3582 _ b)))
  have r : ∀ τ : aux_sym_5908, ω.map τ = ω := fun τ => aux_eq_lem_14903 (P := P.map τ) (P' := P'.map τ) (by rw [← Matrix.map_mul, e]; simp) fun i => by
    obtain ⟨j, σ, x, a, b, s⟩ := f i
    exact (eq_of_matrix_complex_lem_243 τ _ ω).symm.trans ((congrArg _ (g _ _ (f i))).trans ((eq_of_complex_lem_864 τ _ _).trans
      (g _ _ ⟨j, σ.trans τ, x, a, congrArg τ b, congrArg (S τ) s⟩).symm))
  choose w hw using fun i j => mem_bot.1 (aux_decl_759 ⊥ fun τ _ => congrFun₂ (r τ) i j)
  obtain rfl : (of w).map (algebraMap ℚ ℂ) = ω := Matrix.ext hw
  have h := (aux_lem_28346 _ _ _).2 fun i => g _ _ (f i)
  have u := @Matrix.map_injective (Fin D.n) (Fin D.n) _ _ _ (algebraMap ℚ ℂ).injective
  refine ⟨of w, fun x => u (Matrix.map_mul.trans (Eq.trans ?_ Matrix.map_mul.symm)), u ((aeval_eq_of_poly_lem_10 _ _ _).trans
    (((aeval_eval_iff_of_poly_lem e h).2 fun i => ?_).trans (Matrix.map_zero _ (map_zero _)).symm)), fun μ v a b => ?_⟩
  · exact aux_eq_lem_10227 (c := D.L.c) (algebraMap ℚ ℂ) x ▸ c _
  · obtain ⟨j, σ, x, a, b, s⟩ := f i
    rw [eval_map_algebraMap, ← b]
    exact (aeval_algHom_apply σ.toRingHom.toRatAlgHom θ _).trans (by rw [minpoly.aeval, map_zero])
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 (show P' *ᵥ v ≠ 0 from fun s => a (by rw [← one_mulVec v, ← e, ← mulVec_mulVec, s, mulVec_zero]))
    obtain ⟨j, σ, x, -, s, -⟩ := f i
    exact ⟨σ, s.trans (co e h b hi)⟩
theorem aux_sym_7065 (r : ℕ) [Fact r.Prime] : ∃ j : PadicAlgCl r →+* ℂ, ∀ σ : aux_sym_5908, ∃ ν : AbsoluteValue ℂ ℝ, IsNonarchimedean ν ∧ ν r < 1 ∧
    ∀ a, ν (σ.symm.toRingHom.comp j a) = ‖a‖ := by
  obtain ⟨j⟩ := AuxNs2424.AuxNs4533.aux_sym_369 r
  refine ⟨j.symm.toRingHom.comp (AuxNs2424.AuxNs4533.co r), fun σ => ⟨(NormedField.toAbsoluteValue ℂ_[r]).comp (f := (σ.trans j).toRingHom)
    (σ.trans j).injective, fun a b => (congrArg norm (map_add (σ.trans j) a b)).trans_le (IsUltrametricDist.norm_add_le_max _ _),
    ((congrArg norm ((map_natCast (σ.trans j) r).trans (map_natCast (AuxNs2424.AuxNs4533.co r) r).symm)).trans (AuxNs2424.AuxNs4533.norm_eq_lem_118 r _)).trans_lt ?_,
    fun a => (congrArg norm ((σ.trans j).apply_symm_apply (AuxNs2424.AuxNs4533.co r a))).trans (AuxNs2424.AuxNs4533.norm_eq_lem_118 r a)⟩⟩
  rw [← map_natCast (algebraMap ℚ_[r] _), norm_algebraMap']
  exact Padic.norm_p_lt_one
theorem aux_sym_7269 {D : AuxStruct54} {U E} (q : aux_sym_7591 D.L.c) (f : Top.AuxNs781 D U) (p : Top.AuxStruct28 D E) (r : ℕ) [Fact r.Prime]
    (aux_sym_9828 : Top.AuxNs4126 r (Module.finrank ℚ U) E) : AuxNs2521.aux_sym_6058 D r U := by
  obtain ⟨θ, it, t1, ω, aux_sym_3055, aux_sym_2416, aux_sym_9490⟩ := aux_sym_3928 p q
  obtain ⟨j, hj⟩ := aux_sym_7065 r
  refine q.aux_sym_7269 (k := PadicAlgCl r) f.2 f.1 aux_sym_3055 (minpoly.irreducible it).separable aux_sym_2416 fun μ v v0 e g g1 g2 α z => ?_
  obtain ⟨σ, hσ⟩ := aux_sym_9490 (j μ) (j ∘ v) (fun t => v0 (funext fun i => (map_eq_zero j).1 (congrFun t i))) (by
    rw [show ω.map (algebraMap ℚ ℂ) = ((ω.map (algebraMap ℚ ℚ_[r])).map (algebraMap _ (PadicAlgCl r))).map j by ext; simp, ← aux_eq_lem_724, e]
    exact funext fun _ => map_mul j _ _)
  obtain ⟨ν, n1, aux_sym_6544, aux_sym_1186⟩ := hj σ
  refine aeval_eq_of_poly_ring_hom_lem_3 _ ν aux_sym_1186 μ (fun g g1 g2 x x0 ε ε0 => ?_) g1 g2 z
  obtain ⟨b, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := aux_sym_9828 ν n1 aux_sym_6544 g g1 g2 x x0 ε ε0
  obtain ⟨s, rfl⟩ := t1 b aux_sym_8407 aux_sym_6691
  exact ⟨s, by rwa [show σ.symm.toRingHom.comp j μ = θ from (congrArg σ.symm hσ.symm).trans (σ.symm_apply_apply θ)]⟩
theorem aux_lem_3335 : AuxNs2521.primeDef_121 := fun _ U ⟨f, _, p, _, r, hr, aux_sym_1252, aux_sym_9828⟩ =>
  have := Fact.mk hr
  ⟨r, this, by omega, fun _ hy m => ⟨U, ⟨hy, f.1, m⟩, aux_sym_7269 (aux_lem_7415 hy) f p r aux_sym_9828⟩⟩

end aux_sym_6671.aux_sym_4354
