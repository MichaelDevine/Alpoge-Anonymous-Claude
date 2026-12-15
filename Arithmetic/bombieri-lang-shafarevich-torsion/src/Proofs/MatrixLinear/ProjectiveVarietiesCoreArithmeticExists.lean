import Proofs.CoreArithmetic.ProjectiveVarietiesCoreArithmeticStruct194

set_option autoImplicit false
noncomputable section
open MvPolynomial Module
namespace ProjectiveVarieties
namespace CoreArithmeticNs3718
variable {N : ℕ} {K : Type} [Field K]
theorem IsCoreArithmeticExistsPred22 {M : Type} [AddCommGroup M] [Module K M] [Module.Finite K M] (S : Set M) {n : ℕ} (h : finrank K (Submodule.span K S) = n) :
    ∃ f : Fin n → M, (∀ i, f i ∈ S) ∧ LinearIndependent K f := by
  subst h
  exact (Submodule.exists_fun_fin_finrank_span_eq K S).imp fun f a => ⟨a.1, a.2.2⟩
theorem mvpolyPolyMvpolyDef {m : ℕ} {G : Fin m → CombinatoricsGraphNs8 N K} (li : LinearIndependent K G) :
    ∃ α : Fin m → Fin N →₀ ℕ, (Matrix.of fun j l => (G j).coeff (α l)).det ≠ 0 := by
  have top : Submodule.span K (Set.range fun (a : Fin N →₀ ℕ) j => (G j).coeff a) = ⊤ := by
    by_contra n
    obtain ⟨φ, schemesCurvesDef_408, h⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 n)
    have z := Fintype.linearIndependent_iff.1 li (fun i => φ fun j => if i = j then 1 else 0) (MvPolynomial.ext _ _ fun a => by
      have := LinearMap.mem_ker.1 (h (Submodule.subset_span ⟨a, rfl⟩))
      rw [LinearMap.pi_apply_eq_sum_univ] at this
      rw [coeff_sum]
      exact (Finset.sum_congr rfl fun i _ => by rw [coeff_smul, smul_eq_mul, smul_eq_mul, mul_comm]).trans this)
    refine schemesCurvesDef_408 (LinearMap.ext fun x => ?_)
    rw [LinearMap.pi_apply_eq_sum_univ]
    exact Finset.sum_eq_zero fun i _ => by rw [z i, smul_zero]
  obtain ⟨f, f1, f2⟩ := IsCoreArithmeticExistsPred22 (K := K) (n := m) _ (by rw [top, finrank_top, finrank_fin_fun])
  choose α hα using f1
  obtain rfl : (fun l j => (G j).coeff (α l)) = f := funext hα
  exact ⟨α, ((Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_cols_iff_isUnit.1 f2)).ne_zero⟩
theorem submodule_le_lem_270 (d : ℕ) : homogeneousSubmodule (Fin N) K d ≤
    Submodule.span K (Set.range fun α : SmoothHypersurfaces.mvpolyPolyMatrixDef_40 N d => (monomial α.1 1 : CombinatoricsGraphNs8 N K)) := fun f hf => by
  rw [f.as_sum]
  refine Submodule.sum_mem _ fun α ha => ?_
  have e : α.degree = d := by_contra fun n => mem_support_iff.1 ha (IsHomogeneous.coeff_eq_zero hf n)
  rw [← mul_one (f.coeff α), ← smul_eq_mul, ← smul_monomial]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨α, Finset.mem_finsuppAntidiag.2
    ⟨(Finsupp.degree_eq_sum α).symm.trans e, Finset.subset_univ _⟩⟩, rfl⟩)
end CoreArithmeticNs3718

theorem matrix_linear_eq_lem_8020 : CoreArithmeticStruct302 → Stab → IsIdealCardExistsPred := by
  intro B st N n d a b K _ _ I a0 h ln
  obtain ⟨P, polynomial_rings_eq_lem_3520, hP, -⟩ := h.integral K (RingHom.id K)
  obtain ⟨V, hV⟩ : ∃ V : Submodule K (CombinatoricsGraphNs8 N K), ∀ f, f ∈ V ↔ f ∈ I ∧ f.IsHomogeneous d :=
    ⟨I.restrictScalars K ⊓ homogeneousSubmodule (Fin N) K d, fun _ => Iff.rfl⟩
  have le : V ≤ _ := fun f m => CoreArithmeticNs3718.submodule_le_lem_270 d ((hV f).1 m).2
  have := FiniteDimensional.span_of_finite K (Set.finite_range fun α : SmoothHypersurfaces.mvpolyPolyMatrixDef_40 N d => (monomial α.1 1 : CombinatoricsGraphNs8 N K))
  have := Submodule.finiteDimensional_of_le le
  have rk := (Submodule.finrank_mono le).trans (finrank_range_le_card (R := K) _)
  rw [Fintype.card_coe] at rk
  rcases hs : finrank K V with _ | s
  · refine .inl (le_bot_iff.1 fun f hf => ?_)
    obtain ⟨l, -⟩ := not_forall.1 fun k => polynomial_rings_eq_lem_3520.ne_top ((Ideal.eq_top_iff_one P).2 ((hP 1).2 k))
    obtain ⟨e, he⟩ := (h.cut f).1 hf l
    have z : X l ^ e * f = 0 := (Ideal.span_le (s := {g : CombinatoricsGraphNs8 N K | g ∈ I ∧ g.IsHomogeneous d}) (I := ⊥)).2
      (fun g hg => (Submodule.finrank_eq_zero.1 hs).le ((hV g).2 hg)) he
    exact (mul_eq_zero.1 z).resolve_left (pow_ne_zero _ (X_ne_zero l))
  obtain ⟨G, mG, li⟩ : ∃ G : Fin (s + 1) → CombinatoricsGraphNs8 N K, (∀ j, G j ∈ V) ∧ LinearIndependent K G :=
    ⟨_, fun j => (finBasisOfFinrankEq K V hs j).2, (finBasisOfFinrankEq K V hs).linearIndependent.map' V.subtype V.ker_subtype⟩
  have q : Submodule.span K (Set.range G) = V := Submodule.eq_of_le_of_finrank_le (Submodule.span_le.2 (Set.range_subset_iff.2 mG))
    (by rw [finrank_span_eq_card li, Fintype.card_fin, hs])
  obtain ⟨p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512, core_arithmetic_iff_lem_736, -⟩ := B.idealMatrixDetDef s N d K G fun j => ((hV _).1 (mG j)).2
  obtain ⟨α, hα⟩ := CoreArithmeticNs3718.mvpolyPolyMvpolyDef li
  obtain ⟨γ, hγ⟩ := core_arithmetic_iff_lem_736 α
  rw [← hγ] at hα
  have e : Submodule.span K (Set.range (mvpoly_poly_log_height_le_lem_8 d (idealMatrixDetDef G))) = V := q ▸ le_antisymm (Submodule.span_le.2 (Set.range_subset_iff.2 core_arithmetic_ne_zero_lem_70))
    (Submodule.span_le.2 (Set.range_subset_iff.2 fun j => (Submodule.smul_mem_iff _ hα).1 (matrix_linear_le_lem_512 γ j)))
  obtain ⟨n1, polynomial_rings_not_lem_24⟩ := B.val_fld_18 N n d a b K _ I (mvpoly_poly_log_height_le_lem_8 d (idealMatrixDetDef G)) h ln (by rw [e]; exact hV)
  have d0 : 0 < d := Nat.pos_of_ne_zero fun z => by
    obtain ⟨x, y⟩ := (hV _).1 (mG 0)
    rw [z, ← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at y
    have m := Ideal.mem_map_of_mem (map (RingHom.id K)) x
    rw [MvPolynomial.map_id] at m
    refine polynomial_rings_eq_lem_3520.ne_top (P.eq_top_of_isUnit_mem ((hP _).2 fun l => ⟨0, Ideal.mul_mem_left _ _ m⟩) ?_)
    rw [y]
    exact (Ne.isUnit fun c => li.ne_zero 0 (by rw [y, c, C_0])).map C
  have ne : idealMatrixDetDef G ≠ 0 := ne_zero_iff.2 ⟨γ, hα⟩
  obtain ⟨r, abelianHeightsDef_526, hr⟩ := st s N d
  have convexMeasureDef_106 : polyIdealPrimeDef d (idealMatrixDetDef G) = I := polynomial_rings_not_lem_24
  exact .inr ⟨s, by omega, idealMatrixDetDef G, ⟨d0, ne, p1, p2, by rw [e, hs], n1,
    hr n a b K _ (Nat.cast_ne_zero.2 abelianHeightsDef_526.ne') a0 d0 p1 ne (by rw [convexMeasureDef_106]; exact h)⟩, convexMeasureDef_106⟩
end ProjectiveVarieties
