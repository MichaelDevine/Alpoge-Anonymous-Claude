import Proofs.Scheme.SchemeIntermediateFieldNumberFieldNeZero
import Proofs.Derivation.DerivationMvpolyMatrix43
import Proofs.Scheme.SchemeMvpolyIdealEq4
import Proofs.MvPolynomial.MvpolyRingHomComplex2
import Proofs.Matrix.MatrixRingHomComplexEq5

namespace AuxNs4304

open CategoryTheory AlgebraicGeometry AuxNs1944 AuxNs372 aux_sym_1701 aux_sym_1701.aux_sym_328 Filter Topology MvPolynomial

variable {K : AuxStruct297} {A : AuxNs4256 K} {σ : K →+* ℂ} {α : Type} {P : α → aux_sym_3628 A (RingHom.id K)}

theorem sum_eq_zero_of_complex_lem_4 (dense : ∀ O : A.X.left.Opens, (O : Set A.X.left).Nonempty → ∃ j, ⊤ ≤ (P j).aux_decl_92 ⁻¹ᵁ O)
    {O : A.X.left.Opens} {n : ℕ} {s : Fin n → Γ(A.X.left, O)} {c : Fin n → ℂ}
    (h : ∀ j, ⊤ ≤ (P j).aux_decl_92 ⁻¹ᵁ O → ∑ k, c k * σ (ev (P j).aux_decl_92 O (s k)) = 0) {Q : aux_sym_3628 A σ} (hQ : ⊤ ≤ Q.aux_decl_92 ⁻¹ᵁ O) :
    ∑ k, c k * ev Q.aux_decl_92 O (s k) = 0 := by
  refine (aux_sym_4240.K.aux_sym_7618.of_ring_hom_lem σ _ (fun k j => ev (P j).aux_decl_92 O (s k)) _).2 (fun x hx => by_contra fun ne => ?_) c h
  have value {R : Type} [Field R] {i : K →+* R} (Q : aux_sym_3628 A i) (hQ : ⊤ ≤ Q.aux_decl_92 ⁻¹ᵁ O) : ev Q.aux_decl_92 O
      (∑ k, A.X.hom.appLE ⊤ O le_top ((Scheme.ΓSpecIso (.of K)).inv (x k)) * s k) =
        ∑ k, i (x k) * ev Q.aux_decl_92 O (s k) := by
    rw [aux_sym_4299 hQ, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, ← aux_sym_4299 hQ, ← aux_sym_4299 hQ, ← SchemeMvpolyNs3.aux_sym_5272 i, ← show Q.aux_decl_92 ≫ A.X.hom = schemeRingHomDef_27 i from Over.w Q.hom]
    exact congrArg (· * _) (SchemeMvpolyNs3.aux_eq_lem_6503 hQ A.X.hom (U := ⊤) le_top _)
  obtain ⟨j, hj⟩ := dense (A.X.left.basicOpen _)
    ⟨Q.aux_decl_92 default, (aux_lem_19921 hQ _).2 ((value Q hQ).trans_ne ne) (Set.mem_univ default)⟩
  have hj' : ⊤ ≤ (P j).aux_decl_92 ⁻¹ᵁ O := fun y m => A.X.left.basicOpen_le _ (hj m)
  exact (aux_lem_19921 hj' _).1 hj ((value _ hj').trans (hx j hj'))

theorem eval_eq_zero_of_number_field_mvpoly_lem_2 [NumberField K] {g n : ℕ} {U : A.X.left.Opens} {t : Fin g → Γ(A.X.left, U)}
    {u : (Fin g → ℂ) →+ aux_sym_3628 A σ} (hu : RingHomComplexDerivStruct t u) {L ι : Type} [Field L] [NumberField L] [Fintype ι] (i : L →+* ℂ)
    {f : (Fin g → ℂ) → ι → ℂ} (hf : Differentiable ℂ f) (ne : ∀ z, f z ≠ 0)
    (fixed : ∀ (τ : RingAut ℂ) z, (∀ x, τ (i x) = i x) → schemeRingHomDef_27 (τ : ℂ →+* ℂ) ≫ (u z).aux_decl_92 = (u z).aux_decl_92 →
      ∀ b c, τ (f z c / f z b) = f z c / f z b)
    (dense : ∀ O : A.X.left.Opens, (O : Set A.X.left).Nonempty → ∃ j, ⊤ ≤ (P j).aux_decl_92 ⁻¹ᵁ O) {z : α → Fin g → ℂ}
    (hz : ∀ j, (u (z j)).aux_decl_92 = schemeRingHomDef_27 σ ≫ (P j).aux_decl_92) {Q : MvPolynomial ι ℂ} (hQ : Q.IsHomogeneous n)
    (zero : ∀ j, eval (f (z j)) Q = 0) (w : Fin g → ℂ) : eval (f w) Q = 0 := by
  have : IsIntegral A.X.left := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
  obtain ⟨b, hb⟩ := Function.ne_iff.1 (ne 0)
  choose m a W s W₀ hs using fun c => sum_le_of_number_field_ring_hom_lem hu i (differentiable_pi.1 hf c)
    (differentiable_pi.1 hf b) (Function.ne_iff.2 ⟨0, hb⟩) fun τ z p q => fixed τ z p q b c
  let O : A.X.left.Opens := ⟨⋂ c, W c, isOpen_iInter_of_finite fun c => (W c).isOpen⟩
  have le (c) : O ≤ W c := Set.iInter_subset (fun c => (W c : Set A.X.left)) c
  have h_step_47882 : (O : Set A.X.left).Nonempty := ⟨genericPoint _, Set.mem_iInter.2 fun c =>
    ((genericPoint_spec _).mem_open_set_iff (W c).isOpen).2 ((W₀ c).elim fun v => ⟨v.1, trivial, v.2⟩)⟩
  let E : Γ(A.X.left, O) →+* {z // ⊤ ≤ (u z).aux_decl_92 ⁻¹ᵁ O} → ℂ := RingHom.pi fun z => (schemeDef_287 _ z.2).hom
  let r (c) := ∑ k, i (a c k) • E (A.X.left.presheaf.map (homOfLE (le c)).op (s c k))
  have hr (z : {z // ⊤ ≤ (u z).aux_decl_92 ⁻¹ᵁ O}) : f z = f z b • fun c => r c z := _root_.funext fun c =>
    (hs c z fun y m => le c (z.2 m)).trans (congrArg _ (Eq.symm ((Finset.sum_apply ..).trans
      (Finset.sum_congr rfl fun k _ => congrArg (i (a c k) * ·) ((aux_sym_4299 z.2 _).symm.trans (aux_lem_14378 (le c) z.2 _))))))
  have mem : aeval r Q ∈ Algebra.adjoin ℂ (MonoidHom.mrange E : Set _) :=
    eval₂_mem (fun _ _ => algebraMap_mem _ _) fun c =>
      sum_mem fun k _ => Subalgebra.smul_mem _ (Algebra.subset_adjoin (by exact ⟨_, rfl⟩)) _
  rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, Submonoid.closure_eq] at mem
  obtain ⟨l, c, v, e⟩ := Submodule.mem_span_set'.1 mem
  choose s' hs' using fun k => (v k).2
  have value (z : {z // ⊤ ≤ (u z).aux_decl_92 ⁻¹ᵁ O}) : eval (f z) Q = f z b ^ n * ∑ k, c k * ev (u z).aux_decl_92 O (s' k) := by
    refine (congrArg (eval · Q) (hr z)).trans ((eval_eq_lem_43 hQ _ _).trans (congrArg _ ?_))
    refine (comp_aeval_apply r (Pi.evalAlgHom ℂ _ z) Q).symm.trans ?_
    rw [← e, map_sum]
    exact Finset.sum_congr rfl fun k _ => congrArg (c k * ·) ((congrFun (hs' k) z).symm.trans (aux_sym_4299 z.2 _).symm)
  refine (isClosed_eq ((continuous_eval Q).comp hf.continuous) continuous_const).closure_subset
    (mem_closure_iff_frequently.2 ((aux_sym_2950.T.frequently_nhds_le_of_complex_lem_3 hu h_step_47882 w).mono fun y hy => (value ⟨y, hy⟩).trans ?_))
  rw [sum_eq_zero_of_complex_lem_4 dense (fun j hj => ?_) hy, mul_zero]
  obtain ⟨p, q⟩ := SchemeMvpolyNs6.aux_lem_29786 hj σ
  rw [← hz] at p q
  simpa only [q] using (mul_eq_zero.1 ((value ⟨_, p⟩).symm.trans (zero j))).resolve_left
    (pow_ne_zero n (left_ne_zero_of_smul ((hr ⟨_, p⟩).symm.trans_ne (ne _))))

end AuxNs4304
