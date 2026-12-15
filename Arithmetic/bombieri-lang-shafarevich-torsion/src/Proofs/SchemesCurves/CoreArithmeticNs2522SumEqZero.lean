import Proofs.SchemesCurves.CoreArithmeticNs2522SumExists306
import Proofs.PolynomialRings.CoreArithmeticNs2522DerivEqMvpoly
import Proofs.SchemesCurves.PolynomialRingsNs410TensorLiouville6
import Proofs.SchemesCurves.PolynomialRingsNs410Pow
import Proofs.CoreArithmetic.KCoreArithmeticEqPart3

namespace CoreArithmeticNs2522

open CategoryTheory AlgebraicGeometry ArtinGaloisNs790 SchemesCurvesNs36 PolynomialRingsNs410 PolynomialRingsNs410.ArtinGaloisNs82 Filter Topology MvPolynomial

variable {K : AlgClosureLoc10} {A : SchemesCurvesNs602 K} {σ : K →+* ℂ} {α : Type} {P : α → ArtinGaloisNs1088 A (RingHom.id K)}

theorem sum_eq_zero_lem_98 (dense : ∀ O : A.X.left.Opens, (O : Set A.X.left).Nonempty → ∃ j, ⊤ ≤ (P j).artinGaloisDef_16 ⁻¹ᵁ O)
    {O : A.X.left.Opens} {n : ℕ} {s : Fin n → Γ(A.X.left, O)} {c : Fin n → ℂ}
    (h : ∀ j, ⊤ ≤ (P j).artinGaloisDef_16 ⁻¹ᵁ O → ∑ k, c k * σ (ev (P j).artinGaloisDef_16 O (s k)) = 0) {Q : ArtinGaloisNs1088 A σ} (hQ : ⊤ ≤ Q.artinGaloisDef_16 ⁻¹ᵁ O) :
    ∑ k, c k * ev Q.artinGaloisDef_16 O (s k) = 0 := by
  refine (CoreArithmeticNs1650.K.MatrixLinearNs1934.sum_eq_zero_lem_2 σ _ (fun k j => ev (P j).artinGaloisDef_16 O (s k)) _).2 (fun x hx => by_contra fun ne => ?_) c h
  have value {R : Type} [Field R] {i : K →+* R} (Q : ArtinGaloisNs1088 A i) (hQ : ⊤ ≤ Q.artinGaloisDef_16 ⁻¹ᵁ O) : ev Q.artinGaloisDef_16 O
      (∑ k, A.X.hom.appLE ⊤ O le_top ((Scheme.ΓSpecIso (.of K)).inv (x k)) * s k) =
        ∑ k, i (x k) * ev Q.artinGaloisDef_16 O (s k) := by
    rw [mvpoly_poly_eq_lem_994 hQ, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, ← mvpoly_poly_eq_lem_994 hQ, ← mvpoly_poly_eq_lem_994 hQ, ← SchemesCurvesNs598.scheme_eq_lem_162 i, ← show Q.artinGaloisDef_16 ≫ A.X.hom = specMap i from Over.w Q.hom]
    exact congrArg (· * _) (SchemesCurvesNs598.combinatorics_graph_eq_of_zmod_lem_60 hQ A.X.hom (U := ⊤) le_top _)
  obtain ⟨j, hj⟩ := dense (A.X.left.basicOpen _)
    ⟨Q.artinGaloisDef_16 default, (abelian_heights_eventually_lem_10 hQ _).2 ((value Q hQ).trans_ne ne) (Set.mem_univ default)⟩
  have hj' : ⊤ ≤ (P j).artinGaloisDef_16 ⁻¹ᵁ O := fun y m => A.X.left.basicOpen_le _ (hj m)
  exact (abelian_heights_eventually_lem_10 hj' _).1 hj ((value _ hj').trans (hx j hj'))

theorem schemes_curves_prop_of_diff_lem [NumberField K] {g n : ℕ} {U : A.X.left.Opens} {t : Fin g → Γ(A.X.left, U)}
    {u : (Fin g → ℂ) →+ ArtinGaloisNs1088 A σ} (hu : SchemesCurvesStruct78 t u) {L ι : Type} [Field L] [NumberField L] [Fintype ι] (i : L →+* ℂ)
    {f : (Fin g → ℂ) → ι → ℂ} (hf : Differentiable ℂ f) (ne : ∀ z, f z ≠ 0)
    (fixed : ∀ (τ : RingAut ℂ) z, (∀ x, τ (i x) = i x) → specMap (τ : ℂ →+* ℂ) ≫ (u z).artinGaloisDef_16 = (u z).artinGaloisDef_16 →
      ∀ b c, τ (f z c / f z b) = f z c / f z b)
    (dense : ∀ O : A.X.left.Opens, (O : Set A.X.left).Nonempty → ∃ j, ⊤ ≤ (P j).artinGaloisDef_16 ⁻¹ᵁ O) {z : α → Fin g → ℂ}
    (hz : ∀ j, (u (z j)).artinGaloisDef_16 = specMap σ ≫ (P j).artinGaloisDef_16) {Q : MvPolynomial ι ℂ} (hQ : Q.IsHomogeneous n)
    (zero : ∀ j, eval (f (z j)) Q = 0) (w : Fin g → ℂ) : eval (f w) Q = 0 := by
  have : IsIntegral A.X.left := GeometricallyIntegral.isIntegral_of_subsingleton A.X.hom
  obtain ⟨b, hb⟩ := Function.ne_iff.1 (ne 0)
  choose m a W s W₀ hs using fun c => schemes_curves_exists_of_diff_lem hu i (differentiable_pi.1 hf c)
    (differentiable_pi.1 hf b) (Function.ne_iff.2 ⟨0, hb⟩) fun τ z p q => fixed τ z p q b c
  let O : A.X.left.Opens := ⟨⋂ c, W c, isOpen_iInter_of_finite fun c => (W c).isOpen⟩
  have le (c) : O ≤ W c := Set.iInter_subset (fun c => (W c : Set A.X.left)) c
  have h_step_hyp_54108 : (O : Set A.X.left).Nonempty := ⟨genericPoint _, Set.mem_iInter.2 fun c =>
    ((genericPoint_spec _).mem_open_set_iff (W c).isOpen).2 ((W₀ c).elim fun v => ⟨v.1, trivial, v.2⟩)⟩
  let E : Γ(A.X.left, O) →+* {z // ⊤ ≤ (u z).artinGaloisDef_16 ⁻¹ᵁ O} → ℂ := RingHom.pi fun z => (IsSchemeLePred10 _ z.2).hom
  let r (c) := ∑ k, i (a c k) • E (A.X.left.presheaf.map (homOfLE (le c)).op (s c k))
  have hr (z : {z // ⊤ ≤ (u z).artinGaloisDef_16 ⁻¹ᵁ O}) : f z = f z b • fun c => r c z := _root_.funext fun c =>
    (hs c z fun y m => le c (z.2 m)).trans (congrArg _ (Eq.symm ((Finset.sum_apply ..).trans
      (Finset.sum_congr rfl fun k _ => congrArg (i (a c k) * ·) ((mvpoly_poly_eq_lem_994 z.2 _).symm.trans (schemes_curves_eq_lem_1770 (le c) z.2 _))))))
  have mem : aeval r Q ∈ Algebra.adjoin ℂ (MonoidHom.mrange E : Set _) :=
    eval₂_mem (fun _ _ => algebraMap_mem _ _) fun c =>
      sum_mem fun k _ => Subalgebra.smul_mem _ (Algebra.subset_adjoin (by exact ⟨_, rfl⟩)) _
  rw [← Subalgebra.mem_toSubmodule, Algebra.adjoin_eq_span, Submonoid.closure_eq] at mem
  obtain ⟨l, c, v, e⟩ := Submodule.mem_span_set'.1 mem
  choose s' hs' using fun k => (v k).2
  have value (z : {z // ⊤ ≤ (u z).artinGaloisDef_16 ⁻¹ᵁ O}) : eval (f z) Q = f z b ^ n * ∑ k, c k * ev (u z).artinGaloisDef_16 O (s' k) := by
    refine (congrArg (eval · Q) (hr z)).trans ((mvpoly_poly_eq_lem_864 hQ _ _).trans (congrArg _ ?_))
    refine (comp_aeval_apply r (Pi.evalAlgHom ℂ _ z) Q).symm.trans ?_
    rw [← e, map_sum]
    exact Finset.sum_congr rfl fun k _ => congrArg (c k * ·) ((congrFun (hs' k) z).symm.trans (mvpoly_poly_eq_lem_994 z.2 _).symm)
  refine (isClosed_eq ((continuous_eval Q).comp hf.continuous) continuous_const).closure_subset
    (mem_closure_iff_frequently.2 ((SchemesCurvesNs286.T.schemes_curves_frequently_lem_6 hu h_step_hyp_54108 w).mono fun y hy => (value ⟨y, hy⟩).trans ?_))
  rw [sum_eq_zero_lem_98 dense (fun j hj => ?_) hy, mul_zero]
  obtain ⟨p, q⟩ := SchemesCurvesNs836.computable_eq_lem_1182 hj σ
  rw [← hz] at p q
  simpa only [q] using (mul_eq_zero.1 ((value ⟨_, p⟩).symm.trans (zero j))).resolve_left
    (pow_ne_zero n (left_ne_zero_of_smul ((hr ⟨_, p⟩).symm.trans_ne (ne _))))

end CoreArithmeticNs2522
