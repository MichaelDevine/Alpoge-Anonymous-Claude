import Proofs.ArtinGalois.UniformPoints2SuppSum
import Proofs.PolynomialRings.PolynomialRingsNs886CoreArithmetic12
import Proofs.ArtinGalois.ArtinGaloisNs1038ArtinGalois132
import Proofs.ArtinGalois.ArtinGaloisNs1296Hom

set_option autoImplicit false
namespace UniformPoints2.ArtinGaloisNs1296
open MvPolynomial hiding funext
open IntermediateField Set UniformPoints2.PolynomialRingsNs886
open Filter hiding map
open SmoothHypersurfaces.EffectiveForm (IsArtinGaloisExistsPred460 WittSubspaceNs1056)
section
variable {ι ι' σ : Type} [Fintype ι] [Fintype ι'] [Fintype σ] {n s r m C N : ℕ} {y : ι → ℂ} {y' : ι' → ℂ}
theorem artin_galois_eq_of_mvpoly_poly_lem_78 (h : ∀ t, WittSubspaceNs1056 n y t → WittSubspaceNs1056 n y' t) {P : MvPolynomial σ ℂ} (c : MatrixLinearNs730 n y P) : MatrixLinearNs730 n y' P := c.imp fun _ q => ⟨fun w => h _ (q.1 w), q.2⟩
theorem artin_galois_eq_lem_6930 (h : ∀ t, WittSubspaceNs1056 n y t → WittSubspaceNs1056 n y' t) {η : Fin s ⊕ Fin r → ℂ} {f : ℂ} (c : PolynomialRingsNs1260 n y η m f) : PolynomialRingsNs1260 n y' η m f := by
  obtain ⟨a, η', q, χ, A, B, i, v, h1, h2, h3, h4, h5, core_arithmetic_eq_lem_23628, h7⟩ := c
  exact ⟨a, η', q, χ, A, B, i, v, fun l => h _ (h1 l), fun o => ⟨h _ (h2 o).1, (h2 o).2⟩, h3, artin_galois_eq_of_mvpoly_poly_lem_78 h h4, artin_galois_eq_of_mvpoly_poly_lem_78 h h5, artin_galois_eq_of_mvpoly_poly_lem_78 h core_arithmetic_eq_lem_23628, h7⟩
theorem matrix_linear_eq_lem_120 (grw : UniformPoints2.IsPolynomialRingsEventuallyPred18) {L : Type} [Field L] [CharZero L] (y₀ : Fin 0 → L) (z : ι → L) (t : L) : WittSubspaceNs1056 n (Sum.elim y₀ z) t → WittSubspaceNs1056 n z t :=
  ((grw L _ (Sum.elim y₀ z) t).1 _ z (Equiv.emptySum _ _).toEmbedding n n le_rfl (funext (Sum.forall.2 ⟨fun i => i.elim0, fun _ => rfl⟩))).2.2.1
variable {F L : Type} [Field F] [Field L] [Algebra F L] (φ : L →+* ℂ)
theorem primeDef (wd : SmoothHypersurfaces.EffectiveForm.MvpolyPolyCardStruct76) (grw : UniformPoints2.IsPolynomialRingsEventuallyPred18) {x : σ → L} {t : L} (h : t ∈ adjoin F (range x)) : ∀ᶠ T : Finset F in atTop, ∀ᶠ n in atTop,
    ∀ (a : Fin n → F) (s : T ↪ Fin n), (∀ c, a (s c) = c) → IsArtinGaloisExistsPred460 n (Sum.elim (φ ∘ algebraMap F L ∘ a) (φ ∘ x)) (φ t) :=
  (UniformPoints2.ArtinGaloisNs1038.mvpoly_poly_ne_zero_lem_320 h).mono fun T ⟨P, Q, p, q⟩ => ((wd _ P 0).2.1.and (wd _ Q 0).2.1).mono fun n w a s hs =>
    ((grw ℂ _ (φ ∘ UniformPoints2.ArtinGaloisNs1038.artinGaloisDef_132 T x) (φ t)).1 _ _ (s.sumMap (.refl _)) n n le_rfl (funext (Sum.forall.2 ⟨fun c => congrArg (φ ∘ algebraMap F L) (hs c), fun _ => rfl⟩))).2.1
      ⟨φ (aeval (UniformPoints2.ArtinGaloisNs1038.artinGaloisDef_132 T x) P), (_root_.map_ne_zero φ).2 p, ⟨P, w.1, (comp_aeval_apply _ φ.toIntAlgHom P).symm⟩, Q, w.2,
        (comp_aeval_apply _ φ.toIntAlgHom Q).symm.trans ((congrArg φ q).trans (map_mul φ _ _))⟩
theorem mvpoly_poly_eq_lem (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (matrix_linear_mem_of_mvpoly_poly_lem_134 : UniformBounds.IsFinrankExistsPred134) (norm_lt_of_prime_lem : UniformPoints2.IsValIffPred16) (abelianHeightsDef_160 : UniformPoints2.IsMvpolyPolyTotDegEventuallyPred) (polynomial_rings_eq_lem_4184 : UniformPoints2.IsPolynomialRingsEventuallyPred) [CharZero F] [IsAlgClosed F] (y : ι → F) (e : ℕ → F)
    (polynomial_rings_le_lem_80 : Algebra.IsAlgebraic (adjoin ℚ (range y ∪ range e)) F) (κ : Fin C → F) (ξ : Fin N → L) {η : Fin s ⊕ Fin r → ℂ} {f : Option (Fin r) → ℂ}
    (hy : PolynomialRingsNs2228 m (φ ∘ algebraMap F L ∘ κ) (φ ∘ ξ) η f) (no : ∀ᶠ n in atTop, ∀ z, z = Sum.elim (φ ∘ algebraMap F L ∘ y) (pre (φ ∘ algebraMap F L ∘ e) n) →
      ¬ ((∃ A ≠ 0, MatrixLinearNs730 n z A ∧ eval (fun l => f (some l) / f none) A = 0) ∨ ∃ o, PolynomialRingsNs1260 n z η m (f o))) : ∃ x, φ ∘ x = η ∧ GT.GeneralType F (adjoin F (range x)) := by
  obtain ⟨abelianHeightsDef_526, m0, linear_recurrence_eq_lem_96, hη, hf⟩ := hy
  obtain ⟨W, χ, η, f, rfl, rfl, h_eq_hyp_5004, hχ⟩ := artin_galois_exists_lem_806 φ κ ξ (fun o => (hη o).2) hf
  have h1 : ∀ c, φ.comp (algebraMap F L) c = χ (algebraMap F W c) := fun c => by rw [hχ]; rfl
  have ind : AlgebraicIndependent F fun i => f (some i) / f none := algebraicIndependent_iff.2 fun A q => by_contra fun u =>
    ((((abelianHeightsDef_160 F L φ _ y).2 _).2 e polynomial_rings_le_lem_80 A).and no).exists.elim fun n c =>
      c.2 _ rfl (.inl ⟨_, fun z => u (MvPolynomial.map_injective _ (RingHom.injective _) (z.trans (map_zero _).symm)), c.1, (mvpoly_poly_coeff_mem_lem χ h1 _ (fun i => (map_div₀ χ _ _).symm) A).2 q⟩)
  have gt : GT.GeneralType F W := polynomial_rings_prop_lem_400 matrixLinearDef_1116 matrix_linear_mem_of_mvpoly_poly_lem_134 h_eq_hyp_5004 (fun o => mvpoly_poly_exists_of_ideal_prime_lem χ (Sum.forall.2 ⟨fun i => ⟨algebraMap F _ (κ i), (h1 _).symm⟩, fun i => ⟨⟨_, subset_adjoin F _ ⟨i, rfl⟩⟩, rfl⟩⟩) (hη o).1)
    ((_root_.map_ne_zero χ).1 linear_recurrence_eq_lem_96) ind m0 fun fg D polynomial_rings_iff_lem_218 o => by_contra fun q => by
      obtain ⟨n, hn, c⟩ := ((polynomial_rings_eq_lem_4184 F W χ _ y s r η m (f o) _ h_eq_hyp_5004 polynomial_rings_le_lem_80 (norm_lt_of_prime_lem F W fg _ _ D polynomial_rings_iff_lem_218 inferInstance m m0 _ q)).and no).exists
      subst hχ
      exact c _ rfl (.inr ⟨o, hn⟩)
  refine ⟨W.val ∘ η, by rw [hχ]; rfl, ?_⟩
  rw [show adjoin F (range (W.val ∘ η)) = W by rw [range_comp, ← adjoin_map, h_eq_hyp_5004, ← AlgHom.fieldRange_eq_map, fieldRange_val]]
  exact gt
end

theorem artin_galois_prop_lem_2610 (wd : SmoothHypersurfaces.EffectiveForm.MvpolyPolyCardStruct76) (tr : SmoothHypersurfaces.EffectiveForm.HeightTransfer) (matrixLinearDef_1116 : UniformBounds.MvpolyPolyCoeffStruct60) (matrix_linear_mem_of_mvpoly_poly_lem_134 : UniformBounds.IsFinrankExistsPred134) (artin_galois_eq_lem_1526 : UniformBounds.IsNcardAbsLePred36) (deriv_eq_lem_856 : UniformBounds.PolynomialRingsNs4) (grw : UniformPoints2.IsPolynomialRingsEventuallyPred18) (norm_lt_of_prime_lem : UniformPoints2.IsValIffPred16) (abelianHeightsDef_160 : UniformPoints2.IsMvpolyPolyTotDegEventuallyPred)
    (polynomial_rings_eq_lem_4184 : UniformPoints2.IsPolynomialRingsEventuallyPred) : UniformPoints2.IsArtinGaloisExistsPred482 := by
  intro m C N s r e ξ η f
  by_contra no
  replace no := not_exists.1 no
  obtain ⟨Ω, F, L, _, _, _, _, _, _, _, _, _, _, φ, e₀, κ, ξ, he, -, rfl, -, polynomial_rings_le_lem_80, h_step_hyp_10866⟩ := tow (Fin.elim0 : Fin 0 → ℂ) e ξ
  obtain ⟨e, rfl, polynomial_rings_le_lem_80⟩ : ∃ e' : ℕ → F, φ ∘ algebraMap F L ∘ e' = e ∧ Algebra.IsAlgebraic (adjoin ℚ (range κ ∪ range e')) F := ⟨_, he, polynomial_rings_le_lem_80⟩
  have fg : (⊤ : IntermediateField F L).FG := by
    rw [← h_step_hyp_10866]
    exact fg_adjoin_of_finite (finite_range ξ)
  choose x hx gt using fun i => mvpoly_poly_eq_lem φ matrixLinearDef_1116 matrix_linear_mem_of_mvpoly_poly_lem_134 norm_lt_of_prime_lem abelianHeightsDef_160 polynomial_rings_eq_lem_4184 κ e polynomial_rings_le_lem_80 (suppSumDef C e i) ξ (η := η i) (f := f i) (m := m) (by_contra fun q => no i ⟨i, le_rfl, .inl q⟩)
    ((eventually_ge_atTop i).mono fun n l z q c => no n ⟨i, l, .inr (by
      subst q
      exact c.imp (fun ⟨A, a, b, d⟩ => ⟨A, a, artin_galois_eq_of_mvpoly_poly_lem_78 (matrix_linear_eq_lem_120 grw _ _) b, d⟩) fun ⟨o, b⟩ => .inl ⟨o, artin_galois_eq_lem_6930 (matrix_linear_eq_lem_120 grw _ _) b⟩)⟩)
  obtain ⟨i, j, ne, eq, h⟩ := fin x (artin_galois_eq_lem_1526 F L fg) gt fun W => deriv_eq_lem_856 F L W fg
  obtain ⟨T, hT⟩ := (eventually_all.2 fun o => (primeDef φ wd grw (eq.ge (subset_adjoin F _ (mem_range_self o)))).and (primeDef φ wd grw (eq.le (subset_adjoin F _ (mem_range_self o))))).exists
  have al : ∀ c : F, ∀ᶠ n in atTop, WittSubspaceNs1056 n (pre (φ ∘ algebraMap F L ∘ e) n) (φ (algebraMap F L c)) := fun c =>
    (((grw F _ κ c).2 e).2 (polynomial_rings_le_lem_80.isAlgebraic c)).mono fun n q => ((tr _ F ℂ (φ.comp (algebraMap F L)) 0 n 0 (pre e n)).1 c).2 (matrix_linear_eq_lem_120 grw _ _ _ q)
  have h' : ∀ᶠ n in atTop, η i = η j ∨ ∃ P, MatrixLinearNs730 n (pre (φ ∘ algebraMap F L ∘ e) n) P ∧ eval (η i) P = 0 ∧ eval (η j) P ≠ 0 := by
    rcases h with h | ⟨P, a, b⟩
    · exact .of_forall fun _ => .inl (by rw [← hx, ← hx, h])
    · have ev := fun i => mvpoly_poly_coeff_mem_lem φ (ψ := φ.comp (algebraMap F L)) (fun _ => rfl) (x i) (z := η i) (fun o => (congrFun (hx i) o).symm) P
      exact (((abelianHeightsDef_160 F L φ _ κ).2 _).2 e polynomial_rings_le_lem_80 P).mono fun n c => .inr ⟨_, artin_galois_eq_of_mvpoly_poly_lem_78 (matrix_linear_eq_lem_120 grw _ _) c, (ev i).2 a, mt (ev j).1 b⟩
  obtain ⟨n, ⟨⟨li, matrix_det_prod_eq_lem_42⟩, h_le_hyp_13528, hn⟩, q, a0, sum_mem_lem_1264⟩ := ((((eventually_ge_atTop i).and (eventually_ge_atTop j)).and ((eventually_ge_atTop T.card).and h')).and
    ((eventually_all.2 fun o => (hT o).1.and (hT o).2).and ((al 0).and ((eventually_all_finset T).2 fun c _ => al c)))).exists
  obtain ⟨a, t, p, u⟩ := UniformPoints2.ArtinGaloisNs1038.IsWittSubspaceLtPred2 T h_le_hyp_13528
  refine no n ⟨i, li, .inr (.inr (.inr ⟨j, matrix_det_prod_eq_lem_42, ne, ⟨φ ∘ algebraMap F L ∘ a, fun l => ?_, fun o => ?_⟩, hn⟩))⟩
  · show WittSubspaceNs1056 n _ (φ (algebraMap F L (a l)))
    exact (u l).elim (fun z => by rw [z]; exact a0) (sum_mem_lem_1264 _)
  · rw [← hx i, ← hx j]
    exact ⟨(q o).1 a t p, (q o).2 a t p⟩
end UniformPoints2.ArtinGaloisNs1296
