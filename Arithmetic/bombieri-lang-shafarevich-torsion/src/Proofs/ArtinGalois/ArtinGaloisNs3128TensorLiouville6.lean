import Proofs.MatrixLinear.UIdealIdeal
import Proofs.MatrixLinear.XSuppSumMem
import Proofs.ComplexAnalytic.MatrixLinearNs1976ComplexAnalyticEq
import Proofs.PolynomialRings.ArtinGaloisNs1714CombinatoricsGraphEq
import Proofs.MatrixLinear.ArtinGaloisNs1714MatrixLinearMem
import Proofs.ArtinGalois.ArtinGaloisNs1714MatrixLinearStruct10
import Proofs.ArtinGalois.MatrixLinearNs1980RankArtinGaloisIff
import Proofs.PolynomialRings.PolynomialRingsNs366PolyPoly2

set_option autoImplicit false
noncomputable section
namespace CoreArithmeticNs1418.U.ArtinGaloisNs3128
open MatrixLinearNs2372 MvPolynomial Finset ArtinGaloisNs2896.MatrixLinearNs1980
open PolynomialRingsNs1492 (mvpolyPolyIdealDef_142)

variable {A κ L : Type} [Fintype κ] {Y : Set A} {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)} [Field L] [Algebra ℂ L] {n : ℕ}

omit [Fintype κ] in
theorem tensorLiouvilleDef_6 {Q : MvPolynomial κ ℂ} {k : ℕ} (hQ : Q.IsHomogeneous k) {y : κ → L} {u : L} (hu : u ≠ 0) :
    aeval (fun c => y c / u) Q = 0 ↔ aeval y Q = 0 := by
  simp only [div_eq_inv_mul]
  rw [CoreArithmeticNs1418.X.artin_galois_le_of_mvpoly_poly_lem_74 hQ, mul_eq_zero_iff_left (pow_ne_zero _ (inv_ne_zero hu))]

omit [Fintype κ] in
theorem artin_galois_mem_of_mvpoly_poly_lem_104 {Q : MvPolynomial κ ℂ} {k : ℕ} (hQ : Q.IsHomogeneous k) (c₀ : κ) {W : Set A}
    (h : ∀ τ ∈ W, eval (θ τ) Q = 0) : Q ∈ F.mvpolyPolyIdealDef_66 θ c₀ W := by
  rintro _ ⟨τ, hτ, rfl⟩
  exact (tensorLiouvilleDef_6 hQ hτ.2).2 (h τ hτ.1)

omit [Fintype κ] in
theorem artin_galois_subset_of_mvpoly_poly_lem {V W : Set A} (hV : F.Closed2 Y (F.polynomial_rings_iff_lem_218 θ) V) (hW : F.Closed2 Y (F.polynomial_rings_iff_lem_218 θ) W) (h : ∀ (Q : MvPolynomial κ ℂ) k,
    Q.IsHomogeneous k → (∀ τ ∈ V, eval (θ τ) Q = 0) → ∀ τ ∈ W, eval (θ τ) Q = 0) : W ⊆ V := by
  obtain ⟨T, h1, rfl⟩ := hV
  obtain ⟨T', -, rfl⟩ := hW
  refine fun τ hτ => ⟨hτ.1, fun f hf => ?_⟩
  obtain ⟨k, P, a, -, rfl⟩ := h1 hf
  exact h P k a (fun τ' b => b.2 _ hf) τ hτ

def artinGaloisDef_8 (c₀ : κ) (f : MvPolynomial κ ℂ) : MvPolynomial κ ℂ :=
  ∑ k ∈ range (f.totalDegree + 1), X c₀ ^ (f.totalDegree + 1 - k) * homogeneousComponent k f

omit [Fintype κ] in
theorem tot_deg_eq_of_mvpoly_poly_lem_8 (c₀ : κ) (f : MvPolynomial κ ℂ) : (artinGaloisDef_8 c₀ f).IsHomogeneous (f.totalDegree + 1) :=
  IsHomogeneous.sum _ _ _ fun k hk => by
    have := (isHomogeneous_X_pow (R := ℂ) c₀ (f.totalDegree + 1 - k)).mul (homogeneousComponent_isHomogeneous k f)
    rwa [Nat.sub_add_cancel (mem_range.1 hk).le] at this

omit [Fintype κ] in
theorem artin_galois_iff_of_mvpoly_poly_lem_14 {c₀ : κ} (f : MvPolynomial κ ℂ) {y : κ → L} (h : y c₀ ≠ 0) :
    aeval y (artinGaloisDef_8 c₀ f) = 0 ↔ aeval (fun c => y c / y c₀) f = 0 := by
  rw [← tensorLiouvilleDef_6 (tot_deg_eq_of_mvpoly_poly_lem_8 c₀ f) h, artinGaloisDef_8, map_sum]
  simp only [map_mul, map_pow, aeval_X, div_self h, one_pow, one_mul]
  rw [← map_sum, sum_homogeneousComponent]

omit [Fintype κ] in
theorem mvpoly_poly_sum_eq_zero_lem_12 {c₀ : κ} {f : MvPolynomial κ ℂ} (h : f ∈ F.mvpolyPolyIdealDef_66 θ c₀ Y) : ∀ τ ∈ Y, eval (θ τ) (artinGaloisDef_8 c₀ f) = 0 := fun τ hτ => by
  by_cases u : θ τ c₀ = 0
  · rw [artinGaloisDef_8, map_sum]
    exact sum_eq_zero fun k hk => by
      rw [map_mul, map_pow, eval_X, u, zero_pow (Nat.sub_ne_zero_of_lt (mem_range.1 hk)), zero_mul]
  · exact (artin_galois_iff_of_mvpoly_poly_lem_14 f u).2 (h _ ⟨τ, ⟨hτ, u⟩, rfl⟩)

omit [Fintype κ] in
theorem mvpoly_poly_sum_exists_lem_18 (T : Finset κ) : (∏ i ∈ T, X i : MvPolynomial κ ℂ).IsHomogeneous (∑ _i ∈ T, 1) :=
  IsHomogeneous.prod _ _ _ fun i _ => isHomogeneous_X ℂ i

theorem artin_galois_eq_lem_7100 (fx : SchemesCurvesNs450) (hM : F.ArtinGaloisNs80 Y θ 𝒯) {y : κ → L} {c₀ : κ} {T : Finset κ} (h0 : y c₀ ≠ 0) (hT : T ∈ 𝒯)
    (h1 : aeval y (∏ i ∈ T, X i : MvPolynomial κ ℂ) ≠ 0) {𝓔 : Set (MvPolynomial κ ℂ)}
    (h2 : ∀ x : κ → ℂ, (∀ f ∈ 𝓔, aeval x f = 0) → ∏ i ∈ T, x i ≠ 0 → ∃ τ ∈ Y, θ τ c₀ ≠ 0 ∧ F.linear_recurrence_le_lem θ c₀ τ = x)
    (h3 : ∀ f ∈ 𝓔, aeval y (artinGaloisDef_8 c₀ f) = 0) : ∃ V, F.Subvariety Y (F.polynomial_rings_iff_lem_218 θ) V ∧ mvpolyPolyIdealDef_142 ℂ y ≤ F.dim Y (F.polynomial_rings_iff_lem_218 θ) V + 1 ∧
      ∀ (Q : MvPolynomial κ ℂ) k, Q.IsHomogeneous k → (aeval y Q = 0 ↔ ∀ τ ∈ V, eval (θ τ) Q = 0) := by
  obtain ⟨P, hP, p0⟩ : ∃ P : Ideal (MvPolynomial κ ℂ), (∀ G, G ∈ P ↔ aeval (fun c => y c / y c₀) G = 0) ∧ P.IsPrime :=
    ⟨RingHom.ker (aeval fun c => y c / y c₀), fun _ => Iff.rfl, RingHom.ker_isPrime _⟩
  have p1 : ∏ i ∈ T, X i ∉ P := fun h => h1 ((tensorLiouvilleDef_6 (mvpoly_poly_sum_exists_lem_18 T) h0).1 ((hP _).1 h))
  obtain ⟨v1, v2⟩ := (((fx.val_fld_1576 A κ Y θ 𝒯 hM).2 c₀).2 P fun G g => (p0.mem_or_mem (p0.isRadical
    ((vanishingIdeal_zeroLocus_eq_radical (K := ℂ) P).le fun x hx => by
      rw [map_mul]
      refine mul_eq_zero.2 (or_iff_not_imp_left.2 fun u => ?_)
      obtain ⟨τ, a, b, rfl⟩ := h2 x (fun f hf => hx f ((hP f).2 ((artin_galois_iff_of_mvpoly_poly_lem_14 f h0).1 (h3 f hf)))) (by simpa using u)
      exact g _ ⟨τ, ⟨a, b⟩, rfl⟩))).resolve_left p1).2 p0 ⟨T, hT, p1⟩
  refine ⟨_, v1, ?_, fun Q k hQ => ⟨fun h τ hτ => hτ.2 Q ((hP Q).2 ((tensorLiouvilleDef_6 hQ h0).2 h)) k hQ,
    fun h => (tensorLiouvilleDef_6 hQ h0).1 ((hP Q).1 (v2.le (artin_galois_mem_of_mvpoly_poly_lem_104 hQ c₀ h)))⟩⟩
  rw [(fx.val_fld_4112 A κ Y θ 𝒯 hM).2 _ c₀ v1 (by_contra fun u => p0.ne_top ((Ideal.eq_top_iff_one _).2 (v2.le (by
    rintro _ ⟨τ, hτ, rfl⟩
    exact absurd ⟨τ, hτ⟩ u)))), v2]
  obtain ⟨I, -, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩ := ArtinGaloisNs1714.R.MatrixLinearStruct10 (k := ℂ) fun c => y c / y c₀
  have a1 : I.card ≤ F.IsMvpolyPolyIdealExistsPred70 P := ((fx.val_fld_2068 κ P p0).1 _).2 ⟨fun j => I.equivFin.symm j, fun R h => by
    have := (hP _).1 h
    rw [aeval_rename] at this
    exact (core_arithmetic_le_lem_4728.comp _ I.equivFin.symm.injective).eq_zero_of_aeval_eq_zero R this⟩
  refine (card_le_lem_836 y (fun o : Option I => o.elim (y c₀) fun i => y i / y c₀) fun c => ?_).trans (by simpa using a1)
  rw [← div_mul_cancel₀ (y c) h0]
  exact mul_mem (artin_galois_le_lem_1554 (Set.range_subset_iff.2 fun i => artin_galois_le_lem_2944 _ (by exact ⟨some i, rfl⟩)) (artin_galois_iff_lem_126.2 (core_arithmetic_le_lem_2850 c)))
    (artin_galois_le_lem_2944 _ ⟨none, rfl⟩)

theorem abs_le_lem_20 {q : Ideal (MvPolynomial (Fin n) ℂ)} {x : Fin n → L} (h : q.IsPrime) (hq : ∀ G, aeval x G = 0 ↔ G ∈ q) :
    TensorLiouvilleNs66.mvpolyPolyMvpolyDef_206 q ≤ mvpolyPolyIdealDef_142 ℂ x := by
  obtain ⟨S, _, g, g1, g2⟩ := TensorLiouvilleNs66.Z.PolynomialRingsNs366.MvpolyPolyIdealStruct186 q
  have := Fintype.ofFinite S
  rw [← g1, Nat.card_eq_fintype_card]
  refine card_le_lem_658 x g (algebraicIndependent_iff.2 fun G z => g2.eq_zero_of_aeval_eq_zero G ?_)
  have h := comp_aeval_apply X (Ideal.Quotient.mkₐ ℂ q) (rename g G)
  rw [aeval_X_left_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.2
    ((hq _).1 ((aeval_rename g x G).trans z)), aeval_rename] at h
  exact h.symm

def ConvexMeasureNs74 (θ : A → κ → ℂ) (e : κ ≃ Fin n) (q : Ideal (MvPolynomial (Fin n) ℂ)) (W : Set A) : Prop :=
  ∀ (Q : MvPolynomial κ ℂ) k, Q.IsHomogeneous k → (rename e Q ∈ q ↔ ∀ τ ∈ W, eval (θ τ) Q = 0)
def Hom (q : Ideal (MvPolynomial (Fin n) ℂ)) : Prop := ∀ G ∈ q, ∀ k, homogeneousComponent k G ∈ q

theorem cone_2 (fx : SchemesCurvesNs450) (hM : F.ArtinGaloisNs80 Y θ 𝒯) (e : κ ≃ Fin n) {W : Set A} (hW : F.Subvariety Y (F.polynomial_rings_iff_lem_218 θ) W) :
    ∃ q : Ideal (MvPolynomial (Fin n) ℂ), q.IsPrime ∧ Hom q ∧ ConvexMeasureNs74 θ e q W := by
  obtain ⟨τ, hτ⟩ := hW.2.1
  obtain ⟨c₀, h0⟩ := Function.ne_iff.1 (hM.ne τ (by obtain ⟨T, -, rfl⟩ := hW.1; exact hτ.1))
  obtain ⟨p0, p1, -⟩ := ((fx.val_fld_1576 A κ Y θ 𝒯 hM).2 c₀).1 W hW ⟨τ, hτ, h0⟩
  obtain ⟨B, _, _, z, hz⟩ := ArtinGaloisNs1714.R.MvpolyPolyStruct148 (F.mvpolyPolyIdealDef_66 θ c₀ W)
  have h : ∀ (Q : MvPolynomial (Fin n) ℂ) k, Q.IsHomogeneous k → (aeval (fun i => Polynomial.X *
      Polynomial.C ((z ∘ e.symm) i)) Q = 0 ↔ aeval (z ∘ e.symm) Q = 0) := fun Q k hQ => by
    rw [CoreArithmeticNs1418.X.poly_eq_of_mvpoly_lem_60 hQ, mul_eq_zero_iff_left (pow_ne_zero _ Polynomial.X_ne_zero), Polynomial.C_eq_zero]
  refine ⟨RingHom.ker (aeval fun i => Polynomial.X * Polynomial.C ((z ∘ e.symm) i)), RingHom.ker_isPrime _,
    fun G g k => (h _ k (homogeneousComponent_isHomogeneous k G)).2 (CoreArithmeticNs1418.X.matrix_linear_eq_zero_of_mvpoly_poly_lem_72 g k), fun Q k hQ =>
      (h _ k hQ.rename_isHomogeneous).trans ?_⟩
  rw [aeval_rename, Function.comp_assoc, e.symm_comp_self, Function.comp_id, hz]
  exact ⟨fun u τ' v => (p1.ge v).2 Q u k hQ, artin_galois_mem_of_mvpoly_poly_lem_104 hQ c₀⟩

def IsMvpolyPolyExistsPred176 (θ : A → κ → ℂ) (w : ℕ) (ω : ℝ) (W : Set A) : Prop :=
  ∀ c : Fin (w + 2) → κ, ∃ (e : ℕ) (P : MvPolynomial (Fin (w + 2)) ℂ), (e : ℝ) ≤ ω ∧ P ≠ 0 ∧ PolynomialRingsNs232 Set.univ e P ∧
    ∀ τ ∈ W, eval (θ τ ∘ c) P = 0
def ComplexAnalyticNs60 (Y : Set A) (θ : A → κ → ℂ) (𝒯 : Finset (Finset κ)) (b : ℕ) : Prop :=
  ∀ c₀, ∃ 𝓔 : Set (MvPolynomial κ ℂ), (∀ f ∈ 𝓔, f.totalDegree ≤ b ∧ f ∈ F.mvpolyPolyIdealDef_66 θ c₀ Y) ∧ ∀ T ∈ 𝒯,
    ∀ x : κ → ℂ, (∀ f ∈ 𝓔, aeval x f = 0) → ∏ i ∈ T, x i ≠ 0 → ∃ τ ∈ Y, θ τ c₀ ≠ 0 ∧ F.linear_recurrence_le_lem θ c₀ τ = x

theorem coreArithmeticDef_22 (fx : SchemesCurvesNs450) (hM : F.ArtinGaloisNs80 Y θ 𝒯) {b d : ℕ} (hE : ComplexAnalyticNs60 Y θ 𝒯 b) (hb : b + 1 ≤ d) (e : κ ≃ Fin n) {K : Set ℂ}
    {p q₀ : Ideal (MvPolynomial (Fin n) ℂ)} (hp : p.IsPrime) (hd : ArtinGaloisNs1714.IsMvpolyPolyExistsPred94 K d p) {W₀ : Set A} {τ : A} (t1 : τ ∈ W₀)
    (t2 : τ ∈ Y) (l : p ≤ q₀) (h0 : ConvexMeasureNs74 θ e q₀ W₀) :
    (∃ G ∉ p, G.totalDegree ≤ d ∧ ∀ q, ∀ W ⊆ Y, Hom q → ConvexMeasureNs74 θ e q W → p ≤ q → G ∈ q) ∨
      ∃ V, F.Subvariety Y (F.polynomial_rings_iff_lem_218 θ) V ∧ ConvexMeasureNs74 θ e p V ∧ IsMvpolyPolyExistsPred176 θ (F.dim Y (F.polynomial_rings_iff_lem_218 θ) V) d V := by
  classical
  refine or_iff_not_imp_left.2 fun no => ?_
  obtain ⟨B, _, _, x, hx⟩ := ArtinGaloisNs1714.R.MvpolyPolyStruct148 p
  have hy : ∀ Q : MvPolynomial κ ℂ, aeval (x ∘ e) Q = 0 ↔ rename e Q ∈ p := fun Q => by rw [← aeval_rename, hx]
  obtain ⟨c₀, c1⟩ := Function.ne_iff.1 (hM.ne τ t2)
  obtain ⟨T, T1, MatrixLinearNs352⟩ := hM.polynomial_rings_prop_of_mvpoly_poly_lem_412 τ t2
  obtain ⟨𝓔, e1, e2⟩ := hE c₀
  obtain ⟨V, v1, v2, v3⟩ := artin_galois_eq_lem_7100 fx hM (y := x ∘ e) (c₀ := c₀) (fun u => c1 ((eval_X c₀).symm.trans
      ((h0 _ 1 (isHomogeneous_X ℂ c₀)).1 (l ((hy _).1 ((aeval_X _ _).trans u))) τ t1))) T1
    (fun u => MatrixLinearNs352 (by simpa using (h0 _ _ (mvpoly_poly_sum_exists_lem_18 T)).1 (l ((hy _).1 u)) τ t1)) (e2 T T1) fun f hf => (hy _).2
      (by_contra fun u => no ⟨_, u, (totalDegree_rename_le _ _).trans ((tot_deg_eq_of_mvpoly_poly_lem_8 c₀ f).totalDegree_le.trans
        ((Nat.succ_le_succ (e1 f hf).1).trans hb)), fun q W a _ h _ => (h _ _ (tot_deg_eq_of_mvpoly_poly_lem_8 c₀ f)).2
          fun τ' v => mvpoly_poly_sum_eq_zero_lem_12 (e1 f hf).2 τ' (a v)⟩)
  have matrix_linear_le_lem_1238 := (abs_le_lem_20 hp hx).trans ((ArtinGaloisNs1714.R.artin_galois_le_lem_2768 (g := x ∘ e) fun i =>
    artin_galois_le_lem_2944 _ ⟨e.symm i, congrArg x (e.apply_symm_apply i)⟩).trans v2)
  refine ⟨V, v1, fun Q k hQ => (hy Q).symm.trans (v3 Q k hQ), fun c => ?_⟩
  by_cases inj : Function.Injective c
  · have core_arithmetic_le_lem_2850 := e.injective.comp inj
    obtain ⟨S, s1, s2⟩ := exists_subset_card_eq (s := univ.image (e ∘ c)) (n := TensorLiouvilleNs66.mvpolyPolyMvpolyDef_206 p + 1) (by
      rw [card_image_of_injective _ core_arithmetic_le_lem_2850, card_fin]; omega)
    obtain ⟨G, g1, g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278, -⟩ := hd S s2
    obtain ⟨P, rfl⟩ := exists_rename_eq_of_vars_subset_range G _ core_arithmetic_le_lem_2850 fun i hi => by simpa using s1 (artin_galois_eq_lem_10278 hi)
    obtain ⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := CoreArithmeticNs1418.X.tot_deg_exists_of_mvpoly_poly_lem_2 (AddMonoidHom.id _) g2
    have linear_recurrence_eq_lem_320 := homogeneousComponent_isHomogeneous k P
    have linear_recurrence_eq_lem_844 := homogeneousComponent_isHomogeneous k (rename (e ∘ c) P)
    have linear_recurrence_eq_lem_372 : homogeneousComponent k (rename (e ∘ c) P) ∈ p := by_contra fun u =>
      no ⟨_, u, linear_recurrence_eq_lem_844.totalDegree_le.trans (linear_recurrence_eq_lem_486.trans coreArithmeticDef_2204), fun q W _ a _ h => a _ (h g1) k⟩
    replace linear_recurrence_eq_lem_500 : homogeneousComponent k (rename (e ∘ c) P) ≠ 0 := linear_recurrence_eq_lem_500
    replace linear_recurrence_eq_lem_486 : k ≤ (rename (e ∘ c) P).totalDegree := linear_recurrence_eq_lem_486
    rw [← rename_homogeneousComponent] at linear_recurrence_eq_lem_500
    rw [← rename_homogeneousComponent, ← rename_rename] at linear_recurrence_eq_lem_372
    refine ⟨d, _, le_rfl, fun u => linear_recurrence_eq_lem_500 (by rw [u, map_zero]), ⟨⟨k, linear_recurrence_eq_lem_486.trans coreArithmeticDef_2204, linear_recurrence_eq_lem_320⟩, fun _ => trivial⟩, fun τ' v => ?_⟩
    rw [← eval_rename]
    exact (v3 _ k linear_recurrence_eq_lem_320.rename_isHomogeneous).1 ((hy _).2 linear_recurrence_eq_lem_372) τ' v
  · obtain ⟨i, j, u, ne⟩ := Function.not_injective_iff.1 inj
    exact ⟨d, X i - X j, le_rfl, sub_ne_zero.2 (X_injective.ne ne), ⟨⟨1, by omega,
      (isHomogeneous_X ℂ i).sub (isHomogeneous_X ℂ j)⟩, fun _ => trivial⟩, fun τ' _ => by simp [u]⟩

omit [Fintype κ] in
theorem core_arithmetic_le_lem_5160 {e : κ ≃ Fin n} {p q : Ideal (MvPolynomial (Fin n) ℂ)} {W : Set A} (h : Hom q) (h1 : ConvexMeasureNs74 θ e q W)
    (h2 : ConvexMeasureNs74 θ e p W) : q ≤ p := fun G g => by
  rw [← sum_homogeneousComponent G]
  refine sum_mem fun k _ => ?_
  have a := (homogeneousComponent_isHomogeneous k G).rename_isHomogeneous (f := e.symm)
  have b := (h2 _ k a).trans (h1 _ k a).symm
  rw [rename_rename, e.self_comp_symm, rename_id_apply] at b
  exact b.2 (h G g k)

theorem mvpoly_poly_exists_lem_76 {g M b : ℕ} (hq : ∀ T, T ∈ IsCoreArithmeticIffPred24 g M ↔ ComplexAnalyticNs108.IsCardExistsPred94 T) (h : PolynomialRingsNs962 g M b) : ComplexAnalyticNs60 (absDef_314 g) (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M) (IsCoreArithmeticIffPred24 g M) b := by
  intro c₀
  obtain ⟨𝓔, h1, h2, h3⟩ := h c₀
  generalize ex (1 / (8 * M ^ 2)) = ζ at h2 h3
  have dg : ∀ f ∈ 𝓔, f.totalDegree ≤ b := fun f hf =>
    (Finset.sup_mono (support_map_of_injective f (RingHom.injective_int (algebraMap ℤ ℂ))).ge).trans
      (MatrixLinearNs1976.tot_deg_le_of_mvpoly_poly_lem_80 (P := map (algebraMap ℤ ℂ) f) fun t ρ u v => by rw [eval_map, ← aeval_def]; exact h1 f hf t ρ u v)
  have ev : ∀ (x : MatrixLinearNs1568 g M → ℂ) (f : MvPolynomial (Option (MatrixLinearNs1568 g M)) ℤ), aeval x (aeval (fun o : Option (MatrixLinearNs1568 g M) =>
      (o.elim (C ζ) X : MvPolynomial (MatrixLinearNs1568 g M) ℂ)) f) = aeval (fun o : Option (MatrixLinearNs1568 g M) => o.elim ζ x) f := fun x f =>
    (comp_aeval_apply _ (aeval x : MvPolynomial (MatrixLinearNs1568 g M) ℂ →ₐ[ℂ] ℂ).toRingHom.toIntAlgHom f).trans
      (congrArg (aeval · f) (_root_.funext fun o => by cases o <;> simp))
  refine ⟨aeval (fun o : Option (MatrixLinearNs1568 g M) => (o.elim (C ζ) X : MvPolynomial (MatrixLinearNs1568 g M) ℂ)) '' 𝓔,
    Set.forall_mem_image.2 fun f hf => ⟨le_trans ?_ (dg f hf), ?_⟩, fun T hT x a b =>
      h3 x (fun f hf => (ev x f).symm.trans (a _ ⟨f, hf, rfl⟩)) ⟨T, (hq T).1 hT, prod_ne_zero_iff.1 b⟩⟩
  · conv_lhs => rw [f.as_sum, map_sum]
    refine totalDegree_finsetSum_le fun m hm => le_trans ?_ (le_totalDegree hm)
    rw [aeval_monomial, ← Algebra.smul_def]
    refine (totalDegree_smul_le _ _).trans ((totalDegree_finsetProd _ _).trans (sum_le_sum fun i _ =>
      (totalDegree_pow _ _).trans ?_))
    cases i <;> simp
  · rintro _ ⟨τ, hτ, rfl⟩
    exact (ev _ f).trans (h2 τ hτ.1 hτ.2 f hf)

theorem abelian_heights_le_lem_14 {b x : ℕ} {f : ℕ → ℕ} (hb : ContainsSpecialLinear b) (hn : n ≤ b) (f1 : Monotone f) (f2 : ∀ x, x ≤ f x) (hx : b ≤ x) :
    ((fun e => f e ^ 2 ^ (n + 5))^[n + 1] x) ^ (n + 1) ^ 2 ≤ (fun e => E 1 (f e))^[b + 2] x := by
  have m := Function.monotone_iterate_of_id_le (f := fun e => E 1 (f e)) fun e => (f2 e).trans (core_arithmetic_le_lem_4468 1 _)
  have h0 : ∀ k, b ≤ f ((fun e => E 1 (f e))^[k] x) := fun k => hx.trans ((m (Nat.zero_le k) x).trans (f2 _))
  have h : ∀ k, (fun e => f e ^ 2 ^ (n + 5))^[k] x ≤ (fun e => E 1 (f e))^[k] x := fun k => by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact matrix_linear_prop_of_surj_lem_4 (hb.mono (h0 k)) (Le.mono (j := 5) (Le.pow (Le.coreArithmeticDef_56 (f1 ih)) (Le.pow (j := 1) Le.abelian_heights_le_lem_14
        (Le.add (Le.coreArithmeticDef_56 (hn.trans (h0 k))) Le.abelian_heights_le_lem_14))))
  rw [Function.iterate_succ_apply' _ (b + 1)]
  exact matrix_linear_prop_of_surj_lem_4 (hb.mono (h0 _)) (Le.mono (j := 5) (Le.pow (Le.coreArithmeticDef_56 ((h _).trans ((m (Nat.succ_le_succ hn) x).trans (f2 _))))
    (Le.pow (j := 1) (Le.add (Le.coreArithmeticDef_56 (hn.trans (h0 _))) Le.abelian_heights_le_lem_14) Le.abelian_heights_le_lem_14)))

theorem artin_galois_eq_lem_7748 (hq : ∀ g M, 0 < M → ∀ T, T ∈ IsCoreArithmeticIffPred24 g M ↔ ComplexAnalyticNs108.IsCardExistsPred94 T) (fx : SchemesCurvesNs450) : ArtinGaloisNs3128 := by
  rintro g M b f lv eq hb hm f1 f2 core_arithmetic_ne_zero_lem_632 δ V ⟨𝒢, g1, hV⟩
  have hM := fx.val_fld_3482 g M _ lv.1
  have hE := mvpoly_poly_exists_lem_76 (hq g M lv.1.1) eq
  obtain ⟨n, hn, ⟨e⟩⟩ : ∃ n ≤ b, Nonempty (MatrixLinearNs1568 g M ≃ Fin n) :=
    ⟨_, le_trans (by simp [two_mul]) hm, ⟨Fintype.equivFin _⟩⟩
  have u := abelian_heights_le_lem_14 hb hn f1 f2 (show b ≤ δ + b + 1 by omega)
  have matrix_linear_eq_lem_4104 : 65536 ≤ b := hb
  have sY : ∀ W, OptimalWithin M V W → W ⊆ absDef_314 g := fun W h τ t => (hV.le (h.2.1 t)).1
  choose! q witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334 using fun W (h : OptimalWithin M V W) => cone_2 fx hM e h.1
  have one : ∀ {d p} G, G ∉ p → G.totalDegree ≤ f d → 1 ≤ d → (∀ W, OptimalWithin M V W → p < q W → G ∈ q W) →
      ∃ Fs : Finset (MvPolynomial (Fin n) ℂ), Fs.card ≤ f d ∧ (∀ F ∈ Fs, ArtinGaloisNs1714.ArtinGaloisNs2186 ((⊤ : IntermediateField ℚ ℂ) : Set ℂ) (f d)
        univ F ∧ F ∉ p) ∧ ∀ r ∈ q '' {W | OptimalWithin M V W}, p < r → ∃ F ∈ Fs, F ∈ r := fun {d p} G a1 a2 a3 polynomial_rings_le_lem_1128 =>
    ⟨{G}, (card_singleton G).trans_le (a3.trans (f2 d)), fun F hF => by
      rw [mem_singleton.1 hF]
      exact ⟨⟨fun h => a1 (h ▸ p.zero_mem), a2, subset_univ _, fun _ => IntermediateField.mem_top⟩, a1⟩,
      Set.forall_mem_image.2 fun W h l => ⟨G, mem_singleton_self G, polynomial_rings_le_lem_1128 W h l⟩⟩
  obtain ⟨t1, t2, matrix_linear_le_lem_2088⟩ := ArtinGaloisNs1714.polynomial_rings_eq_lem_3236 (ArtinGaloisNs1714.mvpoly_poly_coeff_exists_lem_8 ArtinGaloisNs1714.ArtinGaloisNs688 ArtinGaloisNs1714.SchemesCurvesNs494) n (δ + b + 1) ⊤ f
    (q '' {W | OptimalWithin M V W}) (by omega) (by omega) f1 f2 (Set.forall_mem_image.2 witt_subspace_eq_lem_336) fun d p hd hp hR => by
      by_cases ex : ∃ W, OptimalWithin M V W ∧ p < q W
      swap
      · exact ⟨∅, Nat.zero_le _, fun _ h => absurd h (notMem_empty _),
          Set.forall_mem_image.2 fun W h l => absurd ⟨W, h, l⟩ ex⟩
      obtain ⟨W₀, abelianHeightsDef_260, complexAnalyticDef_38⟩ := ex
      obtain ⟨τ, hτ⟩ := abelianHeightsDef_260.1.2.1
      obtain ⟨G, a1, a2, a3⟩ | ⟨V', v1, v2, v3⟩ := coreArithmeticDef_22 fx hM hE (show b + 1 ≤ d by omega) e hp hR hτ (sY _ abelianHeightsDef_260 hτ) complexAnalyticDef_38.le
        (matrix_linear_ne_zero_lem_334 _ abelianHeightsDef_260)
      · exact one G a1 (a2.trans (f2 d)) (by omega) fun W h l => a3 _ W (sY W h) (core_arithmetic_exists_lem_182 W h) (matrix_linear_ne_zero_lem_334 W h) l.le
      by_cases c : ∀ P ∈ 𝒢, rename e P ∈ p
      · obtain ⟨Θ, ⟨⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩, -⟩, ⟨σ, s1, s2⟩, witt_subspace_eq_lem_2272⟩ := core_arithmetic_ne_zero_lem_632 d V' v1 v3
        refine one (rename e Θ) (fun h => s2 ((v2 Θ k linear_recurrence_eq_lem_500).1 h σ s1)) ((totalDegree_rename_le _ _).trans
          (linear_recurrence_eq_lem_500.totalDegree_le.trans linear_recurrence_eq_lem_486)) (by omega) fun W h l => (matrix_linear_ne_zero_lem_334 W h Θ k linear_recurrence_eq_lem_500).2 ?_
        have c1 : W ⊆ V' := artin_galois_subset_of_mvpoly_poly_lem v1.1 h.1.1 fun Q k a b => (matrix_linear_ne_zero_lem_334 W h Q k a).1 (l.le ((v2 Q k a).2 b))
        refine witt_subspace_eq_lem_2272 W h.1 c1 (h.2.2 V' v1 (c1.ssubset_of_ne fun z => l.not_ge (core_arithmetic_le_lem_5160 (core_arithmetic_exists_lem_182 W h) (matrix_linear_ne_zero_lem_334 W h) (z ▸ v2)))
          fun σ s => hV.ge ⟨by obtain ⟨T, -, rfl⟩ := v1.1; exact s.1, fun P a => ?_⟩)
        obtain ⟨⟨k, -, linear_recurrence_eq_lem_500⟩, -⟩ := g1 P a
        exact (v2 P k linear_recurrence_eq_lem_500).1 (c P a) σ s
      · obtain ⟨P, c⟩ := not_forall.1 c
        obtain ⟨a, c⟩ := Classical.not_imp.1 c
        obtain ⟨⟨k, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩, -⟩ := g1 P a
        exact one _ c ((totalDegree_rename_le _ _).trans (linear_recurrence_eq_lem_500.totalDegree_le.trans (le_trans (by omega) (f2 d))))
          (by omega) fun W h _ => (matrix_linear_ne_zero_lem_334 W h P k linear_recurrence_eq_lem_500).2 fun σ s => (hV.le (h.2.1 s)).2 P a
  have eq : ∀ {W W' r}, Sub M W → Sub M W' → ConvexMeasureNs74 (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M) e r W → ConvexMeasureNs74 (matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M) e r W' → W = W' := fun a b c d =>
    (artin_galois_subset_of_mvpoly_poly_lem b.1 a.1 fun Q k h z => (c Q k h).1 ((d Q k h).2 z)).antisymm
      (artin_galois_subset_of_mvpoly_poly_lem a.1 b.1 fun Q k h z => (d Q k h).1 ((c Q k h).2 z))
  have inj : Set.InjOn q {W | OptimalWithin M V W} := fun W h W' h' z => eq h.1 h'.1 (matrix_linear_ne_zero_lem_334 W h) (z ▸ matrix_linear_ne_zero_lem_334 W' h')
  have core_arithmetic_eq_lem_20322 : δ + b + 1 ≤ (fun e => E 1 (f e))^[b + 2] (δ + b + 1) :=
    Function.monotone_iterate_of_id_le (f := fun e => E 1 (f e))
    (fun e => (f2 e).trans (core_arithmetic_le_lem_4468 1 _)) (Nat.zero_le (b + 2)) (δ + b + 1)
  generalize (fun e => E 1 (f e))^[b + 2] (δ + b + 1) = ω at u core_arithmetic_eq_lem_20322 ⊢
  refine ⟨t1.of_finite_image inj, (inj.ncard_image.ge.trans t2).trans u, fun W h => ?_⟩
  obtain ⟨τ, hτ⟩ := h.1.2.1
  obtain ⟨G, a1, -, a3⟩ | ⟨V', v1, v2, v3⟩ := coreArithmeticDef_22 fx hM hE (show b + 1 ≤ ω by omega) e (witt_subspace_eq_lem_336 W h) (ArtinGaloisNs1714.R.artin_galois_prop_of_mvpoly_poly_lem_350
    ((Nat.le_self_pow (by positivity) _).trans u) (matrix_linear_le_lem_2088 _ ⟨W, h, rfl⟩)) hτ (sY W h hτ) le_rfl (matrix_linear_ne_zero_lem_334 W h)
  · exact absurd (a3 _ W (sY W h) (core_arithmetic_exists_lem_182 W h) (matrix_linear_ne_zero_lem_334 W h) le_rfl) a1
  · obtain rfl := eq h.1 v1 (matrix_linear_ne_zero_lem_334 W h) v2
    exact v3

end CoreArithmeticNs1418.U.ArtinGaloisNs3128
