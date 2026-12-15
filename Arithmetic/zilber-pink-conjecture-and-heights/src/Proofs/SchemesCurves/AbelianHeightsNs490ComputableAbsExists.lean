import Proofs.CoreArithmetic.CoreArithmeticNs3984MatrixEq252
import Proofs.MatrixLinear.BMatrixSumEq
import Proofs.MatrixLinear.CoreArithmeticNs2402PolynomialRingsExists
import Proofs.ArtinGalois.CoreArithmeticNs1968MatrixLinearNs1736
import Proofs.MatrixLinear.LMatrixLinearMemPart3

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1968.AbelianHeightsNs490
open Matrix PureShimura.CoreArithmeticNs1734 PureShimura.CoreArithmeticNs1734.CoreArithmeticNs3984 PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2402 PureShimura.CoreArithmeticNs1734.K Filter
open PureShimura.CoreArithmeticNs1734.A hiding core_arithmetic_le_lem_4040
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem)
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {n p d : ℕ} {α : CoreArithmeticNs1920 D.n ℚ}

theorem computable_abs_exists_lem {A B : CoreArithmeticNs1920 n ℚ} (h : ∀ a, B *ᵥ a = 0 → A *ᵥ a = 0) : ∃ X, A = X * B := by
  obtain ⟨s, hs⟩ := B.mulVecLin.rangeRestrict.exists_rightInverse_of_surjective B.mulVecLin.range_rangeRestrict
  obtain ⟨g, hg⟩ := s.exists_extend
  refine ⟨A * LinearMap.toMatrix' g, mulVec_injective (funext fun v => ?_)⟩
  rw [← mulVec_mulVec, ← mulVec_mulVec, LinearMap.toMatrix'_mulVec, ← sub_eq_zero, ← mulVec_sub]
  refine h _ ?_
  rw [mulVec_sub, sub_eq_zero]
  exact ((congrArg (B *ᵥ ·) (LinearMap.congr_fun hg ⟨_, v, rfl⟩)).trans (congrArg Subtype.val (LinearMap.congr_fun hs ⟨_, v, rfl⟩))).symm
theorem matrix_eq_lem_2652 {R : Type} [CommRing R] (φ : ℚ →+* R) {X θ : CoreArithmeticNs1920 n ℚ} (h : θ ∈ Algebra.adjoin ℚ {X}) {M : CoreArithmeticNs1920 n R}
    (c : Commute M (φ.mapMatrix X)) : Commute M (φ.mapMatrix θ) := by
  induction h using Algebra.adjoin_induction with
  | mem _ h => exact h ▸ c
  | algebraMap q => exact (show φ.mapMatrix (algebraMap ℚ (CoreArithmeticNs1920 n ℚ) q) = scalar (Fin n) (φ q) from diagonal_map (map_zero φ)) ▸
      (scalar_commute _ (Commute.all _) M).symm
  | add _ _ _ _ a b => rw [map_add]; exact a.add_right b
  | mul _ _ _ _ a b => rw [map_mul]; exact a.mul_right b
theorem abs_eq_lem_482 (h : ArtinGaloisNs3002 D D d α) (m : ℕ) : ArtinGaloisNs3002 D D (d ^ m) (α ^ m) := by
  induction m with
  | zero => simpa using complex_analytic_ne_zero_lem_18
  | succ m ih => rw [pow_succ, pow_succ]; exact complex_analytic_prop_lem_10 ih h
theorem mvpoly_poly_eq_lem_294 {s : PolynomialRingsNs1658} {E : MatrixLinearNs718 s D} {y} : PolynomialRingsNs8 s E 0 y ↔ y ∈ D.X ∧ CoreArithmeticNs3762.Frame s.s y E := by
  rw [PolynomialRingsNs8, neg_zero, show ex s.H (0 : IsPolynomialRingsEqPred490 s.s.N ℂ) = 1 by simp [ex, L.sum_eq_zero_lem_176], Matrix.one_mul]
section
variable [Fact p.Prime] {e : ConvexMeasureNs1330 D C p} {P : ArtinGaloisNs1088 e} {b : CoreArithmeticNs1920 e.s.N e.K} {γ : CoreArithmeticNs1920 D.n (PolynomialRingsNs402 p)}
theorem schemes_curves_eq_lem_3464 {c x k} (u : ArtinGaloisNs1958 P c x k) (g : CoreArithmeticNs1920 e.s.N ℂ) : ArtinGaloisNs1958 (⟨P.y, P.a, g * P.E⟩ : ArtinGaloisNs1088 e) c x (g * k) :=
  let ⟨_, _, _, ⟨d, c, α, w, a, b, f⟩, k, o⟩ := schemes_curves_exists_lem_172 u
  matrix_linear_exists_lem_586 u.1 ⟨d, c, α, w, a, b, by rw [← f]; simp only [Matrix.mul_assoc]⟩ k o
theorem polynomial_rings_eq_lem_464 (E : SchemesCurvesNs264 e) (h : ComplexAnalyticNs18 P b γ) : SchemesCurvesNs922 P 1 ∧ CoreArithmeticNs3162 3 1 P P.y P.E := by
  obtain ⟨a, ⟨h, m, -, f, -, c, x, u, -⟩, -⟩ := h
  obtain ⟨j, mvpolyPolyDef_950, rfl⟩ := E.convexMeasureDef_860.1 m
  exact ⟨⟨isUnit_one, c, _, j.map e.ι, (polynomial_rings_prop_lem_392 (E.polynomial_rings_eq_lem_90 (.id _) mvpolyPolyDef_950).1 _).1, fun i k l => Subtype.ext (congrArg Subtype.val (f i k l) :),
    by rwa [one_mul]⟩, core_arithmetic_mem_lem_1244, 1, core_arithmetic_mem_lem_1244, by rw [one_mul, ← a]; exact matrix_eq_lem_1000⟩
end
variable (ty : IsPolynomialRingsEqPred130) (nat : IsMatrixExistsPred180) (artinGaloisDef_1108 : CoreArithmeticNs1694) (fb : IsFinrankExistsPred178) (artinGaloisDef_260 : MatrixLinearNs1452.IsArtinGaloisExistsPred448) (coeff_nat_deg_sum_iff_lem : IsNcardAbsExistsPred22) (red : CoreArithmeticNs1734.IsArtinGaloisExistsPred504)

include ty nat artinGaloisDef_1108 fb artinGaloisDef_260 coeff_nat_deg_sum_iff_lem red in
theorem complex_analytic_mem_lem_36 (matrix_linear_exists_lem_366 : IsPrimeCoprimeIffPred) (sum_eq_lem_2258 : IsCoprimeMemPred4) (rat : MvpolyPolyAnalyticStruct4) (pos : MatrixStruct18) : IsArtinGaloisIffPred20 := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := mvpolyPolyDef_862 ty nat artinGaloisDef_1108 fb artinGaloisDef_260 coeff_nat_deg_sum_iff_lem red D C g s
  obtain ⟨c, cp, h2⟩ := sum_eq_lem_2258 D C g s
  obtain ⟨matrix_linear_eq_lem_12938, -, h3⟩ := rat D C g s
  obtain ⟨combinatoricsGraphDef_634, -, h4⟩ := pos D C g s
  refine ⟨c1 + c + matrix_linear_eq_lem_12938 + combinatoricsGraphDef_634, by omega, fun p _ e q l P b γ η j t bs pp hd fx a => ?_⟩
  have E := h1 p e q (by omega)
  obtain ⟨-, r1, r2⟩ := h3 p e q (by omega) P b γ bs
  have f := ((h4 p e q (by omega)).2.2 P 1 (polynomial_rings_eq_lem_464 E bs).1).1 _ _ _ _ (polynomial_rings_eq_lem_464 E bs).2
  rw [inv_one, Matrix.one_mul, mvpoly_poly_eq_lem_294] at f
  obtain ⟨θ, N, cN, hk, adj, ker⟩ := matrix_linear_exists_lem_366 D p combinatorics_graph_prop_lem_2 P.y f.1 t hd
  have gi := matrix_eq_lem_2774 (p := p) θ c ▸ ((h2 p e q (by omega)).2 _ (prime_mem_lem_40 hk)).2
  replace hk := abs_eq_lem_482 hk c
  replace adj := pow_mem adj c
  obtain ⟨X, hX⟩ := computable_abs_exists_lem (A := θ ^ c - 1) fun a h => by rw [sub_mulVec, (ker c cp a).2 h, one_mulVec, sub_self]
  obtain ⟨Y, hY⟩ := computable_abs_exists_lem (B := θ ^ c - 1) fun a h => (ker c cp a).1 (by rwa [sub_mulVec, one_mulVec, sub_eq_zero] at h)
  generalize θ ^ c = θ at *
  have ty : mvpoly_poly_eq_lem_4 θ P.y = P.y := by
    have := congrArg ((Rat.castHom ℝ).mapMatrix · *ᵥ P.y) hX
    rwa [map_mul, map_sub, map_one, sub_mulVec, one_mulVec, ← mulVec_mulVec, show (Rat.castHom ℝ).mapMatrix (ad D.L ℚ (submoduleDef_248 t)) = _ from
      (L.matrix_eq_lem_2154 _).symm, L.matrix_eq_lem_1910, show ad D.L ℝ P.y *ᵥ _ = 0 from hd, neg_zero, mulVec_zero, sub_eq_zero] at this
  have ac : (Rat.castHom ℂ).mapMatrix (ad D.L ℚ (submoduleDef_248 t)) = ad D.L ℂ fun i => (t i : ℂ) :=
    (B.matrix_sum_eq_lem_132 _ _).trans (congrArg _ (funext fun _ => Rat.cast_intCast _))
  obtain ⟨S, s1, s2, -⟩ := B.SchemesCurvesStruct118 (L.det_ne_zero_lem_14 D.mem) e.hH.1.matrix_linear_mem_lem_2370 f.2.1 (e.hH.2.1 ▸ f.2.2.1)
  have witt_subspace_eq_lem_2272 : S * P.E * coeff_deg_sum_mem_lem θ = coeff_deg_sum_mem_lem θ * (S * P.E) := matrix_eq_lem_2652 (Rat.castHom ℂ) adj (by
    rw [ac, Commute, SemiconjBy, ← Matrix.mul_assoc, s2, Matrix.mul_assoc, Matrix.mul_assoc, f.2.2.1, e.hH.2.1])
  replace hX := congrArg (Rat.castHom ℂ).mapMatrix hX
  replace hY := congrArg (Rat.castHom ℂ).mapMatrix hY
  rw [map_mul, map_sub, map_one, ac] at hX hY
  change _ = _ * (coeff_deg_sum_mem_lem θ - 1) at hY
  have key : ∀ a, ad e.H.L ℂ (P.E *ᵥ fun i => (t i : ℂ)) *ᵥ a = 0 ↔ (P.E * coeff_deg_sum_mem_lem θ * S) *ᵥ a = a := fun a => ⟨fun h => by
    rw [show coeff_deg_sum_mem_lem θ = _ from eq_add_of_sub_eq hX, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, s1, Matrix.mul_assoc, Matrix.mul_assoc, s2]
    simp only [add_mulVec, ← mulVec_mulVec, h, mulVec_zero, zero_add, one_mulVec], fun h => by
    have : coeff_deg_sum_mem_lem θ *ᵥ S *ᵥ a = S *ᵥ a := by
      conv_rhs => rw [← h, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, witt_subspace_eq_lem_2272, Matrix.mul_assoc, Matrix.mul_assoc, s1,
        Matrix.mul_one, ← mulVec_mulVec]
    rw [← Matrix.one_mul (ad _ _ _), ← s1, Matrix.mul_assoc, ← s2, hY]
    simp only [← mulVec_mulVec, sub_mulVec, one_mulVec]
    rw [this, sub_self, mulVec_zero, mulVec_zero]⟩
  obtain ⟨h, -, hu, -, -, c₀, x, u, -⟩ := bs.2.1
  have q : CoreArithmeticNs1734.Eq (⟨P.y, P.a, P.E * coeff_deg_sum_mem_lem θ * S * P.E⟩ : ArtinGaloisNs1088 e) (P.core_arithmetic_eq_lem_134 (matrix_linear_prop_lem_860 p θ)) := ⟨_, cN.pow_left c, θ, hk, ty.symm, by
    change P.a * _ = _ * P.a
    rw [bs.1, mul_one, one_mul], by
    change P.E * _ = P.E * coeff_deg_sum_mem_lem θ * S * P.E
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← witt_subspace_eq_lem_2272, ← Matrix.mul_assoc, ← Matrix.mul_assoc, s1, Matrix.one_mul]⟩
  obtain ⟨j', st⟩ := r2 _ gi (let ⟨_, _, _, w, k, o⟩ := schemes_curves_exists_lem_172 u
    artin_galois_eq_of_prime_lem_52 (ideal_le_lem_80 (Q := ⟨P.y, P.a, P.E * coeff_deg_sum_mem_lem θ * S * P.E⟩) (coprime_eq_lem_38 w) (coprime_eq_lem_38 w :) k (MatrixLinearNs1918.core_arithmetic_eq_lem_114 (matrix_linear_eq_lem_3546 o))) q)
  have z := E.artin_galois_eq_lem_4584 st.2.2 (matrix_linear_iff_lem_538 (schemes_curves_eq_lem_3464 u _) q) (CoreArithmeticNs3984.core_arithmetic_eq_lem_9490 u j') (.core_arithmetic_eq_lem_114 E.v (E.K ⊤) (IsAnalyticLtPred u.1) _)
  rw [map_one, mul_one] at z
  have cm : coreArithmeticDef_926 e j * coreArithmeticDef_926 e j' = coreArithmeticDef_926 e j' * coreArithmeticDef_926 e j := by
    rw [← map_mul, ← map_mul, ((r1 _ _ ((r1 η j pp.1).1 _ _ st).1).1 _ _ ((r1 _ _ st).1 _ _ pp.1).1).2.1 (matrix_eq_lem_2652 (coeff_sum_mem_lem_80 p) adj (by
      have := ((h2 p e ‹_› (by omega)).2 _ (schemes_curves_lt_lem_22 pp.1.1)).1.2 (coreArithmeticDef_2748 p (submoduleDef_248 t))
      rwa [fx, show ad D.L (PolynomialRingsNs402 p) (coreArithmeticDef_2748 p (submoduleDef_248 t)) = _ from (B.matrix_sum_eq_lem_132 (coeff_sum_mem_lem_80 p) _).symm] at this))]
  rw [key, key, (hu.map (coreArithmeticDef_926 e)).mul_right_cancel z, mulVec_mulVec, show _ * e.C j = _ from cm.symm, ← mulVec_mulVec]
  exact (mulVec_injective_iff_isUnit.2 ((E.polynomial_rings_eq_lem_90 e.W.subtype pp.1.2.1).1.1.1.map (coreArithmeticDef_926 e))).eq_iff.symm

open TensorProduct in
theorem fin {R : Type} [CommRing R] (S : Subring R) (h : S.subtype.Etale) (x₀ : R →+* ℂ) : {x : R →+* ℂ | ∀ s ∈ S, x s = x₀ s}.Finite := by
  letI := (x₀.comp S.subtype).toAlgebra
  have : Algebra.Etale S R := RingHom.etale_algebraMap.1 h
  have := Algebra.FormallyUnramified.finite_of_free ℂ (ℂ ⊗[S] R)
  exact Finite.of_injective (fun x => Algebra.TensorProduct.lift (AlgHom.id ℂ ℂ) (⟨x.1, fun s => x.2 s s.2⟩ : R →ₐ[S] ℂ) fun _ _ => .all _ _)
    fun x y e => Subtype.ext (RingHom.ext fun r => by
      have := DFunLike.congr_fun e (1 ⊗ₜ r)
      simp only [Algebra.TensorProduct.lift_tmul, map_one, one_mul] at this
      exact this)
open MvPolynomial NumberField in
theorem gen (fib : Top.MvpolyPolyIdealStruct148) {s K N} (g : CoreArithmeticNs3762.MatrixDetStruct4 C s K N) [FiniteDimensional ℚ K] {ζ : ℂ} (z : IsAlgebraic ℚ ζ) :
    ∃ (n c : ℕ) (r : Fin n → g.R), (∀ S : Subring g.R, (∀ i, r i ∈ S) → ∀ a, a ∈ S) ∧ ∀ x y E k η, g.ArtinGaloisNs2186 x y E → C.ArtinGaloisNs846 k y →
      C.PolynomialRingsNs56 k y η → ∃ k' : H.AlgClosureLoc10, k ≤ k' ∧ FiniteDimensional ℚ k' ∧ Module.finrank ℚ k' ≤ c * Module.finrank ℚ k ∧
        ∀ i : Option _, i.elim ζ (x ∘ r) ∈ k' ∧ ArtinGaloisNs2100 (c * (η + 1)) (i.elim ζ (x ∘ r)) := by
  have : NumberField K := {}
  obtain ⟨n, φ, hφ⟩ := (Algebra.FiniteType.iff_quotient_mvPolynomial'' (R := ℤ) (S := g.R)).1 (RingHom.finiteType_algebraMap.1
    (RingHom.ext_int _ (algebraMap ℤ g.R) ▸ (RingHom.FiniteType.of_finitePresentation g.measurableDef_2.finitePresentation).comp
      ((RingHom.finiteType_algebraMap (A := 𝓞 K).2 inferInstance).comp (RingHom.finiteType_algebraMap (A := ℤ).2 inferInstance))))
  have mvpolyPolySuppDef_90 : ∀ S : Subring g.R, (∀ i, φ (X i) ∈ S) → ∀ a, a ∈ S := fun S h a => by
    obtain ⟨a, rfl⟩ := hφ a
    induction a using MvPolynomial.induction_on with
    | C a => simp
    | add _ _ a b => exact map_add φ _ _ ▸ add_mem a b
    | mul_X _ i a => exact map_mul φ _ _ ▸ mul_mem a (h i)
  obtain ⟨r, mvpolyPolySuppDef_90⟩ : ∃ r : Fin n → g.R, ∀ S : Subring g.R, (∀ i, r i ∈ S) → ∀ a, a ∈ S := ⟨_, mvpolyPolySuppDef_90⟩
  let ι : 𝓞 K →+* ℂ := K.val.toRingHom.comp (algebraMap _ K)
  obtain ⟨c, h⟩ := fib _ _ {F | (∀ μ, IsAlgebraic ℚ (F.coeff μ)) ∧ ∀ x : g.R →+* ℂ, x.comp g.o = ι →
      eval (Sum.elim (x ∘ g.f) fun i : Option _ => i.elim ζ (x ∘ r)) F = 0} (fun _ h => h.1) fun p => by
    have IsSubmoduleMatrixMatrixIffPred : ∀ q, (∀ F : MvPolynomial _ ℂ, (∀ μ, IsAlgebraic ℚ (F.coeff μ)) ∧ (∀ x : g.R →+* ℂ, x.comp g.o = ι →
        eval (Sum.elim (x ∘ g.f) fun i : Option _ => i.elim ζ (x ∘ r)) F = 0) → eval (Sum.elim p q) F = 0) →
        ∃ x : g.R →+* ℂ, (x.comp g.o = ι ∧ x ∘ g.f = p) ∧ (fun i : Option _ => i.elim ζ (x ∘ r)) = q := fun q h => by
      have ev : ∀ p q P, eval (Sum.elim p q) (map ι (rename (Sum.map id some) P)) =
          eval₂Hom ι (Sum.elim p (q ∘ some) : Fin (C.r 3) ⊕ Fin n → ℂ) P := fun p q P => by
        rw [eval_map, eval₂_rename, Sum.elim_comp_map]; rfl
      obtain ⟨x, hx⟩ := SchemesCurvesNs744.computable_abs_exists_lem (eval₂Hom g.o (Sum.elim g.f r)) (mvpolyPolySuppDef_90 (RingHom.range _) fun i => ⟨X (.inr i), eval₂Hom_X' _ _ _⟩)
        (eval₂Hom ι (Sum.elim p (q ∘ some))) fun P e => ev p q P ▸ h _ ⟨fun μ => coeff_map ι _ μ ▸
          (Algebra.IsAlgebraic.isAlgebraic _).algHom K.val, fun x u => by
            have := congrArg x e
            rw [map_eval₂Hom, u, map_zero, show (fun i => x (Sum.elim g.f r i)) = _ from Sum.comp_elim x g.f r] at this
            exact (ev _ _ P).trans this⟩
      refine ⟨x, ⟨RingHom.ext fun a => by simpa using hx (.C a), funext fun i => by simpa using hx (X (.inl i))⟩, funext fun i => ?_⟩
      cases i with
      | some i => simpa using hx (X (.inr i))
      | none =>
        have := h (map (algebraicClosure ℚ ℂ).val.toRingHom (.C ⟨ζ, mem_algebraicClosure_iff.2 z⟩ - X (.inr none)))
          ⟨fun μ => by rw [coeff_map]; exact mem_algebraicClosure_iff.1 (Subtype.property _), fun x _ => by simp⟩
        simpa [sub_eq_zero] using this
    refine (Set.Finite.subset (Set.Finite.image _ (?_ : {x : g.R →+* ℂ | x.comp g.o = ι ∧ x ∘ g.f = p}.Finite)) IsSubmoduleMatrixMatrixIffPred).countable
    obtain e | ⟨x₀, a, b⟩ := Set.eq_empty_or_nonempty {x : g.R →+* ℂ | x.comp g.o = ι ∧ x ∘ g.f = p}
    · exact Set.finite_empty.subset e.le
    obtain ⟨u, u1, core_arithmetic_eq_lem_20322⟩ := g.eta
    refine (fin _ core_arithmetic_eq_lem_20322 x₀).subset fun x m => ?_
    have l : Set.range g.o ∪ Set.range g.f ⊆ x.eqLocus x₀ := Set.union_subset (Set.range_subset_iff.2
      (DFunLike.congr_fun (m.1.trans a.symm))) (Set.range_subset_iff.2 (congrFun (m.2.trans b.symm)))
    exact Subring.closure_le (t := x.eqLocus x₀).2 (Set.insert_subset ((map_units_inv x u).trans
      ((congrArg _ (Subring.closure_le.2 l u1)).trans (map_units_inv x₀ u).symm)) l)
  refine ⟨n, c, r, mvpolyPolySuppDef_90, fun x y E k η o i ⟨val_fld_3528, s, s0, hs⟩ => ?_⟩
  obtain ⟨m, -, f, -⟩ := g.fr x y E o
  obtain ⟨k', s', a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056⟩ := h (x ∘ g.f) _ k (s * C.θ 3 y g.i) η (fun F h => h.2 x (RingHom.ext ((g.all x).1 ⟨y, E, o⟩))) i.2.1
    (mul_ne_zero s0 fun e => (C.base 3 three_pos dvd_rfl).1.model.ne y m (funext fun j => by rw [← f, e, mul_zero]; rfl)) val_fld_3528
    (Option.forall.2 ⟨by simpa using hs _, fun j => by
      rw [show s * C.θ 3 y g.i * (some j).elim 1 (x ∘ g.f) = s * C.θ 3 y j from (mul_assoc _ _ _).trans
        (congrArg _ ((mul_comm _ _).trans (f j)))]
      exact hs j⟩)
  have b := polynomial_rings_le_lem_1056 none
  rw [Option.elim_none, mul_one] at b
  exact ⟨k', a1, a2, a3, fun j => ⟨inv_mul_cancel_left₀ polynomial_rings_le_lem_1128 (j.elim ζ (x ∘ r)) ▸ mul_mem (inv_mem b.1) (polynomial_rings_le_lem_1056 (some j)).1, s', polynomial_rings_le_lem_1128, b.2,
    (polynomial_rings_le_lem_1056 (some j)).2⟩⟩

end PureShimura.CoreArithmeticNs1968.AbelianHeightsNs490
