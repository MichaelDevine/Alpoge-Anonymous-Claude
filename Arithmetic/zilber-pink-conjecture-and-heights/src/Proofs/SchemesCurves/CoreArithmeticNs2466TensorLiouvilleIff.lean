import Proofs.SchemesCurves.ArtinGaloisNs1838AbelianHeights230
import Proofs.WittSubspace.CoreArithmeticNs3984WittSubspaceEq
import Proofs.CoreArithmetic.CoreArithmeticNs2402PolynomialRingsMvpoly
import Proofs.CoreArithmetic.MatrixLinearNs1352MatrixEqZero
set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1838.CoreArithmeticNs2466
open Matrix CoreArithmeticNs1734 CoreArithmeticNs1734.CoreArithmeticNs2402 TensorProduct
open Lie (MatrixLinearNs34)
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
open Ideal (mem_span_singleton)
open Ideal.Quotient (mk)
variable {p : ℕ} {R S A B W : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing W] {m : ℕ} {U V V' : SchemesCurvesNs794 p W m}

theorem tensor_liouville_iff_lem_72 {a b : A} : mk (polynomial_rings_eq_lem_4420 p A) a = mk (polynomial_rings_eq_lem_4420 p A) b ↔ (p : A) ∣ a - b := Ideal.Quotient.eq.trans mem_span_singleton
abbrev injDef_100 (f : A →+* B) : A ⧸ polynomial_rings_eq_lem_4420 p A →+* B ⧸ polynomial_rings_eq_lem_4420 p B := Ideal.quotientMap _ f (PureShimura.SchemesCurvesNs588.matrix_linear_le_lem f)
theorem core_arithmetic_eq_lem_1748 (i : A →+* B) (h : Function.Injective i) (F : S →+* B) (k : ∀ v, F v ∈ i.range) : ∃ g : S →+* A, i.comp g = F :=
  let e := RingEquiv.ofBijective i.rangeRestrict ⟨fun _ _ c => h (congrArg Subtype.val c), i.rangeRestrict_surjective⟩
  ⟨e.symm.toRingHom.comp (F.codRestrict _ k), RingHom.ext fun v => congrArg Subtype.val (e.apply_symm_apply ⟨F v, k v⟩)⟩
theorem computable_abs_exists_lem {β : A →+* B} (s : IsSaturated p β) (F : S →+* B ⧸ polynomial_rings_eq_lem_4420 p B) (k : ∀ v, ∃ a, F v = mk _ (β a)) :
    ∃ g : S →+* A ⧸ polynomial_rings_eq_lem_4420 p A, (injDef_100 β).comp g = F :=
  core_arithmetic_eq_lem_1748 _ (Ideal.quotientMap_injective' (f := β) (I := polynomial_rings_eq_lem_4420 p B) (J := polynomial_rings_eq_lem_4420 p A) fun a h => mem_span_singleton.2 (s a (mem_span_singleton.1 h))) F fun v =>
    (k v).elim fun a e => ⟨mk _ a, e.symm⟩
theorem schemes_curves_prop_of_surj_lem_10 {i : A →+* B} {f : A ⧸ polynomial_rings_eq_lem_4420 p A →+* S} {q : B →+* S} (h : f.Etale) (s : Function.Surjective q)
    (k : RingHom.ker q = polynomial_rings_eq_lem_4420 p B) (e : q.comp i = f.comp (mk _)) : SchemesCurvesNs418 p i := by
  let ε := (Ideal.quotEquivOfEq k.symm).trans (RingHom.quotientKerEquivOfSurjective s)
  exact ⟨ε.symm.toRingHom.comp f, RingHom.Etale.respectsIso.1 f ε.symm h, RingHom.ext fun a =>
    ε.symm_apply_eq.2 (DFunLike.congr_fun e a).symm⟩
theorem ideal_prime_inj_le_lem [IsDomain A] [Nontrivial B] {f : A →+* B} (h : f.Etale) : Function.Injective f := by
  algebraize [f]
  exact FaithfulSMul.algebraMap_injective A B
theorem schemes_curves_eq_of_ideal_prime_lem_10 [IsDomain B] {f : A →+* B} (h : f.Etale) {Q : Ideal B} [Q.IsPrime] (e : Q.comap f ≤ RingHom.ker f) : Q = ⊥ := by
  algebraize [f]
  exact (Algebra.QuasiFinite.eq_of_le_of_under_eq (R := A) ⊥ Q bot_le (le_antisymm (Ideal.comap_mono bot_le) e)).symm
theorem sum_le_of_card_lem_18 {ι : Type*} [Finite ι] (d : U.AbelianHeightsNs490) {𝒪} (h : U.CoreArithmeticNs3878 𝒪) (T : ι → Set (U.S →+* W)) (k : ∀ z ∈ U.CoreArithmeticStepNs2, z ∈ 𝒪 → ∃ i, z ∈ T i) :
    ∃ i, U.CoreArithmeticNs3878 (T i) := by
  cases nonempty_fintype ι
  by_contra n
  simp only [not_exists, SchemesCurvesNs794.CoreArithmeticNs3878, not_forall] at n
  choose f a b using n
  obtain ⟨i, -, c⟩ := (Ideal.IsPrime.prod_mem_iff (hp := d)).1 (mem_span_singleton.2 (h (∏ i, f i) fun z s o => by
    obtain ⟨i, t⟩ := k z s o
    exact (a i z s t).trans (map_dvd z (Finset.dvd_prod_of_mem f (Finset.mem_univ i)))))
  exact b i (mem_span_singleton.1 c)
theorem ideal_abs_exists_lem_38 (d : U.AbelianHeightsNs490) {𝒪} (h : U.CoreArithmeticNs3878 𝒪) : ∃ z ∈ U.CoreArithmeticStepNs2, z ∈ 𝒪 := by
  by_contra n
  exact d.ne_top ((Ideal.eq_top_iff_one _).2 (mem_span_singleton.2 (h 1 fun z a b => absurd ⟨z, a, b⟩ n)))
theorem abs_mem_lem_92 {π 𝒪} (a : MatrixLinearNs2814 U V π) (s : IsSaturated p π) (h : V.CoreArithmeticNs3878 {z | z.comp π ∈ 𝒪}) : U.CoreArithmeticNs3878 𝒪 :=
  fun f u => s f (h _ fun z b c => u (z.comp π) ((a.combinatoricsGraphDef_306 z).trans b) c)
variable (w : SchemesCurvesNs410 p W)
include w
theorem ideal_prime_abs_mem_lem (d : U.AbelianHeightsNs490) {𝒪} (h : U.CoreArithmeticNs3878 𝒪) {f} (n : ¬ (p : U.S) ∣ f) : U.CoreArithmeticNs3878 {z | z ∈ 𝒪 ∧ IsUnit (z f)} := fun g u =>
  mem_span_singleton.1 ((d.mem_or_mem (mem_span_singleton.2 (h (f * g) fun z s o => by
    rw [map_mul]
    by_cases c : (p : W) ∣ z f
    exacts [c.mul_right _, (u z s ⟨o, schemes_curves_eq_lem_502 w.2.1 w.2.2.1 c⟩).mul_left _]))).resolve_left fun c => n (mem_span_singleton.1 c))
theorem core_arithmetic_eq_lem_236 (sum_eq_lem_1098 : IsAbsSumLePred38) (h : U.S) {P : Ideal U.S} (q : P.IsPrime) (n : h ∉ P) (polynomial_rings_eq_lem_3520 : (p : U.S) ∈ P) (k : ∀ a ∈ P, (p : U.S) ∣ h * a) :
    ∃ (V : SchemesCurvesNs794 p W m) (π : _), MatrixLinearNs2814 U V π ∧ V.AbelianHeightsNs490 ∧ IsUnit (π h) ∧ ∀ (T : Type) [CommRing T] (u : U.S →+* T), IsAdicComplete (polynomial_rings_eq_lem_4420 p T) T →
      IsUnit (u h) → ∃ z : V.S →+* T, z.comp π = u := by
  obtain ⟨V, π, h1, h2, h3, h4, h5⟩ := (sum_eq_lem_1098 p W m U w).2.2.2.2.1 h
  have i : ∀ a, (p : V.S) ∣ π a → a ∈ P := fun a c => (h4 a c).elim fun k c =>
    (q.mem_or_mem (P.mem_of_dvd c polynomial_rings_eq_lem_3520)).resolve_left fun u => n (q.mem_of_pow_mem _ u)
  have j : ∀ a b k, (p : V.S) ∣ π h ^ k * b - π a → a ∈ P → b ∈ polynomial_rings_eq_lem_4420 p V.S := fun a b l c u => mem_span_singleton.2
    ((h2.pow l).dvd_mul_left.1 ((dvd_sub_left (h2.dvd_mul_left.1 (map_mul π h a ▸ schemes_curves_dvd_lem_12 π (k a u)))).1 c))
  refine ⟨V, π, h1, ⟨fun t => q.ne_top ((Ideal.eq_top_iff_one _).2 (i 1 (mem_span_singleton.1 (t.ge trivial)))), fun {a b} c => ?_⟩, h2,
    fun T _ u c t => (h5 T u c t).exists⟩
  obtain ⟨a', k, ha⟩ := h3 a
  obtain ⟨b', l, hb⟩ := h3 b
  refine (q.mem_or_mem (i (a' * b') ?_)).imp (j _ _ _ ha) (j _ _ _ hb)
  convert dvd_sub (dvd_sub ((mem_span_singleton.1 c).mul_left (π h ^ k * π h ^ l)) (ha.mul_right (π h ^ l * b))) (hb.mul_left (π a')) using 1
  rw [map_mul]; ring
theorem schemes_curves_eq_lem_1604 (sum_eq_lem_1098 : IsAbsSumLePred38) (U : SchemesCurvesNs794 p W m) : ∃ (n : ℕ) (ε : Fin n → U.S) (V : Fin n → SchemesCurvesNs794 p W m) (π : ∀ i, U.S →+* (V i).S),
    (∀ (A : Type) [CommRing A] (z : U.S →+* A), MatrixLinearNs1720 p A → (polynomial_rings_eq_lem_4420 p A).IsMaximal → ∃ i, IsUnit (z (ε i))) ∧ ∀ i, MatrixLinearNs2814 U (V i) (π i) ∧ (V i).AbelianHeightsNs490 ∧ ∀ (T : Type) [CommRing T] (u : U.S →+* T),
      IsAdicComplete (polynomial_rings_eq_lem_4420 p T) T → IsUnit (u (ε i)) → ∃ z : (V i).S →+* T, z.comp (π i) = u := by
  obtain ⟨n, ε, o, pr⟩ := (sum_eq_lem_1098 p W m U w).2.2.2.2.2
  choose V π a b _ c using fun i => core_arithmetic_eq_lem_236 w sum_eq_lem_1098 (ε i) (pr i) (fun u => (pr i).ne_top (Ideal.eq_top_of_isUnit_mem _
    (add_mem (Ideal.subset_span (.inr rfl)) u) (by rw [sub_add_cancel]; exact isUnit_one))) (Ideal.subset_span (by simp)) fun a u => by
      obtain ⟨x, y, rfl⟩ := Ideal.mem_span_pair.1 u
      exact ⟨ε i * x, by linear_combination (-y) * (o.idem i).eq⟩
  refine ⟨n, ε, V, π, fun A _ z q r => ?_, fun i => ⟨a i, b i, c i⟩⟩
  by_contra k
  refine r.ne_top ((Ideal.eq_top_iff_one _).2 (mem_span_singleton.2 ?_))
  rw [← map_one z, ← o.complete, map_sum]
  exact Finset.dvd_sum fun i _ => by_contra fun t => k ⟨i, schemes_curves_eq_lem_502 q r t⟩
theorem schemes_curves_eq_lem_826 (sum_eq_lem_1098 : IsDetNeZeroPred8) (d : U.AbelianHeightsNs490) {z θ} (s : z ∈ U.CoreArithmeticStepNs2) (h : U.WittSubspaceNs304 z θ) : IsSaturated p θ := fun r c => by
  obtain ⟨t, a, b⟩ := (sum_eq_lem_1098 p W m U w z s).2 θ h r 0 (Ideal.span_mono (by simp) (mem_span_singleton.2 c))
  rw [Ideal.span_pair_comm, Ideal.span_insert_zero] at b
  exact mem_span_singleton.1 ((d.mem_or_mem b).resolve_left fun u =>
    w.2.2.1.ne_top (Ideal.eq_top_of_isUnit_mem _ (PureShimura.SchemesCurvesNs588.matrix_linear_le_lem z u) a))
theorem matrix_linear_eq_of_lin_indep_nat_deg_lem_2 (complexAnalyticDef_134 : IsMatrixPrimeNormExistsPred4) (sum_eq_lem_1098 : IsMvpolyPolyDetExistsPred6) {ι : Type} (V : ι → SchemesCurvesNs794 p W m) (π : ∀ i, U.S →+* (V i).S) (h : ∀ i, MatrixLinearNs2814 U (V i) (π i)) (s : Finset ι) :
    ∃ (T : SchemesCurvesNs794 p W m) (τ : U.S →+* T.S) (ρ : ∀ i ∈ s, (V i).S →+* T.S), MatrixLinearNs2814 U T τ ∧ (∀ i a, (ρ i a).comp (π i) = τ) ∧
      ∀ (A : Type) [CommRing A] (u : U.S →+* A) (v : ∀ i, (V i).S →+* A), IsAdicComplete (polynomial_rings_eq_lem_4420 p A) A → (∀ i, (v i).comp (π i) = u) →
        ∃ z : T.S →+* A, z.comp τ = u ∧ ∀ i a, z.comp (ρ i a) = v i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨U, .id _, fun _ a => absurd a (by simp), MatrixLinearNs2814.polynomial_rings_eq_lem_6, by simp, fun A _ u _ _ _ => ⟨u, rfl, by simp⟩⟩
  | insert j s n ih =>
    obtain ⟨T, τ, ρ, a, b, c⟩ := ih
    obtain ⟨T', α, β, d, -, e, f⟩ := card_prod_le_lem_40 w complexAnalyticDef_134 sum_eq_lem_1098 a (h j)
    have : ∀ i ∈ insert j s, ∃ r : (V i).S →+* T'.S, r.comp (π i) = α.comp τ ∧ ∀ (A : Type) [CommRing A] (v : ∀ i, (V i).S →+* A)
        (z : T'.S →+* A), (∀ i a, (z.comp α).comp (ρ i a) = v i) → z.comp β = v j → z.comp r = v i := fun i k => by
      rcases Finset.mem_insert.1 k with rfl | k
      exacts [⟨β, e, fun _ _ _ _ _ t => t⟩, ⟨α.comp (ρ i k), by rw [RingHom.comp_assoc, b], fun _ _ _ _ t _ => t i k⟩]
    choose r r1 r2 using this
    refine ⟨T', α.comp τ, r, a.comp d, r1, fun A _ u v k l => ?_⟩
    obtain ⟨z, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := c A u v k l
    obtain ⟨y, rfl, y2⟩ := f A z (v j) k ((l j).trans matrix_linear_mem_lem_1776.symm)
    exact ⟨y, matrix_linear_mem_lem_1776, fun i a => r2 i a A v y matrix_linear_ne_zero_lem_38 y2⟩
theorem schemes_curves_eq_lem_2846 (sum_eq_lem_1098 : IsMvpolyPolyDetExistsPred6) (θ : U.S →+* A) (h : IsHausdorff (polynomial_rings_eq_lem_4420 p A) A) (δ : Fin m → MatrixLinearRingNs4 A)
    (k : ∀ i l, δ i (θ (U.t l)) = if i = l then 1 else 0) (d : MatrixLinearRingNs4 U.S) : ∃ d' : MatrixLinearRingNs4 A, ∀ f, d' (θ f) = θ (d f) := by
  obtain ⟨-, c, -, b, -⟩ := sum_eq_lem_1098 p W m U w
  refine ⟨∑ i, θ (d (U.t i)) • δ i, fun f => ?_⟩
  rw [b A θ _ h, show d f = _ from b U.S (.id _) d U.pad.2.toIsHausdorff f, map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul]
  exact congrArg _ ((congrFun (map_sum Derivation.coeFnAddMonoidHom (fun i => θ (d (U.t i)) • δ i) Finset.univ) _).trans (by simp [k]))
theorem IsHasSumEqPred (sum_eq_lem_1098 : IsMvpolyPolyDetExistsPred6) (θ : U.S →+* A) (h : IsHausdorff (polynomial_rings_eq_lem_4420 p A) A) (d : MatrixLinearRingNs4 A) (c : W) : d (θ (U.j c)) = 0 := by
  obtain ⟨-, δ, a, b, -⟩ := sum_eq_lem_1098 p W m U w
  rw [b A θ d h]; simp [(a _).1]
theorem schemes_curves_prop_of_mvpoly_poly_lem_18 (d : U.AbelianHeightsNs490) [IsDomain (R ⧸ polynomial_rings_eq_lem_4420 p R)] {t : Fin m → R} {x : R →+* U.S} (k : ∀ i, x (t i) = U.t i)
    (h : ∃ f : MvPolynomial (Fin m) (ZMod p) →+* R ⧸ polynomial_rings_eq_lem_4420 p R, f.Etale ∧ ∀ i, f (.X i) = mk _ (t i)) : IsSaturated p x := fun r c => by
  obtain ⟨f, f1, f2⟩ := h
  obtain ⟨g, g1, g2⟩ := U.measurableDef_2
  haveI : Fact p.Prime := ⟨w.1⟩
  haveI := w.2.2.1
  have ker : RingHom.ker (MvPolynomial.map (σ := Fin m) (mk (polynomial_rings_eq_lem_4420 p W))) = polynomial_rings_eq_lem_4420 p (MvPolynomial (Fin m) W) := by
    rw [MvPolynomial.ker_map, Ideal.mk_ker, Ideal.map_span, Set.image_singleton, map_natCast]
  haveI : (polynomial_rings_eq_lem_4420 p (MvPolynomial (Fin m) W)).IsPrime := ker ▸ RingHom.ker_isPrime _
  haveI := CharP.quotient W p fun u => w.2.2.1.ne_top (Ideal.span_singleton_eq_top.2 u)
  haveI := RingHom.ker_isPrime (injDef_100 (p := p) x)
  refine mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 ((schemes_curves_eq_of_ideal_prime_lem_10 f1 (Q := RingHom.ker (injDef_100 x)) fun a u => ?_).le
    (Ideal.Quotient.eq_zero_iff_mem.2 (mem_span_singleton.2 c) : injDef_100 x (mk _ r) = 0)))
  obtain ⟨a, rfl⟩ := MvPolynomial.map_surjective (Int.castRingHom (ZMod p)) ZMod.intCast_surjective a
  have e : ((injDef_100 x).comp f).comp (MvPolynomial.map (Int.castRingHom _)) = (g.comp (mk _)).comp (MvPolynomial.map (Int.castRingHom _)) :=
    MvPolynomial.ringHom_ext' (Subsingleton.elim _ _) fun i => by simp [g2, f2, k]
  have := ker.ge (Ideal.Quotient.eq_zero_iff_mem.1 ((injective_iff_map_eq_zero g).1 (ideal_prime_inj_le_lem g1) _
    ((DFunLike.congr_fun e a).symm.trans u)))
  rw [RingHom.mem_ker, MvPolynomial.map_map, Subsingleton.elim ((mk (polynomial_rings_eq_lem_4420 p W)).comp _)
    ((ZMod.castHom dvd_rfl (W ⧸ polynomial_rings_eq_lem_4420 p W)).comp (Int.castRingHom _)), ← MvPolynomial.map_map] at this
  rw [(injective_iff_map_eq_zero _).1 (MvPolynomial.map_injective _ (RingHom.injective _)) _ this]
  exact zero_mem _
theorem artin_galois_eq_lem_6632 (ex : IsArtinGaloisExistsPred496) (el : IsIdealExistsPred70) {π} (a : MatrixLinearNs2814 U V π) (s : IsSaturated p π) (C : Subring R) (c : C.subtype.Etale) (y : R →+* V.S ⧸ polynomial_rings_eq_lem_4420 p V.S)
    (h : ∀ r ∈ C, ∃ u, y r = mk _ (π u)) : ∃ (T : SchemesCurvesNs794 p W m) (τ : U.S →+* T.S) (l : T.S →+* V.S), MatrixLinearNs2814 U T τ ∧ l.comp τ = π ∧
      (∀ r, ∃ v, y r = mk _ (l v)) ∧ ∀ Z : Subring (V.S ⧸ polynomial_rings_eq_lem_4420 p V.S), (∀ u, mk _ (π u) ∈ Z) → (∀ r, y r ∈ Z) → ∀ v, mk _ (l v) ∈ Z := by
  obtain ⟨χ, hχ⟩ := computable_abs_exists_lem s (y.comp C.subtype) fun r => h r.1 r.2
  letI := χ.toAlgebra
  letI := (y.comp C.subtype).toAlgebra
  haveI : Algebra.Etale C R := c
  have measurableDef_2 : (algebraMap (U.S ⧸ polynomial_rings_eq_lem_4420 p U.S) ((U.S ⧸ polynomial_rings_eq_lem_4420 p U.S) ⊗[C] R)).Etale := RingHom.etale_algebraMap.2 inferInstance
  obtain ⟨B, _, i, q, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := ex p U.S _ _ U.pad.1 measurableDef_2
  let M := Algebra.TensorProduct.productMap (R := C) ⟨injDef_100 π, DFunLike.congr_fun hχ⟩ ⟨y, fun _ => rfl⟩
  have hM : ∀ u r, M (u ⊗ₜ r) = injDef_100 π u * y r := fun _ _ => rfl
  obtain ⟨l, ⟨l1, sqrtNormIntegralDef⟩, -⟩ := el p U.S B V.S i w.1 mvpoly_poly_eq_lem_1986 (schemes_curves_prop_of_surj_lem_10 measurableDef_2 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 polynomial_rings_exists_lem_690) _ V.pad.2 (Ideal.mem_span_singleton_self _) π
    (M.toRingHom.comp q) (by
      rw [RingHom.comp_assoc, polynomial_rings_exists_lem_690]
      exact RingHom.ext fun u => (hM (mk _ u) 1).trans (by rw [map_one, mul_one]; rfl))
  have core_arithmetic_le_lem_1308 : ∀ v, mk _ (l v) = M (q v) := DFunLike.congr_fun l1
  refine ⟨U.up i mvpoly_poly_eq_lem_1986 (schemes_curves_prop_of_surj_lem_10 measurableDef_2 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 polynomial_rings_exists_lem_690), i, l, ⟨rfl, fun _ => rfl⟩, sqrtNormIntegralDef, fun r => (polynomial_rings_eq_lem_4406 (1 ⊗ₜ r)).imp fun v e =>
    ((core_arithmetic_le_lem_1308 v).trans (by rw [e, hM, map_one, one_mul])).symm, fun Z matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 v => (congrArg (· ∈ Z) (core_arithmetic_le_lem_1308 v)).mpr ?_⟩
  generalize q v = t
  induction t with
  | tmul u r => obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective u; exact mul_mem (matrix_linear_mem_lem_1776 u) (matrix_linear_ne_zero_lem_38 r)
  | add u v a b => rw [map_add]; exact add_mem a b
omit w
theorem schemes_curves_eq_lem_1186 {t : Fin m → R} (h : ∃ f : MvPolynomial (Fin m) (ZMod p) →+* R ⧸ polynomial_rings_eq_lem_4420 p R, f.Etale ∧ ∀ i, f (.X i) = mk _ (t i)) :
    SchemesCurvesNs418 p (MvPolynomial.eval₂Hom (Int.castRingHom R) t) := by
  obtain ⟨f, f1, f2⟩ := h
  let ε := (Ideal.quotEquivOfEq (show polynomial_rings_eq_lem_4420 p (MvPolynomial (Fin m) ℤ) = RingHom.ker (MvPolynomial.map (Int.castRingHom (ZMod p))) by
    rw [MvPolynomial.ker_map, ZMod.ker_intCastRingHom, Ideal.map_span, Set.image_singleton, map_natCast])).trans
    (RingHom.quotientKerEquivOfSurjective (MvPolynomial.map_surjective _ ZMod.intCast_surjective))
  exact ⟨f.comp ε.toRingHom, RingHom.Etale.respectsIso.2 f ε f1, MvPolynomial.ringHom_ext' (Subsingleton.elim _ _) fun i => by
    show f (MvPolynomial.map (Int.castRingHom (ZMod p)) (.X i)) = mk _ (MvPolynomial.eval₂Hom _ t (.X i))
    rw [MvPolynomial.map_X, MvPolynomial.eval₂Hom_X', f2]⟩

variable {n l m' : ℕ} {H : ArtinGaloisNs1828 n l} {μ : Fin l → ℤ} {R' : Type} [CommRing R'] {θ : A →+* B} {g : CoreArithmeticNs1920 n A}
theorem combinatorics_graph_mem_of_zmod_lem_2 {a : CoreArithmeticNs812 n m R} {b : CoreArithmeticNs812 n m' R'} (i : Function.Injective θ) {d : MatrixLinearRingNs4 A} {d' : MatrixLinearRingNs4 B} (k : ∀ f, d' (θ f) = θ (d f)) {x y}
    (h : IsSumEqPred30 H a b d' (θ.comp x) (θ.comp y) (g.map θ)) : IsSumEqPred30 H a b d x y g := Matrix.map_injective i (by
  have s : ∀ {m : ℕ} (c : Fin m → A) (v : Fin m → IsPolynomialRingsEqPred490 n A), θ ∘ (∑ j, c j • v j) = ∑ j, θ (c j) • θ ∘ v j := fun c v =>
    funext fun r => by simp
  simp only [IsSumEqPred30, RingHom.comp_apply, k] at h
  simp only [Matrix.map_add _ (map_add θ), Matrix.map_mul, ← matrix_sum_eq_lem_132, s]
  rwa [show (g.map d).map θ = (g.map θ).map d' from Matrix.ext fun _ _ => (k _).symm])
theorem artin_galois_eq_lem_3544 (G : CoreArithmeticNs1734.CoreArithmeticNs2402.ArtinGaloisNs636 H μ A) (i : Function.Injective θ) (h : MatrixLinearNs34 H.L (g.map θ)) : MatrixLinearNs34 H.L g :=
  ⟨(isUnit_iff_isUnit_det _).2 (isUnit_of_mul_isUnit_right (x := (gᵀ * matrix_linear_mem_lem_2370 H.L A).det) (by
    rw [← det_mul, show gᵀ * matrix_linear_mem_lem_2370 H.L A * g = matrix_linear_mem_lem_2370 H.L A from Matrix.map_injective i (by
      simp only [Matrix.map_mul, ideal_matrix_prime_exists_lem, transpose_map]; exact L.MatrixLinearNs2814.matrix_linear_mem_lem_2370 h.2 (mul_nonsing_inv _ (core_arithmetic_le_lem_1128 h.1)))]
    exact G.k)), fun x => Matrix.map_injective i (by simp only [Matrix.map_mul, ← matrix_sum_eq_lem_132, ← linear_recurrence_eq_lem_50]; exact h.2 _)⟩

end PureShimura.ArtinGaloisNs1838.CoreArithmeticNs2466
