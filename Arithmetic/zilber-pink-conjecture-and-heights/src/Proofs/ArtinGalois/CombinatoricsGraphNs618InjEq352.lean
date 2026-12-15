import Proofs.ArtinGalois.ArtinGaloisNs1350AlgebraicNumbers
import Proofs.SchemesCurves.TCoreArithmeticEq
import Proofs.ArtinGalois.TMatrixLinearEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618
open Polynomial PureShimura.TensorLiouvilleNs16.T
variable {T : CombinatoricsGraphNs618} {f : T.R} {g : T.G} {j : ℕ} {A : Subgroup T.G}

instance : CharZero T.R := charZero_of_injective_algebraMap (algebraMap AlgebraicNumbers T.R).injective
theorem inj_eq_lem_352 : Function.Injective T.ι := IsFractionRing.injective _ _
instance : CharZero T.Ω := charZero_of_injective_algebraMap (R := T.R) inj_eq_lem_352
instance : IsAlgClosed AlgebraicNumbers := (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed
theorem artin_galois_eq_zero_lem_794 (L : Type) [Field L] [Algebra AlgebraicNumbers L] [Algebra.IsIntegral AlgebraicNumbers L] : Nonempty (L →ₐ[AlgebraicNumbers] ℂ) := ⟨IsAlgClosed.lift⟩
theorem finrank_inj_card_eq_lem (h : ∀ x, T.ev x f = 0) : f = 0 := by_contra fun n =>
  (T.ind {f} (LinearIndepOn.singleton n)).ne_zero rfl (funext h)
theorem polynomial_rings_eq_of_mvpoly_poly_lem_898 {f' : T.R} (h : ∀ x, T.ev x f = T.ev x f') : f = f' := sub_eq_zero.1 (finrank_inj_card_eq_lem fun x => by rw [map_sub, h, sub_self])
theorem artin_galois_eq_lem_146 (g : T.G) (x : T.X) (f : T.R) : T.ev x (T.ρ g f) = T.ev (g⁻¹ • x) f := by rw [← T.matrix_linear_eq_lem_3452 g f (g⁻¹ • x), smul_inv_smul]
theorem artin_galois_exists_lem_764 (g g' : T.G) (f : T.R) : T.ρ (g * g') f = T.ρ g (T.ρ g' f) := by rw [map_mul]; rfl
theorem artin_galois_eq_lem_12 (g : T.G) (f : T.R) : T.ρ g (T.ρ g⁻¹ f) = f := by rw [← artin_galois_exists_lem_764, mul_inv_cancel, map_one]; rfl
theorem matrix_linear_eq_lem_8470 (Φ : T.R ≃+* T.R) (f : T.R) : T.ext Φ (T.ι f) = T.ι (Φ f) := IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _
theorem artin_galois_eq_lem_2514 (h : T.PolynomialRingsNs64 j f) : T.PolynomialRingsNs64 j (T.ρ g f) := fun s x => by simp only [artin_galois_eq_lem_146, T.polynomialRingsDef_124]; exact h s _
theorem zmod_eq_lem_358 {f' : T.R} {j' : ℕ} (h : T.PolynomialRingsNs64 j f) (h' : T.PolynomialRingsNs64 j' f') : T.PolynomialRingsNs64 (j + j') (f * f') := fun s x => by
  simp only [map_mul, h s x, h' s x]; ring
theorem tot_deg_le_of_mvpoly_poly_lem_204 (h : T.PolynomialRingsNs64 j f) (n : ℕ) : T.PolynomialRingsNs64 (j * n) (f ^ n) := fun s x => by simp only [map_pow, h s x]; ring
theorem matrix_linear_mem_lem_526 (c : AlgebraicNumbers) : T.PolynomialRingsNs64 0 (algebraMap AlgebraicNumbers T.R c) := fun s x => by simp
theorem schemes_curves_eq_lem_290 {P Q : T.R[X]} (h : ∀ x (s : ℂˣ), P.eval₂ (T.ev x : T.R →+* ℂ) s.1 = Q.eval₂ (T.ev x : T.R →+* ℂ) s.1) : P = Q :=
  Polynomial.ext fun n => polynomial_rings_eq_of_mvpoly_poly_lem_898 fun x => by
    have := eq_of_infinite_eval_eq (P.map (T.ev x : T.R →+* ℂ)) (Q.map _) ((Set.finite_singleton 0).infinite_compl.mono
      fun s (z : s ≠ 0) => (eval_map _ _).trans ((h x (.mk0 s z)).trans (eval_map _ _).symm))
    simpa using congrArg (coeff · n) this
theorem artin_galois_exists_lem_210 (T : CombinatoricsGraphNs618) : ∃ γ : T.R →ₐ[AlgebraicNumbers] T.R[X], ∀ f x (s : ℂˣ), (γ f).eval₂ (T.ev x : T.R →+* ℂ) s.1 = T.ev (s • x) f := by
  have : ∀ f, ∃ P : T.R[X], ∀ x (s : ℂˣ), P.eval₂ (T.ev x : T.R →+* ℂ) s.1 = T.ev (s • x) f := fun f => by
    obtain ⟨N, g, a, rfl⟩ := T.matrixLinearDef_1292 f
    exact ⟨∑ j ∈ Finset.range N, monomial j (g j), fun x s => by
      simp only [eval₂_finset_sum, eval₂_monomial, map_sum, fun j => a j s x, mul_comm]; rfl⟩
  choose γ e using this
  exact ⟨⟨⟨⟨⟨γ, schemes_curves_eq_lem_290 fun x s => by simp [e]⟩, fun a b => schemes_curves_eq_lem_290 fun x s => by simp [e]⟩, schemes_curves_eq_lem_290 fun x s => by simp [e],
    fun a b => schemes_curves_eq_lem_290 fun x s => by simp [e]⟩, fun c => schemes_curves_eq_lem_290 fun x s => by simp [e]⟩, e⟩
def artinGaloisDef_1432 (T : CombinatoricsGraphNs618) : T.R →ₐ[AlgebraicNumbers] T.R[X] := (artin_galois_exists_lem_210 T).choose
theorem artin_galois_eq_lem_920 (f : T.R) (x : T.X) (s : ℂˣ) : (T.artinGaloisDef_1432 f).eval₂ (T.ev x : T.R →+* ℂ) s.1 = T.ev (s • x) f := (artin_galois_exists_lem_210 T).choose_spec f x s
theorem artin_galois_eq_lem_9866 (h : T.PolynomialRingsNs64 j f) : T.artinGaloisDef_1432 f = monomial j f := schemes_curves_eq_lem_290 fun x s => by
  rw [artin_galois_eq_lem_920, eval₂_monomial, mul_comm]; exact h s x
theorem artin_galois_eq_lem_9130 (f : T.R) : (T.artinGaloisDef_1432 f).eval 1 = f := polynomial_rings_eq_of_mvpoly_poly_lem_898 fun x => by
  simpa using (eval₂_at_one (T.ev x : T.R →+* ℂ)).symm.trans (artin_galois_eq_lem_920 f x 1)
theorem artin_galois_eq_lem_4754 (Φ : T.R →+* T.R) (h : ∀ j f, T.PolynomialRingsNs64 j f → T.PolynomialRingsNs64 j (Φ f)) (f : T.R) : T.artinGaloisDef_1432 (Φ f) = (T.artinGaloisDef_1432 f).map Φ := by
  obtain ⟨N, g, a, rfl⟩ := T.matrixLinearDef_1292 f
  simp only [map_sum, Polynomial.map_sum, fun j => artin_galois_eq_lem_9866 (a j), fun j => artin_galois_eq_lem_9866 (h j _ (a j)), map_monomial]
theorem coeff_eq_lem_306 (f : T.R) (j : ℕ) : T.PolynomialRingsNs64 j ((T.artinGaloisDef_1432 f).coeff j) := by
  obtain ⟨N, g, a, rfl⟩ := T.matrixLinearDef_1292 f
  simp only [map_sum, fun j => artin_galois_eq_lem_9866 (a j), finset_sum_coeff, coeff_monomial, Finset.sum_ite_eq']
  split_ifs
  exacts [a j, fun s x => by simp]
theorem coeff_mem_lem_214 (h : f ∈ T.polynomial_rings_exists_lem A) (j : ℕ) : (T.artinGaloisDef_1432 f).coeff j ∈ T.polynomial_rings_exists_lem A := fun g m =>
  (coeff_map (T.ρ g : T.R →+* T.R) j).symm.trans (by rw [← artin_galois_eq_lem_4754 _ fun _ _ => artin_galois_eq_lem_2514]; exact congrArg (fun a => (T.artinGaloisDef_1432 a).coeff j) (h g m))
def SchemesCurvesNs450 (A : Subgroup T.G) : Subalgebra AlgebraicNumbers T.R where
  carrier := T.polynomial_rings_exists_lem A
  mul_mem' a b g m := by rw [map_mul, a g m, b g m]
  add_mem' a b g m := by rw [map_add, a g m, b g m]
  algebraMap_mem' c g _ := (T.ρ g).commutes c

namespace MatrixLinearNs1644
variable (m : T.MatrixLinearNs1644) (V : ValuationSubring ℂ) {K : IntermediateField ℚ ℂ}
theorem core_arithmetic_mem_lem_118 (i : m.κ) : m.z i ∈ T.polynomial_rings_exists_lem m.Γ := (m.full _).2 (Algebra.subset_adjoin ⟨i, rfl⟩)
theorem core_arithmetic_mem_lem_880 (i : m.κ) : m.z i ∈ m.A V K := Subring.subset_closure (.inr ⟨i, rfl⟩)
theorem core_arithmetic_le_lem_1066 : T.IsAbelianHeightsLePred24 V K ≤ m.A V K := fun _ h => Subring.subset_closure (.inl h)
theorem matrix_linear_mem_lem_1684 (c : m.κ →₀ ℕ) : m.prod_eq_lem_2 c ∈ m.A V K := prod_mem fun i _ => pow_mem (m.core_arithmetic_mem_lem_880 V i) _
variable {V}
theorem matrix_linear_mem_lem_932 {c : AlgebraicNumbers} (h : (c : ℂ) ∈ V) : algebraMap AlgebraicNumbers T.R c ∈ m.A V ⊤ := m.core_arithmetic_le_lem_1066 V ⟨c, ⟨h, trivial⟩, rfl⟩
theorem core_arithmetic_le_lem_2526 {S : Subring T.R} (c : ∀ c : AlgebraicNumbers, (c : ℂ) ∈ V → algebraMap AlgebraicNumbers T.R c ∈ S) (z : ∀ i, m.z i ∈ S) : m.A V K ≤ S :=
  Subring.closure_le.2 (by rintro _ (⟨b, a, rfl⟩ | ⟨i, rfl⟩); exacts [c b a.1, z i])
theorem artin_galois_le_lem_876 : m.A V K ≤ m.A V ⊤ := m.core_arithmetic_le_lem_2526 (fun _ => m.matrix_linear_mem_lem_932) (m.core_arithmetic_mem_lem_880 V)
theorem artin_galois_mem_lem_1256 (h : f ∈ m.A V K) : f ∈ T.polynomial_rings_exists_lem m.Γ :=
  m.core_arithmetic_le_lem_2526 (S := (SchemesCurvesNs450 m.Γ).toSubring) (fun c _ => (SchemesCurvesNs450 m.Γ).algebraMap_mem c) m.core_arithmetic_mem_lem_118 h
theorem val_exists_lem_148 : f ∈ m.B V A ↔ f ∈ T.polynomial_rings_exists_lem A ∧ IsIntegral (m.A V ⊤) f :=
  ⟨fun h => (Subring.closure_le (t := (SchemesCurvesNs450 A).toSubring ⊓ (integralClosure (m.A V ⊤) T.R).toSubring)).2 (fun _ => id) h,
    fun h => Subring.subset_closure h⟩
theorem artin_galois_le_lem_568 (l : A ≤ m.Γ) : m.A V ⊤ ≤ m.B V A := fun f h =>
  m.val_exists_lem_148.2 ⟨fun g a => m.artin_galois_mem_lem_1256 h g (l a), isIntegral_algebraMap (x := (⟨f, h⟩ : m.A V ⊤))⟩
theorem matrix_linear_mem_lem_264 {L : Type} [Field L] (ψ : T.R →+* L) (O : ValuationSubring L) (h : ∀ a ∈ m.A V K, ψ a ∈ O)
    (i : IsIntegral (m.A V K) f) : ψ f ∈ O :=
  core_arithmetic_mem_lem_168 (R := O) (i.map_of_comp_eq ((ψ.comp (m.A V K).subtype).codRestrict O fun a => h a a.2) ψ rfl) O fun a => a.2
theorem artin_galois_mem_lem_456 {x : T.X} (h : ∀ i, T.ev x (m.z i) ∈ V) : ∀ a ∈ m.A V K, T.ev x a ∈ V :=
  m.core_arithmetic_le_lem_2526 (S := V.toSubring.comap (T.ev x : T.R →+* ℂ)) (fun c a => show T.ev x _ ∈ V by rw [AlgHom.commutes]; exact a) h
theorem polynomial_rings_prop_lem_774 {m' : T.MatrixLinearNs1644} (Φ : T.R →+* T.R) (h : ∀ a ∈ m.A V K, IsIntegral (m'.A V K) (Φ a)) (i : IsIntegral (m.A V K) f) :
    IsIntegral (m'.A V K) (Φ f) := isIntegral_trans (A := integralClosure (m'.A V K) T.R) _
  (i.map_of_comp_eq ((Φ.comp (m.A V K).subtype).codRestrict (integralClosure (m'.A V K) T.R) fun a => h a a.2) Φ rfl)
theorem coeff_mem_lem_184 (a : g ∈ m.Γ) (i : IsIntegral (m.A V K) f) : IsIntegral (m.A V K) (T.ρ g f) :=
  i.map_of_comp_eq (.id _) (T.ρ g : T.R →+* T.R) (RingHom.ext fun b => (m.artin_galois_mem_lem_1256 b.2 g a).symm)
theorem coeff_mem_lem_6 (h : f ∈ m.A V ⊤) (j : ℕ) : (T.artinGaloisDef_1432 f).coeff j ∈ m.A V ⊤ := by
  obtain ⟨P, e⟩ := m.core_arithmetic_le_lem_2526 (S := (mapRingHom (m.A V ⊤).subtype).range.comap (T.artinGaloisDef_1432 : T.R →+* T.R[X]))
    (fun c a => ⟨monomial 0 ⟨_, m.matrix_linear_mem_lem_932 a⟩, (map_monomial _).trans (artin_galois_eq_lem_9866 (matrix_linear_mem_lem_526 c)).symm⟩)
    (fun i => ⟨monomial 1 ⟨_, m.core_arithmetic_mem_lem_880 V i⟩, (map_monomial _).trans (artin_galois_eq_lem_9866 (m.matrix_linear_mem_lem_1776 i)).symm⟩) h
  exact (congrArg (coeff · j) e).symm.trans (coeff_map _ j) ▸ (P.coeff j).2
theorem deg_eq_lem (c : m.κ →₀ ℕ) : T.PolynomialRingsNs64 c.degree (m.prod_eq_lem_2 c) := fun s x => by
  simp only [prod_eq_lem_2, Finsupp.prod, map_prod, map_pow, fun i => m.matrix_linear_mem_lem_1776 i s x, mul_pow, pow_one, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]; rfl

structure ConvexMeasureSitesNs (A : Subgroup T.G) : Prop where
  op : A ∈ T.Op
  le : A ≤ m.Γ
  norm_integral_eq_of_measurable_lem : (A.subgroupOf m.Γ).Normal
abbrev IsSubmoduleCardProdLePred (A : Subgroup T.G) := m.Γ ⧸ A.subgroupOf m.Γ
theorem artin_galois_eq_lem_8906 (h : A ∈ T.Op) : Finite (m.IsSubmoduleCardProdLePred A) :=
  haveI : (A.subgroupOf m.Γ).FiniteIndex := ⟨m.op.2 A h⟩
  Subgroup.finite_quotient_of_finiteIndex
theorem artin_galois_mem_lem_10 {ι : Type} [Finite ι] (B : ι → Subgroup T.G) (h : ∀ i, B i ∈ T.Op) : m.Γ ⊓ ⨅ i, B i ∈ T.Op := by
  haveI := Fintype.ofFinite ι
  suffices ∀ s : Finset ι, m.Γ ⊓ s.inf B ∈ T.Op by simpa only [Finset.inf_univ_eq_iInf] using this Finset.univ
  intro s
  induction s using Finset.cons_induction with
  | empty => simpa using m.op.1
  | cons i s _ a => rw [Finset.inf_cons, inf_left_comm]; exact (T.up _ (h i)).2.1 _ a
theorem matrix_le_lem_144 (h : A ∈ T.Op) : ∃ B ≤ A, m.ConvexMeasureSitesNs B := by
  haveI := m.artin_galois_eq_lem_8906 h
  refine ⟨(A.subgroupOf m.Γ).normalCore.map m.Γ.subtype, ?_, (T.up _ (m.artin_galois_mem_lem_10 (fun q : m.IsSubmoduleCardProdLePred A => A.map (MulAut.conj q.out.1).toMonoidHom)
    fun q => (T.up A h).2.2 _)).1 _ fun g a => ⟨⟨g, a.1⟩, fun b => ?_, rfl⟩, Subgroup.map_subtype_le _, ?_⟩
  · rintro _ ⟨g, a, rfl⟩; exact Subgroup.normalCore_le (A.subgroupOf m.Γ) a
  · obtain ⟨t, e⟩ := QuotientGroup.mk_out_eq_mul (A.subgroupOf m.Γ) b⁻¹
    obtain ⟨u, c, rfl⟩ := Subgroup.mem_iInf.1 a.2 (b⁻¹ : m.Γ)
    simpa [Subgroup.mem_subgroupOf, e, mul_assoc] using A.mul_mem t.2 (A.mul_mem c (A.inv_mem t.2))
  · rw [Subgroup.subgroupOf, Subgroup.comap_map_eq_self_of_injective m.Γ.subtype_injective]; infer_instance
theorem polynomial_rings_lt_lem_186 {ι : Type} [Finite ι] (f : ι → T.R) : ∃ A, m.ConvexMeasureSitesNs A ∧ ∀ i, f i ∈ T.polynomial_rings_exists_lem A := by
  choose B a b using fun i => T.val_lt_lem_294 (f i)
  obtain ⟨A, l, h⟩ := m.matrix_le_lem_144 (m.artin_galois_mem_lem_10 B a)
  exact ⟨A, h, fun i g k => b i g (Subgroup.mem_iInf.1 (l k).2 i)⟩
theorem norm (P : T.R[X]) : ∃ (ι : Type) (_ : Fintype ι) (g : ι → m.Γ), (∃ i, P.map (T.ρ (g i) : T.R →+* T.R) = P) ∧
    ∀ n, (∏ i, P.map (T.ρ (g i) : T.R →+* T.R)).coeff n ∈ T.polynomial_rings_exists_lem m.Γ := by
  obtain ⟨A, l, h⟩ := m.polynomial_rings_lt_lem_186 fun n : P.support => P.coeff n
  haveI := m.artin_galois_eq_lem_8906 l.op
  haveI := Fintype.ofFinite (m.IsSubmoduleCardProdLePred A)
  have o : ∀ g : m.Γ, P.map (T.ρ (g : m.IsSubmoduleCardProdLePred A).out : T.R →+* T.R) = P.map (T.ρ g : T.R →+* T.R) := fun g => Polynomial.ext fun n => by
    obtain ⟨t, e⟩ := QuotientGroup.mk_out_eq_mul (A.subgroupOf m.Γ) g
    by_cases c : n ∈ P.support
    · simp only [coeff_map, e]; exact (artin_galois_exists_lem_764 _ _ _).trans (congrArg _ (h ⟨n, c⟩ _ t.2))
    · simp only [coeff_map, notMem_support_iff.1 c, map_zero]
  refine ⟨m.IsSubmoduleCardProdLePred A, inferInstance, Quotient.out, ⟨_, (o 1).trans (Polynomial.ext fun n => by simp)⟩, fun n g a =>
    (coeff_map (T.ρ g : T.R →+* T.R) n).symm.trans (congrArg (coeff · n) ?_)⟩
  rw [Polynomial.map_prod]
  refine Fintype.prod_equiv (MulAction.toPerm (⟨g, a⟩ : m.Γ)) _ _ fun q => ?_
  rw [MulAction.toPerm_apply, ← MulAction.Quotient.coe_smul_out, o, Polynomial.map_map]
  exact congrArg P.map (RingHom.ext fun f => (artin_galois_exists_lem_764 _ _ f).symm)
theorem coeff_tot_deg_le_of_abs_lem (f : T.R) : ∃ P : T.R[X], P.Monic ∧ P.eval f = 0 ∧ ∀ n, P.coeff n ∈ T.polynomial_rings_exists_lem m.Γ ∧
    ∀ S : Subring T.R, (∀ g ∈ m.Γ, T.ρ g f ∈ S) → P.coeff n ∈ S := by
  obtain ⟨ι, _, g, ⟨i, e⟩, h⟩ := m.norm (Polynomial.X - C f)
  refine ⟨_, monic_prod_of_monic _ _ fun i _ => (monic_X_sub_C f).map _, ?_, fun n => ⟨h n, fun S k => ?_⟩⟩
  · rw [eval_prod, Finset.prod_eq_zero (Finset.mem_univ i) (by simp [e])]
  · have : (∏ i, (Polynomial.X - C (⟨_, k _ (g i).2⟩ : S))).map S.subtype = ∏ i, (Polynomial.X - C f).map (T.ρ (g i) : T.R →+* T.R) := by
      simp [Polynomial.map_prod]
    exact this ▸ coeff_map S.subtype n ▸ Subtype.property _
theorem submodule_ne_zero_lem_26 (h : f ∈ T.polynomial_rings_exists_lem m.Γ) : f ∈ m.A ⊤ ⊤ := by
  induction (m.full f).1 h using Algebra.adjoin_induction with
  | mem x a => exact Subring.subset_closure (.inr a)
  | algebraMap c => exact m.matrix_linear_mem_lem_932 trivial
  | add a b i j p q => exact add_mem (p ((m.full _).2 i)) (q ((m.full _).2 j))
  | mul a b i j p q => exact mul_mem (p ((m.full _).2 i)) (q ((m.full _).2 j))
theorem artin_galois_mem_lem_254 (f : T.R) : IsIntegral (m.A ⊤ ⊤) f := let ⟨_, a, b, c⟩ := m.coeff_tot_deg_le_of_abs_lem f; schemes_curves_prop_of_poly_coeff_lem _ a (fun n => m.submodule_ne_zero_lem_26 (c n).1) b

variable {m} (l : m.ConvexMeasureSitesNs A) (V)
include l
theorem ConvexMeasureSitesNs.artin_galois_exists_of_submodule_lem (a : g ∈ m.Γ) (h : f ∈ m.B V A) : T.ρ g f ∈ m.B V A := m.val_exists_lem_148.2 ⟨fun t k => by
  have := (m.val_exists_lem_148.1 h).1 _ (l.norm_integral_eq_of_measurable_lem.conj_mem' ⟨t, l.le k⟩ k ⟨g, a⟩)
  rw [← artin_galois_eq_lem_12 g (T.ρ t _), ← artin_galois_exists_lem_764 g⁻¹, ← artin_galois_exists_lem_764 (g⁻¹ * t)]; exact congrArg _ this, m.coeff_mem_lem_184 a (m.val_exists_lem_148.1 h).2⟩
@[reducible] def ConvexMeasureSitesNs.combinatorics_graph_eq_lem_20 : Group (m.IsSubmoduleCardProdLePred A) := haveI := l.norm_integral_eq_of_measurable_lem; inferInstance
@[reducible] def ConvexMeasureSitesNs.arithmeticAction : letI := l.combinatorics_graph_eq_lem_20; MulSemiringAction (m.IsSubmoduleCardProdLePred A) (m.B V A) :=
  haveI := l.norm_integral_eq_of_measurable_lem
  .compHom _ (QuotientGroup.lift (A.subgroupOf m.Γ) (⟨⟨fun g => (T.ρ g : T.R →+* T.R).restrict _ _ fun _ => l.artin_galois_exists_of_submodule_lem V g.2,
    RingHom.ext fun f => Subtype.ext (by simp)⟩, fun g g' => RingHom.ext fun f => Subtype.ext (artin_galois_exists_lem_764 _ _ _)⟩ :
      m.Γ →* (m.B V A →+* m.B V A)) fun g a => RingHom.ext fun f => Subtype.ext ((m.val_exists_lem_148.1 f.2).1 _ a))
theorem ConvexMeasureSitesNs.SchemesCurvesNs32 : ∃ (G : Type) (_ : Group G) (_ : Fintype G) (_ : MulSemiringAction G (m.B V A)) (q : m.Γ →* G),
    Function.Surjective q ∧ (∀ g, q g = 1 ↔ g.1 ∈ A) ∧ Nat.card G = A.relIndex m.Γ ∧
      ∀ (g : m.Γ) (b : m.B V A), q g • b = ⟨_, l.artin_galois_exists_of_submodule_lem V g.2 b.2⟩ :=
  haveI := l.norm_integral_eq_of_measurable_lem; haveI := m.artin_galois_eq_lem_8906 l.op
  ⟨_, l.combinatorics_graph_eq_lem_20, .ofFinite _, l.arithmeticAction V, QuotientGroup.mk' _, QuotientGroup.mk'_surjective _, QuotientGroup.eq_one_iff, rfl, fun _ _ => rfl⟩
theorem ConvexMeasureSitesNs.conj {S k : Type} [CommRing S] [CommRing k] [IsDomain k] (i : S →+* m.B V A) (φ : m.B V A →+* k) (ψ : S →+* k)
    (z : ∀ s, i s = 0 → ψ s = 0) (h : ∀ b : m.B V A, b.1 ∈ T.polynomial_rings_exists_lem m.Γ → ∃ s, i s = b ∧ ψ s = φ b) :
    ∃ g, ∃ a : g ∈ m.Γ, ∀ s, ψ s = φ ⟨_, l.artin_galois_exists_of_submodule_lem V a (i s).2⟩ := by
  letI := l.combinatorics_graph_eq_lem_20; letI := l.arithmeticAction V; haveI := m.artin_galois_eq_lem_8906 l.op
  obtain ⟨q, e⟩ := TensorLiouvilleNs16.T.conj (G := m.IsSubmoduleCardProdLePred A) i φ ψ z fun b k => h b fun g a => congrArg Subtype.val (k (⟨g, a⟩ : m.Γ))
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  exact ⟨g, g.2, e⟩
omit l
variable (m)
theorem artin_galois_eq_of_prime_lem_122 {S : Type} [CommRing S] [Algebra AlgebraicNumbers S] (i : S →ₐ[AlgebraicNumbers] T.R) (ψ : S →ₐ[AlgebraicNumbers] ℂ) (o : A ∈ T.Op) (a : ∀ s, i s ∈ T.polynomial_rings_exists_lem A)
    (z : ∀ s, i s = 0 → ψ s = 0) (y : m.κ → S) (e : ∀ k, i (y k) = m.z k) (c : ∃ c ∈ m.χ, ∀ k ∈ c.support, ψ (y k) ≠ 0) :
    ∃ x, ∀ s, ψ s = T.ev x (i s) := by
  have e' : ∀ P, i (MvPolynomial.aeval y P) = MvPolynomial.aeval m.z P := fun P => by
    rw [MvPolynomial.comp_aeval_apply]; simp only [e]
  obtain ⟨x, hx⟩ := (m.matrix_linear_nonempty_lem_12 fun k => ψ (y k)).2 ⟨c, fun P h => (MvPolynomial.comp_aeval_apply _ _ _).symm.trans (z _ ((e' P).trans h))⟩
  obtain ⟨B, b, l⟩ := m.matrix_le_lem_144 o
  obtain ⟨g, r, h⟩ := l.conj ⊤ (i.toRingHom.codRestrict _ fun s => m.val_exists_lem_148.2 ⟨fun g k => a s g (b k), m.artin_galois_mem_lem_254 _⟩)
    ((T.ev x : T.R →+* ℂ).comp (Subring.subtype _)) ψ.toRingHom (fun s h => z s (congrArg Subtype.val h)) fun f h => by
      obtain ⟨P, q⟩ := (Algebra.adjoin_range_eq_range_aeval _ _).le ((m.full _).1 h)
      refine ⟨_, Subtype.ext ((e' P).trans q), (MvPolynomial.comp_aeval_apply _ _ _).trans (.trans ?_ (congrArg (T.ev x) q))⟩
      rw [hx]; exact (MvPolynomial.comp_aeval_apply _ _ _).symm
  exact ⟨g⁻¹ • x, fun s => (h s).trans (artin_galois_eq_lem_146 g x _)⟩
include m in
theorem matrix_linear_eq_zero_of_mvpoly_poly_lem_124 (I : Ideal T.R) (h : f ∉ I.radical) : ∃ ψ : T.R →ₐ[AlgebraicNumbers] ℂ, ψ f ≠ 0 ∧ ∀ a ∈ I, ψ a = 0 := by
  have i : (MvPolynomial.aeval (R := AlgebraicNumbers) m.z).toRingHom.IsIntegral := fun a => by
    obtain ⟨P, p, q, r⟩ := m.coeff_tot_deg_le_of_abs_lem a
    obtain ⟨Q, rfl, -, k⟩ := lifts_and_natDegree_eq_and_monic ((lifts_iff_coeff_lifts (f := (MvPolynomial.aeval (R := AlgebraicNumbers) m.z).toRingHom) P).2
      fun n => (Algebra.adjoin_range_eq_range_aeval _ _).le ((m.full _).1 (r n).1)) p
    exact ⟨Q, k, (eval_map _ _).symm.trans q⟩
  haveI := isJacobsonRing_of_isIntegral' _ i
  rw [Ideal.radical_eq_jacobson, Ideal.jacobson, Ideal.mem_sInf] at h
  push Not at h
  obtain ⟨M, ⟨a, b⟩, c⟩ := h
  haveI := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal' _ i M
  haveI : Algebra.IsIntegral AlgebraicNumbers (T.R ⧸ M) := ⟨by
    letI := Ideal.Quotient.field (M.comap (MvPolynomial.aeval (R := AlgebraicNumbers) m.z).toRingHom)
    haveI := finite_of_finite_type_of_isJacobsonRing AlgebraicNumbers (_ ⧸ M.comap (MvPolynomial.aeval (R := AlgebraicNumbers) m.z).toRingHom)
    have := ((algebraMap_isIntegral_iff (R := AlgebraicNumbers)).2 inferInstance).trans _ _ (i.quotient (I := M))
    rwa [show RingHom.comp _ _ = algebraMap AlgebraicNumbers (T.R ⧸ M) from RingHom.ext fun c =>
      congrArg (Ideal.Quotient.mk M) ((MvPolynomial.aeval m.z).commutes c)] at this⟩
  letI := Ideal.Quotient.field M
  obtain ⟨φ⟩ := artin_galois_eq_zero_lem_794 (T.R ⧸ M)
  exact ⟨φ.comp (Ideal.Quotient.mkₐ AlgebraicNumbers M), (map_ne_zero φ).2 (mt Ideal.Quotient.eq_zero_iff_mem.1 c), fun x k =>
    (map_eq_zero φ).2 (Ideal.Quotient.eq_zero_iff_mem.2 (a k))⟩
theorem core_arithmetic_ne_zero_lem_158 {L : Type} [Field L] (ψ : T.R →+* L) {c : m.κ →₀ ℕ} : ψ (m.prod_eq_lem_2 c) ≠ 0 ↔ ∀ i ∈ c.support, ψ (m.z i) ≠ 0 := by
  rw [prod_eq_lem_2, Finsupp.prod, map_prod, Finset.prod_ne_zero_iff]
  exact forall₂_congr fun i a => by rw [map_pow, pow_ne_zero_iff (Finsupp.mem_support_iff.1 a)]
theorem sum_mem_of_ideal_lem_10 (o : A ∈ T.Op) (s : Set T.R) (a : s ⊆ T.polynomial_rings_exists_lem A) (b : f ∈ T.polynomial_rings_exists_lem A) (h : ∀ x, (∀ u ∈ s, T.ev x u = 0) → T.ev x f = 0)
    {c : m.κ →₀ ℕ} (k : c ∈ m.χ) : m.prod_eq_lem_2 c * f ∈ (Ideal.span s).radical := by_contra fun n => by
  obtain ⟨ψ, p, q⟩ := m.matrix_linear_eq_zero_of_mvpoly_poly_lem_124 _ n
  rw [map_mul, mul_ne_zero_iff] at p
  obtain ⟨x, e⟩ := m.artin_galois_eq_of_prime_lem_122 (SchemesCurvesNs450 (A ⊓ m.Γ)).val (ψ.comp (Subalgebra.val _)) ((T.up A o).2.1 _ m.op.1) (fun s => s.2)
    (fun s z => (congrArg ψ z).trans (map_zero ψ)) (fun i => ⟨_, fun g r => m.core_arithmetic_mem_lem_118 i g r.2⟩) (fun _ => rfl)
    ⟨c, k, (m.core_arithmetic_ne_zero_lem_158 ψ.toRingHom).1 p.1⟩
  exact p.2 ((e ⟨f, fun g r => b g r.1⟩).trans (h x fun u r => (e ⟨u, fun g t => a r g t.1⟩).symm.trans (q u (Ideal.subset_span r))))
theorem core_arithmetic_eq_lem_24706 (o : A ∈ T.Op) (le : A ≤ m.Γ) (a : g ∈ m.Γ) {x : T.X} (h : ∀ f ∈ T.polynomial_rings_exists_lem A, T.ev (g • x) f = T.ev x f) : g ∈ A := by
  obtain ⟨t, b, e⟩ := m.sep A o le x _ h
  rwa [← inv_mul_eq_one.1 (m.free (t⁻¹ * g) (mul_mem (inv_mem (le b)) a) x 1 (by rw [mul_smul, e, inv_smul_smul, one_smul]))]

end MatrixLinearNs1644
end PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618
