import Proofs.PolynomialRings.MPolynomialRingsEqPart3
import Proofs.ArtinGalois.RArtinGaloisEqPart2
import Proofs.CoreArithmetic.CoreArithmeticNs186Flat
import Proofs.PolynomialRings.PolynomialRingsNs1070PolynomialRingsLe

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace PureShimuraBounds.M.CombinatoricsGraphNs238
open PureShimura PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 PureShimuraBounds.K PureShimuraBounds.K.R PureShimuraBounds.K.P PolynomialRingsNs274 MvPolynomial Function
open ArtinGaloisNs1350 (CombinatoricsGraphNs618)
variable {T : CombinatoricsGraphNs618} {m : T.MatrixLinearNs1644} {R n j : ℕ} {f : T.R} {F : ℕ → ℕ}
theorem polyIdealPrimeDef : CardStruct106 := PolynomialRingsNs1070.polyIdealPrimeDef CoreArithmeticNs186.core_arithmetic_eq_lem_19180 CoreArithmeticNs186.polynomialRingsDef_528 CoreArithmeticNs186.artin_galois_ne_zero_of_mvpoly_poly_lem_36 CoreArithmeticNs186.core_arithmetic_eq_lem_8224 CoreArithmeticNs186.polynomial_rings_eq_lem_1386
theorem mvpoly_poly_le_lem_56 (g : PolynomialRingsNs712 F) (R j : ℕ) (h : j ≤ 891 := by omega) : A j R ≤ IsCombinatoricsGraphLePred60 F R := core_arithmetic_le_lem_2526 g (n := 99) h R
theorem combinatorics_graph_le_of_mvpoly_poly_lem_52 (x : T.X) (P : MvPolynomial m.κ AlgebraicNumbers) : aeval (polynomial_rings_eq_lem_4492 m x) P = T.ev x (aeval m.z P) := (comp_aeval_apply ..).symm
theorem abelian_heights_le_lem_1046 (h : IsMultiplicativeSpectrumPoint m n f) (l : n ≤ R) : IsMultiplicativeSpectrumPoint m R f := h.imp fun _ q => ⟨polynomial_rings_eq_lem_1320 q.1 l, q.2⟩
theorem combinatorics_graph_le_lem_3154 (h : PolynomialRingsNs90 m n f) (l : n ≤ R) : PolynomialRingsNs90 m R f := h.imp fun _ q => ⟨q.1, q.2.1.trans l, fun i => abelian_heights_le_lem_1046 (q.2.2.1 i) l, q.2.2.2⟩
theorem combinatorics_graph_eq_lem_4880 (h : MatrixLinearNs14 m n) (l : n ≤ R) : MatrixLinearNs14 m R :=
  ⟨h.1.trans l, h.2.1.trans l, h.2.2.1.trans l, h.2.2.2.1.trans l, h.2.2.2.2.1.trans l, matrix_linear_eq_lem_5486 h.2.2.2.2.2 l⟩
theorem mvpoly_poly_iff_lem_64 (h : MatrixLinearNs14 m R) (j : ℕ) : MatrixLinearNs14 m (A j R) := combinatorics_graph_eq_lem_4880 h (polynomial_rings_le_lem_956 j le_rfl)
theorem mvpoly_poly_coeff_exists_lem_64 : f ∈ T.polynomial_rings_exists_lem m.Γ ↔ ∃ P : MvPolynomial m.κ AlgebraicNumbers, aeval m.z P = f := by rw [m.full, Algebra.adjoin_range_eq_range_aeval]; rfl
theorem mvpoly_poly_le_of_submodule_lem {Q : Polynomial T.R} {p : MvPolynomial m.κ AlgebraicNumbers → Prop} (h : ∀ i, ∃ P, p P ∧ Q.coeff i = aeval m.z P) (z : p 0) :
    ∃ q : Polynomial (MvPolynomial m.κ AlgebraicNumbers), q.natDegree ≤ Q.natDegree ∧ (∀ i, p (q.coeff i)) ∧ q.map (aeval m.z : _ →ₐ[AlgebraicNumbers] T.R).toRingHom = Q := by
  choose P a e using h
  have : ∀ i, (∑ i ∈ Q.support, Polynomial.monomial i (P i)).coeff i = if i ∈ Q.support then P i else 0 := fun i => by
    simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq']
  refine ⟨_, Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i l => (this i).trans (if_neg fun o => (Polynomial.le_natDegree_of_mem_supp i o).not_gt l),
    fun i => ?_, Polynomial.ext fun i => ?_⟩
  · rw [this]; split_ifs; exacts [a i, z]
  · rw [Polynomial.coeff_map, this]; split_ifs with o; exacts [(e i).symm, (map_zero _).trans (Polynomial.notMem_support_iff.1 o).symm]
theorem mvpoly_poly_eq_lem_294 {σ : Type} (h : 1 ≤ n) : PolynomialRingsNs8 n (0 : MvPolynomial σ AlgebraicNumbers) := C_0 (σ := σ) (R := AlgebraicNumbers) ▸ mvpoly_poly_le_lem_318 (polynomial_rings_le_lem_102 h)
theorem combinatorics_graph_eq_lem_3804 {L : Type} [CommRing L] [Nontrivial L] [Algebra AlgebraicNumbers L] (h : PolynomialRingsNs90 m n f) (ψ : T.R →ₐ[AlgebraicNumbers] L) : CoreArithmeticNs3162 n (ψ ∘ m.z) (ψ f) := by
  obtain ⟨Q, a, d, c, e⟩ := h
  obtain ⟨q, d', c', rfl⟩ := mvpoly_poly_le_of_submodule_lem c (mvpoly_poly_eq_lem_294 ((c 0).elim fun _ u => abs_le_lem_52 (u.1.2 0)))
  exact ⟨q, d'.trans d, c', ((polynomial_rings_eq_of_mvpoly_poly_lem_418 ..).1 f).trans ((congrArg ψ ((Polynomial.eval₂_eq_eval_map _).trans e)).trans (map_zero ψ)),
    (polynomial_rings_eq_of_mvpoly_poly_lem_418 ..).2.trans_ne (a.map _).ne_zero⟩
theorem artin_galois_exists_lem_80 (m : T.MatrixLinearNs1644) : ∃ ξ : T.X, GeneralPosition ξ := by
  have : Algebra.FiniteType AlgebraicNumbers (aeval m.z : _ →ₐ[AlgebraicNumbers] T.R).range := .of_surjective _ (AlgHom.rangeRestrict_surjective _)
  obtain ⟨φ, i⟩ := polynomial_rings_eq_lem_5622 (k := AlgebraicNumbers) (B := (aeval m.z : _ →ₐ[AlgebraicNumbers] T.R).range)
  obtain ⟨w, e⟩ : ∃ w : m.κ → ℂ, ∀ P : MvPolynomial m.κ AlgebraicNumbers, aeval w P = 0 ↔ aeval m.z P = 0 := ⟨_, fun P => by
    rw [← aeval_unique (φ.comp (aeval m.z).rangeRestrict)]; exact (map_eq_zero_iff φ i).trans Subtype.ext_iff⟩
  obtain ⟨x, -⟩ := not_forall.1 (mt finrank_inj_card_eq_lem T.val_fld_3136.1)
  obtain ⟨c, u, v⟩ := ((m.matrix_linear_nonempty_lem_12 _).1 ⟨x, rfl⟩).1
  obtain ⟨ξ, rfl⟩ := (m.matrix_linear_nonempty_lem_12 w).2 ⟨⟨c, u, fun l y o => v l y (by
    have := (e (X l)).1 (by rwa [aeval_X]); rw [aeval_X] at this; rw [this, map_zero])⟩, fun P => (e P).2⟩
  refine ⟨ξ, (injective_iff_map_eq_zero _).2 fun f z => ?_⟩
  obtain ⟨Q, a, b, c⟩ := m.coeff_tot_deg_le_of_abs_lem f
  obtain ⟨q, -, -, rfl⟩ := mvpoly_poly_le_of_submodule_lem (p := fun _ => True) (fun i => (mvpoly_poly_coeff_exists_lem_64.1 (c i).1).imp fun _ y => ⟨trivial, y.symm⟩) trivial
  simpa using polynomial_rings_mem_lem_68 (T.ev ξ) (θ := fun _ : Unit => f) (fun P => (e P).1) (fun _ => ⟨q, (Polynomial.eval₂_eq_eval_map _).trans b,
    (polynomial_rings_eq_of_mvpoly_poly_lem_418 ..).2.trans_ne (a.map _).ne_zero⟩) (X (.inr ())) (by simpa using z)
theorem supp_eq_of_mvpoly_poly_lem_8 {P : MvPolynomial m.κ AlgebraicNumbers} (h : P.IsHomogeneous j) : T.PolynomialRingsNs64 j (aeval m.z P) := fun s x => by
  simp only [← combinatorics_graph_le_of_mvpoly_poly_lem_52, show polynomial_rings_eq_lem_4492 m (s • x) = s.1 • polynomial_rings_eq_lem_4492 m x from funext fun i => (m.matrix_linear_mem_lem_1776 i s x).trans (by rw [pow_one]; rfl)]
  rw [aeval_def, aeval_def, eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d y => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← h (mem_support_iff.1 y), Finsupp.weight_eq_sum,
    Pi.one_apply, mul_one, mul_left_comm]
theorem poly_coeff_le_of_mvpoly_lem_4 (P : MvPolynomial m.κ AlgebraicNumbers) (j : ℕ) : (T.artinGaloisDef_1432 (aeval m.z P)).coeff j = aeval m.z (homogeneousComponent j P) := by
  conv_lhs => rw [← sum_homogeneousComponent P]
  simp only [map_sum, artin_galois_eq_lem_9866 (supp_eq_of_mvpoly_poly_lem_8 (homogeneousComponent_isHomogeneous _ P)), Polynomial.finset_sum_coeff, Polynomial.coeff_monomial,
    Finset.sum_ite_eq', Finset.mem_range]
  split_ifs with o
  exacts [rfl, by rw [homogeneousComponent_eq_zero _ _ (by omega), map_zero]]
theorem artin_galois_le_of_val_lem (h : CoreArithmeticNs3162 n m.z f) : (T.artinGaloisDef_1432 f).natDegree ≤ n := by
  obtain ⟨p, -, c, e, o⟩ := (core_arithmetic_iff_lem_1044 (ψ := T.artinGaloisDef_1432) (LeftInverse.injective artin_galois_eq_lem_9130)).2 h
  refine nat_deg_le_of_poly_coeff_lem o (fun i => Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun l y => ?_) ((Polynomial.eval₂_eq_eval_map _).symm.trans e)
  rw [Polynomial.coeff_map, show (aeval (T.artinGaloisDef_1432 ∘ m.z) : _ →ₐ[AlgebraicNumbers] _).toRingHom (p.coeff i) = _ from (comp_aeval_apply ..).symm, poly_coeff_le_of_mvpoly_lem_4,
    homogeneousComponent_eq_zero _ _ ((c i).1.trans_lt y), map_zero]
theorem combinatorics_graph_mem_lem_50 (h : IsMultiplicativeSpectrumPoint m R f) : Ab R fun _ V => f ∈ m.A V ⊤ := fun p a b V v => by
  obtain ⟨P, s, rfl⟩ := h
  rw [aeval_def, eval₂_eq]
  exact sum_mem fun d _ => mul_mem (m.matrix_linear_mem_lem_932 ((CoreArithmeticNs186.norm_le_lem_130 R _ (coeff_ne_zero_lem_18 (algebraMap AlgebraicNumbers ℂ) (s.2 d))).2.2.2.2.2.1 p a b V v))
    (prod_mem fun i _ => pow_mem (m.core_arithmetic_mem_lem_880 V i) _)
theorem card_iff_lem_10 (h : PolynomialRingsNs90 m R f) : Ab R fun _ V => f ∈ m.B V ⊥ := fun p a b V v => let ⟨_, q, _, c, e⟩ := h
  m.val_exists_lem_148.2 ⟨fun g y => by rw [Subgroup.mem_bot.1 y, map_one]; rfl, TensorLiouvilleNs16.T.schemes_curves_prop_of_poly_coeff_lem _ q (fun i => combinatorics_graph_mem_lem_50 (c i) p a b V v) e⟩
theorem combinatorics_graph_eq_zero_of_mvpoly_poly_lem (h : CoreArithmeticNs3162 n m.z f) : ∃ s : Finset T.R, f ∈ s ∧ s.card ≤ n ∧ (∀ r ∈ s, CoreArithmeticNs3162 n m.z r) ∧ ∀ g ∈ m.Γ, ∀ r, T.ρ g r ∈ s ↔ r ∈ s := by
  classical
  obtain ⟨p, d, c, e, o⟩ := h
  have u : ∀ r, r ∈ (p.map (aeval m.z : _ →ₐ[AlgebraicNumbers] T.R).toRingHom).roots.toFinset ↔ p.eval₂ (aeval m.z : _ →ₐ[AlgebraicNumbers] T.R) r = 0 := fun r => by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots o, Polynomial.eval₂_eq_eval_map]; rfl
  refine ⟨_, (u f).2 e, (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (Polynomial.natDegree_map_le.trans d)),
    fun r y => ⟨p, d, c, (u r).1 y, o⟩, fun g y r => ?_⟩
  have := (polynomial_rings_eq_of_mvpoly_poly_lem_418 (T.ρ g).toAlgHom m.z p).1 r
  rw [show (T.ρ g).toAlgHom ∘ m.z = m.z from funext fun i => m.core_arithmetic_mem_lem_118 i g y] at this
  rw [u, u]
  exact (Eq.congr_left this).trans (map_eq_zero_iff _ (T.ρ g).injective)
theorem polynomial_rings_prop_lem_952 (h : CoreArithmeticNs3162 n m.z f) : ∃ A, MatrixLinearNs832.ConvexMeasureSitesNs m A ∧ f ∈ T.polynomial_rings_exists_lem A ∧ A.relIndex m.Γ ∣ n.factorial := by
  classical
  obtain ⟨s, a, d, -, e⟩ := combinatorics_graph_eq_zero_of_mvpoly_poly_lem h
  let φ : m.Γ →* Equiv.Perm s := MonoidHom.toHomPerm ⟨⟨fun g r => ⟨T.ρ g r, (e g g.2 r).2 r.2⟩, funext fun r => Subtype.ext (by simp; rfl)⟩,
    fun g g' => funext fun r => Subtype.ext (artin_galois_exists_lem_764 ..)⟩
  have k : (φ.ker.map m.Γ.subtype).subgroupOf m.Γ = φ.ker := Subgroup.comap_map_eq_self_of_injective m.Γ.subtype_injective _
  obtain ⟨B, l, fx⟩ := m.polynomial_rings_lt_lem_186 fun r : s => r.1
  refine ⟨φ.ker.map m.Γ.subtype, ⟨(T.up B l.op).1 _ fun g y => ⟨⟨g, l.le y⟩, Equiv.ext fun r => Subtype.ext (fx r g y), rfl⟩,
    Subgroup.map_subtype_le _, k.symm ▸ φ.normal_ker⟩, ?_, ?_⟩
  · rintro _ ⟨g, y, rfl⟩
    exact congrArg Subtype.val (Equiv.congr_fun y ⟨f, a⟩)
  · rw [Subgroup.relIndex, k, Subgroup.index_ker]
    exact (Subgroup.card_subgroup_dvd_card _).trans (by rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_coe]; exact Nat.factorial_dvd_factorial d)
theorem sum_prod_mem_of_card_lem {σ τ : Type} [Fintype σ] [Fintype τ] (b : ContainsSpecialLinear R) (s : Fintype.card σ ≤ R) (t : Fintype.card τ ≤ R) {a : σ → ℂ} {c : τ → ℂ}
    (h : ∀ x, ArtinGaloisNs2632 ℂ R a (c x)) (k : ℕ) : CoreArithmeticNs3162 (A 18 R) a (∑ t ∈ Finset.univ.powersetCard k, ∏ x ∈ t, -c x) := by
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 b) _ 0 := ⟨s⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 b) _ 0 := ⟨t⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 b) (Fintype.card (Finset τ)) 1 := ⟨Fintype.card_finset.trans_le (absDef (coreArithmeticDef_2880 b) _ 1)⟩
  exact artin_galois_eq_lem_8528 (matrix_linear_eq_lem_11242 b (card_le_lem_12 s) (card_le_lem_12 t) (absDef (coreArithmeticDef_2880 b) _ 0) (f := fun w => ∑ t ∈ Finset.univ.powersetCard k, ∏ x ∈ t, -w.2 x) (mvpoly_poly_coeff_ne_zero_lem (coreArithmeticDef_2880 b) 8)
    fun x => h x.1 ()) ()
variable (h : MatrixLinearNs14 m R)
include h
section
variable {ι : Type} [Fintype ι] {u : ι → T.R} (c : Fintype.card ι ≤ R) (r : ∀ i, CoreArithmeticNs3162 R m.z (u i))
include c r
theorem rel (P : MvPolynomial (m.κ ⊕ ι) AlgebraicNumbers) (z : aeval (Sum.elim m.z u) P = 0) :
    P ∈ Ideal.span {Q | PolynomialRingsNs8 (A 21 R) Q ∧ aeval (Sum.elim m.z u) Q = 0} := by
  obtain ⟨ξ, g⟩ := artin_galois_exists_lem_80 m
  have e : ∀ P : MvPolynomial _ AlgebraicNumbers, aeval (Sum.elim (polynomial_rings_eq_lem_4492 m ξ) (T.ev ξ ∘ u)) P = 0 ↔ aeval (Sum.elim m.z u) P = 0 := fun P => by
    rw [← map_eq_zero_iff _ g, comp_aeval_apply]; exact Eq.congr_left (congrArg (aeval · P) (Sum.comp_elim ..).symm)
  have := core_arithmetic_eq_lem_236 h.1 h.2.1 polyIdealPrimeDef c h.2.2.2.2.2 (a := polynomial_rings_eq_lem_4492 m ξ) (c := T.ev ξ ∘ u) ⟨ξ, rfl⟩ (by
    rintro _ ⟨x, rfl⟩ P y; rw [combinatorics_graph_le_of_mvpoly_poly_lem_52, map_eq_zero_iff _ g] at y; rw [combinatorics_graph_le_of_mvpoly_poly_lem_52, y, map_zero]) (fun i => (core_arithmetic_iff_lem_1044 g).2 (r i)) P ((e P).2 z)
  exact Ideal.span_mono (fun Q q => And.intro q.1 ((e Q).1 q.2)) this
theorem combinatorics_graph_mem_lem_374 : IsArtinGaloisEqPred1512 (A 25 R) (· ∈ Set.range fun x => (polynomial_rings_eq_lem_4492 m x, fun i => T.ev x (u i))) := by
  have b := h.1
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 b) _ 0 := ⟨h.2.1⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 b) _ 0 := ⟨c⟩
  have := (CoreArithmeticNs2824.convexMeasureDef_16 (s := coreArithmeticDef_2880 b) h.2.2.2.2.2).comp
  have := fun Q : {Q : MvPolynomial _ AlgebraicNumbers // PolynomialRingsNs8 (A 21 R) Q ∧ aeval (Sum.elim m.z u) Q = 0} => (CoreArithmeticNs226.convexMeasureDef_16 (s := coreArithmeticDef_2880 b) (polynomial_rings_eq_of_mvpoly_poly_lem_200 Q.2.1)).comp
  have : IsArtinGaloisEqPred1512 (A 25 R) fun w : (m.κ → ℂ) × (ι → ℂ) => w.1 ∈ Set.range (polynomial_rings_eq_lem_4492 m) ∧
    ∀ Q : {Q : MvPolynomial _ AlgebraicNumbers // PolynomialRingsNs8 (A 21 R) Q ∧ aeval (Sum.elim m.z u) Q = 0}, aeval (Sum.elim w.1 w.2) Q.1 = 0 := polynomial_rings_mem_lem_620 (coreArithmeticDef_2880 b) 25
  refine (congrArg _ (funext fun w => propext ⟨?_, fun ⟨⟨x, y⟩, v⟩ => ?_⟩)).mpr this
  · rintro ⟨x, rfl⟩
    exact ⟨⟨x, rfl⟩, fun Q => (congrArg (aeval · Q.1) (Sum.comp_elim (T.ev x) ..).symm).trans ((comp_aeval_apply ..).symm.trans
      ((congrArg _ Q.2.2).trans (map_zero _)))⟩
  obtain ⟨B, l, fx⟩ := m.polynomial_rings_lt_lem_186 u
  obtain ⟨x', e⟩ := m.artin_galois_eq_of_prime_lem_122 (aeval (Sum.elim m.z u)) (aeval (Sum.elim w.1 w.2)) l.op (fun P => (Algebra.adjoin_le (S := SchemesCurvesNs450 B) (by
    rintro _ ⟨i | i, rfl⟩; exacts [fun g a => m.core_arithmetic_mem_lem_118 i g (l.le a), fx i])) ((Algebra.adjoin_range_eq_range_aeval AlgebraicNumbers (Sum.elim m.z u)).ge ⟨P, rfl⟩))
      (fun P z => (Ideal.span_le (I := RingHom.ker (aeval (Sum.elim w.1 w.2) : _ →ₐ[AlgebraicNumbers] ℂ))).2 (fun Q q => v ⟨Q, q⟩) (rel h c r P z)) (X ∘ .inl)
      (fun k => aeval_X _ _) (by simpa using ((m.matrix_linear_nonempty_lem_12 _).1 ⟨x, y.symm⟩).1)
  exact ⟨x', Prod.ext (funext fun i => by simpa [polynomial_rings_eq_lem_4492] using (e (X (.inl i))).symm) (funext fun i => by simpa using (e (X (.inr i))).symm)⟩
end
theorem mvpoly_poly_eq_lem_886 (r : CoreArithmeticNs3162 R m.z f) (a : f ∈ T.polynomial_rings_exists_lem m.Γ) :
    ∃ P : MvPolynomial m.κ AlgebraicNumbers, PolynomialRingsNs8 (A 46 R) P ∧ f = aeval m.z P ∧ ∀ j, T.PolynomialRingsNs64 j f → P.IsHomogeneous j := by
  have b := h.1
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 b) _ 0 := ⟨h.2.1⟩
  obtain ⟨P, e⟩ := mvpoly_poly_coeff_exists_lem_64.1 a
  have e1 : f = aeval m.z (∑ j ∈ (T.artinGaloisDef_1432 f).support, homogeneousComponent j P) := by
    refine (artin_galois_eq_lem_9130 f).symm.trans ?_
    rw [map_sum, Polynomial.eval_eq_sum]; simp only [one_pow, mul_one, ← poly_coeff_le_of_mvpoly_lem_4, e]; rfl
  have D := (CoreArithmeticNs2824.convexMeasureDef_16 (s := coreArithmeticDef_2880 b) (combinatorics_graph_mem_lem_374 h (u := fun _ : Unit => f) (absDef (coreArithmeticDef_2880 b) _ 0) fun _ => r)).comp _
    (fun w : (m.κ → ℂ) × ℂ => (w.1, fun _ => w.2)) _ (h' := .mk' (h' := .coreArithmeticDef_34))
  obtain ⟨Q, s, t, v⟩ := rep (mvpoly_poly_card_le_lem_30 b 27) (polynomial_rings_le_lem_956 _ h.2.1) (polynomial_rings_mem_lem_620 (coreArithmeticDef_2880 b) 27 (h := D)) (P := map (algebraMap AlgebraicNumbers ℂ) _) (polynomial_rings_le_lem_956 _ ((Finset.sup_mono (support_map_subset ..)).trans
    ((totalDegree_finset_sum ..).trans (Finset.sup_le fun j y => (homogeneousComponent_isHomogeneous j P).totalDegree_le.trans
      ((Polynomial.le_natDegree_of_mem_supp j y).trans (artin_galois_le_of_val_lem r)))))) fun w ⟨x, y⟩ => by
        rw [← (Prod.ext_iff.1 y).1, eval_map, ← aeval_def, combinatorics_graph_le_of_mvpoly_poly_lem_52, ← e1]; exact (congrFun (Prod.ext_iff.1 y).2 ()).symm
  refine ⟨Q, polynomial_rings_eq_lem_1320 s (IsSubmoduleIffPred42 19 27 R).le, polynomial_rings_eq_of_mvpoly_poly_lem_898 fun x => (v (_, _) ⟨x, rfl⟩).trans (combinatorics_graph_le_of_mvpoly_poly_lem_52 ..), fun j d l y => IsHomogeneous.sum _ _ j (fun i o => ?_)
    (mem_support_iff.1 (support_map_subset _ _ (t (mem_support_iff.2 y))))⟩
  rw [artin_galois_eq_lem_9866 d] at o
  exact Finset.mem_singleton.1 (Polynomial.support_monomial' _ _ o) ▸ homogeneousComponent_isHomogeneous _ P
theorem combinatorics_graph_eq_lem_3050 (r : CoreArithmeticNs3162 R m.z f) : PolynomialRingsNs90 m (A 75 R) f := by
  classical
  obtain ⟨s, a, d, q, e⟩ := combinatorics_graph_eq_zero_of_mvpoly_poly_lem r
  obtain ⟨ξ, g⟩ := artin_galois_exists_lem_80 m
  replace d := (Fintype.card_coe s).trans_le d
  obtain ⟨Q, c⟩ : ∃ Q : Polynomial T.R, Q = ∏ x : s, (.X + .C (-x.1)) := ⟨_, rfl⟩
  have dg : Q.natDegree = Fintype.card s := by
    simp only [c, map_neg, ← sub_eq_add_neg]; exact Polynomial.natDegree_finset_prod_X_sub_C_eq_card ..
  have fx : ∀ γ ∈ m.Γ, Q.map (T.ρ γ : T.R →+* T.R) = Q := fun γ y => by
    rw [c, Polynomial.map_prod]
    exact Fintype.prod_equiv ((T.ρ γ).toEquiv.subtypeEquiv fun x => (e γ y x).symm) _ _ fun x => by simp
  refine ⟨Q, c ▸ Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_add_C _, dg.trans_le (polynomial_rings_le_lem_956 _ d),
    fun i => ?_, by rw [c, Polynomial.eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ ⟨f, a⟩) (by simp)⟩
  obtain l | l := lt_or_ge (Fintype.card s) i
  · exact ⟨0, mvpoly_poly_eq_lem_294 (IsCoreArithmeticEqPred2 (mvpoly_poly_card_le_lem_30 h.1 75)), (Polynomial.coeff_eq_zero_of_natDegree_lt (dg.trans_lt l)).trans (map_zero _).symm⟩
  have k : CoreArithmeticNs3162 (A 18 (A 11 R)) (T.ev ξ ∘ m.z) (T.ev ξ (Q.coeff i)) := by
    rw [c, Finset.prod_X_add_C_coeff _ _ l]
    simp only [map_sum, map_prod, map_neg]
    exact sum_prod_mem_of_card_lem (mvpoly_poly_card_le_lem_30 h.1 11) (polynomial_rings_le_lem_956 11 h.2.1) (polynomial_rings_le_lem_956 11 d) (c := fun x : s => T.ev ξ x) (fun x => polynomial_rings_eq_lem_2256 h.1 h.2.1 ((core_arithmetic_iff_lem_1044 g).2 (q _ x.2))) _
  rw [core_arithmetic_iff_lem_1044 g, IsSubmoduleIffPred42] at k
  obtain ⟨P, u, v, -⟩ := mvpoly_poly_eq_lem_886 (mvpoly_poly_iff_lem_64 h _) k fun γ y => (Polynomial.coeff_map (T.ρ γ : T.R →+* T.R) i).symm.trans (by rw [fx γ y])
  rw [IsSubmoduleIffPred42] at u
  exact ⟨P, u, v⟩
omit h
variable (g : PolynomialRingsNs712 F)
include g
theorem polynomial_rings_eq_lem_1800 : IsMatrixLinearEqPred1538 (IsCombinatoricsGraphLePred60 F) := fun _ _ _ _ R b p q _ _ _ u v => abs_eq_lem_924 (K.R.polynomial_rings_eq_lem_1800 b p q (absDef (coreArithmeticDef_2880 b) _ 0) u v) (mvpoly_poly_le_lem_56 g R 18)
theorem artin_galois_exists_lem : IsPolynomialRingsExistsPred F := fun _ _ _ _ _ R _ b s t h p a l V v L k => K.R.artin_galois_exists_lem b s CoreArithmeticNs186.flat t h p a (((polynomial_rings_le_lem_1662 (j := 9)).trans (g.le R)).trans_lt l) V v L
  fun _ z => k (IntermediateField.subset_adjoin _ _ z)
theorem core_arithmetic_eq_lem_7616 : IsMatrixExistsPred116 (IsCombinatoricsGraphLePred60 F) := fun _ _ R h _ _ _ c r => matrix_linear_eq_lem_5486 (combinatorics_graph_mem_lem_374 h c fun i => combinatorics_graph_eq_lem_3804 (r i) (.id _ _)) (mvpoly_poly_le_lem_56 g R 25)
theorem artinGaloisDef_934 : IsMatrixLinearExistsPred330 (IsCombinatoricsGraphLePred60 F) := fun _ _ R h _ => ⟨fun _ a r => combinatorics_graph_le_lem_3154 (combinatorics_graph_eq_lem_3050 h ((core_arithmetic_iff_lem_1044 a).1 (artin_galois_eq_lem_8528 r ()))) (mvpoly_poly_le_lem_56 g R 75), fun s =>
  ⟨fun _ => abs_eq_lem_924 (polynomial_rings_eq_lem_2256 h.1 h.2.1 (combinatorics_graph_eq_lem_3804 s _)) (mvpoly_poly_le_lem_56 g R 11), card_iff_lem_10 s, fun _ _ _ a => (mvpoly_poly_eq_lem_886 h (combinatorics_graph_eq_lem_3804 s (.id _ _)) a).imp fun _ u =>
    ⟨polynomial_rings_eq_lem_1320 u.1 (mvpoly_poly_le_lem_56 g R 46), u.2.1⟩, polynomial_rings_prop_lem_952 (combinatorics_graph_eq_lem_3804 s (.id _ _))⟩⟩

end PureShimuraBounds.M.CombinatoricsGraphNs238
