import Proofs.MatrixLinear.CoreArithmeticNs2740CoeffMem142
import Proofs.ArtinGalois.CombinatoricsGraphNs618InjEq352

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PureShimura.MatrixLinearNs14.W
namespace CoreArithmeticNs2740
open MvPolynomial Set Function PureShimura.PolynomialRingsNs2190 PureShimura.ArtinGaloisNs1350 Matrix
open MatrixLinearNs2372 (ConvexMeasureNs1122)
variable {a : ComplexAnalyticNs58} {k j w e N : ℕ} {f g f' g' : a.H} {S : CoreArithmeticNs2740 a k} {x x' z z' : S.F} {κ : Type} [Fintype κ] {θ : κ → a.H} {v : κ → S.F}
  {π : S.F →+* S.F} {Γ : Subgroup a.G} {σ : ℂ ≃+* ℂ} {Λ : ℕ → Subgroup a.G} {ℛ : ℕ → a.Y → a.Y → Prop}

theorem prod_eq_lem_6 {𝒯} (b : a.MatrixLinearNs2322 Γ w θ 𝒯) (u : ∀ i, S.MatrixLinearNs910 w (v i) (θ i)) (hk : k = w * (e + 1)) {χ} (hχ : ∀ c, c ∈ χ ↔
    c.degree = Fintype.card κ + 1 ∧ ∃ A ∈ 𝒯, ∀ l ∈ A, ∃ i ∈ c.support, ∃ j, i j = l) [Fintype (Fin (e + 1) → κ)] :
    MatrixLinearNs328 (fun I : Fin (e + 1) → κ => ∏ l, θ (I l)) (fun I => ∏ l, v (I l)) Γ (Fintype.card κ + 1) χ := by
  classical
  have cn : ∀ i l, ∏ r : Fin (e + 1), θ (Fin.cons (α := fun _ => κ) i (fun _ => l) r) = θ i * θ l ^ e := fun i l => by
    simp [Fin.prod_univ_succ]
  refine ⟨fun I => ?_, ⟨b.op.1, b.idx⟩, fun I γ m => ?_, fun j f m => ?_, b.free, b.mvpolyPolyIdealDef_138, fun y => ?_,
    ⟨Nat.succ_pos _, fun c m => ((hχ c).1 m).1⟩, fun y => ?_, fun x ⟨c, m, n⟩ r => ?_⟩
  · rw [MatrixLinearNs910, map_prod, Finset.prod_congr rfl fun l _ => u (I l), mul_one, congrArg (S.ω ^ ·) hk]
    simp [Finset.prod_mul_distrib, pow_mul]
  · exact Eq.trans (by simp [hk, Finset.prod_mul_distrib, pow_mul]) (Finset.prod_congr rfl fun l _ => artin_galois_eq_lem_1762 b.toComplexAnalyticNs18 (I l) γ m)
  · obtain ⟨P, p, rfl⟩ := (b.full (j * (e + 1)) f).1 (by convert m using 1; rw [hk]; ring)
    exact (prodDef_104 p).imp fun Q q => ⟨q.1, (q.2 _ θ).symm⟩
  · obtain ⟨I, n⟩ := b.wz y
    rw [map_mul, mul_ne_zero_iff] at n
    have z : θ (I 0) ≠ 0 := fun z => n.1 (by rw [z, map_zero])
    choose t ht using S.linear_recurrence_le_lem b.toComplexAnalyticNs18 z
    refine ⟨fun i => Fin.cons (I i) fun _ => I 0, by simp [cn, n.1, -map_prod], ?_⟩
    rw [show a.deriv_dvd_lem _ = (θ (I 0) ^ e) ^ (a.n + 1) * a.deriv_dvd_lem (θ ∘ I) from S.inj (by
      rw [S.artin_galois_eq_lem_1574 (u := fun i => t (I i)) (by simp [cn, z]) fun i => by simp only [Function.comp_apply, cn, map_mul, ← ht (I i), mul_assoc],
        map_mul, S.artin_galois_eq_lem_1574 (f := θ ∘ I) z fun i => ht (I i)]
      simp only [Function.comp_apply, cn, map_mul, map_pow]
      ring)]
    simp [n.1, n.2]
  · obtain ⟨A, m, n⟩ := b.model.polynomial_rings_prop_of_mvpoly_poly_lem_412 y trivial
    obtain ⟨l, n'⟩ := ne_iff.1 (b.model.ne y trivial)
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (A.card_le_univ.trans (Nat.le_add_right _ 1))
    refine ⟨∑ i ∈ A, Finsupp.single (fun _ => i) 1 + Finsupp.single (fun _ => l) r, (hχ _).2
      ⟨by simp [hr], A, m, fun i h => ⟨fun _ => i, Finsupp.mem_support_iff.2 fun z => ?_, 0, rfl⟩⟩, fun I h => ?_⟩
    · rw [Finsupp.add_apply, Nat.add_eq_zero_iff, Finsupp.finsetSum_apply, Finset.sum_eq_zero_iff] at z
      simpa using z.1 i h
    obtain h | h := Finset.mem_union.1 (Finsupp.support_add h)
    · obtain ⟨i, h, h'⟩ := Finsupp.mem_support_finsetSum _ h
      simpa [Finset.mem_singleton.1 (Finsupp.support_single_subset h')] using Finset.prod_ne_zero_iff.1 n i h
    · simpa [Finset.mem_singleton.1 (Finsupp.support_single_subset h)] using n'
  obtain ⟨d, A, m, q⟩ := (hχ c).1 m
  obtain ⟨I, h⟩ := Finsupp.support_nonempty_iff.2 (show c ≠ 0 from fun z => by simp [z] at d)
  have hp : ∀ α : Fin (e + 1) → Fin (e + 1) → κ, (∏ i, MvPolynomial.X (α i) : MvPolynomial _ ℂ).IsHomogeneous (e + 1) :=
    fun α => by simpa using IsHomogeneous.prod .univ (fun i => MvPolynomial.X (α i)) (fun _ => 1) fun l _ => isHomogeneous_X ℂ _
  have matrix_linear_iff_lem_120 : ∀ α β : Fin (e + 1) → Fin (e + 1) → κ, ∏ i, ∏ l, θ (α i l) = ∏ i, ∏ l, θ (β i l) → ∏ i, x (α i) = ∏ i, x (β i) :=
    fun α β t => by simpa [sub_eq_zero] using r _ _ ((hp α).sub (hp β)) (by simpa [sub_eq_zero] using t)
  have x0 := pow_ne_zero e (Finset.prod_ne_zero_iff.1 ((matrix_linear_iff_lem_120 (fun i _ => I i) (fun _ => I) Finset.prod_comm).trans_ne
    (Finset.prod_ne_zero_iff.2 fun _ _ => n I h)) 0 (Finset.mem_univ _))
  have r2 : ∀ J, ∏ i, x (Fin.cons (J i) fun _ => I 0) = x J * x (fun _ => I 0) ^ e := fun J =>
    (matrix_linear_iff_lem_120 _ (Fin.cons J fun _ _ => I 0) (by
      rw [Fin.prod_univ_succ (fun i => ∏ l, θ (Fin.cons (α := fun _ => Fin (e + 1) → κ) J (fun _ _ => I 0) i l))]
      simp [cn, Finset.prod_mul_distrib, ← pow_mul, mul_comm])).trans (by simp [Fin.prod_univ_succ])
  have x1 := fun J (t : J ∈ c.support) i => Finset.prod_ne_zero_iff.1 ((r2 J).trans_ne (mul_ne_zero (n J t) x0)) i
    (Finset.mem_univ _)
  obtain ⟨y, -, s, s0, t⟩ := b.model.image (fun i => x (Fin.cons i fun _ => I 0)) (ne_iff.2 ⟨_, x1 I h 0⟩)
    ⟨A, m, Finset.prod_ne_zero_iff.2 fun l t => by
      obtain ⟨J, t', i, rfl⟩ := q l t
      exact x1 J t' i⟩ fun j P p t => (aeval_rename _ _ _).symm.trans (r j _ p.rename_isHomogeneous (by
      rw [aeval_rename, comp_def]
      simp only [cn]
      rw [matrix_linear_eq_of_mvpoly_poly_lem_112 p, wittWittMvpolyDef_10 fun y => (comp_aeval_apply θ (a.ev y) P).trans (t y trivial), zero_mul]))
  refine ⟨(Units.mk0 _ (div_ne_zero (pow_ne_zero (e + 1) s0) x0), y), fun J => mul_right_cancel₀ x0 ?_⟩
  rw [← r2, Finset.prod_congr rfl fun i _ => congrFun t (J i), pow_one, mul_assoc]
  exact Eq.trans (by simp [Finset.prod_mul_distrib, mul_comm]) (congrArg _ (div_mul_cancel₀ _ x0).symm)

def SchemesCurvesNs116 (σ : ℂ ≃+* ℂ) (ℛ : a.Y → a.Y → Prop) (f g f' g' : a.H) : Prop :=
  ∀ y y', ℛ y y' → ∃ c, c ≠ 0 ∧ a.ev y' f' = c * σ (a.ev y f) ∧ a.ev y' g' = c * σ (a.ev y g)
def PolynomialRingsNs756 (σ : ℂ ≃+* ℂ) (ℛ : ℕ → a.Y → a.Y → Prop) (x x' : S.F) : Prop := ∃ N, 0 < N ∧ ∃ f g f' g', g ≠ 0 ∧ g' ≠ 0 ∧
  S.ψ x * S.ι g = S.ι f ∧ S.ψ x' * S.ι g' = S.ι f' ∧ SchemesCurvesNs116 σ (ℛ N) f g f' g'
theorem polynomial_rings_eq_lem_6668 {c s t : ℂ} (n : c ≠ 0) (h : s = c * σ t) : t = σ.symm c⁻¹ * σ.symm s := by
  rw [← map_mul, h, inv_mul_cancel_left₀ n, σ.symm_apply_apply]
theorem PolynomialRingsNs756.symm (h : PolynomialRingsNs756 σ ℛ x x') : PolynomialRingsNs756 σ.symm (fun N => flip (ℛ N)) x' x :=
  let ⟨N, n, f, g, f', g', p, q, r, s, t⟩ := h
  ⟨N, n, f', g', f, g, q, p, s, r, fun y' y u => (t y y' u).elim fun c u => ⟨_, by simp [u.1], polynomial_rings_eq_lem_6668 u.1 u.2.1, polynomial_rings_eq_lem_6668 u.1 u.2.2⟩⟩
theorem polynomial_rings_mem_lem_414 (σ : ℂ ≃+* ℂ) {c : ℂ} (h : c ∈ AlgebraicNumbers) : σ c ∈ AlgebraicNumbers :=
  mem_algebraicClosure_iff.2 ((mem_algebraicClosure_iff.1 h).algHom σ.toRingHom.toRatAlgHom)
theorem polynomial_rings_eq_lem_3920 (c : AlgebraicNumbers) : PolynomialRingsNs756 (S := S) σ ℛ (algebraMap AlgebraicNumbers _ c) (algebraMap AlgebraicNumbers _ ⟨_, polynomial_rings_mem_lem_414 σ c.2⟩) :=
  ⟨1, one_pos, _, 1, _, 1, one_ne_zero, one_ne_zero, by simpa [MatrixLinearNs910] using (S.matrix_linear_eq_lem_6336 c).symm,
    by simpa [MatrixLinearNs910] using (S.matrix_linear_eq_lem_6336 ⟨_, polynomial_rings_mem_lem_414 σ c.2⟩).symm, fun _ _ _ => ⟨1, one_ne_zero, by simp, by simp⟩⟩
variable (m : a.MatrixLinearNs2044 σ Λ ℛ)
include m
theorem polynomial_rings_eq_lem_2836 : a.MatrixLinearNs2044 σ.symm Λ fun N => flip (ℛ N) := ⟨m.cof, fun N n => ⟨(m.tot N n).2.1, (m.tot N n).1, fun y' y u =>
  ((m.tot N n).2.2 y y' u).imp_left Iff.symm⟩, fun N n => by
    obtain ⟨w, r, θ, B, b, d, p⟩ := m.lin N n
    refine ⟨w, r, θ, σ.symm.toRingHom.mapMatrix B⁻¹, b, by rw [← RingHom.map_det]; simp [d], fun y' y u => ?_⟩
    obtain ⟨c, c0, t⟩ := p y y' u
    refine ⟨σ.symm c⁻¹, by simp [c0], _root_.funext fun i => polynomial_rings_eq_lem_6668 c0 ?_⟩
    have := congrFun (congrArg (B⁻¹ *ᵥ ·) t) i
    simp only [mulVec_mulVec, nonsing_inv_mul _ d.isUnit, one_mulVec, mulVec_smul] at this
    simpa [mulVec, dotProduct] using this⟩
theorem polynomial_rings_eq_lem_7182 (h : PolynomialRingsNs756 σ ℛ x x') (n : 0 < N) (p : S.ψ x * S.ι g = S.ι f) (t : SchemesCurvesNs116 σ (ℛ N) f g f' g') :
    S.ψ x' * S.ι g' = S.ι f' := by
  obtain ⟨L, l, f₁, g₁, f₂, g₂, -, q, r, s, t'⟩ := h
  have e : f₁ * g = f * g₁ := S.inj (by rw [map_mul, map_mul, ← p, ← r]; ring)
  refine mul_right_cancel₀ (S.matrix_linear_ne_zero_of_matrix_lem_2 q) ?_
  rw [mul_right_comm, s, ← map_mul, ← map_mul]
  refine congrArg _ (sub_eq_zero.1 (wittWittMvpolyDef_10 fun y' => ?_))
  obtain ⟨y, u⟩ := (m.tot _ (mul_pos n l)).2.1 y'
  replace u := ((m.tot _ (mul_pos n l)).2.2 y y' u).2
  obtain ⟨c, -, c1, c2⟩ := t y y' (u _ (dvd_mul_right _ _))
  obtain ⟨d, -, d1, d2⟩ := t' y y' (u _ (dvd_mul_left _ _))
  have := congrArg (fun f => σ (a.ev y f)) e
  simp only [map_mul, map_sub, c1, c2, d1, d2] at this ⊢
  linear_combination c * d * this
theorem core_arithmetic_eq_lem_17026 (h : PolynomialRingsNs756 σ ℛ x x') (h' : PolynomialRingsNs756 σ ℛ x z') : x' = z' :=
  let ⟨_, n, _, _, _, _, _, q, r, s, t⟩ := h'
  S.ψ.injective (mul_right_cancel₀ (S.matrix_linear_ne_zero_of_matrix_lem_2 q) ((polynomial_rings_eq_lem_7182 m h n r t).trans s.symm))
theorem polynomial_rings_eq_lem_3704 (h : PolynomialRingsNs756 σ ℛ x x') (h' : PolynomialRingsNs756 σ ℛ z z') : PolynomialRingsNs756 σ ℛ (x + z) (x' + z') ∧ PolynomialRingsNs756 σ ℛ (x * z) (x' * z') := by
  obtain ⟨N, n, f, g, f', g', p, q, r, s, t⟩ := h
  obtain ⟨L, l, f₁, g₁, f₂, g₂, p', q', r', s', t'⟩ := h'
  refine ⟨⟨_, mul_pos n l, f * g₁ + g * f₁, _, f' * g₂ + g' * f₂, _, mul_ne_zero p p', mul_ne_zero q q', ?_, ?_, ?_⟩,
    ⟨_, mul_pos n l, f * f₁, _, f' * f₂, _, mul_ne_zero p p', mul_ne_zero q q', ?_, ?_, ?_⟩⟩
  all_goals first
    | intro y y' u
      replace u := ((m.tot _ (mul_pos n l)).2.2 y y' u).2
      obtain ⟨c, c0, c1, c2⟩ := t y y' (u _ (dvd_mul_right _ _))
      obtain ⟨d, d0, d1, d2⟩ := t' y y' (u _ (dvd_mul_left _ _))
      refine ⟨c * d, mul_ne_zero c0 d0, ?_, ?_⟩ <;> simp only [map_mul, map_add, c1, c2, d1, d2] <;> ring
    | simp only [map_mul, map_add, ← r, ← s, ← r', ← s']
      ring
theorem matrix_linear_exists_lem_1406 (n : 0 < N) (u : a.ArtinGaloisNs1316 (Λ N) w f) (u' : a.ArtinGaloisNs1316 (Λ N) w g) : ∃ l w' f' g', Λ N ∈ a.Op ∧ a.ArtinGaloisNs1316 (Λ N) w' f' ∧
    a.ArtinGaloisNs1316 (Λ N) w' g' ∧ SchemesCurvesNs116 σ (ℛ N) (f * g ^ l) (g * g ^ l) f' g' := by
  obtain ⟨l, r, θ, B, b, -, p⟩ := m.lin N n
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_one.2 b.op.2
  have q : ∀ f, a.ArtinGaloisNs1316 (Λ N) w f → ∃ f', a.ArtinGaloisNs1316 (Λ N) ((l + 1) * w) f' ∧ ∀ y y' (c : ℂ), (B *ᵥ fun i => a.ev y' (θ i)) =
      c • (fun i => σ (a.ev y (θ i))) → a.ev y' f' = c ^ w * σ (a.ev y (f * g ^ l)) := fun f u => by
    obtain ⟨P, p1, p2⟩ := (b.full w (f * g ^ l)).1 (by convert witt_subspace_eq_lem_688 u (mvpoly_poly_weighted_homog_eq_lem_16 u' l) using 1; ring)
    refine ⟨_, artin_galois_prop_of_mvpoly_poly_lem_408 (θ := fun i => ∑ t, B i t • θ t) (fun i γ h => by
      simp only [map_sum, map_smul, Finset.mul_sum, mul_smul_comm, artin_galois_eq_lem_1762 b _ γ h]) (p1.map σ.toRingHom), fun y y' c h => ?_⟩
    rw [p2, comp_aeval_apply, comp_aeval_apply, show σ (aeval _ P) = aeval _ (map σ.toRingHom P) from map_eval σ.toRingHom _ P,
      mul_comm, ← matrix_linear_eq_of_mvpoly_poly_lem_112 (p1.map _)]
    exact congrArg (aeval · _) (_root_.funext fun i => by simpa [mulVec, dotProduct, mul_comm c] using congrFun h i)
  obtain ⟨f', a1, a2⟩ := q f u
  obtain ⟨g', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := q g u'
  exact ⟨l, _, f', g', b.op.1, a1, mvpoly_poly_eq_lem_1986, fun y y' h => (p y y' h).elim fun c h =>
    ⟨_, pow_ne_zero w h.1, a2 y y' c h.2, polynomial_rings_eq_lem_4406 y y' c h.2⟩⟩
theorem polynomial_rings_exists_lem_590 (x : S.F) : ∃ x', PolynomialRingsNs756 σ ℛ x x' := by
  obtain ⟨A, w, f, g, u, e⟩ := (S.mem _).1 ⟨x, rfl⟩
  obtain ⟨N, n, l⟩ := m.cof A u.1.1
  obtain ⟨l, w', f', g', o, a1, a2, t⟩ := matrix_linear_exists_lem_1406 m n (core_arithmetic_eq_lem_3866 u.2.1 l) (core_arithmetic_eq_lem_3866 u.1.2.1 l)
  have matrixLinearDef_936 := mul_ne_zero u.1.2.2 (pow_ne_zero l u.1.2.2)
  have g1 : g' ≠ 0 := fun z => matrixLinearDef_936 (wittWittMvpolyDef_10 fun y => ((m.tot N n).1 y).elim fun y' r => (t y y' r).elim fun c h => by
    simpa [z, h.1, -map_mul] using h.2.2)
  refine ((S.mem (S.ι f' / S.ι g')).2 ⟨_, w', f', g', ⟨⟨o, a2, g1⟩, a1, fun y' h => ?_⟩, div_mul_cancel₀ _ (S.matrix_linear_ne_zero_of_matrix_lem_2 g1)⟩).imp
    fun x' h => ⟨N, n, _, _, f', g', matrixLinearDef_936, g1, by rw [map_mul, map_mul, ← e, mul_assoc], by rw [h, div_mul_cancel₀ _ (S.matrix_linear_ne_zero_of_matrix_lem_2 g1)], t⟩
  obtain ⟨y, r⟩ := (m.tot N n).2.1 y'
  obtain ⟨c, c0, c1, c2⟩ := t y y' r
  rw [c1, c2, mul_div_mul_left _ _ c0, ← map_div₀]
  exact polynomial_rings_mem_lem_414 σ ((u.mul (artin_galois_eq_zero_lem_56 ⟨u.1.1, mvpoly_poly_weighted_homog_eq_lem_16 u.1.2.1 l, pow_ne_zero l u.1.2.2⟩)).2.2 y (((m.tot N n).2.2 y y' r).1.2 h))
theorem polynomial_rings_eq_lem_2074 : ∃ π : S.F →+* S.F, ∀ x, PolynomialRingsNs756 σ ℛ x (π x) := by
  choose π p using polynomial_rings_exists_lem_590 (S := S) m
  exact ⟨.mk' ⟨⟨π, core_arithmetic_eq_lem_17026 m (p 1) ⟨1, one_pos, 1, 1, 1, 1, one_ne_zero, one_ne_zero, by simp, by simp,
    fun _ _ _ => ⟨1, by simp⟩⟩⟩, fun x z => core_arithmetic_eq_lem_17026 m (p _) (polynomial_rings_eq_lem_3704 m (p x) (p z)).2⟩
    fun x z => core_arithmetic_eq_lem_17026 m (p _) (polynomial_rings_eq_lem_3704 m (p x) (p z)).1, p⟩
variable {χ : Finset (κ →₀ ℕ)} (b : MatrixLinearNs328 θ v Γ e χ) (p : ∀ x, PolynomialRingsNs756 σ ℛ x (π x)) (fx : ∀ i, π (v i) * S.matrix_linear_eq_lem_128 π ^ k = v i)
include b p fx
omit m p in
theorem polynomial_rings_mem_lem_60 (i : κ) : absDef_436 π (b.re i).prod_eq_lem_2.1 = (b.re i).prod_eq_lem_2.1 := (matrix_linear_eq_lem_3928 _ _ _ 1).trans (congrArg _ (by rw [pow_one, fx]))
theorem artin_galois_exists_of_submodule_lem : ∀ P ∈ S.R, absDef_436 π P ∈ S.R := fun P u => by
  let ψ : S.T.R →+* Polynomial S.F := (absDef_436 π).comp S.R.val.toRingHom
  exact artin_galois_mem_lem_808 ((b.finrankDef_12.artin_galois_mem_lem_254 ⟨P, u⟩).map_of_comp_eq ((ψ.comp (b.finrankDef_12.A ⊤ ⊤).subtype).codRestrict S.R fun y => b.finrankDef_12.core_arithmetic_le_lem_2526
    (S := S.R.toSubring.comap ψ) (fun c _ => (congrArg (· ∈ S.R) ((matrix_linear_ne_zero_lem_512 c).trans (congrArg _
      (core_arithmetic_eq_lem_17026 m (p _) (polynomial_rings_eq_lem_3920 c))))).mpr (S.R.algebraMap_mem _)) (fun i => (congrArg (· ∈ S.R) (polynomial_rings_mem_lem_60 b fx i)).mpr (b.re i).prod_eq_lem_2.2)
      y.2) ψ rfl)
theorem matrix_linear_eq_lem_120 {Φ : S.R ≃+* S.R} (h : ∀ P, (Φ P).1 = absDef_436 π P.1) (n : 0 < N) (l : Λ N ≤ Γ) {y y' : S.X} (r : ℛ N y.2 y'.2) {c : ℂ}
    (q : ∀ i, a.ev y'.2 (θ i) = c * σ (a.ev y.2 (θ i))) (s : c * y'.1.1 = σ y.1.1) (f : S.R) (u : ∀ γ ∈ Λ N, S.matrixLinearDef_204 γ f = f) :
    ev y' (Φ f) = σ (ev y f) := by
  rw [mvpoly_poly_eq_lem_348 f, map_sum, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨I, z, -⟩ := b.wz y.2
  have z0 : θ (I 0) ≠ 0 := fun t => z (by rw [t, map_zero])
  have r1 := (mul_one k ▸ b.re (I 0) :).pow j
  obtain ⟨l, -, f', g', -, -, -, t⟩ := matrix_linear_exists_lem_1406 m n (coeff_eq_lem_44 u j) (mvpoly_poly_weighted_homog_eq_lem_16 (mul_one k ▸ core_arithmetic_eq_lem_3866 (b.polynomial_rings_iff_lem_218 (I 0)) l :) j)
  have e1 := polynomial_rings_eq_lem_7182 m (p (f.1.coeff j / v (I 0) ^ j)) n (by
    rw [map_mul, map_mul, ← mul_assoc, (coeff_eq_lem_472 f j).core_arithmetic_eq_lem_300 r1 (pow_ne_zero _ z0)]) t
  have e2 := (h (coeff_eq_lem_472 f j).prod_eq_lem_2).trans (matrix_linear_eq_lem_3928 _ _ _ j)
  have r2 := coeff_eq_lem_472 (Φ (coeff_eq_lem_472 f j).prod_eq_lem_2) j
  rw [e2, Polynomial.coeff_monomial_same] at r2
  obtain ⟨d, d0, d1, d2⟩ := t _ _ r
  have matrix_linear_eq_lem_9940 := congrArg (a.ev y'.2) (S.inj (show S.ι ((S.r (Φ (coeff_eq_lem_472 f j).prod_eq_lem_2)).coeff j * g') = S.ι (f' * θ (I 0) ^ j) by
    have matrix_linear_eq_lem_662 : π (f.1.coeff j) * (S.matrix_linear_eq_lem_128 π ^ k) ^ j = π (f.1.coeff j / v (I 0) ^ j) * v (I 0) ^ j := by
      rw [map_div₀, div_mul_eq_mul_div, eq_div_iff ((map_ne_zero π).2 (mt r1.z.2 (pow_ne_zero _ z0))), map_pow, mul_assoc,
        ← mul_pow, mul_comm (S.matrix_linear_eq_lem_128 π ^ k), fx]
    rw [map_mul, map_mul, ← e1, r1, r2, matrix_linear_eq_lem_662, map_mul]
    ring))
  rw [matrix_linear_iff_lem_1062 r2 e2, matrix_linear_iff_lem_1062 (coeff_eq_lem_472 f j) rfl, map_mul, map_pow, ← s]
  refine mul_right_cancel₀ (d2.trans_ne (mul_ne_zero d0 (by simp [z]))) ?_
  rw [mul_right_comm, ← map_mul, matrix_linear_eq_lem_9940]
  simp only [map_mul, map_pow, d1, d2, q]
  ring
end CoreArithmeticNs2740

theorem matrix_linear_le_lem_224 : IsSubmoduleExistsPred114 := fun a k c => by
  classical
  obtain ⟨S⟩ := artin_galois_eq_lem_3596 c
  refine ⟨S.T, rfl, ⟨⟨.refl _, .refl _, fun _ _ _ => rfl, fun γ y => ⟨S.subsetEqualIndicator γ y, Prod.ext (mul_div_cancel _ _).symm rfl, rfl⟩,
    fun _ => Iff.rfl, ⟨fun γ => S.matrix_linear_prop_lem_62 (fun _ => rfl) fun c => ⟨c, rfl, CoreArithmeticNs2740.matrix_linear_mem_lem_1940 γ c⟩, rfl⟩,
    fun b => ⟨(S.r b).eval 1, fun y => (Polynomial.eval₂_at_one (a.ev y).toRingHom).symm⟩, fun A o i f m => ?_,
    fun Γ w κ _ θ 𝒯 e b hk => ?_⟩⟩⟩
  · obtain ⟨l, c, x, h, q, rfl⟩ := S.log_height_log_le_lem_8 o m
    exact ⟨l, c, fun t => (q t).1.prod_eq_lem_2, fun t => ⟨CoreArithmeticNs2740.matrix_linear_le_lem_12.2 ⟨_, _, (q t).1, rfl⟩, fun γ g => Subtype.ext ((S.matrix_linear_eq_lem_5440 γ rfl).trans
      (congrArg _ ((q t).2 γ g)))⟩, fun y => (map_sum _ _ _).trans (Finset.sum_congr rfl fun t _ => (map_smul _ _ _).trans
        (congrArg _ ((CoreArithmeticNs2740.matrix_linear_iff_lem_1062 (q t).1 rfl (1, y)).trans ((congrArg _ (one_pow i)).trans (mul_one _))).symm))⟩
  replace hk : k = w * (e + 1) := hk
  obtain ⟨v, u, E, fx⟩ := S.IsIdealAbsExistsPred b.toComplexAnalyticNs18
  obtain ⟨χ, hχ⟩ : ∃ χ : Finset ((Fin (e + 1) → κ) →₀ ℕ), ∀ c, c ∈ χ ↔
      c.degree = Fintype.card κ + 1 ∧ ∃ A ∈ 𝒯, ∀ l ∈ A, ∃ i ∈ c.support, ∃ j, i j = l :=
    ⟨_, fun _ => Finset.mem_filter.trans (and_congr_left' (Finsupp.finite_of_degree_eq _).mem_toFinset)⟩
  have m := CoreArithmeticNs2740.prod_eq_lem_6 b u hk hχ
  refine ⟨m.finrankDef_12, .refl _, fun _ => Iff.rfl, fun y i => (CoreArithmeticNs2740.matrix_linear_iff_lem_1062 (m.re i) rfl (1, y)).trans ((congrArg _ (one_pow 1)).trans
    ((mul_one _).trans (map_prod _ _ _))), fun A _ => A.card_le_univ.trans (Nat.le_succ _), hχ, E, fun σ Λ ℛ s r l p => ?_⟩
  have key : ∀ (σ : ℂ ≃+* ℂ) ℛ, (∀ c ∈ E, σ c.1 = c.1) → a.MatrixLinearNs2044 σ Λ ℛ → (∀ y y', ℛ 1 y y' →
      MatrixLinearNs2372.ConvexMeasureNs1122 (fun i => σ (a.ev y (θ i))) fun i => a.ev y' (θ i)) → ∃ π : S.F →+* S.F, (∀ x, CoreArithmeticNs2740.PolynomialRingsNs756 σ ℛ x (π x)) ∧
        ∀ I : Fin (e + 1) → κ, π (∏ l, v (I l)) * S.matrix_linear_eq_lem_128 π ^ k = ∏ l, v (I l) := fun σ ℛ s r p =>
    (CoreArithmeticNs2740.polynomial_rings_eq_lem_2074 r).imp fun π q => ⟨q, fun I => Eq.trans (by
      rw [congrArg (S.matrix_linear_eq_lem_128 π ^ ·) hk]; simp [Finset.prod_mul_distrib, pow_mul]) (Finset.prod_congr rfl fun t _ => fx π
      (fun c h => (CoreArithmeticNs2740.core_arithmetic_eq_lem_17026 r (q _) (CoreArithmeticNs2740.polynomial_rings_eq_lem_3920 c)).trans (congrArg _ (Subtype.ext (s c h)))) (fun i j x n h => CoreArithmeticNs2740.core_arithmetic_eq_lem_17026 r (q x)
        ⟨1, one_pos, _, _, _, _, n, n, h, h, fun y y' z => (p y y' z).imp fun c z =>
          ⟨z.1, congrFun z.2 i, congrFun z.2 j⟩⟩) (I t))⟩
  obtain ⟨π, q, f⟩ := key σ ℛ s r p
  obtain ⟨π', q', f'⟩ := key σ.symm _ (fun c h => σ.symm_apply_eq.2 (s c h).symm) (CoreArithmeticNs2740.polynomial_rings_eq_lem_2836 r) fun y' y z =>
    (p y y' z).elim fun c z => ⟨σ.symm c⁻¹, by simp [z.1], funext fun i => CoreArithmeticNs2740.polynomial_rings_eq_lem_6668 z.1 (congrFun z.2 i)⟩
  refine ⟨CoreArithmeticNs2740.polynomial_rings_eq_lem_90 (fun x => CoreArithmeticNs2740.core_arithmetic_eq_lem_17026 r (q _) (q' x).symm) (fun x => CoreArithmeticNs2740.core_arithmetic_eq_lem_17026 (CoreArithmeticNs2740.polynomial_rings_eq_lem_2836 r) (q' _) (q x).symm)
    (CoreArithmeticNs2740.artin_galois_exists_of_submodule_lem r m q f) (CoreArithmeticNs2740.artin_galois_exists_of_submodule_lem (CoreArithmeticNs2740.polynomial_rings_eq_lem_2836 r) m q' f'), S.matrix_linear_prop_lem_62 (fun _ => rfl) fun c => ⟨_, rfl, CoreArithmeticNs2740.core_arithmetic_eq_lem_17026 r (q _) (CoreArithmeticNs2740.polynomial_rings_eq_lem_3920 c)⟩,
    fun i => Subtype.ext (CoreArithmeticNs2740.polynomial_rings_mem_lem_60 m f i), fun N A n h y y' t t' z => ?_⟩
  obtain ⟨c, c0, d⟩ := p y y' (((r.tot N n).2.2 y y' z).2 1 (one_dvd N))
  have c1 := mul_ne_zero (pow_ne_zero (e + 1) c0) t'.ne_zero
  refine ⟨.mk0 _ (div_ne_zero ((map_ne_zero σ).2 t.ne_zero) c1), fun g z' => CoreArithmeticNs2740.matrix_linear_eq_lem_120 r m q f (fun _ => rfl) n (l N)
    (y := (t, y)) (c := c ^ (e + 1)) z (fun I => ?_) ((mul_left_comm _ _ _).trans (div_mul_cancel₀ _ c1)) g
    fun γ o => z' γ (h γ o)⟩
  show a.ev y' _ = _ * σ (a.ev y _)
  simp [fun i => show a.ev y' (θ i) = c * σ (a.ev y (θ i)) from congrFun d i, Finset.prod_mul_distrib]

end PureShimura.MatrixLinearNs14.W
