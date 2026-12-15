import Proofs.MatrixLinear.BSpec

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs14.B
open PureShimura.ArtinGaloisNs1350 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618 PureShimura.ArtinGaloisNs1350.CombinatoricsGraphNs618.MatrixLinearNs1644 PureShimura.TensorLiouvilleNs16.T
variable {T : CombinatoricsGraphNs618} {m : T.MatrixLinearNs1644} {V : ValuationSubring ℂ} {A : Subgroup T.G} {K : IntermediateField ℚ ℂ} {p : ℕ} {G : T.X → ℂ}

theorem separable_eq_of_matrix_prod_lem {A B : Type} [CommRing A] [CommRing B] {f : A →+* B} {t : B} (h : ((algebraMap B (Localization.Away t)).comp f).Etale) :
    ∃ (n : ℕ) (ι : Type) (_ : Fintype ι) (x y : ι → B), ∀ φ ψ : B →+* ℂ, φ t ≠ 0 → ψ t ≠ 0 → φ.comp f = ψ.comp f →
      (φ = ψ → ∑ i, φ (x i) * ψ (y i) = φ t ^ n * ψ t ^ n) ∧ (φ ≠ ψ → ∑ i, φ (x i) * ψ (y i) = 0) := by
  letI := ((algebraMap B (Localization.Away t)).comp f).toAlgebra
  haveI : Algebra.Etale A (Localization.Away t) := RingHom.etale_algebraMap.1 h
  obtain ⟨τ, a, b⟩ := Algebra.FormallyUnramified.iff_exists_tensorProduct.1
    (inferInstance : Algebra.FormallyUnramified A (Localization.Away t))
  obtain ⟨S, rfl⟩ := TensorProduct.exists_finset τ
  obtain ⟨⟨_, n, rfl⟩, c⟩ := IsLocalization.exist_integer_multiples_of_finite (.powers t) (Sum.elim (fun i : S => i.1.1) fun i : S => i.1.2)
  choose z c using c
  refine ⟨n, S, inferInstance, z ∘ .inl, z ∘ .inr, fun φ ψ u v e => ?_⟩
  letI := (φ.comp f).toAlgebra
  let φ' : Localization.Away t →ₐ[A] ℂ := ⟨IsLocalization.Away.lift t u.isUnit, fun _ => IsLocalization.Away.lift_eq _ _ _⟩
  let ψ' : Localization.Away t →ₐ[A] ℂ := ⟨IsLocalization.Away.lift t v.isUnit, fun a =>
    (IsLocalization.Away.lift_eq _ _ _).trans (RingHom.congr_fun e a).symm⟩
  have i : ∀ s, φ' (algebraMap B _ s) = φ s := IsLocalization.Away.lift_eq t u.isUnit
  have j : ∀ s, ψ' (algebraMap B _ s) = ψ s := IsLocalization.Away.lift_eq t v.isUnit
  have k : ∑ i, φ (z (.inl i)) * ψ (z (.inr i)) = φ t ^ n * ψ t ^ n * ∑ i ∈ S, φ' i.1 * ψ' i.2 := by
    rw [← Finset.sum_coe_sort S, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← i (z _), ← j (z _), c, c, Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, i, j, map_pow, map_pow, mul_mul_mul_comm]; rfl
  refine ⟨fun q => k.trans ?_, fun q => k.trans (mul_eq_zero_of_right _ (by_contra fun n => q (RingHom.ext fun s => ?_)))⟩
  · subst q
    rw [show ∑ i ∈ S, φ' i.1 * ψ' i.2 = 1 by simpa using congrArg φ' b, mul_one]
  · have := congrArg (Algebra.TensorProduct.productMap φ' ψ') (a (algebraMap B _ s))
    rw [map_mul, map_zero, mul_eq_zero, or_iff_left (by simpa using n)] at this
    exact (by simpa [sub_eq_zero, i, j] using this : ψ s = φ s).symm
variable {π : Matrix (Fin (T.n + 1)) m.κ ℤ} {s : m.κ → ℤ} (h : m.CoreArithmeticNs3170 V K π s p) (hp : p.Prime)
include h hp
theorem artinGaloisDef_1594 {a : m.A V ⊤} (n : a ∉ m.coreArithmeticDef_62 V ⊤) : ∃ x, m.ArtinGaloisNs1088 V x ∧ m.WittSubspaceNs42 AlgebraicNumbers x ∧ V.valuation (T.ev x a) = 1 := by
  obtain ⟨w, u⟩ := h.matrix_linear_dvd_of_ideal_prime_lem
  letI := (T.ι.comp (algebraMap AlgebraicNumbers T.R)).toAlgebra
  let r : Option m.κ → m.A V ⊤ := fun o => o.elim a fun i => ⟨_, m.core_arithmetic_mem_lem_880 V i⟩
  obtain ⟨y, core_arithmetic_le_lem_1694, y2⟩ := mvpoly_poly_eq_zero_lem_220 (K := AlgebraicNumbers) w hp.ne_zero (by simpa using (u.val_iff_lem_138 p).2 (by simpa using h.polynomial_rings_eq_zero_of_inj_lem_4.1))
    (fun o => T.ι (r o)) fun o => (u _).1
  have h_val_hyp_172 : ∀ o, w.valuation (T.ι (r o)) = 1 → V.valuation (y o) = 1 := fun o q =>
    (mvpoly_poly_tot_deg_iff_lem_10 V ((u.IsAbelianHeightsLePred24 _).1 (y2 o).1)).2 fun l => q.not_lt ((y2 o).2.1 ((u.val_iff_lem_138 _).2 l))
  obtain ⟨c, k, v⟩ := h.val_exists_lem_72 u
  replace v := fun i q => h_val_hyp_172 (some i) ((supp_val_iff_lem_2 T.ι w (fun i => (u (r (some i))).1) c).1 v i q)
  obtain ⟨x, e⟩ := m.artin_galois_eq_of_prime_lem_122 (MvPolynomial.aeval fun o => (r o).1) ((Algebra.ofId AlgebraicNumbers ℂ).comp (MvPolynomial.aeval y)) m.op.1 (fun P =>
    (Algebra.adjoin_le (S := SchemesCurvesNs450 m.Γ) (Set.range_subset_iff.2 fun o => m.artin_galois_mem_lem_1256 (r o).2)) ((Algebra.adjoin_range_eq_range_aeval _ _).ge ⟨P, rfl⟩))
    (fun P z => by
      have := MvPolynomial.comp_aeval_apply (f := fun o => (r o).1) (⟨T.ι, fun _ => rfl⟩ : T.R →ₐ[AlgebraicNumbers] T.Ω) P
      rw [z, map_zero] at this
      rw [AlgHom.comp_apply, core_arithmetic_le_lem_1694 _ this.symm, map_zero]) (fun i => .X (some i)) (fun i => MvPolynomial.aeval_X _ _)
    ⟨c, k, fun i q => by simpa using core_arithmetic_ne_zero_lem_16 (v i q)⟩
  replace e : ∀ o, T.ev x (r o) = y o := fun o => by simpa using (e (.X o)).symm
  exact ⟨x, supp_val_iff_lem.2 ⟨fun i => Set.mem_of_eq_of_mem (e (some i)) ((u.IsAbelianHeightsLePred24 _).1 (y2 _).1), c, k, fun i q => (congrArg _ (e (some i))).trans
    (v i q)⟩, fun i => Set.mem_of_eq_of_mem (e (some i)) (y _).2, (congrArg _ (e none)).trans (h_val_hyp_172 none (u.tensor_liouville_prop_lem_2 n))⟩
theorem supp_sum_mem_of_val_lem {a : m.A V ⊤} (n : a ∉ m.coreArithmeticDef_62 V ⊤) (k : G ∈ TensorLiouvilleNs180 T) (i : ∀ g ∈ m.Γ, ∀ x, G (g • x) = G x)
    (b : ∀ x, m.ArtinGaloisNs1088 V x → m.WittSubspaceNs42 AlgebraicNumbers x → V.valuation (T.ev x a) = 1 → G x ∈ V) :
    ∃ l : T.R →₀ ℂ, (∀ u ∈ l.support, l u ∈ V ∧ u ∈ m.A V ⊤) ∧ ∀ x, G x = ∑ u ∈ l.support, l u * T.ev x u := by
  classical
  obtain ⟨S, li, e⟩ := h.deriv_eq_of_has_deriv_lem
  replace e := e ⊤ le_top
  have ind : ∀ (N : AddSubgroup T.R), S ⊆ N → (∀ c : AlgebraicNumbers, c.1 ∈ V → ∀ f ∈ N, c • f ∈ N) → ∀ f ∈ m.A V ⊤, f ∈ N := fun N a b f q =>
    Submodule.span_induction (p := fun f _ => f ∈ N) a (zero_mem _) (fun _ _ _ _ => add_mem) (by
      rintro ⟨_, c, q, rfl⟩ x _ r; exact Set.mem_of_eq_of_mem (Algebra.smul_def c x).symm (b c q.1 x r)) ((e f).1 q)
  obtain ⟨r, c, f, fx, q⟩ := sum_exists_lem_60 k i
  obtain ⟨l, l1, rfl⟩ := (Finsupp.mem_span_image_iff_linearCombination ℂ (v := fun f x => T.ev x f) (s := S) (x := G)).1 (by
    let N := ((Submodule.span ℂ ((fun f x => T.ev x f) '' S)).restrictScalars AlgebraicNumbers).comap (LinearMap.pi fun x => (T.ev x).toLinearMap)
    rw [show G = ∑ i, c i • fun x => T.ev x (f i) from funext fun x => by simp [q]]
    refine sum_mem fun i _ => Submodule.smul_mem _ _ (show f i ∈ N from ?_)
    obtain ⟨d, g, -, z⟩ := h.cont_eq_lem (fx i)
    exact z ▸ N.smul_mem d (ind N.toAddSubgroup (fun _ t => Submodule.subset_span ⟨_, t, rfl⟩) (fun c _ _ => N.smul_mem c) _ g.2))
  have sqrtNormIntegralDef : ∀ u ∈ l.support, u ∈ m.A V ⊤ := fun u t => (e u).2 (Submodule.subset_span (l1 t))
  have ev : ∀ x, Finsupp.linearCombination ℂ (fun f x => T.ev x f) l x = ∑ u ∈ l.support, l u * T.ev x u := fun x => by
    simp [Finsupp.linearCombination_apply, Finsupp.sum]
  refine ⟨l, fun u t => ⟨?_, sqrtNormIntegralDef u t⟩, ev⟩
  obtain ⟨u₀, t₀, IsMatrixLinearLePred76⟩ := l.support.exists_max_image (fun u => V.valuation (l u)) ⟨u, t⟩
  have n₀ := Finsupp.mem_support_iff.1 t₀
  obtain ⟨d, d1, d2, d3⟩ := tensor_liouville_le_lem_2 (V := V) (fun u : l.support => ⟨l u / l u₀, (V.valuation_le_one_iff _).1 (by
    rw [map_div₀]; exact div_le_one_of_le₀ (IsMatrixLinearLePred76 u u.2) zero_le)⟩) (Pi.single ⟨u₀, t₀⟩ 1) (by simp [Pi.single_apply, apply_ite Subtype.val, n₀])
  obtain ⟨ρ, r1, r2⟩ := LinearMap.exists_extend_of_notMem (0 : _ →ₗ[AlgebraicNumbers] AlgebraicNumbers) (li.notMem_span (l1 t₀)) 1
  have matrix_linear_le_lem_238 : ∀ u ∈ S, ρ u = if u = u₀ then 1 else 0 := fun u t => by
    split_ifs with z
    exacts [z ▸ r2, LinearMap.congr_fun r1 ⟨u, Submodule.subset_span ⟨u, ⟨t, z⟩, rfl⟩⟩]
  have g1 : ∑ u, d u • u.1 ∈ m.A V ⊤ := sum_mem fun u _ => Algebra.smul_def (d u) u.1 ▸ mul_mem (m.matrix_linear_mem_lem_932 (d1 u)) (sqrtNormIntegralDef u u.2)
  obtain ⟨x, x1, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916⟩ := artinGaloisDef_1594 h hp (a := a * ⟨_, g1⟩) fun z => (h.mvpoly_poly_ideal_eq_zero_lem_18.mem_or_mem z).elim n fun z => by
    obtain ⟨w, u⟩ := h.matrix_linear_dvd_of_ideal_prime_lem
    obtain ⟨c, g, g2, coreArithmeticDef_2204⟩ := h.cont_eq_lem (m.artin_galois_mem_lem_1256 g1)
    have := (u _).2.2 z
    simp only [coreArithmeticDef_2204, Algebra.smul_def c, map_mul, u.tensor_liouville_prop_lem_2 g2, mul_one, u.val_iff_lem_138] at this
    have artin_galois_eq_lem_10278 : (ρ g).1 ∈ V := ind (V.toSubring.toAddSubgroup.comap ((Algebra.linearMap AlgebraicNumbers ℂ).comp ρ).toAddMonoidHom) (fun u t => by
      change (ρ u).1 ∈ V; rw [matrix_linear_le_lem_238 u t]; split_ifs; exacts [V.one_mem, V.zero_mem]) (fun c t f z => by
        change (ρ _).1 ∈ V; rw [map_smul]; exact mul_mem t z) _ g.2
    refine this.ne (val_mem_lem_88 ((V.valuation_le_one_iff _).1 this.le) artin_galois_eq_lem_10278 ((congrArg _ ?_).trans d2)).1
    refine (congrArg Subtype.val ((ρ.map_smul c g).symm.trans (congrArg ρ coreArithmeticDef_2204.symm))).trans ?_
    rw [map_sum, AddSubmonoidClass.coe_finset_sum]
    exact Finset.sum_congr rfl fun u _ => by simp [matrix_linear_le_lem_238 u (l1 u.2), Pi.single_apply, apply_ite Subtype.val, Subtype.ext_iff]
  obtain ⟨core_arithmetic_le_lem_5916, core_arithmetic_le_lem_306⟩ := val_mem_lem_88 (m.artin_galois_mem_lem_456 x1.1 _ a.2) (m.artin_galois_mem_lem_456 x1.1 _ g1) ((congrArg _ (map_mul _ _ _)).symm.trans core_arithmetic_le_lem_5916)
  have := d3 (fun u => ⟨_, m.artin_galois_mem_lem_456 x1.1 _ (sqrtNormIntegralDef u u.2)⟩) (fun u => mem_algebraicClosure_iff.2 (artin_galois_eq_lem_9266 core_arithmetic_le_lem_5742 _)) (by simpa [Algebra.smul_def] using core_arithmetic_le_lem_306)
  simp only [div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_coe_sort _ fun u => l u * T.ev x u, ← ev, map_div₀] at this
  exact (V.valuation_le_one_iff _).1 ((IsMatrixLinearLePred76 u t).trans ((eq_of_div_eq_one this).ge.trans ((V.valuation_le_one_iff _).2 (b x x1 core_arithmetic_le_lem_5742 core_arithmetic_le_lem_5916))))
omit h hp
theorem artin_galois_eq_lem_2278 : IsValSumExistsPred := by
  rintro T m V p ⟨hp, K, π, s, -, h⟩ A o le ⟨l, measurableDef_2⟩ u hu ⟨x₀, i₀, j₀⟩ r a f fx IsMvpolyPolyCardExistsPred10 c k
  obtain ⟨n, ι, _, x, y, e⟩ := separable_eq_of_matrix_prod_lem (artin_galois_prop_lem_650 (measurableDef_2 c k ⟨_, m.matrix_linear_mem_lem_1684 V c⟩ rfl).1)
  rw [convex_measure_eq_lem_2054] at e
  haveI := m.artin_galois_eq_lem_8906 o
  haveI := Fintype.ofFinite (m.IsSubmoduleCardProdLePred A)
  let F : T.X → ℂ := fun z => ∑ i, a i * T.ev z (f i)
  let γ : m.IsSubmoduleCardProdLePred A → T.G := fun q => q.out.1⁻¹
  have g : ∀ q, γ q ∈ m.Γ := fun q => inv_mem q.out.2
  have fa : ∀ t ∈ A, ∀ z, F (t • z) = F z := fun t q z => by simp only [F, sum_eq_lem_2526 (fx _) q]
  have rc : ∀ t f, (fun z => T.ev (t • z) f) ∈ TensorLiouvilleNs180 T := fun (t : T.G) f => Algebra.subset_adjoin ⟨T.ρ t⁻¹ f, by simp only [artin_galois_eq_lem_146, inv_inv]⟩
  choose b mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 using fun i => supp_sum_mem_of_val_lem h hp (a := ⟨u, hu⟩) (G := fun z => ∑ q, T.ev (γ q • z) (y i) * F (γ q • z))
    (fun z => (mvpoly_poly_nat_deg_le_lem_56 i₀.1 z).ne j₀) (Set.mem_of_eq_of_mem (by ext; simp [F]) (sum_mem fun q (_ : q ∈ Finset.univ) => mul_mem (rc (γ q) (y i))
      (sum_mem fun j (_ : j ∈ Finset.univ) => (TensorLiouvilleNs180 T).smul_mem (rc (γ q) (f j)) (a j)))) (fun t q z => Eq.symm (Fintype.sum_equiv
        (MulAction.toPerm (⟨t, q⟩ : m.Γ)) _ _ fun w => by
          obtain ⟨d, e⟩ := QuotientGroup.mk_out_eq_mul (A.subgroupOf m.Γ) (⟨t, q⟩ * w.out)
          have : γ (MulAction.toPerm (⟨t, q⟩ : m.Γ) w) • t • z = d.1.1⁻¹ • γ w • z := by
            rw [MulAction.toPerm_apply, ← MulAction.Quotient.coe_smul_out]; simp [γ, e, mul_smul]
          rw [this, fa d.1.1⁻¹ (A.inv_mem d.2), sum_eq_lem_2526 (g := d.1.1⁻¹) (m.val_exists_lem_148.1 (y i).2).1 (A.inv_mem d.2)]))
    fun z q t v => sum_mem fun w _ => mul_mem (val_lt_lem_84 (q.smul (g w)).1 (y i).2) (IsMvpolyPolyCardExistsPred10 _ (q.smul (g w))
      (fun j => Set.mem_of_eq_of_mem (sum_eq_lem_2526 (m.core_arithmetic_mem_lem_118 j) (g w) z) (t j)) ((congrArg _ (sum_eq_lem_2526 (m.artin_galois_mem_lem_1256 hu) (g w) z)).trans v))
  have key : ∀ z, T.ev z (m.prod_eq_lem_2 c) ^ (n + n + 1) * F z = ∑ i, ∑ u ∈ (b i).support, b i u * T.ev z (m.prod_eq_lem_2 c * x i * u) := fun z => by
    by_cases z0 : T.ev z (m.prod_eq_lem_2 c) = 0
    · simp [z0]
    have mvpolyPolyDef_182 := fun q => sum_eq_lem_2526 (m.artin_galois_mem_lem_1256 (m.matrix_linear_mem_lem_1684 (K := ⊤) V c)) (g q) z
    replace e := fun q => e ((T.ev z : T.R →+* ℂ).comp (m.B V A).subtype) ((T.ev (γ q • z) : T.R →+* ℂ).comp (m.B V A).subtype) z0
      ((mvpolyPolyDef_182 q).trans_ne z0) (RingHom.ext fun t => (sum_eq_lem_2526 (f := (Subring.inclusion l t).1) (by rw [convex_measure_eq_lem_2054]; exact m.artin_galois_mem_lem_1256 t.2) (g q) z).symm)
    have core_arithmetic_le_lem_4728 : ∀ q, γ q ∈ A ↔ q = (1 : m.Γ) := fun q => by
      rw [← q.out_eq', QuotientGroup.eq, q.out_eq', mul_one]; rfl
    simp only [map_mul, mul_left_comm (b _ _), ← Finset.mul_sum, ← polynomial_rings_eq_lem_4406, mul_assoc, pow_succ']
    simp only [Finset.mul_sum, ← mul_assoc (T.ev z (x _).1)]
    simp only [← Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_eq_single ((1 : m.Γ) : m.IsSubmoduleCardProdLePred A) (fun q _ t => ?_) (by simp), ← Finset.sum_mul, fa _ ((core_arithmetic_le_lem_4728 _).2 rfl), pow_add]
    · exact congrArg (_ * ·) (congrArg (· * _) (((e _).1 (RingHom.ext fun t => (sum_eq_lem_2526 (m.val_exists_lem_148.1 t.2).1 ((core_arithmetic_le_lem_4728 _).2 rfl) z).symm)).trans
        (congrArg (_ * · ^ n) (mvpolyPolyDef_182 _))).symm)
    refine (Finset.sum_mul _ _ _).symm.trans (mul_eq_zero_of_left ((e q).2 fun w => t ((core_arithmetic_le_lem_4728 q).1 (m.core_arithmetic_eq_lem_24706 (x := z) o le (g q) fun f r => ?_))) _)
    obtain ⟨n, s⟩ := h.ideal_prime_le_lem_8 hp r
    simpa [hp.ne_zero, eq_comm] using RingHom.congr_fun w ⟨_, s⟩
  let ε := (Fintype.equivFin (Σ i, (b i).support)).symm
  refine ⟨_, _, fun j => ⟨_, (mvpoly_poly_eq_lem_1986 _ _ (ε j).2.2).1⟩, fun j => ⟨_, mul_mem (mul_mem (l (m.matrix_linear_mem_lem_1684 V c)) (x (ε j).1).2) (l (mvpoly_poly_eq_lem_1986 _ _ (ε j).2.2).2)⟩,
    fun z => (key z).trans (Eq.trans ?_ (ε.sum_comp fun j => b j.1 j.2 * T.ev z (m.prod_eq_lem_2 c * x j.1 * j.2)).symm)⟩
  rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl fun i _ => (Finset.sum_coe_sort _ _).symm

end PureShimura.MatrixLinearNs14.B
