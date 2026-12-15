import Proofs.MatrixLinear.MatrixLinearNs1452MatrixLinearExists
set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1452
open Matrix PureShimura.L
open PolynomialRingsNs1684 (ArtinGaloisNs1828)
variable {n l : ℕ} {H : ArtinGaloisNs1828 n l} {R : Type} [CommRing R]
open MatrixLinearNs2 (CombinatoricsGraphNs4 coreArithmeticDef_664 CoreArithmeticNs654 PolynomialRingsNs1660)
variable {g g' s s' : CoreArithmeticNs1920 n R} {w w' : coreArithmeticDef_664 l}

theorem matrix_eq_lem_306 {R' : Type} [CommRing R'] (φ : R →+* R') (g : CoreArithmeticNs1920 n R) (i) : φ.mapMatrix (g * ad H.L R (Pi.single i 1) - ad H.L R (g *ᵥ Pi.single i 1) * g) =
    φ.mapMatrix g * ad H.L R' (Pi.single i 1) - ad H.L R' (φ.mapMatrix g *ᵥ Pi.single i 1) * φ.mapMatrix g := by
  rw [map_sub, map_mul, map_mul, deriv_coeff_nat_deg_eq_lem_10, deriv_coeff_nat_deg_eq_lem_10]
  congr 2 <;> ext <;> simp [ad, Matrix.sum_apply]
theorem matrix_eq_lem_2416 {R' : Type} [CommRing R'] (φ : R →+* R') (h : MatrixLinearNs2814 H.L g) : MatrixLinearNs2814 H.L (φ.mapMatrix g) :=
  polynomial_rings_prop_lem_102 fun i => sub_eq_zero.1 (by rw [← matrix_eq_lem_306, h, sub_self, map_zero])
theorem matrix_eq_lem_162 {R' : Type} [CommRing R'] (φ : R →+* R') (h : CombinatoricsGraphNs4 H w g) : CombinatoricsGraphNs4 H w (φ.mapMatrix g) := fun a b f => by simp [h a b f]
variable (H) in
structure CoreArithmeticOneNs (w : coreArithmeticDef_664 l) (g g' : CoreArithmeticNs1920 n R) : Prop where
  inv : g * g' = 1
  hm : MatrixLinearNs2814 H.L g
  mon : CombinatoricsGraphNs4 H w g
  norm_integral_eq_of_measurable_lem : ∀ a b k, H.wt b = Pi.single k 1 → H.wt a = w (H.wt b) → g a b = 1
theorem CoreArithmeticOneNs.map {R' : Type} [CommRing R'] (φ : R →+* R') (h : CoreArithmeticOneNs H w g g') : CoreArithmeticOneNs H w (φ.mapMatrix g) (φ.mapMatrix g') :=
  ⟨by rw [← map_mul, h.inv, map_one], matrix_eq_lem_2416 φ h.hm, matrix_eq_lem_162 φ h.mon, fun a b k p q => by simp [h.norm_integral_eq_of_measurable_lem a b k p q]⟩
theorem CoreArithmeticOneNs.tensorLiouvilleDef_10 {ι : Type} {A : ι → Type} [∀ i, CommRing (A i)] (φ : ∀ i, R →+* A i) (inj : ∀ a, (∀ i, φ i a = 0) → a = 0)
    (h : ∀ i, CoreArithmeticOneNs H w ((φ i).mapMatrix g) ((φ i).mapMatrix g')) : CoreArithmeticOneNs H w g g' :=
  have k : ∀ {M N : CoreArithmeticNs1920 n R}, (∀ i, (φ i).mapMatrix (M - N) = 0) → M = N := fun e =>
    sub_eq_zero.1 (Matrix.ext fun a b => inj _ fun i => congrFun₂ (e i) a b)
  ⟨k fun i => by rw [map_sub, map_mul, (h i).inv, map_one, sub_self], polynomial_rings_prop_lem_102 fun j => k fun i => by rw [matrix_eq_lem_306, (h i).hm, sub_self],
    fun a b f => inj _ fun i => (h i).mon a b f, fun a b k p q => sub_eq_zero.1 (inj _ fun i => by
      rw [map_sub, map_one, sub_eq_zero]; exact (h i).norm_integral_eq_of_measurable_lem a b k p q)⟩
theorem CoreArithmeticOneNs.matrix_linear_eq_of_mvpoly_poly_lem_8 (δ : CoreArithmeticNs654 H R) (hw : ∀ b, ∃ a, H.wt a = w (H.wt b)) (h : CoreArithmeticOneNs H w g g') (h' : CoreArithmeticOneNs H w s s') : g = s ∧ g' = s' := by
  obtain ⟨u, -, e⟩ := MatrixLinearNs2.coeff_iff_lem_50.1 (δ.tor (A := ⊤) ((h.hm.core_arithmetic_eq_lem_90 h.inv).mul h'.hm) (MatrixLinearNs2.matrix_linear_exists_lem_1462 (mul_eq_one_comm.1 h.inv) h'.inv)
    (h'.mon.mvpolyPolyDef_12 (h.mon.core_arithmetic_eq_lem_90 h.inv)) fun _ => trivial)
  replace e : s = g * MatrixLinearNs2.artin_galois_eq_lem_1714 H u := by rw [← e, ← mul_assoc, h.inv, one_mul]
  obtain rfl : u = 1 := funext fun k => Units.ext (by
    obtain ⟨b, hb⟩ := δ.submodule_eq_lem_354.base.1 k
    obtain ⟨a, ha⟩ := hw b
    have := h'.norm_integral_eq_of_measurable_lem a b k hb ha
    rwa [e, MatrixLinearNs2.artin_galois_eq_lem_1714, mul_diagonal, h.norm_integral_eq_of_measurable_lem a b k hb ha, one_mul, hb, MatrixLinearNs2.matrix_linear_mem_lem_1168] at this)
  rw [MatrixLinearNs2.matrix_linear_eq_lem_3598, mul_one] at e
  exact ⟨e.symm, right_inv_eq_right_inv h.inv (e ▸ h'.inv)⟩
variable (H) in
def IsSubmoduleEqPred26 (w : coreArithmeticDef_664 l) : Prop := (∀ b, ∃ a, H.wt a = w (H.wt b)) ∧ (∀ b, ∃ a, H.wt a = w.symm (H.wt b)) ∧ ∀ v, w v ⬝ᵥ 1 = v ⬝ᵥ 1
theorem Std.abs_eq_lem_1570 (σ : Std H) : {w | IsSubmoduleEqPred26 H w}.Finite :=
  Set.Finite.of_injOn (f := fun (w : coreArithmeticDef_664 l) b => w (H.wt b)) (t := {f | ∀ b, f b ∈ Set.range H.wt}) (fun _ h => h.1)
    (fun _ _ _ _ e => σ.matrix_linear_eq_lem_13740 (congrFun e)) (Set.Finite.pi' fun _ => Set.finite_range _)
theorem Std.matrix_eq_lem_1490 (σ : Std H) (h1 : ∀ b, ∃ a, H.wt a = w (H.wt b)) (h2 : ∀ b, ∃ a, H.wt a = w.symm (H.wt b))
    (h : ∀ v, MatrixLinearProductsNs H 1 ⊤ v → 0 ≤ w v ⬝ᵥ 1) : IsSubmoduleEqPred26 H w := by
  have r := MatrixLinearNs2.core_arithmetic_eq_lem_14434 (Λ := ⊤) σ
  have p : ∀ k, MatrixLinearProductsNs H 1 ⊤ (Pi.single k 1) := fun k => ⟨σ.base.1 k, trivial, by simp⟩
  have q : ∀ {w : coreArithmeticDef_664 l}, (∀ v, MatrixLinearProductsNs H 1 ⊤ v → MatrixLinearProductsNs H 1 ⊤ (w v)) → ∀ v, MatrixLinearProductsNs H 1 ⊤ v → v ⬝ᵥ 1 ≤ w v ⬝ᵥ 1 := fun {w} h v a => by
    obtain ⟨b, rfl⟩ := a.1
    have z := (σ.base.2 b).resolve_right fun c => a.2.2.not_ge (Finset.sum_nonpos fun k _ => by simpa using c k)
    conv_rhs => rw [pi_eq_sum_univ' (H.wt b), map_sum, sum_dotProduct]
    exact Finset.sum_le_sum fun k _ => by
      rw [map_zsmul, smul_dotProduct]; exact mul_le_mul_of_nonneg_left (h _ (p k)).2.2 (z k)
  have a1 : ∀ v, MatrixLinearProductsNs H 1 ⊤ v → MatrixLinearProductsNs H 1 ⊤ (w v) := fun v a => by
    obtain ⟨b, rfl⟩ := a.1
    exact (σ.det_eq_lem_342 r (h1 b) trivial ((map_ne_zero_iff w w.injective).2 a.matrix_linear_ne_zero_of_matrix_lem_2)).resolve_right fun c => (h _ a).not_gt (by simpa using c.2.2)
  have a2 : ∀ v, MatrixLinearProductsNs H 1 ⊤ v → MatrixLinearProductsNs H 1 ⊤ (w.symm v) := fun v a => by
    obtain ⟨b, rfl⟩ := a.1
    exact (σ.det_eq_lem_342 r (h2 b) trivial ((map_ne_zero_iff _ w.symm.injective).2 a.matrix_linear_ne_zero_of_matrix_lem_2)).resolve_right fun c => a.core_arithmetic_eq_lem_174 (by simpa using a1 _ c)
  refine ⟨h1, h2, fun v => ?_⟩
  rw [pi_eq_sum_univ' v, map_sum, sum_dotProduct, sum_dotProduct]
  exact Finset.sum_congr rfl fun k _ => by
    rw [map_zsmul, smul_dotProduct, smul_dotProduct, le_antisymm (q a1 _ (p k)) (by simpa using q a2 _ (a1 _ (p k)))]
theorem core_arithmetic_exists_lem_678 [Nontrivial R] (h : CombinatoricsGraphNs4 H w g) (e : g * g' = 1) (b) : ∃ a, H.wt a = w (H.wt b) :=
  (MatrixLinearNs2.matrix_exists_lem_158 e b).imp fun a f => not_not.1 (mt (h a b) f)
theorem MatrixLinearNs2206.convexMeasureDef_570 {k : Type} [Field k] {g g' : CoreArithmeticNs1920 n k} (γ : MatrixLinearNs2206 H k) (δ : CoreArithmeticNs654 H k) (μ : MatrixLinearNs556 H k) (hm : MatrixLinearNs2814 H.L g) (e : g * g' = 1) :
    ∃ w, IsSubmoduleEqPred26 H w ∧ ∃ s s', CoreArithmeticOneNs H w s s' ∧ s' * g ∈ G H ⊤ ⊤ := by
  obtain ⟨u, u1, v, v1, w, h⟩ := γ.matrix_linear_exists_lem_1282 (Λ := ⊤) μ (MatrixLinearNs2.core_arithmetic_eq_lem_14434 γ.submodule_eq_lem_354) hm e (fun _ _ _ a => (a trivial).elim)
    (polynomial_rings_iff_lem_564.2 fun _ _ _ a => (a trivial).elim)
  obtain ⟨ω, matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078⟩ := γ.submodule_eq_lem_354.matrix_linear_exists_lem_546 ⊤ 1 fun k => w (Pi.single k 1) ⬝ᵥ 1
  obtain ⟨s, s1, w', s2, rfl⟩ := γ.abs_exists_lem_236 matrix_linear_le_lem_2040
  obtain ⟨u', core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, -⟩ := γ.matrix_linear_exists_lem_162 (matrix_linear_le_lem_2096 u1)
  obtain ⟨r, -, r2, -⟩ := γ.matrix_linear_exists_lem_162 (mul_mem (matrix_linear_le_lem_2096 v1) s1)
  have h1 := h.mul s2
  have e1 := MatrixLinearNs2.matrix_linear_exists_lem_1462 (MatrixLinearNs2.matrix_linear_exists_lem_1462 wittMvpolyPolyDef_84 e) r2
  rw [← mul_assoc (u * g)] at e1
  choose b hb using γ.submodule_eq_lem_354.base.1
  choose a ha using fun j => MatrixLinearNs2.matrix_exists_lem_158 e1 (b j)
  obtain ⟨z, hz⟩ : ∃ z : Fin l → kˣ, ∀ j, (u * g * v * s) (a j) (b j) * z j = 1 :=
    ⟨fun j => (Units.mk0 _ (ha j))⁻¹, fun j => mul_inv_cancel₀ (ha j)⟩
  have t1 := mul_mem (mul_mem (matrix_linear_le_lem_2096 v1) s1) (matrix_linear_ne_zero_lem_222 (MatrixLinearNs2.matrix_linear_mem_lem_2716 z))
  obtain ⟨t, t2, matrix_linear_le_lem_2088, -⟩ := γ.matrix_linear_exists_lem_162 t1
  have h2 : CombinatoricsGraphNs4 H (w'.trans w) _ := h1.mul (MatrixLinearNs2.core_arithmetic_eq_lem_3398 (MatrixLinearNs2.matrix_linear_mem_lem_2716 z))
  have e2 := MatrixLinearNs2.matrix_linear_exists_lem_1462 (MatrixLinearNs2.matrix_linear_exists_lem_1462 wittMvpolyPolyDef_84 e) matrix_linear_le_lem_2088
  have log_sum_prod_exists_lem := ((γ.matrix_linear_le_lem_1216 (matrix_linear_le_lem_2096 u1)).1.mul hm).mul (γ.matrix_linear_le_lem_1216 t1).1
  rw [← mul_assoc (u * g), ← mul_assoc (u * g)] at e2 log_sum_prod_exists_lem
  have core_arithmetic_le_lem_5742 := core_arithmetic_exists_lem_678 (h2.core_arithmetic_eq_lem_90 e2) (mul_eq_one_comm.1 e2)
  refine ⟨_, γ.submodule_eq_lem_354.matrix_eq_lem_1490 (core_arithmetic_exists_lem_678 h1 e1) core_arithmetic_le_lem_5742 fun y p => (polynomial_rings_le_lem_1078 y p).trans_eq ?_, _, _, ⟨e2, log_sum_prod_exists_lem, h2, fun i j c p q => ?_⟩, ?_⟩
  · show w' y ⬝ᵥ _ = w (w' y) ⬝ᵥ 1
    conv_rhs => rw [pi_eq_sum_univ' (w' y), map_sum, sum_dotProduct]
    exact Finset.sum_congr rfl fun k _ => by rw [map_zsmul, smul_dotProduct, smul_eq_mul]
  · have ideal_zmod_eventually_lem : H.wt j ≠ 0 := by simp [p]
    obtain rfl := H.one j (b c)      (p.trans (hb c).symm) ideal_zmod_eventually_lem
    obtain rfl : a c = i := by_contra fun f => ha c (h1.suppSumDef ideal_zmod_eventually_lem q _ f)
    rw [MatrixLinearNs2.artin_galois_eq_lem_1714, mul_diagonal, p, MatrixLinearNs2.matrix_linear_mem_lem_1168, hz]
  · have := mul_mem (matrix_linear_mem_lem_2414 δ (log_sum_prod_exists_lem.core_arithmetic_eq_lem_90 e2) (mul_eq_one_comm.1 e2) (h2.core_arithmetic_eq_lem_90 e2) core_arithmetic_le_lem_5742 (fun _ _ => AddSubgroup.mem_top _) core_arithmetic_eq_lem_20322) t2
    rwa [mul_assoc (u * g), mul_assoc (u * g), mul_assoc, mul_assoc (u * g), matrix_linear_le_lem_2088, mul_one, mul_assoc, ← mul_assoc u', mul_eq_one_comm.1 wittMvpolyPolyDef_84,
      one_mul] at this

open TensorProduct in
theorem Std.artin_galois_prop_of_poly_nat_deg_lem (σ : Std H) (hw : ∀ b, ∃ a, H.wt a = w (H.wt b)) {K : Type} [Field K] [CharZero K] {t t' : CoreArithmeticNs1920 n K} (s : CoreArithmeticOneNs H w t t') :
    ∃ g g' : CoreArithmeticNs1920 n ℚ, CoreArithmeticOneNs H w g g' := by
  obtain ⟨c, hc⟩ := MatrixLinearNs2.MatrixLinearStruct130 σ
  obtain ⟨e1, e2⟩ := CoreArithmeticOneNs.matrix_linear_eq_of_mvpoly_poly_lem_8 ((hc c le_rfl ℚ (Nat.cast_ne_zero.2 c.factorial_ne_zero).isUnit).map (algebraMap ℚ (K ⊗[ℚ] K))) hw
    (s.map Algebra.TensorProduct.includeLeftRingHom) (s.map (Algebra.TensorProduct.includeRight (R := ℚ)).toRingHom)
  obtain ⟨f, hf⟩ := (Algebra.linearMap ℚ K).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ K).injective)
  have q : ∀ a : K, a ⊗ₜ[ℚ] (1 : K) = 1 ⊗ₜ a → algebraMap ℚ K (f a) = a := fun a e => by
    simpa [show f 1 = 1 by simpa using LinearMap.congr_fun hf 1, Algebra.smul_def] using
      congrArg (fun z => TensorProduct.lid ℚ K (f.rTensor K z)) e
  refine ⟨t.map f, t'.map f, CoreArithmeticOneNs.tensorLiouvilleDef_10 (fun _ : Unit => algebraMap ℚ K) (fun a e => (map_eq_zero _).1 (e ())) fun _ => ?_⟩
  rwa [show (algebraMap ℚ K).mapMatrix (t.map f) = t from Matrix.ext fun a b => q _ (congrFun₂ e1 a b),
    show (algebraMap ℚ K).mapMatrix (t'.map f) = t' from Matrix.ext fun a b => q _ (congrFun₂ e2 a b)]
theorem Std.polynomial_rings_ne_of_card_lem (σ : Std H) (hw : ∀ b, ∃ a, H.wt a = w (H.wt b))
    (h : ∀ c : ℕ, ∃ (k : Type) (_ : Field k), IsUnit (c.factorial : k) ∧ ∃ g g' : CoreArithmeticNs1920 n k, CoreArithmeticOneNs H w g g') : ∃ g g' : CoreArithmeticNs1920 n ℚ, CoreArithmeticOneNs H w g g' := by
  choose k inst u g g' h using h
  obtain ⟨p, hp, -, d⟩ := Ideal.exists_le_prime_disjoint (⊥ : Ideal (∀ c, k c)) ((nonZeroDivisors ℤ).map (Int.castRingHom _))
    (Set.disjoint_left.2 (by
      rintro _ a ⟨z, b, rfl⟩
      exact (val_mem_lem_76 (u z.natAbs) (nonZeroDivisors.ne_zero b) le_rfl).ne_zero (congrFun (Ideal.mem_bot.1 a) _)))
  let K := FractionRing ((∀ c, k c) ⧸ p)
  let φ := (algebraMap _ K).comp (Ideal.Quotient.mk p)
  have : CharZero K := charZero_of_inj_zero fun z e => by_contra fun f => Set.disjoint_left.1 d (Ideal.Quotient.eq_zero_iff_mem.1
    (IsFractionRing.to_map_eq_zero_iff.1 ((map_natCast φ z).trans e))) ⟨z, mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast f), map_natCast _ z⟩
  exact σ.artin_galois_prop_of_poly_nat_deg_lem hw ((CoreArithmeticOneNs.tensorLiouvilleDef_10 (g := of fun a b c => g c a b) (g' := of fun a b c => g' c a b) (Pi.evalRingHom k) (fun _ => funext) h).map φ)
def matrix_linear_eq_of_mvpoly_poly_lem_4 (r : R) (δ : CoreArithmeticNs1920 n ℤ) : CoreArithmeticNs1920 n R := r • δ.map (Int.cast : ℤ → R)
theorem matrix_ne_zero_lem_26 {R' : Type} [CommRing R'] (φ : R →+* R') (r : R) (δ : CoreArithmeticNs1920 n ℤ) : φ.mapMatrix (matrix_linear_eq_of_mvpoly_poly_lem_4 r δ) = matrix_linear_eq_of_mvpoly_poly_lem_4 (φ r) δ := by
  ext; simp [matrix_linear_eq_of_mvpoly_poly_lem_4]
theorem CoreArithmeticOneNs.MatrixLinearNs2798 {N : ℤ} {δ δ' : CoreArithmeticNs1920 n ℤ} (MatrixLinearNs996 : N ≠ 0) (h : CoreArithmeticOneNs H w (matrix_linear_eq_of_mvpoly_poly_lem_4 (N : ℚ)⁻¹ δ) (matrix_linear_eq_of_mvpoly_poly_lem_4 (N : ℚ)⁻¹ δ')) {r : R} (e : N * r = 1) :
    CoreArithmeticOneNs H w (matrix_linear_eq_of_mvpoly_poly_lem_4 r δ) (matrix_linear_eq_of_mvpoly_poly_lem_4 r δ') := by
  have k : ∀ {R : Type} [CommRing R] {r : R}, N * r = 1 → ∃ φ : Localization.Away N →+* R, φ (IsLocalization.Away.invSelf N) = r :=
    fun {R} _ r e => ⟨IsLocalization.Away.lift N (g := Int.castRingHom R) (IsUnit.of_mul_eq_one r e), (IsUnit.of_mul_eq_one r e).mul_left_cancel (by
      rw [e, ← map_intCast (IsLocalization.Away.lift (S := Localization.Away N) N (g := Int.castRingHom R) (IsUnit.of_mul_eq_one r e)), ← map_mul,
        ← eq_intCast (algebraMap ℤ (Localization.Away N)), IsLocalization.Away.mul_invSelf, map_one])⟩
  obtain ⟨φ, rfl⟩ := k e
  obtain ⟨ψ, f⟩ := k (mul_inv_cancel₀ (Int.cast_ne_zero.2 MatrixLinearNs996 : (N : ℚ) ≠ 0))
  rw [← matrix_ne_zero_lem_26, ← matrix_ne_zero_lem_26]
  refine (CoreArithmeticOneNs.tensorLiouvilleDef_10 (fun _ : Unit => ψ) (fun a z => ?_) fun _ => by rwa [matrix_ne_zero_lem_26, matrix_ne_zero_lem_26, f]).map φ
  obtain ⟨⟨b, t⟩, q⟩ := IsLocalization.surj (Submonoid.powers N) a
  have := congrArg ψ q
  rw [map_mul, z (), zero_mul, eq_intCast, map_intCast, eq_comm, Int.cast_eq_zero] at this
  exact (IsLocalization.map_units _ t).mul_left_eq_zero.1 (q.trans (by rw [this, map_zero]))
theorem Std.core_arithmetic_eq_lem_13896 (σ : Std H) (hw : ∀ b, ∃ a, H.wt a = w (H.wt b)) : ∃ c₀, ∀ c : ℕ, c₀ ≤ c → ∃ δ δ' : CoreArithmeticNs1920 n ℤ,
    (∃ (k : Type) (_ : Field k), IsUnit (c.factorial : k) ∧ ∃ g g' : CoreArithmeticNs1920 n k, CoreArithmeticOneNs H w g g') →
      ∀ (R : Type) [CommRing R] (r : R), c.factorial * r = 1 → CoreArithmeticOneNs H w (matrix_linear_eq_of_mvpoly_poly_lem_4 r δ) (matrix_linear_eq_of_mvpoly_poly_lem_4 r δ') := by
  by_cases h : ∃ g g' : CoreArithmeticNs1920 n ℚ, CoreArithmeticOneNs H w g g'
  · obtain ⟨g, g', h⟩ := h
    obtain ⟨c₀, hc⟩ := Finite.exists_le fun p : Fin n × Fin n => (g p.1 p.2).den + (g' p.1 p.2).den
    refine ⟨c₀, fun c e => ?_⟩
    have k : ∀ g : CoreArithmeticNs1920 n ℚ, (∀ a b, (g a b).den ≤ c) → ∃ δ, matrix_linear_eq_of_mvpoly_poly_lem_4 ((c.factorial : ℤ) : ℚ)⁻¹ δ = g := fun g p => by
      choose z hz using fun a b => Nat.dvd_factorial (g a b).den_pos (p a b)
      refine ⟨of fun a b => (g a b).num * z a b, Matrix.ext fun a b => ?_⟩
      show _ * (((g a b).num * z a b : ℤ) : ℚ) = _
      rw [inv_mul_eq_iff_eq_mul₀ (by exact_mod_cast c.factorial_ne_zero), hz a b]
      push_cast
      rw [mul_right_comm, Rat.den_mul_eq_num]
    obtain ⟨δ, rfl⟩ := k g fun a b => (le_of_add_le_left (hc (a, b))).trans e
    obtain ⟨δ', rfl⟩ := k g' fun a b => (le_of_add_le_right (hc (a, b))).trans e
    exact ⟨δ, δ', fun _ R _ r f => h.MatrixLinearNs2798 (by exact_mod_cast c.factorial_ne_zero) (by exact_mod_cast f)⟩
  · obtain ⟨c₀, hc⟩ := not_forall.1 (mt (σ.polynomial_rings_ne_of_card_lem hw) h)
    exact ⟨c₀, fun c e => ⟨0, 0, fun ⟨k, i, u, s⟩ =>
      (hc ⟨k, i, isUnit_of_dvd_unit (Nat.cast_dvd_cast (Nat.factorial_dvd_factorial e)) u, s⟩).elim⟩⟩

theorem core_arithmetic_mem_lem_478 : IsArtinGaloisExistsPred448 := fun n l H σ => by
  obtain ⟨c1, c0, h1⟩ := σ.submoduleZmodDef_2
  obtain ⟨c2, h2⟩ := polynomial_rings_eq_of_mvpoly_poly_lem_614 (H := H)
  have := σ.abs_eq_lem_1570.to_subtype
  choose matrix_linear_eq_lem_12938 D D' hD using fun w : {w | IsSubmoduleEqPred26 H w} => σ.core_arithmetic_eq_lem_13896 w.2.1
  obtain ⟨combinatoricsGraphDef_634, h4⟩ := Finite.exists_le matrix_linear_eq_lem_12938
  obtain ⟨c, e1, e2, matrix_linear_eq_lem_9940⟩ : ∃ c, c1 ≤ c ∧ c2 ≤ c ∧ ∀ w, matrix_linear_eq_lem_12938 w ≤ c := ⟨c1 + c2 + combinatoricsGraphDef_634, by omega, by omega, fun w => (h4 w).trans le_add_self⟩
  refine ⟨c, c0.trans_le e1, fun _ => ⟨((Set.toFinite {w : {w | IsSubmoduleEqPred26 H w} | ∃ (k : Type) (_ : Field k), IsUnit (c.factorial : k) ∧
    ∃ g g' : CoreArithmeticNs1920 n k, CoreArithmeticOneNs H w.1 g g'}).image fun w => D w c (matrix_linear_eq_lem_9940 w)).toFinset, ?_, fun R _ _ ok g => ?_⟩⟩
  · simp only [Set.Finite.mem_toFinset]
    rintro _ ⟨w, a, rfl⟩ i j f
    have z : (c.factorial : ℚ) ≠ 0 := by exact_mod_cast c.factorial_ne_zero
    rw [← w.2.2.2 (H.wt j), not_not.1 (mt ((hD w c (matrix_linear_eq_lem_9940 w) a ℚ _ (mul_inv_cancel₀ z)).mon i j) (by simpa [matrix_linear_eq_of_mvpoly_poly_lem_4, z] using f))]
  simp only [Set.Finite.mem_toFinset]
  obtain ⟨γ, δ⟩ := h1 c e1 R ok.unit'
  obtain ⟨r, hr⟩ := ok.unit'.exists_right_inv
  have q : ∀ (d : CoreArithmeticNs1920 n ℤ) k, (c.factorial : R) • g = d.map (Int.cast : ℤ → R) * k ↔ g = matrix_linear_eq_of_mvpoly_poly_lem_4 r d * k := fun d k => by
    rw [matrix_linear_eq_of_mvpoly_poly_lem_4, smul_mul_assoc]
    exact ⟨fun e => by rw [← e, smul_smul, mul_comm, hr, one_smul], fun e => by rw [e, smul_smul, hr, one_smul]⟩
  simp only [q, matrix_linear_eq_lem_10742 γ.two]
  refine ⟨fun h => ?_, ?_⟩
  swap
  · rintro ⟨_, ⟨⟨w, a, rfl⟩, k, b, rfl⟩, -⟩
    have s := hD w c (matrix_linear_eq_lem_9940 w) a R r hr
    exact ⟨(IsUnit.of_mul_eq_one _ s.inv).mul (γ.matrix_linear_prop_lem_1686 b).1, s.hm.mul (γ.matrix_linear_prop_lem_1686 b).2⟩
  let φ := IsLocalRing.residue R
  have u : IsUnit (c.factorial : IsLocalRing.ResidueField R) := map_natCast φ _ ▸ ok.unit'.map φ
  obtain ⟨g', e⟩ := h.1.exists_right_inv
  obtain ⟨w, abelianHeightsDef_260, s, s', s1, s2⟩ := (γ.map φ).convexMeasureDef_570 (δ.map φ) (h2 c e2 _ u) (matrix_eq_lem_2416 φ h.2) (by rw [← map_mul, e, map_one])
  have t := hD ⟨w, abelianHeightsDef_260⟩ c (matrix_linear_eq_lem_9940 _) ⟨_, _, u, _, _, s1⟩ R r hr
  have linear_recurrence_eq_lem_486 := γ.lift (Λ := ⊤) δ φ IsLocalRing.residue_surjective ((t.hm.core_arithmetic_eq_lem_90 t.inv).mul h.2) (MatrixLinearNs2.matrix_linear_exists_lem_1462 (mul_eq_one_comm.1 t.inv) e)
    (fun _ _ a => (a trivial).elim) (fun _ _ a => (a trivial).elim) (by rwa [map_mul, ← (CoreArithmeticOneNs.matrix_linear_eq_of_mvpoly_poly_lem_8 (δ.map φ) abelianHeightsDef_260.1 s1 (t.map φ)).2])
  refine ⟨_, ⟨⟨⟨w, abelianHeightsDef_260⟩, ⟨_, _, u, _, _, s1⟩, rfl⟩, _, linear_recurrence_eq_lem_486, by rw [← mul_assoc, t.inv, one_mul]⟩, ?_⟩
  rintro _ ⟨⟨⟨v, v1⟩, a, rfl⟩, k, b, rfl⟩
  obtain ⟨k', mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, -⟩ := γ.matrix_linear_exists_lem_162 b
  have linear_recurrence_eq_lem_500 := mul_mem linear_recurrence_eq_lem_486 mvpoly_poly_eq_lem_1986
  rw [mul_assoc, mul_assoc, polynomial_rings_eq_lem_4406, mul_one] at linear_recurrence_eq_lem_500
  have linear_recurrence_eq_lem_320 := (γ.map φ).matrix_linear_mem_lem_1054 (δ.map φ) (matrix_surj_le_lem φ γ.two linear_recurrence_eq_lem_500) (matrix_eq_lem_162 φ ((t.mon.core_arithmetic_eq_lem_90 t.inv).mul (hD _ c (matrix_linear_eq_lem_9940 _) a R r hr).mon))
  obtain rfl : v = w := AddEquiv.ext fun y => w.symm_apply_eq.1 (LinearMap.congr_fun (σ.core_arithmetic_eq_lem_12296 (MatrixLinearNs2.core_arithmetic_eq_lem_14434 σ) linear_recurrence_eq_lem_320 fun z p =>
    ⟨(σ.abs_mem_lem_18 linear_recurrence_eq_lem_320).1 z p.1, trivial, p.2.2.trans_eq ((v1.2.2 z).symm.trans ((congrArg (· ⬝ᵥ 1) (w.apply_symm_apply _)).symm.trans (abelianHeightsDef_260.2.2 _)))⟩) y)
  rfl

end PureShimura.MatrixLinearNs1452
