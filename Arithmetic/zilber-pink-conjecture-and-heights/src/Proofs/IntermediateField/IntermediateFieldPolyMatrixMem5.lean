import Proofs.Polynomial.PolyMatrixDetEq62
import Proofs.IntermediateField.IntermediateFieldValuationRingHomEq3

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4504
open Matrix AuxStruct54
open aux_sym_7836 (AuxNs5604 AuxNs34 Eqv aux_sym_3395 aux_sym_10647 aux_sym_3308)
variable {D : AuxStruct54} {C : D.AuxNs171} {p : ℕ} [hp : Fact p.Prime] {e : aux_sym_6649 D C p}
theorem aux_mem_lem_2506 {k : aux_sym_5046 D.n (aux_sym_1633 p)} (h : k ∈ aux_sym_8795 D p 3) : k ∈ e.aux_sym_6952 := ⟨1, 1, k, h, aux_lem_5485, by rw [aux_eq_lem_7028, Matrix.one_mul],
  fun _ _ _ _ E _ => ⟨1, one_mem _, by rw [AuxNs6498.aux_decl_38, Matrix.map_one _ Rat.cast_zero Rat.cast_one, Matrix.mul_one, Matrix.one_mul]⟩⟩
omit hp in
theorem aux_lem_12701 {k : aux_sym_5046 D.n (aux_sym_1633 p)} (h : k ∈ aux_sym_8795 D p 3) (q : auxDef_9580 p) : aux_sym_2031 q 1 k ∧ aux_sym_2031 q 1 k⁻¹ :=
  ⟨(aux_sym_2605.1 h.2.1 q).aux_lem_16179 (aux_sym_10707 q 3) aux_lem_23791, by simpa using aux_sym_2605.1 h.2.2 q⟩
theorem aux_lem_13151 {n j : ℕ} {β : aux_sym_5046 n ℚ} (h : ∀ i i', (((p ^ j : ℕ) : ℚ) * β i i').den = 1) (q : auxDef_9580 p) : aux_sym_2031 q 1 (aux_sym_4055 p β) := fun i i' => by
  have := congrArg (fun x : ℚ => ‖(x : ℚ_[q.1.1])‖) (Rat.coe_int_num_of_den_eq_one (h i i'))
  simp only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast, Nat.cast_pow, Rat.cast_pow, norm_mul, norm_pow, aux_sym_10535 hp.out q,
    one_pow, one_mul] at this
  exact this.ge.trans (IsUltrametricDist.norm_intCast_le_one _ _)
omit hp in
theorem aux_lem_25016 {N : ℕ} {θ : aux_sym_5046 D.n ℚ} (h : AuxNs6498.aux_sym_10430 D D N θ) : aux_sym_10647 N θ := by
  obtain ⟨h0, -, β, -, h1, -, h2⟩ := h
  refine ⟨h0, right_ne_zero_of_mul (a := β.det) (by rw [← det_mul, h1, det_one]; exact one_ne_zero),
    .of fun i j => (N * θ i j).num, .of fun i j => (N * β i j).num,
    Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one (h2 i j).1, ?_⟩
  rw [inv_eq_left_inv h1]
  exact Matrix.ext fun i j => Rat.coe_int_num_of_den_eq_one (h2 j i).2
omit hp in
theorem aux_lem_16213 {c k : ℕ} (hk : 0 < k) : aux_sym_3308 c p * k ∣ aux_sym_3308 (c * k) p := by
  have h : c ≤ c * k := Nat.le_mul_of_pos_right c hk
  unfold aux_sym_3308
  rw [mul_right_comm, mul_right_comm c]
  exact mul_dvd_mul (mul_dvd_mul_left _ (pow_dvd_pow p h)) ((Finset.prod_dvd_prod_of_dvd _ _ fun i _ => pow_dvd_pow _ h).trans
    (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.Icc_subset_Icc_right h)))
def aux_sym_491 (e : aux_sym_6649 D C p) (r₀ c c' : ℕ) : Prop := (∀ x 𝔱 (f : ℕ) u, c ∣ f → AuxNs6081 D 𝔱 x → C.AuxNs1714 (e.v.σ ^ f) x x u →
  ∃ δ, AuxNs742 D 𝔱 δ ∧ IsIntegral ℤ ((p : ℚ) ^ f • δ) ∧ ∀ M, AuxNs34 p M → Eqv p M δ (aux_sym_3395 (u M))) ∧
  ∀ x 𝔱 δ' (g : aux_sym_5046 D.n (aux_sym_1633 p)) (f : ℕ), 0 < f → AuxNs6081 D 𝔱 x → AuxNs742 D 𝔱 δ' → Lie.AuxNs120 D.L g → (∀ a ∈ 𝔱, g *ᵥ aux_sym_10311 p a = aux_sym_10311 p a) →
    g ^ f = aux_sym_4055 p δ' → ∃ δ, AuxNs742 D 𝔱 δ ∧ δ ^ f = δ' ^ c' ∧ ∀ q, q.1.1 ∣ r₀ → (aux_sym_4055 p δ).map (· q) = (g ^ c').map (· q)
def aux_sym_5294 (e : aux_sym_6649 D C p) : Prop := ∀ a ∈ e.aux_sym_6952, Lie.AuxNs120 D.L a ∧ a⁻¹ ∈ e.aux_sym_6952 ∧ ∀ b ∈ e.aux_sym_6952, a * b ∈ e.aux_sym_6952
theorem aux_sym_5294.aux_decl_130 (G : aux_sym_5294 e) {a} (h : a ∈ e.aux_sym_6952) : a * a⁻¹ = 1 ∧ a⁻¹ * a = 1 :=
  have := (isUnit_iff_isUnit_det a).1 (G a h).1.1
  ⟨mul_nonsing_inv a this, nonsing_inv_mul a this⟩
variable {Y c₀ Λ} {P : aux_sym_3628 e} {b γ ϱ N f h₁ Q Z Δ} {𝔱 : aux_sym_5898 D.n} {r₀ c c' : ℕ}
theorem AuxNs184.aux_eq_lem_11491 (R : aux_sym_491 e r₀ c c') (h3 : 3 < p) (aux_sym_6886 : AuxNs184 Y c₀ Λ P b γ ϱ N f h₁ Q Z Δ) (m : AuxNs6081 D 𝔱 Z.y) :
    ∃ δ, AuxNs742 D 𝔱 δ ∧ IsIntegral ℤ ((p : ℚ) ^ (f * c) • δ) ∧ aux_sym_4055 p δ * Z.a = Z.a * γ ^ (f * c) := by
  obtain ⟨u, u', h1, h2, h4⟩ := aux_sym_6886.frob.2.2.2 c
  obtain ⟨δ, i, j, k⟩ := R.1 _ 𝔱 _ u (dvd_mul_left c f) m h1
  refine ⟨δ, i, j, ?_⟩
  rw [← h4, eq_of_prime_lem_114 hp.out h3 fun M l => aux_sym_2605.2 fun q =>
    (aux_sym_2605.1 (of_prime_lem_86 hp.out (k M l)) q).trans (aux_sym_2605.1 (h2 M l.1 l.2.2) q)]
theorem AuxNs184.aux_sym_7902 (R : aux_sym_491 e r₀ c c') (G : aux_sym_5294 e) (h3 : 3 < p) (hc : 0 < c) (hγ : γ ∈ aux_sym_8795 D p 3)
    (aux_sym_6886 : AuxNs184 Y c₀ Λ P b γ ϱ N f h₁ Q Z Δ) (m : AuxNs6081 D 𝔱 Z.y) (ta : aux_sym_9778 Z.a 𝔱 γ) {x w' E j} (mv : aux_sym_8306 (p ^ j) ⟨x, w'⁻¹, E⟩ Z)
    (k : ℕ) : ∃ α β : aux_sym_5046 D.n ℚ, D.Hom D α ∧ D.Hom D β ∧ β * α = 1 ∧ α * β = 1 ∧ aux_sym_10647 (p ^ j) α ∧ Z.a = aux_sym_4055 p α * w'⁻¹ ∧
      w'⁻¹ * w' = 1 ∧ (∀ q, aux_sym_2031 q 1 w'⁻¹) ∧ AuxNs6081 D (𝔱.map β.mulVecLin) x ∧
      (∀ g, aux_sym_9778 Z.a 𝔱 g ↔ ∀ z ∈ 𝔱.map β.mulVecLin, g *ᵥ w' *ᵥ aux_sym_10311 p z = w' *ᵥ aux_sym_10311 p z) ∧
      ∃ δ, AuxNs742 D (𝔱.map β.mulVecLin) δ ∧ IsIntegral ℤ ((p : ℚ) ^ (c' * k) • δ) ∧
        w' * aux_sym_4055 p (δ ^ (f * c)) = γ ^ (c' * k * (f * c)) * w' ∧
        ∀ q : auxDef_9580 p, q.1.1 ∣ r₀ → (w' * aux_sym_4055 p δ).map (· q) = (γ ^ (c' * k) * w').map (· q) := by
  obtain ⟨α, hα, aux_sym_5223, aux_sym_10896, -⟩ := mv
  have dα := aux_lem_25016 hα
  obtain ⟨-, a, β, b', e1, e2, den⟩ := hα
  have hz := aux_mem_lem_2506 (e := e) aux_sym_6886.on.1
  obtain ⟨aux_sym_7014, aux_sym_619⟩ := G.aux_decl_130 hz
  have aux_sym_1323 : aux_sym_4055 p β * aux_sym_4055 p α = 1 := by rw [← aux_eq_lem_7517, e1, aux_eq_lem_7028]
  have aux_sym_7858 : w'⁻¹ = aux_sym_4055 p β * Z.a := by rw [aux_sym_10896, ← Matrix.mul_assoc, aux_sym_1323, Matrix.one_mul]
  have aux_sym_755 : w'⁻¹ * (Z.a⁻¹ * aux_sym_4055 p α) = 1 := by rw [aux_sym_7858, Matrix.mul_assoc, ← Matrix.mul_assoc Z.a, aux_sym_7014, Matrix.one_mul, aux_sym_1323]
  have aux_sym_6595 : w'⁻¹ * w' = 1 := nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 (isUnit_nonsing_inv_iff.1 (IsUnit.of_mul_eq_one _ aux_sym_755)))
  have aux_sym_8197 : w' * aux_sym_4055 p β = Z.a⁻¹ := by
    rw [← Matrix.mul_one (w' * _), ← aux_sym_7014, Matrix.mul_assoc, ← Matrix.mul_assoc _ Z.a, ← aux_sym_7858, ← Matrix.mul_assoc,
      mul_eq_one_comm.1 aux_sym_6595, Matrix.one_mul]
  have h_step_33036 : Z.a⁻¹ * aux_sym_4055 p α = w' := by rw [← aux_sym_8197, Matrix.mul_assoc, aux_sym_1323, Matrix.mul_one]
  have hF : 0 < f * c := Nat.mul_pos aux_sym_6886.frob.1 hc
  obtain ⟨δ', i', j', k'⟩ := aux_sym_6886.aux_eq_lem_11491 R h3 m
  have hg : ∀ n : ℕ, (Z.a * γ * Z.a⁻¹) ^ n = Z.a * γ ^ n * Z.a⁻¹ := fun n => (map_pow (aux_sym_4629 aux_sym_7014 aux_sym_619) γ n).symm
  have hw : ∀ n : ℕ, w' * (aux_sym_4055 p β * (Z.a * γ * Z.a⁻¹) ^ n * aux_sym_4055 p α) = γ ^ n * w' := fun n => by
    rw [hg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, aux_sym_8197, ← Matrix.mul_assoc, ← Matrix.mul_assoc, aux_sym_619, Matrix.one_mul,
      Matrix.mul_assoc, h_step_33036]
  have aux_sym_5555 : (Z.a * γ * Z.a⁻¹) ^ (f * c) = aux_sym_4055 p δ' := by rw [hg, ← k', Matrix.mul_assoc, aux_sym_7014, Matrix.mul_one]
  obtain ⟨δ, i, j₁, j₂⟩ := R.2 _ 𝔱 δ' (Z.a * γ * Z.a⁻¹) _ hF m i'
    (G _ ((G _ ((G _ hz).2.2 _ (aux_mem_lem_2506 hγ))).2.2 _ (G _ hz).2.1)).1 (fun z h => by rw [← mulVec_mulVec]; exact ta z h) aux_sym_5555
  have aux_sym_3657 : (δ ^ k) ^ (f * c) = δ' ^ (c' * k) := by rw [← pow_mul, mul_comm, pow_mul, j₁, pow_mul]
  refine ⟨α, β, a, b', e1, e2, dα, aux_sym_10896, aux_sym_6595, fun q => aux_sym_7858 ▸ (aux_lem_13151 (fun i i' => (den i' i).2) q).aux_lem_3202 (aux_lem_12701 aux_sym_6886.on.1 q).1, ?_,
    fun g => ⟨?_, fun h z hz => ?_⟩, β * δ ^ k * α, (i.pow k).map a b' e1 e2, ?_, ?_, fun q hq => ?_⟩
  · have := m.map b' e1 e2
    rwa [aux_sym_5223, ← aux_lem_12298, e1, aux_lem_7875] at this
  · rintro h _ ⟨z, hz, rfl⟩
    have := congrArg (Z.a⁻¹ *ᵥ ·) (h z hz)
    rw [mulVecLin_apply, ← aux_eq_lem_14197, mulVec_mulVec _ w', aux_sym_8197]
    simpa only [mulVec_mulVec, ← Matrix.mul_assoc, aux_sym_619, Matrix.one_mul] using this
  · have := h _ ⟨z, hz, rfl⟩
    rw [mulVecLin_apply, ← aux_eq_lem_14197, mulVec_mulVec _ w', aux_sym_8197] at this
    rw [← mulVec_mulVec, this, mulVec_mulVec, aux_sym_7014, one_mulVec]
  · have := map_isIntegral_int (aux_sym_4629 e1 e2) (aux_lem_24049 hF (z := (p : ℚ) ^ (c' * k) • δ ^ k) (by
      rw [smul_pow, aux_sym_3657, ← pow_mul, mul_comm, pow_mul, ← smul_pow]; exact j'.pow _))
    rwa [show aux_sym_4629 e1 e2 _ = β * _ * α from rfl, Matrix.mul_smul, Matrix.smul_mul] at this
  · rw [← hw, show (β * δ ^ k * α) ^ (f * c) = β * _ * α from (map_pow (aux_sym_4629 e1 e2) _ _).symm, aux_sym_3657, aux_eq_lem_7517, aux_eq_lem_7517, aux_eq_lem_15127, ← aux_sym_5555,
      ← pow_mul, mul_comm (f * c)]
  · let ev := (Pi.evalRingHom (fun q : auxDef_9580 p => ℚ_[q.1.1]) q).mapMatrix (m := Fin D.n)
    show ev (w' * aux_sym_4055 p (β * δ ^ k * α)) = ev (γ ^ (c' * k) * w')
    rw [← hw, aux_eq_lem_7517, aux_eq_lem_7517, aux_eq_lem_15127, pow_mul]
    simp only [map_mul ev, map_pow ev _ k]
    rw [show ev (aux_sym_4055 p δ) = ev ((Z.a * γ * Z.a⁻¹) ^ c') from j₂ q hq]
omit hp in
theorem aux_lem_22657 {n l : ℕ} {H : aux_sym_7836.AuxNs4060 n l} {R : Type} [CommRing R] {Λ Λ' : aux_sym_5566.AuxStruct24 l} {A A' : Subring R} (h : Λ ≤ Λ') (h' : A ≤ A') :
    aux_sym_5566.G H Λ A ≤ aux_sym_5566.G H Λ' A' := sup_le_sup (Submonoid.closure_mono fun _ ⟨ν, u, a, b, c⟩ => ⟨ν, u, h' a, h' b, c⟩)
  (Submonoid.closure_mono fun _ ⟨i, a, b, x, c, d⟩ => ⟨i, a, h b, x, h' c, d⟩)
omit hp in
theorem aux_mem_lem_1077 {e : Loc p} {Λ b} (h : ∃ k ∈ aux_sym_5566.G e.H Λ e.W.toSubring, b = k * e.H.aux_sym_9569 e.μ e.ϖ) :
    b ∈ aux_sym_5566.G e.H ⊤ ⊤ ∧ e.aux_sym_7894 Λ e.μ b 1 := by
  obtain ⟨k, hk, rfl⟩ := h
  exact ⟨mul_mem (aux_lem_22657 le_top le_top hk) ((le_sup_left : aux_sym_5566.T _ _ ≤ _) (Submonoid.subset_closure ⟨_, _, trivial, trivial, rfl⟩)),
    one_mem _, k, hk, 1, one_mem _, by rw [inv_one, Matrix.one_mul, Matrix.map_one _ (map_zero _) (map_one _)]⟩
theorem aux_decl_977 {n : ℕ} (ν : ℂ → ℝ) (ϱ : aux_sym_5046 n ℂ) : ∃ B : ℕ, ∀ i j, ν (ϱ i j) ≤ p ^ B := by
  obtain ⟨M, h⟩ := (Set.finite_range fun i : Fin n × Fin n => ν (ϱ i.1 i.2)).bddAbove
  obtain ⟨B, hB⟩ := pow_unbounded_of_one_lt M (Nat.one_lt_cast.2 hp.out.one_lt : (1 : ℝ) < p)
  exact ⟨B, fun i j => (h ⟨(i, j), rfl⟩).trans hB.le⟩
omit hp in
theorem AuxNs2335.pow {q η} (h : AuxNs2335 (p := p) D q η) {m : ℕ} (hm : 0 < m) : AuxNs2335 D q (η ^ m) := fun k hk => by
  rw [← pow_mul]
  exact h _ (Nat.mul_pos hm hk)
omit hp in
theorem aux_lem_29828 {n : ℕ} (y : aux_sym_3583 n ℝ) : y ∈ aux_sym_4713 (⊤ : aux_sym_5898 n) := by
  rw [pi_eq_sum_univ' y]
  exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Pi.single i 1, trivial, funext fun j => by
    simp only [aux_sym_8218, Pi.single_apply]; split_ifs <;> simp⟩)
theorem aux_sym_6738.aux_lem_245 {c x h} (a : aux_sym_6738 P c x h) (u : IsUnit h) : Function.Surjective P.E.mulVec := fun z => by
  obtain ⟨-, -, Q, ⟨d, -, α, ⟨-, -, β, -, -, e2, -⟩, -, -, aux_sym_7858⟩, -, E₀, on, aux_sym_755⟩ := a
  obtain ⟨z', hz⟩ : h⁻¹ *ᵥ z ∈ LinearMap.range E₀.mulVecLin := by
    rw [Submodule.eq_top_of_finrank_eq ((c.fr _ _ _ on).2.1.1.trans (Module.finrank_fin_fun ℂ).symm)]
    trivial
  refine ⟨AuxNs6498.aux_decl_38 β *ᵥ z', ?_⟩
  rw [← aux_sym_7858, aux_sym_755, mulVec_mulVec, Matrix.mul_assoc, show AuxNs6498.aux_decl_38 α * AuxNs6498.aux_decl_38 β = AuxNs6498.aux_decl_38 (α * β) from
    (Matrix.map_mul (f := Rat.castHom ℂ)).symm, e2, AuxNs6498.aux_decl_38, Matrix.map_one _ Rat.cast_zero Rat.cast_one, Matrix.mul_one,
    ← mulVec_mulVec, show E₀ *ᵥ z' = _ from hz, mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 u), one_mulVec]
theorem aux_lem_30252 (h : AuxStruct50 P b γ) : AuxStruct27 D ⊤ 0 P.y ∧ matrixDef_269 ⊤ 0 ⊤ P := by
  obtain ⟨-, ⟨h, -, u, -, -, c, x, a, -⟩, -⟩ := h
  obtain ⟨i, hy, -⟩ := a.2.1.1
  refine ⟨⟨⟨hy, fun _ _ _ _ => trivial, aux_lem_29828 _⟩, trivial, fun z _ => by simp [ad, aux_sym_7755], fun _ _ h z _ => h z trivial,
    0, trivial, fun _ _ => trivial⟩, Set.ext fun z => ⟨fun _ _ _ => trivial, fun _ => ?_⟩⟩
  obtain ⟨z', rfl⟩ := a.aux_lem_245 (u.map e.K.subtype.mapMatrix) z
  refine ⟨z', ⟨by simp [ad], fun x _ => ?_⟩, rfl⟩
  rw [pi_eq_sum_univ' (D.pm x *ᵥ z')]
  exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨Pi.single i 1, aux_lem_29828 _, funext fun j => by
    simp only [aux_sym_135, Pi.single_apply]; split_ifs <;> simp⟩)
omit hp in
theorem aux_lem_21089 {U : aux_sym_5898 D.n} {t : aux_sym_3583 D.n ℚ} {y : aux_sym_3583 D.n ℝ} (hy : y ∈ aux_sym_4713 U) (h : ∀ a ∈ U, ad D.L ℚ a *ᵥ t = 0) :
    ad D.L ℝ y *ᵥ aux_sym_8218 t = 0 := by
  induction hy using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a, ha, rfl⟩ := hz
    have : ad D.L ℝ (aux_sym_8218 a) = (ad D.L ℚ a).map (Rat.castHom ℝ) := Matrix.ext fun i j => by simp [ad, aux_sym_8218, Matrix.sum_apply]
    exact funext fun i => this ▸ (RingHom.map_mulVec (Rat.castHom ℝ) _ t i).symm.trans (by rw [h a ha]; simp)
  | zero => simp [ad]
  | add a b _ _ ha hb => rw [show ad D.L ℝ (a + b) = ad D.L ℝ a + ad D.L ℝ b by simp [ad, add_smul, Finset.sum_add_distrib],
      add_mulVec, ha, hb, add_zero]
  | smul r a _ ha => rw [show ad D.L ℝ (r • a) = r • ad D.L ℝ a by simp [ad, Finset.smul_sum, smul_smul], smul_mulVec, ha, smul_zero]
omit hp in
theorem aux_sym_2988 {n : ℕ} {θ z : aux_sym_5046 n ℚ} (h : z ∈ Algebra.adjoin ℚ {θ}) : (minpoly ℚ z).natDegree ≤ (minpoly ℚ θ).natDegree := by
  rw [show minpoly ℚ z = minpoly ℚ (⟨z, h⟩ : Algebra.adjoin ℚ {θ}) from
    minpoly.algHom_eq (Algebra.adjoin ℚ {θ}).val Subtype.val_injective ⟨z, h⟩]
  refine (minpoly.natDegree_le _).trans ?_
  rw [← Subalgebra.finrank_toSubmodule, ← Submodule.span_range_natDegree_eq_adjoin (minpoly.monic (Matrix.isIntegral θ))
    (minpoly.aeval ℚ θ)]
  exact (finrank_span_finset_le_card _).trans ((@Finset.card_image_le _ _ _ _ (_)).trans_eq (Finset.card_range _))
omit hp in
theorem ring_hom_complex_eq_lem_4 {ζ ζ' : ℂ} (h : IsAlgebraic ℚ ζ) (h' : IsAlgebraic ℚ ζ') :
    ∃ z : ℂ, IsAlgebraic ℚ z ∧ ∀ σ : ℂ ≃+* ℂ, σ z = z → σ ζ = ζ ∧ σ ζ' = ζ' :=
  haveI := IntermediateField.finiteDimensional_adjoin_pair h.isIntegral h'.isIntegral
  let ⟨z, a, b⟩ := aux_lem_10096 (IntermediateField.adjoin ℚ {ζ, ζ'})
  ⟨z, a, fun σ e => ⟨b σ e _ (IntermediateField.subset_adjoin _ _ (.inl rfl)), b σ e _ (IntermediateField.subset_adjoin _ _ (.inr rfl))⟩⟩

omit hp in
theorem aux_lem_29482 : auxDef_3322 := by
  rintro S ⟨env, rec, root, aux_sym_886, grp, -, aux_sym_9570, base, rat, aux_sym_8436, aux_sym_2337, tor, pass, aux_sym_6591, theta, aux_sym_499, den, ord, -, -⟩ hb aux_sym_5619 D aux_sym_10991 r₀ hr h2
  obtain ⟨g, c1, ζ, aux_sym_7014, env⟩ := env D aux_sym_10991
  obtain ⟨aux_sym_2847, ζ', hR, aux_sym_619, rec⟩ := rec D aux_sym_10991
  obtain ⟨aux_sym_10075, hT, root⟩ := root D (3 * r₀) (by omega)
  obtain ⟨z, aux_sym_2634, aux_sym_6603⟩ := ring_hom_complex_eq_lem_4 aux_sym_7014 aux_sym_619
  obtain ⟨aux_sym_2906, hY, aux_sym_886⟩ := aux_sym_886 D _ g aux_sym_10991
  obtain ⟨c2, -, grp⟩ := grp D _ g aux_sym_10991
  obtain ⟨aux_sym_10146, -, aux_sym_9570⟩ := aux_sym_9570 D _ g aux_sym_10991
  obtain ⟨aux_sym_10046, -, base⟩ := base D _ g aux_sym_10991
  obtain ⟨aux_sym_4544, -, rat⟩ := rat D _ g aux_sym_10991
  obtain ⟨aux_sym_6327, -, aux_sym_8436⟩ := aux_sym_8436 D _ g aux_sym_10991
  obtain ⟨aux_sym_6317, -, aux_sym_2337⟩ := aux_sym_2337 D _ g aux_sym_10991
  obtain ⟨aux_sym_4986, -, tor⟩ := tor g.toAuxStruct242
  obtain ⟨aux_sym_6792, hP, pass⟩ := pass D _ g aux_sym_10991
  obtain ⟨aux_sym_9575, -, aux_sym_6591⟩ := aux_sym_6591 D _ g aux_sym_10991
  obtain ⟨h_step_42461, -, ord⟩ := ord D _ g aux_sym_10991
  obtain ⟨aux_sym_7589, -, hb⟩ := hb D _ g aux_sym_10991
  obtain ⟨_, theta⟩ := theta D
  obtain ⟨aux_sym_10316, den⟩ := den D
  have h0 : 0 < aux_sym_10075 * (aux_sym_6792 * aux_sym_2847) := by positivity
  obtain ⟨aux_sym_6769, -, aux_sym_5619⟩ := aux_sym_5619 r₀ _ hr.out.pos h0 D _ g aux_sym_10991
  refine ⟨_, c1 + aux_sym_2847 + aux_sym_2906 + c2 + aux_sym_10146 + aux_sym_10046 + aux_sym_4544 + aux_sym_6327 + aux_sym_6317 + aux_sym_4986 + aux_sym_6792 + aux_sym_9575 + h_step_42461 + aux_sym_7589 + aux_sym_6769 + r₀, z, h0, aux_sym_2634,
    fun p v y u cp aux_sym_10448 cg hc hz good mk => ?_⟩
  haveI := Fact.mk v.hp.1
  obtain ⟨e, rfl, eg⟩ := env p v (by omega) cp (aux_sym_6603 _ hz).1
  have G : aux_sym_5294 e := fun a h => ⟨((aux_sym_9570 p e eg (by omega)).2 a ((grp p e eg (by omega)).2.1 h)).1,
    (((grp p e eg (by omega)).1 _ (.inl (.inr rfl))).2 a h).2⟩
  have R : aux_sym_491 e (3 * r₀) aux_sym_2847 aux_sym_10075 := ⟨fun x 𝔱 f u => rec p e.v x 𝔱 f u (by omega) (aux_sym_6603 _ hz).2, root p⟩
  obtain ⟨Y, aux_sym_886⟩ := aux_sym_886 p e eg (by omega)
  obtain ⟨E, b, γ, aux_sym_6587, bs⟩ := base p e eg (by omega) y u good mk
  obtain ⟨η, h_step_17050, h_step_25330, h_step_31012, aux_sym_2271⟩ := (aux_sym_2337 p e eg (by omega) ⟨⟨r₀, hr.out⟩, (by omega : r₀ ≠ p)⟩ _ b γ u h2 bs mk aux_sym_6587 aux_sym_10448 cg).1
  obtain ⟨j, sj⟩ := (rat p e eg (by omega) _ b γ bs).2.2 η h_step_17050 h_step_25330
  obtain ⟨aux_sym_7167, aux_sym_4350, aux_sym_725, m, hm, -, pp⟩ := ((rat p e eg (by omega) _ b γ bs).2.1 η j sj).2 h_step_31012
  have wn := bs.2.2.2.2.2
  have aux_sym_9323 := aux_sym_8436 p e eg (by omega) _ b γ bs
  obtain ⟨ϱ, t1, t2, aux_sym_9222⟩ := tor p e.toLoc (congrArg AuxStruct292.toAuxStruct242 eg) (by omega) b {j ^ m} (aux_mem_lem_1077 wn).1 aux_sym_9323.1 bs.2.2.1 (by
    simp only [Finset.mem_singleton, forall_eq]
    exact ⟨pow_mem aux_sym_7167 m, aux_sym_9323.2 _ _ pp, (map_pow e.σ.mapMatrix j m).trans (congrArg (· ^ m) aux_sym_4350), Commute.pow_left aux_sym_725 m, trivial,
      pp.2.2⟩)
  obtain ⟨B, hB⟩ := aux_decl_977 (p := p) e.v.ν ϱ
  obtain ⟨f, h₁, Q, Z, Δ, aux_sym_6886⟩ := pass p e eg (by omega) _ Y aux_sym_886 ⊤ _ b γ ϱ B bs (aux_mem_lem_1077 wn).2 t1 t2 hB
  obtain ⟨c, x, h, a1, a2⟩ := aux_sym_6886.unit
  obtain ⟨𝔱, -, -, mt, -, -, -, -, -, -, -, ta, -⟩ := aux_sym_6591 p e eg (by omega) Z c x h _ _ _ a1 a2 pp.1.1 pp.1.2.1
    (aux_sym_6886.fix _ _ pp (aux_sym_9222 _ (Finset.mem_singleton_self _))) (aux_sym_2271.pow hm)
  have ta := ta γ (aux_mem_lem_2506 bs.2.2.2.1) pp.2.1.symm
  obtain ⟨a, ha⟩ := hb p e eg (by omega) (2 * (aux_sym_6792 * (B + 1)))
  obtain ⟨x, hx, w, w', E', -, lw, mv, st⟩ := ord p e eg (by omega) _ _ Y ⊤ 0 ⊤ _ b γ ϱ _ f h₁ Q Z Δ a hY hP aux_sym_886 (aux_lem_30252 bs).1
    (aux_lem_30252 bs).2 bs wn aux_sym_6886 ha
  obtain ⟨α, β, -, -, -, -, -, -, aux_sym_6595, aux_sym_8537, mt', h_step_11456, δ, d1, d2, d3, aux_sym_5663⟩ := aux_sym_6886.aux_sym_7902 R G (by omega) hR bs.2.2.2.1 mt ta mv (aux_sym_6792 * aux_sym_2847)
  obtain ⟨t, ht, sp⟩ := (aux_sym_499 D _ x mt').2
  obtain ⟨θ, N, -, h_step_28617, -, h_step_41897⟩ := theta x hx.1 t (∑ i, (t i).natAbs) (fun i => by
    rw [Int.abs_eq_natAbs]; exact_mod_cast Finset.single_le_sum (f := fun i => (t i).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)) (aux_lem_21089 mt'.1.2.2 ((mt'.2 _).1 ht))
  have h_step_18029 := h_step_41897 1 one_pos
  rw [pow_one] at h_step_18029
  have i0 : AuxNs742 D _ θ := ⟨h_step_28617.2.1, (aux_lem_25016 h_step_28617).2.1, fun z hz => (h_step_18029.2 z).2 ((mt'.2 z).1 hz _ ht)⟩
  have h_step_34343 := sp.trans (Nat.add_le_add_right (Nat.sub_le_sub_right (aux_sym_2988 h_step_18029.1) 1) _)
  have aux_sym_9054 := fun δ N' i => den _ x θ δ N N' mt' i0 i (aux_lem_25016 h_step_28617) h_step_34343
  have aux_sym_3262 := of_poly_finrank_lem (E := (aux_sym_2906 * aux_sym_6792 * (a + 1) * p ^ (aux_sym_6792 * (B + 1) + 1)) ^ h_step_42461 + N + (N + 2) ^ aux_sym_10316 * p ^ (aux_sym_10075 * (aux_sym_6792 * aux_sym_2847)) +
      ((N + 2) ^ aux_sym_10316 + (aux_sym_10075 * (aux_sym_6792 * aux_sym_2847) + 1) * (f * aux_sym_2847)))
    ⟨by omega, dvd_mul_right _ _, Nat.Coprime.mul_left ((Nat.coprime_primes Nat.prime_three e.v.hp.1).2 (by omega))
      ((Nat.coprime_primes hr.out e.v.hp.1).2 (by omega))⟩ aux_sym_6587 lw (G.aux_decl_130 (aux_mem_lem_2506 bs.2.2.2.1)).1
    (fun q => (aux_lem_12701 bs.2.2.2.1 q).2) aux_sym_6595 aux_sym_8537 mt' ((h_step_11456 γ).1 ta) i0 (aux_lem_25016 h_step_28617) (aux_sym_9054 θ 1 i0).2.1 ⟨(aux_sym_9054 θ 1 i0).1, h_step_34343⟩
    (fun δ N' i => (aux_sym_9054 δ N' i).2.2) d1 d2 (Nat.mul_pos aux_sym_6886.frob.1 hR) d3 aux_sym_5663
    (fun M l => ⟨(st M l).1.1, (st M l).2 _ (by omega)⟩) (by omega) (by omega) (by omega)
  have le : p ^ aux_sym_6769 ≤ p ^ (c1 + aux_sym_2847 + aux_sym_2906 + c2 + aux_sym_10146 + aux_sym_10046 + aux_sym_4544 + aux_sym_6327 + aux_sym_6317 + aux_sym_4986 + aux_sym_6792 + aux_sym_9575 + h_step_42461 + aux_sym_7589 + aux_sym_6769 + r₀) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨aux_sym_5336, aux_sym_5555⟩ := aux_sym_5619 p e eg (by omega) _ b γ u _ _ x w _ θ δ bs mk aux_sym_6587 aux_sym_3262
  refine ⟨_, _, x, w, _, θ, δ, aux_sym_3262, ?_, fun aux_sym_8275 => ?_, fun N g a b c d => (aux_sym_5555 N g a b c d).trans (Nat.cast_le.2 le)⟩
  · rw [mul_comm aux_sym_10075]
    exact ((mul_dvd_mul_right aux_sym_6886.frob.2.2.1 aux_sym_2847).trans (aux_lem_16213 hR)).trans ((dvd_mul_right _ _).trans (aux_lem_16213 hT))
  · obtain ⟨η, a, b, c, ⟨N, d, d'⟩, N', f, f'⟩ := aux_sym_5336 aux_sym_8275
    exact ⟨η, a, b, c, ⟨N, d.trans le, d'⟩, N', f.trans le, f'⟩

end aux_sym_6671.aux_sym_4504
