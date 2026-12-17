import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrix27
import Proofs.Padic.PadicMatrixSubmodule10

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_3065.B
open Matrix NumberField Module L aux_sym_6929.AuxNs1318
open aux_sym_7836 (AuxNs5604 aux_sym_3395 aux_sym_10647 AuxNs34)
open E (AuxStruct297 AuxNs5436 aux_sym_274 aux_sym_8136)
open aux_sym_2639 hiding aux_sym_360 AuxStruct27 AuxNs4126
open aux_sym_6929 (Val aux_sym_8736 aux_sym_360 aux_sym_10744)
open aux_sym_10278 (aux_sym_9701)
open Filter Topology
section
variable {n : ℕ} {L : MatrixSumStruct n} {F : Type} [Field F]
theorem mem_of_subalgebra_lem_12 {W : aux_sym_5046 n F} {S : Set (aux_sym_5046 n F)} {𝒜 : Subalgebra F (aux_sym_5046 n F)} (h : ∀ b ∈ S, ∃ a ∈ 𝒜, SemiconjBy W a b) :
    ∀ x ∈ Algebra.adjoin F S, ∃ a ∈ 𝒜, SemiconjBy W a x := fun x m => by
  induction m using Algebra.adjoin_induction with
  | mem x m => exact h x m
  | algebraMap r => exact ⟨_, 𝒜.algebraMap_mem r, (Algebra.commutes r W).symm⟩
  | add _ _ _ _ p q => exact p.elim fun a p => q.elim fun b q => ⟨_, add_mem p.1 q.1, p.2.add_right q.2⟩
  | mul _ _ _ _ p q => exact p.elim fun a p => q.elim fun b q => ⟨_, mul_mem p.1 q.1, p.2.mul_right q.2⟩
theorem aeval_of_poly_lem_15 {W A B : aux_sym_5046 n F} (h : SemiconjBy W A B) (P : Polynomial F) : SemiconjBy W (Polynomial.aeval A P) (Polynomial.aeval B P) := by
  induction P using Polynomial.induction_on' with
  | add _ _ p q => rw [map_add, map_add]; exact p.add_right q
  | monomial k r => rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial]
                    exact SemiconjBy.mul_right (Algebra.commutes r W).symm (h.pow_right k)
theorem aux_mem_lem_1918 {g x : aux_sym_5046 n F} {V : aux_sym_6650 n F} (h : ∀ a ∈ V, g *ᵥ a ∈ V) (m : x ∈ Algebra.adjoin F {g}) : ∀ a ∈ V, x *ᵥ a ∈ V := by
  induction m using Algebra.adjoin_induction with
  | mem x m => exact m ▸ h
  | algebraMap r => exact fun a p => by rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]; exact V.smul_mem r p
  | add _ _ _ _ p q => exact fun a u => by rw [add_mulVec]; exact add_mem (p a u) (q a u)
  | mul _ _ _ _ p q => exact fun a u => by rw [← mulVec_mulVec]; exact p _ (q a u)
theorem aux_iff_lem_794 {V : aux_sym_6650 n F} {a : aux_sym_3583 n F} : a ∈ aux_sym_9307 L V ↔ ∀ b ∈ V, ad L F a *ᵥ b ∈ V := by
  simp only [aux_sym_9307, Submodule.mem_iInf, Submodule.mem_comap, mulVecLin_apply, aux_eq_lem_10312 a, neg_mem_iff]
theorem complex_of_poly_aeval_lem_2 {W A x x' : aux_sym_5046 n ℂ} {P : Polynomial ℂ} (s : P.Separable) (e : Polynomial.aeval A P = 0) (m : x' ∈ Algebra.adjoin ℂ {A})
    (u : IsUnit W) (h : SemiconjBy W x' x) : (minpoly ℂ x).Separable := by
  have := (Module.End.isSemisimple_of_squarefree_aeval_eq_zero (f := toLinAlgEquiv' A) s.squarefree (by
    rw [Polynomial.aeval_algHom_apply, e, map_zero])).of_mem_adjoin_singleton
      ((AlgHom.map_adjoin_singleton toLinAlgEquiv'.toAlgHom A).le ⟨x', m, rfl⟩)
  refine (PerfectField.separable_iff_squarefree.2 (minpoly.algEquiv_eq toLinAlgEquiv' x' ▸ this.minpoly_squarefree)).of_dvd
    (minpoly.dvd _ _ (u.mul_left_eq_zero.1 ?_))
  rw [← (aeval_of_poly_lem_15 h _).eq, minpoly.aeval, mul_zero]
theorem aux_le_lem_4845 {J} (aux_sym_5952 : J ∈ aux_sym_8060 L) {g ε : aux_sym_5046 n ℂ} {a : aux_sym_3583 n ℂ} (m : g ∈ Algebra.adjoin ℂ {ad L ℂ a}) (h : aux_sym_10576 L g) (u : IsUnit g)
    (e : ε * ε = ε) (c : Commute ε (ad L ℂ a)) : aux_decl_579 (ε * g + (1 - ε)) ≤ aux_decl_579 (ε * ad L ℂ a) := by
  obtain _ | n := n
  · exact (aux_le_lem_3046 _).trans (Nat.zero_le _)
  obtain ⟨x, x0, hx⟩ : ∃ x, x ≠ 0 ∧ ad L ℂ a *ᵥ x = 0 :=
    (eq_or_ne a 0).elim (fun o => ⟨1, one_ne_zero, by rw [o, aux_eq_zero_lem_1359, zero_mulVec]⟩) fun o => ⟨a, o, aux_sym_6513 a⟩
  have f : g *ᵥ x = x := aux_injective_lem_139 aux_sym_5952 (u.mul_right_cancel ((h x).symm.trans (Algebra.commute_of_mem_adjoin_singleton_of_commute m
    (sub_eq_zero.1 (by rw [← aux_eq_lem_5927, hx, aux_eq_zero_lem_1359]) : _ * _ = _).symm).eq.symm))
  rw [Algebra.adjoin_singleton_eq_range_aeval] at m
  obtain ⟨P, rfl : Polynomial.aeval _ P = g⟩ := m
  have t : ∀ A : aux_sym_5046 (n + 1) ℂ, Polynomial.aeval A P = Polynomial.aeval A P.divX * A + P.coeff 0 • 1 := fun A => by
    conv_lhs => rw [← P.divX_mul_X_add]
    simp [Algebra.algebraMap_eq_smul_one]
  rw [t, add_mulVec, ← mulVec_mulVec, hx, mulVec_zero, zero_add, smul_mulVec, one_mulVec] at f
  rw [smul_left_injective ℂ x0 (f.trans (one_smul _ x).symm), one_smul] at t
  have s : SemiconjBy ε (ad L ℂ a) (ε * ad L ℂ a) := by rw [SemiconjBy, mul_assoc, ← c.eq, ← mul_assoc, e]
  rw [show ε * _ + (1 - ε) = Polynomial.aeval (ε * ad L ℂ a) P by
      rw [t, t (ε * _), ← mul_assoc, ← (aeval_of_poly_lem_15 s _).eq, mul_add, mul_assoc, mul_one]; abel,
    aux_decl_579, spectrum.map_polynomial_aeval_of_nonempty _ _ (spectrum.nonempty_of_isAlgClosed_of_finiteDimensional ℂ _)]
  exact Set.ncard_image_le (finite_spectrum _)
theorem iff_of_complex_lem_50 {V : aux_sym_5898 n} {a : aux_sym_3583 n ℂ} : a ∈ aux_sym_9307 L (aux_sym_13 V) ↔ a ∈ aux_sym_13 (aux_sym_9307 L V) := by
  refine ⟨fun h => aux_lem_3956.2 fun φ => Submodule.mem_iInf _ |>.2 fun x => Submodule.mem_iInf _ |>.2 fun m => ?_, fun h =>
    Submodule.span_le.2 ?_ h⟩
  · have := aux_lem_3956.1 (neg_mem (aux_iff_lem_794.1 h (Rat.castHom ℂ ∘ x) (Submodule.subset_span ⟨x, m, rfl⟩))) φ
    rw [← aux_eq_lem_10312, ← aux_eq_lem_10227] at this
    exact (congrArg (· ∈ V) (funext fun i => by simp [mulVec, dotProduct, ← Rat.smul_def])).mp this
  · rintro _ ⟨a, p, rfl⟩
    refine aux_iff_lem_794.2 (Submodule.span_le (p := (aux_sym_13 V).comap (mulVecLin _)).2 ?_)
    rintro _ ⟨b, q, rfl⟩
    exact Submodule.subset_span ⟨_, aux_iff_lem_794.1 p b q, (aux_eq_lem_91 (Rat.castHom ℂ) _ b).trans (by rw [aux_eq_lem_10227]; rfl)⟩
theorem aux_lem_27474 {l m : ℕ} [Fact l.Prime] {g : aux_sym_5046 n ℚ_[l]} {a} (h : aux_sym_5128 L (g ^ m) a) (o : 0 < m) : aux_sym_5128 L g a :=
  h.elim fun j h => ⟨m * j, mul_pos o h.1, by simpa only [← pow_mul, mul_assoc] using h.2⟩
end
theorem submodule_le_of_ring_hom_submonoid_lem (aux_sym_4537 : matrixSubmoduleSubmonoidDef) {n l : ℕ} [Fact l.Prime] (L : MatrixSumStruct n) {F : Type} [Field F] [CharZero F] [IsAlgClosed F] (κ : ℚ_[l] →+* F)
    {ν : AbsoluteValue F ℝ} (c : ∀ x, ν (κ x) = ‖x‖) {ε : aux_sym_5046 n F} (e : ε * ε = ε) (𝒯 : Submonoid (aux_sym_5046 n ℚ_[l])) {m}
    (h : ∀ g ∈ 𝒯, Commute ε (g.map κ) ∧ (spectrum F (ε * g.map κ + (1 - ε))).ncard ≤ m) :
    ∀ A ∈ Submodule.span F {A | ∃ g ∈ 𝒯, ∃ a, aux_sym_5128 L g a ∧ A = ε * ad L F (κ ∘ a)}, (spectrum F A).ncard ≤ m := fun A p => by
  let := ν.toNormedField
  replace c := (AddMonoidHomClass.isometry_of_norm κ c).continuous
  refine aux_sym_4537 F n m ⟨⟨(fun g : aux_sym_5046 n ℚ_[l] => ε * g.map κ + (1 - ε)) '' 𝒯, ?_⟩, 1, one_mem 𝒯, by simp⟩ (fun j => κ (l ^ j))
    (fun j => (map_ne_zero κ).2 (pow_ne_zero j (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)))
    (map_zero κ ▸ (c.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one))
    (by rintro _ ⟨g, a, rfl⟩; exact (h g a).2) A (Submodule.span_mono ?_ p)
  · rintro _ _ ⟨g, a, rfl⟩ ⟨g', b, rfl⟩
    exact ⟨g * g', mul_mem a b, by simp only [aux_eq_lem_9016 e (h g a).1, Matrix.map_mul]⟩
  rintro _ ⟨g, b, a, ⟨j, -, t⟩, rfl⟩
  rw [← aux_eq_lem_10227]
  refine ⟨_, fun i => ⟨g ^ (j * l ^ i), pow_mem b _, rfl⟩, ((((continuous_const (y := ε)).matrix_mul (continuous_id.matrix_map c)).tendsto _).comp t).congr
    fun i => ?_⟩
  have : ∀ (s : ℚ_[l]) (X : aux_sym_5046 n ℚ_[l]), (s⁻¹ • (X - 1)).map κ = (κ s)⁻¹ • (X.map κ - 1) := fun s X =>
    Matrix.ext fun a b => by simp [one_apply, apply_ite κ]
  simp only [Function.comp, id, this, mul_smul_comm, mul_sub, mul_one]
  congr 1; abel
theorem aux_lem_6213 (aux_sym_5655 : F.AuxNs5713) {D : AuxStruct54} {U y} (t : D.AuxNs458 U y) (u : U ≤ D.aux_decl_364 y) : aux_sym_9307 D.L (D.aux_decl_364 y) ≤ aux_sym_9307 D.L (aux_sym_251 D U) := fun a p => by
  have b : D.aux_decl_364 y ≤ aux_sym_9307 D.L U := sInf_le ⟨fun x p x' q => aux_iff_lem_794.2 fun b r => by
    rw [aux_eq_lem_5927, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
    exact sub_mem (aux_iff_lem_794.1 p _ (aux_iff_lem_794.1 q b r)) (aux_iff_lem_794.1 q _ (aux_iff_lem_794.1 p b r)), aux_lem_33201.2 fun φ => aux_iff_lem_794.2 fun b r =>
      aux_eq_lem_3564 φ y b ▸ aux_lem_33201.1 (t.1.2.2 b r) φ⟩
  have c : U ≤ U.comap (ad D.L ℚ a).mulVecLin := ((aux_sym_5655 D U y).2 t).2.1.ge.trans (Submodule.span_le.2 (by
    rintro _ ⟨x, q, x', r, rfl⟩
    have := add_mem (aux_iff_lem_794.1 (b (aux_iff_lem_794.1 p x (u q))) x' r) (neg_mem (aux_iff_lem_794.1 (b (aux_iff_lem_794.1 p x' (u r))) x q))
    rwa [← aux_eq_lem_10312, aux_eq_lem_5927, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, sub_add_cancel] at this))
  refine aux_iff_lem_794.2 (Submodule.span_le (p := (aux_sym_251 D U).comap (mulVecLin _)).2 ?_)
  rintro _ ⟨ω, q, x, r, rfl⟩
  exact Submodule.subset_span ⟨ω, q, _, c r, by simp only [mulVecLin_apply, mulVec_mulVec, q a]⟩
section
variable {D : AuxStruct54} {C : D.AuxNs171} {k : AuxStruct297} {y : aux_sym_3583 D.n ℝ} (R : AuxNs6127 C k y) {σ : aux_sym_2949 k} {l : ℕ} [Fact l.Prime] {ε : aux_sym_5046 D.n ℂ} {u}
theorem aux_decl_43 (h : C.AuxNs1714 σ.1 y y u) : aux_sym_6929.AuxNs6770.aux_sym_998 (R.ϱ l σ) u := fun i j N o => by simpa [aux_sym_274, aux_sym_3395] using (R.lim σ u h l).2 N o i j
theorem aux_decl_25 (h : C.AuxNs1714 σ.1 y y u) : AuxNs6770 u (R.ϱ l σ) := tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j =>
  tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun m => by
    simpa [norm_sub_rev] using aux_decl_43 R (l := l) h i j _ (pow_pos (Fact.out : l.Prime).pos m))
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (Padic.norm_p_lt_one (p := l))))
open aux_sym_6929.AuxNs6770 in
theorem aux_decl_445 {n : ℕ} {U : aux_sym_5898 n} {g : aux_sym_5046 n ℚ_[l]} {u} (h : aux_sym_998 g u) (f : AuxNs339 u U U) (i : ℚ_[l] →+* ℂ) : ∀ a ∈ aux_sym_13 U, g.map i *ᵥ a ∈ aux_sym_13 U :=
  submodule_le_lem_33 (K := ℂ) (P := (aux_sym_13 U).comap (g.map i).mulVecLin) fun a m => by
    have k : g *ᵥ aux_sym_529 _ a ∈ Submodule.span ℚ_[l] ((fun x i => (x i : ℚ_[l])) '' (U : Set (aux_sym_3583 n ℚ))) := by
      refine (Submodule.closed_of_finiteDimensional _).closure_subset (Metric.mem_closure_iff.2 fun ε e => ?_)
      obtain ⟨N, p, q⟩ := aux_sym_8430 (l := l) e
      obtain ⟨b, aux_sym_8407, aux_sym_6691⟩ := f N p a m
      refine ⟨_, Submodule.subset_span ⟨aux_sym_7755 b, aux_sym_8407, rfl⟩, (dist_pi_lt_iff e).2 fun i => lt_of_le_of_lt ?_ q⟩
      rw [dist_eq_norm]
      exact aux_sym_6326 (h.aux_sym_317 a i N p) (aux_sym_115 (aux_sym_6691 i)) (by simp [aux_sym_7755])
    show g.map i *ᵥ aux_sym_529 ℂ a ∈ aux_sym_13 U
    rw [eq_of_matrix_ring_hom_lem_7]
    exact aux_lem_3956.2 fun φ => aux_sym_4674.1 k (φ.comp i.toRatAlgHom.toLinearMap)
variable {R}
theorem ne_zero_of_log_lem (log : auxDef_13449) {a} (h : aux_sym_5128 D.L (R.ϱ l σ) a) {m : ℕ} (o : 0 < m) :
    ∃ (a' : _) (q : ℚ_[l]), q ≠ 0 ∧ aux_sym_5128 D.L (R.ϱ l (σ ^ m)) a' ∧ a = q • a' := by
  obtain ⟨a', p⟩ := (log _ _ l _ ⟨_, D.mem⟩ (aux_sym_5702 R l (σ ^ m))).1
  obtain ⟨q, q0, e⟩ := ((log _ _ l _ ⟨_, D.mem⟩ (aux_sym_5702 R l σ)).2 a' (aux_lem_27474 (map_pow (R.ϱ l) σ m ▸ p) o)).2.1 a h
  exact ⟨a', q, Rat.cast_ne_zero.2 q0.ne', p, e⟩
theorem aux_sym_5205 (h_step_52353 : submoduleComplexFinsetDef_5) (e : AuxNs369 D ε) {ω} (h : ω ∈ aux_sym_6671.W.auxDef_2239 D) : ∃ z : ℂ, z • ε = ε * aux_sym_9701 ω := by
  obtain ⟨s, a, -, b, c⟩ := (h_step_52353 D).2
  refine Submodule.mem_span_singleton.1 (Submodule.span_le (p := (Submodule.span ℂ {ε}).comap (LinearMap.mulLeft ℂ ε)).2
    (fun ε' m => Submodule.mem_span_singleton.2 ?_) (b.ge (Submodule.subset_span ⟨ω, h, rfl⟩)))
  obtain rfl | d := eq_or_ne ε ε'
  exacts [⟨1, (one_smul _ _).trans e.1.symm⟩, ⟨0, (zero_smul _ _).trans ((c ε ((a ε).2 e)).2 ε' m d).symm⟩]
theorem complex_le_of_log_lem (aux_sym_4537 : matrixSubmoduleSubmonoidDef) (log : auxDef_13449) (h_step_52353 : submoduleComplexFinsetDef_5) (v : aux_sym_360 l) (e : AuxNs369 D ε) {m} (h : ∀ τ ∈ K R (l ^ 2), aux_sym_8261 v.κ ε (R.ϱ l τ) ≤ m)
    {U} (r : ∀ x ∈ U, (fun i => (x i : ℚ_[l])) ∈ aux_decl_27 l C k y) {a} (p : aux_sym_5128 D.L (R.ϱ l σ) a) :
    ∀ b ∈ aux_sym_13 (aux_sym_251 D U), aux_decl_579 (ε * ad D.L ℂ (v.κ ∘ a + b)) ≤ m := fun b q => by
  obtain ⟨T, hT⟩ : ∃ T : aux_sym_6650 D.n ℂ, ∀ b, b ∈ T ↔ ε * ad D.L ℂ b ∈ Submodule.span ℂ {A | ∃ g ∈ (K R (l ^ 2)).toSubmonoid.map (R.ϱ l),
      ∃ a, aux_sym_5128 D.L g a ∧ A = ε * ad D.L ℂ (v.κ ∘ a)} :=
    ⟨Submodule.comap (LinearMap.mulLeft ℂ ε ∘ₗ aux_sym_5248 D.L ℂ) _, fun _ => Submodule.mem_comap⟩
  have aux_sym_10448 : ∀ (c : ℚ_[l]) (x : aux_sym_3583 D.n ℚ_[l]), v.κ ∘ (c • x) = v.κ c • v.κ ∘ x := fun c x => funext fun _ => map_mul _ _ _
  have t1 : ∀ σ a, aux_sym_5128 D.L (R.ϱ l σ) a → v.κ ∘ a ∈ T := fun σ a p => by
    obtain ⟨j, o, -, w⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (aux_ne_zero_lem_1136 R (pow_pos (Fact.out : l.Prime).pos 2)).1 σ
    obtain ⟨a', q, -, p', e'⟩ := ne_zero_of_log_lem log p o
    rw [e', aux_sym_10448]
    exact T.smul_mem _ ((hT _).2 (Submodule.subset_span ⟨_, ⟨_, w, rfl⟩, a', p', rfl⟩))
  have t2 : ∀ ω ∈ aux_sym_6671.W.auxDef_2239 D, ∀ b ∈ T, aux_sym_9701 ω *ᵥ b ∈ T := fun ω c b m => by
    obtain ⟨z, f⟩ := aux_sym_5205 h_step_52353 e c
    rw [hT, aux_eq_lem_4900 (z := aux_sym_9701 ω) (aux_lem_21788 (Rat.castHom ℂ) c), ← mul_assoc, ← f, smul_mul_assoc]
    exact Submodule.smul_mem _ z ((hT b).1 m)
  have aux_sym_9222 : ∀ x ∈ aux_decl_27 l C k y, v.κ ∘ x ∈ T := fun x m => by
    induction m using Submodule.span_induction with
    | mem x m =>
      obtain ⟨ω, c, u, g, a, ⟨τ, f, w⟩, s, p, rfl⟩ := m
      rw [aux_sym_6929.AuxNs1318.aux_eq_lem_91, eq_of_ring_hom_prime_lem_2]
      exact t2 ω c _ (t1 ⟨τ, aux_iff_lem_440.2 f⟩ a (by rwa [← tendsto_nhds_unique s (aux_decl_25 R (σ := ⟨τ, aux_iff_lem_440.2 f⟩) w)]))
    | zero => rw [show v.κ ∘ (0 : aux_sym_3583 D.n _) = 0 from funext fun _ => map_zero v.κ]; exact T.zero_mem
    | add x z _ _ p q => rw [show v.κ ∘ (x + z) = v.κ ∘ x + v.κ ∘ z from funext fun _ => map_add v.κ _ _]; exact T.add_mem p q
    | smul c x _ p => rw [aux_sym_10448]; exact T.smul_mem _ p
  have aux_sym_8421 : aux_sym_251 D U ≤ (T.restrictScalars ℚ).comap ((Algebra.linearMap ℚ ℂ).compLeft _) := Submodule.span_le.2 (by
    rintro _ ⟨ω, c, x, m, rfl⟩
    change Rat.castHom ℂ ∘ _ ∈ T
    rw [aux_sym_6929.AuxNs1318.aux_eq_lem_91, show Rat.castHom ℂ ∘ x = v.κ ∘ (fun i => (x i : ℚ_[l])) from funext fun _ => (map_ratCast v.κ _).symm]
    exact t2 ω c _ (aux_sym_9222 _ (r x m)))
  exact submodule_le_of_ring_hom_submonoid_lem aux_sym_4537 D.L v.κ v.nm e.1 _ (by rintro _ ⟨g, w, rfl⟩; exact ⟨aux_sym_4626 v.κ log w e, h g w⟩) _
    ((hT _).1 (T.add_mem (t1 σ a p) (Submodule.span_le.2 (by rintro _ ⟨x, m, rfl⟩; exact aux_sym_8421 m) q)))
end
variable {S : aux_sym_10109}
theorem aux_sym_8208 (aux_sym_5655 : F.AuxNs5713) (aux_sym_4537 : matrixSubmoduleSubmonoidDef) (aux_sym_4826 : auxDef_146) (log : auxDef_13449) (h_step_52353 : submoduleComplexFinsetDef_5) (aux_sym_7536 : primeDef_80) (aux_sym_3817 : complexDef_482) (aux_sym_5615 : auxDef_11148) (aux_sym_7331 : complexDef_296)
    (h_step_26993 : Ext S → primeDef_152 S) : auxDef_3041 S := fun x rk D U₀ s => by
  obtain ⟨r₀, _, r2, aux_sym_7269⟩ := x.aux_sym_3262.1 D U₀ s
  obtain ⟨c, c', ζ, c0, az, aux_sym_3262⟩ := x.aux_sym_3262.2.1 D (aux_lem_30466 s) r₀ r2
  obtain ⟨c₁, aux_sym_1573⟩ := x.ar.2.2.2.1 D
  obtain ⟨c₂, id⟩ := aux_sym_3817 D
  refine ⟨c₁ + (c' + 3).factorial + 1 + (c' + c' + 1 + 1 + 1) * c₂, r₀, ζ, by omega, az, fun y hy k η R hi hh hz => ?_⟩
  obtain ⟨r, aux_sym_6612, r1, aux_sym_1573⟩ := aux_sym_1573 y k η hi hh
  have aux_sym_9368 : (2 : ℝ) ≤ finrank ℚ k + η + 2 := by have := hh.1; simp; positivity
  refine ⟨r * (c' + 3).factorial, by positivity, ?_, fun p w σ i aux_sym_6691 aux_sym_9087 aux_sym_5404 m top => ?_⟩
  · rw [Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    exact (aux_sym_4811 aux_sym_9368 r1 ((Real.log_le_self (by positivity)).trans (aux_sym_7853 aux_sym_9368 _))).trans (pow_le_pow_right₀ (by linarith) (Nat.le_add_right _ _))
  have aux_sym_838 := aux_lt_lem_149 w aux_sym_5404 (dvd_mul_left _ _)
  obtain ⟨γ, mk⟩ := R.ex σ
  obtain ⟨E, f, z, ω, 𝔱, δ₀, δ, aux_sym_3262, -, ce, -⟩ := aux_sym_3262 p w y γ aux_sym_6691 (aux_sym_7269 y hi.1 hy) ((aux_iff_lem_1104 (R := R) (by omega) mk).1 m) (by omega)
    (aux_sym_9087 ▸ aux_iff_lem_440.1 σ.2 _ hz) (aux_sym_1573 p w (mt (·.mul_right _) aux_sym_5404) (aux_sym_9087 ▸ aux_iff_lem_440.1 σ.2)) (aux_sym_9087 ▸ mk)
  obtain ⟨θ, e1, e2, aux_sym_7858, ⟨N, n1, j, aux_sym_6544⟩, N', aux_sym_1186, aux_sym_9071, aux_sym_9878⟩ := ce x.ar.1
  obtain ⟨aux_sym_1305, -, d1, d2, ⟨_, -, d3⟩, -⟩ := aux_sym_3262.frob
  have aux_sym_403 : aux_sym_4062 δ *ᵥ z = z := aux_lem_31391 (W := (aux_sym_4062 δ).mulVecLin.eqLocus .id).2 (fun a h => (eq_of_matrix_lem_481 δ a).trans (congrArg aux_sym_8218 (d2 a h))) aux_sym_3262.tor.1.2.2
  obtain ⟨sep, d, d0, dl, id⟩ := id z aux_sym_3262.tor.1.1 θ N N' (p ^ j) aux_sym_7858.1 (Algebra.commute_of_mem_adjoin_singleton_of_commute
    (aux_mem_lem_1247 (Rat.castHom ℝ) e1) ((aux_lem_29620 (Rat.castHom ℝ) d1.1 z).trans (congrArg (ad D.L ℝ · * _) aux_sym_403)).symm).eq.symm
    (fun ω h => (Algebra.commute_of_mem_adjoin_singleton_of_commute e1 ((h_step_52353 D).1 𝔱 δ (Submodule.ext fun b =>
      aux_iff_lem_1823.trans (aux_sym_3262.tor.2.1 b).symm) ⟨(isUnit_iff_isUnit_det _).2 d3.2.1.isUnit, d1.1⟩ d2 ω h).symm).eq.symm) aux_sym_6544 aux_sym_9071 aux_sym_9878
  have t := aux_sym_7536 D _ k y R _ p w r₀ γ c E f z ω 𝔱 δ₀ δ (by omega) mk aux_sym_3262
  obtain ⟨W', -, aux_sym_4648, h_step_39768, aux_sym_2875, -⟩ := t 3 (by omega)
  refine ⟨d, (dl.trans ?_).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _)), d0, fun l _ v a o aux_sym_6360 => ?_⟩
  · have p2 : (2 : ℝ) ≤ p := by exact_mod_cast (by omega : 2 ≤ p)
    exact_mod_cast aux_le_lem_5854 (aux_sym_4811 p2 (aux_sym_4811 p2 (show (N : ℝ) ≤ p ^ c' by exact_mod_cast n1) (show (N' : ℝ) ≤ p ^ c' by exact_mod_cast aux_sym_1186))
      (p2.trans_eq (pow_one _).symm)) c₂
  obtain ⟨W, -, aux_sym_3055, aux_sym_2416, aux_sym_9490, -⟩ := t l o
  have u := aux_sym_3055.1.1.map v.κ.mapMatrix
  obtain ⟨A, a1, a2⟩ : ∃ A ∈ Algebra.adjoin ℂ {aux_sym_9701 θ}, SemiconjBy (W.map v.κ) A (ad D.L ℂ (v.κ ∘ a)) := by
    obtain ⟨a, q, -, h_step_6235, rfl⟩ := ne_zero_of_log_lem log aux_sym_6360 (mul_pos c0 aux_sym_1305)
    rw [← aux_eq_lem_10227, aux_sym_8511]
    refine mem_of_subalgebra_lem_12 ?_ _ (aux_mem_lem_1247 v.κ (Subalgebra.smul_mem _ ((log _ _ l _ ⟨_, D.mem⟩ (aux_sym_5702 R l _)).2 a h_step_6235).1 q))
    rintro _ rfl
    refine ⟨aux_sym_9701 δ ^ f, pow_mem (aux_mem_lem_1247 (Rat.castHom ℂ) e2) f, ?_⟩
    rw [← eq_of_ring_hom_prime_lem_2 v.κ, ← Matrix.map_pow, map_pow]
    exact SemiconjBy.map aux_sym_9490 v.κ.mapMatrix
  refine ⟨fun π m e => ?_, fun U ex => aux_sym_7331 D U y _ (aux_sym_5615 D U y ex.1).1 (iff_of_complex_lem_50.2 (Submodule.span_mono (Set.image_mono (aux_lem_6213 aux_sym_5655 ex.1 ex.2.1))
    (iff_of_complex_lem_50.1 (aux_iff_lem_794.2 (aux_mem_lem_1918 (aux_decl_445 (aux_decl_43 R mk) (x.aux_sym_3262.2.2.2.2.1 D σ y γ _ mk (aux_lem_32166 hi.1)) v.κ) (aux_eq_lem_10227 v.κ a ▸ aux_mem_lem_1247 v.κ
      ((log _ _ l _ ⟨_, D.mem⟩ (aux_sym_5702 R l σ)).2 a aux_sym_6360).1)))))) (complex_of_poly_aeval_lem_2 (sep.map (f := Rat.castHom ℂ)) ((aeval_eq_of_poly_lem_10 (Rat.castHom ℂ) θ _).symm.trans
        (by rw [minpoly.aeval]; simp)) a1 u a2) fun ε e b q => (complex_le_of_log_lem aux_sym_4537 log h_step_52353 v e (fun τ => h_step_26993 x D U₀ s y hy k η R i σ hi hh top l v ε τ e)
          (rk D y k U hi ex l) aux_sym_6360 b q).trans ?_⟩
  · obtain ⟨π', m', e'⟩ := mem_of_subalgebra_lem_12 (W := W.map v.κ) (𝒜 := aux_sym_299 D (aux_sym_9701 θ)) (by
      rintro _ (rfl | ⟨ω, h, rfl⟩)
      exacts [⟨A, Algebra.adjoin_mono (by simp) a1, a2⟩, ⟨_, Algebra.subset_adjoin (.inr ⟨ω, h, rfl⟩), (aux_sym_8630 v.κ aux_sym_2416 ω h).symm⟩]) π m
    have := (aux_sym_8736.mul (A := W.map v.κ) (fun a b => (v.nm _).trans_le (aux_sym_3055.2.1 a b)) (id v.toVal (by
      rw [← map_natCast v.κ, v.nm]; exact Padic.norm_natCast_eq_one_iff.2 (((Nat.coprime_primes Fact.out w.hp.1).2 o).pow_right j)) π' m'
      (u.mul_left_cancel ((e'.mul_right e').eq.trans (by rw [e]; exact e'.eq.symm)))) one_pos.le one_pos.le).mul (B := W⁻¹.map v.κ)
      (fun a b => (v.nm _).trans_le (aux_sym_3055.2.2 a b)) (by positivity) one_pos.le
    rwa [mul_one, mul_one, mul_smul_comm, e'.eq, smul_mul_assoc, mul_assoc, ← Matrix.map_mul,
      mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).1 aux_sym_3055.1.1), Matrix.map_one _ (map_zero _) (map_one _), mul_one] at this
  obtain ⟨m, o, -, h⟩ := Subgroup.exists_pow_mem_of_index_ne_zero (aux_ne_zero_lem_1136 R (pow_pos (Fact.out : l.Prime).pos 2)).1 (σ ^ (c * f))
  have o' := mul_pos (mul_pos c0 aux_sym_1305) o
  rw [← pow_mul] at h
  rw [← eq_of_log_lem_2 i aux_sym_4826 log (show σ ∈ K R (3 ^ 2) from top.1) e o', aux_eq_lem_14260 i h_step_52353 aux_sym_4648 h_step_39768 aux_sym_2875 e, ← aux_eq_lem_14260 v.κ h_step_52353 aux_sym_3055 aux_sym_2416 aux_sym_9490 e]
  obtain ⟨a', q, q0, h_step_6235, e'⟩ := ne_zero_of_log_lem log aux_sym_6360 o'
  refine aux_le_lem_4845 D.mem (aux_eq_lem_10227 v.κ a ▸ aux_mem_lem_1247 v.κ (Algebra.adjoin_le ?_ (mem_of_log_lem log h h_step_6235))) (aux_lem_29620 _ (aux_sym_5702 R l _).1.2)
    ((aux_sym_5702 R l _).1.1.map v.κ.mapMatrix) e.1 (e.2.1 _)
  rintro _ rfl
  rw [← (inv_smul_eq_iff₀ q0).2 e', aux_sym_8511]
  exact Subalgebra.smul_mem _ (Algebra.self_mem_adjoin_singleton _ _) _
end aux_sym_6671.aux_sym_3065.B
