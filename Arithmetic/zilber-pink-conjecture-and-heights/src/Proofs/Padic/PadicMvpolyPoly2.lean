import Proofs.Matrix.MatrixFinrankSubmodule43

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.E7
open Matrix Complex aux_sym_6671.L aux_sym_6671.aux_sym_2639 aux_sym_6671.E.AuxNs2752 aux_sym_6671.Top.U Module Filter Topology aux_sym_6671.aux_sym_2902 MvPolynomial
open aux_sym_6671.E.AuxNs4262 hiding aux_eq_lem_10227 aux_eq_lem_2050
open scoped aux_sym_6671.E.AuxNs4262
open E (AuxStruct297 AuxNs181 aux_sym_7106 aux_sym_274 aux_sym_3254)
variable {n : ℕ} {L : MatrixSumStruct n}
section
variable {K : Type} [Field K] {𝒮 : Set (aux_sym_5046 n K)} {g g' ε H : aux_sym_5046 n K} {z : K} {b : aux_sym_3583 n K}
def aux_sym_1100 (𝒮 : Set (aux_sym_5046 n K)) (g : aux_sym_5046 n K) : Prop := ∀ Q : MvPolynomial (Fin n × Fin n) K,
  (∀ a ∈ 𝒮, eval (fun i => a i.1 i.2) Q = 0) → eval (fun i => g i.1 i.2) Q = 0
theorem mvpoly_eval_eq_of_linear_map_lem (φ : aux_sym_5046 n K →ₗ[K] K) : ∃ Q : MvPolynomial (Fin n × Fin n) K, ∀ a : aux_sym_5046 n K, eval (fun i => a i.1 i.2) Q = φ a :=
  ⟨∑ i, ∑ j, X (i, j) * C (φ (single i j 1)), fun a => by
    conv_rhs => rw [matrix_eq_sum_single a]
    simp only [map_sum, map_mul, eval_X, eval_C]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [← smul_eq_mul, ← map_smul, smul_single, smul_eq_mul, mul_one]⟩
theorem aux_sym_1100.aux_sym_378 (h : aux_sym_1100 𝒮 g) {W : Submodule K (aux_sym_5046 n K)} (e : ∀ a ∈ 𝒮, a ∈ W) : g ∈ W :=
  (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W g).1 fun φ u => by
    obtain ⟨Q, q⟩ := mvpoly_eval_eq_of_linear_map_lem φ
    exact (q g).symm.trans (h Q fun a m => (q a).trans ((Submodule.mem_dualAnnihilator φ).1 u a (e a m)))
theorem aux_sym_1100.map (h : aux_sym_1100 𝒮 g) (f : aux_sym_5046 n K →ₗ[K] aux_sym_5046 n K) (c : aux_sym_5046 n K) {𝒯 : Set (aux_sym_5046 n K)} (e : ∀ a ∈ 𝒮, f a + c ∈ 𝒯) :
    aux_sym_1100 𝒯 (f g + c) := fun Q u => by
  obtain ⟨Q', q⟩ : ∃ Q' : MvPolynomial (Fin n × Fin n) K, ∀ a : aux_sym_5046 n K,
      eval (fun i => a i.1 i.2) Q' = eval (fun i => (f a + c) i.1 i.2) Q := by
    clear u
    induction Q using MvPolynomial.induction_on with
    | C t => exact ⟨C t, fun _ => by simp only [eval_C]⟩
    | add p q a b => exact a.elim fun p' a => b.elim fun q' b => ⟨p' + q', fun x => by rw [map_add, map_add, a, b]⟩
    | mul_X p i a =>
      obtain ⟨p', a⟩ := a
      obtain ⟨r, b⟩ := mvpoly_eval_eq_of_linear_map_lem (entryLinearMap K K i.1 i.2 ∘ₗ f)
      exact ⟨p' * (r + C (c i.1 i.2)), fun x => by rw [map_mul, map_mul, map_add, a, b, eval_C, eval_X]; rfl⟩
  exact (q g).symm.trans (h Q' fun a m => (q a).trans (u _ (e a m)))
def aux_sym_2 (ε g : aux_sym_5046 n K) : aux_sym_5046 n K := ε * g + (1 - ε)
theorem aux_eq_lem_9902 : aux_sym_2 ε 1 = 1 := by rw [aux_sym_2, mul_one, add_sub_cancel]
theorem aux_eq_lem_1333 (i : ε * ε = ε) (c : g * ε = ε * g) : aux_sym_2 ε (g * g') = aux_sym_2 ε g * aux_sym_2 ε g' := by
  have h : ε * g * ε = ε * g := by rw [mul_assoc, c, ← mul_assoc, i]
  simp only [aux_sym_2, mul_add, add_mul, mul_sub, sub_mul, ← mul_assoc, h, i, mul_one, one_mul]
  abel
theorem aux_eq_lem_14089 (i : ε * ε = ε) : ε * aux_sym_2 ε g = ε * g := by rw [aux_sym_2, mul_add, mul_sub, ← mul_assoc, i, mul_one, sub_self, add_zero]
theorem aux_eq_lem_11598 (i : ε * ε = ε) (c : g * ε = ε * g) : aux_sym_2 ε g * ε = ε * g := by
  rw [aux_sym_2, add_mul, sub_mul, mul_assoc, c, ← mul_assoc, i, one_mul, sub_self, add_zero]
theorem aux_lem_4978 (e : ε ∈ aux_decl_138 L K) (i : ε * ε = ε) (h : aux_sym_10576 L g) : aux_sym_10576 L (aux_sym_2 ε g) := fun x => by
  have a : ∀ y, ε * ad L K y * ε = ε * ad L K y := fun y => by rw [mul_assoc, ← aux_sym_3892.1 e, ← mul_assoc, i]
  rw [aux_sym_2, add_mulVec, ← mulVec_mulVec, aux_sym_5935, aux_eq_lem_2242 e, aux_eq_lem_2242 (sub_mem (one_mem _) e), add_mul, mul_assoc, h]
  simp only [mul_add, add_mul, mul_sub, sub_mul, ← mul_assoc, a, mul_one, one_mul, ← aux_sym_3892.1 e]
  abel
theorem aux_le_lem_3046 (g : aux_sym_5046 n K) : (spectrum K g).ncard ≤ n := by
  classical
  refine (Set.ncard_le_ncard (t := g.charpoly.roots.toFinset) (fun a u => ?_) (Finset.finite_toSet _)).trans ?_
  · exact Multiset.mem_toFinset.2 ((Polynomial.mem_roots g.charpoly_monic.ne_zero).2 (mem_spectrum_iff_isRoot_charpoly.1 u))
  · rw [Set.ncard_coe_finset]
    exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans_eq (by simp))
variable [CharZero K]
def aux_sym_255 (H : aux_sym_5046 n K) (z : K) : aux_sym_5046 n K := 1 + (z - 1) • (2 : K)⁻¹ • (H ^ 2 + H) + (z⁻¹ - 1) • (2 : K)⁻¹ • (H ^ 2 - H)
theorem i_sup_eq_lem_52 (h : H ^ 3 = H) : ⨆ k, aux_sym_7418 H k = ⊤ := Submodule.eq_top_iff'.2 fun v => by
  have e : ∀ (k : ℤ) (M : aux_sym_5046 n K), H * M = (k : K) • M → M *ᵥ v ∈ ⨆ k, aux_sym_7418 H k := fun k M e =>
    Submodule.mem_iSup_of_mem k (aux_iff_lem_1556.2 (by rw [mulVec_mulVec, e, smul_mulVec]))
  have := add_mem (e 0 (1 - H ^ 2) (by rw [mul_sub, ← pow_succ', h]; simp)) (Submodule.smul_mem _ (2 : K)⁻¹ (add_mem
    (e 1 (H ^ 2 + H) (by rw [mul_add, ← pow_succ', h, ← sq, add_comm]; simp))
    (e (-1) (H ^ 2 - H) (by rw [mul_sub, ← pow_succ', h, ← sq]; simp))))
  rwa [← add_mulVec, ← smul_mulVec, ← add_mulVec, add_add_sub_cancel, ← two_smul K, inv_smul_smul₀ two_ne_zero, sub_add_cancel,
    one_mulVec] at this
theorem aux_eq_lem_1083 (h : H ^ 3 = H) (z : K) (k : ℤ) : ∀ w ∈ aux_sym_7418 H k, aux_sym_255 H z *ᵥ w = z ^ k • w := fun w u => by
  have e := aux_iff_lem_1556.1 u
  have e2 : H ^ 2 *ᵥ w = ((k : K) * k) • w := by rw [sq, ← mulVec_mulVec, e, mulVec_smul, e, smul_smul]
  have aux_sym_7858 : ((k * (k - 1) * (k + 1) : ℤ) : K) • w = 0 := by
    have := congrArg (· *ᵥ w) h
    simp only [pow_succ' H 2, ← mulVec_mulVec, e2, mulVec_smul, e, smul_smul] at this
    rw [← sub_eq_zero.2 this, ← sub_smul]
    congr 1
    push_cast
    ring
  rcases smul_eq_zero.1 aux_sym_7858 with aux_sym_7858 | rfl
  · simp only [aux_sym_255, add_mulVec, sub_mulVec, smul_mulVec, one_mulVec, e, e2]
    rcases mul_eq_zero.1 (Int.cast_eq_zero.1 aux_sym_7858) with aux_sym_7858 | aux_sym_7858
    · rcases mul_eq_zero.1 aux_sym_7858 with rfl | aux_sym_7858
      · simp
      · rw [sub_eq_zero.1 aux_sym_7858, zpow_one, Int.cast_one]; module
    · rw [eq_neg_of_add_eq_zero_left aux_sym_7858, _root_.zpow_neg_one, Int.cast_neg, Int.cast_one]; module
  · rw [mulVec_zero, smul_zero]
theorem aux_eq_lem_7765 (h : H ^ 3 = H) (z0 : z ≠ 0) : aux_sym_255 H z * aux_sym_255 H z⁻¹ = 1 := eq_of_i_sup_lem_3 (i_sup_eq_lem_52 h) fun k w u => by
  rw [← mulVec_mulVec, aux_eq_lem_1083 h _ k w u, mulVec_smul, aux_eq_lem_1083 h _ k w u, smul_smul, ← _root_.mul_zpow, inv_mul_cancel₀ z0,
    _root_.one_zpow, one_smul, one_mulVec]
theorem aux_lem_7313 (h : ad L K b ^ 3 = ad L K b) (z0 : z ≠ 0) : aux_sym_10576 L (aux_sym_255 (ad L K b) z) := by
  obtain ⟨s, a, e⟩ := eq_of_i_sup_lem (i_sup_eq_lem_52 h) z0
  rwa [eq_of_i_sup_lem_3 (i_sup_eq_lem_52 h) fun k w u => (aux_eq_lem_1083 h z k w u).trans (e k w u).symm]
omit [CharZero K] in
theorem aux_eq_lem_11522 (c : Commute H g) : aux_sym_255 H z * g = g * aux_sym_255 H z :=
  ((Commute.one_left g).add_left ((((c.pow_left 2).add_left c).smul_left _).smul_left _)).add_left
    ((((c.pow_left 2).sub_left c).smul_left _).smul_left _)
omit [CharZero K] in
theorem aux_eq_lem_8257 (i : ε * ε = ε) (c : ε * H = H * ε) : aux_sym_2 ε (aux_sym_255 H z) = aux_sym_255 (ε * H) z := by
  rw [aux_sym_255, aux_sym_255, aux_sym_2, Commute.mul_pow c, sq ε, i]
  simp only [mul_add, mul_sub, mul_smul_comm, mul_one]
  abel
omit [CharZero K] in
theorem aux_eq_lem_8981 (i : g * g' = 1) : g * aux_sym_255 H z * g' = aux_sym_255 (g * H * g') z := by
  rw [aux_sym_255, aux_sym_255, aux_eq_lem_13971 i (mul_eq_one_comm.1 i)]
  simp only [mul_add, mul_sub, add_mul, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, i]
omit [CharZero K] in
theorem aux_eq_lem_3943 {K' : Type} [Field K'] (f : K →+* K') : (aux_sym_255 H z).map f = aux_sym_255 (H.map f) (f z) := Matrix.ext fun i j => by
  simp [aux_sym_255, one_apply, sq, mul_apply, apply_ite f, map_ofNat]
theorem aux_lem_21184 {s : Set (aux_sym_3583 n ℚ)} {V : aux_sym_6650 n K} (e : ∀ v ∈ s, aux_sym_10744 K v ∈ V) : ∀ v ∈ Submodule.span ℚ s, aux_sym_10744 K v ∈ V :=
  (Submodule.span_le (p := (V.restrictScalars ℚ).comap ((Algebra.linearMap ℚ K).compLeft _))).2 e
theorem aux_sym_9875 {V : aux_sym_6650 n K} (e : ∀ v, aux_sym_10744 K v ∈ V) (y : aux_sym_3583 n K) : y ∈ V := by
  rw [pi_eq_sum_univ' y]
  exact sum_mem fun i _ => V.smul_mem _ (aux_eq_lem_8214 (R := K) i ▸ e _)
omit [CharZero K] in
theorem aux_sym_4391 (U : aux_sym_6650 n K) : ∃ A : aux_sym_5046 n K, (∀ a, A *ᵥ a ∈ U) ∧ ∀ a ∈ U, A *ᵥ a = a := by
  obtain ⟨f, e⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
  have q := LinearMap.toMatrix'_mulVec (U.subtype ∘ₗ f)
  exact ⟨_, fun a => q a ▸ (f a).2, fun a u => (q a).trans (congrArg Subtype.val (LinearMap.congr_fun e ⟨a, u⟩))⟩
variable (L) in
def aux_sym_3555 (A : aux_sym_5046 n K) : aux_sym_6650 n K where
  carrier := {v | ∃ f : aux_sym_5046 n K →ₗ[K] aux_sym_3583 n K, ∀ g, (∀ X ∈ aux_decl_138 L K, g * X = X * g) → f (g * A) = g *ᵥ v}
  add_mem' := fun ⟨f, a⟩ ⟨f', b⟩ => ⟨f + f', fun g c => by rw [LinearMap.add_apply, a g c, b g c, mulVec_add]⟩
  zero_mem' := ⟨0, fun g _ => (mulVec_zero g).symm⟩
  smul_mem' := fun t _ ⟨f, a⟩ => ⟨t • f, fun g c => by rw [LinearMap.smul_apply, a g c, mulVec_smul]⟩
omit [CharZero K] in
theorem aux_mem_lem_700 {A X : aux_sym_5046 n K} (c : X ∈ aux_decl_138 L K) (v : aux_sym_3583 n K) : X *ᵥ A *ᵥ v ∈ aux_sym_3555 L A :=
  ⟨X.mulVecLin ∘ₗ (mulVecBilin K K).flip v, fun g e => show X *ᵥ (g * A) *ᵥ v = _ by
    rw [← mulVec_mulVec, mulVec_mulVec, ← e X c, ← mulVec_mulVec]⟩
end
theorem tendsto_nhds_of_norm_lem {K : Type} [NormedField K] [CharZero K] (H : aux_sym_5046 n K) {t : ℕ → K} (z : ∀ j, t j ≠ 0 ∧ 1 + t j ≠ 0)
    (h : Tendsto t atTop (𝓝 0)) : Tendsto (fun j => (t j)⁻¹ • (aux_sym_255 H (1 + t j) - 1)) atTop (𝓝 H) := by
  have := ((((h.const_add 1).inv₀ (by simp)).neg.smul_const ((2 : K)⁻¹ • (H ^ 2 - H))).const_add ((2 : K)⁻¹ • (H ^ 2 + H))).congr
    (f₂ := fun j => (t j)⁻¹ • (aux_sym_255 H (1 + t j) - 1)) fun j => by
      have := (z j).1
      have := (z j).2
      rw [aux_sym_255]
      match_scalars <;> field_simp <;> ring
  rwa [show (2 : K)⁻¹ • (H ^ 2 + H) + -(1 + 0 : K)⁻¹ • (2 : K)⁻¹ • (H ^ 2 - H) = H by rw [add_zero, inv_one]; module] at this

variable {l : ℕ} [Fact l.Prime] {D : AuxStruct54} {y : aux_sym_3583 D.n ℝ} {k : AuxStruct297} {S : aux_sym_10109}
theorem aux_lem_1604 : Continuous (aux_sym_1197 l) := continuous_algebraMap _ _
theorem aux_sym_4070 (j : ℕ) : aux_sym_1197 l (l ^ (j + 1)) ≠ 0 ∧ 1 + aux_sym_1197 l (l ^ (j + 1)) ≠ 0 :=
  ⟨(map_ne_zero _).2 (pow_ne_zero _ aux_sym_7933), by
    have : ((1 + l ^ (j + 1) : ℕ) : auxDef_8242 l) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    simpa using this⟩
theorem tendsto_nhds_lem_34 : Tendsto (fun j : ℕ => aux_sym_1197 l (l ^ (j + 1))) atTop (𝓝 0) :=
  map_zero (aux_sym_1197 l) ▸ (aux_lem_1604.tendsto 0).comp (aux_sym_10808.comp (tendsto_add_atTop_nat 1))
omit [Fact l.Prime] in
theorem list_prod_mem_of_submonoid_lem {s : ℕ} {Z : Fin s → aux_sym_3583 D.n ℂ} (h : ∀ i, ad D.L ℂ (Z i) ^ 3 = 0) {P : Submonoid (aux_sym_5046 D.n ℂ)}
    (e : ∀ i, Lie.AuxNs120 D.L (D.e2 (Z i)) → D.e2 (Z i) ∈ P) : (List.ofFn fun i => D.e2 (Z i)).prod ∈ P :=
  P.list_prod_mem (List.forall_mem_ofFn_iff.2 fun i => e i ⟨.of_mul_eq_one _ (aux_eq_lem_1726 (h i)), complex_lem_91 (h i)⟩)
def submonoidDef_6 {K : Type} [Field K] (L : MatrixSumStruct n) : Submonoid (aux_sym_5046 n K) :=
  ⟨⟨{g | Lie.AuxNs120 L g}, fun a b => ⟨a.1.mul b.1, aux_sym_10576.mul a.2 b.2⟩⟩, isUnit_one, fun x => by rw [one_mul, mul_one, one_mulVec]⟩
theorem aux_sym_3163 (ht : AuxNs2521.mvpolySubmoduleComplexDef_9 S) (h : (S.C D).AuxStruct101 k y) (σ : ℂ ≃+* auxDef_8242 l) : ∃ (s : ℕ) (Z : Fin s → aux_sym_3583 D.n ℂ) (b : aux_sym_3583 D.n (auxDef_8242 l)),
    (∀ i, Z i ∈ Submodule.span ℂ (aux_sym_135 '' (aux_sym_4713 (D.aux_decl_364 y) : Set (aux_sym_3583 D.n ℝ))) ∧ ad D.L ℂ (Z i) ^ 3 = 0) ∧
    b = σ ∘ ((List.ofFn fun i => D.e2 (Z i)).prod *ᵥ (-I • aux_sym_135 y)) ∧ ad D.L _ b ^ 3 = ad D.L _ b ∧
    ∀ A : aux_sym_5046 D.n ℚ, (∀ a, A *ᵥ a ∈ D.aux_sym_1508 (D.aux_decl_364 y)) → ∀ z ≠ 0,
      aux_sym_1100 {X | ∃ g ∈ aux_sym_6952 l (S.C D) k y, X = g.map (aux_sym_1197 l) * aux_sym_3042 _ A} (aux_sym_255 (ad D.L _ b) z * aux_sym_3042 _ A) := by
  obtain ⟨φ, f⟩ := E.AuxNs4533.aux_lem_24980 l
  obtain ⟨s, Z, g, aux_sym_5944, e, H⟩ := ht D y k h l ⟨(NormedField.toAbsoluteValue _).comp (f := σ.toRingHom) σ.injective,
    σ.trans (φ.toRingEquiv.trans σ.symm), fun a b => (congrArg norm (map_add σ a b)).trans_le (IsUltrametricDist.norm_add_le_max _ _),
    ⟨Fact.out, (congrArg norm ((map_natCast σ l).trans (map_natCast (aux_sym_1197 l) l).symm)).trans ((norm_algebraMap' _ _).trans Padic.norm_p)⟩,
    fun a => ⟨(congrArg norm (σ.apply_symm_apply _)).trans (E.AuxNs4533.norm_eq_lem_73 l φ _), fun u => show ‖σ (σ.symm (φ (σ a)) - a ^ l)‖ < 1 by
      rw [map_sub, map_pow, σ.apply_symm_apply]; exact f _ u⟩⟩
  have aux_sym_4870 : Lie.AuxNs120 D.L g := e ▸ list_prod_mem_of_submonoid_lem (P := submonoidDef_6 D.L) (fun i => (aux_sym_5944 i).2) fun _ a => a
  obtain ⟨i, i', -⟩ := aux_lem_273 aux_sym_4870
  have e1 : ad D.L _ (σ ∘ (g *ᵥ (-I • aux_sym_135 y))) = (g * (-I • D.aux_sym_905 y) * g⁻¹).map σ := by
    rw [AuxStruct54.aux_sym_905, ← aux_sym_8511, ← aux_sym_10576.aux_eq_lem_13733 aux_sym_4870.2 i]
    exact (aux_eq_lem_10227 σ.toRingHom _).symm
  have q : ∀ (x : Fin D.n × Fin D.n → ℂ) (Q : MvPolynomial _ (auxDef_8242 l)), σ (eval x (map σ.symm.toRingHom Q)) = eval (σ ∘ x) Q :=
    fun x Q => by induction Q using MvPolynomial.induction_on <;> simp_all
  refine ⟨s, Z, _, aux_sym_5944, rfl, ?_, fun A hA z z0 Q hQ => ?_⟩
  · rw [← e, e1]
    refine (map_pow σ.toRingHom.mapMatrix _ 3).symm.trans (congrArg σ.toRingHom.mapMatrix ?_)
    rw [aux_eq_lem_13971 i i', smul_pow, AuxStruct54.aux_sym_905, complex_eq_lem_155 (connectedComponentIn_subset _ _ h.1), neg_pow, I_pow_three]
    simp [show (-1 : ℂ) ^ 3 = -1 by norm_num]
  · have := congrArg σ (H A (map σ.symm.toRingHom Q) hA (fun τ u a m => by
      obtain ⟨g, t⟩ := aux_exists_lem_238 (l := l) m
      have := (((continuous_eval Q).comp (continuous_pi fun i : Fin D.n × Fin D.n => ((continuous_id.matrix_map aux_lem_1604).matrix_mul
        (continuous_const (y := aux_sym_3042 (auxDef_8242 l) A))).matrix_elem i.1 i.2)).norm.tendsto g).comp t
      simp only [Function.comp_apply, id, hQ _ ⟨g, ⟨u, ⟨τ, a, m⟩, t⟩, rfl⟩, norm_zero] at this
      refine this.congr fun j => congrArg norm (Eq.trans ?_ (q _ Q).symm)
      exact congrArg (eval · Q) (funext fun i => by simp [mul_apply, aux_sym_3042, aux_sym_7836.aux_sym_3395])) (σ.symm z) ((map_ne_zero _).2 z0))
    rw [q, map_zero, show 1 + (σ.symm z - 1) • D.aux_sym_68 y + ((σ.symm z)⁻¹ - 1) • D.pm y = aux_sym_255 (-I • D.aux_sym_905 y) (σ.symm z) by
      rw [aux_sym_255, AuxStruct54.aux_sym_68, AuxStruct54.pm, smul_pow, neg_sq, I_sq]; module, aux_eq_lem_8981 i] at this
    rw [← e, e1, ← σ.apply_symm_apply z, ← eq_of_matrix_ring_hom_lem_15 σ.toRingHom, ← show _ = aux_sym_255 (Matrix.map _ σ) (σ _) from aux_eq_lem_3943 σ.toRingHom,
      ← Matrix.map_mul]
    exact this
end aux_sym_6671.E7
