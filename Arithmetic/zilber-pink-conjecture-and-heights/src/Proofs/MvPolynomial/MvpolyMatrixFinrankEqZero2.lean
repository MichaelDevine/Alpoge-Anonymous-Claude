import Proofs.Matrix.MatrixFinrankSubmoduleExists3
import Proofs.Matrix.MatrixSubmoduleFinset8

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2639.R
open Matrix Complex Module aux_sym_6671.L aux_sym_6671.aux_sym_2902 aux_sym_6671.E aux_sym_6671.LT aux_sym_6671.E.AuxNs2752
open aux_sym_10278 (aux_sym_9701)

theorem aux_sym_7960 {ι M : Type} [Fintype ι] [AddCommGroup M] [Module ℚ M] [FiniteDimensional ℚ M] (φ : (ι → ℚ) →ₗ[ℚ] End ℚ M)
    (h : ∀ c b, φ c (φ c b) = 0 → φ c b = 0) : ∃ c : ι → ℕ, (∀ i, c i ≤ finrank ℚ M) ∧
      ∀ a, (∀ b, φ a (φ (c ·) b) = φ (c ·) (φ a b)) → ∀ b, φ (c ·) b = 0 → φ a b = 0 := by
  classical
  have k : ∀ c, finrank ℚ (LinearMap.ker (φ c)) = (φ c).charpoly.natTrailingDegree := fun c => by
    have : ∀ (j : ℕ) b, (φ c ^ j) b = 0 → φ c b = 0 := fun j => Nat.rec (fun b (u : b = 0) => by rw [u, map_zero])
      (fun j ih b u => h c b (ih _ ((LinearMap.congr_fun (pow_succ _ j) b).symm.trans u))) j
    rw [← LinearMap.finrank_maxGenEigenspace_zero_eq, show (φ c).maxGenEigenspace 0 = LinearMap.ker (φ c) from Submodule.ext fun b => by
      simp only [End.mem_maxGenEigenspace, zero_smul, sub_zero]
      exact ⟨fun ⟨j, u⟩ => this j b u, fun u => ⟨1, u⟩⟩]
  obtain ⟨c, c1, c2⟩ : ∃ c : ι → ℕ, (∀ i, c i ≤ finrank ℚ M) ∧ φ.IsNilRegular (c ·) := by
    by_contra! z
    refine φ.polyCharpoly_coeff_nilRank_ne_zero (Pi.basisFun ℚ ι) (MvPolynomial.eq_zero_of_eval_zero_at_prod_finset _
      (fun _ => (Finset.range (finrank ℚ M + 1)).image Nat.cast) (fun i => ?_) fun x u => ?_)
    · rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
      exact Nat.lt_succ_of_le ((MvPolynomial.degreeOf_le_totalDegree _ i).trans ((φ.polyCharpoly_coeff_isHomogeneous _ _ _
        (Nat.add_sub_cancel' φ.nilRank_le_finrank)).totalDegree_le.trans (Nat.sub_le _ _)))
    · choose c c1 c2 using fun i => Finset.mem_image.1 (u i)
      obtain rfl := funext c2
      exact (φ.polyCharpoly_coeff_eval (Pi.basisFun ℚ ι) _ _).trans (not_not.1 (z c fun i =>
        Nat.le_of_lt_succ (Finset.mem_range.1 (c1 i))))
  refine ⟨c, c1, fun a u => ?_⟩
  generalize (fun i => (c i : ℚ)) = t at c2 u
  obtain ⟨g, g1⟩ := ((φ t).domRestrict (LinearMap.range (φ t))).exists_leftInverse_of_injective (LinearMap.ker_eq_bot'.2
    fun ⟨_, b, rfl⟩ v => Subtype.ext (h t b v))
  obtain ⟨μ, m⟩ := (End.finite_hasEigenvalue (g.comp ((φ a).domRestrict _))).exists_notMem
  have e : ∀ b, b ∈ LinearMap.ker (φ (a - μ • t)) ↔ φ a b = μ • φ t b := fun b => by simp [sub_eq_zero]
  have l : LinearMap.ker (φ (a - μ • t)) ≤ LinearMap.ker (φ t) := fun b v => by_contra fun d => m
    (End.hasEigenvalue_of_hasEigenvector (x := ⟨_, b, rfl⟩) ⟨End.mem_eigenspace_iff.2 (show g (φ a (φ t b)) = _ by
      rw [u, (e b).1 v, map_smul, map_smul]; exact congrArg _ (LinearMap.congr_fun g1 ⟨_, b, rfl⟩)),
        fun z => d (congrArg Subtype.val z)⟩)
  refine fun b v => ((e b).1 ((Submodule.eq_of_le_of_finrank_le l ?_).ge v)).trans (by rw [v, smul_zero])
  rw [k, k, (φ.isNilRegular_iff_natTrailingDegree_charpoly_eq_nilRank t).1 c2]
  exact φ.nilRank_le_natTrailingDegree_charpoly _

variable {D : AuxStruct54} {U V W 𝔱 : aux_sym_5898 D.n} {x y : aux_sym_3583 D.n ℝ} {e : aux_sym_5046 D.n ℂ}
theorem aux_iff_lem_1632 {a : aux_sym_3583 D.n ℚ} : aux_sym_5937 D.n a ∈ aux_sym_13 W ↔ a ∈ W := ⟨fun h => aux_iff_lem_1369.1 (aux_lem_33201.2 fun φ => by
  rw [aux_eq_lem_16066] at h; exact aux_lem_3956.1 h (φ.comp (reCLM.toLinearMap.restrictScalars ℚ))), aux_lem_15541⟩
theorem aux_sym_3228 (h : x ∈ D.X) {a : aux_sym_3583 D.n ℚ} (u : aux_sym_8701 D x a) {z} (k : aux_sym_1028 D.L (aux_sym_5937 D.n a) (aux_sym_1028 D.L (aux_sym_5937 D.n a) z) = 0) :
    aux_sym_1028 D.L (aux_sym_5937 D.n a) z = 0 := by
  rw [aux_eq_lem_16066] at k ⊢
  exact (aux_sym_3752 (l := 0) (aux_sym_122.aux_sym_4841 h) u).2 k
theorem gen {ι : Type} [Fintype ι] (h : x ∈ D.X) {s : ι → aux_sym_3583 D.n ℚ} (o : Submodule.span ℚ (Set.range s) = W) (k : ∀ a ∈ W, aux_sym_8701 D x a) :
    ∃ c : ι → ℕ, (∀ i, c i ≤ D.n) ∧ ∀ t, t = ∑ i, (c i : ℚ) • s i → t ∈ W ∧ ∀ a ∈ W, ad D.L ℚ a *ᵥ t = 0 →
      ∀ b, ad D.L ℚ t *ᵥ b = 0 → ad D.L ℚ a *ᵥ b = 0 := by
  have m : ∀ a, a ∈ W ↔ ∃ c : ι → ℚ, ∑ i, c i • s i = a := fun a => o ▸ Submodule.mem_span_range_iff_exists_fun ℚ
  obtain ⟨c, c1, c2⟩ := aux_sym_7960 (toLin'.toLinearMap ∘ₗ aux_sym_5248 D.L ℚ ∘ₗ Fintype.linearCombination ℚ s) fun c b
    (u : ad D.L ℚ (∑ i, c i • s i) *ᵥ ad D.L ℚ (∑ i, c i • s i) *ᵥ b = 0) => (aux_iff_lem_1632 (W := ⊥)).1 (Set.mem_of_eq_of_mem
      ((complex_eq_lem_688 _ b).trans (aux_sym_3228 h (k _ ((m _).2 ⟨c, rfl⟩)) (by rw [aux_sym_1028, aux_sym_1028, ← complex_eq_lem_688, ← complex_eq_lem_688, u, map_zero]))) (zero_mem (aux_sym_13 ⊥)))
  refine ⟨c, by simpa using c1, fun t e => ⟨(m t).2 ⟨_, e.symm⟩, fun a u v => ?_⟩⟩
  obtain ⟨a, rfl⟩ := (m a).1 u
  subst e
  exact c2 a fun b => (aux_sym_211 (∑ i, a i • s i) (∑ i, (c i : ℚ) • s i) b).trans (by rw [v, aux_eq_zero_lem_1359, zero_mulVec, zero_add]; rfl)
theorem aux_le_lem_1761 (h : U ≤ D.aux_sym_5619 V) : V ≤ D.aux_sym_5619 U := fun a u => aux_iff_lem_1823.2 fun b v => by rw [aux_eq_lem_10312, aux_iff_lem_1823.1 (h v) a u, neg_zero]
theorem aux_sym_920 (l : W ≤ V) (c : W ≤ D.aux_sym_5619 W) : ∃ 𝔱, W ≤ 𝔱 ∧ 𝔱 ≤ V ∧ 𝔱 ≤ D.aux_sym_5619 𝔱 ∧ V ⊓ D.aux_sym_5619 𝔱 ≤ 𝔱 := by
  obtain ⟨𝔱, a, m⟩ := exists_maximal_ge_of_wellFoundedGT (fun A => A ≤ V ∧ A ≤ D.aux_sym_5619 A) W ⟨l, c⟩
  refine ⟨𝔱, a, m.1.1, m.1.2, fun z u => ?_⟩
  have k := (Submodule.span_singleton_le_iff_mem z _).2 u.2
  exact m.2 (y := 𝔱 ⊔ .span ℚ {z}) ⟨sup_le m.1.1 ((Submodule.span_singleton_le_iff_mem z _).2 u.1), sup_le (aux_le_lem_1761 (sup_le m.1.2 k))
    (aux_le_lem_1761 (sup_le (aux_le_lem_1761 k) ((Submodule.span_singleton_le_iff_mem z _).2 (aux_sym_6501.submodule_iff_lem_14.2 (aux_sym_6513 z)))))⟩ le_sup_left
      (Submodule.mem_sup_right (Submodule.mem_span_singleton_self z))
theorem aux_lem_27600 (l : U ≤ V) : aux_sym_13 U ≤ aux_sym_13 V := aux_lem_4604.2 fun _ u => aux_lem_15541 (l u)
theorem aux_lem_12789 {z} : z ∈ aux_sym_13 (D.aux_sym_5619 W) ↔ ∀ t ∈ W, aux_sym_1028 D.L (aux_sym_5937 D.n t) z = 0 := aux_lem_3956.trans ⟨fun k t u => funext fun i =>
  (forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => congrFun ((aux_sym_10566 t ▸ alg_hom_eq_of_linear_map_lem_4 φ _ z :).trans (aux_iff_lem_1823.1 (k φ) t u)) i,
  fun k φ => aux_iff_lem_1823.2 fun t u => by rw [← alg_hom_eq_of_linear_map_lem_4, ← aux_sym_10566, show _ *ᵥ z = 0 from k t u]; exact funext fun _ => φ.map_zero⟩
theorem aux_sym_1771 (h : x ∈ D.X) (m : x ∈ aux_sym_4713 𝔱) (h1 : ∀ t ∈ 𝔱, ∀ b ∈ W, ad D.L ℚ t *ᵥ b ∈ W) (h2 : 𝔱 ≤ D.aux_sym_5619 𝔱) (h3 : W ⊓ D.aux_sym_5619 𝔱 ≤ 𝔱) :
    aux_sym_9729 D.L (aux_sym_13 W) (aux_sym_13 𝔱) :=
  ⟨fun t u => ⟨aux_mem_lem_556 h1 t u, fun _ v => aux_lem_9387 (S := ⊥) (aux_lem_12789.1 (aux_lem_27600 h2 v)) t u⟩, fun _ u k => aux_lem_27600 h3 (aux_eq_lem_4102.ge
    ⟨u, aux_lem_12789.2 fun t v => aux_sym_3228 h (aux_iff_lem_1689.1 (aux_sym_7515 (h2 v)) x m) (k _ (aux_lem_15541 v))⟩)⟩
theorem aux_lem_15045 (h : x ∈ D.X) (m : x ∈ aux_sym_4713 𝔱) (h2 : 𝔱 ≤ D.aux_sym_5619 𝔱) (h3 : ⊤ ⊓ D.aux_sym_5619 𝔱 ≤ 𝔱) : aux_sym_9729 D.L ⊤ (aux_sym_13 𝔱) :=
  (eq_top_iff.2 fun x _ => Top.U.aux_lem_7321 x : aux_sym_13 (⊤ : aux_sym_5898 D.n) = ⊤) ▸ aux_sym_1771 h m (fun _ _ _ _ => trivial) h2 h3
theorem submodule_mem_lem_43 {X : aux_sym_5046 D.n ℂ} (h : X ∈ aux_decl_138 D.L ℂ) : X ∈ Submodule.span ℂ (aux_sym_9701 '' aux_sym_6671.W.auxDef_2239 D) := by
  let r := fun (K : Type) [Field K] => (⟨⟨fun v => of fun i j => v (finProdFinEquiv (i, j)), fun _ _ => rfl⟩, fun _ _ => rfl⟩ :
    aux_sym_3583 (D.n * D.n) K →ₗ[K] aux_sym_5046 D.n K)
  obtain ⟨v, rfl⟩ : ∃ v, r ℂ v = X := ⟨fun k => X (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2, Matrix.ext fun i j =>
    congrArg (fun p : _ × _ => X p.1 p.2) (finProdFinEquiv.symm_apply_apply (i, j))⟩
  refine (aux_lem_4604 (W := (aux_decl_138 D.L ℚ).toSubmodule.comap (r ℚ)) (S := (Submodule.span ℂ (aux_sym_9701 '' aux_sym_6671.W.auxDef_2239 D)).comap (r ℂ))).2
    (fun a u => Submodule.subset_span ⟨r ℚ a, aux_sym_3892.1 u, rfl⟩) (aux_lem_3956.2 fun φ => show (r ℂ v).map φ ∈ aux_decl_138 D.L ℚ from ?_)
  generalize r ℂ v = X at h
  exact aux_sym_3892.2 fun a => Matrix.ext fun i j => by
    simpa only [aux_sym_10566, mul_apply, map_apply, map_sum, mul_comm (X _ _), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm (φ _)]
      using congrArg φ (congrFun₂ (aux_sym_3892.1 h (aux_sym_5937 D.n a)) i j)
theorem aux_decl_401 (s : aux_sym_5784 D.L (aux_sym_13 (aux_sym_251 D U))) (h : aux_sym_6941 D.L (aux_sym_13 (aux_sym_251 D U)) e) : ∃ ε, aux_sym_6941 D.L ⊤ ε ∧ ε * e = e ∧
    ε ∈ Submodule.span ℂ (aux_sym_9701 '' aux_sym_6671.W.auxDef_2239 D) ∧ ∀ ω ∈ aux_sym_6671.W.auxDef_2239 D, ∃ z : ℂ, ε * aux_sym_9701 ω = z • ε := by
  obtain ⟨T, -, t1, t2⟩ := s.top.aux_decl_456
  obtain ⟨x, x1, aux_sym_9368⟩ := h.ex
  obtain ⟨ε, u, d⟩ := Finset.exists_ne_zero_of_sum_ne_zero ((t2 x trivial).trans_ne aux_sym_9368)
  have f := (t1 ε).1 u
  have c : ε ∈ aux_decl_138 D.L ℂ := aux_sym_3892.2 fun a => ext_iff_mulVec.2 fun b => by
    rw [← mulVec_mulVec, ← mulVec_mulVec]; exact f.aux_lem_290 s.top (fun _ _ => trivial) b
  obtain ⟨z, k, -⟩ := h.aux_sym_5619 s c fun a v => (Submodule.span_le (p := (aux_sym_13 (aux_sym_251 D U)).comap ((mulVecBilin ℂ ℂ).flip a))).2
    (Set.image_subset_iff.2 fun _ w => aux_mem_lem_880 (aux_sym_3892.2 w) a v) (submodule_mem_lem_43 c)
  have z0 : z ≠ 0 := fun q => d (by rw [← x1, mulVec_mulVec, k, q, zero_smul, zero_mulVec])
  refine ⟨ε, f, smul_right_injective _ z0 (show z • _ = z • e by rw [← mul_smul_comm, ← k, ← mul_assoc, f.id]), submodule_mem_lem_43 c,
    fun ω w => (f.aux_sym_5619 s.top (ω := aux_sym_9701 ω) (aux_mem_lem_1184 (aux_sym_3892.2 w)) fun _ _ => trivial).imp fun _ => And.right⟩
theorem aux_sym_4448 (h : x ∈ D.X) (m : x ∈ aux_sym_4713 𝔱) (σ : ℂ ≃+* ℂ) : σ ∘ (-I • aux_sym_135 x) ∈ aux_sym_13 𝔱 ∧ ∀ y, aux_sym_1028 D.L (σ ∘ (-I • aux_sym_135 x))
    (aux_sym_1028 D.L (σ ∘ (-I • aux_sym_135 x)) (aux_sym_1028 D.L (σ ∘ (-I • aux_sym_135 x)) y)) = aux_sym_1028 D.L (σ ∘ (-I • aux_sym_135 x)) y :=
  ⟨aux_mem_lem_1145 σ (Submodule.smul_mem _ _ (aux_sym_3800 m)), of_complex_lem_519 σ fun y => by
    simp only [aux_sym_1028, ← complex_eq_lem_235]
    rw [mulVec_mulVec, mulVec_mulVec, ← pow_three', aux_sym_8511, smul_pow, complex_eq_lem_155 (aux_sym_122.aux_sym_4841 h), smul_neg, ← neg_smul,
      show -(-I) ^ 3 = -I by rw [neg_pow, I_pow_three]; ring]⟩

theorem aux_lem_19991 (aux_sym_10256 : F.aux_sym_3740) (aux_sym_5791 : F.aux_sym_10759) (aux_sym_5655 : F.AuxNs5713) (aux_sym_1033 : F.auxDef_6035) (on : aux_sym_2281.auxDef_3747) (S : aux_sym_10109) : auxDef_11511 S := fun X D U y ex => by
  have s := aux_lem_19479 aux_sym_5655 ex.1
  have key := fun e ε V x 𝔱 h_step_8289 (h : aux_sym_6941 D.L (aux_sym_13 (aux_sym_251 D U)) e) (h₀ : aux_sym_6941 D.L ⊤ ε) (aux_sym_2758 : ε * e = e) (a : D.aux_sym_7570 V y)
    (o : ∀ a ∈ V, ∀ b ∈ aux_sym_251 D U, ad D.L ℚ a *ᵥ b ∈ aux_sym_251 D U) (w : x ∈ D.aux_sym_179 V y) (m : x ∈ aux_sym_4713 h_step_8289) (l : h_step_8289 ≤ 𝔱) (l' : h_step_8289 ≤ V)
    (c1 : 𝔱 ≤ D.aux_sym_5619 𝔱) (c2 : ⊤ ⊓ D.aux_sym_5619 𝔱 ≤ 𝔱) (aux_sym_10146 : aux_sym_251 D U ⊓ D.aux_sym_5619 h_step_8289 ≤ h_step_8289) =>
    finrank_linear_map_eq_zero_of_matrix_lem X.lie.2.2.2.2.2.1 X.lie.2.2.1 s h h₀ aux_sym_2758 (aux_lem_15045 w.1 (aux_sym_2070.2 l m) c1 c2) (aux_sym_1771 w.1 m (fun t u => o t (l' u))
      (l.trans (aux_le_lem_1761 (l.trans c1))) aux_sym_10146) (aux_lem_27600 l) (aux_sym_4448 w.1 m) fun ι _ _ R r1 r2 aux_sym_1252 => LinearMap.ext fun b =>
        have ho : AuxNs677 D.L R (aux_sym_13 V) := fun a u b _ => r2 a (aux_mem_lem_556 o a u) b
        (h.aux_sym_1139 s b).elim fun c k => by
          rw [← r1, ← k.2, r1]
          exact aux_lem_9788 X aux_sym_10256 aux_sym_5791 aux_sym_5655 on ex (ex.2.1.trans (aux_le_lem_7911 a)) ho
            (aux_sym_6157.move a w ho fun σ => (aux_sym_1252 σ).imp fun _ u => ⟨u.1, fun b _ => u.2 b⟩) c k.1
  refine ⟨?_, fun e V x 𝔱 f a o w t c l => ?_⟩
  · have n := aux_lem_12019 ex.1.1
    have a := aux_lem_2987 n
    obtain ⟨x, w, cm⟩ := closure_nonempty_iff.1 ⟨y, (aux_sym_1033 D).2.2 _ y a⟩
    obtain ⟨h_step_8289, a1, a2, a3, aux_sym_6438⟩ := aux_sym_920 (aux_le_lem_7911 ⟨w.1, a.2.1, sub_add_cancel x y ▸ add_mem w.2 a.2.2⟩) fun z v =>
      aux_iff_lem_1823.2 fun b u => cm.2.le (Submodule.subset_span ⟨b, u, z, v, rfl⟩)
    obtain ⟨𝔱, aux_sym_8407, -, aux_sym_5404, aux_sym_9087⟩ := aux_sym_920 le_top a3
    have m := aux_sym_2070.2 a1 (aux_lem_32166 w.1).2.2
    obtain ⟨k, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian (aux_sym_251 D U ⊓ h_step_8289))
    obtain ⟨c, -, hc⟩ := gen w.1 hg fun b u => aux_iff_lem_1689.1 (aux_sym_7515 (a3 u.2)) x m
    obtain ⟨c1, c2⟩ := hc _ rfl
    obtain ⟨T, -, t1, t2⟩ := s.aux_decl_456
    refine ⟨_, c1.1, fun b u => aux_le_lem_9195 n (aux_iff_lem_523.2 fun d v => aux_iff_lem_1632.1 ?_)⟩
    rw [complex_eq_lem_688, ← t2 _ (aux_lem_15541 v), mulVec_sum]
    refine sum_mem fun e f => ?_
    replace f := (t1 e).1 f
    obtain ⟨ε, e1, e2, -⟩ := aux_decl_401 s f
    obtain ⟨_, ⟨p, rfl⟩, q, aux_sym_1323, aux_sym_1492⟩ := Submodule.mem_sup.1 ((key e ε _ x 𝔱 h_step_8289 f e1 e2 a (fun _ => aux_iff_lem_523.1) w m aux_sym_8407 a2 aux_sym_5404 aux_sym_9087
      fun z v => aux_sym_6438 ⟨aux_iff_lem_523.2 (n.2.1 z v.1), v.2⟩).1 (aux_sym_5937 D.n b) fun t v v' => aux_lem_9387 (S := ⊥) (fun z k => (complex_eq_lem_688 z b).symm.trans (by
        rw [c2 z k (aux_iff_lem_1823.1 (a3 c1.2) z k.2) b u, map_zero])) t (aux_eq_lem_4102.ge ⟨v' ▸ f.le t, v⟩))
    rw [← aux_sym_1492, aux_sym_5935, add_mulVec, aux_eq_lem_10312 q, show ad D.L ℂ (e *ᵥ aux_sym_5937 D.n d) *ᵥ q = 0 from (Submodule.mem_iInf _).1
      ((Submodule.mem_iInf _).1 aux_sym_1323 _) ⟨_, rfl⟩, neg_zero, add_zero]
    exact s.sub _ (f.le _) _ (f.le _)
  · obtain ⟨ε, e1, e2, aux_sym_7858, aux_sym_755⟩ := aux_decl_401 s (iff_of_complex_lem_116.1 f)
    obtain ⟨-, aux_sym_5336, σ, ν, aux_sym_5555⟩ := key e ε V x 𝔱 𝔱 (iff_of_complex_lem_116.1 f) e1 e2 a o w t.2.2 le_rfl l c.ge (inf_le_right.trans c.le)
      (inf_le_right.trans c.le)
    exact ⟨aux_sym_5336, ε, σ, _, ν, e1.id, e2, aux_sym_7858, aux_sym_755, rfl, aux_sym_5555⟩

end aux_sym_6671.aux_sym_2639.R
