import Proofs.MvPolynomial.MvpolyMatrixLinearMapNeZero7

open aux_sym_4781.AuxNs3047 aux_sym_4781.AuxNs92
namespace aux_sym_4781.AuxNs5210.AuxNs446

open Matrix Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {Ω H : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ}
    {M : intermediateFieldDef_80}
  {e : auxDef_6726 →+* ℂ} {A : Type} [AddCommGroup A] {K : AddSubgroup (auxDef_5114 (Fin g))}
  {G : AddSubgroup ((Fin g → ℂ) × auxDef_5114 (Fin g))}
section
variable {j : auxDef_5114 (Fin g) →+ A} {φ : ringHomSubgroupDef_2 (e '' M) →* Module.End ℤ A}
    {τ : RingAut ℂ}
  {a a' a'' b b' : auxDef_5114 (Fin g)} {n : ℕ}

variable (j φ) in
def complexDef_486 (σ : RingAut ℂ) (a a' : auxDef_5114 (Fin g)) : Prop :=
  ∃ h : σ ∈ ringHomSubgroupDef_2 (e '' M), φ ⟨σ, h⟩ (j a) = j a'

theorem aux_mem_lem_1513 (hσ : ∀ z ∈ M, σ (e z) = e z) :
    σ ∈ ringHomSubgroupDef_2 (e '' M) := by
  rintro _ ⟨z, hz, rfl⟩
  exact hσ z hz

theorem aux_eq_lem_6908 (s : ringHomSubgroupDef_2 (e '' M)) (y : A) :
    φ s (φ s⁻¹ y) = y := by
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]

theorem aux_injective_lem_114 (s : ringHomSubgroupDef_2 (e '' M)) : Function.Injective (φ s) :=
  Function.LeftInverse.injective (g := φ s⁻¹) fun y => by
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

theorem aux_exists_lem_344 (h : AuxNs3308 Ω j φ) (hσ : ∀ z ∈ M,
    σ (e z) = e z) (a : auxDef_5114 (Fin g)) :
    (∃ a', complexDef_486 j φ σ a a') ∧ ∃ a', complexDef_486 j φ σ a' a :=
  ⟨(h.mem ⟨σ, aux_mem_lem_1513 hσ⟩ a).imp fun _ k => ⟨_, k.symm⟩,
    (h.mem (⟨σ, aux_mem_lem_1513 hσ⟩ : ringHomSubgroupDef_2 _)⁻¹ a).imp fun _ k =>
      ⟨aux_mem_lem_1513 hσ, (congrArg _ k).trans (aux_eq_lem_6908 _ _)⟩⟩

theorem aux_iff_lem_408 (_ : ∀ z ∈ M, σ (e z) = e z) (k : complexDef_486 j φ σ a a')
    (n : ℕ) :
    j (n • a) = 0 ↔ j (n • a') = 0 := by
  rw [map_nsmul, map_nsmul, ← k.2, ← map_nsmul (φ _), map_eq_zero_iff _ (aux_injective_lem_114 _)]

theorem aux_lem_7187 (h : complexDef_486 j φ σ a a') (k : complexDef_486 j φ τ a' a'') :
    complexDef_486 j φ (τ * σ) a a'' :=
  ⟨mul_mem k.1 h.1, by
    rw [← k.2, ← h.2, ← Module.End.mul_apply, ← map_mul]
    rfl⟩

theorem aux_lem_29375 (a : auxDef_5114 (Fin g)) : complexDef_486 j φ 1 a a :=
  ⟨one_mem _, LinearMap.congr_fun φ.map_one _⟩

theorem aux_mem_lem_2147 (h : complexDef_486 j φ σ a a') (k : complexDef_486 j φ σ a a'') :
    a' - a'' ∈ j.ker := by
  rw [AddMonoidHom.mem_ker, map_sub, sub_eq_zero]
  exact h.2.symm.trans k.2

theorem complex_finset_eq_lem_10 (h : AuxNs3308 Ω j φ) (hn : n ≠ 0) (ha : j (n • a) = 0) :
    ∃ S : Finset auxDef_6726,
    ∀ σ τ : RingAut ℂ, (∀ z ∈ M, σ (e z) = e z) → (∀ z ∈ M, τ (e z) = e z) →
      (∀ z ∈ S, σ (e z) = τ (e z)) → ∀ a', complexDef_486 j φ σ a a' → complexDef_486 j φ τ a a' := by
  obtain ⟨S, hS⟩ := h.tor n (j a) hn (map_nsmul j n a ▸ ha)
  refine ⟨S, fun σ τ hσ hτ q a' m => ⟨aux_mem_lem_1513 hτ, ?_⟩⟩
  have := hS ((⟨σ, aux_mem_lem_1513 hσ⟩ : ringHomSubgroupDef_2 _)⁻¹ * ⟨τ,
    aux_mem_lem_1513 hτ⟩) fun z hz => σ.symm_apply_eq.2 (q z hz).symm
  rw [← m.2, ← aux_eq_lem_6908 ⟨σ, aux_mem_lem_1513 hσ⟩ (φ _ (j a)),
    ← Module.End.mul_apply (φ _⁻¹), ← map_mul, this]

theorem linear_map_complex_ne_zero_lem (h : AuxNs3308 Ω j φ) (hσ : ∀ z ∈ M, σ (e z) = e z) :
    ∃ (A : LinearMap.BilinForm ℝ (auxDef_5114 (Fin g))) (F : auxDef_5114 (Fin g) → ℂ),
      (∀ a ∈ j.ker, ∀ b ∈ j.ker, ∃ n : ℤ, A a b = n) ∧
      ((∀ a b, A a b = 16 * auxDef_850 a b) → AuxNs4011 Ω 1 F ∧ ∀ l ∈ j.ker,
        aux_decl_655 1 (16 • l) F = F) ∧
      ∀ n : ℕ, n ≠ 0 → ∃ (U : auxDef_5114 (Fin g) →ₗ[ℝ] auxDef_5114 (Fin g)) (d : ℂ), ∀ a,
        j (n • a) = 0 →
        complexDef_486 j φ σ a (U a) ∧ σ (matrixComplexDef_110 Ω (4 • a)) = d * F (4 • U a) ∧
          ∀ b, j (n • b) = 0 → σ (complexExpDef_7 (16 * auxDef_850 a b)) = complexExpDef_7 (A (U a) (U b)) := by
  classical
  obtain ⟨P, hP⟩ := h.sg.complex_eq_lem_496
  obtain ⟨m, m0, hm⟩ := h.ker.2
  let Λ : AddSubgroup (Fin g → ℂ) := j.ker.map P.toLinearEquiv.toLinearMap.toAddMonoidHom
  have lt : submoduleComplexDef_20 Λ := by
    refine ⟨discreteTopology_iff_isOpen_singleton_zero.2 ?_, eq_top_iff.2 fun z _ => ?_⟩
    · convert (Metric.isOpen_ball (x := 0) (ε := 1)).preimage
        (P.symm.continuous.comp (continuous_subtype_val (p := (· ∈ Λ)))) using 1
      ext ⟨_, a, ha, rfl⟩
      obtain ⟨l, rfl⟩ := aux_eq_lem_12601 (h.ker.1 ha)
      simp only [Set.mem_singleton_iff, Set.mem_preimage, Function.comp_apply, mem_ball_zero_iff,
        Subtype.ext_iff]
      change P (aux_sym_1429 l) = 0 ↔ ‖P.symm (P (aux_sym_1429 l))‖ < 1
      rw [P.symm_apply_apply, map_eq_zero_iff P P.injective]
      refine ⟨fun e => by simp [e], fun e => ?_⟩
      have k : ∀ x : ℤ, ‖(x : ℝ)‖ < 1 → (x : ℝ) = 0 := fun x hx => by
        rw [Real.norm_eq_abs] at hx
        exact_mod_cast Int.abs_lt_one_iff.1 (by exact_mod_cast hx)
      exact Prod.ext (funext fun i =>
        k _ (((norm_le_pi_norm _ i).trans (norm_fst_le _)).trans_lt e))
        (funext fun i => k _ (((norm_le_pi_norm _ i).trans (norm_snd_le _)).trans_lt e))
    · obtain ⟨a, rfl⟩ := P.surjective z
      rw [← (prodDef_8 g).sum_repr a, map_sum]
      refine sum_mem fun i _ => ?_
      rw [← inv_smul_smul₀ (Nat.cast_ne_zero.2 m0 : (m : ℝ) ≠ 0) (prodDef_8 g i), map_smul,
        map_smul,
        Nat.cast_smul_eq_nsmul]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
        (Submodule.subset_span ⟨_, hm _ (aux_mem_lem_921 i), rfl⟩))
  let G : AddSubgroup ((Fin g → ℂ) × auxDef_5114 (Fin g)) :=
    ((φ ⟨σ, aux_mem_lem_1513 hσ⟩).toAddMonoidHom.comp
      (j.comp (AddMonoidHom.snd _ _))).eqLocus
      (j.comp (P.symm.toLinearEquiv.toLinearMap.toAddMonoidHom.comp (AddMonoidHom.fst _ _)))
  have aux_sym_6281 {z a} : (z, a) ∈ G ↔ φ ⟨σ, aux_mem_lem_1513 hσ⟩ (j a) = j (P.symm z) :=
    Iff.rfl
  have cg : AuxNs1818 Ω σ Λ j.ker G := ⟨h.sg, lt, h.ker,
    fun z => (aux_exists_lem_344 h hσ (P.symm z)).2.imp fun _ k => k.2,
    fun a => (aux_exists_lem_344 h hσ a).1.elim fun a' k => ⟨P a', aux_sym_6281.2 (by
      rw [P.symm_apply_apply, k.2])⟩,
    fun z => by
      rw [aux_sym_6281, map_zero, map_zero]
      exact ⟨fun k => ⟨_, k.symm, P.apply_symm_apply z⟩, by
        rintro ⟨l, hl, rfl⟩
        exact (hl.symm.trans (congrArg j (P.symm_apply_apply l).symm))⟩,
    fun a => by rw [aux_sym_6281, map_zero, map_zero, map_eq_zero_iff _ (aux_injective_lem_114 _)]; rfl,
    fun x => (h.aux_sym_5811 ⟨σ, aux_mem_lem_1513 hσ⟩ x).imp fun q k => k.mono fun z k =>
      ⟨k.1, fun a c =>
      k.2 a _ c (hP ▸ P.apply_symm_apply z)⟩⟩
  obtain ⟨H, ϑ, aux_sym_6746, aux_sym_1323, aux_sym_1492, aux_sym_4257⟩ := cg.matrix_linear_map_ne_zero_lem_3
  let η : auxDef_5114 (Fin g) → ℂ :=
    fun a => Complex.exp (-(Real.pi / 2) * matrixComplexDef_46 H (P a) (P a))
  have aux_sym_7125 := differentiable_pi.1 aux_sym_6746.diff
  let A : LinearMap.BilinForm ℝ (auxDef_5114 (Fin g)) :=
    LinearMap.mk₂ ℝ (fun a b => (matrixComplexDef_46 H (P a) (P b)).im)
    (fun _ _ _ => by simp [matrixComplexDef_46, mulVec_add]) (fun _ _ _ => by
      simp [matrixComplexDef_46, mulVec_smul])
    (fun _ _ _ => by simp [matrixComplexDef_46]) fun _ _ _ => by simp [matrixComplexDef_46]
  have pe' : ∀ l, j l = 0 → ∀ a, η (a + l) • ϑ (P (a + l)) = complexExpDef_7 (A a l) • η a • ϑ (P a) :=
    fun l hl a => by
      simp only [η, map_add, aux_sym_1323 (P l) ⟨l, hl, rfl⟩, smul_smul, complexExpDef_7]
      congr 1
      rw [← Complex.exp_add, ← Complex.exp_add, eq_of_complex_lem_606,
        complex_eq_lem_406 aux_sym_6746.aux_sym_8293 (P a) (P l)]
      congr 1
      have := Complex.sub_conj (matrixComplexDef_46 H (P a) (P l))
      push_cast at this
      change _ = _ * ((matrixComplexDef_46 H (P a) (P l)).im : ℂ) + _
      linear_combination (Real.pi / 2 : ℂ) * this
  have t0 : ϑ ≠ 0 := fun z => by
    obtain ⟨c, hc⟩ := aux_sym_1492 0 0 G.zero_mem
    exact (aux_lem_5580 h.sg).ne 0 (funext fun b => by
      simpa [z] using congrFun hc b)
  refine ⟨A, fun a => η ((4⁻¹ : ℝ) • a) * ϑ (P ((4⁻¹ : ℝ) • a)) 0, fun a ha b hb =>
    (AuxNs904.eq_zero_of_complex_lem aux_sym_6746 lt t0).2.1 _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩,
    fun k => ⟨?_, fun l hl => funext fun a => ?_⟩, fun n n0 => ?_⟩
  · obtain ⟨f, f1, f2⟩ :=
      complex_deriv_eq_lem_62 h.sg aux_sym_6746.aux_sym_8293 fun a b => hP ▸ k a b
    refine ⟨fun z => Complex.exp (-(Real.pi / 32) * f z) * ϑ ((4⁻¹ : ℂ) • z) 0,
      ((f1.const_mul _).cexp).mul ((aux_sym_7125 0).comp (by fun_prop)), fun a => ?_⟩
    have e : P ((4⁻¹ : ℝ) • a) = (4⁻¹ : ℂ) • matrixComplexDef_131 Ω a := by
      rw [map_smul, hP, ← Complex.coe_smul]
      norm_num
    simp only [η, e, f2, complexExpDef_7, ← mul_assoc, ← Complex.exp_add]
    congr 2
    simp only [matrixComplexDef_46, star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    simp
    ring
  · have e := congrFun (pe' (4 • l) (by rw [map_nsmul, show j l = 0 from hl, smul_zero])
      ((4⁻¹ : ℝ) • a)) 0
    rw [aux_decl_655, show (4⁻¹ : ℝ) • (a + 16 • l) = (4⁻¹ : ℝ) • a + 4 • l by module]
    simp only [Pi.smul_apply, smul_eq_mul] at e
    rw [e, ← mul_assoc, ← eq_of_complex_lem_1045, k, ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ,
      aux_eq_lem_8181, aux_eq_lem_8181, aux_eq_lem_14144,
        aux_eq_lem_15463 l]
    push_cast
    rw [show _ + _ = (0 : ℂ) by ring, aux_eq_lem_15405, one_mul]
  · obtain ⟨U, d, hU⟩ := aux_sym_4257 n n0
    refine ⟨P.symm.toLinearEquiv.toLinearMap ∘ₗ U, d, fun a ha => ?_⟩
    obtain ⟨u1, aux_sym_8753, aux_sym_10939⟩ := hU a ha
    have p (x) : P ((P.symm.toLinearEquiv.toLinearMap ∘ₗ U) x) = U x := P.apply_symm_apply _
    refine ⟨⟨aux_mem_lem_1513 hσ, u1⟩, ?_, fun b hb => (aux_sym_10939 b hb).trans (by
      rw [← p a, ← p b]; rfl)⟩
    beta_reduce
    rw [show ∀ x : auxDef_5114 (Fin g), (4⁻¹ : ℝ) • 4 • x = x from fun x => by module]
    simp only [η, p]
    refine Eq.trans (congrArg σ ?_) ((congrFun aux_sym_8753 0).trans (mul_assoc _ _ _))
    have : auxDef_9866 (0 : auxDef_246 (Fin g) 4) = 0 := by ext <;> simp [auxDef_9866]
    rw [auxDef_6720, this, eq_of_complex_lem_1005, Nat.cast_smul_eq_nsmul]

variable (j) in
def auxDef_13581 (B : LinearMap.BilinForm ℝ (auxDef_5114 (Fin g))) : Prop :=
  ∀ a ∈ j.ker, ∀ b ∈ j.ker, ∃ n : ℤ, B a b = n

variable (j φ) in
def linearMapComplexDef_48 (B : LinearMap.BilinForm ℝ (auxDef_5114 (Fin g))) (σ : RingAut ℂ) : Prop :=
  ∀ (n : ℕ) a b a' b', n ≠ 0 → j (n • a) = 0 → j (n • b) = 0 → complexDef_486 j φ σ a a' →
    complexDef_486 j φ σ b b' →
    σ (complexExpDef_7 (16 * auxDef_850 a b) ^ (2 * n)) = complexExpDef_7 (B a' b') ^ (2 * n)

variable {B B' : LinearMap.BilinForm ℝ (auxDef_5114 (Fin g))}

theorem of_linear_map_lem_9 (hσ : ∀ z ∈ M, σ (e z) = e z) (hB : auxDef_13581 j B)
    (h : ∀ n : ℕ, n ≠ 0 →
    ∃ U : auxDef_5114 (Fin g) →ₗ[ℝ] auxDef_5114 (Fin g), ∀ a, j (n • a) = 0 →
      complexDef_486 j φ σ a (U a) ∧
      ∀ b, j (n • b) = 0 → σ (complexExpDef_7 (16 * auxDef_850 a b)) = complexExpDef_7 (B (U a) (U b))) :
        linearMapComplexDef_48 j φ B σ := by
  intro n a b a' b' n0 ha hb m m'
  obtain ⟨U, hU⟩ := h n n0
  obtain ⟨x, hx⟩ :=
    hB _ (aux_mem_lem_2147 m (hU a ha).1) _
    ((aux_iff_lem_408 hσ m' n).1 hb)
  obtain ⟨y, hy⟩ :=
    hB _ ((aux_iff_lem_408 hσ (hU a ha).1 n).1 ha) _ (aux_mem_lem_2147 m'
    (hU b hb).1)
  rw [map_pow, (hU a ha).2 b hb, ← eq_of_complex_lem_453, ← eq_of_complex_lem_453]
  simp only [map_nsmul, map_sub, LinearMap.sub_apply, LinearMap.smul_apply, smul_sub] at hx hy
  simp only [nsmul_eq_mul] at hx hy
  refine (eq_of_complex_lem_233 (x + y) ?_).symm
  have : ((n * (B a' b' - B (U a) (U b)) : ℝ) : ℂ) = (x + y : ℝ) := by
    rw [← hx, ← hy]
    congr 1
    ring
  push_cast at this ⊢
  linear_combination 2 * this

theorem aux_eq_lem_12992 (h : AuxNs3308 Ω j φ) (hσ : ∀ z ∈ M,
    σ (e z) = e z) (k : linearMapComplexDef_48 j φ B σ)
    (k' : linearMapComplexDef_48 j φ B' σ) : B = B' := by
  obtain ⟨m, m0, hm⟩ := h.ker.2
  refine aux_eq_lem_6334 m0 fun i i' => ?_
  have h1 := hm _ (aux_mem_lem_921 i)
  have h2 := hm _ (aux_mem_lem_921 i')
  generalize m • prodDef_8 g i = x at h1
  generalize m • prodDef_8 g i' = y at h2
  obtain ⟨n, hn⟩ := exists_nat_gt |B x y - B' x y|
  have n1 : (0 : ℝ) < n := (abs_nonneg _).trans_lt hn
  have n0 : n ≠ 0 := by exact_mod_cast n1.ne'
  have c : ∀ x : auxDef_5114 (Fin g), n • (n : ℝ)⁻¹ • x = x := fun x => by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ n1.ne']
  obtain ⟨a, ha⟩ := (aux_exists_lem_344 h hσ ((n : ℝ)⁻¹ • x)).2
  obtain ⟨b, hb⟩ := (aux_exists_lem_344 h hσ ((n : ℝ)⁻¹ • y)).2
  have a1 := (aux_iff_lem_408 hσ ha n).2 (by rwa [c])
  have aux_sym_8407 := (aux_iff_lem_408 hσ hb n).2 (by rwa [c])
  have q := (k n a b _ _ n0 a1 aux_sym_8407 ha hb).symm.trans (k' n a b _ _ n0 a1 aux_sym_8407 ha hb)
  rw [← eq_of_complex_lem_453, ← eq_of_complex_lem_453] at q
  obtain ⟨z, hz⟩ :=
    eq_of_complex_lem_823 (r := (B x y - B' x y) / n) (mul_right_cancel₀
    (ne_zero_of_complex_lem_14 ((2 * n : ℕ) * (B' ((n : ℝ)⁻¹ • x) ((n : ℝ)⁻¹ • y) : ℝ))) (by
      have : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n0
      rw [← eq_of_complex_lem_1045, one_mul, ← q]
      congr 1
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      push_cast
      field_simp
      ring))
  have : |(z : ℝ)| < 1 := by rwa [← hz, abs_div, abs_of_pos n1, div_lt_one n1]
  rw [Int.abs_lt_one_iff.1 (show |z| < 1 by exact_mod_cast this), Int.cast_zero,
    div_eq_zero_iff] at hz
  exact sub_eq_zero.1 (hz.resolve_right n1.ne')

theorem aux_eq_lem_11388 (h : AuxNs3308 Ω j φ) (n0 : n ≠ 0) (ha : j (n • a) = 0)
    (hb : j (n • b) = 0) :
    ∃ z, e z = complexExpDef_7 (16 * auxDef_850 a b) ^ (2 * n) := by
  obtain ⟨l, hl⟩ := aux_iff_lem_1952.1 (h.ker.1 ha)
  obtain ⟨l', hl'⟩ := aux_iff_lem_1952.1 (h.ker.1 hb)
  have := aux_eq_lem_11825 l l'
  rw [hl, hl', ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, aux_eq_lem_8181,
    aux_eq_lem_14144] at this
  refine aux_lem_1235 e (@IsAlgebraic.of_pow _ _ _ _ e.toAlgebra _ n
    (Nat.pos_of_ne_zero n0) ?_)
  rw [← pow_mul, ← eq_of_complex_lem_453, eq_of_complex_lem_233 (t := 0) (16 * (l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1)) (by
    have := congrArg ((↑) : ℝ → ℂ) this
    push_cast at this ⊢
    linear_combination 32 * this), aux_eq_lem_15405]
  exact @isAlgebraic_one _ _ _ _ e.toAlgebra _

theorem aux_lem_18788 (h : AuxNs3308 Ω j φ) :
    {B | auxDef_13581 j B}.Countable := by
  obtain ⟨m, m0, hm⟩ := h.ker.2
  refine Set.Countable.mono (fun B k => ?_) (Set.Countable.preimage
    (f := fun (B : LinearMap.BilinForm ℝ (auxDef_5114 (Fin g))) (i : (Fin g ⊕ Fin g) ×
      (Fin g ⊕ Fin g)) =>
      B (m • prodDef_8 g i.1) (m • prodDef_8 g i.2)) (Set.countable_univ_pi fun _ =>
      Set.countable_range ((↑) : ℤ → ℝ)) fun B B' k => aux_eq_lem_6334 m0 fun i i' =>
        congrFun k (i, i'))
  intro i _
  obtain ⟨z, hz⟩ :=
    k _ (hm _ (aux_mem_lem_921 i.1)) _
    (hm _ (aux_mem_lem_921 i.2))
  exact ⟨z, hz.symm⟩

theorem complex_finset_eq_lem_14 (h : AuxNs3308 Ω j φ) :
    ∃ S : Finset auxDef_6726, ∀ γ : auxDef_8156 M, (∀ z ∈ S, γ.1 z = z) →
    ∀ σ : RingAut ℂ, (∀ z, σ (e z) = e (γ.1 z)) → linearMapComplexDef_48 j φ (linearMapDef_125 g) σ := by
  have aux_sym_4243 : ∀ {γ : auxDef_8156 M} {σ : RingAut ℂ}, (∀ z, σ (e z) = e (γ.1 z)) → ∀ z ∈ M,
    σ (e z) = e z :=
    fun {γ σ} h z hz => by rw [h, γ.2 z hz]
  have := (aux_lem_18788 h).to_subtype
  have fin : ∀ (n : ℕ) a b, n ≠ 0 → j (n • a) = 0 → j (n • b) = 0 → ∃ S : Finset auxDef_6726,
      ∀ (γ γ' : auxDef_8156 M) (σ σ' : RingAut ℂ), (∀ z, σ (e z) = e (γ.1 z)) →
      (∀ z, σ' (e z) = e (γ'.1 z)) → (∀ z ∈ S, γ'.1 z = γ.1 z) →
      (∀ a', complexDef_486 j φ σ a a' → complexDef_486 j φ σ' a a') ∧ (∀ b', complexDef_486 j φ σ b b' →
        complexDef_486 j φ σ' b b') ∧
        σ (complexExpDef_7 (16 * auxDef_850 a b) ^ (2 * n)) = σ'
          (complexExpDef_7 (16 * auxDef_850 a b) ^ (2 * n)) := fun n a b n0 ha hb => by
    classical
    obtain ⟨S, hS⟩ := complex_finset_eq_lem_10 h n0 ha
    obtain ⟨S', hS'⟩ := complex_finset_eq_lem_10 h n0 hb
    obtain ⟨z, hz⟩ := aux_eq_lem_11388 h n0 ha hb
    exact ⟨insert z (S ∪ S'), fun γ γ' σ σ' h₃ h₄ h₅ => ⟨hS σ σ' (aux_sym_4243 h₃) (aux_sym_4243 h₄) fun z hz => by
      rw [h₃, h₄, h₅ z (by simp [hz])], hS' σ σ' (aux_sym_4243 h₃) (aux_sym_4243 h₄) fun z hz => by
      rw [h₃, h₄, h₅ z (by simp [hz])], by rw [← hz, h₃, h₄, h₅ z (by simp)]⟩⟩
  obtain ⟨B, γ₀, S, -, k⟩ :=
    finset_eq_lem_111 (M := M) (ι := {B | auxDef_13581 j B}) ∅
    (fun B => {γ | ∀ σ : RingAut ℂ, (∀ z, σ (e z) = e (γ.1 z)) → linearMapComplexDef_48 j φ B.1 σ})
    (fun γ _ => by
      obtain ⟨σ₀, h₀⟩ := complex_eq_of_ring_hom_lem_17 e γ.1
      obtain ⟨B, F, a1, -, a2⟩ := linear_map_complex_ne_zero_lem h (aux_sym_4243 h₀)
      refine ⟨⟨B, a1⟩, fun σ hσ n a b a' b' n0 ha hb m m' => ?_⟩
      obtain ⟨S, hS⟩ := fin n a b n0 ha hb
      obtain ⟨u₁, aux_sym_2424, u₃⟩ := hS γ γ σ σ₀ hσ h₀ fun _ _ => rfl
      exact u₃.trans (of_linear_map_lem_9 (aux_sym_4243 h₀) a1 (fun n n0 => let ⟨U, _, k⟩ := a2 n n0
        ⟨U, fun a ha => ⟨(k a ha).1, (k a ha).2.2⟩⟩) n a b a' b' n0 ha hb (u₁ _ m) (aux_sym_2424 _ m')))
    fun B γ _ q => by
      simp only [Set.mem_ofPred_eq, linearMapComplexDef_48, not_forall] at q
      obtain ⟨σ, hσ, n, a, b, a', b', n0, ha, hb, m, m', q⟩ := q
      obtain ⟨S, hS⟩ := fin n a b n0 ha hb
      refine ⟨S, fun γ' _ h₂ h₃ => ?_⟩
      obtain ⟨σ', h'⟩ := complex_eq_of_ring_hom_lem_17 e γ'.1
      obtain ⟨u₁, aux_sym_2424, u₃⟩ := hS γ γ' σ σ' hσ h' h₂
      exact q (u₃.trans (h₃ σ' h' n a b a' b' n0 ha hb (u₁ _ m) (aux_sym_2424 _ m')))
  refine ⟨S, fun γ hγ σ hσ n a b a' b' n0 ha hb m m' => ?_⟩
  obtain ⟨σ₀, h₀⟩ := complex_eq_of_ring_hom_lem_17 e γ₀.1
  obtain ⟨a'', q⟩ := (aux_exists_lem_344 h (aux_sym_4243 h₀) a').1
  obtain ⟨b'', q'⟩ := (aux_exists_lem_344 h (aux_sym_4243 h₀) b').1
  have e1 := k γ₀ (by
    simp) (fun _ _ => rfl) σ₀ h₀ n a' b' a'' b'' n0
      ((aux_iff_lem_408 (aux_sym_4243 hσ) m n).1 ha)
    ((aux_iff_lem_408 (aux_sym_4243 hσ) m' n).1 hb) q q'
  have e2 := k (γ₀ * γ) (by simp) (fun z hz => congrArg γ₀.1 (hγ z hz)) (σ₀ * σ)
    (fun z => (congrArg σ₀ (hσ z)).trans (h₀ _)) n a b a'' b'' n0 ha hb
      (aux_lem_7187 m q) (aux_lem_7187 m' q')
  refine (σ₀.injective (e2.trans e1.symm)).trans ?_
  simp [linearMapDef_125]

end

theorem AuxNs3308.linear_map_complex_ne_zero_of_number_field_lem [NumberField M] {j : auxDef_5114 (Fin g) →+ A}
    {φ : ringHomSubgroupDef_2 (e '' M) →* Module.End ℤ A}
    (h : AuxNs3308 Ω j φ) :
    ∃ S : Finset auxDef_6726, ∀ σ : ringHomSubgroupDef_2 (e '' M), (∀ z ∈ S, σ.1 (e z) = e z) → ∀ n : ℕ,
      n ≠ 0 →
      ∃ (U : auxDef_5114 (Fin g) →ₗ[ℝ] auxDef_5114 (Fin g)) (d : ℂ), (∀ l ∈ auxDef_12532 g,
        U l ∈ auxDef_12532 g) ∧ ∀ a, n • a ∈ auxDef_12532 g →
        φ σ (j a) = j (U a) ∧ σ.1 (matrixComplexDef_110 Ω a) = d * matrixComplexDef_110 Ω (U a) ∧
          ∀ b, n • b ∈ auxDef_12532 g →
            σ.1 (complexExpDef_7 (auxDef_850 a b)) = complexExpDef_7 (auxDef_850 (U a) (U b)) := by
  classical
  obtain ⟨m, m0, hm⟩ := h.ker.2
  obtain ⟨S₀, h₀⟩ := complex_finset_eq_lem_14 h
  obtain ⟨c, hc⟩ : ∃ c, c = 16 * m := ⟨_, rfl⟩
  have c0 : c ≠ 0 := by omega
  have c1 : ((2 * c : ℕ) : ℝ) ≠ 0 := by positivity
  have inv : ∀ {k : ℕ} (x : auxDef_5114 (Fin g)), (k : ℝ) ≠ 0 → k • (k : ℝ)⁻¹ • x = x :=
    fun x hk => by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ hk]
  choose S hS using fun i => complex_finset_eq_lem_10 h (n := m * (2 * c))
    (a := ((2 * c : ℕ) : ℝ)⁻¹ • prodDef_8 g i) (by positivity) (by
      rw [mul_smul, inv _ c1]
      exact hm _ (aux_mem_lem_921 i))
  refine ⟨S₀ ∪ Finset.univ.biUnion S, fun ⟨σ, h₁⟩ h₂ n n0 => ?_⟩
  obtain ⟨γ, hσ⟩ := eq_of_ring_hom_complex_lem_22 e (K := M) fun z hz => h₁ _ ⟨z, hz, rfl⟩
  have hγ (z) (hz : z ∈ S₀ ∪ Finset.univ.biUnion S) : γ.1 z = z :=
    e.injective ((hσ z).symm.trans (h₂ z hz))
  have aux_sym_4243 : ∀ z ∈ M, σ (e z) = e z := fun z hz => by rw [hσ, γ.2 z hz]
  obtain ⟨B, F, a1, a2, a3⟩ := linear_map_complex_ne_zero_lem h aux_sym_4243
  obtain rfl :=
    aux_eq_lem_12992 h aux_sym_4243 (of_linear_map_lem_9 aux_sym_4243 a1 fun n n0 =>
    let ⟨U, _, k⟩ := a3 n n0
    ⟨U, fun a ha => ⟨(k a ha).1, (k a ha).2.2⟩⟩)
    (h₀ γ (fun z hz => hγ z (Finset.mem_union_left _ hz)) σ hσ)
  obtain ⟨f1, f2⟩ := a2 fun _ _ => rfl
  obtain ⟨U, d, hU⟩ := a3 (m * (n * (2 * c)) * 4) (by positivity)
  let Λ : AddSubgroup (auxDef_5114 (Fin g)) :=
    (auxDef_12532 g).comap (nsmulAddMonoidHom (n * (2 * c)))
  have four : ∀ x : auxDef_5114 (Fin g), 4 • (4 : ℝ)⁻¹ • x = x := fun x => by
    simpa only [Nat.cast_ofNat] using inv (k := 4) x (by norm_num)
  have l1 : ∀ a ∈ Λ, j ((m * (n * (2 * c)) * 4) • (4 : ℝ)⁻¹ • a) = 0 := fun a ha => by
    rw [mul_smul, four, mul_smul]
    exact hm _ ha
  have aux_sym_1247 : ∀ a ∈ Λ, complexDef_486 j φ σ a (U a) := fun a ha => (hU a (by
    rw [mul_smul, smul_comm, map_nsmul, mul_smul, hm ((n * (2 * c)) • a) ha, smul_zero])).1
  have aux_sym_2187 : ∀ {k : ℕ} a, k ∣ n * (2 * c) → k • a ∈ auxDef_12532 g → a ∈ Λ := fun a ⟨r, hr⟩ ha => by
    change (n * (2 * c)) • a ∈ auxDef_12532 g
    rw [hr, mul_comm, mul_smul]
    exact nsmul_mem ha r
  have u0 : ∀ i, ((2 * c : ℕ) : ℝ)⁻¹ • (U (prodDef_8 g i) - prodDef_8 g i) ∈ auxDef_12532 g :=
    fun i => by
    have := h.ker.1 (aux_mem_lem_2147
      (aux_sym_1247 _ (aux_sym_2187 _ (dvd_mul_left _ _) ((inv _ c1).symm ▸ aux_mem_lem_921 i)))
      (hS i 1 σ (fun _ _ => rfl) aux_sym_4243 (fun z hz => ((hσ z).trans (congrArg e (hγ z
        (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hz⟩))))).symm) _
        (aux_lem_29375 _)))
    rwa [map_smul, ← smul_sub] at this
  have u1 : ∀ l, ∃ l',
    U (aux_sym_1429 l) = aux_sym_1429 l + ((2 * c : ℕ) : ℝ) • aux_sym_1429 l' := fun l => by
    obtain ⟨l', e⟩ :=
      aux_iff_lem_1952.1 (aux_le_lem_4136 (G := (auxDef_12532 g).comap
      (((2 * c : ℕ) : ℝ)⁻¹ • (U - LinearMap.id)).toAddMonoidHom) u0 (aux_iff_lem_1952.2 ⟨l,
        rfl⟩))
    exact ⟨l', by
      rw [e]
      exact eq_add_of_sub_eq' (smul_inv_smul₀ c1 _).symm⟩
  have aux_sym_9490 : ∀ a ∈ Λ, ∀ b ∈ Λ,
    σ (complexExpDef_7 (auxDef_850 a b)) = complexExpDef_7 (auxDef_850 (U a) (U b)) := fun a ha b hb => by
    have := (hU _ (l1 a ha)).2.2 _ (l1 b hb)
    simp only [linearMapDef_125, LinearMap.mk₂_apply] at this
    simp only [map_smul, aux_eq_lem_8181, aux_eq_lem_14144] at this
    convert this using 3 <;> push_cast <;> ring
  have : NeZero c := ⟨c0⟩
  obtain ⟨d', hd⟩ :=
    complex_eq_of_matrix_linear_map_lem (σ := σ) (m := c) h.sg h.sg (hc ▸ ⟨8 * m, by
      ring⟩) h.sg.aux_lem_17611 f1
    h.sg.aux_ne_zero_lem_116 (fun l => by
      rw [← Int.cast_natCast, ← aux_eq_lem_14980, h.sg.complex_eq_lem_72,
        Even.neg_one_zpow ⟨8 * m * c * (l.1 ⬝ᵥ l.2), by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul, hc]
        push_cast
        ring⟩, one_smul])
    (fun l => by
      rw [Nat.cast_smul_eq_nsmul, hc, mul_smul]
      exact f2 _ (hm _ (aux_iff_lem_1952.2 ⟨l, rfl⟩))) U Λ (c := d)
    (fun l => (u1 l).elim fun l' e => ⟨(c : ℤ) • l', by
      rw [e, aux_eq_lem_5877, aux_eq_lem_14980, aux_eq_lem_14980, smul_smul]
      push_cast
      rfl⟩)
    (fun l l' e => (u1 l).elim fun l'' e' => ⟨l' + (-2 : ℤ) • l'', by
      rw [aux_eq_lem_5877, aux_eq_lem_14980, smul_add, ← e, e']
      push_cast
      module⟩)
    (fun a ha => by
      have := (hU _ (l1 a ha)).2.1
      rwa [← map_nsmul, four] at this) aux_sym_9490
    (fun l => aux_sym_2187 _ (one_dvd _) (by simpa using aux_iff_lem_1952.2 ⟨l, rfl⟩))
    fun b => aux_sym_2187 (k := c) _ ⟨n * 2, by ring⟩ ((aux_eq_lem_3381 b).elim fun l e =>
      aux_iff_lem_1952.2 ⟨l, by rw [← e, Nat.cast_smul_eq_nsmul]⟩)
  have aux_sym_3490 : ∀ a, n • a ∈ auxDef_12532 g → a ∈ Λ := fun a => aux_sym_2187 a (dvd_mul_right _ _)
  refine ⟨U, d', fun l hl => ?_, fun a ha => ⟨(aux_sym_1247 a (aux_sym_3490 a ha)).2, hd a (aux_sym_3490 a ha),
    fun b hb => aux_sym_9490 a (aux_sym_3490 a ha) b (aux_sym_3490 b hb)⟩⟩
  obtain ⟨l, rfl⟩ := aux_iff_lem_1952.1 hl
  obtain ⟨l', e⟩ := u1 l
  rw [e, Nat.cast_smul_eq_nsmul]
  exact add_mem hl (nsmul_mem (aux_iff_lem_1952.2 ⟨l', rfl⟩) _)

end aux_sym_4781.AuxNs5210.AuxNs446
