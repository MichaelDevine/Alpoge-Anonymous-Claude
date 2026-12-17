import Proofs.NumberField.NumberFieldMatrixSubmodule3
import Proofs.MvPolynomial.MvpolyMatrixFinrank18

section

open aux_sym_4781.AuxNs3047 aux_sym_4781.AuxNs92
namespace aux_sym_4781.AuxNs5210.AuxNs446

open Matrix Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {Ω H : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ}
    {M : intermediateFieldDef_80}
  {e : auxDef_6726 →+* ℂ} {A : Type} [AddCommGroup A] {K : AddSubgroup (auxDef_5114 (Fin g))}
  {G : AddSubgroup ((Fin g → ℂ) × auxDef_5114 (Fin g))}

theorem finset_eq_lem_67 {j : auxDef_5114 (Fin g) →+ A}
    {φ : ringHomSubgroupDef_2 (e '' M) →* Module.End ℤ A} (h : AuxNs3308 Ω j φ)
    {n : ℕ} (hn : n ≠ 0) : ∃ S : Finset auxDef_6726, ∀ σ : ringHomSubgroupDef_2 (e '' M),
      (∀ z ∈ S, σ.1 (e z) = e z) →
      ∀ a : auxDef_12653 (Fin g), n • a ∈ auxDef_6338 _ →
        φ σ (j (aux_sym_10426 a)) = j (aux_sym_10426 a) := by
  classical
  obtain ⟨-, m, m0, k₂⟩ := h.ker
  have n0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
  let f : ((Fin g → ℤ) × (Fin g → ℤ)) →+ A :=
    AddMonoidHom.mk' (fun l => j ((n : ℝ)⁻¹ • aux_sym_1429 l))
    fun a b => by
      rw [← map_add, ← smul_add]
      congr 2
      ext <;> simp [aux_sym_1429]
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℤ) (M := (Fin g → ℤ) × (Fin g → ℤ))
  choose S hS using fun l => h.tor (m * n) (f l) (mul_ne_zero m0 hn) (by
    change (m * n) • j _ = 0
    rw [← map_nsmul, mul_smul, ← Nat.cast_smul_eq_nsmul ℝ n, smul_inv_smul₀ n0]
    exact k₂ _ (aux_iff_lem_1042.2 ⟨l, rfl⟩))
  refine ⟨s.biUnion S, fun σ hσ a ha => ?_⟩
  obtain ⟨l, hl⟩ := aux_iff_lem_1042.1 (aux_iff_lem_647.2 ha)
  have e₁ : (φ σ).comp f.toIntLinearMap = f.toIntLinearMap := LinearMap.ext_on hs fun x hx =>
    hS x σ fun z hz => hσ z (Finset.mem_biUnion.2 ⟨x, hx, hz⟩)
  have e₂ : f l = j (aux_sym_10426 a) := by
    change j _ = _
    rw [← hl, ← Nat.cast_smul_eq_nsmul ℝ n, inv_smul_smul₀ n0]
  rw [← e₂]
  exact LinearMap.congr_fun e₁ l

theorem AuxNs3308.number_field_complex_ne_zero_lem [NumberField M] {j : auxDef_5114 (Fin g) →+ A}
    {φ : ringHomSubgroupDef_2 (e '' M) →* Module.End ℤ A}
    (h : AuxNs3308 Ω j φ) : ∃ (c : ℂ) (E θ : _) (M' : intermediateFieldDef_80) (_ : NumberField M')
      (Φ : auxDef_8156 M' →* AddMonoid.End (auxDef_12653 (Fin g) ⧸ auxDef_6338 (Fin g))), M ≤ M' ∧
        c ≠ 0 ∧ MatrixRingHomComplexStruct e Ω c E θ ∧
      FinsetStruct6 E θ Φ ∧ ∀ (γ : auxDef_8156 M') (σ : ringHomSubgroupDef_2 (e '' M)),
        (∀ z, σ.1 (e z) = e (γ.1 z)) →
        ∀ a a' : auxDef_12653 (Fin g), φ σ (j (aux_sym_10426 a)) = j (aux_sym_10426 a') →
          Φ γ a = a' := by
  classical
  have : Algebra.IsAlgebraic ℚ auxDef_6726 := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨S₀, law⟩ := h.linear_map_complex_ne_zero_of_number_field_lem
  have k₁ := h.ker.1
  let π : auxDef_12653 (Fin g) →+ A := j.comp (auxDef_108 g)
  have hπ : ∀ a, π a = j (aux_sym_10426 a) := fun _ => rfl
  have h_step_4574 : ∀ a b : auxDef_12653 (Fin g), (auxDef_850 (aux_sym_10426 a) (aux_sym_10426 b) : ℂ) =
    (auxDef_2073 a b : ℚ) := fun a b => by
    simp [auxDef_850, auxDef_2073, aux_sym_10426, dotProduct]
  have key : ∀ σ : ringHomSubgroupDef_2 (e '' M), (∀ z ∈ S₀, σ.1 (e z) = e z) →
      ∀ K n : ℕ, K ≠ 0 → n ≠ 0 → (∀ b, (2 * K ^ 2) • b ∈ auxDef_6338 _ → φ σ (π b) = π b) →
      ∃ (U : auxDef_12653 (Fin g) →ₗ[ℚ] auxDef_12653 (Fin g)) (d : ℂ), (∀ l ∈ auxDef_6338 _,
        U l ∈ auxDef_6338 _) ∧
        (∀ a, K • a ∈ auxDef_6338 _ → σ.1 (matrixComplexDef_110 Ω (aux_sym_10426 a)) = d * matrixComplexDef_110 Ω
          (aux_sym_10426 a)) ∧ ∀ a, n • a ∈ auxDef_6338 _ →
          φ σ (π a) = π (U a) ∧ σ.1 (matrixComplexDef_110 Ω (aux_sym_10426 a)) = d * matrixComplexDef_110 Ω
            (aux_sym_10426 (U a)) ∧
            ∀ b, n • b ∈ auxDef_6338 _ →
              σ.1 (complexExpDef_7 (auxDef_2073 a b)) = complexExpDef_7 (auxDef_2073 (U a) (U b)) :=
              fun σ h₁ K n K0 n0 h₃ => by
    obtain ⟨U, d, u₁, aux_sym_2424⟩ := law σ h₁ (n * (2 * K ^ 2)) (by positivity)
    obtain ⟨U', v₁, v₂⟩ := linear_map_eq_lem_19 u₁
    have u₃ : ∀ a, (n * (2 * K ^ 2)) • a ∈ auxDef_6338 _ → φ σ (π a) = π (U' a) :=
      fun a ha => by
      rw [hπ, hπ, v₁, (aux_sym_2424 _ (aux_iff_lem_647.2 ha)).1]
    have up : ∀ {c : ℕ} {a : auxDef_12653 (Fin g)}, c ∣ n * (2 * K ^ 2) → c • a ∈ auxDef_6338 _ →
        (n * (2 * K ^ 2)) • a ∈ auxDef_6338 _ := fun ⟨x, hx⟩ ha => by
      rw [hx, mul_comm, mul_smul]
      exact nsmul_mem ha _
    refine ⟨U', d, v₂, fun a ha => ?_, fun a ha => ⟨u₃ a (up (dvd_mul_right _ _) ha),
      v₁ a ▸ (aux_sym_2424 _ (aux_iff_lem_647.2 (up (dvd_mul_right _ _) ha))).2.1, fun b hb => ?_⟩⟩
    · rw [(aux_sym_2424 _ (aux_iff_lem_647.2 (up ⟨n * 2 * K, by ring⟩ ha))).2.1, ← v₁,
        eq_of_linear_map_lem_50 h.sg K0 (fun b hb => ?_) ha]
      refine aux_iff_lem_853.1 (k₁ (AddMonoidHom.mem_ker.2 ?_))
      rw [← hπ, map_sub, ← u₃ b (up (dvd_mul_left _ _) hb), h₃ b hb, sub_self]
    · rw [← h_step_4574, ← h_step_4574, v₁, v₁]
      exact (aux_sym_2424 _ (aux_iff_lem_647.2 (up (dvd_mul_right _ _) ha))).2.2 _
        (aux_iff_lem_647.2 (up (dvd_mul_right _ _) hb))
  have triv : ∀ σ : ringHomSubgroupDef_2 (e '' M), (∀ z, σ.1 (e z) = e z) → ∀ a, φ σ (π a) = π a :=
    fun σ hσ a => by
      obtain ⟨n, n0, hn⟩ := aux_ne_zero_lem_182 a
      obtain ⟨S, hS⟩ := finset_eq_lem_67 h n0
      exact hS σ (fun z _ => hσ z) a hn
  obtain ⟨x₀, x1, aux_sym_9368⟩ :=
    aux_lem_19598.exists_mem_open
    (isOpen_ne_fun h.sg.aux_lem_17611.continuous_lem_6
    continuous_const) (Function.ne_iff.1 h.sg.aux_ne_zero_lem_116)
  obtain ⟨a₀, rfl⟩ := aux_eq_lem_14696 x1
  replace aux_sym_9368 : matrixComplexDef_110 Ω (aux_sym_10426 a₀) ≠ 0 := aux_sym_9368
  obtain ⟨n₀, n0, hn⟩ := aux_ne_zero_lem_182 a₀
  choose θ hθ using fun a : auxDef_12653 (Fin g) =>
    mem_of_complex_lem_110 e (x := matrixComplexDef_110 Ω (aux_sym_10426 a) / matrixComplexDef_110 Ω
      (aux_sym_10426 a₀)) fun σ hσ => by
    obtain ⟨k, aux_sym_5270, hk⟩ := aux_ne_zero_lem_182 a
    let σ' : ringHomSubgroupDef_2 (e '' M) := ⟨σ, by rintro _ ⟨z, -, rfl⟩; exact hσ z⟩
    obtain ⟨U, d, -, u, -⟩ := key σ' (fun z _ => hσ z) (k * n₀) 1 (mul_ne_zero aux_sym_5270 n0) one_ne_zero
      fun b _ => triv σ' hσ b
    have aux_sym_5336 : σ _ = _ := u a (by rw [mul_comm, mul_smul]; exact nsmul_mem hk _)
    have aux_sym_5555 : σ _ = _ := u a₀ (by rw [mul_smul]; exact nsmul_mem hn _)
    have d0 : d ≠ 0 := fun c => (map_ne_zero σ).2 aux_sym_9368 (by rw [aux_sym_5555, c, zero_mul])
    rw [map_div₀, aux_sym_5336, aux_sym_5555, mul_div_mul_left _ _ d0]
  choose E hE using fun t : ℚ => aux_lem_1235 e (x := complexExpDef_7 t)
    (let _ := e.toAlgebra; (aux_lem_16873 t).tower_top auxDef_6726)
  obtain ⟨S, hS⟩ := finset_eq_lem_67 h (n := 2 * n₀ ^ 2) (by positivity)
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ
    ((S₀ ∪ S : Finset auxDef_6726) : Set auxDef_6726)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  obtain ⟨M', _, le, hM⟩ : ∃ (M' : intermediateFieldDef_80) (_ : NumberField M'), M ≤ M' ∧ ∀ z ∈ S₀ ∪ S,
    z ∈ M' :=
    ⟨M ⊔ IntermediateField.adjoin ℚ ((S₀ ∪ S : Finset auxDef_6726) : Set auxDef_6726), ⟨⟩,
      le_sup_left, fun z hz =>
      (le_sup_right : _ ≤ M ⊔ _) (IntermediateField.subset_adjoin _ _ hz)⟩
  choose s hs using fun γ : auxDef_8156 M' => show ∃ σ : ringHomSubgroupDef_2 (e '' M), ∀ z,
    σ.1 (e z) = e (γ.1 z) by
    obtain ⟨σ, hσ⟩ := complex_eq_of_ring_hom_lem_10 e γ.1
    exact ⟨⟨σ, by rintro _ ⟨z, hz, rfl⟩; rw [hσ, γ.2 z (le hz)]⟩, hσ⟩
  have ind : ∀ (σ σ' : ringHomSubgroupDef_2 (e '' M)), (∀ z, σ.1 (e z) = σ'.1 (e z)) →
      ∀ a, φ σ (π a) = φ σ' (π a) := fun σ σ' q a => by
    have := triv (σ'⁻¹ * σ) (fun z => by
      change σ'.1.symm (σ.1 (e z)) = _
      rw [q, RingEquiv.symm_apply_apply]) a
    conv_rhs => rw [← this, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]
  have lw : ∀ (γ : auxDef_8156 M') (N : ℕ), N ≠ 0 → ∃ U, linearMapDef_105 E θ γ.1 N U ∧
      ∀ a : auxDef_12653 (Fin g), N • a ∈ auxDef_6338 _ → φ (s γ) (π a) = π (U a) :=
        fun γ N aux_sym_3759 => by
    obtain ⟨U, d, u₁, aux_sym_2424, u₃⟩ := key (s γ)
      (fun z hz => by rw [hs, γ.2 z (hM z (Finset.mem_union_left _ hz))]) n₀ N n0 aux_sym_3759
      fun b hb => hS _ (fun z hz => by rw [hs, γ.2 z (hM z (Finset.mem_union_right _ hz))]) b hb
    have d0 : d ≠ 0 := fun c => (map_ne_zero (s γ).1).2 aux_sym_9368 (by rw [aux_sym_2424 a₀ hn, c, zero_mul])
    refine ⟨U, ⟨u₁, fun a ha => ⟨e.injective ?_, fun b hb => e.injective ?_⟩⟩,
      fun a ha => (u₃ a ha).1⟩
    · rw [← hs, hθ, hθ, map_div₀, (u₃ a ha).2.1, aux_sym_2424 a₀ hn, mul_div_mul_left _ _ d0]
    · rw [← hs, hE, hE]
      exact (u₃ a ha).2.2 b hb
  have ex' : ∀ (γ : auxDef_8156 M') a, ∃ a', φ (s γ) (π a) = π a' ∧ (a ∈ auxDef_6338 _ →
    a' ∈ auxDef_6338 _) := fun γ a => by
    obtain ⟨N, aux_sym_3759, hN⟩ := aux_ne_zero_lem_182 a
    obtain ⟨U, u1, aux_sym_8753⟩ := lw γ N aux_sym_3759
    exact ⟨U a, aux_sym_8753 a hN, u1.1 a⟩
  let α : auxDef_8156 M' → π.range →+ π.range := fun γ =>
    ((φ (s γ)).toAddMonoidHom.comp π.range.subtype).codRestrict _ (by
      rintro ⟨_, a, rfl⟩
      obtain ⟨a', q, -⟩ := ex' γ a
      exact ⟨a', q.symm⟩)
  obtain ⟨Φ, hΦ⟩ := aux_eq_lem_6452 (L := auxDef_6338 (Fin g)) π.rangeRestrict
    (fun a ha => aux_iff_lem_853.1 (k₁ (congrArg Subtype.val ha :))) α
    (by
      rintro ⟨_, a, rfl⟩
      exact Subtype.ext (triv _ (hs 1) a))
    (by
      rintro γ γ' ⟨_, a, rfl⟩
      refine Subtype.ext ((ind _ (s γ * s γ') (fun z => ?_) a).trans (by rw [map_mul]; rfl))
      change _ = (s γ).1 ((s γ').1 _)
      rw [hs, hs, hs]
      rfl)
    fun γ a => (ex' γ a).imp fun a' q => ⟨Subtype.ext q.1, q.2⟩
  replace hΦ : ∀ γ (a a' : auxDef_12653 (Fin g)), φ (s γ) (π a) = π a' → Φ γ a = a' :=
    fun γ a a' q => hΦ γ a a' (Subtype.ext q)
  refine ⟨_, E, θ, M', inferInstance, Φ, le, aux_sym_9368, ⟨h.sg, hE, fun a => by
    rw [hθ, mul_div_cancel₀ _ aux_sym_9368]⟩, ⟨fun γ N aux_sym_3759 => (lw γ N aux_sym_3759).imp fun U u =>
      ⟨u.1, fun a ha => hΦ γ a _ (u.2 a ha)⟩, fun N aux_sym_3759 => ?_⟩, fun γ σ q a a' c =>
      hΦ γ a a' ((ind _ σ (fun z => by rw [hs, q]) a).trans c)⟩
  obtain ⟨Z, aux_sym_5944⟩ := finset_eq_lem_67 h aux_sym_3759
  refine ⟨Z, fun γ q y hy => ?_⟩
  induction y using QuotientAddGroup.induction_on with | H a => ?_
  exact hΦ γ a a (aux_sym_5944 _ (fun z hz => by rw [hs, q z hz]) a
    ((QuotientAddGroup.eq_zero_iff (N • a)).1 hy))

end aux_sym_4781.AuxNs5210.AuxNs446

end

section

section
open aux_sym_4781.AuxNs25 aux_sym_4781.AuxNs125
open Module Matrix
noncomputable section
namespace aux_sym_4781.AuxNs5210.AuxNs3220.Cone

variable {g r : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem of_ring_hom_complex_lem_32 {k : Type} [Field k] (e : k →+* ℂ) {ζ : k} {D : ℕ}
    {y : auxDef_246 (Fin g) r → k} (h : sumProdDef ζ D ⊤ y) :
    sumProdDef (e ζ) D ⊤ fun b => e (y b) := by
  intro l hl x hx
  let _ := e.toAlgebra
  let B := Basis.ofVectorSpace k ℂ
  have R : ∀ (m : Fin l → auxDef_246 (Fin g) r) M,
    finsetSumDef_2 m (e ζ) M = e (finsetSumDef_2 m ζ M) := fun m M => by
    simp only [finsetSumDef_2, map_sum, map_zpow₀]
  have L : ∀ (a : (Fin l → auxDef_246 (Fin g) r) → k) i,
      B.repr (∑ m, x m * e (a m)) i = ∑ m, B.repr (x m) i * a m := fun a i => by
    rw [map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_comm, show e (a m) * x m = a m • x m from (Algebra.smul_def _ _).symm, map_smul,
      Finsupp.smul_apply, smul_eq_mul, mul_comm]
  simp only [← map_prod]
  refine B.repr.injective (Finsupp.ext fun i => ?_)
  rw [L, map_zero]
  refine h l hl _ fun M k => ?_
  have := hx M k
  simp only [R] at this
  rw [← L, this, map_zero, Finsupp.zero_apply]

open MvPolynomial in
theorem eval_eq_zero_of_mvpoly_complex_lem_18 (z : r ≠ 0) {D : ℕ} {y : auxDef_246 (Fin g) r →
    ℂ} (h : sumProdDef (complexExpDef_7 (1 / r ^ 2)) D ⊤ y)
    {Q : MvPolynomial (auxDef_246 (Fin g) r) ℂ} (d : Q.totalDegree ≤ D) (q : ∀ v ∈ complexDef_553 g r,
      eval v Q = 0) :
    eval y Q = 0 := by
  rw [← sum_homogeneousComponent Q, map_sum]
  refine Finset.sum_eq_zero fun l hl => ?_
  obtain ⟨x, hx⟩ :=
    (mvpoly_complex_iff_lem_16 id (fun v => eval v (homogeneousComponent l Q)) l).1
    ⟨_, homogeneousComponent_isHomogeneous l Q, fun _ => rfl⟩
  refine (hx y).trans (h l ((Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)).trans d) x fun M _ =>
    (sum_prod_iff_of_complex_lem z x).1 (fun Ω s =>
      (hx (matrixComplexDef_59 r Ω)).symm.trans (eval_eq_zero_of_mvpoly_complex_lem_2 (fun c =>
        ?_) l)) M)
  refine congrFun (Continuous.ext_on (dense_compl_singleton (0 : ℂ)) (f := fun c : ℂ =>
    eval (c • matrixComplexDef_59 r Ω) Q)
    (g := fun _ => 0) ((continuous_eval Q).comp (by fun_prop)) continuous_const fun c k => ?_) c
  exact q _ ⟨Ω, c, s, k, rfl⟩

open MvPolynomial in
theorem mem_of_mvpoly_finrank_lem (d : 8 ∣ r) (z : r ≠ 0) {D : ℕ} (D₁ : 1 ≤ D)
    (rel : ∀ L : Fin (finrank ℂ (AuxNs158 g) + 1) → auxDef_246 (Fin g) r → ℂ,
      ∃ Q : MvPolynomial _ ℂ, Q ≠ 0 ∧
      Q.totalDegree ≤ D ∧ ∀ v ∈ complexDef_553 g r,
        eval (fun j => L j ⬝ᵥ v) Q = 0) {y : auxDef_246 (Fin g) r → ℂ}
    (p : auxDef_5281 (y · ≠ 0)) (h : sumProdDef (complexExpDef_7 (1 / r ^ 2)) D ⊤ y) :
      y ∈ complexDef_553 g r := by
  obtain ⟨o, c, u₀, s₀⟩ := aux_nonempty_lem_21 (g := g)
  have im := fun u (s : u ∈ {u : AuxNs158 g | AuxNs628 (matrixComplexDef_145 u)}) =>
    complex_deriv_injective_lem_3 ((by norm_num : 4 ∣ 8).trans d) z s
  have mem : ∀ u ∈ {u : AuxNs158 g | AuxNs628 (matrixComplexDef_145 u)},
    auxDef_9411 r u ∈ complexDef_553 g r := fun u s => aux_eq_lem_8446 ▸ ⟨u, s, rfl⟩
  obtain ⟨I, aux_sym_6695, hI⟩ :=
    mvpoly_ideal_iff_lem_2 o c ⟨u₀, s₀⟩ (complex_lem_332 (r := r))
  obtain ⟨w, hw⟩ :=
    finrank_complex_eq_zero_of_analytic_lem_2 (complex_lem_332 u₀ s₀) (im u₀ s₀)
  have a := eval_eq_zero_of_mvpoly_ideal_lem_2 aux_sym_6695 D₁ (X ∘ w) (fun Q q =>
    hw Q (Filter.mem_of_superset (o.mem_nhds s₀) fun u s =>
    (hI _).1 (by rwa [rename_eq_aeval]) u s)) (fun L => by
      obtain ⟨Q, q₀, q₁, q⟩ := rel L
      refine ⟨Q, q₀, q₁, (hI _).2 fun u s => ?_⟩
      rw [aeval_eval_eq_of_mvpoly_lem_75]
      simpa [dotProduct] using q _ (mem u s)) (x := y) fun Q q k =>
        eval_eq_zero_of_mvpoly_complex_lem_18 z h k (by
        rw [← aux_eq_lem_8446]
        rintro _ ⟨u, s, rfl⟩
        exact (hI _).1 q u s)
  choose b b₁ b₂ using aux_ne_zero_lem_804 ((by norm_num : 2 ∣ 8).trans d) z s₀
  refine aux_lem_24387 d z ?_ p
  rw [← aux_eq_lem_8446]
  refine mem_of_mvpoly_finrank_lem_2 o c complex_lem_332 im (fun t => ?_) (x := ∏ i,
    X (b i)) ⟨u₀, s₀, ?_⟩ (fun v k e => ?_)
    fun P k => a P ((hI P).2 k)
  · obtain ⟨Q, q₀, -, q⟩ := rel fun j => Pi.single (t j) 1
    refine ⟨Q, q₀, fun u s => ?_⟩
    rw [eval_rename]
    simpa [Function.comp_def] using q _ (mem u s)
  · simpa [Finset.prod_eq_zero_iff, auxDef_9411] using b₂
  · rw [aux_eq_lem_8446] at k ⊢
    refine aux_lem_24387 d z k fun i => ⟨b i, b₁ i, ?_⟩
    revert i
    simpa [Finset.prod_eq_zero_iff] using e

theorem ne_zero_of_matrix_complex_lem_13 {g r : ℕ} (d : 8 ∣ r) (z : r ≠ 0)
    {Ω : Matrix (Fin g) (Fin g) ℂ} (s : AuxNs628 Ω) :
    auxDef_5281 fun b : auxDef_246 (Fin g) r =>
      matrixComplexDef_110 Ω (aux_sym_10426 (auxDef_8180 b)) ≠ 0 :=
        aux_ne_zero_lem_804 ((by norm_num : 2 ∣ 8).trans d) z s

theorem ring_hom_complex_ne_zero_lem_3 :
    ∃ D : ℕ → ℕ, Computable D ∧ ∀ (g r : ℕ) (k : Type) [Field k] (e : k →+* ℂ) (ζ : k),
    e ζ = complexExpDef_7 (1 / r ^ 2) → 8 ∣ r → r ≠ 0 → ∀ y : auxDef_246 (Fin g) r → k,
      auxDef_5281 (y · ≠ 0) →
      sumProdDef ζ (D (g + r)) ⊤ y → matrixRingHomComplexDef_10 e y := by
  obtain ⟨A, aux_sym_10311, hA⟩ := mvpoly_finrank_ne_zero_lem_2
  obtain ⟨B, aux_sym_519, hB⟩ := AuxNs203.le_of_computable_lem_7 aux_sym_10311
  have q := AuxNs203.aux_lem_15777.mul AuxNs203.aux_lem_15777
  refine ⟨_, ((q.add (AuxNs203.aux_lem_12354 2)).mul
    (((aux_sym_519.aux_lem_24207.mul (q.add (AuxNs203.aux_lem_12354 3))).pow
    (q.add (AuxNs203.aux_lem_12354 1))).add
    (AuxNs203.aux_lem_12354 1))).1, fun g r k _ e ζ h_step_6212 d z y p h => ?_⟩
  obtain ⟨Ω, c, s, c₀, t⟩ :=
    mem_of_mvpoly_finrank_lem d z (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) (fun L => by
    obtain ⟨Q, q₀, q₁, q⟩ :=
      mvpoly_complex_ne_zero_of_lin_indep_lem_3 (fun u : complexDef_553 g r => u.1) (hA g r ((by
        norm_num : 2 ∣ 8).trans d) z) L
    refine ⟨Q, q₀, q₁.trans ?_, fun v k => q ⟨v, k⟩⟩
    have : finrank ℂ (AuxNs158 g) ≤ (g + r) * (g + r) + 1 := by
      have := Fintype.card_le_of_surjective _ (Sym2.mk_surjective (α := Fin g))
      simp only [finrank_prod, finrank_self, finrank_pi, Fintype.card_prod,
        Fintype.card_fin] at this ⊢
      nlinarith
    have b := hB _ _ (le_refl (g + r))
    refine Nat.mul_le_mul (by omega) (Nat.succ_le_succ ((Nat.pow_le_pow_left (Nat.le_succ_of_le
      (Nat.mul_le_mul b (by omega))) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) this))))
    (fun b => (p b).imp fun b' k => ⟨k.1, (map_ne_zero e).2 k.2⟩) (h_step_6212 ▸ of_ring_hom_complex_lem_32 e h)
  refine ⟨c⁻¹, Ω, inv_ne_zero c₀, s, fun b => ?_⟩
  rw [congrFun t b, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ c₀, matrixComplexDef_59]

end aux_sym_4781.AuxNs5210.AuxNs3220.Cone

end

end

section
open Module Matrix
noncomputable section
namespace aux_sym_4781.AuxNs5210.AuxNs3220

variable {k k' : Type} [Field k] [Field k'] {g r D : ℕ} {N : ℕ∞} {ζ : k}
section

theorem sum_iff_of_ring_hom_lem {κ I : Type} [Fintype κ] (φ : k →+* k') (P : I → Prop) (R : κ → I →
    k) (w : κ → k') :
    (∀ x : κ → k', (∀ i, P i → ∑ m, x m * φ (R m i) = 0) → ∑ m, x m * w m = 0) ↔
      ∀ x : κ → k, (∀ i, P i → ∑ m, x m * R m i = 0) → ∑ m, φ (x m) * w m = 0 := by
  classical
  refine ⟨fun h x a => h _ fun i p => ?_, fun h x a => ?_⟩
  · simpa only [map_sum, map_mul, map_zero] using congrArg φ (a i p)
  let _ := φ.toAlgebra
  let b := Basis.ofVectorSpace k k'
  let s := Finset.univ.biUnion fun m => (b.repr (x m)).support
  have e (m) : x m = ∑ j ∈ s, φ (b.repr (x m) j) * b j := by
    conv_lhs => rw [← b.linearCombination_repr (x m), Finsupp.linearCombination_apply,
      Finsupp.sum_of_support_subset _ (s := s)
        (Finset.subset_biUnion_of_mem (fun m => (b.repr (x m)).support) (Finset.mem_univ m))
        (fun i a => a • b i)
        (fun _ _ => zero_smul _ _)]
    rfl
  have z (j) : ∑ m, φ (b.repr (x m) j) * w m = 0 := h _ fun i p => by
    have := congrArg (fun u => b.repr u j) (a i p)
    simp only [map_sum, map_zero, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.coe_zero,
      Pi.zero_apply] at this
    rw [← this]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [mul_comm (x m), show φ (R m i) * x m = R m i • x m from rfl, map_smul, Finsupp.smul_apply,
      smul_eq_mul, mul_comm]
  rw [Finset.sum_congr rfl fun m _ => by rw [e m, Finset.sum_mul], Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [← mul_zero (b j), ← z j, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ => by ring

end

theorem ring_hom_complex_ne_zero_lem_6 :
    ∃ D : ℕ → ℕ, Computable D ∧ ∀ (g r : ℕ) (k : Type) [Field k] (e : k →+* ℂ) (ζ : k),
    e ζ = complexExpDef_7 (1 / r ^ 2) → 8 ∣ r → r ≠ 0 → ∀ y : auxDef_246 (Fin g) r → k,
      auxDef_5281 (y · ≠ 0) →
      sumProdDef ζ (D (g + r)) ⊤ y → matrixRingHomComplexDef_10 e y :=
        Cone.ring_hom_complex_ne_zero_lem_3

end aux_sym_4781.AuxNs5210.AuxNs3220

end

end

end
