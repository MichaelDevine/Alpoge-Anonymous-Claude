import Mathlib.Algebra.Category.Grp.AB
import Proofs.Scheme.SchemeMvpolyPolyEq4
import Proofs.NumberField.NumberFieldMatrixSubmodule3

section
open aux_sym_4781.AuxNs3047 aux_sym_4781.AuxNs92 aux_sym_4781.AuxNs5210
open Matrix Module
noncomputable section
namespace aux_sym_4781.AuxNs6036.AuxNs4048

variable {K M : intermediateFieldDef_80} {A B C : AuxNs4790 K} {e : auxDef_6726 →+* ℂ} {ε : ℚ →
    auxDef_6726} {g : ℕ} {π : auxDef_12653 (Fin g) →+ auxDef_4766 A}

private theorem linear_map_eq_lem_48 {L R : Type} [AddCommGroup L] [AddCommGroup R] {c : ℤ →+ R}
    (i : Function.Injective c)
    (D : L → L → R) (h₁ : ∀ x x' y, D (x + x') y = D x y + D x' y)
    (h₂ : ∀ x y y', D x (y + y') = D x y + D x y') (h : ∀ x y, ∃ z, D x y = c z) :
    ∃ β : L →ₗ[ℤ] L →ₗ[ℤ] ℤ, ∀ x y, D x y = c (β x y) := by
  choose z hz using h
  exact ⟨(AddMonoidHom.mk' (fun x => (AddMonoidHom.mk' (z x) fun y y' => i (by
    rw [map_add, ← hz, ← hz, ← hz, h₂])).toIntLinearMap) fun x x' => LinearMap.ext fun y => i
      (show c (z (x + x') y) = c (z x y + z x' y) by
        rw [map_add, ← hz, ← hz, ← hz, h₁])).toIntLinearMap,
    hz⟩

theorem complex_eq_lem_342 {σ : RingAut ℂ} (i : σ Complex.I = Complex.I) {m : ℕ}
    (m0 : m ≠ 0) :
    ∃ (ζ : ℂ) (t : ℤ), (∀ x y : ℤ, σ (ζ ^ x) = ζ ^ y → (m : ℤ) ∣ y - (1 + 4 * t) * x) ∧
      ∀ z : ℤ, complexExpDef_7 ((((8 * m : ℕ) : ℝ)⁻¹ * (((8 * m : ℕ) : ℝ)⁻¹ * z) : ℝ) : ℂ) ^ (2 * (8 * m)) =
        ζ ^ z := by
  have n0 : 8 * m ≠ 0 := by omega
  have : NeZero (8 * m) := ⟨n0⟩
  have c0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 m0
  have p := Complex.isPrimitiveRoot_exp _ n0
  have q : Complex.exp (2 * Real.pi * Complex.I / (8 * m : ℕ)) ^ (2 * m) = Complex.I := by
    rw [← Complex.exp_nat_mul]
    refine Eq.trans (congrArg _ ?_) Complex.exp_pi_div_two_mul_I
    push_cast
    field_simp
    ring
  have r : ∀ z : ℤ, complexExpDef_7 ((((8 * m : ℕ) : ℝ)⁻¹ * (((8 * m : ℕ) : ℝ)⁻¹ * z) : ℝ) : ℂ) ^ (2 *
    (8 * m)) =
      Complex.exp (2 * Real.pi * Complex.I / (8 * m : ℕ)) ^ z := fun z => by
    rw [complexExpDef_7, ← Complex.exp_nat_mul, ← Complex.exp_int_mul]
    congr 1
    push_cast
    field_simp
  generalize Complex.exp _ = ζ at p q r
  obtain ⟨χ, -, hχ⟩ := p.eq_pow_of_pow_eq_one (ξ := σ ζ) (by rw [← map_pow, p.pow_eq_one, map_one])
  have k : ∀ x y : ℤ, σ (ζ ^ x) = ζ ^ y → ((8 * m : ℕ) : ℤ) ∣ y - χ * x := fun x y e => by
    rw [← p.zpow_eq_one_iff_dvd, zpow_sub₀ (p.ne_zero n0), ← e, map_zpow₀, ← hχ, _root_.zpow_mul,
      zpow_natCast, div_self (zpow_ne_zero _ (pow_ne_zero _ (p.ne_zero n0)))]
  obtain ⟨t, ht⟩ := k (2 * m : ℕ) (2 * m : ℕ) (by rw [zpow_natCast, q, i])
  have : (χ : ℤ) = 1 + 4 * -t := mul_left_cancel₀ (a := 2 * (m : ℤ)) (by omega) (by
    push_cast at ht
    linear_combination -ht)
  exact ⟨ζ, -t, fun x y e => Dvd.dvd.trans ⟨8, by push_cast; ring⟩ (this ▸ k x y e), r⟩

private theorem lt_of_linear_map_lem {L : Type} [AddCommGroup L] {β : ℕ →
    L →ₗ[ℤ] L →ₗ[ℤ] ℤ} {W : L →ₗ[ℤ] L}
    {t : ℤ}
    {r k : ℕ} (h : ∀ n x y, ((2 ^ r : ℕ) : ℤ) ∣
      β (n + 1) x y - (1 + 4 * t) * β n (x + 8 • W x) (y + 8 • W y)) :
    ∃ S : _ →+ _, ∀ i < k, ∃ z, β (i + 1) = β i + 4 • S (β i) + 2 ^ r • z := by
  refine ⟨AddMonoidHom.mk' (fun b => t • b + (1 + 4 * t) • (2 • b.compl₁₂ W .id +
    2 • b.compl₁₂ .id W + 16 • b.compl₁₂ W W)) fun b b' => LinearMap.ext₂ fun x y => by
      simp; ring, fun n _ => ?_⟩
  obtain ⟨z, hz⟩ := linear_map_eq_lem_48 (c := AddMonoidHom.mulLeft ((2 ^ r : ℕ) : ℤ))
    (mul_right_injective₀ (by positivity))
    (fun x y => β (n + 1) x y - (1 + 4 * t) * β n (x + 8 • W x) (y + 8 • W y))
    (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring) (h n)
  refine ⟨z, LinearMap.ext₂ fun x y => ?_⟩
  have := hz x y
  simp at this ⊢
  linear_combination this

private theorem linear_map_exists_of_matrix_complex_lem {G : Type} [AddCommGroup G]
    {Ω : Matrix (Fin g) (Fin g) ℂ}
    {j : auxDef_5114 (Fin g) →+ G} {φ : ringHomSubgroupDef_2 (e '' K) →* Module.End ℤ G}
      (h : AuxNs446.AuxNs3308 Ω j φ)
    (σ : ringHomSubgroupDef_2 (e '' K)) (f : ∀ a, j (8 • a) = 0 → φ σ (j a) = j a) [Module.Free ℤ j.ker]
    {m : ℕ} {c : ℝ} (aux_sym_3308 : ∀ x : auxDef_5114 (Fin g), (8 * m) • c • x = x) :
    ∃ W : j.ker →ₗ[ℤ] j.ker, ∀ x, AuxNs446.complexDef_486 j φ σ.1 (c • (x + 8 • W x).1) (c • x.1) := by
  have aux_sym_4243 : ∀ z ∈ K, σ.1 (e z) = e z := fun z hz => σ.2 _ ⟨z, hz, rfl⟩
  let v := Module.Free.chooseBasis ℤ j.ker
  choose w hw using fun x : j.ker => show ∃ w : j.ker, φ σ (j (c • (x + 8 • w).1)) = j (c • x.1) by
    obtain ⟨a, ha⟩ := (AuxNs446.aux_exists_lem_344 h aux_sym_4243 (c • x.1)).2
    have := f (m • a) (by
      rw [← mul_smul]; exact (AuxNs446.aux_iff_lem_408 aux_sym_4243 ha _).2 ((aux_sym_3308 _).symm ▸
        x.2))
    refine ⟨⟨m • a - m • c • x.1, ?_⟩, Eq.trans (congrArg _ (congrArg _ ?_)) ha.2⟩
    · rw [AddMonoidHom.mem_ker, map_sub, ← this, map_nsmul, map_nsmul, map_nsmul, ← ha.2, sub_self]
    · change c • (x.1 + 8 • (_ - _)) = a
      rw [smul_sub, ← mul_smul, ← mul_smul, aux_sym_3308, add_sub_cancel, smul_comm, aux_sym_3308]
  · let p : j.ker →ₗ[ℤ] G :=
      ((j.comp (DistribSMul.toAddMonoidHom _ c)).comp j.ker.subtype).toIntLinearMap
    refine ⟨v.constr ℤ (w ∘ v), fun x => ⟨σ.2, LinearMap.congr_fun (v.ext
      (f₁ := φ σ ∘ₗ p ∘ₗ (.id + 8 • v.constr ℤ (w ∘ v))) (f₂ := p) fun r => ?_) x⟩⟩
    simpa [p] using hw (v r)

theorem of_number_field_matrix_lem_7 [NumberField K] {G : Type} [AddCommGroup G]
    {Ω : Matrix (Fin g) (Fin g) ℂ}
    {j : auxDef_5114 (Fin g) →+ G} {φ : ringHomSubgroupDef_2 (e '' K) →* Module.End ℤ G}
      (h : AuxNs446.AuxNs3308 Ω j φ)
    (σ : ringHomSubgroupDef_2 (e '' K)) (f : ∀ a, j (8 • a) = 0 →
      φ σ (j a) = j a) (i : σ.1 Complex.I = Complex.I) :
    AuxNs446.linearMapComplexDef_48 j φ (linearMapDef_125 g) σ.1 := by
  have aux_sym_4243 : ∀ s : ringHomSubgroupDef_2 (e '' K), ∀ z ∈ K, s.1 (e z) = e z :=
    fun s z hz => s.2 _ ⟨z, hz, rfl⟩
  choose B F a1 _ a3 using fun n : ℕ => AuxNs446.linear_map_complex_ne_zero_lem h (aux_sym_4243 (σ ^ n))
  have pr := fun n => AuxNs446.of_linear_map_lem_9 (aux_sym_4243 _) (a1 n) fun m m0 =>
    let ⟨U, _, k⟩ := a3 n m m0
    ⟨U, fun a ha => ⟨(k a ha).1, (k a ha).2.2⟩⟩
  obtain ⟨S, hS⟩ := AuxNs446.complex_finset_eq_lem_14 h
  obtain ⟨γ, hγ⟩ := eq_of_ring_hom_complex_lem_22 e (aux_sym_4243 σ)
  obtain ⟨k, aux_sym_5270, hk⟩ := ne_zero_of_finset_lem_14 S γ.1
  have aux_sym_9569 : ∀ (n : ℕ) z, (σ ^ n).1 (e z) = e ((γ ^ n).1 z) := fun n => by
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih => exact fun z => by rw [pow_succ, pow_succ]; exact (congrArg _ (hγ z)).trans (ih _)
  have aux_sym_3389 := AuxNs446.aux_eq_lem_12992 h (aux_sym_4243 _) (pr 0) (hS (γ ^ 0) (fun _ _ =>
    rfl) _ (aux_sym_9569 0))
  have aux_sym_6869 := AuxNs446.aux_eq_lem_12992 h (aux_sym_4243 _) (pr k) (hS (γ ^ k) hk _ (aux_sym_9569 k))
  have : Module.Finite ℤ j.ker := by
    have := Module.Finite.span_of_finite ℤ (Set.finite_range (prodDef_8 g))
    exact .of_injective (Submodule.inclusion (p := j.ker.toIntSubmodule)
      (p' := Submodule.span ℤ (Set.range (prodDef_8 g)))
        (h.ker.1.trans (aux_le_lem_4136
        (G := (Submodule.span ℤ (Set.range (prodDef_8 g))).toAddSubgroup) fun i =>
          Submodule.subset_span ⟨i, rfl⟩)))
      (Submodule.inclusion_injective _)
  have : Module.Free ℤ j.ker := Module.free_of_finite_type_torsion_free'
  choose β hβ using fun n => linear_map_eq_lem_48 (c := Int.castAddHom ℝ) Int.cast_injective
    (fun x y : j.ker => B n x y) (by simp) (by simp) fun x y => a1 n _ x.2 _ y.2
  have key := aux_eq_lem_6379 β aux_sym_5270 (LinearMap.ext₂ fun x y => Int.cast_injective (α := ℝ)
    ((hβ k x y).symm.trans (by rw [aux_sym_6869, ← aux_sym_3389]; exact hβ 0 x y))) fun r => by
    obtain ⟨m, hm⟩ : ∃ m, m = 2 ^ r := ⟨_, rfl⟩
    have m0 : m ≠ 0 := hm ▸ pow_ne_zero _ two_ne_zero
    have n0 : 8 * m ≠ 0 := by omega
    obtain ⟨ζ, t, aux_sym_7014, aux_sym_619⟩ := complex_eq_lem_342 i m0
    obtain ⟨c, hc⟩ : ∃ c, c = ((8 * m : ℕ) : ℝ)⁻¹ := ⟨_, rfl⟩
    rw [← hc] at aux_sym_619
    have aux_sym_3308 : ∀ x : auxDef_5114 (Fin g), (8 * m) • c • x = x :=
      hc ▸ AuxNs446.aux_eq_lem_16161 n0
    have d0 : ∀ x : j.ker, j ((8 * m) • c • x.1) = 0 := fun x => (aux_sym_3308 _).symm ▸ x.2
    obtain ⟨W, hW⟩ := linear_map_exists_of_matrix_complex_lem h σ f aux_sym_3308
    refine lt_of_linear_map_lem (W := W) (t := t) (hm ▸ fun n x y => aux_sym_7014 _ _ ?_)
    obtain ⟨a, ha⟩ :=
      (AuxNs446.aux_exists_lem_344 h (aux_sym_4243 (σ ^ n)) (c • (x + 8 • W x).1)).2
    obtain ⟨b, hb⟩ :=
      (AuxNs446.aux_exists_lem_344 h (aux_sym_4243 (σ ^ n)) (c • (y + 8 • W y).1)).2
    have a0 := (AuxNs446.aux_iff_lem_408 (aux_sym_4243 _) ha _).2 (d0 _)
    have aux_sym_3389 := (AuxNs446.aux_iff_lem_408 (aux_sym_4243 _) hb _).2 (d0 _)
    have e1 := pr n _ _ _ _ _ n0 a0 aux_sym_3389 ha hb
    have e2 := pr (n + 1)
    rw [pow_succ'] at e2
    replace e2 :=
      e2 _ _ _ _ _ n0 a0 aux_sym_3389 (AuxNs446.aux_lem_7187 ha (hW x))
      (AuxNs446.aux_lem_7187 hb (hW y))
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hβ] at e1 e2
    rw [← aux_sym_619, ← aux_sym_619]
    exact (congrArg σ.1 e1).symm.trans e2
  obtain ⟨m, m0, hm⟩ := h.ker.2
  have := pr 1
  rwa [pow_one, aux_eq_lem_6334 (A := B 1) (A' :=
    B 0) m0 fun r s => (hβ 1 ⟨_, hm _ (aux_mem_lem_921 r)⟩
    ⟨_, hm _ (aux_mem_lem_921 s)⟩).trans (by rw [key, ← hβ]), aux_sym_3389] at this

end aux_sym_4781.AuxNs6036.AuxNs4048

end

end

section
open aux_sym_4781.AuxNs3047 aux_sym_4781.AuxNs92 aux_sym_4781.AuxNs5210
open Matrix Module
noncomputable section
namespace aux_sym_4781.AuxNs6036.AuxNs4048

variable {K M : intermediateFieldDef_80} {A B C : AuxNs4790 K} {e : auxDef_6726 →+* ℂ} {ε : ℚ →
    auxDef_6726} {g : ℕ} {X : MatrixRingHomComplexStruct2 M e ε (Fin g)}
  {π : auxDef_12653 (Fin g) →+ auxDef_4766 A}

variable (ε A) in
def auxDef_1408 (γ : auxDef_8156 K) : Prop :=
  (∀ P : auxDef_4766 A, 8 • P = 0 → γ • P = P) ∧ γ.1 (ε (1 / 8)) = ε (1 / 8)

variable (X π) in
def linearMapComplexDef_9 (γ : auxDef_8156 K) : Prop :=
  ∃ F, AuxNs4011 X.Ω 1 F ∧
  (∀ l, π l = 0 → aux_decl_655 1 (aux_sym_10426 (16 • l)) F = F) ∧
  ∀ N : ℕ, N ≠ 0 → ∃ (U : auxDef_12653 (Fin g) →ₗ[ℚ] auxDef_12653 (Fin g)) (d : ℂ), ∀ a, π (N • a) = 0 →
    γ • π a = π (U a) ∧ e (γ.1 (X.θ a)) = d * F (aux_sym_10426 (U a)) ∧
      ∀ b, π (N • b) = 0 → γ.1 (ε (auxDef_2073 a b)) = ε (auxDef_2073 (U a) (U b))

open CategoryTheory in
theorem AuxNs872.of_number_field_lem_24 [NumberField K] (h : AuxNs872 A X π)
    {γ : auxDef_8156 K} (f : auxDef_1408 A ε γ) : linearMapComplexDef_9 X π γ := by
  obtain ⟨j, t, hπ⟩ := h.aux_sym_5420
  obtain ⟨k₁, m, m0, k₂⟩ := t.ker
  let io := AuxNs5425.ringHomDef_94 A (i := algebraMap K auxDef_6726) e rfl
  replace hπ : ∀ a, io (π a) = j (aux_sym_10426 a) := hπ
  have inj : Function.Injective io := injective_of_ring_hom_lem_10 A e rfl
  have alg {n : ℕ} (z : n ≠ 0) {y : ringHomAlgHomComplexDef_26 A e} (q : n • y = 0) : ∃ P, io P = y :=
    eq_of_ring_hom_alg_hom_lem_34
      (aux_lem_12413 aux_lem_20477) rfl z q
  have fx (σ : ringHomSubgroupDef_2 (e '' K)) : ∀ z ∈ K, σ.1 (e z) = e z := fun z k => σ.2 _ ⟨z, k, rfl⟩
  let φ : ringHomSubgroupDef_2 (e '' K) →* Module.End ℤ (ringHomAlgHomComplexDef_26 A e) :=
    { toFun σ := (ringHomComplexDef_41 A (fx σ)).toIntLinearMap
      map_one' := LinearMap.ext fun P => AuxNs5425.ext (by
        change schemeRingHomDef_28 (RingHom.id ℂ) ≫ P.schemeRingHomDef = _
        simp [schemeRingHomDef_28])
      map_mul' σ τ := LinearMap.ext fun P => AuxNs5425.ext (by
        change schemeRingHomDef_28 ((σ.1 : ℂ →+* ℂ).comp (τ.1 : ℂ →+* ℂ)) ≫ P.schemeRingHomDef =
          schemeRingHomDef_28 (σ.1 : ℂ →+* ℂ) ≫ schemeRingHomDef_28 (τ.1 : ℂ →+* ℂ) ≫ P.schemeRingHomDef
        simp [schemeRingHomDef_28]) }
  have aux_sym_8265 (σ : ringHomSubgroupDef_2 (e '' K)) (ν : auxDef_8156 K) (q : ∀ z, σ.1 (e z) = e (ν.1 z)) (P) :
      φ σ (io P) = io (ν • P) := AuxNs5425.ext (by
    change schemeRingHomDef_28 (σ.1 : ℂ →+* ℂ) ≫ schemeRingHomDef_28 e ≫ _ =
      schemeRingHomDef_28 e ≫ schemeRingHomDef_28 (ν.1 : auxDef_6726 →+* auxDef_6726) ≫ _
    rw [← Category.assoc, ← Category.assoc, eq_of_ring_hom_lem_136, eq_of_ring_hom_lem_136]
    congr 2
    exact RingHom.ext q)
  have ga : AuxNs446.AuxNs3308 X.Ω j φ := ⟨t.sg, ⟨k₁, m, m0, k₂⟩,
    fun σ a => t.surjective _, fun n y z q => by
      obtain ⟨P, rfl⟩ := alg z q
      obtain ⟨S, hS⟩ := finset_eq_lem_153 P
      refine ⟨S, fun σ k => ?_⟩
      obtain ⟨ν, hν⟩ := eq_of_ring_hom_complex_lem_22 e (fx σ)
      rw [aux_sym_8265 σ ν hν, hS ν fun z w => e.injective ((hν z).symm.trans (k z w))],
    fun σ => t.of_complex_lem_9 (fx σ)⟩
  obtain ⟨σ, hσ⟩ := complex_eq_of_ring_hom_lem_10 e γ.1
  have aux_sym_4243 : ∀ z ∈ K, σ (e z) = e z := fun z hz => by rw [hσ, γ.2 z hz]
  have pr := of_number_field_matrix_lem_7 ga ⟨σ, AuxNs446.aux_mem_lem_1513 aux_sym_4243⟩
    (fun a ha => by
    rw [map_nsmul] at ha
    obtain ⟨P, hP⟩ := alg (by decide) ha
    rw [← hP, aux_sym_8265 _ γ hσ, f.1 P (inj (by rw [map_nsmul, hP, ha, map_zero]))]) (by
    have : Complex.I = e (ε (1 / 8)) ^ 4 := by
      rw [X.aux_sym_5355.ex, complexExpDef_7, ← Complex.exp_nat_mul, ← Complex.exp_pi_div_two_mul_I]
      congr 1
      push_cast
      rw [Complex.exp_pi_div_two_mul_I]
      ring
    change σ _ = _
    rw [this, map_pow, hσ, f.2])
  obtain ⟨B, F, a1, a2, a3⟩ := AuxNs446.linear_map_complex_ne_zero_lem ga aux_sym_4243
  obtain rfl :=
    AuxNs446.aux_eq_lem_12992 ga aux_sym_4243
    (AuxNs446.of_linear_map_lem_9 aux_sym_4243 a1 fun n n0 => let ⟨U, _, k⟩ := a3 n n0
    ⟨U, fun a ha => ⟨(k a ha).1, (k a ha).2.2⟩⟩) pr
  obtain ⟨f1, f2⟩ := a2 fun _ _ => rfl
  refine ⟨F, f1, fun l hl => ?_, fun N aux_sym_3759 => ?_⟩
  · rw [aux_eq_lem_5558, Nat.cast_smul_eq_nsmul]
    exact f2 _ ((hπ l).symm.trans (by rw [hl, map_zero]))
  obtain ⟨U, d, hU⟩ := a3 (N * 4) (by positivity)
  have four : ∀ x : auxDef_5114 (Fin g), 4 • (4 : ℝ)⁻¹ • x = x := fun x => by module
  have l1 : ∀ a, π (N • a) = 0 → j ((N * 4) • (4 : ℝ)⁻¹ • aux_sym_10426 a) = 0 := fun a ha => by
    rw [mul_smul, four, ← Nat.cast_smul_eq_nsmul ℝ, ← aux_eq_lem_5558, ← hπ, ha, map_zero]
  have aux_sym_1247 : ∀ a, j (N • a) = 0 → j ((N * 4) • a) = 0 := fun a ha => by
    rw [mul_smul, smul_comm, map_nsmul, ha, smul_zero]
  obtain ⟨U₁, v₁, -⟩ := linear_map_eq_lem_19 (U := m • U) fun l hl => by
    obtain ⟨_, q⟩ := (hU (m • l) (aux_sym_1247 _ (by rw [map_nsmul, k₂ l hl, smul_zero]))).1
    rw [k₂ l hl, map_zero, map_nsmul] at q
    exact k₁ q.symm
  have v : ∀ a, aux_sym_10426 (((m : ℚ)⁻¹ • U₁) a) = U (aux_sym_10426 a) := fun a => by
    rw [LinearMap.smul_apply, aux_eq_lem_11700, v₁, LinearMap.smul_apply,
      ← Nat.cast_smul_eq_nsmul ℝ,
      Rat.cast_inv, Rat.cast_natCast, inv_smul_smul₀ (Nat.cast_ne_zero.2 m0)]
  have c0 : X.c ≠ 0 := fun c => X.aux_sym_5355.sg.aux_ne_zero_lem_116
    (X.aux_sym_5355.sg.aux_lem_17611.continuous_lem_6.ext_on aux_lem_19598
      continuous_const fun x hx => by
      obtain ⟨a, rfl⟩ := aux_eq_lem_14696 hx
      exact (X.aux_sym_5355.aux_sym_5344 a).trans (by rw [c, zero_mul]; rfl))
  refine ⟨(m : ℚ)⁻¹ • U₁, (σ X.c)⁻¹ * d, fun a ha => ⟨inj ?_, ?_, fun b hb => e.injective ?_⟩⟩
  · obtain ⟨_, q⟩ := (hU (aux_sym_10426 a) (aux_sym_1247 _ (by
      rw [← Nat.cast_smul_eq_nsmul ℝ, ← aux_eq_lem_5558, ← hπ, ha, map_zero]))).1
    rw [hπ, v, ← q, ← hπ]
    exact (aux_sym_8265 _ γ hσ _).symm
  · have := (hU _ (l1 a ha)).2.1
    rw [← map_nsmul, four, X.aux_sym_5355.aux_sym_5344, map_mul, hσ] at this
    rw [v, mul_assoc, ← this, inv_mul_cancel_left₀ ((map_ne_zero σ).2 c0)]
  · have := (hU _ (l1 a ha)).2.2 _ (l1 b hb)
    simp only [linearMapDef_125, LinearMap.mk₂_apply] at this
    simp only [map_smul, aux_eq_lem_8181, aux_eq_lem_14144] at this
    rw [← hσ, X.aux_sym_5355.ex, X.aux_sym_5355.ex, ← Complex.ofReal_ratCast, ← Complex.ofReal_ratCast,
      ← aux_eq_lem_15141,
      ← aux_eq_lem_15141, v, v]
    convert this using 3 <;> push_cast <;> ring

end aux_sym_4781.AuxNs6036.AuxNs4048

end

end
