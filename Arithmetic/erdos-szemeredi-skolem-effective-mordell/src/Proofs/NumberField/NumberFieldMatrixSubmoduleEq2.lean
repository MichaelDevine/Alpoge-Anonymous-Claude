import Proofs.Scheme.SchemeGaloisIntermediateField
import Proofs.NumberField.NumberFieldMatrixSubmodule2
import Proofs.Matrix.MatrixLinearMapComplex10
import Proofs.LinearMap.LinearMapFinsetFinsuppEq

open AuxNs1944 AuxNs372 aux_sym_2950.T AuxNs2092.K aux_sym_1701 aux_sym_9917 Matrix Module
noncomputable section
namespace aux_sym_4240.aux_sym_7528

variable {K M : AuxStruct297} {A B C : AuxNs4256 K} {e : aux_sym_4014 →+* ℂ} {ε : ℚ → aux_sym_4014} {g : ℕ} {π : aux_sym_9092 (Fin g) →+ AuxNs372.AuxStruct92 A}

theorem linear_map_eq_lem_16 {L R : Type} [AddCommGroup L] [AddCommGroup R] {c : ℤ →+ R} (i : Function.Injective c)
    (D : L → L → R) (h₁ : ∀ x x' y, D (x + x') y = D x y + D x' y)
    (h₂ : ∀ x y y', D x (y + y') = D x y + D x y') (h : ∀ x y, ∃ z, D x y = c z) :
    ∃ β : L →ₗ[ℤ] L →ₗ[ℤ] ℤ, ∀ x y, D x y = c (β x y) := by
  choose z hz using h
  exact ⟨(AddMonoidHom.mk' (fun x => (AddMonoidHom.mk' (z x) fun y y' => i (by
    rw [map_add, ← hz, ← hz, ← hz, h₂])).toIntLinearMap) fun x x' => LinearMap.ext fun y => i
      (show c (z (x + x') y) = c (z x y + z x' y) by rw [map_add, ← hz, ← hz, ← hz, h₁])).toIntLinearMap,
    hz⟩

theorem complex_eq_lem_761 {σ : RingAut ℂ} (i : σ Complex.I = Complex.I) {m : ℕ} (m0 : m ≠ 0) :
    ∃ (ζ : ℂ) (t : ℤ), (∀ x y : ℤ, σ (ζ ^ x) = ζ ^ y → (m : ℤ) ∣ y - (1 + 4 * t) * x) ∧
      ∀ z : ℤ, ex ((((8 * m : ℕ) : ℝ)⁻¹ * (((8 * m : ℕ) : ℝ)⁻¹ * z) : ℝ) : ℂ) ^ (2 * (8 * m)) = ζ ^ z := by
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
  have r : ∀ z : ℤ, ex ((((8 * m : ℕ) : ℝ)⁻¹ * (((8 * m : ℕ) : ℝ)⁻¹ * z) : ℝ) : ℂ) ^ (2 * (8 * m)) =
      Complex.exp (2 * Real.pi * Complex.I / (8 * m : ℕ)) ^ z := fun z => by
    rw [ex, ← Complex.exp_nat_mul, ← Complex.exp_int_mul]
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

theorem lt_of_linear_map_lem_3 {L : Type} [AddCommGroup L] {β : ℕ → L →ₗ[ℤ] L →ₗ[ℤ] ℤ} {W : L →ₗ[ℤ] L} {t : ℤ}
    {r k : ℕ} (h : ∀ n x y, ((2 ^ r : ℕ) : ℤ) ∣
      β (n + 1) x y - (1 + 4 * t) * β n (x + 8 • W x) (y + 8 • W y)) :
    ∃ S : _ →+ _, ∀ i < k, ∃ z, β (i + 1) = β i + 4 • S (β i) + 2 ^ r • z := by
  refine ⟨AddMonoidHom.mk' (fun b => t • b + (1 + 4 * t) • (2 • b.compl₁₂ W .id +
    2 • b.compl₁₂ .id W + 16 • b.compl₁₂ W W)) fun b b' => LinearMap.ext₂ fun x y => by
      simp; ring, fun n _ => ?_⟩
  obtain ⟨z, hz⟩ := linear_map_eq_lem_16 (c := AddMonoidHom.mulLeft ((2 ^ r : ℕ) : ℤ))
    (mul_right_injective₀ (by positivity))
    (fun x y => β (n + 1) x y - (1 + 4 * t) * β n (x + 8 • W x) (y + 8 • W y))
    (fun _ _ _ => by simp; ring) (fun _ _ _ => by simp; ring) (h n)
  refine ⟨z, LinearMap.ext₂ fun x y => ?_⟩
  have := hz x y
  simp at this ⊢
  linear_combination this

open J.aux_sym_7615 in
theorem linear_map_exists_of_matrix_complex_lem_2 {G : Type} [AddCommGroup G] {Ω : Matrix (Fin g) (Fin g) ℂ}
    {j : V (Fin g) →+ G} {φ : AuxNs1944.aux_sym_34 (e '' K) →* Module.End ℤ G} (h : J.aux_sym_10526 Ω j φ)
    (σ : AuxNs1944.aux_sym_34 (e '' K)) (f : ∀ a, j (8 • a) = 0 → φ σ (j a) = j a) [Module.Free ℤ j.ker]
    {m : ℕ} {c : ℝ} (aux_sym_3308 : ∀ x : V (Fin g), (8 * m) • c • x = x) :
    ∃ W : j.ker →ₗ[ℤ] j.ker, ∀ x, aux_sym_10920 j φ σ.1 (c • (x + 8 • W x).1) (c • x.1) := by
  have aux_sym_4243 : ∀ z ∈ K, σ.1 (e z) = e z := fun z hz => σ.2 _ ⟨z, hz, rfl⟩
  let v := Module.Free.chooseBasis ℤ j.ker
  choose w hw using fun x : j.ker => show ∃ w : j.ker, φ σ (j (c • (x + 8 • w).1)) = j (c • x.1) by
    obtain ⟨a, ha⟩ := (aux_exists_lem_391 h aux_sym_4243 (c • x.1)).2
    have := f (m • a) (by rw [← mul_smul]; exact (aux_iff_lem_1586 aux_sym_4243 ha _).2 ((aux_sym_3308 _).symm ▸ x.2))
    refine ⟨⟨m • a - m • c • x.1, ?_⟩, Eq.trans (congrArg _ (congrArg _ ?_)) ha.2⟩
    · rw [AddMonoidHom.mem_ker, map_sub, ← this, map_nsmul, map_nsmul, map_nsmul, ← ha.2, sub_self]
    · change c • (x.1 + 8 • (_ - _)) = a
      rw [smul_sub, ← mul_smul, ← mul_smul, aux_sym_3308, add_sub_cancel, smul_comm, aux_sym_3308]
  · let p : j.ker →ₗ[ℤ] G :=
      ((j.comp (DistribSMul.toAddMonoidHom _ c)).comp j.ker.subtype).toIntLinearMap
    refine ⟨v.constr ℤ (w ∘ v), fun x => ⟨σ.2, LinearMap.congr_fun (v.ext
      (f₁ := φ σ ∘ₗ p ∘ₗ (.id + 8 • v.constr ℤ (w ∘ v))) (f₂ := p) fun r => ?_) x⟩⟩
    simpa [p] using hw (v r)

open J.aux_sym_7615 in
theorem of_number_field_matrix_lem_8 [NumberField K] {G : Type} [AddCommGroup G] {Ω : Matrix (Fin g) (Fin g) ℂ}
    {j : V (Fin g) →+ G} {φ : AuxNs1944.aux_sym_34 (e '' K) →* Module.End ℤ G} (h : J.aux_sym_10526 Ω j φ)
    (σ : AuxNs1944.aux_sym_34 (e '' K)) (f : ∀ a, j (8 • a) = 0 → φ σ (j a) = j a) (i : σ.1 Complex.I = Complex.I) :
    J.aux_sym_7615.aux_sym_7730 j φ (MatrixLinearMapNs2.aux_sym_6682 g) σ.1 := by
  have aux_sym_4243 : ∀ s : AuxNs1944.aux_sym_34 (e '' K), ∀ z ∈ K, s.1 (e z) = e z := fun s z hz => s.2 _ ⟨z, hz, rfl⟩
  choose B F a1 _ a3 using fun n : ℕ => conj h (aux_sym_4243 (σ ^ n))
  have pr := fun n => of_linear_map_lem_2 (aux_sym_4243 _) (a1 n) fun m m0 => let ⟨U, _, k⟩ := a3 n m m0
    ⟨U, fun a ha => ⟨(k a ha).1, (k a ha).2.2⟩⟩
  obtain ⟨S, hS⟩ := complex_eq_lem_523 h
  obtain ⟨γ, hγ⟩ := eq_of_ring_hom_complex_lem_51 e (aux_sym_4243 σ)
  obtain ⟨k, aux_sym_5270, hk⟩ := AuxNs4053.ne_zero_of_finset_lem_3 S γ.1
  have aux_sym_9569 : ∀ (n : ℕ) z, (σ ^ n).1 (e z) = e ((γ ^ n).1 z) := fun n => by
    induction n with
    | zero => exact fun _ => rfl
    | succ n ih => exact fun z => by rw [pow_succ, pow_succ]; exact (congrArg _ (hγ z)).trans (ih _)
  have aux_sym_3389 := aux_eq_lem_10810 h (aux_sym_4243 _) (pr 0) (hS (γ ^ 0) (fun _ _ => rfl) _ (aux_sym_9569 0))
  have aux_sym_6869 := aux_eq_lem_10810 h (aux_sym_4243 _) (pr k) (hS (γ ^ k) hk _ (aux_sym_9569 k))
  have : Module.Finite ℤ j.ker := by
    have := Module.Finite.span_of_finite ℤ (Set.finite_range (MatrixLinearMapNs2.aux_sym_151 g))
    exact .of_injective (Submodule.inclusion (p := j.ker.toIntSubmodule)
      (p' := Submodule.span ℤ (Set.range (MatrixLinearMapNs2.aux_sym_151 g))) (h.ker.1.trans (MatrixLinearMapNs2.aux_le_lem_1743
        (G := (Submodule.span ℤ (Set.range (MatrixLinearMapNs2.aux_sym_151 g))).toAddSubgroup) fun i => Submodule.subset_span ⟨i, rfl⟩)))
      (Submodule.inclusion_injective _)
  have : Module.Free ℤ j.ker := Module.free_of_finite_type_torsion_free'
  choose β hβ using fun n => linear_map_eq_lem_16 (c := Int.castAddHom ℝ) Int.cast_injective
    (fun x y : j.ker => B n x y) (by simp) (by simp) fun x y => a1 n _ x.2 _ y.2
  have key := aux_sym_1383.aux_decl_66 β aux_sym_5270 (LinearMap.ext₂ fun x y => Int.cast_injective (α := ℝ)
    ((hβ k x y).symm.trans (by rw [aux_sym_6869, ← aux_sym_3389]; exact hβ 0 x y))) fun r => by
    obtain ⟨m, hm⟩ : ∃ m, m = 2 ^ r := ⟨_, rfl⟩
    have m0 : m ≠ 0 := hm ▸ pow_ne_zero _ two_ne_zero
    have n0 : 8 * m ≠ 0 := by omega
    obtain ⟨ζ, t, aux_sym_7014, aux_sym_619⟩ := complex_eq_lem_761 i m0
    obtain ⟨c, hc⟩ : ∃ c, c = ((8 * m : ℕ) : ℝ)⁻¹ := ⟨_, rfl⟩
    rw [← hc] at aux_sym_619
    have aux_sym_3308 : ∀ x : V (Fin g), (8 * m) • c • x = x := hc ▸ J.aux_eq_lem_15454 n0
    have d0 : ∀ x : j.ker, j ((8 * m) • c • x.1) = 0 := fun x => (aux_sym_3308 _).symm ▸ x.2
    obtain ⟨W, hW⟩ := linear_map_exists_of_matrix_complex_lem_2 h σ f aux_sym_3308
    refine lt_of_linear_map_lem_3 (W := W) (t := t) (hm ▸ fun n x y => aux_sym_7014 _ _ ?_)
    obtain ⟨a, ha⟩ := (aux_exists_lem_391 h (aux_sym_4243 (σ ^ n)) (c • (x + 8 • W x).1)).2
    obtain ⟨b, hb⟩ := (aux_exists_lem_391 h (aux_sym_4243 (σ ^ n)) (c • (y + 8 • W y).1)).2
    have a0 := (aux_iff_lem_1586 (aux_sym_4243 _) ha _).2 (d0 _)
    have aux_sym_3389 := (aux_iff_lem_1586 (aux_sym_4243 _) hb _).2 (d0 _)
    have e1 := pr n _ _ _ _ _ n0 a0 aux_sym_3389 ha hb
    have e2 := pr (n + 1)
    rw [pow_succ'] at e2
    replace e2 := e2 _ _ _ _ _ n0 a0 aux_sym_3389 (aux_lem_22959 ha (hW x)) (aux_lem_22959 hb (hW y))
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hβ] at e1 e2
    rw [← aux_sym_619, ← aux_sym_619]
    exact (congrArg σ.1 e1).symm.trans e2
  obtain ⟨m, m0, hm⟩ := h.ker.2
  have := pr 1
  rwa [pow_one, MatrixLinearMapNs2.aux_eq_lem_15675 (A := B 1) (A' := B 0) m0 fun r s => (hβ 1 ⟨_, hm _ (MatrixLinearMapNs2.aux_mem_lem_2119 r)⟩
    ⟨_, hm _ (MatrixLinearMapNs2.aux_mem_lem_2119 s)⟩).trans (by rw [key, ← hβ]), aux_sym_3389] at this

end aux_sym_4240.aux_sym_7528

end
