import Proofs.Padic.PadicMatrixTrace

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4958.AuxNs2759
open Matrix aux_sym_3199 Topology
open aux_sym_9078 (AuxNs196 aux_sym_3628 aux_sym_6975)

theorem aux_sym_8248 {R : Type} [Monoid R] {φ ψ a b c : R} (h : φ * a = b * φ) (k : ψ * b = c * ψ) : ψ * φ * a = c * (ψ * φ) := by
  rw [mul_assoc, h, ← mul_assoc, k, mul_assoc]
theorem aux_sym_1530 {R : Type} [Monoid R] {χ : Rˣ} {a b : R} (h : χ.1 * a = b * χ.1) : χ⁻¹.1 * b = a * χ⁻¹.1 := by
  rw [Units.inv_mul_eq_iff_eq_mul, ← mul_assoc, h, Units.mul_inv_cancel_right]
variable {D : AuxStruct54} {g : ℕ} {y : aux_sym_3583 D.n ℝ} {U : aux_sym_5898 D.n} {ρ : aux_sym_3583 D.n ℚ →ₗ[ℚ] AuxNs196 g ℚ} {τ : aux_sym_3628 g} {i : AuxNs196 g ℚ} {c₁ c₂ c₃ : aux_sym_8668 y U ρ i}
section
variable {K : Type} [Field K] [CharZero K] {φ ψ : AuxNs196 g K}
theorem aux_lem_10975 : AuxNs1221 c₁ c₁ (1 : AuxNs196 g K) := ⟨fun _ _ => by rw [one_mul, mul_one], fun _ _ => by rw [one_mul, mul_one]⟩
theorem aux_lem_7356 (h : AuxNs1221 c₁ c₂ φ) (k : AuxNs1221 c₂ c₃ ψ) : AuxNs1221 c₁ c₃ (ψ * φ) :=
  ⟨fun x m => aux_sym_8248 (h.1 x m) (k.1 x m), fun b m => aux_sym_8248 (h.2 b m) (k.2 b m)⟩
theorem aux_lem_28311 {χ : (AuxNs196 g K)ˣ} (h : AuxNs1221 c₁ c₂ χ.1) : AuxNs1221 c₂ c₁ χ⁻¹.1 := ⟨fun x m => aux_sym_1530 (h.1 x m), fun b m => aux_sym_1530 (h.2 b m)⟩
theorem aux_lem_13109 {φ : AuxNs196 g ℚ} (h : AuxNs1221 c₁ c₂ φ) : AuxNs1221 c₁ c₂ (aux_sym_4055 K φ) :=
  ⟨fun x m => (map_mul _ _ _).symm.trans ((congrArg (aux_sym_4055 K) (h.1 x m)).trans (map_mul _ _ _)),
    fun x m => (map_mul _ _ _).symm.trans ((congrArg (aux_sym_4055 K) (h.2 x m)).trans (map_mul _ _ _))⟩
theorem of_linear_map_lem_15 (h : AuxNs1221 c₁ c₂ φ) (f : K →ₗ[ℚ] ℚ) : AuxNs1221 c₁ c₂ (φ.map f) :=
  ⟨fun x m => (aux_sym_6485 f _ φ).symm.trans ((congrArg (·.map f) (h.1 x m)).trans (aux_eq_lem_4021 f _ φ)),
    fun x m => (aux_sym_6485 f _ φ).symm.trans ((congrArg (·.map f) (h.2 x m)).trans (aux_eq_lem_4021 f _ φ))⟩
theorem aux_eq_lem_8552 (h : AuxNs1221 c₁ c₂ φ) {x} (m : x ∈ AuxNs4682 U K) : φ * aux_sym_6249 c₁.ρ' K x = aux_sym_6249 c₂.ρ' K x * φ := by
  induction m using Submodule.span_induction with
  | mem _ m => obtain ⟨x, m, rfl⟩ := m; rw [aux_eq_lem_6151, aux_eq_lem_6151]; exact h.1 x m
  | zero => simp
  | add _ _ _ _ a b => rw [map_add, map_add, mul_add, add_mul, a, b]
  | smul c _ _ a => rw [map_smul, map_smul, mul_smul_comm, smul_mul_assoc, a]
theorem aux_sym_3763 {T φ : AuxNs196 g ℚ} (h : AuxNs61 c₁ c₂ T φ) (k : AuxNs1221 c₂ c₁ ψ) : (ψ * aux_sym_4055 K φ).trace = (ψ * aux_sym_4055 K T).trace := of_linear_map_lem_17 fun f => by
  have t : ∀ M : AuxNs196 g K, f M.trace = (M.map f).trace := fun M => map_sum f _ _
  rw [t, t, aux_sym_6485, aux_sym_6485, h.2 _ (of_linear_map_lem_15 k f)]
theorem aux_mem_lem_1173 {x} (m : x ∈ AuxNs4682 U K) : aux_sym_6249 ρ K x ∈ aux_sym_5053 K (aux_sym_1863 U ρ i) :=
  (Submodule.span_le (p := (aux_sym_5053 K (aux_sym_1863 U ρ i)).toSubmodule.comap (aux_sym_6249 ρ K))).2 (by
    rintro _ ⟨x, m, rfl⟩
    exact Algebra.subset_adjoin ⟨_, Algebra.subset_adjoin (.inr ⟨x, m, rfl⟩), (aux_eq_lem_6151 ρ K x).symm⟩) m
theorem mem_of_subalgebra_lem_4 {A : Subalgebra ℚ (AuxNs196 g ℚ)} {a} (h : a ∈ aux_sym_9224 A) : aux_sym_4055 K a ∈ aux_sym_9224 (aux_sym_5053 K A) := ⟨Algebra.subset_adjoin ⟨a, h.1, rfl⟩,
  fun _ m => aux_sym_6257 m (by rintro _ ⟨b, m, rfl⟩; rw [← map_mul, h.2 b m, map_mul])⟩
theorem mem_of_linear_map_subalgebra_lem {A : Subalgebra ℚ (AuxNs196 g ℚ)} (h : φ ∈ aux_sym_9224 (aux_sym_5053 K A)) (f : K →ₗ[ℚ] ℚ) : φ.map f ∈ aux_sym_9224 A :=
  ⟨submodule_linear_map_iff_lem_2.1 ((matrix_submodule_eq_of_subalgebra_lem A).le h.1) f, fun a m => by rw [← aux_eq_lem_4021, h.2 _ (Algebra.subset_adjoin ⟨a, m, rfl⟩), aux_sym_6485]⟩
end
variable {l m : ℕ} [Fact l.Prime] {n n' χ : AuxNs196 g ℚ_[l]}
variable (c₁ c₂ n) in
def aux_sym_4373 : Prop := (∀ b ∈ aux_sym_4879 U ρ i, n * aux_sym_4055 _ b = aux_sym_4055 _ b * n) ∧
  ∀ x ∈ AuxNs4682 U ℚ_[l], n * aux_sym_6249 ρ _ ((c₁.w l)⁻¹.1 *ᵥ x) = aux_sym_6249 ρ _ ((c₂.w l)⁻¹.1 *ᵥ x) * n
theorem aux_sym_10462 (c : aux_sym_8668 y U ρ i) {x} (h : x ∈ AuxNs4682 U ℚ_[l]) : (c.V l).1 * aux_sym_6249 ρ _ ((c.w l)⁻¹.1 *ᵥ x) = aux_sym_6249 c.ρ' _ x * (c.V l).1 := by
  rw [(c.aux_sym_10462 l _ (c.aux_sym_10462 l x h).1.2).2, mulVec_mulVec, Units.mul_inv, one_mulVec]
theorem aux_sym_9054 (h : AuxNs1221 c₁ c₂ χ) : aux_sym_4373 c₁ c₂ ((c₂.V l)⁻¹.1 * (χ * (c₁.V l).1)) :=
  ⟨fun b m => aux_sym_8248 (aux_sym_8248 (c₁.vb l b m) (h.2 b m)) (aux_sym_1530 (c₂.vb l b m)), fun _ m => aux_sym_8248 (aux_sym_8248 (aux_sym_10462 c₁ m) (aux_eq_lem_8552 h m)) (aux_sym_1530 (aux_sym_10462 c₂ m))⟩
theorem up (h : aux_sym_4373 c₁ c₂ n) : AuxNs1221 c₁ c₂ ((c₂.V l).1 * (n * (c₁.V l)⁻¹.1)) := ⟨fun x m => by
  have m' : (fun j => (x j : ℚ_[l])) ∈ AuxNs4682 U ℚ_[l] := Submodule.subset_span ⟨x, m, rfl⟩
  have := aux_sym_8248 (aux_sym_8248 (aux_sym_1530 (aux_sym_10462 c₁ m')) (h.2 _ m')) (aux_sym_10462 c₂ m')
  rwa [aux_eq_lem_6151, aux_eq_lem_6151] at this, fun b m => aux_sym_8248 (aux_sym_8248 (aux_sym_1530 (c₁.vb l b m)) (h.1 b m)) (c₂.vb l b m)⟩
theorem aux_sym_4373.aux_sym_6249 (h : aux_sym_4373 c₁ c₂ n) {x} (m : x ∈ AuxNs4682 U ℚ_[l]) : n * aux_sym_6249 ρ _ x = aux_sym_6249 ρ _ ((c₂.w l)⁻¹.1 *ᵥ (c₁.w l).1 *ᵥ x) * n := by
  rw [← h.2 _ (c₁.aux_sym_10462 l x m).1.1, mulVec_mulVec, Units.inv_mul, one_mulVec]
variable (u : aux_sym_3254 y U ρ τ i) (z : aux_sym_3135 U ρ τ i) (m0 : 0 < m)
include u
theorem aux_sym_6562 : i ∈ aux_sym_4879 U ρ i := by
  rintro _ (rfl | ⟨x, m, rfl⟩)
  exacts [rfl, (u.im.2.2 x m).symm]
theorem aux_sym_7356 (h : aux_sym_4373 c₁ c₂ n) (e : n * n' = 1) : ∀ a ∈ aux_sym_4881 U ρ i m l, n * a * n' ∈ aux_sym_4881 U ρ i m l := by
  rintro _ (rfl | ⟨x, ⟨a, b⟩, rfl⟩)
  · exact .inl (by rw [h.1 i (aux_sym_6562 u), mul_assoc, e, mul_one])
  exact .inr ⟨_, ⟨(c₂.aux_sym_10462 l _ (c₁.aux_sym_10462 l x a).1.1).1.2, mem_of_matrix_subring_lem_3 (c₂.int l).2.2 (mem_of_matrix_subring_lem_3 (c₁.int l).2.1 b)⟩, by
    simp only [mul_smul_comm, smul_mul_assoc, h.aux_sym_6249 a, mul_assoc, e, mul_one]⟩
include z m0
omit u in
theorem aux_sym_208 (h : aux_sym_4373 c₁ c₂ n) : n ∈ Algebra.adjoin ℚ_[l] (aux_sym_4881 U ρ i m l) := let ⟨_, _, d⟩ := z.dA
  (z.aux_sym_7356 m l m0).ge (d.aux_sym_7456 fun b c => h.1 b fun a k => c a (Algebra.subset_adjoin k))
theorem aux_sym_225 {χ : (AuxNs196 g ℚ_[l])ˣ} (h : AuxNs1221 c₁ c₂ χ.1) : AuxStruct196 (aux_sym_4881 U ρ i m l) ((c₂.V l)⁻¹ * (χ * c₁.V l)).1 ((c₁.V l)⁻¹ * (χ⁻¹ * c₂.V l)).1 :=
  have e : ((c₂.V l)⁻¹ * (χ * c₁.V l)).1 * ((c₁.V l)⁻¹ * (χ⁻¹ * c₂.V l)).1 = 1 := by
    rw [← Units.val_mul, Units.val_eq_one]; group
  ⟨aux_sym_208 z m0 (aux_sym_9054 h), aux_sym_208 z m0 (aux_sym_9054 (aux_lem_28311 h)), e, fun a k => ⟨aux_sym_7356 u (aux_sym_9054 h) e a k, aux_sym_7356 u (aux_sym_9054 (aux_lem_28311 h)) (mul_eq_one_comm.1 e) a k⟩⟩
theorem aux_iff_lem_187 : n ∈ aux_sym_9224 (Algebra.adjoin ℚ_[l] (aux_sym_4881 U ρ i m l)) ↔ aux_sym_4373 c₁ c₁ n := by
  refine ⟨fun h => ?_, fun h => ⟨aux_sym_208 z m0 h, fun a k => aux_sym_6257 k ?_⟩⟩
  · rw [z.aux_sym_7356 m l m0] at h
    exact ⟨fun b k => aux_sym_6257 h.1 (by rintro _ ⟨a, m, rfl⟩; rw [← map_mul, aux_sym_6257 m k, map_mul]),
      fun x k => (h.2 _ (aux_mem_lem_1173 (c₁.aux_sym_10462 l x k).1.2)).symm⟩
  rintro _ (rfl | ⟨x, ⟨a, -⟩, rfl⟩)
  · exact (h.1 i (aux_sym_6562 u)).symm
  rw [mul_smul_comm, smul_mul_assoc, h.aux_sym_6249 a, mulVec_mulVec, Units.inv_mul, one_mulVec]

omit u z m0 in
theorem aux_decl_29 (aux_sym_8374 : auxDef_8587) (aux_sym_4978 : auxDef_7272) (aux_sym_734 : auxDef_6416) : aux_sym_4503 := fun D g => ⟨Fintype.card (Fin (Fintype.card (aux_sym_6975 g)) → Fin (Fintype.card (aux_sym_6975 g) + 1)) +
    Fintype.card (aux_sym_6975 g), fun y U ρ τ i m M G l _ aux_sym_2908 => by
  have u := G.un
  have z := (aux_sym_8374 D g).choose_spec y U ρ τ i u
  have e := z.aux_sym_7356 m l G.pos
  obtain ⟨Λ, _, ε, I⟩ := matrix_exists_of_subalgebra_lem (Algebra.adjoin ℚ_[l] (aux_sym_4881 U ρ i m l))
  have L : aux_sym_5268 (aux_sym_4881 U ρ i m l) ε := ⟨I, let ⟨_, _, d⟩ := z.dA; e ▸ ⟨_, _, d.aux_sym_10091⟩, 0, fun o k =>
    aux_lem_1410.2 ((Submonoid.closure_le (S := (padicMatrixSubringDef l).toSubmonoid)).2 (G.int l) k)⟩
  refine ⟨?_, fun r aux_sym_1771 c₁ c₂ T φ ⟨χ, a, b, b'⟩ aux_sym_9820 pr => ?_⟩
  · obtain ⟨f, hf⟩ := L.aux_sym_205
    let S : Setoid (aux_sym_8668 y U ρ i) := ⟨fun c c' => ∃ χ : (AuxNs196 g ℚ_[l])ˣ, AuxNs1221 c c' χ.1, fun _ => ⟨1, aux_lem_10975⟩, fun ⟨_, h⟩ => ⟨_, aux_lem_28311 h⟩,
      fun ⟨a, h⟩ ⟨b, k⟩ => ⟨b * a, aux_lem_7356 h k⟩⟩
    choose χ hχ using fun c => Quotient.mk_out (s := S) c
    refine ⟨fun c => (Fintype.equivFin _ (f ((c.V l)⁻¹ * (χ c * (Quotient.mk S c).out.V l)).1)).castAdd _, fun c₁ c₂ h ⟨φ, k⟩ => ?_⟩
    have h₁ := hχ c₁
    replace h := (Fintype.equivFin _).injective (Fin.castAdd_injective _ _ h)
    rw [Quotient.sound (s := S) ⟨Units.map (aux_sym_4055 ℚ_[l]).toMonoidHom φ, aux_lem_13109 k⟩] at h₁ h
    obtain ⟨a, aux_sym_9440, k', e₁, k₁, k₂⟩ := hf _ _ _ _ (aux_sym_225 u z G.pos (hχ c₂)) (aux_sym_225 u z G.pos h₁) h.symm
    refine ⟨c₂.V l * (⟨_, k', e₁, mul_eq_one_comm.1 e₁⟩ * (c₁.V l)⁻¹), ?_, mul_mem (c₂.int l).1.1 (mul_mem (G.aux_sym_8494 l aux_sym_2908 k₁) (c₁.int l).1.2),
      mul_mem (mul_mem (c₁.int l).1.1 (G.aux_sym_8494 l aux_sym_2908 k₂)) (c₂.int l).1.2⟩
    convert aux_lem_7356 (aux_lem_7356 (aux_lem_28311 h₁) (hχ c₂)) (up ((aux_iff_lem_187 (c₁ := c₂) u z G.pos).1 aux_sym_9440)) using 1
    simp only [Units.val_mul, mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one]
  have aux_sym_4537 := (aux_iff_lem_187 u z G.pos).2 (aux_sym_9054 (aux_lem_7356 (aux_lem_13109 pr.1) (aux_lem_28311 a)))
  obtain ⟨s, t, e₂, h⟩ : ∃ s t : ℕ, r = l ^ s * t ∧ (s = 1 ∨ ¬ l ∣ r) := (em (l ∣ r)).elim (fun ⟨t, e⟩ => ⟨1, t, by rw [e, pow_one], .inl rfl⟩)
    fun h => ⟨0, r, by rw [pow_zero, one_mul], .inr h⟩
  have := L.aux_decl_343 (G.aux_sym_8494 l aux_sym_2908) aux_sym_4537 (fun v mv aux_sym_1850 => by
    have := aux_sym_3763 pr (aux_lem_7356 (aux_lem_28311 a) (up ((aux_iff_lem_187 (c₁ := c₁) u z G.pos).1 mv)))
    rw [← mul_assoc, ← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc, this]
    exact sum_mem fun j _ => mul_mem (mul_mem (mul_mem (c₁.int l).1.1 (mul_mem aux_sym_1850 (c₁.int l).1.2)) b') (aux_sym_9820.aux_sym_208 _) j j) s (h.imp_right fun h j n => by
    generalize (c₁.V l)⁻¹.1 * _ = x at aux_sym_4537 n ⊢
    obtain ⟨P⟩ := (aux_sym_734 l).1
    have c : Continuous fun x : AuxNs196 g ℚ_[l] => (x * ε j + (1 - ε j)).det := Continuous.matrix_det (by fun_prop)
    obtain ⟨f, k⟩ := aux_sym_9567 (Padic.denseRange_ratCast l) x ((IsUltrametricDist.isOpen_sphere (0 : ℚ_[l]) (norm_ne_zero_iff.2 n)).preimage c
      |>.mem_nhds (mem_sphere_zero_iff_norm.2 rfl))
    replace k := mem_sphere_zero_iff_norm.1 k
    have m₀ := mem_of_linear_map_subalgebra_lem (e ▸ aux_sym_4537) f
    have m₁ := e ▸ mem_of_subalgebra_lem_4 (K := ℚ_[l]) m₀
    have n₀ := norm_ne_zero_iff.1 (k.trans_ne (norm_ne_zero_iff.2 n))
    obtain ⟨t, w⟩ := L.aux_sym_4978 (G.aux_sym_8494 l aux_sym_2908) P j m₁ n₀ fun a k a0 => by
      rw [show (aux_sym_4055 ℚ_[l] (x.map f)).map P.j = aux_sym_4055 ℂ (x.map f) from Matrix.ext fun _ _ => map_ratCast P.j _] at k
      refine aux_sym_4978 r l a P.O ⟨_, (x.map f).charpoly_monic.ne_zero, ?_⟩ a0 (aux_sym_1771 _ m₀ a k) Fact.out h ?_
      · rw [← Polynomial.eval_map_algebraMap, ← charpoly_map]
        exact mem_spectrum_iff_isRoot_charpoly.1 k
      rw [← inv_inv (l : ℂ), map_inv₀, inv_lt_one₀ (by simpa [pos_iff_ne_zero] using (Fact.out : l.Prime).ne_zero), ← not_le,
        P.O.valuation_le_one_iff, ← map_natCast P.j, ← map_inv₀, P.int, norm_inv, Padic.norm_p, inv_inv, not_le]
      exact_mod_cast (Fact.out : l.Prime).one_lt
    obtain ⟨d, -, -, -, q⟩ := det_trace_ne_zero_lem (I.pm j)
    refine ⟨t, (q t _ aux_sym_4537.1 n).2.trans (Eq.trans (congrArg _ ?_) ((q t _ m₁.1 n₀).2.symm.trans w))⟩
    rw [Padic.norm_eq_zpow_neg_valuation n, Padic.norm_eq_zpow_neg_valuation n₀] at k
    exact (neg_injective (zpow_right_injective₀ (Nat.cast_pos.2 (Fact.out : l.Prime).pos)
      (Nat.cast_ne_one.2 (Fact.out : l.Prime).ne_one) k)).symm)
  obtain ⟨q, e₃⟩ := Nat.factorial_dvd_factorial (Nat.le_add_left (Fintype.card (aux_sym_6975 g))
    (Fintype.card (Fin (Fintype.card (aux_sym_6975 g)) → Fin (Fintype.card (aux_sym_6975 g) + 1))))
  convert aux_lem_15538 (natCast_mem _ (q * t)) (mul_mem b (mul_mem (c₁.int l).1.1 (mul_mem this (c₁.int l).1.2))) using 1
  simp only [aux_eq_lem_9471, mul_smul_comm, smul_mul_assoc, mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one, smul_smul, e₃, e₂]
  congr 1
  push_cast; ring⟩

end aux_sym_6671.aux_sym_4958.AuxNs2759
