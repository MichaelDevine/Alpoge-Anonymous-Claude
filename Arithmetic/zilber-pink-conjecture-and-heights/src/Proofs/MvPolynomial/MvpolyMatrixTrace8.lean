import Proofs.MvPolynomial.MvpolyMatrixDetEq63

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_220
open Matrix Complex aux_sym_9078 MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g n : ℕ} {Γ : Subgroup (aux_sym_5458 g)} {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (aux_sym_6119 g M))}

def aux_sym_4831 {G : ℕ} {ι : Type} (e : ι → aux_sym_6975 G → ℤ) : Subgroup (aux_sym_5458 G) where
  carrier := {γ | ∀ j, γ.1 *ᵥ e j = e j}
  one_mem' := fun _ => one_mulVec _
  mul_mem' := fun a b j => by rw [Submonoid.coe_mul, ← mulVec_mulVec, b j, a j]
  inv_mem' := fun {γ} a j => by
    conv_lhs => rw [← a j, mulVec_mulVec, ← Submonoid.coe_mul, inv_mul_cancel]
    exact one_mulVec _
def aux_sym_5986 (H : AuxNs165) (Γ : Subgroup (aux_sym_5458 g)) (n : ℕ) : Subgroup (aux_sym_5458 (g + (n + 1))) :=
  hat H Γ (n + 1) ⊓ aux_sym_4831 fun j : Fin n => Pi.single (aux_sym_7858 g (n + 1) (.inr (.inr j.succ))) 1
def aux_sym_10091 (T : aux_sym_3628 (g + (n + 1))) (y : Fin n → ℂ) : complexDef_126 g n := (aux_sym_358 T, aux_sym_5201 (aux_sym_358 T) fun i => aux_sym_4028 T i 0, y)
def aux_sym_692 (γ : aux_sym_5458 (g + (n + 1))) (p : complexDef_126 g n) : complexDef_126 g n := aux_sym_10091 (aux_sym_47 γ.1 (aux_sym_178 p)) p.2.2
def aux_sym_119 (g n : ℕ) (t : ℂ) : aux_sym_3628 (g + (n + 1)) := aux_sym_161 g (t • single 0 0 1)

theorem aux_lem_7241 {R : Type} [CommRing R] (t : R) : (t • single 0 0 1 : AuxNs4330 (n + 1) R).IsSymm :=
  IsSymm.smul (transpose_single _ _ _) t
theorem of_complex_lem_309 (y : Fin n → ℂ) (t : ℂ) : (aux_sym_6360 y + t • single 0 0 1).IsSymm := (isSymm_diagonal _).add (aux_lem_7241 t)
theorem aux_eq_zero_lem_434 (l : aux_sym_6975 g → ℤ) : (aux_sym_6010 (aux_sym_3836 n l))ᵀ * J (Fin g) ℚ * aux_sym_6010 (aux_sym_3836 n l) = 0 := by
  rw [aux_sym_6010, aux_eq_lem_9478 _ Int.cast_zero, Matrix.mul_assoc, eq_of_matrix_lem_222, aux_eq_lem_5497]
  simp [J, dotProduct, mulVec, Fintype.sum_sum_type, one_apply, mul_comm]
theorem aux_eq_lem_3672 (A : AuxNs196 g ℤ) (l : aux_sym_6975 g → ℤ) : toR (aux_sym_345 A) *ᵥ (fun i => (l i : ℝ)) = fun i => ((A *ᵥ l) i : ℝ) := by
  funext i; simp [toR, aux_sym_345, mulVec, dotProduct]
theorem aux_lem_8407 (τ : aux_sym_3628 g) (v w : aux_sym_6975 g → ℝ) : aux_sym_5201 τ v + aux_sym_5201 τ w = aux_sym_5201 τ (v + w) := by
  rw [aux_sym_5201, aux_sym_5201, aux_sym_5201, ← mulVec_add]; congr 1; funext i; simp
theorem complex_iff_lem_62 {S : aux_sym_3628 (n + 1)} : S ∈ aux_sym_9204 ℂ (aux_sym_1326 n) ↔ ∃ t : ℂ, t • single 0 0 1 = S := by
  have e : ∀ a : ℚ, (a • single 0 0 1 : AuxNs4330 (n + 1) ℚ).map (Rat.cast : ℚ → ℂ) = (a : ℂ) • single 0 0 1 := fun a => by
    ext i j; simp [single_apply, apply_ite (Rat.cast : ℚ → ℂ)]
  refine ⟨fun h => Submodule.mem_span_singleton.1 (Submodule.span_le.2 ?_ h), ?_⟩
  · rintro _ ⟨A, hA, rfl⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hA
    exact Submodule.mem_span_singleton.2 ⟨a, (e a).symm⟩
  · rintro ⟨t, rfl⟩
    exact Submodule.smul_mem _ t (Submodule.subset_span ⟨_, Submodule.mem_span_singleton.2 ⟨1, rfl⟩,
      (e 1).trans (by rw [Rat.cast_one, one_smul])⟩)
theorem aux_mem_lem_51 : ∀ S ∈ aux_sym_1326 n, S.IsSymm := fun S h => by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 h
  exact aux_lem_7241 a
theorem prod_eq_of_complex_lem_20 {μ : AuxNs4330 (n + 1) ℚ} {α : Fin n → ℕ} (h : ∀ j, μ j.succ j.succ = α j / 2) {y : Fin n → ℂ}
    (hy : ∀ j, y j ≠ 0) (t : ℂ) : aux_sym_6144 μ (aux_sym_6360 y + t • single 0 0 1) = aux_sym_2758 (μ 0 0 * t) * ∏ j, y j ^ α j := by
  have e : (μ.map (Rat.cast : ℚ → ℂ) * (aux_sym_6360 y + t • single 0 0 1)).trace =
      μ 0 0 * t + ∑ j, α j / 2 * (log (y j) / (Real.pi * I)) := by
    rw [Matrix.mul_add, trace_add, Matrix.mul_smul, trace_smul, trace_mul_single, aux_sym_6360, add_comm]
    simp [trace, Fin.sum_univ_succ, h, mul_comm]
  rw [aux_sym_6144, e, aux_sym_2758, aux_sym_2758, mul_add, exp_add, Finset.mul_sum, exp_sum]
  congr 2
  funext j
  have p : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  rw [show 2 * (Real.pi : ℂ) * I * (α j / 2 * (log (y j) / (Real.pi * I))) = α j * log (y j) by field_simp,
    exp_nat_mul, exp_log (hy j)]

variable (H : AuxNs165) {γ δ : aux_sym_5458 (g + (n + 1))} {p q : complexDef_126 g n} {T : aux_sym_3628 (g + (n + 1))}
theorem aux_sym_8795 (h : γ ∈ aux_sym_5986 H Γ n) : ∃ γ₀ ∈ Γ, ∃ (l : aux_sym_6975 g → ℤ) (x : ℤ), AuxNs998 γ γ₀ (aux_sym_3836 n l) ((x : ℚ) • single 0 0 1) := by
  obtain ⟨⟨a, γ₀, h0, e⟩, f⟩ := h
  obtain ⟨γ₁, b, κ, d⟩ := H.aux_decl_456 a
  obtain rfl : γ₀ = γ₁ := Subtype.ext (e.trans (H.aux_eq_lem_10275 d))
  have z : ∀ x (j : Fin n), x ≠ .inr (.inr j.succ) → γ.1 (aux_sym_7858 g _ x) (aux_sym_7858 g _ (.inr (.inr j.succ))) = 0 := fun x j hx => by
    simpa [hx] using congrFun (f j) (aux_sym_7858 g _ x)
  obtain ⟨l, rfl⟩ : ∃ l, b = aux_sym_3836 n l := ⟨fun i => b i 0, Matrix.ext fun i j =>
    Fin.cases rfl (fun j => (d.hb i _).trans (z _ j nofun)) j⟩
  have k := d.aux_decl_427
  simp only [aux_eq_zero_lem_434, smul_zero, sub_zero] at k
  have aux_sym_5336 : ∀ i (j : Fin n), κ i j.succ = 0 := fun i j => by rw [k, z (.inr (.inl i)) j nofun, Int.cast_zero]
  refine ⟨γ₀, h0, l, γ.1 (aux_sym_7858 g _ (.inr (.inl 0))) (aux_sym_7858 g _ (.inr (.inr 0))), ?_⟩
  convert d
  clear * - k aux_sym_5336 d
  ext i j
  refine Fin.cases ?_ (fun j => ?_) j
  · refine Fin.cases ?_ (fun i => ?_) i
    · simp [k]
    · rw [d.aux_sym_4960.apply, aux_sym_5336]; simp [(Fin.succ_ne_zero i).symm]
  · rw [aux_sym_5336]; simp [(Fin.succ_ne_zero j).symm]

theorem aux_sym_10787 {γ₀ : aux_sym_5458 g} (h : γ₀ ∈ Γ) (l : aux_sym_6975 g → ℤ) : ∃ γ ∈ aux_sym_5986 H Γ n, AuxNs998 γ γ₀ (aux_sym_3836 n l) (((0 : ℤ) : ℚ) • single 0 0 1) := by
  obtain ⟨γ, d⟩ := H.aux_sym_8502 γ₀ (aux_sym_3836 n l) (aux_lem_7241 ((0 : ℤ) : ℚ)) fun i j => ⟨0, by simp [aux_eq_zero_lem_434]⟩
  refine ⟨γ, ⟨⟨d.aux_sym_5410, γ₀, h, (H.aux_eq_lem_10275 d).symm⟩, fun j => funext fun x => Int.cast_injective (α := ℚ) ?_⟩, d⟩
  obtain ⟨x, rfl⟩ := (aux_sym_7858 g _).surjective x
  rw [mulVec_single_one]
  refine (congrFun (congrFun d.eq _) _).trans ?_
  rw [aux_sym_175, aux_eq_zero_lem_434]
  rcases x with i | i | i <;> simp [aux_sym_7739, aux_sym_6010, aux_sym_3836, Pi.single_apply, one_apply]

include H
theorem complex_lem {γ₀ : aux_sym_5458 g} {l : aux_sym_6975 g → ℤ} {x : ℤ} (d : AuxNs998 γ γ₀ (aux_sym_3836 n l) ((x : ℚ) • single 0 0 1)) {τ : aux_sym_3628 g}
    (hτ : τ ∈ aux_sym_5808 g) (v : aux_sym_6975 g → ℝ) {s : aux_sym_3628 (n + 1)} (hs : s.IsSymm) : aux_sym_47 γ.1 (aux_sym_283 τ (aux_sym_3836 n v) s) =
      aux_sym_283 (aux_sym_47 γ₀.1 τ) (aux_sym_3836 n (toR (aux_sym_345 γ₀.1) *ᵥ v + fun i => (l i : ℝ)))
        (s + ((x - aux_sym_165 (fun i => l i) (toR (aux_sym_345 γ₀.1) *ᵥ v) : ℝ) : ℂ) • single 0 0 1) := by
  have e : aux_sym_4062 (aux_sym_6010 (aux_sym_3836 n l)) = aux_sym_3836 n fun i => (l i : ℝ) := by
    rw [aux_sym_6010, aux_eq_lem_9478 _ Int.cast_zero, aux_sym_4062, aux_eq_lem_9478 _ Rat.cast_zero]; simp
  rw [H.aux_lem_22877 hτ _ hs d, aux_sym_76, e, eq_of_matrix_lem_222, ← aux_eq_lem_14184, aux_sym_6869, Matrix.mul_assoc, Matrix.mul_assoc, eq_of_matrix_lem_222, aux_eq_lem_5497, eq_of_matrix_lem_222, aux_eq_lem_5497,
    ← aux_sym_165, ← aux_sym_165, aux_sym_524]
  clear * -
  congr 2
  ext i j
  simp only [aux_sym_267, aux_sym_4062, map_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, single_apply, smul_eq_mul]
  split_ifs <;> push_cast <;> ring

theorem eq_of_complex_lem_1042 {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) (v : aux_sym_6975 g → ℝ) {s : aux_sym_3628 (n + 1)} (hs : s.IsSymm) (y : Fin n → ℂ) :
    aux_sym_10091 (aux_sym_283 τ (aux_sym_3836 n v) s) y = (τ, aux_sym_5201 τ v, y) := by rw [aux_sym_10091, H.aux_eq_lem_6941 hτ _ hs, H.aux_eq_lem_12786 hτ _ hs]; rfl
theorem eq_of_complex_lem_768 (h : T ∈ aux_sym_10858 g (n + 1)) (t : ℂ) (y : Fin n → ℂ) : aux_sym_10091 (T + aux_sym_119 g n t) y = aux_sym_10091 T y := by
  rw [aux_sym_10091, aux_sym_119, (H.aux_sym_3150 h (aux_lem_7241 t)).2.1, H.aux_eq_lem_6597 h (aux_lem_7241 t), aux_sym_10091]
theorem aux_sym_2460 (h : T ∈ aux_sym_10858 g (n + 1)) (t : ℂ) : T + aux_sym_119 g n t ∈ aux_sym_10858 g (n + 1) := (H.aux_sym_3150 h (aux_lem_7241 t)).1
theorem eq_of_complex_lem_1010 (a : AuxNs3229 γ) (h : T ∈ aux_sym_10858 g (n + 1)) (t : ℂ) : aux_sym_47 γ.1 (T + aux_sym_119 g n t) = aux_sym_47 γ.1 T + aux_sym_119 g n t :=
  ((H.aux_sym_3150 h (aux_lem_7241 t)).2.2.2 γ a).1
theorem eq_of_complex_lem_490 (h : T ∈ aux_sym_10858 g (n + 1)) (t u : ℂ) : T + aux_sym_119 g n t + aux_sym_119 g n u = T + aux_sym_119 g n (t + u) := by
  obtain ⟨τ, hτ, v, s, hs, rfl⟩ := H.rep h
  rw [aux_sym_119, aux_sym_119, aux_sym_119, ← H.aux_eq_lem_15556 hτ v hs, ← H.aux_eq_lem_15556 hτ v hs, ← H.aux_eq_lem_15556 hτ v (hs.add (aux_lem_7241 t)), add_smul, add_assoc]
theorem of_complex_lem_247 {γ₀ : aux_sym_5458 g} {l : aux_sym_6975 g → ℤ} {x : ℤ} (d : AuxNs998 γ γ₀ (aux_sym_3836 n l) ((x : ℚ) • single 0 0 1)) {τ : aux_sym_3628 g}
    (hτ : τ ∈ aux_sym_5808 g) (v : aux_sym_6975 g → ℝ) (y : Fin n → ℂ) : aux_sym_692 γ (τ, aux_sym_5201 τ v, y) =
      (aux_sym_47 γ₀.1 τ, aux_sym_5201 (aux_sym_47 γ₀.1 τ) (toR (aux_sym_345 γ₀.1) *ᵥ v + fun i => (l i : ℝ)), y) := by
  rw [aux_sym_692, eq_of_complex_lem_151, complex_lem H d hτ v (of_complex_lem_309 y _), eq_of_complex_lem_1042 H (aux_sym_918.aux_sym_9938 H.aux_sym_1247 γ₀ hτ) _ ((of_complex_lem_309 y _).add (aux_lem_7241 _))]
theorem of_complex_lem_673 (aux_sym_8407 : aux_sym_10729) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) (v : aux_sym_6975 g → ℝ) {y : Fin n → ℂ} (hy : ∀ j, y j ≠ 0) (t : ℂ)
    (j : Fin n) (x : aux_sym_6119 g M) : co M (aux_sym_283 τ (aux_sym_3836 n v) (aux_sym_6360 y + t • single 0 0 1)) (some ⟨(j.succ, j.succ), le_rfl⟩, x) =
      co M (aux_sym_283 τ (aux_sym_3836 n v) (aux_sym_6360 y + t • single 0 0 1)) (none, x) * y j := by
  have m := H.aux_sym_208 hτ (aux_sym_3836 n v) (of_complex_lem_309 y t)
  rw [aux_sym_2649 aux_sym_8407 m, aux_sym_2649 aux_sym_8407 m, H.aux_eq_lem_12786 hτ _ (of_complex_lem_309 y t), H.aux_eq_lem_5798 hτ _ (of_complex_lem_309 y t),
    prod_eq_of_complex_lem_20 (α := Pi.single j 1) (fun i => by simp [aux_sym_255, aux_sym_317, Pi.single_apply]) hy,
    prod_eq_of_complex_lem_20 (α := 0) (fun i => by simp [aux_sym_255, aux_sym_317]) hy,
    show (aux_sym_3836 n v *ᵥ fun i => (aux_sym_317 (some ⟨(j.succ, j.succ), le_rfl⟩) i : ℝ)) = aux_sym_3836 n v *ᵥ fun i => (aux_sym_317 none i : ℝ) by
      funext i; simp [mulVec, dotProduct, aux_sym_3836, aux_sym_317, Fin.sum_univ_succ, (Fin.succ_ne_zero j).symm]]
  simp [aux_sym_255, aux_sym_317, aux_sym_2758, (Fin.succ_ne_zero j).symm, Pi.single_apply, pow_ite]

theorem aux_iff_lem_1136 (aux_sym_8362 : finrankComplexIInfDef) (D : AuxNs462 g (n + 1) M (aux_sym_1326 n)) (h : T ∈ aux_sym_10858 g (n + 1)) {T'} (h' : T' ∈ aux_sym_10858 g (n + 1)) :
    aux_sym_5591 (D.θ T) (D.θ T') ↔ ∃ δ ∈ aux_sym_5353 g (n + 1) M, ∃ t, T' = aux_sym_47 δ.1 (T + aux_sym_119 g n t) := by
  refine (D.sep T h T' h').trans (exists_congr fun δ => and_congr_right fun _ => ?_)
  rw [(((aux_sym_8362 g _).2.2 T h).2.2.2.2.2 _ aux_mem_lem_51).2.2.2]
  exact ⟨fun ⟨_, ⟨_, a, b⟩, e⟩ => (complex_iff_lem_62.1 a).imp fun t f => by rw [e, b, ← f, aux_sym_119],
    fun ⟨t, e⟩ => ⟨_, ⟨_, complex_iff_lem_62.2 ⟨t, rfl⟩, rfl⟩, e⟩⟩

variable (aux_sym_2324 : matrixSubgroupComplexDef_3)
include aux_sym_2324
omit H in
theorem aux_ne_zero_lem_99 (h : p ∈ aux_decl g n) : ∃ τ ∈ aux_sym_5808 g, ∃ v y, (∀ j, y j ≠ 0) ∧ p = (τ, aux_sym_5201 τ v, y) := by
  obtain ⟨v, e⟩ := ((aux_sym_2324 g).1 _ h.1).1 p.2.1
  exact ⟨_, h.1, v, _, h.2, by rw [e]⟩
theorem aux_sym_3387 (h : p ∈ aux_decl g n) : aux_sym_178 p ∈ aux_sym_10858 g (n + 1) ∧ aux_sym_10091 (aux_sym_178 p) p.2.2 = p := by
  obtain ⟨τ, hτ, v, y, -, rfl⟩ := aux_ne_zero_lem_99 aux_sym_2324 h
  rw [eq_of_complex_lem_151]
  exact ⟨H.aux_sym_208 hτ _ (of_complex_lem_309 y _), eq_of_complex_lem_1042 H hτ v (of_complex_lem_309 y _) y⟩
theorem aux_sym_8085 (a : γ ∈ aux_sym_5986 H Γ n) (h : p ∈ aux_decl g n) : aux_sym_692 γ p ∈ aux_decl g n ∧ ∃ t, aux_sym_178 (aux_sym_692 γ p) = aux_sym_47 γ.1 (aux_sym_178 p + aux_sym_119 g n t) := by
  obtain ⟨τ, hτ, v, y, hy, rfl⟩ := aux_ne_zero_lem_99 aux_sym_2324 h
  obtain ⟨γ₀, -, l, x, d⟩ := aux_sym_8795 H a
  rw [of_complex_lem_247 H d hτ, eq_of_complex_lem_151, eq_of_complex_lem_151]
  refine ⟨⟨aux_sym_918.aux_sym_9938 H.aux_sym_1247 γ₀ hτ, hy⟩, aux_decl_318 (aux_sym_47 γ₀.1 τ) (toR (aux_sym_345 γ₀.1) *ᵥ v + fun i => (l i : ℝ)) - aux_decl_318 τ v -
    ((x - aux_sym_165 (fun i => l i) (toR (aux_sym_345 γ₀.1) *ᵥ v) : ℝ) : ℂ), ?_⟩
  rw [aux_sym_119, ← H.aux_eq_lem_15556 hτ _ (of_complex_lem_309 y _), complex_lem H d hτ v ((of_complex_lem_309 y _).add (aux_lem_7241 _))]
  congr 1
  module
theorem aux_eq_lem_7150 (a : γ ∈ aux_sym_5986 H Γ n) (b : δ ∈ aux_sym_5986 H Γ n) (h : p ∈ aux_decl g n) : aux_sym_692 (δ * γ) p = aux_sym_692 δ (aux_sym_692 γ p) := by
  obtain ⟨t, e⟩ := (aux_sym_8085 H aux_sym_2324 a h).2
  have m := (aux_sym_3387 H aux_sym_2324 h).1
  rw [aux_sym_692.eq_1 δ, e, ← H.aux_lem_31527 a.1.1 b.1.1 (aux_sym_2460 H m t), eq_of_complex_lem_1010 H (AuxNs3229.mul b.1.1 a.1.1) m,
    eq_of_complex_lem_768 H (H.aux_sym_7798 (AuxNs3229.mul b.1.1 a.1.1) m)]
  rfl
theorem aux_iff_lem_1753 (h : p ∈ aux_decl g n) : subgroupDef_53 Γ p q ↔ ∃ γ ∈ aux_sym_5986 H Γ n, q = aux_sym_692 γ p := by
  obtain ⟨τ, hτ, v, y, -, rfl⟩ := aux_ne_zero_lem_99 aux_sym_2324 h
  simp only [subgroupDef_53, aux_lem_8407, ((aux_sym_2324 g).1 τ hτ).2, mulVec_add, aux_eq_lem_3672]
  constructor
  · rintro ⟨γ₀, a, l, rfl⟩
    obtain ⟨γ, b, d⟩ := aux_sym_10787 (n := n) H a (γ₀.1 *ᵥ l)
    exact ⟨γ, b, (of_complex_lem_247 H d hτ v y).symm⟩
  · rintro ⟨γ, a, rfl⟩
    obtain ⟨γ₀, b, l, x, d⟩ := aux_sym_8795 H a
    refine ⟨γ₀, b, γ₀⁻¹.1 *ᵥ l, ?_⟩
    rw [of_complex_lem_247 H d hτ, mulVec_mulVec, ← Submonoid.coe_mul, mul_inv_cancel, OneMemClass.coe_one, one_mulVec]

end aux_sym_2832.aux_sym_220
