import Proofs.Padic.PadicMatrixTrace

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_4958
open Matrix aux_sym_3199 Polynomial
open aux_sym_9078 (AuxNs196 aux_sym_3628 aux_sym_6975 aux_sym_822 aux_sym_9137 aux_sym_5808)
variable {D : AuxStruct54} {g : ℕ} {y : aux_sym_3583 D.n ℝ} {U : aux_sym_5898 D.n} {ρ : aux_sym_3583 D.n ℚ →ₗ[ℚ] AuxNs196 g ℚ} {τ : aux_sym_3628 g} {i : AuxNs196 g ℚ}
  {c c₁ c₂ c₃ : aux_sym_8668 y U ρ i}

theorem aux_eq_lem_11638 {Y : Type} {b : ℕ} {S : Y → Prop} (h : aux_sym_8690 b S) :
    ∃ f : Y → Fin (b + 1), ∀ x y, S x → S y → f x = f y → x = y := by
  obtain ⟨F, a, e⟩ := h
  obtain ⟨f, -, k⟩ := F.finite_toSet.exists_injOn_of_encard_le (t := (Set.univ : Set (Fin (b + 1)))) (by
    simp only [Set.encard_coe_eq_coe_finsetCard, Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    exact_mod_cast a.trans b.le_succ)
  exact ⟨f, fun x y p q => k (e x p) (e y q)⟩
theorem rep {X C : Type} {E R : X → X → Prop} (e : Equivalence E)
    (h : ∀ o, ∃ f : X → C, ∀ x y, E o x → E o y → f x = f y → R x y) : ∃ f : X → C, ∀ x y, f x = f y → E x y → R x y := by
  choose F h using h
  refine ⟨fun x => F (Quotient.mk ⟨E, e⟩ x).out x, fun x y p q => h _ x y (Quotient.mk_out (s := ⟨E, e⟩) x)
    (e.trans (Quotient.mk_out (s := ⟨E, e⟩) x) q) (p.trans ?_)⟩
  rw [Quotient.sound (s := ⟨E, e⟩) q]
theorem aux_iff_lem_2104 {M : Type} [Monoid M] (u v : Mˣ) (n a b : M) :
    v.1 * n * u⁻¹.1 * (u.1 * a * u⁻¹.1) = v.1 * b * v⁻¹.1 * (v.1 * n * u⁻¹.1) ↔ n * a = b * n := by
  simp only [mul_assoc, Units.inv_mul_cancel_left, Units.mul_right_inj]
  simp only [← mul_assoc, Units.mul_left_inj]
theorem aux_eq_lem_9089 {a b : AuxNs196 g ℚ} (p : a ∈ aux_sym_1863 U ρ i) (q : b ∈ aux_sym_4879 U ρ i) : a * b = b * a := aux_sym_6257 p q
theorem aux_sym_3254.aux_sym_6562 (h : aux_sym_3254 y U ρ τ i) : i ∈ aux_sym_4879 U ρ i := Set.forall_mem_insert.2 ⟨rfl, Set.forall_mem_image.2 fun x m =>
  (h.im.2.2 x m).symm⟩

section
variable {K : Type} [Field K] [CharZero K] {φ ψ : AuxNs196 g K}
theorem aux_lem_9646 {ρ₁ ρ₂ : aux_sym_3583 D.n ℚ →ₗ[ℚ] AuxNs196 g ℚ} : (∀ x ∈ U, φ * aux_sym_4055 K (ρ₁ x) = aux_sym_4055 K (ρ₂ x) * φ) ↔
    ∀ x ∈ AuxNs4682 U K, φ * aux_sym_6249 ρ₁ K x = aux_sym_6249 ρ₂ K x * φ :=
  ⟨fun h => LinearMap.eqOn_span (f := LinearMap.mulLeft K φ ∘ₗ aux_sym_6249 ρ₁ K) (g := LinearMap.mulRight K φ ∘ₗ aux_sym_6249 ρ₂ K)
    (Set.forall_mem_image.2 fun x m => show φ * _ = _ * φ by rw [aux_eq_lem_6151, aux_eq_lem_6151]; exact h x m), fun h x m => by
      have := h _ (Submodule.subset_span ⟨x, m, rfl⟩)
      rwa [aux_eq_lem_6151, aux_eq_lem_6151] at this⟩
theorem aux_mem_lem_1173 {S : Submodule K (AuxNs196 g K)} (h : ∀ x ∈ U, aux_sym_4055 K (ρ x) ∈ S) : ∀ x ∈ AuxNs4682 U K, aux_sym_6249 ρ K x ∈ S :=
  (Submodule.span_le (p := S.comap (aux_sym_6249 ρ K))).2 (Set.image_subset_iff.2 fun x m => (congrArg (· ∈ S) (aux_eq_lem_6151 ρ K x)).mpr (h x m))
theorem AuxNs1221.mul (p : AuxNs1221 c₂ c₃ ψ) (q : AuxNs1221 c₁ c₂ φ) : AuxNs1221 c₁ c₃ (ψ * φ) :=
  ⟨fun x m => SemiconjBy.mul_left (p.1 x m) (q.1 x m), fun x m => SemiconjBy.mul_left (p.2 x m) (q.2 x m)⟩
theorem AuxNs1221.aux_decl_130 {u : (AuxNs196 g K)ˣ} (p : AuxNs1221 c₁ c₂ u.1) : AuxNs1221 c₂ c₁ u⁻¹.1 :=
  ⟨fun x m => SemiconjBy.units_inv_symm_left (p.1 x m), fun x m => SemiconjBy.units_inv_symm_left (p.2 x m)⟩
variable (c₁ c₂ K) in
def aux_sym_5892 : Submodule K (AuxNs196 g K) where
  carrier := {φ | AuxNs1221 c₁ c₂ φ}
  add_mem' p q := ⟨fun x m => SemiconjBy.add_left (p.1 x m) (q.1 x m), fun x m => SemiconjBy.add_left (p.2 x m) (q.2 x m)⟩
  zero_mem' := ⟨by simp, by simp⟩
  smul_mem' t _ p := ⟨fun x m => SemiconjBy.smul_left (p.1 x m) t, fun x m => SemiconjBy.smul_left (p.2 x m) t⟩
variable (K) in
theorem AuxNs1221.aux_sym_4055 {φ : AuxNs196 g ℚ} (p : AuxNs1221 c₁ c₂ φ) : AuxNs1221 c₁ c₂ (aux_sym_4055 K φ) :=
  ⟨fun x m => SemiconjBy.map (p.1 x m) (aux_sym_4958.aux_sym_4055 K), fun x m => SemiconjBy.map (p.2 x m) (aux_sym_4958.aux_sym_4055 K)⟩
theorem AuxNs1221.aux_sym_251 (p : AuxNs1221 c₁ c₂ φ) : φ ∈ Submodule.span K (aux_sym_4958.aux_sym_4055 K '' (aux_sym_5892 c₁ c₂ ℚ)) := submodule_linear_map_iff_lem_2.2 fun f =>
  ⟨fun x m => (aux_sym_6485 f _ φ).symm.trans ((congrArg (·.map f) (p.1 x m)).trans (aux_eq_lem_4021 f _ φ)),
    fun x m => (aux_sym_6485 f _ φ).symm.trans ((congrArg (·.map f) (p.2 x m)).trans (aux_eq_lem_4021 f _ φ))⟩
theorem aux_sym_3135.aux_sym_208 (z : aux_sym_3135 U ρ τ i) : φ ∈ aux_sym_5053 K (aux_sym_1863 U ρ i) ↔ ∀ b ∈ aux_sym_4879 U ρ i, φ * aux_sym_4055 K b = aux_sym_4055 K b * φ :=
  ⟨fun h b m => aux_sym_6257 h (Set.forall_mem_image.2 fun _ p => by rw [← map_mul, aux_eq_lem_9089 p m, map_mul]),
    fun h => let ⟨_, _, d⟩ := z.dA; d.aux_sym_7456 fun b m => h b fun _ p => m _ (Algebra.subset_adjoin p)⟩
theorem aux_sym_3135.aux_sym_119 (z : aux_sym_3135 U ρ τ i) (h : i ∈ aux_sym_4879 U ρ i) : φ ∈ aux_sym_9224 (aux_sym_5053 K (aux_sym_1863 U ρ i)) ↔
    (∀ x ∈ AuxNs4682 U K, φ * aux_sym_6249 ρ K x = aux_sym_6249 ρ K x * φ) ∧ ∀ b ∈ aux_sym_4879 U ρ i, φ * aux_sym_4055 K b = aux_sym_4055 K b * φ :=
  ⟨fun p => ⟨aux_lem_9646.1 fun x m => (p.2 _ (Algebra.subset_adjoin ⟨_, Algebra.subset_adjoin (.inr ⟨x, m, rfl⟩), rfl⟩)).symm,
    z.aux_sym_208.1 p.1⟩, fun p => ⟨z.aux_sym_208.2 p.2, fun _ m => aux_sym_6257 m (Set.forall_mem_image.2 fun _ q => (mem_of_matrix_subalgebra_lem
      (A := Subalgebra.centralizer K {φ}) (Set.forall_mem_insert.2 ⟨Set.forall_mem_singleton.2 (p.2 i h),
        Set.forall_mem_image.2 fun x m => Set.forall_mem_singleton.2 (aux_lem_9646.2 p.1 x m)⟩) q φ rfl).symm)⟩⟩
end
theorem aux_exists_lem_132 : Equivalence fun c₁ c₂ : aux_sym_8668 y U ρ i => ∃ φ : (AuxNs196 g ℚ)ˣ, AuxNs1221 c₁ c₂ φ.1 :=
  ⟨fun _ => ⟨1, by simp [AuxNs1221]⟩, fun ⟨_, p⟩ => ⟨_, p.aux_decl_130⟩, fun ⟨u, p⟩ ⟨v, q⟩ => ⟨v * u, q.mul p⟩⟩
theorem AuxNs1221.aux_sym_92 (z : aux_sym_3135 U ρ τ i) {φ : AuxNs196 g ℚ} (p : AuxNs1221 c₁ c₂ φ) : AuxNs1221 c₂ c₁ (aux_sym_92 φ) :=
  ⟨fun x m => neg_inj.1 ((mul_neg _ _).symm.trans ((aux_eq_lem_2801 (p.1 x m) (aux_iff_lem_278.1 (c₁.re.2.2.2.1 x m).1)
    (aux_iff_lem_278.1 (c₂.re.2.2.2.1 x m).1)).trans (neg_mul _ _))), fun b m => aux_eq_lem_9412 b ▸ aux_eq_lem_2801 (p.2 _ (z.aux_sym_519 b m).2)
      (c₁.en _ (z.aux_sym_519 b m).2).2 (c₂.en _ (z.aux_sym_519 b m).2).2⟩

section
variable {l : ℕ} [Fact l.Prime] {n : AuxNs196 g ℚ_[l]}
theorem aux_sym_8668.aux_eq_lem_12116 (c : aux_sym_8668 y U ρ i) {b} (m : b ∈ aux_sym_4879 U ρ i) : aux_sym_4055 ℚ_[l] (c.γ.1 * b * c.γ⁻¹.1) = (c.V l).1 * aux_sym_4055 _ b * (c.V l)⁻¹.1 :=
  Units.eq_mul_inv_iff_mul_eq _ |>.2 (c.vb l b m).symm
theorem aux_sym_8668.aux_eq_lem_1370 (c : aux_sym_8668 y U ρ i) {x} (m : x ∈ AuxNs4682 U ℚ_[l]) :
    aux_sym_6249 c.ρ' _ x = (c.V l).1 * aux_sym_6249 ρ _ ((c.w l)⁻¹.1 *ᵥ x) * (c.V l)⁻¹.1 := by
  rw [(c.aux_sym_10462 l _ (c.aux_sym_10462 l x m).1.2).2, mulVec_mulVec, Units.mul_inv, one_mulVec, Units.mul_inv_cancel_right]
theorem aux_iff_lem_846 : AuxNs1221 c₁ c₂ ((c₂.V l).1 * n * (c₁.V l)⁻¹.1) ↔ (∀ x ∈ AuxNs4682 U ℚ_[l], n * aux_sym_6249 ρ _ ((c₁.w l)⁻¹.1 *ᵥ x) =
    aux_sym_6249 ρ _ ((c₂.w l)⁻¹.1 *ᵥ x) * n) ∧ ∀ b ∈ aux_sym_4879 U ρ i, n * aux_sym_4055 _ b = aux_sym_4055 _ b * n :=
  and_congr (aux_lem_9646.trans (forall₂_congr fun x m => by rw [c₁.aux_eq_lem_1370 m, c₂.aux_eq_lem_1370 m, aux_iff_lem_2104]))
    (forall₂_congr fun b m => by rw [c₁.aux_eq_lem_12116 m, c₂.aux_eq_lem_12116 m, aux_iff_lem_2104])
theorem aux_iff_lem_187 (z : aux_sym_3135 U ρ τ i) (h : i ∈ aux_sym_4879 U ρ i) : AuxNs1221 c c ((c.V l).1 * n * (c.V l)⁻¹.1) ↔ n ∈ aux_sym_9224 (aux_sym_5053 ℚ_[l] (aux_sym_1863 U ρ i)) :=
  (aux_iff_lem_846.trans (and_congr_left' ⟨fun p x m => by
    simpa only [mulVec_mulVec, Units.inv_mul, one_mulVec] using p _ (c.aux_sym_10462 l x m).1.1, fun p x m => p _ (c.aux_sym_10462 l x m).1.2⟩)).trans
      (z.aux_sym_119 h).symm
theorem aux_sym_8668.aux_sym_10673 (z : aux_sym_3135 U ρ τ i) (c : aux_sym_8668 y U ρ i) : aux_sym_4055 ℚ_[l] c.γ⁻¹.1 * (c.V l).1 ∈ aux_sym_5053 _ (aux_sym_1863 U ρ i) ∧
    (c.V l)⁻¹.1 * aux_sym_4055 ℚ_[l] c.γ.1 ∈ aux_sym_5053 _ (aux_sym_1863 U ρ i) :=
  ⟨z.aux_sym_208.2 fun b m => by simp only [mul_assoc, c.vb l b m]; simp only [← mul_assoc, ← map_mul, Units.inv_mul, one_mul],
    z.aux_sym_208.2 fun b m => by
      rw [mul_assoc, ← map_mul, ← c.γ.inv_mul_cancel_right (c.γ.1 * b), map_mul, c.aux_eq_lem_12116 m]
      simp only [← mul_assoc, Units.inv_mul, one_mul]⟩
end
theorem aux_sym_8668.aux_sym_1126 (c : aux_sym_8668 y U ρ i) {b} (m : b ∈ aux_sym_4879 U ρ i) :
    ∀ x ∈ U, c.γ.1 * b * c.γ⁻¹.1 * c.ρ' x = c.ρ' x * (c.γ.1 * b * c.γ⁻¹.1) := fun x p => aux_lem_30062 (K := ℚ_[2]) (by
  rw [map_mul, map_mul _ (c.ρ' x)]
  refine aux_lem_9646.2 (fun x p => ?_) x p
  rw [c.aux_eq_lem_12116 m, c.aux_eq_lem_1370 p, aux_iff_lem_2104]
  exact aux_lem_9646.1 (fun x p => by rw [← map_mul, ← m _ (.inr ⟨x, p, rfl⟩), map_mul]) _ (c.aux_sym_10462 2 x p).1.2)
theorem AuxNs1221.aux_sym_119 (z : aux_sym_3135 U ρ τ i) (h : i ∈ aux_sym_4879 U ρ i) {K : Type} [Field K] [CharZero K] {d j : AuxNs196 g K} (p : AuxNs1221 c c d)
    (q : ∀ b ∈ aux_sym_4879 U ρ i, aux_sym_4958.aux_sym_4055 K (c.γ.1 * b * c.γ⁻¹.1) * j = j * aux_sym_4958.aux_sym_4055 K (c.γ.1 * b * c.γ⁻¹.1)) : d * j = j * d := by
  refine LinearMap.eqOn_span (f := LinearMap.mulRight K j) (g := LinearMap.mulLeft K j)
    (Set.forall_mem_image.2 fun r m => ?_) p.aux_sym_251
  have k := (aux_iff_lem_187 (c := c) (n := (c.V 2)⁻¹.1 * aux_sym_4958.aux_sym_4055 _ r * (c.V 2).1) z h).1 (by
    simpa only [mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one] using AuxNs1221.aux_sym_4055 ℚ_[2] m)
  have e : aux_sym_4958.aux_sym_4055 _ (c.γ⁻¹.1 * r * c.γ.1) = (c.V 2)⁻¹.1 * aux_sym_4958.aux_sym_4055 _ r * (c.V 2).1 := by
    have := congrArg (· * ((c.V 2)⁻¹.1 * aux_sym_4958.aux_sym_4055 _ c.γ.1)) (k.2 _ (c.aux_sym_10673 z).1)
    simpa only [mul_assoc, Units.mul_inv_cancel_left, ← map_mul, Units.inv_mul, map_one, mul_one] using this
  change aux_sym_4958.aux_sym_4055 K r * j = j * aux_sym_4958.aux_sym_4055 K r
  simpa only [mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one] using q (c.γ⁻¹.1 * r * c.γ.1) fun a s =>
    aux_lem_30062 (K := ℚ_[2]) (by
      rw [map_mul, map_mul _ _ a, e]; exact k.2 _ (Algebra.subset_adjoin ⟨a, Algebra.subset_adjoin s, rfl⟩))

end aux_sym_6671.aux_sym_4958
