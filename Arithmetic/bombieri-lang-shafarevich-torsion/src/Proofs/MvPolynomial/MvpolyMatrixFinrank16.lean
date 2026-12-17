import Proofs.MvPolynomial.MvpolyMatrixFinrank8

set_option autoImplicit false
noncomputable section
namespace aux_sym_9078
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

namespace aux_sym_918

def aux_sym_3555 (N : ℕ) : AuxNs196 g ℤ →+* AuxNs196 g (ZMod N) := (Int.castRingHom (ZMod N)).mapMatrix

theorem aux_sym_4059 {N : ℕ} {A B : AuxNs196 g ℤ} : AuxNs1940 N A B ↔ aux_sym_3555 N A = aux_sym_3555 N B := by
  constructor
  · intro h; ext i j
    have := h i j
    rw [Matrix.sub_apply] at this
    exact ((ZMod.intCast_eq_intCast_iff_dvd_sub (B i j) (A i j) N).2 this).symm
  · intro h i j
    rw [Matrix.sub_apply]
    exact (ZMod.intCast_eq_intCast_iff_dvd_sub (B i j) (A i j) N).1 (congrFun (congrFun h i) j).symm

theorem aux_sym_7878 (N : ℕ) (A : AuxNs196 g ℤ) : AuxNs1940 N A A := aux_sym_4059.2 rfl
theorem aux_lem_27892 {N : ℕ} {A B : AuxNs196 g ℤ} (h : AuxNs1940 N A B) : AuxNs1940 N B A := aux_sym_4059.2 (aux_sym_4059.1 h).symm
theorem aux_sym_10467 {N : ℕ} {A B C : AuxNs196 g ℤ} (h : AuxNs1940 N A B) (h' : AuxNs1940 N B C) : AuxNs1940 N A C :=
  aux_sym_4059.2 ((aux_sym_4059.1 h).trans (aux_sym_4059.1 h'))
theorem aux_sym_7137 {N N' : ℕ} {A B : AuxNs196 g ℤ} (d : N ∣ N') (h : AuxNs1940 N' A B) : AuxNs1940 N A B :=
  fun i j => (Int.natCast_dvd_natCast.2 d).trans (h i j)
theorem aux_sym_10034 {N : ℕ} {A B C D : AuxNs196 g ℤ} (h : AuxNs1940 N A B) (h' : AuxNs1940 N C D) : AuxNs1940 N (A * C) (B * D) := by
  rw [aux_sym_4059] at *; rw [map_mul, map_mul, h, h']

theorem aux_sym_2869 (A B : AuxNs196 g ℤ) : aux_sym_345 (A * B) = aux_sym_345 A * aux_sym_345 B := Matrix.map_mul (f := Int.castRingHom ℚ)
theorem aux_eq_lem_9282 : aux_sym_345 (1 : AuxNs196 g ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem aux_eq_lem_5993 (A : AuxNs196 g ℤ) : aux_sym_345 (-A) = -aux_sym_345 A := by ext i j; simp [aux_sym_345]
theorem aux_eq_lem_14113 (γ : aux_sym_5458 g) : γ.1 * (γ⁻¹).1 = 1 := congrArg Subtype.val (mul_inv_cancel γ)
theorem aux_eq_lem_1484 (γ : aux_sym_5458 g) : (γ⁻¹).1 * γ.1 = 1 := congrArg Subtype.val (inv_mul_cancel γ)
theorem aux_eq_lem_16242 (γ : aux_sym_5458 g) : (aux_sym_345 γ.1)⁻¹ = aux_sym_345 (γ⁻¹).1 :=
  Matrix.inv_eq_right_inv (by rw [← aux_sym_2869, aux_eq_lem_14113, aux_eq_lem_9282])

section
variable (h2 : AuxNs459)
include h2
theorem aux_sym_4863 (γ : AuxNs196 g ℤ) : aux_sym_47 γ = complexDef_601 (aux_sym_345 γ) := funext fun τ => (h2 g).1 γ τ
theorem aux_sym_9938 (γ : aux_sym_5458 g) {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) : aux_sym_47 γ.1 τ ∈ aux_sym_5808 g := by
  rw [aux_sym_4863 h2]; exact (((h2 g).2.2.2 _ ((h2 g).2.1 γ).1).2 τ h).1
theorem aux_sym_10662 (δ γ : aux_sym_5458 g) {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) : aux_sym_47 (δ * γ).1 τ = aux_sym_47 δ.1 (aux_sym_47 γ.1 τ) := by
  simp only [aux_sym_4863 h2]
  have : aux_sym_345 (δ * γ).1 = aux_sym_345 δ.1 * aux_sym_345 γ.1 := aux_sym_2869 _ _
  rw [this]
  exact (((h2 g).2.2.2 _ ((h2 g).2.1 γ).1).2 τ h).2.2 _ ((h2 g).2.1 δ).1
theorem aux_sym_324 (τ : aux_sym_3628 g) : aux_sym_47 (1 : aux_sym_5458 g).1 τ = τ := by
  rw [aux_sym_4863 h2]
  have : aux_sym_345 (1 : aux_sym_5458 g).1 = 1 := aux_eq_lem_9282
  rw [this]; exact ((h2 g).2.2.1 τ).1
theorem aux_eq_lem_2164 (γ : aux_sym_5458 g) {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) : aux_sym_47 (γ⁻¹).1 (aux_sym_47 γ.1 τ) = τ := by
  rw [← aux_sym_10662 h2 _ _ h, inv_mul_cancel, aux_sym_324 h2]
theorem aux_sym_3653 (γ : aux_sym_5458 g) {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) : aux_sym_47 γ.1 (aux_sym_47 (γ⁻¹).1 τ) = τ := by
  rw [← aux_sym_10662 h2 _ _ h, mul_inv_cancel, aux_sym_324 h2]
theorem aux_eq_lem_12459 {K : ℕ} (ε : aux_sym_5458 g) (h : AuxNs1940 K ε.1 1 ∨ AuxNs1940 K ε.1 (-1)) :
    ∃ ε' : aux_sym_5458 g, AuxNs1940 K ε'.1 1 ∧ ∀ τ ∈ aux_sym_5808 g, aux_sym_47 ε'.1 τ = aux_sym_47 ε.1 τ := by
  rcases h with h | h
  · exact ⟨ε, h, fun _ _ => rfl⟩
  · let m : aux_sym_5458 g := ⟨-1, SymplecticGroup.neg_mem (Submonoid.one_mem _)⟩
    refine ⟨m * ε, ?_, fun τ hτ => ?_⟩
    · have := aux_sym_10034 (aux_sym_7878 K (-1 : AuxNs196 g ℤ)) h
      rw [neg_mul_neg, one_mul] at this
      exact this
    · rw [aux_sym_10662 h2 _ _ hτ, aux_sym_4863 h2 m.1]
      have : aux_sym_345 m.1 = -1 := by rw [← aux_eq_lem_9282, ← aux_eq_lem_5993]
      rw [this]; exact ((h2 g).2.2.1 _).2
theorem aux_eq_lem_5628 (δ γ : aux_sym_5458 g) {X : Set (aux_sym_3628 g)} (h : X ⊆ aux_sym_5808 g) :
    aux_sym_47 (δ * γ).1 '' X = aux_sym_47 δ.1 '' (aux_sym_47 γ.1 '' X) := by
  rw [Set.image_image]; exact Set.image_congr fun τ hτ => aux_sym_10662 h2 _ _ (h hτ)
theorem aux_eq_lem_16298 (X : Set (aux_sym_3628 g)) : aux_sym_47 (1 : aux_sym_5458 g).1 '' X = X := by
  rw [Set.image_congr fun τ _ => aux_sym_324 h2 τ, Set.image_id']
theorem aux_subset_lem_140 (γ : aux_sym_5458 g) {X : Set (aux_sym_3628 g)} (h : X ⊆ aux_sym_5808 g) : aux_sym_47 γ.1 '' X ⊆ aux_sym_5808 g := by
  rintro _ ⟨τ, hτ, rfl⟩; exact aux_sym_9938 h2 γ (h hτ)
theorem aux_eq_lem_12731 {γ : aux_sym_5458 g} {X Y : Set (aux_sym_3628 g)} (h : X ⊆ aux_sym_5808 g) (e : aux_sym_47 γ.1 '' X = Y) :
    aux_sym_47 (γ⁻¹).1 '' Y = X := by
  rw [← e, ← aux_eq_lem_5628 h2 _ _ h, inv_mul_cancel, aux_eq_lem_16298 h2]
theorem subset_of_subgroup_lem_4 (Γ : Subgroup (aux_sym_5458 g)) (X : Set (aux_sym_3628 g)) : X ⊆ aux_sym_1032 Γ X :=
  fun τ h => ⟨1, Γ.one_mem, τ, h, (aux_sym_324 h2 τ).symm⟩
theorem aux_eq_lem_8051 {Γ : Subgroup (aux_sym_5458 g)} {γ : aux_sym_5458 g} (hγ : γ ∈ Γ) {X : Set (aux_sym_3628 g)} (h : X ⊆ aux_sym_5808 g) :
    aux_sym_1032 Γ (aux_sym_47 γ.1 '' X) = aux_sym_1032 Γ X := by
  ext τ; constructor
  · rintro ⟨δ, hδ, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨δ * γ, Γ.mul_mem hδ hγ, y, hy, (aux_sym_10662 h2 _ _ (h hy)).symm⟩
  · rintro ⟨δ, hδ, y, hy, rfl⟩
    refine ⟨δ * γ⁻¹, Γ.mul_mem hδ (Γ.inv_mem hγ), _, ⟨y, hy, rfl⟩, ?_⟩
    rw [← aux_sym_10662 h2 _ _ (h hy), inv_mul_cancel_right]
theorem aux_eq_lem_14989 (Γ : Subgroup (aux_sym_5458 g)) (hΓ : Γ.FiniteIndex) {X : Set (aux_sym_3628 g)} (h : X ⊆ aux_sym_5808 g) :
    {Z | ∃ γ : aux_sym_5458 g, Z = aux_sym_1032 Γ (aux_sym_47 γ.1 '' X)}.Finite := by
  refine (Set.finite_range fun q : aux_sym_5458 g ⧸ Γ => aux_sym_1032 Γ (aux_sym_47 (q.out⁻¹).1 '' X)).subset ?_
  rintro _ ⟨γ, rfl⟩
  obtain ⟨δ, hδ⟩ := QuotientGroup.mk_out_eq_mul Γ γ⁻¹
  refine ⟨QuotientGroup.mk γ⁻¹, ?_⟩
  simp only [hδ, _root_.mul_inv_rev, inv_inv]
  rw [aux_eq_lem_5628 h2 _ _ h, aux_eq_lem_8051 h2 (Γ.inv_mem δ.2) (aux_subset_lem_140 h2 γ h)]
theorem move (h12 : aux_sym_11004) (γ : aux_sym_5458 g) (𝔩 : Lie g) : ∃ h_step_24355 : Lie g, aux_sym_8668 (aux_sym_345 γ.1) 𝔩 h_step_24355 ∧
    Module.finrank ℚ h_step_24355 = Module.finrank ℚ 𝔩 ∧ ∀ τ ∈ aux_sym_5808 g, (aux_sym_5787 𝔩 τ → aux_sym_5787 h_step_24355 (aux_sym_47 γ.1 τ)) ∧
      (AuxNs458 𝔩 τ → AuxNs458 h_step_24355 (aux_sym_47 γ.1 τ)) ∧ aux_sym_47 γ.1 '' aux_sym_179 𝔩 τ = aux_sym_179 h_step_24355 (aux_sym_47 γ.1 τ) ∧
      aux_sym_5355 h_step_24355 (aux_sym_47 γ.1 τ) = aux_sym_5355 𝔩 τ := by
  obtain ⟨a, -, c⟩ := h12 g _ ((h2 g).2.1 γ).1
  obtain ⟨h_step_24355, h⟩ := a 𝔩
  obtain ⟨c1, -, aux_sym_10146⟩ := c 𝔩 h_step_24355 h
  refine ⟨h_step_24355, h, c1, fun τ hτ => ?_⟩
  rw [aux_sym_4863 h2]
  exact ⟨(aux_sym_10146 τ hτ).1, (aux_sym_10146 τ hτ).2.1, (aux_sym_10146 τ hτ).2.2.2⟩
end

theorem aux_subset_lem_64 (Γ : Subgroup (aux_sym_5458 g)) {X Y : Set (aux_sym_3628 g)} (h : X ⊆ Y) : aux_sym_1032 Γ X ⊆ aux_sym_1032 Γ Y := by
  rintro _ ⟨γ, hγ, y, hy, rfl⟩; exact ⟨γ, hγ, y, h hy, rfl⟩
theorem aux_subset_lem_81 (𝔩 : Lie g) (τ : aux_sym_3628 g) : aux_sym_179 𝔩 τ ⊆ aux_sym_5808 g := fun _ h => h.1

theorem of_ring_hom_complex_lem_66 (h4 : ringHomComplexDef_24) {ρ : ℂ ≃+* ℂ} {a b : aux_sym_3628 g} {u : ℕ → AuxNs196 g ℤ} (m : AuxNs1714 ρ a b u) (δ : aux_sym_5458 g)
    (h : AuxNs1940 4 δ.1 1 ∨ AuxNs1940 4 δ.1 (-1)) : AuxNs1714 ρ a (aux_sym_47 δ.1 b) fun N => δ.1 * u N :=
  (h4 g).1 ρ (RingEquiv.refl ℂ) a b _ u _ m ((h4 g).2 δ b m.tgt h)
theorem of_ring_hom_complex_lem_80 (h4 : ringHomComplexDef_24) {ρ : ℂ ≃+* ℂ} {a b : aux_sym_3628 g} {u : ℕ → AuxNs196 g ℤ} (ha : a ∈ aux_sym_5808 g) (δ : aux_sym_5458 g)
    (h : AuxNs1940 4 δ.1 1 ∨ AuxNs1940 4 δ.1 (-1)) (m : AuxNs1714 ρ (aux_sym_47 δ.1 a) b u) : AuxNs1714 ρ a b fun N => u N * δ.1 :=
  (h4 g).1 (RingEquiv.refl ℂ) ρ a _ b _ u ((h4 g).2 δ a ha h) m
theorem aux_lem_5228 {ρ : ℂ ≃+* ℂ} {a b x y : aux_sym_3628 g} {u : ℕ → AuxNs196 g ℤ} (m : AuxNs1714 ρ a b u) {N N' : ℕ} (h0 : 0 < N')
    (d : N ∣ N') (h : aux_sym_2561 ρ u N' x y) : aux_sym_2561 ρ u N x y := by
  obtain ⟨v, mv, c⟩ := h
  exact ⟨v, mv, aux_sym_10467 (mv.aux_sym_6375 N N' h0 d) (aux_sym_10467 (aux_sym_7137 d c) (aux_lem_27892 (m.aux_sym_6375 N N' h0 d)))⟩
theorem of_ring_hom_complex_lem_11 {ρ : ℂ ≃+* ℂ} {a b : aux_sym_3628 g} {u : ℕ → AuxNs196 g ℤ} (m : AuxNs1714 ρ a b u) (N : ℕ) : aux_sym_2561 ρ u N a b :=
  ⟨u, m, aux_sym_7878 _ _⟩

theorem of_finset_lem_242 {M : ℕ} {𝒯 : Finset (Finset (aux_sym_6119 g M))} (l : AuxNs5727 g M 𝒯) {γ : aux_sym_5458 g} (h : γ ∈ aux_sym_472 g M) :
    AuxNs1940 (2 * M) γ.1 1 ∨ AuxNs1940 (2 * M) γ.1 (-1) := by
  obtain ⟨-, -, c, c', η, -, -, -, -, -, b⟩ := l
  exact b.aux_sym_6874 γ h
theorem of_finset_lem_387 {M : ℕ} {𝒯 : Finset (Finset (aux_sym_6119 g M))} (l : AuxNs5727 g M 𝒯) {γ : aux_sym_5458 g} (h : γ ∈ aux_sym_472 g M) :
    AuxNs1940 4 γ.1 1 ∨ AuxNs1940 4 γ.1 (-1) :=
  (of_finset_lem_242 l h).imp (aux_sym_7137 (l.2.1.mul_left 2)) (aux_sym_7137 (l.2.1.mul_left 2))

theorem aux_sym_10126 {α : Type} {𝒳 : Set α} (f : 𝒳.Finite) (P : α → ℕ → Prop)
    (hP : ∀ Y n n', 0 < n' → n ∣ n' → P Y n' → P Y n) (h : ∀ n, 0 < n → ∃ Y ∈ 𝒳, P Y n) :
    ∃ Y ∈ 𝒳, ∀ n, 0 < n → P Y n := by
  by_contra hc
  have : ∀ Y, ∃ n, 0 < n ∧ (Y ∈ 𝒳 → ¬ P Y n) := fun Y => by
    by_contra h'
    push Not at h'
    exact hc ⟨Y, (h' 1 one_pos).1, fun n hn => (h' n hn).2⟩
  choose n hn using this
  have hp : 0 < ∏ Y ∈ f.toFinset, n Y := Finset.prod_pos fun Y _ => (hn Y).1
  obtain ⟨Y, hY, h_step_43370⟩ := h _ hp
  exact (hn Y).2 hY (hP Y _ _ hp (Finset.dvd_prod_of_mem n (f.mem_toFinset.2 hY)) h_step_43370)

theorem aux_lem_17943 (M : ℕ) : (fun _ => 1 : aux_sym_3628 g → ℂ) ∈ complexDef_327 M :=
  ⟨0, 1, isHomogeneous_one _ _, fun _ => trivial, by simp⟩
theorem aux_mem_lem_973 {M : ℕ} {f f' : aux_sym_3628 g → ℂ} (h : f ∈ complexDef_327 M) (h' : f' ∈ complexDef_327 M) :
    (fun τ => f τ * f' τ) ∈ complexDef_327 M := by
  obtain ⟨k, P, hP, -, rfl⟩ := h
  obtain ⟨k', P', hP', -, rfl⟩ := h'
  exact ⟨k + k', P * P', hP.mul hP', fun _ => trivial, by simp⟩
theorem aux_sym_7182 {𝓕 : Set (aux_sym_3628 g → ℂ)} {f : aux_sym_3628 g → ℂ} (h : f ∈ 𝓕) : aux_sym_223 𝓕 {τ ∈ aux_sym_5808 g | f τ = 0} :=
  ⟨{f}, Set.singleton_subset_iff.2 h, by simp⟩
theorem aux_subset_lem_201 {𝓕 : Set (aux_sym_3628 g → ℂ)} {W : Set (aux_sym_3628 g)} (h : aux_sym_223 𝓕 W) : W ⊆ aux_sym_5808 g := by
  obtain ⟨T, -, rfl⟩ := h; exact fun _ h => h.1

theorem mem_of_i_union_lem_5 {M : ℕ} {B : Set (aux_sym_3628 g)} (hB : B ⊆ aux_sym_5808 g) (ne : B.Nonempty)
    (aux_sym_4779 : ∀ f ∈ complexDef_327 M, ∀ f' ∈ complexDef_327 M, (∀ τ ∈ B, f τ * f' τ = 0) →
      (∀ τ ∈ B, f τ = 0) ∨ ∀ τ ∈ B, f' τ = 0) {𝒞 : Set (Set (aux_sym_3628 g))} (fin : 𝒞.Finite)
    (cl : ∀ Y ∈ 𝒞, aux_sym_223 (complexDef_327 M) Y) (aux_sym_5928 : B ⊆ ⋃₀ 𝒞) : ∃ Y ∈ 𝒞, B ⊆ Y := by
  by_contra hc
  have hc' : ∀ Y ∈ 𝒞, ¬ B ⊆ Y := fun Y hY h => hc ⟨Y, hY, h⟩
  have key : ∃ f ∈ complexDef_327 M, (∀ Y ∈ 𝒞, ∀ τ ∈ Y, f τ = 0) ∧ ¬ ∀ τ ∈ B, f τ = 0 := by
    clear aux_sym_5928 hc
    induction 𝒞, fin using Set.Finite.induction_on with
    | empty => exact ⟨_, aux_lem_17943 M, by simp, fun h => one_ne_zero (h _ ne.some_mem)⟩
    | @insert Y s _ _ ih =>
      obtain ⟨f, hf, aux_sym_1305, f1⟩ := ih (fun Z aux_sym_5944 => cl Z (Set.mem_insert_of_mem _ aux_sym_5944))
        (fun Z aux_sym_5944 => hc' Z (Set.mem_insert_of_mem _ aux_sym_5944))
      obtain ⟨T, hT, e⟩ := cl Y (Set.mem_insert _ _)
      have : ∃ f' ∈ T, ¬ ∀ τ ∈ B, f' τ = 0 := by
        by_contra h
        push Not at h
        exact hc' Y (Set.mem_insert _ _) fun τ hτ => e ▸ ⟨hB hτ, fun f' hf' => h f' hf' τ hτ⟩
      obtain ⟨f', hf', f2⟩ := this
      refine ⟨_, aux_mem_lem_973 hf (hT hf'), ?_, fun h => (aux_sym_4779 f hf f' (hT hf') h).elim f1 f2⟩
      rintro Z (rfl | aux_sym_5944) τ hτ
      · rw [e] at hτ; simp [hτ.2 f' hf']
      · simp [aux_sym_1305 Z aux_sym_5944 τ hτ]
  obtain ⟨f, -, aux_sym_1305, f1⟩ := key
  exact f1 fun τ hτ => let ⟨Y, hY, h⟩ := aux_sym_5928 hτ; aux_sym_1305 Y hY τ h

end aux_sym_918
end aux_sym_9078
