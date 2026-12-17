import Proofs.Matrix.MatrixDetSubmoduleDefs2
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_7288.G
open Matrix Complex aux_sym_9078 Filter Topology
open aux_sym_9078.aux_sym_5475 (aux_sym_2041 auxDef_13176)
open aux_sym_9078.aux_sym_6091 (aux_sym_5701 aux_sym_4569 AuxStruct302 auxDef_6169 aux_decl_677 aux_sym_7674 submoduleDef_133 aux_sym_4596 auxDef_6215 aux_sym_192 aux_sym_907 AuxNs457)
open aux_sym_9078.aux_sym_6091.G hiding aux_decl_215 aux_sym_216
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def AuxNs119 (g r : ℕ) : aux_sym_6975 (g + r) ⊕ aux_sym_6975 (g + r) ≃ aux_sym_6975 ((g + g) + (r + r)) :=
  (Equiv.sumSumSumComm _ _ _ _).trans ((aux_sym_6586 g r g r).sumCongr (aux_sym_6586 g r g r))
def aux_sym_1143 (s : Bool) (a : aux_sym_6975 (g + r)) : aux_sym_6975 ((g + g) + (r + r)) := AuxNs119 g r (cond s (.inr a) (.inl a))
section
variable {R : Type}
def aux_sym_6682 (s t : Bool) (Y : AuxNs196 ((g + g) + (r + r)) R) : AuxNs196 (g + r) R := Y.submatrix (aux_sym_1143 s) (aux_sym_1143 t)
def aux_sym_9087 (Y : Bool → Bool → AuxNs196 (g + r) R) : AuxNs196 ((g + g) + (r + r)) R :=
  reindex (AuxNs119 g r) (AuxNs119 g r) (fromBlocks (Y false false) (Y false true) (Y true false) (Y true true))
theorem aux_eq_lem_4757 (s t : Bool) (Y : Bool → Bool → AuxNs196 (g + r) R) : aux_sym_6682 s t (aux_sym_9087 Y) = Y s t := by
  ext a b; cases s <;> cases t <;> simp [aux_sym_6682, aux_sym_9087, aux_sym_1143]
theorem aux_eq_lem_9982 {Y Z : AuxNs196 ((g + g) + (r + r)) R} (h : ∀ s t, aux_sym_6682 s t Y = aux_sym_6682 s t Z) : Y = Z := by
  ext a b
  obtain ⟨a, rfl⟩ := (AuxNs119 g r).surjective a
  obtain ⟨b, rfl⟩ := (AuxNs119 g r).surjective b
  rcases a with a | a <;> rcases b with b | b
  exacts [congrFun (congrFun (h false false) a) b, congrFun (congrFun (h false true) a) b,
    congrFun (congrFun (h true false) a) b, congrFun (congrFun (h true true) a) b]
variable [CommRing R]
def aux_decl_170 (A : Bool → AuxNs196 (g + r) R) : AuxNs196 ((g + g) + (r + r)) R := aux_sym_5776 (A false) (A true)
theorem aux_eq_lem_1508 (s t : Bool) (A : Bool → AuxNs196 (g + r) R) : aux_sym_6682 s t (aux_decl_170 A) = if s = t then A s else 0 :=
  aux_eq_lem_4757 s t fun s t => if s = t then A s else 0
theorem aux_eq_lem_12757 (s t : Bool) (Y Z : AuxNs196 ((g + g) + (r + r)) R) :
    aux_sym_6682 s t (Y * Z) = aux_sym_6682 s false Y * aux_sym_6682 false t Z + aux_sym_6682 s true Y * aux_sym_6682 true t Z := by
  ext a b
  simp only [aux_sym_6682, submatrix_apply, Matrix.add_apply, Matrix.mul_apply]
  rw [← (AuxNs119 g r).sum_comp, Fintype.sum_sum_type]; rfl
theorem aux_eq_lem_13399 (s t : Bool) (A : Bool → AuxNs196 (g + r) R) (Y) : aux_sym_6682 s t (aux_decl_170 A * Y) = A s * aux_sym_6682 s t Y := by
  rw [aux_eq_lem_12757, aux_eq_lem_1508, aux_eq_lem_1508]; cases s <;> simp
theorem aux_eq_lem_11354 (s t : Bool) (A : Bool → AuxNs196 (g + r) R) (Y) : aux_sym_6682 s t (Y * aux_decl_170 A) = aux_sym_6682 s t Y * A t := by
  rw [aux_eq_lem_12757, aux_eq_lem_1508, aux_eq_lem_1508]; cases t <;> simp
def linearMapDef_38 (s t : Bool) : AuxNs196 ((g + g) + (r + r)) R →ₗ[R] AuxNs196 (g + r) R := ⟨⟨aux_sym_6682 s t, fun _ _ => rfl⟩, fun _ _ => rfl⟩
theorem aux_eq_lem_6907 (s t : Bool) (Y Z : AuxNs196 ((g + g) + (r + r)) R) : aux_sym_6682 s t (Y - Z) = aux_sym_6682 s t Y - aux_sym_6682 s t Z := rfl
theorem aux_eq_lem_14594 (s t : Bool) (Y Z : AuxNs196 ((g + g) + (r + r)) R) : aux_sym_6682 s t (Y + Z) = aux_sym_6682 s t Y + aux_sym_6682 s t Z := rfl
theorem aux_eq_lem_8540 (s t : Bool) (c : R) (Y : AuxNs196 ((g + g) + (r + r)) R) : aux_sym_6682 s t (c • Y) = c • aux_sym_6682 s t Y := rfl
theorem aux_lem_7538 {S : Type} [CommRing S] (f : R → S) (h : f 0 = 0) (A : Bool → AuxNs196 (g + r) R) :
    (aux_decl_170 A).map f = aux_decl_170 fun j => (A j).map f := aux_eq_lem_9982 fun s t => by
  change (aux_sym_6682 s t (aux_decl_170 A)).map f = _
  rw [aux_eq_lem_1508, aux_eq_lem_1508]; split_ifs
  · rfl
  · exact Matrix.map_zero f h
theorem aux_eq_lem_4644 : J (Fin ((g + g) + (r + r))) R = aux_decl_170 fun _ => J (Fin (g + r)) R := aux_eq_lem_9982 fun s t => by
  rw [aux_eq_lem_1508]
  ext (a | a) (b | b) <;> cases s <;> cases t <;> simp [aux_sym_6682, aux_sym_1143, AuxNs119, J, one_apply]
theorem aux_eq_lem_14445 : aux_sym_154 (g + g) (r + r) R = aux_decl_170 fun _ => aux_sym_154 g r R := aux_eq_lem_9982 fun s t => by
  have h1 : ∀ a, aux_sym_4684 (g + g) (r + r) R (aux_sym_6586 g r g r (.inl a)) = aux_sym_4684 g r R a := fun a => by
    induction a using Fin.addCases <;> simp [aux_sym_6586, aux_sym_4684]
  have h2 : ∀ a, aux_sym_4684 (g + g) (r + r) R (aux_sym_6586 g r g r (.inr a)) = aux_sym_4684 g r R a := fun a => by
    induction a using Fin.addCases <;> simp [aux_sym_6586, aux_sym_4684]
  rw [aux_eq_lem_1508]
  ext (a | a) (b | b) <;> cases s <;> cases t <;> simp [aux_sym_6682, aux_sym_1143, AuxNs119, aux_sym_154, diagonal_apply, h1, h2]
theorem aux_iff_lem_1244 {c : R} {Y : AuxNs196 ((g + g) + (r + r)) R} : aux_sym_7290 c Y ↔ ∀ s t,
    (aux_sym_6682 t s Y)ᵀ * J (Fin (g + r)) R + J (Fin (g + r)) R * aux_sym_6682 s t Y = 0 ∧
      aux_sym_6682 s t Y * aux_sym_154 g r R = c • if s = t then aux_sym_154 g r R else 0 := by
  have e1 : ∀ s t, aux_sym_6682 s t (Yᵀ * J _ R + J _ R * Y) = (aux_sym_6682 t s Y)ᵀ * J (Fin (g + r)) R + J (Fin (g + r)) R * aux_sym_6682 s t Y :=
    fun s t => by rw [aux_eq_lem_4644, aux_eq_lem_14594, aux_eq_lem_13399, aux_eq_lem_11354]; rfl
  have e2 : ∀ s t, aux_sym_6682 s t (Y * aux_sym_154 _ _ R) = aux_sym_6682 s t Y * aux_sym_154 g r R := fun s t => by rw [aux_eq_lem_14445, aux_eq_lem_11354]
  have aux_sym_7858 : ∀ s t, aux_sym_6682 s t (c • aux_sym_154 (g + g) (r + r) R) = c • if s = t then aux_sym_154 g r R else 0 := fun s t => by
    rw [aux_eq_lem_14445, aux_eq_lem_8540, aux_eq_lem_1508]
  exact ⟨fun h s t => ⟨by rw [← e1, h.1]; rfl, by rw [← e2, h.2, aux_sym_7858]⟩,
    fun h => ⟨aux_eq_lem_9982 fun s t => by rw [e1, (h s t).1]; rfl, aux_eq_lem_9982 fun s t => by rw [e2, aux_sym_7858, (h s t).2]⟩⟩
theorem aux_lem_14277 {c : R} {A : Bool → AuxNs196 (g + r) R} (h : ∀ j, aux_sym_7290 c (A j)) : aux_sym_7290 c (aux_decl_170 A) := aux_iff_lem_1244.2 fun s t => by
  by_cases e : s = t
  · subst e; simp only [aux_eq_lem_1508, if_true]; exact h s
  · simp [aux_eq_lem_1508, e, Ne.symm e]
theorem aux_sym_7290.aux_sym_6682 {c : R} {Y : AuxNs196 ((g + g) + (r + r)) R} (h : aux_sym_7290 c Y) (s : Bool) : aux_sym_7290 c (aux_sym_6682 s s Y) := by
  have := aux_iff_lem_1244.1 h s s
  rwa [if_pos rfl] at this
theorem aux_lem_26367 : aux_sym_7290 (-1 : R) (pp g r R - aux_sym_154 g r R) :=
  ⟨by rw [aux_sym_2941, transpose_sub, aux_eq_lem_1008, aux_eq_lem_10071, mul_sub, aux_eq_lem_6661, aux_eq_lem_1926]; noncomm_ring, by rw [sub_mul, aux_eq_zero_lem_802, aux_eq_lem_6358]; simp⟩
end
theorem aux_sym_2504.aux_eq_lem_12623 (F : aux_sym_2504) {T : Bool → aux_sym_3628 (g + r)} (h : ∀ j, T j ∈ aux_sym_10858 g r) :
    aux_sym_2836 (T false) (T true) ∈ aux_sym_10858 (g + g) (r + r) ∧ aux_sym_8744 (aux_sym_2836 (T false) (T true)) = aux_decl_170 fun j => aux_sym_8744 (T j) :=
  have k := (F.aux_sym_629 g r g r).1 (T false) (T true)
  ⟨k.1.2 ⟨h _, h _⟩, k.2.2 (k.1.2 ⟨h _, h _⟩)⟩
section
variable {G : Type} [Group G] {ρ : Bool → G →* aux_sym_5458 (g + r)} {π : Bool → G →* aux_sym_5458 g} {𝒯 : Set (Bool → aux_sym_3628 (g + r))}
theorem aux_sym_2404 (F : aux_sym_2504) (M : ComplexSumStruct ρ π 𝒯) {T T'} (h : T ∈ 𝒯) (h' : T' ∈ 𝒯) : ∃ (n : ℕ) (c : Fin n → ℂ) (γ : Fin n → G),
    ∀ Y, auxDef_2505 Y → ∀ s t, (aux_sym_8744 (T s) - aux_sym_8744 (T' s)) * aux_sym_3549 ℂ (aux_sym_6682 s t Y) - aux_sym_3549 ℂ (aux_sym_6682 s t Y) * (aux_sym_8744 (T t) - aux_sym_8744 (T' t)) =
      ∑ i, c i • (aux_sym_2041 ℂ (ρ s (γ i)) * aux_sym_3549 ℂ (aux_sym_6682 s t Y) * aux_sym_2041 ℂ (ρ t (γ i))⁻¹ - aux_sym_3549 ℂ (aux_sym_6682 s t Y)) := by
  obtain ⟨n, c, γ, k⟩ := M.mon T h T' h'
  refine ⟨n, c, γ, fun Y hY s t => ?_⟩
  have := congrArg (linearMapDef_38 s t) (k Y hY)
  rw [map_sum, (F.aux_eq_lem_12623 (M.mem T h)).2, (F.aux_eq_lem_12623 (M.mem T' h')).2] at this
  refine .trans ?_ (this.trans (Finset.sum_congr rfl fun i _ => ?_))
  · change _ = aux_sym_6682 s t _
    simp only [sub_mul, mul_sub, aux_eq_lem_6907, aux_eq_lem_13399, aux_eq_lem_11354]; rfl
  · change c i • aux_sym_3549 ℂ (aux_sym_6682 s t ((aux_decl_170 fun j => (ρ j (γ i)).1).map (Int.cast : ℤ → ℚ) * Y *
      (aux_decl_170 fun j => ((ρ j (γ i))⁻¹).1).map (Int.cast : ℤ → ℚ) - Y)) = _
    rw [aux_lem_7538 _ Int.cast_zero, aux_lem_7538 _ Int.cast_zero, aux_eq_lem_6907, aux_eq_lem_11354, aux_eq_lem_13399, eq_of_matrix_lem_234, aux_sym_9370, aux_sym_9370,
      ← aux_eq_lem_8148 (K := ℂ), ← aux_eq_lem_8148 (K := ℂ)]
    rfl

theorem aux_lem_22895 (F : aux_sym_2504) (M : ComplexSumStruct ρ π 𝒯) {𝔲 : Sub r} (u : aux_sym_9860 𝔲) {s} (hs : s ∈ 𝒯) :
    ∀ T ∈ 𝒯, aux_sym_2832.aux_sym_5787 (auxDef_9545 (ρ true) (aux_sym_10014 𝔲 (s true))) (T true) := fun T hT => by
  have le : auxDef_9545 (ρ true) (aux_sym_10014 𝔲 (s true)) ≤ aux_sym_10014 𝔲 (s true) := fun A h => by
    have := h 1
    rwa [map_one, aux_sym_10022] at this
  have st : ∀ γ, ∀ A ∈ auxDef_9545 (ρ true) (aux_sym_10014 𝔲 (s true)), auxDef_13176 ℚ (ρ true γ) A ∈ auxDef_9545 (ρ true) (aux_sym_10014 𝔲 (s true)) :=
    fun γ A h δ => by rw [← aux_sym_2938, ← map_mul]; exact h _
  have aux_sym_5336 : ∀ T ∈ 𝒯, ∀ A ∈ auxDef_9545 (ρ true) (aux_sym_10014 𝔲 (s true)), (aux_sym_8744 (T true) - aux_sym_8744 (s true)) * aux_sym_3549 ℂ A -
      aux_sym_3549 ℂ A * (aux_sym_8744 (T true) - aux_sym_8744 (s true)) ∈ aux_sym_2832.aux_sym_13 (auxDef_9545 (ρ true) (aux_sym_10014 𝔲 (s true))) := fun T hT A hA => by
    obtain ⟨n, c, γ, k⟩ := aux_sym_2404 F M hT hs
    obtain ⟨d, hd⟩ := aux_iff_lem_698.1 (aux_lem_25848.1 (le hA)).2
    have := k (aux_decl_170 fun _ => A) (aux_iff_lem_698.2 ⟨d, aux_lem_14277 fun _ => hd⟩) true true
    rw [aux_eq_lem_1508, if_pos rfl] at this
    rw [this]
    refine sum_mem fun i _ => Submodule.smul_mem _ _ (sub_mem ?_ (aux_sym_4536 hA))
    have := aux_sym_4536 (st (γ i) A hA)
    rwa [aux_eq_lem_13567] at this
  refine ⟨M.mem T hT _, fun A hA => (aux_lem_25848.1 (le hA)).2, fun A hA => ?_⟩
  have aux_sym_5555 : aux_sym_8744 (s true) * aux_sym_3549 ℂ A - aux_sym_3549 ℂ A * aux_sym_8744 (s true) ∈ aux_sym_2832.aux_sym_13 (auxDef_9545 (ρ true) (aux_sym_10014 𝔲 (s true))) :=
    complex_iff_lem_91.2 fun l γ => by
      rw [← eq_of_linear_map_lem_44]
      refine complex_iff_lem_91.1 ?_ l
      rw [aux_eq_lem_1212, ← aux_eq_lem_13567, ← (F.aux_sym_3423 (M.mem s hs _) (M.aux_sym_5410 true γ).1).2]
      convert add_mem (aux_lem_4604 le (aux_sym_5336 _ (M.aux_sym_472 γ s hs) _ (st γ A hA)))
        ((F.aux_sym_9307 (F.aux_lem_18207 (M.mem s hs _) u)).2.2 _ (hA γ)) using 1
      change _ = _ + (_ * aux_sym_3549 ℂ _ - aux_sym_3549 ℂ _ * _)
      noncomm_ring
  convert add_mem (aux_sym_5336 T hT A hA) aux_sym_5555 using 1
  change _ * aux_sym_3549 ℂ _ - aux_sym_3549 ℂ _ * _ = _
  noncomm_ring
end
theorem aux_sym_3150 (F : aux_sym_2504) : auxDef_10840 := fun _ _ _ _ ρ _ _ 𝔲 M u s hs => ⟨auxDef_9545 (ρ true) (aux_sym_10014 𝔲 (s true)), fun _ => Iff.rfl,
  aux_lem_22895 F M u hs, fun _ hT => F.aux_subset_lem_193 (M.mem s hs _) u ⟨hT.1, aux_lem_4604 (fun A h => by
    have := h 1
    rwa [map_one, aux_sym_10022] at this) hT.2⟩, fun _ => F.aux_mem_lem_2343 (M.mem s hs _) u⟩

section
variable {A : Type} [Ring A] [Algebra ℂ A] {p q : A} (pp : p * p = p) (qq : q * q = q) (aux_sym_9366 : p * q = 0) (qp : q * p = 0)
theorem aux_lem_29706 {a b c : A} (h : a * b = c) (z : A) : a * (b * z) = c * z := by rw [← mul_assoc, h]
include pp qq aux_sym_9366 qp
theorem sum_eq_of_complex_lem_17 {u D₁ D₂ : A} {c : ℂ} (aux_sym_1952 : u * q = c • q) (pu : p * u = -(c • p)) (hu : u = u * p + q * u - q * u * p)
    (d₁ : D₁ * q = 0 ∧ p * D₁ = 0) (d₂ : D₂ * q = 0 ∧ p * D₂ = 0) {n : ℕ} (μ : Fin n → ℂ) (a a' b b' : Fin n → A)
    (h : ∀ i, (a i * q = q ∧ p * a i = p) ∧ (a' i * q = q ∧ p * a' i = p) ∧ (b i * q = q ∧ p * b i = p) ∧
      b' i * q = q ∧ p * b' i = p)
    (h_step_11541 : D₁ * (p - q) - (p - q) * D₁ = ∑ i, μ i • (a i * (p - q) * a' i - (p - q)))
    (h_step_11716 : D₂ * (p - q) - (p - q) * D₂ = ∑ i, μ i • (b i * (p - q) * b' i - (p - q)))
    (h21 : D₂ * (1 - p - q) - (1 - p - q) * D₁ = ∑ i, μ i • (b i * (1 - p - q) * a' i - (1 - p - q)))
    (h12 : D₁ * (p + q - 1) - (p + q - 1) * D₂ = ∑ i, μ i • (a i * (p + q - 1) * b' i - (p + q - 1))) :
    (D₂ - D₁) * u - u * (D₂ - D₁) = ∑ i, μ i • (b i * a' i * u * (a i * b' i) - u) := by
  have e1 : (D₂ - D₁) * (u * p + q * u - q * u * p) - (u * p + q * u - q * u * p) * (D₂ - D₁) =
      (D₂ * (1 - p - q) - (1 - p - q) * D₁) * (u * p) - q * u * (D₁ * (p + q - 1) - (p + q - 1) * D₂)
      - c • (D₂ * (p - q) - (p - q) * D₂) - c • (D₁ * (p - q) - (p - q) * D₁)
      + q * u * (D₁ * (p - q) - (p - q) * D₁) - (D₁ * (p - q) - (p - q) * D₁) * (u * p) := by
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, mul_one, one_mul, pp, qq, aux_sym_9366, qp, aux_sym_1952, pu, aux_lem_29706 pp, aux_lem_29706 qq,
      aux_lem_29706 aux_sym_9366, aux_lem_29706 qp, aux_lem_29706 aux_sym_1952, aux_lem_29706 pu, d₁.1, d₁.2, d₂.1, d₂.2, aux_lem_29706 d₁.1, aux_lem_29706 d₁.2, aux_lem_29706 d₂.1, aux_lem_29706 d₂.2, mul_zero,
      zero_mul, mul_neg, neg_mul, smul_mul_assoc, mul_smul_comm]
    module
  rw [← hu, h_step_11541, h_step_11716, h21, h12] at e1
  rw [e1]
  simp only [Finset.sum_mul, Finset.mul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨⟨a1, a2⟩, ⟨a3, aux_sym_6438⟩, ⟨aux_sym_6135, aux_sym_1912⟩, a7, aux_sym_10581⟩ := h i
  conv_rhs => rw [hu]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, mul_one, one_mul, pp, qq, aux_sym_9366, qp, aux_sym_1952, pu, aux_lem_29706 pp, aux_lem_29706 qq,
    aux_lem_29706 aux_sym_9366, aux_lem_29706 qp, aux_lem_29706 aux_sym_1952, aux_lem_29706 pu, a1, a2, a3, aux_sym_6438, aux_sym_6135, aux_sym_1912, a7, aux_sym_10581, aux_lem_29706 a1, aux_lem_29706 a2, aux_lem_29706 a3, aux_lem_29706 aux_sym_6438, aux_lem_29706 aux_sym_6135, aux_lem_29706 aux_sym_1912,
    aux_lem_29706 a7, aux_lem_29706 aux_sym_10581, mul_zero, zero_mul, mul_neg, neg_mul, smul_mul_assoc, mul_smul_comm]
  module
theorem complex_eq_lem_99 {y w : A} (h_step_37182 : y * q = 0) (aux_sym_10818 : p * y = 0) (hy : y = y * p + q * y - q * y * p) (aux_sym_7043 : w * q = -q)
    (aux_sym_9569 : p * w = p) (hw : w = w * p + q * w - q * w * p) :
    (2 : ℂ) • y = (3 : ℂ) • (y * w - w * y) - ((y * w - w * y) * w - w * (y * w - w * y)) := by
  rw [hy, hw]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_assoc, pp, qq, aux_sym_9366, qp, h_step_37182, aux_sym_10818, aux_sym_7043, aux_sym_9569, aux_lem_29706 pp, aux_lem_29706 qq,
    aux_lem_29706 aux_sym_9366, aux_lem_29706 qp, aux_lem_29706 h_step_37182, aux_lem_29706 aux_sym_10818, aux_lem_29706 aux_sym_7043, aux_lem_29706 aux_sym_9569, mul_zero, zero_mul, mul_neg, neg_mul]
  module
end
def linearMapDef_41 (R : Type) [CommRing R] : AuxNs196 (g + r) R →ₗ[R] AuxNs196 g R := ⟨⟨aux_sym_8626, fun _ _ => rfl⟩, fun _ _ => rfl⟩
theorem aux_lem_24740 {γ δ : aux_sym_5458 (g + r)} {γ₀ δ₀ : aux_sym_5458 g} (h : AuxNs3229 γ) (k : AuxNs3229 δ) (e : γ₀.1 = aux_sym_8626 γ.1) (f : δ₀.1 = aux_sym_8626 δ.1) :
    (γ₀ * δ₀).1 = aux_sym_8626 (γ * δ).1 := by
  have z : aux_sym_2041 ℤ δ = δ.1 := by ext; simp [aux_sym_2041]
  rw [Submonoid.coe_mul, Submonoid.coe_mul, e, f,
    aux_eq_lem_6043 (X := 1) (Y := 1) (by rw [aux_iff_lem_610.1 h, mul_one]) (by rw [← z, aux_eq_lem_10170 k, one_mul])]
theorem aux_mem_lem_1745 {𝔥 : Lie (g + r)} {w : AuxNs196 (g + r) ℚ} (hw : w ∈ 𝔥) (aux_sym_3055 : aux_sym_7290 (-1) w) (aux_sym_2416 : aux_sym_8626 w = 0) {y : AuxNs196 (g + r) ℂ}
    (aux_sym_2778 : aux_sym_7290 0 y) (y2 : aux_sym_8626 y = 0) (k : y * aux_sym_3549 ℂ w - aux_sym_3549 ℂ w * y ∈ aux_sym_2832.aux_sym_13 𝔥) : y ∈ aux_sym_2832.aux_sym_13 𝔥 := by
  have aux_sym_9490 := aux_sym_3055.aux_sym_3549 (K := ℂ)
  refine (Submodule.smul_mem_iff _ (two_ne_zero (α := ℂ))).1 ?_
  rw [complex_eq_lem_99 (aux_eq_lem_9013 g r ℂ) (aux_eq_lem_6358 g r ℂ) (aux_eq_zero_lem_802 g r ℂ) (aux_eq_zero_lem_595 g r ℂ) (by simpa using aux_sym_2778.2) (by simpa using aux_sym_2778.p) (aux_eq_lem_1906 aux_sym_2778 y2)
    (by simpa using aux_sym_9490.2) (by simpa using aux_sym_9490.p) (aux_eq_lem_1906 aux_sym_9490 (by change aux_sym_3549 ℂ (aux_sym_8626 w) = 0; rw [aux_sym_2416, matrix_eq_zero_lem_22]))]
  exact sub_mem (Submodule.smul_mem _ _ k) (aux_lem_9387 (fun _ a _ b => aux_sym_10238 a b) _ k _ (aux_sym_4536 hw))

theorem aux_sym_3635 (F : aux_sym_2504) : auxDef_11659 := fun g r G _ ρ π 𝒯 𝔲 b M u hb cl s hs aux_sym_4629 T hT => by
  have ms' := M.mem s hs true
  have hP := fun j γ => (M.aux_sym_5410 j γ).1
  have key : ∀ T' ∈ 𝒯, aux_sym_8744 (T true) - aux_sym_8744 (T' true) - (aux_sym_8744 (T false) - aux_sym_8744 (T' false)) ∈ aux_sym_2832.aux_sym_13 (aux_sym_10014 𝔲 (s true)) := by
    intro T' hT'
    have d : ∀ j, aux_sym_7290 0 (aux_sym_8744 (T j) - aux_sym_8744 (T' j)) := fun j => by
      simpa using (F.aux_lem_31698 (M.mem T hT j)).aux_sym_60 (F.aux_lem_31698 (M.mem T' hT' j))
    have x1 : aux_sym_7290 0 (aux_sym_8744 (T true) - aux_sym_8744 (T' true) - (aux_sym_8744 (T false) - aux_sym_8744 (T' false))) := by simpa using (d true).aux_sym_60 (d false)
    have aux_sym_9368 : aux_sym_8626 (aux_sym_8744 (T true) - aux_sym_8744 (T' true) - (aux_sym_8744 (T false) - aux_sym_8744 (T' false))) =
        aux_sym_267 (aux_sym_822 (aux_sym_358 (T true)) - aux_sym_822 (aux_sym_358 (T' true)) - (aux_sym_822 (aux_sym_358 (T false)) - aux_sym_822 (aux_sym_358 (T' false)))) := by
      simp only [aux_eq_lem_6739, eq_of_matrix_lem_208, F.aux_eq_lem_12134 (M.mem T hT _), F.aux_eq_lem_12134 (M.mem T' hT' _)]
    have s1 : ∀ y ∈ aux_sym_10014 𝔲 (s true), aux_sym_8626 y = 0 → (aux_sym_8744 (T true) - aux_sym_8744 (T' true) - (aux_sym_8744 (T false) - aux_sym_8744 (T' false))) * aux_sym_3549 ℂ y -
        aux_sym_3549 ℂ y * (aux_sym_8744 (T true) - aux_sym_8744 (T' true) - (aux_sym_8744 (T false) - aux_sym_8744 (T' false))) ∈ aux_sym_2832.aux_sym_13 (aux_sym_10014 𝔲 (s true)) := by
      intro y hy aux_sym_3129
      obtain ⟨c, hc⟩ := aux_iff_lem_698.1 (aux_lem_25848.1 hy).2
      obtain ⟨n, μ, γ, k⟩ := aux_sym_2404 F M hT hT'
      have aux_sym_5336 := k (aux_decl_170 fun _ => pp g r ℚ - aux_sym_154 g r ℚ) (aux_iff_lem_698.2 ⟨_, aux_lem_14277 fun _ => aux_lem_26367⟩)
      have aux_sym_5555 := k (aux_sym_9087 fun s t => cond s (cond t 0 (1 - pp g r ℚ - aux_sym_154 g r ℚ)) (cond t (pp g r ℚ + aux_sym_154 g r ℚ - 1) 0))
        (aux_iff_lem_698.2 ⟨0, aux_iff_lem_1244.2 fun s t => by
          cases s <;> cases t <;>
            simp [aux_eq_lem_4757, aux_eq_lem_1008, aux_eq_lem_10071, sub_mul, add_mul, mul_sub, mul_add, aux_eq_lem_6661, aux_eq_lem_1926, aux_eq_zero_lem_802, aux_eq_lem_6358] <;> abel⟩)
      have h_step_11541 := aux_sym_5336 false false
      have h_step_11716 := aux_sym_5336 true true
      have h21 := aux_sym_5555 true false
      have h12 := aux_sym_5555 false true
      simp only [aux_eq_lem_1508, aux_eq_lem_4757, if_true, cond_true, cond_false, eq_of_matrix_lem_234, eq_of_matrix_lem_646, matrix_eq_lem_314, aux_eq_lem_14472, aux_eq_lem_11479] at h_step_11541 h_step_11716 h21 h12
      have c' := hc.aux_sym_3549 (K := ℂ)
      rw [sum_eq_of_complex_lem_17 (aux_eq_lem_9013 g r ℂ) (aux_eq_lem_6358 g r ℂ) (aux_eq_zero_lem_802 g r ℂ) (aux_eq_zero_lem_595 g r ℂ) c'.2 c'.p
        (aux_eq_lem_1906 c' (by change aux_sym_3549 ℂ (aux_sym_8626 y) = 0; rw [aux_sym_3129, matrix_eq_zero_lem_22])) ⟨by simpa using (d false).2, by simpa using (d false).p⟩
        ⟨by simpa using (d true).2, by simpa using (d true).p⟩ μ _ _ _ _ (fun i => ⟨⟨aux_eq_lem_14449 (hP _ _), aux_eq_lem_10170 (hP _ _)⟩,
          ⟨aux_eq_lem_14449 (aux_lem_7420 (hP _ _)), aux_eq_lem_10170 (aux_lem_7420 (hP _ _))⟩, ⟨aux_eq_lem_14449 (hP _ _), aux_eq_lem_10170 (hP _ _)⟩,
          aux_eq_lem_14449 (aux_lem_7420 (hP _ _)), aux_eq_lem_10170 (aux_lem_7420 (hP _ _))⟩) h_step_11541 h_step_11716 h21 h12]
      refine sum_mem fun i _ => Submodule.smul_mem _ _ (sub_mem ?_ (aux_sym_4536 hy))
      have := (complex_iff_lem_11 (aux_sym_4629 (γ i)) _).1 (aux_sym_4536 hy)
      rwa [auxDef_13176, _root_.mul_inv_rev, inv_inv, aux_eq_lem_3513, aux_eq_lem_3513] at this
    have aux_sym_5270 := M.pure.key false true (aux_decl_638 (π true) (π false) Set.univ 1)
      (fun γ => mem_of_submonoid_lem_4 (Submonoid.subset_closure trivial)) _ ⟨T, hT, rfl⟩ _ ⟨T', hT', rfl⟩ _ (aux_mem_lem_1948 aux_mem_lem_1661)
    rw [aux_eq_lem_15978, aux_eq_lem_13019, mul_one, one_mul, ← aux_eq_lem_11355] at aux_sym_5270
    obtain ⟨w, aux_sym_6643, aux_sym_3055, aux_sym_2416⟩ := F.aux_lem_3931 ms'
    have hw : w ∈ aux_sym_10014 𝔲 (s true) := F.aux_le_lem_6824 ms' u ((le_sup_left : aux_sym_2832.aux_decl_364 _ ≤ aux_sym_2974 𝔲 _) aux_sym_6643)
    generalize aux_sym_8744 (T true) - aux_sym_8744 (T' true) - (aux_sym_8744 (T false) - aux_sym_8744 (T' false)) = x at *
    generalize aux_sym_822 (aux_sym_358 (T true)) - aux_sym_822 (aux_sym_358 (T' true)) - (aux_sym_822 (aux_sym_358 (T false)) - aux_sym_822 (aux_sym_358 (T' false))) = x₀ at *
    have aux_sym_7098 : ∀ A ∈ aux_sym_10014 𝔲 (s true), x * aux_sym_3549 ℂ A - aux_sym_3549 ℂ A * x ∈ aux_sym_2832.aux_sym_13 (aux_sym_10014 𝔲 (s true)) := fun A hA => by
      obtain ⟨c, hc⟩ := aux_iff_lem_698.1 (aux_lem_25848.1 hA).2
      have c' := hc.aux_sym_3549 (K := ℂ)
      have s2 : aux_sym_387 (aux_decl_677 x₀) (aux_sym_3549 ℝ (aux_sym_8626 A)) ∈ aux_sym_9204 ℝ ((aux_sym_10014 𝔲 (s true)).toSubmodule.map (linearMapDef_41 ℚ)) :=
        mem_of_submodule_linear_map_lem_4 ⟨⟨fun y => aux_sym_387 y (aux_sym_3549 ℝ (aux_sym_8626 A)), fun _ _ => aux_eq_lem_5425 _ _ _⟩, fun _ _ => aux_eq_lem_140 _ _ _⟩ _ (by
          rintro _ ⟨γ, -, rfl⟩
          change aux_sym_387 (Matrix.map (auxDef_6169 _ * 1 * auxDef_6169 _) _) _ ∈ _
          rw [mul_one, ← aux_eq_lem_740, aux_eq_lem_3244, ← aux_eq_lem_13567, ← aux_eq_lem_3118 hc (aux_sym_7901 (hP true γ) (aux_lem_7420 (hP false γ)))
            (aux_lem_24740 (hP _ _) (aux_lem_7420 (hP _ _)) (M.aux_sym_5410 _ _).2 (by simpa only [map_inv] using (M.aux_sym_5410 false γ⁻¹).2))]
          exact aux_sym_8489 ⟨_, (aux_iff_lem_2104 (aux_sym_4629 γ) A).1 hA, rfl⟩) _ aux_sym_5270
      rw [aux_eq_lem_14541, ← complex_of_matrix_lem_11, eq_of_matrix_lem_208, aux_lem_7235, aux_lem_7235, complex_eq_of_matrix_lem_76, ← aux_sym_9368] at s2
      obtain ⟨A', a1, a2⟩ : _ ∈ (aux_sym_2832.aux_sym_13 (aux_sym_10014 𝔲 (s true))).map (linearMapDef_41 ℂ) :=
        mem_of_matrix_submodule_lem_21 LinearMap.id _ (by rintro _ ⟨B, hB, rfl⟩; exact ⟨_, aux_sym_4536 hB, rfl⟩) _ s2
      obtain ⟨e, he⟩ := exists_of_complex_lem_5 (fun _ h => (aux_lem_25848.1 h).2) a1
      have a3 := add_mem a1 (Submodule.smul_mem _ e (aux_sym_4536 hw))
      have aux_sym_9490 := aux_sym_3055.aux_sym_3549 (K := ℂ)
      have := aux_mem_lem_1745 hw aux_sym_3055 aux_sym_2416 (y := x * aux_sym_3549 ℂ A - aux_sym_3549 ℂ A * x - (A' + e • aux_sym_3549 ℂ w))
        (by simpa using (x1.aux_sym_1028 c').aux_sym_60 (he.add (aux_sym_9490.smul e)))
        (by rw [aux_eq_lem_6739, aux_eq_lem_6739, aux_eq_lem_9509, aux_eq_lem_4232, aux_eq_lem_16476 x1 c', aux_eq_lem_16476 c' x1, show aux_sym_8626 A' = _ from a2,
              show aux_sym_8626 (aux_sym_3549 ℂ w) = aux_sym_3549 ℂ (aux_sym_8626 w) from rfl, aux_sym_2416, matrix_eq_zero_lem_22, smul_zero, add_zero]; exact sub_self _)
        (by
          have aux_sym_8407 := s1 _ (aux_sym_10238 hA hw) (by rw [aux_eq_lem_6739, aux_eq_lem_16476 hc aux_sym_3055, aux_eq_lem_16476 aux_sym_3055 hc, aux_sym_2416]; simp)
          have aux_sym_6691 := aux_lem_9387 (fun _ a _ b => aux_sym_10238 a b) _ (s1 w hw aux_sym_2416) _ (aux_sym_4536 hA)
          have aux_sym_5404 := aux_lem_9387 (fun _ a _ b => aux_sym_10238 a b) _ a3 _ (aux_sym_4536 hw)
          rw [eq_of_matrix_lem_234, aux_sym_9370, aux_sym_9370] at aux_sym_8407
          convert sub_mem (add_mem aux_sym_8407 aux_sym_6691) aux_sym_5404 using 1
          generalize A' + e • aux_sym_3549 ℂ w = B
          noncomm_ring)
      simpa using add_mem this a3
    exact complex_iff_lem_91.2 fun l => F.aux_mem_lem_2343 ms' u (aux_iff_lem_698.2 ⟨_, x1.aux_sym_2765 l⟩) (aux_iff_lem_2036.2 fun A hA => by
      have := complex_iff_lem_91.1 (aux_sym_7098 A hA) l
      rwa [eq_of_matrix_linear_map_lem_15, eq_of_linear_map_lem_84, eq_of_linear_map_lem_82] at this)
  have cc : ∀ j, ContinuousOn (fun τ : Bool → aux_sym_3628 (g + r) => aux_sym_8744 (τ j)) {τ | ∀ j, τ j ∈ aux_sym_10858 g r} := fun j =>
    F.continuous_lem_85.comp (continuous_apply j).continuousOn fun τ h => h j
  have := ((((continuousOn_const.sub (cc true)).sub (continuousOn_const.sub (cc false))) (fun _ => b)
    fun _ => hb).mono M.mem).mem_closure cl key
  rw [(aux_sym_2832.aux_sym_13 _).closed_of_finiteDimensional.closure_eq] at this
  simpa using this

end aux_sym_2832.aux_sym_7288.G
