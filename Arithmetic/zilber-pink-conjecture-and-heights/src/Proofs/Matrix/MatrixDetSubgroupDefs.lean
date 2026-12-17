import Proofs.Matrix.MatrixComplexFinset15

set_option autoImplicit false

noncomputable section
namespace aux_sym_2832.B
open Matrix Complex aux_sym_9078

variable {g r M : ℕ}

structure aux_sym_190 : Prop where
  aux_sym_1247 : AuxNs459
  a2 : aux_sym_10
  aux_sym_6329 : aux_sym_6087
  m1 : auxDef_11792
  aux_sym_1112 : auxDef_12460
  aux_sym_9946 : auxDef_13014
  aux_sym_3185 : auxDef_11251
  hf : auxDef_11671
  aux_sym_8407 : aux_sym_10729
  law : complexDef_571

theorem aux_sym_10057 {κ : Type} (x : κ → ℂ) : aux_sym_5591 x x := ⟨1, one_ne_zero, (one_smul _ _).symm⟩
theorem aux_lem_7253 {κ : Type} {x y : κ → ℂ} (h : aux_sym_5591 x y) : aux_sym_5591 y x :=
  let ⟨s, hs, e⟩ := h; ⟨s⁻¹, inv_ne_zero hs, by rw [e, inv_smul_smul₀ hs]⟩
theorem aux_lem_29024 {κ : Type} {x y z : κ → ℂ} (h : aux_sym_5591 x y) (h' : aux_sym_5591 y z) : aux_sym_5591 x z :=
  let ⟨s, hs, e⟩ := h; let ⟨t, ht, e'⟩ := h'; ⟨t * s, mul_ne_zero ht hs, by rw [e', e, smul_smul]⟩
theorem aux_lem_4512 (a : ℂ) (n : ℕ) : ex a ^ n = ex (n * a) := by rw [ex, ex, ← exp_nat_mul]; congr 1; ring

def aux_sym_1403 (o : aux_sym_6554 r) : Fin r → ℝ := aux_sym_3459 (aux_sym_6534 o)
def aux_sym_10135 (S : aux_sym_3628 r) (o : aux_sym_6554 r) : ℂ := aux_decl_24 (aux_sym_1403 o) ⬝ᵥ S *ᵥ aux_decl_24 (aux_sym_1403 o)
def aux_sym_92 (j : Fin r) : aux_sym_6554 r := some ⟨(j, j), le_rfl⟩

theorem aux_eq_lem_12489 {T : aux_sym_3628 (g + r)} (hT : T ∈ aux_sym_10858 g r) (o : aux_sym_6554 r) (c : aux_sym_6119 g M) :
    co M T (o, c) = aux_sym_347 M (aux_sym_358 T) (aux_sym_4028 T *ᵥ aux_sym_1403 o) c * ex (aux_sym_10135 (aux_sym_9323 T) o / 2) := by
  rw [aux_sym_2649 hT, aux_eq_lem_14355]; rfl

theorem aux_eq_lem_11963 (j : Fin r) : aux_sym_1403 (aux_sym_92 j) = Pi.single j 1 := by
  funext k; simp [aux_sym_1403, aux_sym_3459, aux_sym_6534, aux_sym_92, Pi.single_apply]

theorem aux_eq_lem_12207 (j : Fin r) : aux_decl_24 (aux_sym_1403 (aux_sym_92 j)) = Pi.single j 1 := by
  funext k; simp [aux_decl_24, aux_eq_lem_11963, Pi.single_apply, apply_ite]

theorem aux_eq_lem_11177 (S S' : aux_sym_3628 r) (o : aux_sym_6554 r) : aux_sym_10135 (S + S') o = aux_sym_10135 S o + aux_sym_10135 S' o := by
  rw [aux_sym_10135, add_mulVec, dotProduct_add]; rfl

theorem complex_eq_lem_369 (A : AuxNs4330 r ℝ) (o : aux_sym_6554 r) : aux_sym_10135 (aux_sym_267 A) o = ((aux_sym_1403 o ⬝ᵥ A *ᵥ aux_sym_1403 o : ℝ) : ℂ) := by
  rw [aux_eq_lem_6689, eq_of_matrix_lem_905]; rfl

theorem aux_sym_382 {D : aux_sym_3628 r} (hD : D.IsSymm) (i j : Fin r) :
    D i j = aux_sym_10135 D (aux_sym_92 i) ∨ ∃ o, 2 * D i j = aux_sym_10135 D o - aux_sym_10135 D (aux_sym_92 i) - aux_sym_10135 D (aux_sym_92 j) := by
  have h0 : ∀ i, aux_sym_10135 D (aux_sym_92 i) = D i i := fun i => by simp [aux_sym_10135, aux_eq_lem_12207]
  have h1 : ∀ i j (h : i < j), aux_sym_10135 D (some ⟨(i, j), h.le⟩) = D i i + D i j + (D j i + D j j) := fun i j h => by
    have : aux_decl_24 (aux_sym_1403 (some ⟨(i, j), h.le⟩)) = Pi.single i 1 + Pi.single j 1 := by
      funext k
      by_cases a : k = i
      · simp [aux_decl_24, aux_sym_1403, aux_sym_3459, aux_sym_6534, a, h.ne]
      · by_cases b : k = j
        · simp [aux_decl_24, aux_sym_1403, aux_sym_3459, aux_sym_6534, b, h.ne']
        · simp [aux_decl_24, aux_sym_1403, aux_sym_3459, aux_sym_6534, a, b]
    simp [aux_sym_10135, this, mulVec_add, add_dotProduct]
    ring
  rcases lt_trichotomy i j with h | rfl | h
  · exact .inr ⟨_, by rw [h1 i j h, h0, h0, hD.apply i j]; ring⟩
  · exact .inl (h0 i).symm
  · exact .inr ⟨_, by rw [h1 j i h, h0, h0, hD.apply i j]; ring⟩

theorem aux_eq_lem_14072 (γ : AuxNs196 g ℚ) (b : aux_sym_8656 g r ℚ) (c : AuxNs4330 r ℚ) (i : aux_sym_6975 g) (j : Fin r) :
    aux_sym_175 γ b c (aux_sym_7858 g r (.inl i)) (aux_sym_7858 g r (.inr (.inr j))) = b i j := by simp [aux_sym_175, aux_sym_7739]

theorem aux_eq_lem_13202 (γ : AuxNs196 g ℚ) (b : aux_sym_8656 g r ℚ) (c : AuxNs4330 r ℚ) (i j : Fin r) :
    aux_sym_175 γ b c (aux_sym_7858 g r (.inr (.inl i))) (aux_sym_7858 g r (.inr (.inr j))) = c i j - 2⁻¹ * (bᵀ * J (Fin g) ℚ * b) i j := by
  simp [aux_sym_175, aux_sym_7739]

namespace aux_sym_190
variable (X : aux_sym_190) {γ δ : aux_sym_5458 (g + r)} {γ₀ : aux_sym_5458 g} {b : aux_sym_8656 g r ℤ} {c : AuxNs4330 r ℚ} {T : aux_sym_3628 (g + r)}
include X

theorem aux_sym_9937 : AuxNs3229 (1 : aux_sym_5458 (g + r)) := let ⟨P, h⟩ := (X.aux_sym_1112 g r).2.1; (h _).1 P.one_mem
theorem aux_sym_7901 (h1 : AuxNs3229 γ) (h2 : AuxNs3229 δ) : AuxNs3229 (γ * δ) :=
  let ⟨P, h⟩ := (X.aux_sym_1112 g r).2.1; (h _).1 (P.mul_mem ((h _).2 h1) ((h _).2 h2))
theorem aux_lem_7420 (h1 : AuxNs3229 γ) : AuxNs3229 γ⁻¹ := let ⟨P, h⟩ := (X.aux_sym_1112 g r).2.1; (h _).1 (P.inv_mem ((h _).2 h1))

theorem aux_sym_9938 (h : AuxNs3229 γ) (hT : T ∈ aux_sym_10858 g r) : aux_sym_47 γ.1 T ∈ aux_sym_10858 g r := by
  rw [(X.aux_sym_1247 _).1]; exact ((X.aux_sym_3185 g r T hT).2.2.2 _ ((X.aux_sym_1112 g r).2.2.1 γ h).1).1

theorem aux_sym_10662 (h : AuxNs3229 γ) (h' : AuxNs3229 δ) (hT : T ∈ aux_sym_10858 g r) : aux_sym_47 (γ * δ).1 T = aux_sym_47 γ.1 (aux_sym_47 δ.1 T) := by
  have e : aux_sym_345 (γ * δ).1 = aux_sym_345 γ.1 * aux_sym_345 δ.1 := Matrix.map_mul (f := Int.castRingHom ℚ)
  rw [(X.aux_sym_1247 _).1, (X.aux_sym_1247 _).1, (X.aux_sym_1247 _).1, e]
  exact ((X.aux_sym_3185 g r T hT).2.2.2 _ ((X.aux_sym_1112 g r).2.2.1 δ h').1).2.2 _ ((X.aux_sym_1112 g r).2.2.1 γ h).1

theorem aux_sym_324 (T : aux_sym_3628 (g + r)) : aux_sym_47 (1 : aux_sym_5458 (g + r)).1 T = T := by
  have e : aux_sym_345 (1 : aux_sym_5458 (g + r)).1 = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  rw [(X.aux_sym_1247 _).1, e]; exact ((X.aux_sym_1247 _).2.2.1 T).1

theorem aux_mem_lem_1805 (γ₀ : aux_sym_5458 g) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) : aux_sym_47 γ₀.1 τ ∈ aux_sym_5808 g := by
  rw [(X.aux_sym_1247 _).1]; exact (((X.aux_sym_1247 g).2.2.2 _ ((X.aux_sym_1247 g).2.1 γ₀).1).2 τ hτ).1

theorem aux_lem_557 (h : AuxNs3229 γ) (e : aux_sym_345 γ.1 = aux_sym_175 (aux_sym_345 γ₀.1) (b.map Int.cast) c) : c.IsSymm := by
  obtain ⟨γ', -, b', c', hc, e'⟩ := (((X.aux_sym_1112 g r).1 ℚ).1 _).1 ((X.aux_sym_1112 g r).2.2.1 γ h).1
  rw [e] at e'
  obtain rfl : b.map Int.cast = b' := Matrix.ext fun i j =>
    (aux_eq_lem_14072 (aux_sym_345 γ₀.1) _ c i j).symm.trans (by rw [e', aux_eq_lem_14072])
  obtain rfl : c = c' := Matrix.ext fun i j => sub_left_injective
    ((aux_eq_lem_13202 (aux_sym_345 γ₀.1) (b.map Int.cast) c i j).symm.trans (by rw [e', aux_eq_lem_13202]))
  exact hc

theorem aux_sym_4863 (h : AuxNs3229 γ) (e : aux_sym_345 γ.1 = aux_sym_175 (aux_sym_345 γ₀.1) (b.map Int.cast) c) (hT : T ∈ aux_sym_10858 g r) :
    aux_sym_47 γ.1 T = aux_sym_283 (aux_sym_47 γ₀.1 (aux_sym_358 T)) (toR (aux_sym_345 γ₀.1) * aux_sym_4028 T + aux_sym_4062 (b.map Int.cast))
      (aux_sym_9323 T + aux_sym_267 (aux_sym_4062 c + (2 : ℝ)⁻¹ • aux_sym_6869 (aux_sym_4062 (b.map Int.cast)) (toR (aux_sym_345 γ₀.1) * aux_sym_4028 T))) := by
  obtain ⟨a1, a2, -⟩ := (X.aux_sym_9946 g r).1 T hT
  have := ((X.aux_sym_9946 g r).2.1 (aux_sym_358 T) hT.2 (aux_sym_4028 T) _ a2).2.2.2.2 _ ((X.aux_sym_1247 g).2.1 γ₀).1 (b.map Int.cast) c (X.aux_lem_557 h e)
  rwa [a1, ← e, ← (X.aux_sym_1247 _).1, ← (X.aux_sym_1247 _).1] at this

theorem aux_eq_lem_12257 (h : AuxNs3229 γ) (e : aux_sym_345 γ.1 = aux_sym_175 (aux_sym_345 γ₀.1) (b.map Int.cast) c) (hT : T ∈ aux_sym_10858 g r) :
    aux_sym_358 (aux_sym_47 γ.1 T) = aux_sym_47 γ₀.1 (aux_sym_358 T) ∧ aux_sym_4028 (aux_sym_47 γ.1 T) = toR (aux_sym_345 γ₀.1) * aux_sym_4028 T + aux_sym_4062 (b.map Int.cast) ∧
      aux_sym_9323 (aux_sym_47 γ.1 T) = aux_sym_9323 T + aux_sym_267 (aux_sym_4062 c + (2 : ℝ)⁻¹ • aux_sym_6869 (aux_sym_4062 (b.map Int.cast)) (toR (aux_sym_345 γ₀.1) * aux_sym_4028 T)) := by
  obtain ⟨-, aux_sym_6691, aux_sym_5404, aux_sym_9087, -⟩ := (X.aux_sym_9946 g r).2.1 _ (X.aux_mem_lem_1805 γ₀ (τ := aux_sym_358 T) hT.2)
    (toR (aux_sym_345 γ₀.1) * aux_sym_4028 T + aux_sym_4062 (b.map Int.cast))
    (aux_sym_9323 T + aux_sym_267 (aux_sym_4062 c + (2 : ℝ)⁻¹ • aux_sym_6869 (aux_sym_4062 (b.map Int.cast)) (toR (aux_sym_345 γ₀.1) * aux_sym_4028 T)))
    (((X.aux_sym_9946 g r).1 T hT).2.1.add (IsSymm.map (((X.aux_lem_557 h e).map _).add
      (((X.m1 g r).1 ℝ 0 0 0 0 0 _ _ 0 0).2.2.2.1.smul _)) ofReal))
  rw [X.aux_sym_4863 h e hT]
  exact ⟨aux_sym_6691, aux_sym_5404, aux_sym_9087⟩

theorem complex_lem_305 (h : AuxNs3229 γ) (e : aux_sym_345 γ.1 = aux_sym_175 (aux_sym_345 γ₀.1) (b.map Int.cast) c) (hT : T ∈ aux_sym_10858 g r) (o : aux_sym_6554 r)
    (k : aux_sym_6119 g M) : co M (aux_sym_47 γ.1 T) (o, k) =
      ex (aux_sym_6061 (b *ᵥ aux_sym_6534 o) / 2 + (aux_sym_5163 (b *ᵥ aux_sym_6534 o) (aux_sym_9982 k) : ℂ) / M + aux_sym_10135 (aux_sym_267 (aux_sym_4062 c)) o / 2) *
        aux_sym_347 M (aux_sym_47 γ₀.1 (aux_sym_358 T)) (toR (aux_sym_345 γ₀.1) *ᵥ aux_sym_4028 T *ᵥ aux_sym_1403 o) k * ex (aux_sym_10135 (aux_sym_9323 T) o / 2) := by
  obtain ⟨p1, p2, aux_sym_838⟩ := X.aux_eq_lem_12257 h e hT
  have e1 : aux_sym_4062 (b.map Int.cast) *ᵥ aux_sym_1403 o = aux_sym_3459 (b *ᵥ aux_sym_6534 o) := (eq_of_matrix_lem_447 _ _).symm
  rw [aux_eq_lem_12489 (X.aux_sym_9938 h hT), p1, p2, aux_sym_838, add_mulVec, e1, ← mulVec_mulVec, complex_lem_3, aux_eq_lem_11177, complex_eq_lem_369, complex_eq_lem_369, add_mulVec,
    smul_mulVec, dotProduct_add, dotProduct_smul, aux_eq_lem_5064, e1, ← mulVec_mulVec, ← aux_sym_165, mul_right_comm, ← aux_lem_32162,
    mul_right_comm, ← aux_lem_32162, smul_eq_mul]
  congr 2
  push_cast; ring

theorem complex_ne_zero_lem_47 (hM : 0 < M) (h2 : 2 ∣ M) (h : AuxNs3229 γ) : ∃ (π : aux_sym_6119 g M ≃ aux_sym_6119 g M) (n : aux_sym_3063 g r M → ℤ),
    ∀ T ∈ aux_sym_10858 g r, ∃ s : ℂ, s ≠ 0 ∧ ∀ k, co M (aux_sym_47 γ.1 T) (k.1, π k.2) = s * ex (n k / (4 * M)) * co M T k := by
  obtain ⟨-, γ₀, b, c, -, e⟩ := (X.aux_sym_1112 g r).2.2.1 γ h
  obtain ⟨π, n, H⟩ := aux_lem_27678 X.law hM h2 γ₀
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  refine ⟨π, fun k => n k.2 + 2 * M * aux_sym_6061 (b *ᵥ aux_sym_6534 k.1) + 4 * aux_sym_5163 (b *ᵥ aux_sym_6534 k.1) (aux_sym_9982 (π k.2)) +
    M * (aux_sym_6534 k.1 ⬝ᵥ c *ᵥ aux_sym_6534 k.1), fun T hT => ?_⟩
  obtain ⟨s, hs, H⟩ := H (aux_sym_358 T) hT.2
  refine ⟨s, hs, fun ⟨o, k⟩ => ?_⟩
  have e1 : aux_sym_10135 (aux_sym_267 (aux_sym_4062 ((2 : ℚ)⁻¹ • c.map Int.cast))) o = 2⁻¹ * ((aux_sym_6534 o ⬝ᵥ c *ᵥ aux_sym_6534 o : ℤ) : ℂ) := by
    simp only [aux_sym_10135, aux_decl_24, aux_sym_1403, aux_sym_3459, aux_sym_267, aux_sym_4062, dotProduct, mulVec, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have aux_sym_5336 : ∀ a b c f h : ℂ, a + b = c → ex a * (s * ex b * f) * h = s * ex c * (f * h) := fun a b c f h e => by
    rw [← e, aux_lem_32162]; ring
  rw [X.complex_lem_305 h e hT, H, aux_eq_lem_12489 hT, e1]
  refine aux_sym_5336 _ _ _ _ _ ?_
  push_cast; field_simp; ring

theorem aux_lem_21341 (hM : 0 < M) (h2 : 2 ∣ M) (h : AuxNs3229 γ) {T' : aux_sym_3628 (g + r)} (hT : T ∈ aux_sym_10858 g r) (hT' : T' ∈ aux_sym_10858 g r)
    (hp : aux_sym_5591 (co M T) (co M T')) : aux_sym_5591 (co M (aux_sym_47 γ.1 T)) (co M (aux_sym_47 γ.1 T')) := by
  obtain ⟨π, n, H⟩ := X.complex_ne_zero_lem_47 hM h2 h
  obtain ⟨s, hs, e⟩ := H T hT
  obtain ⟨s', hs', e'⟩ := H T' hT'
  obtain ⟨κ, hκ, aux_sym_6527⟩ := hp
  refine ⟨s' * κ / s, div_ne_zero (mul_ne_zero hs' hκ) hs, funext fun ⟨o, k⟩ => ?_⟩
  obtain ⟨k, rfl⟩ := π.surjective k
  rw [Pi.smul_apply, e (o, k), e' (o, k), aux_sym_6527, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  field_simp

theorem aux_iff_lem_897 (γ : aux_sym_5458 (g + r)) :
    γ ∈ aux_sym_5353 g r M ↔ AuxNs3229 γ ∧ ∀ T ∈ aux_sym_10858 g r, aux_sym_5591 (co M T) (co M (aux_sym_47 γ.1 T)) := by
  refine ⟨fun h => ?_, fun h => Subgroup.subset_closure h⟩
  induction h using Subgroup.closure_induction with
  | mem γ h => exact h
  | one => exact ⟨X.aux_sym_9937, fun T _ => by rw [X.aux_sym_324]; exact aux_sym_10057 _⟩
  | mul γ δ _ _ h h' => exact ⟨X.aux_sym_7901 h.1 h'.1, fun T hT => by
      rw [X.aux_sym_10662 h.1 h'.1 hT]; exact aux_lem_29024 (h'.2 T hT) (h.2 _ (X.aux_sym_9938 h'.1 hT))⟩
  | inv γ _ h =>
    refine ⟨X.aux_lem_7420 h.1, fun T hT => aux_lem_7253 ?_⟩
    have := h.2 _ (X.aux_sym_9938 (X.aux_lem_7420 h.1) hT)
    rwa [← X.aux_sym_10662 h.1 (X.aux_lem_7420 h.1) hT, mul_inv_cancel, X.aux_sym_324] at this

theorem finset_mem_lem_7 (hM : 0 < M) (h2 : 2 ∣ M) : ∃ G : Finset (aux_sym_5458 (g + r)), ∀ γ, AuxNs3229 γ →
    (∀ δ ∈ aux_sym_5353 g r M, γ * δ * γ⁻¹ ∈ aux_sym_5353 g r M) ∧ ∃ γ' ∈ G, AuxNs3229 γ' ∧ γ'⁻¹ * γ ∈ aux_sym_5353 g r M := by
  classical
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  haveI : NeZero (4 * M) := ⟨by omega⟩
  haveI : Nonempty {γ : aux_sym_5458 (g + r) // AuxNs3229 γ} := ⟨⟨1, X.aux_sym_9937⟩⟩
  choose π n H using fun γ : {γ : aux_sym_5458 (g + r) // AuxNs3229 γ} => X.complex_ne_zero_lem_47 (M := M) hM h2 γ.2
  let d : {γ : aux_sym_5458 (g + r) // AuxNs3229 γ} → (aux_sym_6119 g M ≃ aux_sym_6119 g M) × (aux_sym_3063 g r M → ZMod (4 * M)) := fun γ => (π γ, fun k => n γ k)
  refine ⟨Finset.univ.image fun t => (Function.invFun d t).1, fun γ h => ⟨fun δ hδ => ?_, ?_⟩⟩
  · obtain ⟨h1, h3⟩ := (X.aux_iff_lem_897 δ).1 hδ
    have hi := X.aux_lem_7420 h
    refine (X.aux_iff_lem_897 _).2 ⟨X.aux_sym_7901 (X.aux_sym_7901 h h1) hi, fun T hT => ?_⟩
    have hT' := X.aux_sym_9938 hi hT
    have := X.aux_lem_21341 hM h2 h hT' (X.aux_sym_9938 h1 hT') (h3 _ hT')
    rwa [← X.aux_sym_10662 h hi hT, mul_inv_cancel, X.aux_sym_324, ← X.aux_sym_10662 h h1 hT',
      ← X.aux_sym_10662 (X.aux_sym_7901 h h1) hi hT] at this
  · have e : d (Function.invFun d (d ⟨γ, h⟩)) = d ⟨γ, h⟩ := Function.invFun_eq ⟨_, rfl⟩
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (d ⟨γ, h⟩)), ?_⟩
    generalize Function.invFun d (d ⟨γ, h⟩) = γ' at e
    have hi := X.aux_lem_7420 γ'.2
    refine ⟨γ'.2, (X.aux_iff_lem_897 _).2 ⟨X.aux_sym_7901 hi h, fun T hT => ?_⟩⟩
    obtain ⟨s, hs, aux_sym_4847⟩ := H ⟨γ, h⟩ T hT
    obtain ⟨s', hs', es'⟩ := H γ' T hT
    have := X.aux_lem_21341 hM h2 hi (X.aux_sym_9938 γ'.2 hT) (X.aux_sym_9938 h hT) ⟨s / s', div_ne_zero hs hs', funext fun ⟨o, k⟩ => by
      obtain ⟨k, rfl⟩ := (π γ').surjective k
      obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (congrFun (congrArg Prod.snd e) (o, k))
      have e2 : ex (n ⟨γ, h⟩ (o, k) / (4 * M)) = ex (n γ' (o, k) / (4 * M)) := by
        rw [sub_eq_iff_eq_add.1 hq, ← one_mul (ex (n γ' (o, k) / _)), ← aux_lem_5761 q, ← aux_lem_32162]
        congr 1
        push_cast; field_simp
      rw [Pi.smul_apply, es' (o, k), show π γ' = π ⟨γ, h⟩ from congrArg Prod.fst e, aux_sym_4847 (o, k), e2, smul_eq_mul]
      field_simp⟩
    rwa [← X.aux_sym_10662 hi γ'.2 hT, inv_mul_cancel, X.aux_sym_324, ← X.aux_sym_10662 hi h hT] at this

theorem mono {c₀ : ℝ} {𝒯 : Finset (Finset (aux_sym_6119 g M))} (hG : aux_sym_8606 g M c₀ 𝒯) : ∃ e : ℕ, 0 < e ∧ ∀ γ : aux_sym_5458 (g + r), AuxNs3229 γ →
    ∃ (π : aux_sym_6554 r → aux_sym_6119 g M ≃ aux_sym_6119 g M) (ζ : aux_sym_3063 g r M → ℂ), (∀ k, ζ k ^ e = 1) ∧ (∀ o, π o = π none) ∧
      ∀ T ∈ aux_sym_10858 g r, ∃ s : ℂ, s ^ (2 * e) = (den γ.1 T).det ^ e ∧
        ∀ k, co M (aux_sym_47 γ.1 T) (k.1, π k.1 k.2) = s * ζ k * co M T k := by
  classical
  have hM := hG.aux_sym_5190.1
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hζ : ∀ n : ℤ, ex (n / (4 * M)) ^ (8 * M ^ 2) = 1 := fun n => by
    rw [aux_lem_4512, ← aux_lem_5761 (2 * M * n)]
    congr 1
    push_cast; field_simp; ring
  refine ⟨8 * M ^ 2 * Fintype.card (Equiv.Perm (aux_sym_6119 g M)), by positivity, fun γ h => ?_⟩
  obtain ⟨π, n, H⟩ := X.complex_ne_zero_lem_47 hM (dvd_trans ⟨2, rfl⟩ hG.aux_sym_5190.2.1) h
  refine ⟨fun _ => π, _, fun k => by rw [pow_mul, hζ (n k), one_pow], fun _ => rfl, fun T hT => ?_⟩
  obtain ⟨s, -, aux_sym_4847⟩ := H T hT
  refine ⟨s, ?_, aux_sym_4847⟩
  obtain ⟨-, γ₀, b, c, e0, e⟩ := (X.aux_sym_1112 g r).2.2.1 γ h
  obtain ⟨π', ζ', aux_sym_7014, -, H'⟩ := hG.base.mono γ₀
  obtain ⟨s', hs', es'⟩ := H' (aux_sym_358 T) hT.2
  let ρ : Equiv.Perm (aux_sym_6119 g M) := π.trans π'.symm
  have h1 : ∀ i, s' ^ (8 * M ^ 2) * aux_sym_9136 M (aux_sym_358 T) (ρ i) ^ (8 * M ^ 2) =
      s ^ (8 * M ^ 2) * aux_sym_9136 M (aux_sym_358 T) i ^ (8 * M ^ 2) := fun i => by
    have := aux_sym_4847 (none, i)
    rw [aux_eq_lem_8891 (X.aux_sym_9938 h hT).1, aux_eq_lem_8891 hT.1, (X.aux_eq_lem_12257 h e hT).1, ← π'.apply_symm_apply (π i), es'] at this
    have := congrArg (· ^ (8 * M ^ 2)) this
    simp only [mul_pow, aux_sym_7014, hζ, mul_one] at this
    exact this
  have h2 : ∀ (j : ℕ) i, (s' ^ (8 * M ^ 2)) ^ j * aux_sym_9136 M (aux_sym_358 T) ((ρ ^ j) i) ^ (8 * M ^ 2) =
      (s ^ (8 * M ^ 2)) ^ j * aux_sym_9136 M (aux_sym_358 T) i ^ (8 * M ^ 2) := fun j i => by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ' ρ, Equiv.Perm.mul_apply, pow_succ _ j, mul_assoc, h1, mul_left_comm, ih, pow_succ' _ j,
        mul_assoc]
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ((X.a2 g M 𝒯 hG.aux_sym_5190).2.2.2.1 (aux_sym_358 T) hT.2)
  have h3 := h2 (Fintype.card (Equiv.Perm (aux_sym_6119 g M))) i
  rw [pow_card_eq_one, Equiv.Perm.one_apply] at h3
  rw [(X.aux_sym_9946 g r).2.2.1 γ h, ← e0, pow_mul _ (8 * M ^ 2), ← hs', mul_comm 2, pow_mul, pow_mul s,
    ← mul_right_cancel₀ (pow_ne_zero _ hi) h3, ← pow_mul, ← pow_mul, ← pow_mul]
  congr 1; ring

end aux_sym_190

end aux_sym_2832.B
