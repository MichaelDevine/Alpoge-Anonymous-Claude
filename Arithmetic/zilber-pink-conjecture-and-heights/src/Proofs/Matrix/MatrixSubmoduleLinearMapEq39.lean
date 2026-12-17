import Proofs.Matrix.MatrixComplexEq13
import Proofs.Matrix.MatrixDetComplex74
import Proofs.Matrix.MatrixDetFinrank19
import Proofs.Matrix.MatrixFinrankSubmodule33
import Proofs.Matrix.MatrixDetSubmoduleEq45

set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.AuxNs5361
open Matrix Complex aux_sym_9078 aux_sym_2832.LT.AuxNs4376
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {G g₁ r₁ g r : ℕ}

section
variable {R : Type} [CommRing R]
theorem aux_eq_lem_4159 {M N : AuxNs196 ((g₁ + g) + (r₁ + r)) R}
    (h : ∀ u v, M (auxDef_13620 g₁ r₁ g r u) (auxDef_13620 g₁ r₁ g r v) = N (auxDef_13620 g₁ r₁ g r u) (auxDef_13620 g₁ r₁ g r v)) : M = N := by
  ext x y
  obtain ⟨u, rfl⟩ := (auxDef_13620 g₁ r₁ g r).surjective x
  obtain ⟨v, rfl⟩ := (auxDef_13620 g₁ r₁ g r).surjective y
  exact h u v
variable (A A' : AuxNs196 (g₁ + r₁) R) (B B' : AuxNs196 (g + r) R)
theorem aux_eq_lem_11550 : aux_sym_5776 A B + aux_sym_5776 A' B' = aux_sym_5776 (A + A') (B + B') := aux_eq_lem_4159 fun u v => by
  simp only [Matrix.add_apply, aux_sym_6658]
  rcases u with u | u <;> rcases v with v | v <;> simp
theorem aux_eq_lem_1984 : aux_sym_5776 A B - aux_sym_5776 A' B' = aux_sym_5776 (A - A') (B - B') := aux_eq_lem_4159 fun u v => by
  simp only [Matrix.sub_apply, aux_sym_6658]
  rcases u with u | u <;> rcases v with v | v <;> simp
theorem aux_eq_lem_7029 (c : R) : c • aux_sym_5776 A B = aux_sym_5776 (c • A) (c • B) := aux_eq_lem_4159 fun u v => by
  simp only [Matrix.smul_apply, aux_sym_6658]
  rcases u with u | u <;> rcases v with v | v <;> simp
theorem aux_eq_zero_lem_1452 : aux_sym_5776 (0 : AuxNs196 (g₁ + r₁) R) (0 : AuxNs196 (g + r) R) = 0 := by
  rw [aux_eq_lem_13091, fromBlocks_zero]; rfl
theorem aux_eq_lem_9278 : aux_sym_5776 (1 : AuxNs196 (g₁ + r₁) R) (1 : AuxNs196 (g + r) R) = 1 := by
  rw [aux_eq_lem_13091, fromBlocks_one, reindex_apply, submatrix_one_equiv]
variable {A A' B B'}
theorem aux_eq_lem_10105 (h : aux_sym_5776 A B = aux_sym_5776 A' B') : A = A' ∧ B = B' :=
  have := fromBlocks_inj.1 ((reindex _ _).injective h)
  ⟨this.1, this.2.2.2⟩
theorem aux_iff_lem_429 : aux_sym_2941 (aux_sym_5776 A B) ↔ aux_sym_2941 A ∧ aux_sym_2941 B := by
  have aux_sym_5952 : (J (Fin ((g₁ + g) + (r₁ + r))) R) = aux_sym_5776 (J (Fin (g₁ + r₁)) R) (J (Fin (g + r)) R) := aux_eq_lem_4159 fun u v => by
    rw [aux_sym_6658]
    rcases u with ((a | a) | (a | a)) <;> rcases v with ((b | b) | (b | b)) <;>
      simp [aux_sym_526, aux_sym_8757, aux_sym_2559, aux_sym_2345, Matrix.J, one_apply, (aux_sym_6586 g₁ r₁ g r).injective.eq_iff]
  rw [aux_sym_2941, aux_sym_5952, aux_eq_lem_10284, aux_eq_lem_10236, aux_eq_lem_10236, aux_eq_lem_11550, ← aux_eq_zero_lem_1452]
  exact ⟨aux_eq_lem_10105, fun h => congrArg₂ aux_sym_5776 h.1 h.2⟩
theorem aux_sym_3911 (B : AuxNs196 (g + r) R) (c : R) (j : Fin r) : B *ᵥ low R g j = c • low R g j ↔
    ∀ y, B y (.inl (Fin.natAdd g j)) = if y = .inl (Fin.natAdd g j) then c else 0 := by
  simp [funext_iff, mulVec, dotProduct, low, Pi.single_apply]
theorem aux_iff_lem_94 (c : R) : (∀ j, aux_sym_5776 A B *ᵥ low R (g₁ + g) j = c • low R (g₁ + g) j) ↔
    (∀ j, A *ᵥ low R g₁ j = c • low R g₁ j) ∧ ∀ j, B *ᵥ low R g j = c • low R g j := by
  simp only [aux_sym_3911]
  rw [Fin.forall_fin_add]
  refine and_congr (forall_congr' fun j => ?_) (forall_congr' fun j => ?_)
  · rw [← aux_eq_lem_12046, ← aux_sym_526, (auxDef_13620 g₁ r₁ g r).surjective.forall, Sum.forall]
    simp [-Sum.forall, aux_sym_6658]
  · rw [← aux_eq_lem_8353, ← aux_sym_2559, (auxDef_13620 g₁ r₁ g r).surjective.forall, Sum.forall]
    simp [-Sum.forall, aux_sym_6658]
end

theorem aux_lem_3956 {𝔩 : Lie G} {X : AuxNs196 G ℂ} : X ∈ aux_sym_13 𝔩 ↔ ∀ f : ℂ →ₗ[ℚ] ℚ, X.map f ∈ 𝔩 :=
  aux_sym_1764.aux_sym_1381 (U := 𝔩.toSubmodule)
theorem aux_eq_lem_5555 (A : AuxNs196 (g₁ + r₁) ℚ) (B : AuxNs196 (g + r) ℚ) : toC (aux_sym_5776 A B) = aux_sym_5776 (toC A) (toC B) :=
  aux_eq_lem_6203 _ Rat.cast_zero A B

def ev (T : aux_sym_3628 G) : AuxNs196 G ℂ →ₗ[ℂ] aux_sym_3628 G where
  toFun M := aux_sym_9036 T * M * aux_sym_1179 T
  map_add' M N := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c M := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl
theorem aux_eq_lem_5767 (𝔩 : Lie G) (T : aux_sym_3628 G) : aux_sym_5617 𝔩 T = (aux_sym_13 𝔩).map (ev T) := by
  rw [aux_sym_5617, aux_sym_13, Submodule.map_span, ← Set.image_comp]; rfl
theorem aux_sym_4299 (T : aux_sym_3628 G) (M : AuxNs196 G ℂ) :
    ev T M = M.toBlocks₁₁ * T + M.toBlocks₁₂ + -T * (M.toBlocks₂₁ * T + M.toBlocks₂₂) := by
  show aux_sym_9036 T * M * aux_sym_1179 T = _
  conv_lhs => rw [← fromBlocks_toBlocks M]
  rw [Matrix.mul_assoc, aux_sym_1179, aux_sym_9036, fromBlocks_mul_fromRows, fromCols_mul_fromRows]
  simp only [Matrix.mul_one, Matrix.one_mul]
theorem eq_of_complex_lem_885 (s : aux_sym_3628 (g₁ + r₁)) (T : aux_sym_3628 (g + r)) (B : AuxNs196 (g + r) ℂ) :
    ev (aux_sym_2836 s T) (aux_sym_5776 0 B) = aux_sym_2836 0 (ev T B) := by
  have h : -aux_sym_2836 s T = aux_sym_2836 (-s) (-T) := neg_eq_of_add_eq_zero_right (by
    rw [aux_eq_lem_9270, add_neg_cancel, add_neg_cancel, aux_eq_lem_5032, fromBlocks_zero]; rfl)
  conv_rhs => rw [← (ev s).map_zero]
  simp only [aux_sym_4299, h, eq_of_complex_lem_53, aux_eq_lem_8910, aux_eq_lem_9270]

theorem proj {T : aux_sym_3628 G} {K : AuxNs196 G ℂ} (h1 : K * aux_sym_1179 T = I • aux_sym_1179 T) (h2 : aux_sym_9036 T * K = -I • aux_sym_9036 T) (Z : AuxNs196 G ℂ) :
    ev T ((1 + I • K) * Z * (1 - I • K)) = (4 : ℂ) • ev T Z ∧ (ev T Z = 0 → (1 + I • K) * Z * (1 - I • K) = 0) := by
  constructor
  · have a1 : aux_sym_9036 T * (1 + I • K) = (2 : ℂ) • aux_sym_9036 T := by
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, h2, smul_smul, mul_neg, I_mul_I, neg_neg, one_smul, two_smul]
    have a2 : (1 - I • K) * aux_sym_1179 T = (2 : ℂ) • aux_sym_1179 T := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, h1, smul_smul, I_mul_I, neg_one_smul, sub_neg_eq_add, two_smul]
    show aux_sym_9036 T * ((1 + I • K) * Z * (1 - I • K)) * aux_sym_1179 T = (4 : ℂ) • (aux_sym_9036 T * Z * aux_sym_1179 T)
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, a1, Matrix.mul_assoc, a2, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul]
    norm_num
  · intro (h : aux_sym_9036 T * Z * aux_sym_1179 T = 0)
    have a1 : (1 + I • K) * aux_sym_1179 T = 0 := by
      rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, h1, smul_smul, I_mul_I, neg_one_smul, add_neg_cancel]
    have a2 : aux_sym_9036 T * (1 - I • K) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, h2, smul_smul, mul_neg, I_mul_I, neg_neg, one_smul, sub_self]
    generalize 1 + I • K = M at a1
    generalize 1 - I • K = N at a2
    have aux_sym_8407 : M = M.toCols₁ * aux_sym_9036 T := by
      rw [← fromCols_toCols M, aux_sym_1179, fromCols_mul_fromRows, Matrix.mul_one] at a1
      rw [aux_sym_9036, mul_fromCols, Matrix.mul_one, Matrix.mul_neg, ← eq_neg_of_add_eq_zero_right a1, fromCols_toCols]
    have aux_sym_6691 : N = aux_sym_1179 T * N.toRows₂ := by
      rw [← fromRows_toRows N, aux_sym_9036, fromCols_mul_fromRows, Matrix.one_mul, Matrix.neg_mul, add_neg_eq_zero] at a2
      rw [aux_sym_1179, fromRows_mul, Matrix.one_mul, ← a2, fromRows_toRows]
    rw [aux_sym_8407, aux_sym_6691, ← Matrix.mul_assoc, Matrix.mul_assoc M.toCols₁, Matrix.mul_assoc M.toCols₁, h, Matrix.mul_zero,
      Matrix.zero_mul]

theorem aux_lem_29062 (h4 : auxDef_11251) (𝔥 : Lie ((g₁ + g) + (r₁ + r))) (s : aux_sym_3628 (g₁ + r₁)) (T : aux_sym_3628 (g + r)) (h : aux_sym_7570 𝔥 (aux_sym_2836 s T)) :
    ∃ 𝔨, aux_sym_5787 𝔨 T ∧ aux_sym_179 𝔨 T = {T' | aux_sym_7570 𝔥 (aux_sym_2836 s T')} ∧ ∀ Δ, Δ ∈ aux_sym_5617 𝔨 T ↔ aux_sym_2836 0 Δ ∈ aux_sym_5617 𝔥 (aux_sym_2836 s T) := by
  let 𝔨 : Lie (g + r) :=
    { carrier := {B | aux_sym_5776 (0 : AuxNs196 (g₁ + r₁) ℚ) B ∈ 𝔥}
      zero_mem' := show aux_sym_5776 0 0 ∈ 𝔥 by rw [aux_eq_zero_lem_1452]; exact zero_mem 𝔥
      add_mem' := fun {A B} hA hB => by
        have := 𝔥.add_mem hA hB
        rwa [aux_eq_lem_11550, add_zero] at this
      smul_mem' := fun c A hA => by
        have := 𝔥.smul_mem c hA
        rwa [aux_eq_lem_7029, smul_zero] at this
      lie_mem' := fun {A B} hA hB => by
        have := 𝔥.lie_mem hA hB
        rwa [Ring.lie_def, aux_eq_lem_10236, aux_eq_lem_10236, aux_eq_lem_1984, sub_self] at this }
  have hk : ∀ B, B ∈ aux_sym_13 𝔨 ↔ aux_sym_5776 0 B ∈ aux_sym_13 𝔥 := fun B => by
    rw [aux_lem_3956, aux_lem_3956]
    refine forall_congr' fun f => ?_
    rw [aux_eq_lem_6203 _ f.map_zero, Matrix.map_zero _ f.map_zero]; rfl
  obtain ⟨hs, hT⟩ := (aux_iff_lem_1123 s T).1 h.1
  have hg := aux_eq_lem_13227 h4 s T h.1
  have aux_sym_1028 : ∀ Z ∈ aux_sym_13 𝔥, aux_sym_8744 (aux_sym_2836 s T) * Z - Z * aux_sym_8744 (aux_sym_2836 s T) ∈ aux_sym_13 𝔥 := fun Z aux_sym_5944 => by
    have := aux_sym_2962.aux_lem_9387 𝔥 _ h.2.2 Z aux_sym_5944
    rwa [aux_sym_2962.aux_eq_lem_170] at this
  refine ⟨𝔨, ⟨hT, fun B hB => ?_, fun B hB => (hk _).2 ?_⟩, Set.ext fun T' => ?_, fun Δ => ?_⟩
  · obtain ⟨a1, c, a2⟩ := h.2.1 _ hB
    exact ⟨(aux_iff_lem_429.1 a1).2, c, ((aux_iff_lem_94 c).1 a2).2⟩
  · have := aux_sym_1028 _ ((hk (toC B)).1 (Submodule.subset_span ⟨B, hB, rfl⟩))
    rwa [hg, aux_eq_lem_10236, aux_eq_lem_10236, aux_eq_lem_1984, mul_zero, zero_mul, sub_self] at this
  · have e : aux_sym_2836 s T' ∈ aux_sym_10858 _ _ → (aux_sym_8744 T' - aux_sym_8744 T ∈ aux_sym_13 𝔨 ↔ aux_sym_8744 (aux_sym_2836 s T') ∈ aux_sym_13 𝔥) := fun h' => by
      rw [hk, ← sub_self (aux_sym_8744 s), ← aux_eq_lem_1984, ← hg, ← aux_eq_lem_13227 h4 s T' h', (aux_sym_13 𝔥).sub_mem_iff_left h.2.2]
    exact ⟨fun h' => have := (aux_iff_lem_1123 s T').2 ⟨hs, h'.1⟩; ⟨this, h.2.1, (e this).1 h'.2⟩,
      fun h' => ⟨((aux_iff_lem_1123 s T').1 h'.1).2, (e h'.1).2 h'.2.2⟩⟩
  · rw [aux_eq_lem_5767, aux_eq_lem_5767]
    refine ⟨?_, fun ⟨Z, aux_sym_5944, e⟩ => ?_⟩
    · rintro ⟨B, hB, rfl⟩
      exact ⟨_, (hk B).1 hB, eq_of_complex_lem_885 s T B⟩
    obtain ⟨B, rfl⟩ : ∃ B, ev T B = Δ := ⟨fromBlocks 0 Δ 0 0, by simp [aux_sym_4299]⟩
    obtain ⟨a1, a2, a3⟩ := aux_sym_2962.aux_eq_lem_8423 h4 h.1
    obtain ⟨aux_sym_8407, aux_sym_6691, -⟩ := aux_sym_2962.aux_eq_lem_8423 h4 hT
    have c1 := (proj a1 a2 (Z - aux_sym_5776 0 B)).2 (by rw [map_sub, e, eq_of_complex_lem_885, sub_self])
    have c2 : (1 + I • aux_sym_8744 (aux_sym_2836 s T)) * Z * (1 - I • aux_sym_8744 (aux_sym_2836 s T)) ∈ aux_sym_13 𝔥 := by
      have := sub_mem ((aux_sym_13 𝔥).smul_mem I (aux_sym_1028 Z aux_sym_5944)) ((aux_sym_13 𝔥).smul_mem (2 : ℂ)⁻¹ (aux_sym_1028 _ (aux_sym_1028 Z aux_sym_5944)))
      generalize aux_sym_8744 (aux_sym_2836 s T) = K at a3 this
      have aux_sym_6438 : ∀ Y, K * (K * Y) = -Y := fun Y => by rw [← mul_assoc, a3, neg_one_mul]
      convert this using 1
      simp only [mul_sub, sub_mul, add_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul,
        I_mul_I, mul_assoc, a3, aux_sym_6438, mul_neg]
      module
    rw [mul_sub _ Z, sub_mul, sub_eq_zero] at c1
    rw [c1, hg, ← aux_eq_lem_9278, aux_eq_lem_7029, aux_eq_lem_11550, aux_eq_lem_1984, aux_eq_lem_10236, aux_eq_lem_10236, mul_zero, zero_mul, ← hk] at c2
    refine ⟨_, (aux_sym_13 𝔨).smul_mem (4 : ℂ)⁻¹ c2, ?_⟩
    rw [map_smul, (proj aux_sym_8407 aux_sym_6691 B).1, inv_smul_smul₀ (by norm_num : (4 : ℂ) ≠ 0)]

theorem aux_sym_7739 (h4 : auxDef_11251) {X : aux_sym_3628 ((g₁ + g) + (r₁ + r))} (hX : X ∈ aux_sym_10858 (g₁ + g) (r₁ + r)) {Y : AuxNs196 (g₁ + r₁) ℂ}
    {Y' : AuxNs196 (g + r) ℂ} (h : aux_sym_8744 X = aux_sym_5776 Y Y') : ∃ s T, X = aux_sym_2836 s T := by
  obtain ⟨Z, aux_sym_5944⟩ := aux_sym_10416.T.eq_of_det_complex_lem_3 (h4 _ _ X hX).1 (h4 _ _ X hX).1 (a := aux_sym_5776 (fromBlocks 1 0 0 1) (fromBlocks 0 0 0 0))
    (by rw [h, aux_eq_lem_10236, aux_eq_lem_10236]; simp)
  have h0 : aux_sym_2836 (0 : aux_sym_3628 (g₁ + r₁)) (0 : aux_sym_3628 (g + r)) = 0 := by rw [aux_eq_lem_5032, fromBlocks_zero]; rfl
  rw [← fromBlocks_toBlocks (aux_sym_5776 _ _), aux_sym_1179, fromBlocks_mul_fromRows, fromRows_mul, fromRows_ext_iff] at aux_sym_5944
  simp only [eq_of_complex_lem_53, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, h0,
    Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, add_zero, zero_add] at aux_sym_5944
  obtain ⟨h1, rfl⟩ := aux_sym_5944
  obtain ⟨W, rfl⟩ := (reindex (aux_sym_6586 g₁ r₁ g r) (aux_sym_6586 g₁ r₁ g r)).surjective X
  rw [aux_eq_lem_5032, reindex_apply, reindex_apply, submatrix_mul_equiv, submatrix_mul_equiv, ← reindex_apply,
    ← reindex_apply] at h1
  have h2 := (reindex (aux_sym_6586 g₁ r₁ g r) (aux_sym_6586 g₁ r₁ g r)).injective h1
  rw [← fromBlocks_toBlocks W, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_inj] at h2
  simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_one, Matrix.one_mul, add_zero] at h2
  refine ⟨W.toBlocks₁₁, W.toBlocks₂₂, congrArg _ ?_⟩
  conv_lhs => rw [← fromBlocks_toBlocks W, h2.2.1, ← h2.2.2.1]

theorem aux_lem_12727 (h4 : auxDef_11251) (𝔮 𝔟 h_step_15204 : Lie (g + r)) (hP : ∀ A ∈ 𝔮, auxDef_2505 A) (hn : 𝔮 ≤ 𝔟.normalizer) (hq : h_step_15204 ≤ 𝔮) :
    ∃ 𝔥 : Lie ((g + g) + (r + r)), ∀ X, aux_sym_7570 𝔥 X ↔ ∃ T T', X = aux_sym_2836 T T' ∧ aux_sym_7570 𝔮 T ∧ aux_sym_7570 h_step_15204 T' ∧ T' ∈ aux_sym_179 𝔟 T := by
  have z : ∀ A ∈ 𝔮, ∀ B ∈ 𝔮, ∀ j, (A * B - B * A) *ᵥ low ℚ g j = 0 := fun A hA B hB j => by
    obtain ⟨-, c, a⟩ := hP A hA
    obtain ⟨-, d, b⟩ := hP B hB
    rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, a, b, mulVec_smul, mulVec_smul, a, b, smul_comm, sub_self]
  let 𝔥 : Lie ((g + g) + (r + r)) :=
    { carrier := {M | ∃ A ∈ 𝔮, ∃ A' ∈ h_step_15204, A' - A ∈ 𝔟 ∧ (∀ j, A' *ᵥ low ℚ g j = A *ᵥ low ℚ g j) ∧ M = aux_sym_5776 A A'}
      zero_mem' := ⟨0, zero_mem _, 0, zero_mem _, by simp, fun _ => rfl, aux_eq_zero_lem_1452.symm⟩
      add_mem' := by
        rintro _ _ ⟨A, a1, A', a2, a3, aux_sym_6438, rfl⟩ ⟨B, aux_sym_8407, B', aux_sym_6691, aux_sym_5404, aux_sym_9087, rfl⟩
        exact ⟨_, add_mem a1 aux_sym_8407, _, add_mem a2 aux_sym_6691, add_sub_add_comm A' B' A B ▸ add_mem a3 aux_sym_5404,
          fun j => by rw [add_mulVec, add_mulVec, aux_sym_6438, aux_sym_9087], aux_eq_lem_11550 ..⟩
      smul_mem' := by
        rintro c _ ⟨A, a1, A', a2, a3, aux_sym_6438, rfl⟩
        exact ⟨_, 𝔮.smul_mem c a1, _, h_step_15204.smul_mem c a2, smul_sub c A' A ▸ 𝔟.smul_mem c a3,
          fun j => by rw [smul_mulVec, smul_mulVec, aux_sym_6438], aux_eq_lem_7029 ..⟩
      lie_mem' := by
        rintro _ _ ⟨A, a1, A', a2, a3, aux_sym_6438, rfl⟩ ⟨B, aux_sym_8407, B', aux_sym_6691, aux_sym_5404, aux_sym_9087, rfl⟩
        refine ⟨_, 𝔮.lie_mem a1 aux_sym_8407, _, h_step_15204.lie_mem a2 aux_sym_6691, ?_,
          fun j => (z _ (hq a2) _ (hq aux_sym_6691) j).trans (z _ a1 _ aux_sym_8407 j).symm, by
            rw [Ring.lie_def, aux_eq_lem_10236, aux_eq_lem_10236, aux_eq_lem_1984]; rfl⟩
        have := sub_mem ((𝔟.mem_normalizer_iff _).1 (hn a1) _ aux_sym_5404) ((𝔟.mem_normalizer_iff _).1 (hn (hq aux_sym_6691)) _ a3)
        convert this using 1
        simp only [Ring.lie_def]
        noncomm_ring }
  refine ⟨𝔥, fun X => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨Y, a1, Y', a2, a3, aux_sym_6438⟩ : ∃ Y ∈ aux_sym_13 𝔮, ∃ Y' ∈ aux_sym_13 h_step_15204, Y' - Y ∈ aux_sym_13 𝔟 ∧ aux_sym_8744 X = aux_sym_5776 Y Y' := by
      refine Submodule.span_induction (p := fun M _ => ∃ Y ∈ aux_sym_13 𝔮, ∃ Y' ∈ aux_sym_13 h_step_15204, Y' - Y ∈ aux_sym_13 𝔟 ∧ M = aux_sym_5776 Y Y')
        ?_ ⟨0, zero_mem _, 0, zero_mem _, by simp, aux_eq_zero_lem_1452.symm⟩ ?_ ?_ h.2.2
      · rintro _ ⟨_, ⟨A, a1, A', a2, a3, -, rfl⟩, rfl⟩
        exact ⟨_, Submodule.subset_span ⟨A, a1, rfl⟩, _, Submodule.subset_span ⟨A', a2, rfl⟩,
          Submodule.subset_span ⟨_, a3, Matrix.map_sub _ Rat.cast_sub _ _⟩, aux_eq_lem_5555 A A'⟩
      · rintro _ _ _ _ ⟨A, a1, A', a2, a3, rfl⟩ ⟨B, aux_sym_8407, B', aux_sym_6691, aux_sym_5404, rfl⟩
        exact ⟨_, add_mem a1 aux_sym_8407, _, add_mem a2 aux_sym_6691, add_sub_add_comm A' B' A B ▸ add_mem a3 aux_sym_5404, aux_eq_lem_11550 ..⟩
      · rintro c _ _ ⟨A, a1, A', a2, a3, rfl⟩
        exact ⟨_, (aux_sym_13 𝔮).smul_mem c a1, _, (aux_sym_13 h_step_15204).smul_mem c a2, smul_sub c A' A ▸ (aux_sym_13 𝔟).smul_mem c a3, aux_eq_lem_7029 ..⟩
    obtain ⟨T, T', rfl⟩ := aux_sym_7739 h4 h.1 aux_sym_6438
    obtain ⟨rfl, rfl⟩ := aux_eq_lem_10105 ((aux_eq_lem_13227 h4 T T' h.1).symm.trans aux_sym_6438)
    obtain ⟨aux_sym_8407, aux_sym_6691⟩ := (aux_iff_lem_1123 T T').1 h.1
    exact ⟨T, T', rfl, ⟨aux_sym_8407, hP, a1⟩, ⟨aux_sym_6691, fun A hA => hP A (hq hA), a2⟩, aux_sym_6691, a3⟩
  · rintro ⟨T, T', rfl, a1, a2, a3⟩
    have hm := (aux_iff_lem_1123 T T').2 ⟨a1.1, a2.1⟩
    refine ⟨hm, ?_, aux_lem_3956.2 fun f => ⟨_, aux_lem_3956.1 a1.2.2 f, _, aux_lem_3956.1 a2.2.2 f,
      Matrix.map_sub f f.map_sub (aux_sym_8744 T') (aux_sym_8744 T) ▸ aux_lem_3956.1 a3.2 f, fun j => ?_, by
        rw [aux_eq_lem_13227 h4 T T' hm, aux_eq_lem_6203 _ f.map_zero]⟩⟩
    · rintro _ ⟨A, aux_sym_8407, A', aux_sym_6691, -, aux_sym_9087, rfl⟩
      obtain ⟨c1, c, c2⟩ := hP A aux_sym_8407
      exact ⟨aux_iff_lem_429.2 ⟨c1, (hP A' (hq aux_sym_6691)).1⟩, c, (aux_iff_lem_94 c).2 ⟨c2, fun j => (aux_sym_9087 j).trans (c2 j)⟩⟩
    · have e : ∀ T ∈ aux_sym_10858 g r, (aux_sym_8744 T).map f *ᵥ low ℚ g j = f (-I) • low ℚ g j := fun T hT =>
        (aux_sym_3911 _ _ j).2 fun y => by
          rw [Matrix.map_apply, (aux_sym_3911 _ _ j).1 ((((h4 g r T hT).2.1 _).2 rfl).2.2 j), apply_ite f, map_zero]
      rw [e T a1.1, e T' a2.1]

theorem aux_lem_8925 (hL2 : aux_sym_9078.AuxNs459) (h2 : auxDef_12460) (h3 : auxDef_13014) (h4 : auxDef_11251) : auxDef_5463 := fun _ _ _ _ =>
  ⟨fun s T => ⟨aux_iff_lem_1123 s T, fun c => aux_lem_1305 c s T, aux_eq_lem_13227 h4 s T⟩, aux_eq_lem_14975 hL2 h2 h3, aux_lem_29062 h4,
    fun 𝔮 𝔟 h_step_15204 hP _ => aux_lem_12727 h4 𝔮 𝔟 h_step_15204 hP⟩

end aux_sym_2832.AuxNs5361
