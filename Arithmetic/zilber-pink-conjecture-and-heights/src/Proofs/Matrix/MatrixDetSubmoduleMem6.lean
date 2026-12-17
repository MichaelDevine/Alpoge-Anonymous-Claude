import Proofs.Matrix.MatrixDetSubmodule62
import Proofs.Matrix.MatrixTraceFinrank15
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_7288.G
open Matrix Complex aux_sym_9078 Filter Topology
open aux_sym_9078.aux_sym_5475 (aux_sym_2041 auxDef_13176)
open aux_sym_9078.aux_sym_6091 (aux_sym_5701 aux_sym_4569 AuxStruct302 auxDef_6169 aux_decl_677 aux_sym_7674 submoduleDef_133 aux_sym_4596 auxDef_6215 aux_sym_192 aux_sym_907 AuxNs457)
open aux_sym_9078.aux_sym_6091.G hiding aux_decl_215 aux_sym_216
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem aux_sym_2630 {𝔥 : Lie (g + r)} (hp : ∀ A ∈ 𝔥, auxDef_2505 A) {w : AuxNs196 (g + r) ℚ} (hw : w ∈ 𝔥) (aux_sym_3055 : aux_sym_7290 (-1) w)
    (aux_sym_2416 : aux_sym_8626 w = 0) {y : AuxNs196 (g + r) ℂ} (aux_sym_2778 : aux_sym_7290 0 y) (y2 : aux_sym_8626 y ∈ aux_sym_9204 ℂ (𝔥.toSubmodule.map (linearMapDef_41 ℚ)))
    (k : y * aux_sym_3549 ℂ w - aux_sym_3549 ℂ w * y ∈ aux_sym_2832.aux_sym_13 𝔥) : y ∈ aux_sym_2832.aux_sym_13 𝔥 := by
  obtain ⟨A', a1, a2⟩ : _ ∈ (aux_sym_2832.aux_sym_13 𝔥).map (linearMapDef_41 ℂ) :=
    mem_of_matrix_submodule_lem_21 LinearMap.id _ (by rintro _ ⟨B, hB, rfl⟩; exact ⟨_, aux_sym_4536 hB, rfl⟩) _ y2
  obtain ⟨e, he⟩ := exists_of_complex_lem_5 hp a1
  have a3 := add_mem a1 (Submodule.smul_mem _ e (aux_sym_4536 hw))
  have := aux_mem_lem_1745 hw aux_sym_3055 aux_sym_2416 (y := y - (A' + e • aux_sym_3549 ℂ w)) (by simpa using aux_sym_2778.aux_sym_60 (he.add ((aux_sym_3055.aux_sym_3549 (K := ℂ)).smul e)))
    (by rw [aux_eq_lem_6739, aux_eq_lem_9509, aux_eq_lem_4232, show aux_sym_8626 A' = aux_sym_8626 y from a2, show aux_sym_8626 (aux_sym_3549 ℂ w) = aux_sym_3549 ℂ (aux_sym_8626 w) from rfl, aux_sym_2416,
      matrix_eq_zero_lem_22, smul_zero, add_zero, sub_self]) (by
      convert sub_mem k (aux_lem_9387 (fun _ a _ b => aux_sym_10238 a b) _ a3 _ (aux_sym_4536 hw)) using 1
      generalize A' + e • aux_sym_3549 ℂ w = B
      noncomm_ring)
  simpa using add_mem this a3
def aux_sym_2504.linearMapDef_123 (F : aux_sym_2504) (g r : ℕ) : AuxNs196 g ℚ × aux_sym_2832.aux_sym_8656 g r ℚ × AuxNs4330 r ℚ →ₗ[ℚ] AuxNs196 (g + r) ℚ :=
  ⟨⟨fun p => aux_sym_241 0 p.1 p.2.1 p.2.2, fun p q => by simpa using (F.aux_eq_lem_4391 1 p.1 q.1 p.2.1 q.2.1 p.2.2 q.2.2).symm⟩,
    fun t p => by
      have z0 : aux_sym_241 0 0 (0 : aux_sym_2832.aux_sym_8656 g r ℚ) 0 = 0 := by simpa using (F.aux_eq_lem_4391 (-1) 0 0 (0 : aux_sym_2832.aux_sym_8656 g r ℚ) 0 0 0).symm
      simpa [z0] using (F.aux_eq_lem_4391 t 0 p.1 0 p.2.1 0 p.2.2).symm⟩
theorem aux_sym_2504.mk_iff (F : aux_sym_2504) {𝔨 : Lie g} {B : Submodule ℚ (aux_sym_2832.aux_sym_8656 g r ℚ)} {L} (aux_sym_9805 : AuxNs2322 𝔨 B L) (A) :
    A ∈ aux_sym_2832.mk false 𝔨 B L ↔ ∃ a ∈ 𝔨, ∃ v ∈ B, ∃ S ∈ L, A = aux_sym_241 0 a v S :=
  (((F.m1 g r).2.2.2 false _ _ _ aux_sym_9805).1 A).trans ⟨fun ⟨_, h, k⟩ => h rfl ▸ k, fun k => ⟨0, fun _ => rfl, k⟩⟩

theorem aux_lem_14729 (F : aux_sym_2504) (aux_sym_3490 : aux_sym_1764) : aux_sym_6662.submoduleDef_136 := fun g r T 𝔨 B L aux_sym_9805 aux_sym_9307 hL hB hw T' hT' => by
  have h := aux_sym_9307.1
  have pm := (F.aux_lem_32166 h).2.1
  obtain ⟨w, aux_sym_6643, aux_sym_3055, aux_sym_2416, v, e⟩ := F.aux_lem_21228 h
  have aux_sym_9502 : ∀ A ∈ aux_sym_2832.mk false 𝔨 B L, A * w - w * A ∈ aux_sym_2832.mk false 𝔨 B L := fun A hA => by
    simpa using neg_mem (aux_iff_lem_2036.1 ((F.aux_iff_lem_1782 h aux_sym_9307.2.1).1 aux_sym_9307 aux_sym_6643) A hA)
  let K := (aux_sym_2832.aux_decl_364 T).toSubmodule.comap (F.linearMapDef_123 g r)
  have aux_sym_5336 : ∀ b ∈ B, ∃ S, (0, b, S) ∈ K := fun b hb => by
    let D : Lie (g + r) := aux_decl_596 (fun A => A ∈ aux_sym_187 g r ∧ ∃ m ∈ aux_sym_2832.aux_decl_364 T, A - m ∈ aux_decl_215 g (submoduleDef_146 r))
      ⟨zero_mem _, 0, zero_mem _, by simp⟩
      (fun _ _ ⟨a, m, b, c⟩ ⟨a', m', b', c'⟩ => ⟨add_mem a a', _, add_mem b b', add_sub_add_comm _ _ m m' ▸ add_mem c c'⟩)
      (fun t _ ⟨a, m, b, c⟩ => ⟨LieSubalgebra.smul_mem _ t a, _, LieSubalgebra.smul_mem _ t b,
        smul_sub t _ m ▸ LieSubalgebra.smul_mem _ t c⟩)
      fun _ _ ⟨a, m, b, c⟩ ⟨a', m', b', c'⟩ => ⟨aux_sym_10238 a a', _, aux_sym_10238 b b', by
        convert sub_mem (F.aux_mem_lem_2480 (aux_iff_lem_698.2 a) c') (F.aux_mem_lem_2480 (pm m' b') c) using 1
        noncomm_ring⟩
    have : aux_sym_2974 (submoduleDef_146 r) T ≤ D := sup_le (fun A hA => ⟨aux_iff_lem_698.1 (pm A hA), A, hA, by simp⟩) fun A hA =>
      ⟨aux_iff_lem_698.1 ((F.aux_lem_23028 h aux_lem_11128).2.1 A ((le_sup_right : aux_decl_215 g _ ≤ aux_sym_2974 _ T) hA)), 0, zero_mem _, by simpa using hA⟩
    obtain ⟨-, m, m1, aux_sym_1112⟩ := this (hB b hb)
    obtain ⟨S, -, aux_sym_9946⟩ := ((F.m1 g r).2.2.1 _ _).1 aux_sym_1112
    refine ⟨-S, ?_⟩
    rw [show ((0, b, -S) : AuxNs196 g ℚ × aux_sym_2832.aux_sym_8656 g r ℚ × AuxNs4330 r ℚ) = (0, b, 0) - (0, 0, S) by simp, Submodule.mem_comap, map_sub]
    change aux_sym_241 0 0 b 0 - aux_sym_241 0 0 0 S ∈ _
    rwa [← aux_sym_9946, sub_sub_cancel]
  have aux_sym_5555 : ∀ S ∈ L, (0, 0, S) ∈ K := fun S hS =>
    (Submodule.span_le (p := K.comap (LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inr ℚ _ _))).2 (by
      rintro _ ⟨b, hb, b', hb', rfl⟩
      obtain ⟨S, s⟩ := aux_sym_5336 b hb
      obtain ⟨S', s'⟩ := aux_sym_5336 b' hb'
      have : aux_sym_241 0 0 b S * aux_sym_241 0 0 b' S' - aux_sym_241 0 0 b' S' * aux_sym_241 0 0 b S ∈ aux_sym_2832.aux_decl_364 T := aux_sym_10238 s s'
      rw [F.aux_lem_16282 _ _ _ _ _ _ aux_lem_26010 aux_lem_26010] at this
      change aux_sym_241 0 0 0 (aux_sym_6869 b b') ∈ aux_sym_2832.aux_decl_364 T
      simpa using this) (hL hS)
  have aux_sym_3657 : ∀ b ∈ B, (0, b, 0) ∈ K := fun b hb => by
    obtain ⟨S, s⟩ := aux_sym_5336 b hb
    have s2 : (0, b, aux_sym_6869 b v + (2 : ℚ) • S) ∈ K := (congrArg (· ∈ aux_sym_2832.aux_decl_364 T) (e b S)).mp (aux_sym_10238 s aux_sym_6643)
    obtain ⟨_, -, _, -, S', aux_sym_7098, aux_sym_9858⟩ := (F.mk_iff aux_sym_9805 _).1 (aux_sym_9502 _ ((F.mk_iff aux_sym_9805 _).2
      ⟨0, zero_mem _, b, hb, 0, zero_mem _, rfl⟩))
    rw [e] at aux_sym_9858
    convert add_mem (sub_mem (add_mem s s) s2) (aux_sym_5555 _ aux_sym_7098) using 1
    rw [← (F.aux_lem_4175 aux_sym_9858).2.2]; simp [two_smul]
  have aux_sym_9368 : aux_sym_8626 (aux_sym_8744 T' - aux_sym_8744 T) = aux_sym_267 (aux_sym_822 (aux_sym_358 T') - aux_sym_822 (aux_sym_358 T)) := by rw [aux_eq_lem_6739, eq_of_matrix_lem_208, F.aux_eq_lem_12134 h, F.aux_eq_lem_12134 hT'.1]
  refine ⟨hT'.1, aux_sym_2630 pm aux_sym_6643 aux_sym_3055 aux_sym_2416 (by simpa using (F.aux_lem_31698 hT'.1).aux_sym_60 (F.aux_lem_31698 h)) ?_
    (mem_of_matrix_submodule_lem_21 (U := (aux_sym_2832.mk false 𝔨 B L).toSubmodule) (LinearMap.mulRight ℂ (aux_sym_3549 ℂ w) - LinearMap.mulLeft ℂ (aux_sym_3549 ℂ w)) _
      (fun A hA => ?_) _ hT'.2)⟩
  · let I : Lie g := aux_decl_596 (· ∈ (aux_sym_2832.aux_decl_364 T).toSubmodule.map (linearMapDef_41 ℚ)) (zero_mem _) (fun _ _ => add_mem)
      (fun c _ => Submodule.smul_mem _ c) (by
        rintro _ _ ⟨A, a, rfl⟩ ⟨A', a', rfl⟩
        obtain ⟨_, p⟩ := aux_iff_lem_698.1 (pm A a)
        obtain ⟨_, p'⟩ := aux_iff_lem_698.1 (pm A' a')
        exact ⟨_, aux_sym_10238 a a', (aux_eq_lem_6739 _ _).trans (by rw [aux_eq_lem_16476 p p', aux_eq_lem_16476 p' p]; rfl)⟩)
    have : aux_sym_9078.aux_decl_364 (aux_sym_358 T) ≤ I := ((aux_sym_3490 g).2.2.2.2 _ h.2).2 I ((complex_of_matrix_lem_11 (U := I.toSubmodule)).1
      (F.aux_eq_lem_12134 h ▸ linear_map_iff_of_matrix_submodule_lem.2 fun l => ⟨_, complex_iff_lem_91.1 (F.aux_lem_32166 h).2.2 l, rfl⟩))
    rw [aux_sym_9368]
    refine (complex_of_matrix_lem_11 (U := I.toSubmodule)).2 (aux_sym_7129 this (hw ⟨hT'.1.2, mem_of_complex_lem_198 (aux_lem_4604 (h_step_24355 := aux_sym_1102 r 𝔨) (fun A hA =>
      ⟨aux_iff_lem_698.1 (aux_sym_9307.2.1 A hA), ?_⟩) hT'.2) aux_sym_9368⟩).2)
    obtain ⟨a, ha, _, -, _, -, rfl⟩ := (F.mk_iff aux_sym_9805 _).1 hA
    rwa [F.aux_eq_lem_15271]
  · change aux_sym_3549 ℂ A * aux_sym_3549 ℂ w - aux_sym_3549 ℂ w * aux_sym_3549 ℂ A ∈ _
    rw [← aux_sym_9370, ← aux_sym_9370, ← eq_of_matrix_lem_234]
    obtain ⟨_, p⟩ := aux_iff_lem_698.1 (aux_sym_9307.2.1 A hA)
    obtain ⟨a, -, b, hb, S, hS, s⟩ := (F.mk_iff aux_sym_9805 _).1 (aux_sym_9502 A hA)
    have := congrArg aux_sym_8626 s
    rw [F.aux_eq_lem_15271, aux_eq_lem_6739, aux_eq_lem_16476 p aux_sym_3055, aux_eq_lem_16476 aux_sym_3055 p, aux_sym_2416, mul_zero, zero_mul, sub_self] at this
    rw [s, ← this]
    have k := add_mem (aux_sym_3657 b hb) (aux_sym_5555 S hS)
    simp only [Prod.mk_add_mk, add_zero, zero_add] at k
    exact aux_sym_4536 k

def auxDef_10761 (𝔲 : Sub r) (𝔫 : Lie (g + r)) (T : aux_sym_3628 (g + r)) : Prop := aux_sym_2832.aux_sym_5787 𝔫 T ∧ aux_sym_2832.aux_sym_179 𝔫 T ⊆ aux_sym_2832.aux_sym_179 (aux_sym_2974 𝔲 T) T ∧
  ¬ aux_sym_2832.aux_sym_179 𝔫 T ⊆ aux_sym_2832.aux_sym_179 (aux_decl_215 g 𝔲) T
theorem aux_sym_2504.aux_lem_31109 (F : aux_sym_2504) {𝔲 : Sub r} {α : AuxNs196 (g + r) ℚ} (p : aux_decl_405 α) {𝔫 h_step_31483 : Lie (g + r)} (c : aux_sym_9078.aux_sym_8668 α 𝔫 h_step_31483) {T}
    (h : auxDef_10761 𝔲 𝔫 T) : auxDef_10761 𝔲 h_step_31483 (complexDef_601 α T) := by
  obtain ⟨a1, a2, a3, aux_sym_6438⟩ := F.aux_sym_4723 g r α p
  have m := h.1.1
  refine ⟨((aux_sym_6438 _ _ c).2.2 T m).1 h.1, ?_, fun k => h.2.2 fun x hx => ?_⟩
  · rw [← ((aux_sym_6438 _ _ c).2.2 T m).2.2.1, ← ((aux_sym_6438 _ _ (a3 𝔲 T m)).2.2 T m).2.2.1]; exact Set.image_mono h.2.1
  · rw [← ((aux_sym_6438 _ _ c).2.2 T m).2.2.1, ← ((aux_sym_6438 _ _ (a2 𝔲)).2.2 T m).2.2.1] at k
    obtain ⟨y, hy, e⟩ := k ⟨x, hx, rfl⟩
    have i : ∀ z ∈ aux_sym_10858 g r, complexDef_601 α⁻¹ (complexDef_601 α z) = z := fun z hz => by
      rw [← ((F.aux_sym_3185 g r z hz).2.2.2 α p).2.2 _ a1, nonsing_inv_mul _ (SymplecticGroup.symplectic_det p.1),
        ((F.aux_sym_1247 _).2.2.1 z).1]
    rwa [← i x hx.1, ← e, i y hy.1]
theorem exists_of_det_lem {G : ℕ} {α : AuxNs196 G ℚ} (d : IsUnit α.det) (a : Lie G) : ∃ b, aux_sym_9078.aux_sym_8668 α a b :=
  ⟨aux_decl_596 (fun A => α⁻¹ * A * α ∈ a) (by simp) (fun _ _ h k => by simpa [mul_add, add_mul] using add_mem h k)
    (fun c _ h => by simpa using a.smul_mem c h) fun x y h k => by
      convert aux_sym_10238 h k using 1
      linear_combination (norm := noncomm_ring) α⁻¹ * y * mul_nonsing_inv _ d * x * α - α⁻¹ * x * mul_nonsing_inv _ d * y * α,
    fun A => by
      change _ ↔ α⁻¹ * (α * A * α⁻¹) * α ∈ a
      rw [← mul_assoc, ← mul_assoc, nonsing_inv_mul _ d, one_mul, mul_assoc, nonsing_inv_mul _ d, mul_one]⟩
section
variable {m n k : Type} {P a b : ℕ}
def aux_sym_4484 (K : ℕ) (A : Matrix m n ℚ) : Prop := ∃ B : Matrix m n ℤ, (∀ i j, |B i j| ≤ K) ∧ B.map (Int.cast : ℤ → ℚ) = A
theorem aux_sym_4484.up {A : Matrix m n ℚ} (h : aux_sym_4484 a A) (k : a ≤ b) : aux_sym_4484 b A :=
  h.imp fun _ x => ⟨fun i j => (x.1 i j).trans (by exact_mod_cast k), x.2⟩
theorem aux_sym_4484.mul [Fintype n] {A : Matrix m n ℚ} {B : Matrix n k ℚ} (hn : Fintype.card n ≤ P) (h : aux_sym_4484 (P ^ a) A)
    (k : aux_sym_4484 (P ^ b) B) : aux_sym_4484 (P ^ (a + b + 1)) (A * B) := by
  obtain ⟨A, a1, rfl⟩ := h
  obtain ⟨B, aux_sym_8407, rfl⟩ := k
  refine ⟨A * B, aux_iff_lem_1129.1 (aux_lem_804 (aux_lem_9406 (aux_iff_lem_1129.2 a1) (aux_iff_lem_1129.2 aux_sym_8407)) ?_), Matrix.map_mul (f := Int.castRingHom ℚ)⟩
  rw [pow_succ', pow_add]; exact_mod_cast Nat.mul_le_mul_right _ hn
theorem aux_sym_4484.aux_sym_60 {A B : Matrix m n ℚ} (hP : 2 ≤ P) (h : aux_sym_4484 (P ^ a) A) (k : aux_sym_4484 (P ^ a) B) : aux_sym_4484 (P ^ (a + 1)) (A - B) := by
  obtain ⟨A, a1, rfl⟩ := h
  obtain ⟨B, aux_sym_8407, rfl⟩ := k
  refine ⟨A - B, aux_iff_lem_1129.1 (aux_lem_804 (aux_lem_3376 (aux_iff_lem_1129.2 a1) (aux_iff_lem_1129.2 aux_sym_8407)) ?_), by ext; simp⟩
  rw [pow_succ', ← two_mul]; exact_mod_cast Nat.mul_le_mul_right _ hP
theorem aux_sym_4484.aux_sym_191 {A : Matrix m n ℚ} (h : aux_sym_4484 a A) : aux_sym_4484 a (-A) := by
  obtain ⟨A, a1, rfl⟩ := h
  exact ⟨-A, by simpa using a1, by ext; simp⟩
theorem aux_sym_4484.aux_sym_79 {A : Matrix m n ℚ} (h : aux_sym_4484 a A) : aux_sym_4484 a Aᵀ := by
  obtain ⟨A, a1, rfl⟩ := h
  exact ⟨Aᵀ, fun i j => a1 j i, rfl⟩
theorem aux_sym_4484.smul {A : Matrix m n ℚ} {c : ℕ} (hc : c ≤ P) (h : aux_sym_4484 (P ^ a) A) : aux_sym_4484 (P ^ (a + 1)) ((c : ℚ) • A) := by
  obtain ⟨A, a1, rfl⟩ := h
  refine ⟨(c : ℤ) • A, fun i j => ?_, by ext; simp⟩
  rw [Matrix.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast, pow_succ', Nat.cast_mul]
  exact mul_le_mul (by exact_mod_cast hc) (a1 i j) (abs_nonneg _) (by positivity)
theorem matrix_lem_54 : aux_sym_4484 a (0 : Matrix m n ℚ) := ⟨0, by simp, Matrix.map_zero _ Int.cast_zero⟩
theorem aux_lem_29001 : aux_sym_4484 (P ^ 0) (J (Fin g) ℚ) := ⟨J (Fin g) ℤ, by
  rintro (i | i) (j | j) <;> simp [J, one_apply] <;> split_ifs <;> simp, by
  ext (i | i) (j | j) <;> simp [J, one_apply]⟩
theorem aux_sym_4484.aux_sym_6869 {p q : aux_sym_2832.aux_sym_8656 g r ℚ} (hP : 2 ≤ P) (hn : Fintype.card (aux_sym_6975 g) ≤ P) (h : aux_sym_4484 (P ^ a) p) (k : aux_sym_4484 (P ^ a) q) :
    aux_sym_4484 (P ^ (a + 0 + 1 + a + 1 + 1)) (aux_sym_6869 p q) := ((k.aux_sym_79.mul hn aux_lem_29001).mul hn h).aux_sym_60 hP ((h.aux_sym_79.mul hn aux_lem_29001).mul hn k)
theorem aux_sym_4484.aux_sym_241 {x : AuxNs196 g ℚ} {v : aux_sym_2832.aux_sym_8656 g r ℚ} {S : AuxNs4330 r ℚ} (hP : 2 ≤ P) (hn : Fintype.card (aux_sym_6975 g) ≤ P) (h1 : aux_sym_4484 (P ^ a) x)
    (h2 : aux_sym_4484 (P ^ a) v) (h3 : aux_sym_4484 (P ^ a) S) : aux_sym_4484 (P ^ (a + 0 + 1)) (aux_sym_241 0 x v S) := by
  have u : P ^ a ≤ P ^ (a + 0 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  obtain ⟨Z, aux_sym_7014, aux_sym_619⟩ := (h2.aux_sym_79.mul hn aux_lem_29001).aux_sym_191
  obtain ⟨x, x1, rfl⟩ := h1.up u
  obtain ⟨S, s1, rfl⟩ := h3.up u
  obtain ⟨V, v1, v2⟩ := h2.up u
  rw [aux_sym_2832.aux_sym_241, ← aux_sym_619, ← v2]
  generalize P ^ (a + 0 + 1) = K at *
  refine ⟨reindex (aux_sym_7858 g r) (aux_sym_7858 g r) (fromBlocks x (fromCols 0 V) (fromRows Z 0) (fromBlocks 0 S 0 0)), fun i j => ?_, ?_⟩
  · obtain ⟨i, rfl⟩ := (aux_sym_7858 g r).surjective i
    obtain ⟨j, rfl⟩ := (aux_sym_7858 g r).surjective j
    rcases i with i | i | i <;> rcases j with j | j | j <;> simp [x1, s1, v1, aux_sym_7014]
  · ext i j
    obtain ⟨i, rfl⟩ := (aux_sym_7858 g r).surjective i
    obtain ⟨j, rfl⟩ := (aux_sym_7858 g r).surjective j
    rcases i with i | i | i <;> rcases j with j | j | j <;> simp [aux_sym_7739]
end

end aux_sym_2832.aux_sym_7288.G
