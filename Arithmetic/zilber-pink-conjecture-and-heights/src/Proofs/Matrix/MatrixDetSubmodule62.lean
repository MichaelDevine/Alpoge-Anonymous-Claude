import Proofs.Matrix.MatrixSubmoduleLinearMapEq32
import Proofs.Matrix.MatrixTraceSubmoduleLe3
import Proofs.Matrix.MatrixDetSubmodule54
import Proofs.Scheme.SchemeDerivationMvpoly
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_7288.G
open Matrix Complex aux_sym_9078 Filter Topology
open aux_sym_9078.aux_sym_5475 (aux_sym_2041 auxDef_13176)
open aux_sym_9078.aux_sym_6091 (aux_sym_5701 aux_sym_4569 AuxStruct302 auxDef_6169 aux_decl_677 aux_sym_7674 submoduleDef_133 aux_sym_4596 auxDef_6215 aux_sym_192 aux_sym_907 AuxNs457)
open aux_sym_9078.aux_sym_6091.G hiding aux_decl_215 aux_sym_216
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def auxDef_9037 (𝔪 : Lie (g + r)) : Lie ((g + g) + (r + r)) := aux_decl_596 (fun Y => aux_sym_6682 false true Y = 0 ∧ aux_sym_6682 true false Y = 0 ∧
    aux_sym_6682 true true Y ∈ 𝔪) ⟨rfl, rfl, zero_mem _⟩
  (fun a b h k => by
    simp only [aux_eq_lem_14594, h.1, h.2.1, k.1, k.2.1, add_zero, true_and]; exact add_mem h.2.2 k.2.2)
  (fun c a h => by simp only [aux_eq_lem_8540, h.1, h.2.1, smul_zero, true_and]; exact 𝔪.smul_mem c h.2.2)
  fun a b h k => by
    simp only [aux_eq_lem_6907, aux_eq_lem_12757, h.1, h.2.1, k.1, k.2.1, mul_zero, zero_mul, add_zero, zero_add, sub_self, true_and]
    exact aux_sym_10238 h.2.2 k.2.2
theorem aux_mem_lem_1590 {𝔪 : Lie (g + r)} {Y} (h : Y ∈ aux_sym_2832.aux_sym_13 (auxDef_9037 𝔪)) : aux_sym_6682 true true Y ∈ aux_sym_2832.aux_sym_13 𝔪 :=
  complex_iff_lem_91.2 fun l => (complex_iff_lem_91.1 h l).2.2
def aux_sym_1102 (r : ℕ) (𝔪 : Lie g) : Lie (g + r) := aux_decl_596 (fun A => (∃ c, aux_sym_7290 c A) ∧ aux_sym_8626 A ∈ 𝔪) ⟨⟨0, aux_lem_15934⟩, zero_mem _⟩
  (fun _ _ h k => ⟨add_mem (S := Lie _) (s := aux_sym_187 g r) h.1 k.1, add_mem h.2 k.2⟩)
  (fun c _ h => ⟨(aux_sym_187 g r).smul_mem c h.1, 𝔪.smul_mem c h.2⟩)
  fun _ _ ⟨⟨_, a⟩, h⟩ ⟨⟨_, b⟩, k⟩ => ⟨⟨_, a.aux_sym_1028 b⟩, by rw [aux_eq_lem_6739, aux_eq_lem_16476 a b, aux_eq_lem_16476 b a]; exact aux_sym_10238 h k⟩
theorem mem_of_complex_lem_198 {𝔪 : Lie g} {Y : AuxNs196 (g + r) ℂ} {X : AuxNs196 g ℝ} (h : Y ∈ aux_sym_2832.aux_sym_13 (aux_sym_1102 r 𝔪)) (e : aux_sym_8626 Y = aux_sym_267 X) : X ∈ aux_sym_4713 𝔪 :=
  (complex_of_matrix_lem_11 (U := 𝔪.toSubmodule)).1 (e ▸ linear_map_iff_of_matrix_submodule_lem.2 fun l => (complex_iff_lem_91.1 h l).2)
theorem of_det_lem_28 {G : ℕ} {α : AuxNs196 G ℚ} (d : IsUnit α.det) {a b : Lie G} (h : aux_sym_9078.aux_sym_8668 α a b) : aux_sym_9078.aux_sym_8668 α⁻¹ b a := fun A => by
  rw [h, nonsing_inv_nonsing_inv _ d, ← mul_assoc, ← mul_assoc, mul_nonsing_inv _ d, one_mul, mul_assoc,
    mul_nonsing_inv _ d, mul_one]
theorem aux_lem_11128 : aux_sym_9860 (submoduleDef_146 r) := fun S hS => by
  induction hS using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact isSymm_zero
  | add x y _ _ a b => exact a.add b
  | smul c x _ a => exact a.smul c
namespace aux_sym_2504
variable (F : aux_sym_2504) {T : aux_sym_3628 (g + r)} {𝔲 : Sub r}
include F
theorem aux_sym_3763 (aux_sym_3029 : traceSubmoduleComplexDef) (g r : ℕ) {c : ℝ} (hc : 0 < c) : ∃ e : ℕ, ∀ (a : Bool → aux_sym_3628 (g + r)) (N : ℕ), (∀ j, auxDef_12497 c (a j)) →
    aux_sym_1601 (aux_sym_10014 ⊥ (aux_sym_151 a)) N → ∃ 𝔮, aux_sym_1601 𝔮 ((N + 2) ^ e) ∧ aux_sym_2832.aux_decl_364 (a true) ≤ 𝔮 ∧ 𝔮 ≤ aux_sym_10014 ⊥ (a true) ∧
      ∀ T : Bool → aux_sym_3628 (g + r), (∀ j, T j ∈ aux_sym_10858 g r) → aux_sym_2832.aux_sym_7570 (aux_sym_10014 ⊥ (aux_sym_151 a)) (aux_sym_151 T) → aux_sym_8744 (T true) ∈ aux_sym_2832.aux_sym_13 (aux_sym_2832.aux_decl_364 (a true)) := by
  obtain ⟨e, aux_sym_3029⟩ := aux_sym_3029 (g + g) (r + r) c hc
  refine ⟨e, fun a N ha sz => ?_⟩
  obtain ⟨m, gb⟩ := F.aux_eq_lem_12623 fun j => (ha j).1
  have ad := F.aux_lem_18207 m aux_lem_21913
  obtain ⟨h, _, h1, h2, -⟩ := aux_sym_3029 _ _ N (((F.aux_sym_629 g r g r).1 _ _).2.1 c (ha false) (ha true)) ad sz
  have aux_sym_8407 : aux_sym_8744 (aux_sym_151 a) ∈ aux_sym_2832.aux_sym_13 (auxDef_9037 (aux_sym_2832.aux_decl_364 (a true))) := complex_iff_lem_91.2 fun l => by
    rw [gb, aux_lem_7538 _ (map_zero l)]
    exact ⟨aux_eq_lem_1508 _ _ _, aux_eq_lem_1508 _ _ _, by rw [aux_eq_lem_1508, if_pos rfl]; exact complex_iff_lem_91.1 (F.aux_lem_32166 (ha true).1).2.2 l⟩
  have aux_sym_6691 : aux_sym_2974 ⊥ (aux_sym_151 a) ≤ auxDef_9037 (aux_sym_2832.aux_decl_364 (a true)) := sup_le (F.aux_le_lem_7911 m aux_sym_8407) (aux_le_lem_1857 _)
  let 𝔮 : Lie (g + r) := aux_decl_596 (fun A => ∃ Y ∈ aux_sym_10014 ⊥ (aux_sym_151 a) ⊓ auxDef_9037 ⊤, aux_sym_6682 true true Y = A) ⟨0, zero_mem _, rfl⟩
    (by rintro _ _ ⟨Y, h, rfl⟩ ⟨Z, k, rfl⟩; exact ⟨_, add_mem h k, rfl⟩)
    (by rintro c _ ⟨Y, h, rfl⟩; exact ⟨_, LieSubalgebra.smul_mem _ c h, rfl⟩) (by
      rintro _ _ ⟨Y, h, rfl⟩ ⟨Z, k, rfl⟩
      exact ⟨_, aux_sym_10238 h k, by rw [aux_eq_lem_6907, aux_eq_lem_12757, aux_eq_lem_12757, h.2.1, k.2.1]; simp⟩)
  have aux_sym_1323 : ∀ Y ∈ aux_sym_10014 ⊥ (aux_sym_151 a), aux_sym_6682 true true Y ∈ 𝔮 := fun Y hY => by
    obtain ⟨aux_sym_2778, y2⟩ := aux_lem_25848.1 hY
    obtain ⟨d, y2⟩ := aux_iff_lem_698.1 y2
    refine ⟨aux_decl_170 fun j => aux_sym_6682 j j Y, ⟨aux_lem_25848.2 ⟨fun b hb => ?_, aux_iff_lem_698.2 ⟨d, aux_lem_14277 y2.aux_sym_6682⟩⟩, aux_eq_lem_1508 _ _ _, aux_eq_lem_1508 _ _ _,
      trivial⟩, aux_eq_lem_1508 _ _ _⟩
    obtain ⟨aux_sym_5336, aux_sym_5555, -⟩ := aux_sym_6691 hb
    obtain ⟨aux_sym_3657, aux_sym_9236, -⟩ := aux_sym_6691 (aux_sym_2778 b hb)
    refine (congrArg (· ∈ aux_sym_2974 ⊥ (aux_sym_151 a)) (aux_eq_lem_9982 fun s t => ?_)).mpr (aux_sym_2778 b hb)
    rw [aux_eq_lem_6907, aux_eq_lem_13399, aux_eq_lem_11354]
    cases s <;> cases t
    · rw [aux_eq_lem_6907, aux_eq_lem_12757, aux_eq_lem_12757, aux_sym_5336, aux_sym_5555]; simp
    · rw [aux_sym_5336, aux_sym_3657]; simp
    · rw [aux_sym_5555, aux_sym_9236]; simp
    · rw [aux_eq_lem_6907, aux_eq_lem_12757, aux_eq_lem_12757, aux_sym_5336, aux_sym_5555]; simp
  refine ⟨𝔮, ⟨1, aux_sym_9937, ?_⟩, F.aux_le_lem_7911 (ha true).1 (complex_iff_lem_91.2 fun l => ?_), ?_, fun T hT k => ?_⟩
  · rintro _ ⟨Y, hY, rfl⟩
    have aux_sym_2778 : Y ∈ Submodule.span ℚ (Set.range fun k => aux_sym_345 (h k)) := mem_of_matrix_submodule_lem_8 (K := ℂ) (Submodule.span_le.2
      (by rintro _ ⟨k, rfl⟩; exact aux_sym_8489 (Submodule.subset_span ⟨k, rfl⟩)) (h2.le (aux_sym_4536 hY.1)))
    refine (Submodule.mem_comap (f := linearMapDef_38 true true)).1 (Submodule.span_le.2 ?_ aux_sym_2778)
    rintro _ ⟨k, rfl⟩
    exact Submodule.subset_span ⟨aux_sym_1323 _ (mem_of_matrix_submodule_lem_8 (K := ℂ) (U := (aux_sym_10014 ⊥ (aux_sym_151 a)).toSubmodule)
      (h2.ge (Submodule.subset_span ⟨k, rfl⟩))), aux_sym_6682 true true (h k), fun i j => by exact_mod_cast (h1 k _ _).1,
      (aux_sym_10022 _).symm⟩
  · have := aux_sym_1323 _ (complex_iff_lem_91.1 ad.2.2 l)
    rwa [gb, aux_lem_7538 _ (map_zero l), aux_eq_lem_1508, if_pos rfl] at this
  · rintro _ ⟨Y, hY, rfl⟩
    have := aux_mem_lem_1590 (aux_lem_4604 aux_sym_6691 (F.mem_of_complex_lem_176 m aux_lem_21913 (aux_sym_4536 hY.1)))
    rw [gb, aux_eq_lem_6907, aux_eq_lem_13399, aux_eq_lem_11354] at this
    exact F.mem_of_complex_lem_134 (ha true).1 aux_lem_21913 (aux_iff_lem_698.2 ((aux_iff_lem_698.1 (aux_lem_25848.1 hY.1).2).imp fun _ h => h.aux_sym_6682 true))
      (aux_lem_4604 (le_sup_left.trans (F.aux_le_lem_6824 (ha true).1 aux_lem_21913)) this)
  · have := aux_mem_lem_1590 (F.aux_sym_94 m k aux_sym_8407)
    rwa [(F.aux_eq_lem_12623 hT).2, aux_eq_lem_1508, if_pos rfl] at this
theorem aux_le_lem_4968 (aux_sym_3490 : aux_sym_1764) (h : T ∈ aux_sym_10858 g r) (u : aux_sym_9860 𝔲) : aux_sym_2974 𝔲 T ≤ aux_sym_1102 r (aux_sym_9078.aux_decl_364 (aux_sym_358 T)) :=
  sup_le (F.aux_le_lem_7911 h (complex_iff_lem_91.2 fun l => ⟨⟨_, (F.aux_lem_31698 h).aux_sym_2765 l⟩, by
    change (aux_sym_8626 (aux_sym_8744 T)).map l ∈ _
    rw [F.aux_eq_lem_12134 h]
    exact linear_map_iff_of_matrix_submodule_lem.1 ((complex_of_matrix_lem_11 (U := (aux_sym_9078.aux_decl_364 (aux_sym_358 T)).toSubmodule)).2 ((aux_sym_3490 g).2.2.2.2 _ h.2).1.2.2) l⟩)) fun x hx =>
    ⟨aux_iff_lem_698.1 ((F.aux_lem_23028 h u).2.1 x ((le_sup_right : aux_decl_215 g 𝔲 ≤ aux_sym_2974 𝔲 T) hx)), by
      obtain ⟨S, -, rfl⟩ := ((F.m1 g r).2.2.1 𝔲 x).1 hx
      rw [F.aux_eq_lem_15271]; exact zero_mem _⟩
theorem aux_mem_lem_2246 (aux_sym_3490 : aux_sym_1764) (h : T ∈ aux_sym_10858 g r) (u : aux_sym_9860 𝔲) {A} (hA : A ∈ aux_sym_10014 𝔲 T) : aux_sym_8626 A ∈ (aux_sym_9078.aux_decl_364 (aux_sym_358 T)).normalizer := by
  obtain ⟨c, hc⟩ := aux_iff_lem_698.1 (aux_lem_25848.1 hA).2
  refine aux_sym_2804 aux_sym_3490 h.2 (mem_of_complex_lem_198 (aux_lem_4604 (F.aux_le_lem_4968 aux_sym_3490 h u) (F.mem_of_complex_lem_176 h u (aux_sym_4536 hA))) ?_)
  rw [aux_eq_lem_6739, aux_eq_lem_16476 hc.aux_sym_3549 (F.aux_lem_31698 h), aux_eq_lem_16476 (F.aux_lem_31698 h) hc.aux_sym_3549, F.aux_eq_lem_12134 h, eq_of_matrix_lem_208, aux_lem_7235, aux_lem_7235, complex_eq_of_matrix_lem_76]; rfl
theorem aux_eq_lem_4391 (t : ℚ) (a a' : AuxNs196 g ℚ) (v v' : aux_sym_2832.aux_sym_8656 g r ℚ) (S S' : AuxNs4330 r ℚ) :
    aux_sym_241 0 a v S + t • aux_sym_241 0 a' v' S' = aux_sym_241 0 (a + t • a') (v + t • v') (S + t • S') := by
  simpa only [mul_zero, add_zero] using ((F.m1 g r).1 ℚ 0 0 t a a' v v' S S').1
theorem aux_lem_4175 {c c' : ℚ} {a a' : AuxNs196 g ℚ} {v v' : aux_sym_2832.aux_sym_8656 g r ℚ} {S S' : AuxNs4330 r ℚ} (h : aux_sym_241 c a v S = aux_sym_241 c' a' v' S') :
    a = a' ∧ v = v' ∧ S = S' := (((F.m1 g r).1 ℚ c c' 0 a a' v v' S S').2.1.1 h).2
theorem aux_lem_21228 (h : T ∈ aux_sym_10858 g r) : ∃ w ∈ aux_sym_2832.aux_decl_364 T, aux_sym_7290 (-1) w ∧ aux_sym_8626 w = 0 ∧ ∃ v, ∀ (b : aux_sym_2832.aux_sym_8656 g r ℚ) S,
    aux_sym_241 0 0 b S * w - w * aux_sym_241 0 0 b S = aux_sym_241 0 0 b (aux_sym_6869 b v + (2 : ℚ) • S) := by
  obtain ⟨w, aux_sym_6643, aux_sym_3055, aux_sym_2416⟩ := F.aux_lem_3931 h
  obtain ⟨v, S', -, -, e⟩ := F.aux_lem_3344 aux_sym_3055
  refine ⟨w, aux_sym_6643, aux_sym_3055, aux_sym_2416, v, fun b S => ?_⟩
  rw [e, aux_sym_2416, F.aux_lem_16282 _ _ _ _ _ _ aux_lem_26010 aux_lem_26010]
  simp
theorem aux_mem_lem_1561 (h : T ∈ aux_sym_10858 g r) {b : aux_sym_2832.aux_sym_8656 g r ℚ} {S} (k : aux_sym_241 0 0 b S ∈ aux_sym_10014 𝔲 T) : ∃ S', aux_sym_241 0 0 b S' ∈ aux_sym_2974 𝔲 T := by
  obtain ⟨w, aux_sym_6643, -, -, v, e⟩ := F.aux_lem_21228 h
  exact ⟨_, e b S ▸ (aux_lem_25848.1 k).1 w ((le_sup_left : aux_sym_2832.aux_decl_364 T ≤ aux_sym_2974 𝔲 T) aux_sym_6643)⟩
theorem aux_mem_lem_1593 (h : T ∈ aux_sym_10858 g r) {b : aux_sym_2832.aux_sym_8656 g r ℚ} {S} (k : aux_sym_241 0 0 b S ∈ aux_sym_2974 (submoduleDef_146 r) T) :
    aux_sym_241 0 0 b 0 ∈ aux_sym_2974 (submoduleDef_146 r) T := by
  obtain ⟨c, hc⟩ := aux_iff_lem_698.1 ((F.aux_lem_23028 h aux_lem_11128).2.1 _ k)
  obtain ⟨v, S', -, s, e⟩ := F.aux_lem_3344 hc
  have := add_mem k (LieSubalgebra.smul_mem _ (-1) ((le_sup_right : aux_decl_215 g _ ≤ aux_sym_2974 (submoduleDef_146 r) T)
    (((F.m1 g r).2.2.1 _ _).2 ⟨S, Submodule.subset_span ((F.aux_lem_4175 e).2.2 ▸ s), rfl⟩)))
  rw [F.aux_eq_lem_4391] at this
  simpa using this
theorem aux_sym_6713 (b : aux_sym_2832.aux_sym_8656 g r ℚ) {c : AuxNs4330 r ℚ} (hc : c.IsSymm) : aux_decl_405 (aux_sym_175 1 b c) ∧ IsUnit (aux_sym_175 1 b c).det ∧
    (∀ a v S, aux_sym_2941 a → aux_sym_175 1 b c * aux_sym_241 0 a v S * (aux_sym_175 1 b c)⁻¹ =
      aux_sym_241 0 a (v - a * b) (S + aux_sym_6869 b v - (2 : ℚ)⁻¹ • aux_sym_6869 b (a * b))) ∧
    ∀ T ∈ aux_sym_10858 g r, complexDef_601 (aux_sym_175 1 b c)⁻¹ T ∈ aux_sym_10858 g r ∧ complexDef_601 (aux_sym_175 1 b c) (complexDef_601 (aux_sym_175 1 b c)⁻¹ T) = T ∧
      aux_sym_358 (complexDef_601 (aux_sym_175 1 b c)⁻¹ T) = aux_sym_358 T ∧ aux_sym_4028 (complexDef_601 (aux_sym_175 1 b c)⁻¹ T) = aux_sym_4028 T - aux_sym_4062 b := by
  obtain ⟨a1, -, a3⟩ := (F.aux_sym_1112 g r).1 ℚ
  have p : aux_decl_405 (aux_sym_175 1 b c) := (a1 _).2 ⟨1, one_mem _, b, c, hc, rfl⟩
  have d := SymplecticGroup.symplectic_det p.1
  refine ⟨p, d, fun a v S h => ?_, fun T h => ?_⟩
  · rw [(a3 1 (one_mem _) b c).2.2 0 a v S h, mul_assoc, mul_nonsing_inv _ d]; simp
  · obtain ⟨m, -, k⟩ := (F.aux_sym_3185 g r T h).2.2.2 _ (F.aux_sym_4723 g r _ p).1
    have e := k _ p
    rw [mul_nonsing_inv _ d, ((F.aux_sym_1247 _).2.2.1 T).1] at e
    refine ⟨m, e.symm, ?_⟩
    generalize complexDef_601 (aux_sym_175 1 b c)⁻¹ T = T' at m e
    obtain ⟨aux_sym_8407, aux_sym_6691, -⟩ := (F.aux_sym_9946 g r).1 T' m
    have e2 := ((F.aux_sym_9946 g r).2.1 _ m.2 (aux_sym_4028 T') _ aux_sym_6691).2.2.2.2 1 (one_mem _) b c hc
    rw [show toR (1 : AuxNs196 g ℚ) = 1 from matrix_eq_lem_314, Matrix.one_mul, ((F.aux_sym_1247 _).2.2.1 _).1] at e2
    have aux_sym_7858 := (F.aux_sym_9946 g r).2.1 _ m.2 (aux_sym_4028 T' + aux_sym_4062 b) (aux_sym_9323 T' + aux_sym_267 (aux_sym_4062 c + (2 : ℝ)⁻¹ • aux_sym_6869 (aux_sym_4062 b) (aux_sym_4028 T')))
      (aux_sym_6691.add (((hc.map _).add (((F.m1 g r).1 ℝ 0 0 0 0 0 _ _ 0 0).2.2.2.1.smul _)).map _))
    rw [e, ← congrArg (complexDef_601 (aux_sym_175 1 b c)) aux_sym_8407]
    exact ⟨((congrArg aux_sym_358 e2).trans aux_sym_7858.2.1).symm, eq_sub_of_add_eq ((congrArg aux_sym_4028 e2).trans aux_sym_7858.2.2.1).symm⟩
end aux_sym_2504
theorem aux_lem_7145 {m n k : Type} [Fintype n] {U : Submodule ℚ (Matrix n k ℚ)} {ε : Matrix m n ℚ} {e : Matrix m n ℤ}
    {q N K N' : ℕ} (hq : 0 < q) (he : e.map (Int.cast : ℤ → ℚ) = (q : ℚ) • ε) (b : aux_sym_5701 K e) (h : AuxNs4273 U N)
    (le : Fintype.card n * (K * N) ≤ N') : AuxNs4273 (U.map (aux_sym_3102 ε)) N' := by
  rintro _ ⟨A, hA, rfl⟩
  refine (Submodule.mem_comap (f := aux_sym_3102 ε)).1 (Submodule.span_le.2 ?_ (h hA))
  rintro _ ⟨a, B, hB, rfl⟩
  refine Submodule.mem_comap.2 ((Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 hq.ne')).1 (Submodule.subset_span
    ⟨Submodule.smul_mem _ _ (Submodule.mem_map_of_mem a), e * B, aux_iff_lem_1129.1 (aux_lem_804 (aux_lem_9406 b (aux_iff_lem_1129.2 hB)) (by exact_mod_cast le)), ?_⟩))
  rw [show (e * B).map (Int.cast : ℤ → ℚ) = _ from Matrix.map_mul (f := Int.castRingHom ℚ)]
  exact (congrArg (· * _) he).trans (Matrix.smul_mul _ _ _)

end aux_sym_2832.aux_sym_7288.G
