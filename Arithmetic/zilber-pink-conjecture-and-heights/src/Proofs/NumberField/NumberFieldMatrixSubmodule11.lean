import Proofs.NumberField.NumberFieldMatrixSubmoduleIff4
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_6662
open Matrix Complex aux_sym_9078 NumberField
open aux_sym_2832.aux_sym_7288 (AuxStruct297 complexDef_631 aux_sym_9507 aux_sym_638 aux_sym_9860 auxDef_11161 auxDef_12950 auxDef_13032 auxDef_14249 numberFieldFinrankRingHomDef_39 auxDef_6 submoduleDef_146 ht aux_sym_7418 complexDef_221 AuxNs3849 aux_sym_7939 numberFieldComplexDef_9 aux_sym_10314 complexDef_463 AuxNs104 aux_sym_9930 aux_sym_7848)
open aux_sym_2832.aux_sym_2594 (aux_sym_9152 aux_sym_2926 Ext AuxNs474 aux_sym_6067 aux_sym_5841 numberFieldFinrankFinsetDef_15 traceFinrankDef_2)
open aux_sym_2832.aux_sym_7288.G (aux_sym_3549 aux_sym_8489 mem_of_matrix_submodule_lem_21 linear_map_iff_of_matrix_submodule_lem mem_of_matrix_submodule_lem_8 mem_of_matrix_submodule_lem_16 aux_decl_596 aux_sym_10238 aux_iff_lem_2036 aux_sym_4684 aux_sym_154 pp aux_sym_7290)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

def aux_sym_9054 {R : Type} [CommRing R] (f : Fin g₀ → Fin g) : AuxNs196 g R →ₗ[R] AuxNs196 g₀ R where
  toFun A := A.submatrix (Sum.map f f) (Sum.map f f)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
theorem aux_eq_lem_9345 {R : Type} [CommRing R] (f : Fin g₀ → Fin g) (A : AuxNs196 g R) : aux_sym_9054 f A = (aux_decl_62 R f)ᵀ * A * aux_decl_62 R f := by
  rw [eq_of_matrix_lem_68, eq_of_matrix_lem_60]; rfl
theorem aux_eq_lem_2724 {R : Type} [CommRing R] {f : Fin g₀ → Fin g} (hf : Function.Injective f) (A : AuxNs196 g₀ R) :
    aux_sym_9054 f (up f A) = A := (aux_eq_lem_9345 _ _).trans (aux_lem_30899 hf A)
theorem aux_eq_lem_12088 {R : Type} [Field R] (f : Fin g₀ → Fin g) (c : R) (a : AuxNs196 g R) (v : aux_sym_2832.aux_sym_8656 g r R) (S : AuxNs4330 r R) :
    aux_sym_9054 (ih r f) (aux_sym_241 c a v S) = aux_sym_241 c (aux_sym_9054 f a) ((aux_decl_62 R f)ᵀ * v) S := by
  have e : ∀ x, Sum.map (ih r f) (ih r f) (aux_sym_7858 g₀ r x) = aux_sym_7858 g r (Sum.map (Sum.map f f) id x) := by
    rintro ((x | x) | x | x) <;> simp [aux_sym_7858, ih]
  have w : ((aux_decl_62 R f)ᵀ * v)ᵀ * J (Fin g₀) R = (vᵀ * J (Fin g) R).submatrix id (Sum.map f f) := by
    rw [← eq_of_matrix_lem_68, transpose_mul, transpose_transpose, Matrix.mul_assoc, Matrix.mul_assoc, aux_eq_lem_4331]
  ext x y
  obtain ⟨x, rfl⟩ := (aux_sym_7858 g₀ r).surjective x
  obtain ⟨y, rfl⟩ := (aux_sym_7858 g₀ r).surjective y
  change aux_sym_241 c a v S _ _ = _
  rw [e, e, aux_sym_241, aux_sym_241, aux_eq_lem_305, aux_eq_lem_305, w, eq_of_matrix_lem_60]
  rcases x with x | x | x <;> rcases y with y | y | y <;> rfl
theorem aux_eq_lem_979 {R : Type} [Field R] {f : Fin g₀ → Fin g} {h : Fin g₁ → Fin g} (d : ∀ a b, f a ≠ h b) (c : R)
    (a : AuxNs196 g₁ R) (v : aux_sym_2832.aux_sym_8656 g₁ r R) (S : AuxNs4330 r R) : aux_sym_9054 (ih r f) (up (ih r h) (aux_sym_241 c a v S)) = aux_sym_241 c 0 0 S := by
  rw [aux_eq_lem_14500, aux_eq_lem_12088, aux_eq_lem_9345, up, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, aux_eq_zero_lem_962 d]
  simp
theorem aux_eq_lem_13132 (f : Fin g₀ → Fin g) (A : AuxNs196 g ℚ) : aux_sym_9054 f (aux_sym_2832.toC A) = aux_sym_2832.toC (aux_sym_9054 f A) := rfl
theorem eq_of_linear_map_complex_lem_4 (l : ℂ →ₗ[ℚ] ℚ) (c : ℂ) (a : AuxNs196 g ℂ) (v : aux_sym_2832.aux_sym_8656 g r ℂ) (S : AuxNs4330 r ℂ) :
    (aux_sym_241 c a v S).map l = aux_sym_241 (l c) (a.map l) (v.map l) (S.map l) := aux_eq_lem_12282 c a v S l.toAddMonoidHom
theorem complex_eq_lem_538 (c : ℚ) (a : AuxNs196 g ℚ) (v : aux_sym_2832.aux_sym_8656 g r ℚ) (S : AuxNs4330 r ℚ) :
    aux_sym_2832.toC (aux_sym_241 c a v S) = aux_sym_241 (c : ℂ) (aux_sym_3549 ℂ a) (aux_sym_3549 ℂ v) (aux_sym_3549 ℂ S) := aux_eq_lem_12282 c a v S (Rat.castHom ℂ).toAddMonoidHom
theorem aux_lem_6210 {K : Type} [Field K] [CharZero K] {𝔲 : Sub r} (h : aux_sym_9860 𝔲) {S : AuxNs4330 r K} (x : S ∈ aux_sym_9204 K 𝔲) : S.IsSymm := by
  induction x using Submodule.span_induction with
  | mem x hx => obtain ⟨A, hA, rfl⟩ := hx; exact (h A hA).map _
  | zero => exact isSymm_zero
  | add x y _ _ a b => exact a.add b
  | smul c x _ a => exact a.smul c
theorem le_of_matrix_submodule_lem_2 {K m n : Type} [Field K] {U V : Submodule ℚ (Matrix m n ℚ)} (h : U ≤ V) : aux_sym_9204 K U ≤ aux_sym_9204 K V :=
  Submodule.span_mono (Set.image_mono h)
theorem aux_lem_4997 (a : Fin g₀) (b : Fin g₁) : Fin.castAdd g₁ a ≠ Fin.natAdd g₀ b := fun e => by
  have := congrArg Fin.val e
  have := a.2
  simp at *; omega
theorem aux_ne_lem_107 {f : Fin g₀ → Fin g} {h : Fin g₁ → Fin g} (d : ∀ a b, f a ≠ h b) (a : Fin g₀) (b : Fin (g₁ + r)) :
    (Fin.castAdd r ∘ f) a ≠ ih r h b := by
  induction b using Fin.addCases
  · simpa [ih] using d _ _
  · simpa [ih] using aux_lem_4997 _ _

section
variable (E : Ext)
include E
theorem aux_iff_lem_1976 {𝔲 : Sub r} {A : AuxNs196 (g + r) ℚ} : A ∈ aux_decl_215 g 𝔲 ↔ ∃ S ∈ 𝔲, A = aux_sym_241 0 0 0 S := (E.aux_sym_2765.1 g r).2.2.1 𝔲 A
theorem complex_iff_lem_92 {𝔲 : Sub r} {Y : AuxNs196 (g + r) ℂ} : Y ∈ aux_sym_2832.aux_sym_13 (aux_decl_215 g 𝔲) ↔ ∃ S ∈ aux_sym_9204 ℂ 𝔲, Y = aux_sym_241 0 0 0 S := by
  refine ⟨fun h => ?_, fun ⟨S, x, e⟩ => complex_iff_lem_91.2 fun l => (aux_iff_lem_1976 E).2 ⟨_, linear_map_iff_of_matrix_submodule_lem.1 x l, by rw [e, eq_of_linear_map_complex_lem_4]; simp⟩⟩
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, a, rfl⟩ := hx
    obtain ⟨S, s, rfl⟩ := (aux_iff_lem_1976 E).1 a
    exact ⟨_, aux_sym_8489 s, by rw [complex_eq_lem_538]; simp⟩
  | zero => exact ⟨0, zero_mem _, (aux_eq_zero_lem_727 E.aux_sym_2765.1).symm⟩
  | add x y _ _ a b =>
    obtain ⟨S, s, rfl⟩ := a
    obtain ⟨S', s', rfl⟩ := b
    exact ⟨_, add_mem s s', by simp [aux_sym_7463 _ _ _ _ _ _ _ _ E.aux_sym_2765.1]⟩
  | smul c x _ a =>
    obtain ⟨S, s, rfl⟩ := a
    exact ⟨_, Submodule.smul_mem _ c s, by simp [aux_sym_7385 _ _ _ _ _ E.aux_sym_2765.1]⟩
theorem shift {T : aux_sym_3628 (g + r)} (hT : T ∈ aux_sym_10858 g r) {S : aux_sym_3628 r} (hS : S.IsSymm) : T + aux_sym_161 g S ∈ aux_sym_10858 g r ∧
    aux_sym_358 (T + aux_sym_161 g S) = aux_sym_358 T ∧ aux_sym_4028 (T + aux_sym_161 g S) = aux_sym_4028 T ∧ aux_sym_9323 (T + aux_sym_161 g S) = aux_sym_9323 T + S ∧
    aux_sym_8744 (T + aux_sym_161 g S) = aux_sym_8744 T + aux_sym_241 0 0 0 ((2 * I) • S) := by
  obtain ⟨m1, -, aux_sym_9946, aux_sym_3185, -⟩ := E.aux_sym_2765
  obtain ⟨-, a, -, b⟩ := (aux_sym_9946 g r).1 T hT
  obtain ⟨c, d, e, f, -⟩ := (aux_sym_9946 g r).2.1 (aux_sym_358 T) hT.2 (aux_sym_4028 T) _ (a.add hS)
  rw [b]
  refine ⟨c, d, e, f, ?_⟩
  rw [(aux_sym_3185 g r _ c).2.2.1, (aux_sym_3185 g r T hT).2.2.1, aux_sym_7463 _ _ _ _ _ _ _ _ m1, d, e, f]
  simp only [add_zero, smul_add]
  congr 1
  abel
theorem aux_sym_9066 {T : aux_sym_3628 (g + r)} (hT : T ∈ aux_sym_10858 g r) {S : aux_sym_3628 r} (hS : S.IsSymm) :
    ∃ X ∈ aux_sym_10858 g r, aux_sym_8744 X = aux_sym_8744 T + aux_sym_241 0 0 0 S := by
  obtain ⟨a, -, -, -, b⟩ := shift E hT (hS.smul (2 * I)⁻¹)
  exact ⟨_, a, by rw [b, smul_inv_smul₀ (by simp)]⟩
theorem aux_eq_lem_11055 {T : aux_sym_3628 (g + r)} (hT : T ∈ aux_sym_10858 g r) : ∃ v S, S.IsSymm ∧ aux_sym_8744 T = aux_sym_241 I (aux_sym_267 (aux_sym_822 (aux_sym_358 T))) v S ∧
    aux_sym_8744 T - I • aux_sym_2832.toC (aux_sym_237 g r) = aux_sym_241 0 (aux_sym_267 (aux_sym_822 (aux_sym_358 T))) v S := by
  obtain ⟨m1, -, aux_sym_9946, aux_sym_3185, -⟩ := E.aux_sym_2765
  refine ⟨_, _, ?_, (aux_sym_3185 g r T hT).2.2.1, ?_⟩
  · exact (((aux_sym_9946 g r).1 T hT).2.1.smul _).sub ((((m1 g r).1 ℝ 0 0 0 0 0 _ _ 0 0).2.2.2.1.map _).smul _)
  · rw [(aux_sym_3185 g r T hT).2.2.1, aux_sym_237, complex_eq_lem_538, aux_sym_7385 _ _ _ _ _ m1, aux_lem_32800 _ _ _ _ _ _ _ _ m1]
    simp
variable {𝔨 : Lie g} {B : Submodule ℚ (aux_sym_2832.aux_sym_8656 g r ℚ)} {L : Sub r} (t : AuxNs2322 𝔨 B L)
include t
theorem mk_iff {ε : Bool} {A : AuxNs196 (g + r) ℚ} : A ∈ mk ε 𝔨 B L ↔
    ∃ c, (ε = false → c = 0) ∧ ∃ a ∈ 𝔨, ∃ v ∈ B, ∃ S ∈ L, A = aux_sym_241 c a v S := ((E.aux_sym_2765.1 g r).2.2.2 ε 𝔨 B L t).1 A
theorem aux_iff_lem_156 {A : AuxNs196 (g + r) ℚ} : A ∈ mk false 𝔨 B L ↔ ∃ a ∈ 𝔨, ∃ v ∈ B, ∃ S ∈ L, A = aux_sym_241 0 a v S :=
  (mk_iff E t).trans ⟨fun ⟨_, h, x⟩ => h rfl ▸ x, fun x => ⟨0, fun _ => rfl, x⟩⟩
theorem aux_mem_lem_2399 {T : aux_sym_3628 (g + r)} (h : aux_sym_2832.aux_sym_7570 (mk true 𝔨 B L) T) :
    aux_sym_8744 T - I • aux_sym_2832.toC (aux_sym_237 g r) ∈ aux_sym_2832.aux_sym_13 (mk false 𝔨 B L) := complex_iff_lem_91.2 fun l => by
  obtain ⟨v, S, -, a, b⟩ := aux_eq_lem_11055 E h.1
  obtain ⟨c, -, a', x, v', y, S', z, e⟩ := (mk_iff E t).1 (complex_iff_lem_91.1 h.2.2 l)
  rw [a, eq_of_linear_map_complex_lem_4, aux_lem_4175 _ _ _ _ _ _ _ _ E.aux_sym_2765.1] at e
  rw [b, eq_of_linear_map_complex_lem_4, e.2.1, e.2.2.1, e.2.2.2, map_zero]
  exact (aux_iff_lem_156 E t).2 ⟨_, x, _, y, _, z, rfl⟩
theorem aux_lem_15136 {G : ℕ} {f : Fin g₀ → Fin G} {h : Fin g → Fin G} (hh : Function.Injective h) (d : ∀ a b, f a ≠ h b) :
    auxDef_2385 f (aux_sym_9600 (ih r h) (mk false 𝔨 B L)) := fun n y => by
  obtain ⟨n, aux_sym_2778, rfl⟩ := (aux_iff_lem_1423 (aux_injective_lem_212 hh)).1 y
  clear y
  obtain ⟨a, x, v, y, S, z, rfl⟩ := (aux_iff_lem_156 E t).1 aux_sym_2778
  have k : aux_sym_7290 0 (aux_sym_241 0 a v S) := by simpa using aux_lem_1277 0 a v S E.aux_sym_2765.1 (t.1 a x) (t.2.1 S z)
  have b := ((E.aux_sym_2765.1 g r).1 ℚ 0 1 0 a 0 v 0 S 0).2.2.2.2 (t.1 a x) aux_sym_7288.G.aux_lem_26010
  rw [aux_lem_5110, mul_sub, sub_mul, k.2, k.p] at b
  refine ⟨aux_lem_10552 hh k, (aux_iff_lem_1423 (aux_injective_lem_212 hh)).2 ⟨_, (aux_iff_lem_156 E t).2 ⟨0, zero_mem _, v, y, _, L.smul_mem 2 z, rfl⟩, ?_⟩,
    by simp [up, ← Matrix.mul_assoc, aux_eq_zero_lem_962 (aux_ne_lem_107 d)],
    by simp [up, Matrix.mul_assoc, aux_eq_zero_lem_962 fun x y => (aux_ne_lem_107 d y x).symm]⟩
  rw [aux_eq_lem_16184 (aux_lem_23407 hh), aux_eq_lem_8587 (aux_lem_23407 hh), ← aux_sym_8521, add_comm (aux_sym_154 g r ℚ * _)]
  simpa [aux_sym_6869] using congrArg (up (ih r h)) b
theorem mem_of_complex_lem_170 {G : ℕ} {f : Fin g₀ → Fin G} {h : Fin g → Fin G} (hh : Function.Injective h) (d : ∀ a b, f a ≠ h b)
    {n : AuxNs196 (G + r) ℂ} (y : n ∈ aux_sym_2832.aux_sym_13 (aux_sym_9600 (ih r h) (mk false 𝔨 B L))) : aux_sym_9054 (ih r f) n ∈ aux_sym_2832.aux_sym_13 (aux_decl_215 g₀ L) :=
  mem_of_submodule_linear_map_lem_2 (aux_sym_9054 (ih r f)) (aux_sym_2832.aux_sym_13 (aux_decl_215 g₀ L)) (fun A x => by
    obtain ⟨n, y, rfl⟩ := (aux_iff_lem_1423 (aux_injective_lem_212 hh)).1 x
    obtain ⟨a, -, v, -, S, z, rfl⟩ := (aux_iff_lem_156 E t).1 y
    rw [aux_eq_lem_13132, aux_eq_lem_979 d]
    exact aux_sym_4536 ((aux_iff_lem_1976 E).2 ⟨S, z, rfl⟩)) y
omit t in
theorem aux_lem_2914 {N : ℕ} (t : submoduleDef_97 N 𝔨 B L) : AuxNs4273 (mk false 𝔨 B L).toSubmodule N := fun A x0 => by
  obtain ⟨a, x, v, y, S, z, rfl⟩ := (aux_iff_lem_156 E t.1).1 x0
  let φ : (AuxNs196 g ℚ × aux_sym_2832.aux_sym_8656 g r ℚ × AuxNs4330 r ℚ) →ₗ[ℚ] AuxNs196 (g + r) ℚ := ⟨⟨fun p => aux_sym_241 0 p.1 p.2.1 p.2.2, fun p q => by
    simp [aux_sym_7463 _ _ _ _ _ _ _ _ E.aux_sym_2765.1]⟩, fun c p => by simp [aux_sym_7385 _ _ _ _ _ E.aux_sym_2765.1]⟩
  have key : ∀ (a : AuxNs196 g ℤ) (v : aux_sym_2832.aux_sym_8656 g r ℤ) (S : AuxNs4330 r ℤ), (∀ i j, |a i j| ≤ N) → (∀ i j, |v i j| ≤ N) →
      (∀ i j, |S i j| ≤ N) → ∃ C : AuxNs196 (g + r) ℤ, (∀ i j, |C i j| ≤ N) ∧ C.map (Int.cast : ℤ → ℚ) =
        aux_sym_241 0 (a.map Int.cast) (v.map Int.cast) (S.map Int.cast) := fun a v S ha aux_sym_6589 hS => by
    refine ⟨reindex (aux_sym_7858 g r) (aux_sym_7858 g r) (fromBlocks a (fromCols 0 v) (fromRows (-(vᵀ * J (Fin g) ℤ)) 0)
      (fromBlocks 0 S 0 0)), fun x y => ?_, Matrix.ext fun x y => ?_⟩
    all_goals
      obtain ⟨x, rfl⟩ := (aux_sym_7858 g r).surjective x
      obtain ⟨y, rfl⟩ := (aux_sym_7858 g r).surjective y
      simp only [aux_sym_241, aux_eq_lem_305, map_apply, reindex_apply, submatrix_apply, Equiv.symm_apply_apply]
      rcases x with x | x | x <;> rcases y with (y | y) | y | y <;> simp [J, mul_apply, one_apply, ha, aux_sym_6589, hS]
  have e : aux_sym_241 0 a v S = φ (a, 0, 0) + φ (0, v, 0) + φ (0, 0, S) := by rw [← map_add, ← map_add]; simp [φ]
  rw [e]
  refine add_mem (add_mem (aux_lem_20155 (φ ∘ₗ .inl ℚ _ _) ?_ (t.2.1 x))
    (aux_lem_20155 (φ ∘ₗ .inr ℚ _ _ ∘ₗ .inl ℚ _ _) ?_ (t.2.2.1 y))) (aux_lem_20155 (φ ∘ₗ .inr ℚ _ _ ∘ₗ .inr ℚ _ _) ?_ (t.2.2.2 z))
  · rintro _ ⟨x, C, c, rfl⟩
    exact Submodule.subset_span ⟨(aux_iff_lem_156 E t.1).2 ⟨_, x, 0, zero_mem _, 0, zero_mem _, rfl⟩,
      by simpa [φ] using key C 0 0 c (by simp) (by simp)⟩
  · rintro _ ⟨x, C, c, rfl⟩
    exact Submodule.subset_span ⟨(aux_iff_lem_156 E t.1).2 ⟨0, zero_mem _, _, x, 0, zero_mem _, rfl⟩,
      by simpa [φ] using key 0 C 0 (by simp) c (by simp)⟩
  · rintro _ ⟨x, C, c, rfl⟩
    exact Submodule.subset_span ⟨(aux_iff_lem_156 E t.1).2 ⟨0, zero_mem _, 0, zero_mem _, _, x, rfl⟩,
      by simpa [φ] using key 0 0 C (by simp) (by simp) c⟩
end

end aux_sym_2832.aux_sym_6662
