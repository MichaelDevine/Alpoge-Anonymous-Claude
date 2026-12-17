import Proofs.NumberField.NumberFieldMatrixSubmodule11
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_6662
open Matrix Complex aux_sym_9078 NumberField
open aux_sym_2832.aux_sym_7288 (AuxStruct297 complexDef_631 aux_sym_9507 aux_sym_638 aux_sym_9860 auxDef_11161 auxDef_12950 auxDef_13032 auxDef_14249 numberFieldFinrankRingHomDef_39 auxDef_6 submoduleDef_146 ht aux_sym_7418 complexDef_221 AuxNs3849 aux_sym_7939 numberFieldComplexDef_9 aux_sym_10314 complexDef_463 AuxNs104 aux_sym_9930 aux_sym_7848)
open aux_sym_2832.aux_sym_2594 (aux_sym_9152 aux_sym_2926 Ext AuxNs474 aux_sym_6067 aux_sym_5841 numberFieldFinrankFinsetDef_15 traceFinrankDef_2)
open aux_sym_2832.aux_sym_7288.G (aux_sym_3549 aux_sym_8489 mem_of_matrix_submodule_lem_21 linear_map_iff_of_matrix_submodule_lem mem_of_matrix_submodule_lem_8 mem_of_matrix_submodule_lem_16 aux_decl_596 aux_sym_10238 aux_iff_lem_2036 aux_sym_4684 aux_sym_154 pp aux_sym_7290)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

theorem aux_lem_15110 (aux_sym_5558 : auxDef_2417) {𝔫 𝔪 : Lie (g + r)} {T : aux_sym_3628 (g + r)} (a : aux_sym_2832.aux_sym_5787 𝔫 T) (b : aux_sym_2832.aux_sym_5787 𝔪 T) (c : 𝔪 ≤ 𝔫.normalizer)
    (d : aux_sym_2832.aux_sym_179 𝔫 T ⊆ aux_sym_2832.aux_sym_179 𝔪 T) : aux_sym_2832.aux_sym_179 (𝔫 ⊔ 𝔪) T ⊆ aux_sym_2832.aux_sym_179 𝔪 T := by
  obtain ⟨-, -, -, e, f⟩ := (aux_sym_5558 g r 𝔫 T a).2.2.2.1 𝔪 b
  refine ((aux_sym_5558 g r _ T (f c).1).2.2.2.1 𝔪 b).2.2.2.1.2 ?_
  have := (f c).2
  have := e.1 d
  rw [inf_eq_right.2 le_sup_right]
  omega

theorem mem_of_complex_lem_3 {𝔞 𝔟 : Lie g} (h : ∀ a ∈ 𝔞, ∀ b ∈ 𝔟, a * b - b * a ∈ 𝔟) {Y Z : AuxNs196 g ℂ} (y : Y ∈ aux_sym_2832.aux_sym_13 𝔞)
    (z : Z ∈ aux_sym_2832.aux_sym_13 𝔟) : Y * Z - Z * Y ∈ aux_sym_2832.aux_sym_13 𝔟 :=
  mem_of_matrix_submodule_lem_16 (U := 𝔞.toSubmodule) (V := 𝔟.toSubmodule) (W := 𝔟.toSubmodule) h Y y Z z
theorem aux_iff_lem_804 {f : Fin g₀ → Fin g} (hf : Function.Injective f) (𝔩 : Lie g) :
    ∃ 𝔠 : Lie g₀, (∀ x, x ∈ 𝔠 ↔ up f x ∈ 𝔩) ∧ ∀ x, x ∈ aux_sym_2832.aux_sym_13 𝔠 ↔ up f x ∈ aux_sym_2832.aux_sym_13 𝔩 := by
  obtain ⟨𝔠, hc⟩ : ∃ 𝔠 : Lie g₀, ∀ x, x ∈ 𝔠 ↔ up f x ∈ 𝔩 :=
    ⟨aux_decl_596 (fun x => up f x ∈ 𝔩) (by rw [aux_lem_32589]; exact zero_mem _) (fun x y a b => by rw [aux_sym_8521]; exact add_mem a b)
      (fun c x a => by rw [aux_sym_7291]; exact 𝔩.smul_mem c a)
      (fun x y a b => by rw [aux_sym_6309, ← aux_sym_4102 hf, ← aux_sym_4102 hf]; exact aux_sym_10238 a b), fun _ => Iff.rfl⟩
  exact ⟨𝔠, hc, fun x => by simp only [complex_iff_lem_91, hc, eq_of_linear_map_complex_lem_5]⟩
theorem eq_zero_of_complex_lem_58 {f : Fin g₀ → Fin g} {𝔫 : Lie (g + r)} (nil : auxDef_2385 f 𝔫) {n : AuxNs196 (g + r) ℂ} (h : n ∈ aux_sym_2832.aux_sym_13 𝔫) (x y) :
    n (Sum.map (Fin.castAdd r ∘ f) (Fin.castAdd r ∘ f) x) y = 0 ∧ n y (Sum.map (Fin.castAdd r ∘ f) (Fin.castAdd r ∘ f) x) = 0 := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨A, a, rfl⟩ := h
    obtain ⟨-, -, b, c⟩ := nil A a
    rw [eq_of_matrix_lem_60] at b
    rw [eq_of_matrix_lem_68] at c
    exact ⟨Rat.cast_eq_zero.2 (congrFun (congrFun b x) y), Rat.cast_eq_zero.2 (congrFun (congrFun c y) x)⟩
  | zero => exact ⟨rfl, rfl⟩
  | add _ _ _ _ a b => simp [a, b]
  | smul _ _ _ a => simp [a]
theorem aux_eq_zero_lem_1645 {R : Type} [CommRing R] {f : Fin g₀ → Fin g} {h : Fin g₁ → Fin g} (d : ∀ a b, h a ≠ f b) (A : AuxNs196 g₀ R)
    (x y) : up f A (Sum.map h h x) y = 0 ∧ up f A y (Sum.map h h x) = 0 := by
  have a : (aux_decl_62 R h)ᵀ * up f A = 0 := by simp [up, ← Matrix.mul_assoc, aux_eq_zero_lem_962 d]
  have b : up f A * aux_decl_62 R h = 0 := by simp [up, Matrix.mul_assoc, aux_eq_zero_lem_962 fun x y => (d y x).symm]
  rw [eq_of_matrix_lem_60] at a
  rw [eq_of_matrix_lem_68] at b
  exact ⟨congrFun (congrFun a x) y, congrFun (congrFun b y) x⟩
theorem aux_decl_588 {R : Type} [CommRing R] {f : Fin g₀ → Fin g} {h : Fin g₁ → Fin g} {X : AuxNs196 g R}
    (z : ∀ x y, X (Sum.map f f x) (Sum.map h h y) = 0) : up f 1 * X * up h 1 = 0 := by
  have : (aux_decl_62 R f)ᵀ * (X * aux_decl_62 R h) = 0 := by rw [eq_of_matrix_lem_68, eq_of_matrix_lem_60]; exact Matrix.ext z
  rw [up, up, Matrix.mul_one, Matrix.mul_one, ← Matrix.mul_assoc, Matrix.mul_assoc _ X, Matrix.mul_assoc (aux_decl_62 R f), this,
    Matrix.mul_zero, Matrix.zero_mul]
theorem aux_eq_lem_229 (E : Ext) {𝔫 : Lie ((g₀ + g₁) + r)} (nil : auxDef_2385 (Fin.castAdd g₁) 𝔫) {W : aux_sym_3628 ((g₀ + g₁) + r)}
    (aux_sym_5687 : W ∈ aux_sym_10858 (g₀ + g₁) r) {A : AuxNs196 (g₀ + r) ℂ} (n : aux_sym_8744 W - up (ih r (Fin.castAdd g₁)) A ∈ aux_sym_2832.aux_sym_13 𝔫) :
    aux_sym_822 (aux_sym_358 W) * up (Fin.natAdd g₀) 1 = up (Fin.natAdd g₀) 1 * aux_sym_822 (aux_sym_358 W) := by
  obtain ⟨v, S, -, e, -⟩ := aux_eq_lem_11055 E aux_sym_5687
  have pu : ∀ x y, aux_sym_8744 W (Sum.map (Fin.castAdd r) (Fin.castAdd r) x) (Sum.map (Fin.castAdd r) (Fin.castAdd r) y) =
      aux_sym_822 (aux_sym_358 W) x y := fun x y => congrFun (congrFun
    ((congrArg aux_sym_8626 e).trans ((E.aux_sym_2765.1 _ r).1 ℂ I 0 0 _ 0 v 0 S 0).2.2.1) x) y
  have d := aux_eq_zero_lem_1645 (aux_ne_lem_107 (r := r) fun (x : Fin g₁) (y : Fin g₀) => (aux_lem_4997 y x).symm) A
  have z : ∀ x y, aux_sym_822 (aux_sym_358 W) (Sum.map (Fin.castAdd g₁) (Fin.castAdd g₁) x) (Sum.map (Fin.natAdd g₀) (Fin.natAdd g₀) y) = 0 ∧
      aux_sym_822 (aux_sym_358 W) (Sum.map (Fin.natAdd g₀) (Fin.natAdd g₀) y) (Sum.map (Fin.castAdd g₁) (Fin.castAdd g₁) x) = 0 :=
    fun x y => by
      have := eq_zero_of_complex_lem_58 nil n x (Sum.map (Fin.castAdd r ∘ Fin.natAdd g₀) (Fin.castAdd r ∘ Fin.natAdd g₀) y)
      rw [Matrix.sub_apply, Matrix.sub_apply, (d y _).1, (d y _).2, sub_zero, sub_zero, ← Sum.map_map, ← Sum.map_map, pu,
        pu] at this
      exact_mod_cast this
  have aux_sym_2778 := aux_decl_588 fun x y => (z x y).1
  have y2 := aux_decl_588 fun x y => (z y x).2
  have o := eq_sub_of_add_eq (aux_eq_lem_5795 (R := ℝ) g₀ g₁)
  rw [o] at aux_sym_2778 y2
  linear_combination (norm := noncomm_ring) aux_sym_2778 - y2

theorem aux_lem_12760 : auxDef_2457 := by
  intro E aux_sym_5558 aux_sym_629 _ hD g₀ g₁ r T₀ h_step_15948 T₁ T₁' N Y 𝔨 B h_step_22272 B' L 𝔲 t t' a a' hu ins ⟨𝔞, N₀, hN, ad, sz, fib⟩
  have hf := Fin.castAdd_injective g₀ g₁
  have hh := Fin.natAdd_injective g₁ g₀
  have hi := aux_injective_lem_212 (r := r) hf
  have aux_sym_8362 := E.aux_sym_2765.2.2.2.2.1
  have aux_sym_4537 := ((aux_sym_629 g₀ r g₀ r).1 h_step_15948 T₀).1.1 ad.1
  have nil := aux_lem_15136 E t.1 hh aux_lem_4997
  have base : ∀ X₀ ∈ aux_sym_10858 g₀ r, ∀ X₁ ∈ aux_sym_10858 g₁ r, aux_sym_8744 (aux_sym_4711 X₀ X₁) - up (ih r (Fin.castAdd g₁)) (aux_sym_8744 X₀) =
      up (ih r (Fin.natAdd g₀)) (aux_sym_8744 X₁ - I • aux_sym_2832.toC (aux_sym_237 g₁ r)) := fun X₀ x X₁ y => by
    rw [((hD g₀ g₁ r).1 X₀ x X₁ y).2.2.2.2.1, aux_sym_6309, aux_sym_7291, ← aux_eq_lem_8099, aux_sym_237, aux_sym_237, aux_eq_lem_14500, aux_lem_32589, Matrix.mul_zero]
    abel
  have aux_sym_2268 := (iff_of_complex_lem_98 (aux_injective_lem_212 hh)).2 ⟨_, aux_mem_lem_2399 E t.1 a, base _ aux_sym_4537.2 _ a.1⟩
  have na' := (iff_of_complex_lem_98 (aux_injective_lem_212 hh)).2 ⟨_, aux_mem_lem_2399 E t'.1 a', base _ aux_sym_4537.1 _ a'.1⟩
  have aux_sym_9440 := ((hD g₀ g₁ r).1 _ aux_sym_4537.2 _ a.1).1
  have ma' := ((hD g₀ g₁ r).1 _ aux_sym_4537.1 _ a'.1).1
  have gb : ∀ {G : ℕ} {X X' : aux_sym_3628 (G + r)}, X ∈ aux_sym_10858 G r → X' ∈ aux_sym_10858 G r →
      aux_sym_2836 X X' ∈ aux_sym_10858 _ _ ∧ aux_sym_8744 (aux_sym_2836 X X') = aux_sym_5776 (aux_sym_8744 X) (aux_sym_8744 X') := fun x y =>
    ⟨((aux_sym_629 _ r _ r).1 _ _).1.2 ⟨x, y⟩, ((aux_sym_629 _ r _ r).1 _ _).2.2 (((aux_sym_629 _ r _ r).1 _ _).1.2 ⟨x, y⟩)⟩
  obtain ⟨𝔮, par, z, aux_sym_8218⟩ := aux_sym_2472 hf nil (aux_lem_15136 E t'.1 hh aux_lem_4997) ad.2.1 (aux_lem_21235 sz (Nat.le_add_left N₀ N))
    (of_matrix_lem_315 (aux_lem_21643 (aux_injective_lem_212 hh) (aux_lem_2914 E t)) (Nat.le_add_right N N₀))
    (of_matrix_lem_315 (aux_lem_21643 (aux_injective_lem_212 hh) (aux_lem_2914 E t')) (Nat.le_add_right N N₀))
  refine ⟨𝔮, N + N₀, by push_cast; linarith, ⟨(gb ma' aux_sym_9440).1, par, (gb ma' aux_sym_9440).2 ▸ (aux_sym_8218 _ _).2
    ⟨_, _, (gb aux_sym_4537.1 aux_sym_4537.2).2 ▸ ad.2.2, na', aux_sym_2268⟩⟩, z, fun U ⟨mU, hU⟩ W aux_sym_5687 aux_sym_7403 => ?_⟩
  obtain ⟨A', A, hA, n', n⟩ := (aux_sym_8218 _ _).1 ((gb mU aux_sym_5687).2 ▸ aux_sym_7403.2.2)
  have aux_sym_4960 := aux_lem_15937 hu t.1.2.1
  have h_step_54936 : aux_decl_215 g₀ L ≤ aux_decl_215 g₀ (𝔲 ⊔ L) := fun _ x =>
    ((aux_iff_lem_1976 E).1 x).elim fun S s => (aux_iff_lem_1976 E).2 ⟨S, Submodule.mem_sup_right s.1, s.2⟩
  obtain ⟨X', mX', rfl, h_step_30618⟩ : ∃ X' ∈ aux_sym_10858 g₀ r, aux_sym_8744 X' = A' ∧ aux_sym_8744 X' - aux_sym_8744 h_step_15948 ∈ aux_sym_2832.aux_sym_13 (aux_decl_215 g₀ (𝔲 ⊔ L)) := by
    obtain ⟨S, s, e⟩ := (complex_iff_lem_92 E).1 hU
    have x : A' - aux_sym_8744 h_step_15948 ∈ aux_sym_2832.aux_sym_13 (aux_decl_215 g₀ (𝔲 ⊔ L)) := by
      have := add_mem ((complex_iff_lem_92 E (g := g₀)).2 ⟨S, le_of_matrix_submodule_lem_2 le_sup_left s, rfl⟩)
        (aux_lem_27600 h_step_54936 (mem_of_complex_lem_170 E t'.1 hh aux_lem_4997 (sub_mem na' n')))
      have e' := congrArg (aux_sym_9054 (ih r (Fin.castAdd g₁))) e
      rw [aux_eq_lem_12088, map_zero, Matrix.mul_zero] at e'
      rw [← e'] at this
      simp only [map_sub, aux_eq_lem_2724 hi] at this
      convert this using 1
      abel
    obtain ⟨S', s', e'⟩ := (complex_iff_lem_92 E).1 x
    obtain ⟨X', y, w⟩ := aux_sym_9066 E aux_sym_4537.1 (aux_lem_6210 aux_sym_4960 s')
    have : aux_sym_8744 X' = A' := by rw [w, ← e', add_sub_cancel]
    exact ⟨X', y, this, this ▸ x⟩
  obtain ⟨X, aux_sym_1718, rfl⟩ : ∃ X ∈ aux_sym_10858 g₀ r, aux_sym_8744 X = A := by
    obtain ⟨X₀, x₀, X₁, x₁, rfl⟩ := (hD g₀ g₁ r).2 W aux_sym_5687 (aux_eq_lem_229 E nil aux_sym_5687 n)
    obtain ⟨v₁, S₁, s₁, -, e₁⟩ := aux_eq_lem_11055 E x₁
    obtain ⟨S₂, s₂, e₂⟩ := (complex_iff_lem_92 E).1 (mem_of_complex_lem_170 E t.1 hh aux_lem_4997 n)
    obtain ⟨X, x, w⟩ := aux_sym_9066 E x₀ (s₁.sub (aux_lem_6210 t.1.2.1 s₂))
    have aux_sym_7858 := congrArg (aux_sym_9054 (ih r (Fin.castAdd g₁))) (base _ x₀ _ x₁)
    rw [e₁, aux_eq_lem_979 aux_lem_4997] at aux_sym_7858
    rw [map_sub, aux_eq_lem_2724 hi] at e₂ aux_sym_7858
    refine ⟨X, x, w.trans ?_⟩
    have := aux_lem_32800 (0 : ℂ) 0 0 0 (0 : aux_sym_2832.aux_sym_8656 g₀ r ℂ) 0 S₁ S₂ E.aux_sym_2765.1
    simp only [sub_self] at this
    rw [← this, ← e₂, ← aux_sym_7858]
    abel
  have h_step_53111 := (fib X' ⟨mX', h_step_30618⟩ X aux_sym_1718 ⟨(gb mX' aux_sym_1718).1, ad.2.1, (gb mX' aux_sym_1718).2 ▸ hA⟩).2
  obtain ⟨p1, p2, -, -, -, aux_sym_838⟩ := (aux_sym_8362 g₀ r).2.2 T₀ aux_sym_4537.2
  obtain ⟨aux_sym_1323, -, aux_sym_1492, aux_sym_4257, -, aux_sym_9620⟩ := (aux_sym_8362 _ r).2.2 _ aux_sym_9440
  have aux_sym_2030 : ∀ x ∈ aux_sym_9600 (ih r (Fin.natAdd g₀)) (mk false 𝔨 B L), auxDef_2505 x := fun x y => aux_sym_7288.G.aux_iff_lem_698.2 ⟨0, (nil x y).1⟩
  have aux_sym_9307 : aux_sym_2832.aux_sym_5787 (aux_sym_9600 (ih r (Fin.natAdd g₀)) (mk false 𝔨 B L)) (aux_sym_4711 T₀ T₁) := ⟨aux_sym_9440, aux_sym_2030, fun x y => by
    have := add_mem (mem_of_complex_lem_3 (aux_lem_18595 hf nil p1.2.1) ((iff_of_complex_lem_98 hi).2 ⟨_, p1.2.2, rfl⟩) (aux_sym_4536 y))
      (mem_of_complex_lem_3 (fun _ a _ b => aux_sym_10238 a b) aux_sym_2268 (aux_sym_4536 y))
    convert this using 1
    noncomm_ring⟩
  have aux_sym_538 : ∀ S : AuxNs4330 r ℚ, up (ih r (Fin.castAdd g₁)) (aux_sym_241 0 0 (0 : aux_sym_2832.aux_sym_8656 g₀ r ℚ) S) = aux_sym_241 0 0 0 S := fun S => by
    rw [aux_eq_lem_14500, aux_lem_32589, Matrix.mul_zero]
  refine aux_lem_15110 aux_sym_5558 aux_sym_9307 (aux_sym_1492 _ (aux_sym_9620 𝔲 hu).1).1 (sup_le ((aux_sym_4257 _ aux_sym_2030).1 aux_sym_9307) fun x y => aux_iff_lem_2036.2 ?_)
    (fun x y => ⟨y.1, aux_lem_27600 le_sup_left (ins y).2⟩) ⟨aux_sym_5687, ?_⟩
  · obtain ⟨S, s, rfl⟩ := (aux_iff_lem_1976 E).1 y
    exact aux_lem_18595 hf nil (aux_sym_838 𝔲 hu).2.1.2.1 _ ((aux_iff_lem_1423 hi).2 ⟨_, (aux_iff_lem_1976 E).2 ⟨S, s, rfl⟩, (aux_sym_538 S).symm⟩)
  obtain ⟨𝔠, hc, cc⟩ := aux_iff_lem_804 hi (aux_sym_9600 (ih r (Fin.natAdd g₀)) (mk false 𝔨 B L) ⊔ aux_sym_2974 𝔲 (aux_sym_4711 T₀ T₁))
  have l1 : aux_sym_9600 (ih r (Fin.natAdd g₀)) (mk false 𝔨 B L) ≤ _ ⊔ aux_sym_2974 𝔲 (aux_sym_4711 T₀ T₁) := le_sup_left
  have aux_sym_1247 : aux_sym_2974 𝔲 (aux_sym_4711 T₀ T₁) ≤ aux_sym_9600 (ih r (Fin.natAdd g₀)) (mk false 𝔨 B L) ⊔ _ := le_sup_right
  have aux_sym_2187 : aux_decl_215 (g₀ + g₁) 𝔲 ≤ aux_sym_2974 𝔲 (aux_sym_4711 T₀ T₁) := le_sup_right
  have le : aux_sym_2974 (𝔲 ⊔ L) T₀ ≤ 𝔠 := sup_le (p2 _ ((cc _).2 (by
    simpa using sub_mem (aux_lem_27600 aux_sym_1247 (aux_sym_9620 𝔲 hu).1.2.2) (aux_lem_27600 l1 aux_sym_2268)))) fun x y => by
    obtain ⟨_, s0, rfl⟩ := (aux_iff_lem_1976 E).1 y
    obtain ⟨S, s, S', s', rfl⟩ := Submodule.mem_sup.1 s0
    have := aux_sym_7463 (0 : ℚ) 0 0 0 (0 : aux_sym_2832.aux_sym_8656 (g₀ + g₁) r ℚ) 0 S S' E.aux_sym_2765.1
    simp only [add_zero] at this
    refine (hc _).2 ?_
    rw [aux_sym_538, ← this]
    exact add_mem (aux_sym_1247 (aux_sym_2187 ((aux_iff_lem_1976 E).2 ⟨S, s, rfl⟩))) (l1
      ((aux_iff_lem_1423 (aux_injective_lem_212 hh)).2 ⟨_, (aux_iff_lem_156 E t.1).2 ⟨0, zero_mem _, 0, zero_mem _, S', s', rfl⟩, by
        rw [aux_eq_lem_14500, aux_lem_32589, Matrix.mul_zero]⟩))
  have := add_mem ((cc _).1 (aux_lem_27600 le h_step_53111)) (aux_lem_27600 l1 (sub_mem n aux_sym_2268))
  convert this using 1
  rw [aux_sym_6309]
  abel
end aux_sym_2832.aux_sym_6662
