import Proofs.NumberField.NumberFieldMatrixLinearMapEq10
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_6662
open Matrix Complex aux_sym_9078 NumberField
open aux_sym_2832.aux_sym_7288 (AuxStruct297 complexDef_631 aux_sym_9507 aux_sym_638 aux_sym_9860 auxDef_11161 auxDef_12950 auxDef_13032 auxDef_14249 numberFieldFinrankRingHomDef_39 auxDef_6 submoduleDef_146 ht aux_sym_7418 complexDef_221 AuxNs3849 aux_sym_7939 numberFieldComplexDef_9 aux_sym_10314 complexDef_463 AuxNs104 aux_sym_9930 aux_sym_7848)
open aux_sym_2832.aux_sym_2594 (aux_sym_9152 aux_sym_2926 Ext AuxNs474 aux_sym_6067 aux_sym_5841 numberFieldFinrankFinsetDef_15 traceFinrankDef_2)
open aux_sym_2832.aux_sym_7288.G (aux_sym_3549 aux_sym_8489 mem_of_matrix_submodule_lem_21 linear_map_iff_of_matrix_submodule_lem mem_of_matrix_submodule_lem_8 mem_of_matrix_submodule_lem_16 aux_decl_596 aux_sym_10238 aux_iff_lem_2036 aux_sym_4684 aux_sym_154 pp aux_sym_7290)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g g₀ g₁ r : ℕ}

section
variable {f : Fin g₀ → Fin g}
theorem complex_iff_lem_91 {𝔩 : Lie g} {Y : AuxNs196 g ℂ} : Y ∈ aux_sym_2832.aux_sym_13 𝔩 ↔ ∀ l : ℂ →ₗ[ℚ] ℚ, Y.map l ∈ 𝔩 := linear_map_iff_of_matrix_submodule_lem (U := 𝔩.toSubmodule)
theorem aux_lem_27600 {𝔩 𝔨 : Lie g} (h : 𝔩 ≤ 𝔨) {Y : AuxNs196 g ℂ} (y : Y ∈ aux_sym_2832.aux_sym_13 𝔩) : Y ∈ aux_sym_2832.aux_sym_13 𝔨 := complex_iff_lem_91.2 fun l => h (complex_iff_lem_91.1 y l)
theorem aux_sym_4536 {𝔩 : Lie g} {A : AuxNs196 g ℚ} (h : A ∈ 𝔩) : aux_sym_2832.toC A ∈ aux_sym_2832.aux_sym_13 𝔩 := Submodule.subset_span ⟨A, h, rfl⟩
theorem mem_of_submodule_linear_map_lem_2 {W : Type} [AddCommGroup W] [Module ℂ W] {𝔩 : Lie g} (φ : AuxNs196 g ℂ →ₗ[ℂ] W) (V : Submodule ℂ W)
    (h : ∀ A ∈ 𝔩, φ (aux_sym_2832.toC A) ∈ V) {Y : AuxNs196 g ℂ} (y : Y ∈ aux_sym_2832.aux_sym_13 𝔩) : φ Y ∈ V := mem_of_matrix_submodule_lem_21 (U := 𝔩.toSubmodule) φ V h Y y
theorem aux_lem_20155 {A B : Type} [AddCommGroup A] [AddCommGroup B] [Module ℚ A] [Module ℚ B] (φ : A →ₗ[ℚ] B) {s : Set A}
    {V : Submodule ℚ B} (h : ∀ x ∈ s, φ x ∈ V) {a : A} (ha : a ∈ Submodule.span ℚ s) : φ a ∈ V :=
  (Submodule.span_le (p := V.comap φ)).2 h ha
theorem aux_eq_lem_8099 (A : AuxNs196 g₀ ℚ) : aux_sym_2832.toC (up f A) = up f (aux_sym_2832.toC A) := aux_eq_lem_6579 (Rat.castHom ℂ) A
theorem eq_of_linear_map_complex_lem_5 (l : ℂ →ₗ[ℚ] ℚ) (Y : AuxNs196 g₀ ℂ) : (up f Y).map l = up f (Y.map l) := by
  rw [up, ← eq_of_ring_hom_lem_86 (Rat.castHom ℂ), ← transpose_map]
  exact (aux_sym_7288.G.eq_of_linear_map_lem_82 l _ _).trans (congrArg (· * _) (aux_sym_7288.G.eq_of_linear_map_lem_84 l _ _))
theorem aux_iff_lem_1423 (hf : Function.Injective f) {𝔩 : Lie g₀} {A : AuxNs196 g ℚ} : A ∈ aux_sym_9600 f 𝔩 ↔ ∃ A₀ ∈ 𝔩, A = up f A₀ :=
  ⟨fun h => (LieSubalgebra.lieSpan_le (K := aux_decl_596 (fun A => ∃ A₀ ∈ 𝔩, A = up f A₀) ⟨0, zero_mem _, aux_lem_32589.symm⟩
    (by rintro _ _ ⟨a, x, rfl⟩ ⟨b, y, rfl⟩; exact ⟨_, add_mem x y, (aux_sym_8521 a b).symm⟩)
    (by rintro c _ ⟨a, x, rfl⟩; exact ⟨_, 𝔩.smul_mem c x, (aux_sym_7291 c a).symm⟩)
    (by rintro _ _ ⟨a, x, rfl⟩ ⟨b, y, rfl⟩; exact ⟨_, aux_sym_10238 x y, by rw [aux_sym_4102 hf, aux_sym_4102 hf, aux_sym_6309]⟩))).2
    (by rintro _ ⟨a, x, rfl⟩; exact ⟨a, x, rfl⟩) h, fun ⟨a, x, e⟩ => LieSubalgebra.subset_lieSpan ⟨a, x, e.symm⟩⟩
theorem iff_of_complex_lem_98 (hf : Function.Injective f) {𝔩 : Lie g₀} {Y : AuxNs196 g ℂ} :
    Y ∈ aux_sym_2832.aux_sym_13 (aux_sym_9600 f 𝔩) ↔ ∃ Y₀ ∈ aux_sym_2832.aux_sym_13 𝔩, Y = up f Y₀ := by
  refine ⟨fun h => ?_, fun ⟨a, x, e⟩ => complex_iff_lem_91.2 fun l => (aux_iff_lem_1423 hf).2 ⟨_, complex_iff_lem_91.1 x l, by rw [e, eq_of_linear_map_complex_lem_5]⟩⟩
  obtain ⟨a, x, e⟩ := mem_of_submodule_linear_map_lem_2 .id ((aux_sym_2832.aux_sym_13 𝔩).map (matrixLinearMapRingHomDef_17 ℂ f)) (fun A hA => by
    obtain ⟨a, x, rfl⟩ := (aux_iff_lem_1423 hf).1 hA
    exact ⟨_, aux_sym_4536 x, (aux_eq_lem_8099 a).symm⟩) h
  exact ⟨a, x, e.symm⟩
theorem aux_lem_6572 : AuxStruct134 := fun g₀ g r f hf => ⟨aux_injective_lem_212 hf, fun R _ => ⟨aux_eq_lem_5963 hf, aux_eq_lem_4331 f, fun j => by
    ext a; simp [low, aux_decl_62, ih, one_apply, Pi.single_apply]⟩, fun R _ => aux_eq_lem_14500 f,
  fun _ => ⟨fun _ => aux_iff_lem_1423 hf, fun _ => iff_of_complex_lem_98 hf⟩⟩

variable {𝔞 𝔫 : Lie g} (h : ∀ a ∈ 𝔞, ∀ n ∈ 𝔫, a * n - n * a ∈ 𝔫)
include h
theorem aux_iff_lem_4 {A : AuxNs196 g ℚ} : A ∈ 𝔞 ⊔ 𝔫 ↔ ∃ a ∈ 𝔞, A - a ∈ 𝔫 :=
  ⟨fun x => (sup_le (c := aux_decl_596 (fun A => ∃ a ∈ 𝔞, A - a ∈ 𝔫) ⟨0, zero_mem _, by simp⟩
    (fun _ _ ⟨a, x, y⟩ ⟨b, z, w⟩ => ⟨_, add_mem x z, by convert add_mem y w using 1; abel⟩)
    (fun c _ ⟨a, x, y⟩ => ⟨_, 𝔞.smul_mem c x, by rw [← smul_sub]; exact 𝔫.smul_mem c y⟩)
    fun _ _ ⟨a, x, y⟩ ⟨b, z, w⟩ => ⟨_, aux_sym_10238 x z, by
      convert add_mem (sub_mem (h a x _ w) (h b z _ y)) (aux_sym_10238 y w) using 1; noncomm_ring⟩)
    (fun a x => ⟨a, x, by simp⟩) fun n y => ⟨0, zero_mem _, by simpa using y⟩) x,
    fun ⟨a, x, y⟩ => by simpa using add_mem (le_sup_left (b := 𝔫) x) (le_sup_right (a := 𝔞) y)⟩
theorem aux_lem_30431 {Y : AuxNs196 g ℂ} : Y ∈ aux_sym_2832.aux_sym_13 (𝔞 ⊔ 𝔫) ↔ ∃ a ∈ aux_sym_2832.aux_sym_13 𝔞, Y - a ∈ aux_sym_2832.aux_sym_13 𝔫 := by
  refine ⟨fun x => ?_, fun ⟨a, x, y⟩ => by simpa using add_mem (aux_lem_27600 le_sup_left x) (aux_lem_27600 le_sup_right y)⟩
  obtain ⟨a, x, n, y, e⟩ := Submodule.mem_sup.1 (mem_of_submodule_linear_map_lem_2 .id (aux_sym_2832.aux_sym_13 𝔞 ⊔ aux_sym_2832.aux_sym_13 𝔫) (fun A hA => by
    obtain ⟨a, x, y⟩ := (aux_iff_lem_4 h).1 hA
    exact Submodule.mem_sup.2 ⟨_, aux_sym_4536 x, _, aux_sym_4536 y, (aux_sym_7288.G.eq_of_matrix_lem_646 _ _).symm.trans (by simp [aux_sym_2832.toC])⟩) x)
  exact ⟨a, x, by rw [← show a + n = Y from e]; simpa using y⟩
end

section
variable {R : Type} [CommRing R] {f : Fin g₀ → Fin g} (hf : Function.Injective f)
def aux_sym_6249 (f : Fin g₀ → Fin g) (A : AuxNs196 g₀ R) : AuxNs196 g R := up f A + (1 - up f 1)
theorem aux_eq_lem_11438 : aux_sym_6249 f (1 : AuxNs196 g₀ R) = 1 := by simp [aux_sym_6249]
theorem eq_of_ring_hom_lem_241 {S : Type} [CommRing S] (φ : R →+* S) (A : AuxNs196 g₀ R) : (aux_sym_6249 f A).map φ = aux_sym_6249 f (A.map φ) := by
  change φ.mapMatrix _ = _
  rw [aux_sym_6249, map_add, map_sub, map_one]
  exact congrArg₂ _ (aux_eq_lem_6579 φ A) (congrArg _ ((aux_eq_lem_6579 φ 1).trans (congrArg _ (map_one φ.mapMatrix))))
include hf
theorem aux_eq_lem_7563 (A B : AuxNs196 g₀ R) : aux_sym_6249 f A * up f B = up f (A * B) := by simp [aux_sym_6249, add_mul, sub_mul, aux_sym_4102 hf]
theorem aux_eq_lem_4071 (A B : AuxNs196 g₀ R) : up f A * aux_sym_6249 f B = up f (A * B) := by simp [aux_sym_6249, mul_add, mul_sub, aux_sym_4102 hf]
theorem aux_eq_lem_11984 (A B : AuxNs196 g₀ R) : aux_sym_6249 f A * aux_sym_6249 f B = aux_sym_6249 f (A * B) := by
  rw [aux_sym_6249, add_mul, sub_mul, aux_eq_lem_4071 hf, aux_eq_lem_4071 hf]; simp [aux_sym_6249]
theorem aux_lem_4699 {A : AuxNs196 g₀ R} (h : A ∈ symplecticGroup (Fin g₀) R) : aux_sym_6249 f A ∈ symplecticGroup (Fin g) R := by
  rw [SymplecticGroup.mem_iff'] at h ⊢
  have e : (aux_sym_6249 f A)ᵀ * J (Fin g) R = up f (Aᵀ * J (Fin g₀) R) + (J (Fin g) R - up f (J (Fin g₀) R)) := by
    simp [aux_sym_6249, aux_lem_2742, add_mul, sub_mul, aux_eq_lem_9529 (aux_eq_lem_11360 f)]
  rw [e, add_mul, sub_mul, aux_eq_lem_4071 hf, aux_eq_lem_4071 hf, h, aux_sym_6249, mul_add, mul_sub, aux_eq_lem_14785 (aux_eq_lem_4331 f), aux_eq_lem_14785 (aux_eq_lem_4331 f)]
  simp
theorem aux_eq_lem_7373 : up (ih r f) (pp g₀ r R) = pp g r R := by
  have a : up (ih r f) (aux_sym_154 g₀ r R + pp g₀ r R) = aux_sym_154 g r R + pp g r R := by rw [aux_eq_lem_1676, aux_eq_lem_1676, aux_lem_7278, aux_eq_lem_7386]
  rwa [aux_sym_8521, aux_eq_lem_7471 hf, add_right_inj] at a
variable {n : AuxNs196 (g + r) R} {A : AuxNs196 (g₀ + r) R} {c : R} (k : aux_sym_7290 0 n)
include k
theorem aux_eq_lem_16075 (o : (aux_decl_62 R (Fin.castAdd r ∘ f))ᵀ * n = 0) (hA : A * aux_sym_154 g₀ r R = c • aux_sym_154 g₀ r R) :
    up (ih r f) A * n = c • (aux_sym_154 g r R * n) := by
  have e : up (ih r f) 1 * n = aux_sym_154 g r R * n := by
    rw [aux_eq_lem_78, add_mul, add_mul, k.p, up, Matrix.mul_assoc, o]; simp
  rw [← mul_one A, ← aux_sym_4102 (aux_injective_lem_212 hf), mul_assoc, e, ← mul_assoc, aux_eq_lem_9443 (aux_lem_23407 hf), hA, aux_sym_7291, aux_eq_lem_7471 hf, smul_mul_assoc]
theorem aux_eq_lem_8012 (o : n * aux_decl_62 R (Fin.castAdd r ∘ f) = 0) (hA : pp g₀ r R * A = c • pp g₀ r R) :
    n * up (ih r f) A = c • (n * pp g r R) := by
  have e : n * up (ih r f) 1 = n * pp g r R := by
    rw [aux_eq_lem_78, mul_add, mul_add, k.2, up, ← Matrix.mul_assoc, ← Matrix.mul_assoc, o]; simp
  rw [← one_mul A, ← aux_sym_4102 (aux_injective_lem_212 hf), ← mul_assoc, e, mul_assoc, aux_eq_lem_16141 (aux_lem_23407 hf), hA, aux_sym_7291, aux_eq_lem_7373 hf, mul_smul_comm]
end

def auxDef_2385 (f : Fin g₀ → Fin g) (𝔫 : Lie (g + r)) : Prop := ∀ n ∈ 𝔫, aux_sym_7290 0 n ∧ aux_sym_154 g r ℚ * n + n * pp g r ℚ ∈ 𝔫 ∧
  (aux_decl_62 ℚ (Fin.castAdd r ∘ f))ᵀ * n = 0 ∧ n * aux_decl_62 ℚ (Fin.castAdd r ∘ f) = 0

section
variable {f : Fin g₀ → Fin g} (hf : Function.Injective f) {𝔫 h_step_31483 : Lie (g + r)}
include hf
theorem aux_lem_18595 (h : auxDef_2385 f 𝔫) {𝔞 : Lie (g₀ + r)} (ha : ∀ A ∈ 𝔞, auxDef_2505 A) :
    ∀ a ∈ aux_sym_9600 (ih r f) 𝔞, ∀ n ∈ 𝔫, a * n - n * a ∈ 𝔫 := fun a x n y => by
  obtain ⟨A, hA, rfl⟩ := (aux_iff_lem_1423 (aux_injective_lem_212 hf)).1 x
  obtain ⟨c, k⟩ := aux_sym_7288.G.aux_iff_lem_698.1 (ha A hA)
  obtain ⟨h1, h2, h3, h4⟩ := h n y
  rw [aux_eq_lem_16075 hf h1 h3 k.2, aux_eq_lem_8012 hf h1 h4 (k.p.trans (neg_smul _ _).symm), neg_smul, sub_neg_eq_add, ← smul_add]
  exact 𝔫.smul_mem c h2
theorem aux_lem_21643 {𝔩 : Lie g₀} {N : ℕ} (h : AuxNs4273 𝔩.toSubmodule N) : AuxNs4273 (aux_sym_9600 f 𝔩).toSubmodule N := fun A hA => by
  obtain ⟨a, x, rfl⟩ := (aux_iff_lem_1423 hf).1 hA
  change matrixLinearMapRingHomDef_17 ℚ f a ∈ _
  refine aux_lem_20155 _ ?_ (h x)
  rintro _ ⟨y, B, b, rfl⟩
  exact Submodule.subset_span ⟨(aux_iff_lem_1423 hf).2 ⟨_, y, rfl⟩, up f B, aux_lem_19769 hf b, aux_eq_lem_6579 (Int.castRingHom ℚ) B⟩
theorem aux_sym_98 (h : auxDef_2385 f 𝔫) {𝔞 : Lie (g₀ + r)} (ha : ∀ A ∈ 𝔞, auxDef_2505 A) {N : ℕ} (s : aux_sym_1601 𝔞 N) (s' : AuxNs4273 𝔫.toSubmodule N) :
    ∃ 𝔮 : Lie (g + r), (∀ A ∈ 𝔮, auxDef_2505 A) ∧ aux_sym_1601 𝔮 N ∧ ∀ Y, Y ∈ aux_sym_2832.aux_sym_13 𝔮 ↔ ∃ A ∈ aux_sym_2832.aux_sym_13 𝔞, Y - up (ih r f) A ∈ aux_sym_2832.aux_sym_13 𝔫 := by
  have b := aux_lem_18595 hf h ha
  have hi := aux_injective_lem_212 (r := r) hf
  refine ⟨aux_sym_9600 (ih r f) 𝔞 ⊔ 𝔫, fun A hA => ?_, ?_, fun Y => (aux_lem_30431 b).trans ⟨fun ⟨a, x, y⟩ => ?_,
    fun ⟨a, x, y⟩ => ⟨_, (iff_of_complex_lem_98 hi).2 ⟨a, x, rfl⟩, y⟩⟩⟩
  · obtain ⟨_, x', y⟩ := (aux_iff_lem_4 b).1 hA
    obtain ⟨a, x, rfl⟩ := (aux_iff_lem_1423 hi).1 x'
    obtain ⟨c, k⟩ := aux_sym_7288.G.aux_iff_lem_698.1 (ha a x)
    exact aux_sym_7288.G.aux_iff_lem_698.2 ⟨_, by simpa using (aux_lem_10552 hf k).add (h _ y).1⟩
  · obtain ⟨δ, hδ, s⟩ := s
    have inv : (⟨aux_sym_6249 (ih r f) δ.1, aux_lem_4699 hi δ.2⟩ : aux_sym_5458 (g + r))⁻¹ = ⟨aux_sym_6249 (ih r f) δ⁻¹.1, aux_lem_4699 hi δ⁻¹.2⟩ :=
      inv_eq_of_mul_eq_one_right (Subtype.ext ((aux_eq_lem_11984 hi _ _).trans
        ((congrArg _ (congrArg Subtype.val (mul_inv_cancel δ))).trans aux_eq_lem_11438)))
    have aux_sym_2003 : ∀ A : AuxNs196 (g₀ + r) ℤ, aux_sym_345 (aux_sym_6249 (ih r f) A) = aux_sym_6249 (ih r f) (aux_sym_345 A) := eq_of_ring_hom_lem_241 (Int.castRingHom ℚ)
    refine ⟨⟨aux_sym_6249 (ih r f) δ.1, aux_lem_4699 hi δ.2⟩, aux_sym_7288.G.aux_iff_lem_610.2 ?_, fun A hA => ?_⟩
    · rw [← aux_eq_lem_7471 hf]; exact (aux_eq_lem_7563 hi _ _).trans (congrArg _ (aux_sym_7288.G.aux_iff_lem_610.1 hδ))
    simp only [inv, aux_sym_2003]
    obtain ⟨_, x', y⟩ := (aux_iff_lem_4 b).1 hA
    obtain ⟨a, x, rfl⟩ := (aux_iff_lem_1423 hi).1 x'
    rw [← add_sub_cancel (matrixLinearMapRingHomDef_17 ℚ (ih r f) a) A]
    refine add_mem (aux_lem_20155 _ ?_ (s x)) (Submodule.span_mono ?_ (s' y))
    · rintro a ⟨x, B, b, e⟩
      refine Submodule.subset_span ⟨le_sup_left (b := 𝔫) ((aux_iff_lem_1423 hi).2 ⟨_, x, rfl⟩), up _ B, aux_lem_19769 hi b, ?_⟩
      exact (aux_eq_lem_6579 (Int.castRingHom ℚ) B).trans ((congrArg _ e).trans (by rw [← aux_eq_lem_4071 hi, ← aux_eq_lem_7563 hi]; rfl))
    · rintro n ⟨y, B, b, e⟩
      obtain ⟨h1, -, h3, h4⟩ := h n y
      refine ⟨le_sup_right (a := aux_sym_9600 (ih r f) 𝔞) y, B, b, e.trans ?_⟩
      have l : aux_sym_6249 (ih r f) (aux_sym_345 δ.1) * n = n := by
        rw [aux_sym_6249, add_mul, sub_mul, aux_eq_lem_16075 (A := aux_sym_345 δ.1) hf h1 h3 ((aux_sym_7288.G.aux_eq_lem_14449 hδ).trans (one_smul _ _).symm),
          aux_eq_lem_16075 hf h1 h3 ((one_mul _).trans (one_smul _ _).symm)]
        simp
      rw [l, aux_sym_6249, mul_add, mul_sub, aux_eq_lem_8012 (A := aux_sym_345 δ⁻¹.1) hf h1 h4 ((aux_sym_7288.G.aux_eq_lem_10170 (aux_sym_7288.G.aux_lem_7420 hδ)).trans (one_smul _ _).symm),
        aux_eq_lem_8012 hf h1 h4 ((mul_one _).trans (one_smul _ _).symm)]
      simp
  · obtain ⟨a', x', rfl⟩ := (iff_of_complex_lem_98 hi).1 x
    exact ⟨a', x', y⟩
end

def aux_decl_330 (f : Fin g₀ → Fin g) : Fin (g₀ + g₀) → Fin (g + g) :=
  Fin.addCases (fun i => Fin.castAdd g (f i)) fun i => Fin.natAdd g (f i)
theorem aux_injective_lem_203 {f : Fin g₀ → Fin g} (hf : Function.Injective f) : Function.Injective (aux_decl_330 f) := fun a b e => by
  induction a using Fin.addCases <;> induction b using Fin.addCases <;> simp [aux_decl_330, Fin.ext_iff, -Fin.natAdd_eq_addNat] at e ⊢
  · exact congrArg _ (hf (Fin.ext e))
  · rename_i i j; have := (f i).2; omega
  · rename_i i j; have := (f j).2; omega
  · exact congrArg _ (hf (Fin.ext e))
theorem aux_eq_lem_16197 (f : Fin g₀ → Fin g) (b : Bool) :
    ih (r + r) (aux_decl_330 f) ∘ aux_sym_7288.aux_sym_9982 (g := g₀) (r := r) b = aux_sym_7288.aux_sym_9982 b ∘ ih r f := funext fun i => by
  cases b <;> induction i using Fin.addCases <;> simp [ih, aux_decl_330, aux_sym_7288.aux_sym_9982, aux_sym_6586, -Fin.natAdd_eq_addNat]
theorem aux_eq_lem_9920 {R : Type} [CommRing R] (f : Fin g₀ → Fin g) (A B : AuxNs196 (g₀ + r) R) :
    up (ih (r + r) (aux_decl_330 f)) (aux_sym_5776 A B) = aux_sym_5776 (up (ih r f) A) (up (ih r f) B) := by
  simp only [aux_eq_lem_4751, aux_sym_8521, aux_lem_7278, aux_eq_lem_16197]
theorem aux_eq_lem_14134 {R : Type} [CommRing R] {A B A' B' : AuxNs196 (g + r) R} (e : aux_sym_5776 A B = aux_sym_5776 A' B') : A = A' ∧ B = B' := by
  have := fromBlocks_inj.1 ((reindex _ _).injective e)
  exact ⟨this.1, this.2.2.2⟩
theorem aux_eq_zero_lem_1239 {G : ℕ} {F : Fin (g₀ + g₁) → Fin G} {X : AuxNs196 G ℚ} (a : X * aux_decl_62 ℚ (F ∘ Fin.castAdd g₁) = 0)
    (b : X * aux_decl_62 ℚ (F ∘ Fin.natAdd g₀) = 0) : X * aux_decl_62 ℚ F = 0 := by
  rw [← aux_eq_lem_15806, ← Matrix.mul_assoc] at a b
  rw [← Matrix.mul_one (X * _), ← aux_eq_lem_5795 g₀ g₁]
  simp [up, Matrix.mul_add, ← Matrix.mul_assoc, a, b]
theorem aux_lem_15366 {f : Fin g₀ → Fin g} {𝔫 : Lie (g + r)} (h : auxDef_2385 f 𝔫) (b : Bool) :
    auxDef_2385 (r := r + r) (aux_decl_330 f) (aux_sym_9600 (aux_sym_7288.aux_sym_9982 b) 𝔫) := fun a x => by
  obtain ⟨n, y, rfl⟩ := (aux_iff_lem_1423 (aux_injective_lem_331 b)).1 x
  obtain ⟨h1, h2, h3, h4⟩ := h n y
  have key : ∀ n : AuxNs196 (g + r) ℚ, n * aux_decl_62 ℚ (Fin.castAdd r ∘ f) = 0 →
      up (aux_sym_7288.aux_sym_9982 b) n * aux_decl_62 ℚ (Fin.castAdd (r + r) ∘ aux_decl_330 f) = 0 := fun n e => by
    have e1 : (Fin.castAdd (r + r) ∘ aux_decl_330 f) ∘ Fin.castAdd g₀ = aux_sym_7288.aux_sym_9982 false ∘ Fin.castAdd r ∘ f :=
      funext fun i => by simp [aux_decl_330, aux_sym_7288.aux_sym_9982, aux_sym_6586, -Fin.natAdd_eq_addNat]
    have e2 : (Fin.castAdd (r + r) ∘ aux_decl_330 f) ∘ Fin.natAdd g₀ = aux_sym_7288.aux_sym_9982 true ∘ Fin.castAdd r ∘ f :=
      funext fun i => by simp [aux_decl_330, aux_sym_7288.aux_sym_9982, aux_sym_6586, -Fin.natAdd_eq_addNat]
    have z : ∀ b', up (aux_sym_7288.aux_sym_9982 b) n * aux_decl_62 ℚ (aux_sym_7288.aux_sym_9982 b' ∘ Fin.castAdd r ∘ f) = 0 := fun b' => by
      rw [← aux_eq_lem_15806, up, Matrix.mul_assoc, ← Matrix.mul_assoc (aux_decl_62 ℚ _)ᵀ]
      cases b <;> cases b' <;>
        simp [aux_eq_lem_5963 (aux_injective_lem_331 _), aux_eq_zero_lem_962 aux_ne_lem_72, aux_eq_zero_lem_962 fun x y => (aux_ne_lem_72 y x).symm, Matrix.mul_assoc, e]
    exact aux_eq_zero_lem_1239 (e1 ▸ z false) (e2 ▸ z true)
  refine ⟨⟨aux_lem_11723 h1.1, by rw [aux_eq_lem_9443 (aux_lem_3359 b), h1.2, zero_smul, zero_smul, aux_lem_32589]⟩, (aux_iff_lem_1423 (aux_injective_lem_331 b)).2 ⟨_, h2, by
    rw [aux_eq_lem_16184 (aux_lem_3359 b), aux_eq_lem_8587 (aux_lem_3359 b), aux_sym_8521]⟩, ?_, key n h4⟩
  simpa [aux_lem_2742] using congrArg transpose (key nᵀ (by simpa using congrArg transpose h3))

theorem aux_sym_2472 {f : Fin g₀ → Fin g} (hf : Function.Injective f) {𝔫 h_step_31483 : Lie (g + r)} (h : auxDef_2385 f 𝔫) (h' : auxDef_2385 f h_step_31483)
    {𝔞 : Lie ((g₀ + g₀) + (r + r))} (ha : ∀ A ∈ 𝔞, auxDef_2505 A) {N : ℕ} (s : aux_sym_1601 𝔞 N) (t : AuxNs4273 𝔫.toSubmodule N)
    (t' : AuxNs4273 h_step_31483.toSubmodule N) : ∃ 𝔮 : Lie ((g + g) + (r + r)), (∀ A ∈ 𝔮, auxDef_2505 A) ∧ aux_sym_1601 𝔮 N ∧
      ∀ Y' Y : AuxNs196 (g + r) ℂ, aux_sym_5776 Y' Y ∈ aux_sym_2832.aux_sym_13 𝔮 ↔ ∃ A' A : AuxNs196 (g₀ + r) ℂ, aux_sym_5776 A' A ∈ aux_sym_2832.aux_sym_13 𝔞 ∧
        Y' - up (ih r f) A' ∈ aux_sym_2832.aux_sym_13 h_step_31483 ∧ Y - up (ih r f) A ∈ aux_sym_2832.aux_sym_13 𝔫 := by
  have b : ∀ a ∈ aux_sym_9600 (aux_sym_7288.aux_sym_9982 false) h_step_31483, ∀ n ∈ aux_sym_9600 (aux_sym_7288.aux_sym_9982 true) 𝔫, a * n - n * a ∈ aux_sym_9600 (aux_sym_7288.aux_sym_9982 true) 𝔫 := fun a x n y => by
    obtain ⟨a, -, rfl⟩ := (aux_iff_lem_1423 (aux_injective_lem_331 _)).1 x
    obtain ⟨n, -, rfl⟩ := (aux_iff_lem_1423 (aux_injective_lem_331 _)).1 y
    rw [aux_eq_zero_lem_547 aux_ne_lem_72, aux_eq_zero_lem_547 fun x y => (aux_ne_lem_72 y x).symm, sub_self]
    exact zero_mem _
  obtain ⟨𝔮, p, z, e⟩ := aux_sym_98 (r := r + r) (𝔫 := aux_sym_9600 (aux_sym_7288.aux_sym_9982 false) h_step_31483 ⊔ aux_sym_9600 (aux_sym_7288.aux_sym_9982 true) 𝔫) (aux_injective_lem_203 hf) (fun n y => by
    obtain ⟨a, x, y⟩ := (aux_iff_lem_4 b).1 y
    obtain ⟨a1, a2, a3, aux_sym_6438⟩ := aux_lem_15366 h' false a x
    obtain ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087⟩ := aux_lem_15366 h true _ y
    rw [← add_sub_cancel a n]
    exact ⟨by simpa using a1.add aux_sym_8407, (aux_iff_lem_4 b).2 ⟨_, a2, by convert aux_sym_6691 using 1; noncomm_ring⟩,
      by rw [Matrix.mul_add, a3, aux_sym_5404, add_zero], by rw [Matrix.add_mul, aux_sym_6438, aux_sym_9087, add_zero]⟩) ha s (fun n y => by
    obtain ⟨a, x, y⟩ := (aux_iff_lem_4 b).1 y
    rw [← add_sub_cancel a n]
    refine add_mem (Submodule.span_mono ?_ (aux_lem_21643 (aux_injective_lem_331 _) t' x)) (Submodule.span_mono ?_ (aux_lem_21643 (aux_injective_lem_331 _) t y))
    · exact fun _ w => ⟨le_sup_left (b := aux_sym_9600 (aux_sym_7288.aux_sym_9982 true) 𝔫) w.1, w.2⟩
    · exact fun _ w => ⟨le_sup_right (a := aux_sym_9600 (aux_sym_7288.aux_sym_9982 false) h_step_31483) w.1, w.2⟩)
  refine ⟨𝔮, p, z, fun Y' Y => (e _).trans ⟨fun ⟨A, x, y⟩ => ?_, fun ⟨A', A, x, y', y⟩ => ⟨_, x, (aux_lem_30431 b).2
    ⟨_, (iff_of_complex_lem_98 (aux_injective_lem_331 _)).2 ⟨_, y', rfl⟩, (iff_of_complex_lem_98 (aux_injective_lem_331 _)).2 ⟨_, y, by
      simp only [aux_eq_lem_9920]; simp only [aux_eq_lem_4751, aux_sym_6309]; abel⟩⟩⟩⟩⟩
  obtain ⟨a, aux_sym_2778, y2⟩ := (aux_lem_30431 b).1 y
  obtain ⟨n', y', rfl⟩ := (iff_of_complex_lem_98 (aux_injective_lem_331 _)).1 aux_sym_2778
  obtain ⟨n, y, w⟩ := (iff_of_complex_lem_98 (aux_injective_lem_331 _)).1 y2
  have hi := aux_injective_lem_212 (r := r + r) (aux_injective_lem_203 hf)
  have aux_sym_3055 : up (ih (r + r) (aux_decl_330 f)) A = aux_sym_5776 (Y' - n') (Y - n) := by
    simp only [aux_eq_lem_4751, aux_sym_6309] at w ⊢; rw [← w]; abel
  have o : up (ih (r + r) (aux_decl_330 f)) (1 : AuxNs196 _ ℂ) = aux_sym_5776 (up (ih r f) 1) (up (ih r f) 1) := by
    rw [← aux_eq_lem_9920, aux_sym_5776, fromBlocks_one]; exact congrArg _ (submatrix_one_equiv _).symm
  have aux_sym_2416 : up (ih (r + r) (aux_decl_330 f)) A = aux_sym_5776 (up (ih r f) ((aux_decl_62 ℂ (ih r f))ᵀ * (Y' - n') * aux_decl_62 ℂ (ih r f)))
      (up (ih r f) ((aux_decl_62 ℂ (ih r f))ᵀ * (Y - n) * aux_decl_62 ℂ (ih r f))) := by
    rw [← one_mul A, ← mul_one (1 * A), ← aux_sym_4102 hi, ← aux_sym_4102 hi, aux_sym_3055, o]
    simp only [aux_eq_lem_4751, add_mul, mul_add, aux_sym_4102 (aux_injective_lem_331 _), aux_eq_zero_lem_547 aux_ne_lem_72, aux_eq_zero_lem_547 fun x y => (aux_ne_lem_72 y x).symm,
      add_zero, zero_add]
    simp only [up, Matrix.mul_one, Matrix.mul_assoc]
  obtain ⟨u', u⟩ := aux_eq_lem_14134 (aux_sym_3055.symm.trans aux_sym_2416)
  rw [← aux_eq_lem_9920] at aux_sym_2416
  exact ⟨_, _, aux_lem_5275 hi aux_sym_2416 ▸ x, by rw [← u']; simpa using y', by rw [← u]; simpa using y⟩
end aux_sym_2832.aux_sym_6662
