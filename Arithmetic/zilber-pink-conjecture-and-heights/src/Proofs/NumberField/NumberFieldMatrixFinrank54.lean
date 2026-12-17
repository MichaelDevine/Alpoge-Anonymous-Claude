import Proofs.NumberField.NumberFieldMatrixSubmodule11
import Proofs.MvPolynomial.MvpolyMatrixFinrank16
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
variable {m n p : Type}
theorem aux_sym_10647.mul [Fintype n] {D D' : ℕ} {α : Matrix m n ℚ} {β : Matrix n p ℚ} (h : aux_sym_10647 D α) (h' : aux_sym_10647 D' β) :
    aux_sym_10647 (D * D') (α * β) := by
  obtain ⟨a, A, e⟩ := h
  obtain ⟨b, B, e'⟩ := h'
  refine ⟨Nat.mul_pos a b, A * B, (Matrix.map_mul (f := Int.castRingHom ℚ)).trans ?_⟩
  erw [e, e']
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Nat.cast_mul]
theorem aux_sym_10647.int (A : Matrix m n ℤ) : aux_sym_10647 1 (A.map (Int.cast : ℤ → ℚ)) := ⟨one_pos, A, by simp⟩
theorem aux_sym_10647.up {D D' : ℕ} {α : Matrix m n ℚ} (h : aux_sym_10647 D α) (h' : 0 < D') : aux_sym_10647 (D * D') α := by
  obtain ⟨a, A, e⟩ := h
  refine ⟨Nat.mul_pos a h', (D' : ℤ) • A, ?_⟩
  rw [mul_comm, Nat.cast_mul, ← smul_smul, ← e]
  ext; simp
end
theorem aux_sym_10647.aux_decl_130 {D : ℕ} {α : AuxNs196 g ℚ} (s : α ∈ symplecticGroup (Fin g) ℚ) (h : aux_sym_10647 D α) : aux_sym_10647 D α⁻¹ := by
  obtain ⟨a, A, e⟩ := h
  have j : aux_sym_345 (J (Fin g) ℤ) = J (Fin g) ℚ := by ext (i | i) (j | j) <;> simp [aux_sym_345, J, one_apply]
  refine ⟨a, -J (Fin g) ℤ * Aᵀ * J (Fin g) ℤ, ?_⟩
  change aux_sym_345 _ = _
  rw [aux_sym_918.aux_sym_2869, aux_sym_918.aux_sym_2869, aux_sym_918.aux_eq_lem_5993, j, SymplecticGroup.inv_eq_symplectic_inv _ s, aux_sym_345, transpose_map, e]
  simp
theorem aux_sym_10647.aux_sym_307 {D : ℕ} {α β : AuxNs196 g ℚ} {u u' u'' : ℕ → AuxNs196 g ℤ} (h : aux_sym_10647 D α) (l : aux_sym_5838 u u'' α β)
    (i : ∀ N, 0 < N → AuxNs1940 N (u' N * u N) 1) : aux_sym_10647 D β := by
  obtain ⟨a, A₁, e⟩ := h
  obtain ⟨D₀, A, B, d, eA, eB, c⟩ := l
  have d' : (D₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.2 d.ne'
  have x : D • A = D₀ • A₁ := Matrix.ext fun i j => Int.cast_injective (α := ℚ) (by
    have p := congrFun (congrFun e i) j
    have q := congrFun (congrFun eA i) j
    simp only [aux_sym_345, map_apply, Matrix.smul_apply, smul_eq_mul, nsmul_eq_mul] at p q ⊢
    push_cast
    rw [p, q]; ring)
  have y : AuxNs1940 D₀ (D • B) 0 := by
    have c1 := aux_sym_918.aux_sym_4059.1 (c D₀ d)
    have aux_sym_7635 := aux_sym_918.aux_sym_4059.1 (i D₀ d)
    have z : AuxNs1940 D₀ (D₀ • A₁) 0 := fun i j => ⟨A₁ i j, by rw [sub_zero, Matrix.smul_apply, nsmul_eq_mul]⟩
    rw [← x, aux_sym_918.aux_sym_4059] at z
    rw [map_mul, map_one, mul_eq_one_comm] at aux_sym_7635
    simp only [map_mul, map_nsmul, map_zero, aux_sym_918.aux_sym_4059] at c1 z ⊢
    rw [← mul_one (D • _), ← aux_sym_7635, ← mul_assoc, smul_mul_assoc, ← c1, ← mul_smul_comm, z, mul_zero, zero_mul]
  choose C hC using y
  refine ⟨a, of C, Matrix.ext fun i j => mul_left_cancel₀ d' ?_⟩
  have p := congrArg (Int.cast : ℤ → ℚ) (hC i j)
  have q := congrFun (congrFun eB i) j
  rw [sub_zero, Matrix.smul_apply] at p
  simp only [aux_sym_345, map_apply, Matrix.smul_apply, smul_eq_mul, nsmul_eq_mul, of_apply] at p q ⊢
  push_cast at p
  rw [← p, q]; ring
theorem aux_lem_17282 {α β : AuxNs196 (g + r) ℚ} (h : aux_decl_405 α) (h' : aux_decl_405 β) : aux_decl_405 (α * β) :=
  ⟨mul_mem h.1 h'.1, fun j => by rw [← mulVec_mulVec, h'.2, h.2]⟩
theorem aux_lem_8354 : aux_decl_405 (1 : AuxNs196 (g + r) ℚ) := ⟨one_mem _, fun _ => one_mulVec _⟩
theorem aux_sym_3653 (E : Ext) {α : AuxNs196 (g + r) ℚ} (h : aux_decl_405 α) {T : aux_sym_3628 (g + r)} (hT : T ∈ aux_sym_10858 g r) : complexDef_601 α⁻¹ (complexDef_601 α T) = T := by
  rw [← ((E.aux_sym_2765.2.2.2.1 g r T hT).2.2.2 α h).2.2 _ (E.aux_sym_2765.2.2.2.2.2.1 g r α h).1,
    nonsing_inv_mul _ (SymplecticGroup.symplectic_det h.1), ((E.fr.hL2 _).2.2.1 T).1]
theorem of_submodule_lem_4 {Y Y' : ℕ} {𝔨 : Lie g} {B : Submodule ℚ (aux_sym_2832.aux_sym_8656 g r ℚ)} {L : Sub r} (t : submoduleDef_97 Y 𝔨 B L) (h : Y ≤ Y') :
    submoduleDef_97 Y' 𝔨 B L := ⟨t.1, of_matrix_lem_315 t.2.1 h, of_matrix_lem_315 t.2.2.1 h, of_matrix_lem_315 t.2.2.2 h⟩
theorem aux_lem_29386 {M : ℕ} {𝒯 : Finset (Finset (aux_sym_6119 g M))} (aux_sym_9404 : DetComplexDerivStruct g r M 𝒯) {T : aux_sym_3628 (g + r)} (hT : T ∈ aux_sym_10858 g r) :
    co M T ≠ 0 := fun e => ((aux_sym_9404.off T hT).2 none).elim fun c h => h (congrFun e _)
theorem eq_of_ring_hom_complex_lem_84 (E : Ext) {M : ℕ} {𝒯 : Finset (Finset (aux_sym_6119 g M))} (aux_sym_9404 : DetComplexDerivStruct g r M 𝒯) {σ : ℂ ≃+* ℂ} {T U V : aux_sym_3628 (g + r)}
    (a : F.AuxNs39 (aux_sym_10858 g r) (co M) σ T U) (b : F.AuxNs39 (aux_sym_10858 g r) (co M) σ T V) :
    ∃ γ, aux_decl_405 γ ∧ aux_sym_10647 1 γ ∧ V = complexDef_601 γ U := by
  obtain ⟨γ, h, e⟩ := aux_sym_9404.sep U a.2.1 V b.2.1 (of_complex_lem_926 ((eq_of_complex_lem_200 b.2.2).trans (eq_of_complex_lem_200 a.2.2).symm))
  exact ⟨aux_sym_345 γ.1, ((E.aux_sym_2765.2.1 g r).2.2.1 γ ((aux_sym_9404.mem γ).1 h).1).1, aux_sym_10647.int _, e.trans ((E.fr.hL2 _).1 _ _)⟩

theorem aux_lem_24232 : auxDef_8889 := by
  intro E g2 h0 hQ hL hD hN hH hP hB g
  obtain ⟨-, -, -, good, aux_sym_9404, gc⟩ := E.b
  refine aux_sym_6693 (aux_lem_9112 (hH g) (aux_lem_5978 _ (g + 1) fun a _ => aux_lem_9112 (hP a) (good a))) fun M M0 ⟨hH, lv⟩ r => ?_
  obtain ⟨cN, hN⟩ := hN g r
  obtain ⟨cH, hH⟩ := hH r
  choose! aux_sym_6792 hP using fun a ha => (lv a ha).1 (g - a) r
  choose aux_sym_9065 hL using fun a => hL a r
  choose aux_sym_5078 hQ using fun a => hQ a r
  obtain ⟨c1, h1⟩ := aux_lem_14433 (fun a => aux_sym_6792 a + aux_sym_9065 a + aux_sym_5078 a + cH + Fintype.card (aux_sym_3063 a r M) ^ 2) g
  have aux_sym_9633 := (aux_sym_7730.aux_decl_6.add aux_sym_7730.aux_sym_105).pow cN
  have aux_sym_1632 := (aux_sym_9633.add aux_sym_7730.aux_sym_105).pow c1
  obtain ⟨c, hc⟩ := (((aux_sym_7730.const c1).mul (aux_sym_1632.mul (aux_sym_1632.add aux_sym_7730.aux_sym_62))).add (aux_sym_1632.mul aux_sym_1632)).add
    ((((aux_sym_9633.mul aux_sym_1632).add ((aux_sym_1632.add aux_sym_9633).add (((aux_sym_7730.aux_sym_62.add aux_sym_7730.aux_decl_6).add aux_sym_7730.aux_sym_105).pow c1))).add aux_sym_7730.aux_sym_105).pow c1)
  refine ⟨c, fun X T k _ y aux_sym_5471 hT aux_sym_8177 => ?_⟩
  obtain ⟨g₀, g₁, Y, rfl, g1, hY, α, D, T₀, m₀, T₁, m₁, 𝔨, B, L, pα, dα, aux_sym_10601, eα, t, ad, aux_sym_6589, ins⟩ := hN X T hT.1 aux_sym_8177
  have hP := hP g₁ (by omega)
  rw [Nat.add_sub_cancel] at hP
  obtain ⟨_, _, aux_sym_1573⟩ := (lv (g₀ + g₁) (by omega)).2
  obtain ⟨_, _, h_step_14771⟩ := (lv g₀ (by omega)).2
  obtain ⟨_, _, h_step_49490⟩ := (lv g₁ (by omega)).2
  have b := h1 (g₀ + g₁) le_rfl
  have b₀ := h1 g₀ (by omega)
  have b₁ := h1 g₁ (by omega)
  change complexDef_601 α T = _ at eα
  obtain ⟨k₁, l₁, d₁, p₁, t₁⟩ := hH T k α D ⟨hT.1, inferInstance, hT.2.1, fun i j => by
    have := (y (i, j)).2; rwa [hT.2.2] at this⟩ pα dα
  rw [eα] at p₁ t₁
  obtain ⟨S, k₂, aux_sym_8567, hs, l₂, d₂, p₂, t₂⟩ := hP T₀ m₀ T₁ m₁ k₁ Y 𝔨 B L p₁ t ad aux_sym_6589
  have := p₂.2.1
  have := aux_sym_1319 k₂
  have up : ∀ (W : ℝ) (a e : ℕ), X ≤ W → a ≤ Y → e ≤ c1 → ((a : ℝ) + 2) ^ e ≤ ((W + 2) ^ cN + 2) ^ c1 := fun W a e w ha he => by
    have : (a : ℝ) ≤ (W + 2) ^ cN := (Nat.cast_le.2 ha).trans (hY.trans (by gcongr))
    exact (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) a]) he).trans (by gcongr)
  have u1 := up X D cH le_rfl aux_sym_10601 (by omega)
  have aux_sym_8753 := up X Y (aux_sym_6792 g₁) le_rfl le_rfl (by omega)
  have hX := (hc X aux_sym_5471).2
  beta_reduce at hX
  have aux_sym_1489 : 0 ≤ ((X + 2) ^ cN + 2) ^ c1 := by positivity
  have hX1 : c1 * (((X + 2) ^ cN + 2) ^ c1 * (((X + 2) ^ cN + 2) ^ c1 + 1)) + ((X + 2) ^ cN + 2) ^ c1 *
    ((X + 2) ^ cN + 2) ^ c1 ≤ X ^ c := le_trans (le_add_of_nonneg_right (by positivity)) hX
  clear hX
  generalize ((X + 2) ^ cN + 2) ^ c1 = V at u1 aux_sym_8753 aux_sym_1489 hX1
  refine ⟨g₀, by omega, T₀ + aux_sym_161 g₀ S, L, k₂, this, fun i => ⟨_, p₂.2.2.2 i.1 i.2⟩, l₁.trans l₂, ?_,
    ⟨p₂.1, p₂.2.2.1, fun _ => rfl⟩, ?_, t.1.2.1, fun σ T' h_step_15948 𝔲 Z hu z aux_sym_4629 h_step_40520 nb => ?_⟩
  · have a₂ : (Module.finrank ℚ k₂ : ℝ) ≤ Module.finrank ℚ k * (D + 2) ^ cH * (Y + 2) ^ aux_sym_6792 g₁ := by
      exact_mod_cast d₂.trans (Nat.mul_le_mul_right _ d₁)
    calc _ ≤ (Module.finrank ℚ k : ℝ) * V * V := a₂.trans (by gcongr)
      _ = V * V * Module.finrank ℚ k := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_trans (le_add_of_nonneg_left (by positivity)) hX1) (Nat.cast_nonneg _)
  · have aux_sym_3129 := aux_sym_6339 y
    have a := ((h0.1 _ _).2.2.2 k y (aux_lem_29386 (aux_sym_9404 _ r M _ _ aux_sym_1573) hT.1) hT.2.2).1
    have a₁ : complexDef_631 (co M (aux_sym_4711 T₀ T₁)) ≤ V * (ht y + 1) := t₁.trans
      ((mul_le_mul_of_nonneg_left (add_le_add_left a 1) (by positivity)).trans (by gcongr))
    have a₂ : complexDef_631 (co M (T₀ + aux_sym_161 g₀ S)) ≤ V * ((V + 1) * (ht y + 1)) := t₂.trans
      ((mul_le_mul_of_nonneg_left (show _ ≤ (V + 1) * (ht y + 1) by linarith) (by positivity)).trans (by gcongr))
    have a₃ : (Fintype.card (aux_sym_3063 g₀ r M) : ℝ) ^ 2 ≤ c1 := by exact_mod_cast le_trans (Nat.le_add_left _ _) b₀
    refine ((h0.1 _ _).2.2.2 k₂ _ (aux_lem_29386 (aux_sym_9404 _ r M _ _ h_step_14771) p₂.1) fun _ => rfl).2.trans ?_
    calc _ ≤ (Fintype.card (aux_sym_3063 g₀ r M) : ℝ) ^ 2 * (V * ((V + 1) * (ht y + 1))) := by gcongr
      _ ≤ c1 * (V * ((V + 1) * (ht y + 1))) := by gcongr
      _ = c1 * (V * (V + 1)) * (ht y + 1) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_trans (le_add_of_nonneg_right (by positivity)) hX1) (by positivity)
  have aux_sym_8455 := aux_le_lem_10394 nb
  obtain ⟨n₁, s1, s2, aux_sym_7098, -⟩ := shift E m₁ aux_sym_8567.neg
  have h_step_20637 := ((hD g₀ g₁ r).1 _ m₀ _ m₁).2.2.2.2.2.1 S aux_sym_8567
  have h_step_50672 : aux_sym_2832.aux_sym_7570 (mk true 𝔨 B L) (T₁ + aux_sym_161 g₁ (-S)) := ((E.aux_sym_2765.2.2.2.2.2.2 g₁ r _ n₁).2.1 𝔨 B L t.1).1.2
    ⟨s1.symm ▸ ad, s2.symm ▸ aux_sym_6589, by rwa [aux_sym_7098, ← sub_eq_add_neg]⟩
  obtain ⟨U, u, mk, h_step_24890⟩ := gc _ r M M0 aux_sym_1573.aux_sym_7594 σ (eq_of_ring_hom_complex_lem_34 M0 z) T hT.1
  obtain ⟨U₀, u₀, mk₀, h_step_28390⟩ := gc _ r M M0 h_step_14771.aux_sym_7594 σ (eq_of_ring_hom_complex_lem_34 M0 z) _ p₂.1
  obtain ⟨U₁, u₁, mk₁, -⟩ := gc _ r M M0 h_step_49490.aux_sym_7594 σ (eq_of_ring_hom_complex_lem_34 M0 z) _ n₁
  obtain ⟨γ, h_step_5350, h_step_45792, rfl⟩ := eq_of_ring_hom_complex_lem_84 E (aux_sym_9404 _ r M _ _ aux_sym_1573) h_step_24890 aux_sym_4629
  obtain ⟨γ₀, h_step_16805, h_step_17189, e₀⟩ := eq_of_ring_hom_complex_lem_84 E (aux_sym_9404 _ r M _ _ h_step_14771) h_step_40520 h_step_28390
  have h_step_17618 := hQ g₀ γ₀ 1 1 _ Z _ _ h_step_16805 aux_lem_8354 h_step_17189 (aux_sym_918.aux_eq_lem_9282 ▸ aux_sym_10647.int 1) (aux_lem_15937 hu t.1.2.1) nb
  rw [← e₀, ((E.fr.hL2 _).2.2.1 _).1] at h_step_17618
  obtain ⟨aux_sym_2424, mk₂, -⟩ := ((E.aux_sym_7594.2.1 _ _).1 σ _ _ _ (((E.aux_sym_7594.2.1 _ _).1 σ _ _ _ mk₁).2.2.1 _ _ _ _ _ mk₀)).2.2.2 r (aux_sym_92 r)
  change RingHomComplexStruct2 σ (aux_sym_4711 _ _) (aux_sym_4711 _ _) _ at mk₂
  rw [h_step_20637, ← eα] at mk₂
  obtain ⟨β, pβ, aux_sym_3262, eβ⟩ := g2 _ r σ T U _ u aux_sym_2424 α pα mk mk₂
  obtain ⟨u', -, aux_sym_6253⟩ := ((E.aux_sym_7594.2.1 _ _).1 σ _ _ _ mk).1
  obtain ⟨β₁, D₁, h_step_22272, B', h_step_10733, h_step_25936, h_step_46719, t', aux_sym_7403⟩ := hL g₁ σ _ _ _ Y 𝔨 B L mk₁ t h_step_50672
  obtain ⟨β₂, h_step_48265, h_step_33605, h_step_33631⟩ := ((hD g₀ g₁ r).1 _ mk₀.tgt _ mk₁.tgt).2.2.2.2.2.2.2 β₁ D₁ h_step_10733 h_step_25936
  have h_step_53011 := hB g₀ g₁ r _ _ _ _ ((Y + 2) ^ aux_sym_9065 g₁ + Y) _ 𝔨 B h_step_22272 B' L 𝔲 (of_submodule_lem_4 t (Nat.le_add_left _ _))
    (of_submodule_lem_4 t' (Nat.le_add_right _ _)) h_step_50672 aux_sym_7403 hu (h_step_20637.symm ▸ ins) h_step_17618
  rw [h_step_20637, ← eα, ← h_step_33631, eβ, ← ((E.aux_sym_2765.2.2.2.1 _ r U mk.tgt).2.2.2 β pβ).2.2 _ h_step_48265] at h_step_53011
  have h_step_878 := aux_lem_17282 h_step_48265 pβ
  have h_step_28898 := (E.aux_sym_2765.2.2.2.2.2.1 _ r _ h_step_878).1
  have h_step_9987 := hQ _ (γ * (β₂ * β)⁻¹) α⁻¹ (D * D₁) 𝔲 _ _ _ (aux_lem_17282 h_step_5350 h_step_28898) (E.aux_sym_2765.2.2.2.2.2.1 _ r _ pα).1
    (by simpa [mul_comm D₁] using h_step_45792.mul ((h_step_33605.mul (dα.aux_sym_307 aux_sym_3262 aux_sym_6253)).aux_decl_130 h_step_878.1)) ((dα.aux_decl_130 pα.1).up h_step_25936.1) hu h_step_53011
  rw [aux_sym_3653 E pα hT.1, ((E.aux_sym_2765.2.2.2.1 _ r _ ((E.aux_sym_2765.2.2.2.1 _ r U mk.tgt).2.2.2 _ h_step_878).1).2.2.2 _ h_step_28898).2.2 _ h_step_5350,
    aux_sym_3653 E h_step_878 mk.tgt] at h_step_9987
  refine aux_lem_21254 h_step_9987 (le_trans ?_ (le_trans (le_add_of_nonneg_left ?_) (hc (X + Z) (by linarith)).2))
  · have v1 := up (X + Z) Y (aux_sym_9065 g₁) (by linarith) le_rfl (by omega)
    have v2 : (Y : ℝ) ≤ (X + Z + 2) ^ cN := hY.trans (by gcongr; linarith)
    have v3 : (D : ℝ) ≤ (X + Z + 2) ^ cN := (Nat.cast_le.2 aux_sym_10601).trans v2
    have aux_sym_5719 : (D₁ : ℝ) ≤ ((X + Z + 2) ^ cN + 2) ^ c1 := le_trans (by exact_mod_cast h_step_46719) v1
    have aux_sym_3314 : (1 + Z + 2) ^ aux_sym_5078 g₀ ≤ (1 + (X + Z) + 2) ^ c1 :=
      (pow_le_pow_right₀ (by linarith) (show _ ≤ c1 by omega)).trans (by gcongr; linarith)
    push_cast
    refine (pow_le_pow_right₀ (le_add_of_nonneg_of_le (by positivity) one_le_two) (show _ ≤ c1 by omega)).trans ?_
    gcongr
  · positivity
end aux_sym_2832.aux_sym_6662
