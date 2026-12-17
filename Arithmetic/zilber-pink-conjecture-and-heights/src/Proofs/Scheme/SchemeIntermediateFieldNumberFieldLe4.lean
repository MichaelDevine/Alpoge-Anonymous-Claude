import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly156
import Proofs.Scheme.SchemeMvpolyMatrixEq4
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleEq46
import Proofs.MvPolynomial.MvpolyMatrixSubmoduleExists4
import Proofs.General.AuxLemmas1497
import Proofs.Scheme.SchemeMvpolyMatrixMem

set_option autoImplicit false
noncomputable section
namespace AuxNs893.aux_sym_220
open aux_sym_9078 Matrix MvPolynomial
open aux_sym_3620 (aux_sym_6058 E aux_sym_8248 Le aux_eq_lem_13993 aux_eq_lem_13095 aux_eq_lem_9873 aux_le_lem_7464 aux_le_lem_9176 aux_le_lem_6896 aux_sym_8093 aux_sym_10407)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem aux_le_lem_1476 (k x : ℕ) : aux_sym_8248 k x ≤ ack 4 (x + k) := by
  induction k with
  | zero => exact (lt_ack_right 4 x).le
  | succ k ih =>
    rw [← add_assoc, show 4 = 3 + 1 from rfl, ack_succ_succ, ack_three, aux_eq_lem_13993, pow_add]
    have h1 : 2 ^ aux_sym_8248 k x ≤ 2 ^ ack (3 + 1) (x + k) := Nat.pow_le_pow_right two_pos ih
    have h2 := Nat.two_pow_pos (ack (3 + 1) (x + k))
    generalize 2 ^ ack (3 + 1) (x + k) = y at h1 h2 ⊢
    generalize 2 ^ aux_sym_8248 k x = z at h1 ⊢
    omega
theorem aux_le_lem_7764 (x k : ℕ) : E k x ≤ ack 5 (x + 2 * k) := by
  induction k with
  | zero => exact (lt_ack_right 5 x).le
  | succ k ih =>
    rw [show x + 2 * (k + 1) = x + 2 * k + 1 + 1 by ring, show 5 = 4 + 1 from rfl, ack_succ_succ, ack_succ_succ, aux_eq_lem_13095]
    refine (aux_le_lem_1476 _ _).trans (ack_le_ack le_rfl (le_trans ?_ (ack_le_ack (show 2 ≤ 4 by norm_num) ih)))
    rw [ack_two]; omega
theorem aux_sym_373 {R c x M D μ ω : ℕ} {H : ℝ} (h0 : 0 ≤ H) (aux_sym_6736 : 1 ≤ R) (hμ : μ ≤ R) (hM : M ≤ R)
    (hω : (ω : ℝ) ≤ (D + μ * H + 2) ^ c) (hx : 2 * ((R + 1) * c) + 2 * R ≤ x) :
    (ω : ℝ) ≤ (D + H + 2) ^ x ∧ ((ω * ω : ℕ) : ℝ) ≤ (D + H + 2) ^ x ∧ ((M ^ 2 * ω : ℕ) : ℝ) ≤ (D + H + 2) ^ x := by
  have d0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have y2 : (2 : ℝ) ≤ D + H + 2 := by linarith
  have r1 : (1 : ℝ) ≤ R := by exact_mod_cast aux_sym_6736
  have m1 : (μ : ℝ) ≤ R := by exact_mod_cast hμ
  have aux_sym_1112 : (M : ℝ) ≤ R := by exact_mod_cast hM
  have a : D + μ * H + 2 ≤ R * (D + H + 2) := by nlinarith [mul_le_mul_of_nonneg_right m1 h0]
  have a0 : 0 ≤ D + μ * H + 2 := by positivity
  generalize D + H + 2 = y at *
  have b : (R : ℝ) ≤ y ^ R := le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two y2 R)
  have aux_sym_2778 : (1 : ℝ) ≤ y := by linarith
  have w : (ω : ℝ) ≤ y ^ ((R + 1) * c) := by
    rw [pow_mul, pow_succ]
    exact hω.trans (pow_le_pow_left₀ a0 (a.trans (mul_le_mul_of_nonneg_right b (by linarith))) c)
  refine ⟨w.trans (pow_le_pow_right₀ aux_sym_2778 (by omega)), ?_, ?_⟩ <;> push_cast
  · refine (mul_le_mul w w (Nat.cast_nonneg _) (by positivity)).trans ?_
    rw [← pow_add]; exact pow_le_pow_right₀ aux_sym_2778 (by omega)
  · refine (mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (aux_sym_1112.trans b) 2) w (Nat.cast_nonneg _) (by positivity)).trans ?_
    rw [← pow_mul, ← pow_add]; exact pow_le_pow_right₀ aux_sym_2778 (by omega)
theorem aux_le_lem_4261 {x g r M δ n : ℕ} (aux_sym_3409 : aux_sym_6058 x) (h1 : g ≤ x) (h2 : r ≤ x) (h3 : M ≤ x) (h4 : δ ≤ x)
    (h : n ≤ (r * r + 1) * M ^ (g + g)) : n ≤ E 1 x ∧ (δ + 1) ^ n ≤ E 1 x ∧ (δ + 1) ^ n * (δ + 1) ^ n ≤ E 1 x := by
  have c1 : Le 3 x (r * r + 1) := Le.add (j := 2) (Le.mul (j := 1) (Le.aux_decl_256 h2) (Le.aux_decl_256 h2)) Le.aux_sym_373
  have c2 : Le 3 x (M ^ (g + g)) := Le.pow (j := 1) (Le.aux_decl_256 h3) (Le.add (j := 0) (Le.aux_decl_256 h1) (Le.aux_decl_256 h1))
  have cn : Le 4 x n := Le.aux_sym_224 h (Le.mul c1 c2)
  have cp : Le 6 x ((δ + 1) ^ n) := Le.pow (j := 4) (Le.add (j := 3) (Le.aux_decl_256 h4) Le.aux_sym_373) cn
  have aux_sym_8218 : Le 7 x ((δ + 1) ^ n * (δ + 1) ^ n) := Le.mul cp cp
  exact ⟨aux_sym_10407 aux_sym_3409 (Le.mono cn), aux_sym_10407 aux_sym_3409 (Le.mono cp), aux_sym_10407 aux_sym_3409 (Le.mono aux_sym_8218)⟩
theorem aux_lem_30646 {R c : ℕ} (aux_sym_10091 : aux_sym_6058 c) (h : R ≤ c) : 2 * ((R + 1) * c) + 2 * R ≤ E 1 c := by
  have c1 : Le 3 c (2 * ((R + 1) * c)) :=
    Le.mul (j := 2) Le.aux_sym_373 (Le.mul (j := 1) (Le.add (j := 0) (Le.aux_decl_256 h) Le.aux_sym_373) (Le.aux_decl_256 le_rfl))
  have c2 : Le 3 c (2 * R) := Le.mul (j := 2) Le.aux_sym_373 (Le.aux_decl_256 h)
  exact aux_sym_10407 aux_sym_10091 (Le.mono (Le.add c1 c2))
theorem aux_sym_226 {g r M δ n : ℕ} (bM : aux_sym_6058 M) (h : n ≤ (r * r + 1) * M ^ (g + g)) : ∃ R, aux_sym_6058 R ∧ M + g + r + δ ≤ R ∧
    E 95 M ≤ R ∧ n ≤ R ∧ (δ + 1) ^ n ≤ R ∧ (δ + 1) ^ n * (δ + 1) ^ n ≤ R ∧
    2 * ((R + 1) * E (600 * ((g + r) ^ 2 + 3)) R) + 2 * R ≤ aux_sym_10904 g r M δ := by
  have e : M + g + r + δ + 2 * (1 + 600 * ((g + r) ^ 2 + 3) + 95) ≤ M + δ + 1500 * (g + r + 2) ^ 2 := by nlinarith
  obtain ⟨x, hx⟩ : ∃ x, x = M + g + r + δ := ⟨_, rfl⟩
  rw [← hx] at e ⊢
  have aux_sym_3409 : aux_sym_6058 x := bM.mono (by omega)
  obtain ⟨a, b, c⟩ := aux_le_lem_4261 aux_sym_3409 (δ := δ) (by omega) (by omega) (by omega) (by omega) h
  have u : E 1 x ≤ E 95 x := aux_le_lem_9176 (by norm_num) x
  refine ⟨E 95 x, aux_sym_3409.E 95, aux_le_lem_6896 95 x, aux_le_lem_7464 95 (by omega), a.trans u, b.trans u, c.trans u,
    (aux_lem_30646 ((aux_sym_3409.E 95).E _) (aux_le_lem_6896 _ _)).trans ?_⟩
  rw [aux_eq_lem_9873, aux_eq_lem_9873]
  exact (aux_le_lem_7764 _ _).trans (ack_le_ack le_rfl e)
theorem eq_of_complex_lem_759 {A : Type} {X : Set A} {𝓕 𝓕' : Set (A → ℂ)} (h : F.aux_sym_223 X 𝓕 = F.aux_sym_223 X 𝓕') (aux_sym_1043 : Set A → Prop) :
    F.dim X 𝓕 = F.dim X 𝓕' ∧ F.auxDef_1201 X 𝓕 aux_sym_1043 = F.auxDef_1201 X 𝓕' aux_sym_1043 := by
  have a : F.auxDef_14139 X 𝓕 = F.auxDef_14139 X 𝓕' := by unfold F.auxDef_14139; rw [h]
  have b : F.dim X 𝓕 = F.dim X 𝓕' := by unfold F.dim F.aux_decl_20; rw [a]
  exact ⟨b, by unfold F.auxDef_1201 F.aux_sym_3781; rw [a, b]⟩
theorem aux_eq_lem_5414 {g r : ℕ} (M : ℕ) (T : aux_sym_3628 (g + r)) : aux_sym_6817 M T = aux_sym_2832.co M (aux_sym_2832.aux_sym_220.aux_sym_43 (M : ℚ)⁻¹ T) := by
  have : ∀ i : Fin (g + r), aux_sym_2832.aux_sym_220.aux_sym_9138 g (M : ℚ)⁻¹ i = Fin.addCases (fun _ => 1) (fun _ => (M : ℂ)⁻¹) i := fun i => by
    induction i using Fin.addCases <;> simp [aux_sym_2832.aux_sym_220.aux_sym_9138]
  simp only [aux_sym_6817, aux_sym_2832.aux_sym_220.aux_sym_43, this]
theorem card_lem_145 (g r M : ℕ) : Fintype.card (aux_sym_2832.aux_sym_3063 g r M) ≤ (r * r + 1) * M ^ (g + g) := by
  rw [Fintype.card_prod, Fintype.card_option]
  exact Nat.mul_le_mul (Nat.succ_le_succ ((Fintype.card_subtype_le _).trans (by simp))) (by simp)
theorem mvpoly_complex_ne_zero_lem_42 {A ι : Type} {x : A → ι → ℂ} {𝒲 : Set (Set A)} (f : 𝒲.Finite) {ω : ℕ} (c : 𝒲.ncard ≤ ω)
    (h : ∀ W ∈ 𝒲, ∃ P : MvPolynomial ι ℂ, P ≠ 0 ∧ aux_sym_3620.AuxNs781 Set.univ ω P ∧ ∀ p ∈ W, eval (x p) P = 0) :
    ∃ (e : ℕ) (P : MvPolynomial ι ℂ), e ≤ ω * ω ∧ P ≠ 0 ∧ P.IsHomogeneous e ∧ ∀ p ∈ ⋃₀ 𝒲, eval (x p) P = 0 := by
  have := f.fintype
  choose P p1 p2 aux_sym_838 using fun W : 𝒲 => h W W.2
  choose k aux_sym_5336 aux_sym_5555 using fun W => (p2 W).1
  refine ⟨∑ W, k W, ∏ W, P W, (Finset.sum_le_card_nsmul _ _ ω fun W _ => aux_sym_5336 W).trans (Nat.mul_le_mul_right _ ?_),
    Finset.prod_ne_zero_iff.2 fun W _ => p1 W, IsHomogeneous.prod _ _ _ fun W _ => aux_sym_5555 W, fun p ⟨W, a, b⟩ => ?_⟩
  · rwa [Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  · rw [map_prod]; exact Finset.prod_eq_zero (Finset.mem_univ ⟨W, a⟩) (aux_sym_838 _ p b)

def auxDef_10148 : Prop := ∀ g M, AuxNs34 6 g M → ∀ r 𝔲 (D : aux_sym_2832.AuxNs462 g r M 𝔲),
  F.Spec (aux_sym_2832.aux_sym_10858 g r) D.θ D.aux_sym_1043 D.aux_sym_251 D.AuxStruct232 (ex (1 / (2 * M ^ 2)))
end AuxNs893.aux_sym_220
namespace aux_sym_2832.aux_sym_220
open aux_sym_9078 Matrix MvPolynomial AuxNs893 AuxNs893.aux_sym_220
open aux_sym_3620 (aux_sym_6058 E aux_sym_8248 Le aux_eq_lem_9873 aux_le_lem_7464 aux_le_lem_9176 aux_le_lem_6896 aux_sym_8093 aux_sym_10407)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem of_subgroup_lem_26 (G : AuxStruct184) (l : aux_sym_3875) {g r M ω : ℕ} (hM : 0 < M) (Γ : Subgroup (aux_sym_5458 (g + r))) {𝔥 : Lie (g + r)}
    {T : aux_sym_3628 (g + r)} (a : aux_sym_7570 𝔥 T) (z : aux_sym_1601 𝔥 ω) {x : ℝ} (hx : ((M ^ 2 * ω : ℕ) : ℝ) ≤ x) :
    submoduleDef_86 Γ x (aux_decl_443 (subgroupDef_14 Γ) (aux_sym_43 (M : ℚ) '' aux_sym_179 𝔥 T)) := by
  have H : AuxNs165 := ⟨G.f.fld_1768, G.f.fld_1605, l.aux_sym_1008, l.fld_164, l.fld_558, l.aux_sym_8447⟩
  have n : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  obtain ⟨δ, p, z⟩ := z
  obtain ⟨𝔨, c⟩ := aux_exists_lem_379 G δ 𝔥
  obtain ⟨-, a1, aux_sym_3055, -⟩ := (aux_lem_4573 G l p c).2.2 T a.1
  obtain ⟨γ₀, b, κ, d⟩ := H.aux_decl_456 (aux_lem_7420 l p)
  obtain ⟨γ, e, -⟩ := H.lift M d
  obtain ⟨x1, aux_sym_9368, -, -, aux_sym_9616⟩ := (l.fld_2226 g r r ((M : ℚ) • 1)).1 _ (a1 a).1
  obtain ⟨aux_sym_647, aux_sym_3929, -⟩ := aux_sym_9616 𝔨 ((a1 a).aux_sym_9307 l)
  have a2 : aux_sym_7570 (aux_sym_68 ((M : ℚ) • 1 : AuxNs4330 r ℚ) 𝔨) _ := ((l.fld_1691 g r).2.2 _ x1).1.up
    (aux_sym_9368.le.trans (LieSubalgebra.lieSpan_mono fun _ ⟨c, a', v, S, s, t⟩ => ⟨c, a', v, S, (a1 a).aux_le_lem_7911 l s, t⟩)) aux_sym_647.2.1
  refine ⟨γ, aux_sym_68 ((M : ℚ) • 1 : AuxNs4330 r ℚ) 𝔨, e.aux_sym_5410, congrArg _ ?_, fun A hA => Submodule.span_mono ?_
    (submodule_le_lem_29 l.aux_sym_1008 l.fld_2226 (ω := ω) hM (a1 a).2.1 (fun B hB => ?_) A hA)⟩
  · rw [← (((l.fld_1691 g r).2.2 _ x1).2.2.1 _ a2).2, ← aux_sym_3929, ← aux_sym_3055, Set.image_image, Set.image_image]
    refine Set.image_congr fun y hy => ?_
    have m := aux_sym_9938 G l p hy.1
    have := H.aux_sym_307 hM d e (H.complex_eq_lem_593 (M : ℚ) m).1
    rw [aux_sym_10883 (inv_mul_cancel₀ n), aux_sym_3653 G l p hy.1] at this
    rw [← (H.complex_eq_lem_593 (M : ℚ) m).2.2.2.1]
    exact (congrArg (aux_sym_43 (M : ℚ)) this.symm).trans (aux_sym_10883 (mul_inv_cancel₀ n) _)
  · rintro B ⟨aux_sym_8407, Z, aux_sym_6691, aux_sym_5404⟩
    exact ⟨aux_sym_8407, Z, aux_sym_6691, fun i j => le_trans (by exact_mod_cast aux_sym_5404 i j) hx⟩
  · have u : IsUnit (aux_sym_345 δ.1).det := aux_sym_6390.det_lem_19 ((l.fld_164 g r).2.2.1 δ p).1
    have hA := z ((c _).2 (by rwa [aux_sym_6390.eq_of_det_lem_62 u]))
    rw [← aux_sym_6390.eq_of_det_lem_62 u B]
    refine (Submodule.mem_comap (f := (LinearMap.mulRight ℚ (aux_sym_345 δ.1)⁻¹).comp
      (LinearMap.mulLeft ℚ (aux_sym_345 δ.1)))).1 (Submodule.span_le.2 ?_ hA)
    rintro A ⟨y, Z, aux_sym_7014, aux_sym_619⟩
    exact Submodule.mem_comap.2 <| Submodule.subset_span ⟨(c A).1 y, Z, by rw [aux_sym_619, aux_eq_lem_16242]; rfl, aux_sym_7014⟩

theorem le_of_intermediate_field_number_field_lem_8 (z : auxDef_2178) {g r M : ℕ} (lv : AuxNs34 9 g M) (D : AuxNs462 g r M ⊥) (e : Fin D.n ≃ aux_sym_3063 g r M)
    (d1 : ∀ i, (D.α i).degree = 1) (d2 : ∀ T i, D.θ T i = co M T (e i)) {δ Dg : ℕ} {aux_sym_4554 : ℝ} (h0 : 0 ≤ aux_sym_4554)
    {K : IntermediateField ℚ ℂ} [NumberField K] {𝒢 : Set (MvPolynomial (aux_sym_3063 g r M) K)} (aux_sym_5336 : Module.finrank ℚ K ≤ Dg)
    (aux_sym_5555 : ∀ P ∈ 𝒢, (∃ k ≤ δ, P.IsHomogeneous k) ∧ ∀ m, Height.logHeight₁ (P.coeff m) ≤ aux_sym_4554 * Module.finrank ℚ K)
    {Z : Set (aux_sym_3628 (g + r))} (eZ : Z = {T ∈ aux_sym_10858 g r | ∀ P ∈ 𝒢, aeval (co M T) P = 0}) : ∃ ω : ℕ,
    ((ω : ℝ) ≤ (Dg + aux_sym_4554 + 2) ^ aux_sym_10904 g r M δ ∧ ((ω * ω : ℕ) : ℝ) ≤ (Dg + aux_sym_4554 + 2) ^ aux_sym_10904 g r M δ ∧
      ((M ^ 2 * ω : ℕ) : ℝ) ≤ (Dg + aux_sym_4554 + 2) ^ aux_sym_10904 g r M δ) ∧ {W | F.auxDef_1201 (aux_sym_10858 g r) D.aux_sym_4243 D.aux_sym_1043 Z W}.Finite ∧
    {W | F.auxDef_1201 (aux_sym_10858 g r) D.aux_sym_4243 D.aux_sym_1043 Z W}.ncard ≤ ω ∧ ∀ W, F.auxDef_1201 (aux_sym_10858 g r) D.aux_sym_4243 D.aux_sym_1043 Z W →
      AuxNs6861 (co M) (F.dim (aux_sym_10858 g r) D.aux_sym_4243 W) ω W ∧ ∃ S, IsLeast {S | D.aux_sym_1043 S ∧ W ⊆ S} S ∧ D.AuxStruct232 S ω := by
  classical
  have hM := lv.1
  obtain ⟨R, h_step_33566, xR, f1, f2, aux_sym_2616, aux_sym_9157, hx⟩ := aux_sym_226 (δ := δ) lv.aux_decl_868
    (((Fintype.card_fin _).symm.trans (Fintype.card_congr e)).le.trans (card_lem_145 g r M))
  have aux_sym_6736 : 1 ≤ R := by omega
  obtain ⟨μ, m1, a, 𝒢', aux_sym_1112, aux_sym_9946, aux_sym_3185⟩ := aux_sym_350 e 𝒢 (fun P h => (aux_sym_5555 P h).1) (R := R) (by omega) aux_sym_2616
  obtain ⟨ω, aux_sym_6643, aux_sym_3055, aux_sym_2416, aux_sym_9490⟩ := z g M lv r ⊥ D R ⟨⟨f1, by omega⟩, f2, fun i => (d1 i).le.trans aux_sym_6736, bot_le⟩ μ (m1.trans aux_sym_9157)
    𝒢' aux_sym_1112 (fun i => algebraMap K ℂ (a i)) Dg (μ * aux_sym_4554) ⟨K, inferInstance, a, aux_sym_5336, fun _ => rfl, by
      have : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
      rw [aux_sym_7288.ht, div_le_iff₀ this, mul_assoc]
      refine (Finset.sum_le_card_nsmul _ _ (aux_sym_4554 * Module.finrank ℚ K) fun i _ => ?_).trans (by simp)
      obtain ⟨P, p1, m, p2⟩ := aux_sym_9946 i
      rw [p2]; exact (aux_sym_5555 P p1).2 m⟩
  have nn := aux_sym_373 (M := M) h0 aux_sym_6736 (m1.trans aux_sym_9157) (by omega) aux_sym_6643 hx
  have aux_sym_8653 : AuxNs473 (aux_sym_10858 g r) D.θ 𝒢' (fun i => algebraMap K ℂ (a i)) = Z :=
    eZ ▸ Set.ext fun T => and_congr_right fun t => by rw [funext (d2 T), aux_sym_3185]
  rw [aux_sym_8653] at aux_sym_3055 aux_sym_2416 aux_sym_9490
  refine ⟨ω, nn, aux_sym_3055, aux_sym_2416, fun W o => ⟨fun c => ?_, (aux_sym_9490 W o).2⟩⟩
  obtain ⟨P, aux_sym_2778, y2, h_step_28263⟩ := (aux_sym_9490 W o).1 (e.symm ∘ c)
  refine ⟨P, aux_sym_2778, y2, fun T t => ?_⟩
  convert h_step_28263 T t; ext i; simp [d2]
theorem aeval_eq_zero_of_mvpoly_complex_lem_5 {κ K : Type} [Field K] [Algebra K ℂ] {P : MvPolynomial κ K} {j : ℕ} (h : P.IsHomogeneous j)
    {x y : κ → ℂ} (e : aux_sym_5591 x y) (z : aeval x P = 0) : aeval y P = 0 := by
  obtain ⟨s, -, rfl⟩ := e
  rw [aeval_def, ← eval_map] at z ⊢
  rw [aux_lem_5346 (h.map _), z, mul_zero]
theorem aux_lem_22754 {g M : ℕ} (hM : 0 < M) (hd : aux_sym_5807 g ∣ M) : AuxNs34 9 g M :=
  ⟨hM, (Nat.factorial_dvd_factorial ((aux_le_lem_7764 _ 9).trans (ack_le_ack le_rfl (by omega)))).trans hd⟩
end aux_sym_2832.aux_sym_220
