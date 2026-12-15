module
public import Proofs.PolynomialRings.PolynomialRingsNs1676CardLe712
public import Proofs.CombinatoricsGraph.PolynomialRingsNs1676CoeffEq978
public import Proofs.CoreArithmetic.PolynomialRingsNs1676PolynomialRingsLe
public import Proofs.PolynomialRings.LogCotangentMvpolyPolyTot

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.PolynomialRingsNs1676
open Polynomial PolynomialRingsNs832 PolynomialRingsNs1788

theorem polynomial_rings_eq_lem_1070 : IsPolyPolyExistsPred 1 := fun _ _ => ⟨1, 0, 1, one_ne_zero, by simp⟩

theorem polynomial_rings_prop_lem_1360 {P Q : ℤ[X]} (hP : IsPolyPolyExistsPred P) (hQ : IsPolyPolyExistsPred Q) :
    IsPolyPolyExistsPred (P * Q) := by
  intro j hj
  obtain ⟨a, b, R, hR, h⟩ := hP j hj
  obtain ⟨a', b', R', hR', h'⟩ := hQ j hj
  refine ⟨a * a', a * P * b' + b * (a' * Q) + b * b' * (X ^ j - 1), R * R', mul_ne_zero hR hR', ?_⟩
  rw [C_mul, ← h, ← h']
  ring

theorem polynomial_rings_eq_lem_6514 {P Q : ℤ[X]} (hP : IsPolyPolyExistsPred P) (hQ : Q ∣ P) : IsPolyPolyExistsPred Q := by
  obtain ⟨Q', rfl⟩ := hQ
  intro j hj
  obtain ⟨a, b, R, hR, h⟩ := hP j hj
  exact ⟨a * Q', b, R, hR, by rw [← h]; ring⟩

theorem polynomial_rings_ne_zero_lem_244 {P : ℤ[X]} (hP : IsPolyPolyExistsPred P) : P ≠ 0 := by
  rintro rfl
  obtain ⟨a, b, R, hR, h⟩ := hP 1 one_ne_zero
  have := congrArg (eval 1) h
  simp at this
  exact hR this.symm

theorem abs_exists_lem_354 (l : List ℤ[X]) (h : ∀ P ∈ l, IsPolyPolyExistsPred P) : IsPolyPolyExistsPred l.prod := by
  induction l with
  | nil => exact polynomial_rings_eq_lem_1070
  | cons P l ih =>
    rw [List.prod_cons]
    exact polynomial_rings_prop_lem_1360 (h P List.mem_cons_self) (ih fun Q hQ => h Q (List.mem_cons_of_mem _ hQ))

theorem polynomial_rings_exists_lem_204 {W : Type} [AddCommGroup W] (log_height_le_lem_26 : MatrixLinearNs18 (⊤ : AddSubgroup W)) {R : ℤ} (hR : R ≠ 0)
    (w : W) : ∃ w', R • w' = w := by
  obtain ⟨w', -, hw'⟩ := log_height_le_lem_26 R.natAbs (Int.natAbs_ne_zero.2 hR) w (AddSubgroup.mem_top w)
  rcases Int.natAbs_eq R with e | e
  · exact ⟨w', by rw [e, natCast_zsmul]; exact hw'⟩
  · exact ⟨-w', by rw [e, smul_neg, neg_zsmul, neg_neg, natCast_zsmul]; exact hw'⟩

def ConvexMeasurePermNs (g : ℕ) (P : ℤ[X]) : Prop :=
  IsPolyPolyExistsPred P ∧ P.natDegree ≤ 16 * g ^ 3 ∧
    (P.map (Int.castRingHom ℂ)).mahlerMeasure ≤ 2 ^ (1 + 16 * g ^ 3 * (16 * g ^ 3))

variable {κ : Type} [Field κ] [IsAlgClosed κ] {r n : ℕ}
  {law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) κ} {V : Type} [AddCommGroup V]
  (c : MvpolyPolyStruct308 law V)

omit [IsAlgClosed κ] in
theorem polynomial_rings_dvd_of_irred_lem (π : Module.End ℤ V) {W : Type} [AddCommGroup W] (s : Module.End ℤ W) (φ : W →+ V)
    (hφ : ∀ w, φ (s w) = π (φ w)) (log_height_le_lem_26 : MatrixLinearNs18 (⊤ : AddSubgroup W)) {F₀ : ℤ[X]}
    (hF₀ : Irreducible (F₀.map (Int.castRingHom ℚ))) (h_step_hyp_14332 : ∀ w, aeval π F₀ (φ w) = 0) {J : ℕ} {ψ : ℤ[X]}
    (hψ : dim c (⇑(aeval (π ^ J) ψ) '' Set.range φ) < dim c (Set.range φ)) :
    F₀.map (Int.castRingHom ℚ) ∣ (expand ℤ J ψ).map (Int.castRingHom ℚ) := by
  by_contra hnd
  obtain ⟨a', b', hab⟩ := (Irreducible.coprime_iff_not_dvd hF₀).2 hnd
  obtain ⟨a, matrixLinearDef_800, hka, ha⟩ := mvpoly_poly_exists_of_coeff_lem_2 a'
  obtain ⟨b, coreArithmeticDef_352, abs_eq_lem_1206, hb⟩ := mvpoly_poly_exists_of_coeff_lem_2 b'
  rw [algebraMap_int_eq] at ha hb
  have hinj : Function.Injective (Polynomial.map (Int.castRingHom ℚ)) := map_injective _ (Int.castRingHom ℚ).injective_int
  have hrel : F₀ * (C coreArithmeticDef_352 * a) + expand ℤ J ψ * (C matrixLinearDef_800 * b) = C (matrixLinearDef_800 * coreArithmeticDef_352) := by
    apply hinj
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ha, hb, map_mul]
    linear_combination (C (Int.castRingHom ℚ matrixLinearDef_800) * C (Int.castRingHom ℚ coreArithmeticDef_352)) * hab
  have hsub : Set.range φ ⊆ ⇑(aeval (π ^ J) ψ) '' Set.range φ := by
    rintro _ ⟨w, rfl⟩
    obtain ⟨w', rfl⟩ := polynomial_rings_exists_lem_204 log_height_le_lem_26 (mul_ne_zero hka abs_eq_lem_1206) w
    refine ⟨φ (aeval s (C matrixLinearDef_800 * b) w'), ⟨_, rfl⟩, ?_⟩
    have e1 := congrArg (fun P => aeval π P (φ w')) hrel
    simp only [map_add, LinearMap.add_apply] at e1
    rw [map_mul (aeval π) F₀, map_mul (aeval π) (expand ℤ J ψ), Module.End.mul_apply, Module.End.mul_apply,
      aeval_C, Module.algebraMap_end_apply] at e1
    rw [poly_eq_lem_364 s π φ hφ (C coreArithmeticDef_352 * a) w', h_step_hyp_14332, zero_add, poly_eq_lem_364 s π φ hφ (C matrixLinearDef_800 * b) w',
      expand_aeval] at e1
    rw [e1, map_zsmul]
  have hsup : ⇑(aeval (π ^ J) ψ) '' Set.range φ ⊆ Set.range φ := by
    rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
    exact ⟨aeval s (expand ℤ J ψ) w, by rw [← poly_eq_lem_364 s π φ hφ, expand_aeval]⟩
  rw [Set.Subset.antisymm hsup hsub] at hψ
  exact lt_irrefl _ hψ

omit [IsAlgClosed κ] in
theorem polynomial_rings_lt_lem_160 (IsPolyCoeffNatDegLePred6 : ArtinGaloisNs2028) {q : ℕ} (π : Module.End ℤ V)
    (hπ : ∀ v x, c.Has v x → c.Has (π v) fun l => x l ^ q) {W : Type} [AddCommGroup W] (s : Module.End ℤ W)
    (φ : W →+ V) (hφ : ∀ w, φ (s w) = π (φ w)) (log_height_le_lem_26 : MatrixLinearNs18 (⊤ : AddSubgroup W))
    (h_exists_hyp_262 : ∀ w : W, IsOfFinAddOrder w) (F₀ Q : ℤ[X]) (h_step_hyp_14332 : ∀ w, aeval π F₀ (aeval π Q (φ w)) = 0)
    (coeff_ne_zero_of_val_lem : ∃ w, aeval π Q (φ w) ≠ 0) : dim c (⇑(aeval π F₀) '' Set.range φ) < dim c (Set.range φ) := by
  obtain ⟨CA, -, hCA⟩ := polynomial_rings_eq_zero_lem_26 c IsPolyCoeffNatDegLePred6 φ
  obtain ⟨M, prop_fld_1538, hM⟩ := poly_coeff_nat_deg_le_lem_28 c π hπ
  obtain ⟨CK, h_step_hyp_30076, hCK⟩ := hM F₀.natDegree
  set e := ∑ i ∈ F₀.support, (F₀.coeff i).natAbs
  have he : ∀ i, |F₀.coeff i| < 2 ^ e := by
    intro i
    have h1 : (F₀.coeff i).natAbs ≤ e := by
      by_cases hi : i ∈ F₀.support
      · exact Finset.single_le_sum (f := fun i => (F₀.coeff i).natAbs) (fun _ _ => Nat.zero_le _) hi
      · rw [notMem_support_iff.1 hi]
        simp
    have h2 : (F₀.coeff i).natAbs < 2 ^ e := h1.trans_lt Nat.lt_two_pow_self
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h2
  have hD : 0 < CK * M ^ e := Nat.mul_pos h_step_hyp_30076 (pow_pos prop_fld_1538 _)
  obtain ⟨l, b, w₀, hl, -, -, h_step_hyp_30152⟩ := prime_exists_lem_2 ((aeval π Q).toAddMonoidHom.comp φ) h_exists_hyp_262 coeff_ne_zero_of_val_lem
  set k := CA * (CK * M ^ e) ^ dim c (Set.range φ)
  obtain ⟨w, -, hw⟩ := log_height_le_lem_26 (l ^ k) (pow_ne_zero _ hl.ne_zero) w₀ (AddSubgroup.mem_top _)
  refine hCA (CK * M ^ e) (aeval π F₀).toAddMonoidHom hD (hCK e F₀ le_rfl he) (aeval π Q (φ w))
    ⟨aeval s Q w, (poly_eq_lem_364 s π φ hφ Q w).symm⟩ (h_step_hyp_14332 w) ?_
  exact (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hl.two_le k)).trans (h_step_hyp_30152 k w hw)
theorem factor_zeros_in_closed_ball (IsPolyCoeffNatDegLePred6 : ArtinGaloisNs2028) {g q : ℕ} (hq : 2 ≤ q) (hrq : r + q ≤ g) (h_step_hyp_28838 : abelianHeightsDef_752 law ≤ g)
    (π : Module.End ℤ V) (hπ : ∀ v x, c.Has v x → c.Has (π v) fun l => x l ^ q) {W : Type} [AddCommGroup W]
    (s : Module.End ℤ W) (f : W →+ V) (hf : ∀ w, f (s w) = π (f w)) (log_height_le_lem_26 : MatrixLinearNs18 (⊤ : AddSubgroup W))
    (h_exists_hyp_262 : ∀ w : W, IsOfFinAddOrder w) (hfin : ∀ m : ℕ, m ≠ 0 → {w : W | m • w = 0}.Finite) {coreArithmeticDef_1114 : ℕ}
    (h_log_le_hyp_870 : ∀ m : ℕ, m ≠ 0 → {w : W | m • w = 0}.ncard ≤ coreArithmeticDef_1114 * m ^ g) (h : ℤ[X])
    (coeff_ne_zero_of_val_lem : ∃ w, aeval π h (f w) ≠ 0) : ∃ P : ℤ[X], ConvexMeasurePermNs g P ∧
      dim c (Set.range fun w => aeval π (P * h) (f w)) < dim c (Set.range fun w => aeval π h (f w)) := by
  classical
  set g₁ : W →+ V := (aeval π h).toAddMonoidHom.comp f with hg₁
  have h_step_hyp_11180 : ∀ w, g₁ (s w) = π (g₁ w) := fun w => by
    change aeval π h (f (s w)) = π (aeval π h (f w))
    rw [hf]
    exact poly_eq_lem_364 π π π.toAddMonoidHom (fun _ => rfl) h (f w)
  obtain ⟨w₁, hw₁⟩ := coeff_ne_zero_of_val_lem
  have hex : ∃ k, ∃ F : ℤ[X], IsPolyPolyExistsPred F ∧ F.natDegree = k ∧ ∀ w, aeval π F (g₁ w) = 0 := by
    obtain ⟨F, hF, h_step_hyp_10708⟩ :=
      nat_deg_exists_lem_20 (poly_abs_exists_lem_2 IsPolyCoeffNatDegLePred6) κ r n law V c q π hq hπ W s g₁ h_step_hyp_11180 log_height_le_lem_26 h_exists_hyp_262 hfin
    exact ⟨_, F, hF, rfl, h_step_hyp_10708⟩
  obtain ⟨ArtinGaloisNs1316, h_eq_hyp_1120, h_step_hyp_4270, h_step_hyp_52864⟩ := Nat.find_spec hex
  have artin_galois_exists_of_submodule_matrix_lem : ∀ G : ℤ[X], IsPolyPolyExistsPred G → (∀ w, aeval π G (g₁ w) = 0) → ArtinGaloisNs1316.natDegree ≤ G.natDegree :=
    fun G hG h_eq_hyp_838 => by rw [h_step_hyp_4270]; exact Nat.find_min' hex ⟨G, hG, rfl, h_eq_hyp_838⟩
  have h_ne_zero_hyp_694 : ArtinGaloisNs1316 ≠ 0 := polynomial_rings_ne_zero_lem_244 h_eq_hyp_1120
  have h_step_hyp_53686 : ArtinGaloisNs1316.natDegree ≠ 0 := by
    intro h0
    obtain ⟨a, ha⟩ := natDegree_eq_zero.1 h0
    have ha0 : a ≠ 0 := by rintro rfl; exact h_ne_zero_hyp_694 (by rw [← ha, C_0])
    obtain ⟨w', rfl⟩ := polynomial_rings_exists_lem_204 log_height_le_lem_26 ha0 w₁
    apply hw₁
    have h1 := h_step_hyp_52864 w'
    rw [← ha, aeval_C, Module.algebraMap_end_apply] at h1
    rw [map_zsmul, map_zsmul]
    exact h1
  have h_not_hyp_56 : ¬ IsUnit ArtinGaloisNs1316.primPart := fun hu =>
    h_step_hyp_53686 (by rw [← natDegree_primPart]; exact natDegree_eq_zero_of_isUnit hu)
  obtain ⟨F₀, h_step_hyp_3874, Q', hQ'⟩ := WfDvdMonoid.exists_irreducible_factor h_not_hyp_56 (isPrimitive_primPart ArtinGaloisNs1316).ne_zero
  have h_nat_deg_ne_zero_hyp_6 : F₀.natDegree ≠ 0 := by
    intro h0
    obtain ⟨p, rfl⟩ := natDegree_eq_zero.1 h0
    exact h_step_hyp_3874.not_isUnit (isUnit_C.2 (isPrimitive_primPart ArtinGaloisNs1316 p ⟨Q', hQ'⟩))
  have h_step_hyp_8728 : F₀.IsPrimitive := h_step_hyp_3874.isPrimitive h_nat_deg_ne_zero_hyp_6
  set Q := C ArtinGaloisNs1316.content * Q'
  have h_eq_hyp_1298 : ArtinGaloisNs1316 = F₀ * Q := by
    conv_lhs => rw [eq_C_content_mul_primPart ArtinGaloisNs1316, hQ']
    ring
  have h_ne_zero_hyp_604 : Q ≠ 0 := fun h0 => h_ne_zero_hyp_694 (by rw [h_eq_hyp_1298, h0, mul_zero])
  have h_step_hyp_24324 : Q.natDegree < ArtinGaloisNs1316.natDegree := by
    rw [h_eq_hyp_1298, natDegree_mul h_step_hyp_8728.ne_zero h_ne_zero_hyp_604]
    omega
  have hQp : IsPolyPolyExistsPred Q := polynomial_rings_eq_lem_6514 h_eq_hyp_1120 ⟨F₀, by rw [h_eq_hyp_1298, mul_comm]⟩
  have h_step_hyp_40942 : IsPolyPolyExistsPred F₀ := polynomial_rings_eq_lem_6514 h_eq_hyp_1120 ⟨Q, h_eq_hyp_1298⟩
  have h_step_hyp_48448 : ∃ w, aeval π Q (g₁ w) ≠ 0 := by
    by_contra! hz
    exact absurd (artin_galois_exists_of_submodule_matrix_lem Q hQp hz) (not_le.2 h_step_hyp_24324)
  have h_step_hyp_14332 : ∀ w, aeval π F₀ (aeval π Q (g₁ w)) = 0 := fun w => by
    rw [← Module.End.mul_apply, ← map_mul, ← h_eq_hyp_1298]
    exact h_step_hyp_52864 w
  set g₂ : W →+ V := (aeval π Q).toAddMonoidHom.comp g₁
  have h_step_hyp_8820 : ∀ w, g₂ (s w) = π (g₂ w) := fun w => by
    change aeval π Q (g₁ (s w)) = π (aeval π Q (g₁ w))
    rw [h_step_hyp_11180]
    exact poly_eq_lem_364 π π π.toAddMonoidHom (fun _ => rfl) Q (g₁ w)
  obtain ⟨C₀, hC₀⟩ := polynomial_rings_prop_of_ncard_abs_lem c IsPolyCoeffNatDegLePred6 hq hrq h_step_hyp_28838 π hπ s g₂ h_step_hyp_8820 log_height_le_lem_26 h_exists_hyp_262 hfin h_log_le_hyp_870 h_step_hyp_48448
  have hirr : Irreducible (F₀.map (Int.castRingHom ℚ)) := by
    rw [← algebraMap_int_eq]
    exact h_step_hyp_8728.irreducible_iff_irreducible_map_fraction_map.1 h_step_hyp_3874
  obtain ⟨hd, hM⟩ := nat_deg_le_of_coeff_lem_2 h_step_hyp_8728 fun J matrix_eq_zero_lem_168 => by
    obtain ⟨ψ, h_ne_zero_hyp_1598, h_diff_on_diff_hyp_28, h_step_hyp_23174, hψ⟩ := hC₀ J matrix_eq_zero_lem_168
    exact ⟨ψ, h_ne_zero_hyp_1598, h_diff_on_diff_hyp_28, h_step_hyp_23174, polynomial_rings_dvd_of_irred_lem c π s g₂ h_step_hyp_8820 log_height_le_lem_26 hirr h_step_hyp_14332 hψ⟩
  refine ⟨F₀, ⟨h_step_hyp_40942, hd, hM⟩, ?_⟩
  have hrange : (Set.range fun w => aeval π (F₀ * h) (f w)) = ⇑(aeval π F₀) '' Set.range g₁ := by
    rw [← Set.range_comp]
    congr 1
    funext w
    change aeval π (F₀ * h) (f w) = aeval π F₀ (aeval π h (f w))
    rw [map_mul, Module.End.mul_apply]
  rw [hrange]
  exact polynomial_rings_lt_lem_160 c IsPolyCoeffNatDegLePred6 π hπ s g₁ h_step_hyp_11180 log_height_le_lem_26 h_exists_hyp_262 F₀ Q h_step_hyp_14332 h_step_hyp_48448

theorem computable_dvd_lem_4 (IsPolyCoeffNatDegLePred6 : ArtinGaloisNs2028) {g q : ℕ} (hq : 2 ≤ q) (hrq : r + q ≤ g) (h_step_hyp_28838 : abelianHeightsDef_752 law ≤ g)
    (π : Module.End ℤ V) (hπ : ∀ v x, c.Has v x → c.Has (π v) fun l => x l ^ q) {W : Type} [AddCommGroup W]
    (s : Module.End ℤ W) (f : W →+ V) (hf : ∀ w, f (s w) = π (f w)) (log_height_le_lem_26 : MatrixLinearNs18 (⊤ : AddSubgroup W))
    (h_exists_hyp_262 : ∀ w : W, IsOfFinAddOrder w) (hfin : ∀ m : ℕ, m ≠ 0 → {w : W | m • w = 0}.Finite) {coreArithmeticDef_1114 : ℕ}
    (h_log_le_hyp_870 : ∀ m : ℕ, m ≠ 0 → {w : W | m • w = 0}.ncard ≤ coreArithmeticDef_1114 * m ^ g) :
    ∀ (d : ℕ) (l : List ℤ[X]), (∀ P ∈ l, ConvexMeasurePermNs g P) → dim c (Set.range fun w => aeval π l.prod (f w)) ≤ d →
      ∃ l' : List ℤ[X], (∀ P ∈ l', ConvexMeasurePermNs g P) ∧ l'.length ≤ l.length + d + 1 ∧ ∀ w, aeval π l'.prod (f w) = 0 := by
  intro d
  induction d with
  | zero =>
    intro l hl hd
    by_cases hz : ∀ w, aeval π l.prod (f w) = 0
    · exact ⟨l, hl, by omega, hz⟩
    push Not at hz
    obtain ⟨P, -, hP⟩ := factor_zeros_in_closed_ball c IsPolyCoeffNatDegLePred6 hq hrq h_step_hyp_28838 π hπ s f hf log_height_le_lem_26 h_exists_hyp_262 hfin h_log_le_hyp_870 l.prod hz
    omega
  | succ d ih =>
    intro l hl hd
    by_cases hz : ∀ w, aeval π l.prod (f w) = 0
    · exact ⟨l, hl, by omega, hz⟩
    push Not at hz
    obtain ⟨P, hPs, hP⟩ := factor_zeros_in_closed_ball c IsPolyCoeffNatDegLePred6 hq hrq h_step_hyp_28838 π hπ s f hf log_height_le_lem_26 h_exists_hyp_262 hfin h_log_le_hyp_870 l.prod hz
    obtain ⟨l', hl', hlen, hk⟩ := ih (P :: l) (fun Q hQ => by
      rcases List.mem_cons.1 hQ with rfl | hQ
      · exact hPs
      · exact hl Q hQ) (by rw [List.prod_cons]; omega)
    exact ⟨l', hl', by simp only [List.length_cons] at hlen; omega, hk⟩

omit [IsAlgClosed κ] in
open Classical in
theorem abs_le_lem_20 (A : Set V) : dim c A ≤ r + 1 := by
  unfold dim
  exact Nat.findGreatest_le _

end Corollaries.LogCotangent.PolynomialRingsNs1676

namespace Corollaries.LogCotangent
open Polynomial PolynomialRingsNs1676

theorem polynomial_rings_le_lem_1264 : PolynomialRingsNs1676 := by
  intro IsPolyCoeffNatDegLePred6 G G' matrix_eq_zero_lem_168 g κ _ _ r n law V _ c q π hq hrq h_step_hyp_57250 hπ W _ s f hf log_height_le_lem_26 h_exists_hyp_262 hfin ⟨coreArithmeticDef_1114, h_log_le_hyp_870⟩
  have h_step_hyp_28838 : PolynomialRingsNs832.abelianHeightsDef_752 law ≤ g := Finset.sup_le fun p _ => h_step_hyp_57250 p.1 p.2
  obtain ⟨l, hl, hlen, h_step_hyp_14332⟩ := computable_dvd_lem_4 c IsPolyCoeffNatDegLePred6 hq hrq h_step_hyp_28838 π hπ s f hf log_height_le_lem_26 h_exists_hyp_262 hfin h_log_le_hyp_870 (r + 1) []
    (by simp) (abs_le_lem_20 c _)
  have hg : l.length ≤ g := by simp only [List.length_nil] at hlen; omega
  obtain ⟨hd, h_step_hyp_40776⟩ := coeff_nat_deg_le_lem_130 l hg fun P hP => (hl P hP).2
  obtain ⟨h_disjoint_hyp_26, h_mem_hyp_1720⟩ := polynomial_rings_le_lem_630 matrix_eq_zero_lem_168 g
  exact ⟨l.prod, abs_exists_lem_354 l fun P hP => (hl P hP).1, ⟨hd.trans h_disjoint_hyp_26, fun i => (h_step_hyp_40776 i).trans h_mem_hyp_1720⟩,
    h_step_hyp_14332⟩

end Corollaries.LogCotangent
