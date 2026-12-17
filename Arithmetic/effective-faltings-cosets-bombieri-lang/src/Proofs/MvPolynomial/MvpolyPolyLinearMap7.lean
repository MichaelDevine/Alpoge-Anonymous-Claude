module
public import Proofs.MvPolynomial.MvpolyPolyLogLt
public import Proofs.Polynomial.PolyAlgHomComplexEq
public import Proofs.General.AuxLeLemmas78
public import Proofs.Galois.GaloisIntermediateFieldNumberField24

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs4923
open Polynomial AuxNs2587 AuxNs5352

theorem aux_lem_5184 : polyDef_65 1 := fun _ _ => ⟨1, 0, 1, one_ne_zero, by simp⟩

theorem of_poly_lem_196 {P Q : ℤ[X]} (hP : polyDef_65 P) (hQ : polyDef_65 Q) :
    polyDef_65 (P * Q) := by
  intro j hj
  obtain ⟨a, b, R, hR, h⟩ := hP j hj
  obtain ⟨a', b', R', hR', h'⟩ := hQ j hj
  refine ⟨a * a', a * P * b' + b * (a' * Q) + b * b' * (X ^ j - 1), R * R', mul_ne_zero hR hR', ?_⟩
  rw [C_mul, ← h, ← h']
  ring

theorem of_poly_lem_253 {P Q : ℤ[X]} (hP : polyDef_65 P) (hQ : Q ∣ P) : polyDef_65 Q := by
  obtain ⟨Q', rfl⟩ := hQ
  intro j hj
  obtain ⟨a, b, R, hR, h⟩ := hP j hj
  exact ⟨a * Q', b, R, hR, by rw [← h]; ring⟩

theorem ne_zero_of_poly_lem_17 {P : ℤ[X]} (hP : polyDef_65 P) : P ≠ 0 := by
  rintro rfl
  obtain ⟨a, b, R, hR, h⟩ := hP 1 one_ne_zero
  have := congrArg (eval 1) h
  simp at this
  exact hR this.symm

theorem prod_of_poly_list_lem (l : List ℤ[X]) (h : ∀ P ∈ l, polyDef_65 P) : polyDef_65 l.prod := by
  induction l with
  | nil => exact aux_lem_5184
  | cons P l ih =>
    rw [List.prod_cons]
    exact of_poly_lem_196 (h P List.mem_cons_self) (ih fun Q hQ => h Q (List.mem_cons_of_mem _ hQ))

theorem aux_eq_lem_3827 {W : Type} [AddCommGroup W] (aux_sym_2075 : AuxNs53 (⊤ : AddSubgroup W)) {R : ℤ} (hR : R ≠ 0)
    (w : W) : ∃ w', R • w' = w := by
  obtain ⟨w', -, hw'⟩ := aux_sym_2075 R.natAbs (Int.natAbs_ne_zero.2 hR) w (AddSubgroup.mem_top w)
  rcases Int.natAbs_eq R with e | e
  · exact ⟨w', by rw [e, natCast_zsmul]; exact hw'⟩
  · exact ⟨-w', by rw [e, smul_neg, neg_zsmul, neg_neg, natCast_zsmul]; exact hw'⟩

def aux_sym_270 (g : ℕ) (P : ℤ[X]) : Prop :=
  polyDef_65 P ∧ P.natDegree ≤ 16 * g ^ 3 ∧
    (P.map (Int.castRingHom ℂ)).mahlerMeasure ≤ 2 ^ (1 + 16 * g ^ 3 * (16 * g ^ 3))

variable {κ : Type} [Field κ] [IsAlgClosed κ] {r n : ℕ}
  {law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) κ} {V : Type} [AddCommGroup V]
  (c : MvpolyEvalStruct4 law V)

omit [IsAlgClosed κ] in
theorem of_poly_aeval_lem_12 (π : Module.End ℤ V) {W : Type} [AddCommGroup W] (s : Module.End ℤ W) (φ : W →+ V)
    (hφ : ∀ w, φ (s w) = π (φ w)) (aux_sym_2075 : AuxNs53 (⊤ : AddSubgroup W)) {F₀ : ℤ[X]}
    (hF₀ : Irreducible (F₀.map (Int.castRingHom ℚ))) (h_step_12634 : ∀ w, aeval π F₀ (φ w) = 0) {J : ℕ} {ψ : ℤ[X]}
    (hψ : dim c (⇑(aeval (π ^ J) ψ) '' Set.range φ) < dim c (Set.range φ)) :
    F₀.map (Int.castRingHom ℚ) ∣ (expand ℤ J ψ).map (Int.castRingHom ℚ) := by
  by_contra hnd
  obtain ⟨a', b', hab⟩ := (Irreducible.coprime_iff_not_dvd hF₀).2 hnd
  obtain ⟨a, aux_sym_5702, hka, ha⟩ := aux_lem_5597 a'
  obtain ⟨b, aux_sym_1352, aux_sym_8713, hb⟩ := aux_lem_5597 b'
  rw [algebraMap_int_eq] at ha hb
  have hinj : Function.Injective (Polynomial.map (Int.castRingHom ℚ)) := map_injective _ (Int.castRingHom ℚ).injective_int
  have hrel : F₀ * (C aux_sym_1352 * a) + expand ℤ J ψ * (C aux_sym_5702 * b) = C (aux_sym_5702 * aux_sym_1352) := by
    apply hinj
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ha, hb, map_mul]
    linear_combination (C (Int.castRingHom ℚ aux_sym_5702) * C (Int.castRingHom ℚ aux_sym_1352)) * hab
  have hsub : Set.range φ ⊆ ⇑(aeval (π ^ J) ψ) '' Set.range φ := by
    rintro _ ⟨w, rfl⟩
    obtain ⟨w', rfl⟩ := aux_eq_lem_3827 aux_sym_2075 (mul_ne_zero hka aux_sym_8713) w
    refine ⟨φ (aeval s (C aux_sym_5702 * b) w'), ⟨_, rfl⟩, ?_⟩
    have e1 := congrArg (fun P => aeval π P (φ w')) hrel
    simp only [map_add, LinearMap.add_apply] at e1
    rw [map_mul (aeval π) F₀, map_mul (aeval π) (expand ℤ J ψ), Module.End.mul_apply, Module.End.mul_apply,
      aeval_C, Module.algebraMap_end_apply] at e1
    rw [poly_aeval_eq_lem_36 s π φ hφ (C aux_sym_1352 * a) w', h_step_12634, zero_add, poly_aeval_eq_lem_36 s π φ hφ (C aux_sym_5702 * b) w',
      expand_aeval] at e1
    rw [e1, map_zsmul]
  have hsup : ⇑(aeval (π ^ J) ψ) '' Set.range φ ⊆ Set.range φ := by
    rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
    exact ⟨aeval s (expand ℤ J ψ) w, by rw [← poly_aeval_eq_lem_36 s π φ hφ, expand_aeval]⟩
  rw [Set.Subset.antisymm hsup hsub] at hψ
  exact lt_irrefl _ hψ

omit [IsAlgClosed κ] in
theorem aeval_lt_of_poly_lem_2 (aux_sym_8921 : AuxNs4364) {q : ℕ} (π : Module.End ℤ V)
    (hπ : ∀ v x, c.Has v x → c.Has (π v) fun l => x l ^ q) {W : Type} [AddCommGroup W] (s : Module.End ℤ W)
    (φ : W →+ V) (hφ : ∀ w, φ (s w) = π (φ w)) (aux_sym_2075 : AuxNs53 (⊤ : AddSubgroup W))
    (h_step_30331 : ∀ w : W, IsOfFinAddOrder w) (F₀ Q : ℤ[X]) (h_step_12634 : ∀ w, aeval π F₀ (aeval π Q (φ w)) = 0)
    (aux_sym_8036 : ∃ w, aeval π Q (φ w) ≠ 0) : dim c (⇑(aeval π F₀) '' Set.range φ) < dim c (Set.range φ) := by
  obtain ⟨CA, -, hCA⟩ := aux_eq_zero_lem_63 c aux_sym_8921 φ
  obtain ⟨M, aux_sym_7333, hM⟩ := poly_coeff_le_lem_68 c π hπ
  obtain ⟨CK, h_step_26558, hCK⟩ := hM F₀.natDegree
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
  have hD : 0 < CK * M ^ e := Nat.mul_pos h_step_26558 (pow_pos aux_sym_7333 _)
  obtain ⟨l, b, w₀, hl, -, -, h_step_26621⟩ := prime_ne_zero_lem ((aeval π Q).toAddMonoidHom.comp φ) h_step_30331 aux_sym_8036
  set k := CA * (CK * M ^ e) ^ dim c (Set.range φ)
  obtain ⟨w, -, hw⟩ := aux_sym_2075 (l ^ k) (pow_ne_zero _ hl.ne_zero) w₀ (AddSubgroup.mem_top _)
  refine hCA (CK * M ^ e) (aeval π F₀).toAddMonoidHom hD (hCK e F₀ le_rfl he) (aeval π Q (φ w))
    ⟨aeval s Q w, (poly_aeval_eq_lem_36 s π φ hφ Q w).symm⟩ (h_step_12634 w) ?_
  exact (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hl.two_le k)).trans (h_step_26621 k w hw)
theorem aux_lem_6728 (aux_sym_8921 : AuxNs4364) {g q : ℕ} (hq : 2 ≤ q) (hrq : r + q ≤ g) (h_step_25479 : auxDef_12550 law ≤ g)
    (π : Module.End ℤ V) (hπ : ∀ v x, c.Has v x → c.Has (π v) fun l => x l ^ q) {W : Type} [AddCommGroup W]
    (s : Module.End ℤ W) (f : W →+ V) (hf : ∀ w, f (s w) = π (f w)) (aux_sym_2075 : AuxNs53 (⊤ : AddSubgroup W))
    (h_step_30331 : ∀ w : W, IsOfFinAddOrder w) (hfin : ∀ m : ℕ, m ≠ 0 → {w : W | m • w = 0}.Finite) {aux_sym_4221 : ℕ}
    (h_step_41414 : ∀ m : ℕ, m ≠ 0 → {w : W | m • w = 0}.ncard ≤ aux_sym_4221 * m ^ g) (h : ℤ[X])
    (aux_sym_8036 : ∃ w, aeval π h (f w) ≠ 0) : ∃ P : ℤ[X], aux_sym_270 g P ∧
      dim c (Set.range fun w => aeval π (P * h) (f w)) < dim c (Set.range fun w => aeval π h (f w)) := by
  classical
  set g₁ : W →+ V := (aeval π h).toAddMonoidHom.comp f with hg₁
  have h_step_9820 : ∀ w, g₁ (s w) = π (g₁ w) := fun w => by
    change aeval π h (f (s w)) = π (aeval π h (f w))
    rw [hf]
    exact poly_aeval_eq_lem_36 π π π.toAddMonoidHom (fun _ => rfl) h (f w)
  obtain ⟨w₁, hw₁⟩ := aux_sym_8036
  have hex : ∃ k, ∃ F : ℤ[X], polyDef_65 F ∧ F.natDegree = k ∧ ∀ w, aeval π F (g₁ w) = 0 := by
    obtain ⟨F, hF, h_step_9403⟩ :=
      aux_lem_16550 (aux_lem_10013 aux_sym_8921) κ r n law V c q π hq hπ W s g₁ h_step_9820 aux_sym_2075 h_step_30331 hfin
    exact ⟨_, F, hF, rfl, h_step_9403⟩
  obtain ⟨AuxStruct153, h_step_6425, h_step_3764, h_step_46797⟩ := Nat.find_spec hex
  have aux_sym_2099 : ∀ G : ℤ[X], polyDef_65 G → (∀ w, aeval π G (g₁ w) = 0) → AuxStruct153.natDegree ≤ G.natDegree :=
    fun G hG h_step_4985 => by rw [h_step_3764]; exact Nat.find_min' hex ⟨G, hG, rfl, h_step_4985⟩
  have h_step_20335 : AuxStruct153 ≠ 0 := ne_zero_of_poly_lem_17 h_step_6425
  have h_step_47511 : AuxStruct153.natDegree ≠ 0 := by
    intro h0
    obtain ⟨a, ha⟩ := natDegree_eq_zero.1 h0
    have ha0 : a ≠ 0 := by rintro rfl; exact h_step_20335 (by rw [← ha, C_0])
    obtain ⟨w', rfl⟩ := aux_eq_lem_3827 aux_sym_2075 ha0 w₁
    apply hw₁
    have h1 := h_step_46797 w'
    rw [← ha, aeval_C, Module.algebraMap_end_apply] at h1
    rw [map_zsmul, map_zsmul]
    exact h1
  have h_step_13921 : ¬ IsUnit AuxStruct153.primPart := fun hu =>
    h_step_47511 (by rw [← natDegree_primPart]; exact natDegree_eq_zero_of_isUnit hu)
  obtain ⟨F₀, h_step_3407, Q', hQ'⟩ := WfDvdMonoid.exists_irreducible_factor h_step_13921 (isPrimitive_primPart AuxStruct153).ne_zero
  have h_step_30640 : F₀.natDegree ≠ 0 := by
    intro h0
    obtain ⟨p, rfl⟩ := natDegree_eq_zero.1 h0
    exact h_step_3407.not_isUnit (isUnit_C.2 (isPrimitive_primPart AuxStruct153 p ⟨Q', hQ'⟩))
  have h_step_7669 : F₀.IsPrimitive := h_step_3407.isPrimitive h_step_30640
  set Q := C AuxStruct153.content * Q'
  have h_step_7463 : AuxStruct153 = F₀ * Q := by
    conv_lhs => rw [eq_C_content_mul_primPart AuxStruct153, hQ']
    ring
  have h_step_17208 : Q ≠ 0 := fun h0 => h_step_20335 (by rw [h_step_7463, h0, mul_zero])
  have h_step_21559 : Q.natDegree < AuxStruct153.natDegree := by
    rw [h_step_7463, natDegree_mul h_step_7669.ne_zero h_step_17208]
    omega
  have hQp : polyDef_65 Q := of_poly_lem_253 h_step_6425 ⟨F₀, by rw [h_step_7463, mul_comm]⟩
  have h_step_36158 : polyDef_65 F₀ := of_poly_lem_253 h_step_6425 ⟨Q, h_step_7463⟩
  have h_step_42869 : ∃ w, aeval π Q (g₁ w) ≠ 0 := by
    by_contra! hz
    exact absurd (aux_sym_2099 Q hQp hz) (not_le.2 h_step_21559)
  have h_step_12634 : ∀ w, aeval π F₀ (aeval π Q (g₁ w)) = 0 := fun w => by
    rw [← Module.End.mul_apply, ← map_mul, ← h_step_7463]
    exact h_step_46797 w
  set g₂ : W →+ V := (aeval π Q).toAddMonoidHom.comp g₁
  have h_step_7755 : ∀ w, g₂ (s w) = π (g₂ w) := fun w => by
    change aeval π Q (g₁ (s w)) = π (aeval π Q (g₁ w))
    rw [h_step_9820]
    exact poly_aeval_eq_lem_36 π π π.toAddMonoidHom (fun _ => rfl) Q (g₁ w)
  obtain ⟨C₀, hC₀⟩ := poly_coeff_ne_zero_lem_8 c aux_sym_8921 hq hrq h_step_25479 π hπ s g₂ h_step_7755 aux_sym_2075 h_step_30331 hfin h_step_41414 h_step_42869
  have hirr : Irreducible (F₀.map (Int.castRingHom ℚ)) := by
    rw [← algebraMap_int_eq]
    exact h_step_7669.irreducible_iff_irreducible_map_fraction_map.1 h_step_3407
  obtain ⟨hd, hM⟩ := poly_complex_le_of_coeff_lem h_step_7669 fun J aux_sym_5952 => by
    obtain ⟨ψ, h_step_43690, h_step_32322, h_step_20513, hψ⟩ := hC₀ J aux_sym_5952
    exact ⟨ψ, h_step_43690, h_step_32322, h_step_20513, of_poly_aeval_lem_12 c π s g₂ h_step_7755 aux_sym_2075 hirr h_step_12634 hψ⟩
  refine ⟨F₀, ⟨h_step_36158, hd, hM⟩, ?_⟩
  have hrange : (Set.range fun w => aeval π (F₀ * h) (f w)) = ⇑(aeval π F₀) '' Set.range g₁ := by
    rw [← Set.range_comp]
    congr 1
    funext w
    change aeval π (F₀ * h) (f w) = aeval π F₀ (aeval π h (f w))
    rw [map_mul, Module.End.mul_apply]
  rw [hrange]
  exact aeval_lt_of_poly_lem_2 c aux_sym_8921 π hπ s g₁ h_step_9820 aux_sym_2075 h_step_30331 F₀ Q h_step_12634 h_step_42869

theorem aux_lem_32519 (aux_sym_8921 : AuxNs4364) {g q : ℕ} (hq : 2 ≤ q) (hrq : r + q ≤ g) (h_step_25479 : auxDef_12550 law ≤ g)
    (π : Module.End ℤ V) (hπ : ∀ v x, c.Has v x → c.Has (π v) fun l => x l ^ q) {W : Type} [AddCommGroup W]
    (s : Module.End ℤ W) (f : W →+ V) (hf : ∀ w, f (s w) = π (f w)) (aux_sym_2075 : AuxNs53 (⊤ : AddSubgroup W))
    (h_step_30331 : ∀ w : W, IsOfFinAddOrder w) (hfin : ∀ m : ℕ, m ≠ 0 → {w : W | m • w = 0}.Finite) {aux_sym_4221 : ℕ}
    (h_step_41414 : ∀ m : ℕ, m ≠ 0 → {w : W | m • w = 0}.ncard ≤ aux_sym_4221 * m ^ g) :
    ∀ (d : ℕ) (l : List ℤ[X]), (∀ P ∈ l, aux_sym_270 g P) → dim c (Set.range fun w => aeval π l.prod (f w)) ≤ d →
      ∃ l' : List ℤ[X], (∀ P ∈ l', aux_sym_270 g P) ∧ l'.length ≤ l.length + d + 1 ∧ ∀ w, aeval π l'.prod (f w) = 0 := by
  intro d
  induction d with
  | zero =>
    intro l hl hd
    by_cases hz : ∀ w, aeval π l.prod (f w) = 0
    · exact ⟨l, hl, by omega, hz⟩
    push Not at hz
    obtain ⟨P, -, hP⟩ := aux_lem_6728 c aux_sym_8921 hq hrq h_step_25479 π hπ s f hf aux_sym_2075 h_step_30331 hfin h_step_41414 l.prod hz
    omega
  | succ d ih =>
    intro l hl hd
    by_cases hz : ∀ w, aeval π l.prod (f w) = 0
    · exact ⟨l, hl, by omega, hz⟩
    push Not at hz
    obtain ⟨P, hPs, hP⟩ := aux_lem_6728 c aux_sym_8921 hq hrq h_step_25479 π hπ s f hf aux_sym_2075 h_step_30331 hfin h_step_41414 l.prod hz
    obtain ⟨l', hl', hlen, hk⟩ := ih (P :: l) (fun Q hQ => by
      rcases List.mem_cons.1 hQ with rfl | hQ
      · exact hPs
      · exact hl Q hQ) (by rw [List.prod_cons]; omega)
    exact ⟨l', hl', by simp only [List.length_cons] at hlen; omega, hk⟩

omit [IsAlgClosed κ] in
open Classical in
theorem aux_le_lem_110 (A : Set V) : dim c A ≤ r + 1 := by
  unfold dim
  exact Nat.findGreatest_le _

end AuxNs3019.AuxNs3294.AuxNs4923

namespace AuxNs3019.AuxNs3294
open Polynomial AuxNs4923

theorem aux_lem_21484 : AuxNs4923 := by
  intro aux_sym_8921 G G' aux_sym_5952 g κ _ _ r n law V _ c q π hq hrq h_step_50671 hπ W _ s f hf aux_sym_2075 h_step_30331 hfin ⟨aux_sym_4221, h_step_41414⟩
  have h_step_25479 : AuxNs2587.auxDef_12550 law ≤ g := Finset.sup_le fun p _ => h_step_50671 p.1 p.2
  obtain ⟨l, hl, hlen, h_step_12634⟩ := aux_lem_32519 c aux_sym_8921 hq hrq h_step_25479 π hπ s f hf aux_sym_2075 h_step_30331 hfin h_step_41414 (r + 1) []
    (by simp) (aux_le_lem_110 c _)
  have hg : l.length ≤ g := by simp only [List.length_nil] at hlen; omega
  obtain ⟨hd, h_step_36023⟩ := poly_coeff_le_of_complex_lem_5 l hg fun P hP => (hl P hP).2
  obtain ⟨h_step_27322, h_step_21458⟩ := aux_le_lem_3376 aux_sym_5952 g
  exact ⟨l.prod, prod_of_poly_list_lem l fun P hP => (hl P hP).1, ⟨hd.trans h_step_27322, fun i => (h_step_36023 i).trans h_step_21458⟩,
    h_step_12634⟩

end AuxNs3019.AuxNs3294
