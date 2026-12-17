module
public import Proofs.NumberField.NumberFieldPlacePoly24
public import Proofs.IntermediateField.IntermediateFieldDerivationPoly27

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
open NumberField Module Polynomial IntermediateField aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_4157 Finset

section AuxNs6858
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private theorem aux_sym_6339 (x : F) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem aux_le_lem_4922 {x : F} (h : x = 0 ∨ x = 1) : ht x ≤ 0 := by
  rcases h with rfl | rfl <;> simp [ht]

private theorem aux_lem_21971 {t y f : K} {g g' : ℕ} {H H' : ℝ} (h : aux_sym_96 F t y g H f) (hg : g ≤ g')
    (hH : H ≤ H') : aux_sym_96 F t y g' H' f := by
  obtain ⟨A, B, hB, hA, h_step_14542, h_step_17840, h_step_4549, he⟩ := h
  exact ⟨A, B, hB, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, h_step_14542.trans hg,
    fun i j => (h_step_17840 i j).trans hH, fun j => (h_step_4549 j).trans hH, he⟩

private theorem aux_le_lem_7561 {t y f : K} {g : ℕ} {H : ℝ} (h : aux_sym_96 F t y g H f) : 0 ≤ H := by
  obtain ⟨A, -, -, -, -, h_step_17840, -, -⟩ := h
  have := h_step_17840 (A.natDegree + 1) 0
  rwa [coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _), coeff_zero, ht, Height.logHeight₁_zero,
    zero_div] at this

private theorem aux_lem_30381 (t y : K) : aux_sym_96 F t y 1 0 t := by
  refine ⟨C X, 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp, fun i j => aux_le_lem_4922 ?_,
    fun j => aux_le_lem_4922 ?_, by simp⟩
  · rw [coeff_C]; split_ifs <;> simp
  · rw [coeff_C]; split_ifs
    · rw [coeff_X]; split_ifs <;> simp
    · simp
  · rw [coeff_one]; split_ifs <;> simp

private theorem aux_lem_24837 (t y : K) : aux_sym_96 F t y 1 0 y := by
  refine ⟨X, 1, one_ne_zero, ⟨natDegree_X_le, fun i => ?_⟩, by simp, fun i j => aux_le_lem_4922 ?_,
    fun j => aux_le_lem_4922 ?_, by simp⟩
  · rw [coeff_X]; split_ifs <;> simp
  · rw [coeff_X]; split_ifs
    · rw [coeff_one]; split_ifs <;> simp
    · simp
  · rw [coeff_one]; split_ifs <;> simp

private theorem aux_lem_21866 {t y f : K} {g j : ℕ} {H : ℝ} (h : aux_sym_96 F t y g H f) (hj : j ≤ g) :
    aux_sym_96 F t y (2 * g) H (t ^ j * f) := by
  have hH : 0 ≤ H := aux_le_lem_7561 h
  obtain ⟨A, B, hB, hA, h_step_14542, h_step_17840, h_step_4549, he⟩ := h
  refine ⟨C (X ^ j) * A, B, hB, ⟨?_, fun i => ?_⟩, h_step_14542.trans (by omega), fun i l => ?_, h_step_4549, ?_⟩
  · exact (natDegree_C_mul_le _ _).trans (hA.1.trans (by omega))
  · rw [coeff_C_mul]
    refine natDegree_mul_le.trans ?_
    rw [natDegree_X_pow]
    have := hA.2 i
    omega
  · rw [coeff_C_mul, coeff_X_pow_mul']
    split_ifs
    · exact h_step_17840 _ _
    · rw [ht, Height.logHeight₁_zero, zero_div]; exact hH
  · rw [eval₂_mul, eval₂_C, ← he]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow, aeval_X]
    ring

omit [NumberField F] in
private theorem aux_sym_8037 (O : aux_decl_252 F K) {t : K} (h_step_38711 : t ∈ O.1) (p : F[X]) : aeval t p ∈ O.1 :=
    by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n c => rw [aeval_monomial]; exact mul_mem (O.2.1 c) (O.1.pow_mem h_step_38711 n)

omit [NumberField F] in
private theorem eval₂_mem (O : aux_decl_252 F K) {t y : K} (h_step_38711 : t ∈ O.1) (h_step_33697 : y ∈ O.1) (A : F[X][X]) :
    A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y ∈ O.1 := by
  induction A using Polynomial.induction_on' with
  | add p q hp hq => rw [eval₂_add]; exact add_mem hp hq
  | monomial n c => rw [eval₂_monomial]; exact mul_mem (aux_sym_8037 O h_step_38711 c) (O.1.pow_mem h_step_33697 n)

private theorem aux_ne_zero_lem_165 (hV : AuxNs1781) {t y f : K} {g : ℕ} {H : ℝ} (h : aux_sym_96 F t y g H f)
    (ht : Transcendental F t) : ∃ b : K, b ≠ 0 ∧ aux_sym_96 F t y g H b ∧
      ∀ O : aux_decl_252 F K, t ∈ O.1 → y ∈ O.1 → aux_sym_42 O b ≠ 0 → f ∈ O.1 := by
  have hH : 0 ≤ H := aux_le_lem_7561 h
  obtain ⟨A, B, hB, hA, h_step_14542, h_step_17840, h_step_4549, he⟩ := h
  have h_step_3820 : aeval t B ≠ 0 := fun h0 => ht ⟨B, hB, h0⟩
  refine ⟨aeval t B, h_step_3820, ⟨C B, 1, one_ne_zero, ⟨by simp, fun i => ?_⟩, by simp, fun i l => ?_,
    fun l => ?_, by simp⟩, ?_⟩
  · rw [coeff_C]; split_ifs <;> simp [h_step_14542]
  · rw [coeff_C]; split_ifs
    · exact h_step_4549 l
    · rw [coeff_zero, aux_sym_4157.ht, Height.logHeight₁_zero, zero_div]; exact hH
  · exact (aux_le_lem_4922 (by rw [coeff_one]; split_ifs <;> simp)).trans hH
  · intro O h_step_38711 h_step_33697 hb
    obtain ⟨-, -, -, hinv⟩ := (hV F K).1 O
    have hf : f = (aeval t B)⁻¹ * A.eval₂ (aeval t : F[X] →ₐ[F] K).toRingHom y := by
      rw [← he, inv_mul_cancel_left₀ h_step_3820]
    rw [hf]
    exact mul_mem (hinv _ hb) (eval₂_mem O h_step_38711 h_step_33697 A)

end AuxNs6858

section Values
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private theorem aux_lem_10141 (hV : AuxNs1781) (O : aux_decl_252 F K) {a b : K} (ha : a ∈ O.1) (hb : b ∈ O.1)
    :
    aux_sym_42 O (a * b) = aux_sym_42 O a * aux_sym_42 O b := by
  obtain ⟨φ, hφ, -, -⟩ := (hV F K).1 O
  have h := map_mul φ ⟨a, ha⟩ ⟨b, hb⟩
  rw [hφ, hφ, hφ] at h
  exact h

private theorem aux_eq_lem_15499 (hV : AuxNs1781) (O : aux_decl_252 F K) {a b : K} (ha : a ∈ O.1) (hb : b ∈ O.1)
    (aux_sym_989 : aux_sym_42 O b ≠ 0) : b⁻¹ ∈ O.1 ∧ aux_sym_42 O (a / b) = aux_sym_42 O a / aux_sym_42 O b := by
  obtain ⟨-, -, hc, hinv⟩ := (hV F K).1 O
  have aux_sym_6026 : b⁻¹ ∈ O.1 := hinv b aux_sym_989
  refine ⟨aux_sym_6026, ?_⟩
  have hb' : b ≠ 0 := by
    rintro rfl
    apply aux_sym_989
    simpa using hc 0
  have hv1 : aux_sym_42 O (1 : K) = 1 := by simpa using hc 1
  have h1 := aux_lem_10141 hV O hb aux_sym_6026
  rw [mul_inv_cancel₀ hb', hv1] at h1
  rw [div_eq_mul_inv, aux_lem_10141 hV O ha aux_sym_6026, div_eq_mul_inv, eq_inv_of_mul_eq_one_right h1.symm]

end Values

section Counting

private theorem i_union_le_lem {ι α : Type} (T : Finset ι) (s : ι → Set α) (c : ℕ∞)
    (h : ∀ i ∈ T, (s i).encard ≤ c) : (⋃ i ∈ T, s i).encard ≤ T.card * c := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem ha]
    calc (s a ∪ ⋃ i ∈ T, s i).encard
        ≤ (s a).encard + (⋃ i ∈ T, s i).encard := Set.encard_union_le _ _
      _ ≤ c + T.card * c := add_le_add (h a (Finset.mem_insert_self _ _))
          (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
      _ = ((T.card + 1 : ℕ) : ℕ∞) * c := by push_cast; ring

private theorem poly_det_le_lem {F n : Type} [Field F] [Fintype n] [DecidableEq n] (M : Matrix n n
    F[X]) (e : ℕ)
    (h : ∀ i j, (M i j).natDegree ≤ e) : M.det.natDegree ≤ Fintype.card n * e := by
  rw [Matrix.det_apply]
  refine natDegree_sum_le_of_forall_le _ _ fun σ _ => ?_
  refine (natDegree_smul_le _ _).trans ?_
  refine (natDegree_prod_le _ _).trans ?_
  calc ∑ i, (M (σ i) i).natDegree ≤ ∑ _i : n, e := Finset.sum_le_sum fun i _ => h _ _
    _ = Fintype.card n * e := by simp

end Counting


section Bounds

private theorem aux_le_lem_6312 (h_step_27164 : auxDef_9374) {G : ℕ → ℕ} (hG : aux_sym_8606 G) (b : ℕ) :
    (∀ i j x, i ≤ j → x ≤ G^[i] b → x ≤ G^[j] b) ∧
    (∀ i x y, x ≤ G^[i] b → y ≤ G^[i] b → x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b ∧
      x ^ y ≤ G^[i + 1] b ∧ G x ≤ G^[i + 1] b) ∧ 4 ≤ G^[1] b := by
  obtain ⟨-, -, -, hmono, h_step_38448, -⟩ := h_step_27164 G hG
  refine ⟨fun i j x hij hx => hx.trans (hmono i j b b hij le_rfl), fun i x y hx hy => ?_, ?_⟩
  · obtain ⟨h1, h2, h3, -, -, aux_sym_10106⟩ := h_step_38448 i b x y hx hy
    exact ⟨h1, h2, h3, aux_sym_10106⟩
  · rw [Function.iterate_one]
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ (b + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G b := hG.2 b

private theorem aux_le_lem_100 (h_step_27164 : auxDef_9374) {G G' : ℕ → ℕ} (hlift : Lift G G') (g : ℕ) :
    G g + g * G g + g * G g + 2 * g * g * (2 * g) + G (2 * g) + G (G (G (2 * g))) + G (G (G (2 *
        g))) ≤ G' g := by
  obtain ⟨hG, hG'⟩ := hlift
  obtain ⟨up, cl, h4⟩ := aux_le_lem_6312 h_step_27164 hG g
  have aux_sym_6713 : g ≤ G^[0] g := le_rfl
  have g1 : g ≤ G^[1] g := up 0 1 g (by norm_num) aux_sym_6713
  have a1 : G g ≤ G^[1] g := (cl 0 g g aux_sym_6713 aux_sym_6713).2.2.2
  have h_step_26024 : 2 ≤ G^[1] g := le_trans (by norm_num) h4
  have a2 : g * G g ≤ G^[2] g := (cl 1 g (G g) g1 a1).2.1
  have h_step_33435 : 2 * g ≤ G^[2] g := (cl 1 2 g h_step_26024 g1).2.1
  have h_step_54532 : 2 * g * g ≤ G^[3] g := (cl 2 (2 * g) g h_step_33435 (up 0 2 g (by norm_num) aux_sym_6713)).2.1
  have aux_sym_6438 : 2 * g * g * (2 * g) ≤ G^[4] g := (cl 3 _ _ h_step_54532 (up 2 3 _ (by norm_num) h_step_33435)).2.1
  have aux_sym_6135 : G (2 * g) ≤ G^[3] g := (cl 2 _ _ h_step_33435 h_step_33435).2.2.2
  have aux_sym_4226 : G (G (2 * g)) ≤ G^[4] g := (cl 3 _ _ aux_sym_6135 aux_sym_6135).2.2.2
  have aux_sym_1912 : G (G (G (2 * g))) ≤ G^[5] g := (cl 4 _ _ aux_sym_4226 aux_sym_4226).2.2.2
  have s1 : G g + g * G g ≤ G^[6] g := (cl 5 _ _ (up 1 5 _ (by norm_num) a1) (up 2 5 _ (by norm_num)
      a2)).1
  have s2 : G g + g * G g + g * G g ≤ G^[7] g := (cl 6 _ _ s1 (up 2 6 _ (by norm_num) a2)).1
  have aux_sym_7098 : G g + g * G g + g * G g + 2 * g * g * (2 * g) ≤ G^[8] g :=
    (cl 7 _ _ s2 (up 4 7 _ (by norm_num) aux_sym_6438)).1
  have aux_sym_9858 : G g + g * G g + g * G g + 2 * g * g * (2 * g) + G (2 * g) ≤ G^[9] g :=
    (cl 8 _ _ aux_sym_7098 (up 3 8 _ (by norm_num) aux_sym_6135)).1
  have aux_sym_4813 : G g + g * G g + g * G g + 2 * g * g * (2 * g) + G (2 * g) + G (G (G (2 * g))) ≤ G^[10] g
      :=
    (cl 9 _ _ aux_sym_9858 (up 5 9 _ (by norm_num) aux_sym_1912)).1
  have aux_sym_2697 := (cl 10 _ _ aux_sym_4813 (up 5 10 _ (by norm_num) aux_sym_1912)).1
  exact (up 11 99 _ (by norm_num) aux_sym_2697).trans (hG' g)

private theorem aux_le_lem_15 (h_step_27164 : auxDef_9374) {G G' : ℕ → ℕ} (hlift : Lift G G') (g : ℕ) :
    2 * G (G (G (2 * g))) * (2 + G (G (2 * g)) * (1 + G (2 * g)) + G g + G g ^ 3) ≤ G' g := by
  obtain ⟨hG, hG'⟩ := hlift
  obtain ⟨up, cl, h4⟩ := aux_le_lem_6312 h_step_27164 hG g
  have aux_sym_6713 : g ≤ G^[0] g := le_rfl
  have g1 : g ≤ G^[1] g := up 0 1 g (by norm_num) aux_sym_6713
  have a1 : G g ≤ G^[1] g := (cl 0 g g aux_sym_6713 aux_sym_6713).2.2.2
  have h_step_26024 : 2 ≤ G^[1] g := le_trans (by norm_num) h4
  have aux_sym_3211 : 1 ≤ G^[1] g := le_trans (by norm_num) h4
  have aux_sym_3779 : 3 ≤ G^[1] g := le_trans (by norm_num) h4
  have h_step_33435 : 2 * g ≤ G^[2] g := (cl 1 2 g h_step_26024 g1).2.1
  have aux_sym_6135 : G (2 * g) ≤ G^[3] g := (cl 2 _ _ h_step_33435 h_step_33435).2.2.2
  have aux_sym_4226 : G (G (2 * g)) ≤ G^[4] g := (cl 3 _ _ aux_sym_6135 aux_sym_6135).2.2.2
  have aux_sym_1912 : G (G (G (2 * g))) ≤ G^[5] g := (cl 4 _ _ aux_sym_4226 aux_sym_4226).2.2.2
  have c1 : 2 * G (G (G (2 * g))) ≤ G^[6] g := (cl 5 _ _ (up 1 5 _ (by norm_num) h_step_26024) aux_sym_1912).2.1
  have c2 : 1 + G (2 * g) ≤ G^[4] g := (cl 3 _ _ (up 1 3 _ (by norm_num) aux_sym_3211) aux_sym_6135).1
  have aux_sym_10146 : G (G (2 * g)) * (1 + G (2 * g)) ≤ G^[5] g := (cl 4 _ _ aux_sym_4226 c2).2.1
  have aux_sym_10046 : 2 + G (G (2 * g)) * (1 + G (2 * g)) ≤ G^[6] g := (cl 5 _ _ (up 1 5 _ (by norm_num) h_step_26024)
      aux_sym_10146).1
  have aux_sym_4544 : 2 + G (G (2 * g)) * (1 + G (2 * g)) + G g ≤ G^[7] g :=
    (cl 6 _ _ aux_sym_10046 (up 1 6 _ (by norm_num) a1)).1
  have aux_sym_6327 : G g ^ 3 ≤ G^[2] g := (cl 1 _ _ a1 aux_sym_3779).2.2.1
  have aux_sym_6317 : 2 + G (G (2 * g)) * (1 + G (2 * g)) + G g + G g ^ 3 ≤ G^[8] g :=
    (cl 7 _ _ aux_sym_4544 (up 2 7 _ (by norm_num) aux_sym_6327)).1
  have aux_sym_4986 := (cl 8 _ _ (up 6 8 _ (by norm_num) c1) aux_sym_6317).2.1
  exact (up 9 99 _ (by norm_num) aux_sym_4986).trans (hG' g)

private theorem aux_le_lem_1296 (h_step_27164 : auxDef_9374) {G G' : ℕ → ℕ} (hlift : Lift G G') (g : ℕ) : G g ≤ G' g :=
    by
  obtain ⟨hG, hG'⟩ := hlift
  obtain ⟨up, -, -⟩ := aux_le_lem_6312 h_step_27164 hG g
  have a1 : G g ≤ G^[1] g := by rw [Function.iterate_one]
  exact (up 1 99 _ (by norm_num) a1).trans (hG' g)

end Bounds


section AuxNs3499
variable {L F : Type} [Field L] [Field F]

private theorem aux_lem_319 (z : AuxStruct13 L F) : z.val 1 = 1 := by
  simp only [AuxStruct13.val, z.A.one_mem, dite_true]
  exact map_one z.φ

private theorem aux_lem_585 (z : AuxStruct13 L F) {x y : L} (hx : x ∈ z.A) (hy : y ∈ z.A) :
    z.val (x * y) = z.val x * z.val y := by
  simp only [AuxStruct13.val, hx, hy, z.A.mul_mem hx hy, dite_true]
  exact map_mul z.φ ⟨x, hx⟩ ⟨y, hy⟩

private theorem aux_sym_63 (z : AuxStruct13 L F) {x : L} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A) (h0 : x ≠ 0) :
    z.val x⁻¹ = (z.val x)⁻¹ := by
  have h : z.val x * z.val x⁻¹ = 1 := by rw [← aux_lem_585 z hx hx', mul_inv_cancel₀ h0, aux_lem_319]
  exact eq_inv_of_mul_eq_one_right h

private theorem aux_lem_517 (z : AuxStruct13 L F) {x y : L} (hx : x ∈ z.A) (hy : y ∈ z.A) (hy' : y⁻¹ ∈ z.A)
    (h0 : y ≠ 0) :
    z.val (x / y) = z.val x / z.val y := by
  rw [div_eq_mul_inv, aux_lem_585 z hx hy', aux_sym_63 z hy hy' h0, div_eq_mul_inv]

end AuxNs3499

theorem aux_lem_8446 : auxDef_12193 := by
  classical
  intro h_step_27164 hV h_step_26873 G G' hlift hrep hcov F K _ _ _ _ 𝓑 P₀ y g H₀ hS hgen
  have hK := hS.aux_sym_5632
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have h_step_265 : 0 ≤ H₀ := by
    have h0 : 0 ≤ aux_decl_136 P₀ := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => aux_sym_6339 _
    exact h0.trans hS.height_le
  obtain ⟨hlt, -, -, -, -⟩ := h_step_27164 G hlift.1
  obtain ⟨hli, -, h_step_2978, -, -⟩ := h_step_26873 F K 𝓑
  have h_step_7409 : 1 < Fintype.card 𝓑.AuxNs73 := lt_of_lt_of_le (by norm_num) (hgen.trans h_step_2978)
  obtain ⟨a₀, a₁, ha⟩ := Fintype.exists_pair_of_one_lt_card h_step_7409
  have h_step_19457 : 𝓑.s a₀ ≠ 0 := hli.ne_zero a₀
  have hr : Transcendental F (𝓑.s a₁ * (𝓑.s a₀)⁻¹) := by
    intro halg
    obtain ⟨c, hc⟩ := hK.2 _ halg
    have h2 : LinearIndependent F ![𝓑.s a₀, 𝓑.s a₁] := by
      have := hli.comp ![a₀, a₁] (by intro i j h; fin_cases i <;> fin_cases j <;> simp_all
          [eq_comm])
      convert this using 1
      ext i; fin_cases i <;> rfl
    have := (LinearIndependent.pair_iff.1 h2 c (-1) (by
      rw [Algebra.smul_def, hc, inv_mul_cancel_right₀ h_step_19457, neg_one_smul, add_neg_cancel])).2
    norm_num at this
  have h_step_21353 : 𝓑.D (𝓑.s a₁ * (𝓑.s a₀)⁻¹) ≠ 0 := ne_zero_of_derivation_lem_36 hK 𝓑.D 𝓑.fld_969 hr
  have hm : 𝓑.m + 1 ≤ g := by
    have h1 := hS.model.natDegree_eq
    rw [Module.finrank_eq_card_basis 𝓑.ω, Fintype.card_fin] at h1
    rw [← h1]
    exact hS.degree.1
  have hg2 : 2 ≤ g := (hgen.trans h_step_2978).trans hS.card_le
  have h_step_12238 : ∀ a, aux_sym_96 F 𝓑.t y (2 * g) H₀ (𝓑.s a) := fun a =>
    aux_lem_21866 (hS.basis a.1).2 (by have := a.2.isLt; have := hS.aux_sym_1636 a.1; omega)
  have h_step_8630 : aux_sym_96 F 𝓑.t y (2 * g) H₀ 𝓑.t := aux_lem_21971 (aux_lem_30381 _ _) (by omega) h_step_265
  have h_step_9918 : aux_sym_96 F 𝓑.t y (2 * g) H₀ y := aux_lem_21971 (aux_lem_24837 _ _) (by omega) h_step_265
  have aux_sym_8921 : ∀ n, g ≤ n → auxDef_682 P₀ n := fun n hn =>
    ⟨hS.degree.1.trans hn, fun i => (hS.degree.2 i).trans hn⟩
  have hR := fun (n : ℕ) (H : ℝ) (hn : g ≤ n) (hH : H₀ ≤ H) =>
    hrep F K P₀ 𝓑.t y 𝓑.D n H hS.model 𝓑.fld_969 (aux_sym_8921 n hn) (hS.height_le.trans hH)
  have hg₂ : 2 * g ≤ G (2 * g) := (hlt _).le
  have hg₃ : G (2 * g) ≤ G (G (2 * g)) := (hlt _).le
  have hG₂ : (1 : ℝ) ≤ G (2 * g) := by exact_mod_cast (Nat.zero_lt_of_lt (hlt (2 * g)))
  have h_step_32713 : (1 : ℝ) ≤ G (G (2 * g)) := by exact_mod_cast (Nat.zero_lt_of_lt (hlt _))
  have hH₂ : H₀ ≤ G (2 * g) * (1 + H₀) := by nlinarith
  have h_step_21115 : G (2 * g) * (1 + H₀) ≤ G (G (2 * g)) * (1 + G (2 * g) * (1 + H₀)) := by nlinarith
  have hinv : aux_sym_96 F 𝓑.t y (G (2 * g)) (G (2 * g) * (1 + H₀)) (𝓑.s a₀)⁻¹ :=
    ((hR (2 * g) H₀ (by omega) le_rfl).2 _ _ (h_step_12238 a₀) (h_step_12238 a₀)).1 _ (Or.inr (Or.inr (Or.inl
        rfl)))
  have h_step_12771 : aux_sym_96 F 𝓑.t y (G (G (2 * g))) (G (G (2 * g)) * (1 + G (2 * g) * (1 + H₀)))
      (𝓑.s a₁ * (𝓑.s a₀)⁻¹) :=
    ((hR (G (2 * g)) (G (2 * g) * (1 + H₀)) (by omega) hH₂).2 _ _
      (aux_lem_21971 (h_step_12238 a₁) hg₂ hH₂) hinv).1 _ (Or.inr (Or.inl rfl))
  have h_step_44588 := hR (G (G (2 * g))) (G (G (2 * g)) * (1 + G (2 * g) * (1 + H₀))) (by omega) (hH₂.trans
      h_step_21115)
  have h_step_31211 := (h_step_44588.2 _ _ h_step_12771 (aux_lem_21971 h_step_8630 (hg₂.trans hg₃) (hH₂.trans h_step_21115))).2.2 h_step_21353
  have h_step_31300 := (h_step_44588.2 _ _ h_step_12771 (aux_lem_21971 h_step_9918 (hg₂.trans hg₃) (hH₂.trans h_step_21115))).2.2 h_step_21353
  have h_step_50784 := ((hR (2 * g) H₀ (by omega) le_rfl).2 _ _ (h_step_12238 a₀) (h_step_12238 a₀)).2.1 h_step_19457
  have hR₁ := hR g H₀ le_rfl le_rfl
  choose h_step_18508 h_step_10652 h_step_34890 h_step_39450 using fun l => aux_ne_zero_lem_165 hV (hS.basis l).1 𝓑.transcendental
  choose aux_sym_2926 h_step_40152 h_step_11035 h_step_28527 using fun l => aux_ne_zero_lem_165 hV (hS.basis l).2 𝓑.transcendental
  obtain ⟨Ξ, S, hcard, h_step_53136, hSc, hcov'⟩ := hcov F K 𝓑 P₀ y g H₀ hS
  set Δ := (Matrix.of fun l l' => 𝓑.table l l' 0).det with hΔ
  set r' := 𝓑.s a₁ * (𝓑.s a₀)⁻¹ with hr'
  set g₃ := G (G (2 * g)) with h_step_42309
  set H₃ : ℝ := G (G (2 * g)) * (1 + G (2 * g) * (1 + H₀)) with h_step_43741
  let B₁ : Set (aux_decl_252 F K) := {O | ¬ (𝓑.t ∈ O.1 ∧ y ∈ O.1 ∧ ∀ f ∈ O.1, 𝓑.D f ∈ O.1)}
  let B₂ : Set (aux_decl_252 F K) := ⋃ l ∈ (Finset.univ : Finset (Fin (𝓑.m + 1))), {O | aux_sym_42 O (h_step_18508 l) = 0
      ∨
    (G g : ℝ) * (1 + H₀ + ht (aux_sym_42 O 𝓑.t) + ht (aux_sym_42 O y)) < ht (aux_sym_42 O (h_step_18508 l))}
  let B₃ : Set (aux_decl_252 F K) := ⋃ l ∈ (Finset.univ : Finset (Fin (𝓑.m + 1))), {O | aux_sym_42 O (aux_sym_2926 l) = 0
      ∨
    (G g : ℝ) * (1 + H₀ + ht (aux_sym_42 O 𝓑.t) + ht (aux_sym_42 O y)) < ht (aux_sym_42 O (aux_sym_2926 l))}
  let B₄ : Set (aux_decl_252 F K) := {O | Δ.eval (aux_sym_42 O 𝓑.t) = 0}
  let h_step_1470 : Set (aux_decl_252 F K) := {O | aux_sym_42 O (𝓑.s a₀) = 0 ∨
    (G (2 * g) : ℝ) * (1 + H₀ + ht (aux_sym_42 O 𝓑.t) + ht (aux_sym_42 O y)) < ht (aux_sym_42 O (𝓑.s a₀))}
  let h_step_50884 : Set (aux_decl_252 F K) := {O | (G g₃ : ℝ) * (1 + H₃ + ht (aux_sym_42 O r')) < ht (aux_sym_42 O 𝓑.t)}
  let h_step_19672 : Set (aux_decl_252 F K) := {O | (G g₃ : ℝ) * (1 + H₃ + ht (aux_sym_42 O r')) < ht (aux_sym_42 O y)}
  have hfin : FiniteDimensional F⟮𝓑.t⟯ K := Module.Finite.of_basis 𝓑.ω
  have hrank : finrank F⟮𝓑.t⟯ K = 𝓑.m + 1 := by
    rw [Module.finrank_eq_card_basis 𝓑.ω, Fintype.card_fin]
  have hc₁ : B₁.encard ≤ G g := hR₁.1
  have hc₂ : B₂.encard ≤ (g : ℕ∞) * G g := by
    refine (i_union_le_lem _ _ _ fun l _ => (hR₁.2 _ _ (h_step_34890 l) (h_step_34890 l)).2.1 (h_step_10652 l)).trans
        ?_
    rw [Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul_left (by exact_mod_cast hm) _
  have hc₃ : B₃.encard ≤ (g : ℕ∞) * G g := by
    refine (i_union_le_lem _ _ _ fun l _ => (hR₁.2 _ _ (h_step_11035 l) (h_step_11035 l)).2.1 (h_step_40152 l)).trans
        ?_
    rw [Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul_left (by exact_mod_cast hm) _
  have hc₄ : B₄.encard ≤ ((2 * g * g * (2 * g) : ℕ) : ℕ∞) := by
    have hsub : B₄ ⊆ ⋃ c ∈ Δ.roots.toFinset, {O : aux_decl_252 F K | aux_sym_42 O 𝓑.t = c} := by
      intro O hO
      have h_step_27837 : Δ.eval (aux_sym_42 O 𝓑.t) = 0 := hO
      exact Set.mem_biUnion (Multiset.mem_toFinset.2 ((mem_roots (AuxNs143.matrix_det_ne_zero_lem_34 𝓑)).2
          h_step_27837)) rfl
    have h_step_46463 : Δ.natDegree ≤ (𝓑.m + 1) * (2 * g) := by
      have := poly_det_le_lem (Matrix.of fun l l' => 𝓑.table l l' 0) (2 * g) (by
        intro l l'
        by_cases h0 : 𝓑.table l l' 0 = 0
        · simp [h0]
        · have h1 := 𝓑.poly_fld_10 l l' 0 h0
          have h2 := hS.aux_sym_1636 l
          have h3 := hS.aux_sym_1636 l'
          simp only [Matrix.of_apply]
          omega)
      rwa [Fintype.card_fin] at this
    have hroots : Δ.roots.toFinset.card ≤ (𝓑.m + 1) * (2 * g) :=
      (Multiset.toFinset_card_le _).trans ((card_roots' _).trans h_step_46463)
    refine (Set.encard_le_encard hsub).trans ((i_union_le_lem _ _ _ fun c _ => (hV F K).2 _
      𝓑.transcendental hfin c).trans ?_)
    rw [hrank]
    have : Δ.roots.toFinset.card * (2 * (𝓑.m + 1)) ≤ 2 * g * g * (2 * g) := by
      calc Δ.roots.toFinset.card * (2 * (𝓑.m + 1)) ≤ ((𝓑.m + 1) * (2 * g)) * (2 * (𝓑.m + 1)) :=
            Nat.mul_le_mul_right _ hroots
        _ ≤ (g * (2 * g)) * (2 * g) := Nat.mul_le_mul (Nat.mul_le_mul_right _ hm) (by omega)
        _ = 2 * g * g * (2 * g) := by ring
    exact_mod_cast this
  have h_step_26086 : h_step_1470.encard ≤ G (2 * g) := h_step_50784
  have h_step_48336 : h_step_50884.encard ≤ G g₃ := h_step_31211
  have h_step_2107 : h_step_19672.encard ≤ G g₃ := h_step_31300
  have aux_sym_6294 := aux_le_lem_1296 h_step_27164 hlift g
  have hN1 : (1 : ℝ) ≤ G g := by exact_mod_cast (Nat.zero_lt_of_lt (hlt g))
  refine ⟨Ξ, S, B₁ ∪ B₂ ∪ B₃ ∪ B₄ ∪ h_step_1470 ∪ h_step_50884 ∪ h_step_19672, hcard.trans aux_sym_6294, fun u hu => ⟨(h_step_53136 u hu).1,
    aux_lem_21971 (h_step_53136 u hu).2 aux_sym_6294 (mul_le_mul_of_nonneg_right (by exact_mod_cast aux_sym_6294) (by
        linarith))⟩,
    fun c hc => ⟨(hSc c hc).1, (hSc c hc).2.trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast aux_sym_6294) (by linarith))⟩, ?_, ?_⟩
  · have hu : ∀ (s t : Set (aux_decl_252 F K)) (a b : ℕ∞), s.encard ≤ a → t.encard ≤ b → (s ∪ t).encard ≤
      a + b :=
      fun s t a b hs ht => (Set.encard_union_le s t).trans (add_le_add hs ht)
    refine le_trans ?_ (Nat.cast_le.2 (aux_le_lem_100 h_step_27164 hlift g))
    push_cast
    push_cast at hc₄
    exact hu _ _ _ _ (hu _ _ _ _ (hu _ _ _ _ (hu _ _ _ _ (hu _ _ _ _ (hu _ _ _ _ hc₁ hc₂) hc₃) hc₄)
        h_step_26086) h_step_48336) h_step_2107
  · intro L _ _ D ι z O S' E hO h_step_27609 aux_sym_1439 hD h_step_4404 h_step_17888 hS' hE h_step_41736
    simp only [Set.mem_union, not_or] at hO
    obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, aux_sym_10106⟩, h7⟩ := hO
    obtain ⟨h_step_38711, h_step_33697, aux_sym_9857⟩ : 𝓑.t ∈ O.1 ∧ y ∈ O.1 ∧ ∀ f ∈ O.1, 𝓑.D f ∈ O.1 := not_not.1 h1
    have h_step_6962 : ∀ l, 𝓑.ω l ∈ O.1 := fun l =>
      h_step_39450 l O h_step_38711 h_step_33697 fun hz => h2 (Set.mem_iUnion₂.2 ⟨l, Finset.mem_univ l, Or.inl hz⟩)
    have h_step_52063 : ∀ l, 𝓑.dual l ∈ O.1 := fun l =>
      h_step_28527 l O h_step_38711 h_step_33697 fun hz => h3 (Set.mem_iUnion₂.2 ⟨l, Finset.mem_univ l, Or.inl hz⟩)
    have h_step_452 : Δ.eval (aux_sym_42 O 𝓑.t) ≠ 0 := h4
    have h_step_49357 : aux_sym_42 O (𝓑.s a₀) ≠ 0 := fun hz => h5 (Or.inl hz)
    have h_step_3336 : ht (aux_sym_42 O 𝓑.t) ≤ G g₃ * (1 + H₃ + ht (aux_sym_42 O r')) := not_lt.1 aux_sym_10106
    have h_step_54408 : ht (aux_sym_42 O y) ≤ G g₃ * (1 + H₃ + ht (aux_sym_42 O r')) := not_lt.1 h7
    have h_step_16278 : ∀ a, 𝓑.s a ∈ O.1 := fun a => show 𝓑.t ^ (a.2 : ℕ) * 𝓑.dual a.1 ∈ O.1 from
      O.1.toSubring.mul_mem (O.1.toSubring.pow_mem h_step_38711 _) (h_step_52063 _)
    have h_step_22911 : AuxNs5089 𝓑 y (ht (aux_sym_42 O 𝓑.t) + ht (aux_sym_42 O y) + ∑ l, ht (aux_sym_42 O (𝓑.ω l)) +
        ∑ l, ht (aux_sym_42 O (𝓑.dual l))) O := by
      have h_step_2164 : 0 ≤ ∑ l, ht (aux_sym_42 O (𝓑.ω l)) := Finset.sum_nonneg fun _ _ => aux_sym_6339 _
      have aux_sym_6653 : 0 ≤ ∑ l, ht (aux_sym_42 O (𝓑.dual l)) := Finset.sum_nonneg fun _ _ => aux_sym_6339 _
      have aux_sym_9449 := aux_sym_6339 (aux_sym_42 O 𝓑.t)
      have hy0 := aux_sym_6339 (aux_sym_42 O y)
      refine ⟨aux_sym_9857, h_step_452, ?_⟩
      rintro f (rfl | rfl | ⟨l, rfl⟩ | ⟨l, rfl⟩)
      · exact ⟨h_step_38711, by linarith⟩
      · exact ⟨h_step_33697, by linarith⟩
      · have := Finset.single_le_sum (f := fun l => ht (aux_sym_42 O (𝓑.ω l))) (fun _ _ => aux_sym_6339 _)
          (Finset.mem_univ l)
        exact ⟨h_step_6962 l, by linarith⟩
      · have := Finset.single_le_sum (f := fun l => ht (aux_sym_42 O (𝓑.dual l))) (fun _ _ => aux_sym_6339
          _)
          (Finset.mem_univ l)
        exact ⟨h_step_52063 l, by linarith⟩
    have hq : ∀ u ∈ Ξ, aux_sym_42 O (𝓑.D u / u) = aux_sym_42 O (𝓑.D u) / aux_sym_42 O u := fun u hu =>
      (aux_eq_lem_15499 hV O (h_step_17888 u hu).2.1 (h_step_17888 u hu).1 (h_step_17888 u hu).2.2).2
    have h_step_7558 : aux_sym_42 O (0 : K) = 0 := by
      obtain ⟨-, -, hc0, -⟩ := (hV F K).1 O
      have := hc0 0
      rwa [map_zero] at this
    have hc := hcov' O _ h_step_22911 fun u hu => (h_step_17888 u hu).2.2
    have h_step_28292 := log_sum_le_of_place_lem Ξ (fun u => aux_sym_42 O (𝓑.D u) / aux_sym_42 O u) (fun u w => w
        (aux_sym_42 O u) = 1)
      (x₁ := aux_sym_42 O (𝓑.s a₁)) h_step_49357 S (N := G g) (Nat.zero_lt_of_lt (hlt g)) E
      (fun w ν hν h_step_44530 => by
        obtain ⟨u, hu, hb⟩ := (hc w).1 ν hν h_step_44530
        refine ⟨u, hu, ?_, ?_⟩ <;> rw [← hq u hu] <;> exact hb _)
      (fun w hw hS1 => by
        obtain ⟨u, hu, hu1, hb⟩ := (hc w).2 hw hS1
        refine ⟨u, hu, ?_, ?_, hu1⟩ <;> rw [map_div₀, hu1, div_one] <;> exact (hb _ a₀).1)
      (fun a b ha hb hU => by
        have h_step_50983 : ∀ u ∈ Ξ, z.val (D (ι u) / ι u) = aux_sym_42 O (𝓑.D u) / aux_sym_42 O u := by
          intro u hu
          obtain ⟨h_step_11422, h_step_7830, hu0⟩ := h_step_17888 u hu
          have e1 := h_step_27609 u h_step_11422
          have e2 := h_step_27609 _ h_step_7830
          have h_step_13150 : u ≠ 0 := fun h => hu0 (by rw [h, h_step_7558])
          have h_step_49950 : ι u ≠ 0 := (map_ne_zero ι).2 h_step_13150
          rw [hD u, aux_lem_517 z e2.1 e1.1 (h_step_4404 _ e1.1 (by rw [e1.2]; exact hu0)) h_step_49950, e1.2, e2.2]
        have aux_sym_4595 := h_step_41736 (fun _ v => ι (a v)) (fun _ w => ι (b w))
          (fun _ v => Finset.mem_map_of_mem _ (ha v)) (fun _ w => Finset.mem_map_of_mem _ (hb w))
              (by
            intro w hw _
            have hu := hU w fun c hc => by
              have := hw _ (hS' c hc)
              rw [(aux_sym_1439 c).2] at this
              exact this.le
            rw [(h_step_27609 _ (h_step_17888 _ (hb w)).1).2]
            exact hu)
        simp only [Finset.univ_unique, Finset.sum_singleton] at aux_sym_4595
        convert aux_sym_4595 using 2 <;> funext v
        · exact (h_step_50983 _ (ha v)).symm
        · exact (h_step_50983 _ (hb v)).symm)
    have hrv : aux_sym_42 O r' = aux_sym_42 O (𝓑.s a₁) / aux_sym_42 O (𝓑.s a₀) := by
      rw [hr', ← div_eq_mul_inv]
      exact (aux_eq_lem_15499 hV O (h_step_16278 a₁) (h_step_16278 a₀) h_step_49357).2
    have aux_sym_6804 : (0 : ℝ) ≤ G g := by positivity
    have h_step_53826 : ∑ c ∈ S, ht c ≤ G g * (G g * (1 + H₀)) := by
      calc ∑ c ∈ S, ht c ≤ ∑ c ∈ S, ((G g : ℝ) * (1 + H₀)) := Finset.sum_le_sum fun c hc => (hSc c
          hc).2
        _ = S.card * (G g * (1 + H₀)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ G g * (G g * (1 + H₀)) := mul_le_mul_of_nonneg_right
            (by exact_mod_cast (Nat.le_add_left S.card Ξ.card).trans hcard) (mul_nonneg aux_sym_6804 (by
                linarith))
    have aux_sym_5417 : Real.log (G g) ≤ G g := (Real.log_le_sub_one_of_pos (by linarith)).trans (by
        linarith)
    have h_step_46878 : ht (aux_sym_42 O r') ≤ G g + G g * (G g * (G g * (1 + H₀))) + E := by
      rw [hrv]
      nlinarith [mul_le_mul_of_nonneg_left h_step_53826 aux_sym_6804]
    have hconst' : (2 : ℝ) * G g₃ * (2 + g₃ * (1 + G (2 * g)) + G g + G g ^ 3) ≤ G' g := by
      exact_mod_cast aux_le_lem_15 h_step_27164 hlift g
    have h_step_45178 : (0 : ℝ) ≤ g₃ := by positivity
    have h_step_8790 : (0 : ℝ) ≤ G (2 * g) := by positivity
    have h_step_37854 : (0 : ℝ) ≤ G g₃ := by positivity
    have key : 1 + H₃ + ht (aux_sym_42 O r') ≤ (2 + g₃ * (1 + G (2 * g)) + G g + G g ^ 3) * (1 + H₀ + E)
        := by
      rw [h_step_43741]
      nlinarith [mul_nonneg h_step_45178 h_step_265, mul_nonneg h_step_45178 hE, mul_nonneg (mul_nonneg h_step_45178 h_step_8790) hE,
        mul_nonneg aux_sym_6804 h_step_265, mul_nonneg aux_sym_6804 hE, mul_nonneg (pow_nonneg aux_sym_6804 3) hE]
    calc ht (aux_sym_42 O 𝓑.t) + ht (aux_sym_42 O y) ≤ 2 * G g₃ * (1 + H₃ + ht (aux_sym_42 O r')) := by linarith
      _ ≤ 2 * G g₃ * ((2 + g₃ * (1 + G (2 * g)) + G g + G g ^ 3) * (1 + H₀ + E)) :=
          mul_le_mul_of_nonneg_left key (by positivity)
      _ = 2 * G g₃ * (2 + g₃ * (1 + G (2 * g)) + G g + G g ^ 3) * (1 + H₀ + E) := by ring
      _ ≤ G' g * (1 + H₀ + E) := mul_le_mul_of_nonneg_right hconst' (by linarith)

end AuxNs3019.AuxNs6255
