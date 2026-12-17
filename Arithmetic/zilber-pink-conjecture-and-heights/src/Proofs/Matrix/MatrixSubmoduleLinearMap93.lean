import Proofs.Matrix.MatrixDetSubmoduleMem6
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_7288.G
open Matrix Complex aux_sym_9078 Filter Topology
open aux_sym_9078.aux_sym_5475 (aux_sym_2041 auxDef_13176)
open aux_sym_9078.aux_sym_6091 (aux_sym_5701 aux_sym_4569 AuxStruct302 auxDef_6169 aux_decl_677 aux_sym_7674 submoduleDef_133 aux_sym_4596 auxDef_6215 aux_sym_192 aux_sym_907 AuxNs457)
open aux_sym_9078.aux_sym_6091.G hiding aux_decl_215 aux_sym_216
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

def submoduleDef_139 (B : Submodule ℚ (aux_sym_2832.aux_sym_8656 g r ℚ)) : Sub r := Submodule.span ℚ {S | ∃ b ∈ B, ∃ b' ∈ B, S = aux_sym_6869 b b'}
def matrixLinearMapDef_5 (R : Type) [Field R] : aux_sym_2832.aux_sym_8656 g r R →ₗ[R] aux_sym_2832.aux_sym_8656 g r R →ₗ[R] AuxNs4330 r R := LinearMap.mk₂ R aux_sym_6869
  (fun _ _ _ => by simp only [aux_sym_6869, transpose_add, Matrix.add_mul, Matrix.mul_add]; abel)
  (fun _ _ _ => by simp [aux_sym_6869, smul_sub]) (fun _ _ _ => by simp only [aux_sym_6869, transpose_add, Matrix.add_mul, Matrix.mul_add]; abel)
  fun _ _ _ => by simp [aux_sym_6869, smul_sub]
theorem aux_eq_lem_2830 (c : ℚ) (p q : aux_sym_2832.aux_sym_8656 g r ℚ) : aux_sym_6869 (c • p) q = c • aux_sym_6869 p q := by simp [aux_sym_6869, smul_sub]
theorem aux_eq_lem_3987 (c : ℚ) (p q : aux_sym_2832.aux_sym_8656 g r ℚ) : aux_sym_6869 p (c • q) = c • aux_sym_6869 p q := by simp [aux_sym_6869, smul_sub]
theorem aux_eq_zero_lem_1765 (p : aux_sym_2832.aux_sym_8656 g r ℚ) : aux_sym_6869 p 0 = 0 := by simp [aux_sym_6869]
theorem aux_sym_4484.eq {m n : Type} {P a b : ℕ} {A B : Matrix m n ℚ} (h : aux_sym_4484 (P ^ a) A) (hP : 2 ≤ P) (k : a ≤ b) (e : B = A) :
    aux_sym_4484 (P ^ b) B := e ▸ h.up (Nat.pow_le_pow_right (by omega) k)
theorem mem_of_matrix_submodule_lem_9 {m n W : Type} [AddCommGroup W] [Module ℚ W] {U : Submodule ℚ (Matrix m n ℚ)} {N : ℕ} (h : AuxNs4273 U N)
    (f : Matrix m n ℚ →ₗ[ℚ] W) (K : Submodule ℚ W) (k : ∀ A ∈ U, aux_sym_4484 N A → f A ∈ K) : ∀ A ∈ U, f A ∈ K := fun _ hA =>
  (Submodule.span_le (p := K.comap f)).2 (by rintro A ⟨a, b⟩; exact k A a b) (h hA)
theorem aux_sym_2504.aux_lem_31897 (F : aux_sym_2504) {𝔨 : Lie g} {B : Submodule ℚ (aux_sym_2832.aux_sym_8656 g r ℚ)} (aux_sym_9805 : AuxNs2322 𝔨 B (submoduleDef_139 B)) {V : aux_sym_2832.aux_sym_8656 g r ℚ}
    {N P : ℕ} (aux_sym_3759 : 0 < N) (hP : 2 ≤ P) (hn : Fintype.card (aux_sym_6975 g) ≤ P) (hN : 2 * N * N ≤ P) (hV : aux_sym_4484 (P ^ 1) V)
    (s1 : AuxNs4273 𝔨.toSubmodule N) (s2 : AuxNs4273 B N) {𝔫 : Lie (g + r)}
    (c : aux_sym_9078.aux_sym_8668 (aux_sym_175 1 ((N : ℚ)⁻¹ • V) 0) (aux_sym_2832.mk false 𝔨 B (submoduleDef_139 B)) 𝔫) : AuxNs4273 𝔫.toSubmodule (P ^ 10) := by
  obtain ⟨-, d, aux_sym_2105, -⟩ := F.aux_sym_6713 ((N : ℚ)⁻¹ • V) (c := 0) isSymm_zero
  generalize aux_sym_175 1 ((N : ℚ)⁻¹ • V) 0 = α at c d aux_sym_2105
  obtain ⟨K, hK⟩ : ∃ K : Submodule ℚ (AuxNs196 g ℚ × aux_sym_2832.aux_sym_8656 g r ℚ × AuxNs4330 r ℚ), ∀ a v S, (a, v, S) ∈ K ↔
      α * aux_sym_241 0 a v S * α⁻¹ ∈ Submodule.span ℚ {A | A ∈ 𝔫.toSubmodule ∧ aux_sym_4484 (P ^ 10) A} :=
    ⟨Submodule.comap (LinearMap.mulRight ℚ α⁻¹ ∘ₗ LinearMap.mulLeft ℚ α ∘ₗ F.linearMapDef_123 g r) _, fun _ _ _ => Submodule.mem_comap⟩
  have aux_sym_10678 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 aux_sym_3759.ne'
  have h2 : 2 * N ≤ P := (Nat.le_mul_of_pos_right _ aux_sym_3759).trans hN
  have h1 : N ≤ P ^ 1 := by rw [pow_one]; omega
  have aux_sym_4847 : ∀ (t : ℚ) a (v : aux_sym_2832.aux_sym_8656 g r ℚ) S, t • aux_sym_241 0 a v S = aux_sym_241 0 (t • a) (t • v) (t • S) := fun t a v S =>
    ((F.linearMapDef_123 g r).map_smul t (a, v, S)).symm
  have gen : ∀ a ∈ 𝔨, ∀ v ∈ B, ∀ S ∈ submoduleDef_139 B, ∀ t : ℚ, t ≠ 0 → aux_sym_4484 (P ^ 9) (t • a) →
      aux_sym_4484 (P ^ 9) (t • (v - a * ((N : ℚ)⁻¹ • V : aux_sym_2832.aux_sym_8656 g r ℚ) : aux_sym_2832.aux_sym_8656 g r ℚ)) → aux_sym_4484 (P ^ 9) (t • (S + aux_sym_6869 ((N : ℚ)⁻¹ • V) v -
        (2 : ℚ)⁻¹ • aux_sym_6869 ((N : ℚ)⁻¹ • V) (a * ((N : ℚ)⁻¹ • V : aux_sym_2832.aux_sym_8656 g r ℚ)))) → (a, v, S) ∈ K :=
    fun a ha v aux_sym_6589 S hS t t0 aux_sym_7635 aux_sym_4725 aux_sym_5959 => (hK _ _ _).2 ((Submodule.smul_mem_iff _ t0).1 (Submodule.subset_span
      ⟨𝔫.smul_mem t ((c _).1 ((F.mk_iff aux_sym_9805 _).2 ⟨a, ha, v, aux_sym_6589, S, hS, rfl⟩)),
        (aux_sym_4484.aux_sym_241 hP hn aux_sym_7635 aux_sym_4725 aux_sym_5959).eq hP (by omega) (by rw [aux_sym_2105 a v S (aux_sym_9805.1 a ha), aux_sym_4847])⟩))
  have aux_sym_5336 : ∀ a ∈ 𝔨, (a, 0, 0) ∈ K := mem_of_matrix_submodule_lem_9 s1 (LinearMap.inl ℚ _ _) K fun a ha i =>
    have i := i.up h1
    gen a ha 0 (zero_mem _) 0 (zero_mem _) (2 * N * N : ℕ) (by positivity) ((i.smul hN).eq hP (by omega) rfl)
      (((i.mul hn hV).smul h2).aux_sym_191.eq hP (by omega) (by
        rw [Matrix.mul_smul]; match_scalars; field_simp))
      (((hV.eq hP (by omega) rfl).aux_sym_6869 hP hn (i.mul hn hV)).aux_sym_191.eq hP (by omega) (by
        rw [Matrix.mul_smul, aux_eq_zero_lem_1765, aux_eq_lem_2830, aux_eq_lem_3987]; match_scalars; field_simp))
  have aux_sym_5555 : ∀ v ∈ B, (0, v, 0) ∈ K := mem_of_matrix_submodule_lem_9 s2 (LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inl ℚ _ _) K fun v aux_sym_6589 i =>
    have i := i.up h1
    gen 0 (zero_mem _) v aux_sym_6589 0 (zero_mem _) N aux_sym_10678 (by rw [smul_zero]; exact matrix_lem_54)
      ((i.smul (c := N) (by omega)).eq hP (by omega) (by rw [Matrix.zero_mul, sub_zero]))
      ((hV.aux_sym_6869 hP hn i).eq hP (by omega) (by rw [Matrix.zero_mul, aux_eq_zero_lem_1765, aux_eq_lem_2830]; match_scalars; field_simp))
  have aux_sym_3657 : ∀ S ∈ submoduleDef_139 B, (0, 0, S) ∈ K := fun S hS =>
    (Submodule.span_le (p := K.comap (LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inr ℚ _ _))).2 (by
      rintro _ ⟨b, hb, b', hb', rfl⟩
      exact mem_of_matrix_submodule_lem_9 s2 (LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ (matrixLinearMapDef_5 ℚ).flip b') K (fun b hb i =>
        mem_of_matrix_submodule_lem_9 s2 (LinearMap.inr ℚ _ _ ∘ₗ LinearMap.inr ℚ _ _ ∘ₗ matrixLinearMapDef_5 ℚ b) K (fun b' hb' i' =>
          gen 0 (zero_mem _) 0 (zero_mem _) (aux_sym_6869 b b') (Submodule.subset_span ⟨b, hb, b', hb', rfl⟩) 1 one_ne_zero
            (by rw [smul_zero]; exact matrix_lem_54) (by rw [Matrix.zero_mul, sub_zero, smul_zero]; exact matrix_lem_54)
            (((i.up h1).aux_sym_6869 hP hn (i'.up h1)).eq hP (by omega) (by rw [Matrix.zero_mul, aux_eq_zero_lem_1765]; simp))) b' hb') b hb) hS
  intro A hA
  obtain ⟨a, ha, v, aux_sym_6589, S, hS, e⟩ := (F.mk_iff aux_sym_9805 _).1 ((of_det_lem_28 d c A).1 hA)
  have k := add_mem (add_mem (aux_sym_5336 a ha) (aux_sym_5555 v aux_sym_6589)) (aux_sym_3657 S hS)
  simp only [Prod.mk_add_mk, add_zero, zero_add] at k
  rw [hK, ← e, nonsing_inv_nonsing_inv _ d, ← mul_assoc, ← mul_assoc, mul_nonsing_inv _ d, one_mul, mul_assoc,
    mul_nonsing_inv _ d, mul_one] at k
  exact k

theorem aux_sym_2504.aux_sym_7068 (F : aux_sym_2504) (aux_sym_3490 : aux_sym_1764) (aux_sym_6905 : finrankComplexDef_5) {T : aux_sym_3628 (g + r)} (h : T ∈ aux_sym_10858 g r) {𝔲 : Sub r} (u : aux_sym_9860 𝔲) {𝔨 : Lie g}
    {B : Submodule ℚ (aux_sym_2832.aux_sym_8656 g r ℚ)} (aux_sym_9805 : AuxNs2322 𝔨 B (submoduleDef_139 B)) {ε : AuxNs196 g ℝ} (e2 : εᵀ * J (Fin g) ℝ = J (Fin g) ℝ * ε)
    (aux_sym_5336 : ∀ Y ∈ aux_sym_4713 𝔨, ε * Y = Y) (aux_sym_5555 : ∀ b ∈ aux_sym_9204 ℝ B, ε * b = b) (aux_sym_3657 : ∀ b ∈ B, aux_sym_241 0 0 b 0 ∈ aux_sym_2974 (submoduleDef_146 r) T)
    (aux_sym_7353 : ε * aux_sym_822 (aux_sym_358 T) ∈ aux_sym_4713 𝔨) (aux_sym_6589 : ε * aux_sym_4028 T ∈ aux_sym_9204 ℝ B) (aux_sym_3055 : aux_sym_9078.aux_sym_179 𝔨 (aux_sym_358 T) ⊆ aux_sym_9078.aux_sym_179 (aux_sym_9078.aux_decl_364 (aux_sym_358 T)) (aux_sym_358 T))
    (aux_sym_2416 : ∃ τ' ∈ aux_sym_9078.aux_sym_179 𝔨 (aux_sym_358 T), τ' ≠ aux_sym_358 T) : auxDef_10761 𝔲 (aux_sym_2832.mk false 𝔨 B (submoduleDef_139 B)) T := by
  have cm : ∀ Y, aux_sym_2941 Y → aux_sym_2941 (ε * Y) → Y * ε = ε * Y := fun Y a b => by
    unfold aux_sym_2941 at a b
    rw [transpose_mul] at b
    linear_combination (norm := noncomm_ring) J_squared (Fin g) ℝ * (Y * ε - ε * Y) - J (Fin g) ℝ * a * ε
      + J (Fin g) ℝ * b - J (Fin g) ℝ * Yᵀ * e2
  have aux_sym_2291 := cm _ ((F.l1 g).1 (aux_sym_358 T) h.2).2.1 (aux_lem_9645 aux_sym_3490 aux_sym_9805.1 aux_sym_7353)
  have aux_sym_9236 : ∀ Y ∈ aux_sym_4713 𝔨, Y * ε = Y := fun Y hY =>
    (cm Y (aux_lem_9645 aux_sym_3490 aux_sym_9805.1 hY) ((aux_sym_5336 Y hY).symm ▸ aux_lem_9645 aux_sym_3490 aux_sym_9805.1 hY)).trans (aux_sym_5336 Y hY)
  have m := mem_of_matrix_submodule_lem_12 (K := ℝ) (U := 𝔨.toSubmodule) aux_sym_9805.2.2.1
  have aux_sym_9307 : aux_sym_2832.aux_sym_5787 (aux_sym_2832.mk false 𝔨 B (submoduleDef_139 B)) T := ((aux_sym_6905 g r T h).2.1 _ _ _ aux_sym_9805).2.2 ⟨⟨h.2, aux_sym_9805.1, fun A hA => by
    convert aux_mem_lem_37 (fun _ a _ b => aux_sym_10238 a b) _ aux_sym_7353 _ (aux_sym_7332 hA) using 1
    linear_combination (norm := noncomm_ring) aux_sym_2291 * toR A - aux_sym_822 (aux_sym_358 T) * aux_sym_5336 _ (aux_sym_7332 hA)
      + aux_sym_9236 _ (aux_sym_7332 hA) * aux_sym_822 (aux_sym_358 T)⟩, fun b hb => ⟨by
    have := m _ aux_sym_7353 _ (aux_sym_8489 hb)
    rwa [← aux_sym_2291, Matrix.mul_assoc, aux_sym_5555 _ (aux_sym_8489 hb)] at this, by
    have e := aux_sym_5555 _ (aux_sym_8489 hb)
    have : aux_sym_6869 (ε * aux_sym_4028 T) (aux_sym_3549 ℝ b) ∈ aux_sym_9204 ℝ (submoduleDef_139 B) := mem_of_matrix_submodule_lem_21 ((matrixLinearMapDef_5 ℝ).flip (aux_sym_3549 ℝ b)) _ (fun b' hb' => by
      have := aux_sym_8489 (K := ℝ) (U := submoduleDef_139 B) (Submodule.subset_span ⟨b', hb', b, hb, rfl⟩)
      rwa [aux_sym_6869, eq_of_matrix_lem_234, aux_sym_9370, aux_sym_9370, aux_sym_9370, aux_sym_9370, aux_eq_lem_13394] at this) _ aux_sym_6589
    rwa [aux_sym_6869, transpose_mul, Matrix.mul_assoc _ εᵀ, e2, Matrix.mul_assoc (aux_sym_4028 T)ᵀ, Matrix.mul_assoc _ ε, e,
      ← Matrix.mul_assoc (aux_sym_4028 T)ᵀ, ← Matrix.mul_assoc _ ε, Matrix.mul_assoc _ _ ε, ← e2, ← Matrix.mul_assoc _ εᵀ,
      ← transpose_mul, e] at this⟩, fun a ha => by
    have := m _ (aux_sym_7332 ha) _ aux_sym_6589
    rwa [← Matrix.mul_assoc, aux_sym_9236 _ (aux_sym_7332 ha)] at this⟩
  refine ⟨aux_sym_9307, fun x hx => ⟨hx.1, aux_lem_4604 le_sup_left (aux_lem_14729 F aux_sym_3490 g r T _ _ _ aux_sym_9805 aux_sym_9307 le_rfl aux_sym_3657 aux_sym_3055 hx).2⟩, fun k => ?_⟩
  obtain ⟨τ', t1, t2⟩ := aux_sym_2416
  obtain ⟨aux_sym_2778, y2, h_step_28263, aux_sym_9215, -⟩ := (F.aux_sym_9946 g r).2.1 τ' t1.1 (aux_sym_4028 T) _ ((F.aux_sym_9946 g r).1 T h).2.1
  have := (((aux_sym_6905 g r T h).2.2.1 _ aux_sym_9307.2.1 (aux_iff_lem_2036.2 fun A hA => by
    obtain ⟨a, ha, v, aux_sym_6589, S, hS, rfl⟩ := (F.mk_iff aux_sym_9805 _).1 hA
    refine (F.mk_iff aux_sym_9805 _).2 ⟨0, zero_mem _, -v, neg_mem aux_sym_6589, -((2 : ℚ) • S), neg_mem (Submodule.smul_mem _ _ hS), ?_⟩
    rw [aux_sym_237, F.aux_lem_16282 _ _ _ _ _ _ aux_lem_26010 (aux_sym_9805.1 a ha)]
    simp [aux_sym_6869])).2.2.2 aux_sym_9307).2.1.ge ⟨aux_sym_2778, by rwa [((F.m1 g r).2.2.2 false _ _ _ aux_sym_9805).2.1, y2],
      by rw [h_step_28263, sub_self]; exact zero_mem _, by rw [aux_sym_9215, sub_self]; exact zero_mem _⟩
  have z : aux_sym_8626 (aux_sym_8744 (aux_sym_283 τ' (aux_sym_4028 T) (aux_sym_9323 T)) - aux_sym_8744 T) = 0 := mem_of_matrix_submodule_lem_21 (U := (aux_decl_215 g 𝔲).toSubmodule) (linearMapDef_41 ℂ) ⊥ (fun A hA => by
    obtain ⟨S, -, rfl⟩ := ((F.m1 g r).2.2.1 𝔲 A).1 hA
    change aux_sym_3549 ℂ (aux_sym_8626 (aux_sym_241 0 0 (0 : aux_sym_2832.aux_sym_8656 g r ℚ) S)) = 0
    rw [F.aux_eq_lem_15271, matrix_eq_zero_lem_22]) _ (k this).2
  rw [aux_eq_lem_6739, F.aux_eq_lem_12134 aux_sym_2778, F.aux_eq_lem_12134 h, y2, sub_eq_zero] at z
  exact t2 ((F.l1 g).2.1 t1.1 h.2 (Matrix.map_injective ofReal_injective z))

theorem aux_lem_7626 (F : aux_sym_2504) (aux_sym_3490 : aux_sym_1764) (aux_sym_6905 : finrankComplexDef_5) : auxDef_14249 := fun g r => by
  obtain ⟨c, hc⟩ := aux_le_lem_9453 ((Fintype.card (aux_sym_6975 g) + 2) ^ 10) (2 * 10)
  refine ⟨c, fun X 𝔲 u T h ⟨γ, N, hγ, hN, e, 𝔨, B, v₀, aux_sym_3759, e1, e2, _, bv, sk, s1, s2, aux_sym_5336, aux_sym_5555, aux_sym_7353, aux_sym_6589, aux_sym_3055, aux_sym_2416⟩ => ?_⟩
  have m := (F.aux_sym_3423 h hγ).1
  have ii := F.aux_eq_lem_4093 h hγ
  generalize aux_sym_47 γ.1 T = T₁ at aux_sym_5555 aux_sym_7353 aux_sym_6589 aux_sym_3055 aux_sym_2416 m ii
  have aux_sym_9805 : AuxNs2322 𝔨 B (submoduleDef_139 B) := ⟨sk, fun S hS => aux_lem_11128 S (Submodule.span_mono (by
      rintro _ ⟨b, -, b', -, rfl⟩; exact ((F.m1 g r).1 ℚ 0 0 0 0 0 b b' 0 0).2.2.2.1) hS),
    fun a ha => (aux_sym_5336 a ha).2, fun b hb b' hb' => Submodule.subset_span ⟨b, hb, b', hb', rfl⟩⟩
  obtain ⟨p, d, aux_sym_2105, aux_sym_8380⟩ := F.aux_sym_6713 ((N : ℚ)⁻¹ • v₀.map Int.cast) (c := 0) isSymm_zero
  obtain ⟨t1, t2, aux_sym_9222, aux_sym_8421⟩ := aux_sym_8380 T₁ m
  obtain ⟨𝔫, c1⟩ := exists_of_det_lem d (aux_sym_2832.mk false 𝔨 B (submoduleDef_139 B))
  obtain ⟨h_step_31483, c2⟩ := aux_exists_lem_379 γ⁻¹ 𝔫
  have aux_sym_10678 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 aux_sym_3759.ne'
  have un : ∀ {κ : Type} (b : Matrix (aux_sym_6975 g) κ ℚ), aux_sym_345 e * b = N • b → ((N : ℝ)⁻¹ • aux_sym_3549 ℝ (aux_sym_345 e)) * aux_sym_3549 ℝ b - aux_sym_3549 ℝ b = 0 :=
    fun b k => by
      rw [Matrix.smul_mul, ← aux_sym_9370, k, ← Nat.cast_smul_eq_nsmul ℚ, eq_of_matrix_lem_400, Rat.cast_natCast, smul_smul,
        inv_mul_cancel₀ aux_sym_10678, one_smul, sub_self]
  have aux_sym_8753 : ∀ b ∈ aux_sym_9204 ℝ B, ((N : ℝ)⁻¹ • aux_sym_3549 ℝ (aux_sym_345 e)) * b = b := fun b hb =>
    sub_eq_zero.1 (mem_of_matrix_submodule_lem_21 (aux_sym_3102 _ - LinearMap.id) ⊥ (fun b hb => un b (aux_sym_5555 b hb).1) b hb)
  have i0 := F.aux_sym_7068 aux_sym_3490 aux_sym_6905 t1 u aux_sym_9805 (ε := (N : ℝ)⁻¹ • aux_sym_3549 ℝ (aux_sym_345 e)) (by
      have := congrArg (fun M => aux_sym_3549 ℝ (aux_sym_345 M)) e2
      simp only [aux_sym_6091.G.aux_sym_2869, aux_sym_9370, show aux_sym_345 (J (Fin g) ℤ) = J (Fin g) ℚ by
        ext (i | i) (j | j) <;> simp [aux_sym_345, J, one_apply], aux_eq_lem_13394] at this
      rw [transpose_smul, smul_mul_assoc, mul_smul_comm]; exact congrArg _ this)
    (fun Y hY => sub_eq_zero.1 (mem_of_submodule_linear_map_lem_3 (aux_sym_3102 _ - LinearMap.id) ⊥ (fun b hb => un b (aux_sym_5336 b hb).1) Y hY)) aux_sym_8753
    (fun b hb => by
      rw [(F.aux_sym_4723 g r _ p).2.2.1 _ _ t1, t2, aux_sym_2105 _ _ _ aux_lem_26010]
      have := add_mem (aux_sym_5555 b hb).2 (LieSubalgebra.smul_mem _ 1 ((le_sup_right : aux_sym_2832.aux_decl_215 g _ ≤ aux_sym_2974 (submoduleDef_146 r) T₁)
        (((F.m1 g r).2.2.1 _ _).2 ⟨_, Submodule.subset_span
          ((F.m1 g r).1 ℚ 0 0 0 0 0 ((N : ℚ)⁻¹ • v₀.map Int.cast) b 0 0).2.2.2.1, rfl⟩)))
      rw [F.aux_eq_lem_4391] at this
      generalize (N : ℚ)⁻¹ • v₀.map (Int.cast : ℤ → ℚ) = b₀ at this ⊢
      simpa [show aux_sym_6869 b₀ 0 = 0 by simp [aux_sym_6869]] using this)
    (by rw [aux_sym_9222, smul_mul_assoc]; exact Submodule.smul_mem _ _ aux_sym_7353) (by
      have k := Submodule.smul_mem _ (N : ℝ)⁻¹ aux_sym_6589
      have k' := sub_eq_zero.1 (un (aux_sym_345 e) (by
        rw [← aux_sym_6091.G.aux_sym_2869, e1]; exact map_nsmul (Int.castRingHom ℚ).mapMatrix N e))
      rw [← aux_sym_8753 _ k, Matrix.mul_smul, Matrix.mul_sub, ← Matrix.mul_assoc, show toR (aux_sym_345 e) = aux_sym_3549 ℝ (aux_sym_345 e) from rfl, k',
        smul_sub, ← Matrix.smul_mul, ← Matrix.mul_smul, ← Matrix.mul_sub] at k
      rw [aux_sym_8421]
      convert k using 3
      ext; simp [aux_sym_4062]) (aux_sym_9222 ▸ aux_sym_3055) (aux_sym_9222 ▸ aux_sym_2416)
  have aux_sym_7635 := F.aux_lem_31109 (F.aux_sym_9366 (aux_lem_7420 hγ)) c2 (F.aux_lem_31109 p c1 i0)
  rw [t2, ← F.aux_sym_4863, ii] at aux_sym_7635
  have sp := F.aux_lem_31897 aux_sym_9805 (P := (Fintype.card (aux_sym_6975 g) + 2) * (N + 2) ^ 2) aux_sym_3759 (by nlinarith [Nat.zero_le (Fintype.card (aux_sym_6975 g) * (N + 2) ^ 2)])
    ((Nat.le_add_right _ 2).trans (Nat.le_mul_of_pos_right _ (by positivity)))
    (by nlinarith [Nat.zero_le (Fintype.card (aux_sym_6975 g) * (N + 2) ^ 2)])
    (aux_sym_4484.up (a := N ^ 2) ⟨v₀, aux_iff_lem_1129.1 (by exact_mod_cast bv), rfl⟩
      (by nlinarith [Nat.zero_le (Fintype.card (aux_sym_6975 g) * (N + 2) ^ 2)])) s1 s2 c1
  refine ⟨h_step_31483, aux_sym_7635.1, aux_sym_7635.2.1, aux_sym_7635.2.2, (F.aux_sym_79 (aux_lem_7420 hγ) c2).1 _ (aux_lem_27392 ⟨1, aux_sym_9937, sp.trans (Submodule.span_mono
    fun A ⟨a, Z, aux_sym_7014, aux_sym_619⟩ => ⟨a, Z, aux_sym_7014, aux_sym_619.trans (aux_sym_10022 A).symm⟩)⟩ (Nat.le_floor ?_))⟩
  rw [mul_pow, ← pow_mul]
  refine (Nat.cast_le.2 (hc N)).trans ?_
  push_cast
  exact pow_le_pow_left₀ (by positivity) (by linarith) c

end aux_sym_2832.aux_sym_7288.G
