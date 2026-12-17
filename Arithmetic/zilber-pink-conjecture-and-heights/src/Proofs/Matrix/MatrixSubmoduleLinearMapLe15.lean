import Proofs.Matrix.MatrixDetSubmodule62
set_option autoImplicit false
noncomputable section
namespace aux_sym_2832.aux_sym_7288.G
open Matrix Complex aux_sym_9078 Filter Topology
open aux_sym_9078.aux_sym_5475 (aux_sym_2041 auxDef_13176)
open aux_sym_9078.aux_sym_6091 (aux_sym_5701 aux_sym_4569 AuxStruct302 auxDef_6169 aux_decl_677 aux_sym_7674 submoduleDef_133 aux_sym_4596 auxDef_6215 aux_sym_192 aux_sym_907 AuxNs457)
open aux_sym_9078.aux_sym_6091.G hiding aux_decl_215 aux_sym_216
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem aux_sym_2504.aux_sym_5325 (F : aux_sym_2504) (aux_sym_6905 : finrankComplexDef_5) (ms : aux_sym_4898) (g r : ℕ) {c : ℝ} (hc : 0 < c) : ∃ e : ℕ, ∀ (𝔮 : Lie (g + r)) a N,
    auxDef_12497 c a → aux_sym_2832.aux_sym_7570 𝔮 a → aux_sym_1601 𝔮 N → ∃ (q : ℕ) (v₀ : aux_sym_2832.aux_sym_8656 g r ℤ) (𝔥 : Lie g) (B : Submodule ℚ (aux_sym_2832.aux_sym_8656 g r ℚ)), 0 < q ∧
      q ≤ (N + 2) ^ e ∧ aux_sym_5701 ((N + 2) ^ e : ℕ) v₀ ∧ AuxNs4273 𝔥.toSubmodule ((N + 2) ^ e) ∧ AuxNs4273 B ((N + 2) ^ e) ∧
      (∀ A ∈ 𝔥, ∀ b ∈ B, A * b ∈ B) ∧ (∀ A ∈ 𝔥, ∃ A' ∈ 𝔮, aux_sym_8626 A' = A) ∧ (∀ b ∈ B, ∃ S, aux_sym_241 0 0 b S ∈ 𝔮) ∧
      ∀ T, aux_sym_2832.aux_sym_7570 𝔮 T → aux_sym_9078.aux_sym_7570 𝔥 (aux_sym_358 T) ∧ aux_sym_4028 T - aux_sym_3549 ℝ ((q : ℚ)⁻¹ • v₀.map Int.cast) ∈ aux_sym_9204 ℝ B := by
  obtain ⟨e, ms⟩ := ms g r c hc
  refine ⟨e, fun 𝔮 a N red ad sz => ?_⟩
  obtain ⟨q, v₀, s₀, 𝔩, aux_sym_1323, aux_sym_1492, s1, v1, -, aux_sym_4629, aux_sym_3055, aux_sym_2416, h_step_50053, p1', -⟩ := ms 𝔮 a N red (F.aux_sym_9307 ad) sz
  obtain ⟨p, d, aux_sym_2105, aux_sym_8380⟩ := F.aux_sym_6713 ((q : ℚ)⁻¹ • v₀.map Int.cast) ((s1.map (Int.cast : ℤ → ℚ)).smul (q : ℚ)⁻¹)
  have tr := fun T (h : aux_sym_2832.aux_sym_7570 𝔮 T) => (((F.aux_sym_4723 g r _ (F.aux_sym_4723 g r _ p).1).2.2.2 _ _ (of_det_lem_28 d aux_sym_4629)).2.2 T h.1).2.1 h
  obtain ⟨aux_sym_9805, le, eq, -⟩ := (aux_sym_6905 g r a ad.1).2.2.1 𝔩 (tr a ad).2.1 aux_sym_3055
  have mem : ∀ A ∈ aux_decl_421 𝔩, ∀ v ∈ aux_decl_233 𝔩, _ ∈ 𝔮 := fun A hA v aux_sym_6589 => aux_sym_2105 A v 0 (aux_sym_9805.1 A hA) ▸
    (aux_sym_4629 _).1 (le ((((F.m1 g r).2.2.2 false _ _ _ aux_sym_9805).1 _).2 ⟨0, fun _ => rfl, A, hA, v, aux_sym_6589, 0, zero_mem _, rfl⟩))
  refine ⟨q, v₀, _, _, aux_sym_1323, aux_sym_1492, aux_iff_lem_1129.2 (by exact_mod_cast v1), h_step_50053, p1', aux_sym_9805.2.2.1,
    fun A hA => ⟨_, mem A hA 0 (zero_mem _), F.aux_eq_lem_15271 _ _ _ _⟩, fun b hb => ?_, fun T h => ?_⟩
  · have := mem 0 (zero_mem _) b hb
    rw [Matrix.zero_mul, sub_zero] at this
    exact ⟨_, this⟩
  · obtain ⟨t1, -, aux_sym_9222, aux_sym_8421⟩ := aux_sym_8380 T h.1
    have := ((aux_sym_6905 g r _ t1).2.1 _ _ _ aux_sym_9805).1.1 ((congrArg (aux_sym_2832.aux_sym_7570 · _) (eq (aux_sym_2416 ad))).mp (tr T h))
    rw [aux_sym_9222, aux_sym_8421] at this
    exact ⟨this.1, this.2.1⟩

theorem aux_lem_14664 {T : aux_sym_3628 (g + r)} {𝔥 𝔨 : Lie g} {B : Submodule ℚ (aux_sym_2832.aux_sym_8656 g r ℚ)} {ε : AuxNs196 g ℚ} {e : AuxNs196 g ℤ}
    {v₀ : aux_sym_2832.aux_sym_8656 g r ℤ} {q q₁ K : ℕ} (q0 : 0 < q) (aux_sym_1323 : 0 < q₁) (K0 : 0 < K) (be : aux_sym_5701 K e) (bv : aux_sym_5701 K v₀)
    (he : aux_sym_345 e = (q₁ : ℚ) • ε) (s1 : AuxNs4273 𝔥.toSubmodule K) (s2 : AuxNs4273 B K) (e1 : ε * ε = ε)
    (e2 : εᵀ * J (Fin g) ℚ = J (Fin g) ℚ * ε) (aux_sym_7858 : ∀ A ∈ 𝔥, A * ε = ε * A) (hb : ∀ A ∈ 𝔥, ∀ b ∈ B, A * b ∈ B)
    (hk : 𝔨.toSubmodule = 𝔥.toSubmodule.map (aux_sym_3102 ε)) (sk : auxDef_7669 𝔨) (aux_sym_2756 : ∀ b ∈ B, aux_sym_241 0 0 (ε * b) 0 ∈ aux_sym_2974 (submoduleDef_146 r) T)
    (aux_sym_7353 : aux_sym_3549 ℝ ε * aux_sym_822 (aux_sym_358 T) ∈ aux_sym_4713 𝔨) (aux_sym_6589 : aux_sym_4028 T - aux_sym_3549 ℝ ((q : ℚ)⁻¹ • v₀.map Int.cast) ∈ aux_sym_9204 ℝ B)
    (aux_sym_3055 : aux_sym_9078.aux_sym_179 𝔨 (aux_sym_358 T) ⊆ aux_sym_9078.aux_sym_179 (aux_sym_9078.aux_decl_364 (aux_sym_358 T)) (aux_sym_358 T)) (aux_sym_2416 : ∃ τ' ∈ aux_sym_9078.aux_sym_179 𝔨 (aux_sym_358 T), τ' ≠ aux_sym_358 T) :
    AuxNs200 (q₁ * q * ((Fintype.card (aux_sym_6975 g) + 1) * (K * K))) T := by
  have aux_sym_5336 : Fintype.card (aux_sym_6975 g) * (K * K) ≤ (Fintype.card (aux_sym_6975 g) + 1) * (K * K) := by gcongr; omega
  have aux_sym_5555 : K ≤ (Fintype.card (aux_sym_6975 g) + 1) * (K * K) := by nlinarith [Nat.le_mul_self K]
  generalize (Fintype.card (aux_sym_6975 g) + 1) * (K * K) = Q at *
  have aux_sym_9284 : 0 < Q := by omega
  have aux_sym_3657 : Q ≤ q₁ * q * Q := Nat.le_mul_of_pos_left _ (by positivity)
  have aux_sym_9236 : q * Q ≤ q₁ * q * Q := by rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ aux_sym_1323
  have bs : ∀ {m n : Type} (c L : ℕ) (x : Matrix m n ℤ), aux_sym_5701 L x → c ≤ q₁ * q * Q → L ≤ q₁ * q * Q →
      aux_sym_5701 (((q₁ * q * Q : ℕ) : ℝ) ^ 2) ((c : ℤ) • x) := fun c L x h a b i j => by
    rw [Matrix.smul_apply, smul_eq_mul, norm_mul, Int.norm_natCast, pow_two]
    exact mul_le_mul (by exact_mod_cast a) ((h i j).trans (by exact_mod_cast b)) (norm_nonneg _) (by positivity)
  have mp : ∀ {m n : Type} (c : ℕ) (x : Matrix m n ℤ), ((c : ℤ) • x).map (Int.cast : ℤ → ℚ) = (c : ℚ) • x.map Int.cast :=
    fun c x => by ext; simp
  have hE : aux_sym_345 (((q * Q : ℕ) : ℤ) • e) = ((q₁ * q * Q : ℕ) : ℚ) • ε := by
    rw [aux_sym_345, mp, show e.map _ = _ from he, smul_smul]; congr 1; push_cast; ring
  have hV : (((Q : ℕ) : ℤ) • (e * v₀)).map (Int.cast : ℤ → ℚ) =
      ((q₁ * q * Q : ℕ) : ℚ) • (ε * ((q : ℚ)⁻¹ • v₀.map (Int.cast : ℤ → ℚ) : aux_sym_2832.aux_sym_8656 g r ℚ) : aux_sym_2832.aux_sym_8656 g r ℚ) := by
    rw [mp, show (e * v₀).map (Int.cast : ℤ → ℚ) = aux_sym_345 e * v₀.map (Int.cast : ℤ → ℚ) from Matrix.map_mul (f := Int.castRingHom ℚ),
      he, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul]
    congr 1; push_cast; field_simp
  have aux_sym_8407 := bs (q * Q) K e be aux_sym_9236 (aux_sym_5555.trans aux_sym_3657)
  have aux_sym_6691 := bs Q Q (e * v₀) (aux_lem_804 (aux_lem_9406 be bv) (by exact_mod_cast aux_sym_5336)) aux_sym_3657 aux_sym_3657
  have t1 := aux_lem_7145 aux_sym_1323 he be s1 (aux_sym_5336.trans aux_sym_3657)
  have t2 := aux_lem_7145 aux_sym_1323 he be s2 (aux_sym_5336.trans aux_sym_3657)
  have aux_sym_3759 : 0 < q₁ * q * Q := by positivity
  generalize ((q * Q : ℕ) : ℤ) • e = E at *
  generalize ((Q : ℕ) : ℤ) • (e * v₀) = V at *
  generalize q₁ * q * Q = N at *
  have inj : Function.Injective (aux_sym_345 (g := g)) := Matrix.map_injective Int.cast_injective
  have aux_sym_5952 : aux_sym_345 (J (Fin g) ℤ) = J (Fin g) ℚ := by ext (i | i) (j | j) <;> simp [aux_sym_345, J, one_apply]
  have hR : toR (aux_sym_345 E) = (N : ℝ) • aux_sym_3549 ℝ ε := by rw [hE]; exact (eq_of_matrix_lem_400 _ _).trans (by rw [Rat.cast_natCast])
  refine ⟨E, 𝔨, B.map (aux_sym_3102 ε), V, aux_sym_3759, inj ?_, inj ?_, aux_sym_8407, aux_sym_6691, sk, hk ▸ t1, t2, fun A hA => ?_, ?_, ?_, ?_, aux_sym_3055, aux_sym_2416⟩
  · rw [aux_sym_6091.G.aux_sym_2869, ← Nat.cast_smul_eq_nsmul ℤ, show aux_sym_345 ((N : ℤ) • E) = (N : ℚ) • aux_sym_345 E from mp N E, hE,
      smul_mul_assoc, mul_smul_comm, e1]
  · rw [aux_sym_6091.G.aux_sym_2869, aux_sym_6091.G.aux_sym_2869, show aux_sym_345 Eᵀ = (aux_sym_345 E)ᵀ from rfl, hE, aux_sym_5952, transpose_smul, smul_mul_assoc,
      mul_smul_comm, e2]
  · obtain ⟨A, hA', rfl⟩ := hk.le hA
    refine ⟨?_, ?_⟩
    · change _ * (ε * A) = N • (ε * A)
      rw [hE, smul_mul_assoc, ← mul_assoc, e1, Nat.cast_smul_eq_nsmul]
    · rintro _ ⟨b, h, rfl⟩
      refine ⟨_, hb A hA' b h, ?_⟩
      change ε * (A * b) = ε * A * (ε * b)
      rw [← Matrix.mul_assoc (ε * A), mul_assoc ε, aux_sym_7858 A hA', ← mul_assoc, e1, Matrix.mul_assoc]
  · rintro _ ⟨b, h, rfl⟩
    refine ⟨?_, aux_sym_2756 b h⟩
    change aux_sym_345 E * (ε * b) = N • (ε * b)
    rw [hE, Matrix.smul_mul, ← Matrix.mul_assoc, e1, Nat.cast_smul_eq_nsmul]
  · rw [hR, smul_mul_assoc]; exact Submodule.smul_mem _ _ aux_sym_7353
  · rw [hR, show V.map (Int.cast : ℤ → ℝ) = aux_sym_3549 ℝ (V.map Int.cast) by ext; simp, hV, eq_of_matrix_lem_400, aux_sym_9370, Rat.cast_natCast,
      Matrix.smul_mul, ← smul_sub, ← Matrix.mul_sub]
    refine Submodule.smul_mem _ _ (mem_of_matrix_submodule_lem_21 (aux_sym_3102 (aux_sym_3549 ℝ ε)) _ (fun b h => ?_) _ aux_sym_6589)
    change aux_sym_3549 ℝ ε * aux_sym_3549 ℝ b ∈ _
    rw [← aux_sym_9370]; exact aux_sym_8489 ⟨b, h, rfl⟩
theorem of_matrix_submodule_lem_12 {m n : Type} {U : Submodule ℚ (Matrix m n ℚ)} {N N' : ℕ} (h : AuxNs4273 U N) (hN : N ≤ N') : AuxNs4273 U N' :=
  h.trans (Submodule.span_mono fun _ ⟨x, B, y, z⟩ => ⟨x, B, fun i j => (y i j).trans (by exact_mod_cast hN), z⟩)
theorem aux_sym_6826 (N a b : ℕ) : ((N + 2) ^ a + 2) ^ b ≤ (N + 2) ^ ((a + 2) * b) := by
  rw [pow_mul, pow_add]
  have : 1 ≤ (N + 2) ^ a := Nat.one_le_pow _ _ (by omega)
  have h : 2 ^ 2 ≤ (N + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  exact Nat.pow_le_pow_left (by nlinarith) _

theorem aux_ne_zero_lem_1149 (F : aux_sym_2504) (aux_sym_3490 : aux_sym_1764) (aux_sym_10256 : aux_sym_3740) (aux_sym_5791 : aux_sym_10759) (aux_sym_6905 : finrankComplexDef_5) (ms : aux_sym_4898) (aux_sym_3029 : traceSubmoduleComplexDef) (aux_sym_9096 : submoduleSumDef_6) (g r : ℕ) {c₀ : ℝ}
    (hc : 0 < c₀) : ∃ c : ℕ, ∀ (G : Type) [Group G] (ρ : Bool → G →* aux_sym_5458 (g + r)) π 𝒯 (R : G) (N : ℕ), ComplexSumStruct ρ π 𝒯 →
    (aux_sym_2041 ℚ (ρ true R) - 1) * (aux_sym_2041 ℚ (ρ true R) - 1) = 0 → aux_sym_2941 (aux_sym_2041 ℚ (ρ true R) - 1) → aux_sym_8626 (aux_sym_2041 ℚ (ρ true R) - 1) ≠ 0 →
    ∀ a ∈ 𝒯, (∀ j, auxDef_12497 c₀ (a j)) → aux_sym_1601 (aux_sym_10014 ⊥ (aux_sym_151 a)) N → (∀ T ∈ 𝒯, aux_sym_2832.aux_sym_7570 (aux_sym_10014 ⊥ (aux_sym_151 a)) (aux_sym_151 T)) → ∀ s ∈ 𝒯,
    (∀ γ, aux_sym_2041 ℚ (ρ true (γ * R * γ⁻¹)) - 1 ∈ aux_sym_10014 (submoduleDef_146 r) (s true)) → ∃ N' ≤ (N + 2) ^ c, AuxNs200 N' (s true) := by
  obtain ⟨c₁, aux_sym_3763⟩ := F.aux_sym_3763 aux_sym_3029 g r hc
  obtain ⟨c₂, aux_sym_5325⟩ := F.aux_sym_5325 aux_sym_6905 ms g r hc
  obtain ⟨c₃, h_step_40615⟩ := aux_le_lem_7057 F.l1 aux_sym_9096 g
  obtain ⟨c₄, aux_sym_10535⟩ := aux_le_lem_9453 (Fintype.card (aux_sym_6975 g) + 1) (((c₁ + 2) * c₂ + 2) * (c₃ + 1) * 4)
  refine ⟨c₄, fun G _ ρ π 𝒯 R N D r1 r2 aux_sym_1252 a ha red sz ad s hs nu => ?_⟩
  have m := D.mem
  obtain ⟨𝔮, aux_sym_7014, aux_sym_619, aux_sym_2634, aux_sym_6603⟩ := aux_sym_3763 a N red sz
  have aux_sym_6480 : ∀ T ∈ 𝒯, aux_sym_2832.aux_sym_7570 𝔮 (T true) := fun T h =>
    ⟨m T h _, fun A hA => (aux_lem_25848.1 (aux_sym_2634 hA)).2, aux_lem_4604 aux_sym_619 (aux_sym_6603 T (m T h) (ad T h))⟩
  obtain ⟨q, v₀, 𝔥, B, q0, aux_sym_1323, bv, s1, s2, hb, h1, h2, h3⟩ := aux_sym_5325 𝔮 _ _ (red true) (aux_sym_6480 a ha) aux_sym_7014
  have aux_sym_5420 : ∀ γ δ, auxDef_13176 ℚ (ρ true γ) (aux_sym_2041 ℚ (ρ true δ) - 1) = aux_sym_2041 ℚ (ρ true (γ * δ * γ⁻¹)) - 1 := fun γ δ => by
    rw [aux_eq_lem_6241, map_mul, map_mul, map_inv]
  have aux_sym_2030 : ∀ δ, aux_sym_8626 (aux_sym_2041 ℚ (ρ true δ) - 1) = aux_sym_2041 ℚ (π true δ) - 1 := fun δ => by
    rw [aux_eq_lem_6739, aux_eq_lem_10130, aux_sym_2041, aux_sym_2041, (D.aux_sym_5410 true δ).2]; rfl
  have aux_sym_8905 : ∀ γ, aux_sym_7290 0 (aux_sym_2041 ℚ (ρ true (γ * R * γ⁻¹)) - 1) := fun γ => aux_sym_5420 γ R ▸ aux_sym_7290.aux_sym_7833
    ⟨r2, by rw [sub_mul, aux_eq_lem_14449 (D.aux_sym_5410 true R).1]; simp⟩ (D.aux_sym_5410 true γ).1
  have aux_sym_9368 : ∀ γ, (aux_sym_2041 ℚ (π true (γ * R * γ⁻¹)) - 1) * (aux_sym_2041 ℚ (π true (γ * R * γ⁻¹)) - 1) = 0 := fun γ => by
    rw [← aux_sym_2030, ← aux_eq_lem_16476 (aux_sym_8905 γ) (aux_sym_8905 γ), ← aux_sym_5420, ← aux_eq_lem_8543, r1, aux_eq_zero_lem_2173]; rfl
  have h_step_3677 : ∀ γ, (aux_sym_2041 ℝ (π true (γ * R * γ⁻¹)) - 1) * (aux_sym_2041 ℝ (π true (γ * R * γ⁻¹)) - 1) = 0 := fun γ => by
    rw [← aux_eq_lem_9669, ← aux_sym_9370, aux_sym_9368, matrix_eq_zero_lem_22]
  have xs : ∀ γ, aux_sym_2941 (aux_sym_2041 ℚ (π true (γ * R * γ⁻¹)) - 1) := fun γ => by
    obtain ⟨_, _, h, -⟩ := F.aux_lem_3344 (aux_sym_8905 γ)
    rwa [aux_sym_2030] at h
  obtain ⟨𝒰, u1, aux_sym_8753⟩ := submodule_mem_lem_22 D.pure R aux_sym_9368 xs
  have aux_sym_9735 : ∀ T ∈ 𝒯, aux_sym_822 (aux_sym_358 (T true)) ∈ aux_sym_4713 (aux_sym_9078.aux_decl_364 (aux_sym_358 (a true))) := fun T h =>
    mem_of_complex_lem_198 (aux_lem_4604 (le_sup_left.trans (F.aux_le_lem_4968 aux_sym_3490 (m a ha _) aux_lem_21913)) (aux_sym_6603 T (m T h) (ad T h))) (F.aux_eq_lem_12134 (m T h _))
  have ja : ∀ δ, auxDef_13176 ℝ (π true δ) (aux_sym_822 (aux_sym_358 (a true))) ∈ aux_sym_4713 (aux_sym_9078.aux_decl_364 (aux_sym_358 (a true))) := fun δ => by
    have := aux_sym_9735 _ (D.aux_sym_472 δ a ha)
    rwa [F.aux_eq_lem_10667 (m a ha _) (D.aux_sym_5410 true δ).1 (D.aux_sym_5410 true δ).2, (aux_eq_lem_16387 F.aux_sym_1247 _ (τ := aux_sym_358 _) (m a ha _).2).2] at this
  have aux_sym_2268 : aux_sym_9078.aux_sym_5787 𝒰 (aux_sym_358 (a true)) := aux_sym_8753 _ ⟨a, ha, rfl⟩
  have aux_sym_1793 : aux_sym_9078.aux_sym_5787 𝒰 (aux_sym_358 (s true)) := aux_sym_8753 _ ⟨s, hs, rfl⟩
  obtain ⟨ε, 𝔨, E, aux_sym_5336, aux_sym_5555, aux_sym_7858, aux_sym_755, hk, sk, aux_sym_7353, aux_sym_3055⟩ := aux_sym_1766 F.l1 aux_sym_3490 aux_sym_10256 aux_sym_5791 u1 (by rintro _ ⟨γ, rfl⟩; exact aux_sym_9368 γ) aux_sym_2268 aux_sym_1793
    (by rintro _ ⟨γ, rfl⟩
        refine aux_sym_2804 aux_sym_3490 aux_sym_2268.1 (aux_sym_5236 ?_)
        rw [aux_eq_lem_9669, (aux_sym_8482 (h_step_3677 γ) _).1, ← map_inv]; exact sub_mem (ja _) (ja _))
    (by rintro _ ⟨γ, rfl⟩; have := F.aux_mem_lem_2246 aux_sym_3490 (m s hs _) aux_lem_11128 (nu γ); rwa [aux_sym_2030] at this) (aux_sym_9735 s hs) (h3 _ (aux_sym_6480 a ha)).1
    fun A hA => by obtain ⟨A', x, rfl⟩ := h1 A hA; exact F.aux_mem_lem_2246 aux_sym_3490 (m a ha _) aux_lem_21913 (aux_sym_2634 x)
  obtain ⟨q₁, e, p0, p1, be, he⟩ := h_step_40615 𝔥 _ _ ε (h3 _ (aux_sym_6480 a ha)).1 (of_matrix_submodule_lem_12 s1 (aux_sym_6826 N c₁ c₂)) E.idem E.adj aux_sym_7858 aux_sym_755
  have K1 := aux_sym_6826 N ((c₁ + 2) * c₂) (c₃ + 1)
  have K2 := (Nat.pow_le_pow_right (n := (N + 2) ^ ((c₁ + 2) * c₂) + 2) (by omega) (Nat.le_succ c₃)).trans K1
  have aux_sym_5953 := (aux_sym_6826 N c₁ c₂).trans ((Nat.le_add_right _ 2).trans ((Nat.le_self_pow (Nat.succ_ne_zero c₃) _).trans K1))
  have aux_sym_10644 := aux_sym_10535 N
  rw [pow_mul] at aux_sym_10644
  have K0 : 0 < (N + 2) ^ (((c₁ + 2) * c₂ + 2) * (c₃ + 1)) := by positivity
  generalize (N + 2) ^ (((c₁ + 2) * c₂ + 2) * (c₃ + 1)) = K at K1 K2 aux_sym_5953 aux_sym_10644 K0
  refine ⟨_, le_trans ?_ aux_sym_10644, aux_lem_14664 q0 p0 K0 (aux_lem_804 be (Nat.cast_le.2 K2)) (aux_lem_804 bv (Nat.cast_le.2 aux_sym_5953)) he
    (of_matrix_submodule_lem_12 s1 aux_sym_5953) (of_matrix_submodule_lem_12 s2 aux_sym_5953) E.idem E.adj aux_sym_7858 hb hk sk (fun b h => ?_) aux_sym_7353 (h3 _ (aux_sym_6480 s hs)).2 aux_sym_3055 ?_⟩
  · exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul (p1.trans K2) (aux_sym_1323.trans aux_sym_5953))).trans_eq (by ring)
  · obtain ⟨b₁, aux_sym_2778, y2⟩ := aux_decl_456 F.l1 aux_sym_2268 (fun x hx => hb x (aux_sym_5336 hx))
      (fun w hw => mem_of_matrix_submodule_lem_12 (U := 𝔥.toSubmodule) hb _ (h3 _ (aux_sym_6480 a ha)).1.2.2 _ (aux_sym_8489 hw)) b h
    have h_step_28263 := E.kill _ (aux_sym_3549 ℝ (b - b₁)) fun x hx => by rw [← aux_sym_9370, y2 x hx, matrix_eq_zero_lem_22]
    have aux_sym_9215 : aux_sym_3549 ℝ ε * aux_sym_3549 ℝ b₁ - aux_sym_3549 ℝ b₁ = 0 := submodule_mem_of_matrix_linear_map_lem (aux_sym_3102 (aux_sym_3549 ℝ ε) - LinearMap.id) ⊥ (by
      rintro _ ⟨x, hx, w, -, rfl⟩
      change aux_sym_3549 ℝ ε * aux_sym_3549 ℝ (x * w) - aux_sym_3549 ℝ (x * w) = 0
      rw [aux_sym_9370, ← Matrix.mul_assoc, E.unit (aux_sym_3549 ℝ x) (aux_sym_7332 hx), sub_self]) b₁ aux_sym_2778
    rw [eq_of_matrix_lem_234, Matrix.mul_sub, sub_eq_zero.1 aux_sym_9215, ← aux_sym_9370, sub_eq_zero] at h_step_28263
    rw [aux_lem_11776 h_step_28263]
    have z0 : aux_sym_241 0 0 (0 : aux_sym_2832.aux_sym_8656 g r ℚ) 0 = 0 := by simpa using (F.aux_eq_lem_4391 (-1) 0 0 (0 : aux_sym_2832.aux_sym_8656 g r ℚ) 0 0 0).symm
    let f : aux_sym_2832.aux_sym_8656 g r ℚ →ₗ[ℚ] AuxNs196 (g + r) ℚ := ⟨⟨fun v => aux_sym_241 0 0 v 0, fun v v' => by
      simpa using (F.aux_eq_lem_4391 1 0 0 v v' 0 0).symm⟩, fun t v => by simpa [z0] using (F.aux_eq_lem_4391 t 0 0 0 v 0 0).symm⟩
    refine (Submodule.span_le (p := (aux_sym_2974 (submoduleDef_146 r) (s true)).toSubmodule.comap f)).2 ?_ aux_sym_2778
    rintro _ ⟨x, hx, w, hw, rfl⟩
    refine (Submodule.span_le (p := (aux_sym_2974 (submoduleDef_146 r) (s true)).toSubmodule.comap (f ∘ₗ aux_sym_6506 w))).2 ?_ (u1.le hx)
    rintro _ ⟨γ, rfl⟩
    obtain ⟨S, t1⟩ := h2 w hw
    obtain ⟨S', t2⟩ := F.aux_mem_lem_1561 (m a ha _) (aux_sym_2634 t1)
    have aux_sym_6833 := aux_lem_22895 F D aux_lem_11128 hs a ha
    have aux_sym_9222 := neg_mem (aux_iff_lem_2036.1 (sup_le ((F.aux_iff_lem_1782 aux_sym_6833.1 aux_sym_6833.2.1).1 aux_sym_6833) (aux_le_lem_1857 _) t2) _ fun δ => by
      rw [aux_sym_5420 δ (γ * R * γ⁻¹), show δ * (γ * R * γ⁻¹) * δ⁻¹ = δ * γ * R * (δ * γ)⁻¹ by group]; exact nu _) 1
    obtain ⟨v, S'', -, -, aux_sym_8421⟩ := F.aux_lem_3344 (aux_sym_8905 γ)
    rw [map_one, aux_sym_10022, neg_sub, aux_sym_8421, aux_sym_2030, F.aux_lem_16282 _ _ _ _ _ _ (xs γ) aux_lem_26010] at aux_sym_9222
    simp only [mul_zero, zero_mul, sub_zero, Matrix.zero_mul, zero_smul, add_zero, neg_zero] at aux_sym_9222
    obtain ⟨_, aux_sym_9739⟩ := F.aux_mem_lem_1561 (m s hs _) aux_sym_9222
    exact F.aux_mem_lem_1593 (m s hs _) aux_sym_9739
  · obtain ⟨aux_sym_2778, y2⟩ := aux_eq_lem_16387 F.aux_sym_1247 (π true (1 * R * 1⁻¹)) aux_sym_1793.1
    have h_step_28263 : aux_sym_2041 ℝ (π true (1 * R * 1⁻¹)) - 1 ∈ aux_sym_4713 𝒰 := aux_eq_lem_9669 (K := ℝ) _ ▸ aux_sym_7332 (u1.ge (Submodule.subset_span ⟨1, rfl⟩))
    have aux_sym_9215 := neg_mem (aux_mem_lem_1350 aux_sym_1793.2.2 _ h_step_28263)
    rw [neg_sub] at aux_sym_9215
    refine ⟨_, ⟨aux_sym_2778, aux_sym_7129 aux_sym_5555 (aux_sym_5236 ?_)⟩, fun h => aux_sym_1252 ?_⟩
    · rw [y2, (aux_sym_8482 (h_step_3677 1) _).2]
      exact add_mem (nsmul_mem aux_sym_9215 2) (aux_mem_lem_37 (fun _ a _ b => aux_sym_10238 a b) _ h_step_28263 _ aux_sym_9215)
    · rw [h, auxDef_13176] at y2
      have h_step_20990 := (trace_eq_zero_lem_6 F.l1 aux_sym_1793.1 (z := aux_sym_2041 ℝ (π true (1 * R * 1⁻¹)) - 1) (by
        have i := aux_eq_lem_7315 (R := ℝ) (π true (1 * R * 1⁻¹))
        generalize aux_sym_2041 ℝ (π true (1 * R * 1⁻¹))⁻¹ = t' at y2 i
        generalize aux_sym_2041 ℝ (π true (1 * R * 1⁻¹)) = t at y2 i
        linear_combination (norm := noncomm_ring) -(y2 * t) - t * aux_sym_822 (aux_sym_358 (s true)) * i)).2 (by
          rw [eq_neg_of_add_eq_zero_left (aux_lem_9645 aux_sym_3490 aux_sym_1793.2.1 h_step_28263), neg_mul, mul_assoc (J (Fin g) ℝ), h_step_3677]; simp)
      rw [← aux_eq_lem_9669, ← matrix_eq_zero_lem_22] at h_step_20990
      rw [aux_sym_2030]; simpa using aux_lem_11776 h_step_20990

theorem aux_lem_3183 (F : aux_sym_2504) (aux_sym_3490 : aux_sym_1764) (aux_sym_10256 : aux_sym_3740) (aux_sym_5791 : aux_sym_10759) (red : auxDef_12687) (aux_sym_6905 : finrankComplexDef_5) (ms : aux_sym_4898) (aux_sym_3029 : traceSubmoduleComplexDef) (aux_sym_9096 : submoduleSumDef_6) : auxDef_8396 :=
  fun g r => by
  obtain ⟨c₀, hc, red⟩ := red g
  obtain ⟨c, e0⟩ := aux_ne_zero_lem_1149 F aux_sym_3490 aux_sym_10256 aux_sym_5791 aux_sym_6905 ms aux_sym_3029 aux_sym_9096 g r hc
  refine ⟨c, fun G _ ρ π 𝒯 R N D r1 r2 aux_sym_1252 a ha sz ad s hs nu => ?_⟩
  choose α hα hr using fun j => (F.aux_sym_9946 g r).2.2.2.2.2.2 c₀ red (a j) (D.mem a ha j)
  obtain ⟨π', D'⟩ := F.aux_lem_9394 D hα
  obtain ⟨δ, d1, -, -, aux_sym_5663⟩ := F.aux_sym_3228 hα
  have c := F.aux_lem_32856 (𝔲 := ⊥) (F.aux_eq_lem_12623 (D.mem a ha)).1 d1
  rw [aux_sym_5663 a (D.mem a ha)] at c
  have e : ∀ x : aux_sym_5458 (g + r), aux_sym_345 (x.1 - 1) = aux_sym_2041 ℚ x - 1 := fun x => by
    have := map_sub (Int.castRingHom ℚ).mapMatrix x.1 1
    rw [map_one] at this; exact this
  have aux_sym_8905 : aux_sym_7290 0 (aux_sym_2041 ℚ (ρ true R) - 1) := ⟨by
    have h := congrArg (Int.castRingHom ℚ).mapMatrix r2
    rw [map_add, map_mul, map_mul, map_zero, show (Int.castRingHom ℚ).mapMatrix (J _ ℤ) = J _ ℚ by
      ext (i | i) (j | j) <;> simp [J, one_apply]] at h
    rw [← e]; exact h, by rw [sub_mul, aux_eq_lem_14449 (D.aux_sym_5410 true R).1]; simp⟩
  obtain ⟨N', n1, aux_sym_6544⟩ := e0 G _ π' _ R N D' (by
      rw [aux_eq_lem_8186, ← aux_eq_lem_6241, ← aux_eq_lem_8543, ← e, ← aux_sym_6091.G.aux_sym_2869, r1, show aux_sym_345 0 = 0 from Matrix.map_zero _ Int.cast_zero,
        aux_eq_zero_lem_2173]) (by rw [aux_eq_lem_8186, ← aux_eq_lem_6241]; exact aux_lem_31153 _ _ aux_sym_8905.1) (fun h => aux_sym_1252 (by
      obtain ⟨α₀, e0⟩ := F.aux_eq_lem_10512 (hα true)
      rw [aux_eq_lem_8186, ← aux_eq_lem_6241, aux_eq_lem_3118 aux_sym_8905 (hα true) e0] at h
      have := congrArg (auxDef_13176 ℚ α₀⁻¹) h
      rw [aux_eq_lem_3584, aux_eq_zero_lem_2173, ← e] at this
      rw [← sub_eq_zero, ← aux_eq_lem_10130 (r := r)]
      ext i j
      exact Int.cast_eq_zero.1 (congrFun (congrFun this i) j))) _ ⟨a, ha, rfl⟩ hr ((F.aux_sym_79 d1 c).1 _ sz)
    (by rintro _ ⟨P, hP, rfl⟩; exact (congrArg (aux_sym_2832.aux_sym_7570 _) (aux_sym_5663 P (D.mem P hP))).mp (((F.aux_sym_79 d1 c).2 _).2 (ad P hP)))
    _ ⟨s, hs, rfl⟩ fun γ => by
      rw [aux_eq_lem_8186, ← aux_eq_lem_6241]
      refine (aux_iff_lem_2104 (F.aux_lem_32856 (D.mem s hs true) (hα true)) _).1 (F.aux_mem_lem_2343 (D.mem s hs true) aux_lem_11128
        (aux_iff_lem_698.2 ⟨0, ?_⟩) (e _ ▸ nu γ))
      rw [map_mul, map_mul, map_inv, ← aux_eq_lem_6241]; exact aux_sym_8905.aux_sym_7833 (D.aux_sym_5410 true γ).1
  exact ⟨α true, N', hα true, by exact_mod_cast n1, aux_sym_6544⟩

end aux_sym_2832.aux_sym_7288.G
