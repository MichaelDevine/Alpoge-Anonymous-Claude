import Proofs.IntermediateField.IntermediateFieldNumberFieldTraceIff
import Proofs.Matrix.MatrixDetSubmoduleLe6
import Proofs.NumberField.NumberFieldMatrixFinrank6
import Proofs.NumberField.NumberFieldPlacePolyEq4
import Proofs.NumberField.NumberFieldFinrankRingHom5
import Proofs.NumberField.NumberFieldPlacePadicLe
import Proofs.Measure.MeasureIntermediateFieldNumberFieldLe3

namespace AuxNs4304

open AuxNs5712 AuxNs1944 AuxNs372 aux_sym_2950.T AuxNs2092.K aux_sym_1701 aux_sym_9917 Matrix Module aux_sym_4240 aux_sym_4240.aux_sym_7528 NumberField Height

theorem complex_le_of_number_field_finrank_lem {L : Type} [Field L] [NumberField L] (i : L →+* ℂ) {B : ℕ} (hd : finrank ℚ L ≤ B)
    (hD : (discr L).natAbs ≤ B) : ∃ ω, AuxNs4488 (B * 2 ^ B + 2 : ℕ) ω ∧
      (Set.range fun σ : RingAut ℂ => σ ω).encard ≤ B ∧ ∀ σ : RingAut ℂ, σ ω = ω → ∀ x, σ (i x) = i x := by
  obtain ⟨a, int, gen, c⟩ := aux_sym_9224.AuxNs3433.aux_lem_41 hd hD
  refine ⟨i a, ⟨L, _, _, i, a, rfl, (div_le_iff₀ (Nat.cast_pos.2 finrank_pos)).1 ((aux_sym_5167.AuxNs919.log_le_of_ring_hom_complex_lem_2 int
    (by exact_mod_cast Nat.succ_pos _) c).trans (Real.log_le_self (Nat.cast_nonneg _)))⟩, ?_, fun σ e => ?_⟩
  · refine (Set.encard_le_encard (t := (· a) '' (Set.univ : Set (L →+* ℂ))) ?_).trans
      ((Set.encard_image_le _ _).trans ?_)
    · rintro _ ⟨σ, rfl⟩
      exact ⟨(σ : ℂ →+* ℂ).comp i, trivial, rfl⟩
    · rwa [Set.encard_univ, ENat.card_eq_coe_fintype_card, Embeddings.card, Nat.cast_le]
  have : ((σ : ℂ →+* ℂ).comp i).toRatAlgHom = i.toRatAlgHom := by
    refine AlgHom.ext_of_adjoin_eq_top (s := {a}) ?_ ?_
    · rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic (Algebra.IsAlgebraic.isAlgebraic a), gen]
      rfl
    · rintro _ rfl
      exact e
  exact DFunLike.congr_fun this

theorem eq_of_ring_hom_complex_lem_83 (e : aux_sym_4014 →+* ℂ) (σ : RingAut ℂ) : ∃ γ : RingAut aux_sym_4014, ∀ z, e (γ z) = σ (e z) := by
  let _ := e.toAlgebra
  have : IsAlgClosure ℚ aux_sym_4014 := ⟨inferInstance, AlgebraicClosure.isAlgebraic ℚ⟩
  have : Normal ℚ aux_sym_4014 := IsAlgClosure.normal ℚ aux_sym_4014
  let τ : ℂ ≃ₐ[ℚ] ℂ := .ofRingEquiv (f := σ) (map_ratCast σ)
  exact ⟨(τ.restrictNormal aux_sym_4014).toRingEquiv, τ.restrictNormal_commutes aux_sym_4014⟩

variable {K : AuxStruct297} {A : SchemeGaloisNs.AuxNs4256 K} {e : aux_sym_4014 →+* ℂ} {g k N M : ℕ}

theorem AuxNs4899.aux_lem_28189 (F : AuxNs4899 A e g) (N₀ : N ≠ 0) {y} (hy : N • y = 0) :
    ∃ P : SchemeGaloisNs.AuxStruct92 A, N • P = 0 ∧ SchemeGaloisNs.aux_sym_3628.map A e rfl P = y := by
  obtain ⟨v, rfl⟩ := F.exp_fld_19.surj y
  obtain ⟨m, hm⟩ := (F.kernel _).1 ((F.exp.map_nsmul _ _).trans hy)
  refine ⟨F.torsion fun i => m i / N, ?_, (F.map_torsion _).trans (congrArg _ (smul_right_injective _ N₀ ?_))⟩
  · have := (F.fld_491 1 1 0 m).2 (by
      have : Subsingleton (ZMod (1 : ℕ+)) := ZMod.subsingleton_iff.2 rfl
      exact Subsingleton.elim _ _)
    simp only [Pi.zero_apply, Int.cast_zero, PNat.val_ofNat, Nat.cast_one, div_one] at this
    rw [show (fun _ : AuxNs257 g => (0 : ℚ)) = 0 from rfl, map_zero, smul_zero] at this
    rw [← map_nsmul, this]
    congr 1
    funext l
    rw [Pi.smul_apply, nsmul_eq_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 N₀)]
  · beta_reduce
    rw [hm, ← mulVec_smul]
    congr 1
    funext l
    rw [Pi.smul_apply, nsmul_eq_mul]
    push_cast
    rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 N₀)]

theorem AuxNs4899.aux_eq_zero_lem_2061 [NumberField K] (F : AuxNs4899 A e g) {X : aux_sym_280 g k _ _}
    (c : F.AuxNs151 X) {n b D : ℕ} (N₀ : N ≠ 0) (hb : finrank ℚ K ≤ b) (hg : g ≤ b)
    (hD : (N ^ (2 * b)).factorial * b + N ≤ D) (hK : finrank ℚ K ≤ n ∧ (discr K).natAbs ≤ n)
    (good : ∀ (w : SchemeGaloisNs.AuxNs5604 K) (E : SchemeGaloisNs.AuxNs79 w), n < E.p → SchemeGaloisNs.AuxNs6688 A w) :
    ∃ (L : AuxStruct297) (_ : NumberField L), finrank ℚ L ≤ D ∧
      (discr L).natAbs ≤ 3 ^ (auxDef_5311 D * (n * n.factorial + n + 1)) ∧ ∀ σ : SchemeGaloisNs.aux_sym_34 (e '' K),
        (∀ x : L, σ.1 (e x) = e x) → ∀ y, N • y = 0 → X.action σ y = y := by
  have fin := aux_sym_2639.aux_lem_4415 aux_sym_1701.aux_sym_199 (aux_sym_3836 A) N₀
  obtain ⟨L, _, -, deg, fix⟩ := number_field_finrank_iff_of_finset_lem (DistribMulAction.toAddMonoidEnd (AuxNs181 K) (AuxNs372.AuxStruct92 (aux_sym_3836 A))) fin
    ((aux_sym_1701.aux_sym_199 _ (aux_sym_3836 A) _ N₀).2.le.trans (Nat.pow_le_pow_right N₀.bot_lt
      (Nat.mul_le_mul_left 2 (F.dim_eq.trans_le hg)))) (aux_sym_2639.finset_eq_lem_165 fin)
  replace deg := (deg.trans (Nat.mul_le_mul_left _ hb)).trans (le_self_add.trans hD)
  obtain ⟨S, out, size⟩ := aux_lem_15662 K n
  refine ⟨L, ‹_›, deg, le_of_log_lem_11 hK size (ideal_log_le_of_finrank_lem deg S fun w hw hf γ i => (fix γ).2 fun P =>
    i.elim (fun E _ => good w E (out w hw E)) γ i N P fun d => hf ?_), fun σ h y hy => ?_⟩
  · exact w.asIdeal.mem_of_dvd (Int.cast_dvd_cast _ _ (Int.natCast_dvd_natCast.2
      (Nat.dvd_factorial N₀.bot_lt (le_add_self.trans hD)))) d
  obtain ⟨P, hP, rfl⟩ := F.aux_lem_28189 N₀ hy
  obtain ⟨γ, hγ⟩ := eq_of_ring_hom_complex_lem_83 e σ.1
  have q : (⟨γ, fun z m => e.injective ((hγ z).trans (σ.2 _ ⟨z, m, rfl⟩))⟩ : SchemeGaloisNs.AuxNs181 K) • P = P :=
    (fix _).1 (fun z m => e.injective ((hγ z).trans (h ⟨z, m⟩))) P hP
  refine SchemeGaloisNs.aux_sym_3628.ext ((c.2 σ _).trans ?_)
  conv_rhs => rw [← q]
  change CategoryTheory.CategoryStruct.comp _ (CategoryTheory.CategoryStruct.comp (SchemeGaloisNs.schemeRingHomDef_27 e) P.aux_decl_92) =
    CategoryTheory.CategoryStruct.comp (SchemeGaloisNs.schemeRingHomDef_27 e)
      (CategoryTheory.CategoryStruct.comp (SchemeGaloisNs.schemeRingHomDef_27 (γ : aux_sym_4014 →+* aux_sym_4014)) P.aux_decl_92)
  simp only [← AlgebraicGeometry.Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
  rw [show e.comp (γ : aux_sym_4014 →+* aux_sym_4014) = (σ.1 : ℂ →+* ℂ).comp e from RingHom.ext hγ]

theorem aux_sym_280.aux_sym_1519 {C : Type} [AddCommGroup C] {Γ} (X : aux_sym_280 g k C Γ) (M₀ : M ≠ 0) (d : 16 * k ∣ M) (b)
    {x} (hx : X.map (M • x) = 0) :
    X.aux_decl_183 b x = 0 ∨ ∃ (n : ℤ) (r : aux_sym_6119 (Fin g) M), X.aux_decl_183 b x = ex (1 / M ^ 2) ^ n * aux_sym_1156 M X.Ω r := by
  obtain ⟨l, hl⟩ := X.integral _ hx
  obtain rfl : x = aux_decl_185 M l := by
    rw [aux_decl_185, ← hl, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ (Nat.cast_ne_zero.2 M₀)]
  unfold aux_sym_280.aux_decl_183
  split_ifs
  · exact .inr (aux_eq_lem_13289 X.aux_sym_5808 _ b ▸ eq_of_matrix_complex_lem_154 X.aux_sym_5808 M₀ d l b)
  · exact .inl rfl

theorem aux_sym_280.le_of_number_field_lem_109 {C : Type} [AddCommGroup C] {Γ} (X : aux_sym_280 g k C Γ) (M₀ : M ≠ 0) (d : 16 * k ∣ M)
    {L : Type} [Field L] [NumberField L] (z : AuxNs4635 g M L) (eq : z.Ω = X.Ω) (b₀ a) {x}
    (hx : X.map (M • x) = 0) : ∃ y, (aux_sym_1156 M X.Ω b₀)⁻¹ * X.aux_decl_183 a x = z.i y ∧ logHeight₁ y ≤ logHeight z.y := by
  obtain ⟨ζ, hζ⟩ := z.root
  obtain ⟨κ, aux_sym_6518, hκ⟩ := z.aux_sym_8965
  rw [eq] at hκ
  rcases X.aux_sym_1519 M₀ d a hx with v | ⟨m, r, v⟩
  · exact ⟨0, by rw [v, mul_zero, map_zero], by simpa using logHeight_nonneg _⟩
  have one : ζ ^ (2 * M ^ 2) = 1 := z.i.injective (by
    have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 M₀
    rw [map_pow, hζ, map_one, ← zpow_natCast, ← eq_of_complex_lem_414,
      aux_sym_6445.eq_of_complex_lem_13 (t := 0) 1 (by push_cast; field_simp; ring), aux_sym_6445.aux_eq_lem_5043])
  have zero : logHeight₁ ζ = 0 := (mul_eq_zero.1 ((logHeight₁_pow ζ (2 * M ^ 2)).symm.trans
    (by rw [one, logHeight₁_one]))).resolve_left (by positivity)
  refine ⟨ζ ^ m * (z.y r / z.y b₀), ?_, (logHeight₁_mul_le _ _).trans ?_⟩
  · rw [v, hκ, map_mul, map_zpow₀, hζ, map_div₀, ← mul_div_mul_left (z.i _) _ aux_sym_6518, mul_left_comm, inv_mul_eq_div]
    rfl
  · rw [logHeight₁_zpow, zero, mul_zero, zero_add]
    exact Real.log_le_log (mulHeight₁_pos _) (aux_le_lem_8101 _ _ _)

theorem aux_sym_280.aux_lem_7124 {C : Type} [AddCommGroup C] {Γ} (X : aux_sym_280 g k C Γ) (M₀ : M ≠ 0) (d : 16 * k ∣ M)
    {c ε θ} (aux_sym_5355 : aux_sym_6412 e X.Ω c ε θ) {b₀} (n₀ : aux_sym_1156 M X.Ω b₀ ≠ 0) (a) {m : ℕ} (m₀ : m ≠ 0) {x}
    (hx : X.map (m • x) = 0) : IsAlgebraic ℚ (((aux_sym_1156 M X.Ω b₀)⁻¹ • X.aux_decl_183 a) x) := by
  have alg (y : aux_sym_4014) : IsAlgebraic ℚ (e y) := ((AlgebraicClosure.isAlgebraic ℚ).1 y).algHom e.toRatAlgHom
  have aux_sym_5344 (j : ℕ) (r : aux_sym_6119 (Fin g) j) : aux_sym_1156 j X.Ω r = c * e (θ (aux_sym_9366 r)) :=
    .trans (congrArg (aux_sym_4578 X.Ω) (by ext <;> simp [aux_sym_283, aux_sym_152, aux_sym_9366])) (aux_sym_5355.aux_sym_5344 (aux_sym_9366 r))
  have root (j : ℕ) : ex (1 / (j : ℂ) ^ 2) = e (ε (1 / j ^ 2)) := ((aux_sym_5355.ex _).trans (by simp)).symm
  rw [Pi.smul_apply, smul_eq_mul]
  rcases X.aux_sym_1519 (mul_ne_zero M₀ m₀) (d.mul_right m) a (x := x)
    (by rw [mul_smul, map_nsmul, hx, nsmul_zero]) with v | ⟨j, r, v⟩
  · rw [v, mul_zero]
    exact isAlgebraic_zero
  rw [aux_sym_5344] at n₀
  rw [v, aux_sym_5344 M, aux_sym_5344 (M * m), root, mul_left_comm, inv_mul_eq_div, mul_div_mul_left _ _ (left_ne_zero_of_mul n₀),
    ← map_div₀, ← map_zpow₀, ← map_mul]
  exact alg _

theorem of_computable_lem_61 {β : ℕ → ℕ} (hβ : Computable β) (h : computableDef_171 β) : complexComputableDef_3 β := by
  obtain ⟨H, hH, h⟩ := h
  obtain ⟨Q, hQ, q⟩ := aux_sym_1165
  obtain ⟨B, hB, b⟩ : ∃ B : ℕ × ℕ → ℕ, Computable B ∧ ∀ n t, ∃ D, (((16 * t) ^ 2) ^ (2 * β n)).factorial * β n +
      (16 * t) ^ 2 = D ∧ D + 3 ^ (auxDef_5311 D * (n * n.factorial + n + 1)) + (auxDef_743 (β n + t) + 3 ^
        (auxDef_5311 (auxDef_743 (β n + t)) * (n * n.factorial + n + 1))) + (H n t + (β n + β n + 1 + t)) = B (n, t) := by
    have c₁ : Computable fun x : ℕ × ℕ => (((16 * x.2) ^ 2) ^ (2 * β x.1)).factorial * β x.1 + (16 * x.2) ^ 2 := by
      fun_prop
    have c₂ : Computable auxDef_743 := by
      unfold auxDef_743
      fun_prop
    have c₃ : Computable fun x : ℕ × ℕ => x.2 + 3 ^ (auxDef_5311 x.2 * (x.1 * x.1.factorial + x.1 + 1)) := by
      have := computable_lem_507
      generalize auxDef_5311 = τ at this ⊢
      fun_prop
    exact ⟨_, aux_sym_7783.add (aux_sym_7783.add (c₃.comp (.pair .fst c₁)) (c₃.comp (.pair .fst (c₂.comp (aux_sym_7783.add (hβ.comp .fst) .snd)))))
      (aux_sym_7783.add hH (by fun_prop : Computable fun x : ℕ × ℕ => β x.1 + β x.1 + 1 + x.2)), fun _ _ => ⟨_, rfl, rfl⟩⟩
  have hT : Computable fun B => B * 2 ^ B + 2 + (B * B + (B * 2 ^ B + 2)) + 1 + Q B := by fun_prop
  refine ⟨fun n t => (fun B => B * 2 ^ B + 2 + (B * B + (B * 2 ^ B + 2)) + 1 + Q B) (B (n, t)), hT.comp hB,
    fun n t K _ A e g F hb hg hK good k M X M₀ aux_sym_5046 d c => ?_⟩
  obtain ⟨D, hD, b⟩ := b n t
  beta_reduce
  generalize B (n, t) = B at b ⊢
  obtain ⟨L', _, aux_sym_10888, h_step_7047, fix⟩ := F.aux_eq_zero_lem_2061 c (N := (16 * M) ^ 2) (D := D) (by positivity) hb hg
    (by rw [← hD]; gcongr) hK good
  obtain rfl := F.dim_eq
  obtain ⟨N, hN, map⟩ := c.1
  have kt : k ≤ t := (Nat.le_of_dvd M₀.bot_lt ((dvd_mul_left _ _).trans d)).trans aux_sym_5046
  have h_step_21241 : 8 ∣ M := .trans (.mul_right (by decide) _) d
  have aux_sym_745 (m : AuxNs257 (SchemeGaloisNs.dim A) → ℤ) :
      aux_sym_5201 X.Ω (aux_sym_5846 (m ∘ .inl, m ∘ .inr)) = fromCols X.Ω 1 *ᵥ fun j => (m j : ℂ) := by
    simp [fromCols_mulVec, AuxNs2092.K.aux_sym_5201]
    rfl
  have ker (z) (o : F.exp (N *ᵥ z) = 0) :
      ∃ m : AuxNs257 (SchemeGaloisNs.dim A) → ℤ, z = fromCols X.Ω 1 *ᵥ fun j => (m j : ℂ) := by
    obtain ⟨P, hP⟩ := X.aux_sym_5808.aux_lem_29120
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP, ← map] at o
    obtain ⟨l, rfl⟩ := X.integral a o
    exact ⟨Sum.elim l.1 l.2, (congrFun hP _).trans (aux_sym_745 (Sum.elim l.1 l.2))⟩
  have exp (m : AuxNs257 (SchemeGaloisNs.dim A) → ℤ) : k • F.exp (N *ᵥ fromCols X.Ω 1 *ᵥ fun j => (m j : ℂ)) = 0 := by
    rw [← aux_sym_745, ← map, ← map_nsmul, X.exponent]
  have low := h n t K A _ _ _ _ hb hg hK good F.exp_fld_19 X.Ω ⟨X.aux_sym_5808, N, hN, fun z o => (ker z o).imp fun _ => Eq.symm, by
    rintro _ ⟨m, rfl⟩
    obtain ⟨a, ha⟩ := Nat.dvd_factorial X.ne_zero.bot_lt kt
    rw [ha, mul_nsmul]
    exact nsmul_mem (show _ ∈ F.exp.ker from (F.exp.map_nsmul _ _).trans (exp m)) a⟩
  obtain ⟨S, out, size⟩ := aux_lem_15662 K n
  obtain ⟨e', ε, _, _, Y, ρ, aux_sym_8675, eq', -, r⟩ := aux_lem_8347 (A := aux_sym_3836 A) (g := SchemeGaloisNs.dim A) (u := F.exp) rfl
    ⟨F.exp_fld_19.1, F.exp_fld_19.2, F.exp_fld_19.3, F.exp_fld_19.4⟩ X.aux_sym_5808 hN X.ne_zero ker exp
  obtain ⟨L, _, z, eq, deg, aux_sym_8326⟩ := number_field_finrank_le_of_matrix_lem_2 (n := β n + t) (le_add_right hb) (le_add_right hg) M₀
    (le_add_left aux_sym_5046) h_step_21241 (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) (aux_sym_8675.aux_decl_215 X.ne_zero r)
    (by omega) X.ne_zero (le_add_left kt) fun _ => aux_sym_8675.aux_sym_4565 X.ne_zero r
  replace aux_sym_8326 := le_of_log_lem_11 hK size aux_sym_8326
  replace eq := eq.trans eq'
  have aux_sym_5355 := eq' ▸ Y.aux_sym_5355
  generalize 3 ^ (auxDef_5311 D * _) = x₁, 3 ^ (auxDef_5311 _ * _) = x₂, auxDef_743 _ = x₃ at b deg aux_sym_8326 h_step_7047
  have hL : finrank ℚ L ≤ B := deg.trans (by omega)
  have ht := q _ _ 1 M B L z _ (by omega) one_ne_zero M₀ hL z.aux_sym_5808 (eq ▸ low.mono (by omega)) (of_matrix_complex_lem_60 _)
  obtain ⟨ω, l₁, o₁, f₁⟩ := complex_le_of_number_field_finrank_lem z.i hL (aux_sym_8326.trans (by omega))
  obtain ⟨ω', l₂, o₂, f₂⟩ := complex_le_of_number_field_finrank_lem (B := B) (e.comp (algebraMap L' aux_sym_4014)) (aux_sym_10888.trans (by omega))
    (h_step_7047.trans (by omega))
  obtain ⟨s, hs, o, f⟩ := complex_le_lem_18 o₁ o₂
  obtain ⟨b₀, n₀⟩ := Function.ne_iff.1 (ne_zero_of_matrix_complex_lem_14 X.aux_sym_5808 (even_iff_two_dvd.2 (.trans (by decide) h_step_21241)) M₀)
  have val := fun a x => X.le_of_number_field_lem_109 M₀ d z eq b₀ a (x := x)
  refine ⟨(aux_sym_1156 M X.Ω b₀)⁻¹, ω + s * ω', inv_ne_zero n₀, ⟨(l₁.add ((aux_lem_14188 s).mul l₂)).mono ?_,
    (Set.encard_le_encard (by rintro _ ⟨σ, rfl⟩; exact ⟨_, rfl⟩)).trans (o.trans (Nat.cast_le.2 (by omega))),
    fun σ u => fix σ (f₂ _ (f _ u).2)⟩, fun a => ⟨⟨fun m x m₀ hx => ?_, fun x hx => ?_⟩, fun σ u x hx => ?_⟩⟩
  · exact_mod_cast (by omega)
  · exact X.aux_lem_7124 M₀ d aux_sym_5355 n₀ a m₀ hx
  · obtain ⟨y, v, l⟩ := val a x hx
    exact ⟨L, _, _, z.i, y, v.symm, (l.trans ht).trans ((Nat.cast_le.2 le_add_self).trans
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (Nat.one_le_cast.2 finrank_pos)))⟩
  · obtain ⟨y, v, -⟩ := val a x hx
    rw [v, f₁ σ (f σ u).1]

end AuxNs4304
