import Proofs.NumberField.NumberFieldPolyMatrix42
import Proofs.NumberField.NumberFieldPlacePolyEq15
import Proofs.Measure.MeasureMatrixSubmodule2

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6529.AuxNs502
open Matrix Finset AuxStruct26 aux_sym_6671.L aux_sym_6671.Top.U Polynomial NumberField Filter
open W (aux_sym_816 aux_sym_1372 auxDef_2239 auxDef_194 aux_sym_8415 Pair matrixDef_334)
open aux_sym_10278 (aux_sym_8639 AuxStruct249 submoduleDef_31)
open E.AuxNs2752 (aux_decl_138 aux_sym_3892 AuxStruct24 aux_sym_10762)
variable {F : Type} [Field F] [NumberField F] {b c d m Q i j : ℕ} {A : Matrix (Fin b) (Fin c) F}
variable (Q i A) in
def AuxNs1221 : Prop := ∀ u v, (Q : F) ^ i * A u v ∈ integralClosure ℤ F
theorem AuxNs1221.mul {B : Matrix (Fin c) (Fin d) F} (h : AuxNs1221 Q i A) (k : AuxNs1221 Q j B) : AuxNs1221 Q (i + j) (A * B) := fun u v => by
  rw [mul_apply, mul_sum]
  exact sum_mem fun l _ => by rw [pow_add, mul_mul_mul_comm]; exact mul_mem (h u l) (k l v)
theorem AuxNs1221.aux_sym_4399 {ρ : Fin b → aux_sym_5046 m ℚ} (h : AuxNs1221 Q i A) (k : ∀ l, AuxNs1221 Q j (aux_sym_3042 F (ρ l))) (l) : AuxNs1221 Q (i + j) (aux_sym_4399 F ρ (Aᵀ l)) := fun u v => by
  rw [sum_eq_lem_270, Matrix.sum_apply, mul_sum]
  exact sum_mem fun l' _ => by rw [pow_add, Matrix.smul_apply, smul_eq_mul, mul_mul_mul_comm]; exact mul_mem (h l' l) (k l' u v)
theorem of_matrix_lem_62 {A : Matrix (Fin b) (Fin c) ℚ} (h : ∀ u v, (A u v).den ∣ Q ^ i) : AuxNs1221 Q i (aux_sym_3042 F A) := fun u v => by
  obtain ⟨k, e⟩ := h u v
  rw [← Nat.cast_pow, e, mul_comm _ k, Nat.cast_mul, mul_assoc, show (_ : F) * aux_sym_3042 F A u v = ((A u v).num : ℤ) by
    rw [← Rat.cast_intCast, ← Rat.den_mul_eq_num, Rat.cast_mul, Rat.cast_natCast]; rfl]
  exact mul_mem (natCast_mem _ _) (intCast_mem _ _)
theorem AuxNs1221.aux_sym_79 (h : AuxNs1221 Q i A) (u v) : ((Q ^ i : ℕ) : ℚ) * A.map (aux_sym_2593 F) u v ∈ (⊥ : Subring ℚ) := by
  obtain ⟨z, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_trace (L := ℚ) (h u v))
  exact Subring.mem_bot.2 ⟨z, e.trans (by rw [← Nat.cast_pow, ← Rat.cast_natCast]; exact pm _ _ _)⟩
theorem AuxNs1221.aux_sym_9054 {L : MatrixSumStruct b} {η : aux_sym_5046 b F} {P : Matrix (Fin b) (Fin m) F} (l : AuxStruct24 L η P) (h : AuxNs1221 Q i A) {B : Matrix (Fin m) (Fin c) ℚ}
    (e : P * aux_sym_3042 F B = η * A) (u v) :
    ((Q ^ i : ℕ) : ℚ) * B u v ∈ (⊥ : Subring ℚ) := by
  obtain ⟨Z, k⟩ := l.aux_sym_850 (of fun u v => ⟨_, h u v⟩)
  exact Subring.mem_bot.2 ⟨Z u v, congrFun₂ (l.of_matrix_lem_155 (B := ((Q ^ i : ℕ) : ℚ) • B) (k.trans (by
    rw [show aux_sym_3042 F (_ • B) = (Q : F) ^ i • aux_sym_3042 F B from Matrix.ext fun _ _ => by simp [aux_sym_3042], Matrix.mul_smul, e, ← Matrix.mul_smul]; rfl))) u v⟩
theorem aux_sym_5664 (A : Matrix (Fin b) (Fin c) ℚ) : ∀ᶠ N : ℕ in atTop, ∀ u v, (A u v).den ∣ N.factorial :=
  eventually_all.2 fun u => eventually_all.2 fun v => (eventually_ge_atTop _).mono fun _ => Nat.dvd_factorial (A u v).den_pos
theorem aux_ne_zero_lem_742 {A : aux_sym_5046 b ℝ} {S : Matrix (Fin c) (Fin b) ℝ} {x : ℝ} (h : S * A = x • S) (n : S ≠ 0) : ∃ v ≠ 0, A *ᵥ v = x • v := by
  obtain ⟨u, hu⟩ := Function.ne_iff.1 n
  obtain ⟨v, a, e⟩ := exists_mulVec_eq_zero_iff.2 (exists_vecMul_eq_zero_iff.1 ⟨S u, hu, (congrFun (show S * (A - x • (1 : aux_sym_5046 b ℝ)) = 0 by
    rw [Matrix.mul_sub, h, Matrix.mul_smul, Matrix.mul_one, sub_self]) u :)⟩)
  exact ⟨v, a, by rwa [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at e⟩
theorem aux_lem_4247 {ω : F →+* aux_sym_5046 b ℚ} (i : Function.Injective ω) {w : F} {Z : aux_sym_5046 b ℤ} (e : aux_sym_7836.aux_sym_3395 Z = ω w) : IsIntegral ℤ w :=
  ⟨Z.charpoly, Z.charpoly_monic, i (by
    rw [map_zero, ← map_zero (Int.castRingHom ℚ).mapMatrix, ← Z.aeval_self_charpoly]
    exact (aeval_algHom_apply ω.toIntAlgHom w _).symm.trans ((congrArg (aeval · Z.charpoly) e.symm).trans
      (aeval_algHom_apply (Int.castRingHom ℚ).mapMatrix.toIntAlgHom Z _)))⟩
theorem of_ring_hom_lem_111 (τ : F →+* ℝ) (h : A ≠ 0) : A.map τ ≠ 0 := fun e => h (Matrix.ext fun u v => (map_eq_zero τ).1 (congrFun₂ e u v))
theorem eq_of_ring_hom_lem_101 (τ : F →+* ℝ) (f : F) : (f • A).map τ = τ f • A.map τ := Matrix.ext fun _ _ => map_mul τ _ _

theorem aux_sym_8370 (aux_sym_7989 : submoduleDef_31) (aux_sym_3217 : submoduleDef_12) : aux_sym_5883 := fun D₀ m₀ ρ₀ h_step_36782 a₀ z₀ y₀ t₀ e₀ aux_sym_10990 pos n => by
  have p := aux_sym_10990.pair.1
  obtain ⟨s₀, -, -, h₀⟩ := aux_sym_10990.cut.aux_sym_10990
  have f₀ := fun i => (aux_sym_10990.cut.inv i).2.2.2
  have aux_sym_10896 := fun i => (p.inv i).2.2.2.2.2.1
  obtain ⟨q, q0, hq⟩ := trace_lt_lem_5 p h₀ f₀
  obtain ⟨B, hB⟩ := aux_decl_558 p pos aux_sym_10990.aux_sym_947 s₀.1
  obtain ⟨Z₀, aux_sym_5944⟩ := Algebra.adjoin_mem_exists_aeval _ _ p.cm.2.2.2.2.2.1
  obtain ⟨N, ⟨⟨n1, aux_sym_6544⟩, aux_sym_1186, aux_sym_9071⟩, aux_sym_9878, aux_sym_6223, aux_sym_9923⟩ := ((((eventually_all.2 fun k => aux_sym_5664 (ρ₀ k)).and (eventually_all.2 fun k => aux_sym_5664 (B k))).and
    ((eventually_all.2 fun k => aux_sym_5664 (e₀ k)).and (aux_sym_5664 h_step_36782))).and ((aux_sym_5664 h_step_36782⁻¹).and ((aux_sym_5664 a₀).and (aux_sym_5664 (aux_sym_9261 D₀.L ℚ)⁻¹)))).exists
  have aux_sym_3759 := N.factorial_pos
  generalize N.factorial = N at *
  obtain ⟨C₁, c1⟩ := aux_sym_8406 (aux_sym_9078.AuxNs6879.sum_le_of_matrix_lem_34 (aux_sym_122.aux_lem_24295 h₀)) (of fun k l => (aux_sym_1372 (ρ₀ k) * aux_sym_1372 (ρ₀ l)).trace)
  obtain ⟨C₂, c2⟩ := aux_sym_8406 (Q := 1) (aux_sym_9078.AuxNs6879.sum_le_of_matrix_lem_34 .one) (aux_sym_1372 a₀ * aux_sym_1372 a₀)
  obtain ⟨aux_sym_7755, aux_sym_7989⟩ := aux_sym_7989 n
  obtain ⟨_, _, -, aux_sym_3217⟩ := aux_sym_3217 D₀ y₀ t₀ aux_sym_10990.cut n
  obtain ⟨aux_sym_741, aux_sym_4329⟩ := aux_sym_4329 (n * n)
  choose aux_sym_1771 hct using fun i => aux_sym_7990.ext s₀ (aux_sym_10990.cut.inv i).2.2.1
  generalize hK : N + 1 + (aux_sym_7755 + 1) * aux_sym_741 = K
  refine ⟨K * 20 + (aux_sym_1771 0 + aux_sym_1771 1 + C₁ + n * n * N ^ 2 * C₂ * m₀), q, fun D ι X t s₁ aux_sym_9054 b ex => ?_⟩
  generalize hc : K * 20 + (aux_sym_1771 0 + aux_sym_1771 1 + C₁ + n * n * N ^ 2 * C₂ * m₀) = c
  have aux_sym_9569 : ∀ {i j}, i ≤ j → (X + 2) ^ i ≤ (X + 2) ^ j := Nat.pow_le_pow_right (by omega)
  obtain ⟨aux_sym_7269, -, aux_sym_5955, aux_sym_1850⟩ := aux_sym_3217 D ι X t s₁ aux_sym_9054 b ex
  obtain ⟨-, S, aux_sym_8567, aux_sym_9270⟩ := aux_sym_7989 D X aux_sym_9054 s₁ b.2.2.2.2.1
  obtain ⟨F, _, _, _, ω, -, hω⟩ := aux_sym_10278.aux_sym_7733.number_field_finrank_iff_lem_2 s₁ aux_sym_7269
  obtain ⟨ε, G, g⟩ := aux_sym_1096 s₀ b hω
  have h₁ := b.2.2.2.1 _ h₀
  obtain ⟨τ, h_step_29133⟩ : ∃ τ : (F →ₐ[ℚ] ℂ) → F →+* ℝ, ∀ φ x, φ x = τ φ x := ⟨fun φ => (IsTotallyReal.complexEmbedding_isReal φ.toRingHom).embedding,
    fun φ x => (ComplexEmbedding.IsReal.coe_embedding_apply _ x).symm⟩
  have hτ : ∀ x, (aux_sym_2593 F x : ℝ) = ∑ φ, τ φ x := fun x => Complex.ofReal_injective (by
    simp only [Complex.ofReal_sum, ← h_step_29133, Complex.ofReal_ratCast]; exact trace_eq_sum_embeddings ℂ (K := ℚ) (L := F) (x := x))
  obtain ⟨h_step_36316, aux_sym_6643, aux_sym_3055, aux_sym_2416⟩ := hat (R := F) p
  obtain ⟨η, a2, hη⟩ := aux_sym_2416 ε g.c
  obtain ⟨j, -, hj⟩ := g.aux_decl_404 b s₀ aux_sym_6643
  have aux_sym_4350 : aux_sym_3042 F a₀ * aux_sym_3042 F a₀ * η = j • η := (aux_sym_6257 rfl a2).trans (aux_sym_8673 hB fun u =>
    (aux_lem_2302 hη aux_sym_3055 u).symm.trans ((congrArg (aux_sym_4399 F ρ₀ <| · *ᵥ u) hj).trans (aux_sym_1837 hη j u)))
  have h_step_7480 : η * η = η := aux_sym_8673 hB fun u => (aux_lem_2302 hη hη u).symm.trans ((congrArg (aux_sym_4399 F ρ₀ <| · *ᵥ u) g.g.aux_decl_6).trans (hη u))
  have h_step_20779 : ∀ k, η * aux_sym_3042 F (ρ₀ k) = aux_sym_4399 F ρ₀ (εᵀ k) := fun k => by rw [← aux_eq_lem_8184, ← hη, mulVec_single_one]; rfl
  have h_step_28952 : (D₀.n : ℚ) • η.map (aux_sym_2593 F) = (D.n : ℚ) • 1 := by
    rw [← mul_one (η.map _), ← hB, mul_sum, smul_sum, smul_sum]
    refine sum_congr rfl fun k _ => ?_
    have := fun l => congrFun₂ (g.aux_decl_35 b s₀ s₁) l k
    rw [← mul_assoc, ← eq_of_linear_map_lem_65, h_step_20779, sum_eq_of_linear_map_lem_6, ← smul_mul_assoc, ← smul_mul_assoc, smul_sum]
    simp only [Matrix.smul_apply, map_apply, smul_eq_mul, one_apply] at this
    simp [smul_smul, this]
  have := nontrivial_of_ne _ _ aux_sym_10990.pair.2
  have n0 := Nat.cast_ne_zero (R := ℚ).2 (aux_sym_7990.aux_sym_10535 s₀).ne'
  have aux_sym_5940 : η ≠ 0 := fun e => smul_ne_zero (Nat.cast_ne_zero.2 (aux_sym_7990.aux_sym_10535 s₁).ne') one_ne_zero (h_step_28952.symm.trans (by simp [e]))
  have aux_sym_4746 : G ≠ 0 := fun e => aux_sym_5940 (aux_sym_8673 hB fun u => (hη u).symm.trans (by simp [← g.i, e]))
  have h_step_24826 : ∀ σ : F →+* ℝ, aux_sym_1372 a₀ * aux_sym_1372 a₀ * η.map σ = σ j • η.map σ := fun σ => by
    rw [← eq_of_ring_hom_lem_101, ← aux_sym_4350, Matrix.map_mul, Matrix.map_mul, eq_of_matrix_ring_hom_lem_26]; rfl
  have aux_sym_6568 := fun σ => aux_sym_191 p pos aux_sym_10990.pair.2 (h_step_24826 σ) (of_ring_hom_lem_111 σ aux_sym_5940)
  have φ₀ : F →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have : Nonempty (Fin D.n) := ⟨⟨0, aux_sym_7990.aux_sym_10535 s₁⟩⟩
  have fr : Module.finrank ℚ F ≤ n * n := (LinearMap.finrank_le_finrank_of_injective (f := ω.toRatAlgHom.toLinearMap) ω.injective).trans (by
    simpa [Module.finrank_matrix] using Nat.mul_le_mul aux_sym_9054 aux_sym_9054)
  obtain ⟨Δ, s, d0, d1, cod, s0, aux_sym_2891, aux_sym_6682, pr⟩ := aux_sym_4329 F (ω.toRatAlgHom.toLinearMap ⁻¹' (aux_sym_7836.aux_sym_3395 '' S)) ((X + 2) ^ (aux_sym_7755 + 1) : ℕ) (N ^ 2 * j) fr
    (by exact_mod_cast (show 2 ≤ (X + 2) ^ 1 by simp).trans (aux_sym_9569 (by omega)))
    (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 aux_sym_3759.ne')) fun e => (aux_sym_6568 (τ φ₀)).ne (by rw [e, map_zero])) (fun f _ => by
      rw [← Submodule.apply_mem_span_image_iff_mem_span (f := ω.toRatAlgHom.toLinearMap) ω.injective, Set.image_preimage_eq_of_subset
        (f := ω.toRatAlgHom.toLinearMap)
        fun w m => (hω w).1 (aux_sym_8567.le (Submodule.subset_span m))]
      exact aux_sym_8567.ge ((hω _).2 ⟨f, rfl⟩)) fun w ⟨A, m, e⟩ => ⟨aux_lem_4247 ω.injective e, fun φ => by
      obtain ⟨v, v0, k⟩ := aux_ne_zero_lem_742 ((eq_of_ring_hom_lem_20 (τ φ) (g.aux_sym_165 w)).trans (by rw [← Matrix.map_mul, Matrix.smul_mul, Matrix.one_mul, eq_of_ring_hom_lem_101])) (of_ring_hom_lem_111 _ aux_sym_4746)
      have := aux_sym_9270 A m _ h₁ v
      rw [show A.map Int.cast = aux_sym_1372 (ω w) from (Matrix.ext fun _ _ => (Rat.cast_intCast _).symm).trans (congrArg aux_sym_1372 e), k, aux_sym_8639, mulVec_smul,
        smul_dotProduct, dotProduct_smul, smul_smul] at this
      have := le_of_mul_le_mul_right this ((aux_sym_122.aux_lem_24295 h₁).dotProduct_mulVec_pos v0)
      rw [h_step_29133, Complex.norm_real]
      exact abs_le_of_sq_le_sq ((pow_two _).trans_le (this.trans (by rw [← Nat.cast_pow, ← pow_mul]; exact_mod_cast aux_sym_9569 (by omega)))) (by positivity)⟩
  obtain ⟨m, P, -, lt⟩ := E.AuxNs2752.aux_sym_5846 (L := ⟨0, by simp, by simp⟩) (aux_sym_3892.2 fun x => by simp [ad]) h_step_7480
  have lq : aux_sym_10140 η P := ⟨lt.aux_sym_35, lt.inj, lt.aux_eq_lem_14333⟩
  have aux_sym_9547 := fun A (h : Commute A (aux_sym_3042 F a₀)) => show Commute A η from aux_sym_6257 h (aux_lem_10580 a2)
  choose ρ hρ using fun k => lq.ex (aux_sym_9547 _ (aux_lem_6556 p (Gᵀ k)))
  obtain ⟨a, ha⟩ := lq.ex (aux_sym_9547 _ ((Commute.refl _).smul_left (s * N)))
  have V : aux_sym_10141 ε G ρ₀ a₀ η P (s * N) j ρ a := ⟨lq, a2, hη, aux_sym_4350, hρ, ha, mul_ne_zero s0 (Nat.cast_ne_zero.2 aux_sym_3759.ne'), aux_sym_5940, by
    rwa [mul_pow, mul_assoc]⟩
  choose e he using fun i => lq.ex (V.aux_sym_8218 (aux_sym_10896 i))
  obtain ⟨a', aux_sym_1895, ha'⟩ := V.up (Algebra.self_mem_adjoin_singleton _ _)
  have hz := fun Z φ => aux_sym_3907.1 (aeval_mem_of_poly_subalgebra_lem (aux_sym_3907.2 ((eq_of_ring_hom_lem_20 (τ φ) ha').trans (congrArg (· * _) (eq_of_matrix_ring_hom_lem_26 _ _))) :) Z :)
  have hz₀ := fun φ => (hz Z₀ φ).trans (congrArg (· * P.map (τ φ)) aux_sym_5944)
  have ht := fun i => g.aux_sym_8248 b (ex i).1 (ex i).2 (aux_sym_10990.cut.inv i).2.2.1
  have h_step_19428 : ∀ x y, (aux_sym_3042 F x, y) ∈ aux_sym_3505 P → D₀.n * y.trace = D.n * x.trace := fun x y h => by
    rw [lq.aux_sym_79 h, AddMonoidHom.map_trace (aux_sym_2593 F), eq_of_linear_map_lem_22, ← smul_eq_mul, ← trace_smul, ← mul_smul_comm, h_step_28952, mul_smul_comm, mul_one, trace_smul,
      smul_eq_mul]
  have pp := V.aux_sym_352 hτ p g he ht f₀ (aux_sym_6568 (τ φ₀)) hz₀ (Algebra.adjoin_le (Set.singleton_subset_iff.2 (aux_mem_lem_554 aux_sym_1895)) (aeval_mem_adjoin_singleton _ _))
    h₀ h₁ (fun i => ⟨(aux_sym_1850 i).1, (aux_sym_1850 i).2.1, (ex i).2, (aux_sym_1850 i).2.2.1⟩) aux_sym_5955 (mul_left_cancel₀ n0 (by
      rw [h_step_19428 _ _ (he 0), h_step_19428 _ _ (he 1), trace_eq_lem_73 (p.inv 0).2.2.2.1, trace_eq_lem_73 (p.inv 1).2.2.2.1, p.cross.1]))
  have d := V.det p
  obtain ⟨r, aux_sym_6612, r1, r2⟩ := b.1
  generalize hQ : N * r * Δ = Q
  have fin : ∀ i ≤ 20, ∀ A : aux_sym_5046 m ℚ, (∀ u v, ((Q ^ i : ℕ) : ℚ) * A u v ∈ (⊥ : Subring ℚ)) → matrixDef_334 ((X + 2) ^ c) A := fun i l A h =>
    aux_sym_7990.aux_iff_lem_1642.2 ⟨_, by rw [← hQ]; positivity, (Nat.pow_le_pow_left (show Q ≤ (X + 2) ^ K by
      rw [← hQ, ← hK, pow_add, pow_succ, pow_mul]
      exact Nat.mul_le_mul (Nat.mul_le_mul (aux_sym_7990.aux_le_lem_10351 _ _) (by omega)) (by exact_mod_cast d1)) _).trans
      ((pow_mul _ _ _).symm.trans_le (aux_sym_9569 ((Nat.mul_le_mul_left _ l).trans (by omega)))), h⟩
  have iN : ∀ {b} {A : aux_sym_5046 b ℚ}, (∀ u v, (A u v).den ∣ N) → AuxNs1221 Q 1 (aux_sym_3042 F A) := fun h => of_matrix_lem_62 fun u v =>
    (h u v).trans ⟨r * Δ, by rw [← hQ, pow_one, mul_assoc]⟩
  have aux_sym_10537 : ∀ {b c} {A : Matrix (Fin b) (Fin c) F}, (∀ w, ∀ Z ∈ S, aux_sym_7836.aux_sym_3395 Z = ω w → ∀ u v, (r : ℚ) * (w • A).map (aux_sym_2593 F) u v ∈ (⊥ : Subring ℚ)) →
      AuxNs1221 Q 1 A := fun {_ _ A} h u v => by
    have := cod (r * A u v) fun w ⟨Z, m, e⟩ => (Subring.mem_bot.1 (h w Z m e u v)).imp fun z e => by
      rw [e, mul_left_comm, ← Rat.cast_natCast]; exact pm _ _ _
    convert mul_mem (natCast_mem _ N) (show _ ∈ integralClosure ℤ F from this) using 1
    rw [← hQ]; push_cast; ring
  have cl : ∀ {b c} {ψ : aux_sym_5046 b ℚ} (A : Matrix (Fin b) (Fin c) F), ψ.det ≠ 0 → aux_sym_3042 F ψ⁻¹ * (aux_sym_3042 F ψ * A) = A := fun A h => by
    rw [← Matrix.mul_assoc, ← eq_of_matrix_lem_643, nonsing_inv_mul _ h.isUnit, aux_eq_lem_9661, Matrix.one_mul]
  have h_step_49723 := (iN aux_sym_9923).mul (aux_sym_10537 (A := aux_sym_3042 F (aux_sym_9261 D₀.L ℚ) * G) fun w Z _ e u v => by
    have k : aux_sym_3042 F (aux_sym_9261 D₀.L ℚ) = aux_sym_9261 D₀.L F := Matrix.ext fun _ _ => Rat.cast_intCast _
    rw [g.g.aux_decl_343 (k ▸ aux_sym_2962.AuxNs4467.aux_sym_9224.aux_sym_9261 fun x => (aux_sym_3892.1 g.c x).symm) (C := ω w * ι) (by
      rw [eq_of_matrix_lem_643, ← Matrix.mul_assoc, g.o, Matrix.smul_mul, g.i]), ← g.aux_sym_9261, ← e]
    simp only [mul_apply, transpose_apply, mul_sum, sum_mul, ← mul_assoc, mul_right_comm (r : ℚ)]
    refine sum_mem fun _ _ => sum_mem fun l _ => mul_mem (mul_mem ?_ (intCast_mem _ _)) (intCast_mem _ _)
    obtain ⟨k, e⟩ := r2 l u
    rw [e, mul_comm _ k, Nat.cast_mul, mul_assoc, Rat.den_mul_eq_num]
    exact mul_mem (natCast_mem _ _) (intCast_mem _ _))
  rw [cl _ (det_ne_zero_lem_7 D₀.mem)] at h_step_49723
  have h_step_8695 : AuxNs1221 Q 5 η := fun u v => by
    rw [← mul_one η, ← aux_eq_lem_9661, ← hB, sum_eq_of_matrix_lem_35, mul_sum, Matrix.sum_apply, mul_sum]
    refine sum_mem fun k _ => ?_
    rw [eq_of_matrix_lem_643, ← mul_assoc η, h_step_20779, ← g.i]
    exact (((h_step_49723.mul (of_matrix_lem_62 (i := 1) fun u v => (r2 u v).trans ⟨N * Δ, by rw [← hQ]; ring⟩)).aux_sym_4399 (fun l => iN (n1 l)) k).mul (iN (aux_sym_6544 k))) u v
  obtain ⟨O, hO⟩ := lt.int
  have h_step_489 : AuxNs1221 Q 0 (O.map (aux_sym_10762 F)) := fun u v => by rw [pow_zero, one_mul]; exact (O u v).2
  have h_step_20903 : AuxNs1221 Q 5 P := hO ▸ h_step_8695.mul h_step_489
  have aux_sym_9054 : ∀ i A B, (A, B) ∈ aux_sym_3505 P → Commute A η → AuxNs1221 Q i A → ∀ u v, ((Q ^ i : ℕ) : ℚ) * B u v ∈ (⊥ : Subring ℚ) := fun i A B h c k =>
    (k.mul h_step_489).aux_sym_9054 lt ((aux_sym_1168.1 h).trans (by rw [hO, ← Matrix.mul_assoc, c.eq, Matrix.mul_assoc]))
  have aux_sym_3044 : ∀ x : Algebra.adjoin ℚ (insert a₀ (Set.range ρ₀)), a₀ * x = x * a₀ := fun x => Algebra.commute_of_mem_adjoin_of_forall_mem_commute x.2
    (by rintro _ (rfl | ⟨k, rfl⟩); exacts [rfl, (p.lie k k).2.2])
  choose κ hκ using fun x => lq.ex (V.aux_sym_8218 (aux_sym_3044 x))
  refine ⟨m, ρ, aux_sym_4243 P h_step_36782, a, _, e, ⟨⟨s₁, h₁, b.2.2.2.2.1.trans (by exact_mod_cast (show X ≤ (X + 2) ^ 1 by simp).trans (aux_sym_9569 (by omega))),
    fun i => (aux_sym_1850 i).2.2.1⟩, ⟨pp, (V.aux_sym_303 p (aux_sym_6568 (τ φ₀))).1, ?_⟩, fun x h k => ?_, fun i x h k => ?_, ⟨fun k => fin 3 (by omega) _
      (aux_sym_9054 _ _ _ (hρ k) (aux_sym_9547 _ (aux_lem_6556 p _)) (h_step_49723.aux_sym_4399 (fun l => iN (n1 l)) k)), fin 11 (by omega) _
      (((show AuxNs1221 Q 5 Pᵀ from fun u v => h_step_20903 v u).mul (iN aux_sym_9071)).mul h_step_20903).aux_sym_79, fin 2 (by omega) _ ?_, aux_sym_7990.aux_iff_lem_1642.2 ⟨_, one_pos, le_rfl,
      aux_sym_9054 0 _ _ ha (aux_sym_9547 _ ((Commute.refl _).smul_left _)) fun u v => ?_⟩, ?_, fun i => ⟨?_, fin 1 (by omega) _
      (aux_sym_9054 _ _ _ (he i) (V.aux_sym_8218 (aux_sym_10896 i)) (iN (aux_sym_1186 i)))⟩⟩, q0, fun i v h f => ?_, fun v => ?_⟩,
    ⟨⟨⟨⟨κ, lq.aux_sym_1952 (hκ 1) aux_mem_lem_251 aux_eq_lem_9661⟩, fun x y => lq.aux_sym_1952 (hκ _) (aux_lem_2302 (hκ x) (hκ y)) (eq_of_matrix_lem_643 _ _)⟩, lq.aux_sym_1952 (hκ 0) aux_lem_10595 matrix_eq_zero_lem_18,
      fun x y => lq.aux_sym_1952 (hκ _) (aux_lem_18243 (hκ x) (hκ y)) (map_add (aux_sym_7115 F) _ _)⟩, fun r => lq.aux_sym_1952 (A' := algebraMap ℚ _ r) (hκ _) (algebraMap_mem (aux_sym_3505 P) r)
      ((aux_sym_7115 F).commutes r)⟩, fun x => ⟨lq.aux_sym_1126 (hκ x) ha ((Commute.map (aux_sym_3044 x).symm (aux_sym_7115 F)).smul_right _), fun ⟨k, aux_sym_5270, aux_sym_5336, h⟩ => fin 0 (by omega) _
      (aux_sym_9054 _ _ _ (hκ x) (V.aux_sym_8218 (aux_sym_3044 x)) (of_matrix_lem_62 fun u v => (h u v).trans (le_antisymm aux_sym_5336 aux_sym_5270).dvd)), fun k h => lq.aux_sym_1952 (hκ x) (V.sum_mem_lem_30 p g k) (congrArg _ h),
      fun i h => lq.aux_sym_1952 (hκ x) (he i) (congrArg _ h), fun y h => aux_decl_76 (hκ x) (hκ y) ((eq_of_matrix_lem_643 _ᵀ _).symm.trans ((congrArg _ h).trans (eq_of_matrix_lem_643 _ _))),
      fun h => ?_⟩, ?_⟩
  · have J := fun φ => aux_sym_3907.1 (norm_exp_mem_of_subalgebra_lem (aux_sym_1837 (aux_sym_3907.2 (V.J (y := aux_sym_816 ι y₀) (y₀ := y₀) p (τ φ) (hz₀ φ)) :) (Real.pi / 2)) :)
    simp only [g.aux_sym_4985] at J
    exact .of_dotProduct_mulVec_pos ((sum_eq_lem_955 hτ J).symm ▸ isSelfAdjoint_sum _ fun φ _ => isHermitian_conjTranspose_mul_mul _ pos.1 :
      IsHermitian (_ * aux_sym_10634 ρ _ _)) fun v n => aux_decl_383 hτ d J n fun φ => pos.dotProduct_mulVec_pos
  · obtain ⟨C, u, w, l⟩ := V.aux_decl_44 h
    obtain ⟨B, m, h⟩ := V.up (mem_of_matrix_submodule_lem_18 (Algebra.adjoin F {aux_sym_3042 F a₀}).toSubmodule fun φ => aux_mem_lem_554 (aux_sym_10990.aux_sym_947 _ (aux_eq_lem_10434 φ w) fun i =>
      l _ _ (V.sum_mem_lem_30 p g i) (p.lie i i).2.2 (Commute.sum_right _ _ _ fun i _ => Commute.smul_right (k i) _) φ))
    exact lq.aux_sym_1952 h u rfl ▸ m
  · obtain ⟨C, u, w, l⟩ := V.aux_decl_44 h
    exact lq.aux_sym_1126 u (he i) (mem_of_matrix_submodule_lem_18 (LinearMap.eqLocus (.mulRight F (aux_sym_3042 F (e₀ i))) (.mulLeft F (aux_sym_3042 F (e₀ i)))) fun φ => Commute.map
      (aux_sym_10990.aux_sym_5619 i _ (aux_eq_lem_10434 φ w) fun y f => l _ _ (V.aux_sym_4077 p g y) (Commute.sum_right _ _ _ fun i _ => Commute.smul_right (p.lie i i).2.2 _)
        (k _ (by rw [mulVec_mulVec, (ex i).1, ← mulVec_mulVec, f])) φ) (aux_sym_7115 F))
  · have := (iN aux_sym_9878).mul (aux_sym_10537 (A := aux_sym_3042 F h_step_36782 * (P * aux_sym_3042 F (aux_sym_4243 P h_step_36782)⁻¹)) fun w Z m e u v => by
      obtain ⟨C, k⟩ := lq.aux_lem_9409 (w • 1 : aux_sym_5046 m₀ F)
      have := AuxNs1221.aux_sym_9054 (Q := 1) (i := 0) lt (fun u v => by
        rw [pow_zero, one_mul, Matrix.smul_apply, one_apply]; split_ifs
        exacts [mul_mem (aux_lem_4247 ω.injective e) (one_mem _), mul_mem (aux_lem_4247 ω.injective e) (zero_mem _)]) k v u
      rw [← Matrix.mul_assoc, ← Matrix.smul_mul, eq_of_linear_map_lem_65, lq.aux_decl_343 (V.aux_sym_6198 p) (k.trans (by rw [mul_smul_comm, mul_one])),
        mul_nonsing_inv_cancel_right _ _ d.isUnit]
      exact mul_mem (natCast_mem _ _) (by simpa using this))
    rw [cl _ p.cm.2.1] at this
    exact this.aux_sym_9054 lt (by rw [← Matrix.mul_assoc, lq.fix])
  · rw [pow_zero, one_mul, Matrix.smul_apply, smul_eq_mul, mul_assoc]
    exact mul_mem aux_sym_2891 (by simpa using of_matrix_lem_62 (F := F) (Q := N) (i := 1) (by simpa using aux_sym_6223) u v)
  · rw [lq.aux_sym_79 V.aux_sym_1895, smul_mul_assoc, one_mul, trace_smul, trace_eq_lem_73 h_step_7480, ← Rat.cast_le (K := ℝ), Rat.cast_neg, hτ, ← sum_neg_distrib]
    refine (sum_le_card_nsmul _ _ (((X + 2) ^ (K * 2) * (N ^ 2 * C₂ * m₀) : ℕ) : ℝ) fun φ _ => ?_).trans ?_
    · obtain ⟨v, aux_sym_6589⟩ := not_forall.1 (mt ext_iff_mulVec.2 (of_ring_hom_lem_111 (τ φ) aux_sym_5940))
      have k := c2 (η.map (τ φ) *ᵥ v)
      have l := PosDef.one.dotProduct_mulVec_pos (zero_mulVec v ▸ aux_sym_6589)
      rw [star_trivial, one_mulVec] at l
      rw [mulVec_mulVec, h_step_24826, smul_mulVec, dotProduct_smul, smul_eq_mul, abs_mul, one_mulVec, abs_of_pos l, abs_of_neg (aux_sym_6568 _)] at k
      have aux_sym_5336 := aux_sym_6682 φ
      rw [h_step_29133, Complex.norm_real, Real.norm_eq_abs, ← Nat.cast_pow, ← pow_mul] at aux_sym_5336
      have aux_sym_5555 := pow_le_pow_left₀ (abs_nonneg _) (aux_sym_5336.trans (Nat.cast_le.2 (aux_sym_9569 (show _ ≤ K by omega)))) 2
      have aux_sym_3657 : (η.rank : ℝ) ≤ m₀ := Nat.cast_le.2 η.rank_le_width
      have := (aux_sym_6568 (τ φ)).le
      rw [smul_eq_mul, map_mul, map_mul, map_pow, map_mul, map_natCast, map_natCast, mul_pow, ← sq_abs (τ φ s), mul_assoc, mul_assoc, ← mul_neg,
        ← mul_neg, ← neg_mul, pow_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow N, mul_assoc]
      exact mul_le_mul aux_sym_5555 (mul_le_mul_of_nonneg_left (mul_le_mul (le_of_mul_le_mul_right k l) aux_sym_3657 (by positivity) (by positivity)) (by positivity))
        (mul_nonneg (by positivity) (mul_nonneg (by linarith) (by positivity))) (by positivity)
    · rw [nsmul_eq_mul, Rat.cast_natCast, ← Nat.cast_mul, Nat.cast_le, card_univ, AlgHom.card, mul_left_comm]
      refine (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ fr).trans (aux_sym_7990.aux_le_lem_10351 _ X))).trans ((pow_add _ _ _).symm.trans_le (aux_sym_9569 ?_))
      rw [← mul_assoc, ← mul_assoc]; omega
  · obtain ⟨t', u, w, l⟩ := hct i D ι X X b
    exact aux_sym_7990.aux_lem_361 b w (ex i).2 (u.trans (ex i).1.symm) ▸ aux_sym_7990.aux_lem_9774 l (aux_sym_9569 (by fin_cases i <;> simp <;> omega))
  · rw [aux_sym_8639, aux_eq_lem_9650 ((aux_iff_lem_1288 h₁).1 h)]
    exact V.aux_sym_8427 hτ p g he ht f₀ (fun k => by rw [g.aux_sym_4985]; exact hq i) h f
  · have := V.aux_sym_7983 hτ p g (b := 1) (B := 1) (aux_eq_lem_9661 (R := F) ▸ aux_mem_lem_251) (Commute.one_right _) v
    simp only [aux_eq_lem_6269, map_one, mul_one] at this
    rw [this, (g.aux_sym_8639 hτ).2, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun φ _ => ((congrArg _ ?_).trans_le (c1 _)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((aux_sym_7990.aux_le_lem_10351 _ X).trans (aux_sym_9569 (by omega)))) (aux_sym_7990.aux_le_lem_9115 h₀ _)))
    generalize G.map (τ φ) *ᵥ v = u
    rw [aux_sym_248, pow_two, sum_mul_sum]
    simp only [smul_mul_smul_comm, trace_sum, trace_smul, dotProduct, mulVec, of_apply, mul_sum, smul_eq_mul, mul_assoc, mul_comm (trace _)]
  · obtain rfl : κ x = a' := lq.aux_sym_1952 (hκ x) ha' (congrArg _ h)
    exact ⟨aux_sym_1895, fun Z k => aux_sym_3131 hτ d fun φ => (hz₀ φ).trans (k ▸ (hz Z φ).symm)⟩
  · have := h_step_19428 1 1 (aux_eq_lem_9661 (R := F) ▸ aux_mem_lem_251)
    rw [trace_one, trace_one, Fintype.card_fin, Fintype.card_fin, mul_comm, mul_comm (D.n : ℚ)] at this
    exact_mod_cast this

end aux_sym_6671.aux_sym_6529.AuxNs502
