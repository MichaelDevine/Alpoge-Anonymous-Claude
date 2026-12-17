import Proofs.Scheme.SchemeNumberFieldMatrix6

namespace AuxNs4304

open AuxNs2092.K AuxNs1944 AuxNs372 aux_sym_2950.T aux_sym_1701 aux_sym_9917 aux_sym_4240 aux_sym_4240.aux_sym_7528 Matrix Module

open Polynomial IntermediateField in
private theorem galois_number_field_le_lem_2 (F : AuxStruct297) [NumberField F] :
    ∃ (L : AuxStruct297) (_ : NumberField L) (_ : IsGalois ℚ L), F ≤ L ∧ finrank ℚ L ≤ (finrank ℚ F).factorial := by
  classical
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ F
  have int : IsIntegral ℚ α := .of_finite ℚ α
  have sep := (minpoly.irreducible int).separable
  have := adjoin_rootSet_isSplittingField (IsAlgClosed.splits ((minpoly ℚ α).map (algebraMap ℚ aux_sym_4014)))
  have := IsSplittingField.finiteDimensional (adjoin ℚ ((minpoly ℚ α).rootSet aux_sym_4014)) (minpoly ℚ α)
  have : Fact ((minpoly ℚ α).map (algebraMap ℚ aux_sym_4014)).Splits := ⟨IsAlgClosed.splits _⟩
  refine ⟨adjoin ℚ ((minpoly ℚ α).rootSet aux_sym_4014), {}, .of_separable_splitting_field sep, ?_, ?_⟩
  · refine (lift_top ℚ F).ge.trans ?_
    rw [← hα, lift_adjoin_simple, adjoin_simple_le_iff]
    exact subset_adjoin _ _ ((mem_rootSet_of_ne (minpoly.ne_zero int)).2 (minpoly.aeval_algHom _ F.val α))
  · rw [(IsSplittingField.algEquiv _ (minpoly ℚ α)).toLinearEquiv.finrank_eq, ← Polynomial.Gal.card_of_separable sep]
    refine (Nat.card_le_card_of_injective _ (Polynomial.Gal.galActionHom_injective _ aux_sym_4014)).trans ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, card_rootSet_eq_natDegree sep this.1]
    exact Nat.factorial_le (minpoly.natDegree_le α)

variable {K : AuxStruct297} [NumberField K] {A : AuxNs4256 K} {e : aux_sym_4014 →+* ℂ} {g k N : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}
  {j : V (Fin g) →+ AuxStruct232 A e}

theorem galois_number_field_le_lem (t : aux_sym_1065 A Ω j) (k₀ : k ≠ 0) (exponent : ∀ l, j (k • aux_sym_5846 l) = 0) (N₀ : N ≠ 0) (h_step_21241 : 8 ∣ N) :
    ∃ (L : AuxStruct297) (_ : NumberField L) (_ : IsGalois ℚ L), K ≤ L ∧
      finrank ℚ L ≤ (((4 * N ^ 2 * k) ^ (2 * g)).factorial * finrank ℚ K * 16).factorial ∧
      ∀ (σ : RingAut ℂ) (hσ : ∀ z ∈ K, σ (e z) = e z), (∀ z ∈ L, σ (e z) = e z) → ∀ a a', IsRat a →
        aux_sym_4629 A hσ (j a) = j a' → ∃ t : ℂ, σ ∘ aux_sym_296 N Ω ((N : ℝ) • a) = t • aux_sym_296 N Ω ((N : ℝ) • a') := by
  have s := t.sg
  obtain ⟨ε, hε⟩ := aux_sym_4240.K.eq_of_ring_hom_complex_lem_32 e
  obtain ⟨_, _, X, π, aux_sym_8675, rfl, hπ⟩ := number_field_eq_of_matrix_complex_lem_2 t hε
  have T₀ : 4 * N ^ 2 * k ≠ 0 := by positivity
  have fin := aux_sym_2639.aux_lem_4415 aux_sym_1701.aux_sym_199 A T₀
  obtain ⟨L₁, _, le₁, aux_sym_3360, h_step_46062⟩ := AuxNs5712.number_field_finrank_iff_of_finset_lem
    (DistribMulAction.toAddMonoidEnd (AuxNs181 K) (AuxNs372.AuxStruct92 A)) fin (aux_sym_1701.aux_sym_199 _ A _ T₀).2.le (aux_sym_2639.finset_eq_lem_165 fin)
  obtain ⟨L₂, _, le₂, root, aux_sym_5474, -⟩ := AuxNs5712.number_field_finrank_le_lem_18 (K := L₁) (ζ := ε (1 / 8)) (N := 16) (by decide)
    (e.injective (by rw [map_pow, hε, map_one, ← zpow_natCast, ← eq_of_complex_lem_414,
      aux_sym_6445.eq_of_complex_lem_13 (t := 0) 1 (by push_cast; ring), aux_sym_6445.aux_eq_lem_5043]))
  obtain ⟨L, _, _, h_step_29018, h_step_55231⟩ := galois_number_field_le_lem_2 L₂
  rw [t.dim] at aux_sym_3360
  refine ⟨L, ‹_›, ‹_›, le₁.trans (le₂.trans h_step_29018), h_step_55231.trans (Nat.factorial_le
    (aux_sym_5474.trans (Nat.mul_le_mul_right _ aux_sym_3360))), fun σ hσ hL a a' r p => ?_⟩
  obtain ⟨γ, hγ⟩ := eq_of_ring_hom_complex_lem_51 e hσ
  replace hL (z) (m : z ∈ L₂) : γ.1 z = z := e.injective ((hγ z).symm.trans (hL z (h_step_29018 m)))
  have inj := AuxNs372.injective_of_ring_hom_lem_3 A (i := algebraMap K aux_sym_4014) e rfl
  have act (Q : AuxNs372.AuxStruct92 A) : aux_sym_4629 A hσ (AuxNs372.aux_sym_3628.map A e rfl Q) = AuxNs372.aux_sym_3628.map A e rfl (γ • Q) :=
    (aux_sym_4831.eq_of_ring_hom_lem_227 rfl _ _ (ring_hom_alg_hom_eq_lem_28 hσ) Q).trans (aux_sym_4831.eq_of_ring_hom_lem_227 (RingHom.ext fun z => (hγ z).symm) _ _ _ Q).symm
  have fix {n : ℕ} (d : n ∣ 4 * N ^ 2 * k) (Q : AuxNs372.AuxStruct92 A) (h : n • Q = 0) : γ • Q = Q :=
    (h_step_46062 γ).1 (fun z m => hL z (le₂ m)) Q (d.elim fun c q => by rw [q, mul_nsmul, h, nsmul_zero])
  have zero (a) (h : a ∈ aux_sym_1701.AuxStruct291 _) : π (k • a) = 0 := inj ((aux_iff_lem_303.1 (aux_iff_lem_2033.2 h)).elim fun l q => by
    rw [map_nsmul, map_nsmul, hπ, q, ← map_nsmul, exponent, map_zero])
  obtain ⟨c, θ, aux_sym_5355, law⟩ := (aux_sym_8675.aux_decl_215 k₀ zero).aux_decl_3
  obtain ⟨a, rfl⟩ := AuxNs4764.aux_eq_lem_13947 r
  obtain ⟨n, n₀, q⟩ := AuxNs4764.aux_lem_29426 a
  obtain ⟨U, ⟨-, u₁⟩, aux_sym_2424⟩ := law γ (aux_sym_8675.aux_sym_4565 k₀ zero (hL _ root) (fix (Nat.mul_dvd_mul_right
    ((h_step_21241.trans (dvd_pow_self N two_ne_zero)).mul_left 4) k))) (4 * N ^ 2 * n) (by positivity)
  replace aux_sym_2424 : ∀ a, (4 * N ^ 2 * n) • a ∈ aux_sym_1701.AuxStruct291 _ → γ • π a = π (U a) := fun a h => aux_sym_2424 a h ()
  have aux_sym_2332 := X.aux_sym_7835.aux_sym_2332 2 le_rfl
  have up {m n : ℕ} {a : aux_sym_9092 (Fin g)} (d : m ∣ n) (h : m • a ∈ aux_sym_1701.AuxStruct291 _) : n • a ∈ aux_sym_1701.AuxStruct291 _ :=
    d.elim fun c q => by rw [q, mul_nsmul]; exact nsmul_mem h c
  have one (a) (h : (4 * N ^ 2) • a ∈ aux_sym_1701.AuxStruct291 _) : U a - a ∈ aux_sym_1701.AuxStruct291 _ := aux_sym_8675.ker.1 (by
    rw [AddMonoidHom.mem_ker, map_sub, ← aux_sym_2424 a (up (dvd_mul_right _ _) h),
      fix dvd_rfl _ (by rw [← map_nsmul, mul_nsmul, zero _ h]), sub_self])
  have c₀ : c ≠ 0 := (aux_ne_zero_lem_413 aux_sym_5355 0).elim fun _ => left_ne_zero_of_mul
  have val (m a b) : aux_sym_317 m X.Ω (aux_sym_152 a) b = c * e (aux_sym_10744 m ε θ a b) := by
    rw [← aux_sym_4814.aux_eq_lem_11672, aux_sym_1701.aux_sym_10744, aux_sym_1701.aux_sym_10744, map_mul, aux_sym_5355.ex, aux_sym_5355.aux_sym_5344, mul_left_comm]
  replace q := up (dvd_mul_left n (4 * N ^ 2)) q
  have key (b) : σ (aux_sym_317 N X.Ω (aux_sym_152 a) b) = σ c / c * aux_sym_317 N X.Ω (aux_sym_152 (U a)) b := by
    obtain ⟨y, y₁, y₂, y₃⟩ := eq_of_linear_map_lem_24 aux_sym_2332 N₀ (fun x h => one x (up ⟨2, by ring⟩ h)) (MvpolyMatrixNs52.aux_mem_lem_1292 N₀ b)
    have aux_sym_5581 := up (n := 4 * N ^ 2 * n) ⟨4 * N * n, by ring⟩ (MvpolyMatrixNs52.aux_mem_lem_1292 N₀ b)
    have aux_sym_4055 : (4 * N ^ 2 * n) • N • a ∈ aux_sym_1701.AuxStruct291 _ := by rw [smul_comm]; exact nsmul_mem q N
    have aux_sym_9551 := (aux_lem_20576 s one_ne_zero).aux_sym_5201 (N • U a + aux_sym_9366 b) y y₁
    beta_reduce at aux_sym_9551
    rw [aux_sym_5355.aux_sym_5344, aux_sym_5355.aux_sym_5344, mul_left_comm, mul_right_inj' c₀, ← hε, ← map_mul, e.injective.eq_iff] at aux_sym_9551
    rw [val, val, map_mul, hγ, div_mul_eq_mul_div, mul_div_assoc, mul_div_cancel_left₀ _ c₀, aux_sym_10744, aux_sym_10744, map_mul γ.1,
      (u₁ _ aux_sym_5581).2 _ aux_sym_4055, (u₁ _ (by rw [smul_add]; exact add_mem aux_sym_4055 aux_sym_5581)).1, map_add, map_nsmul, y₂, ← add_assoc, aux_sym_9551,
      ← mul_assoc, ← aux_sym_2332.add, ← mul_one (ε (aux_sym_4960 (aux_sym_9366 b) _)), ← y₃, ← aux_sym_2332.add]
    congr 4
    simp only [aux_sym_4960, Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_comm (N • U a).1,
      dotProduct_comm (N • U a).2]
    ring
  obtain ⟨l, hl⟩ := aux_iff_lem_303.1 (t.ker.1 (show j (aux_sym_152 (U a) - a') = 0 by
    rw [map_sub, ← p, ← hπ, ← hπ, act, aux_sym_2424 a q, sub_self]))
  rw [sub_eq_iff_eq_add'.1 hl, s.aux_eq_lem_8871 (even_iff_two_dvd.2 (.trans (by decide) h_step_21241))] at key
  refine ⟨σ c / c * ex (N ^ 2 * sym a' (aux_sym_5846 l)), funext fun b => ?_⟩
  rw [Function.comp_apply, Pi.smul_apply, aux_eq_lem_13289 s, aux_eq_lem_13289 s, smul_eq_mul, mul_assoc]
  exact key b

end AuxNs4304
