import Proofs.General.AuxDefs6
import Proofs.Galois.GaloisNumberFieldMvpoly

set_option autoImplicit false
noncomputable section
namespace aux_sym_7646
open MvPolynomial NumberField Module
open aux_sym_4033 (AuxNs211 AuxNs32)
open aux_sym_4033.AuxNs4685 (aux_sym_207 eq_of_ring_hom_lem_336 aux_eq_lem_2601)

namespace GaloisNumberFieldNs19
variable {L : Type} [Field L] {H H' : ℝ} {x : L}

theorem mono (h : AuxNs211 H x) (l : H ≤ H') : AuxNs211 H' x := ⟨h.1, fun ι => (h.2 ι).trans l⟩
theorem conj (h : AuxNs211 H x) (f : L →+* L) : AuxNs211 H (f x) := ⟨h.1.map f.toIntAlgHom, fun ι => h.2 (ι.comp f)⟩
theorem size (h : AuxNs211 H x) (l : 1 ≤ H) : AuxNs32 H x := ⟨⟨1, one_pos, by simpa using l, by simpa using h.1⟩, h.2⟩

theorem den {ι : Type} [Fintype ι] {y : ι → L} {n : ℕ} (c : Fintype.card ι ≤ n) (h0 : 0 ≤ H) (h : ∀ i, AuxNs32 H (y i)) :
    ∃ b : ℕ, 0 < b ∧ (b : ℝ) ≤ ((1 : ℕ) + H) ^ n ∧ ∀ i, IsIntegral ℤ ((b : L) * y i) := by
  choose b aux_sym_3389 aux_sym_8407 aux_sym_6691 using fun i => (h i).1
  refine ⟨∏ i, b i, Finset.prod_pos fun i _ => aux_sym_3389 i, ?_, fun i => ?_⟩
  · rw [Nat.cast_prod, Nat.cast_one]
    calc ∏ i, (b i : ℝ) ≤ ∏ _i : ι, (1 + H) := Finset.prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) fun i _ => by linarith [aux_sym_8407 i]
      _ = (1 + H) ^ Fintype.card ι := by rw [Finset.prod_const, Finset.card_univ]
      _ ≤ _ := pow_le_pow_right₀ (by linarith) c
  · obtain ⟨e, he⟩ := Finset.dvd_prod_of_mem b (Finset.mem_univ i)
    have q := (aux_sym_6691 i).nsmul e
    rwa [nsmul_eq_mul, ← mul_assoc, ← Nat.cast_mul, mul_comm e, ← he] at q

theorem eq_of_matrix_lem_466 (aux_sym_9404 : derivationMvpolyMatrixDef_5) {s N : ℕ} (h : GL (Fin N) L) (w : Matrix (Fin N) (Fin N) L) (F : aux_sym_6570 s N L) :
    aux_sym_6299 ((h⁻¹).val * w) (aux_sym_6299 h.val F) = aux_sym_6299 w F := by
  rw [(aux_sym_9404 s N L F).2.1, ← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]

theorem aux_sym_216 (aux_sym_9404 : derivationMvpolyMatrixDef_5) (sh : aux_sym_4033.numberFieldFinrankAlgHomDef_4) (de : aux_sym_4033.AuxNs279) (aux_sym_8265 : ringHomDef_35) (fl : algHomComapDef) (sf : auxDef_3903) (aux_sym_1289 : numberFieldDetFinrankDef)
    (ta : AuxNs5212) (sl : aux_decl_493) {a : ℕ} (ha : 0 < a) (b s N n d r : ℕ) : ∃ c₂ c₃ c₄ h_step_17870 : ℕ, ∀ (K L : Type) [Field K] [NumberField K]
      [Field L] [NumberField L] [Algebra K L] [IsGalois ℚ L] (M : ℕ) (H : ℝ) (F : aux_sym_6570 s N K) (h : GL (Fin N) L), finrank ℚ L ≤ r →
      0 < M → 1 ≤ H → AuxNs2921 n d a b F → (∀ O : ValuationSubring K, O.valuation (M : K) = 1 → comapDef_7 n d a b O F) →
      (∀ α, AuxNs211 H ((aux_sym_6299 h.val (map (algebraMap K L) F)).coeff α)) → ∃ g : GL (Fin N) K, ∀ α, AuxNs211 (c₂ * (H + h_step_17870 *
        ((1 : ℕ) + c₃ * H ^ c₃) ^ (r * (N * N)) * (c₄ * H ^ c₄) * ((M : ℝ) * |(discr K : ℝ)|) * (c₃ * H ^ c₃)) ^ c₂)
          ((aux_sym_6299 g.val F).coeff α) := by
  obtain ⟨c₂, h2⟩ := sl.2 s N d
  obtain ⟨c₃, h3⟩ := aux_sym_1289 s N d r
  obtain ⟨c₄, h4⟩ := ta s N n d a b r
  obtain ⟨h_step_17870, h5⟩ := de N r
  refine ⟨c₂, c₃, c₄, h_step_17870, ?_⟩
  intro K L _ _ _ _ _ _ M H F h hr hM hH hF hG hT
  have h_step_8519 : (0 : ℝ) ≤ H := by linarith
  have hF' : AuxNs2921 n d a b (map (algebraMap K L) F) := ((aux_sym_8265 s N n d a b K F).2 L _).2 hF
  have hF0 : AuxNs2921 n d a b (aux_sym_6299 h.val (map (algebraMap K L) F)) := (((aux_sym_8265 s N n d a b L _).1 hF').1 h).1
  have z : ∀ p : (L ≃ₐ[K] L) × Fin N × Fin N, AuxNs32 (c₃ * H ^ c₃) (((h⁻¹).val * h.val.map p.1) p.2.1 p.2.2) := by
    rintro ⟨σ, i, j⟩
    let f : L →+* L := (σ : L →+* L)
    have e0 : map f (map (algebraMap K L) F) = map (algebraMap K L) F := by
      rw [map_map]
      congr 2
      ext x
      exact σ.commutes x
    let u : GL (Fin N) L := h⁻¹ * Matrix.GeneralLinearGroup.map f h
    have aux_sym_538 : u.val = (h⁻¹).val * h.val.map f := rfl
    have e1 : aux_sym_6299 u.val (aux_sym_6299 h.val (map (algebraMap K L) F)) = map f (aux_sym_6299 h.val (map (algebraMap K L) F)) := by
      rw [aux_sym_538, eq_of_matrix_lem_466 aux_sym_9404, ((aux_sym_9404 s N L _).2.2.2.2.2.1 L f).1, e0]
    exact h3 L _ u H hr hH hF0.aux_sym_3079 hF0.trans (fun α => ⟨size (hT α) hH, by
      rw [e1, coeff_map]
      exact size (conj (hT α) f) hH⟩) i j
  have : Module.Finite K L := Module.Finite.right ℚ K L
  obtain ⟨t, t0, t1, t2⟩ := den (n := r * (N * N)) (by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
    refine Nat.mul_le_mul_right _ (AlgEquiv.card_le.trans (le_trans ?_ hr))
    rw [← finrank_mul_finrank ℚ K L]
    exact Nat.le_mul_of_pos_left _ finrank_pos) (by positivity) z
  obtain ⟨D, hD, h_step_44809, hW⟩ := h4 L _ H hr hH hF0 hT
  obtain ⟨γ, hγ⟩ := h5 K L h t (M * D) (c₃ * H ^ c₃) hr t0 (Nat.mul_pos hM hD) (fun σ i j => ⟨t2 (σ, i, j), (z (σ, i, j)).2⟩) (by
    intro O hO
    rw [Nat.cast_mul] at hO
    obtain ⟨v1, v2⟩ := aux_eq_lem_2601 O _ _ (natCast_mem O M) (natCast_mem O D) hO
    have := sl.1 L O
    exact (sf s N n d a b L O _ 1 h ha hF.pos hF'.aux_sym_3079 (((fl s N n d a b K _ F hF.aux_sym_3079).2.2
      (hG _ (eq_of_ring_hom_lem_336 O _ _ (by rw [map_natCast]; exact v1)))).2.2 L O rfl)
      (by rw [Units.val_one, C_1, one_mul]; exact hW O v2)).2 rfl)
  refine ⟨γ, fun α => ((sh K _).2.2 L _).2.1 ?_⟩
  rw [← coeff_map, ((aux_sym_9404 s N K F).2.2.2.2.2.1 L (algebraMap K L)).1, ← eq_of_matrix_lem_466 aux_sym_9404 h]
  refine (h2 L _ _ hF0.aux_sym_3079 (hH.trans (le_add_of_nonneg_right (by positivity)))).1 _
    (fun α => mono (hT α) (le_add_of_nonneg_right (by positivity))) (fun i j => mono (hγ i j) ?_) α
  have h7 := mul_le_mul t1 h_step_44809 (Nat.cast_nonneg D) (by positivity)
  have h_step_21241 := mul_le_mul_of_nonneg_left h7 (show (0 : ℝ) ≤ h_step_17870 * ((M : ℝ) * |(discr K : ℝ)|) * (c₃ * H ^ c₃) by positivity)
  rw [Nat.cast_mul]
  generalize (((1 : ℕ) : ℝ) + c₃ * H ^ c₃) ^ (r * (N * N)) = A at h_step_21241 ⊢
  linarith

end GaloisNumberFieldNs19

theorem aux_lem_17777 : AuxStruct206 → aux_sym_4033.numberFieldIdealFinsetDef_2 → aux_sym_4033.numberFieldFinrankAlgHomDef_4 → aux_sym_4033.AuxNs279 → aux_sym_4033.galoisNumberFieldFinrankDef_15 → ringHomDef_35 → algHomComapDef → auxDef_3903 → auxDef_10600 →
    numberFieldDetFinrankDef → AuxNs5212 → aux_decl_493 → ∀ a b, 0 < a → numberFieldFinrankDef_100 a b → AuxNs2143 a b := by
  intro k _ sh de aux_sym_6347 aux_sym_8265 fl sf fg aux_sym_1289 ta sl a b ha ge s N n d r
  have aux_sym_9404 := k.aux_sym_6299
  obtain ⟨q, q0, hq⟩ := fg s N d
  obtain ⟨c₀, h0⟩ := ge s N n d r
  obtain ⟨c₁, h1⟩ := aux_sym_6347 c₀
  obtain ⟨c₆, aux_sym_10106⟩ := sl.2 s N d
  obtain ⟨c₂, c₃, c₄, h_step_17870, h3⟩ := GaloisNumberFieldNs19.aux_sym_216 aux_sym_9404 sh de aux_sym_8265 fl sf aux_sym_1289 ta sl ha b s N n d c₁
  have h_step_46027 : aux_sym_207 fun X => (c₆ : ℝ) * ((c₀ : ℝ) * ((q : ℝ) * X) ^ c₀) ^ c₆ :=
    (aux_sym_207.const c₆).mul (((aux_sym_207.const c₀).mul (((aux_sym_207.const q).mul aux_sym_207.aux_decl_6).pow c₀)).pow c₆)
  have aux_sym_838 := (aux_sym_207.const c₃).mul (h_step_46027.pow c₃)
  obtain ⟨c, hc⟩ := (aux_sym_207.const c₂).mul ((h_step_46027.add (((((aux_sym_207.const h_step_17870).mul (((aux_sym_207.const 1).add aux_sym_838).pow (c₁ * (N * N)))).mul
    ((aux_sym_207.const c₄).mul (h_step_46027.pow c₄))).mul aux_sym_207.aux_decl_6).mul aux_sym_838)).pow c₂)
  refine ⟨c, ?_⟩
  intro K _ _ hr M F hM hF hG
  obtain ⟨L, _, _, _, g, hL, hS⟩ := h0 K hr (q * M) F (Nat.mul_pos q0 hM) hF fun O hO => by
    rw [Nat.cast_mul] at hO
    obtain ⟨v1, v2⟩ := aux_eq_lem_2601 O _ _ (natCast_mem O q) (natCast_mem O M) hO
    exact hq n a b K O F ha v1 hF (hG O v2)
  rw [Nat.cast_mul, mul_assoc] at hS
  obtain ⟨L', _, _, _, h_step_50758, hL'⟩ := h1 L hL
  letI : Algebra K L' := ((algebraMap L L').comp (algebraMap K L)).toAlgebra
  have eK : algebraMap K L' = (algebraMap L L').comp (algebraMap K L) := rfl
  have hX : (1 : ℝ) ≤ (M : ℝ) * |(discr K : ℝ)| := by
    have a1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have a2 : (1 : ℝ) ≤ |(discr K : ℝ)| := by
      have := Int.one_le_abs (discr_ne_zero K)
      exact_mod_cast this
    exact one_le_mul_of_one_le_of_one_le a1 a2
  have hc0 : (1 : ℝ) ≤ c₀ := by
    have := (finrank_pos (R := ℚ) (M := L)).trans_le hL
    exact_mod_cast this
  have hH : (1 : ℝ) ≤ c₀ * ((q : ℝ) * ((M : ℝ) * |(discr K : ℝ)|)) ^ c₀ :=
    one_le_mul_of_one_le_of_one_le hc0 (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by exact_mod_cast q0) hX))
  have hF' : auxDef_4469 d (map (algebraMap K L') F) := ((aux_sym_9404 s N K F).2.2.2.2.2.1 L' _).2.2.2.2 d hF.aux_sym_3079
  let g' : GL (Fin N) L' := Matrix.GeneralLinearGroup.map (algebraMap L L') g
  have e1 : aux_sym_6299 g'.val (map (algebraMap K L') F) = map (algebraMap L L') (aux_sym_6299 g.val (map (algebraMap K L) F)) := by
    rw [((aux_sym_9404 s N L _).2.2.2.2.2.1 L' _).1, map_map, eK]
    rfl
  obtain ⟨t, ht, h_step_9845, hT⟩ := (aux_sym_10106 L' (aux_sym_6299 g'.val (map (algebraMap K L') F)) _ (((aux_sym_9404 s N L' _).2.2.2.1 d hF').1 _) hH).2 hF.pos (by
    intro α
    rw [e1, coeff_map]
    exact ((sh L _).2.2 L' _).1.2 (hS α))
  have hb' : (t : L') ≠ 0 := Nat.cast_ne_zero.2 ht.ne'
  let h : GL (Fin N) L' := ⟨(t : L') • g'.val, (t : L')⁻¹ • (g'⁻¹).val, by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hb', one_smul, Units.mul_inv], by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hb', one_smul, Units.inv_mul]⟩
  rw [← ((aux_sym_9404 s N L' _).2.2.2.1 d hF').2.1] at hT
  obtain ⟨γ, hγ⟩ := h3 K L' M _ F h hL' hM (le_trans (by exact_mod_cast ht) h_step_9845) hF hG hT
  exact ⟨γ, fun α => GaloisNumberFieldNs19.mono (hγ α) (hc _ hX).2⟩

end aux_sym_7646
