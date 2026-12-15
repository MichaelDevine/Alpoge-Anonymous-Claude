module
public import Proofs.AbelianHeights.ConvexMeasureNs62AbelianHeightsEqPart12
public import Proofs.MatrixLinear.ConvexMeasureNs62MatrixLinearEqPart5
public import Proofs.ArtinGalois.ConvexMeasureNs62ArtinGaloisEqPart8
public import Proofs.AbelianHeights.ConvexMeasureNs62DetNeZero
public import Proofs.AbelianHeights.ConvexMeasureNs62ZmodEq1028

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type}
  [Field L] [NumberField L]

private theorem artin_galois_eq_of_galois_lem_20 [IsGalois ℚ L] (a b : F →+* L) :
    ∃ s : L ≃ₐ[ℚ] L, (s : L →+* L).comp a = b := by
  let χ : a.toRatAlgHom.fieldRange ≃ₐ[ℚ] b.toRatAlgHom.fieldRange :=
    (AlgHom.equivFieldRange a.toRatAlgHom).symm.trans (AlgHom.equivFieldRange b.toRatAlgHom)
  refine ⟨χ.liftNormal L, RingHom.ext fun y => ?_⟩
  have h := χ.liftNormal_commutes L (AlgHom.equivFieldRange a.toRatAlgHom y)
  have hχ : χ (AlgHom.equivFieldRange a.toRatAlgHom y) = AlgHom.equivFieldRange b.toRatAlgHom y := by
    simp [χ]
  rw [hχ] at h
  exact h

omit [NumberField F] in
private theorem det_eq_lem_304 (f : Frame W p L) (s : L ≃ₐ[ℚ] L) (a : F →+* L) :
    (f.J ((s : L →+* L).comp a)).det = (f.J a).det := by
  have hS := det_ne_zero_lem_92 f s a
  rcases f.prop_fld_830 s a with h | h
  · have h' := congrArg Matrix.det h
    rw [Matrix.det_mul, Matrix.det_mul] at h'
    exact mul_left_cancel₀ hS (by linear_combination -h')
  · have h' := congrArg Matrix.det h
    rw [Matrix.det_mul, Matrix.det_neg, Matrix.det_mul] at h'
    norm_num at h'
    exact mul_left_cancel₀ hS (by linear_combination -h')

private abbrev artinGaloisDef_1468 : MulAction (L ≃ₐ[ℚ] L) (F →+* L) where
  smul s a := (s : L →+* L).comp a
  one_smul _ := RingHom.ext fun _ => rfl
  mul_smul _ _ _ := RingHom.ext fun _ => rfl

private def artinGaloisDef_760 (a b : F →+* L) : Subgroup (L ≃ₐ[ℚ] L) :=
  letI := artinGaloisDef_1468 (F := F) (L := L)
  MulAction.stabilizer (L ≃ₐ[ℚ] L) (a, b)

omit [NumberField F] in
private theorem artin_galois_iff_lem_660 {a b : F →+* L} {s : L ≃ₐ[ℚ] L} :
    s ∈ artinGaloisDef_760 a b ↔ (s : L →+* L).comp a = a ∧ (s : L →+* L).comp b = b := by
  let _ := artinGaloisDef_1468 (F := F) (L := L)
  exact MulAction.mem_stabilizer_iff.trans Prod.ext_iff

private theorem artin_galois_le_of_finrank_lem (a b : F →+* L) {d : ℕ} (hd : finrank ℚ F ≤ d) :
    (artinGaloisDef_760 a b).index ≤ d ^ 2 := by
  let _ := artinGaloisDef_1468 (F := F) (L := L)
  have : Finite (F →+* L) := Finite.of_equiv _ (RingHom.equivRatAlgHom F L).symm
  have hc : Nat.card (F →+* L) ≤ d :=
    (Nat.card_congr (RingHom.equivRatAlgHom F L)).trans_le ((card_algHom_le_finrank ℚ F L).trans hd)
  change (MulAction.stabilizer (L ≃ₐ[ℚ] L) (a, b)).index ≤ d ^ 2
  rw [MulAction.index_stabilizer]
  calc (MulAction.orbit (L ≃ₐ[ℚ] L) (a, b)).ncard ≤ Nat.card ((F →+* L) × (F →+* L)) :=
        Set.ncard_le_card _
    _ = Nat.card (F →+* L) * Nat.card (F →+* L) := Nat.card_prod _ _
    _ ≤ d * d := Nat.mul_le_mul hc hc
    _ = d ^ 2 := (sq d).symm

private theorem finrank_eq_of_galois_lem [IsGalois ℚ L] (H : Subgroup (L ≃ₐ[ℚ] L)) :
    finrank ℚ (IntermediateField.fixedField H) = H.index := by
  have h2 := Module.finrank_mul_finrank ℚ (IntermediateField.fixedField H) L
  have hpos : 0 < Nat.card H := Nat.card_pos
  rw [IntermediateField.finrank_fixedField_eq_card H, ← IsGalois.card_aut_eq_finrank ℚ L,
    ← H.card_mul_index] at h2
  exact Nat.eq_of_mul_eq_mul_right hpos (h2.trans (mul_comm _ _))

private theorem artin_galois_not_of_matrix_det_lem (hp : p ≠ 2) {A J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (hA : A.det ≠ 0) (matrix_eq_zero_lem_168 : J.det ≠ 0) (h₁ : A * J = J * A) (h₂ : A * J = -(J * A)) : False := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h')
  have h0 : (2 : ZMod p) • (J * A) = 0 := by
    rw [two_smul]
    nth_rewrite 1 [← h₁]
    rw [h₂, neg_add_cancel]
  have h_mem_hyp_3576 : J * A = 0 := (smul_eq_zero.mp h0).resolve_left h2
  have h' := congrArg Matrix.det h_mem_hyp_3576
  rw [Matrix.det_mul, Matrix.det_zero] at h'
  exact mul_ne_zero matrix_eq_zero_lem_168 hA h'

private theorem artin_galois_eq_of_matrix_det_lem_6 {T Y g J : Matrix (Fin 2) (Fin 2) (ZMod p)} {k : ZMod p}
    (hT : T.det ≠ 0) (hY : Y.det ≠ 0) (h : T * Y = k • (Y * g))
    (hn : T * J = J * T ∨ T * J = -(J * T)) :
    g * (Y⁻¹ * J * Y) = Y⁻¹ * J * Y * g ∨ g * (Y⁻¹ * J * Y) = -(Y⁻¹ * J * Y * g) := by
  have h_mem_hyp_1758 : IsUnit Y.det := isUnit_iff_ne_zero.mpr hY
  have h_le_hyp_6506 : Y⁻¹ * Y = 1 := Matrix.nonsing_inv_mul Y h_mem_hyp_1758
  have h_step_hyp_17328 : Y * Y⁻¹ = 1 := Matrix.mul_nonsing_inv Y h_mem_hyp_1758
  have hk : k ≠ 0 := by
    rintro rfl
    rw [zero_smul] at h
    have h' := congrArg Matrix.det h
    rw [Matrix.det_mul, Matrix.det_zero] at h'
    exact mul_ne_zero hT hY h'
  have hg : g = k⁻¹ • (Y⁻¹ * T * Y) := by
    rw [Matrix.mul_assoc, h, Matrix.mul_smul, ← Matrix.mul_assoc, h_le_hyp_6506, Matrix.one_mul, smul_smul,
      inv_mul_cancel₀ hk, one_smul]
  have hc : ∀ X Z : Matrix (Fin 2) (Fin 2) (ZMod p), Y⁻¹ * X * Y * (Y⁻¹ * Z * Y) = Y⁻¹ * (X * Z) * Y := by
    intro X Z
    rw [show Y⁻¹ * X * Y * (Y⁻¹ * Z * Y) = Y⁻¹ * X * (Y * Y⁻¹) * Z * Y by simp only [Matrix.mul_assoc],
      h_step_hyp_17328, Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  rw [hg, Matrix.smul_mul, Matrix.mul_smul, hc, hc]
  rcases hn with hn | hn
  · left
    rw [hn]
  · right
    rw [hn, Matrix.mul_neg, Matrix.neg_mul, smul_neg]

private theorem artin_galois_le_of_matrix_det_lem (hp : p ≠ 2) {Γ : Type} [Group Γ]
    (g : Γ → Matrix (Fin 2) (Fin 2) (ZMod p)) (J : Matrix (Fin 2) (Fin 2) (ZMod p)) (matrix_eq_zero_lem_168 : J.det ≠ 0)
    (hg : ∀ s, (g s).det ≠ 0)
    (hmul : ∀ s t, ∃ ε : ZMod p, (ε = 1 ∨ ε = -1) ∧ g (s * t) = ε • (g s * g t))
    (hn : ∀ s, g s * J = J * g s ∨ g s * J = -(J * g s)) :
    ∃ K : Subgroup Γ, K.index ≤ 2 ∧ ∀ s ∈ K, g s * J = J * g s := by
  have h_step_hyp_31332 : ∀ A C : Matrix (Fin 2) (Fin 2) (ZMod p), A * J = J * A → C * J = J * C →
      A * C * J = J * (A * C) := by
    intro A C hA hC
    rw [Matrix.mul_assoc, hC, ← Matrix.mul_assoc, hA, Matrix.mul_assoc]
  have hNN : ∀ A C : Matrix (Fin 2) (Fin 2) (ZMod p), A * J = -(J * A) → C * J = -(J * C) →
      A * C * J = J * (A * C) := by
    intro A C hA hC
    rw [Matrix.mul_assoc, hC, Matrix.mul_neg, ← Matrix.mul_assoc, hA, Matrix.neg_mul, neg_neg,
      Matrix.mul_assoc]
  have h_det_le_hyp : ∀ A C : Matrix (Fin 2) (Fin 2) (ZMod p), A * J = J * A → C * J = -(J * C) →
      A * C * J = -(J * (A * C)) := by
    intro A C hA hC
    rw [Matrix.mul_assoc, hC, Matrix.mul_neg, ← Matrix.mul_assoc, hA, Matrix.mul_assoc]
  have h_ne_zero_hyp_828 : ∀ A C : Matrix (Fin 2) (Fin 2) (ZMod p), A * J = -(J * A) → C * J = J * C →
      A * C * J = -(J * (A * C)) := by
    intro A C hA hC
    rw [Matrix.mul_assoc, hC, ← Matrix.mul_assoc, hA, Matrix.neg_mul, Matrix.mul_assoc]
  have hsC : ∀ (ε : ZMod p) (A : Matrix (Fin 2) (Fin 2) (ZMod p)), A * J = J * A →
      ε • A * J = J * (ε • A) := by
    intro ε A hA
    rw [Matrix.smul_mul, Matrix.mul_smul, hA]
  have hsN : ∀ (ε : ZMod p) (A : Matrix (Fin 2) (Fin 2) (ZMod p)), A * J = -(J * A) →
      ε • A * J = -(J * (ε • A)) := by
    intro ε A hA
    rw [Matrix.smul_mul, Matrix.mul_smul, hA, smul_neg]
  have hex : ∀ s, g s * J = J * g s → g s * J = -(J * g s) → False := fun s h₁ h₂ =>
    artin_galois_not_of_matrix_det_lem hp (hg s) matrix_eq_zero_lem_168 h₁ h₂
  have h_step_hyp_46576 : ∀ s t, (g s * J = J * g s ↔ g t * J = J * g t) → g (s * t) * J = J * g (s * t) := by
    intro s t hst
    obtain ⟨ε, -, h⟩ := hmul s t
    rw [h]
    rcases hn s with hs | hs
    · exact hsC ε _ (h_step_hyp_31332 _ _ hs (hst.mp hs))
    · rcases hn t with ht | ht
      · exact (hex s (hst.mpr ht) hs).elim
      · exact hsC ε _ (hNN _ _ hs ht)
  have h_step_hyp_60328 : ∀ s t, g s * J = J * g s → g t * J = -(J * g t) →
      g (s * t) * J = -(J * g (s * t)) := by
    intro s t hs ht
    obtain ⟨ε, -, h⟩ := hmul s t
    rw [h]
    exact hsN ε _ (h_det_le_hyp _ _ hs ht)
  have h_step_hyp_42568 : ∀ s t, g s * J = -(J * g s) → g t * J = J * g t →
      g (s * t) * J = -(J * g (s * t)) := by
    intro s t hs ht
    obtain ⟨ε, -, h⟩ := hmul s t
    rw [h]
    exact hsN ε _ (h_ne_zero_hyp_828 _ _ hs ht)
  have h1 : g 1 * J = J * g 1 := by
    have h := h_step_hyp_46576 1 1 Iff.rfl
    rwa [one_mul] at h
  have hinv : ∀ s, g s⁻¹ * J = J * g s⁻¹ ↔ g s * J = J * g s := by
    intro s
    constructor
    · intro h
      rcases hn s with hs | hs
      · exact hs
      · have h' := h_step_hyp_60328 s⁻¹ s h hs
        rw [inv_mul_cancel] at h'
        exact (hex 1 h1 h').elim
    · intro h
      rcases hn s⁻¹ with hs | hs
      · exact hs
      · have h' := h_step_hyp_42568 s⁻¹ s hs h
        rw [inv_mul_cancel] at h'
        exact (hex 1 h1 h').elim
  let K : Subgroup Γ :=
    { carrier := {s | g s * J = J * g s}
      mul_mem' := fun {s t} hs ht => h_step_hyp_46576 s t (iff_of_true hs ht)
      one_mem' := h1
      inv_mem' := fun {s} hs => (hinv s).mpr hs }
  refine ⟨K, ?_, fun s hs => hs⟩
  by_cases core_arithmetic_eq_lem_7230 : ∀ s, g s * J = J * g s
  · rw [show K = ⊤ from eq_top_iff.mpr fun s _ => core_arithmetic_eq_lem_7230 s, Subgroup.index_top]
    norm_num
  push Not at core_arithmetic_eq_lem_7230
  obtain ⟨x, hx⟩ := core_arithmetic_eq_lem_7230
  have hsurj : Function.Surjective fun c : Bool => cond c (x : Γ ⧸ K) ((1 : Γ) : Γ ⧸ K) := by
    intro q
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
    by_cases hy : g y * J = J * g y
    · refine ⟨false, QuotientGroup.eq.mpr ?_⟩
      show g (1⁻¹ * y) * J = J * g (1⁻¹ * y)
      rw [inv_one, one_mul]
      exact hy
    · refine ⟨true, QuotientGroup.eq.mpr ?_⟩
      exact h_step_hyp_46576 _ _ (iff_of_false (fun h => hx ((hinv x).mp h)) hy)
  rw [Subgroup.index_eq_card]
  calc Nat.card (Γ ⧸ K) ≤ Nat.card Bool := Nat.card_le_card_of_surjective _ hsurj
    _ = 2 := by simp

private theorem artin_galois_eq_of_finrank_matrix_lem {B : ℕ → ℕ} (hB : FinrankStruct136 B) (f : Frame W p L)
    (hΔ : W.Δ ≠ 0) (hj : jInv W ≠ 0) (hj' : jInv W ≠ 1728) (abs_eq_lem_1044 : IsAbelianHeightsExistsPred52 W) {d : ℕ}
    (hd : finrank ℚ F ≤ d) (hp : 1000 ≤ p) (h_step_hyp_24618 : 1000 * B (60 * d ^ 2) < p) (a b : F →+* L)
    {Y : Matrix (Fin 2) (Fin 2) (ZMod p)} (hY : Y.det ≠ 0)
    (hrel : ∀ s ∈ artinGaloisDef_760 a b, ∃ k : ZMod p, f.S s b * Y = k • (Y * f.S s a)) :
    Y * f.J a = f.J b * Y ∨ Y * f.J a = -(f.J b * Y) := by
  have := f.galois_finrank_exists_lem_2
  have hp2 : p ≠ 2 := by omega
  have h_mem_hyp_1758 : IsUnit Y := (Matrix.isUnit_iff_isUnit_det Y).mpr (isUnit_iff_ne_zero.mpr hY)
  have h_le_hyp_6506 : Y * Y⁻¹ = 1 := Matrix.mul_nonsing_inv Y (isUnit_iff_ne_zero.mpr hY)
  have h_det_le_hyp_6 : (f.J b).det = (f.J a).det := by
    obtain ⟨s₀, rfl⟩ := artin_galois_eq_of_galois_lem_20 a b
    exact det_eq_lem_304 f s₀ a
  have matrix_eq_zero_lem_168 : ∀ c, (f.J c).det ≠ 0 := fun c => by simpa using (f.core_arithmetic_eq_lem_24226 c).2 0
  have h_matrix_det_eq_hyp : (Y⁻¹ * f.J b * Y).det = (f.J a).det := by rw [Matrix.det_conj' h_mem_hyp_1758, h_det_le_hyp_6]
  have h_step_hyp_12320 : MatrixLinearNs2686 (Y⁻¹ * f.J b * Y) := by
    refine ⟨?_, fun x => ?_⟩
    · rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, h_le_hyp_6506, Matrix.one_mul]
      exact (f.core_arithmetic_eq_lem_24226 b).1
    · rw [Matrix.det_conj' h_mem_hyp_1758]
      exact (f.core_arithmetic_eq_lem_24226 b).2 x
  have hG : ∀ s : artinGaloisDef_760 a b, (s : L →+* L).comp a = a ∧ (s : L →+* L).comp b = b :=
    fun s => artin_galois_iff_lem_660.mp s.2
  have hmul : ∀ s t : artinGaloisDef_760 a b, ∃ ε : ZMod p, (ε = 1 ∨ ε = -1) ∧
      f.S ↑(s * t) a = ε • (f.S s a * f.S t a) := by
    intro s t
    obtain ⟨ε, hε, h⟩ := zmod_eq_lem_1028 f hj hj' hp s t a
    rw [(hG t).1] at h
    exact ⟨ε, hε, h⟩
  obtain ⟨K₁, hK₁, h_step_hyp_8696⟩ := artin_galois_le_of_matrix_det_lem hp2 (fun s : artinGaloisDef_760 a b => f.S s a)
    (f.J a) (matrix_eq_zero_lem_168 a) (fun s => det_ne_zero_lem_92 f s a) hmul fun s => by
      have h := f.prop_fld_830 s a
      rwa [(hG s).1] at h
  obtain ⟨K₂, hK₂, h_step_hyp_18642⟩ := artin_galois_le_of_matrix_det_lem hp2 (fun s : artinGaloisDef_760 a b => f.S s a)
    (Y⁻¹ * f.J b * Y) (h_matrix_det_eq_hyp ▸ matrix_eq_zero_lem_168 a) (fun s => det_ne_zero_lem_92 f s a) hmul fun s => by
      obtain ⟨k, hk⟩ := hrel s s.2
      have h := f.prop_fld_830 s b
      rw [(hG s).2] at h
      exact artin_galois_eq_of_matrix_det_lem_6 (det_ne_zero_lem_92 f s b) hY hk h
  have h_step_hyp_58324 : ((K₁ ⊓ K₂).map (artinGaloisDef_760 a b).subtype).index ≤ 4 * d ^ 2 := by
    rw [Subgroup.index_map_subtype]
    calc (K₁ ⊓ K₂).index * (artinGaloisDef_760 a b).index ≤ (2 * 2) * d ^ 2 :=
          Nat.mul_le_mul (Subgroup.index_inf_le.trans (Nat.mul_le_mul hK₁ hK₂))
            (artin_galois_le_of_finrank_lem a b hd)
      _ = 4 * d ^ 2 := by norm_num
  have IsPolyCoeffNatDegLePred6 : finrank ℚ (IntermediateField.fixedField ((K₁ ⊓ K₂).map (artinGaloisDef_760 a b).subtype)) ≤
      60 * d ^ 2 := by
    rw [finrank_eq_of_galois_lem]
    omega
  by_cases mvpoly_poly_supp_mem_lem_114 : ∀ s ∈ (K₁ ⊓ K₂).map (artinGaloisDef_760 a b).subtype, IsZmodMatrixZmodExistsPred (f.S s a)
  · exfalso
    have h := artin_galois_le_of_finrank_lem_2 hB f hΔ hj hj' abs_eq_lem_1044 hp a _
      (fun s hs => ⟨(artin_galois_iff_lem_660.mp (Subgroup.map_subtype_le _ hs)).1, mvpoly_poly_supp_mem_lem_114 s hs⟩) IsPolyCoeffNatDegLePred6
    omega
  push Not at mvpoly_poly_supp_mem_lem_114
  obtain ⟨_, hs, hns⟩ := mvpoly_poly_supp_mem_lem_114
  obtain ⟨t, ⟨ht₁, ht₂⟩, rfl⟩ := Subgroup.mem_map.mp hs
  rcases matrix_linear_eq_of_matrix_det_lem_52 hp2 (f.core_arithmetic_eq_lem_24226 a) h_step_hyp_12320 h_matrix_det_eq_hyp (h_step_hyp_8696 t ht₁) (h_step_hyp_18642 t ht₂)
    hns with h | h
  · left
    rw [← h, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h_le_hyp_6506, Matrix.one_mul]
  · right
    rw [← neg_neg (f.J a), ← h, Matrix.mul_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h_le_hyp_6506,
      Matrix.one_mul]

theorem zmod_eq_of_finrank_matrix_lem {B : ℕ → ℕ} (hB : FinrankStruct136 B) (f : Frame W p L) (hΔ : W.Δ ≠ 0)
    (hj : jInv W ≠ 0) (hj' : jInv W ≠ 1728) (abs_eq_lem_1044 : IsAbelianHeightsExistsPred52 W) {d : ℕ} (hd : finrank ℚ F ≤ d)
    (hp : 1000 ≤ p) (h_step_hyp_24618 : 1000 * B (60 * d ^ 2) < p) (a b : F →+* L) {X₀ : Matrix (Fin 2) (Fin 2) ℤ}
    (h_step_hyp_40824 : CoreArithmeticNs3616 X₀ (f.τ a) (f.τ b)) (hgen : ∀ X, CoreArithmeticNs3616 X (f.τ a) (f.τ b) → ∃ k : ℤ, X = k • X₀)
    (hY : (X₀.map ((↑) : ℤ → ZMod p)).det ≠ 0) :
    X₀.map ((↑) : ℤ → ZMod p) * f.J a = f.J b * X₀.map ((↑) : ℤ → ZMod p) ∨ X₀.map ((↑) : ℤ → ZMod p) * f.J a = -(f.J b * X₀.map ((↑) : ℤ → ZMod p)) := by
  refine artin_galois_eq_of_finrank_matrix_lem hB f hΔ hj hj' abs_eq_lem_1044 hd hp h_step_hyp_24618 a b hY fun s hs => ?_
  obtain ⟨hsa, finrank_le_lem_260⟩ := artin_galois_iff_lem_660.mp hs
  have hX' : CoreArithmeticNs3616 X₀ (f.τ ((s : L →+* L).comp a)) (f.τ ((s : L →+* L).comp b)) := by
    rw [hsa, finrank_le_lem_260]
    exact h_step_hyp_40824
  obtain ⟨k, hk⟩ := zmod_eq_of_matrix_lem_20 f hΔ hj hj' hp s a b h_step_hyp_40824 (by rw [hsa, finrank_le_lem_260]; exact hgen)
  exact ⟨k, hk⟩

end Corollaries.ConvexMeasureNs62
