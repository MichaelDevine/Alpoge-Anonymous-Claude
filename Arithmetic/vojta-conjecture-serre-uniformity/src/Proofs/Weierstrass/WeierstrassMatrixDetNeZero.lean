module
public import Proofs.Weierstrass.WeierstrassMatrixRingHomEq3
public import Proofs.General.AuxLemmas1222
public import Proofs.Topology.ComplexFilter4
public import Proofs.MvPolynomial.MvpolyPolySubmodule36
public import Proofs.General.AuxLemmas1021
public import Proofs.MvPolynomial.MvpolyPolyMatrix129
public import Proofs.Matrix.MatrixRingHomSubring3

@[expose] public section

open AuxNs3019 UpperHalfPlane Matrix
open scoped MatrixGroups Classical

namespace AuxNs3512.C
variable {σ : ℂ ≃+* ℂ} {P Q P' Q' : aux_sym_2504} {X : aux_sym_10380} {τ : ℍ}

theorem aux_sym_436 (P : aux_sym_2504) : P.u ≠ 0 := fun h => aux_ne_zero_lem_948 P.τ (by rw [← P.aux_sym_8326, h]; simp)

theorem aux_eq_lem_175 (P : aux_sym_2504) : aux_sym_10519 P.τ = P.c₄ ^ 3 := by
  rw [← aux_lem_3644.2.2.2.1, aux_sym_4549, ← P.aux_sym_8326, aux_sym_2504.c₄, div_pow, ← pow_mul]

theorem aux_eq_lem_10817 (P : aux_sym_2504) : P.c₄ ^ 3 - P.c₆ ^ 2 = 1728 := by
  have := aux_sym_436 P
  have h := P.aux_sym_8326
  rw [complexDef_55] at h
  rw [aux_sym_2504.c₄, aux_sym_2504.c₆]
  field_simp
  linear_combination -1728 * h

theorem aux_lem_6651 {a b : ℂ} (r : a ^ 3 - b ^ 2 = 1728) (h : aux_sym_10519 τ = a ^ 3) :
    ∃ P : aux_sym_2504, P.τ = τ ∧ P.c₄ = a ∧ P.c₆ = b := by
  have D := aux_ne_zero_lem_948 τ
  rw [← aux_lem_3644.2.2.2.1, aux_sym_4549, div_eq_iff D] at h
  have h' : complexDef_214 τ ^ 2 = b ^ 2 * complexDef_55 τ := by
    linear_combination h + complexDef_55 τ * r + 1728 * (show complexDef_55 τ = _ from rfl : complexDef_55 τ =
      (complexDef_157 τ ^ 3 - complexDef_214 τ ^ 2) / 1728)
  suffices ∃ u, complexDef_157 τ = a * u ^ 2 ∧ complexDef_214 τ = b * u ^ 3 by
    obtain ⟨u, e, e'⟩ := this
    have k : u ^ 6 = complexDef_55 τ := by rw [complexDef_55, e, e']; linear_combination -u ^ 6 / 1728 * r
    have := aux_sym_436 ⟨τ, u, k⟩
    exact ⟨⟨τ, u, k⟩, rfl, (div_eq_iff (pow_ne_zero _ this)).2 e, (div_eq_iff (pow_ne_zero _ this)).2 e'⟩
  by_cases a0 : a = 0
  · have aux_sym_3389 : b ≠ 0 := fun aux_sym_3389 => by simp [a0, aux_sym_3389] at r
    obtain ⟨u, e⟩ := IsAlgClosed.exists_pow_nat_eq (complexDef_214 τ / b) three_pos
    exact ⟨u, by simpa [a0] using h,           by rw [e]; field_simp⟩
  obtain ⟨u, e⟩ := IsAlgClosed.exists_pow_nat_eq (complexDef_157 τ / a) two_pos
  rw [eq_div_iff a0] at e
  have k : complexDef_214 τ ^ 2 = (b * u ^ 3) ^ 2 := mul_left_cancel₀ (pow_ne_zero 3 a0) (by
    rw [← e] at h; linear_combination a ^ 3 * h' - b ^ 2 * h)
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 k with k | k
  · exact ⟨u, by linear_combination -e, k⟩
  · exact ⟨-u, by linear_combination -e, by linear_combination k⟩

theorem aux_eq_lem_15619 (h : σ (aux_sym_10519 P.τ) = aux_sym_10519 τ) : ∃ P' : aux_sym_2504, P'.τ = τ ∧ σ P.c₄ = P'.c₄ ∧ σ P.c₆ = P'.c₆ := by
  obtain ⟨P', a, b, c⟩ := aux_lem_6651 (a := σ P.c₄) (b := σ P.c₆) (τ := τ)
    (by rw [← map_pow, ← map_pow, ← map_sub, aux_eq_lem_10817, map_ofNat]) (by rw [← h, aux_eq_lem_175, map_pow])
  exact ⟨P', a, b.symm, c.symm⟩

theorem eq_of_complex_lem_950 (c : auxDef_3070 τ) {β : ℂ} (h_step_31829 : β ≠ 0) (h₂ : β ^ 4 * (aux_sym_2315 τ).g₂ = (aux_sym_2315 τ).g₂)
    (h₃ : β ^ 6 * (aux_sym_2315 τ).g₃ = (aux_sym_2315 τ).g₃) : ∃ k : ℤ, β = k := by
  obtain ⟨L, m, a, b, -⟩ := weierstrass_iff_of_complex_lem_2 (aux_sym_2315 τ) h_step_31829
  obtain ⟨X, h, e⟩ := aux_exists_lem_102 (τ := τ) h_step_31829 fun ω k =>
    (m ω).1 (by rwa [aux_eq_lem_399 (a.trans h₂) (b.trans h₃)])
  obtain ⟨k, rfl⟩ := c X h
  exact ⟨k, by simpa [aux_sym_283, smul_mulVec] using e ![1, 0]⟩

theorem aux_sym_5045 (c : auxDef_3070 P.τ) : P.c₄ ≠ 0 ∧ P.c₆ ≠ 0 := by
  have := aux_sym_436 P
  constructor <;> intro h
  · have g : (aux_sym_2315 P.τ).g₂ = 0 := by simpa [aux_sym_2504.c₄, complexDef_157, this] using h
    obtain ⟨s, e⟩ := IsAlgClosed.exists_pow_nat_eq (-3 : ℂ) two_pos
    have w : ((1 + s) / 2) ^ 6 = 1 := by
      linear_combination (s ^ 4 + 6 * s ^ 3 + 12 * s ^ 2 + 2 * s - 21) / 64 * e
    obtain ⟨k, r⟩ := eq_of_complex_lem_950 c (β := (1  + s) / 2) (fun z => by simp [z] at w) (by simp [g]) (by simp [w])
    have : ((2 * k - 1) ^ 2 : ℤ) = -3 := by
      have : ((2 * k - 1) ^ 2 : ℂ) = -3 := by rw [← r]; linear_combination e
      exact_mod_cast this
    nlinarith [sq_nonneg (2 * k - 1)]
  · have g : (aux_sym_2315 P.τ).g₃ = 0 := by simpa [aux_sym_2504.c₆, complexDef_214, this] using h
    obtain ⟨k, r⟩ := eq_of_complex_lem_950 c Complex.I_ne_zero (by simp) (by simp [g])
    simpa using congrArg Complex.im r

theorem aux_eq_lem_618 (n₄ : P.c₄ ≠ 0) (h_step_16489 : P.c₆ ≠ 0) (t : P.τ = Q.τ) (h₄ : P.c₄ = Q.c₄) (h₆ : P.c₆ = Q.c₆) : P = Q := by
  have a := aux_sym_436 P
  have b := aux_sym_436 Q
  obtain ⟨τ, u, d⟩ := P
  obtain ⟨τ', u', d'⟩ := Q
  subst t
  simp only [aux_sym_2504.c₄, aux_sym_2504.c₆, ne_eq, div_eq_zero_iff, not_or] at *
  obtain ⟨n₄, -⟩ := n₄
  obtain ⟨h_step_16489, -⟩ := h_step_16489
  field_simp at h₄ h₆
  obtain rfl : u = u' := mul_left_cancel₀ (pow_ne_zero 2 a) (by linear_combination u' * h₄ - h₆)
  rfl

theorem aux_sym_194 {R : Type} [CommRing R] {A B : Matrix (Fin 2) (Fin 2) R}
    (h : ∀ a, A *ᵥ a = B *ᵥ a ∨ A *ᵥ a = -(B *ᵥ a)) : A = B ∨ A = -B := by
  by_contra c
  simp only [not_or, Matrix.ext_iff_mulVec, not_forall, neg_mulVec] at c
  obtain ⟨⟨a, ha⟩, b, hb⟩ := c
  rcases h (a + b) with k | k <;> rw [mulVec_add, mulVec_add] at k
  · exact ha (by rwa [(h b).resolve_right hb, add_left_inj] at k)
  · exact hb (by rwa [(h a).resolve_left ha, neg_add, add_right_inj] at k)

theorem ne_zero_of_det_lem_2 {R : Type} [CommRing R] {M : Matrix (Fin 2) (Fin 2) R} (h : IsUnit M.det) {a : Fin 2 → R}
    (a0 : a ≠ 0) : M *ᵥ a ≠ 0 := fun z =>
  a0 (by rw [← one_mulVec a, ← nonsing_inv_mul M h, ← mulVec_mulVec, z, mulVec_zero])

theorem weierstrass_complex_iff_lem (h₄ : σ P.c₄ = P'.c₄) (h₆ : σ P.c₆ = P'.c₆) : ∃ (c : ℂ) (M : PeriodPair), c ≠ 0 ∧
    (∀ z, z ∈ M.lattice ↔ c * z ∈ (aux_sym_2315 P'.τ).lattice) ∧ M.g₂ = σ (aux_sym_2315 P.τ).g₂ ∧
    M.g₃ = σ (aux_sym_2315 P.τ).g₃ ∧ ∀ x w, M.weierstrassP w = σ x ↔
      σ (x / P.u) = (aux_sym_2315 P'.τ).weierstrassP (c * w) / P'.u := by
  have a := (map_ne_zero σ).2 (aux_sym_436 P)
  have b := aux_sym_436 P'
  obtain ⟨c, e⟩ := IsAlgClosed.exists_pow_nat_eq (σ P.u / P'.u) two_pos
  have c0 : c ≠ 0 := fun z => div_ne_zero a b (by rw [← e, z]; simp)
  obtain ⟨M, m, g₂, g₃, w⟩ := weierstrass_iff_of_complex_lem_2 (aux_sym_2315 P'.τ) c0
  simp only [aux_sym_2504.c₄, aux_sym_2504.c₆, complexDef_157, complexDef_214, map_div₀, map_mul, map_pow, map_ofNat] at h₄ h₆
  refine ⟨c, M, c0, m, ?_, ?_, fun x z => ?_⟩
  · rw [g₂, pow_mul c 2 2, e]; field_simp at h₄ ⊢; linear_combination -h₄
  · rw [g₃, pow_mul c 2 3, e]; field_simp at h₆ ⊢; linear_combination -h₆
  · rw [(w z).1, e, map_div₀, div_eq_iff a, eq_comm]; ring_nf

theorem aux_sym_369 (h : aux_sym_9908 X P.τ Q.τ) (p₄ : σ P.c₄ = P'.c₄) (p₆ : σ P.c₆ = P'.c₆) (h_step_55068 : σ Q.c₄ = Q'.c₄)
    (h_step_3474 : σ Q.c₆ = Q'.c₆) : ∃ X', aux_sym_9908 X' P'.τ Q'.τ ∧ ∀ N M M', 1 < N → AuxNs297 σ P P' N M → AuxNs297 σ Q Q' N M' →
      aux_sym_27 N X' * M = M' * aux_sym_27 N X ∨ aux_sym_27 N X' * M = -(M' * aux_sym_27 N X) := by
  obtain ⟨c, M₁, c0, m₁, a₂, a₃, w₁⟩ := weierstrass_complex_iff_lem p₄ p₆
  obtain ⟨d, M₂, d0, m₂, b₂, b₃, w₂⟩ := weierstrass_complex_iff_lem h_step_55068 h_step_3474
  obtain ⟨β, h_step_31829, hβ⟩ := aux_ne_zero_lem_323 h
  obtain ⟨k₁, k₂⟩ := aux_sym_5846 (σ : ℂ →+* ℂ) a₂ a₃ b₂ b₃ h_step_31829 hβ.aux_sym_208
  simp only [RingHom.coe_coe] at k₁ k₂
  have e : ∀ z, d * (σ β * (z / c)) = d * σ β / c * z := fun z => by ring
  have e' : ∀ z, c * (z / c) = z := fun z => by field_simp
  obtain ⟨X', h', hβ'⟩ := aux_exists_lem_102 (τ := P'.τ) (τ' := Q'.τ) (β := d * σ β / c) (by simp [c0, d0, h_step_31829])
    fun ω k => by rw [← e, ← m₂]; exact k₁ _ (by rwa [m₁, e'])
  refine ⟨X', h', fun N M M' aux_sym_10678 r r' => aux_sym_194 fun a => ?_⟩
  have : Fact (1 < N) := ⟨aux_sym_10678⟩
  rcases eq_or_ne a 0 with rfl | a0
  · simp
  have k := k₂ (aux_sym_728 N a P.τ) (aux_lem_11139.not.2 a0) (aux_sym_728 N (M *ᵥ a) P'.τ / c)
    (by rw [m₁, e']; exact aux_lem_11139.not.2 (ne_zero_of_det_lem_2 r.2.2.1 a0)) (by rw [w₁, e']; exact r.2.2.2 a a0)
  rw [m₂, w₂, e, (hβ.aux_sym_5862 a).1, (hβ.aux_sym_5862 a).2, (hβ'.aux_sym_5862 _).1, (hβ'.aux_sym_5862 _).2] at k
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  by_cases z : aux_sym_27 N X *ᵥ a = 0
  · rw [k.1.1 z, z]; simp
  by_contra n
  rw [not_or] at n
  exact AuxNs345.ne_of_zmod_lem_11 N _ _ (k.1.not.1 z) (ne_zero_of_det_lem_2 r'.2.2.1 z) n.1 n.2 Q'.τ
    ((div_left_inj' (aux_sym_436 Q')).1 ((k.2 z).symm.trans (r'.2.2.2 _ z)))

theorem det_eq_lem_15 (N : ℕ) (g : SL(2, ℤ)) : (aux_sym_27 N g.1).det = 1 :=
  ((Int.castRingHom (ZMod N)).map_det g.1).symm.trans (by rw [g.2, map_one])

theorem aux_sym_6601 (N : ℕ) (X Y : aux_sym_10380) : aux_sym_27 N (X * Y) = aux_sym_27 N X * aux_sym_27 N Y := Matrix.map_mul (f := Int.castRingHom _)

theorem eq_of_zmod_lem_187 (P : aux_sym_2504) (N : ℕ) (a : Fin 2 → ZMod N) : zmodComplexDef_17 0 N a P.τ = P.c₄ * P.c₆ * P.x N a := by
  have := aux_sym_436 P
  simp only [zmodComplexDef_17, aux_sym_2504.c₄, aux_sym_2504.c₆, aux_sym_2504.x, ← P.aux_sym_8326]
  field_simp

theorem aux_sym_168 (N : ℕ) [NeZero N] : IsPrimitiveRoot (zmodComplexDef_20 N) N := by
  have h := ZMod.stdAddChar_coe (N := N) 1
  simp only [Int.cast_one, mul_one] at h
  rw [zmodComplexDef_20, h]
  exact Complex.isPrimitiveRoot_exp N (NeZero.ne N)

theorem rel (n₄ : P.c₄ ≠ 0) (h_step_16489 : P.c₆ ≠ 0) (h₄ : σ P.c₄ = P'.c₄) (h₆ : σ P.c₆ = P'.c₆) (N : ℕ) [NeZero N]
    (aux_sym_10678 : 1 < N) : ∃ M, AuxNs297 σ P P' N M ∧ σ (zmodComplexDef_20 N) = zmodComplexDef_20 N ^ M.det.val := by
  have : Fact (1 < N) := ⟨aux_sym_10678⟩
  obtain ⟨i, iN, co, aux_sym_1143⟩ := ((aux_sym_168 N).isPrimitiveRoot_iff).1 ((aux_sym_168 N).map_of_injective σ.injective)
  obtain ⟨s, aux_sym_4847⟩ := (ZMod.isUnit_iff_coprime i N).2 co
  have hs : σ (zmodComplexDef_20 N) = zmodComplexDef_20 N ^ (s : ZMod N).val := by rw [aux_sym_4847, ZMod.val_cast_of_lt iN, aux_sym_1143]
  let ι := {a : Fin 2 → ZMod N // a ≠ 0}
  let : MulAction SL(2, ℤ) ι :=
    { smul g a := ⟨aux_sym_27 N g.1 *ᵥ a.1, ne_zero_of_det_lem_2 (by simp [det_eq_lem_15]) a.2⟩
      one_smul a := Subtype.ext (show aux_sym_27 N (1 : SL(2, ℤ)).1 *ᵥ a.1 = a.1 by simp)
      mul_smul g h a := Subtype.ext (show aux_sym_27 N (g.1 * h.1) *ᵥ a.1 = aux_sym_27 N g.1 *ᵥ aux_sym_27 N h.1 *ᵥ a.1 by
        rw [aux_sym_6601, mulVec_mulVec]) }
  let D : (ZMod N)ˣ → ι → ι := fun t a => ⟨!![t.1, 0; 0, 1] *ᵥ a.1, ne_zero_of_det_lem_2 (by simp) a.2⟩
  have aux_sym_687 : ∀ t a, D t⁻¹ (D t a) = a := fun t a => Subtype.ext (by
    simp only [D, mulVec_mulVec, mul_fin_two]; simp [← one_fin_two])
  let l : ι ≃ ι := ⟨D s, D s⁻¹, aux_sym_687 s, fun a => aux_sym_687 s⁻¹ a⟩
  choose β m ex using fun a : ι => AuxNs345.aux_lem_29546 0 N a.1 a.2
  let f : (⊤ : Subfield ℂ) →+* ℂ := (σ : ℂ →+* ℂ).comp (Subfield.subtype _)
  obtain ⟨σ', e'⟩ := AuxNs345.ring_hom_eq_of_subfield_complex_lem (p := N) ⊤ (fun _ _ => trivial) f
  obtain ⟨g, hg⟩ := AuxNs345.eq_of_ring_hom_subfield_lem_2 (aux_lem_20579 aux_lem_1193)
    aux_lem_3644.2.2.2.2.1
    (fun (a : ι) τ => aux_sym_3180 0 N * zmodComplexDef_17 0 N a.1 τ) (fun a k => ⟨β a k, m a k⟩) N ex
    (fun g a τ => congrArg _ (AuxNs345.aux_lem_15322 0 N g a.1 τ)) σ' l
    (fun a k => Subtype.ext ((e' _ _).symm.trans (AuxNs345.aux_lem_1020 0 N a.1 s σ _ _ a.2 s.isUnit hs (ex a)
      (by convert ex (l a); ext j; fin_cases j <;> simp [l, D, dotProduct]) k)))
    ⊤ (fun _ _ => trivial) f e' P.τ P'.τ (fun _ => trivial) trivial
    (show aux_sym_10519 P'.τ = σ (aux_sym_10519 P.τ) by rw [aux_eq_lem_175, aux_eq_lem_175, map_pow, h₄])
  have d : (!![s.1, 0; 0, 1] * aux_sym_27 N (g⁻¹).1).det = s := by rw [det_mul, det_eq_lem_15]; simp
  refine ⟨!![s.1, 0; 0, 1] * aux_sym_27 N (g⁻¹).1, ⟨h₄, h₆, by rw [d]; exact s.isUnit, fun a a0 => ?_⟩, by rwa [d]⟩
  have k := hg (g⁻¹ • (⟨a, a0⟩ : ι))
  simp only [smul_inv_smul] at k
  change σ (_ * zmodComplexDef_17 0 N a P.τ) = _ * zmodComplexDef_17 0 N (_ *ᵥ aux_sym_27 N (g⁻¹).1 *ᵥ a) P'.τ at k
  rw [eq_of_zmod_lem_187, eq_of_zmod_lem_187, mulVec_mulVec, ← h₄, ← h₆] at k
  simpa [aux_sym_3180, n₄, h_step_16489, NeZero.ne N, map_ofNat] using k

theorem aux_eq_lem_4263 {a b : ℤ} (h : ∀ N : ℕ, 1 < N → (a : ZMod N) = b) : a = b := by
  have := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (h ((b - a).natAbs + 2) (by omega))
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs this (by omega)
  omega

theorem conj : AuxNs39 := fun σ P => ⟨by
  obtain ⟨τ, h⟩ := aux_lem_3644.1.1 (σ (aux_sym_10519 P.τ))
  obtain ⟨P', -, k⟩ := aux_eq_lem_15619 h.symm
  exact ⟨P', k⟩, fun P' c h₄ h₆ => ⟨fun X h => by
  have i₄ : σ.symm P'.c₄ = P.c₄ := by simp [← h₄]
  have i₆ : σ.symm P'.c₆ = P.c₆ := by simp [← h₆]
  obtain ⟨X', h', k⟩ := aux_sym_369 h i₄ i₆ i₄ i₆
  obtain ⟨n, rfl⟩ := c X' h'
  have s : ∀ N : ℕ, 1 < N → ∃ t : ZMod N, aux_sym_27 N X = t • 1 := fun N aux_sym_10678 => by
    have : NeZero N := ⟨by omega⟩
    obtain ⟨M, r, -⟩ := rel (by simp [← h₄, (aux_sym_5045 c).1]) (by simp [← h₆, (aux_sym_5045 c).2]) i₄ i₆ N aux_sym_10678
    have u := (isUnit_iff_isUnit_det M).2 r.2.2.1
    have e : aux_sym_27 N (n • 1) = (n : ZMod N) • 1 := by
      ext i j; simp only [map_apply, Matrix.smul_apply, Matrix.one_apply]; split_ifs <;> simp
    rcases k N M M aux_sym_10678 r r with k | k <;> rw [e] at k
    · exact ⟨n, u.mul_left_cancel (by simpa using k.symm)⟩
    · exact ⟨-n, u.mul_left_cancel (by simpa using (neg_eq_iff_eq_neg.2 k).symm)⟩
  refine ⟨X 0 0, Matrix.ext fun i j => aux_eq_lem_4263 fun N aux_sym_10678 => ?_⟩
  obtain ⟨t, e⟩ := s N aux_sym_10678
  have e := fun i j => congrFun (congrFun e i) j
  simp only [map_apply] at e
  fin_cases i <;> fin_cases j <;> simp [e], rel (aux_sym_5045 c).1 (aux_sym_5045 c).2 h₄ h₆⟩⟩

theorem aux_lem_18088 {Y : aux_sym_10380} {τ₁ τ₂ τ₃ : ℍ} (hX : aux_sym_9908 X τ₂ τ₃) (hY : aux_sym_9908 Y τ₁ τ₂) : aux_sym_9908 (X * Y) τ₁ τ₃ := by
  refine ⟨by rw [det_mul]; exact mul_pos hX.1 hY.1, ?_⟩
  simp only [mul_apply, Fin.sum_univ_two]
  push_cast
  linear_combination ((X 0 0 : ℂ) - X 1 0 * τ₃) * hY.2 + ((Y 1 0 : ℂ) * τ₁ + Y 1 1) * hX.2

theorem aux_lem_9798 {τ' : ℍ} (c : auxDef_3070 τ) (h : aux_sym_9908 X τ τ') : auxDef_3070 τ' := fun Y y => by
  have a : aux_sym_9908 X.adjugate τ' τ :=
    ⟨by simpa [det_adjugate] using h.1, by simp [adjugate_fin_two]; linear_combination -h.2⟩
  obtain ⟨k, e⟩ := c _ (aux_lem_18088 a (aux_lem_18088 y h))
  have e2 : X.det • X.det • Y = X.det • k • (1 : aux_sym_10380) := by
    have := congrArg (X * · * X.adjugate) e
    simpa only [← Matrix.mul_assoc, mul_adjugate, Matrix.mul_assoc _ X, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, smul_comm k] using this
  rw [smul_right_inj h.1.ne'] at e2
  have aux_sym_7858 := fun i j => congrFun (congrFun e2 i) j
  refine ⟨Y 0 0, (smul_right_inj h.1.ne').1 ?_⟩
  rw [e2, smul_smul]
  simpa using congrArg (· • (1 : aux_sym_10380)) (aux_sym_7858 0 0).symm

theorem aux_lem_19237 : detRingHomComplexDef_2 := fun σ P Q P' Q' X c h aux_sym_4410 aux_sym_5629 => by
  obtain ⟨P₁, aux_sym_8983, p₄, p₆⟩ := aux_eq_lem_15619 aux_sym_4410
  obtain ⟨Q₁, aux_sym_2363, h_step_55068, h_step_3474⟩ := aux_eq_lem_15619 aux_sym_5629
  obtain ⟨X', h', k⟩ := aux_sym_369 h p₄ p₆ h_step_55068 h_step_3474
  have aux_sym_8061 := aux_sym_5045 c
  have h_step_46465 := aux_sym_5045 (aux_lem_9798 c h)
  have s : ∀ N : ℕ, 1 < N → ∃ M M' : matrixZmodDef_42 N, IsUnit M'.det ∧ M.det = M'.det ∧
      (aux_sym_27 N X' * M = M' * aux_sym_27 N X ∨ aux_sym_27 N X' * M = -(M' * aux_sym_27 N X)) := fun N aux_sym_10678 => by
    have : NeZero N := ⟨by omega⟩
    obtain ⟨M, r, d⟩ := rel aux_sym_8061.1 aux_sym_8061.2 p₄ p₆ N aux_sym_10678
    obtain ⟨M', r', d'⟩ := rel h_step_46465.1 h_step_46465.2 h_step_55068 h_step_3474 N aux_sym_10678
    exact ⟨M, M', r'.2.2.1, ZMod.val_injective N ((aux_sym_168 N).pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
      (d.symm.trans d')), k N M M' aux_sym_10678 r r'⟩
  refine ⟨X', aux_sym_8983 ▸ aux_sym_2363 ▸ h', aux_eq_lem_4263 fun N aux_sym_10678 => ?_, fun pr n Y e => ?_, fun N M M' aux_sym_10678 r r' => ?_⟩
  · obtain ⟨M, M', u, d, e⟩ := s N aux_sym_10678
    have aux_sym_3555 : ∀ Z : aux_sym_10380, (aux_sym_27 N Z).det = Z.det := fun Z => ((Int.castRingHom (ZMod N)).map_det Z).symm
    refine u.mul_left_cancel ?_
    rcases e with e | e <;> simpa [det_neg, aux_sym_3555, d, mul_comm] using congrArg det e
  · by_contra nu
    have n0 : n ≠ 0 := by rintro rfl; simpa [e] using h'.1
    obtain ⟨M, M', u, -, r⟩ := s n.natAbs (by rw [Int.isUnit_iff] at nu; omega)
    have z : aux_sym_27 n.natAbs X' = 0 := by
      ext i j; simp [e, -zsmul_eq_mul, (ZMod.intCast_zmod_eq_zero_iff_dvd n n.natAbs).2 (by simp)]
    have z' : aux_sym_27 n.natAbs X = 0 := ((isUnit_iff_isUnit_det M').2 u).mul_left_cancel (by
      rcases r with r | r <;> simpa [z] using r.symm)
    choose Z aux_sym_5944 using fun i j => Int.natAbs_dvd.1
      ((ZMod.intCast_zmod_eq_zero_iff_dvd (X i j) n.natAbs).1 (congrFun (congrFun z' i) j))
    exact nu (pr n (of Z) (Matrix.ext aux_sym_5944))
  · obtain rfl := aux_eq_lem_618 (by simp [← p₄, aux_sym_8061.1]) (by simp [← p₆, aux_sym_8061.2]) aux_sym_8983 (p₄.symm.trans r.1) (p₆.symm.trans r.2.1)
    obtain rfl := aux_eq_lem_618 (by simp [← h_step_55068, h_step_46465.1]) (by simp [← h_step_3474, h_step_46465.2]) aux_sym_2363 (h_step_55068.symm.trans r'.1) (h_step_3474.symm.trans r'.2.1)
    exact k N M M' aux_sym_10678 r r'

end AuxNs3512.C
