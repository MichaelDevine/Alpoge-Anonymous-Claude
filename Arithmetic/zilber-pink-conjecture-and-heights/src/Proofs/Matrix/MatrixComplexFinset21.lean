import Proofs.Matrix.MatrixLinearMapComplexEqZero
import Proofs.Polynomial.PolyMatrixTraceDefs2
import Proofs.Matrix.MatrixSubmoduleLinearMapEq28

set_option autoImplicit false
noncomputable section
namespace AuxNs5875.Q
open Matrix aux_sym_6671 AuxNs1671 AuxNs1671.aux_sym_7646 AddSubgroup
def auxDef_3908 (F : ℕ → ℕ) : Prop := auxDef_9058 fun _ D μ₀ g r B 𝔲 e => ∀ R N, aux_sym_4141 e R → 0 < N → N ≤ R → ∃ e' : AuxNs79 D μ₀ r B 𝔲, aux_sym_4141 e' (F R) ∧
  ∀ M Λ, AuxNs893.AuxNs34 9 g M → (F R).factorial ∣ M → e'.subgroupDef_3 M Λ → ∀ γ ∈ Λ, ∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j
namespace AuxNs4028
open aux_sym_9078 (aux_sym_6975 AuxNs196 aux_sym_5458 aux_sym_345)
open aux_sym_2832 (aux_sym_7858 low AuxNs3229)
open aux_sym_3620 (aux_sym_6058 E Le)
variable {g r : ℕ}

section
variable {β : aux_sym_5458 (g + r)} (p : AuxNs3229 β)
include p
theorem aux_eq_lem_12497 (j : Fin r) (a) : β.1 a (aux_sym_7858 g r (.inr (.inl j))) = (1 : AuxNs196 (g + r) ℤ) a (aux_sym_7858 g r (.inr (.inl j))) := by
  have q := p j
  rw [low, mulVec_single_one] at q
  exact (congrFun q a).trans ((Pi.single_apply _ _ _).trans Matrix.one_apply.symm)
theorem aux_eq_lem_11015 (j : Fin r) (b) : β.1 (aux_sym_7858 g r (.inr (.inr j))) b = (1 : AuxNs196 (g + r) ℤ) (aux_sym_7858 g r (.inr (.inr j))) b := by
  have q := congrArg (low ℤ g j ᵥ* ·) (SymplecticGroup.mem_iff'.1 β.2)
  have u : low ℤ g j ᵥ* J (Fin (g + r)) ℤ = -Pi.single (.inr (Fin.natAdd g j)) 1 := by
    rw [low, single_one_vecMul]
    ext (i | i) <;> simp [J, Matrix.one_apply, Pi.single_apply, eq_comm]
  simp only [← vecMul_vecMul, vecMul_transpose] at q
  rw [p j, u, neg_vecMul, neg_inj, single_one_vecMul] at q
  exact (congrFun q b).trans ((Pi.single_apply _ _ _).trans ((if_congr eq_comm rfl rfl).trans Matrix.one_apply.symm))
theorem aux_decl_314 {c : ℕ} (h : (c : ℚ) ≠ 0) {ε : ℤ} (o : Fin r → ε = 1) (u : ∀ i j, (c : ℤ) ∣ (aux_sym_2832.aux_sym_8626 β.1 - ε • (1 : AuxNs196 g ℤ)) i j) :
    AuxStruct101 c (aux_sym_4629 (c : ℚ) (aux_sym_345 β.1) - (ε : ℚ) • (1 : AuxNs196 (g + r) ℚ)) := fun a b => by
  rw [Matrix.sub_apply, aux_eq_lem_15606 h, Matrix.smul_apply, smul_eq_mul, aux_sym_345, map_apply]
  have : (ε = 1 ∧ β.1 a b = (1 : AuxNs196 (g + r) ℤ) a b) ∨ (∃ k : ℕ, ω g r a - ω g r b = (k + 1 : ℕ)) ∨
      ∃ i j, a = aux_sym_7858 g r (.inl i) ∧ b = aux_sym_7858 g r (.inl j) := by
    obtain ⟨a | a | a, rfl⟩ := (aux_sym_7858 g r).surjective a <;> obtain ⟨b | b | b, rfl⟩ := (aux_sym_7858 g r).surjective b
    exacts [.inr (.inr ⟨a, b, rfl, rfl⟩), .inl ⟨o b, aux_eq_lem_12497 p b _⟩, .inr (.inl ⟨0, by rw [aux_sym_7273, aux_sym_4703]; rfl⟩),
      .inr (.inl ⟨0, by rw [aux_sym_5193, aux_sym_7273]; rfl⟩), .inl ⟨o b, aux_eq_lem_12497 p b _⟩, .inr (.inl ⟨1, by rw [aux_sym_5193, aux_sym_4703]; rfl⟩),
      .inl ⟨o a, aux_eq_lem_11015 p a _⟩, .inl ⟨o a, aux_eq_lem_11015 p a _⟩, .inl ⟨o a, aux_eq_lem_11015 p a _⟩]
  obtain ⟨e, q⟩ | ⟨k, q⟩ | ⟨i, j, rfl, rfl⟩ := this
  · rw [e, q]
    by_cases i : a = b
    · subst i
      rw [sub_self, zpow_zero, one_apply_eq, one_apply_eq, Int.cast_one, sub_self]
      exact zero_mem _
    · rw [one_apply_ne i, one_apply_ne i, Int.cast_zero, mul_zero, mul_zero, sub_self]
      exact zero_mem _
  · rw [q, zpow_natCast, one_apply_ne fun i => by rw [i, sub_self] at q; omega]
    exact ⟨c ^ k * β.1 a b, by simp only [zsmul_eq_mul]; push_cast; ring⟩
  · obtain ⟨k, q⟩ := u i j
    have f : ∀ i, Sum.map (Fin.castAdd r) (Fin.castAdd r) i = aux_sym_7858 g r (.inl i) := by rintro (i | i) <;> rfl
    rw [Matrix.sub_apply, aux_sym_2832.aux_sym_8626, submatrix_apply, f, f, Matrix.smul_apply, smul_eq_mul] at q
    refine ⟨k, ?_⟩
    rw [aux_sym_7273, aux_sym_7273, sub_eq_iff_eq_add.1 q]
    by_cases e : i = j <;> simp [Matrix.one_apply, e, mul_comm]
end
theorem den {b : ℕ} {q : ℚ} (h : aux_sym_4729.aux_sym_4554 b q) : q ∈ zmultiples (b.factorial : ℚ)⁻¹ := by
  obtain ⟨k, e⟩ := Nat.dvd_factorial q.den_pos h.2
  have : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (e ▸ b.factorial_ne_zero))
  refine ⟨q.num * k, ?_⟩
  simp only [zsmul_eq_mul, e]
  push_cast
  rw [← Rat.mul_den_eq_num]
  field_simp
theorem aux_decl_106 {b : ℕ} {q : ℚ} (h : aux_sym_4729.aux_sym_4554 b q) (a) : aux_sym_4729.aux_sym_4554 b (q ^ ω g r a) := by
  obtain ⟨a | a | a, rfl⟩ := (aux_sym_7858 g r).surjective a
  · rw [aux_sym_7273, zpow_zero]
    exact aux_sym_4729.B.aux_lem_31587 (B := 1) ⟨by simp, by simp⟩ (q.den_pos.trans_le h.2)
  · rwa [aux_sym_5193, zpow_one]
  · rw [aux_sym_4703, _root_.zpow_neg_one]
    exact aux_sym_4729.B.AuxNs3076.aux_lem_7544 h

variable {n : ℕ} {D : aux_sym_2482 n} {μ₀ : aux_sym_3583 n ℂ} {B : AuxNs6218 g} {𝔲 : aux_sym_2832.Sub r} (e : AuxNs79 D μ₀ r B 𝔲)
def Φ : Matrix (aux_sym_6975 (g + r) × aux_sym_6975 (g + r) ⊕ Fin B.D.n) (Fin n) ℚ := fromRows (of fun p k => e.ρ (Pi.single k 1) p.1 p.2) e.α
theorem aux_sym_4184 (X : aux_sym_5046 n ℚ) (k a b) : (Φ e * X) (.inl (a, b)) k = e.ρ (X *ᵥ Pi.single k 1) a b := by
  rw [mulVec_single_one, pi_eq_sum_univ' (X.col k), map_sum, Matrix.sum_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul]; exact mul_comm _ _
theorem aux_lem_260 {C : Matrix (Fin n) (aux_sym_6975 (g + r) × aux_sym_6975 (g + r) ⊕ Fin B.D.n) ℚ} (h : Φ e * C * Φ e = Φ e) : C * Φ e = 1 := by
  rw [Matrix.mul_assoc] at h
  replace h := h.trans (Matrix.mul_one _).symm
  ext i k
  have := aux_sym_7646.inj e (x := (C * Φ e) *ᵥ Pi.single k 1) (y := (1 : aux_sym_5046 n ℚ) *ᵥ Pi.single k 1) (Matrix.ext fun a b => by rw [← aux_sym_4184, ← aux_sym_4184, h]) (by
    rw [mulVec_mulVec, mulVec_mulVec, show e.α * (C * Φ e) = e.α * (1 : aux_sym_5046 n ℚ) from Matrix.ext fun a => congrFun (congrFun h (.inr a))])
  rw [mulVec_single_one, mulVec_single_one] at this
  exact congrFun this i
theorem aux_sym_216 {c d : ℚ} {G : aux_sym_5046 n ℚ} {β : AuxNs196 (g + r) ℚ} {δ : aux_sym_5046 B.D.n ℚ} {ε : ℤ} (s : AuxStruct101 d (Φ e)) (i : AuxStruct101 1 G) (u : (ε : ℚ) * ε = 1)
    (y : AuxStruct101 c (β - (ε : ℚ) • (1 : AuxNs196 (g + r) ℚ)))
    (z : AuxStruct101 c (δ - 1)) (h : aux_sym_7646.AuxNs297 e β δ G) : AuxStruct101 (c * d) (Φ e * (G - 1)) := by
  rintro (⟨a, b⟩ | a) k
  · have v : ∀ X : aux_sym_5046 n ℚ, AuxStruct101 1 X → AuxStruct101 d (e.ρ (X *ᵥ Pi.single k 1)) := fun X x a b => by rw [← aux_sym_4184]; exact s.aux_sym_1372 x _ _
    have := zsmul_mem ((y.mul (v 1 aux_lem_851)).aux_sym_60 (((v G i).mul y).mono 1 (by rw [Int.cast_one,       one_mul, mul_comm])) a b) ε
    rw [one_mulVec, sub_mul, mul_sub, h.2, sub_sub_sub_cancel_left, mul_smul_comm, smul_mul_assoc,       mul_one, one_mul, ← smul_sub,
      Matrix.smul_apply, zsmul_eq_mul, smul_eq_mul, ← mul_assoc, u, one_mul] at this
    rwa [aux_sym_4184, sub_mulVec, one_mulVec, map_sub]
  · have := z.mul (show AuxStruct101 d e.α from fun a => s (.inr a)) a k
    rwa [show (δ - 1) * e.α = e.α * (G - 1) by rw [Matrix.sub_mul, Matrix.mul_sub, h.1, Matrix.one_mul, Matrix.mul_one]] at this

theorem aux_lem_3225 (a : AuxStruct182) (x : AuxStruct44) (aux_sym_1298 : aux_sym_4729.K.ringHomComplexNormDef) (go : aux_sym_2832.auxDef_13305 9) (F : ℕ → ℕ) (f : aux_sym_4729.AuxStruct114 F) : auxDef_3908 F := by
  intro n D μ₀ _ g r B 𝔲 e R N s aux_sym_3759 aux_sym_1491
  obtain ⟨⟨nR, -⟩, aux_sym_533, ⟨⟨b, ⟨h_step_54682, -⟩, -⟩, -⟩, sα, h_step_24769, -⟩ := id s
  have l : E 4 (E 1 R) ≤ F R := (aux_sym_3620.aux_eq_lem_9873 4 1 R).trans_le (aux_le_lem_461 (m := 0) f b le_rfl)
  replace b : aux_sym_6058 R := b
  have aux_sym_8675 := Fact.mk (b.E 1)
  have : aux_sym_7646.N.AuxStruct245 (E 1 R) (Fin n) := ⟨(Fintype.card_fin n).trans_le (nR.trans (aux_sym_3620.aux_le_lem_6896 1 R))⟩
  have : aux_sym_7646.N.AuxStruct245 (E 1 R) (aux_sym_6975 (g + r) × aux_sym_6975 (g + r) ⊕ Fin B.D.n) := ⟨by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact aux_sym_3620.aux_sym_10407 b (.add (.mul (.add (.aux_decl_256 aux_sym_533) (.aux_decl_256 aux_sym_533)) (.add (.aux_decl_256 aux_sym_533) (.aux_decl_256 aux_sym_533))) (.aux_decl_256 h_step_54682))⟩
  have h_step_21080 : ∀ ν, aux_sym_7646.N.aux_sym_1601 ν (E 1 R) (Φ e) := fun ν => .aux_sym_6674 (fun p k => AuxNs4860.of_matrix_lem_333 aux_sym_1298 (h_step_24769 k) ν p.1 p.2) (AuxNs4860.of_matrix_lem_333 aux_sym_1298 sα ν)
  obtain ⟨C, hC, aux_sym_8766⟩ := (h_step_21080 0).aux_decl_248
  have hd : (E 1 (E 1 R)).factorial ≤ E 2 (E 1 R) := aux_sym_3620.aux_sym_302 aux_sym_8675.1 (Le.aux_lem_357 (.aux_decl_256 le_rfl))
  have d0 := (E 1 (E 1 R)).factorial_pos
  have h_step_43258 : AuxStruct101 ((E 1 (E 1 R)).factorial : ℚ)⁻¹ (Φ e) := fun p k => den (h_step_21080 1 p k)
  have iC : AuxStruct101 ((E 1 (E 1 R)).factorial : ℚ)⁻¹ C := fun p k => den (aux_sym_8766 p k)
  generalize (E 1 (E 1 R)).factorial = d at hd d0 h_step_43258 iC
  have hc : N * d * d ≤ E 3 (E 1 R) := aux_sym_3620.aux_sym_302 aux_sym_8675.1 (.mul (.mul (.aux_decl_256 (aux_sym_3620.aux_sym_8093 2 (aux_sym_1491.trans (aux_sym_3620.aux_le_lem_6896 1 R)))) (.aux_decl_256 hd)) (.aux_decl_256 hd))
  have c0 : 0 < N * d * d := by positivity
  have ce : (d : ℚ)⁻¹ * ((N * d * d : ℕ) * (d : ℚ)⁻¹) = N := by
    have : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.2 d0.ne'
    push_cast
    field_simp
  generalize N * d * d = c at hc c0 ce
  have h : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.2 c0.ne'
  have h' := inv_ne_zero h
  have t : aux_sym_4729.aux_sym_4554 c (c : ℚ)⁻¹ := aux_sym_4729.B.AuxNs3076.aux_lem_7544 ⟨by simp, (Rat.den_natCast c).trans_le c0⟩
  obtain ⟨s1, s2, aux_sym_7098, aux_sym_9858, -, aux_sym_2697⟩ := AuxNs5875.E.aux_lem_30955 s (aux_lt_lem_777 f R).le
  refine ⟨aux_decl_721 e h' (by rw [inv_inv]; exact Rat.den_natCast c), ⟨s1, s2, aux_sym_7098, aux_sym_9858, fun k p q => ?_, aux_sym_2697⟩, fun M Λ lv aux_sym_3308 G γ m i j => ?_⟩
  · have := aux_sym_4729.B.aux_lem_31587 (aux_sym_4729.B.aux_lem_19297 (aux_sym_4729.B.aux_lem_19297 (aux_decl_106 t p) (AuxNs4860.of_matrix_lem_333 aux_sym_1298 (h_step_24769 k) 3 p q)) (aux_decl_106 (aux_sym_4729.B.AuxNs3076.aux_lem_7544 t) q))
      ((aux_sym_3620.aux_sym_302 aux_sym_8675.1 (.mul (.mul (.aux_decl_256 hc) (.aux_decl_256 le_rfl)) (.aux_decl_256 hc))).trans l)
    change aux_sym_4729.aux_sym_1701 _ (aux_sym_4629 (c : ℚ)⁻¹ (e.ρ (Pi.single k 1)) p q)
    rw [aux_lem_11961, aux_sym_260, aux_sym_260, mul_diagonal, diagonal_mul]
    exact AuxNs5875.E.aux_lem_24355 this.1 this.2
  · obtain ⟨β, aux_sym_1920, δ, mδ, r1, r2⟩ := G.2.1 γ m
    obtain ⟨κ, 𝒯, aux_sym_2508⟩ := go g M lv
    have aux_sym_9404 := a.b.aux_sym_9596 g r M κ 𝒯 aux_sym_2508
    have aux_sym_3979 : (c : ℤ) ∣ M := Int.natCast_dvd_natCast.2 ((Nat.dvd_factorial c0 ((hc.trans (aux_sym_3620.aux_le_lem_9176 (by omega) _)).trans l)).trans aux_sym_3308)
    have c2 : (c : ℤ) ∣ (2 * M : ℕ) := aux_sym_3979.trans (Int.natCast_dvd_natCast.2 (dvd_mul_left M 2))
    obtain ⟨ε, u, o, w⟩ : ∃ ε : ℤ, (ε : ℚ) * ε = 1 ∧ (Fin r → ε = 1) ∧ ∀ i j, (c : ℤ) ∣ (aux_sym_2832.aux_sym_8626 β.1 - ε • (1 : AuxNs196 g ℤ)) i j := by
      obtain w | ⟨aux_sym_6612, w⟩ := (aux_sym_9404.aux_sym_6874 β aux_sym_1920).1
      · exact ⟨1, by simp, fun _ => rfl, fun i j => by rw [one_smul]; exact c2.trans (w i j)⟩
      · exact ⟨-1, by simp, fun j => absurd j.2 (by omega), fun i j => by rw [neg_one_smul]; exact c2.trans (w i j)⟩
    obtain ⟨k, q⟩ := iC.mul (aux_sym_216 e h_step_43258 (aux_lem_29562 γ.1) u (aux_decl_314 ((aux_sym_9404.mem β).1 aux_sym_1920).1 h o w)
      (of_matrix_lem_380 fun i j => aux_sym_3979.trans ((((x.lv B.D M).1 δ).1 mδ).2 i j)) ⟨r1, fun y => by
        have : aux_sym_4629 (c : ℚ)⁻¹⁻¹ (aux_sym_4629 (c : ℚ)⁻¹ (e.ρ (γ.1.map Int.cast *ᵥ y)) * aux_sym_345 β.1) =
            aux_sym_4629 (c : ℚ)⁻¹⁻¹ (aux_sym_345 β.1 * aux_sym_4629 (c : ℚ)⁻¹ (e.ρ y)) := congrArg _ (r2 y)
        rwa [aux_lem_9933 (inv_ne_zero h'), aux_lem_9933 (inv_ne_zero h'), aux_eq_lem_9440 h', aux_eq_lem_9440 h', inv_inv] at this⟩) i j
    rw [← Matrix.mul_assoc, aux_lem_260 e hC, Matrix.one_mul, ce] at q
    refine ⟨k, Int.cast_injective (α := ℚ) ?_⟩
    simp only [zsmul_eq_mul, Matrix.sub_apply, map_apply, Matrix.one_apply] at q ⊢
    push_cast
    rw [← q, mul_comm]
end AuxNs4028
end AuxNs5875.Q
