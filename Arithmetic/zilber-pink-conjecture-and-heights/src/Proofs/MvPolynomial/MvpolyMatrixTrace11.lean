import Proofs.Scheme.SchemeNumberFieldMvpoly3
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace109
import Proofs.IntermediateField.IntermediateFieldPolyMatrixEq9

set_option autoImplicit false
noncomputable section
namespace AuxNs893.aux_sym_7646
open Matrix Complex MvPolynomial Filter Topology
open aux_sym_9078 aux_sym_2832 aux_sym_9078.aux_sym_7320.T
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

abbrev W (g r : ℕ) := AuxNs196 g ℝ × aux_sym_8656 g r ℝ × AuxNs4330 r ℝ
def AuxNs297 (w : W g r) (T : aux_sym_3628 (g + r)) : Prop := T ∈ aux_sym_10858 g r ∧ auxDef_7727 w.1 (aux_sym_358 T) ∧ aux_sym_4028 T = w.2.1 ∧ aux_sym_9323 T = aux_sym_267 w.2.2
abbrev aux_sym_4990 (G : ℕ) := Unit ⊕ AuxNs119 G
def aux_decl_68 {G : ℕ} (x : aux_sym_4990 G → ℂ) : aux_sym_3628 G := of fun i j => x (.inr (i, j))
def AuxNs2290 (w u : W g r) (d : ℂ) (T : aux_sym_3628 (g + r)) : Prop :=
  (aux_sym_9036 0 + -(aux_sym_358 T * fromCols (0 : aux_sym_3628 g) (1 : aux_sym_3628 g))) * (aux_sym_267 w.1 + d • aux_sym_267 u.1) * (aux_sym_1179 0 + fromRows (1 : aux_sym_3628 g) (0 : aux_sym_3628 g) * aux_sym_358 T) = (0 : aux_sym_3628 g) ∧ Tᵀ = T ∧
    aux_sym_5578 T = (aux_sym_9036 0 + -(aux_sym_358 T * fromCols (0 : aux_sym_3628 g) (1 : aux_sym_3628 g))) * (aux_sym_267 w.2.1 + d • aux_sym_267 u.2.1) ∧
    T.submatrix (Fin.natAdd g) (Fin.natAdd g) + (2 : ℂ)⁻¹ • ((aux_sym_267 w.2.1.toRows₂ + d • aux_sym_267 u.2.1.toRows₂)ᵀ * aux_sym_5578 T +
      (aux_sym_5578 T)ᵀ * (aux_sym_267 w.2.1.toRows₂ + d • aux_sym_267 u.2.1.toRows₂)) = aux_sym_267 w.2.2 + d • aux_sym_267 u.2.2

theorem aux_lem_21296 (w u : W g r) : AuxNs200 3 {x | AuxNs2290 w u (x (.inl ())) (aux_decl_68 x)} := by
  have a : AuxNs217 1 fun x => aux_sym_358 (aux_decl_68 (G := g + r) x) := AuxNs217.aux_sym_353 _
  have b : AuxNs217 1 fun x => aux_sym_5578 (aux_decl_68 (G := g + r) x) := AuxNs217.aux_sym_353 _
  have c : AuxNs217 1 fun x => aux_decl_68 (G := g + r) x := AuxNs217.aux_sym_353 _
  have e : AuxNs217 1 fun x => (aux_decl_68 (G := g + r) x).submatrix (Fin.natAdd g) (Fin.natAdd g) := AuxNs217.aux_sym_353 _
  have l := (AuxNs217.const (aux_sym_9036 0)).add (a.mul (AuxNs217.const (k := 0) (fromCols (0 : aux_sym_3628 g) (1 : aux_sym_3628 g)))).aux_sym_191
  exact (((l.mul (AuxNs217.aux_sym_378 _ _ _)).mul ((AuxNs217.const _).add ((AuxNs217.const (k := 0) _).mul a))).aux_sym_23 (AuxNs217.const _)).aux_decl_400
    ((c.aux_sym_79.mono.aux_sym_23 c.mono).aux_decl_400 ((b.mono.aux_sym_23 (l.mul (AuxNs217.aux_sym_378 _ _ _)).mono).aux_decl_400 ((e.mono.add
      ((((AuxNs217.aux_sym_378 _ _ _).aux_sym_79.mul b).add (b.aux_sym_79.mul (AuxNs217.aux_sym_378 _ _ _))).smul _).mono).aux_sym_23 (AuxNs217.aux_sym_378 _ _ _).mono)))

theorem aux_iff_lem_544 (h1 : AuxNs382) (aux_sym_2187 : auxDef_13014) (w u : W g r) (s : ℝ) {T : aux_sym_3628 (g + r)} (hT : T ∈ aux_sym_10858 g r) :
    AuxNs2290 w u s T ↔ AuxNs297 (w + s • u) T := by
  have e : ∀ {m n : Type} (A B : Matrix m n ℝ), aux_sym_267 A + (s : ℂ) • aux_sym_267 B = aux_sym_267 (A + s • B) := fun A B => by
    ext; simp [aux_sym_267]
  have aux_sym_9003 : aux_sym_9036 0 + -(aux_sym_358 T * fromCols (0 : aux_sym_3628 g) (1 : aux_sym_3628 g)) = aux_sym_9036 (aux_sym_358 T) := by rw [mul_fromCols]; ext i (j | j) <;> simp [aux_sym_9036]
  have aux_sym_6212 : aux_sym_1179 0 + fromRows (1 : aux_sym_3628 g) (0 : aux_sym_3628 g) * aux_sym_358 T = aux_sym_1179 (aux_sym_358 T) := by rw [fromRows_mul]; ext (i | i) j <;> simp [aux_sym_1179]
  have z : ∀ (τ : aux_sym_3628 g) (v : aux_sym_8656 g r ℝ) S, aux_sym_5578 (aux_sym_283 τ v S) = aux_sym_9036 τ * aux_sym_267 v := fun τ v S => by ext; simp [aux_sym_5578, aux_sym_283]
  have k : ∀ v, aux_sym_5578 T = aux_sym_9036 (aux_sym_358 T) * aux_sym_267 v ↔ aux_sym_4028 T = v := fun v => ⟨fun h => by
    obtain ⟨-, a, b, -⟩ := (aux_sym_2187 g r).2.1 (aux_sym_358 T) hT.2 v 0 isSymm_zero
    rw [← b, aux_sym_4028, aux_sym_4028, a, z, h], fun h => by rw [← h, ← z _ _ (aux_sym_9323 T), ((aux_sym_2187 g r).1 T hT).1]⟩
  rw [AuxNs2290, aux_sym_9003, aux_sym_6212, e, e, e, e, k]
  refine ⟨fun h => ⟨hT, (aux_iff_lem_1209 h1 hT.2).2 h.1, h.2.2.1, ?_⟩, fun h => ⟨(aux_iff_lem_1209 h1 hT.2).1 h.2.1, hT.1, h.2.2.1, ?_⟩⟩
  · rw [aux_sym_9323, h.2.2.1]; exact h.2.2.2
  · have := h.2.2.2
    rwa [aux_sym_9323, h.2.2.1] at this

theorem aux_lem_19593 (p q : aux_sym_8656 g r ℝ) : (aux_sym_6869 p q).IsSymm := by
  simp only [aux_sym_6869, IsSymm, transpose_sub, transpose_mul, transpose_transpose, J_transpose, Matrix.neg_mul, Matrix.mul_neg,
    Matrix.mul_assoc]
  abel
theorem aux_sym_7558 (h1 : AuxNs382) {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) {a c : ℝ} (q : ∀ i k, |aux_sym_9137 τ i k| ≤ a) (c0 : 0 < c) (ha : a ≤ c)
    (hc : Fintype.card (aux_sym_6975 g) * a ≤ c) : aux_sym_7418 c⁻¹ (aux_sym_9137 τ) fun _ => 1 := by
  refine ⟨isHermitian_iff_isSymm.1 ((h1 g).1 τ h).2.2.1.1, fun _ => one_pos,
    fun i k => inv_mul_le_one_of_le₀ ((q i k).trans ha) c0.le, fun m => ?_⟩
  have := (of_card_lem_48 h1 h (fun i k => aux_eq_lem_10300 τ ▸ (aux_sym_5265 q i k).1) c0 hc).2.dotProduct_mulVec_nonneg m
  rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, sub_nonneg] at this
  simp only [one_mul, sq]
  exact this
theorem aux_eq_lem_13167 (h2 : AuxNs459) (γ : aux_sym_5458 g) {τ : aux_sym_3628 g} (h : τ ∈ aux_sym_5808 g) (hs : (aux_sym_9137 (aux_sym_47 γ.1 τ)).IsSymm) :
    aux_sym_9137 τ * matrixDef_73 γ⁻¹.1 = (aux_sym_9137 (aux_sym_47 γ.1 τ) * matrixDef_73 γ.1)ᵀ := by
  have aux_sym_4725 : (matrixDef_73 γ.1)ᵀ * J (Fin g) ℝ * matrixDef_73 γ.1 = J (Fin g) ℝ := by
    have := congrArg matrixDef_73 (SymplecticGroup.mem_iff'.1 γ.2)
    rw [aux_eq_lem_13430, aux_eq_lem_13430, ← aux_eq_lem_6066 (J _ _), aux_sym_9508, aux_eq_lem_7760] at this
    exact this
  rw [transpose_mul, hs.eq, aux_sym_9137, aux_sym_9137, aux_eq_lem_16387 h2 γ h]
  linear_combination (norm := noncomm_ring) aux_sym_4725 * aux_sym_822 τ * matrixDef_73 γ⁻¹.1
theorem aux_le_lem_2831 : ∀ i k, |J (Fin g) ℝ i k| ≤ 1 := fun i k => by
  simpa only [mul_one] using (aux_sym_5265 (A := 1) (a := 1) (fun i k => by rw [one_apply]; split_ifs <;> simp) i k).1

variable (f : aux_sym_7320.Frame) (aux_sym_1247 : auxDef_12460) (aux_sym_2187 : auxDef_13014)
include f aux_sym_2187

theorem aux_lem_22877 {γ : aux_sym_5458 (g + r)} {γ₀ : aux_sym_5458 g} {b c} (hc : c.IsSymm) (e : aux_sym_345 γ.1 = aux_sym_175 (aux_sym_345 γ₀.1) b c) {T : aux_sym_3628 (g + r)}
    (hT : T ∈ aux_sym_10858 g r) : aux_sym_47 γ.1 T ∈ aux_sym_10858 g r ∧ aux_sym_358 (aux_sym_47 γ.1 T) = aux_sym_47 γ₀.1 (aux_sym_358 T) ∧
      aux_sym_4028 (aux_sym_47 γ.1 T) = matrixDef_73 γ₀.1 * aux_sym_4028 T + aux_sym_4062 b ∧
      aux_sym_9323 (aux_sym_47 γ.1 T) = aux_sym_9323 T + aux_sym_267 (aux_sym_4062 c + (2 : ℝ)⁻¹ • aux_sym_6869 (aux_sym_4062 b) (matrixDef_73 γ₀.1 * aux_sym_4028 T)) := by
  obtain ⟨a1, a2, -⟩ := (aux_sym_2187 g r).1 T hT
  have s := ((f.hL2 g).2.1 γ₀).1
  have := ((aux_sym_2187 g r).2.1 _ hT.2 (aux_sym_4028 T) _ a2).2.2.2.2 _ s b c hc
  rw [show T.submatrix _ _ = aux_sym_358 T from rfl, a1, ← e, ← (f.hL2 _).1, ← (f.hL2 _).1, aux_eq_lem_6066] at this
  rw [this]
  refine ((aux_sym_2187 g r).2.1 _ ((f.hL2 g).1 _ _ ▸ (((f.hL2 g).2.2.2 _ s).2 _ hT.2).1) _ _ (a2.add (IsSymm.map
    ((hc.map _).add (IsSymm.smul ?_ _)) _))).imp_right (And.imp_right (And.imp_right And.left))
  exact aux_lem_19593 _ _

include aux_sym_1247
omit f aux_sym_2187 in
theorem aux_lem_3149 {γ : aux_sym_5458 (g + r)} (h : AuxNs3229 γ) {γ₀ b c} (e : aux_sym_345 γ.1 = aux_sym_175 γ₀ b c) : c.IsSymm := by
  obtain ⟨γ', -, b', c', s, e'⟩ := (((aux_sym_1247 g r).1 ℚ).1 _).1 ((aux_sym_1247 g r).2.2.1 γ h).1
  have k := (reindex _ _).injective (e.symm.trans e')
  rw [fromBlocks_inj, fromBlocks_inj] at k
  obtain rfl := (fromCols_inj k.2.1).2
  rwa [sub_left_injective k.2.2.2.2.1]

theorem move {γ : aux_sym_5458 (g + r)} (h : AuxNs3229 γ) (w u : W g r) : ∃ w' u' : W g r, ∀ s : ℝ, ∀ T ∈ aux_sym_10858 g r,
    AuxNs297 (w' + s • u') (aux_sym_47 γ.1 T) ↔ AuxNs297 (w + s • u) T := by
  obtain ⟨-, γ₀, b, c, -, e⟩ := (aux_sym_1247 g r).2.2.1 γ h
  have hc := aux_lem_3149 aux_sym_1247 h e
  generalize b.map (Int.cast : ℤ → ℚ) = b, (2 : ℚ)⁻¹ • c.map (Int.cast : ℤ → ℚ) = c at e hc
  refine ⟨(matrixDef_73 γ₀.1 * w.1 * matrixDef_73 γ₀⁻¹.1, matrixDef_73 γ₀.1 * w.2.1 + aux_sym_4062 b, w.2.2 + (aux_sym_4062 c + (2 : ℝ)⁻¹ • aux_sym_6869 (aux_sym_4062 b)
    (matrixDef_73 γ₀.1 * w.2.1))), (matrixDef_73 γ₀.1 * u.1 * matrixDef_73 γ₀⁻¹.1, matrixDef_73 γ₀.1 * u.2.1, u.2.2 + (2 : ℝ)⁻¹ • aux_sym_6869 (aux_sym_4062 b)
    (matrixDef_73 γ₀.1 * u.2.1)), fun s T hT => ?_⟩
  obtain ⟨a1, a2, a3, aux_sym_6438⟩ := aux_lem_22877 f aux_sym_2187 hc e hT
  have aux_sym_7635 := aux_eq_lem_446 γ₀
  have aux_sym_6135 : aux_sym_822 (aux_sym_358 (aux_sym_47 γ.1 T)) = _ := a2 ▸ aux_eq_lem_16387 f.hL2 γ₀ hT.2
  generalize matrixDef_73 γ₀.1 = A, matrixDef_73 γ₀⁻¹.1 = A' at *
  have e1 : aux_sym_4028 (aux_sym_47 γ.1 T) = A * w.2.1 + aux_sym_4062 b + s • (A * u.2.1) ↔ aux_sym_4028 T = w.2.1 + s • u.2.1 := by
    rw [a3, add_right_comm, add_left_inj, ← Matrix.mul_smul, ← Matrix.mul_add]
    exact ⟨fun h => by simpa [← Matrix.mul_assoc, aux_sym_7635] using congrArg (A' * ·) h, congrArg _⟩
  refine and_congr (iff_of_true a1 hT) (and_congr (and_congr (iff_of_true a1.2 hT.2) ?_)
    ((and_congr_left' e1).trans (and_congr_right fun h => ?_)))
  · show _ * (_ + s • _) = (_ + s • _) * _ ↔ aux_sym_822 (aux_sym_358 T) * (_ + s • _) = (_ + s • _) * aux_sym_822 (aux_sym_358 T)
    rw [aux_sym_6135, ← smul_mul_assoc, ← mul_smul_comm, ← add_mul, ← mul_add]
    generalize w.1 + s • u.1 = t
    change A * aux_sym_822 (aux_sym_358 T) * A' * _ = _ * (A * aux_sym_822 (aux_sym_358 T) * A') ↔ _
    have k : ∀ x y, A * x * A' * (A * y * A') = A * (x * y) * A' := fun x y => by
      linear_combination (norm := noncomm_ring) A * x * aux_sym_7635 * y * A'
    rw [k, k, (IsUnit.of_mul_eq_one _ aux_sym_7635).mul_left_inj, (IsUnit.of_mul_eq_one_right _ aux_sym_7635).mul_right_inj]
  · rw [aux_sym_6438, h, ← add_left_inj (aux_sym_267 (aux_sym_4062 c + (2 : ℝ)⁻¹ • aux_sym_6869 (aux_sym_4062 b) (A * (w.2.1 + s • u.2.1)))) (b := aux_sym_9323 T)]
    refine Eq.congr_right ?_
    ext
    simp [aux_sym_267, aux_sym_6869, Matrix.mul_add, Matrix.add_mul]
    ring

theorem AuxNs334 {M R : ℕ} (G : aux_sym_3620.aux_sym_8606 g M R) (hr : r ≤ R) : ∃ Γ : Finset (aux_sym_5458 (g + r)), Γ.card ≤ aux_sym_3620.E 12 R ∧
    ∀ T ∈ aux_sym_10858 g r, (aux_sym_9137 (aux_sym_358 T)).trace ≤ R → (∀ i j, |aux_sym_4028 T i j| ≤ R) → (∀ i j, |(aux_sym_9323 T i j).re| ≤ R) →
      ∃ γ ∈ Γ, AuxNs3229 γ ∧ auxDef_5027 (aux_sym_47 γ.1 T) := by
  obtain ⟨hR, hκ⟩ := aux_sym_3620.aux_le_lem_4219 G
  obtain ⟨c, -, -, aux_sym_4538, c0, hcR, -⟩ := aux_sym_3620.norm_exp_le_lem_11 G
  obtain ⟨c', h_step_39726, c1, aux_sym_9858⟩ := aux_lem_20946 g c c0 R hR hκ hcR
  have p2 : (0 : ℝ) < aux_sym_3620.E 2 R := Nat.cast_pos.2 (lt_of_lt_of_le (by norm_num) (hR.E 2))
  obtain ⟨C, h_step_6302, aux_sym_4813⟩ := aux_lem_20393 (κ := aux_sym_6975 g) f.aux_sym_6639 (inv_pos.2 p2) (hR.E 2) (aux_sym_3620.up (aux_sym_3620.aux_sym_10407 hR (by
    simp only [Fintype.card_sum, Fintype.card_fin]; repeat' first | exact aux_sym_3620.Le.aux_decl_256 (by with_reducible assumption) | exact aux_sym_3620.AuxNs1116.aux_sym_2072 (by with_reducible assumption) (by positivity) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.AuxNs1116.aux_decl_221 | apply aux_sym_3620.AuxNs1116.add | apply aux_sym_3620.AuxNs1116.mul | apply aux_sym_3620.AuxNs1116.pow | apply aux_sym_3620.AuxNs1116.aux_decl_448 | apply aux_sym_3620.AuxNs1116.aux_sym_60 | apply aux_sym_3620.AuxNs1116.aux_lem_90 | apply aux_sym_3620.AuxNs1116.aux_decl_95 | apply aux_sym_3620.AuxNs1116.aux_lem_84 | apply aux_sym_3620.AuxNs1116.aux_lem_38 | apply aux_sym_3620.AuxNs1116.aux_lem_489) | exact aux_sym_3620.Le.aux_sym_373 | exact aux_sym_3620.AuxNs1116.aux_sym_373))) (inv_inv _).le
  rw [aux_sym_3620.aux_eq_lem_9873] at h_step_6302
  obtain ⟨Γ, S1, aux_sym_7370⟩ := aux_decl_297 (aux_sym_3620.E 10 R) (fun (d : aux_sym_6975 g × aux_sym_6975 g ⊕ aux_sym_6975 g × Fin r ⊕ Fin r × Fin r → ℤ) (γ : aux_sym_5458 (g + r)) =>
    aux_sym_345 γ.1 = aux_sym_175 (aux_sym_345 (of fun i j => d (.inl (i, j)))) ((of fun i j => d (.inr (.inl (i, j)))).map Int.cast)
      ((2 : ℚ)⁻¹ • (of fun i j => d (.inr (.inr (i, j)))).map Int.cast))
    fun d p q a b => Subtype.ext (aux_sym_5009 (a.trans b.symm))
  have io := aux_sym_3620.aux_sym_1244 hR hκ
  have aux_sym_7579 := aux_sym_3620.aux_le_lem_6896 0 R
  refine ⟨Γ, S1.trans (aux_sym_3620.aux_sym_302 (k := 11) hR (by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have := aux_sym_3620.aux_sym_8093 11 hκ; have := aux_sym_3620.aux_sym_8093 11 hr; have := aux_sym_3620.up (k := 11) (le_refl (aux_sym_3620.E 10 R)); repeat' first | exact aux_sym_3620.Le.aux_decl_256 (by with_reducible assumption) | exact aux_sym_3620.AuxNs1116.aux_sym_2072 (by with_reducible assumption) (by positivity) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.AuxNs1116.aux_decl_221 | apply aux_sym_3620.AuxNs1116.add | apply aux_sym_3620.AuxNs1116.mul | apply aux_sym_3620.AuxNs1116.pow | apply aux_sym_3620.AuxNs1116.aux_decl_448 | apply aux_sym_3620.AuxNs1116.aux_sym_60 | apply aux_sym_3620.AuxNs1116.aux_lem_90 | apply aux_sym_3620.AuxNs1116.aux_decl_95 | apply aux_sym_3620.AuxNs1116.aux_lem_84 | apply aux_sym_3620.AuxNs1116.aux_lem_38 | apply aux_sym_3620.AuxNs1116.aux_lem_489) | exact aux_sym_3620.Le.aux_sym_373 | exact aux_sym_3620.AuxNs1116.aux_sym_373)), fun T hT t1 t2 aux_sym_9222 => ?_⟩
  obtain ⟨γ, hγ, j⟩ : ∃ γ, AuxNs3229 γ ∧ auxDef_5027 (aux_sym_47 γ.1 T) := by
    obtain ⟨γ₀, j⟩ := G.red.1 _ hT.2
    obtain ⟨γ, hγ, c, e, hc⟩ := (aux_sym_1247 g r).2.2.2 γ₀ (-(matrixDef_73 γ₀.1 * aux_sym_4028 T).map Int.floor) ((aux_sym_9323 T).map re + (2 : ℝ)⁻¹ • aux_sym_6869
      (aux_sym_4062 ((-(matrixDef_73 γ₀.1 * aux_sym_4028 T).map Int.floor).map Int.cast)) (matrixDef_73 γ₀.1 * aux_sym_4028 T)) ((((aux_sym_2187 g r).1 T hT).2.1.map _).add
      ((aux_lem_19593 _ _).smul _))
    obtain ⟨a1, a2, a3, aux_sym_6438⟩ := aux_lem_22877 f aux_sym_2187 (aux_lem_3149 aux_sym_1247 hγ e) e hT
    refine ⟨γ, hγ, a1, a2 ▸ j, fun i k => ?_, fun i k => le_trans (le_of_eq ?_) ((hc i k).trans (by norm_num))⟩
    · rw [a3]
      generalize matrixDef_73 γ₀.1 * aux_sym_4028 T = X
      show |X i k + (((-⌊X i k⌋ : ℤ) : ℚ) : ℝ)| ≤ 1
      push_cast
      exact abs_le.2 ⟨by linarith [Int.floor_le (X i k)], by linarith [Int.lt_floor_add_one (X i k)]⟩
    · rw [aux_sym_6438]
      exact congrArg abs ((add_assoc (aux_sym_9323 T i k).re (c i k) _).symm.trans (add_right_comm _ _ _))
  obtain ⟨-, γ₀, b, x, -, e⟩ := (aux_sym_1247 g r).2.2.1 γ hγ
  obtain ⟨-, a2, a3, aux_sym_6438⟩ := aux_lem_22877 f aux_sym_2187 (aux_lem_3149 aux_sym_1247 hγ e) e hT
  obtain ⟨-, -, q, -⟩ := (f.aux_sym_9303 g).1 (aux_sym_358 T) hT.2
  have aux_sym_1323 := fun i k => (aux_le_lem_7593 q.posSemidef i k).trans t1
  have aux_sym_3555 : AuxNs143 c (aux_sym_47 γ₀.1 (aux_sym_358 T)) := aux_sym_4538 ▸ G.red.2.1 _ (a2 ▸ j.2.1)
  have aux_sym_8407 : ∀ i k, |matrixDef_73 γ₀.1 i k| ≤ aux_sym_3620.E 8 R := fun i k => (aux_sym_4813 (aux_sym_9137 (aux_sym_358 T)) _ (fun _ => 1) _ γ₀.1 γ₀⁻¹.1
    (2 * Fintype.card (aux_sym_6975 g) + 1) (aux_sym_7558 f.aux_sym_9303 hT.2 aux_sym_1323 p2 (aux_sym_3620.aux_le_lem_179 2 le_rfl) (aux_sym_3620.aux_decl_526 (k := 1) hR (by
      have := aux_sym_3620.up (k := 1) aux_sym_7579; repeat' first | exact aux_sym_3620.Le.aux_decl_256 (by with_reducible assumption) | exact aux_sym_3620.AuxNs1116.aux_sym_2072 (by with_reducible assumption) (by positivity) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.AuxNs1116.aux_decl_221 | apply aux_sym_3620.AuxNs1116.add | apply aux_sym_3620.AuxNs1116.mul | apply aux_sym_3620.AuxNs1116.pow | apply aux_sym_3620.AuxNs1116.aux_decl_448 | apply aux_sym_3620.AuxNs1116.aux_sym_60 | apply aux_sym_3620.AuxNs1116.aux_lem_90 | apply aux_sym_3620.AuxNs1116.aux_decl_95 | apply aux_sym_3620.AuxNs1116.aux_lem_84 | apply aux_sym_3620.AuxNs1116.aux_lem_38 | apply aux_sym_3620.AuxNs1116.aux_lem_489) | exact aux_sym_3620.Le.aux_sym_373 | exact aux_sym_3620.AuxNs1116.aux_sym_373)))
    ((f.aux_sym_6639 _ Unit _ _ _ c1 (aux_sym_9858 _ aux_sym_3555).1).1 _ (inv_pos.2 p2) (inv_le_of_inv_le₀ c1 h_step_39726)) (by positivity)
    (aux_eq_lem_13167 f.hL2 γ₀ hT.2 (aux_sym_9858 _ aux_sym_3555).1.1) (by rw [aux_eq_lem_446, trace_one]; linarith) i k).trans
    (aux_sym_3620.aux_le_lem_9081 (k := 7) hR (aux_sym_3620.aux_le_lem_10282 h_step_6302) (by positivity) (by have := aux_sym_3620.up (k := 7) io; repeat' first | exact aux_sym_3620.Le.aux_decl_256 (by with_reducible assumption) | exact aux_sym_3620.AuxNs1116.aux_sym_2072 (by with_reducible assumption) (by positivity) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.AuxNs1116.aux_decl_221 | apply aux_sym_3620.AuxNs1116.add | apply aux_sym_3620.AuxNs1116.mul | apply aux_sym_3620.AuxNs1116.pow | apply aux_sym_3620.AuxNs1116.aux_decl_448 | apply aux_sym_3620.AuxNs1116.aux_sym_60 | apply aux_sym_3620.AuxNs1116.aux_lem_90 | apply aux_sym_3620.AuxNs1116.aux_decl_95 | apply aux_sym_3620.AuxNs1116.aux_lem_84 | apply aux_sym_3620.AuxNs1116.aux_lem_38 | apply aux_sym_3620.AuxNs1116.aux_lem_489) | exact aux_sym_3620.Le.aux_sym_373 | exact aux_sym_3620.AuxNs1116.aux_sym_373))
  have aux_sym_6691 := aux_le_lem_10267 aux_sym_8407 t2
  have h_step_17264 := le_refl (aux_sym_3620.E 8 R)
  have aux_sym_5404 : ∀ i k, |aux_sym_4062 (b.map Int.cast) i k| ≤ aux_sym_3620.E 9 R := fun i k => by
    rw [← sub_eq_of_eq_add' a3]
    exact ((abs_sub _ _).trans (add_le_add (j.2.2.1 i k) (aux_sym_6691 i k))).trans (aux_sym_3620.aux_decl_526 (k := 8) hR (by have := aux_sym_3620.up (k := 8) io; have := aux_sym_3620.up (k := 8) aux_sym_7579; repeat' first | exact aux_sym_3620.Le.aux_decl_256 (by with_reducible assumption) | exact aux_sym_3620.AuxNs1116.aux_sym_2072 (by with_reducible assumption) (by positivity) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.AuxNs1116.aux_decl_221 | apply aux_sym_3620.AuxNs1116.add | apply aux_sym_3620.AuxNs1116.mul | apply aux_sym_3620.AuxNs1116.pow | apply aux_sym_3620.AuxNs1116.aux_decl_448 | apply aux_sym_3620.AuxNs1116.aux_sym_60 | apply aux_sym_3620.AuxNs1116.aux_lem_90 | apply aux_sym_3620.AuxNs1116.aux_decl_95 | apply aux_sym_3620.AuxNs1116.aux_lem_84 | apply aux_sym_3620.AuxNs1116.aux_lem_38 | apply aux_sym_3620.AuxNs1116.aux_lem_489) | exact aux_sym_3620.Le.aux_sym_373 | exact aux_sym_3620.AuxNs1116.aux_sym_373))
  have aux_sym_6023 := aux_le_lem_2831 (g := g)
  refine ⟨γ, aux_sym_7370 (Sum.elim (fun p => γ₀.1 p.1 p.2) (Sum.elim (fun p => b p.1 p.2) fun p => x p.1 p.2)) γ ?_ e, hγ, j⟩
  rintro (p | p | ⟨i, k⟩)
  · exact aux_sym_3620.aux_le_lem_10282 (aux_sym_8407 p.1 p.2)
  · exact aux_sym_3620.aux_le_lem_10282 ((congrArg abs (Rat.cast_intCast (b p.1 p.2))).ge.trans (aux_sym_5404 p.1 p.2))
  have aux_sym_9087 := (abs_sub _ _).trans (add_le_add (aux_le_lem_10267 (aux_le_lem_10267 (A := (matrixDef_73 γ₀.1 * aux_sym_4028 T)ᵀ) (fun i k => aux_sym_6691 k i) aux_sym_6023) aux_sym_5404 i k)
    (aux_le_lem_10267 (aux_le_lem_10267 (A := (aux_sym_4062 (b.map Int.cast))ᵀ) (fun i k => aux_sym_5404 k i) aux_sym_6023) aux_sym_6691 i k))
  have aux_sym_7089 : (x i k : ℝ) = 2 * (aux_sym_9323 (aux_sym_47 γ.1 T) i k).re - 2 * (aux_sym_9323 T i k).re - aux_sym_6869 (aux_sym_4062 (b.map Int.cast)) (matrixDef_73 γ₀.1 * aux_sym_4028 T) i k := by
    rw [aux_sym_6438]
    generalize aux_sym_6869 (aux_sym_4062 (b.map Int.cast)) (matrixDef_73 γ₀.1 * aux_sym_4028 T) = y
    show _ = 2 * ((aux_sym_9323 T i k).re + ((((2 : ℚ)⁻¹ * (x i k : ℚ) : ℚ) : ℝ) + 2⁻¹ * y i k)) - _ - _
    push_cast
    ring
  refine (congrArg abs aux_sym_7089).trans_le (((abs_sub _ _).trans (add_le_add (b := 2 + 2 * (R : ℝ)) ?_ aux_sym_9087)).trans
    (aux_sym_3620.aux_decl_526 (k := 9) hR (by have := le_refl (aux_sym_3620.E 9 R); have := aux_sym_3620.up (k := 9) io; have := aux_sym_3620.up (k := 9) aux_sym_7579; have := aux_sym_3620.up (k := 9) h_step_17264; repeat' first | exact aux_sym_3620.Le.aux_decl_256 (by with_reducible assumption) | exact aux_sym_3620.AuxNs1116.aux_sym_2072 (by with_reducible assumption) (by positivity) | (with_reducible first | apply aux_sym_3620.Le.add | apply aux_sym_3620.Le.mul | apply aux_sym_3620.Le.pow | apply aux_sym_3620.Le.aux_lem_357 | apply aux_sym_3620.AuxNs1116.aux_decl_221 | apply aux_sym_3620.AuxNs1116.add | apply aux_sym_3620.AuxNs1116.mul | apply aux_sym_3620.AuxNs1116.pow | apply aux_sym_3620.AuxNs1116.aux_decl_448 | apply aux_sym_3620.AuxNs1116.aux_sym_60 | apply aux_sym_3620.AuxNs1116.aux_lem_90 | apply aux_sym_3620.AuxNs1116.aux_decl_95 | apply aux_sym_3620.AuxNs1116.aux_lem_84 | apply aux_sym_3620.AuxNs1116.aux_lem_38 | apply aux_sym_3620.AuxNs1116.aux_lem_489) | exact aux_sym_3620.Le.aux_sym_373 | exact aux_sym_3620.AuxNs1116.aux_sym_373)))
  have := abs_le.1 (j.2.2.2 i k)
  have := abs_le.1 (aux_sym_9222 i k)
  exact abs_le.2 ⟨by linarith, by linarith⟩

end AuxNs893.aux_sym_7646
