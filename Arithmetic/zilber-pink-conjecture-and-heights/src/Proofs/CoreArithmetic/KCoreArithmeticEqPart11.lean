import Proofs.MatrixLinear.CoreArithmeticInjNsRingMatrixLinearEq
import Proofs.ArtinGalois.CoreArithmeticNs1376MvpolyPolyFinrank
import Proofs.MatrixLinear.MatrixLinearNs1842WittSubspaceNs680
import Proofs.CoreArithmetic.MatrixLinearNs1842AbsSumExists

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1842.K
open Matrix Complex MatrixLinearNs2372
open MatrixLinearNs2372.ComplexAnalyticNs108 (ArtinGaloisFramesNs coreArithmeticDef_62 sumDef_8 coreArithmeticDef_20 coreArithmeticDef_2886 IsCardExistsPred94)
variable {g r M : ℕ}

@[simp] theorem core_arithmetic_eq_lem_22574 (η : ArtinGaloisFramesNs g) (i : Fin g) : matrix_det_eq_lem (r := r) η (.inl (Fin.castAdd r i)) = η (.inl i) := by simp [matrix_det_eq_lem, matrix_linear_eq_lem_9940]
@[simp] theorem core_arithmetic_eq_zero_lem_418 (η : ArtinGaloisFramesNs g) (i : Fin g) : matrix_det_eq_lem (r := r) η (.inr (Fin.castAdd r i)) = η (.inr i) := by simp [matrix_det_eq_lem, matrix_linear_eq_lem_9940]
@[simp] theorem core_arithmetic_eq_zero_lem_598 (η : ArtinGaloisFramesNs g) (i : Fin r) : matrix_det_eq_lem η (.inl (Fin.natAdd g i)) = 0 := by simp [matrix_det_eq_lem, matrix_linear_eq_lem_9940]
@[simp] theorem core_arithmetic_eq_zero_lem_1018 (η : ArtinGaloisFramesNs g) (i : Fin r) : matrix_det_eq_lem η (.inr (Fin.natAdd g i)) = 0 := by simp [matrix_det_eq_lem, matrix_linear_eq_lem_9940]
theorem core_arithmetic_eq_lem_25188 (i : Fin g) (j : Fin r) : Fin.castAdd r i ≠ Fin.natAdd g j := fun e => by
  have := congrArg Fin.val e
  simp at this; omega
theorem core_arithmetic_eq_lem_6052 {α : Type} {a b : artinGaloisDef_1040 (g + r) → α} (h1 : ∀ i, a (.inl (Fin.castAdd r i)) = b (.inl (Fin.castAdd r i)))
    (h2 : ∀ i, a (.inr (Fin.castAdd r i)) = b (.inr (Fin.castAdd r i)))
    (h3 : ∀ i, a (.inl (Fin.natAdd g i)) = b (.inl (Fin.natAdd g i)))
    (h4 : ∀ i, a (.inr (Fin.natAdd g i)) = b (.inr (Fin.natAdd g i))) : a = b :=
  funext fun i => match i with
    | .inl i => Fin.addCases (motive := fun i => a (.inl i) = b (.inl i)) h1 h3 i
    | .inr i => Fin.addCases (motive := fun i => a (.inr i) = b (.inr i)) h2 h4 i
def coreArithmeticDef_1448 (r : ℕ) : ArtinGaloisFramesNs g →ₗ[ℤ] ArtinGaloisFramesNs (g + r) where
  toFun := matrix_det_eq_lem
  map_add' a b := core_arithmetic_eq_lem_6052 (by simp) (by simp) (by simp) (by simp)
  map_smul' k a := core_arithmetic_eq_lem_6052 (by simp) (by simp) (by simp) (by simp)
theorem matrix_linear_eq_of_submodule_lem_124 (a b : ArtinGaloisFramesNs g) : matrix_det_eq_lem (r := r) (a + b) = matrix_det_eq_lem a + matrix_det_eq_lem b := (coreArithmeticDef_1448 r).map_add a b
theorem core_arithmetic_eq_lem_2944 (k : ℤ) (a : ArtinGaloisFramesNs g) : matrix_det_eq_lem (r := r) (k • a) = k • matrix_det_eq_lem a := (coreArithmeticDef_1448 r).map_smul k a
def up (m : Fin r → ℤ) : ArtinGaloisFramesNs (g + r) := Sum.elim 0 (Fin.addCases 0 m)
def card_abs_prod_le_lem (a : ArtinGaloisFramesNs (g + r)) : ArtinGaloisFramesNs g := a ∘ Sum.map (Fin.castAdd r) (Fin.castAdd r)
theorem sum_eq_lem_1494 (a : ArtinGaloisFramesNs (g + r)) : a = up (fun j => a (.inr (Fin.natAdd g j))) + matrix_det_eq_lem (card_abs_prod_le_lem a) +
    ∑ j, a (.inl (Fin.natAdd g j)) • low ℤ g j :=
  core_arithmetic_eq_lem_6052 (by simp [up, card_abs_prod_le_lem, low, Pi.single_apply, core_arithmetic_eq_lem_25188]) (by simp [up, card_abs_prod_le_lem, low]) (by simp [up, low, Pi.single_apply])
    (by simp [up, low])
theorem sum_eq_lem_2080 (m : Fin r → ℤ) : up (g := g) m = ∑ j, m j • up (Pi.single j 1) :=
  core_arithmetic_eq_lem_6052 (by simp [up]) (by simp [up]) (by simp [up]) (by simp [up, Pi.single_apply])
def IsMvpolyPolyLtPred22 (o : complexAnalyticDef_96 r) (j : Fin r) : ℤ := o.elim 0 fun p => if j = p.1.1 ∨ j = p.1.2 then 1 else 0

theorem core_arithmetic_eq_lem_7450 (hM : 0 < M) {L : ℕ} (hL : 0 < L) (c₀ : MatrixLinearNs1568 g M) (T : ArtinGaloisNs1088 (g + r)) (o : complexAnalyticDef_96 r) (c : MatrixLinearNs1568 g M) :
    matrix_linear_le_lem_562 (M * L) c₀ T ((-(4 * (M * L)) : ℤ) • up (IsMvpolyPolyLtPred22 o) + (4 * L : ℤ) • matrix_det_eq_lem fun i => ((c i : ℕ) : ℤ)) =
      F.linear_recurrence_le_lem (OptimalSubvarieties.co M) (none, c₀) T (o, c) := by
  have : (M : ℚ) ≠ 0 := by positivity
  have : (L : ℚ) ≠ 0 := by positivity
  rw [matrix_linear_le_lem_562, F.linear_recurrence_le_lem, OptimalSubvarieties.co.eq_1 M T (o, c)]
  congr 2
  refine core_arithmetic_eq_lem_6052 (fun i => ?_) (fun i => ?_) (fun i => by simp [up]) fun i => ?_
  · simp [up]; field_simp
  · simp [up]; field_simp
  · cases o with
    | none => simp [up, IsMvpolyPolyLtPred22]
    | some p =>
      simp only [up, IsMvpolyPolyLtPred22, Pi.add_apply, Pi.smul_apply, Sum.elim_inr, Fin.addCases_right, core_arithmetic_eq_zero_lem_1018, Option.elim_some]
      split_ifs
      · simp; field_simp
      · simp
theorem core_arithmetic_eq_lem_5574 {q : ℕ} (hq : 0 < q) (L : ℕ) (c₀ : MatrixLinearNs1568 g M) (T : ArtinGaloisNs1088 (g + r)) (a : ArtinGaloisFramesNs (g + r)) :
    matrix_linear_le_lem_562 (q * L) c₀ T ((q : ℤ) • a) = matrix_linear_le_lem_562 L c₀ T a := by
  have : (q : ℚ) ≠ 0 := by positivity
  rw [matrix_linear_le_lem_562, matrix_linear_le_lem_562]; congr 2; funext i
  simp only [Pi.smul_apply, smul_eq_mul]; push_cast
  rw [mul_left_comm, mul_div_mul_left _ _ this]

theorem core_arithmetic_eq_lem_9424 {F : Type} [Field F] {h : ℤ} {ζ : ℤ → F} {u : ArtinGaloisFramesNs (g + r) → F} (S : SumStruct60 h ζ u) {c : F} (c0 : c ≠ 0) :
    SumStruct60 h ζ fun a => c * u a :=
  ⟨CoreArithmeticInjNs.matrix_linear_eq_lem_6698 S.pure c, fun a => by rw [S.even], fun a n => by rw [S.convex_measure_exists_lem_240, mul_left_comm],
    fun a j => by rw [S.low, mul_left_comm], fun a b d e y hy => by
      have := congrArg (c ^ 4 * ·) (S.core_arithmetic_prop_of_sum_lem_62 a b d e y hy)
      simp only [Finset.mul_sum] at this
      refine Eq.trans (by ring) (this.trans (Finset.sum_congr rfl fun i _ => by ring)),
    fun a => (S.nz a).imp fun _ he => mul_ne_zero c0 he⟩

theorem core_arithmetic_prop_lem_752 (IsMatrixSumEqPred2 : IsArtinGaloisLtPred8) {L : ℕ} (hL : 0 < L) (c₀ : MatrixLinearNs1568 g M) {T : ArtinGaloisNs1088 (g + r)} (hT : T ∈ absDef_574 g r)
    (n0 : OptimalSubvarieties.co M T (none, c₀) ≠ 0) : SumStruct60 (2 * (L : ℤ)) (coreArithmeticDef_2886 (2 * L)) (matrix_linear_le_lem_562 L c₀ T) := by
  have S := IsMatrixSumEqPred2 g r (2 * L) (by omega) T hT
  have e : matrix_linear_le_lem_562 L c₀ T = fun a => (OptimalSubvarieties.co M T (none, c₀))⁻¹ * matrix_linear_ne_zero_lem_22 T fun i => (a i : ℚ) / (2 * (2 * L : ℕ)) := by
    funext a; rw [matrix_linear_le_lem_562, div_eq_inv_mul]; congr 2; funext i; push_cast; ring
  rw [e]
  exact core_arithmetic_eq_lem_9424 S (inv_ne_zero n0)

section
variable {F : Type} [CommRing F] {h : ℤ} {ζ : ℤ → F} {u : ArtinGaloisFramesNs (g + r) → F}
theorem core_arithmetic_eq_lem_9716 (S : SumStruct60 h ζ u) (j : Fin r) (k : ℤ) (a : ArtinGaloisFramesNs (g + r)) :
    u (a + k • low ℤ g j) = ζ (k * coreArithmeticDef_62 (low ℤ g j) a) * u a := by
  have nat : ∀ (n : ℕ) a, u (a + (n : ℤ) • low ℤ g j) = ζ (n * coreArithmeticDef_62 (low ℤ g j) a) * u a := fun n a => by
    induction n with
    | zero => simp [S.pure.z0]
    | succ n ih =>
      rw [Nat.cast_succ, add_smul, one_smul, ← add_assoc, S.low, ih, ← mul_assoc, ← S.pure.core_arithmetic_le_lem_4540]
      congr 2; rw [CoreArithmeticInjNs.matrix_linear_eq_lem_2212, CoreArithmeticInjNs.matrix_linear_eq_lem_10496, CoreArithmeticInjNs.matrix_linear_eq_zero_lem_1598]; ring
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · exact nat n a
  · have := nat n (a + -(n : ℤ) • low ℤ g j)
    rw [add_assoc, ← add_smul, neg_add_cancel, zero_smul, add_zero] at this
    rw [this, ← mul_assoc, ← S.pure.core_arithmetic_le_lem_4540, CoreArithmeticInjNs.matrix_linear_eq_lem_2212, CoreArithmeticInjNs.matrix_linear_eq_lem_10496, CoreArithmeticInjNs.matrix_linear_eq_zero_lem_1598, mul_zero, add_zero, neg_mul,
      neg_add_cancel, S.pure.z0, one_mul]
theorem witt_subspace_ne_lem_30 (S : SumStruct60 h ζ u) (d : ℤ) (k : Fin r → ℤ) (a : ArtinGaloisFramesNs (g + r)) :
    ∃ n, u (a + ∑ j, (d * k j) • low ℤ g j) = ζ (d * n) * u a := by
  induction (Finset.univ : Finset (Fin r)) using Finset.induction_on with
  | empty => exact ⟨0, by simp [S.pure.z0]⟩
  | insert j s hj ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨_, by rw [Finset.sum_insert hj, add_comm (_ • _), ← add_assoc, core_arithmetic_eq_lem_9716 S, hn, ← mul_assoc, ← S.pure.core_arithmetic_le_lem_4540,
      mul_assoc d, ← mul_add]⟩
end

theorem SumStruct2 (IsMatrixSumEqPred2 : IsArtinGaloisLtPred8) (tr : ArtinGaloisNs3102) : ∃ e : ℕ, ∀ g r M (c₀ : MatrixLinearNs1568 g M), 4 ∣ M → 0 < M → ∀ T ∈ absDef_574 g r,
    OptimalSubvarieties.co M T (none, c₀) ≠ 0 → ∀ L : ℕ, 0 < L → ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (ν : ℂ → Γ)
    (A : Subring ℂ) (K B : Γ), 1 ≤ K → 1 ≤ B → (∀ a, matrix_linear_le_lem_562 (M * L) c₀ T a ∈ A) →
    (∀ k, coreArithmeticDef_2886 (2 * (M * L)) k ∈ A ∧ ν (coreArithmeticDef_2886 (2 * (M * L)) k) = 1) → (∀ x ∈ A, ∀ y ∈ A, ν (x * y) = ν x * ν y) →
    (∀ x ∈ A, ∀ f : (artinGaloisDef_1040 g → Fin 2) → ℂ, (∀ i, f i ∈ A) → 2 ^ g * x = ∑ i, f i → ∃ i, ν x ≤ K * ν (f i)) →
    (∀ a : ArtinGaloisFramesNs (g + r), ∃ m : ArtinGaloisFramesNs g, ν (matrix_linear_le_lem_562 (M * L) c₀ T (a + ((M * L : ℕ) : ℤ) • matrix_det_eq_lem m)) ≠ 0) →
    (∀ c, ν (F.linear_recurrence_le_lem (OptimalSubvarieties.co M) (none, c₀) T c) ≤ B) →
    (∃ U, IsAbsProdExistsPred U ∧ ∀ c ∈ U, 1 ≤ B * ν (F.linear_recurrence_le_lem (OptimalSubvarieties.co M) (none, c₀) T c)) → ∀ (a : ArtinGaloisFramesNs (g + r)) (n : ℕ),
    ∑ j, |a (.inr (Fin.natAdd g j))| ≤ 4 * (M * L) * n → ν (matrix_linear_le_lem_562 (M * L) c₀ T a) ≤ (B * K) ^ (e * (n ^ 2 + 1)) ∧
      ∃ m : ArtinGaloisFramesNs g, 1 ≤ (B * K) ^ (e * (n ^ 2 + 1)) * ν (matrix_linear_le_lem_562 (M * L) c₀ T (a + ((M * L : ℕ) : ℤ) • matrix_det_eq_lem m)) := by
  obtain ⟨e, tr⟩ := tr
  refine ⟨3 * ((e + 2) * e), ?_⟩
  rintro g r M c₀ ⟨q, hq⟩ hM T hT n0 L hL Γ _ ν A K B hK hB core_arithmetic_mem_lem_1174 zmodZmodDef_140 mul det_eq_lem_342 nz mvpoly_poly_ideal_exists_lem_42 ⟨U, ⟨⟨U₀, PolynomialRingsNs994, PolynomialRingsNs2000⟩, PolynomialRingsNs1746⟩, lo⟩ a n hn
  have convexMeasureDef_642 : 0 < M * L := Nat.mul_pos hM hL
  have S := core_arithmetic_prop_lem_752 IsMatrixSumEqPred2 convexMeasureDef_642 c₀ hT n0
  have co := core_arithmetic_eq_lem_7450 hM hL c₀ T
  generalize matrix_linear_le_lem_562 (M * L) c₀ T = u at *
  obtain ⟨l, hl⟩ : ∃ l : ℤ, l = (M * L : ℕ) := ⟨_, rfl⟩
  have hl' : (M : ℤ) * L = l := by rw [hl]; push_cast; rfl
  have h_lt_hyp_74 : l = 4 * L * q := by rw [← hl', hq]; push_cast; ring
  rw [← hl] at S nz ⊢
  rw [hl'] at co hn
  let φ : ArtinGaloisFramesNs (g + r) → Γ := fun a => ν (u a)
  have matrixMatrixDef_208 : ∀ {a b k}, u a = coreArithmeticDef_2886 (2 * (M * L)) k * u b → φ a = φ b := fun {a b k} h => by
    simp only [φ]; rw [h, mul _ (zmodZmodDef_140 k).1 _ (core_arithmetic_mem_lem_1174 b), (zmodZmodDef_140 k).2, one_mul]
  have red : ∀ (a : ArtinGaloisFramesNs (g + r)) (m : ArtinGaloisFramesNs g), ∃ c : artinGaloisDef_1040 g → Fin 4, φ (a + l • matrix_det_eq_lem m) = φ (a + l • matrix_det_eq_lem fun i => ((c i : ℕ) : ℤ)) := fun a m => by
    have : ∀ i, ∃ (c : Fin 4) (k : ℤ), m i = (c : ℕ) + 4 * k := fun i =>
      ⟨⟨(m i % 4).toNat, by omega⟩, m i / 4, by simp only; omega⟩
    choose c k h using this
    refine ⟨c, Eq.trans (congrArg φ ?_) (matrixMatrixDef_208 (S.convex_measure_exists_lem_240 _ k))⟩
    rw [show m = (fun i => ((c i : ℕ) : ℤ)) + (4 : ℤ) • k from funext h, matrix_linear_eq_of_submodule_lem_124, core_arithmetic_eq_lem_2944]; module
  choose cm abs_eq_lem_1044 using fun a : ArtinGaloisFramesNs (g + r) => Finite.exists_max fun c : artinGaloisDef_1040 g → Fin 4 => φ (a + l • matrix_det_eq_lem fun i => ((c i : ℕ) : ℤ))
  let ψ : ArtinGaloisFramesNs (g + r) → Γ := fun a => φ (a + l • matrix_det_eq_lem fun i => ((cm a i : ℕ) : ℤ))
  have le : ∀ (a : ArtinGaloisFramesNs (g + r)) (m : ArtinGaloisFramesNs g), φ (a + l • matrix_det_eq_lem m) ≤ ψ a := fun a m => by obtain ⟨c, h⟩ := red a m; exact h.trans_le (abs_eq_lem_1044 a c)
  have matrix_linear_mem_lem_1976 : ∀ a, φ a ≤ ψ a := fun a => by simpa [show matrix_det_eq_lem (r := r) (0 : ArtinGaloisFramesNs g) = 0 from (coreArithmeticDef_1448 r).map_zero] using le a 0
  have pB : ∀ o, ψ ((-(4 * l)) • up (IsMvpolyPolyLtPred22 o)) ≤ B := fun o => by
    have q0 : 0 < q := by omega
    have := mvpoly_poly_ideal_exists_lem_42 (o, fun i => ⟨q * cm ((-(4 * l)) • up (IsMvpolyPolyLtPred22 o)) i, by
      exact (Nat.mul_lt_mul_of_pos_left (Fin.is_lt _) q0).trans_eq (by omega)⟩)
    rw [← co] at this
    refine le_of_eq_of_le (congrArg φ ?_) this
    congr 1
    conv_lhs => rw [h_lt_hyp_74, mul_smul, ← core_arithmetic_eq_lem_2944, ← h_lt_hyp_74]
    rfl
  have polynomial_rings_lt_lem_158 : (-(4 * l)) • up (g := g) (IsMvpolyPolyLtPred22 (none : complexAnalyticDef_96 r)) = 0 :=
    core_arithmetic_eq_lem_6052 (by simp [up]) (by simp [up]) (by simp [up]) (by simp [up, IsMvpolyPolyLtPred22])
  obtain ⟨-, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352⟩ := tr _ _ Γ (l • coreArithmeticDef_1448 r).toAddMonoidHom 2 K B φ ψ ⟨⟨hK, hB⟩, fun a => congrArg ν (S.even a),
    fun a b c d y h => by
      have val_fld_1812 : ∀ a b c d, u a * u b * u c * u d ∈ A ∧ ν (u a * u b * u c * u d) = φ a * φ b * φ c * φ d :=
        fun a b c d => ⟨mul_mem (mul_mem (mul_mem (core_arithmetic_mem_lem_1174 a) (core_arithmetic_mem_lem_1174 b)) (core_arithmetic_mem_lem_1174 c)) (core_arithmetic_mem_lem_1174 d), by
          rw [mul _ (mul_mem (mul_mem (core_arithmetic_mem_lem_1174 a) (core_arithmetic_mem_lem_1174 b)) (core_arithmetic_mem_lem_1174 c)) _ (core_arithmetic_mem_lem_1174 d), mul _ (mul_mem (core_arithmetic_mem_lem_1174 a) (core_arithmetic_mem_lem_1174 b)) _ (core_arithmetic_mem_lem_1174 c),
            mul _ (core_arithmetic_mem_lem_1174 a) _ (core_arithmetic_mem_lem_1174 b)]⟩
      obtain ⟨i, hi⟩ := det_eq_lem_342 _ (val_fld_1812 a b c d).1 _ (fun i => mul_mem (zmodZmodDef_140 _).1 (val_fld_1812 _ _ _ _).1) (S.core_arithmetic_prop_of_sum_lem_62 a b c d y h)
      rw [(val_fld_1812 _ _ _ _).2, mul _ (zmodZmodDef_140 _).1 _ (val_fld_1812 _ _ _ _).1, (zmodZmodDef_140 _).2, one_mul, (val_fld_1812 _ _ _ _).2, mul_smul] at hi
      exact ⟨coreArithmeticDef_20 i, hi⟩, le, fun a => ⟨_, rfl⟩, polynomial_rings_lt_lem_158 ▸ pB none, fun m => by
      obtain ⟨c, hc, h⟩ := PolynomialRingsNs994.2 m
      choose k hk using h
      have := lo _ (PolynomialRingsNs2000 c hc)
      rw [← co, polynomial_rings_lt_lem_158, zero_add] at this
      refine ⟨k, this.trans_eq (congrArg (B * φ ·) ?_)⟩
      change _ = l • matrix_det_eq_lem _
      rw [← core_arithmetic_eq_lem_2944, ← core_arithmetic_eq_lem_2944, ← hl']
      congr 1; funext i
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      linear_combination (L : ℤ) * hk i⟩ fun a h => by
    obtain ⟨m, hm⟩ := nz a
    exact hm (le_zero_iff.1 (h ▸ le a m))
  have matrix_linear_mem_lem_1776 : 1 ≤ K * B := one_le_mul hK hB
  have contDef_4 : ∀ o, ψ ((-(4 * l)) • up (IsMvpolyPolyLtPred22 o)) ≤ B * (K * B) ^ e ∧ 1 ≤ B * (K * B) ^ e * ψ ((-(4 * l)) • up (IsMvpolyPolyLtPred22 o)) :=
    fun o => ⟨(pB o).trans (le_mul_of_one_le_right' (one_le_pow₀ matrix_linear_mem_lem_1776)), by
      obtain ⟨c, hc⟩ := PolynomialRingsNs1746 o
      have := lo _ hc
      rw [← co] at this
      rw [mul_assoc]
      refine this.trans (mul_le_mul' le_rfl ((matrix_linear_mem_lem_1976 _).trans (t2 _ _ M hM ⟨(4 : ℤ) • fun i => ((c i : ℕ) : ℤ), ?_⟩)))
      change l • matrix_det_eq_lem _ = _
      rw [core_arithmetic_eq_lem_2944, ← hl']; module⟩
  have e1 : ∀ i : Fin r, IsMvpolyPolyLtPred22 (some ⟨(i, i), le_rfl⟩) = Pi.single i 1 := fun i => by
    funext j; simp [IsMvpolyPolyLtPred22, Pi.single_apply]
  have e2 : ∀ (i i' : Fin r) (h : i < i'), (-(4 * l)) • up (g := g) (IsMvpolyPolyLtPred22 (some ⟨(i, i'), h.le⟩)) =
      (-(4 * l)) • up (Pi.single i 1) + (-(4 * l)) • up (Pi.single i' 1) := fun i i' h => by
    rw [← smul_add]; congr 1
    refine core_arithmetic_eq_lem_6052 (by simp [up]) (by simp [up]) (by simp [up]) fun j => ?_
    by_cases a1 : j = i
    · simp [up, IsMvpolyPolyLtPred22, a1, h.ne]
    · simp [up, IsMvpolyPolyLtPred22, a1, Pi.single_apply]
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = 4 * (M * L) := ⟨_, rfl⟩
  have hN' : (N : ℤ) = 4 * l := by rw [hN, hl]; push_cast; rfl
  obtain ⟨s1, s2⟩ := matrix_linear_lt_lem_352 r (fun i => (-(4 * l)) • up (Pi.single i 1)) (B * (K * B) ^ e)
    (fun j => -a (.inr (Fin.natAdd g j))) (N * n) (one_le_mul hB (one_le_pow₀ matrix_linear_mem_lem_1776)) (fun i => e1 i ▸ contDef_4 _)
    (fun i i' ne => by
      rcases lt_or_gt_of_ne ne with h | h
      · exact e2 i i' h ▸ contDef_4 _
      · rw [add_comm]; exact e2 i' i h ▸ contDef_4 _) (by simpa [hN'] using hn)
  have coreArithmeticDef_660 : ∑ j, -a (.inr (Fin.natAdd g j)) • (-(4 * l)) • up (g := g) (Pi.single j 1) =
      (4 * l) • up fun j => a (.inr (Fin.natAdd g j)) := by
    rw [sum_eq_lem_2080 fun j => a _, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by module
  rw [coreArithmeticDef_660] at s1 s2
  have sh : ∀ m : ArtinGaloisFramesNs g, φ (N • a + l • matrix_det_eq_lem m) = φ (((4 * l) • up fun j => a (.inr (Fin.natAdd g j))) + l • matrix_det_eq_lem m) := fun m => by
    obtain ⟨k, hk⟩ := witt_subspace_ne_lem_30 S (4 * l) (fun j => a (.inl (Fin.natAdd g j)))
      (((4 * l) • up fun j => a (.inr (Fin.natAdd g j))) + l • matrix_det_eq_lem m + (2 * (2 * l)) • matrix_det_eq_lem (card_abs_prod_le_lem a))
    refine Eq.trans (congrArg φ ?_) ((matrixMatrixDef_208 hk).trans (matrixMatrixDef_208 (S.convex_measure_exists_lem_240 _ _)))
    conv_lhs => rw [← natCast_zsmul, hN', sum_eq_lem_1494 a]
    simp only [mul_smul (4 * l), ← Finset.smul_sum]
    module
  rw [← show ψ (N • a) = _ from le_antisymm ((sh _).trans_le (le _ _)) ((sh _).symm.trans_le (le _ _))] at s1 s2
  obtain ⟨witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180⟩ := matrix_linear_le_lem_2088 a N
  have MatrixLinearNs996 : N ^ 2 ≠ 0 := pow_ne_zero 2 (by omega)
  have b : (K * B) ^ (e * (N ^ 2 + 1)) * (B * (K * B) ^ e * K * B) ^ (e * ((N * n) ^ 2 + 1)) ≤
      ((B * K) ^ (3 * ((e + 2) * e) * (n ^ 2 + 1))) ^ N ^ 2 := by
    have : B * (K * B) ^ e * K * B ≤ (K * B) ^ (e + 2) := by
      rw [mul_assoc _ K, pow_succ, pow_succ']
      exact mul_le_mul' (mul_le_mul' (le_mul_of_one_le_left' hK) le_rfl) le_rfl
    refine (mul_le_mul' le_rfl (pow_le_pow_left' this _)).trans ?_
    rw [← pow_mul, ← pow_add, ← pow_mul, mul_comm B, mul_pow N]
    refine pow_le_pow_right₀ matrix_linear_mem_lem_1776 ?_
    obtain ⟨x, hx⟩ := Nat.exists_eq_succ_of_ne_zero MatrixLinearNs996
    rw [hx]
    generalize n ^ 2 = y
    have : 3 * ((e + 2) * e) * (y + 1) * (x + 1) = e * (x + 1 + 1) + (e + 2) * (e * ((x + 1) * y + 1)) +
      e * (2 * (e + 2) * (x + 1) * y + (3 * e + 5) * x + 2 * e + 2) := by ring
    exact this ▸ Nat.le_add_right _ _
  refine ⟨(matrix_linear_mem_lem_1976 a).trans (le_of_pow_le_pow_left₀ MatrixLinearNs996 zero_le' (witt_subspace_eq_lem_2272.trans ((mul_le_mul' le_rfl s1).trans b))),
    fun i => ((cm a i : ℕ) : ℤ), (one_le_pow_iff_of_nonneg zero_le' MatrixLinearNs996).1 (s2.trans ((mul_le_mul' le_rfl witt_subspace_eq_lem_3180).trans ?_))⟩
  rw [mul_pow _ (ν _), ← mul_assoc, mul_comm (_ ^ (e * ((N * n) ^ 2 + 1)))]
  exact mul_le_mul' b le_rfl

theorem matrix_card_exists_lem {l : ℕ} (hl : 0 < l) (k : ℤ) : coreArithmeticDef_2886 (2 * l) k ^ (32 * l ^ 2) = 1 := by
  rw [CoreArithmeticNs1376.artin_galois_eq_lem_6108, ← zpow_natCast, ← _root_.zpow_mul, mul_comm k, _root_.zpow_mul, zpow_natCast,
    (CoreArithmeticNs1376.artin_galois_eq_lem_9808 (by positivity)).pow_eq_one, _root_.one_zpow]

theorem matrixLinearDef_1624 (IsMatrixSumEqPred2 : IsArtinGaloisLtPred8) (tr : ArtinGaloisNs3102) : ∃ e : ℕ, ∀ g r M (c₀ : MatrixLinearNs1568 g M), 4 ∣ M → 0 < M → ∀ T ∈ absDef_574 g r,
    OptimalSubvarieties.co M T (none, c₀) ≠ 0 → ∀ L : ℕ, 0 < L → ∀ (O : ValuationSubring ℂ) (B : O.ValueGroup), 1 ≤ B →
    (∀ c, O.valuation (F.linear_recurrence_le_lem (OptimalSubvarieties.co M) (none, c₀) T c) ≤ B) →
    (∃ U, IsAbsProdExistsPred U ∧ ∀ c ∈ U, 1 ≤ B * O.valuation (F.linear_recurrence_le_lem (OptimalSubvarieties.co M) (none, c₀) T c)) → ∀ (a : ArtinGaloisFramesNs (g + r)) (n : ℕ),
    ∑ j, |a (.inr (Fin.natAdd g j))| ≤ 4 * (M * L) * n →
      O.valuation (matrix_linear_le_lem_562 (M * L) c₀ T a) ≤ (B * (O.valuation 2)⁻¹ ^ g) ^ (e * (n ^ 2 + 1)) ∧ ∃ m : ArtinGaloisFramesNs g,
      1 ≤ (B * (O.valuation 2)⁻¹ ^ g) ^ (e * (n ^ 2 + 1)) * O.valuation (matrix_linear_le_lem_562 (M * L) c₀ T (a + ((M * L : ℕ) : ℤ) • matrix_det_eq_lem m)) := by
  obtain ⟨e, h⟩ := SumStruct2 IsMatrixSumEqPred2 tr
  refine ⟨e, fun g r M c₀ h4 hM T hT n0 L hL O B hB => ?_⟩
  have convexMeasureDef_642 : 0 < M * L := Nat.mul_pos hM hL
  have v2 : 0 < O.valuation 2 := zero_lt_iff.2 (O.valuation.ne_zero_iff.2 two_ne_zero)
  refine h g r M c₀ h4 hM T hT n0 L hL _ O.valuation ⊤ _ B
    (one_le_pow₀ ((one_le_inv₀ v2).2 ((O.valuation_le_one_iff _).2 (ofNat_mem O 2)))) hB (fun _ => trivial)
    (fun k => ⟨trivial, (pow_eq_one_iff_of_nonneg zero_le' (n := 32 * (M * L) ^ 2) (by positivity)).1 (by
      rw [← map_pow, matrix_card_exists_lem convexMeasureDef_642, map_one])⟩) (fun x _ y _ => map_mul _ x y) (fun x _ f _ e => ?_) fun a => ?_
  · obtain ⟨i, hi⟩ := Finite.exists_max fun i => O.valuation (f i)
    refine ⟨i, ?_⟩
    rw [inv_pow, le_inv_mul_iff₀ (pow_pos v2 g), ← map_pow, ← map_mul, e]
    exact O.valuation.map_sum_le fun k _ => hi k
  · obtain ⟨m, hm⟩ := (core_arithmetic_prop_lem_752 IsMatrixSumEqPred2 convexMeasureDef_642 c₀ hT n0).nz a
    exact ⟨(2 : ℤ) • m, O.valuation.ne_zero_iff.2 (by rwa [core_arithmetic_eq_lem_2944, ← mul_smul, mul_comm _ (2 : ℤ)])⟩

theorem sum_mem_lem_182 {a : ArtinGaloisFramesNs (g + r)} {L n : ℕ} (M : ℕ) (h : ∑ j, |a (.inr (Fin.natAdd g j))| ≤ 4 * L * n) :
    ∑ j, |((M : ℤ) • a) (.inr (Fin.natAdd g j))| ≤ 4 * (M * L) * n := by
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul, Nat.abs_cast, ← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg M)).trans_eq (by ring)

theorem core_arithmetic_eq_lem_21574 (IsMatrixSumEqPred2 : IsArtinGaloisLtPred8) (tr : ArtinGaloisNs3102) : IsValAbsSumExistsPred := by
  obtain ⟨e, h⟩ := matrixLinearDef_1624 IsMatrixSumEqPred2 tr
  refine ⟨e, fun g r M c₀ h_le_hyp_118 hM T hT O B n0 v2 hB h1 h2 L n a hL ha => ?_⟩
  have := (h g r M c₀ (Dvd.dvd.trans ⟨16, rfl⟩ h_le_hyp_118) hM T hT n0 L hL O B hB
    (fun c => ((O.valuation_le_one_iff _).2 (h1 c)).trans hB) h2 _ n (sum_mem_lem_182 M ha)).1
  rwa [core_arithmetic_eq_lem_5574 hM, v2, inv_one, one_pow, mul_one] at this

end OptimalSubvarieties.MatrixLinearNs1842.K
