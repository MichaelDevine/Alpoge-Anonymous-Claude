module
public import Proofs.PolynomialRings.PolynomialRingsNs464ArtinGaloisMem
public import Proofs.WittSubspace.PolynomialRingsNs464ValueWittSubspaceEq

@[expose] public section

noncomputable section
namespace Arithmetic2.PolynomialRingsNs264.PolynomialRingsNs464
open AbcStatement NumberField MvPolynomial Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Arithmetic2.V.MatrixLinearNs1664

section Values
variable {K F : Type} [Field K] [Field F] (z : CoreArithmeticNs62 K F)

private theorem polynomial_rings_eq_lem_4206 {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by
  simp [CoreArithmeticNs62.val, h]

private theorem polynomial_rings_eq_lem_716 {a c : K} (ha : a ∈ z.A) (hc : c ∈ z.A) :
    z.val (a * c) = z.val a * z.val c := by
  rw [polynomial_rings_eq_lem_4206 z (z.A.mul_mem ha hc), polynomial_rings_eq_lem_4206 z ha, polynomial_rings_eq_lem_4206 z hc, ← map_mul]
  rfl

private theorem abelian_heights_eq_lem_2794 {a : K} (ha : a ∈ z.A) (n : ℕ) : z.val (a ^ n) = z.val a ^ n := by
  rw [polynomial_rings_eq_lem_4206 z (z.A.pow_mem ha n), polynomial_rings_eq_lem_4206 z ha, ← map_pow]
  rfl

private theorem polynomial_rings_eq_zero_lem_318 : z.val 0 = 0 := by
  rw [polynomial_rings_eq_lem_4206 z z.A.zero_mem]
  exact map_zero z.φ

end Values

private theorem polynomial_rings_le_lem_1194 {F : Type} [Field F] (w : AbsoluteValue F ℝ) (S : ℕ) :
    0 ≤ matrixLinearDef_886 w S := by
  unfold matrixLinearDef_886
  split_ifs <;> positivity

variable {G : ℕ → ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}

theorem polynomial_rings_exists_lem_150 (hG : CoreArithmeticNs3170 G) (h_mem_hyp_3372 : HeightTransfer.IsValExistsPred32 G)
    (hind : AlgebraicIndependent ℚ (P.x ∘ T)) {g₁ m k t N : ℕ} {u : Fin t → P.K} {f : Fin N → P.K}
    (hF : IsMatrixLinearEqPred736 P m k u f) (log_height_finrank_log_le_lem_8 : Sized2 P T g₁ m k u f)
    {F : Type} [Field F] [NumberField F] (z : CoreArithmeticNs62 P.K F) (hz : IsWittSubspaceMemPred14 (G g₁) (P.x ∘ T) z)
    (w : AbsoluteValue F ℝ) :
    ∃ (b : Fin (P.M + 1)) (I : Fin P.n → Fin t), P.matrixDetDef_90 (u ∘ I) ≠ 0 ∧
      (∀ b', w (z.val (P.x b')) ≤ w (z.val (P.x b))) ∧
      ∀ i, ∃ N' : ℕ, 0 < N' ∧ N' ≤ G g₁ ∧
        w (N' : F) * w (z.val (f i)) ≤
          matrixLinearDef_886 w (G g₁) * (w (z.val (P.x b)) ^ k * w (z.val (P.matrixDetDef_90 (u ∘ I))) ^ m) := by
  classical
  have hgen : ∀ {c : P.K}, AlgOfSize g₁ (P.x ∘ T) c → c ∈ z.A := fun hc =>
    witt_subspace_mem_lem_362 z hG hz hc
  obtain ⟨b, hb⟩ := Finite.exists_max (fun b' : Fin (P.M + 1) => w (z.val (P.x b')))
  have hxb := witt_subspace_ne_zero_lem_44 z hG hz (log_height_finrank_log_le_lem_8.coord b).1 (log_height_finrank_log_le_lem_8.coord b).2 (P.x_ne b)
  have h_lt_hyp_620 : 0 < w (z.val (P.x b)) := w.pos hxb.2
  let S := {I : Fin P.n → Fin t // P.matrixDetDef_90 (u ∘ I) ≠ 0}
  have : Nonempty S := by
    obtain ⟨I, hI⟩ := polynomial_rings_ne_zero_lem_266 hF
    exact ⟨⟨I, hI⟩⟩
  obtain ⟨⟨I, hI0⟩, hI⟩ := Finite.exists_max (fun I' : S => w (z.val (P.matrixDetDef_90 (u ∘ I'.1))))
  have matrix_eq_zero_lem_168 := witt_subspace_ne_zero_lem_44 z hG hz (log_height_finrank_log_le_lem_8.jac I I).1 (log_height_finrank_log_le_lem_8.jac I I).2.1 hI0
  have h_lt_hyp_600 : 0 < w (z.val (P.matrixDetDef_90 (u ∘ I))) := w.pos matrix_eq_zero_lem_168.2
  refine ⟨b, I, hI0, hb, fun i => ?_⟩
  by_cases hfi : f i = 0
  · refine ⟨1, one_pos, le_trans (Nat.one_le_pow _ _ (by omega)) (hG.2 g₁), ?_⟩
    rw [hfi, polynomial_rings_eq_zero_lem_318, map_zero, mul_zero]
    exact mul_nonneg (polynomial_rings_le_lem_1194 w _) (by positivity)
  have hf := witt_subspace_ne_zero_lem_44 z hG hz (log_height_finrank_log_le_lem_8.sec i).1 (log_height_finrank_log_le_lem_8.sec i).2 hfi
  have h_finrank_le_hyp_114 : 0 < w (z.val (f i)) := w.pos hf.2
  let E : ArtinGaloisNs758 := wittSubspaceDef_270 P T hind
  let a : Fin (P.M + 1) ⊕ S → E.K :=
    Sum.elim (fun i' => P.x i' / P.x b) (fun I' => P.matrixDetDef_90 (u ∘ I'.1) / P.matrixDetDef_90 (u ∘ I))
  let c : Unit → E.K := fun _ => P.x b ^ k * P.matrixDetDef_90 (u ∘ I) ^ m / f i
  let : Fintype S := Fintype.ofFinite S
  have h_step_hyp_35856 : Fintype.card S ≤ t ^ P.n := by
    refine (Fintype.card_le_of_injective (Subtype.val : S → (Fin P.n → Fin t))
      Subtype.val_injective).trans ?_
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
  have hcard := log_height_finrank_log_le_lem_8.card
  have hτ : Fintype.card E.τ ≤ g₁ := by
    change Fintype.card (Fin P.n) ≤ g₁
    rw [Fintype.card_fin]
    omega
  have matrix_eq_lem_2288 : E.ConvexMeasureNs1988 g₁ a := by
    refine ⟨hτ, ?_, ?_⟩
    · rw [Fintype.card_sum, Fintype.card_fin]
      omega
    · rintro (i' | I')
      exacts [log_height_finrank_log_le_lem_8.ratio i' b, (log_height_finrank_log_le_lem_8.jac I I'.1).2.2]
  have hfc : E.ConvexMeasureNs1988 g₁ c := by
    refine ⟨hτ, ?_, fun _ => log_height_finrank_log_le_lem_8.quot I b i⟩
    rw [Fintype.card_unit]
    omega
  have zmodDef_48 : ∀ O : ValuationSubring (AlgebraicClosure E.K),
      (∀ q : ℚ, (q : AlgebraicClosure E.K) ∈ O) → (∀ l, algebraMap E.K _ (a l) ∈ O) →
      ∃ l, 1 ≤ O.valuation (algebraMap E.K _ (c l)) := by
    intro O hQ ha
    let h_step_hyp_54108 : ValuationSubring P.K := O.comap (algebraMap P.K (AlgebraicClosure P.K))
    have h_step_hyp_43780 : ∀ q : ℚ, (q : P.K) ∈ h_step_hyp_54108 := fun q =>
      ValuationSubring.mem_comap.2 (by convert hQ q using 1; exact map_ratCast _ q)
    have hb₀ : ∀ i', P.x i' / P.x b ∈ h_step_hyp_54108 := fun i' => ValuationSubring.mem_comap.2 (ha (Sum.inl i'))
    have hI₀ : ∀ I' : Fin P.n → Fin t, P.matrixDetDef_90 (u ∘ I') ≠ 0 →
        P.matrixDetDef_90 (u ∘ I') / P.matrixDetDef_90 (u ∘ I) ∈ h_step_hyp_54108 := fun I' h =>
      ValuationSubring.mem_comap.2 (ha (Sum.inr ⟨I', h⟩))
    have hmem := ValuationSubring.mem_comap.1 (polynomial_rings_mem_lem_426 hF h_step_hyp_54108 h_step_hyp_43780 b hb₀ I hI0 hI₀ i)
    refine ⟨(), val_le_lem_160 O ?_ ?_⟩
    · refine (map_ne_zero_iff _ (algebraMap P.K (AlgebraicClosure P.K)).injective).2 ?_
      exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (P.x_ne b)) (pow_ne_zero _ hI0)) hfi
    · change (algebraMap P.K (AlgebraicClosure P.K)
        (P.x b ^ k * P.matrixDetDef_90 (u ∘ I) ^ m / f i))⁻¹ ∈ O
      rw [← map_inv₀, inv_div]
      exact hmem
  have h_step_hyp_14294 : ∀ l, w (z.val (a l)) ≤ 1 := by
    rintro (i' | ⟨I', hI'⟩)
    · change w (z.val (P.x i' / P.x b)) ≤ 1
      rw [div_eq_mul_inv, polynomial_rings_eq_lem_716 z (hgen (log_height_finrank_log_le_lem_8.coord i').1) (hgen (log_height_finrank_log_le_lem_8.coord b).2), hxb.1,
        map_mul, map_inv₀, ← div_eq_mul_inv]
      exact (div_le_one h_lt_hyp_620).2 (hb i')
    · change w (z.val (P.matrixDetDef_90 (u ∘ I') / P.matrixDetDef_90 (u ∘ I))) ≤ 1
      rw [div_eq_mul_inv, polynomial_rings_eq_lem_716 z (hgen (log_height_finrank_log_le_lem_8.jac I' I').1) (hgen (log_height_finrank_log_le_lem_8.jac I I).2.1), matrix_eq_zero_lem_168.1,
        map_mul, map_inv₀, ← div_eq_mul_inv]
      exact (div_le_one h_lt_hyp_600).2 (hI ⟨I', hI'⟩)
  obtain ⟨N', hN'le, h_card_lt_hyp_22, l, hN'⟩ := h_mem_hyp_3372 E g₁ _ Unit a c matrix_eq_lem_2288 hfc zmodDef_48 F z w hz h_step_hyp_14294
  refine ⟨N', h_card_lt_hyp_22, hN'le, ?_⟩
  have hxA := hgen (log_height_finrank_log_le_lem_8.coord b).1
  have h_mem_hyp_3576 := hgen (log_height_finrank_log_le_lem_8.jac I I).1
  have hN2 :
      w (N' : F) ≤ matrixLinearDef_886 w (G g₁) * w (z.val (P.x b ^ k * P.matrixDetDef_90 (u ∘ I) ^ m / f i)) := hN'
  have hc : z.val (P.x b ^ k * P.matrixDetDef_90 (u ∘ I) ^ m / f i) =
      z.val (P.x b) ^ k * z.val (P.matrixDetDef_90 (u ∘ I)) ^ m * (z.val (f i))⁻¹ := by
    rw [div_eq_mul_inv, polynomial_rings_eq_lem_716 z (z.A.mul_mem (z.A.pow_mem hxA k) (z.A.pow_mem h_mem_hyp_3576 m))
      (hgen (log_height_finrank_log_le_lem_8.sec i).2), polynomial_rings_eq_lem_716 z (z.A.pow_mem hxA k) (z.A.pow_mem h_mem_hyp_3576 m),
      abelian_heights_eq_lem_2794 z hxA, abelian_heights_eq_lem_2794 z h_mem_hyp_3576, hf.1]
  rw [hc, map_mul, map_mul, map_pow, map_pow, map_inv₀] at hN2
  calc w (N' : F) * w (z.val (f i))
      ≤ matrixLinearDef_886 w (G g₁) * (w (z.val (P.x b)) ^ k * w (z.val (P.matrixDetDef_90 (u ∘ I))) ^ m *
          (w (z.val (f i)))⁻¹) * w (z.val (f i)) := mul_le_mul_of_nonneg_right hN2 h_finrank_le_hyp_114.le
    _ = matrixLinearDef_886 w (G g₁) * (w (z.val (P.x b)) ^ k * w (z.val (P.matrixDetDef_90 (u ∘ I))) ^ m) := by
      field_simp

end Arithmetic2.PolynomialRingsNs264.PolynomialRingsNs464
