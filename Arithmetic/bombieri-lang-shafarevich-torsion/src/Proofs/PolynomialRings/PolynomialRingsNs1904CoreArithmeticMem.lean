module
public import Proofs.WittSubspace.PolynomialRingsNs1904PolynomialRingsNs958
public import Proofs.WittSubspace.AbelianHeightsMvpolyPoly688

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.PolynomialRingsNs1904
open MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.ArtinGaloisNs1256 Fintype
open scoped Nat

variable {g M : ℕ}

theorem PolynomialRingsNs894.core_arithmetic_mem_lem_502 {G : ℕ → ℕ} (hG : IsWittSubspaceEqPred448 G) {P : PolynomialRingsNs1208 g M} {s : ℕ}
    (hP : PolynomialRingsNs894 P s) : ∃ f : Fin (G s) → MvPolynomial P.WittSubspaceNs16 ℤ,
      (∀ j, f j ∈ P.mvpolyPolyIdealDef_2 ∧ Bounded2 (G s) (f j)) ∧
        ∀ F ∈ P.mvpolyPolyIdealDef_2, ∃ a : ℕ, (G s)! ^ a • F ∈ Ideal.span (Set.range f) := by
  obtain ⟨τ, _, y, h, hcard, hι, hw⟩ := hP.sized
  have sumDef_588 : (ArtinGaloisNs758.mk (CoreArithmeticStruct348 g) τ y h).ConvexMeasureNs1988 s fun l => coreArithmeticDef_1292 g (P.wittSubspaceDef_824 l) := by
    refine ⟨hcard, ?_, fun l => hw (Sum.inl l)⟩
    rw [Fintype.card_sum] at hι
    exact le_trans (Nat.le_add_right _ _) hι
  obtain ⟨f, hf, h_mem_hyp_2074⟩ := hG.2.2.1 (ArtinGaloisNs758.mk (CoreArithmeticStruct348 g) τ y h) s P.WittSubspaceNs16 (fun l => coreArithmeticDef_1292 g (P.wittSubspaceDef_824 l)) sumDef_588
  have hcomp : ∀ F : MvPolynomial P.WittSubspaceNs16 ℤ,
      aeval (fun l => coreArithmeticDef_1292 g (P.wittSubspaceDef_824 l)) F = coreArithmeticDef_1292 g (aeval P.wittSubspaceDef_824 F) := by
    intro F
    exact (comp_aeval_apply P.wittSubspaceDef_824 (coreArithmeticDef_1292 g).toIntAlgHom F).symm
  have hrel : primePrimeDef (fun l => coreArithmeticDef_1292 g (P.wittSubspaceDef_824 l)) = P.mvpolyPolyIdealDef_2 := by
    ext F
    rw [RingHom.mem_ker, PolynomialRingsNs1208.mvpolyPolyIdealDef_2, RingHom.mem_ker]
    rw [hcomp]
    exact map_eq_zero_iff _ (coreArithmeticDef_1292 g).injective
  rw [hrel] at hf h_mem_hyp_2074
  exact ⟨f, hf, h_mem_hyp_2074⟩

theorem polynomial_rings_prop_lem_406 {η : Type} (σ : CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M) :
    (mvpolyPolyDef_688 (η := η) σ).totalDegree ≤ 4 ^ g := by
  unfold mvpolyPolyDef_688
  refine (totalDegree_finsetProd _ _).trans ?_
  refine le_of_eq ?_
  calc ∑ i : CoreArithmeticNs3768 g 2, (X (Sum.inl (σ i)) : MvPolynomial (CoreArithmeticNs3768 g M ⊕ η) ℤ).totalDegree
      = ∑ _i : CoreArithmeticNs3768 g 2, 1 := by simp [totalDegree_X]
    _ = 4 ^ g := by
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, CoreArithmeticNs3768,
        Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← mul_pow]
      norm_num

private theorem abs_le_lem_1584 (n : ℕ) : 4 ^ n * (2 * n + 1) ≤ (n + 2) ^ (n + 2) := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n <;> norm_num
  · rw [pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) n) (by nlinarith)

theorem matrix_linear_le_of_matrix_abs_lem_8 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {s : ℕ} (hs : g ≤ s) : 4 ^ g ≤ G s := by
  have h := abs_le_lem_1584 s
  calc 4 ^ g ≤ 4 ^ s := Nat.pow_le_pow_right (by norm_num) hs
    _ ≤ 4 ^ s * (2 * s + 1) := Nat.le_mul_of_pos_right _ (by omega)
    _ ≤ (s + 2) ^ (s + 2) := h
    _ ≤ G s := hG.2 s

theorem polynomial_rings_le_lem_674 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {s : ℕ} (hs : g + M ≤ s) :
    card (CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M) ≤ G (G s) := by
  set B := G s
  have hB : (s + 2) ^ (s + 2) ≤ B := hG.2 s
  have hsB : s ≤ B := le_trans (le_trans (Nat.le_add_right s 2) (Nat.le_self_pow (by omega) _)) hB
  have he : 2 * g * 4 ^ g ≤ B + 2 := by
    have h1 : 2 * g * 4 ^ g ≤ 4 ^ s * (2 * s + 1) := by
      calc 2 * g * 4 ^ g ≤ (2 * s + 1) * 4 ^ s :=
            Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by norm_num) (by omega))
        _ = 4 ^ s * (2 * s + 1) := mul_comm _ _
    have := abs_le_lem_1584 s
    omega
  have hcard : card (CoreArithmeticNs3768 g 2 → CoreArithmeticNs3768 g M) = M ^ (2 * g * 4 ^ g) := by
    simp only [CoreArithmeticNs3768, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, ← mul_pow]
    rw [← pow_two, ← pow_mul, ← pow_mul]
    ring_nf
  rw [hcard]
  calc M ^ (2 * g * 4 ^ g) ≤ (B + 2) ^ (2 * g * 4 ^ g) := Nat.pow_le_pow_left (by omega) _
    _ ≤ (B + 2) ^ (B + 2) := Nat.pow_le_pow_right (by omega) he
    _ ≤ G B := hG.2 B

end Arithmetic2.AbelianHeights.PolynomialRingsNs1904
