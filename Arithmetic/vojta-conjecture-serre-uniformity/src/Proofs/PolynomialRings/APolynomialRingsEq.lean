import Proofs.MatrixLinear.AMvpolyPoly726

noncomputable section
namespace Arithmetic2.A
open PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceNs70

theorem polynomial_rings_eq_lem_4028 {p : ℕ} {ι : Type} {dep : ι → ℕ} (ω₁ ω₂ : ι → ℝ) (a : CombinatoricsGraphNs4 dep) :
    deg_ne_lem p (fun l => ω₁ l + ω₂ l) a = deg_ne_lem p ω₁ a + deg_ne_lem p ω₂ a := by
  simp only [deg_ne_lem, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => by ring

theorem supp_le_lem_30 {ι : Type} [DecidableEq ι] (T : Finset ι) (l : ι) : 0 ≤ wittSubspaceDef_564 T l := by
  unfold wittSubspaceDef_564; split_ifs <;> norm_num

theorem polynomial_rings_le_of_supp_lem {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K] {Q : CoreArithmeticNs16 K dep} {ω : ι → ℝ} {γ : ℝ}
    (h : Q ∈ IsSubmoduleAbsLePred p dep K ω γ) {a : CombinatoricsGraphNs4 dep} (ha : a ∈ Q.support) : deg_ne_lem p ω a ≤ γ := h ha

theorem polynomial_rings_le_lem_802 (r s l T : ℕ) (hr : 2 ≤ r) (hl : 2 * s + 1 ≤ l) :
    T * (l + s) + T * (l + s) + T * (l + 2 * s * r) + T * (l + 2 * s * r) ≤ (r + 1) * (2 * T * (l + s)) := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le hr
  obtain ⟨l', rfl⟩ := Nat.exists_eq_add_of_le hl
  have key : (2 * s + 1 + l') + 2 * s * (2 + r') ≤ (2 + r') * (2 * s + 1 + l') + (2 + r') * s := by
    ring_nf; nlinarith [Nat.zero_le (r' * s), Nat.zero_le (r' * l'), Nat.zero_le r', Nat.zero_le l']
  nlinarith [Nat.zero_le T, Nat.mul_le_mul_left (2 * T) key]

theorem polynomial_rings_eq_lem_276 : IsPrimeLePred24 := by
  intro p _ r s l m ArtinGaloisNs1088 hr hl h1 h2 h3 h4 h5
  constructor
  · rw [supp_iff_lem_50]
    intro a ha
    have e1 := polynomial_rings_le_of_supp_lem h1 ha
    have e2 := polynomial_rings_le_of_supp_lem h2 ha
    have matrix_linear_eq_lem_9940 := polynomial_rings_le_of_supp_lem h3 ha
    have matrix_linear_eq_lem_662 := polynomial_rings_le_of_supp_lem h4 ha
    have matrix_linear_eq_lem_8308 := polynomial_rings_le_of_supp_lem h5 ha
    have hw : ∀ y : ArtinGaloisFramesNs r, (1 : ArtinGaloisFramesNs r → ℝ) y ≤
        wittSubspaceDef_564 {ArtinGaloisFramesNs.absDef_20} y + wittSubspaceDef_564 {ArtinGaloisFramesNs.matrix_linear_eq_lem_4104} y + wittSubspaceDef_564 {ArtinGaloisFramesNs.polynomial_rings_exists_lem_10} y + wittSubspaceDef_564 {ArtinGaloisFramesNs.artinGaloisDef_44} y +
          wittSubspaceDef_564 ({ArtinGaloisFramesNs.absDef_20, ArtinGaloisFramesNs.matrix_linear_eq_lem_4104, ArtinGaloisFramesNs.polynomial_rings_exists_lem_10, ArtinGaloisFramesNs.artinGaloisDef_44}ᶜ) y := by
      intro y
      have n1 := supp_le_lem_30 ({ArtinGaloisFramesNs.absDef_20} : Finset (ArtinGaloisFramesNs r)) y
      have polynomial_rings_not_lem_24 := supp_le_lem_30 ({ArtinGaloisFramesNs.matrix_linear_eq_lem_4104} : Finset (ArtinGaloisFramesNs r)) y
      have convexMeasureDef_106 := supp_le_lem_30 ({ArtinGaloisFramesNs.polynomial_rings_exists_lem_10} : Finset (ArtinGaloisFramesNs r)) y
      have polynomial_rings_le_lem_1608 := supp_le_lem_30 ({ArtinGaloisFramesNs.artinGaloisDef_44} : Finset (ArtinGaloisFramesNs r)) y
      have polynomial_rings_le_lem_1756 := supp_le_lem_30 ({ArtinGaloisFramesNs.absDef_20, ArtinGaloisFramesNs.matrix_linear_eq_lem_4104, ArtinGaloisFramesNs.polynomial_rings_exists_lem_10, ArtinGaloisFramesNs.artinGaloisDef_44}ᶜ : Finset (ArtinGaloisFramesNs r)) y
      simp only [Pi.one_apply]
      by_cases hy : y ∈ ({ArtinGaloisFramesNs.absDef_20, ArtinGaloisFramesNs.matrix_linear_eq_lem_4104, ArtinGaloisFramesNs.polynomial_rings_exists_lem_10, ArtinGaloisFramesNs.artinGaloisDef_44} : Finset (ArtinGaloisFramesNs r))
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl
        · have : wittSubspaceDef_564 ({ArtinGaloisFramesNs.absDef_20} : Finset (ArtinGaloisFramesNs r)) ArtinGaloisFramesNs.absDef_20 = 1 := by simp [wittSubspaceDef_564]
          linarith
        · have : wittSubspaceDef_564 ({ArtinGaloisFramesNs.matrix_linear_eq_lem_4104} : Finset (ArtinGaloisFramesNs r)) ArtinGaloisFramesNs.matrix_linear_eq_lem_4104 = 1 := by simp [wittSubspaceDef_564]
          linarith
        · have : wittSubspaceDef_564 ({ArtinGaloisFramesNs.polynomial_rings_exists_lem_10} : Finset (ArtinGaloisFramesNs r)) ArtinGaloisFramesNs.polynomial_rings_exists_lem_10 = 1 := by simp [wittSubspaceDef_564]
          linarith
        · have : wittSubspaceDef_564 ({ArtinGaloisFramesNs.artinGaloisDef_44} : Finset (ArtinGaloisFramesNs r)) ArtinGaloisFramesNs.artinGaloisDef_44 = 1 := by simp [wittSubspaceDef_564]
          linarith
      · have : wittSubspaceDef_564 ({ArtinGaloisFramesNs.absDef_20, ArtinGaloisFramesNs.matrix_linear_eq_lem_4104, ArtinGaloisFramesNs.polynomial_rings_exists_lem_10, ArtinGaloisFramesNs.artinGaloisDef_44}ᶜ : Finset (ArtinGaloisFramesNs r)) y = 1 := by
          unfold wittSubspaceDef_564; rw [if_pos (Finset.mem_compl.2 hy)]
        linarith
    have hm := sum_le_lem_1482 (p := p) hw a
    rw [polynomial_rings_eq_lem_4028, polynomial_rings_eq_lem_4028, polynomial_rings_eq_lem_4028, polynomial_rings_eq_lem_4028] at hm
    have hA := polynomial_rings_le_lem_802 r s l (MatrixLinearNs1090 m) hr hl
    have hA' : ((MatrixLinearNs1090 m * (l + s) : ℕ) : ℝ) + ((MatrixLinearNs1090 m * (l + s) : ℕ) : ℝ) + ((MatrixLinearNs1090 m * (l + 2 * s * r) : ℕ) : ℝ) +
        ((MatrixLinearNs1090 m * (l + 2 * s * r) : ℕ) : ℝ) ≤ (((r + 1) * (2 * MatrixLinearNs1090 m * (l + s)) : ℕ) : ℝ) := by
      exact_mod_cast hA
    linarith
  · rw [supp_iff_lem_50]
    intro a ha
    have e1 := polynomial_rings_le_of_supp_lem h1 ha
    have e2 := polynomial_rings_le_of_supp_lem h2 ha
    have hw : ∀ y : ArtinGaloisFramesNs r, wittSubspaceDef_564 ({ArtinGaloisFramesNs.absDef_20, ArtinGaloisFramesNs.matrix_linear_eq_lem_4104} : Finset (ArtinGaloisFramesNs r)) y ≤ wittSubspaceDef_564 {ArtinGaloisFramesNs.absDef_20} y + wittSubspaceDef_564 {ArtinGaloisFramesNs.matrix_linear_eq_lem_4104} y := by
      intro y
      have n1 := supp_le_lem_30 ({ArtinGaloisFramesNs.absDef_20} : Finset (ArtinGaloisFramesNs r)) y
      have polynomial_rings_not_lem_24 := supp_le_lem_30 ({ArtinGaloisFramesNs.matrix_linear_eq_lem_4104} : Finset (ArtinGaloisFramesNs r)) y
      by_cases hy : y ∈ ({ArtinGaloisFramesNs.absDef_20, ArtinGaloisFramesNs.matrix_linear_eq_lem_4104} : Finset (ArtinGaloisFramesNs r))
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl
        · have : wittSubspaceDef_564 ({ArtinGaloisFramesNs.absDef_20} : Finset (ArtinGaloisFramesNs r)) ArtinGaloisFramesNs.absDef_20 = 1 := by simp [wittSubspaceDef_564]
          have : wittSubspaceDef_564 ({ArtinGaloisFramesNs.absDef_20, ArtinGaloisFramesNs.matrix_linear_eq_lem_4104} : Finset (ArtinGaloisFramesNs r)) ArtinGaloisFramesNs.absDef_20 = 1 := by simp [wittSubspaceDef_564]
          linarith
        · have : wittSubspaceDef_564 ({ArtinGaloisFramesNs.matrix_linear_eq_lem_4104} : Finset (ArtinGaloisFramesNs r)) ArtinGaloisFramesNs.matrix_linear_eq_lem_4104 = 1 := by simp [wittSubspaceDef_564]
          have : wittSubspaceDef_564 ({ArtinGaloisFramesNs.absDef_20, ArtinGaloisFramesNs.matrix_linear_eq_lem_4104} : Finset (ArtinGaloisFramesNs r)) ArtinGaloisFramesNs.matrix_linear_eq_lem_4104 = 1 := by simp [wittSubspaceDef_564]
          linarith
      · have : wittSubspaceDef_564 ({ArtinGaloisFramesNs.absDef_20, ArtinGaloisFramesNs.matrix_linear_eq_lem_4104} : Finset (ArtinGaloisFramesNs r)) y = 0 := by
          unfold wittSubspaceDef_564; rw [if_neg hy]
        linarith
    have hm := sum_le_lem_1482 (p := p) hw a
    rw [polynomial_rings_eq_lem_4028] at hm
    have hA' : ((MatrixLinearNs1090 m * (l + s) : ℕ) : ℝ) + ((MatrixLinearNs1090 m * (l + s) : ℕ) : ℝ) = ((2 * MatrixLinearNs1090 m * (l + s) : ℕ) : ℝ) := by
      push_cast; ring
    linarith

end Arithmetic2.A
