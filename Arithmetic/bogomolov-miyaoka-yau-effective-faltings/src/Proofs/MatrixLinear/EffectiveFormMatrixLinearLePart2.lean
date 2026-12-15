import Proofs.ArtinGalois.EffectiveFormArtinGaloisExists
noncomputable section
namespace Arithmetic2.EffectiveForm
namespace MatrixLinearNs912
open MvPolynomial V.SchemeSetting SearchHeights

def IsMatrixLinearLePred76 {R : Type} (x y : ℕ → R) (i : ℕ) : R := if i % 2 = 0 then x (i / 2) else y (i / 2)

theorem artin_galois_eq_lem_7180 (x y : ℕ → ℂ) : coreArithmeticDef_1216 x y = IsMatrixLinearLePred76 x y := rfl

theorem artin_galois_eq_lem_8756 {R S F : Type} [CommRing R] [CommRing S] [FunLike F R S] [RingHomClass F R S] (f : F)
    (v : ℕ → R) (c : SearchProcedure) : c.val (fun i => f (v i)) = f (c.val v) := by
  unfold SearchProcedure.val
  rw [map_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro m _
  simp only [Function.comp_apply, map_mul, map_list_prod, List.map_map]
  split_ifs <;> simp [Function.comp_def]

theorem polynomial_rings_eq_lem_1426 {R S : Type} (f : R → S) (x y : ℕ → R) :
    (fun i => f (IsMatrixLinearLePred76 x y i)) = IsMatrixLinearLePred76 (fun i => f (x i)) (fun i => f (y i)) := by
  funext i; unfold IsMatrixLinearLePred76; split_ifs <;> rfl

end MatrixLinearNs912
open MvPolynomial V.SchemeSetting SearchHeights MatrixLinearNs912

theorem mvpoly_poly_eq_lem_1096 : IsArtinGaloisEqPred1486 := by
  intro _ IsMatrixLinearExistsPred212 E hE
  let gen : ℕ → SearchProcedure → MvPolynomial (ℕ ⊕ ℕ × ℕ) ℚ := fun i c =>
    c.val (IsMatrixLinearLePred76 (fun j => X (Sum.inl j)) fun j => X (Sum.inr (i, j)))
  let S : ℕ → Set (MvPolynomial (ℕ ⊕ ℕ × ℕ) ℚ) := fun N => {p | ∃ i ≤ N, ∃ c ∈ E i, p = gen i c}
  have hS : Monotone fun N => Ideal.span (S N) := fun N N' h =>
    Ideal.span_mono fun p ⟨i, hi, c, hc, e⟩ => ⟨i, hi.trans h, c, hc, e⟩
  have hN : ∀ N, Ideal.span (S N) ≠ ⊤ := by
    intro N htop
    obtain ⟨x, hx⟩ := hE N
    let y : ℕ → ℕ → ℂ := fun i => if h : i ≤ N then (hx i h).choose else 0
    let pt : ℕ ⊕ ℕ × ℕ → ℂ := Sum.elim x fun p => y p.1 p.2
    have hle : Ideal.span (S N) ≤ RingHom.ker (aeval pt : MvPolynomial (ℕ ⊕ ℕ × ℕ) ℚ →ₐ[ℚ] ℂ) := by
      rw [Ideal.span_le]
      rintro p ⟨i, hi, c, hc, rfl⟩
      simp only [SetLike.mem_coe, RingHom.mem_ker, gen]
      rw [← artin_galois_eq_lem_8756 (aeval (R := ℚ) pt), polynomial_rings_eq_lem_1426]
      simp only [aeval_X, Sum.elim_inl, Sum.elim_inr, pt, y, dite_eq_left hi]
      exact (hx i hi).choose_spec c hc
    have h1 := hle (htop ▸ Submodule.mem_top : (1 : MvPolynomial (ℕ ⊕ ℕ × ℕ) ℚ) ∈ Ideal.span (S N))
    simp at h1
  have hI : Ideal.span (⋃ N, S N) ≠ ⊤ := by
    rw [Ideal.span_iUnion]
    intro h
    have h1 : (1 : MvPolynomial (ℕ ⊕ ℕ × ℕ) ℚ) ∈ ⨆ N, Ideal.span (S N) := h ▸ Submodule.mem_top
    rw [Submodule.mem_iSup_of_directed _ hS.directed_le] at h1
    obtain ⟨N, hN1⟩ := h1
    exact hN N ((Ideal.eq_top_iff_one _).mpr hN1)
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hI
  let _ := Ideal.Quotient.field M
  have : CharZero (MvPolynomial (ℕ ⊕ ℕ × ℕ) ℚ ⧸ M) :=
    charZero_of_injective_algebraMap (algebraMap ℚ _).injective
  let artinGaloisDef_1474 : ℕ ⊕ ℕ × ℕ → MvPolynomial (ℕ ⊕ ℕ × ℕ) ℚ ⧸ M := fun j => Ideal.Quotient.mk M (X j)
  obtain ⟨x', hx'⟩ := IsMatrixLinearExistsPred212.embed (ℕ ⊕ ℕ × ℕ) _ artinGaloisDef_1474
  refine ⟨fun j => x' (Sum.inl j), fun i => ⟨fun j => x' (Sum.inr (i, j)), fun c hc => ?_⟩⟩
  let p : MvPolynomial (ℕ ⊕ ℕ × ℕ) ℤ := c.val (IsMatrixLinearLePred76 (fun j => X (Sum.inl j)) fun j => X (Sum.inr (i, j)))
  have e1 : aeval artinGaloisDef_1474 p = Ideal.Quotient.mk M (gen i c) := by
    simp only [p, gen]
    rw [← artin_galois_eq_lem_8756 (aeval (R := ℤ) artinGaloisDef_1474), ← artin_galois_eq_lem_8756 (Ideal.Quotient.mk M), polynomial_rings_eq_lem_1426, polynomial_rings_eq_lem_1426]
    simp only [aeval_X, artinGaloisDef_1474]
  have h1 : aeval artinGaloisDef_1474 p = 0 := by
    rw [e1, Ideal.Quotient.eq_zero_iff_mem]
    exact hle (Ideal.subset_span (Set.mem_iUnion.mpr ⟨i, i, le_rfl, c, hc, rfl⟩))
  have h2 := (hx' p).mp h1
  simp only [p] at h2
  rw [← artin_galois_eq_lem_8756 (aeval (R := ℤ) x'), polynomial_rings_eq_lem_1426] at h2
  simpa only [aeval_X, artin_galois_eq_lem_7180] using h2

end Arithmetic2.EffectiveForm
