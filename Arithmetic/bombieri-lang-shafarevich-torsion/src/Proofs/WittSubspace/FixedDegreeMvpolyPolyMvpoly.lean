import Proofs.WittSubspace.FixedDegreeDefsMvpolyPolySubmodule

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048

private def mvpolyPolyMvpolyDef_2 {K A σ : Type} [Field K] [CommRing A] [Algebra K A] (L : A →ₗ[K] K)
    (G : MvPolynomial σ A) : MvPolynomial σ K :=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapRange L L.map_zero G.coeff)

private theorem coeff_eq_of_mvpoly_poly_lem_252 {K A σ : Type} [Field K] [CommRing A] [Algebra K A]
    (L : A →ₗ[K] K) (G : MvPolynomial σ A) (b : σ →₀ ℕ) :
    (mvpolyPolyMvpolyDef_2 L G).coeff b = L (G.coeff b) := rfl

private theorem coeff_eq_of_mvpoly_poly_lem_72 {K A σ τ : Type} [Field K] [CommRing A] [Algebra K A]
    (q : σ → MvPolynomial τ ℤ) (L : A →ₗ[K] K) (G : MvPolynomial σ A) (c : τ →₀ ℕ) :
    (aeval (fun v => map (Int.castRingHom K) (q v))
        (mvpolyPolyMvpolyDef_2 L G)).coeff c =
      L ((aeval (fun v => map (Int.castRingHom A) (q v)) G).coeff c) := by
  classical
  induction G using MvPolynomial.induction_on' with
  | monomial γ g =>
    have hs : mvpolyPolyMvpolyDef_2 L (monomial γ g) = monomial γ (L g) := by
      ext b
      rw [coeff_eq_of_mvpoly_poly_lem_252, coeff_monomial, coeff_monomial]
      split_ifs <;> simp
    have hp : ∀ (R : Type) [CommRing R],
        (γ.prod fun i k => (map (Int.castRingHom R) (q i)) ^ k) =
          map (Int.castRingHom R) (γ.prod fun i k => q i ^ k) := by
      intro R _
      simp [map_finsuppProd]
    rw [hs, aeval_monomial, aeval_monomial, hp K, hp A, algebraMap_eq, algebraMap_eq,
      coeff_C_mul, coeff_C_mul, coeff_map, coeff_map, eq_intCast, eq_intCast, mul_comm g,
      ← zsmul_eq_mul, map_zsmul, zsmul_eq_mul, mul_comm]
  | add f g hf hg =>
    have hs : mvpolyPolyMvpolyDef_2 L (f + g) = mvpolyPolyMvpolyDef_2 L f + mvpolyPolyMvpolyDef_2 L g := by
      ext b
      simp only [coeff_eq_of_mvpoly_poly_lem_252, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add]
    rw [hs, map_add, map_add]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hf, hg, map_add]

private theorem witt_mvpoly_eq_of_prime_lem {R ι : Type} [CommRing R] (p m : ℕ) [Fact p.Prime] (a : ι → ℕ)
    (l : ι) :
    (a l : WittVector p (CoreArithmeticNs16 R fun _ : ι => m + 1)) + threeSiteGhzOrWittVar p (fun _ : ι => m + 1) R l =
      WittVector.map (MvPolynomial.map (Int.castRingHom R))
        ((a l : WittVector p (CoreArithmeticNs16 ℤ fun _ : ι => m + 1)) + threeSiteGhzOrWittVar p (fun _ : ι => m + 1) ℤ l) := by
  rw [map_add, map_natCast]
  congr 1
  refine WittVector.ext fun n => ?_
  simp only [threeSiteGhzOrWittVar, Order.lt_add_one_iff, WittVector.coeff_mk, WittVector.map_coeff]
  split_ifs
  · exact (map_X _ _).symm
  · simp

private def primeDef_74 {ι : Type} (p m : ℕ) [Fact p.Prime] (a : ι → ℕ)
    (v : ConvexMeasureNs106 fun _ : ι => m + 1) : CoreArithmeticNs16 ℤ fun _ : ι => m + 1 :=
  ((a v.1.1 : WittVector p (CoreArithmeticNs16 ℤ fun _ : ι => m + 1)) + threeSiteGhzOrWittVar p (fun _ : ι => m + 1) ℤ v.1.1).coeff
    v.1.2

private theorem abelian_heights_eventually_lem_14 {R ι : Type} [CommRing R] (p m : ℕ) [Fact p.Prime] (a : ι → ℕ)
    (G : CoreArithmeticNs16 R fun _ : ι => m + 1) :
    ev R _ (fun l => (a l : WittVector p (CoreArithmeticNs16 R fun _ : ι => m + 1)) + threeSiteGhzOrWittVar p _ R l) G =
      aeval (fun v => map (Int.castRingHom R) (primeDef_74 p m a v)) G := by
  simp only [ev, witt_mvpoly_eq_of_prime_lem (R := R), WittVector.map_coeff]
  rfl

theorem witt_subspace_eq_lem_2336 : IsSubmodulePrimeCoeffLePred := by
  intro h_exists_hyp_44 h_eq_hyp_3728 p _ m B d K A ι _ _ _ _ _ Z G hB hd polynomial_rings_le_of_mvpoly_poly_lem_152 h_step_hyp_31558 γ
  by_contra hγ
  obtain ⟨L, hL, IsConvexMeasureExistsPred82⟩ := Z.exists_dual_map_eq_bot_of_notMem hγ inferInstance
  have h_mem_hyp_862 : ∀ z ∈ Z, L z = 0 := fun z hz => by
    have : L z ∈ Z.map L := Submodule.mem_map_of_mem hz
    rwa [IsConvexMeasureExistsPred82, Submodule.mem_bot] at this
  let f : CoreArithmeticNs16 K fun _ : ι => m + 1 := mvpolyPolyMvpolyDef_2 L G
  have hcoeff : ∀ b, f.coeff b = L (G.coeff b) := coeff_eq_of_mvpoly_poly_lem_252 L G
  have key := h_exists_hyp_44 h_eq_hyp_3728 p m B d K ι f hB hd ?_ ?_
  · exact hL (by rw [← hcoeff, key]; simp)
  · intro b hb
    apply polynomial_rings_le_of_mvpoly_poly_lem_152
    intro h_step_hyp_47588
    exact (mem_support_iff.mp hb) (by rw [hcoeff, h_mem_hyp_862 _ h_step_hyp_47588])
  · intro a ha c hc
    apply h_step_hyp_31558 a ha c
    intro h_eq_hyp_2230
    rw [mem_support_iff, abelian_heights_eventually_lem_14, coeff_eq_of_mvpoly_poly_lem_72, ← abelian_heights_eventually_lem_14] at hc
    exact hc (h_mem_hyp_862 _ h_eq_hyp_2230)

end Arithmetic2.FixedDegree
