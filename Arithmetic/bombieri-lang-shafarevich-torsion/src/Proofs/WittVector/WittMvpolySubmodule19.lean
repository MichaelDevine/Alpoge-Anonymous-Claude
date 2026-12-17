import Proofs.WittVector.WittMvpolyMatrix8

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450

private def mvpoly_coeff_aux {K A σ : Type} [Field K] [CommRing A] [Algebra K A] (L : A →ₗ[K] K)
    (G : MvPolynomial σ A) : MvPolynomial σ K :=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapRange L L.map_zero G.coeff)

private theorem coeff_eq_of_mvpoly_linear_map_lem_5 {K A σ : Type} [Field K] [CommRing A] [Algebra K A]
    (L : A →ₗ[K] K) (G : MvPolynomial σ A) (b : σ →₀ ℕ) :
    (mvpoly_coeff_aux L G).coeff b = L (G.coeff b) := rfl

private theorem coeff_aeval_of_mvpoly_lem_2 {K A σ τ : Type} [Field K] [CommRing A] [Algebra K A]
    (q : σ → MvPolynomial τ ℤ) (L : A →ₗ[K] K) (G : MvPolynomial σ A) (c : τ →₀ ℕ) :
    (aeval (fun v => map (Int.castRingHom K) (q v))
        (mvpoly_coeff_aux L G)).coeff c =
      L ((aeval (fun v => map (Int.castRingHom A) (q v)) G).coeff c) := by
  classical
  induction G using MvPolynomial.induction_on' with
  | monomial γ g =>
    have hs : mvpoly_coeff_aux L (monomial γ g) = monomial γ (L g) := by
      ext b
      rw [coeff_eq_of_mvpoly_linear_map_lem_5, coeff_monomial, coeff_monomial]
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
    have hs : mvpoly_coeff_aux L (f + g) = mvpoly_coeff_aux L f + mvpoly_coeff_aux L g := by
      ext b
      simp only [coeff_eq_of_mvpoly_linear_map_lem_5, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add]
    rw [hs, map_add, map_add]
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hf, hg, map_add]

private theorem witt_mvpoly_of_prime_lem_3 {R ι : Type} [CommRing R] (p m : ℕ) [Fact p.Prime] (a : ι → ℕ)
    (l : ι) :
    (a l : WittVector p (AuxStruct4 R fun _ : ι => m + 1)) + aux_sym_3790 p (fun _ : ι => m + 1) R l =
      WittVector.map (MvPolynomial.map (Int.castRingHom R))
        ((a l : WittVector p (AuxStruct4 ℤ fun _ : ι => m + 1)) + aux_sym_3790 p (fun _ : ι => m + 1) ℤ l) := by
  rw [map_add, map_natCast]
  congr 1
  refine WittVector.ext fun n => ?_
  simp only [aux_sym_3790, Order.lt_add_one_iff, WittVector.coeff_mk, WittVector.map_coeff]
  split_ifs
  · exact (map_X _ _).symm
  · simp

private def wittPrimeCoeffDef_4 {ι : Type} (p m : ℕ) [Fact p.Prime] (a : ι → ℕ)
    (v : aux_sym_384 fun _ : ι => m + 1) : AuxStruct4 ℤ fun _ : ι => m + 1 :=
  ((a v.1.1 : WittVector p (AuxStruct4 ℤ fun _ : ι => m + 1)) + aux_sym_3790 p (fun _ : ι => m + 1) ℤ v.1.1).coeff
    v.1.2

private theorem aux_lem_23388 {R ι : Type} [CommRing R] (p m : ℕ) [Fact p.Prime] (a : ι → ℕ)
    (G : AuxStruct4 R fun _ : ι => m + 1) :
    ev R _ (fun l => (a l : WittVector p (AuxStruct4 R fun _ : ι => m + 1)) + aux_sym_3790 p _ R l) G =
      aeval (fun v => map (Int.castRingHom R) (wittPrimeCoeffDef_4 p m a v)) G := by
  simp only [ev, witt_mvpoly_of_prime_lem_3 (R := R), WittVector.map_coeff]
  rfl

theorem aux_lem_21707 : wittSubmodulePrimeDef := by
  intro h_step_5337 h_step_21132 p _ m B d K A ι _ _ _ _ _ Z G hB hd aux_sym_8976 h_step_27836 γ
  by_contra hγ
  obtain ⟨L, hL, aux_sym_5944⟩ := Z.exists_dual_map_eq_bot_of_notMem hγ inferInstance
  have h_step_10613 : ∀ z ∈ Z, L z = 0 := fun z hz => by
    have : L z ∈ Z.map L := Submodule.mem_map_of_mem hz
    rwa [aux_sym_5944, Submodule.mem_bot] at this
  let f : AuxStruct4 K fun _ : ι => m + 1 := mvpoly_coeff_aux L G
  have hcoeff : ∀ b, f.coeff b = L (G.coeff b) := coeff_eq_of_mvpoly_linear_map_lem_5 L G
  have key := h_step_5337 h_step_21132 p m B d K ι f hB hd ?_ ?_
  · exact hL (by rw [← hcoeff, key]; simp)
  · intro b hb
    apply aux_sym_8976
    intro h_step_42077
    exact (mem_support_iff.mp hb) (by rw [hcoeff, h_step_10613 _ h_step_42077])
  · intro a ha c hc
    apply h_step_27836 a ha c
    intro h_step_12891
    rw [mem_support_iff, aux_lem_23388, coeff_aeval_of_mvpoly_lem_2, ← aux_lem_23388] at hc
    exact hc (h_step_10613 _ h_step_12891)

end aux_sym_5167.AuxNs1036
