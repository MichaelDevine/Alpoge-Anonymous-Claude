module

public import Proofs.MatrixLinear.MatrixLinearNs24PrimeEqPred8

@[expose] public section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs24

variable {p : ℕ} {V K : Type} [CommRing V] [CommRing K] {first : V →+* K} {second : V → K}
  {ε : K}

private theorem bij_eq_lem_20 (hbij : Function.Bijective fun v => (first v, second v)) (x : K × K) :
    first ((Equiv.ofBijective _ hbij).symm x) = x.1 :=
  congrArg Prod.fst ((Equiv.ofBijective _ hbij).apply_symm_apply x)

private theorem bij_eq_lem_6 (hbij : Function.Bijective fun v => (first v, second v))
    (x : K × K) : second ((Equiv.ofBijective _ hbij).symm x) = x.2 :=
  congrArg Prod.snd ((Equiv.ofBijective _ hbij).apply_symm_apply x)

private theorem matrix_linear_eq_of_bij_lem_6 (hbij : Function.Bijective fun v => (first v, second v))
    {v w : V} (h₁ : first v = first w) (h₂ : second v = second w) : v = w :=
  hbij.1 (Prod.ext h₁ h₂)

private noncomputable def bijDef_24 (hV : CoreArithmeticNs1076 p first ε second)
    (hbij : Function.Bijective fun v => (first v, second v)) {B : Type} [CommRing B]
    (π : B →+* K) (δ : B → K) (hδ : CoreArithmeticNs1076 p π ε δ) : B →+* V where
  toFun b := (Equiv.ofBijective _ hbij).symm (π b, δ b)
  map_one' := matrix_linear_eq_of_bij_lem_6 hbij (by simp [bij_eq_lem_20])
    (by rw [bij_eq_lem_6 hbij, hV.matrix_eq_lem, hδ.matrix_eq_lem])
  map_mul' a b := matrix_linear_eq_of_bij_lem_6 hbij (by simp [bij_eq_lem_20])
    (by simp only [bij_eq_lem_6, hV.map_mul, hδ.map_mul, bij_eq_lem_20])
  map_zero' := matrix_linear_eq_of_bij_lem_6 hbij (by simp [bij_eq_lem_20])
    (by rw [bij_eq_lem_6 hbij, hV.core_arithmetic_eq_zero_lem_6, hδ.core_arithmetic_eq_zero_lem_6])
  map_add' a b := matrix_linear_eq_of_bij_lem_6 hbij (by simp [bij_eq_lem_20])
    (by simp only [bij_eq_lem_6, hV.map_add, hδ.map_add, bij_eq_lem_20, map_add])

private theorem matrix_linear_eq_of_bij_lem_4 (hV : CoreArithmeticNs1076 p first ε second)
    (hbij : Function.Bijective fun v => (first v, second v)) {B : Type} [CommRing B]
    (π : B →+* K) (δ : B → K) (hδ : CoreArithmeticNs1076 p π ε δ) (b : B) :
    first (bijDef_24 hV hbij π δ hδ b) = π b :=
  bij_eq_lem_20 hbij _

private theorem matrix_linear_eq_of_bij_lem_8 (hV : CoreArithmeticNs1076 p first ε second)
    (hbij : Function.Bijective fun v => (first v, second v)) {B : Type} [CommRing B]
    (π : B →+* K) (δ : B → K) (hδ : CoreArithmeticNs1076 p π ε δ) (b : B) :
    second (bijDef_24 hV hbij π δ hδ b) = δ b :=
  bij_eq_lem_6 hbij _

private theorem matrix_linear_prop_of_prime_bij_lem [Fact p.Prime] (hV : CoreArithmeticNs1076 p first ε second)
    (hbij : Function.Bijective fun v => (first v, second v)) : IsNilpotent (RingHom.ker first) := by
  refine ⟨2, le_bot_iff.1 ?_⟩
  rw [sq, Ideal.mul_le]
  intro v core_arithmetic_eq_lem_15176 w hw
  rw [RingHom.mem_ker] at core_arithmetic_eq_lem_15176 hw
  refine (Submodule.mem_bot _).2 (matrix_linear_eq_of_bij_lem_6 hbij ?_ ?_)
  · rw [map_mul, core_arithmetic_eq_lem_15176, zero_mul, map_zero]
  · rw [hV.map_mul, core_arithmetic_eq_lem_15176, hw, zero_pow (Fact.out : p.Prime).ne_zero, hV.core_arithmetic_eq_zero_lem_6]
    ring

theorem matrix_linear_eq_lem_10284 : IsMatrixLinearEqPred408 := by
  intro h_eq_hyp_6194 p _ B A K _ _ _ _ _ _ π ε δ hδ
  obtain ⟨V, _, first, second, hV, hbij⟩ := h_eq_hyp_6194 p K ε
  let := (bijDef_24 hV hbij _ δ hδ).toAlgebra
  let := (π.comp (algebraMap B A)).toAlgebra
  let f : A →ₐ[B] K := { π with commutes' := fun _ => rfl }
  let g : V →ₐ[B] K := { first with commutes' := matrix_linear_eq_of_bij_lem_4 hV hbij _ δ hδ }
  have hg : Function.Surjective g := fun k =>
    ⟨(Equiv.ofBijective _ hbij).symm (k, 0), bij_eq_lem_20 hbij _⟩
  let L := Algebra.FormallySmooth.liftOfSurjective f g hg (matrix_linear_prop_of_prime_bij_lem hV hbij)
  have hL : first.comp (L : A →+* V) = π :=
    RingHom.ext (Algebra.FormallySmooth.liftOfSurjective_apply f g hg _)
  exact ⟨fun a => second (L a), hL ▸ hV.comp (L : A →+* V), fun b =>
    (congrArg second (L.commutes b)).trans (matrix_linear_eq_of_bij_lem_8 hV hbij _ δ hδ b)⟩

end Arithmetic2.AbelianHeights.MatrixLinearNs24
