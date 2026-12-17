import Proofs.Matrix.MatrixIdealLocalRing13
import Proofs.IntermediateField.IntermediateFieldDetComplex
import Proofs.Matrix.MatrixDetRingHom49
import Proofs.Matrix.MatrixIdealRingHom23
import Proofs.Matrix.MatrixLocalRingRingHomLe
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [aux_sym_4729.AuxNs5718.aux_sym_703]
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5566
open Matrix aux_sym_6671.L
open aux_sym_7836 (AuxNs4060)
variable {n l : ℕ} {H : AuxNs4060 n l} {R : Type} [CommRing R]
open aux_sym_10 (aux_sym_87 auxDef_3015 AuxNs1249 aux_sym_7723)
open IsLocalRing
variable {Λ : AuxStruct24 l} {ν μ : Fin l → ℤ}
theorem Std.aux_lt_lem_188 (σ : Std H) : aux_sym_4729.Y.aux_sym_2678 ((aux_sym_4729.Y.aux_sym_10453 n).aux_decl_400 ((aux_sym_4729.Y.aux_sym_10453 l).aux_decl_400 (aux_sym_4729.Y.aux_sym_10453 H))) (aux_sym_4729.Y.aux_sym_326 1) aux_sym_4729.Y.aux_sym_10453 fun c => 0 < c ∧ ∀ (R : Type) [CommRing R], IsUnit (c.factorial : R) → aux_sym_8465 H R ∧ AuxNs1249 H R ∧ aux_sym_1905 H R ∧ aux_sym_4373 H R :=
  aux_sym_4729.AuxNs5718.aux_sym_68 1 σ.aux_sym_2030 fun _ => aux_sym_4729.AuxNs5718.aux_exists_lem_457 σ.aux_sym_2030 (aux_sym_4729.aux_sym_5566.aux_le_lem_6938 σ)
section
variable {p : ℕ} [IsLocalRing R] {φ : R →+* R} (w : AuxNs5501 p φ)
include w
end
theorem aux_lem_18563 (aux_sym_7314 : aux_sym_4504.auxDef_6781) : aux_sym_6390.finsetDef_333 := fun s => by
  obtain ⟨c, c0, hc⟩ := s.hH.1.aux_lt_lem_188
  refine (AuxNs5168.local_ring_prime_le_lem aux_sym_7314 s c).aux_lem_508 fun _ h => ⟨h.1, fun p e a b N => ?_⟩
  obtain ⟨hp, -, P, M, L, -, co, -⟩ := h.2 p e a b
  subst a
  have w := aux_lem_14893 aux_sym_7314 e
  have γ := (hc e.W (w.aux_sym_303 (w.hp.coprime_factorial_of_lt hp))).1
  have m1 : ∀ i, -1 ≤ e.H.wt i ⬝ᵥ e.μ ∧ e.H.wt i ⬝ᵥ e.μ ≤ 1 := fun i => by have := e.hH.2.2 i; have := (e.s.w i).2; omega
  refine ⟨fun Γ u1 aux_sym_8753 => ?_, aux_lem_184 ⟨fun x x' => ∃ g : aux_sym_5046 e.s.N e.W, IsUnit g ∧ x = g * x', fun x => ⟨1, isUnit_one, (one_mul x).symm⟩,
    fun ⟨_, ⟨g, rfl⟩, b⟩ => ⟨_, g⁻¹.isUnit, by rw [b, Units.inv_mul_cancel_left]⟩, fun ⟨_, a, b⟩ ⟨_, d, f⟩ => ⟨_, a.mul d, by rw [b, f, mul_assoc]⟩⟩
    ((Set.finite_Icc (fun _ => -(N : ℤ)) fun _ => N).image2 (fun ν (A : _ → _ → Fin (p ^ (4 * N + 1))) =>
      aux_sym_6390.aux_sym_2809 p e.H e.μ N ν e.W * of fun a b => ((A a b : ℕ) : e.W)) Set.finite_univ) ?_⟩
  swap
  · rintro _ ⟨ν, g, ⟨g1, g2⟩, b, rfl⟩
    choose z aux_sym_7014 y aux_sym_619 using fun a b => w.aux_sym_1611 (4 * N + 1) (g a b) ((sub_eq_zero.2 (congrFun₂ g2 a b)).symm ▸ dvd_zero _ : _ ∣ g.map e.ringHomDef_149 a b - g a b)
    obtain ⟨g', -, -, aux_sym_8244⟩ := γ.aux_lem_3476 g1
    have aux_sym_2926 : ∀ k, |ν k| ≤ N := fun k => by obtain ⟨i, f⟩ := γ.aux_sym_8325.base.1 k; simpa [f] using b i
    obtain ⟨D, hD⟩ : ∃ D, D * aux_sym_6390.aux_sym_2809 p e.H e.μ N ν e.W = (p : e.W) ^ (4 * N) • 1 :=
      ⟨diagonal fun i => (p : e.W) ^ (4 * N - (2 * N - e.H.wt i ⬝ᵥ (ν + (N : ℤ) • e.μ)).toNat), by
        rw [aux_sym_6390.aux_sym_2809, diagonal_mul_diagonal, smul_one_eq_diagonal]
        refine congrArg _ (funext fun i => pow_sub_mul_pow _ (Int.toNat_le.2 ?_))
        have := abs_le.1 (b i); have := m1 i
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul]; push_cast; nlinarith⟩
    obtain ⟨v, aux_sym_6589⟩ := (isUnit_iff_isUnit_det (1 - (p : e.W) • (aux_sym_6390.aux_sym_2809 p e.H e.μ N ν e.W * of y * g' * D))).2 (isUnit_of_map_unit (residue _) _ (by
      rw [RingHom.map_det, map_sub, map_one, show (residue e.W).mapMatrix (_ • _) = 0 from Matrix.ext fun _ _ => w.aux_sym_81.2 (dvd_mul_right _ _),
        sub_zero, det_one]
      exact isUnit_one))
    refine ⟨_, ⟨ν, ⟨fun k => (abs_le.1 (aux_sym_2926 k)).1, fun k => (abs_le.1 (aux_sym_2926 k)).2⟩, fun a b => ⟨z a b, aux_sym_7014 a b⟩, trivial, rfl⟩, _, v⁻¹.isUnit,
      (Units.eq_inv_mul_iff_mul_eq v).2 ?_⟩
    rw [aux_sym_6589, sub_mul, one_mul, smul_mul_assoc, mul_assoc _ D, ← mul_assoc D, hD, smul_mul_assoc, one_mul, mul_smul_comm, mul_assoc _ g', aux_sym_8244, mul_one,
      smul_smul, ← pow_succ', ← mul_smul_comm, ← mul_sub]
    exact congrArg _ (Matrix.ext fun a b => sub_eq_iff_eq_add.2 (sub_eq_iff_eq_add'.1 (aux_sym_619 a b)))
  exact co e.W (.id _) e.ringHomDef_149 N Γ 1 P M L u1 fun a b => by
    have := Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ (Nat.le_succ _)) (aux_sym_8753 a b)
    first | rwa [one_mul] | (rw [one_mul, ← neg_sub]; exact neg_mem this)
end aux_sym_6671.aux_sym_5566
