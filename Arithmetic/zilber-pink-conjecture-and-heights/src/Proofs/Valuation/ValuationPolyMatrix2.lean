import Proofs.Matrix.MatrixSubmodule6
import Proofs.Valuation.ValuationPolyMatrixLt2

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.AuxNs2628
open Matrix Polynomial aux_sym_6671.aux_sym_4504 aux_sym_6671.aux_sym_4504.K aux_sym_6671.aux_sym_4504.H Complex
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38 aux_sym_360)
variable {D : AuxStruct54} {c : aux_sym_3583 D.n ℝ} {𝔱 : aux_sym_5898 D.n} {δ : aux_sym_5046 D.n ℚ}
theorem aux_lem_28275 {ℱ : ℕ → ℕ} (aux_sym_10862 : aux_sym_4729.AuxStruct114 ℱ) (aux_sym_1524 : AuxNs5964.detNormAevalDef) (sp : aux_sym_4729.aux_sym_5021.auxDef_12405 ℱ) (aux_sym_1952 : aux_sym_4729.aux_sym_5021.auxDef_2013 ℱ) (sep : aux_sym_4729.aux_sym_5021.auxDef_13919 ℱ) : aux_sym_4729.M.auxDef_12031 (aux_sym_4729.aux_sym_8270 ℱ) := fun D c 𝔱 R aux_sym_490 => by
  classical
  have b := aux_sym_490.2.1
  have := aux_sym_10862.aux_sym_78 aux_sym_490.1.1
  have := aux_sym_490.1.2.1.1
  obtain ⟨δ₀, ⟨⟨h1, h2, h3⟩, -, s, -⟩, sq, t, P, hP⟩ := sep D 𝔱 c R ⟨aux_sym_490.1.1, aux_sym_490.1.2.1⟩ (aux_sym_490.aux_sym_1493 sp).2.2.1 ⟨b.1, fun a =>
    (b.2.1 a).trans (forall₂_congr fun a' _ => by rw [L.aux_eq_lem_10312, neg_eq_zero])⟩
  have f₀ := aux_sym_9281 b.1.2.2 h3
  have aux_sym_8599 := b.1.1
  have i := mul_nonsing_inv _ h2.isUnit
  have h4 := (aux_sym_1524 D c b.1.1 δ₀⁻¹ (L.aux_sym_10576.aux_decl_130 h1.1 i) (isUnit_nonsing_inv_det _ h2.isUnit).ne_zero (aux_sym_9281 b.1.2.2 fun a m => by
    rw [← h3 a m, mulVec_mulVec, mul_eq_one_comm.1 i, one_mulVec, h3 a m])).1.2.2
  have al : ∀ b ∈ aux_sym_676 δ₀, aux_sym_4729.aux_sym_1701 (ℱ (ℱ R)) b := fun b m => by
    have e : Polynomial.aeval b δ₀.charpoly = 0 := aeval_eq_zero_of_dvd_aeval_eq_zero δ₀.minpoly_dvd_charpoly (aeval_iff_lem_4.1 m)
    rw [aeval_def, ← eval_map, ← Matrix.charpoly_map, eval_charpoly] at e
    obtain ⟨x, x0, e⟩ := exists_mulVec_eq_zero_iff.2 e
    refine (aux_sym_1952 _ (Fin D.n) (show 65536 ≤ ℱ R by omega) ((Fintype.card_fin _).trans_le (by omega))).2 (δ₀.map (algebraMap ℚ ℂ)) b x
      (fun i j => aux_sym_4729.M.aux_lem_24355 (sq i j)) x0 ?_
    rw [sub_mulVec, sub_eq_zero] at e
    rw [← e]; ext; simp [mulVec_diagonal]
  have hN : ∀ p (v : aux_sym_360 p), p.Prime → ¬ p ∣ Nat.factorial (ℱ (ℱ (ℱ R))) → ∀ t ∈ aux_sym_676 δ₀ ∪ Finset.image₂ (fun x y => (x - y)⁻¹) (aux_sym_676 δ₀) (aux_sym_676 δ₀), t ∈ v.V :=
    fun p v hp n => have l := not_le.1 (mt hp.dvd_factorial.2 n)
      Finset.forall_mem_union.2 ⟨fun t m => aux_sym_4729.M.of_prime_lem_143 (aux_sym_4729.M.aux_mem_lem_838 (al t m)) hp v, Finset.forall_mem_image₂.2 fun x m y m' =>
        aux_sym_4729.M.of_prime_lem_143 (aux_sym_4729.M.aux_mem_lem_838 (aux_sym_4729.AuxNs924.aux_lem_4805 (aux_sym_10862.aux_lem_13541 (al x m) (al y m')))) hp v⟩
  have := aux_sym_10862.aux_sym_111 (ℱ (ℱ (ℱ R))) le_rfl
  refine ⟨Nat.factorial (ℱ (ℱ (ℱ R))), δ₀, by omega, ⟨Nat.factorial_pos _, h1, δ₀⁻¹, h4, mul_eq_one_comm.1 i, i, fun k l => ⟨aux_sym_4729.M.aux_eq_lem_4685 (sq k l).up,
    aux_sym_4729.M.aux_eq_lem_4685 (aux_sym_10862.aux_lem_18589 sq (mul_eq_one_comm.1 i) ((Fintype.card_fin _).trans_le (by omega)) (by omega) l k).up⟩⟩, f₀,
    fun p v m δ hp n ⟨⟨j, u⟩, aux_sym_8753, _, aux_sym_10939⟩ => ⟨aux_sym_9281 b.1.2.2 aux_sym_8753, fun σ E k f q => ?_⟩⟩
  obtain ⟨hS, hD⟩ := Finset.forall_mem_union.1 (hN p v hp n)
  obtain ⟨Q, rfl⟩ := t δ ⟨u.2.1, (isUnit_det_of_right_inverse (aux_eq_lem_8832 u)).ne_zero, aux_sym_8753⟩
  have cm : ∀ t ∈ v.V, C t ∈ (mapRingHom v.V.subtype).range := fun t m => ⟨C ⟨t, m⟩, map_C _⟩
  have : ∀ r : ℂ → ℂ, ∃ R : v.V[X], R.map v.V.subtype = Lagrange.interpolate (aux_sym_676 δ₀) id fun b => if r b ∈ v.V then r b else 0 :=
    fun r => show _ ∈ (mapRingHom v.V.subtype).range from Lagrange.interpolate_apply (aux_sym_676 δ₀) id _ ▸ sum_mem fun x m =>
      mul_mem (cm _ (by split_ifs <;> simp [*])) (prod_mem fun y m' => have := Finset.mem_of_mem_erase m'
        mul_mem (cm _ (Finset.forall_mem_image₂.1 hD x m y this)) (sub_mem ⟨X, map_X _⟩ (cm _ (hS y this))))
  choose R hR using fun w : Fin 3 => this fun b => p * aeval b Q / p ^ (2 - w : ℕ)
  have it : ∀ R : v.V[X], v.V.subtype.mapMatrix (aeval k R) * E = E * aeval (aux_decl_38 δ₀) (R.map v.V.subtype) := fun R => by
    induction R using Polynomial.induction_on with
    | C a => ext; simp [algebraMap_eq_diagonal, diagonal_map, mul_comm]
    | add _ _ a a' => simp only [map_add, Polynomial.map_add, Matrix.add_mul, Matrix.mul_add, a, a']
    | monomial j a h =>
      rw [pow_succ', mul_left_comm, map_mul, map_mul, Polynomial.map_mul, map_mul (aeval (aux_decl_38 δ₀)), Matrix.mul_assoc, h, map_X, aeval_X, aeval_X,
        ← Matrix.mul_assoc, ← Matrix.mul_assoc, q]
      rfl
  refine ⟨of fun a a' => aeval k (R (σ.w a)) a a', show (p : ℂ) • (E * aux_decl_38 _) = v.V.subtype.mapMatrix (_ * _) * E from mulVec_injective
    (funext ((aux_lem_3426 s).ext (f := mulVecLin _) (f' := mulVecLin _) fun b m z e => funext fun a => ?_))⟩
  have p0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have e1 : aux_decl_38 (aeval δ₀ Q) *ᵥ z = _ := aeval_eq_of_poly_lem_5 e Q
  have e2 := congrFun (congrArg (· *ᵥ z) (it (R (σ.w a)))) a
  simp only [← mulVec_mulVec, aeval_eq_of_poly_lem_2 (A := aux_decl_38 δ₀) e, hR, coe_aeval_eq_eval, mulVec_smul, Pi.smul_apply, smul_eq_mul,
    show eval b _ = _ from Lagrange.eval_interpolate_at_node _ (Set.injOn_id _) m] at e2
  rw [mulVecLin_apply, mulVecLin_apply, smul_mulVec, ← mulVec_mulVec, e1, mulVec_smul, map_mul,
    RingHom.mapMatrix_apply, diagonal_map (map_zero _)]
  erw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_diagonal]
  refine Eq.trans ?_ (congrArg (_ * ·) e2).symm
  by_cases n : (E *ᵥ z) a = 0
  · simp [n]
  obtain ⟨κ, aux_sym_5336, aux_sym_5555⟩ := aux_sym_631 aux_sym_8599 f (hP ▸ aeval_eq_of_poly_lem_2 (A := aux_decl_38 δ₀) e P) n
  have := aux_sym_10939 z κ _ (fun q => n (by rw [q, mulVec_zero]; rfl)) (by
    rw [L.aux_sym_8511, smul_mulVec, ← aux_sym_5336, mul_smul, ← aeval_eq_of_poly_lem_2 (A := aux_decl_38 δ₀) e P, ← hP]; rfl) e1
  have v0 := (Valuation.pos_iff v.V.valuation).2 p0
  have w := (σ.w a).2
  rw [if_pos ((v.V.valuation_le_one_iff _).1 (by
    rw [map_div₀, map_mul, map_pow, this, ← zpow_one_add₀ v0.ne', ← zpow_natCast, ← zpow_sub₀ v0.ne']
    exact zpow_le_one₀ v0 v.lt.le (by omega)))]
  simp only [Pi.smul_apply, smul_eq_mul, map_pow, map_natCast]
  field_simp
end aux_sym_6671.AuxNs2628
