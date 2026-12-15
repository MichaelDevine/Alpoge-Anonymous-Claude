import Proofs.PolynomialRings.BPolynomialRingsStruct240
import Proofs.ArtinGalois.MatrixLinearNs2380Ext
import Proofs.ArtinGalois.TensorLiouvilleNs172PrimeSpectrumIdeal
import Proofs.ArtinGalois.ProjectiveVarietiesArtinGaloisEqPart3
import Proofs.PolynomialRings.ProjectiveVarietiesPolynomialRingsEqPart16
set_option autoImplicit false
noncomputable section
namespace ProjectiveVarieties.B
open MvPolynomial SmoothHypersurfaces MatrixLinearNs2380
theorem MatrixLinearNs2380.matrix_linear_dvd_of_ideal_prime_lem {N : ℕ} {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra L F] {O : ValuationSubring Ω} {π : O.comap (algebraMap L Ω)}
    [IsDiscreteValuationRing (O.comap (algebraMap L Ω))] (ir : Irreducible π) {J : Ideal (CombinatoricsGraphNs8 N (O.comap (algebraMap L Ω)))} {y : Fin N → F} {V : ValuationSubring F} (g : ArtinGaloisNs1820 π J y V)
    {l : Fin N} (one : y l = 1) {σ : Ω → Ω} (i : IsCoreArithmeticLePred428 O σ) {A : F ≃+* F} (hy : ∀ i, A (y i) = y i)
    (h : ∀ c, ∃ c', σ (algebraMap L Ω c) = algebraMap L Ω c' ∧ A (algebraMap L F c) = algebraMap L F c') : (∀ c ∈ O.comap (algebraMap L Ω), algebraMap L F c ∈ V) ∧ IsCoreArithmeticLePred428 V A := by
  have m : ∀ c ∈ O.comap (algebraMap L Ω), algebraMap L F c ∈ V := fun c hc => by simpa using (g.2.2.1 (C ⟨c, hc⟩) 0 l (isHomogeneous_C _ _)).1
  refine ⟨m, val_lt_lem_298 hy (fun c hc => ?_) (fun f r hf => by simpa only [one, one_pow, div_one] using g.2.2.1 f r l hf) g.2.2.2⟩
  obtain ⟨c', a, b⟩ := h c
  rw [b, ← map_sub]
  exact val_lt_of_irred_lem ir g.2.1.2.1 m (by rw [map_sub, ← a]; exact i _ hc)
theorem polynomial_rings_eq_lem_5294 : PolynomialRingsStruct298 → IsAbelianHeightsExistsPred240 → IsPrimeExistsPred184 → ArtinGaloisNs2006 → IsIdealEqPred18 → ValStruct74 → IsPrimeSpectrumIdealCardMemPred := by
  intro o convexMeasureDef_662 _ ge det_eq_lem_344 tt N n d K Ω R _ _ _ _ _ _ _ _ S I I' x x' O σ α β tac_step_4 matrix_linear_prop_of_submodule_val_lem f f' u i h k
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap K Ω).injective
  rw [Nat.cast_mul, map_mul] at u
  have n1 := fun a : ℕ => (O.valuation_le_one_iff _).2 (natCast_mem O a)
  replace u := And.intro ((tensor_liouville_prop_lem_2 O).1 ((n1 _).antisymm (u.ge.trans (mul_le_of_le_one_right' (n1 _))))) ((tensor_liouville_prop_lem_2 O).1 ((n1 _).antisymm (u.ge.trans (mul_le_of_le_one_left' (n1 _)))))
  rcases (o.val_fld_6310.2 K).1 (O.comap (algebraMap K Ω)) with e | ⟨v, e⟩
  · have s : ∀ c, σ c = c := fun c => (O.mem_or_inv_mem c).elim (fun a => sub_eq_zero.1 (triv e (i c a))) fun a => inv_injective ((map_inv₀ σ c).symm.trans (sub_eq_zero.1 (triv e (i _ a))))
    exact (MatrixLinearNs2380.ext (β := .refl R) f.2 (fun c => (h c).1.trans (congrArg _ (s c))) (by rintro _ ⟨a, b, rfl⟩; exact (k a b).1)).trans
      (MatrixLinearNs2380.ext (β := .refl R) f'.2 (fun c => (h c).2.trans (congrArg _ (s c))) (by rintro _ ⟨a, b, rfl⟩; exact (k a b).2)).symm
  have core_arithmetic_eq_lem_15176 : v ∉ S := fun m => (o.val_fld_6310.2 K).2 S v m ((tensor_liouville_prop_lem_2 _).2 ⟨Nat.cast_ne_zero.2 (Nat.cast_ne_zero.1 u.2.1), natCast_mem _ _, by
    rw [← e, ValuationSubring.mem_comap, map_inv₀, map_natCast]; exact u.2.2.2⟩)
  obtain ⟨J, z, l, m, matrix_linear_le_lem_2338, h_step_hyp_4318, one, fx, t, hz⟩ := MvpolyPolyStruct26 o.move o.val_fld_2112 o.witt_subspace_eq_of_mvpoly_poly_lem_350 (fun _ _ a => TensorLiouvilleNs172.matrix_eq_lem_1402 a) tac_step_4 core_arithmetic_eq_lem_15176 f (α := α) (fun c => (h _).1.trans (congrArg _ (σ.commutes c))) fun a b => (k a b).1
  obtain ⟨J', z', l', m', matrix_linear_exists_lem_1100, -, one', fx', t', hz'⟩ := MvpolyPolyStruct26 o.move o.val_fld_2112 o.witt_subspace_eq_of_mvpoly_poly_lem_350 (fun _ _ a => TensorLiouvilleNs172.matrix_eq_lem_1402 a) matrix_linear_prop_of_submodule_val_lem core_arithmetic_eq_lem_15176 f' (α := β) (fun c => (h _).2.trans (congrArg _ (σ.commutes c))) fun a b => (k a b).2
  rw [← e] at matrix_linear_le_lem_2338 matrix_linear_exists_lem_1100
  obtain ⟨L, F, _, _, _, _, _, _, _, j, y, y', A, B, hj, ⟨rfl, ty, hA⟩, ⟨rfl, ty', hB⟩, hc, tensorPower, fin⟩ := finrank_exists_of_card_abs_lem t t' h fx fx'
  have : NumberField L := NumberField.of_module_finite K L
  replace one : y l = 1 := j.injective (one.trans (map_one j).symm)
  replace one' : y' l' = 1 := j.injective (one'.trans (map_one j).symm)
  have val_iff_lem_160 : IsDiscreteValuationRing (O.comap (algebraMap L Ω)) := by
    obtain ⟨w, q⟩ := ((o.val_fld_6310.2 L).1 (O.comap (algebraMap L Ω))).resolve_left fun q => (val_exists_of_mvpoly_poly_lem v).2 (by
      rw [← e, IsScalarTower.algebraMap_eq K L Ω, ← ValuationSubring.comap_comap, q]; rfl)
    rw [q]
    exact (val_exists_of_mvpoly_poly_lem w).1
  obtain ⟨π, ir⟩ := IsDiscreteValuationRing.exists_irreducible (O.comap (algebraMap L Ω))
  obtain ⟨a1, a2, a3⟩ := ideal_prime_eq_zero_lem o.sat o.field o.closure o.witt_subspace_eq_of_mvpoly_poly_lem_350 hj O m matrix_linear_le_lem_2338 one ty hz
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516⟩ := ideal_prime_eq_zero_lem o.sat o.field o.closure o.witt_subspace_eq_of_mvpoly_poly_lem_350 hj O m' matrix_linear_exists_lem_1100 one' ty' hz'
  obtain ⟨mvpolyPolyIdealDef_142, h_step_hyp_23094⟩ := MatrixLinearNs2380.artin_galois_prop_lem_36 o.gen o.field (artin_galois_eq_lem_3726 o.toCoreArithmeticNs14 o.toCoreArithmeticStruct16 o.val_fld_5140) (polynomial_rings_eq_lem_3762 o.toCoreArithmeticNs14 o.toCoreArithmeticStruct16) convexMeasureDef_662 m h_step_hyp_4318 (Function.ne_iff.2 ⟨l, one.trans_ne one_ne_zero⟩) a3
  obtain ⟨V, g⟩ := ge N n d L F _ π _ y val_iff_lem_160 ir a1 a2 a3
  obtain ⟨V', g'⟩ := ge N n d L F _ π _ y' val_iff_lem_160 ir mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516
  obtain rfl := det_eq_lem_344 N n d L F _ π _ y val_iff_lem_160 ir a1 a2 a3 d _ y' V V' mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 mvpolyPolyIdealDef_142 h_step_hyp_23094 g g'
  obtain ⟨matrix_linear_iff_lem_784, iA⟩ := MatrixLinearNs2380.matrix_linear_dvd_of_ideal_prime_lem ir g one i hA fun c => (hc c).imp fun _ a => ⟨a.1, a.2.1⟩
  obtain ⟨-, abs_mem_lem_250⟩ := MatrixLinearNs2380.matrix_linear_dvd_of_ideal_prime_lem ir g' one' i hB fun c => (hc c).imp fun _ a => ⟨a.1, a.2.2⟩
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap L F).injective
  refine fin (tt F V _ _ _ g.1 g.2.1 ((hc π).elim fun c a => A.symm_apply_eq.2 (a.2.2.trans a.2.1.symm)) (mvpoly_poly_ne_zero_lem_320 iA abs_mem_lem_250) tensorPower
    ((tensor_liouville_prop_lem_2 V).2 ⟨Nat.cast_ne_zero.2 (Nat.cast_ne_zero.1 u.1.1), natCast_mem _ _, ?_⟩))
  rw [← map_natCast (algebraMap L F), ← map_inv₀]
  exact matrix_linear_iff_lem_784 _ (by rw [ValuationSubring.mem_comap, map_inv₀, map_natCast]; exact u.1.2.2)
end ProjectiveVarieties.B
