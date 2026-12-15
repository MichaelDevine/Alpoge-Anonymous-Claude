import Proofs.CoreArithmetic.CoreArithmeticNs2980ArtinGaloisLt
import Proofs.ArtinGalois.CoreArithmeticNs3352PolyIffInj
import Proofs.ArtinGalois.CoreArithmeticNs1734ArtinGaloisMem
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds.CoreArithmeticNs3352.MvpolyPolyStruct20]
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2980
open Matrix PolynomialRingsNs280
open PolynomialRingsNs1684 (ConvexMeasureSitesNs Eqv matrixMatrixDef_106 CoreArithmeticNs3878)
variable {p n m N N' M : ℕ} {a b : CoreArithmeticNs1920 n (PolynomialRingsNs402 p)} {q : primeDef_186 p} {r : ℝ}
variable {g u x y : U n p}
theorem core_arithmetic_eq_lem_3286 (grp : IsPrimeCoprimeAbsExistsPred2) (red : IsCoreArithmeticExistsPred260) (rat : IsArtinGaloisIffPred130) (coeff_nat_deg_sum_iff_lem : IsNcardAbsExistsPred22) : IsNcardLePred6 := fun D C g IsCoreArithmeticExistsPred526 => by
  obtain ⟨c1, -, grp⟩ := grp D C g IsCoreArithmeticExistsPred526
  obtain ⟨c2, -, red⟩ := red D C g IsCoreArithmeticExistsPred526
  obtain ⟨matrix_linear_eq_lem_12938, -, rat⟩ := rat D C g IsCoreArithmeticExistsPred526
  refine ⟨c1 + c2 + matrix_linear_eq_lem_12938 + g.s.N * g.s.N + 2, by omega, fun p hp e eg hc P b γ S N bs h => ?_⟩
  have ga := (grp p e eg (by omega)).2.1
  have fr := (red p e eg (by omega)).1
  obtain ⟨-, r1, r2⟩ := rat p e eg (by omega) P b γ bs
  subst eg
  obtain ⟨-, ⟨_, -, -, -, -, _, _, ⟨-, ok, -⟩, -⟩, -⟩ := bs
  choose J matrix_eq_zero_lem_168 using fun η : S => r2 η (h η η.2).1 (h η η.2).2.1
  have mvpolyPolyDef_950 := fun η η' => (r1 _ _ (matrix_eq_zero_lem_168 η)).1 _ _ (matrix_eq_zero_lem_168 η')
  have core_arithmetic_eq_lem_9840 := fun η : S => (r1 _ _ (matrix_eq_zero_lem_168 η)).2 (h η η.2).2.2.1
  have prop_fld_68 : ∀ η η', J (η * η') = J η * J η' := fun η η' => ((r1 _ _ (matrix_eq_zero_lem_168 _)).1 _ _ (mvpolyPolyDef_950 η η').1).2.1 rfl
  let φ : S →* CoreArithmeticNs1920 e.s.N e.K := ⟨⟨J, by
    have := (polynomial_rings_mem_lem_516 e.hH.1 (core_arithmetic_eq_lem_9840 1).1).2.1
    rw [← Matrix.mul_one (J 1), ← this, ← Matrix.mul_assoc, ← prop_fld_68, one_mul]⟩, prop_fld_68⟩
  have o : ∀ η : S, ∃ m, η ^ (m + 1) = 1 := fun η => by
    obtain ⟨u, hu⟩ := (h η η.2).2.2.2.2.1
    have k := fun j => h _ (S.pow_mem η.2 j)
    simp only [← hu, ← Units.val_pow_eq_pow_val] at k
    obtain ⟨m, a, b⟩ := exp hp.out (fun j => (k j).2.2.2) three_pos
    refine ⟨m, Subtype.ext ?_⟩
    rw [SubmonoidClass.coe_pow, ← hu, ← Units.val_pow_eq_pow_val]
    exact (fr P ok).2.2.2 _ ⟨ga (k _).1, a, matrix_linear_iff_lem_100.2 fun q => coe_units_inv (u ^ (m + 1)) ▸ (norm_le_lem_270.1 b q).core_arithmetic_eq_lem_12460 (norm_le_lem_1184 q 3) matrix_linear_mem_lem_1998⟩ (k _).2.1
  have i : ∀ η, e.I (φ η) := fun η => MatrixLinearNs1452.matrix_linear_mem_lem_2114 (e.IsCoreArithmeticEqPred2 (by omega)) (core_arithmetic_eq_lem_9840 η).1
  obtain ⟨f, hf⟩ := e.IsSubmoduleIffPred e.s.N
  refine (Function.Embedding.encard_le (t := Set.univ) ⟨fun η => ⟨f (φ η), trivial⟩, fun η η' k => ?_⟩).trans ?_
  · obtain ⟨m, hm⟩ := o η
    obtain ⟨m', hm'⟩ := o (η ^ m * η')
    have := matrix_exists_lem_270 coeff_nat_deg_sum_iff_lem e.toLoc (by omega) (i (η ^ m * η')) (by
      rw [← map_one φ, ← hm, pow_succ, map_mul, map_mul, ← Matrix.mul_sub]
      exact .mul (i _) (hf _ _ (i _) (i _) (core_arithmetic_eq_lem_9840 _).2.1 (core_arithmetic_eq_lem_9840 _).2.1 (congrArg Subtype.val k).symm)) m'.succ_ne_zero
      (by rw [← map_pow, hm', map_one])
    replace this : η ^ m * η' = 1 := Subtype.ext ((mvpolyPolyDef_950 _ 1).2.2 (this.trans (map_one φ).symm))
    exact (show η = η' by rw [← mul_one η, ← this, ← mul_assoc, ← pow_succ', hm, one_mul])
  · rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, ← Nat.cast_pow, Nat.cast_le]
    simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod]
    exact Nat.pow_le_pow_right hp.out.pos (by omega)
end PureShimura.CoreArithmeticNs1734.CoreArithmeticNs2980
