import Proofs.NumberField.NumberFieldMatrixFinrank15
import Proofs.NumberField.NumberFieldMatrixFinrankEq17
import Proofs.NumberField.NumberFieldMatrixFinrankLe4

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058
open aux_sym_4249 NumberField Module aux_sym_349

namespace AuxNs5333

section Cut
variable {A : aux_sym_279} {ι κ n : Type} [Fintype ι] [Fintype κ] [Fintype n] [DecidableEq n]

private theorem aux_eq_lem_13059 (X : A.M.Sub ((ι ⊕ κ) × n)) :
    AuxStruct26.Sub.aux_sym_254 (aux_sym_9362 ℚ (matrixDef_199 n (aux_sym_8832 ι κ))) X = aux_sym_279.flat (aux_sym_279.aux_decl_290 (Equiv.sumProdDistrib ι κ n) X) := by
  refine AuxStruct26.Sub.aux_eq_lem_16641 fun y => ?_
  simp only [AuxStruct26.Sub.iff_of_matrix_lem, AuxNs5864.eq_of_matrix_lem_711, AuxNs5324.aux_eq_lem_13923, AuxNs5324.aux_iff_lem_1709]
  refine Iff.of_eq (congrArg (fun z => z ∈ X.1) ?_)
  funext p
  rcases p with ⟨i | k, c⟩ <;> rfl

private theorem aux_eq_lem_9516 (X : A.M.Sub ((ι ⊕ κ) × n)) :
    aux_sym_279.aux_sym_4418 (matrixDef_199 n (aux_sym_2340 ι κ)) X = aux_sym_279.aux_sym_8652 (aux_sym_279.aux_decl_290 (Equiv.sumProdDistrib ι κ n) X) := by
  refine AuxStruct26.Sub.aux_eq_lem_16641 fun y => ?_
  dsimp only [aux_sym_279.aux_sym_4418]
  rw [AuxStruct26.Sub.aux_sym_206, AuxStruct26.Sub.aux_sym_206]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨fun q => x ((Equiv.sumProdDistrib ι κ n).symm q), AuxNs5324.aux_iff_lem_1709.2 (by simpa using hx), ?_⟩
    funext ⟨i, c⟩
    simp [AuxNs5864.eq_of_matrix_lem_711, AuxNs5324.aux_eq_lem_11123]
  · rintro ⟨x, hx, rfl⟩
    rw [AuxNs5324.aux_iff_lem_1709] at hx
    refine ⟨_, hx, ?_⟩
    funext ⟨i, c⟩
    simp [AuxNs5864.eq_of_matrix_lem_711, AuxNs5324.aux_eq_lem_11123]
end Cut

variable {A : aux_sym_279} {F : Type} [Field F] [NumberField F] {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)}
  {B : AuxNs4244 A F} (aux_sym_8134 : NumberFieldMatrixFinrankStruct (ω := ω) B) (e : Basis (AuxNs1909 F) ℤ (𝓞 F × 𝓞 F)) {ι κ : Type} [Fintype ι]
  [Fintype κ]

private theorem finrank_eq_of_matrix_lem_4 (t : Matrix κ ι ℤ) (S : B.M.Sub ι) :
    A.aux_sym_358 (matrixDef_199 (AuxNs1909 F) t) (auxDef_12118 aux_sym_8134 e S) = 2 * finrank ℚ F * B.aux_sym_358 t S := by
  simp only [aux_sym_279.aux_sym_358, aux_sym_279.eq_of_matrix_lem_838, finrank_eq_of_matrix_lem, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofNat, AuxNs4244.aux_sym_358, ← tsum_mul_left]
  congr 1
  funext ℓ
  ring

def finrankFinsetDef_2 (d : AuxNs273 A) (he : numberFieldFinrankExpDef_7 e) : NumberFieldMatrixLogStruct d B where
  deg S := d.deg (auxDef_12118 aux_sym_8134 e S) / (2 * finrank ℚ F)
  summable t S hS := AuxNs5864.ne_of_matrix_lem_4 aux_sym_8134 d t S hS
  nonpos S hS := div_nonpos_of_nonpos_of_nonneg (d.nonpos _ (aux_lem_13976 aux_sym_8134 e hS)) (by positivity)
  aux_sym_6126 S S' hS hS' := by
    rw [aux_lem_27805, d.reindex _ _ (aux_sym_279.aux_lem_33532 (aux_lem_13976 aux_sym_8134 e hS) (aux_lem_13976 aux_sym_8134 e hS')),
      d.aux_sym_6126 _ _ (aux_lem_13976 aux_sym_8134 e hS) (aux_lem_13976 aux_sym_8134 e hS'), add_div]
  reindex f S hS := by
    rw [aux_lem_19986, d.reindex _ _ (aux_lem_13976 aux_sym_8134 e hS)]
  act g := fun S hS => by
    rw [aux_eq_lem_7627, d.act _ _ (aux_lem_13976 aux_sym_8134 e hS)]
  aux_sym_4418 g S hS hg := by
    have hD := AuxNs5864.finrank_lt_lem_4 (𝔽 := F)
    have h2D : (0 : ℝ) < 2 * finrank ℚ F := by positivity
    have : Nonempty (AuxNs1909 F) := ⟨Sum.inl ⟨0, Module.finrank_pos⟩⟩
    have h := d.aux_sym_4418 (matrixDef_199 (AuxNs1909 F) g) (auxDef_12118 aux_sym_8134 e S) (aux_lem_13976 aux_sym_8134 e hS)
      (AuxNs5864.matrix_injective_lem_25 hg)
    rw [← of_matrix_lem_179, AuxNs5864.eq_of_matrix_lem_165, AuxNs5864.card_eq_of_matrix_lem_2,
      finrank_eq_of_matrix_lem_4, finrank_lem_6, Fintype.card_sum, Fintype.card_fin] at h
    push_cast at h
    rw [div_add' _ _ _ h2D.ne', div_sub' h2D.ne', div_sub' h2D.ne', div_le_div_iff_of_pos_right h2D]
    linarith
  cut S hS := by
    have hD := AuxNs5864.finrank_lt_lem_4 (𝔽 := F)
    have h2D : (0 : ℝ) < 2 * finrank ℚ F := by positivity
    have hX := aux_lem_13976 aux_sym_8134 e hS
    have h := d.cut _ (aux_sym_279.of_matrix_lem_316 (aux_sym_2775 ℚ (Equiv.sumProdDistrib _ _ (AuxNs1909 F))) hX)
    rw [d.reindex _ _ hX, AuxNs5864.aux_eq_lem_8037, finrank_eq_of_matrix_lem_4, ← aux_eq_lem_13059,
      ← aux_eq_lem_9516, ← of_matrix_lem_48, ← of_matrix_lem_179] at h
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Nat.cast_add, Nat.cast_mul] at h ⊢
    rw [← add_div, div_add' _ _ _ h2D.ne', div_sub' h2D.ne', div_le_div_iff_of_pos_right h2D]
    linarith
  matrix_fld_5 g S c hS hg hc := finrank_log_le_of_matrix_lem aux_sym_8134 e d he g S c hS hg hc
  fld_1886 U hU := by
    rw [aux_eq_lem_15722, AuxNs5324.sum_eq_lem_175 d _ _ fun _ => hU]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul]
    have hD := AuxNs5864.finrank_lt_lem_4 (𝔽 := F)
    push_cast
    field_simp
    ring

theorem finrank_eq_lem_57 (d : AuxNs273 A) (he : numberFieldFinrankExpDef_7 e) (S : B.M.Sub ι) :
    (finrankFinsetDef_2 aux_sym_8134 e d he).deg S = d.deg (auxDef_12118 aux_sym_8134 e S) / (2 * finrank ℚ F) :=
  rfl

end AuxNs5333

end aux_sym_5167.aux_sym_10058
