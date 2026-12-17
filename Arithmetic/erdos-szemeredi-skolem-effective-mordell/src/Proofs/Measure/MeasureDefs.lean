module
public import Proofs.NumberField.NumberFieldMvpolyMatrix23
public import Proofs.NumberField.NumberFieldMvpolyMatrix37
public import Proofs.Derivation.DerivationMatrixDet6

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs6656
open aux_sym_5167.V.aux_sym_7037 AuxNs5683

structure AuxStruct276 (M₁ : ℕ → ℕ) (M₂ M₃ : ℕ → ℕ → ℕ) (G : ℕ → ℕ) : Prop where
  aux_sym_6476 : AuxNs210 G
  aux_sym_597 : idealLocalizationRingHomDef G
  sections : auxDef_10343 G
  aux_sym_3533 : V.AuxNs1934.auxDef_1798 G
  cones : auxDef_4116 G M₁
  frames : auxDef_11085 M₂ fun g n M d => G (g + n + M) * d
  separates : AuxNs1032 M₃
  harmonic : numberFieldFinrankRingHomDef_45 M₃ G
  aux_sym_7300 : finrankDef_10 M₃ G

structure AuxNs5867 : Prop where
  aux_sym_8186 : auxDef_9374
  diagonal : matrixComplexDef_21
  invertible : AuxNs5607
  volume : AuxNs2528
  form : AuxNs1874
  fld_2822 : AuxNs1629
  point : AuxNs4835
  chain : mvpolyRingHomPrimeDef_2
  minor : AuxNs5786
  aux_sym_3864 : auxDef_636
  aux_sym_9637 : AuxNs5451
  aux_sym_4531 : AuxNs4388
  projection : AuxNs5803
  levelZero : AuxNs5564
  sections : auxDef_5925
  kernel : AuxNs6531
  aux_sym_3533 : AuxNs5474
  aux_sym_7162 : AuxNs6092
  step : AuxNs6565
  all : auxDef_4110
  evaluation : algHomPrimeSumDef
  aux_sym_1687 : derivationMatrixAlgHomDef_6
  aux_sym_7831 : AuxNs5733
  shape : AuxNs2442
  change : AuxNs1383
  flat : auxDef_11227
  rank : AuxNs3265
  fld_2119 : AuxNs2540
  roots : AuxNs6150
  positivity : AuxNs4169
  aux_sym_2536 : auxDef_8189
  sized : auxDef_1746
  aux_sym_10073 : AuxNs2289
  fld_388 : AuxNs1337
  aux_sym_900 : auxDef_7816
  complex : AuxNs6889
  points : AuxNs2675
  top : AuxNs1067

def aux_decl_928 (M₁ : ℕ → ℕ) (M₂ M₃ : ℕ → ℕ → ℕ) (g n : ℕ) : ℕ :=
  let N := aux_sym_2476 (max g 2) n
  M₁ (max g 2) * (M₂ (max g 2) N * M₃ (max g 2) N * M₃ (max g 2) (auxDef_5529 (max g 2) N))

theorem aux_lem_3232 (S : AuxNs5867) {M₁ : ℕ → ℕ} {M₂ M₃ : ℕ → ℕ → ℕ} {G : ℕ → ℕ} (hG : aux_sym_8606 G)
    (h : AuxNs5983 G (AuxStruct276 M₁ M₂ M₃)) :
    numberFieldMatrixFinrankDef_2 (aux_decl_928 M₁ M₂ M₃) fun g n M d => aux_sym_1727^[6] G (g + n + M + d) := by
  have good : ∀ i, aux_sym_8606 (aux_sym_1727^[i] G) := fun i => by
    induction i with
    | zero => exact hG
    | succ i ih => rw [Function.iterate_succ_apply']; exact (S.aux_sym_8186 _ ih).2.2.1
  have J : ∀ i j, AuxNs156 1 (aux_sym_1727^[i] G) (aux_sym_1727^[1 + j + i] G) := fun i j => by
    rw [Function.iterate_add_apply]; exact (S.aux_sym_8186 _ (good i)).2.2.2.2.2.2.2.2.2.1 1 j
  have L : ∀ i j, Lift (aux_sym_1727^[i] G) (aux_sym_1727^[1 + j + i] G) := fun i j =>
    ((S.aux_sym_8186 _ (good i)).2.2.2.2.2.2.2.2.2.2 0 _ (J i j)).1
  have I : ∀ i, AuxStruct276 M₁ M₂ M₃ (aux_sym_1727^[i] G) := fun i =>
    h _ (by simpa using ((S.aux_sym_8186 _ hG).2.2.2.2.2.2.2.2.2.1 0 i).2)
  have A : ∀ i, auxDef_3832 (aux_sym_1727^[i] G) := fun i => ⟨(I i).aux_sym_6476.1, (I i).aux_sym_6476.2.1, (I i).aux_sym_6476.2.2.1⟩
  have zero := S.levelZero (S.aux_sym_4531 (S.aux_sym_3864 S.chain) S.aux_sym_9637) _ _ (L 1 0) (I 1).aux_sym_6476 (I 1).sections
    (S.projection S.minor _ _ (J 0 0) (I 0).aux_sym_6476)
  have point := S.point _ _ (L 2 0) (S.volume _ _ (L 0 1)) (S.fld_2822 _ _ (L 1 0) (S.form S.invertible _ _ (L 0 0)))
  have step := S.step _ _ (L 3 0) (I 3).aux_sym_6476 point (S.kernel (S.sections S.chain) _ _ (L 2 0) (I 2).aux_sym_6476 zero)
    (S.aux_sym_3533 _ _ (L 0 2) (I 0).aux_sym_6476 (I 0).aux_sym_3533) (S.aux_sym_7162 _ _ (L 0 2) (I 0).aux_sym_6476)
  have aux_sym_900 := S.aux_sym_900 S.fld_2119 (aux_lem_24300 (S.aux_sym_7831 S.evaluation) (S.shape S.evaluation) S.change
    (S.flat S.aux_sym_1687) S.rank) S.roots _ _ (L 1 3) (A 1) (S.fld_388 _ _ (L 0 0) (A 0) (I 0).aux_sym_597)
  have points := S.points S.complex _ _ _ _ _ (L 1 3) (I 1).frames (I 1).aux_sym_7300
    (S.positivity _ _ _ (L 0 0) (I 0).separates (I 0).harmonic (I 0).aux_sym_7300)
  exact S.top S.diagonal S.aux_sym_10073 _ _ _ _ (L 5 0) (fun g n hg => Nat.mul_pos (Nat.mul_pos ((I 0).frames g hg n).1
    ((I 0).separates g n hg).1) ((I 0).separates g _ hg).1) (I 5).cones (S.aux_sym_2536 _ _ (L 0 4)) (S.sized _ _ (L 0 4))
    aux_sym_900 points (S.all _ _ (J 4 0) step)

end aux_sym_5167.aux_sym_6953.AuxNs6656
