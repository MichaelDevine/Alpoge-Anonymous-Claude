module

public import Proofs.Matrix.MatrixZmodPrime39
public import Proofs.Measure.MeasureTendstoNhdsDefs3
public import Proofs.General.NnrealEq13
public import Proofs.ZMod.ZmodPrimeNnrealDefs3
public import Proofs.Topology.TendstoNhdsFilter25
public import Proofs.Measure.MeasurableMeasureAlgHomDefs2
public import Proofs.Measure.MeasureMatrixTendsto17
public import Proofs.Measure.MeasureAlgHomSubgroup2
public import Proofs.Measure.MeasureFilterEnnrealEq10

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs2450.AuxNs4129
open aux_sym_10207.AuxNs2450 aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253 zmodPrimeDef_17 AuxNs413 Core)

private theorem of_matrix_lem_232 {p : ℕ} [Fact p.Prime] [NeZero p] {A σ : Type} [DecidableEq A] (l : A)
    (t : (aux_sym_7932 p)ˣ) {w : Matrix σ A (AuxNs265 p)} (hw : AuxNs564 w) : AuxNs564 (aux_sym_4969 l t w) := by
  let f : (A → aux_sym_7932 p) →ₗ[aux_sym_7932 p] (A → aux_sym_7932 p) :=
    { toFun := fun v k => if k = l then (t : aux_sym_7932 p) * v k else v k
      map_add' := fun v v' => funext fun k => by simp only [Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun c v => funext fun k => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
  have ker : LinearMap.ker f = ⊥ := LinearMap.ker_eq_bot.2 fun v v' e => funext fun k => by
    have aux_sym_6527 := congrFun e k
    by_cases hk : k = l
    · subst hk
      simpa [f] using aux_sym_6527
    · simpa [f, hk] using aux_sym_6527
  have aux_sym_6674 : (fun α k => (aux_sym_4969 l t w α k).coeff 0) = f ∘ fun α k => (w α k).coeff 0 := by
    funext α k
    by_cases hk : k = l
    · subst hk
      simp [f, aux_sym_4969, WittVector.mul_coeff_zero, WittVector.teichmuller_coeff_zero]
    · simp [f, aux_sym_4969, hk]
  unfold AuxNs564
  rw [aux_sym_6674]
  exact hw.map' f ker

private theorem of_prime_lem_25 {p : ℕ} [Fact p.Prime] [NeZero p] (W : zmodPrimeDef_17 p) (h : aux_sym_4202) (N : AuxNs5727 W.M) (D : ℕ)
    (t : (aux_sym_7932 p)ˣ) {x y : W.M.F} {c : ℝ} (hxy : aux_sym_7087 (auxDef_4375 (N.tor p D t) • x) y c) :
    aux_sym_7087 (auxDef_4375 ((AuxNs5727.map (W.fld_1840 h) N).tor p D t) • (h • x)) (h • y) c := by
  have hk : aux_sym_3844.AuxNs2400 (W.act.hom h) := W.fld_1840 h
  change aux_sym_7087 (auxDef_4375 ((AuxNs5727.map hk N).tor p D t) • aux_sym_2222 hk x) (aux_sym_2222 hk y) c
  rw [← AuxNs5727.aux_eq_lem_6581 N hk, ← aux_eq_lem_3124 hk, aux_iff_lem_240 hk]
  exact hxy

theorem aux_lem_6489 : matrixZmodPrimeDef_2 := by
  intro p _ _ W n ζ ξ A _ _ Z l N h _ hζ hξ ⟨aux_sym_10934, tor⟩
  refine ⟨fun a => ?_, fun w a t hw => ?_⟩
  · have hk : aux_sym_3844.AuxNs2400 (W.act.hom h) := W.fld_1840 h
    show (AuxNs5727.map hk N).AuxNs5301 (ζ (fun α => aux_decl_574 h (Z α)) a)
    rw [← hζ a]
    exact aux_sym_3844.aux_lem_13510 _ (hk Unit) N.aux_sym_2786 (aux_sym_10934 a)
  · obtain ⟨c, hc⟩ := tor w a t hw
    refine ⟨c, hc.mono fun D hD => ?_⟩
    have aux_sym_864 := of_prime_lem_25 W h N D (auxDef_10369 D t) hD
    rw [hξ w a hw, hξ (aux_sym_4969 l t w) a (of_matrix_lem_232 l t hw)] at aux_sym_864
    exact aux_sym_864

end aux_sym_10207.AuxNs2450.AuxNs4129
