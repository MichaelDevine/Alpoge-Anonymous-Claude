module

public import Proofs.Measure.MeasureIntegralTendsto3
import Proofs.Measure.MeasurePolyFilterLe3
import Proofs.Measure.MeasurableMeasureIntegrableEq13

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 aux_sym_10033

variable {K : Type} [Field K] [Infinite K] {M : aux_sym_3844.{0} K}

private theorem ennreal_sum_le_of_finset_lem (x y : aux_sym_8690 (AuxNs1460.aux_sym_62 K) M) (T : Finset K) :
    aux_sym_8690.aux_sym_92 (x ⊔ y) + aux_sym_8690.aux_sym_92 (x ⊓ y) + ∑ s ∈ T, ENNReal.ofReal
      (val (aux_sym_8690.ev (s : OnePoint K) x ⊓ aux_sym_8690.ev (s : OnePoint K) y) - val (x ⊓ y)) ≤ aux_sym_8690.aux_sym_92 x + aux_sym_8690.aux_sym_92 y := by
  have h := aux_sym_8690.drop x y (T.map ⟨_, OnePoint.coe_injective⟩)
  rwa [Finset.sum_map] at h

private def push (φ : M.toAuxStruct26.Hom M.toAuxStruct26) (hφ : ∀ A : M.Sub Unit, aux_sym_3844.aux_sym_6360 (M := M) (φ.app Unit A) = aux_sym_3844.aux_sym_6360 A) :
    BoundedLatticeHom (aux_sym_8690 (AuxNs1460.aux_sym_62 K) M) (aux_sym_8690 (AuxNs1460.aux_sym_62 K) M) where
  toFun := aux_sym_8690.hom φ hφ
  map_sup' := aux_sym_8690.aux_eq_lem_10947 φ hφ
  map_inf' := aux_sym_8690.aux_eq_lem_10960 φ hφ
  map_top' := aux_sym_8690.aux_lem_13797 φ hφ
  map_bot' := aux_sym_7861.aux_eq_lem_16269 (by rw [aux_sym_8690.aux_lem_27178, aux_sym_7861.val_bot])

private theorem aux_eq_lem_2811 (c : AuxStruct209 M) (s : K) (a : ℝ) :
    aux_sym_8690.ev (s : OnePoint K) ((c.auxDef_782 (AuxNs1460.aux_sym_62 K) 0).step a) = (c.aux_sym_347 (s, 1)).step a := rfl

private theorem integral_ennreal_le_lem (c : AuxStruct209 M) :
    ∫⁻ a, aux_sym_8690.aux_sym_92 ((c.auxDef_782 (AuxNs1460.aux_sym_62 K) 0).step a) ≤ ENNReal.ofReal c.aux_sym_92 := by
  obtain ⟨fin, le⟩ := c.aux_le_lem_6552 (Λ := AuxNs1460.aux_sym_62 K) 0
  rw [AuxNs1460.aux_eq_lem_15753, NNReal.coe_one, div_one] at le
  exact (ENNReal.ofReal_toReal fin).ge.trans (ENNReal.ofReal_le_ofReal le)

private theorem aux_eq_lem_4703 (s : OnePoint K) (U : M.Sub Unit) (x : aux_sym_8690 (AuxNs1460.aux_sym_62 K) M) :
    aux_sym_8690.aux_sym_281 s (aux_sym_6440.aux_sym_294 U) x = val (U ⊓ aux_sym_8690.ev s x) := by
  rw [aux_sym_8690.aux_eq_lem_7861 s (a := 0) (aux_sym_6440.aux_eq_lem_13615 U le_rfl)
    (fun b hb => aux_sym_6440.aux_eq_lem_12890 U (by simpa using hb)), aux_sym_6440.aux_eq_lem_4130, inf_comm]
  rfl

private theorem sum_le_lem_288 {k : ℕ} (D : AuxStruct29 M k) (U : Fin k → M.Sub Unit) (c : Fin k → K)
    (hz : ∀ v, D.z v = aux_sym_6440.aux_sym_294 (U v)) (hg : ∀ v, D.g v = aux_sym_439 (c v : OnePoint K)) {x : aux_sym_8690 (AuxNs1460.aux_sym_62 K) M}
    (hx : aux_sym_8690.aux_sym_92 x ≠ ∞) : ∑ v, val (U v ⊓ aux_sym_8690.ev (c v : OnePoint K) x) - (aux_sym_8690.aux_sym_92 x).toReal ≤
      aux_sym_6129 (aux_sym_6440.aux_sym_294 x) (D.aux_sym_228.auxDef_782 (AuxNs1460.aux_sym_62 K) 0) := by
  classical
  let nd : Fin k → OnePoint K := fun v => c v
  have inj : Function.Injective nd := fun v w e => by
    by_contra ne
    exact D.aux_sym_6434 ne (by rw [hg, hg, show (c v : OnePoint K) = c w from e, mul_comm])
  have zero : ∀ v, D.aux_sym_378 v (aux_sym_283 (nd v)) = 0 := fun v => by simp [AuxStruct29.aux_sym_378, hg, nd, aux_sym_439, aux_sym_283]
  have H := D.aux_lem_29606 (AuxNs1460.aux_sym_62 K) (Finset.univ.map ⟨nd, inj⟩) (Function.extend nd D.z fun _ => 0) nd
    (fun v => by simp) zero (fun v => (inj.extend_apply _ _ v).symm)
  have h := H.sum_le_lem_2 hx
  simp only [Finset.sum_map, Function.Embedding.coeFn_mk, inj.extend_apply, hz, aux_eq_lem_4703] at h
  exact h

theorem aux_nonempty_lem_65 {K : Type} [Field K] [Infinite K] (M : aux_sym_3844.{0} K) (hM : M.aux_sym_127 = 1) :
    Nonempty (AuxNs2646 M hM) :=
  ⟨{ S := aux_sym_8690 (AuxNs1460.aux_sym_62 K) M
     fld_826 := aux_sym_8690.aux_sym_10508.trans hM
     ev := fun s => aux_sym_8690.ev (s : OnePoint K)
     aux_sym_4922 := fun s => aux_sym_8690.aux_sym_4922 (s : OnePoint K)
     aux_sym_5272 := fun s => aux_sym_8690.aux_eq_lem_975 (s : OnePoint K)
     aux_sym_2745 := aux_sym_8690.auxDef_12519 _ M
     fld_2068 := fun _ _ => rfl
     dg := aux_sym_8690.aux_sym_92
     aux_sym_6204 := aux_sym_8690.aux_sym_6204
     aux_sym_10317 := aux_sym_8690.aux_sym_10317
     drop := ennreal_sum_le_of_finset_lem
     push := fun φ hφ =>
       ⟨push φ (hφ Unit), aux_sym_8690.aux_lem_27178 φ (hφ Unit), fun _ _ => rfl, aux_sym_8690.aux_le_lem_6986 φ (hφ Unit)⟩
     hn := fun D => ⟨D.aux_sym_228.auxDef_782 (AuxNs1460.aux_sym_62 K) 0, aux_eq_lem_2811 D.aux_sym_228, integral_ennreal_le_lem D.aux_sym_228,
       fun U c hz hg _ hx => sum_le_lem_288 D U c hz hg hx⟩ }⟩

end aux_sym_4249.aux_sym_1256
