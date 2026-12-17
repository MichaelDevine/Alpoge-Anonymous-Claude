module

public import Proofs.Measure.MeasureIntegralTendsto6
import Proofs.Measure.MeasurePolyFilterLe7
import Proofs.Measure.MeasurableMeasureIntegrableEq43

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256
open aux_sym_10020 aux_sym_10033

variable {K : Type} [Field K] [Infinite K] {M : aux_sym_3844.{0} K}

private theorem ennreal_sum_le_of_finset_lem (x y : aux_sym_8690 (AuxNs1460.aux_sym_62 K) M) (T : Finset K) :
    aux_sym_8690.aux_sym_92 (x ⊔ y) + aux_sym_8690.aux_sym_92 (x ⊓ y) + ∑ s ∈ T, ENNReal.ofReal
      (val (aux_sym_8690.ev (s : OnePoint K) x ⊓ aux_sym_8690.ev (s : OnePoint K) y) - val (x ⊓ y)) ≤
      aux_sym_8690.aux_sym_92 x + aux_sym_8690.aux_sym_92 y := by
  have h := aux_sym_8690.drop x y (T.map ⟨((↑) : K → OnePoint K), OnePoint.coe_injective⟩)
  rw [Finset.sum_map] at h
  exact h

private def push (φ : M.toAuxStruct26.Hom M.toAuxStruct26)
    (hφ : ∀ A : M.Sub Unit, aux_sym_3844.aux_sym_6360 (M := M) (φ.app Unit A) = aux_sym_3844.aux_sym_6360 A) :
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
  simp only [AuxNs1460.Q, pow_zero, Nat.cast_one, NNReal.coe_one, div_one] at le
  exact (ENNReal.ofReal_toReal fin).ge.trans (ENNReal.ofReal_le_ofReal le)

private theorem aux_eq_lem_4703 (s : OnePoint K) (U : M.Sub Unit) (x : aux_sym_8690 (AuxNs1460.aux_sym_62 K) M) :
    aux_sym_8690.aux_sym_281 s (aux_sym_6440.aux_sym_294 U) x = val (U ⊓ aux_sym_8690.ev s x) := by
  rw [aux_sym_8690.aux_eq_lem_7861 s (a := 0) (aux_sym_6440.aux_eq_lem_13615 U le_rfl)
    (fun b hb => aux_sym_6440.aux_eq_lem_12890 U (by linarith)), aux_sym_6440.aux_eq_lem_4130]
  exact congrArg val (inf_comm _ _)

private theorem sum_le_lem_288 {k : ℕ} (D : AuxStruct29 M k) (U : Fin k → M.Sub Unit) (c : Fin k → K)
    (hz : ∀ v, D.z v = aux_sym_6440.aux_sym_294 (U v)) (hg : ∀ v, D.g v = aux_sym_439 (c v : OnePoint K))
    {x : aux_sym_8690 (AuxNs1460.aux_sym_62 K) M} (hx : aux_sym_8690.aux_sym_92 x ≠ ∞) :
    ∑ v, val (U v ⊓ aux_sym_8690.ev (c v : OnePoint K) x) - (aux_sym_8690.aux_sym_92 x).toReal ≤
      aux_sym_6129 (aux_sym_6440.aux_sym_294 x) (D.aux_sym_228.auxDef_782 (AuxNs1460.aux_sym_62 K) 0) := by
  classical
  set nd : Fin k → OnePoint K := fun v => c v
  have inj : nd.Injective := OnePoint.coe_injective.comp fun v w e => by
    by_contra aux_sym_8036
    exact D.aux_sym_6434 aux_sym_8036 (by rw [hg, hg, e, mul_comm])
  have key : ∀ v, Function.extend nd D.z 0 (nd v) = aux_sym_6440.aux_sym_294 (U v) :=
    fun v => (inj.extend_apply _ _ v).trans (hz v)
  have h := (D.aux_lem_29606 (AuxNs1460.aux_sym_62 K) (Finset.univ.image nd) _ nd (by simp)
    (fun v => by rw [AuxStruct29.aux_sym_378, hg]; exact (aux_iff_lem_201 _ _).2 rfl)
    fun v => (hz v).trans (key v).symm).sum_le_lem_2 hx
  rw [Finset.sum_image fun v _ w _ e => inj e] at h
  simpa only [key, aux_eq_lem_4703] using h

theorem aux_nonempty_lem_65 {K : Type} [Field K] [Infinite K] (M : aux_sym_3844.{0} K) (hM : M.aux_sym_127 = 1) :
    Nonempty (AuxNs2646 M hM) :=
  ⟨{ S := aux_sym_8690 (AuxNs1460.aux_sym_62 K) M, fld_826 := aux_sym_8690.aux_sym_10508.trans hM
     ev := fun s => aux_sym_8690.ev (s : OnePoint K)
     aux_sym_4922 := fun s => aux_sym_8690.aux_sym_4922 (s : OnePoint K)
     aux_sym_5272 := fun s => aux_sym_8690.aux_eq_lem_975 (s : OnePoint K)
     aux_sym_2745 := aux_sym_8690.auxDef_12519 (AuxNs1460.aux_sym_62 K) M
     fld_2068 := fun _ _ => rfl
     dg := aux_sym_8690.aux_sym_92
     aux_sym_6204 := fun U => aux_sym_8690.aux_sym_6204 U
     aux_sym_10317 := aux_sym_8690.aux_sym_10317
     drop := ennreal_sum_le_of_finset_lem
     push := fun φ hφ => ⟨push φ (hφ Unit), aux_sym_8690.aux_lem_27178 φ (hφ Unit), fun _ _ => rfl,
       aux_sym_8690.aux_le_lem_6986 φ (hφ Unit)⟩
     hn := fun D => ⟨D.aux_sym_228.auxDef_782 (AuxNs1460.aux_sym_62 K) 0, fun s a => aux_eq_lem_2811 _ s a, integral_ennreal_le_lem _,
       fun U c hz hg _ hx => sum_le_lem_288 D U c hz hg hx⟩ }⟩

end aux_sym_4249.aux_sym_1256
