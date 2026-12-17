module
public import Proofs.MvPolynomial.MvpolyLinIndepIdeal2

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953.AuxNs1443

open aux_sym_5167.AuxNs256 TensorProduct AuxNs60

private theorem aux_lem_12055 {B K ι : Type} [CommRing B] [Field K] [Algebra B K]
    {y : ι → K} (hy : ∀ a, y a ≠ 0) (o a c : ι) :
    ((((auxDef_6989 B hy o a * (auxDef_6989 B hy o c)⁻¹ : (aux_sym_2624 B y)ˣ) : aux_sym_2624 B y)) : K) =
      y a / y c := by
  simp [auxDef_6989, div_mul_div_cancel₀ (hy o)]

theorem aux_lem_2300 : auxDef_11926 := by
  intro hc hf hb hd R K _ _ _ g F B T _ _ _ _ _ π h_step_52168
  obtain ⟨hinj, -, h_step_40667, h_step_17180, -⟩ := h_step_52168
  have hy := F.aux_sym_9665
  have : Nonempty F.fld_219 := ⟨F.origin⟩
  obtain ⟨h_step_206, hadj, aux_sym_4595⟩ := hc B K F.fld_219 F.coord hy F.origin
  obtain ⟨e, he, h_step_26873⟩ := hb B K F.fld_219 F.fld_1262 g F.coord π.fld_1200 π.base hy
    π.fld_1266 (hf B K F.fld_219 F.fld_1262 g F.coord π.fld_1200 F.origin hy
      (π.faithful F.origin))
  have h_step_24246 : ∀ c a b, e.repr (KaehlerDifferential.D B (aux_sym_2624 B F.coord)
      ((auxDef_6989 B hy F.origin a * (auxDef_6989 B hy F.origin c)⁻¹ : (aux_sym_2624 B F.coord)ˣ) :
        aux_sym_2624 B F.coord)) b ∈ subalgebraDef_21 B (auxDef_6989 B hy F.origin) c := by
    intro c a b
    rw [h_step_206]
    obtain ⟨u, hu⟩ : IsUnit (auxDef_9852 (π.fld_1200.minor π.base) b) := by
      unfold auxDef_9852
      split_ifs
      exacts [isUnit_one, π.fld_1266]
    have hmem : (((auxDef_6989 B hy F.origin a * (auxDef_6989 B hy F.origin c)⁻¹ :
        (aux_sym_2624 B F.coord)ˣ) : aux_sym_2624 B F.coord) : K) ∈ aux_sym_7565 B F.coord c := by
      rw [aux_lem_12055]
      exact aux_mem_lem_2352 F.coord a c
    have aux_sym_6589 := π.fld_1200.aux_mem_lem_1688 hy π.base b hmem
    rw [← he, ← hu] at aux_sym_6589
    have h := Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ (↑u⁻¹ : B)) aux_sym_6589
    rwa [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul] at h
  have hsum : ∀ c a, ∃ (m : ℕ) (u v : Fin m → aux_sym_2624 B F.coord),
      (∀ i, u i ∈ subalgebraDef_21 B (auxDef_6989 B hy F.origin) c ∧
        v i ∈ subalgebraDef_21 B (auxDef_6989 B hy F.origin) c) ∧
      e a = ∑ i, u i • KaehlerDifferential.D B (aux_sym_2624 B F.coord) (v i) := by
    intro c a
    obtain ⟨m, u, v, huv, h⟩ := h_step_26873 c a
    exact ⟨m, u, v, fun i => ⟨(h_step_206 c _).2 (huv i).1, (h_step_206 c _).2 (huv i).2⟩, h⟩
  let : Algebra (aux_sym_2624 B F.coord) (T ⊗[B] aux_sym_2624 B F.coord) :=
    Algebra.TensorProduct.rightAlgebra
  obtain ⟨𝒟, h1, h2, h3, h4, h5, aux_sym_10106, -, h_step_21241⟩ := hd B (aux_sym_2624 B F.coord) T
    (T ⊗[B] aux_sym_2624 B F.coord) F.fld_219 g F.order (F.order + 2)
    (mvpolyIdealAlgHomDef_19 B T F.coord) (auxDef_6989 B hy F.origin) (auxDef_3034 F B T) F.origin e
    (by omega) (Units.ext (Subtype.ext (div_self (hy _)))) (fun _ => rfl) hadj
    (fun c => aux_sym_4595 c (π.smooth c)) h_step_24246 hsum hinj h_step_40667 (h_step_17180 2 F.order le_rfl)
  refine ⟨𝒟, h1, fun v => ?_, h3, h4, h5, aux_sym_10106, fun i v => ?_⟩
  · rw [h2]
    rfl
  · rw [h_step_21241]
    exact he v i

end aux_sym_5167.aux_sym_6953.AuxNs1443
