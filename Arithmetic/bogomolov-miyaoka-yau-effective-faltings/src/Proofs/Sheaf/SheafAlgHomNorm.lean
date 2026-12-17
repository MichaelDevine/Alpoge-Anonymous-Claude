module
public import Proofs.Sheaf.SheafIntermediateFieldNumberField3
public import Proofs.Scheme.SchemeSheafNumberField2

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs416.AuxNs4368
open AlgebraicGeometry aux_sym_5167.V.aux_sym_956 AuxNs4790

namespace AuxNs6039
variable {k : Type} [Field k] {V : AuxNs4790 k}

def auxDef_8986 : V.AuxNs5602 := fun _ _ _ => 0

theorem aux_lem_15802 (x : V.X) : ∃ U : V.X.affineOpens, x ∈ U.1 := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    V.X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  exact ⟨⟨U, hU⟩, hxU⟩

theorem sheaf_iff_lem (x : V.X) (f : V.K) : f ∈ algHomDef_261 (⊤ : V.X.IdealSheafData) x ↔ AuxNs1037 x f := by
  constructor
  · rintro ⟨U, hx, a, -, rfl⟩
    exact ⟨_, rfl⟩
  · rintro ⟨s, rfl⟩
    obtain ⟨U, hxU, a, rfl⟩ := V.X.presheaf.exists_germ_eq s
    obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWU⟩ := V.X.isBasis_affineOpens.exists_subset_of_mem_open hxU U.isOpen
    refine ⟨⟨W, hW⟩, hxW, V.X.presheaf.map (CategoryTheory.homOfLE (show W ≤ U from hWU)).op a, by simp, ?_⟩
    rw [TopCat.Presheaf.germ_res_apply]

theorem sheaf_lem_2 (U : V.X.affineOpens) :
    sumDef_33 (⊤ : V.X.IdealSheafData) U fun _ : Fin 1 => (1 : V.K) := by
  intro x _ f
  rw [sheaf_iff_lem]
  constructor
  · exact fun hf => ⟨fun _ => f, fun _ => hf, by simp⟩
  · rintro ⟨c, hc, rfl⟩
    simpa using hc 0

theorem sheaf_lem (hPL : AuxNs1230) (hCE : AuxNs4914) :
    numberFieldNormLogDef_8 (⊤ : V.X.IdealSheafData) (auxDef_8986 (V := V)) := by
  intro x
  obtain ⟨U, hxU⟩ := aux_lem_15802 x
  obtain ⟨s, t, ht⟩ := hCE k V U ⟨x, hxU⟩
  refine ⟨U, 1, fun _ => 1, s, t, hxU, sheaf_lem_2 U, ht, fun N => ⟨N, fun F _ _ _ P w _ _ _ => ?_⟩⟩
  have aux_sym_6589 : P.aux_sym_42 1 = 1 := by
    rw [← map_one (algebraMap (V.X.presheaf.stalk P.pt) V.K), P.aux_sym_1622, map_one]
  have hn : w.norm 1 = 1 := by
    have hm := ((hPL F).1 w 1 1).1
    have h0 : w.norm 1 ≠ 0 := fun h => one_ne_zero (((hPL F).1 w 1 1).2.2.2.1.1 h)
    rw [mul_one] at hm
    exact (mul_left_cancel₀ h0 (by rw [mul_one, ← hm])).symm
  simp only [auxDef_8986, Pi.zero_apply, aux_sym_6589, hn, ciSup_const, Real.log_one, add_zero, abs_zero]
  exact Real.log_nonneg ((hPL F).2.1 w N N).1

end AuxNs6039

open AuxNs6039 in
theorem aux_lem_5144 : AuxNs6039 := by
  intro hPL hCE h_step_1918 k _ _ V K A p Y c hK hA hY r ε hε
  obtain ⟨Z, aux_sym_5944, h_step_7688⟩ := h_step_1918 k V K A p Y (fun _ => ⊤) c hK hA hY r ε hε
  refine ⟨Z, aux_sym_5944, fun h_step_55577 aux_sym_966 aux_sym_4378 h_step_10913 h_step_22731 h_step_5984 => ?_⟩
  obtain ⟨C, hC⟩ := h_step_7688 h_step_55577 aux_sym_966 aux_sym_4378 (fun _ => auxDef_8986) h_step_10913 h_step_22731 h_step_5984 fun _ => sheaf_lem hPL hCE
  refine ⟨C, fun F _ _ _ hr P hP T j => ?_⟩
  simpa [auxDef_8986] using hC F hr P hP T j

end aux_sym_5167.AuxNs416.AuxNs4368
